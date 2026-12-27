import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2576581 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288719377) (lf 48384350666774) (lf 3309875)) (node (lf 14026940559) (lf 101167352135846) (lf 8929278099347788546210) (lf 128653061865496)) (node (lf 837755303000948874) (lf 139100906021021) (lf 132507057873069) (lf 13087719478)) (node (lf 3288670217) (lf 6241755211) (lf 9298276040563618513108) (lf 16108003440))) (node (node (lf 4764852231) (lf 63225475784723) (lf 1794139) (lf 3162467)) (node (lf 14161240211) (lf 8120639529) (lf 57181517430822) (lf 126454307012636)) (node (lf 213006) (lf 1728707) (lf 1974385) (lf 15369453626)) (node (lf 58827831861259) (lf 5369315342) (lf 136905574121656) (lf 133057014022256))) (node (node (lf 2885804043) (lf 6863008549520194945170) (lf 1810525) (lf 3252619)) (node (lf 5838921751) (lf 32989308665898) (lf 136904835915977) (lf 14630469667)) (node (lf 10773348927599370633250) (lf 5839069255) (lf 64329148555315) (lf 15704342595)) (node (lf 4094009387) (lf 50033618231379) (lf 139104060407996) (lf 4094009387))) (node (node (lf 1140973575) (lf 12685090997) (lf 16980353229) (lf 128652524994576)) (node (lf 50031738724379) (lf 4094124061) (lf 130307900137643) (lf 100067235512366)) (node (lf 56628540137479) (lf 15638077641) (lf 68727597867123) (lf 16241279062)) (node (lf 1433647) (lf 5973385299) (lf 3227941) (lf 1433647)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 48934106603545) (lf 3178821)) (node (lf 3422724115) (lf 100617260679318) (lf 893029) (lf 138548666662936)) (node (lf 1286173) (lf 4094107697) (lf 139104396091565) (lf 15369420854)) (node (lf 15637749927) (lf 7315628109) (lf 9298276040562678857908) (lf 16644874360))) (node (node (lf 10134560903) (lf 63225878437907) (lf 50583642456138) (lf 3178857)) (node (lf 1237015) (lf 136901614297269) (lf 1908841) (lf 136349911810076)) (node (lf 1286289) (lf 11953940565911115726914) (lf 62129454063665) (lf 133053390143546)) (node (lf 102816082665643) (lf 7583965261) (lf 68727329366109) (lf 138554706460786))) (node (node (lf 5033517067) (lf 8929061901273685835922) (lf 68725718605853) (lf 85771570872336)) (node (lf 100615582834823) (lf 103916399648939) (lf 136904835670185) (lf 15435874339)) (node (lf 1876137) (lf 6912794631) (lf 63779392733234) (lf 16241279043)) (node (lf 7315267629) (lf 63228026216531) (lf 3187075) (lf 7315267629))) (node (node (lf 3154255887) (lf 1499191) (lf 139103053652125) (lf 138548129792016)) (node (lf 6107127819) (lf 68723570860077) (lf 1941613) (lf 11677646894)) (node (lf 100617059377319) (lf 7181279307) (lf 68727329415221) (lf 15369715802)) (node (lf 25841409253391) (lf 7852466261) (lf 3162407) (lf 25841409253391)))) (node (node (node (lf 1597579) (lf 97318524526737) (lf 66526426865689) (lf 3244363)) (node (lf 3422773267) (lf 66524279136309) (lf 1941733) (lf 100066027552796)) (node (lf 12684861595) (lf 491568) (lf 9298240007367613317292) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 66528238960728) (lf 131956831289446))) (node (node (lf 13355901063) (lf 102816619602099) (lf 121510733439131) (lf 3178861)) (node (lf 3691192343) (lf 136901614280857) (lf 66527500755017) (lf 12214255651)) (node (lf 319523) (lf 1679561) (lf 62129386946608) (lf 1597526)) (node (lf 129205167055019) (lf 14027432081) (lf 68727262249020) (lf 129205167055019))) (node (node (lf 11476885643) (lf 3557187605) (lf 14832853197) (lf 100065222246416)) (node (lf 1253401) (lf 103366643826858) (lf 58830516477995) (lf 16107044899)) (node (lf 1026919682631073954) (lf 5436416071) (lf 134706483716275) (lf 16912449603)) (node (lf 11611234445) (lf 102157552558725185994768402) (lf 3285391) (lf 11611234445))) (node (node (lf 3154239495) (lf 30239992635415) (lf 14765719760) (lf 100065759117336)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 68726792478797) (lf 126455514972206)) (node (lf 127005875298439) (lf 58829979607051) (lf 139104933028083) (lf 133055537627226)) (node (lf 25841342136334) (lf 16443416787) (lf 3162411) (lf 25841342136334)))) (node (node (node (lf 1105927) (lf 1466419) (lf 14564270233) (lf 3293523)) (node (lf 10403111059) (lf 66524279136297) (lf 57731273482279) (lf 10469687324)) (node (lf 1812127759) (lf 680003) (lf 1925351) (lf 13087752250)) (node (lf 58827831877675) (lf 5436432399) (lf 136905641238745) (lf 131957099724906))) (node (node (lf 110512261111943) (lf 102816619585683) (lf 120960977617050) (lf 3178869)) (node (lf 5838659603) (lf 33539064487963) (lf 108807456308923179341512744) (lf 1597475)) (node (lf 1368227) (lf 1876173) (lf 132507057856721) (lf 1597541)) (node (lf 8633913990596238000266) (lf 132505178546321) (lf 139104664395965) (lf 8633913990596238000266))) (node (node (lf 918828891648401546) (lf 7852236853) (lf 139103053766861) (lf 119856431841296)) (node (lf 1269787) (lf 102816283967642) (lf 58830449360938) (lf 16643981347)) (node (lf 56628540153895) (lf 7047094345) (lf 134156727763122) (lf 1876054)) (node (lf 12684992653) (lf 133605361344659) (lf 3211543) (lf 12684992653))) (node (node (lf 96216999387275) (lf 30239925518358) (lf 106994141352965631956762658) (lf 119856968712216)) (node (lf 120407060603019) (lf 103916399665309) (lf 110016382146554406048989228) (lf 136351119769646)) (node (lf 3288670247) (lf 981896882577490058) (lf 139104664576181) (lf 15436914790)) (node (lf 792729753094504590) (lf 48934106587159) (lf 3211569) (lf 792729753094504590))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703087) (lf 47834259308566) (lf 3211577)) (node (lf 7674638247921714299016) (lf 101167352135830) (lf 1876069) (lf 131951596797976)) (node (lf 981870491076804746) (lf 139100905906333) (lf 139104127639757) (lf 12214517814)) (node (lf 7046832169) (lf 7315497035) (lf 9298276040563618513076) (lf 16241279077))) (node (node (lf 2617434119) (lf 32439284424723) (lf 51133398278219) (lf 3228003)) (node (lf 14161436819) (lf 8120639513) (lf 56631426072614) (lf 128653330300956)) (node (lf 180238) (lf 1859779) (lf 62129722695761) (lf 126456320278586)) (node (lf 90067113590792198824411146) (lf 5369282574) (lf 136905573990584) (lf 136355548954736))) (node (node (lf 5033287691) (lf 8929061901273753084066) (lf 68725718605909) (lf 3187075)) (node (lf 47832446984199) (lf 32989308665882) (lf 136904835915945) (lf 14631067738)) (node (lf 1417379) (lf 56630687899719) (lf 64329148424243) (lf 15705071722)) (node (lf 3020251149) (lf 63227757764691) (lf 1139544861982818492) (lf 3020251149))) (node (node (lf 1140973575) (lf 16443187381) (lf 14832738461) (lf 131951059927056)) (node (lf 3959644179) (lf 8389107771) (lf 15772442795) (lf 102266258800686)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 66528306159701) (lf 16643981398)) (node (lf 26941189349415) (lf 6241820755) (lf 3260709) (lf 26941189349415)))) (node (node (node (lf 1597575) (lf 7583703081) (lf 66526426882121) (lf 3227973)) (node (lf 1812127763) (lf 1515577) (lf 958565) (lf 10469269532)) (node (lf 33537051025421) (lf 4026990640) (lf 139104127393965) (lf 126456051843126)) (node (lf 15637815465) (lf 14027432139) (lf 2039929) (lf 16912449637))) (node (node (lf 10134610055) (lf 92484965266054652776169490) (lf 50583642456090) (lf 3228009)) (node (lf 1677910035) (lf 101717107875993) (lf 66528037642343) (lf 138548935098396)) (node (lf 1253521) (lf 1646787) (lf 62129655578704) (lf 136351925076026)) (node (lf 102815948431499) (lf 7583965257) (lf 68727329366077) (lf 138555109113976))) (node (node (lf 10403029131) (lf 1482805) (lf 68725718491165) (lf 9663963152)) (node (lf 83573018345606) (lf 103916399648923) (lf 8855486620552901755048) (lf 15436374118)) (node (lf 1482925) (lf 127007083520135) (lf 63779392602162) (lf 16241942642)) (node (lf 7315365933) (lf 50033618214931) (lf 3195139) (lf 7315365933))) (node (node (lf 3154239499) (lf 31339772796967) (lf 9298154428528259072156) (lf 85772107743256)) (node (lf 6107389979) (lf 68723570860061) (lf 68727060930667) (lf 119858445107246)) (node (lf 100616656707719) (lf 7181393995) (lf 68727597867093) (lf 126458467762266)) (node (lf 26391433527334) (lf 7852499029) (lf 3211559) (lf 26391433527334)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 16711885013) (lf 3342667)) (node (lf 5570256915) (lf 3825655849) (lf 2007269) (lf 102265050841116)) (node (lf 14832345243) (lf 458800) (lf 1974507) (lf 136351656640566)) (node (lf 1400875) (lf 15906513101) (lf 66528238960696) (lf 133056342933606))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 121510733373595) (lf 3244397)) (node (lf 5838675991) (lf 136901614182553) (lf 66527500754985) (lf 12215148598)) (node (lf 352291) (lf 1745097) (lf 16175177937) (lf 14630469699)) (node (lf 129205167022219) (lf 132505178579089) (lf 68727262117948) (lf 129205167022219))) (node (node (lf 13624369291) (lf 4094107701) (lf 16980353243) (lf 102264245534736)) (node (lf 396347555212083220) (lf 103366643826842) (lf 59380809351242) (lf 16107462768)) (node (lf 1368103) (lf 5973286983) (lf 134706483585203) (lf 16913031292)) (node (lf 15906218155) (lf 102158438020455122562727954) (lf 3293443) (lf 15906218155))) (node (node (lf 122887) (lf 30790016974886) (lf 1859683) (lf 102264782405656)) (node (lf 102814874558611) (lf 8389107757) (lf 68726792478765) (lf 128654538260526)) (node (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 136905641320661) (lf 136354072559706)) (node (lf 11879702699) (lf 14832836821) (lf 3244331) (lf 11879702699)))) (node (node (node (lf 1006706695) (lf 32439284441139) (lf 16711884953) (lf 3342675)) (node (lf 12013723795) (lf 3825639449) (lf 56631493189671) (lf 119857237147676)) (node (lf 1745010702) (lf 811075) (lf 1925295) (lf 12482953274)) (node (lf 32438747488267) (lf 5436399631) (lf 136905641238713) (lf 133056611369066))) (node (node (lf 1138699) (lf 133603213631667) (lf 120960977551514) (lf 3277173)) (node (lf 47832446984211) (lf 33539064422427) (lf 108807751456828358694338600) (lf 1597603)) (node (lf 1400995) (lf 1876181) (lf 1085497268139327664) (lf 1876163)) (node (lf 8633913991695749628042) (lf 16174948497) (lf 139104597410012) (lf 8633913991695749628042))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 139103053766813) (lf 9664503824)) (node (lf 1946378251) (lf 1548349) (lf 15906726115) (lf 16644333688)) (node (lf 30239724199943) (lf 7047159881) (lf 1099011914909499570) (lf 15435874390)) (node (lf 15906349229) (lf 981901281160872082) (lf 3244315) (lf 15906349229))) (node (node (lf 96216999387271) (lf 101717107957927) (lf 106994141370980030466244642) (lf 10201374744)) (node (lf 120409073885339) (lf 139100906021045) (lf 110016824868412175078228012) (lf 138550143057966)) (node (lf 3825541159) (lf 1053954476615417994) (lf 134706483601589) (lf 15704342629)) (node (lf 1450033) (lf 48934106488855) (lf 3309873) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 3288702993) (lf 1777753) (lf 3277117)) (node (lf 1204243) (lf 828762948696850582) (lf 827491) (lf 133051108442136)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 139104127639725) (lf 119858981978166)) (node (lf 7046897705) (lf 6241787981) (lf 9150688575524852891828) (lf 16242221170))) (node (node (lf 4764917767) (lf 63225878470707) (lf 51133398278171) (lf 3309923)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 15504007335) (lf 131951865233436)) (node (lf 10537345169) (lf 630857) (lf 62129722695729) (lf 128655343566906)) (node (lf 90068884478223274941366282) (lf 4966629390) (lf 136904768684216) (lf 138554572243056))) (node (node (lf 2885902347) (lf 8929043885775664726162) (lf 51133398294557) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 32989308600346) (lf 136905372803273) (lf 1876003)) (node (lf 1417385) (lf 6912925767) (lf 63228563054643) (lf 16107044931)) (node (lf 7315234859) (lf 63228026200147) (lf 1139544861982818492) (lf 7315234859))) (node (node (lf 3154255887) (lf 12685058197) (lf 16980353181) (lf 133050571571216)) (node (lf 6107127827) (lf 33539064504349) (lf 129207851638955) (lf 11677491246)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 66528306159669) (lf 16912449622)) (node (lf 26941189349391) (lf 7852433491) (lf 3309861) (lf 26941189349391)))) (node (node (node (lf 1204363) (lf 7583703057) (lf 48934106505241) (lf 3293509)) (node (lf 3422740499) (lf 3825655861) (lf 1876195) (lf 10940022812)) (node (lf 414364153013288980) (lf 4026990640) (lf 8855504637150434525356) (lf 128655075131446)) (node (lf 15637881001) (lf 14832738507) (lf 66528305946681) (lf 16913309820))) (node (node (lf 11208351879) (lf 92487031301390908245950482) (lf 50583642390554) (lf 3309929)) (node (lf 47830433718291) (lf 136901614297257) (lf 62129454243913) (lf 11677319203)) (node (lf 10470228112) (lf 1679555) (lf 62129655578672) (lf 138550948364346)) (node (lf 129205167038635) (lf 7583965201) (lf 68726792364093) (lf 129205167038635))) (node (node (lf 10403045515) (lf 3825639475) (lf 12839352759550854397980) (lf 10939924496)) (node (lf 100065759912082) (lf 103916399583387) (lf 1925227) (lf 15704342563)) (node (lf 1876141) (lf 126457260597442) (lf 63228495937586) (lf 16643981379)) (node (lf 11879686315) (lf 63227757748243) (lf 3227907) (lf 11879686315))) (node (node (lf 122891) (lf 31339772796951) (lf 14832836817) (lf 10200834072)) (node (lf 50031738707987) (lf 4094074909) (lf 62129722712141) (lf 11677769774)) (node (lf 100617059360903) (lf 6107521035) (lf 112434528969722038816768052) (lf 128657491050586)) (node (lf 26391433527310) (lf 14564368595) (lf 3227943) (lf 26391433527310)))) (node (node (node (lf 1597587) (lf 132503030833297) (lf 14564368537) (lf 3162451)) (node (lf 5570453523) (lf 3825655833) (lf 1892455) (lf 10469531676)) (node (lf 14832607389) (lf 581699) (lf 1974503) (lf 138550679928886)) (node (lf 32438747504683) (lf 15906611405) (lf 66528238829624) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 102816485367955) (lf 120960977617098) (lf 3342701)) (node (lf 47832447000599) (lf 1531963) (lf 66528037642313) (lf 12482723875)) (node (lf 417827) (lf 1876169) (lf 16175177905) (lf 14631329882)) (node (lf 6862972516324592599178) (lf 16174948553) (lf 68726725247036) (lf 6862972516324592599178))) (node (node (lf 13624500363) (lf 7852204085) (lf 14832853149) (lf 13087408144)) (node (lf 396347555212083208) (lf 103366643761306) (lf 59380809351210) (lf 16241279011)) (node (lf 30239724216359) (lf 7047028807) (lf 134156727894226) (lf 14630469718)) (node (lf 12685025453) (lf 133605361361107) (lf 3326211) (lf 12685025453))) (node (node (lf 3154239495) (lf 30790016974870) (lf 63229100089443) (lf 13087473688)) (node (lf 120407060603027) (lf 8389107741) (lf 68727060930637) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 129207314784459) (lf 136905641320629) (lf 138553095848026)) (node (lf 11745452199) (lf 16443449557) (lf 3309867) (lf 11745452199)))) (node (node (node (lf 1543626759) (lf 63225610018867) (lf 136903761928345) (lf 3342685)) (node (lf 14161207443) (lf 8120639541) (lf 57181517660230) (lf 10469810204)) (node (lf 1745010702) (lf 1630403) (lf 1892527) (lf 119859250413626)) (node (lf 58827831894059) (lf 5033746447) (lf 136905641107641) (lf 136355146301546))) (node (node (lf 1812045835) (lf 133602945163411) (lf 990912328639266970) (lf 3309941)) (node (lf 3691175943) (lf 32439015923739) (lf 108807751488355205353373736) (lf 704547)) (node (lf 1466531) (lf 1026937276964864194) (lf 1990771) (lf 15435874371)) (node (lf 1417261) (lf 1080978823225868432) (lf 139104597409980) (lf 1417261))) (node (node (lf 1171471) (lf 12685058227) (lf 16980353237) (lf 15369109520)) (node (lf 3959660571) (lf 4094124085) (lf 15906726091) (lf 16912449571)) (node (lf 56628540203047) (lf 14027399367) (lf 133605831098546) (lf 15704342614)) (node (lf 15906218125) (lf 1089987672217763986) (lf 3178789) (lf 15906218125))) (node (node (lf 44533509398543) (lf 101717107957911) (lf 8634112179769926238370) (lf 15369175064)) (node (lf 120409073868947) (lf 103916399599773) (lf 110016824881924623227781164) (lf 102266795671606)) (node (lf 7046766631) (lf 1679437) (lf 139104933028053) (lf 15705350250)) (node (lf 3288719405) (lf 48384350765126) (lf 3162419) (lf 3288719405))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 66526426882133) (lf 3350935)) (node (lf 1812111379) (lf 101167352037526) (lf 860261) (lf 136349643374616)) (node (lf 981886983818403978) (lf 1135011022027194524) (lf 139104396091597) (lf 12214640694)) (node (lf 12416524455) (lf 7315529805) (lf 9298262528114529304756) (lf 16643981413))) (node (node (lf 4765048839) (lf 63225610002451) (lf 50033349713947) (lf 3342691)) (node (lf 86321931657363) (lf 101717107974297) (lf 1044962122311188646) (lf 133051376877596)) (node (lf 1286297) (lf 696397) (lf 62129722499121) (lf 131953878499386)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 2072701) (lf 136355683172466))) (node (node (lf 5033385995) (lf 8929061900174174208146) (lf 68725718605901) (lf 83572547584016)) (node (lf 100615582834835) (lf 32438948806682) (lf 136905372803241) (lf 1335397)) (node (lf 1482921) (lf 5839052807) (lf 63779392733266) (lf 16107724912)) (node (lf 4094042157) (lf 63227623530515) (lf 3162371) (lf 4094042157))) (node (node (lf 139279) (lf 16443220149) (lf 139103053717661) (lf 136349106503696)) (node (lf 3959644171) (lf 68723570860085) (lf 1062978719843958954) (lf 13087653934)) (node (lf 88859811120682653817520134) (lf 6107537483) (lf 68727329415253) (lf 14630559834)) (node (lf 26941189316623) (lf 6241853525) (lf 3326245) (lf 26941189316623)))) (node (node (node (lf 1335435) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3342661)) (node (lf 5570224147) (lf 31339772813337) (lf 1908965) (lf 95667980976156)) (node (lf 414364153013288972) (lf 491576) (lf 9298226494919463764140) (lf 131953610063926)) (node (lf 15637749897) (lf 15906480331) (lf 66527500640313) (lf 128658296356966))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 50033282596890) (lf 3342697)) (node (lf 1677910023) (lf 136901614297241) (lf 62129454243881) (lf 11678277678)) (node (lf 1335331) (lf 1745091) (lf 62129655382064) (lf 704579)) (node (lf 102816082649227) (lf 16174948557) (lf 68727262249052) (lf 102816082649227))) (node (node (lf 13624270987) (lf 4094074931) (lf 14832853205) (lf 95667175669776)) (node (lf 100065759912070) (lf 102816351084699) (lf 59930565173291) (lf 15704809578)) (node (lf 1876149) (lf 1646665) (lf 134706483716307) (lf 16644595832)) (node (lf 12684992683) (lf 63228026183699) (lf 3260675) (lf 12684992683))) (node (node (lf 3154239499) (lf 31339772698647) (lf 1810641) (lf 95667712540696)) (node (lf 50031738707979) (lf 8389107765) (lf 62129722712109) (lf 15369355310)) (node (lf 127005875364007) (lf 7181262859) (lf 112434676557187076642734132) (lf 131956025983066)) (node (lf 26391433494542) (lf 14832804051) (lf 3309863) (lf 26391433494542)))) (node (node (node (lf 873787397950750854) (lf 132503030800529) (lf 16711885001) (lf 3277139)) (node (lf 12013707411) (lf 8120639543) (lf 57731273482311) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 614467) (lf 1974447) (lf 12482797626)) (node (lf 58827026571307) (lf 15906480269) (lf 66527433523256) (lf 138553901154406))) (node (node (lf 110510650499207) (lf 133603213615283) (lf 990912328639266970) (lf 3285391)) (node (lf 3691175955) (lf 33539064487979) (lf 66528037642281) (lf 12483584058)) (node (lf 811043) (lf 1745101) (lf 16175145169) (lf 1876035)) (node (lf 8633859947400709554314) (lf 14027399313) (lf 139104664527069) (lf 8633859947400709554314))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 139103053766869) (lf 9664380944)) (node (lf 14563877015) (lf 846779546229620890) (lf 59380809154602) (lf 16241680498)) (node (lf 56628003282983) (lf 5973352521) (lf 134156727894194) (lf 827478)) (node (lf 15906250925) (lf 120410819158163) (lf 3350935) (lf 15906250925))) (node (node (lf 385039) (lf 30790016876566) (lf 106993846205060452603936802) (lf 10201251864)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 68727060930605) (lf 133052584837166)) (node (lf 1384489) (lf 120410282221707) (lf 139104664576213) (lf 15435874405)) (node (lf 11745452175) (lf 16443482325) (lf 3326251) (lf 11745452175)))) (node (node (node (lf 2617368583) (lf 63225878454323) (lf 1117012018828214424) (lf 3318163)) (node (lf 12013756563) (lf 3825541145) (lf 57181517660198) (lf 15369207836)) (node (lf 213014) (lf 1663171) (lf 131957100691630) (lf 12483076154)) (node (lf 58827026554891) (lf 5369315398) (lf 136905574121688) (lf 138554169589866))) (node (node (lf 1812062219) (lf 133603213598867) (lf 120410617757850) (lf 3342709)) (node (lf 5838659591) (lf 270248416591036442) (lf 136905372803303) (lf 1335382)) (node (lf 1859747) (lf 1630279) (lf 64329148555347) (lf 15436636262)) (node (lf 3288703019) (lf 1728595) (lf 139104597278908) (lf 3288703019))) (node (node (lf 1140973579) (lf 16443154611) (lf 14832803997) (lf 126453501706256)) (node (lf 6107144219) (lf 4094124077) (lf 15906726059) (lf 16912769148)) (node (lf 56628003266567) (lf 14564335817) (lf 2007157) (lf 16107044950)) (node (lf 8707709976289488486540) (lf 1744981) (lf 3195173) (lf 8707709976289488486540))) (node (node (lf 360314359609671692) (lf 100617327796375) (lf 8929260084949279064226) (lf 126454038577176)) (node (lf 120409073868939) (lf 139100906021037) (lf 132507057873101) (lf 12214362166)) (node (lf 3825606697) (lf 5436448843) (lf 139104933028021) (lf 16107044965)) (node (lf 3288719401) (lf 48384350765078) (lf 3277107) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb610682030c9d 0x1ebe0988137093d 0x199a3d8c35f0679 0x1eb429847b3841a) (w 0x1ede03281ec8f6b 0xb4a3dcc0eb023d 0x12ac2c847bb8132 0x1dac07587228f7b)) (q (w 0x1f0615185948f7f 0x504306861f0bc9 0x61c14147c38652 0x1f1e14582828f8b) (w 0x4823e4c4ab0a61 0x190431947cb81d6 0x13ee0a084fb0bc2 0xb523e6c15d03d5))) (q (q (w 0xb523e7c0d90326 0x8ec16847d181b2 0x1f5610183128fa7 0xa0a3ebc2e10d49) (w 0x12ac3da47d98152 0x1f6e0ce81ec8f6b 0x1f7609e823f002d 0x17742fec6430bf9)) (q (w 0x9ca116c141045a 0xb8c18647df852e 0x1f8e13185888fc3 0x1f960e781d30b79) (w 0xb4a3f3c5710ab1 0x1afc00b47e98602 0x3e400b47eb8e62 0x1b0c00b40f981ea)))) (q (q (q (w 0x1adc00b46c38e6a 0x117419e46b78e32 0x3408247ed88c2 0x540804105820e) (w 0xc8421a41078022 0x124c2dd47ef863e 0x1acc00b47f18922 0xa5c3b146b38e02)) (q (w 0x116419e47f38e06 0x180c32285de8feb 0x17442ff46038282 0x5422e8c5e3045e) (w 0xca235fc7590d7e 0x124c2de47f78c12 0x1b7c0a847f98922 0x175c2f346df8f1a))) (q (q (w 0x15c42d145d78282 0x155a3fdc41b0bcf 0x1ffe24687fd8926 0x155a400c05105a1) (w 0x86416948038ae2 0xcf41d78470900b 0x16942be84c50fda 0x15c42cf48078b46)) (q (w 0x1d7c25f875a9013 0x1e4c1e4876a9017 0xb8c17086aa901b 0x204617a8310901f) (w 0x204e39182e10d41 0x205635382e10e51 0x205e34782f50df5 0xa9240cc4ab0941))))) (q (q (q (q (w 0x5a152c7870c06 0x1552301c6af0dce 0x5ca40dc48d0926 0x374350481d8272) (w 0x124c2d0481f8e46 0x6741624821891e 0x209610083129047 0x209e382815d0ed5)) (q (w 0xb4a414c4910a1d 0x6da415c25b04c2 0x20b616982d9039e 0x1774417c6430b8d) (w 0x67c418c1410006 0x6740f84833832e 0x20de14b879c906b 0x171e2e485c70005))) (q (q (w 0x152a2e4c55f0b61 0xb6c18748398ac2 0xa5414b86869077 0x1cac0ce86f8907b) (w 0x210614b86e0907f 0x16ca421c15d03e1 0x57425148458ac2 0x4fc246847e908f)) (q (w 0x212614b831288ff 0x212e2af82db0b7d 0x6d2426c2970e9d 0x115c3fa484f85a6) (w 0x21461fa85848feb 0x10e2429c55f0b7d 0x894161485581fa 0x21660ce84d690af)))) (q (q (q (w 0x170242dc3f107b9 0xfdc2e0485d89d2 0xc7c190843e90bf 0x1856321861490c3) (w 0x20b616c813b1059 0x218e37a82010cc5 0x218a432c1e10406 0x13ac2da48638f5a)) (q (w 0x21a6275852e90cf 0xcf23e2c7c51039 0x114421a486b88a2 0x21be1c6843890db) (w 0x161a438c4170679 0x21ce2cf85a504c6 0x1652435c44f10d5 0x12a42d24875881e))) (q (q (w 0x168c0c684ca90ef 0x1f1414448798b3e 0xc417860890f7 0x146c23e46098652) (w 0x88c418482f8a3a 0x99c2c4487d8436 0xed419e487f8b72 0x167c24988729103)) (q (w 0x221611d82889107 0x16ea443c23b05b1 0x14cc19e888987ea 0x123423e4533875e) (w 0x222e1fb855488fb 0x168a446c4530b7d 0x5020c6c59f031a 0x21bc21f45d18ba2)))))) (q (q (q (q (q (w 0x223e059811e90df 0x1652448c23b0ab9 0xdb430448938ac2 0x14c1bd489586ce) (w 0xc3a44bc439086a 0x154c2c2489985ea 0x4a41de489b84be 0x227619b833308e2)) (q (w 0x1532287c3950a1d 0xb6215ec4d9057a 0x13ac26944e589ca 0x22861e08608913f) (w 0x228e20083fd0172 0x58a450c3cb1141 0x17bc251849d095e 0x2fc00185d30c3e))) (q (q (w 0x100c05c836d068a 0xe8c00f84ad1142 0xdb41a284a3093a 0x105419e436786ce) (w 0x104c43848a58832 0x22061d7888090e3 0x229e1b580df0859 0x22a612f826705a1)) (q (w 0x482455c0dd023d 0x1eb418948ad80ee 0x22c611d8556915f 0x48a459c2d30dc5) (w 0x4ac32788b580ce 0xa2c13a48b78182 0x22ee1a284009173 0xa1a45ec3010d1d)))) (q (q (q (w 0xca245fc16b0556 0x5ac0a8460f8c1e 0x1bd405482870a02 0x16543de84010516) (w 0x1bbc357855f0af6 0x15ee06c811e8a03 0x1be2460c12b0c9d 0x14062aa85730a02)) (q (w 0x1bd4461c4ab0939 0x14e629c859e918b 0x15cc463c4db0aa9 0x232e06084009193) (w 0x232a466c4490d1d 0x233e37886e1068a 0x7740408057002d 0x14441de823d020a))) (q (q (w 0x11c42ae8891113a 0xcdc26d851309be 0x1abc1fb857707ea 0x233c46386e70dde) (w 0x4ac1de40578dd2 0x41628984710103 0x231c288c33707ee 0x15c202840f0cde)) (q (w 0x15e37488c90df2 0x48a464c3a7073d 0x234e03388d18182 0x1b8c175c2eb0585) (w 0x86404f801701fe 0x1b9c07c868f01b2 0xfdc37d85590d5e 0x15c21f843508ae))))) (q (q (q (q (w 0x22dc337405789ba 0x15c2a8850081f3 0x157202bc6f1068a 0x231c02b84db89b6) (w 0x15e37488cf0dd2 0x1be420785110cdd 0x1ba446384050ae6 0x205c187405780ae)) (q (w 0xd601a80828a03 0x15a07cc40f01f1 0x2cc20040578a32 0x101420d83450cde) (w 0x97c2c484710dd2 0xe4c37888c70dde 0x1b9c19e8503072a 0x207202bc0570dde))) (q (q (w 0x14461408283005e 0xb1a02bc05709b5 0x146402b44db81d6 0x22de1f8887880af) (w 0x11c2463c0c1023d 0x1ba2467c3950726 0xff246ac3bf07fa 0xe4c23888d7880a)) (q (w 0x236637483bf072a 0x22de19e8871116d 0x22dc374834511b1 0x1bc437786e700ae) (w 0xfbc29c847091b3 0x13fc19e887107e2 0x15c37386ef11b2 0x23661a283fc89ff)))) (q (q (q (w 0x11c446dc4050dd2 0xe4c1ca8057077e 0x233609488cc91bb 0xff246ec8dd0de1) (w 0x4143378345081e 0xfb41f786e911bf 0x1b9c37788dd067a 0x13fc37c8057077e)) (q (w 0x27414140578de2 0x182e305832889ff 0x15a46ec0c104e9 0xfc42cf40578a32) (w 0x238e2b885ba91c3 0x157c472c8170b65 0x1014238887908c6 0x169c37788cb11cf))) (q (q (w 0x23a61d386f1068a 0x3042018427023d 0x109e3788345073e 0xeb447488cd0c9d) (w 0x1bbc373833d084e 0x1b8437484278dea 0x21b61ba886c919b 0xcf446688e98dd6)) (q (w 0x238a466c6ef0dce 0x2334475c6fb08c2 0x15c37786e7067a 0x6260c484ca919b) (w 0x3a421648ed8b4a 0xf0405f88a3112a 0x239c1fe84010796 0x1ab437283a70756))))))) (q (q (q (q (q (q (w 0x1bd41be86ef0dda 0x228e37883450b4e 0x864371819309b5 0x11cc2ae889109ce) (w 0x228c1cf836506ce 0x9a437686ad0dca 0x15c37a86f1068a 0xeb4094864e86cf)) (q (w 0x228e033864e89b7 0xff420284710762 0x136c1d1839f0846 0xd9c22084490d1e) (w 0xcf437883450dea 0x1ba437786e7119a 0x1bbc373833d11d2 0x1bbc373833d11d6))) (q (q (w 0x1834194436780ae 0x157c2398554919b 0x239e25587bd093a 0x15542ae825f0b11) (w 0x23ae1a2849c91d3 0x10142c848ef8956 0xe9c1d887b491e3 0x11ec24e48f388e2)) (q (w 0xca4306861f0c4a 0xd14473840b080e 0x14f437686ad0dca 0x1be4255837d099a) (w 0xd9c37486f10dea 0xca637786e7067a 0x1274251817d0979 0x37c45e86e282fb)))) (q (q (q (w 0x144c194436781d6 0x183603383a28653 0x21c42cf84a911d5 0x11cc19b86e70dde) (w 0x1ba419485730aaa 0x1ef437a48bd8de2 0x103c2c848e78de2 0x41437a866f0956)) (q (w 0x1ed437848f58a26 0xa8c28047b58dea 0xef4280c12b0cde 0x23de2388337113a) (w 0x1be419b88f50dd1 0xfd42af86f1117a 0x2312194c32907ee 0x231637886e9068a))) (q (q (w 0x144c2aa84730df2 0x16ea194c329117a 0x11742dd48bd88ae 0x23e62dd86fa91eb) (w 0x16ea47dc60d0c9d 0xd141cf48fd8fda 0xca628c832891ff 0x231628984731189)) (q (w 0x231437c88db10f1 0xca41df86ef0a9e 0x11c22a7c5130de2 0xca41f683ef1192) (w 0x11c420288d4918b 0x231419e838d0716 0xd1419486e70dde 0x15c27383650dd2))))) (q (q (q (q (w 0x231620288e6871b 0xe362a7838d0de1 0xfbc45b88df0df1 0x1b9c377833707da) (w 0x1bc42898329077e 0x21fc0a5884e9193 0x61c0b9484f8b12 0x213a0b9c2830512)) (q (w 0x169c28986af084e 0x153c2ab86ef1192 0xe9c1d888fa884f 0x11c420288ca8a9f) (w 0x5cc37084270a9e 0x3404e80a10146 0x232419e83db000e 0xca437386ef0d5e))) (q (q (w 0x1bc437483450dd6 0x3e42cb438d871a 0x2740b986e11082 0x1be41ed84ab000e) (w 0x23f447183f10aa6 0x1ba41c686fb0fda 0x15c37386ef0d5e 0x144c37a86f10652)) (q (w 0x3e606f842a80af 0x37c0b9c0670241 0x1bc41a2860c871b 0x11c41d8864f074e) (w 0xcf41a288d708a2 0x1bbc02b83d50dd2 0x1bc419483bf0dce 0xca6191847e80af)))) (q (q (q (w 0x91a213c13f08f9 0x124c2c04247827a 0xf6e19083da88fb 0x161a23fc4930b09) (w 0x4fc240454f8926 0xc7618e834c8903 0x6d2122c13d0489 0x4ec0dc41b58276)) (q (w 0x6de09d81b68373 0xf721a6c31f06f1 0x4e40ba43798642 0x92609e824882eb) (w 0x90a1eec4930b05 0x4f41204243827a 0x160624987e28483 0x6ea2c1c4930b11))) (q (q (w 0x124428641bb8276 0xdee18f837a8a1b 0x216a265c48f0995 0x124c42845858642) (w 0x162609f882e8b0f 0x692306c4931135 0x121c25c41a58266 0xdce18b83728973)) (q (w 0x12ea0d3c133034d 0x121c25e44bb890e 0x15be245856e897b 0x8ba2b6c48b0ad9) (w 0x4d4115422f826a 0x58e09881628457 0x13e227ec48909f9 0xc641e944f98912)))))) (q (q (q (q (q (w 0xf4618c83d087a7 0x59a0d1c1330345 0x4c40b241678262 0x11e609b847882cb) (w 0x11ea23bc13708ed 0x32445f447b826e 0x8b609a822c8d5f 0x2272152c6d90549)) (q (w 0x4cc41947e388be 0x20ce18b8894905f 0x2282299c46d0a65 0x208440348418632) (w 0x174e2e98002900f 0xa2eac5d50005 0x173400145cb8b96 0xe2e780028b9b))) (q (q (w 0x5022e7c5dd0281 0x17840a045dd8bbe 0x17862f181408bbf 0x18820a0c5e50281) (w 0x190c2f445e38c86 0x17a632185f08bcb 0x17722e5c6450b95 0x190431145dd8c8a)) (q (w 0x17b632085ec8be3 0x1732310c6410c55 0x19042ef45cd8c82 0x182e320860a8bbf) (w 0x1782001c6370005 0x187c30c45e18c6e 0x174e30f85d28c33 0x17da30fc61f1199)))) (q (q (q (w 0x181c2ea45f78c0e 0x4e609c80168bab 0x5a09fc13f002d 0x4ec00b412f825e) (w 0x4f609e80168277 0x5a0a1c143002d 0x1b2c00b46078d8e 0x18ae36b80168c47)) (q (w 0x5a31bc6d3002d 0x1b6c00b46418d1a 0x191636780168c87 0x54200bc64d002d) (w 0x3c0a840098012 0x4e0098150801f 0x11e20a8c6bb02a1 0xc6c23b44798636))) (q (q (w 0x11ee18d847a88ef 0x11da23cc48508f1 0x121423d4477890a 0x1936191842688f7) (w 0x1622240c48d0901 0xfc43064589891a 0x4fe191813e8c1b 0x181a097c6b9025d)) (q (w 0x1cec0a846078e72 0x188e39f862282a3 0x18da315c74b0c55 0x1a5c32046378e8e) (w 0x190e3a786428c83 0x5a322c7430c89 0xed429940178caa 0x102c203861e8a67))))) (q (q (q (q (w 0xa1614286e08d1b 0x10bc20181190749 0x1b1e05183da8d77 0x23fa02bc51900ad) (w 0x1b3e37486cb86d6 0x1bc41d386f30dd6 0x15541fa83f708e2 0x1b4e02b86e7084e)) (q (w 0x1ba402b86cb0de5 0xfb423883a70de2 0x1bbc19e86d307de 0x1b2a369c6eb0dce) (w 0x38417546d7874e 0x1b9c213855485d7 0xc242c946db80ae 0x213e29685b10e77))) (q (q (w 0x1b4c1ea844f112d 0x15c37386ef067a 0x3c004813c8da7 0x19bc075888e90a3) (w 0xbae175868f024e 0x10ba42dc0b104e9 0xc3a43fc0eb06d6 0x1b1c2ab489585c2)) (q (w 0x15c37384270d8f 0x1b6e36d86d3066e 0x110444dc36b0851 0xebc47986f4913b) (w 0x1bbc474846108e2 0x1f0a450c6f9066e 0x109c45048bf86ae 0x15c36986f10dce)))) (q (q (q (w 0x23261d7851e9143 0xc4a465c3af11cd 0x7ec18848cd8546 0x1644254853b11ab) (w 0x231428385c105b6 0x1bbc47484611196 0x1b4c19b86e7084e 0x101437c855f00ae)) (q (w 0x1f0a450c6db1142 0x16ca462c4b10966 0x118c34788cb85ea 0x15c437d855f0882) (w 0x235e36986db1142 0x235c23883a70d9d 0x15c37986eb0de2 0xdc427984d28d9f))) (q (q (w 0xd0c30f88410282 0x5ec14781610936 0x9d413c84010782 0x8ec37080b507fe) (w 0x1ba433782eb0dc6 0x86436784050836 0x1ab437286ed0aba 0xdf437886e7084e)) (q (w 0x15c37986eb0da6 0x1b6c45085710df6 0xbae02881b6851f 0xd0e00680a11059) (w 0xf6a24dc8c908e1 0xa3c2a983370686 0x1b3e36980570db6 0x1b3c37183bf10fd)))))))) (q (q (q (q (q (q (q (w 0xa3c02b86f30dd6 0x1b3e2e98600851f 0x170416581110201 0x157404f86ef11d2) (w 0x1ba4447866e8223 0xe2c23881110836 0x10d406c8377071e 0xcdc373842710de)) (q (w 0x374161411188a2 0x1ed2450c2e10db7 0x11c41d383b1075e 0x232620288d88f6b) (w 0x1ba41df84510f6a 0x1b4c14781110de2 0x126a3dac0570df2 0x2cc1ff449b88a2))) (q (q (w 0x101420d866f11af 0x1ba43da849b11b7 0xa3c02b8111077e 0x37c46341118da6) (w 0x126e1f7888a851f 0x1b4e2ab83f10ab9 0x1ed644f85150de9 0x1bac23986fb06d6)) (q (w 0x113c22e849b0de6 0x237e07681a29117 0x13a447a87b50df5 0x1ed61b5847309a6) (w 0x1be4088851511ed 0xfd42bb88e78ae6 0x1bcc44b86eb0f6a 0x1b9c377833d1116)))) (q (q (q (w 0x1bd23dac0570222 0x239a479c6f3113e 0x15542bb888b07ea 0x1bbc19e81110f6a) (w 0x171a3dac0570dce 0x187c3fb85f511be 0xd1c1a081c50712 0x1364214842f0082)) (q (w 0x1bb41d0839f09a6 0x1fde1b586ad0dca 0x16fc46fc1db0a19 0x174a47ac8f511cf) (w 0x18941a3803f01ca 0x11e41d0839f085e 0xdac35686e50fee 0xf7c24a86f30a7a))) (q (q (w 0x222c23883a70dd2 0xefc1ea83ed0dd6 0x1b9c377833d0f6a 0x14ba3dac0570222) (w 0xbcc2eb47f78f5a 0x1eb440b83109117 0xd1c1a0860891ef 0x23fe254852a91f7)) (q (w 0x1a3c480c449114d 0xeec45183a09207 0x83429748a3874e 0x241e03383a0920b) (w 0x22d2484c4db0d1d 0x4a4337864f0166 0x2404347890b824e 0x243602b86f30dd2))))) (q (q (q (q (w 0x1b403983ab1081 0x24460bf822c921f 0x186a489c1fb0625 0x2430149158baa) (w 0x241a48bc00f0026 0xe9c1d8864f06d6 0x241e23086f308e2 0xbb417882a11061)) (q (w 0xc4c00e805f0172 0x218c090811f0622 0x193c06f85151233 0x107c093812b0d1e) (w 0x1b9437686f9120e 0x15c19b81110d5a 0x243437d86e90f6a 0x2cc1b3811e920f))) (q (q (w 0xe4c238841b0cde 0x241c2b888e30b7e 0x243437d84610dd2 0xeb41d049078f6a) (w 0x6643e1490d80ce 0x247606f888e9237 0x47248fc28b1075 0x19c0b888850152)) (q (w 0x248606c80ff0c06 0x23412684b70459 0xffc2ca859104da 0x248446986e09247) (w 0xc342c789229243 0x17042af82db0586 0x13ac27786fb11fa 0x2484371852f0a62)))) (q (q (q (w 0x1bb437786e70f5a 0x44402b86f30a7a 0x1ed448386eb08a2 0xf6437480d90c9e) (w 0x10d421d86f5077e 0xec41c58393075e 0x241c3758451074e 0xc42490c6f90f6a)) (q (w 0x205c28a892390c6 0x10ec1c785c0924b 0x246449180d905b6 0x193c492851508a2) (w 0x107c093812b0d1e 0x1ab437286ed0dd2 0x11c437c83370222 0x241c375892108a2))) (q (q (w 0x218c43441118f6a 0xe9c1d883af0dea 0x10e2431c6fb0de6 0x223c1ff80d9077e) (w 0x11c420289198166 0x11c420d866f08a2 0x223a431c45110c6 0x106c337892181b2)) (q (w 0xe3c1c9843b08e2 0x444374886311c6 0x15c48386eb08a2 0xd241d140578f6a) (w 0xf3c419406380c6 0x144c36b86f28223 0x19ba1c9c6f10dd2 0xf2407c46d7923a)))))) (q (q (q (q (q (w 0x117c34784410dd2 0x1bbc19e844f0dd6 0x3e602b86f70dce 0x19bc3dac40f11ad) (w 0x4ac36b4863824e 0x102c1fe46d7877a 0x2e405f839d1066 0x235e217811f0242)) (q (w 0x1bb4431868f01be 0x1bbc19e83df0d5a 0x1bdc1e486f90dce 0xfc42df490780ae) (w 0x2496054811e923b 0x1ba2493c2db0621 0x8643ec4907920e 0x1bec41d85be8fb3))) (q (q (w 0x24ae15188929253 0x482496c5610a8d 0x24ac494492f81be 0x1bc2494c66f0546) (w 0x20433749318a32 0x24643374081881e 0x1ba404083bd0256 0x1bac37c80f908e2)) (q (w 0x3640b94081920e 0x10ec1b288a29233 0x11c41dd864f1232 0x241c375808101f2) (w 0x228e49084388103 0xfb420a86e90cde 0xcf448386eb0102 0x20607c86e70dde)))) (q (q (q (w 0x1f0a20ac4e911f1 0xef247cc4f709ea 0xe4a483c4710a26 0x104c23883bd0a2a) (w 0xe4e37386ef067a 0xef444b853711c1 0x24862098471120e 0x4a434786d70dd1)) (q (w 0x3e423889070a26 0x1b9c377833d0826 0x226236bc6eb0102 0x4a448149078516) (w 0xe4e04080f90726 0x16ec2df853911bd 0x11c41c986fb0afa 0xcf4040841301f2))) (q (q (w 0x1b5c37986e70dde 0x239c2dd43938dd6 0x228a36bc57d0a73 0x144c28c866f116e) (w 0x104c1c986e9020a 0x1bbc19e80f90102 0x226420a41058dce 0x4a437a868f0a56)) (q (w 0x11c41d389210a6e 0x12a42d1828b01f2 0xcf404084130b3e 0x225c1f886e70dde) (w 0xcf407c8393020a 0x16ea040c6e70dde 0xb8c18840f98afa 0x37c224842a820b))))) (q (q (q (q (w 0x1eb4466866e8727 0x11142154415824e 0x11fa222c0df11ae 0x111434748a384ce) (w 0x1ba445bc3c910c6 0x1bdc37c86ad0dda 0x1052466c6eb00ae 0x36440244158252)) (q (w 0x16ec45185c091af 0x237e37789169147 0x239e1b5847509a5 0x170423384690679) (w 0x1b9c06f83670d1e 0x175c31a43678dde 0x11a61f9888888cf 0x222606c80e11165))) (q (q (w 0x16ba234c4691145 0x18cc27c490389d6 0x245e2bc855689f3 0x24861c28381073d) (w 0xe7c021801d0ba9 0xe3c1bd49338746 0x24de136822a926b 0xdca49cc3bf0aa9)) (q (w 0x24ee1d1839f0086 0xe061c4838109a5 0x18ba310c6210c65 0xbfc0db493d8bae) (w 0x99c2c1493f85b2 0x250e12e82449283 0x155a4a2c2d905aa 0xb522bcc579046e)))) (q (q (q (w 0x25260d9894781ee 0x252e21d80a106f1 0xcdc228837510da 0x1064495866e90db) (w 0x1b9c4408471080a 0x24ae19986f90dde 0x2332431c3bf10c5 0x14ea4a6c08110da)) (q (w 0xc240fd85b109d2 0x49c254868f1022 0x101420f85910b2a 0xcdc37c856108e2) (w 0x226a4a7c081075e 0x114437589518792 0x2534379894f0882 0x253637b86e90102))) (q (q (w 0x24a2495c92b0ded 0x1be423884050832 0x11544724929876a 0x15844958441129f) (w 0x1bec4a686f90dee 0x226c22089289257 0x1bcc49586eb0792 0x2534199847d0a26)) (q (w 0x11f637b86e90df6 0x1bc2494c0bf1065 0x225c28a83bf11b2 0x1b9c23884050a26) (w 0x24ae02b83b50662 0x205c44c858d0b65 0xd1447483bf07fa 0x144c28a86f1084e))))))) (q (q (q (q (q (q (w 0x24ac22084550d1e 0x1bec37c86ef0dce 0x11f402b83330dd2 0x205c43188e89257) (w 0x19bc151830f084e 0x1b9c23884190a2a 0xccc37486f90dde 0x11aa431c057076a)) (q (w 0x24ac28988631216 0x15c19983310dd2 0x28c1a1447d88fa 0x1eb4408434386f2) (w 0x218e093812b0d1e 0x1bd420a850111ed 0x14aa23ec6f908fa 0x202280c3a909ea))) (q (q (w 0x23de23883b5075e 0x48a485c3650875 0x252c21a492b8152 0x228c4a6c38f1297) (w 0x228a4a9c33708fa 0x149418949558a0e 0x2044a988cc92af 0xe9c1db87f6919b)) (q (w 0x13a447b84710dea 0x2334199847d1146 0x25661bd843a92a7 0x225c1bc800d0142) (w 0x157c16d888c92b7 0xa8c2ca830f12bb 0x1064337847d0df2 0x23344a9895f880a)))) (q (q (q (w 0x233445b86ea919b 0x1bdc35686ed0dd2 0xf2422248b78df2 0x233637c86ad0dda) (w 0x254e1d6820d0a61 0x1a3c37588cd0dd1 0x11f445b846508a6 0x8ec14048b78dee)) (q (w 0x1654425830e919b 0x11f437c82a31097 0x23dc20c866f080a 0x248a4b0c8b700ae) (w 0x1fdc27485c105b6 0x11f423883a7076e 0x258437a88b700ae 0x1fde45b805712be))) (q (q (w 0x223c0b988c10cdd 0x1a3c3fb86eb01be 0x1be44b086f5082a 0x24a421644158dd2) (w 0x37c1e083cb023e 0x1be435686ed088a 0x11943478441069e 0x15c20a84530dd6)) (q (w 0xf06374847d116e 0x69220ac28b061d 0x91a222c5df0be6 0x96e144828704b6) (w 0x11f61e680b90805 0xfce1f983910f61 0x17ce19984c510e5 0xc3a37cc4c110e5))))) (q (q (q (q (w 0xaa42d047b185c6 0x174c2f747f78afe 0x18b40be48b782c6 0x141417f85c09183) (w 0x15fc17d85be9247 0xb5404f82449253 0x14ac37a495f85a2 0xca24b0c4a9098a)) (q (w 0xd8443949638a32 0x21b404049658666 0x1bac23886ef12ca 0xd944a549678782) (w 0xd14040839f0666 0x21ca436c6e910da 0x2594040833711fe 0xf0423883a70dde))) (q (q (w 0x1bec4b386f309d6 0x16d247fc8f70dea 0x259617a88110a4e 0x1b403985d50c25) (w 0xd1423e83a31276 0x1bd428089650dd2 0x1b9443985f30952 0x1a3c22086fb0d5a)) (q (w 0x1be437886f708aa 0x23fc22784510102 0x133437783c10dd6 0x173c2f481a28df3) (w 0x2594275896092cf 0x1bcc43985f30dea 0x115434784410df6 0x23fc22784510102)))) (q (q (q (w 0x1be437783c10dd6 0xe9c43689308be7 0x1bac2f9845308e2 0xcdc1c5894a8df3) (w 0x1bac2f9845308e2 0x204199895a90db 0x17cc22986f910da 0x21ba2f9c6eb0dce)) (q (w 0x47c1ff80d9077e 0x19bc20280b30df3 0x1b9c37788710836 0xf042f986e90dd6) (w 0x21b6133854e8be7 0x23fe28283030b81 0x2024b0c2ad0b49 0x24ca4b2c333066e))) (q (q (w 0x187c1a08403011a 0x22da499c6250c4e 0x5e4011827106da 0x100c250839f011a) (w 0x152c4998477068a 0x14c429585a90a8e 0x110c224868f09b6 0xf2435686e50dda)) (q (w 0x102433744db8a02 0x1bb41d5860f10c6 0x4641d144098dca 0x22c01185d50812) (w 0xd141fe84030942 0x10a402385190de2 0x12a428084db0856 0x1bbc28988730dea)))))) (q (q (q (q (q (w 0xf0426686ad0dca 0x1bdc1e486fb12ca 0x1b82204c6e90be6 0xaa426dc66f016a) (w 0x16a62bf85a30562 0x141404084c911bd 0x9c414248638a06 0x157c2cd854b0432)) (q (w 0x139a142c1530152 0x237c21487e506ca 0xa142dd818d0882 0x12841e485a910c6) (w 0xacc26d42858952 0xd9421744db855a 0x1a3c37184e701c2 0x170447f8923039e))) (q (q (w 0x222434748638a0a 0x110423285b90856 0x86426d88df10c6 0x167c2d2855f0a96) (w 0x100c14283c90b52 0x14643788329068a 0xf0437b85f30792 0x2422142c6e90812)) (q (w 0x14fc2d743298892 0x23cc29583291136 0x13ac2f9836b0dee 0x12fc14286f30dea) (w 0xf0437788730952 0x1ba2194c6fb12ca 0x12a44414409868a 0x1bc423a8409093a)))) (q (q (q (w 0xa1437986f70652 0x1ee2194c9650782 0x24a437486e30b52 0x10ba26dc50b11be) (w 0xdac37b83c906ce 0xca42f982850de6 0x17cc1e084db0dd2 0x1bbc19487ed0102)) (q (w 0xf0426184c10dce 0xb6c15c88b286cf 0x152c06c8219061e 0x167c2af83c9085e) (w 0xd9c37b85a50516 0xa1437985f306d6 0x13f21b3c6e90782 0x148c0e2817d0c42))) (q (q (w 0x134c26c8359070e 0x11d4204839f093a 0xca42d383670de2 0x1bb414286f306d6) (w 0x1bdc2f983c10b16 0x4461e2811082fb 0x236a142c3c911b1 0x5f41e086e90792)) (q (w 0xa0a0bec5f30dee 0xf642ae4329882a 0x102610a853a86cf 0x47a20ac1db0b7d) (w 0xe3c21a44db8162 0xe4419e4523872a 0x17ce11d82d28b53 0x1bcc21389391135))))) (q (q (q (q (w 0x1886177830e884f 0x205a377c3451261 0x16f23d6c7ad024a 0x1b1c2aa48178a12) (w 0xd1424e84730d8f 0x12a44b284210dd2 0x5f402b84c10de2 0x226434744738782)) (q (w 0x1bac238845510c7 0xa2c1b086fb08e6 0x5f402b84170b46 0x4a423544738782) (w 0x10ac04585d288d7 0x11ec42086250806 0x128424e836d003e 0x1ba41a2839f0746))) (q (q (w 0x1bb429584f509d6 0xd3c29e86ad0dca 0x130437884a90df6 0x21ce1e0817d00ae) (w 0xeb4327846b08e1 0xcc44b2842110e6 0x5f402b8361082e 0x253c238446b8782)) (q (w 0x11cc2af846b0dd6 0x15c1b086fb082e 0x174a235c3c102fa 0x21043128403015a) (w 0x1eb400f847b0cde 0x1bb429884a1093a 0x255c1a786ad0dca 0x1bbc1cf83a306da)))) (q (q (q (w 0x1bcc28c86f10dd2 0x16bc2d984f509d6 0x157c37d853d0dd6 0x11ac2d2828b0b3e) (w 0xf040be8057082e 0x93c05d8274815b 0x7c2ef81630baa 0x11ec24e84a3095e)) (q (w 0x14642f885ed0de2 0x24ec02186110c26 0x1ba4377839f0746 0x13d427b84eb0de6) (w 0x2b421085af0b66 0x14f435686e50dda 0xa2c2cf855f0df6 0x15c20b846b0b4a))) (q (q (w 0x2392056c3c102fa 0x2b41d6864f0252 0x11ac2cf855f0df6 0xf040be8057082e) (w 0x8ec42d86e0815b 0xb8c37182d30432 0x44c08a866f0b66 0x23dc431817d024e)) (q (w 0x167c2d2855f0516 0x105c05686f5098a 0x1bec1e0817d00ae 0x11c41db88ae815b) (w 0x15c20b88f68227 0x1694145811286db 0xdb437a847106c2 0x15c20b80ad0882))))))))) (q (q (q (q (q (q (q (q (w 0x173a056c3c102fa 0xbb40bc847b0bc6 0xc4c250849d05e2 0x1bb43748345061e) (w 0xa2c254853d0d5a 0x1a3c26086f10b46 0x167c1b0847108ca 0x5f402b84170ae2)) (q (w 0x109c26680ad0782 0x1b9c23884530dd6 0x15c42cf84c106c2 0x5f402b8417015a) (w 0xd8423884410782 0x105c05685710b3e 0x15e1e0817d00ae 0x17e2056c0d90241))) (q (q (w 0x21e2089c20f0bba 0xcf20bec3330afa 0xd842cf436d8dae 0x1fd407c833c8783) (w 0x81c10585d681f3 0x12cc0ac849e882f 0x11ae126822c884f 0x11ce30f863d0ad9)) (q (w 0xb622f6c5730aa9 0x17fc11545f1847e 0x184e19b89548bf3 0xffa31ec3370a19) (w 0x11444a5464f8792 0x15fc2d1466f90e2 0x16ec1f9859e8d5b 0x1b5e0eb85bc87e7)))) (q (q (q (w 0x4e2370c3f50a9d 0x69a371c02f013a 0xb52373c5cf0bd2 0x64c0f646ed835e) (w 0x1bc617083108ddf 0xb62379c2a30e25 0x12dc47c46fb8362 0x39c2ea47ad896a)) (q (w 0xa74310485b81c6 0xc3c12a85b290c7 0x7fc2e7487385de 0x3a42e9488983fa) (w 0x117c19e48af81ca 0x13f222fc47108c6 0xa6c1874463870e 0x7fc0a048b385ba))) (q (q (w 0x97416c48b783fa 0x3c35948db85aa 0x1c2400487090026 0x239611f82d291bf) (w 0x23ce0ea81d70b81 0x15d611b85750aad 0x23de16a809f05a1 0x9123fac7f50871)) (q (w 0xa5418748ff84be 0x24a612e83069213 0x9fc16c493183aa 0x24e604d813c9267) (w 0x10fc21d83ef0b51 0x155412f82408b53 0x704418493b8aba 0x25560d78944929f))))) (q (q (q (q (w 0x20c24abc20d0209 0x14b20abc15f02ae 0x1e224b2c5a50952 0x89413949699042) (w 0xc6c242883092d7 0x16e62dc886c92db 0xb4a436c5710aa9 0x103c3e0493f927e)) (q (w 0x25be1f783788f83 0xccc22b891d0fe9 0xb9c160445790c2 0x142c2e042e78436) (w 0x25c623a876c923b 0x22c24b9c4750a91 0xd141d149758ae2 0x25e61d6853092ef))) (q (q (w 0x7ba4bdc0770245 0x174090497d82ba 0x1c9c06e86a492ff 0x260e17182c09303) (w 0x68e0d185d30be9 0x1e1400780090c55 0x7e428e8174930b 0x16f41fb847e82eb)) (q (w 0x32414449878b82 0x1b4c2c0498982da 0x2842ac45818aae 0x263617f895e9317) (w 0x11fa4c7c3ef07b5 0x145c286485f90be 0x16fc2de81b7072a 0x10542dd49918fca)))) (q (q (q (w 0xf7642f83dc882b 0x155a42fc1390511 0xdac1cf49938b12 0x265e1b583a0932b) (w 0x266621f886f06f5 0x266e28985150c99 0x1c2a4cec5710b79 0xe54286499f88ea)) (q (w 0x262e4c588e49343 0x26862de89a10b7d 0xec61d883b70679 0x16842d183630311) (w 0xfd419988ec8313 0x22fa1fac1890a9e 0x71c0bf8253070a 0x14b42d885af0a56))) (q (q (w 0x23b6255852c917f 0x24de126808d126d 0x17024d1c4c50a75 0x14c08049a58fda) (w 0x269e44084708203 0xcf24d4c36b0859 0x3ec21c49ab8772 0x26be275852a935b)) (q (w 0x128a4d8c19d09a9 0x38421649b388ea 0x1cac2078672936b 0x154c0518246936f) (w 0xcdc1de49b984be 0xdac3cf49bb8666 0xa0404d8246937b 0xe5c02c49bf850e)))))) (q (q (q (q (q (w 0xb540d7893880b3 0xc8c240439785a6 0x162619185888903 0x16e2371c3210dc5) (w 0x124428745b987ee 0x22f62bb88bc8a1f 0x25b2428c01310a1 0x1fbc44b496d826e)) (q (w 0x206e40d88e89383 0x11ca0bec33b02f9 0x21842d444738916 0x68e09981a28b53) (w 0x62222bc33b08ad 0x122447c41899042 0x1eb624387ac91d3 0x23120abc13102ad))) (q (q (w 0x1fbc4ad48c5890e 0x19be209866e91f3 0x3360668007019d 0x262a067c15110a1) (w 0x344aa4851847e 0x256e0e9850c92ab 0x160e36985830aad 0x12824c5c475093d)) (q (w 0x1c40e44a1868a 0xd143cb4247848e 0xae01582869387 0xa1c4e2c16f0311) (w 0x1e5c25587aa938f 0x272e2f581629393 0xa0a25dc93d0975 0x1e9a49ec5a104be)))) (q (q (q (w 0x1e724e6c7930956 0x190a4e7c78f0956 0x1e24004800f0026 0x274e1b584d893a3) (w 0xb4a4eac27b05a1 0x8ec2c042eb85d6 0x275e28485c08b03 0x205a4ecc3c90a8d)) (q (w 0x14ea1eec50907ba 0x114c2e043af875e 0x27564ea81f893b7 0x240078013027d) (w 0x8c406749dd891a 0x2786009813893bf 0x19921f8c3f10a9d 0x15843d049e3875a))) (q (q (w 0x7044b349e58f4a 0x18162f0860493cf 0x40a4f4c5610e25 0x14e47b82d500a6) (w 0x15724f5c4ab0b25 0xbf416a49ed8142 0x139a4f7c2d913be 0x26416c44e792c6)) (q (w 0x2334017828292c7 0x277c14149f18476 0xf6a017c02f02d6 0x18f423f49f38862) (w 0x14a31ec9a1130e 0xb401540538866 0xd841af85a48057 0x8ec118854e805b))))) (q (q (q (q (w 0x18f40eb898686bf 0x153e2ee89ca8867 0x16922d9c55f0b65 0x1642370c5a10dc2) (w 0x27d647487ad0816 0xb4a4fbc22504e9 0x19c3e549f985f6 0x27f60d488f693f7)) (q (w 0x27fe00980090275 0x1f2c500c0dd0d35 0x11d44754a038242 0x28162b885a091d7) (w 0x2802503c4750ed5 0x11b42dd4a0181d6 0x15f4440446d8b3e 0x11b629d846d0926))) (q (q (w 0x19da504c51700ad 0x1a4a505c0c10162 0x2cc38d4a0d81be 0x2cc3814a0f8ce6) (w 0x5a508ca0b0ce2 0x243114017801e 0x284e3bc800f0026 0x1e524c2c0131309)) (q (w 0x1f2a50ac71302ba 0x1dc1d24a1780ca 0x9da50dc3451433 0x1044a74a1d8182) (w 0x136a50fc1ef03d6 0x80c1884a2181ba 0x289611182789447 0x167a513c06b0ba5)))) (q (q (q (w 0x1e3a514c493091e 0xe8c1d0834506d6 0xc84197881a9457 0x138c0db481b8646) (w 0x19409044e38b12 0x28be082871a945b 0x19da445c2ef1115 0x4ac33b4a31824e)) (q (w 0x18fa51ac2a31467 0x28de12a856d082e 0x195a51cc53d137d 0x7c0b34a3b824a) (w 0x195a51ec1eb03da 0x8c0b24a3f8252 0x290e0b486be9483 0x28f62e785e51479))) (q (q (w 0xc3a522c0e70b8d 0x106c2d14a478fe6 0x13e62ef84f89493 0x1d722efc4eb09a9) (w 0x145c3af4a4b8a36 0x157c2d884eb149b 0x1334171864d0aae 0x29460958656949f)) (q (w 0x202c2758965041a 0xa5433b841b0b4a 0x12543d8828b0fe6 0x293e5258703149e) (w 0x17842b3861707a1 0x38c07585490a9a 0xb8c4c182c30332 0x9e400f81228c2f))))))) (q (q (q (q (q (q (w 0x664071896d017a 0x260c16186170342 0x89417186bd0eae 0x1d843d88293051a) (w 0x1c6c3818a4b149e 0x1d5407582c28c2f 0x157436983da9497 0x293e0a9827887b7)) (q (w 0x174529c15303f1 0x19da52bc27914ab 0x296e3818a599212 0x171a52ec2e30585) (w 0x1840914a5f817a 0xa342e785c7017a 0x4141878209040a 0x297407180e705c6))) (q (q (w 0x1d5c39781250cae 0x185c10c87030d7a 0xb8c52d4a618e36 0x297606e8a5c94c7) (w 0x8645318a610d32 0x291a30bc71b0c2e 0xb8430b87650ae2 0x264a530c71b0d32)) (q (w 0x29860938a610e62 0xc2a531c20d0621 0xae413a430b85b6 0xa5452d8a65823e) (w 0x299e33b8a110e06 0x15ba530c71b14c2 0x17942e743e587ca 0x11d428e875a94d3)))) (q (q (q (w 0x1d8411286da94d7 0x1a62536c2e10e06 0x1d8411281271142 0x29be38d870314c2) (w 0x49c538c6db0d31 0x29ce53782190e36 0x45c2e2812500b1 0x27c04b814b04be)) (q (w 0x90e1248243001a 0x49402cc1dd00b1 0x3404f8097022e 0x17042a889b91276) (w 0xb8434c82430b7e 0x1c6c5378a7305b6 0x1d820eec6170eca 0x1c6c10c822514c2))) (q (q (w 0x4a402c42438e06 0x3404f8097022e 0x17042a889b91276 0xb6c3b28a610b7e) (w 0x77452d82e10d32 0x1d8202cc71b0c2e 0x284414a805913ee 0x1c0c38d81dd0cee)) (q (w 0x25e2328a7080b3 0xb8408bc4650d31 0x1c6c1218059012e 0x1fca02cc6170eca) (w 0x16fa04bc28b0ff6 0x2f409141dd8ae2 0x92603b81ec8487 0x29422a8c2030209))))) (q (q (q (q (w 0x17160828a670402 0x1d922e4c4e90b91 0x16438d86e90b8a 0x128c1aa84bc8b8b) (w 0x46413c4617893e 0x5544b647fb83e2 0x38c522496d82b6 0x554522c5cf1373)) (q (w 0xb9c3fd82e902b6 0x297a174c2c70582 0x6741604a5b816e 0x15241f2854c94bf) (w 0x178c31f847707cb 0x1522530c5cf0bae 0x18940a084770aca 0xcdc24d836c8c4b))) (q (q (w 0x1c45134a678666 0x6560ca81ea944f 0x1d7a120c0a30481 0x29c61018a6f8a26) (w 0x289a539c75d061a 0x22dc42186bd0e5e 0x88c539819d061a 0x9cc35e87570436)) (q (w 0x80451f421b82ba 0x57415b8a7383d6 0x1f7c10d82e10d32 0x14643ad421b82ba) (w 0x1ba43b187f30436 0x29d638d870300b2 0x173c2f184791361 0x29d43ae8a7302aa)))) (q (q (q (w 0x89415b85c109d2 0x1fcc10d86bd0eae 0x1c0c02c86e90ec6 0x119416e82df05b6) (w 0x1c6c52382e10d32 0x49c508421b8b8a 0x86c38185e384ea 0x1fcc52382e10d32)) (q (w 0x804186421b8e36 0x195c0958a58948f 0x772523c703148e 0x45e16d82e1022e) (w 0x25c33b4a47948e 0x25e5238703052a 0x1a62523ca1104e9 0x89418782e10bc6))) (q (q (w 0x29b434c45e38e06 0x178c14a8677024e 0x1c0c38d80970ec2 0x86c2e280590dd2) (w 0x146424084a680b3 0xaa415686be812f 0x171609286768437 0x14ea1d9c3b31355)) (q (w 0x1afa2e4c5a10b92 0x11aa10ac217042a 0x85e16282c10122 0x177a2f1c5510dd1) (w 0x97c1fa49ab88ea 0x11d42a641898312 0x290e52189be87eb 0x168a52cc55f0f79)))))) (q (q (q (q (q (w 0x1fdc2bf84cb06c6 0x15fc12e89a08fef 0x8cc48b425d8296 0x85e10b830e922f) (w 0x13f2536c0650cad 0xe0c27e446788ce 0xe0c31a84fc94e7 0x26c64d884d90bae)) (q (w 0x169253ac57f1341 0x107615784c1083a 0x19da53bc47509b1 0x1f6c15180691476) (w 0x26e251dc71b0626 0x7c409081230046 0x185a53cc88900ee 0x29f62eb8a7b8c5e))) (q (q (w 0x28d61878a350cad 0x28fa53fc0770f95 0x28bc3b24a17942e 0xa8c5188698945f) (w 0x28c6188831305c2 0xd9a51fca27116d 0x29c45184367847a 0xb8450b86989463)) (q (w 0x21c410d8806942f 0x1cc43ac85070a12 0x12ac39d88ec9503 0x21661b588588e77) (w 0x1cc43ac8a670d8d 0x86c5214a678ae2 0x2a4194421b80b2 0x292c194c11f0432)))) (q (q (q (w 0x1d5407582e300b2 0x11044854a438e36 0xb1442280d914ee 0x6740ff81fd042e) (w 0x1ba43ad875d020a 0x1d5c28b85150a26 0x1c6c171805904d2 0x83451a42178ec6)) (q (w 0x85c3af8105146b 0x290c3b1871b05c6 0x290c3b242178eca 0x292e05482869487) (w 0x131c28882190581 0xeec187828b0b92 0x9240fd82010cae 0x144c374875d033a))) (q (q (w 0xb8c02c85170a2a 0x172638d8765042e 0x11322f1c51b0bc5 0x12a430e88ab0a02) (w 0x271c2d084170152 0x16c41f5855f04aa 0xa2c27582e310ce 0x16435e8757061e)) (q (w 0x178c3ae842105c6 0x80c37487650e36 0x1d7c51782171486 0x28ec34c42178b92) (w 0x16863ae86f10a03 0x1c6c28b85130dd2 0x11942e045c98ec6 0x1a644e3c4e90bc7))))) (q (q (q (q (w 0xc44378852d05b6 0x1d8c28e875b0956 0x28c65188762945f 0x11942e084e910b1) (w 0x288c16d82e10d32 0x28bc3748a310eba 0x1d5410b85c90ebe 0x271c26945c98e36)) (q (w 0xc4437882db0d32 0x1d743b0836b14d6 0x145c2c4851b14ce 0x285c18848598eaa) (w 0x1c6c2e488590dd2 0x28d42e4c755042e 0x164c232885290b3 0xb6c17083090d32))) (q (q (w 0x1d7c3ad84ab10b2 0x1c6c10b85170a3a 0x1ba2429c7630b92 0x1d54429885994fe) (w 0x295424f48538e36 0x134c29385250742 0xdac5358a770326 0x299c3ad875d0ec2)) (q (w 0x162428e851b0ebe 0x21640fd87550a2e 0x1c6c3aa85c910a6 0x21744764527842e) (w 0x1d7c3ad831105b6 0x17263b185170a3a 0x1d8c38d85130b41 0x172451886e88b43)))) (q (q (q (w 0x288c170850090a7 0x16843af88530eba 0x114c38d85c90dd2 0x14063b182170a4e) (w 0xa8c187895d0b25 0x12ac32b812b0cee 0x14743af875b041a 0x29e22d0c7630a2e)) (q (w 0x67409586771166 0x29c4100875d0cae 0x1cbc28085a10dd2 0x149c38d86bd0eae) (w 0x142c10d4501842e 0x17042be857f11f2 0xc4416d8117111a 0x1404229871b0a36))) (q (q (w 0x252a10dc2170a4e 0x22342e0857d09ba 0xc4422982db022e 0x85c29385010e36) (w 0x1d7403b87da822f 0x1c6c10d86e9022e 0x14dc2cc8470822f 0x1cc4540846d0b76)) (q (w 0x16419486da8437 0x1a6438d80dd05c2 0x1d7c10686570252 0x140408b81fb0436) (w 0x85c02c852708a6 0x85e10087b6822f 0x20e210dc2970d21 0x1b3c11743298792)))))))) (q (q (q (q (q (q (q (w 0x1376100884888db 0x27ba280c1af128d 0x3c42f450b81ee 0x277c0a880130012) (w 0x15fe46b82748a4f 0xb4c16c81cf060d 0x17342ed80f08b43 0x172603b88d081e3)) (q (w 0x176e46f84c70e1d 0x1b3e18a83190805 0x11b609a809108d9 0xc4a36dc97b00ad) (w 0x181417b47b78412 0x18161e4842a85ef 0x3c23edc28d0b9d 0x1692429c06d00e6))) (q (q (w 0x80418848598992 0x16e62dc85a290bb 0x19c242fc07703e1 0x244a379c83d0de6) (w 0x2cc4bd49478516 0x54400789fe92bb 0x27fe2b886c6938f 0x285e009800f0205)) (q (w 0xa0c15582a70a4d 0xbae17582d08a4f 0x275a4c2c7851309 0xa5c32849d785fe) (w 0xa5c1874a2f8cce 0x15427089349463 0x138609c828080ab 0xe8a49ac0a912f5)))) (q (q (q (w 0x37c3b74a3580ee 0x23dc0814a3b8d4a 0xbb41874a4385aa 0x149e4ef852694ab) (w 0xc3a533c28b0b49 0x8641614a6b94ca 0xb1e0ce82c694e3 0x164253bc0dd0241)) (q (w 0xa1a53cc48b090e 0x7b2540c1530516 0x2a0418942bb8576 0xe9c1d04a8183de) (w 0x1d5406087049507 0x2a1e0728608950b 0x2a2600280070205 0x2a2e00789df13f1))) (q (q (w 0x5e0048013002d 0x1382546c0eb0df9 0x20fc3ce44e1827a 0x2a3e0488a26907f) (w 0x11ca062c5d90189 0x80c424447386b2 0x22242f281668bb3 0xd7e1af85a29523)) (q (w 0x128a250c15d0941 0x1042e94a93868a 0x86e10d86a8952b 0x237e46f829713a1) (w 0x18da4e8c45b0b81 0x4e00780090026 0x1b443bf87450f85 0x3b407785d28f87))))) (q (q (q (q (w 0xd94220843c81db 0x2a5e1e1860881df 0xdc60748371085d 0x262a54cc1cd138d) (w 0x1dc4974a9b82ba 0x24361b5890c953b 0x1c8c39389eb0e55 0x99e1338556953f)) (q (w 0x2a86393819d0f31 0x2a8e32980dd0c91 0x1e42009c7810025 0x197400b4aa5868a) (w 0x197605988aa802f 0x195a553c95d0cd5 0x33c4014aa9945a 0x1cb407587749557))) (q (q (w 0x1e9444987a0955b 0x2ac606c88ac955f 0x2782557caaf0f45 0x3e00781510012) (w 0x165a36bc6d71341 0x37c38e49e18956 0x91c4df4ab38d26 0x27944b942478a22)) (q (w 0x1a6a288c7a10f32 0x24f24dfc8ab0f72 0x26c3dd493d8552 0x1eee22e88f48137) (w 0xf7225dc4870975 0x4cc4b343dd8296 0x259e09989e691eb 0x119a27cc48909f1)))) (q (q (q (w 0x4d443e44678912 0x14e02982d490fb 0x1eea0c4c8210311 0x14443c847bb8aee) (w 0xcdc4ac45118f46 0xfbe4cc837907de 0x15524acc4530d8d 0xd3427349e78642)) (q (w 0x1c6e4db871a869b 0x2ad62cb88931391 0x193c55bc3450ed5 0x13ac4764ab98802) (w 0x2af61d689769577 0x1daa367c6cf0e5d 0x1fc255fc6a101c2 0x2566249833b12b2))) (q (q (w 0x17e2560c2390279 0x2ad44e645f98006 0x103c33f45978b2e 0x26044474ab58eb6) (w 0x15a561c75f0d06 0x165c5574ac58a36 0x19fc32e86a08b2f 0x7e232ec75b0e46)) (q (w 0x19c3344aaf80f2 0x22fe47488be958f 0x2212474c0670ccd 0x13823e2c23b0f8a) (w 0x2b2640d813f0b02 0x2b2e14480a304b5 0x2b3616a82ff1515 0x2a2e56681ab1515)))))) (q (q (q (q (q (w 0x4ea566c93905b1 0x2b3e16a82d30472 0x2b460d8823905b1 0x2b3a569c45b0871) (w 0x1744954ad58602 0x50400e8a949257 0x2b5e22d86a8952b 0x2b6609a81370a99)) (q (w 0x1eda1fac3c907e9 0xdac50c47b78542 0x1bb63768ace95b7 0x13fa567c13d127d) (w 0x6fc11644ff8146 0x27b604f89ec95bb 0x2a5a56fc47513a5 0x16044f843cd879a))) (q (q (w 0xcc428188fc8b03 0x23f60d782d88a07 0x253249fc239127d 0x3fc21d494d866e) (w 0x284413b437786ee 0x2a5e17a886693e3 0x1c3a570c5b30b3d 0xdea571c65112a6)) (q (w 0x5449d4ae58716 0x10aa49dc3230642 0x2c445a4ae781d6 0x4a4339865315d3) (w 0x131c4b04aeb824e 0xa640ac827692c3 0x21e6514887882b3 0x227a576c1290cd1)))) (q (q (q (w 0xa742e74aef86d6 0x2bce379831295e3 0x33a57ac0771085 0xb5416982370352) (w 0x2be603b86ee95ef 0x2b8a57dc1af0275 0x251c2d24afd8956 0x1e440ae870e928f)) (q (w 0x2c06101824895ff 0x2aaa581c9530cb1 0x1443e94aab93ba 0x4ac34240518be6) (w 0x279e19189e6960b 0x1b1a583c3450805 0x15c422e84531336 0x14dc47089c09613))) (q (q (w 0x28a44d38471066e 0x284a29bc7ef0a26 0x41c43048e1868a 0xdac515875c820f) (w 0x16e62dc84709383 0x283608f87b91419 0x12ea515c0671579 0x2af6298852f0396)) (q (w 0x288c585c51d00ad 0x2c3e05488b4961b 0x7e2588c1290d4d 0x24ce0d780ff1266) (w 0x1992589c44110cd 0x340654b15841a 0x24c3044b17800a 0x5ec0f54b1987c6))))) (q (q (q (q (w 0x8c0bd894e9637 0x7bc0f6808b008a 0x253e12981230242 0x12ea58ec2ad1309) (w 0x2c6c51e4b1f830a 0xc4c4a78310947b 0x34c043811e929f 0xbd451140878156)) (q (w 0x2c8651186f69637 0x258a029c05309cd 0x2744cc49638472 0x3f45688b2381fa) (w 0x2c4e16d8b1295a3 0xa0c0b682390271 0x5140ba4139850e 0x15a0bac9291262))) (q (q (w 0xf2421749299436 0x2c9e23a879c964b 0x19a2594c12b0cc5 0xac44e34b2b8256) (w 0xb4439342b18566 0x2cb611287268567 0x23e2597c63109f9 0x11843094b3188a6)) (q (w 0x15c0cf885e9667 0x1d0a42fc51d02a6 0x2a9c34c4b358a26 0x37c0938690954f) (w 0x23440908a851422 0xf242014b378246 0x26fc506871c9673 0x247617f891c937f)))) (q (q (q (w 0x152a4e0c9c10741 0x1cc43a58b3b8792 0x10bc1b88a86967b 0xd1c1a084470886) (w 0xdc61b586bb1136 0x110e24584850a8d 0x111e099813709b1 0x1aec221831506e1)) (q (w 0xdc61b584470792 0x10bc08e839d0805 0x110e20d8676823b 0x111e14582950b4a) (w 0x1712543c4eb0b61 0x20441898699052a 0x28c12245c58e06 0x2d060958a10967f))) (q (q (w 0x9ca5a1ca1112f5 0x2342e84b458432 0xc3c1398277049e 0x2d1e189820b040e) (w 0x254a2e8c24f0ba1 0x19da5a4c5a50952 0xc4414a820d14a2 0x294638182db061e)) (q (w 0x2d2253ac14b14e9 0x1fcc14a86770836 0x1c0c10683130516 0x1c0c14a8a329693) (w 0x28442bf84da9467 0x4ac33b80590e06 0x29445a486571466 0x157c274873a8aff))))))) (q (q (q (q (q (q (w 0xbec45485bc8cef 0x28ce13586168e77 0x2aa2526c57f1499 0xf40784a5181b2) (w 0x15fc1dd875e807b 0x1714536897c9553 0x29b6034894e8b8b 0x2d263b08a9b0eb9)) (q (w 0x143e414850f1299 0x143c0a581db12bd 0x134c0c9836b0eaa 0x11d402c84e909aa) (w 0x1d8428a875b0eba 0x143e2bf875f0a26 0x143c29d81fb0b89 0x1d6c5a484a90eca))) (q (q (w 0x144c38186e90a2a 0x143e526857f0ebe 0x64c32b873b0429 0x14d44be81eb00d2) (w 0x14543ad815d03f6 0x114c056843a842b 0xd941ce836b0eaa 0x85429d84e909a6)) (q (w 0x26cc23a80590a1e 0x12a43b0815d0eba 0x1ba428a875b1692 0x15fc3af85130e06) (w 0xed42d440ad949a 0xd941b5875514a2 0x2aa432b80690742 0x144c3ae80ad074e)))) (q (q (q (w 0x1ba42bf875f0eb2 0xdac26b40ad949a 0x1fcc2638a04842b 0x2b42bf875f0516) (w 0x1c0c5a282ea876b 0x1afc1da883b00b2 0x266c3ad857902ba 0x293437485150a26)) (q (w 0x2b42bf875f0e06 0x27b44f943b580b2 0x14ea287c2d30aba 0x2d1428745358766) (w 0x14544cd875b02ba 0x17042bb86e90fe6 0x142440b8517133a 0x1d7c38183b505fe))) (q (q (w 0xed602c80ad0afe 0x168a287c8990ec9 0x1c0c3f982950886 0x2bd2221c2730516) (w 0x5742d8849f099e 0x1454289875b0eba 0x143e1da850e899f 0x1a6409284dd0cad)) (q (w 0x9d2287c7030a1e 0x22dc08f8123151e 0x1d5c508886315e6 0x1d94381872f0d7a) (w 0x15de3f98763076a 0x195c09288990d31 0x15e61da8765104a 0x1fcc3b1850f0aed))))) (q (q (q (q (w 0x143e2bf875f1412 0x29ba2bbc57913e1 0x86422145a98afe 0x110e05687030aae) (w 0x12a42e28309099d 0x1d7c1da87650e06 0x157c2bb857f1016 0x5742d4864d0886)) (q (w 0x202c3af84bf0e06 0x1d7c504857f0a1e 0x111c3b144438afe 0x57422187df04e6) (w 0x2d0a25fc2190e06 0x266c2c184470af2 0xed42218703097e 0xed62bf875f015a))) (q (q (w 0x144c4cd826705d5 0x1d7c1da82370296 0x78402c80ad0afe 0x16428a875a80b3) (w 0x1ba202cc57f0ebe 0x20c202cc059149a 0xb14020801d0332 0x183a056c11f0242)) (q (w 0xb1211bc3ab0752 0x20c2133c0e105c2 0x60400d81c704ae 0x354189808701a6) (w 0xb8c2da401b8246 0x34e2b085ae810f 0xc3c102820915e1 0x40421c40d58622)))) (q (q (q (w 0x1340fc4101886a 0x606064827f1272 0x11d42a683c90ebd 0x3fc28d876f0f32) (w 0x1f4c31b82190f42 0x5bc3c888f705a2 0x8160b687470dda 0x1e0410281a90a4d)) (q (w 0x21d43af425782d2 0x29d42af87a30546 0x6a44e386831342 0x1e0410282570362) (w 0xbfc009420582d2 0x8160b4820505f6 0x277c00982610505 0xa0a12bc1690f02))) (q (q (w 0x8143d282cb120e 0xbae12b82fd0d4a 0xa0c10c81890a21 0x146c16d830f0516) (w 0x95c0e782eb110e 0x1bb20b7c20502de 0x95e0b7816d0e8e 0x1a9422486050ebd)) (q (w 0x18dc07f80f70ede 0x95c06c87a5013e 0x5bc3e987a102da 0x3dc31b42eb840a) (w 0x6a417542fd81e6 0xbae0b781a905a2 0x21443d189e51195 0x1a943d282630552)))))) (q (q (q (q (q (w 0x3f43b784490272 0x277c00988010c6e 0x5a43c0874705d6 0x1a940b782050f4a) (w 0x5be0b6825705fa 0x95e48f8205850e 0x1dbc1b58b250ebd 0x1bb43cc80d901fe)) (q (w 0x22143d087470a36 0x95e12b816f000a 0x18f2175c4330a21 0x81414582311076) (w 0x221428d851d0a22 0x7e217ec21902de 0xb5417580d912fe 0x144417e81a905fe))) (q (q (w 0x5bc442851d0a36 0x198a175c2310432 0xb6c03d82d51232 0xc4c0fd830f03f2) (w 0xab400981a90516 0x18dc118820505d6 0x8160b782570472 0x95e15382ab0025)) (q (w 0x5be0b782050511 0x6e01f801b061d 0x1b443a28123023e 0x103c3af42058efe) (w 0x5bc14580a9040a 0x95e12b86830f46 0x95c15482ad0025 0x6a448f82d08027)))) (q (q (q (w 0x4e0b7827d0026 0x5bc054857b05b1 0x7ec02e893284af 0x28ec18881231332) (w 0x14441df8301023e 0xb6c0b780a90a9a 0x146c3cc879108ea 0xb2c10c851d0f42)) (q (w 0xb52153c2570476 0x2a415382ab8af6 0xa8c10242a782de 0x816341875f081e) (w 0x2a414089390192 0x4c3a381af0f46 0x812175c2a702de 0xbac0b68637018e))) (q (q (w 0x5bc0d787a30152 0x21dc24e40c7854e 0xd1423a88bb080a 0x2334371855c840b) (w 0x1e4410287a10476 0x5bc054851d0b12 0x1d7c3cc80c70026 0x25cc3cc42a78a36)) (q (w 0x8643d087910a36 0x4c466855f0502 0x168c06b8b1685d7 0xa9c0b7851d05d6) (w 0x95a009c013018e 0x5bc13f82a7035e 0x112435140138026 0xa5c39540c78f3e))))) (q (q (q (q (w 0x1dbc075872681af 0x95e10181ea82df 0xc5c18d84d30e81 0xbae1f5856c854f) (w 0xbf617180870b62 0x4821dac2dd0281 0xa3414982df148a 0x48c1898311017a)) (q (w 0xb0c16e85ce8867 0x1f6a21ac11914b6 0x10d408f82751372 0x242c3b8443590fa) (w 0x1cc21a444381b2 0x10cc16f829300da 0x1992219c3110626 0x40c16a44478256))) (q (q (w 0x133e0958658897f 0xd7a287ca710505 0x1b84265833306c6 0x180a1afc2310476) (w 0x1faa1b1c239126a 0x147431180a9040a 0x9f41b1851b0c8a 0xd8e11c823b0c56)) (q (w 0xfc41bc83ed0b45 0x2a640ea82aa87e3 0x2084054818b0012 0x9f411d86e106c6) (w 0x24c2e942ab8462 0xa7c01f81410a96 0x47c09182ef0b56 0x1d0434083110626)))) (q (q (w 0x13ac27b879b0d9a 0x1d52288c52d0912 0x4a434c899901be 0x1db2293c0d90cae) (w 0x135c201879b0792 0x26640c983990736 0x1f429386db03f2 0x14ac08f812301b2)) (q (w 0xe6e1a28b388733 0x14744cc878f0eda 0x80c447805701b2 0x13ac3cd875d0d02) (w 0x1ccc5110732 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,1080966727188471920),(11,810742502202146832),(13,2028458857761423481437976642371599),(21,101167351849095),(22,136903225057464),(23,68915671629080378624761991),(26,62870636635062723996123271),(30,1825580289944514897476308764303366),(40,1094478076094898315),(41,599234314308446429700265689244),(42,15906463915),(43,1425454),(44,1491030),(49,56630217678855),(64,112163609231406),(67,68726725247035),(75,1089998668676251814),(77,103366643605651),(86,17780452848009836217045239751548026898),(98,118477903405421912725274630),(99,9298212941231439978587),(102,12215058583),(103,1026919683100868776),(105,563016481593196636),(106,14315218391733132083217),(107,1116994966062047287),(118,122407096840672632358789126),(119,986403777450582091),(120,1825580289944514897476308764278790),(124,626472924218563573681246240962),(128,8117553796211801292946),(130,8389091376),(131,120409610993820),(136,284756435538809090376894529542),(137,2271877479334687806636249575604240),(139,1523798),(142,409875400349663254),(151,80273610948643),(156,58639802162356030840946826),(157,873792345753075846),(158,873796743799586950),(159,124804368777350),(160,14905419600110310195234),(161,873793445264703622),(168,107214464712872),(171,2089335797133173826439968242941962),(172,544992183451983894),(177,10846928735012546469894),(178,10847144907794660253702),(179,10847144912192706764806),(183,1080983769819512859),(185,213009),(186,5111635216467800335646038409986182),(190,9335174029561080512725),(192,3935240603268726981318384840548503),(196,623997044361407791257462661287),(198,136905573990569),(202,265738769448411174),(209,163425616307353245215308726278),(210,10994736874783114616842),(211,10994736881380184383498),(218,837765199746654346),(219,1053937981860438154),(220,1053944578930204810),(221,1053944579064422538),(238,1139547611231649980),(258,75262421190802579173072918),(266,59380809293866),(267,3154460689),(269,1116992773615460380),(277,11289668611578937106450),(278,282280554095039643588122443794),(279,11289920815357093109778),(283,15053052125886106181698),(288,950361788171845811),(289,3691102215),(290,1089971177462849682),(291,599232499111769452597506064552),(292,3221610538),(299,62125561430054),(301,8929061901822569136274),(302,9335174029561348661427),(307,50031738830877),(322,517970588104065111),(327,50033617985565),(338,614054529363309102598229131288),(339,15704358979),(341,623997042332009209932635365514),(344,9187505471138766872729),(345,8855283929978474725434),(349,2250768515762013560846),(350,34760565358550211042435099),(355,481917599077490714),(371,562982392705753130),(372,2535548808413768866215935795871778),(373,13724918087124272259124),(379,2515266397298923014271456770277404),(382,112434713450673575331061812),(389,12684034096),(398,15436677319),(404,4612231017210325950514),(417,8929278090550621724846),(422,73148720008353628869181578),(431,5111783786803820587637561634480296),(433,75262532177551381731819654),(435,1094498968963309715),(438,5132066196407620016681475903127746),(440,563013182521303127),(441,12175328519691929477130),(443,990912328303599755),(444,133055135768722),(445,128656552321162),(448,58830449516621),(454,6107144209),(457,68725584314397),(459,58639839069350577686372486),(460,181107275675111991848880055356528567936442680899452934),(461,517970588104056854),(471,1085497268139303088),(472,1026937277300359313),(473,8892357580805304238225),(474,122105197404644304371384354),(480,1121530462131069129),(486,19109680895795185690677187267669344262),(488,12470404365078758055954),(489,12470512453668838203410),(493,1094498968896159890),(494,9335169527061702738093),(498,112434676557185976996626482),(503,8929278094395086880906),(504,76171514204257466013089938),(505,626472924513747514806054297794),(506,4243233078744281964594),(516,8892393620597372199057),(522,139104597278893),(523,15089945614031377539106),(526,1121523314298642585),(531,544992186337779753),(537,3689646084756601176098),(538,16616688732438838410733783525577801734),(545,8929214986271647686683),(546,2150183021712667094620374800023562),(547,133051175550992),(555,1139531116543705242),(559,8412688189493700214941),(561,13429788193594314203180),(563,307042983687456028022492430370),(564,9335169527061367455961),(565,282280554205729115229634494482),(566,282270278373146871828672757766),(569,2434178864865653283477311055216692),(571,194620672491619),(572,194621209362531),(573,194621209395299),(574,63227757641747),(575,1117027414004367540),(576,16242262243),(589,133605831188693),(592,468430991934283823),(604,13282160193960348811304),(605,297137347494716228791800496162),(606,13282196226605859799080),(607,65893393987035604089716874),(613,1080992019110232232),(615,119857035821072),(621,3691200537),(622,66524144853009),(624,7158165463545855164550),(625,124806113878154),(626,8670992143371883397274),(627,1090000867967975594),(636,277331515939561726010775109666),(637,2515288693821595256373964144181282),(638,13429788193594314162220),(639,116010826260627),(640,846779546028187787),(641,9335151508814030282946),(645,68915671624569631903293579),(646,1080994218401956012),(647,6789226060324322893850),(657,130306826453197),(665,9335137994166119309506),(666,596758434119226743100211069073),(667,1121528813132144856),(668,9335151511563212128460),(679,2028374673607142817089751238328326),(680,68727060521007),(695,13724936103172250435636),(698,1121529913046163637),(704,76171477315281164759916679),(706,134706416476306),(707,1117027414004408500),(708,1859759),(715,623996742129952887595940380728),(720,9298001285247925452954),(729,134698563764284),(732,9187568538578396356792),(739,14351864145614343323654),(740,5838921775),(741,14499438098204019736582),(742,14647012050793696149510),(743,14315123789751604543522),(744,2312442301262406305528384630046738),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,66528037232687),(749,75264229273503114548084790),(750,14499591230488700059682),(751,563012083009732650),(752,14794739135668052885538),(753,139104060145821),(754,3186983),(755,1139547611231617208),(756,3186987),(758,1121529913046376658),(760,1094477525197996179),(761,1094478076094898330),(763,3350827),(764,1338782651207984607975840436797446),(766,3186995),(770,517964540790104090),(771,80273610948709),(772,2028448957264014187361744988487686),(773,14647165200672710262850),(774,136355885244595),(775,15052993570294320398402),(777,9335169527061703000269),(778,3187027),(779,108807751488354105707266086),(780,3318099),(783,14942313105852063088706),(784,8389066805),(785,1035908187906162790),(786,67128468243458542767206983551720685602),(789,1089951383434608754),(795,1080944184179867760),(798,626472622208523650349258932396),(800,702641815480746012),(801,1116972981198831736),(802,1053922586415644778),(806,15705358563),(807,517963990832963606),(814,1035930179346825318),(823,75264561522083467676434626),(827,9039972015757404725309),(838,122408203798455938494070850),(854,1139547609419415733),(855,100616656593031),(857,819735405792378934),(859,837749804301860922),(861,409875400350056518),(863,98967590600790),(865,981864992377716826),(867,1099011914909565140),(869,481941791085092944),(871,548886),(873,133605831123122),(875,9335151511563211866289),(877,1425430),(879,1135006073687965820),(880,9298280542513306992820),(883,2150183023526277184971203076702218),(886,58639839069354977142194310),(887,94011465785358),(888,3959816221),(889,136351656902713),(892,986401024242278422),(893,1058448728716075162),(909,1116994972370542650),(925,1139540460647653546),(982,2535600816102142132265419658395682),(983,6980165667),(984,8389091384),(985,1116971880479072305),(986,66526292623385),(987,8120508433),(988,6107389974),(989,9335147007963584700620),(990,544999334170386520),(991,1035947773545725979),(992,66528238821401),(993,594245071879327059109264850984),(994,73450729886136376067539078),(995,100617260548153),(996,544997684231667760),(997,6107389966),(998,463901001410535466),(999,103366642720795),(1000,103366643761179),(1001,1094478076094898346),(1002,7583760431),(1003,1080949679992578107),(1004,101167351095319),(1006,8965991420966902775942),(1007,66524144877606),(1008,68723436617776),(1009,131955892592797),(1010,139104596893867),(1011,1139547611231568050),(1012,1139513522008596634),(1013,80273610948694),(1014,1139536064882999490),(1015,14765744323),(1016,16980418780),(1018,76472970792326687394119834),(1019,626472924366146514227314466984),(1020,16980418748),(1021,2029367053930761338907),(1022,133606032556210),(1023,16309330098),(1025,1139547611231699122),(1026,103366643630131),(1027,9335174030109896622264),(1028,1139547611231748312),(1030,8929260079443331440723),(1031,138548934582331),(1032,8389001245),(1033,1035930179346415677),(1034,1089973374874959933),(1035,1139544862318100653),(1036,544997684231585830),(1037,138555110088899),(1038,1035923583082487942),(1039,1035930179346415643),(1040,16711983288),(1041,481918149437284378),(1042,3758481425),(1043,8486484158686758821927),(1045,102816753819802),(1046,8633918497494601515146),(1047,2170465435547780508135207559380998),(1049,247615514018863101733507317766),(1050,481917598876090382),(1051,1117021357562339383),(1052,563016481592983602),(1053,1548344),(1054,136349642858551),(1055,9150639005139001606187),(1056,2028466291749516060052333485178886),(1057,463901001343385614),(1058,563016481593065532),(1059,463924642386993199),(1060,8120623152),(1061,1139531660124684344),(1062,136352528539703),(1063,4612231017761558331496),(1065,222849156487367541195838472207),(1066,990912328639144083),(1067,517946946456313882),(1068,1121515067961442473),(1069,15089733922307694616582),(1070,4026916881),(1071,127004801064971),(1072,14698438810),(1073,8389599285),(1074,131951059410991),(1075,563012083009683516),(1076,563012083009585200),(1077,1026942225773822146),(1078,1139547611231699154),(1079,120410617782426),(1080,1121521666105114818),(1081,8389361717),(1084,9187577558973267247304),(1085,8486326530506415587462),(1087,58829979664443),(1088,1085492868750647490),(1089,9298280542513307254996),(1090,1094477526070509718),(1091,1094477526070542490),(1092,14315123789751940145186),(1093,15089999657227509891106),(1094,139104597270716),(1095,5838684185),(1096,1094498968359362743),(1097,563016481593032760),(1098,3959881757),(1099,8634067138824709439682),(1100,8389066781),(1101,58830046847058),(1102,121503216263250),(1103,563012083009732682),(1104,3959832605),(1105,9335169527061367455956),(1106,1026940025743884441),(1107,58830046847005),(1108,134702725243050),(1109,3959660566),(1110,385050),(1111,14942272563556993163270),(1112,1099011914909311159),(1113,3959857177),(1114,180241),(1115,14905419600110645796898),(1116,101708516966422),(1117,56630755123222),(1118,1139544312226996437),(1119,11419275138694105665279225301307527153371190722594),(1120,1000291823649710299248450928710),(1121,544997684231815238),(1122,2454431560583041301546289728946210),(1123,5838921754),(1124,119303924539474),(1127,15906570445),(1128,5838921742),(1129,5838921745),(1130,1450044),(1131,103366642786331),(1132,56630755123282),(1133,102816485294234),(1134,47832514355250),(1135,9150404814659709632569),(1136,8486313016408595423303),(1137,1139547611231781084),(1138,1094478076094660755),(1139,517973337956999259),(1140,136349106503695),(1141,517972787999858775),(1142,544997684567400496),(1143,544997684231815255),(1144,119305132736616),(1145,139102986313901),(1146,247605539200129040543652315146),(1147,103366643761299),(1148,8929278094949205311692),(1149,2028456387322249135360833805762570),(1150,842270998598467723),(1151,1103514961828012178),(1152,68726658129949),(1153,563013732679901276),(1154,62129655382033),(1156,4026982425),(1158,62129588363281),(1159,2292159900726768337505962799939599),(1160,2312442300053332916468614301057042),(1161,1450040),(1162,12507189738243388162054),(1163,1139544311555612853),(1165,145657470096019569166547312004427082432546),(1166,1139531665762640045),(1168,6241755206),(1169,1139539913106481325),(1170,1237018),(1171,1548336),(1172,95664424542282),(1173,1237135),(1174,563016481593114706),(1175,6107144206),(1176,1135011021960126620),(1178,1237039),(1179,1378133375638200343),(1181,133603750527158),(1182,1121523862846480534),(1183,626468388938756412872705859722),(1184,1135043461982617789),(1185,1089975025887764626),(1186,8929066404872709161106),(1187,136904768684209),(1188,1058449279075721355),(1189,1089992070801293514),(1190,1090001416717295821),(1191,3689646078708750237710),(1192,517972787194454103),(1193,7584153617),(1194,8929066404873044705419),(1195,68727060520977),(1196,139104530243810),(1197,1080994218401956011),(1198,5838856217),(1199,8929070911221921120426),(1200,1121528812863414441),(1201,842273747041968275),(1202,9187451427389522673712),(1203,247606446115881703097323814922),(1204,15369437304),(1205,517946396499173414),(1206,245128752427198072621331791882),(1207,133055739748498),(1208,8634058074443668545626),(1209,522480785875066930),(1210,9335174031210079281335),(1211,56630687957006),(1212,62129386684433),(1213,385046),(1214,463901001410535438),(1215,1171482),(1216,1080966175620202523),(1217,68723436568618),(1218,1089970077414260850),(1219,9335169527061367193780),(1220,824256600088977543),(1221,517972787999858726),(1222,76473487157030168680571050),(1223,121510666330258),(1224,9335151508261589835914),(1225,1099011912761753775),(1226,58829979648070),(1227,58829979648014),(1228,1053962723422060682),(1230,1139547611231781052),(1231,8486321992267675230262),(1232,9335151511563211866284),(1233,9187564045973885362352),(1234,9335115476166841483452),(1235,8892357585203820658882),(1236,58830046847002),(1237,4612203994514123972650),(1238,990912328639144093),(1239,563012083009781840),(1240,1382798666589732142444542366306068702817484834),(1241,517972787932479526),(1242,414381198463688733),(1243,9150422813659485626426),(1244,14351864159359312551942),(1245,131955691233424),(1246,1135035757280059467),(1247,119859250954262),(1248,1053968762749452302),(1249,1135033558256771143),(1250,75264635363083714307678375),(1251,1026919682631098536),(1252,9298276032309361516649),(1253,14462490573459618586630),(1254,9150675058121249792105),(1255,9150639029324163661929),(1256,1139540462795194525),(1257,58830449500202),(1258,465521978879489530049099808910),(1259,1139543211641364653),(1260,522480785270988887),(1261,139104060399804),(1262,124806650757288),(1263,8412557571359201657000),(1264,544997684231733304),(1265,1089950282312196177),(1267,16376553667),(1268,9150404784419448447030),(1269,544999334170386488),(1270,133605830647955),(1271,68915671624569631903293594),(1274,170161290386944800003175935223805742743586),(1275,517946396499173398),(1276,1139513522210095258),(1277,6107389969),(1278,846779546028318867),(1279,9335174031210079535316),(1280,119857236893723),(1281,119857236893710),(1283,8486484121854260568154),(1284,1974318),(1285,10200997911),(1286,102265051111446),(1287,102264782405655),(1288,12215058455),(1289,1035926881885814886),(1290,9150620988537844391975),(1291,68916815309192502525001883),(1292,4966629423),(1293,56630687907887),(1294,47832514355238),(1295,136123914136696357036982884273683326713862),(1296,32439284244505),(1297,7583793199),(1298,265742617134940179),(1299,14942159963120948363279),(1300,16711983320),(1301,62129319895057),(1302,3154329617),(1303,1116992772810154000),(1304,8120664119),(1305,7301964596777753263759890567290920),(1306,5369282607),(1307,2434178864865948503441732438204450),(1308,6863017558368784269427),(1309,1080983767806246939),(1310,16949685328359529442341665865445228578),(1311,247607957051781782249547120655),(1312,10847144907794660253719),(1313,8043627195683057139850),(1314,2028404386283927211470834052063238),(1315,819738698823688242),(1316,136905573728409),(1317,101167352037399),(1319,91812912316438),(1321,792729753094307879),(1322,3758530589),(1323,53199193189111658608508943),(1324,1103448436743397464),(1325,14351864157160289263626),(1326,68723436568605),(1327,481918149437308975),(1328,168799994745461830155495944966730982686754),(1329,7583793169),(1330,274752016621166614),(1331,136904768684089),(1332,10884029392041627942946),(1333,32439351566358),(1334,3689646078708750237713),(1337,13429788193594314154028),(1338,9335174029561348718773),(1339,3959660558),(1340,8121000024),(1341,123314861323729655803740198),(1342,19940691821695221934719340174572306466),(1343,6107389999),(1344,824241198402494478),(1345,14026358798),(1346,119858981978135),(1347,563013732679901244),(1348,119857237680263),(1349,76472970648196653763477643),(1350,837769592356388891),(1352,16949685320931284633034605010952142854),(1353,56631426211878),(1354,16616688715104353277841031299877453839),(1355,563012083009683485),(1357,4243233079294842822703),(1358,6107291677),(1359,74962256289192566078259256),(1360,8855491099955487432747),(1361,837755302261776400),(1362,1080990361923018823),(1363,85772107898908),(1365,76473745663674068514472104),(1366,1135026965348057115),(1367,6494042137350181625995),(1368,1269807),(1369,981886983817609243),(1370,1035911485299933273),(1371,1035947767103152199),(1372,8486484121852985401366),(1373,4612231016111888195632),(1374,19940712101622899919530775388484861986),(1375,8486484144393913065499),(1376,7158178974346951868550),(1377,1080966175620530288),(1378,1925166),(1379,138548129792015),(1380,623996742166607659126263726214),(1381,8929174493463661822102),(1382,58639802099289691528446086),(1383,5132029044302060292531397067882630),(1384,66195588530439463898341514),(1385,1139531116342124698),(1386,626456299680560257235109888134),(1387,9335169515515353694236),(1388,7718191139),(1389,58829979566127),(1390,2312442299146564760276648040136722),(1391,517972787932651562),(1392,9187523502576551821372),(1393,1080963975791575094),(1394,128656887865482),(1395,50583642456123),(1396,3691192337),(1397,102265117950007),(1398,138549002207248),(1399,563012083009732699),(1402,56628540203050),(1403,73450656103665879947215002),(1404,11476009007),(1405,7158178969948368552070),(1406,72542264440305455138136118),(1407,8855473083357954695207),(1408,7583686698),(1409,981863891188121690),(1410,133050638680088),(1411,56630687973398),(1412,1139547611231822045),(1413,1892398),(1414,15503073340),(1415,1237009),(1416,133050638680092),(1417,995399429887238251),(1418,1089950282312196145),(1420,16617236416925606785221221818539524102),(1421,68727060422685),(1422,75264561328408890006929522),(1423,297137347494716231541116469282),(1424,1089966774986612796),(1425,8634062617628936134794),(1426,517963990765748250),(1427,9150638968851158327395),(1428,131951663906832),(1429,138548733771792),(1430,8855274888140710928435),(1431,14315231909132372639788),(1432,9335142501064415805644),(1433,1139547061408899277),(1434,16174833770),(1435,119858981953550),(1437,522480784801194034),(1438,1089978319992741938),(1439,1089987120515678387),(1440,12215001111),(1441,12215058479),(1443,282284484801080870261500461090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576581,get4 s2576581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4009897b0de9 0x20c0e881b689af 0xb6c33483a705aa 0x80c51180650a62) (w 0x8143cb41b780ae 0x48c06c81b70a3a 0x1ea43b2879f023e 0x2a410c84d70732)) (q (w 0x324015801904fe 0x8e41b183f10052 0x9f411d86e10952 0xdb20dbc2ab0462) (w 0x130400487ed123a 0x74600580970986 0x1f42102c4611239 0x16640c8811f03e6))) (q (q (w 0x11844d085c1119e 0x23540fc4191840a 0x33c0c882db0592 0x6a425f4191840a) (w 0x11c42dc800908ca 0xcf4598802d0992 0x64443885a502fa 0x8ec0db81d10a3e)) (q (w 0x9fc05482310472 0xc4014802b0016 0xa61b1827d1042 0x2a4014851b0db5) (w 0x2a428b86da8053 0x1db2014c0290057 0x1a8a018c77112e6 0x37c353819192e6)))) (q (q (q (w 0x37c3b541b78062 0x6de08f81b70d42 0xf2401842ab8abe 0x2c843d043638a96) (w 0xaae15586d68733 0x8e401480050195 0x60428e82aa8197 0x8ec10c86ed01fe)) (q (w 0x32c00880050152 0x15c014851b035e 0x62c1af41818056 0x1b84495851d03f2) (w 0x9fc13e82310476 0xae01481af0056 0x6da0c0c5010301 0x1474264851b0fea))) (q (q (w 0x86416583011516 0x208401480110152 0x16142af80570056 0x169411d82391492) (w 0x60413e80cb0836 0xae01480570056 0x77a029c1b300a5 0x80c3d240cb8356)) (q (w 0x6ae06c89248303 0x143a015c9350055 0x84402b41b38152 0x77e1d683a2836f) (w 0x271a13ec359163d 0x227a155c1871056 0xd54295435f86ca 0x6cc08f43f186a2))))) (q (q (q (q (w 0x12fe22981028367 0x26a261c02b050d 0x1ff204dc963039e 0x221c0e782ab13ba) (w 0x61e13081870476 0x4ec09f83211121 0x26c271889089af 0x26e0068963013a)) (q (w 0xa0c14481870be5 0x12943e241878476 0xa240c389ed0b12 0x26e11d80070136) (w 0x184a252c14b1319 0x42c01e44e388b2 0x22d403f808b017e 0xa0201ec17300ce))) (q (q (w 0x14d4330407f8986 0x1d0c10182010f32 0x130e156807e8217 0x80c550416b82d6) (w 0x143e19b87ba8a03 0x140a288c48d12b1 0xe544a645038672 0x149e0068b22872b)) (q (w 0x269229ac00d127d 0x4cc222456d8ff2 0x15de0068ad0888b 0xf322bcc3191631) (w 0x252402943cd8632 0x42e0fd810a80a7 0x1fda281c32d0a05 0x1df4085457b8552)))) (q (q (q (w 0x15fe2c585968217 0x2c1a2c1c0ff11f9 0x7c23645858182 0x121c24f4597807e) (w 0xe8c55b87548b47 0x5a402b45a99382 0x16e60fc851e8b5f 0xd8e2a583631019)) (q (w 0x1caa2e2c29704e9 0x482301c6730546 0x1a42309ca031566 0x26f43ba46d781be) (w 0x1b8e126846c8db7 0x1e8a06bc0d70df9 0x238a376c70f052e 0x1ec20edc1dd03b6))) (q (q (w 0x1c0e3b986f5852e 0x203c34982f50e59 0x10ec4b7843e8e8f 0x1f16060870a8f77) (w 0x1f123e8c8710b49 0xff61ff83fd068a 0x16d443981c90b9d 0x16d6188830f02fe)) (q (w 0xb0402281bf0889 0xabc52447db8586 0x1944486870c8fe7 0x227439a47f78e1e) (w 0x1cc41e4874308a6 0x26743a584530e6a 0x75c0a6833d03aa 0x1304479845d08c2)))))) (q (q (q (q (q (w 0x1cc4475873e867b 0x1fe6254874b0e86 0x1ff61e4889d11e5 0x36407082d50e49) (w 0x7343fe86a30c0a 0x23cc22081d508ca 0x1a6e378869a8ffb 0x16f44af859b00fd)) (q (w 0x127c0a9869b0e3a 0x12a40e6814b03f6 0x11940ea81d7133a 0x1db419e876b08ea) (w 0x1a6e47984530ffa 0x1b2c4f182111251 0x114c3b887a106d6 0x26743c9879b11e6))) (q (q (w 0x131434d81d503ae 0x267419e87f90fda 0x53447981d503ae 0x1fc0a9849e8423) (w 0x1642de84750b36 0x12a408b875b0eba 0x267419e82110ec2 0x1bf2108c1d503ae)) (q (w 0xcf63488705136a 0x12843b5880d0851 0x91c08b8057067a 0x130428d834d00a6) (w 0xd9418f859b0fda 0x12a410884e70b7a 0x7340a681450296 0x267423084650882)))) (q (q (q (w 0x23cc22981d503ae 0x11d446141cd928e 0xf41884211868a 0x1a7c34b87ec807b) (w 0x14443c2433d88ca 0x139e5008ab288c3 0x144603b892f154d 0x6322cdc4c10fd9)) (q (w 0x29fc02b418d8ae2 0x1bc61e4887e8d37 0x1dca0d9c28b0365 0x19423fcc76b11de) (w 0x47c06087fd82e6 0x202e09486589003 0x1c12406c40f1095 0x254c332480f951a))) (q (q (w 0x219418848298f42 0x1d14432894e9057 0x4ac418c6d10efe 0x214603b895d0d06) (w 0x281c3b648738ebe 0x1fe63aa87710ff2 0xcc4199847f0a71 0x1d7459d879a8667)) (q (w 0x1f0433c4875842a 0x17123e0c7550ee6 0x28ec08f45c58182 0xc3c51186ec90ef) (w 0x21fe1d6890490fb 0x223c3b5841d0cf1 0x1d5439a803106da 0x129c02e85b88063))))) (q (q (q (q (w 0xd741b0812104f6 0xdb44388471005a 0x8642408031167a 0x10542af8205029a) (w 0x36428481d71246 0x17040e982d105aa 0x8142be8b3105fe 0x225a018c923082a)) (q (w 0xb443068923040a 0xcbc17f85c103a6 0x52c20a803108fe 0x1e641fa879086bb) (w 0xdb63af87a10ede 0x1f0220ec7e31511 0x2044dd812b0a22 0xf3c0d188748103))) (q (q (w 0x4ac039854b0f82 0x14ac4dd8121139a 0x2040f0851d0026 0x50c01d850b054e) (w 0x6f40a68145083a 0x13a42af8205056a 0x364168821911ee 0x248c19981d305aa)) (q (w 0xcbc17f85c10a12 0x161c23883a708fe 0xd740a584150062 0x2c40e807e8063) (w 0x5340a288710b3a 0x6b4029834c8103 0x114c17f82050a0a 0x73406540538062)))) (q (q (q (w 0x534008804b10e2 0x40c025c2ff040a 0x147c4fe81a905aa 0x119417f814b130e) (w 0x32e029803108a6 0x1db43aa82110ed5 0x18143ae41038ee6 0x27143fc89a90f36)) (q (w 0x147c00981f913aa 0xb5402680d90882 0x16dc0eb81d31486 0x119422980530196) (w 0x152a026c2ff0062 0x32e1e4860511ae 0xc42af844105fe 0x1d7c3ea86e88287))) (q (q (w 0x13042d2828b0286 0x8140a5847f10e2 0x1fb4026851d08ba 0x1d720a1c031029a) (w 0xb5406c86051352 0x110417f81430fca 0x26a20a1c03100a6 0xbb41898a3d0f9e)) (q (w 0x1bdc3cd83990406 0x1e0c36a87a10d4e 0xbfc13481bd0286 0x147424a84650882) (w 0x50e0188053009a 0x5c41a581d1130d 0x2a2c29a8acf03a6 0xbfc0a2814b05aa))))))) (q (q (q (q (q (q (w 0x1fb4026851d00a6 0x7420b8c031029a 0x169409e827b0696 0x261c43884c10096) (w 0x14c17f82050296 0xc40a687ed009a 0x257433c404b82e2 0x13a443f86590256)) (q (w 0x2be416888f70096 0x1dbc3aa86eb0406 0x147422982ff0286 0x1cc2025c031009a) (w 0x1cd43a1874b12a2 0x14c22984410096 0x22044d1404b8062 0x1cc2026c45d0fda))) (q (q (w 0x13439a874b0196 0x157c28b8081039a 0xf7428488170a2a 0xc422084530096) (w 0xc617f8205029a 0x74c2e08465097d 0x1f4c02885f30136 0x2442018c2ff0062)) (q (w 0xc440e1808904a2 0x12e087810d061e 0x173a026c2a30cd5 0xa341498889032a) (w 0x66c037884280a3 0x20605d8a2480a7 0x2261bf838709a5 0x2ee0c2817b093d)))) (q (q (q (w 0x63451482611555 0xc12086c1dd0bce 0x245c0ed81dd12ea 0x1c9423a8722821f) (w 0x5c64cf870c8287 0x12f20c6c19d0f99 0x17d40d341958c5e 0x4360ed810c8337)) (q (w 0x274c02283490c11 0x2241a883cf078a 0x226c23a89a9074a 0x1e5a0d6c36b132e) (w 0x115422986a11636 0x1e442628ae08387 0x1a8443882f50386 0x1154228886b0f2e))) (q (q (w 0x11043bc873f08a6 0x73609386468387 0x19920e8c4eb0f2d 0x29b20e9c74914da) (w 0x223c34041d78402 0x27643ab42058eba 0x122c24287670f06 0x199c194866884a3)) (q (w 0x49c35042618cb2 0x19fa194c67f060b 0x2aec3cd432f824e 0xcce3c987a70f52) (w 0xd2e0b7888f0d05 0xd463448aad111d 0xf6c050809d030d 0xf204ec23b1122))))) (q (q (q (q (w 0x1d1c187403d841a 0xd7610683128143 0x22fa1ccc12b0c91 0xf1614e82a10b1e) (w 0x12dc3d6824f0c49 0x13dc2b0859313d6 0x34c27a861f078a 0x1a54345869d108a)) (q (w 0x1a621e2c5611206 0x189c23b85470786 0x94c27b87ad0bae 0x1a2c34e884501a6) (w 0x6142b089030d2a 0x15843de85950b22 0xc24298441d8d52 0xd5e25a83570b26))) (q (q (w 0x19240eb851b0d1d 0xf14208866b0256 0x1a8c20e884506ae 0x1a54345869d1206) (w 0x21fa1abc6a90ac2 0x192410683110b5a 0x1a621abc3570256 0x1343358893081e)) (q (w 0x19821abc6a906ae 0x274c36643c5841a 0xbf2208c133026e 0x105c2a082fd8c7e) (w 0x13ac17384d51306 0xbf220ec2e3150e 0xa343d842fd882e 0x2974075844c88bb)))) (q (q (q (w 0xbf430e822510ae 0x21c1c282e3082e 0x11cc296447788ba 0x13544c1841d0a82) (w 0xb8c54383eb05ce 0xb9e2758087070a 0xe1417383591235 0x1f84434852d0526)) (q (w 0x21c1718a8707d6 0x13441cf42e789d6 0xe8c00e840086b3 0x108c04983d10ba6) (w 0xd6c1ac854d113e 0x1d3436c860f06aa 0xb8c54383eb0f0e 0x1cac0d084eb010e))) (q (q (w 0x11d425d41a18c36 0x14a40d083250702 0x13ac17e8417010e 0x1b6410381410e56) (w 0x26ba0d0c7870416 0x89442b81a108ee 0x1b64173841d05fa 0x2a1c1f587870e9a)) (q (w 0x1e74275808705c6 0x21e395845d0e56 0x48c08f80611371 0x6860948b1480c3) (w 0x22ea173c8b31489 0xa6c52a42fd8166 0x1a9c06d85c71112 0x48405580af0252)))))) (q (q (q (q (q (w 0x199403b897b129e 0x1b543a4878303ae 0x111a192c6f70d0a 0xd6619286f70402) (w 0x1e0c36a812b03a5 0x74e1ac83250dee 0xc9617a81270d4d 0x39408f808f085d)) (q (w 0xe8e28d81d286b3 0x13ea20ec51d03a5 0x2c45324423870e 0x7ec5578828888f) (w 0x9fc16d89cd0622 0xb6416a87a10056 0x6bc28b851d12aa 0x2b320d5c1ab03a6))) (q (q (w 0x6ac31580990e96 0xc440bb820e84ff 0x1ea44c284eb09e6 0x17ec353830105f2) (w 0x47c03988af01be 0x1d2436a8123116a 0x85416d81d303c2 0x1e6c05485270ee2)) (q (w 0x9fc0d481930746 0x18ac04c81d3072e 0x47a06fc74b0356 0x6ae3a481230b2e) (w 0x23fc12f80290c79 0xb4c16a81a91322 0x5ac3d3420f8a2e 0x24244c282a30e22)))) (q (q (q (w 0xb6c17d82ff061e 0x19940958685041e 0x1c00281d3116a 0x37c054811f01b2) (w 0x324342420f8746 0x32614b82a30e22 0x13ac10a83ef0ee1 0xb6212fc79b0f52)) (q (w 0x97c0c989450052 0x47c06c8007000a 0x83c1d180df0152 0xa60e985170f42) (w 0x213c20b83e9046d 0x218c064857f135e 0xa43d38333139a 0x145c28e87a109d6))) (q (q (w 0x1e6c06f820f0f52 0x1e0c3a486d50746 0xc4252402983a6 0x5a426140c98352) (w 0xb4445489df0c7a 0x1d2c09c40df9342 0x2c7431e420f83a6 0x37c0d7820f04c6)) (q (w 0x14844d081d30f0a 0x2c40d5827481bf 0x32406f8711168e 0x205417082ed0052) (w 0x4ac0d086850d4e 0xe8c189820d0cca 0xb6c0e987830daa 0xf2c05c811c81bf))))) (q (q (q (q (w 0x2a1c12a830e823b 0x74a0d5c4171116 0x97e3d0820f8a2e 0x2612131c5170f41) (w 0x9fe2d286ad0992 0x9d439482db11ad 0x136c14a8a211212 0x4ac35386850162)) (q (w 0x2ba434242f98252 0x24bc22183a0872f 0x49c353806702e6 0x11bc17c8665072e) (w 0x106c34242f9874e 0xc4c42482950f4e 0x1a9c54b87a8872f 0x11c422f84410fda))) (q (q (w 0xbe43cd874b0f0a 0x6a17cc20f0f42 0x2c426d8123052a 0x834332812b0d0a) (w 0x1b5417c8405072e 0x83c3d087830e92 0x1ea444c8b108037 0x1a1414a830f01be)) (q (w 0x32413f42f98256 0xc943d48127102a 0xa2c14a87a70d0a 0xc441898849072e) (w 0x74c17c8665041a 0x1d8200dc25f0036 0x10743c987710d96 0x74c28d801a84bf)))) (q (q (q (w 0x99c02582c28037 0x1e0c394881501c2 0x15b2025c6a70036 0xa2c16d84e9005a) (w 0x1d2c18983110a5e 0x104c0be42f9874e 0xbe410686650762 0x148420e874b0f0a)) (q (w 0x37e06f830e82fb 0x20a409586850546 0x14840be87a7139a 0x5f60e98263083a) (w 0x20a217cc2a31019 0x1e4c25582a3160a 0x19ba192c521083a 0x1b2c1cf877106ca))) (q (q (w 0x1d2c3c28761068a 0x146c3cd841d0f26 0x114c12f439783a6 0x146c3cd839708e2) (w 0x74c06f83250f4e 0x97e0e9826302fa 0xa2c192827f0f4d 0xc410787a101be)) (q (w 0x119422987710096 0x1e1423884410fda 0x6c388817d0e96 0x1a1417e87608097) (w 0x10743c989e30256 0x98c025840504be 0x2c14332404b83a6 0xccc2bf820d0546)))))))) (q (q (q (q (q (q (q (w 0x1e84202804b0f4e 0xbac54340df883a 0x6ac184863f10ce 0x12c3d487830daa) (w 0xa449e86e082fb 0x41429687290952 0xa2c14d829f02fa 0x1ea4275801b0e22)) (q (w 0x1a9a00dc58b0096 0x6c18988990342 0x1e6c06f841b0d0a 0x12c3d487a10746) (w 0x13ac4b2401b841e 0xa2c28d879b0666 0x12c3d481d30626 0x107410787a10036))) (q (q (w 0x4a454b86a68053 0x12c3d484710882 0xa410686650036 0x146c3cd820f0f42) (w 0x112c54b40df83a6 0x1f8c25686a70c1e 0xe9c1d889af07be 0x19943cd81ab01be)) (q (w 0xa4106820b0a36 0x1ea400d820f0f42 0x74c20e87930096 0x1d243c187850e96) (w 0x2c4c16a401b8daa 0x13541b281930876 0x1532014c4eb113e 0x171c3058221078e)))) (q (q (q (w 0x13f423386310c66 0x840e481830a4a 0x7c40f583550086 0x11d426c83831316) (w 0x37e09486468097 0x1584543417d8cd6 0x37e10080de8343 0x74e086859b1011)) (q (w 0xba2107c47515dd 0x19c3284221833a 0x19e4207877284bf 0x98e20084030792) (w 0x9fe18a83171431 0x6a14fc4530871 0x14f44c342e98aba 0xbf622987ee85d7))) (q (q (w 0xb96172821f0585 0x6a192c0c100b1 0x155c00d43338fce 0xe8609486a8872f) (w 0x1e8a1d1ca570245 0x7e428b807b0f66 0x3043b143c783f6 0xb6c18881fb0746)) (q (w 0xb5416c82190e26 0xf1c49343a3910e 0x1c1d1894302da 0xfd43b143c785aa) (w 0x8641d1801b0f2a 0xf2c4cc87728797 0xf1c32180a30f3a 0x145c3d143c78a36))))) (q (q (q (q (w 0x1e721efc20f0797 0x1dcc3d583df0a36 0x68c039892e87bf 0x153426981c5079e) (w 0x1e7423a836b13a6 0xf7c18086a90a36 0x78415a874d0ee6 0x6c10c82d50076)) (q (w 0xf1e1e383a30f2a 0xf2c43380ef113d 0x15341df829f0f56 0xf1c28d879d08ea) (w 0x1e5410c82d505b6 0x3be16c83a30036 0xe8e22082f50b69 0x6a1e3c1271415))) (q (q (w 0x1f5c18843cb8be2 0x6cc18743cf8e4e 0xf7e4fd86628367 0x1621fac9cf0f31) (w 0x24b220ec117013a 0x39408e44438792 0x1c9c461872281cb 0x89414687da823b)) (q (w 0x8cc00d444b82fe 0x11762aa801a8467 0x6a237c5590035 0x1f7400d44738ab6) (w 0x91629e824488ef 0x6a23fc5710035 0x14f41bc43d587aa 0xf661ec801a86f3)))) (q (q (q (w 0x6a240c5530035 0x15cc00d423b8476 0x8fe11f801a894b 0x220a11ec23d0035) (w 0x224400d44b58a7a 0x12ee471801a896f 0x6a25ec8850035 0x14f445144bf8a1e)) (q (w 0x126e24d801a8983 0x6a261c6d30035 0x14f447c44db917a 0x13f629e894a89f7) (w 0x11a2282c6c70035 0x14f412d44698a7a 0x142e2ba801a84b7 0x6a287c53d12a9))) (q (q (w 0x200c00d451191ca 0x14a64c9801a8a3f 0x6a1eec53d07b9 0x267400d45419162) (w 0x155640d801a8aa7 0x6a2abc53d0c79 0x179c00d41dd83ba 0x156e48b801a8ab3)) (q (w 0x6221edc3db0035 0x14f42bf41898a7a 0x91e29e82468abb 0x6a1a6c53d0699) (w 0x14f41ca436786ce 0x138e29e84e2872b 0x6a2b6c53d1595 0x2b2400d45718b02)))))) (q (q (q (q (q (w 0x15d64f6801a8ae7 0x250a2bfcaf70035 0x24ec00d45818a7a 0xd0e29e83428b0f) (w 0x25a2cbc53d1665 0x221c00d40978a7a 0xfbe29e83ee8b37 0x6a2cec53d1661)) (q (w 0x21b400d45ad93fe 0x16e64f3801a8b6f 0x23fa2f3cb090035 0x135c00d45f18a7a) (w 0x61e0c3801a89af 0x6a2f9c53d1289 0x1ffc00d409b8136 0x17b62f6801a8bf7))) (q (q (w 0xdb2305c53d0f75 0x76c00d436d8a7a 0xd8e29e836283b7 0x6a128c53d04a1) (w 0x14f459f410d821a 0x43e087801a8c37 0x32204ec09d0035 0x74c00d40c98a7a)) (q (w 0x6e20e801a83a7 0xb7c15f81bf0621 0xa4c146826d0b9e 0x10763eb8726857f) (w 0x14462888afb05a9 0x164a29ec4491351 0x11d426a461f8ac2 0x85450384d48c4b)))) (q (q (q (w 0x18c6255898a8c57 0x9f6297827d0a59 0x1bf20a3c1470af5 0x14be39287231536) (w 0xb1a2bdc63b07c9 0x116427e42c7844a 0x21fa1bac33706ea 0x11a438784fd89d2)) (q (w 0x4ac3f686510b2e 0x1c2420d8419114a 0x193c20cca110e02 0x18ce3828059080a) (w 0xbe41ca88a50ce1 0x1c04384871308d2 0xbe6319845300b2 0xf3231ec41b1421))) (q (q (w 0xd041ff809710be 0x1004385833f068e 0x16ec38688bb0b32 0x21c41be839506ea) (w 0x18cc229841905f2 0x1c0438486b10e0e 0x21c204bc059080a 0x1c1438487010df2)) (q (w 0x18f402c84050c9e 0x13a41d7870e85f3 0x20442d881fb0a4a 0xd0645284a905ea) (w 0xbe438986f31125 0xdd620280970e2a 0x1c4c4f485910682 0x1a4404b871505f2))))) (q (q (q (q (w 0x25e20287010e12 0x25e04b812706e9 0x1ee217cc3bf08b9 0x284409143419422) (w 0xdd6094812704be 0x1bfc358870703ad 0xa5c2ca437d8ca2 0x14403a85c6872b)) (q (w 0x20d40298081061e 0x1e743ca8a150e56 0x9a43a687870db2 0xe5420289a680a7) (w 0x15c0a6805900a6 0x136c28982690a2e 0x161c20a855f05b6 0x114c2e0826913ae))) (q (q (w 0x14ea029c5150a12 0x75407c84c507e6 0x11fc2a984590b72 0x14240a6805303b6) (w 0x3e61dc840880a7 0x1c6421e80d910ad 0x1fd21cac321063e 0x215c2a580d9077e)) (q (w 0x145c02b852f044a 0x53413484a9098a 0x145428983950abe 0x14242e082db082a) (w 0xebe029845313ae 0x8941888a5f0215 0x42c42e86528217 0x14ec1d9851700ae)))) (q (q (q (w 0x15f42898395075e 0x275c20a82db03aa 0x14240a684530b82 0x35c187410b80a6) (w 0x42c41d83dc83ab 0x37410d439580a6 0xb6c1348857072a 0x14c08583dd0606)) (q (w 0xbfc16d826903aa 0x14e029810b07ba 0x42e0a582ff05d5 0x1620eac33d0b85) (w 0x9a407c84a90942 0x142418185e281f3 0x18bc51983e48607 0xa4c2f085d70c76))) (q (q (w 0x7940d64395851a 0x110428b805713a6 0xc4c18782db0b82 0x1ad4392871d072a) (w 0x169c290871f0e2e 0xebe0298509037a 0x5741d9c1ff14f9 0x145c02b815d0b46)) (q (w 0xee60de85210626 0xee41ca826b0b45 0x157c2a48135043a 0x14841d782ff0b7a) (w 0xebe28481bd0b4e 0x11042af80cb00b1 0x1db417f85c10b7a 0x9a41d784750286))))))) (q (q (q (q (q (q (w 0x14c289858b0a12 0x42c06b883a8197 0x1daa085c50907ba 0xbfc2e08441114e) (w 0x32c391878f0d42 0x1424134810b0a26 0x215a065c0530606 0x42e55f86a105c2)) (q (w 0x1d9c28989710729 0xb0414b80e10266 0x1484170889510ae 0x42c11281bd0b4e) (w 0x38602983030196 0x64217fc4750d45 0x14242de855f0a26 0xa5c17f83948323))) (q (q (w 0x64416d830f0a26 0x42c070868b0d3a 0x169c29080cb044a 0x14540298303037a) (w 0x3862f381da8197 0x20f409581d7145d 0x1d343c3830f04d2 0x145c02b8a310db2)) (q (w 0x9da070c0cb01c2 0x15c02c815d07f2 0x188c44d85170b2a 0x2cd43a7884d0a2a) (w 0x2c00880150e6a 0x32c2a9805304d2 0x16f42af85c10882 0x14e28480e105b6)))) (q (q (q (w 0x1e5407c88250ccd 0x12a4489853a81f3 0x15c2af80f90b26 0x22043f685150a2e) (w 0x17042de83f700a6 0x38416d8553029a 0x7ba029c0cb0a12 0x9a414b8309142a)) (q (w 0x20f40958a2f00ca 0x145428b805700a6 0xb6c065855304d2 0x9ca029c50901c2) (w 0x1942065c2751482 0x4ac3fe40e18256 0xdd434880dd1422 0xfac2a340f98dfa))) (q (q (w 0x2a4540410b8786 0x76e32787688323 0x1a7a17fc4530fe1 0x1fc2181c393024e) (w 0xe4e28d877d113a 0xb8c17081d50f19 0x1244249833505b6 0x14ec1dd801683ab)) (q (w 0x5240a781fb0402 0x1e04248848f029a 0x76c2a040178406 0x2cc18781d50e42) (w 0x19f4202828b0d7e 0x12343f98a291042 0x53c0a681490926 0x1b7c23a844283b7))))) (q (q (q (q (w 0x53c28d83930efa 0x15041e4814d0292 0x150219ac48d0926 0x1afc2468493050a) (w 0x53c0a4814d1426 0x1ac377834c8727 0xee24883390076 0xec12481c5034d)) (q (w 0x1f241c3860f0bee 0x1df4289878111da 0x150415a87370906 0x16f201dc48d0926) (w 0x151c3c6858d0616 0x102c01d84750886 0x15c00b8393080e 0x12342a083c9066a))) (q (q (w 0x1e243b484910926 0x53435f8a1303b6 0x91a01dc149029e 0x78400b830d0516) (w 0x53c0a4872103aa 0x9261d3852a848f 0x11d422187f10f19 0x91c02b851b0efa)) (q (w 0x3ac50986050882 0x53c0a686bf0e42 0xefc18142478292 0x223c23986df0cfa) (w 0xb0c123821908c2 0xec39081d501d6 0x1da4249848d0d7e 0x5240a681db0f12)))) (q (q (q (w 0x5c504403b829e 0xcfc56d877c83b7 0x7bc0a984a70a32 0x5c247848d00ee) (w 0x1da401d851d00ae 0xa2c41088de8077 0x91e0a68149029e 0x1c241238a1d0eb1)) (q (w 0x129c47043038076 0x53c1e48403067e 0x123c0a68149091a 0x124c246850502a6) (w 0x1afc06087690676 0x1c240a4814f029a 0xc3a01dc3030076 0x9a4123872103aa))) (q (q (w 0x30440282748607 0xb6c17a869f01f6 0xc0c17f86df061e 0x1afc01d8269048e) (w 0x91e0a4814f029a 0x1a7c3c080fb0051 0xc3c18982f503b6 0x146c509877d08ea)) (q (w 0xec17f86df0a3a 0x1c2424684930a82 0x5340a4814f048e 0x15c00b83128053) (w 0x13fc1bc40298052 0x11544d640fb8676 0xc2e4568ac48607 0xce421c80d909f6)))))) (q (q (q (q (q (w 0x124c2a080fb0676 0x5c408430d891a 0x5340a482ff0dbe 0x3ec181869f029e) (w 0x124c2a080290516 0xec1238709091a 0xc440ed8780866b 0x15c28d877d10ce)) (q (w 0xbd41868441066a 0xa2c07d83030d3e 0x150417f86df0052 0x53401d8493091a) (w 0x91c3848149029e 0x25a41a288188053 0x76c51c878102a6 0x284c18783110516))) (q (q (w 0x75412387090a3a 0x53c0a686bf0e42 0xc4207dc0290292 0x75407d8057002e) (w 0xc4207dc0290e42 0x91e014872103aa 0x18741c2856b0899 0x105c4d78867150e)) (q (w 0xa74255877d14ba 0xc3c14589690a36 0x15c3c0851d1426 0x864123801703b6) (w 0x3ec23085fb0dbe 0x120c014872103aa 0x5340a781490d8a 0x1c9a00bc03b0842)))) (q (q (q (w 0x76404140298faa 0x3ee14b8a6a8077 0x1fb20a4c28b0501 0x5c299414d802e) (w 0x75600b8870829f 0x220ecc0171149 0x5c22f4009802e 0x33e00b80ce83b7)) (q (w 0x269a123c0170761 0x5c4ef42ff802e 0xcd600b89ee861b 0x285a017c017005d) (w 0x5c4e34339802e 0xcfe00b857e8677 0xac21a6c01710d5 0x5c00742b1802e))) (q (q (w 0xaae00b82aa801f 0x74a1bcc0170fa1 0x24541e94017802e 0x22ec20183e10126) (w 0x47c01f8073068a 0xfac51b41d38246 0x2a1c433830f0622 0xffc1df8332870b)) (q (w 0x2d605a82750432 0x52c154802f00fd 0xcce1378312805f 0xe1e39780c10d9d) (w 0xb8c3d8844b0209 0xebe0e086e68727 0xc6418b83150d75 0x9fe13f86e48763))))) (q (q (q (q (w 0xc5446143b98a3a 0xf0e28b87450636 0x114c25d84e9054d 0xc6c18b889f0ea2) (w 0x1d141e1874d0e82 0x146c1dc873d0a2e 0xec4397427f84fe 0x153213fc27f0e66)) (q (w 0x9fe13f83190636 0x54c14480a90d9d 0x1cf413f82190946 0x1bfc18d83150772) (w 0x5ac19d427f870e 0x3a409042a7805e 0x5ac004431580da 0x5ae0b9865e8013))) (q (q (w 0x1b8a18bc0130e4d 0x234413c8a1d007e 0x1ec218cc27f118e 0xa4c189431b852a) (w 0x7fc23343878416 0x1c9a1d8c1c90406 0x1e9438787a30dea 0xccc383894e8773)) (q (w 0x25ec03b81ef0262 0x4ac571433384fe 0x2854424870b0956 0x1f54379820303de) (w 0xf4e09586f28787 0x1f541e18069145e 0x1d403785c680d3 0xadc159406f84fe)))) (q (q (q (w 0x222403781f10326 0x212410c808d049e 0x1e8c376827704e6 0x1dfc368870f15fe) (w 0x1a643e82db00d2 0xc4c03881e70631 0x198a037c0c10246 0xd4c2c840758252)) (q (w 0x22159c4b1093a 0x24843044009805e 0xe94214842f007e 0xf2420584071066) (w 0x2a4c364402f84fe 0x6ca18cc131026e 0xdc43cb43c381ba 0xf2613f88fa86e3))) (q (q (w 0x22540bf88b30159 0x1dfc368841d079e 0xf7613f86a50e4e 0x29da1f9c41d061d) (w 0xf3c16283f783ca 0x102620e86a50e4e 0x264141828b1129 0x1a9407e8727013e)) (q (w 0x2a5453b409981ea 0xf3c10f81bf02fe 0x47c16182c507e6 0x1a94393877f0da2) (w 0x1d7a1e7c27f083a 0x26438780d9118e 0x1056009882c8133 0x115435280c11155))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c1ec80990872 0x16ca20cc70f0ebe 0xf6411e846f05c6 0x110422987270f4a) (w 0xf6420c80990872 0x11dc27282e8847b 0x10fc11e8015000e 0x1066006809907b2)) (q (w 0xba4326851d1059 0x5400384770832 0x3404c83d9047a 0x297414f87a4847b) (w 0x26409387270d4a 0x2b0a20cc0a30432 0x264214c43908aa 0x15a20cc4190146))) (q (q (w 0x1d7c11c870f0b92 0x28c00689990a36 0x105220cc4190132 0xf3a11cc00d0472) (w 0x28fc0f543cf9302 0x1e620f5c27f106a 0x106416943dd87ba 0x114c42a44158132)) (q (w 0x257434180a70b42 0x2a405282650ebe 0x29604c841512f6 0x29402b86fb1331) (w 0x15a052c099001a 0x2643af86fb10a2 0x2a942e48b0a814f 0x8e438780c10806)))) (q (q (q (w 0x2943af83bf014e 0x1e62052c4190132 0xefc21440a788ea 0x49c1e742398a96) (w 0x10562e988c084cb 0x103c07380730a8a 0x47c0918403081a 0x1b443c88aa51176)) (q (w 0x106613f80b30efe 0x39c039853f0829 0x100c11c840d081e 0x106445d811f0246) (w 0x1b440428791154a 0x29439380990efe 0x1a0c3af80b3047a 0x25ec02b851d04fe))) (q (q (w 0x9943af86830166 0x26611e80a5010a 0xa0a052c2db1211 0x111c4844239924a) (w 0x5bc17181b2847b 0x1d2132c0990e4e 0x9fc3bf86d103ae 0x996132801300ae)) (q (w 0x5400380f315a9 0x75c02b400d801a 0xd2c3af440f84fe 0x9943d2800d0132) (w 0x294402400d824e 0x47a052c29504ea 0x3cc052426582de 0x49c505868304ca))))) (q (q (q (q (w 0x3604c800d0e1e 0x282a052c09910ee 0x29605282658256 0x1dbc052838d0cc5) (w 0x29604c800d0d4a 0xd2e0068085079d 0x198c1a58013081d 0x1b4405986830256)) (q (w 0x47c052870f0efe 0x1d7c00680991476 0x1a941c6876e814b 0x4ac3318099001a) (w 0x1c3c505811e8697 0x15c28d83dc871b 0x1a0c042809b0812 0x29404c8a3b0696))) (q (q (w 0x28ec1a5838d001a 0x20ba006c00d0132 0x9fc346409984fe 0xd2e13f85cc814b) (w 0x174a001c27f0005 0x9fc2ea438d84fe 0x103e13f860e87bb 0x172a20ac27f0b8d)) (q (w 0x9fc457441984fe 0x10f613f885a8853 0x55a0d1c27f0345 0x9fc462415784fe) (w 0x112e13f89f48887 0x289a226c27f143d 0x9fc52d445984fe 0x118613f89b888bf)))) (q (q (q (w 0x11b2078c27f01e1 0x9fc429446d84fe 0x3b613f80ec88df 0x2b2239c27f129d) (w 0x9fc21a40ad84fe 0x10ce13f8432886b 0x75a11bc27f046d 0x9fc0d641d784fe)) (q (w 0xb9e13f82e6835b 0x182241c27f0bf1 0x9fc025406184fe 0xf613f803c8097) (w 0x74a110c27f0441 0x2bfc13b41d384fe 0x75a13fc70f00ae 0x1236324869d0d16))) (q (q (w 0x48415dc2bb0621 0x124606e82c4891f 0xc44187820d145d 0x1c9437a879c8927) (w 0x9e2250c79f0e1a 0x2b43cf44a7844e 0x68a258c6dd0f16 0xdac4e984d3038a)) (q (w 0x61416e8abc8347 0x61629883130622 0x173a0e2c1bf08d5 0xc4418982f30542) (w 0x2574339446b90c6 0x136e3d88668898b 0xe6c1a2847d08dd 0x10264c0840889cb)))))) (q (q (q (q (q (w 0x1ef446c855f05f1 0x13ee22f85ce85f3 0x1426161826d023d 0x852222c0410889) (w 0x30408b421589d6 0x19d409286548a67 0x147402b895d042e 0x2ac443042178e62)) (q (w 0x150628e80570a7f 0x15c2a08a9d0d85 0x64c10b86410a3a 0x3043f542178276) (w 0x18da2a0c15d04f2 0x146c28b8645042a 0x2184361854100ae 0x12ac4268592842b))) (q (q (w 0x11742af85170c6e 0x8543a985b70e9e 0x1acc1748219059e 0x64c10b862309ae) (w 0x85609d813f0642 0x86410a854100ad 0x4fc26b82e90d66 0x85c311813b0642)) (q (w 0x12e0258624842b 0x11762898b010c6d 0x13641b5853f0e69 0x188c22e864508ea) (w 0x4ec10b821500ae 0xbf439a445d8326 0x26ac26c875306d6 0x145c322863708ea)))) (q (q (q (w 0x64c10a845d0a36 0x85610b86230276 0xdac2e084530e69 0x11d44d584d90ea6) (w 0x191410b86230326 0xcb428b895b0c6e 0x146c0dc81cf0276 0xb8419e445d842a)) (q (w 0x260c3a982c10b82 0xc8417482190656 0x6e44ad81cf08ba 0x4fc0c9851b0a2e) (w 0x85435b813b065a 0xcf413386c28373 0x260c3a985c105fa 0xcac09f82e90432))) (q (q (w 0x1f5209fc6b70642 0x1502133ca390516 0x4fc13386b3044a 0x5140e78637103a) (w 0x6d428984df0296 0x1adc0dc80570376 0x188c09d8193042a 0x116c083413b842e)) (q (w 0xd141d241078fde 0x516596870e827f 0xa6c0a5c24f061d 0x96418741b58456) (w 0xe920dcc56f0536 0x3120ddc0730692 0x11241ab40c58832 0x1a920e7c58b108a))))) (q (q (q (q (w 0x1eaa10ac6ab06ae 0x7e402b4087810e 0x91612282d6842f 0xa5448484470051) (w 0x99e101847284b3 0xb061a5861106e5 0x26ca16bc0730879 0x1362010c01f0042)) (q (w 0x9e2195c045008e 0x6a402b432d844a 0x1b040e9876a8353 0x1c1436b811e867b) (w 0xf542f6434b86ea 0x2d614a80b486af 0xdce0b2838d0bdd 0x197a196c0c10659))) (q (q (w 0xd8a21ec70b11a6 0xdb21b1c55f0432 0x10543144145828a 0x1dbc1ef831686db) (w 0xf61d6803c862f 0x139a1efc07704cd 0x4c40f84447824e 0xb8c1c244498266)) (q (w 0x116e54383c4870b 0x32a07cc0c101f1 0xf74313445d94d2 0x14040f7447b88f6) (w 0x29e43c344d783e2 0x1406074884089bf 0x194a28dca2b0c91 0x1bcc44a453f8256)))) (q (q (q (w 0x150612f86910256 0x15160eb853f0ce5 0xed22a9c127136d 0xe3406a87b705be) (w 0x147434d40d5882a 0x15ae4568b0a876b 0x2c2a2b7c97b1615 0x15ac2b7811904ce)) (q (w 0x145438f86b50e4e 0x4a450643b5876a 0x15022b7c12b1416 0x21fc405454186ea) (w 0x1dd423285c109d2 0x15ac16d82e309ce 0xed43b7871d161a 0xe8433343b58a2a))) (q (q (w 0x15ae5948a0a8743 0x15f624384890a59 0x17d22bfc077091d 0x11720d2c1a5071a) (w 0x163616f82dd0416 0x82c03680730869 0x16562198123040e 0x2fc230829d1111)) (q (w 0x25ec456848f061e 0x2114396459980ee 0x110422a84530e8e 0x16ce29f8a0e8b47) (w 0x124c1e9c3d3061d 0x1a4438782e10927 0x4ac4db884a8b73 0x1726113846e8b8f))))))) (q (q (q (q (q (q (w 0x47c09182750212 0x22d432985c70142 0x1bf406b80c10b46 0x3ea050c4210d6a) (w 0x89445040fb8182 0x168e39587130d52 0x59a2c6c58d1461 0x1c422c844d0bde)) (q (w 0x7aa2e3c48f0622 0xa8414e85c71522 0x142444a45c7833a 0x45a2e5c0dd05c2) (w 0x1be37e80d700de 0x173609882570da1 0x47a083c1070aa9 0x282216bc12305ae))) (q (q (w 0xf7c3d1455580ee 0x1c9a2e9c7870db2 0x175638f86b507be 0xe9c4bd83fb1469) (w 0x22221fdc40508e2 0x48415d844908c2 0xa744bd80bf00ee 0x45c1fd84df1096)) (q (w 0x15c2ea85d308a6 0xfee1da85150a3a 0x1ec42e380231069 0x80c0c0877f0f32) (w 0x48415d844901c6 0x17541fd897b00ee 0x145428e80570ba6 0x60628c8269092a)))) (q (q (q (w 0x29dc09585cb04bd 0xc3c06b86f30436 0x1ad42e442bb8302 0x27dc13a8123023e) (w 0x1bcc50584df8212 0x45a28ec375024e 0xed40c085a30142 0x165413286488143)) (q (w 0x16e443f868b0d3a 0x170427480a105c2 0x145415d82db083a 0x14741da84530302) (w 0x2860c083b50842 0x168c51881a10e29 0xf1c26f42658e8e 0x9941ba8087052e))) (q (q (w 0x145405083b90942 0x60428c83b50842 0x594000822e8143 0x173c2f285fd0196) (w 0x2d1c43182f30416 0x1bc39688491462 0x1ad439586fd01ae 0xee405084950e3e)) (q (w 0x61fd81810a2a 0x1ac4126808d0159 0x172c45088ab0e0e 0xc4410d817f01ba) (w 0x45a037c747061e 0x1bc1ba808701f6 0xfec1dc84a10002 0x60c085190a2a))))) (q (q (q (q (w 0x189c21d847906bd 0x21e08f82d701b2 0x10ea050c2e10921 0x32e06c80dd15ae) (w 0x14aa07dca5300ad 0x16320c0c4e9046e 0x89442482970bb2 0x1e443bb86c90e16)) (q (w 0x8de23085ce845f 0x9960cc84f309a9 0x38c10f815703d5 0x20fc4118a5f01ce) (w 0x1e7436c878700ae 0x135453984d883d7 0x18d431f83e5056e 0xaee16e82df0bae))) (q (q (w 0x364075829f0ee5 0xefc114821f015a 0x1b643c385470a92 0x6640e484d486bf) (w 0x66428b81ea8333 0x1e1c05d82bb0622 0x1e7423a85210db2 0xed639585130f2a)) (q (w 0xaec0c181791315 0xed423a830f0626 0x1e1c29085130f3a 0x1cac00087950db2) (w 0x45c05980608577 0x173c09486870cce 0x13a429684af024e 0xc2435484650b82)))) (q (q (q (w 0xb6c17082dd05be 0xed639586d90f0e 0xed61da8a231589 0xed41ae88950741) (w 0x10c1c643a18e56 0x47c09084d9003a 0xf9411482b9056e 0xb7c2eb81410c7e)) (q (w 0x32c3b9404385ba 0x2b415e8ae706ca 0x6e4114854307d6 0x4ac31f868707ca) (w 0x83412a8667082e 0x2ec021831106be 0x11d43d586d90f0e 0xc4c10580428373))) (q (q (w 0x1e7423a81b9061e 0x1eac15d87a30742 0x1e1c36c87950e56 0x17c09041b98002) (w 0x2bc05582e7071a 0x5042e7811300c2 0x2ae1048aec80c3 0x2ac03081d715d9)) (q (w 0x49c34482a30626 0x14843a382dd05be 0x2ae36e878b0e5a 0xbfa057ca0b13ed) (w 0x138c229845703b2 0x19c0b9861301b2 0x4ac3298113824e 0x131408b41d98e32)))))) (q (q (q (q (q (w 0xb6c0ec851700ae 0x194c0eb8a0883b3 0xc3c301812b04ab 0x76638f86b503b2) (w 0x58c2c780231175 0x11d41a289b3093a 0x19b42ee81170bd6 0x78419486810cf6)) (q (w 0x4ac0898648856f 0x415b81270d2e 0x5f409383988227 0x44c02b848f00ca) (w 0xa5c15182a10612 0xb7c16e82e105b6 0x11d40ce89b080cb 0x1a84345869d0227))) (q (q (w 0x196c089417d8d46 0x4a4330865f0c96 0x15c10081ff02fa 0xb7c03283130a2e) (w 0x14840dc82e105ba 0x1960ec80010a26 0x7f40be83f70141 0xc44290851700ae)) (q (w 0x44e18782a1053a 0x145c02b82010399 0xc4415181130252 0x40ec8065061e) (w 0xa7a032c5130372 0x8a42584113877e 0x49c35580dd1142 0xa7415182a10d12)))) (q (q (q (w 0x19439680ab061e 0x108a032c1b90a26 0xc2447685310396 0x2ae255829d0542) (w 0x158c2eb81810b79 0x81c105855f0aca 0xb6c0558313153e 0x1c9c25586b50e3e)) (q (w 0x439181b900ca 0x83429f417d899a 0xc3c18886030303 0x13bc0eb854e8397) (w 0xc2409588ed0ca6 0x180c14b829d0542 0x7360e586b50e3e 0x17ac38e856f02c5))) (q (q (w 0x159432985dd111a 0xd74103820b0abe 0x7340148313153e 0x50c318811d004e) (w 0x72c16d817d0e4a 0x1c7c35a87230e4e 0x47600080650372 0x19ec33680ab0cfd)) (q (w 0x2aa0bec2a30d06 0x49c20e868b0d3a 0x5f6266817d060a 0xd740e6c1290cbd) (w 0x2b120ecc7910d42 0x18215bc41d0faa 0x1dfc34184b310ca 0x27ac2c981290da2))))) (q (q (q (q (w 0xadc23285bf0abe 0xb7417082db03b2 0xe620ecc31305be 0xade093841d06ba) (w 0x5f6170817d03b2 0x766050844514ed 0x132124c4e90491 0x81c32381d90252)) (q (w 0x1a0c33d820d0406 0xae615082a3053a 0xaee352820d0731 0x10400e82290349) (w 0x228409981e5037e 0x69605088ab14ee 0xae40d281270575 0x13340be830f0622))) (q (q (w 0x47400080650372 0x170c0528a5882fb 0x50423284e909da 0x19fc02688ed022e) (w 0x1a04341867b0cda 0x17ac0eb8162809b 0x177446180270c92 0x1a7423a86310256)) (q (w 0x107440986a30d16 0xa84184804d052e 0x13409382db0546 0xb6c15182a10612) (w 0x13616f82dd05c2 0x127415cc0271395 0x82c31884750bba 0x1a2c34e84ab0faa)))) (q (q (q (w 0xaf620e88130d46 0x2194331820900c1 0x1b443bf86830252 0x11c412485c28413) (w 0x27844f584050abe 0x8241ae81cd0956 0xb6c05782bd08ca 0xc4c16f82dd05c2)) (q (w 0xb8402682b7009a 0x177415c88c2809b 0x11d431881990406 0x1a0c33d866d0cfe) (w 0x18c43bb40af8d02 0x7e41e780ad02a6 0x64c02e822900ae 0x22840d288230266))) (q (q (w 0xaec06e80a114ee 0x7ec18782a1053a 0xa8405781270622 0xc44518829d0546) (w 0x4740be804d061e 0x13600080650372 0x1d1c055835d15d9 0x1e9436e878b0f2e)) (q (w 0x49410a40ab899a 0x8340d286890cd2 0x2ac18783110546 0x1cb400081b9099a) (w 0x2ae032804d0f4a 0x17ac23088ad02c5 0xa5c15085dd0b9e 0xb7401386dd0f16)))))))) (q (q (q (q (q (q (w 0x14aa057c72d05be 0x103a044c08909da 0x27ac20b83e906a6 0xb7405783130aba) (w 0x18c436e878b0e5a 0x1e5c3cf84751186 0x81c2a740af8f4a 0x28c4511829d0542)) (q (w 0x224057830f0622 0x11d431888c3004e 0x1e944e480ab0f3e 0x1343cb878b0dba) (w 0x9e03281b90002 0x1360bf829b00c1 0x9a406e82e50549 0x1a1c093806f0d52))) (q (q (w 0x6640f581e1009a 0x41423a830f02fe 0x1e54395879d05c6 0x169c00087870db2) (w 0x1362898521004e 0x17fc2d884f30bc1 0xa84093822b0e8e 0x1c7c2d38603052e)) (q (w 0xe0406940618d6a 0xbcc1f0844309e2 0x18418788930b26 0x151c4318549012a) (w 0x1ad439187250286 0x42c20740618ac2 0x11d42eb81170566 0x196340866d0cfe)))) (q (q (q (w 0x14ec23884a911e1 0x25dc03180c48113 0xca4345864901ce 0x48c53b81210116) (w 0xeec1d380010aaa 0x7240328089024e 0x16c427484890712 0xa5c14e82a30882)) (q (w 0xc3c42281fb02fe 0x1841718561020a 0x9c0008513009a 0x6940948214809b) (w 0x255c33385a7099a 0x1863d1872b020a 0x103c25683f10939 0x2a1c0d583810ace))) (q (q (w 0x1e74275847510ce 0x414187817f00c2 0x1e5439587a305c6 0x45a030c7870db2) (w 0x13dc0a08063814a 0x213c43182a109ea 0x1c9c3de84ab0b26 0x158438f86b50e46)) (q (w 0x504031859080cb 0x12243c886c90a4a 0x1b4427c40638392 0xf9c22581168113) (w 0x22425587bd0f5e 0xc3c14e817f00c6 0x16c40e488450712 0x414030856105c6))))) (q (q (q (q (w 0xacc1f187c280c7 0x13ac3c884750a8e 0x16c41c481c900c6 0xc3c422817f053a) (w 0x1941718561020a 0x9c000804d00c2 0x23410f80ac804f 0x212a026c11f0586)) (q (w 0x1cac09386030e36 0x18655684e708ca 0x4a402b81d70cb1 0x18e3b386c10a2e) (w 0x1dbc25581291605 0x3ac3b9876b00c6 0x18600084e700c2 0xf5408b88c905fd))) (q (q (w 0x218414f8453077e 0x18e0008723004e 0xb6c2e086771119 0x18c39384530396) (w 0x4395872d0e46 0x282450d879480c7 0x4a4515866680cb 0xd9408b80650f46)) (q (w 0x1e543d580cb0d52 0x4ac246406581ba 0x29650d83288113 0x86c34880c114d5) (w 0xd940528a088157 0x45c3da84530876 0x364000829f077e 0x1ed408b40a581ba)))) (q (q (q (w 0x11543448439077e 0x294056c6ab024e 0x364031806501ba 0x1922052c00100c2) (w 0x12ac09582bb12f2 0x374352881f0cd6 0x1a0c515867e815f 0x2bc09481270c8e)) (q (w 0xefc08b87b50002 0x18c03280d9053e 0x294000806101b2 0x4fc08c81d2814b) (w 0x19405280ac815f 0x4030806301ba 0xe3c29c406181b2 0x1964568a0880c7))) (q (q (w 0x47c50781730a7d 0x4ac47440a580c2 0x1f2c05980ad8d0e 0x32e3b98117023e) (w 0xd7402f845f057d 0x184065410b823e 0x4ac32f40cb814a 0x17c06a411d8cfe)) (q (w 0x1a0c15183f280bf 0x35618b812b0252 0xd1415081631031 0x17ac06a811d13d6) (w 0xc640b9806d0832 0x2fc05982690002 0x15c090811f0172 0x22b425f85050abe)))))) (q (q (q (q (q (w 0x408b830b0c9a 0x1840658065004e 0x58e2b5870e81ab 0x48408b88c70a81) (w 0x35603080a501aa 0x1c2c058810b0239 0x48408f87770d92 0x2e402f8b2a8217)) (q (w 0x1b743c5811706a2 0x2943ba87cb003a 0x18406580d5023e 0x196c1b4840e814b) (w 0xe9c123839f0cc2 0x1014205840708e2 0x4741ee834511b2 0x48418c817300da))) (q (q (w 0x40417c80748197 0x32c08e83bf07f2 0x2cc090801d02e6 0x12fc229864d0172) (w 0xc2c3268367015a 0x19408b80b30242 0x1a22032c11f020e 0x2b1c08b80b30256)) (q (w 0x4032811f0242 0x1960528061004e 0x1c4a03ac5330df9 0x17c07040a58a66) (w 0x231c05c87070d62 0x1d405281171422 0x19408f8121003a 0x1424187405f80c2)))) (q (q (q (w 0x2e40e240618e26 0xb14161830f02fe 0x9a408b8105023e 0x1dcc17180eb00c2) (w 0x17c01387870e56 0x1c7c094825480cb 0x175456240758d6a 0x19e203ac4e700ea)) (q (w 0x3ac18782a3024e 0x1d6273807505c6 0xc2a03dc07b00ad 0x19602f806500ea) (w 0x2374074816108d9 0x1bf406b88c7143a 0x9c00087230e3a 0xa8c223867880eb))) (q (q (w 0xb8c0758773061e 0x197c09486a0814b 0xb8c05281b2815b 0x4642a988ba814b) (w 0x1c74273836b027e 0x14f409386928197 0x1c94065888f0ce6 0x29408b87230e3a)) (q (w 0x296032805f0002 0x32e40780eb0e05 0x1d6395886300e9 0x1bc06588c706e9) (w 0x294250811700ea 0x19602f85a700ca 0x10ec20a83a301e1 0xd94023808b017e))))) (q (q (w 0x36421080af03a6 0x9c032805f022e 0x439186b50e3e 0x105445b846a80df) (w 0x1d6431806b08b2 0x23b44d7807d0a7d 0x145c39384eb0956 0xc2c392807500ae)) (q (w 0x7408b8a0f0172 0x17c037811f0242 0x1c8c39586b50e3e 0x11c160406f8002) (w 0x11e4bb83a506fe 0x115421d8365015d 0x108436c87950d52 0x1f606e811701b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644890810),(1,1805962143481282566),(4,1121499123834781831),(6,16107331696),(7,98967590600871),(9,1080966727188471920),(11,9335174024612338483314),(13,124259444605014),(16,517972787932028935),(19,16644522099),(20,1080966169043075119),(21,1121499123834839191),(22,136903225057464),(23,20106906160966786723153420287257755654),(24,139100771770541),(26,62870636635062723996123271),(29,62871116281949231200190600),(30,4169369532457470410769),(33,20605468108577185721562238706178654242),(35,17614360255194815228671485333272117254),(37,20605366676720917908702815054700265506),(38,284758551490931217715052167194),(40,960671695807917995167299452962),(41,139104395567159),(42,15906463915),(43,1425454),(44,1491030),(47,16644522108),(48,9150404781666843713562),(49,76473561182727483963441355),(50,16644784314),(52,1117024664419745839),(55,16644522042),(58,309521583516948913874618408966),(61,79724190687278),(62,614087780800688097321334300699),(63,1121499123901980838),(64,391845606865551379),(67,36558212041307854597327726159541321750),(68,85772175007772),(75,119309226369078),(76,264949393471234821048244518918),(77,102816619323506),(78,1017933375104016498),(80,3959767069),(83,8855491060922825105507),(85,9150404801459864952860),(86,126450682527760),(90,76473745082632744527650841),(93,56631425966121),(98,212942008510136900825406062598),(99,9298212941231439978587),(100,1139513521807401075),(102,12215058583),(103,98968060395688),(105,563016481593196636),(111,707148707669598232),(112,100065826226192),(114,6107619347),(118,14942272559708702466054),(119,74961887160650264221007992),(124,102266795909143),(125,792727002435403815),(129,74962034928281273683026010),(130,8389091376),(133,8486321991167827730458),(134,1139547609688113266),(135,76473745587108477003858034),(136,284756435538809090376894529542),(137,139102919016531),(139,1523798),(142,126450682494992),(151,80273610948643),(156,58639802162356030840946826),(157,94018043199622),(158,873796743799586950),(159,56630687907854),(160,14905419600110310195234),(161,8634112156672665083962),(162,594281949503914148650256588912),(163,9335174029561080242357),(164,100617260679225),(165,3758530611),(166,139103053611202),(167,1139543211440218306),(168,107214464712872),(171,255045873156951779398740230154),(172,544992183451983894),(177,1080963973643427856),(178,10847144907794660253702),(179,10847144912192706764806),(181,126453501706266),(183,1080983769819512859),(184,8634112154473641828406),(185,213009),(186,5111635216467800335646038409986182),(192,837753650914213937),(194,297139765346391497843291848738),(195,842273745968218226),(196,623997044287575753677247668339),(198,3948067134974747607087),(200,824185123242172430),(202,15053083657681976754216),(205,14905446625006609326090),(208,4612231017211802509372),(209,264948790447220592726694248454),(211,10994736881380184383498),(212,102815948431406),(214,284758551601791844287768707086),(217,100609340956698),(218,11289668611578869784594),(219,97318390079534),(221,6912819207),(225,9187514498132384464943),(231,47152719195987749615919164),(232,9298194903193631940710),(233,4206321569051258929174),(234,136903761952962),(235,54978735783953),(236,262473513650940997178052902941),(237,972891882144678045),(238,1139547609687883890),(239,62127104729102),(258,128653061865498),(263,4612203994514123972699),(264,4464630041924447559767),(266,9298276037809067155484),(267,792727004046802990),(272,309517352276634317415055220770),(277,11289668611578937106450),(278,282280554095039643588122443794),(279,72544035498873317229379643),(281,100617462112370),(283,247605841431574934802063908870),(284,101167352135706),(285,102816619585650),(286,32439351566361),(287,102816350888050),(288,950361788171845811),(289,3691102215),(290,465521978768795551508016021619),(291,116562259886225),(296,14630674533),(299,62125561430054),(300,1080966168841674777),(301,6863013045421294633075),(302,9335174029561348661427),(303,100065222246415),(304,623996741244076763269453725712),(305,74961444281133517314244630),(306,563008783870550061),(307,508961736628649998),(318,2434168959531839468935591106019362),(319,72544035498902454085812246),(322,517970588104065111),(327,50033617985565),(335,139102919475354),(338,614054529363309102598229131288),(339,9187320822454533054599),(341,6899915544067912818842),(344,1121498023584948377),(345,544999333499256905),(349,1080949682743943196),(355,4243233054552609906714),(363,224854087581718),(372,124258908258418),(373,9335169523759611019379),(379,2515266397298923014271456770277404),(382,16980336835),(385,120410617634973),(390,842273747646120104),(394,745483),(395,8855419040716410716272),(396,15435751459),(397,68723436609561),(398,15436677319),(402,12214263831),(404,126450682527768),(405,58830448975883),(406,517961789863288870),(407,126454374121496),(409,12214206511),(410,6899906535768945041562),(412,8043591158639566749851),(413,98967590625448),(414,8486484121303363805206),(415,6936818041063652671602),(416,100065759420475),(417,8634031105628100214899),(421,119858981683222),(422,121510733349058),(427,1121520566727778418),(428,6107512851),(433,74055340563570306096980055),(438,1625818158386462726),(440,76170812655968332265775191),(441,252553672137058329290067755014),(442,12215099446),(443,990912328303599755),(444,1121523864255873208),(445,128656552321162),(446,100065222246447),(450,309521281802300121994276331554),(451,7583752233),(454,1823976541990764550),(457,37783175091530654948974638),(458,168799994745476685738199031603118953824290),(459,134155586650226),(461,517970588104056854),(471,2150183024433192946639856491315210),(472,37480722140563735369343010),(473,163354147403327258089220857231943164805154),(480,1121530462131069129),(481,100609340956701),(482,1053921485226065969),(484,247614305093047990154204168202),(485,842266599142613106),(486,2332724718724998253256490438705158),(487,8855274910680901091346),(488,12470404365078758055954),(489,136351656845372),(490,120410819158130),(492,120410684416114),(493,1017933374499733618),(494,1841990940500246534),(495,62129118240802),(498,112434676557185976996626482),(503,8634062599486658658419),(505,1080966175620202552),(506,9150666053128802877545),(510,1035927975759634514),(516,1080966175620202543),(520,15704219683),(522,1751918947952836614),(531,544992186337779753),(532,1824007879146037254),(537,450392402021449762),(538,2028387053914156230609478617219078),(542,1035927979517853783),(548,3154403342),(550,16616587303057544092882480982233595910),(556,1823983689890152463),(557,70727473672762767750692913),(558,16949685325883951595234815622439567394),(559,1751930493898776586),(560,1751932692922064902),(561,13429788193594314203180),(563,307042983687456028022492430370),(564,9335169523761758806131),(566,34456525915544701768908806),(567,27202970916779489044348943),(569,450386354170511374),(571,7158178972145177116786),(573,34458297014635613919461382),(574,63227757641747),(575,139104933027954),(576,134704335839346),(577,143617366974359995321851920390),(583,32438814629902),(585,136351656583228),(589,124259646742642),(592,9298276034512546087018),(594,136905641074802),(595,517944196267687955),(602,9298280537014675341427),(603,1017928977057505394),(604,13282160193960348811304),(605,1139547610761887858),(606,842273746773524594),(607,1139542662825287794),(608,9335169523761758765171),(609,124259109585010),(610,837753099413569583),(613,1080992019110232232),(615,119857035821072),(619,8855491099951125282830),(621,1134986274894446608),(622,66524144853009),(624,7158165463545855164550),(626,2332732146364311439159080280834063),(627,119859250954267),(636,277331515939561726010775109666),(637,247604632505755320172889169930),(638,15905726481),(639,116010826260627),(640,2028466291749516060052333485318150),(641,139104597401805),(642,1099002568523808882),(644,270248417060904986),(645,1121520564580032626),(646,1080994218401956012),(647,6899902034917157068915),(648,58639839069350577686233202),(653,5756032731473041350684),(655,1139547610090455154),(657,130306826453197),(659,1053962721878532243),(660,1098984973653106802),(663,579425458483194323611368767535),(666,76473192009125538680750227),(667,1121528813132144856),(668,9335151511563212128460),(670,563008783400542234),(671,102264849514512),(674,6862639187271681851416),(680,68727060521007),(683,626472622134709627167352127603),(684,1139547609419415666),(685,1139534962821079154),(694,7785363769252576936051),(696,76171477238698530349047922),(697,623996740100554288130782445682),(698,124255217016946),(699,8080516178032161120403),(700,2028471242300489109506482273075206),(701,120897157294488381219569714),(702,7584129072),(703,3959816239),(704,851280397144834163),(705,986391134678147211),(706,56630687973431),(707,107214867447922),(708,1859759),(714,4169414553060380000278),(715,1139547061341495411),(716,36573695784003431335059490),(717,842273747041992818),(718,9335106464020589805683),(720,9298001285247925452954),(724,1053968771272278030),(726,9335174021863693779058),(727,100616656707630),(729,102258473885712),(730,14315236406133789261858),(731,1139547610090717298),(738,66526292402226),(741,3959873565),(742,131944549793827),(743,14315123789751604543522),(744,2312442301262406305528384630046738),(746,131953878057007),(747,15089887040847405711394),(748,66528037232687),(749,75264229273503114548084790),(751,563012083009732650),(752,14794739135668052885538),(754,3186983),(756,3186987),(760,1103481976277581939),(761,6899902032168378056819),(766,3186995),(770,517964540790104090),(771,80273610948709),(773,986399379404505203),(774,136355885244595),(778,3187027),(779,108807751488354105707266086),(780,3318099),(781,950359589014364275),(783,563016481593163832),(784,8389066805),(786,517973337956999210),(789,8486484121854327742506),(795,1080944184179867760),(806,15705358563),(814,1035930179346825318),(855,100616656593031),(869,481941791085092944),(877,1135035763588563019),(886,1117024661197946937),(888,517972787127312443),(889,136351656902713),(890,68727597391927),(925,1139540460647653546),(931,138550948626493),(984,8389091384),(990,544999334170386520),(991,1035947773545725979),(992,1117012564556808282),(994,1035927976699158551),(995,100617260548153),(998,463901001410535466),(1002,7583760431),(1004,101167351095319),(1005,2150183024130998385228195511517224),(1007,66524144877606),(1009,131955892592797),(1012,1139513522008596634),(1015,14765744323),(1019,8855491097758612021302),(1021,2029367053930761338907),(1024,100065222516762),(1027,9335174030109896622264),(1033,1035930179346415677),(1039,1035930179346415643),(1043,8486484158686758821927),(1045,131951059501103),(1048,1080943082922696718),(1051,1117021357562339383),(1052,563016481592983602),(1056,2028466291749516060052333485178886),(1057,463901001343385614),(1058,563016481593065532),(1059,463924642386993199),(1060,8120623152),(1067,517946946456313882),(1068,1121515067961442473),(1073,8389599285),(1074,131951059410991),(1079,120410617782426),(1081,16107044911),(1084,9187577558973267247304),(1085,8486326530506415587462),(1092,14315123789751940145186),(1095,5838684185),(1097,563016481593032760),(1098,3959881757),(1101,58830046847058),(1103,563012083009732682),(1110,385050),(1114,180241),(1115,14905419600110645796898),(1116,101708516966422),(1117,56630755123222),(1123,5838921754),(1127,15906570445),(1128,5838921742),(1130,1450044),(1133,102816485294234),(1134,47832514355250),(1139,517973337956999259),(1140,136349106503695),(1146,247605539200129040543652315146),(1152,68726658129949),(1153,563013732679901276),(1156,4026982425),(1159,2292159900726768337505962799939599),(1161,1450040),(1168,6241755206),(1170,1237018),(1175,6107144206),(1176,1135011021960126620),(1179,1378133375638200343),(1184,1135043461982617789),(1193,7584153617),(1195,68727060520977),(1198,5838856217),(1200,1121528812863414441),(1203,247606446115881703097323814922),(1205,517946396499173414),(1206,245128752427198072621331791882),(1213,385046),(1214,463901001410535438),(1215,1171482),(1216,1080966175620202523),(1217,68723436568618),(1220,824256600088977543),(1221,517972787999858726),(1223,121510666330258),(1226,58829979648070),(1227,58829979648014),(1228,1053962723422060682),(1232,9335151511563211866284),(1237,4612203994514123972650),(1239,563012083009781840),(1241,517972787932479526),(1245,131955691233424),(1247,119859250954262),(1249,1135033558256771143),(1256,1139540462795194525),(1261,139104060399804),(1268,9150404784419448447030),(1275,517946396499173398),(1276,1139513522210095258),(1280,119857236893723),(1284,1974318),(1285,10200997911),(1287,102264782405655),(1288,12215058455),(1289,1035926881885814886),(1290,9150620988537844391975),(1292,4966629423),(1293,56630687907887),(1297,7583793199),(1301,62129319895057),(1302,3154329617),(1304,8120664119),(1309,1080983767806246939),(1315,819738698823688242),(1317,101167352037399),(1319,91812912316438),(1327,481918149437308975),(1328,168799994745461830155495944966730982686754),(1329,7583793169),(1331,136904768684089),(1338,9335174029561348718773),(1339,3959660558),(1341,123314861323729655803740198),(1342,19940691821695221934719340174572306466),(1345,14026358798),(1346,119858981978135),(1355,563012083009683485),(1357,4243233079294842822703),(1358,6107291677),(1360,8855491099955487432747),(1361,837755302261776400),(1362,1080990361923018823),(1368,1269807),(1370,1035911485299933273),(1372,8486484121852985401366),(1376,7158178974346951868550),(1378,1925166),(1385,1139531116342124698),(1388,7718191139),(1390,2312442299146564760276648040136722),(1391,517972787932651562),(1394,128656887865482),(1397,102265117950007),(1398,138549002207248),(1399,563012083009732699),(1402,56628540203050),(1405,7158178969948368552070),(1406,72542264440305455138136118),(1407,8855473083357954695207),(1408,7583686698),(1413,1892398),(1415,1237009),(1426,517963990765748250),(1427,9150638968851158327395),(1431,14315231909132372639788),(1435,119858981953550),(1440,12215001111),(1441,12215058479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29618c81d30651 0x2be24584890b61 0x5fc05287d90fb5 0x21a052c30f0516) (w 0x74c40f879108aa 0x33a043c3190842 0x5a411985cf037a 0x2fc143828308c2)) (q (w 0x145c05280870152 0x108418c859900ae 0xa2c082817f01ba 0x2bc18782a3053a) (w 0x408b807d05c6 0x17c0378065004e 0x6fc057822c80fb 0xb140bf80b9049a))) (q (q (w 0x414187811f0586 0x1bc171807d022e 0x1f602f802704d2 0xbcc04881590ba1) (w 0x74a043c30f04ea 0x1b643ca87130182 0x403e81170842 0xdd2032c02700ca)) (q (w 0x37405580650dea 0x17c03e806f022e 0xa740468adc80cb 0x142416182c5023e) (w 0x5fc057806500c2 0x1bc1718105061e 0x9e013805f00fa 0x3941cd80bf005d)))) (q (q (q (w 0x1dca017c285068a 0xe7a02fc7950736 0xd14217813f121e 0x196224847280c3) (w 0x90a037c2030665 0xea4420407d80e6 0xe4c3cf40a58756 0x260c3cb40ab8ef6)) (q (w 0x1c416f84348173 0xb1c1338a2301ce 0x1444b540cb870e 0x80c230877f15fe) (w 0x14603e8333115a 0xefc29c85230b75 0x3562a4854d0abe 0x4dc36685df0db9))) (q (q (w 0x6fc11b40d78266 0x260c42b8293051a 0x1e9421982e30f62 0x89403e86d10efe) (w 0x5ec098837281e3 0x8944fb80e304f2 0x41e09b847a8203 0x9e413b824d08d9)) (q (w 0x56601f815d00e2 0x1140df838d0335 0x2f408c884312fa 0x5640914161816e) (w 0x3e408b4159823e 0x1c8c1cd871c81f3 0x47c45a8aa282d3 0x1a5c22a843682fb))))) (q (q (q (q (w 0x36407580dd0e6a 0x16da075c31f0642 0x26ba0ccc51f0482 0x66e3968653075a) (w 0x270c3ba83ad1329 0xeb41cf41a58cd2 0x194c1b58aef092e 0x1cb438e87250336)) (q (w 0x6943d2419b8e4e 0x6ae0d88056834b 0x15a0b6c16d00ad 0x7dc02b41af835e) (w 0x1e603c80568363 0x15a0dcc21300ad 0x7cc02b41c583ea 0x72e2c480568393))) (q (q (w 0x15a0e6c1e110f5 0x262402b41eb8a1e 0x7d6294805683e7 0xd0a0fbc33f00ad) (w 0x4e402b41f983c2 0x5d60ba80568273 0x14d2104c57700ad 0x4c02b421383c2)) (q (w 0x86e2c180568027 0x15a064c0c900ad 0x2bec02b40ef81de 0x8a62888056843f) (w 0x15a0f0c1e104fd 0x30c2264057862e 0x1f3413c80810266 0x1041d7408182ba)))) (q (q (q (w 0x1ad4391897d0f9a 0x2043648a608083 0x94c020822505be 0x80c51183870faa) (w 0x122c24285488103 0x100c06c81128187 0xd1406088c702d2 0x9642a241138e46)) (q (w 0x162116c6b50e3e 0x133413480818102 0x9c06185a70b16 0x9e40eb81628467) (w 0x30c11986d115fe 0x2b14134822d044a 0xe1c14680408467 0x1c9c01482031446))) (q (q (w 0x1f541f940418e3e 0x1564086828b08ca 0x11fc2c3850303aa 0x9c1348ac50466) (w 0x9a42a880808467 0x8de11280c30b16 0x242418881810ce5 0x6063938aeb0e8e)) (q (w 0x83457642418466 0x1e942e584330d56 0x89406183930dba 0x90e11984cd0482) (w 0x9a411b86d100a1 0x133401382430082 0xb8c05785948083 0xb5c0838a7a80a3)))))) (q (q (q (q (q (w 0x39c028879100fa 0x9b413581350a12 0x5fc14687db0446 0xb8c05787b1020a) (w 0x1e2c2ca87a480a3 0x9a407c80510dba 0x8cc013858b099a 0xc92020c2410082)) (q (w 0x20aa028c97b04d2 0x282c09581270e8e 0x144c119804112f6 0x1a2414a823c8083) (w 0x10628c804080fb 0xb740bc813108b9 0xc3c189896b05be 0xba207cc2250186))) (q (q (w 0x9941f2410787b2 0xa3431c843508ea 0x237423080e70202 0x30c06088d1118e) (w 0x44c02c4101844a 0xbbc4b3411384d2 0xa3410388f4826b 0x12409a830f0622)) (q (w 0x44c39689ab113e 0x50c3928727070e 0x126020871f0e46 0x1a8c1e281251415) (w 0x44e2e584330b2a 0x42c40f8295065d 0x9a4089847501f2 0x10409b82250186)))) (q (q (q (w 0x29e053879081f3 0x10422980d501f2 0x40207cc049044a 0x164468832d003e) (w 0x2ac13480d7070e 0x10401380f10b16 0x1652055c0f90092 0x9a402c80c10632)) (q (w 0x51402482250186 0x12602082690156 0x2642f082270af5 0x135c12b81c10042) (w 0x12ac2578a23051a 0x1c94393802902ba 0x1c7c39181430a5e 0x12402082690d6a))) (q (q (w 0x9a404087988043 0x12401082250186 0x10402487990bb2 0x634184896a8053) (w 0x2061128a5f02ba 0x13a407689d1104d 0x95c13e814102b6 0x204c10187d5070e)) (q (w 0xb7c0408791045e 0x297c2e682db05ba 0x30c014819d058e 0x1241348021044a) (w 0xe7426b40218b4e 0x1cb40ae8847113e 0x1c8c0a187250e4e 0xa601080490082))))) (q (q (q (q (w 0x9a43cc82370941 0xa401080490082 0x67404080b88157 0x8401480ab044a) (w 0xa658580218092 0x35c2a880cb0f3d 0x1e62024c2250186 0xa2040c7a50442)) (q (w 0x4cc2e640ab845a 0xb7c0658a608173 0xe1c3ea8a23051a 0x89406185a70b16) (w 0xb7c4b680d48197 0x39c071816f05ba 0xb1c52f84650ff6 0x32c3cc84091542))) (q (q (w 0x424a80ab044a 0xa402080b90042 0x30c02480808003 0x2e400080ab044a) (w 0x9f2000c0410052 0xa6275802185e6 0x9a428f825d0331 0x72c024c0010082)) (q (w 0x2d43394081804e 0x5c202841b00b2 0x9a401380490c9a 0x2ae02087190002) (w 0x113205ac0810301 0xa341498071016e 0x288c133815d02b2 0x1c7c35a87230faa)))) (q (q (q (w 0xa3401040cb8406 0x176410187d51446 0x1cb427580cb092a 0x1ad400080b50156) (w 0x8639380410e4a 0x1a9434e868b0709 0x172c09386ab0d46 0x9c2c580210002)) (q (w 0xe12055c0410102 0x2bc34086830cda 0x1f603e82e30636 0x204013858b0156) (w 0x20602080010042 0x193400b841b1685 0x413480490b0e 0x5e01380810082))) (q (q (w 0x1a9434e83850d55 0x49c03e40498d46 0x5c05c85cb0092 0x10404080210002) (w 0x650480270b16 0x71c0ff821d05ed 0x5e187831304e6 0x860cb81fd0f99)) (q (w 0xc3c18982ef0765 0x1f61498a7c8083 0x132000c0510001 0xf14082404d8176) (w 0x9340ec40518f3e 0xb0c18781bf0416 0x37417080a10622 0x28653b866a8103))))))) (q (q (q (q (q (q (w 0x2ae2014c2530051 0x98c1a2805f156a 0xb8423a804c80bf 0x1a4404080dd112a) (w 0x1ac438383750e16 0x1a8a026c0010dfa 0x1cb2040c77b0102 0xa7c49087470b6a)) (q (w 0xefc1e68109082a 0x139401f8073081a 0x48c45d840301b2 0x4ac5078673023e) (w 0xf41a2865308fa 0x108408b86b50e3e 0xc3c14f8746807f 0x15b4144828b013e))) (q (q (w 0x10a04fc25b050e 0x1694145830f0f62 0x27c05488bb080a 0x54c24384a9095e) (w 0xc641a289b3093a 0x162c094808108ea 0x136a021c04d158a 0x15b407a828b15a6)) (q (w 0x26cc0a9825b050e 0x2061a28a2b0cc2 0x3643f1829f0969 0x100c08f8405077e) (w 0x12a404080a91176 0x28ac3308475093a 0x2a40be4081868a 0x26cc0a98081013e)))) (q (q (q (w 0x10c1a28a2b0cc2 0x1345628117007e 0x4ac32e403f804e 0xd540c240438252) (w 0x19c1d6895303be 0x1b24021865f041a 0x9c2c5803f0e46 0x5a451585b2807f)) (q (w 0x4ac3354081822e 0x280405981b305c2 0x13404fc129137e 0x1982055c03f022e) (w 0x2b1451586590de2 0xfc08b80810156 0x1efc04f816a8103 0x45c01f80810e46))) (q (q (w 0x2c3c331403f809a 0xf3c0a9812904b6 0x45c552847d1366 0x1e440068ac50f32) (w 0xfe01f80010e1e 0x3740e98b411001 0x1ac41ba8691022e 0x13621080010dfa)) (q (w 0x20608b8a0f03a5 0x122055c453021d 0x2ac024c7470786 0x4a409583190102) (w 0x45c2c5804d0842 0x1ad401e86528103 0x191c20d810c807b 0x74c1c280b30cd2))))) (q (q (q (q (w 0x28ac2c5865b0cc2 0x115422980488157 0x20401e83190156 0x45c2c5804d0842) (w 0xfc0138ac50396 0x12ec27e865e807b 0xe143cb804308a6 0x162c3bb86c90e46)) (q (w 0x5b41404043804e 0x2b14021878e8093 0x260201ec03f007a 0x198c0b98683024e) (w 0x45c0e980810166 0x1e440138ac50396 0xfc210803d0da2 0x19440958340807b))) (q (q (w 0x1c1434882e114c6 0x437e870f06ea 0xea40304043807a 0x4a41b586cb09ce) (w 0x1ad438f871d0e4a 0x10c01e809e809b 0x20625f85ac80c3 0x2b1408b80610099)) (q (w 0x196c1c2404d807a 0x14406b81a512ae 0x45c040804d0336 0x2b14326858b007a) (w 0x15a026c03f004e 0x134393811700c2 0x1e5a021c043007a 0x19343c78081070a)))) (q (q (q (w 0x1ddc013858b158a 0x10c3c887230d92 0xf7a01ec03f007a 0x10e101803f8afa) (w 0x175409488650afd 0x10c204404d807a 0x2c2c01e80b9009a 0x80c05c803e807b)) (q (w 0x4a4418403f807a 0xf401f80770812 0x257403b80a0807b 0x10e504803c807f) (w 0x1a4406e8a2d01c1 0x609380010dfa 0x14fc03b8a770111 0x201c3a383110402))) (q (q (w 0x49c20d8001055e 0x601e80270086 0xfc4ae80df091d 0x10c00084c500ee) (w 0xa741d84001822e 0x19e41cd867e804f 0x1e7c4e189b2807b 0x4ac33a403f8f2e)) (q (w 0x45c0b9888f0caa 0x6000871901d6 0x17c44d04043856a 0xe0c1768466809b) (w 0x189451882f109b2 0x1a943cc80a7084e 0x1c3c36887910f46 0x1e544d587aa80a3)))))) (q (q (q (q (q (w 0xfd441b861e80af 0x186386879d0f3e 0x2662044c0570f45 0x236c16c81eb0c36) (w 0x8c4000409f8002 0x2ae11a80008143 0x2057c2fb0001 0x11dc00040b38356)) (q (w 0x2ee07f8000816b 0x2065c0fd0001 0xb2c00040d5859e 0x37607b800081af) (w 0x206fc0f30001 0xb5400040e185a2 0x39e169800081c7 0x2075c3010001))) (q (q (w 0x10c0d340ed85b2 0x3ce021822a81e3 0x207ac23b0001 0x6bc00040f78352) (w 0x3f611f800081f3 0x207fc2c90001 0x12dc0004101859a 0x42625e8000820b)) (q (w 0x2085c3cb0001 0x7ac000410f8a16 0x45e02189368227 0x209ac30d0001) (w 0x27e40004137866a 0x516021846e8287 0x20acc5710001 0xddc000415b8ae6)))) (q (q (q (w 0x5ae0fb800082d3 0x20b7c5a10001 0x166c000417383f2 0x4e609c800082f3) (w 0x20bec5270001 0x84c000417f8412 0x61639d80008303 0x2009c0130001)) (q (w 0x1fc000418d8436 0xae015800080ff 0x20ccc2ab0001 0x17cc0004187830e) (w 0xc601880008337 0x20cec0430905 0x324000409d813a 0x3be07780008193))) (q (q (w 0x20d2c8db0001 0x8a400041a7843e 0x6ae18180008353 0x20d7cac10001) (w 0x2400041b3854e 0x26e04d80008013 0x20d1c0430345 0x91400041bf8fd2)) (q (w 0x6d602181b48003 0x582043c043010d 0x10c00b41618086 0x1c3c5318650802f) (w 0x23c0b8854c8087 0x41a0e3c0b7011a 0x21a083c1a7016a 0x1e9437688c70182))))) (q (q (q (q (w 0x1b443bf87910f46 0x23a446840878e1e 0x147c07f89a083a7 0x10c40ee41d988fe) (w 0x17407d41dd81ae 0x3ee06088d104f2 0x85a0efc9250511 0x1fa0f5c97f1226)) (q (w 0x1fa0fbc2ad0b5e 0x27a42a341898312 0x1e520fcc1710e2a 0xb6c0704209964e) (w 0x3fc05585568417 0x1c2c4d587148157 0x86e16d80e28427 0x7d607f894103e9))) (q (q (w 0x6e38788c70035 0x87e3858adf0e09 0x8863c88adf0edd 0x10a081c1030edd) (w 0x68a111c1230182 0x1e7c36d847506b2 0x69a112c3150f2e 0x3b20d9c0f70366)) (q (w 0x2a4015811f01b2 0x11d40dd81a28057 0x7620d1c31506d6 0x13020ddca0901ee) (w 0x766229859d119e 0x28240308a310111 0x101416d81d903f2 0x28c1eb83fd01ce)))) (q (q (q (w 0x2cc0d38999077e 0x22602c81130326 0x2260448ac5013d 0x1c0cd80b307dd) (w 0x10e2044c1130112 0x41a051c44f07aa 0x282429c410781f2 0x114c14f81690c1a)) (q (w 0x49c3798a4682d3 0x5a410c817506ea 0x41c076810b027a 0x2240d48ac50c9a) (w 0x17403c822282d3 0xb6c02c8a0902d2 0x3b4085813d0352 0x224562864d020e))) (q (q (w 0x11c420283fc827b 0x114c21d837b0716 0x11c20b4c999077e 0xe5a0ecc43b15ca) (w 0x2bf43e242239282 0x21e043812311a2 0x16404385c504bd 0x21c0e98712810f)) (q (w 0x91c041408780b2 0xd3402d8039010e 0x10140ec845508a2 0xefc02c80a307fa) (w 0x39c10c80051332 0x7d40d881c902d6 0x28c07b81691412 0x2b1409e800500b2)))))))) (q (q (q (q (q (q (q (w 0x18c21d40398112 0x18e2298a090b76 0x18c50483d3010d 0x38c10c860d05b6) (w 0x144cc803901da 0xe60448ac5027a 0x124a041c0ff0aad 0x226073808785b6)) (q (w 0x69c504800d0156 0x142051c0f7158a 0x1462d381bf0112 0x282402885810099) (w 0x64c56280a3000e 0x26ac3b6404d81ee 0x742028c76b0eea 0x1443b7408995be))) (q (q (w 0x18ac044822080a3 0x2b140c9805100c2 0x13601c804d1412 0x38c030c0870019) (w 0x136504804d0336 0x1860d48061034d 0x48c46887f71509 0x1714474408780b2)) (q (w 0x21e02c808704be 0x1bcc50888dd0695 0xf6c10c80870256 0x1934030800700b2) (w 0x18602680390166 0x182043cb3700b1 0x28ec00d40619412 0x193416d80eb0926)))) (q (q (q (w 0x1a4448087148037 0x22638283750e1a 0x6c07182db1462 0x38c0778039158a) (w 0x6e504804d00c2 0xe638682130e1d 0x47a026c21f0e19 0x18602c88011682)) (q (w 0x88c07040a381b2 0x6e051801a8157 0x17412f8a4f042d 0x2ce0448a0b0246) (w 0x4f628f81dd0b6d 0xe402c85850879 0x106c09581d908a6 0x64c0898999077e))) (q (q (w 0x1620b4cac5013e 0x1e3a0cdc40507fa 0x270c1a28145152e 0xfbc2018085001a) (w 0x282c08f812300b2 0x110456c842102d2 0x27c0c984530072 0x26641df819b03b2)) (q (w 0x282400d8ac50226 0xd8c4d040398146 0xa3c32c409f81ce 0xf415d820d0256) (w 0x3ac48483111476 0x184060809f05b6 0x2b140c9804d00b2 0xd2a01ec0c90072))))) (q (q (q (q (w 0x21c0fd811901f6 0xb6c02c831100c2 0xf407680e30432 0xdc43c7403d8072) (w 0x3ea026c0510736 0x38c10c82db11aa 0x304026819301da 0x2b1401e80590112)) (q (w 0xe650480a30072 0x2b1423f813d00c5 0x12041e0403d8396 0x7641c5818d077a) (w 0x2b1450484390876 0x13c0ba81a88113 0x10fc4cc800501f2 0x5bc1b0859f0902))) (q (q (w 0x91c0448455069a 0x72c1ab810f158a 0x16c01a4005807a 0x3e408381c90676) (w 0xea01ac1cb01ee 0x5d41838931006e 0xd60b7803501c6 0xd403c807b0169)) (q (w 0x216419d403582de 0x10a01bc0f70562 0x24c416d821901f6 0xd4096803701c6) (w 0x1154228834d02de 0x43c504800508e2 0xe40e58059007a 0xefc0cd40058036)))) (q (q (q (w 0x6c00281d510de 0x42c4c740058146 0x2b140dd85b7021a 0x129443c40358396) (w 0xc4201bc247076e 0x3420189c308b6 0x39c1ed83bf05b6 0x146c51d400d85d2)) (q (w 0x2cc01981a68077 0x49c18e818b019a 0xec01684cb031e 0x10a42d285ef02ca) (w 0x4c40bd801f0516 0x3f413c827502a6 0x14142af800d0432 0x17423880371376))) (q (q (w 0x4641a5833d051e 0xd402c808700c2 0x28240e58005158a 0xb200fc01b0072) (w 0x341de82191172 0x14142af80370722 0x240c351402d8936 0x9d2019ca3b0d56)) (q (w 0x5ac10c84c914ce 0x4a40ed8115001a 0x14142af802d0066 0xa3c00f84410936) (w 0x18408c834b067a 0x72c5048059010e 0xe40028035158a 0xa54340400d8036)))))) (q (q (q (q (q (w 0x86421282751206 0xba4030834b067a 0x10041df8aa51386 0x1414508855f0336) (w 0x104c20d80590102 0x28c006401f880a 0x2b140e58005003e 0x1600d80391412)) (q (w 0x1814592836b018d 0x6e09a80ec801b 0x41c00fc1f3083d 0x1704234833101fe) (w 0x76402a837b07da 0x193400284530876 0x1982016c0f91332 0x4ac15286690342))) (q (q (w 0x664144403381a2 0x69c0d7817d09fe 0x3e44cc80f7000a 0xfbc0ac4035958a) (w 0x3e40168035000e 0x1e562864d000a 0xb614f860d00c5 0xcc34481a10d01)) (q (w 0xa8c14e8207041a 0xb418783110542 0x3bc07180ed05b6 0x2b14134800702f2) (w 0x3d2003c0050026 0xc3a016c0a10106 0xd62d780338292 0x39c0a182db0676)))) (q (q (q (w 0x3dc5628005005a 0xb6c0e28032805b 0x195a019c00501ce 0xeb42d4403784c2) (w 0x6843b1403980ce 0x4e4054805f0eba 0x193404e830f0516 0x13ac315403b800a)) (q (w 0xbcc0a08429040a 0x1044112803b05de 0x1934002809d04a2 0x5dc00c86af158a) (w 0x1440198135035e 0x3dc07c802d013a 0x4c562864d0326 0x85a00cc007000a))) (q (q (w 0xb6c091805d11aa 0xc3c14582870152 0x3b409a85af05b6 0x1400c803101c6) (w 0xce10d830e805b 0x4dc0e7803f0ec9 0xb6c0bc81530b5e 0x6dc09a403b81c6)) (q (w 0x1e40d7403d8372 0xf401d821700f6 0x3b410c8039006e 0x5e4077802d0206) (w 0x4c56280070032 0x68c3ad4007800a 0x5fc02680510eba 0xaa40a382830152))))) (q (q (q (q (w 0xcec09a80850136 0x2b140c980f70366 0x6a00cc00503ee 0xa2c019401b8062) (w 0x5e400d80ed0312 0x1400381f70032 0x7c46740079412 0x69c2868331066e)) (q (w 0x2b1400280cb13b6 0x1c08080d501ee 0xd3c35e81108037 0x534302842d0856) (w 0x10143de401f8882 0x18ac467879d0f1e 0x47a016c4e90a1a 0x7c00ec121003a))) (q (q (w 0x40c128802d0b82 0x14009819301b2 0x3dc56289a10abe 0x27400d80070202) (w 0x2b1432680050036 0x69c0b681de8037 0x1c06a80d90196 0x15c3ce401f800a)) (q (w 0x85417a81ce805b 0x69c0b682888067 0x2a4112803301be 0x144016811f003a) (w 0x3540c980d9003e 0x2b140028013000e 0x15d40ad40138036 0x1400d801302b2)))) (q (q (q (w 0x1c07c8ac50c9a 0x12427040139412 0x38416d830f0516 0x2ec06580050026) (w 0x35c2ab401b800e 0xc400d801f8142 0x6e0028ac5000e 0x3ac00d80350671)) (q (w 0x7c07082db015e 0xc45628013000e 0x2494084401b800a 0x7c2d7800e803f) (w 0x1934018801b0ab6 0x2b14002800701b2 0xc3c1458238801f 0x4c00380d90416))) (q (q (w 0x292c08f401b800a 0x5b400fc1eb0516 0x3429e875c805b 0x37410a8103044a) (w 0x7401681af0176 0x6c003801301b2 0x360028ac5001e 0x3407a84c30155)) (q (w 0x2b143268005001e 0x64006ca090026 0xc3c01587c6801f 0x14006800f05b6) (w 0x7a009c00f01c2 0x4d4018818904f6 0x364007801301ea 0x1400681f7000e))))))) (q (q (q (q (q (q (w 0xe32002cb0b1412 0x1a4002400786de 0x48c0b08120801b 0x1334009c077001f) (w 0x4042844c8033 0x12000c19303d2 0x1b44009401b80de 0x6c00287910e1e)) (q (w 0xbb404c4013899a 0xc3c0ff81c7017a 0xe5400b831303c2 0x1e644d9804b0042) (w 0x1e4457f8013014e 0x6c368877f0e1e 0x342c580050b4e 0x1c40008b008027))) (q (q (w 0x15f416d828d04ce 0x288c3ea80b9070e 0x1c1c1ef40018406 0x3c2000c0010d62) (w 0xa43cb40178bd2 0xa34139401b8f1e 0x1b4400c401d843a 0x8403e80408033)) (q (w 0x6400fc0a70f32 0x1e443d28aff003a 0x4368877f0e1e 0x342c580050026) (w 0x472006c5130003 0x21240f381230162 0x1450a815d09ba 0x262c24380988027)))) (q (q (q (w 0x3c0e380bd03fe 0x4cc00e812312fa 0x1e1c10483948043 0xc4c18888490382) (w 0x2bd4099802103ca 0x11640f840298a42 0x89c45b80bd0132 0x1f7c424817704ee)) (q (w 0x1e543c78a13052e 0x7401486c90eee 0x142d380530026 0xc44013830e8027) (w 0x13a41c182eb05b6 0x9e2d3862509b2 0xae0f481e300c9 0x15942ff81b50a91))) (q (q (w 0xb604c8003018a 0x48c0e38025068a 0x1c340cf86b103ca 0xac24f84b30946) (w 0xccc38581710e0e 0x5c4389870d004e 0x1400986b10e16 0x25ea009c001001a)) (q (w 0x10545974027864a 0x189426c815f0706 0xd241b6402b83e2 0xac0f189b30c2e) (w 0x22c19581ff03fa 0x22b44bd80770666 0x1ac438581710e1a 0x162c2d38521004e))))) (q (q (q (q (w 0x400280130a26 0x3e224800e8027 0xce10e829104e5 0xe3421384870281) (w 0x67c0cb84751536 0x210c00781c7017a 0x57401981230892 0x29ea01ac00500ee)) (q (w 0x2f40c1819f07ba 0x48c4be8843038e 0x1dc01bc15d093e 0xd436c82090f3a) (w 0xf4201ac0050a42 0x18a431686150852 0x152c1f0835b0972 0x9bc13888930b26))) (q (q (w 0xe605e856102aa 0x26414c81830b25 0xe401981ef03e2 0x234409081c7017a) (w 0x1e3c3bb86c90246 0x1e543cb80770ac2 0xce2908005006a 0x21142d883890af1)) (q (w 0xd604a819d049e 0xd40af80251365 0x152409181210656 0x1c3403b80358566) (w 0x1c540b8871313d2 0x1ac4383870b03f2 0x4002800d0066 0x9c002400d8026)))) (q (q (q (w 0x3c23a8036804f 0x162c29080770892 0x52a01bc005001f 0x55c2b48549022e) (w 0xc2ff8707037a 0x652001c6b102be 0x941aa818307ba 0xe64d9898b03de)) (q (w 0xa2c0328621116d 0xc1c685db0b4a 0x71c195803902be 0x162c29081230242) (w 0x25c38a87070d62 0x1dc38681710e16 0x4c00680270a26 0x1e42000c001000a))) (q (q (w 0x6940c98b010032 0x173a001c0050002 0xf7c387400d802e 0xc009c6b10e0e) (w 0x29d40344003800a 0x4cc1ef4017815e 0x3200cca9b090e 0x15f40e0801900d6)) (q (w 0x2e414982570042 0x5741018a230faa 0x1dfc00f87a4801b 0x1a42c5800d0da2) (w 0x36125815d002e 0xb6c00d8a750f29 0x80c51187d5052e 0x4c00686c90f22)))))) (q (q (q (q (q (w 0xe00080050006 0x2dc253400d8a26 0x67c0aa84fa8027 0x7b40f78123032e) (w 0x36c09286a0802f 0x484058845f0cfe 0x116200cc6c90246 0x197c00c81e70026)) (q (w 0x4e0eb88b71112 0x1b241258077002d 0x1ddc3c780130eee 0x34000824b0d92) (w 0x3c0194013800a 0x14009800d0006 0x169c01b8028801f 0xc009815d001e))) (q (q (w 0x55a007c005001a 0x48c0cf8197038e 0x55a009c1ed03de 0x92c2c5803903fa) (w 0x5e38386b10a42 0x1c4c0fc89e90069 0x4c0e3832b002e 0x1c5403b81230242)) (q (w 0x1c2c38386b10496 0x4a00bc70d02e2 0x1c2c383824b00ee 0x9425140138e1a) (w 0x71c195838d02ae 0x128a00cc1230242 0x640f381e50096 0x169c00981fd116e)))) (q (q (q (w 0x1c2c0b8870d002e 0x3400786b10e0e 0x412580050006 0x12000c0051562) (w 0x1dfc45b400380ee 0x67c1c68203003a 0x2f405b81f103de 0x3600284490246)) (q (w 0x30c0eb87d502c5 0x1124006827104de 0x99a006c0050246 0x112400687990ef6) (w 0x40018515000a 0x3628a80008007 0x1438386b104cd 0x1dc001800d0e1e))) (q (q (w 0x60008519000a 0x7c2001c97b0009 0x6444bd400d8132 0x4e101800f80ee) (w 0x181c09783df0c6d 0x40098872802f 0xd42a34013800a 0x6e28a80128033)) (q (w 0xcac01581e30071 0x76224808b08ea 0xde40a785070a75 0x33c15684c712c2) (w 0x7ec05481cd0142 0x24002800f12f6 0x6c00980010062 0x17940b3800c8013))))) (q (q (q (q (w 0x5ca006c1ff1112 0x70c29b84390826 0x4a435089010ed6 0x144c3cb878f0cbe) (w 0x24bc351401f800a 0xd1405f8129008e 0x22b4045875d0cc2 0x1403b844912f6)) (q (w 0xc3c2d586248043 0xa2c10c854903c6 0xe40a9807f0512 0x8423a801d0656) (w 0x7f41008449003e 0x3c05480d90116 0x1dc2c5897b115a 0x2400285210a26))) (q (q (w 0x2600980010036 0x28640f884d10a91 0x17f4012802301e6 0x7c2006c889001a) (w 0x1124006400f81e2 0x144c009400d80ee 0x24c0488838803f 0x47c091807100ea)) (q (w 0x234047854a8043 0x11cc0fe801c8047 0x25ec3c3879d0f2a 0x7603b8449115a) (w 0xfb41b28a8308e1 0xa7c229859d0c16 0x2a7405640258b2e 0x11243bb876b03ae)))) (q (q (q (w 0x10942a3402780ee 0x1d743aa8475035a 0xbc26787c08053 0x1403b84490052) (w 0x1d7447387548053 0x2fc003876c8067 0x118c019802f1436 0x159445b85d70c6a)) (q (w 0x11cc0fe81ff0052 0x22c03b844903ae 0x944002897b115a 0x60401280270b52) (w 0x7445680d900ee 0xb2003c0050a42 0x78c4d9803f0692 0x7f40ff832b0056))) (q (q (w 0x1e2c3cf847308ea 0x22c00e80070f2e 0x1dc4bd88ad0892 0x7c002852104d2) (w 0x2400d80130002 0xf8c27c80d2800f 0x3cc41c83d1064e 0x22dc44486190bfa)) (q (w 0x112423981fd03fe 0x17a4007401d90c6 0x11cc0fe888902ae 0x12642c8400f8892) (w 0x3cc41c854907f2 0x1142fe801d03e2 0x11cc007888901d2 0x8401188630242))))))))) (q (q (q (q (w 0x152408b830e801f 0xe342b482ef0c02 0x7f401c815f02ae 0x1e5410484730656) (w 0x1dc22487870f3a 0x764bd88ad0116 0x1ddc3c7800d08e5 0x22b404580770892)) (q (w 0x11d400c400d92f6 0x3e2b08449001e 0x262c195815f0339 0x121c242877b0186) (w 0x1584431800d001e 0x22b4224808b003a 0x1c289807712f6 0x9a400280090036))) (q (q (w 0x600985210002 0x48405480d9030d 0x1dc000800512f6 0x28440014001800a) (w 0x30400140078002 0x1c095800506fa 0xc8c000c00100b2 0x1600580008007)) (q (w 0x2003c3210001 0x5400040098022 0x3618f80008017 0x2007c6b90001) (w 0x2c09d40118e72 0x10fa009c009000a 0x3600680071562 0x240058005002d)))) (q (q (q (w 0x226c1f383fe802b 0xea41a383c90a02 0x265c1d280e90756 0x394060836b0236) (w 0x2c2a00bc011001e 0x110454b4019802a 0xbf43f786970ea6 0x456287430356)) (q (w 0x5c398401b800e 0x1cc400040178002 0x1b2c0528402803b 0x1cc00e80c1068a) (w 0x2b143a1801700da 0x3c008801b0e6a 0x844398400f8002 0x6140a881f70e9e))) (q (q (w 0x1d4c269803109d2 0x1c04082820f08ea 0x6c39a836b001e 0x18dc00a8ac50e86) (w 0x2c00080190e7e 0x2400380030026 0x165048003800a 0x4fc39f85150005)) (w 0x74006873506d6 0xc289874300ee 0x50002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h32 h39 h55 h59 h61 h64 h79 h80 h95 h96 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576581 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1190 32),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3560⟩,⟨(R u80 Z388 80),(R (R Z1389 u95 95) u123 123),Z2539,Z3935⟩,⟨(R Z665 u79 79),Z1536,Z2783,Z4037⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z3012,Z4146⟩⟩,⟨⟨(R u1 Z101 1),Z1245,Z2276,Z3765⟩,⟨(R u65 Z450 65),(R u32 Z1412 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3955⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),Z2859,Z4058⟩,⟨Z1043,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),Z4162⟩⟩,⟨⟨(R u1 Z206 1),Z1282,Z2329,Z3854⟩,⟨(R u15 Z531 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2681,Z3997⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1751 39),Z2921,Z4093⟩,⟨(R u18 Z1081 18),Z2065,(R (R Z3227 u125 125) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1325 82),(R u112 Z2369 112),Z3913⟩,⟨Z628,(R u32 Z1503 32),Z2736,Z4017⟩,⟨Z937,(R u98 Z1837 98),Z2966,(R Z4121 u107 107)⟩,⟨Z1129,(R u34 Z2119 34),Z3491,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1199 32),Z2227,Z3632⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨Z671,(R u32 Z1617 32),Z2794,Z4043⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3017,Z4150⟩⟩,⟨⟨(R u65 Z116 65),Z1254,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3793⟩,⟨Z512,Z1424,Z2647,Z3959⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 (R Z1729 u2 2) 34),Z2878,Z4062⟩,⟨Z1051,(R u39 Z2014 39),Z3194,Z4166⟩⟩,⟨⟨(R u1 Z213 1),Z1287,Z2339,Z3896⟩,⟨Z546,Z1478,Z2693,Z4005⟩,⟨(R u82 Z909 82),(R u39 Z1765 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4097⟩,⟨(R u18 Z1089 18),Z2076,Z3318,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1341,Z2375,Z3917⟩,⟨(R u15 Z633 15),Z1509,Z2753,(R Z4023 u107 107)⟩,⟨Z948,(R u39 Z1855 39),Z2972,Z4126⟩,⟨Z1141,(R u34 Z2131 34),Z3498,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1211,Z2239,Z3665⟩,⟨(R u1 Z423 1),Z1398,(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨(R u80 Z700 80),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2805,Z4047⟩,⟨Z1021,(R u98 Z1942 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4154⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2309,Z3810⟩,⟨(R u15 Z518 15),Z1436,Z2655,Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4082 u107 107)⟩,⟨Z1064,(R u112 Z2052 112),(R (R (R Z3199 u61 61) u64 64) u190 190),Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1296 18),(R u112 Z2357 112),Z3901⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),Z2719,Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),Z2947,Z4101⟩,⟨(R u82 Z1108 82),Z2086,Z3324,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1355,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3923⟩,⟨Z643,(R u32 Z1514 32),Z2761,Z4028⟩,⟨Z963,Z1872,Z2992,Z4130⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3517,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R u112 Z2267 112),Z3704⟩,⟨(R u65 Z443 65),Z1403,Z2598,(R Z3950 u107 107)⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2843 119) 127),Z4052⟩,⟨Z1032,(R u39 Z1962 39),Z3111,Z4158⟩⟩,⟨⟨Z177,Z1273,(R (R Z2325 u111 111) u125 125),Z3842⟩,⟨(R u15 Z525 15),Z1453,Z2670,Z3990⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2897,Z4089⟩,⟨Z1074,Z2056,Z3222,Z1074⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1306 18),Z2363,Z3908⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4013⟩,⟨Z926,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),(R Z4117 u107 107)⟩,⟨(R u82 Z1119 82),Z2109,Z3424,(R u82 Z1119 82)⟩⟩,⟨⟨Z329,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2512,Z3930⟩,⟨Z653,Z1532,Z2776,Z4032⟩,⟨(R u18 Z971 18),(R Z1900 u103 103),Z2998,Z4142⟩,⟨(R Z1176 u95 95),Z2174,Z3546,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1191 32),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3582⟩,⟨Z402,(R (R Z1390 u95 95) u123 123),Z2541,Z3936⟩,⟨(R Z666 u79 79),Z1546,Z2787,(R Z4039 u107 107)⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3013,Z4147⟩⟩,⟨⟨(R u1 Z102 1),Z1247,Z2281,Z3769⟩,⟨(R u65 Z452 65),(R u32 Z1413 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3956⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),Z2871,Z4059⟩,⟨Z1044,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),Z4163⟩⟩,⟨⟨(R u1 Z207 1),Z1283,Z2335,Z3866⟩,⟨Z532,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2682,Z3998⟩,⟨(R u82 Z902 82),Z1754,Z2922,Z4094⟩,⟨(R u18 Z1082 18),Z2067,(R Z3228 u125 125),(R u18 Z1082 18)⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1329 82),(R u112 Z2370 112),Z3914⟩,⟨(R u15 Z630 15),(R u32 Z1504 32),(R u119 Z2739 119),Z4018⟩,⟨Z938,(R u98 Z1839 98),Z2968,(R Z4122 u107 107)⟩,⟨Z1130,(R u34 Z2122 34),Z3493,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1200 32),Z2231,Z3635⟩,⟨(R u1 Z417 1),Z1394,(R u34 (R u18 Z2561 18) 34),Z3941⟩,⟨Z679,(R (R u32 (R (R Z1627 u16 16) u31 31) 32) u160 160),Z2799,Z4044⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z3071,Z4151⟩⟩,⟨⟨(R u65 Z125 65),Z1256,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3795⟩,⟨(R u15 Z513 15),Z1428,Z2652,Z3960⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1730 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4063⟩,⟨Z1057,(R u39 Z2017 39),Z3195,Z4167⟩⟩,⟨⟨(R u65 Z225 65),Z1288,Z2349,Z3898⟩,⟨(R (R Z560 u79 79) u107 107),Z1479,Z2696,Z4006⟩,⟨(R u82 Z910 82),Z1782,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4098⟩,⟨(R u18 Z1094 18),Z2077,Z3319,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1343,Z2380,Z3918⟩,⟨(R u15 Z634 15),Z1510,Z2755,Z4024⟩,⟨Z951,(R u39 Z1866 39),Z2977,Z4127⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3500,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R u112 Z2261 112),Z3670⟩,⟨(R u1 Z424 1),(R u32 Z1399 32),(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨(R u80 Z701 80),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u127 (R u119 Z2834 119) 127),Z4048⟩,⟨Z1023,(R u98 Z1943 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4155⟩⟩,⟨⟨Z139,Z1265,Z2311,Z3813⟩,⟨(R u15 Z519 15),Z1440,Z2656,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u119 Z2888 119),Z4083⟩,⟨Z1069,Z2053,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1069⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R u112 Z2358 112),Z3902⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1496 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4010⟩,⟨Z917,(R u34 Z1801 34),Z2948,Z4102⟩,⟨(R u82 Z1109 82),Z2089,Z3325,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2488,Z3924⟩,⟨Z650,(R u32 Z1515 32),Z2762,Z4029⟩,⟨Z966,Z1877,Z2994,Z4131⟩,⟨(R u119 Z1159 119),(R u98 Z2154 98),Z3521,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1236,(R u112 Z2268 112),Z3706⟩,⟨(R u65 Z446 65),(R u32 Z1406 32),Z2610,Z3951⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2847 119) 127),(R Z4054 u107 107)⟩,⟨Z1037,(R u39 Z1965 39),Z3112,Z4159⟩⟩,⟨⟨Z194,Z1274,(R (R Z2326 u111 111) u125 125),Z3847⟩,⟨Z528,Z1455,Z2671,Z3992⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R Z2911 u128 128),Z4090⟩,⟨Z1075,(R u112 Z2057 112),(R (R Z3224 u125 125) u128 128),Z1075⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),Z2365,Z3910⟩,⟨(R u15 Z620 15),Z1500,(R u119 Z2727 119),Z4014⟩,⟨Z934,(R u34 Z1813 34),(R Z2963 u125 125),(R Z4118 u107 107)⟩,⟨(R u82 Z1120 82),(R Z2112 u107 107),Z3445,(R u82 Z1120 82)⟩⟩,⟨⟨Z332,Z1369,Z2513,Z3932⟩,⟨Z654,Z1533,Z2778,Z4033⟩,⟨(R u18 Z972 18),(R Z1901 u103 103),Z3001,Z4143⟩,⟨Z1182,Z2179,Z3550,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1196 32),Z2223,Z3602⟩,⟨Z406,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨(R Z667 u79 79),(R Z1547 u96 96),Z2788,Z4040⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3015,Z4148⟩⟩,⟨⟨(R u1 Z103 1),Z1248,Z2283,Z3773⟩,⟨Z455,Z1418,(R u119 Z2633 119),Z3957⟩,⟨(R u80 Z814 80),(R u34 Z1719 34),Z2872,Z4060⟩,⟨Z1046,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128),Z4164⟩⟩,⟨⟨(R u1 Z211 1),Z1285,Z2336,Z3868⟩,⟨Z536,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2690,Z4002⟩,⟨(R u82 Z906 82),(R u39 Z1763 39),Z2932,Z4095⟩,⟨(R u18 Z1083 18),Z2070,(R Z3229 u128 128),(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1331 82),(R u112 Z2371 112),Z3915⟩,⟨(R u15 Z631 15),Z1506,Z2745,Z4020⟩,⟨Z940,Z1852,Z2969,(R Z4123 u107 107)⟩,⟨Z1132,(R u34 Z2125 34),Z3495,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1202 32),Z2232,Z3639⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),(R u98 (R u82 Z2577 82) 98),Z3942⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2802,Z4045⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z3087,Z4152⟩⟩,⟨⟨(R u65 Z126 65),Z1259,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3799⟩,⟨Z516,Z1429,Z2653,Z3981⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R u98 Z1731 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4064⟩,⟨Z1058,(R u39 Z2021 39),Z3197,Z1058⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),(R Z2351 u48 48),Z3899⟩,⟨(R (R Z561 u79 79) u107 107),Z1481,Z2700,Z4007⟩,⟨(R u82 Z912 82),(R (R Z1793 u103 103) u107 107),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4099⟩,⟨(R u82 Z1103 82),Z2080,Z3321,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1344,(R u112 Z2472 112),Z3920⟩,⟨Z637,(R u32 Z1512 32),Z2756,Z4026⟩,⟨Z960,(R u39 Z1867 39),Z2989,Z4128⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3501,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1224,(R u112 Z2262 112),Z3697⟩,⟨(R u1 Z426 1),(R u32 Z1400 32),Z2594,Z3947⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2837 119) 127),Z4049⟩,⟨Z1025,(R u98 Z1948 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨Z173,Z1267,(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z522,Z1447,Z2664,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u119 Z2889 119),Z4084⟩,⟨Z1070,(R u112 Z2054 112),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1070⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u112 Z2359 112),Z3905⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1497 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4011⟩,⟨Z922,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),(R Z4114 u107 107)⟩,⟨(R u82 Z1113 82),Z2096,Z3327,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2499,Z3927⟩,⟨Z651,(R u32 Z1516 32),Z2767,Z4030⟩,⟨Z967,Z1886,Z2995,Z4132⟩,⟨(R u119 Z1168 119),(R u98 Z2157 98),Z3524,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1239,Z2269,Z3749⟩,⟨(R u65 Z447 65),(R u32 Z1407 32),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3953⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2850 119) 127),Z4055⟩,⟨Z1038,(R u39 Z1971 39),Z3113,Z4160⟩⟩,⟨⟨(R u1 Z199 1),Z1277,(R Z2327 u125 125),Z3848⟩,⟨(R u15 Z529 15),Z1464,Z2673,(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),Z2912,Z4091⟩,⟨Z1076,(R Z2060 u103 103),(R (R Z3225 u125 125) u128 128),Z1076⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R u112 Z2367 112),Z3911⟩,⟨(R u15 Z621 15),(R u32 Z1501 32),(R u119 Z2729 119),Z4015⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),(R Z4119 u107 107)⟩,⟨(R u82 Z1121 82),(R Z2114 u107 107),Z3488,(R u82 Z1121 82)⟩⟩,⟨⟨Z363,Z1370,Z2537,Z3933⟩,⟨Z663,Z1534,Z2779,Z4034⟩,⟨(R u18 Z974 18),Z1905,Z3003,Z4144⟩,⟨(R u32 Z1184 32),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3553,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1197 32),Z2226,Z3613⟩,⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨(R Z668 u79 79),(R Z1552 u96 96),Z2793,Z4042⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z3016,Z4149⟩⟩,⟨⟨(R u1 Z104 1),Z1251,Z2294,Z3774⟩,⟨Z486,Z1423,(R Z2644 u123 123),Z3958⟩,⟨(R u112 (R u80 Z816 80) 112),(R u34 Z1723 34),Z2875,Z4061⟩,⟨Z1048,Z2011,Z3177,Z4165⟩⟩,⟨⟨(R u1 Z212 1),Z1286,Z2337,Z3895⟩,⟨Z541,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2691,Z4003⟩,⟨(R u82 Z907 82),(R u39 Z1764 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4096⟩,⟨(R u18 Z1087 18),Z2074,Z3317,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1332 82),Z2374,Z3916⟩,⟨(R u15 Z632 15),Z1507,(R Z2751 u125 125),Z4021⟩,⟨Z941,(R u39 Z1854 39),Z2971,Z4125⟩,⟨Z1135,(R u34 Z2128 34),Z3496,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1205,Z2233,Z3641⟩,⟨(R u1 Z421 1),Z1397,(R u98 (R u82 Z2583 82) 98),Z3943⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2804,Z4046⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z3091,Z4153⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3800⟩,⟨(R u15 Z517 15),Z1430,Z2654,Z3982⟩,⟨Z830,(R u98 Z1732 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4081 u107 107)⟩,⟨Z1063,(R u112 Z2051 112),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u112 Z2356 112),Z3900⟩,⟨(R (R Z563 u79 79) u107 107),Z1490,Z2707,Z4008⟩,⟨(R u82 Z914 82),Z1799,Z2946,Z4100⟩,⟨(R u82 Z1107 82),Z2083,Z3323,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1349,(R u112 (R u80 Z2476 80) 112),Z3922⟩,⟨Z638,(R u32 Z1513 32),Z2757,Z4027⟩,⟨Z961,(R u39 Z1868 39),Z2991,Z4129⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3505,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1227,(R u112 Z2266 112),Z3703⟩,⟨(R u65 Z440 65),(R u32 Z1401 32),Z2597,Z3948⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2841 119) 127),Z4051⟩,⟨Z1027,(R u98 Z1950 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4157⟩⟩,⟨⟨Z174,Z1268,(R Z2324 u111 111),Z3823⟩,⟨(R u15 Z524 15),Z1452,Z2665,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R u119 Z2891 119),Z4088⟩,⟨Z1072,(R u112 Z2055 112),Z3220,Z1072⟩⟩,⟨⟨Z244,(R u18 Z1305 18),Z2361,(R Z3907 u107 107)⟩,⟨(R u80 Z598 80),(R Z1498 u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4012⟩,⟨Z924,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),(R Z4116 u107 107)⟩,⟨(R u82 Z1115 82),Z2097,Z3328,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2511,(R Z3929 u107 107)⟩,⟨Z652,Z1525,Z2768,Z4031⟩,⟨Z970,Z1887,Z2997,Z4141⟩,⟨(R u119 Z1171 119),(R u98 Z2160 98),Z3525,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1242,(R Z2273 u107 107),Z3756⟩,⟨(R u65 Z449 65),(R u32 Z1411 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3954⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1692 65) 98),(R u119 (R Z2855 u103 103) 119),Z4057⟩,⟨Z1039,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z4161⟩⟩,⟨⟨(R u1 Z205 1),Z1280,(R (R Z2328 u111 111) u125 125),Z3849⟩,⟨(R u15 Z530 15),(R (R Z1468 u31 31) u157 157),Z2678,(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2920,Z4092⟩,⟨(R u18 Z1077 18),Z2064,(R (R Z3226 u125 125) u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1323 82),(R u112 Z2368 112),Z3912⟩,⟨(R u15 Z622 15),(R u32 Z1502 32),(R u119 Z2730 119),Z4016⟩,⟨Z936,(R u98 Z1836 98),Z2965,(R Z4120 u107 107)⟩,⟨Z1126,Z2117,Z3489,Z1126⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1381,Z2538,Z3934⟩,⟨Z664,Z1535,Z2782,Z4036⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z3004,Z4145⟩,⟨(R u32 Z1187 32),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3559,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
