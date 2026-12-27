import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 6510321749) (lf 3440975)) (node (lf 96216999387275) (lf 1499191) (lf 132506789404873) (lf 3359103)) (node (lf 48932092846103) (lf 56630151012359) (lf 132506722107568) (lf 138552290541646)) (node (lf 1368103) (lf 936862535504150670) (lf 8657969249) (lf 1368103))) (node (node (lf 11208351879) (lf 96768768688294) (lf 1135030266232471756) (lf 3178845)) (node (lf 114910844690577) (lf 66524279136281) (lf 59930564976683) (lf 136349106503696)) (node (lf 221195) (lf 15638077641) (lf 138555110105268) (lf 221195)) (node (lf 819750800968704134) (lf 132505178595533) (lf 3244303) (lf 819750800968704134))) (node (node (lf 2885804043) (lf 797232803100295312) (lf 123710025113761) (lf 3178857)) (node (lf 14161207443) (lf 138001260109979) (lf 68727060930667) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 16980599019) (lf 8117288054694580748428)) (node (lf 1400875) (lf 8855378520966094717072) (lf 3506479) (lf 1400875))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 1612345848116068390) (lf 3506545)) (node (lf 3691192343) (lf 139100906021021) (lf 1135037413930401964) (lf 126456320278586)) (node (lf 6509830173) (lf 14832738445) (lf 139104664527037) (lf 6509830173)) (node (lf 129205167022219) (lf 6510288981) (lf 3309885) (lf 129205167022219)))) (node (node (node (lf 9799024774) (lf 8707709976289488486540) (lf 8389369941) (lf 3359063)) (node (lf 113811198713999) (lf 1396146674501730326) (lf 128108608430249) (lf 3473791)) (node (lf 720660063086346376) (lf 127007486173319) (lf 203417436569650) (lf 136354475212896)) (node (lf 56628540203047) (lf 1712209) (lf 3227907) (lf 56628540203047))) (node (node (lf 13356032135) (lf 1450033) (lf 1135028616360984732) (lf 3375457)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1630361895557480490) (lf 1245208)) (node (lf 102814874558611) (lf 1663051) (lf 66528305946681) (lf 102814874558611)) (node (lf 3825541159) (lf 114912858284177) (lf 3473695) (lf 3825541159))) (node (node (lf 5033517067) (lf 1080961228892078224) (lf 1013431976714698912) (lf 3441003)) (node (lf 86321931657363) (lf 1126003273486450842) (lf 13429788193594314162220) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 2072701) (lf 8117414157133615890572)) (node (lf 58827026554891) (lf 6241853525) (lf 3326259) (lf 58827026554891))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 127008828350631) (lf 3473779)) (node (lf 188435) (lf 1135011022429913260) (lf 62129722695729) (lf 138550948364346)) (node (lf 10625756950164750401552) (lf 44535523139599) (lf 1139548161054703804) (lf 10625756950164750401552)) (node (lf 1053944578930204810) (lf 8120967257) (lf 3195205) (lf 1053944578930204810)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 105181121531399715324264476) (lf 3490135)) (node (lf 927837190414786694) (lf 12282380454) (lf 136904835670185) (lf 85771570872336)) (node (lf 87971199090824) (lf 5436416071) (lf 8389599349) (lf 136354877866086)) (node (lf 127005338443943) (lf 53331750412305) (lf 3350935) (lf 127005338443943))) (node (node (lf 110511187370119) (lf 11216124826914660876304) (lf 70925010313305) (lf 3539297)) (node (lf 1812127763) (lf 1414163272303001642) (lf 130307900137643) (lf 138548666662936)) (node (lf 102265051635850) (lf 5302214667) (lf 13872528070710125068344) (lf 102265051635850)) (node (lf 7046897705) (lf 132506252353741) (lf 3178789) (lf 7046897705))) (node (node (lf 13624254603) (lf 3557187603) (lf 7181492323) (lf 3178861)) (node (lf 117108525670547) (lf 1548349) (lf 139104127639757) (lf 126456051843126)) (node (lf 1812127759) (lf 14027432139) (lf 14020102025498824900668) (lf 1812127759)) (node (lf 102816082665643) (lf 14832803989) (lf 3522871) (lf 102816082665643))) (node (node (lf 5301739535) (lf 7852236853) (lf 127558852591782) (lf 3252619)) (node (lf 100615582834835) (lf 1745097) (lf 13577380161131920359472) (lf 1917034)) (node (lf 123705863905425) (lf 1504246261309030414) (lf 3129472) (lf 123705863905425)) (node (lf 7315267629) (lf 8120901657) (lf 3342661) (lf 7315267629)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 123709890863261) (lf 3440987)) (node (lf 114908697059465) (lf 31339772813337) (lf 1117024664621220008) (lf 113259361976336)) (node (lf 3959660571) (lf 7047094345) (lf 139104933028053) (lf 138554169589866)) (node (lf 100617059360903) (lf 62128917192777) (lf 3514795) (lf 100617059360903))) (node (node (lf 110512261243017) (lf 132503030849705) (lf 12987084341976316379168) (lf 3408231)) (node (lf 10403094675) (lf 103916399648939) (lf 1062978719843958954) (lf 113260167282716)) (node (lf 103914386186389) (lf 129206509478091) (lf 2040052) (lf 103914386186389)) (node (lf 11879653513) (lf 123709085524113) (lf 3326245) (lf 11879653513))) (node (node (lf 11476885643) (lf 11289668611578937106450) (lf 1892455) (lf 3285391)) (node (lf 117110136348821) (lf 103916399665309) (lf 132507057627309) (lf 138550679928886)) (node (lf 157231907782670) (lf 14832771277) (lf 139105067245789) (lf 157231907782670)) (node (lf 129205167038635) (lf 22951952454) (lf 3473723) (lf 129205167038635))) (node (node (lf 3154239495) (lf 12685058197) (lf 62129454243881) (lf 3219847)) (node (lf 100065759912070) (lf 5302198343) (lf 132506789224625) (lf 123159127523406)) (node (lf 1417385) (lf 114912858267791) (lf 8658067569) (lf 1417385)) (node (lf 11611234445) (lf 23220420634) (lf 3162443) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 12684992653) (lf 6510321741) (lf 3457359)) (node (lf 113809185431691) (lf 30239992635415) (lf 132506789404841) (lf 3383707)) (node (lf 48932092911641) (lf 6912794631) (lf 1085497268139327664) (lf 126458870415456)) (node (lf 56628003282983) (lf 999913480378728590) (lf 3162371) (lf 56628003282983))) (node (node (lf 13355835527) (lf 96768768688270) (lf 1008927826794610844) (lf 3244381)) (node (lf 6493974569610265067656) (lf 66524279021593) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 483355) (lf 14027399305) (lf 136355885252788) (lf 483355)) (node (lf 1035923583082487942) (lf 114912858316945) (lf 3359007) (lf 1035923583082487942))) (node (node (lf 5033287691) (lf 1080961229026328744) (lf 123709890896033) (lf 3309929)) (node (lf 12013756563) (lf 138001260044443) (lf 62129722712109) (lf 136349911810076)) (node (lf 8117414157133615939732) (lf 1679437) (lf 16980598971) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 1736915) (lf 3522863) (lf 58827026571307))) (node (node (lf 112709673787531) (lf 100067639189650) (lf 1612345298024710182) (lf 3359091)) (node (lf 204823) (lf 139100905971869) (lf 1135039063399170220) (lf 128655343566906)) (node (lf 2214797329) (lf 15906480269) (lf 139104664395965) (lf 2214797329)) (node (lf 837765199746654346) (lf 8120901717) (lf 3350935) (lf 837765199746654346)))) (node (node (node (lf 1105927) (lf 1433647) (lf 8389369933) (lf 3408215)) (node (lf 113811198697611) (lf 1396146124410372118) (lf 136905372803273) (lf 3506559)) (node (lf 87971199107220) (lf 113263121064070) (lf 24831230002) (lf 138553498501216)) (node (lf 56628003266567) (lf 53331750412361) (lf 3260675) (lf 56628003266567))) (node (node (lf 7305658333200028598407) (lf 62125695688749) (lf 15101321423) (lf 3408225)) (node (lf 7674638256168252850312) (lf 33539064487979) (lf 130307900334251) (lf 113259898847256)) (node (lf 102814874558603) (lf 5302231115) (lf 70926621024345) (lf 102814874558603)) (node (lf 7046766631) (lf 132506252353743) (lf 3490079) (lf 7046766631))) (node (node (lf 9597722763) (lf 1466419) (lf 123709957996704) (lf 3457387)) (node (lf 99516071190675) (lf 1126003273486385306) (lf 139104396091627) (lf 1490998)) (node (lf 2214813719) (lf 6241787981) (lf 68727329366109) (lf 2214813719)) (node (lf 58827831861259) (lf 7852466261) (lf 3408183) (lf 58827831861259))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 127558852821190) (lf 3506547)) (node (lf 3691175943) (lf 1135011022027194524) (lf 13577380161132188991568) (lf 1687630)) (node (lf 88521223381137) (lf 43435743043599) (lf 1139548161054572732) (lf 88521223381137)) (node (lf 1417261) (lf 6510288921) (lf 3227973) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 139103322218709) (lf 3539287)) (node (lf 927837190347636870) (lf 12282380438) (lf 1117024664621465800) (lf 100065222246416)) (node (lf 1269787) (lf 5973286983) (lf 8121131061) (lf 138553901154406)) (node (lf 100616656707719) (lf 62127843434513) (lf 3416479) (lf 100616656707719))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 53332555800609) (lf 3228003)) (node (lf 3422740499) (lf 1414163272303001626) (lf 138004481532075) (lf 100066027552796)) (node (lf 102264984453258) (lf 58829174300683) (lf 13872528070709319761976) (lf 102264984453258)) (node (lf 11879653543) (lf 123709085556881) (lf 3195173) (lf 11879653543))) (node (node (lf 10403045515) (lf 3959873587) (lf 194620672491619) (lf 3244397)) (node (lf 99516339658901) (lf 68723570860077) (lf 139104127639725) (lf 128655075131446)) (node (lf 157232310468630) (lf 14832738507) (lf 14020102025498824769596) (lf 157232310468630)) (node (lf 96218878664843) (lf 16443416725) (lf 3211577) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 12685058227) (lf 127008761233574) (lf 3375481)) (node (lf 100615582834823) (lf 1745101) (lf 132507057856721) (lf 1966192)) (node (lf 88521156264080) (lf 1504245711217672206) (lf 2056415) (lf 88521156264080)) (node (lf 7315365933) (lf 66526963769429) (lf 3162439) (lf 7315365933)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 139103322218653) (lf 3473755)) (node (lf 97317584773263) (lf 66524279136309) (lf 1925227) (lf 123154966773776)) (node (lf 3959644179) (lf 14027399367) (lf 139104933028021) (lf 136355548954736)) (node (lf 127005875364007) (lf 53331750363153) (lf 3547567) (lf 127005875364007))) (node (node (lf 900812294115631238) (lf 132503030849681) (lf 12987084341976047943712) (lf 3424615)) (node (lf 12013707411) (lf 138001394393259) (lf 1126029664986939562) (lf 123155772080156)) (node (lf 121506572230797) (lf 113813212455051) (lf 16712106216) (lf 121506572230797)) (node (lf 15637815465) (lf 132505178546321) (lf 3211559) (lf 15637815465))) (node (node (lf 13624369291) (lf 102816619602099) (lf 57731273482311) (lf 3375473)) (node (lf 810733705035423890) (lf 139100906021045) (lf 139104127393965) (lf 1523770)) (node (lf 1318945) (lf 15906513101) (lf 139105067180253) (lf 1318945)) (node (lf 102816082649227) (lf 22951952406) (lf 3506491) (lf 102816082649227))) (node (node (lf 5301723143) (lf 16443220149) (lf 66527500754985) (lf 3375485)) (node (lf 100065692762246) (lf 6912811079) (lf 132506990739664) (lf 126457662455886)) (node (lf 1482921) (lf 122609573945487) (lf 8658067553) (lf 1482921)) (node (lf 15906218155) (lf 190221686226970) (lf 3342667) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 8389402717) (lf 3490127)) (node (lf 96216999387271) (lf 1396146674501828646) (lf 136904835915977) (lf 3408255)) (node (lf 88520954929301) (lf 12027736546106405347334) (lf 7852548147) (lf 128657893703776)) (node (lf 56628540153895) (lf 999913480378695822) (lf 3187075) (lf 56628540153895))) (node (node (lf 11208417415) (lf 96768768655502) (lf 1135030266232471708) (lf 3277149)) (node (lf 7674566190327676371080) (lf 11511025036863824265240) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 3959644179) (lf 15638012041) (lf 138554908508340) (lf 3959644179)) (node (lf 1035927981128999046) (lf 123709085573321) (lf 3408159) (lf 1035927981128999046))) (node (node (lf 2885902347) (lf 1080961229026328720) (lf 123709958095056) (lf 3342697)) (node (lf 14161240211) (lf 846779546229620890) (lf 68726792478765) (lf 138548935098396)) (node (lf 8117414157133615939724) (lf 5436448843) (lf 16846250171) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 1728658) (lf 3244337) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 102266662445202) (lf 128108608643239) (lf 3391859)) (node (lf 3691192343) (lf 139100905906333) (lf 1974385) (lf 131953878499386)) (node (lf 6509830169) (lf 8707854109071898132620) (lf 139104127525053) (lf 6509830169)) (node (lf 1053944579064430763) (lf 5973385241) (lf 3547567) (lf 1053944579064430763)))) (node (node (node (lf 1543626759) (lf 26941189349391) (lf 8389369885) (lf 3424599)) (node (lf 113811198697607) (lf 100617327796375) (lf 136905372803241) (lf 3539327)) (node (lf 84122707067016) (lf 126457260597382) (lf 24831082546) (lf 128658296356966)) (node (lf 10847144907794660253702) (lf 62127843434569) (lf 3293443) (lf 10847144907794660253702))) (node (node (lf 84122371432583) (lf 62125695688745) (lf 15034212558) (lf 3490145)) (node (lf 7674638256168252833928) (lf 33539064422427) (lf 138004616011979) (lf 123155503644696)) (node (lf 85772310036618) (lf 7181279307) (lf 13872528070710125199448) (lf 85772310036618)) (node (lf 3825606697) (lf 123709085573265) (lf 3522847) (lf 3825606697))) (node (node (lf 10403029131) (lf 3691421747) (lf 123709823778976) (lf 3506539)) (node (lf 117108257235091) (lf 9224218816401005428890) (lf 132507057873101) (lf 113261912113206)) (node (lf 2214813711) (lf 7315529805) (lf 68727329235005) (lf 2214813711)) (node (lf 10994520702001000833034) (lf 7852499029) (lf 3424567) (lf 10994520702001000833034))) (node (node (lf 1171471) (lf 7852171315) (lf 127558852821158) (lf 3539315)) (node (lf 188423) (lf 178126521466952) (lf 13577380161132188991536) (lf 1835104)) (node (lf 123705863938201) (lf 1504246261309063238) (lf 1139548160517701820) (lf 123705863938201)) (node (lf 3288703019) (lf 8120901705) (lf 3260741) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 1360113478899417102) (lf 123709890928797) (lf 3359067)) (node (lf 1187857) (lf 12282282134) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 3959660571) (lf 7047028807) (lf 8389566549) (lf 131957099724906)) (node (lf 127005875314855) (lf 62128917192781) (lf 3449251) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 70925010280481) (lf 3309923)) (node (lf 3422773267) (lf 1414163272302936090) (lf 1126029664987136202) (lf 102265050841116)) (node (lf 1286173) (lf 7181262859) (lf 16712106216) (lf 1286173)) (node (lf 11342766217) (lf 132505178579089) (lf 3227941) (lf 11342766217))) (node (node (lf 11476787339) (lf 3691405331) (lf 1884387) (lf 3309933)) (node (lf 117108525703317) (lf 68723570860061) (lf 139104396091597) (lf 131953610063926)) (node (lf 157232310468622) (lf 15906480331) (lf 14020102025498287898684) (lf 157232310468622)) (node (lf 129204361732267) (lf 1098999269653364884) (lf 3309881) (lf 129204361732267))) (node (node (lf 3154239499) (lf 12148170901) (lf 1908841) (lf 3449251)) (node (lf 83573018345606) (lf 14228750536) (lf 132507057856689) (lf 2031736)) (node (lf 123156108116112) (lf 122609573945547) (lf 2048222) (lf 123156108116112)) (node (lf 11879686315) (lf 66526963769417) (lf 3211591) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 97318524510351) (lf 139103053717661) (lf 3490139)) (node (lf 114908697043081) (lf 31339772715033) (lf 59930565173323) (lf 126453501706256)) (node (lf 221203) (lf 15638012103) (lf 136905641074869) (lf 138554572243056)) (node (lf 127005338427527) (lf 62128917192721) (lf 3383707) (lf 127005338427527))) (node (node (lf 1138699) (lf 132503030833297) (lf 123710025212113) (lf 3457383)) (node (lf 10403111059) (lf 102816351084699) (lf 1126029114627145898) (lf 126454307012636)) (node (lf 121508719763613) (lf 129206509461643) (lf 2040040) (lf 121508719763613)) (node (lf 15637749897) (lf 132506252353681) (lf 3309867) (lf 15637749897))) (node (node (lf 13624500363) (lf 100617462112403) (lf 1612345848116297798) (lf 3457393)) (node (lf 954862087519248530) (lf 103916399599773) (lf 1135039063399415980) (lf 113262180548666)) (node (lf 2214830105) (lf 14027432077) (lf 139105067180221) (lf 2214830105)) (node (lf 129205167055019) (lf 188022394503190) (lf 3522875) (lf 129205167055019))) (node (node (lf 5301985295) (lf 16443154581) (lf 13282196226605859799080) (lf 3391869)) (node (lf 1253401) (lf 6912860231) (lf 132506990739632) (lf 128656685744206)) (node (lf 1482925) (lf 122609439694991) (lf 8658034801) (lf 1482925)) (node (lf 12685025453) (lf 23220273178) (lf 3359055) (lf 12685025453))))) (node (node (node (node (lf 1204363) (lf 15906218125) (lf 6510321693) (lf 3539279)) (node (lf 113809185431687) (lf 1396146674501828630) (lf 136904835915945) (lf 3441023)) (node (lf 720660063086346376) (lf 127007486189767) (lf 24831230050) (lf 131956428636256)) (node (lf 30239724199943) (lf 999912930287337614) (lf 3195139) (lf 30239724199943))) (node (node (lf 13355901063) (lf 96218677297294) (lf 1135030266232406172) (lf 3318163)) (node (lf 7674638247921714299016) (lf 11511308765289616048152) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 3959644171) (lf 1044949476249747592) (lf 2039929) (lf 3959644171)) (node (lf 1384489) (lf 132505178595529) (lf 3440927) (lf 1384489))) (node (node (lf 5033385995) (lf 1080961229026295952) (lf 123709958095008) (lf 3391851)) (node (lf 7748434236364146507923) (lf 1126003273486450858) (lf 13429734148749316948012) (lf 1425454)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 138555311341754) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 1744981) (lf 3277107) (lf 58827831894059))) (node (node (lf 112710479126669) (lf 1482805) (lf 128108608413863) (lf 3424627)) (node (lf 3691175955) (lf 851282596235411612) (lf 70926084186217) (lf 136351925076026)) (node (lf 6509830161) (lf 1695823) (lf 1139548161054703836) (lf 6509830161)) (node (lf 1053937981860438154) (lf 6510288969) (lf 3178821) (lf 1053937981860438154)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 68725987057693) (lf 3473751)) (node (lf 927837190414786698) (lf 100617260679318) (lf 132506789159081) (lf 83572547584016)) (node (lf 87971199107208) (lf 1646665) (lf 2007157) (lf 131956831289446)) (node (lf 100617059377319) (lf 62128917192783) (lf 3326211) (lf 100617059377319))) (node (node (lf 110510650499207) (lf 62125695688721) (lf 1843297) (lf 3514795)) (node (lf 1204243) (lf 32439015923739) (lf 138004616011947) (lf 128653061865496)) (node (lf 102265051635858) (lf 7181295691) (lf 13872528070710125199416) (lf 102265051635858)) (node (lf 7046832169) (lf 132505178595473) (lf 3277089) (lf 7046832169))) (node (node (lf 11476770955) (lf 3959857203) (lf 1859683) (lf 3539307)) (node (lf 99516339626131) (lf 1126002723126591642) (lf 132507057873069) (lf 123157516910646)) (node (lf 2214780943) (lf 7315628109) (lf 14020102025498824900700) (lf 2214780943)) (node (lf 10994736881380184383498) (lf 16443482325) (lf 3506487) (lf 10994736881380184383498))) (node (node (lf 3154255887) (lf 7852204085) (lf 1044962122311188646) (lf 3309941)) (node (lf 450583) (lf 1679561) (lf 13577380161132188794928) (lf 1884262)) (node (lf 123705863938193) (lf 1504246261309063182) (lf 1139544861982818492) (lf 123705863938193)) (node (lf 7315234859) (lf 5973286937) (lf 3293509) (lf 7315234859)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 139103322218701) (lf 3391835)) (node (lf 79724190736521) (lf 100617260679318) (lf 1117020816129196200) (lf 1179664)) (node (lf 237595) (lf 5973352521) (lf 13724936103172250435636) (lf 136355146301546)) (node (lf 127004935774343) (lf 53331750395921) (lf 3482023) (lf 127004935774343))) (node (node (lf 110512261177481) (lf 97318524493969) (lf 12987084341976316444704) (lf 3342691)) (node (lf 10134659219) (lf 1414162721943142426) (lf 1126029664987136170) (lf 1277980)) (node (lf 121506840682651) (lf 12175328513094859710474) (lf 16712106216) (lf 121506840682651)) (node (lf 15637749927) (lf 132506252353737) (lf 3309861) (lf 15637749927))) (node (node (lf 13624270987) (lf 3959840787) (lf 1917155) (lf 3342701)) (node (lf 117110136316053) (lf 11658900734476825231388) (lf 139104396091565) (lf 136351656640566)) (node (lf 157232310435854) (lf 13758980237) (lf 139105067245805) (lf 157232310435854)) (node (lf 102815948431499) (lf 5973270551) (lf 3391803) (lf 102815948431499))) (node (node (lf 5301723147) (lf 16443154611) (lf 66528037642343) (lf 3187075)) (node (lf 100065759912082) (lf 1630279) (lf 132507057660081) (lf 2064508)) (node (lf 160532187676712) (lf 114912858300559) (lf 8658067577) (lf 160532187676712)) (node (lf 12684992683) (lf 23220420682) (lf 3342663) (lf 12684992683)))) (node (node (node (lf 10134610055) (lf 96218744414351) (lf 139103053652125) (lf 3539291)) (node (lf 114910844559497) (lf 66524279136297) (lf 59930565173291) (lf 128652524994576)) (node (lf 3959644171) (lf 13490512009) (lf 139104664330421) (lf 138555109113976)) (node (lf 127005875298439) (lf 123709085573325) (lf 3162383) (lf 127005875298439))) (node (node (lf 1812062219) (lf 132503030800529) (lf 123710025212065) (lf 3506535)) (node (lf 12013723795) (lf 138001260109995) (lf 1941613) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 113263389532298) (lf 16712106216) (lf 6936696433977169445004)) (node (lf 1044931881915957384) (lf 8265082710607389065360) (lf 3457327) (lf 1044931881915957384))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 1612345848116297766) (lf 3482023)) (node (lf 1237015) (lf 139100906021037) (lf 1080994218401956012) (lf 123157785346106)) (node (lf 2214830097) (lf 15906611405) (lf 139104664527069) (lf 2214830097)) (node (lf 129204361715851) (lf 22951804950) (lf 3244349) (lf 129204361715851))) (node (node (lf 81605370723237347941498886) (lf 1098981675319574676) (lf 136905372803303) (lf 3416479)) (node (lf 48930482233367) (lf 5302181895) (lf 132506990543024) (lf 131955220676686)) (node (lf 12081004712) (lf 999913480378728646) (lf 8658034785) (lf 12081004712)) (node (lf 11879686285) (lf 1810525) (lf 3408207) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8634b822f0d8d 0x1c8e1c3831b0705 0x168a392c06f0429 0x11dc38445a38d06) (w 0x48c0a947278e06 0x1cae1d183828e53 0x14b2396c1230dbd 0x168c314472f88ee)) (q (w 0x167434085708e63 0x1cd634186808e67 0x1ce62b887378c52 0xe7434e473b8876) (w 0x165c31e473d8e1e 0x1a7239fc4630c7b 0x1cd4339474180de 0x6dc24c47358ae2))) (q (q (w 0x1d16341865a8e87 0x1a062b884f10d02 0x1d1e1d183a905e9 0x89a3a4c59b0b59) (w 0x624109474b83ba 0x1d3e0cc82948e9b 0x1a2c2b8475181e6 0x15c42cd868c8ea7)) (q (w 0x197c2d445ad8b5a 0x3bc39447558b7e 0x1d6606f82928eaf 0x8523adc12302a9) (w 0xeb41c2475d838e 0xc7423384968ebf 0x1d8e3aa81548ec3 0x1d960fb81fb0ad1)))) (q (q (q (w 0x13ea3b3c16d0dd9 0x66c23647698996 0x1b2c377847f0ed7 0x1db637a86f30d8e) (w 0x1b6a3b7c4cb0969 0x112a3b8c6f705c2 0x150c16447738756 0x18bc316477585c2)) (q (w 0x180e32f86028eef 0xedc22547798d12 0x181631786048ef7 0x18522cac5950b99) (w 0x1df631485cd8d06 0x16942ebc67f0bad 0x104c1d282f48eff 0x1e06223844b082e))) (q (q (w 0x1e02343c6870ae1 0x104c17a47818856 0x165c2df4783882e 0x4c4003812e8f0b) (w 0x4c614486ca825f 0x1bac3c3c39f05e9 0x183633a860c8f13 0xf761ee878b8b4e)) (q (w 0x169a304c6830c11 0x197c344478d8b2a 0x85c2dfc5710b7e 0x170e2cd85c28f1f) (w 0xa5a3c8c60d0c01 0xfa436b47938336 0x19fc33e47958d9e 0x16662cc85aa8f2f))))) (q (q (q (q (w 0x5dc2e986790b65 0x1e6e2f382ec8f33 0x16460bb85910b71 0x16e62c986650a15) (w 0x15d23cec053044d 0x164163479f8a86 0x150c16547a18592 0x1e9612982b28f47)) (q (w 0x185a3d3c42b0ae9 0x1eae30587a98cfe 0x11123d6c5770de9 0x122c3c182f50762) (w 0x1ebe29c853d0a32 0x16a23d8c57d0de9 0x1ed61b887b38c06 0x1ede2bd85770e11))) (q (q (w 0x1ee6376857f0de9 0x55a3ddc2730521 0x19d430047bd87ba 0x1f060cd82268f7f) (w 0xe141c1830d00ba 0x76c11347c38116 0x1f1e23b84608f8b 0x15cc0ed879d0595)) (q (w 0x1f2622887048f3b 0x88a3e5c27501b9 0x125a3e6c08b03b6 0x1f3e27f84fd0642) (w 0x1a2a3e8c27704c9 0x16ae2d5868b8c5e 0xa4a3e9c5ad02ad 0x19723eac0f104c2)))) (q (q (q (w 0x12ec22b45978b2e 0x1034385465d80b6 0x81425d47d78d76 0xd6c27147d983ee) (w 0x1f7618483848fb7 0xd023efc6750ccd 0x1f861c2838706a2 0x1f8e02780550145)) (q (w 0x154a331c6830cc5 0x164c33e86838a22 0x1f9633985328b27 0x16c43f3c6770b05) (w 0x7243f4c1770002 0x19fc33247eb8386 0x1fbe11484fe8fdb 0x18e23f8c1c70431))) (q (q (w 0x231cc6650cfe 0xc322c1c5850b06 0x144428545858636 0xe1c2c283828ccb) (w 0x1fce0fa81e88b0b 0xbd23fac253050d 0x166c2ee47f7874e 0x17760c484628b37)) (q (w 0x1fe602c805b0979 0x1fee02a80570979 0x1ff61ce822f09e1 0x17f23ffc4cb096d) (w 0xb442b545fd8e8a 0x132c2b347458a1e 0x200e129850c9003 0x192a402c50f0ad5)))))) (q (q (q (q (q (w 0x17662ec88078cbe 0x20262b6827b0acd 0x202e0fb81fd0445 0xad2406c1b30445) (w 0x191a2ecc4a70bb2 0x13dc26f46478cfe 0x199c33a8648901f 0x13ea333c4a90c93)) (q (w 0xf3c2b648118902 0x17e633b85f89027 0x155240ac3ab0889 0xa8437a48178982) (w 0x206e26084ee9033 0x1e2233ac6750c75 0x1ada3c4c6eb074a 0x5f4124481d85aa))) (q (q (w 0x13fc0dd8496903f 0x16c1a0482189f6 0x209614a86ca9047 0x1bc2413c1c70db5) (w 0x5e412248298976 0x11443784245848e 0x1e1a415c6ef048f 0x151425a43a5874a)) (q (w 0x167433d85548f0f 0x43f385e68b3b 0xedc17a45e785da 0x112c1ac84468fcf) (w 0x20be2bd86f6905b 0x109621282f3084d 0x1982213c39d0875 0x1cc421b46618c5e)))) (q (q (q (w 0x20ce07181529063 0x169241ac25d0525 0x1ce421b48378cfe 0x20e63d486848e73) (w 0x101441dc57107ee 0xcc42f3483d8af6 0xc6c238483f8656 0xd7c27048418642)) (q (w 0x12a4157850c9087 0xfdc2ce8614855f 0x185626084a28b3b 0x185a422c47f0a01) (w 0xfec3948617906e 0x11d428048378246 0x1f9e1d887e6908f 0x2126197811707f5))) (q (q (w 0x140427d82011085 0x192c32f861a9097 0x5fa325c4a907ee 0x6740c8800903a6) (w 0x9dc13d82c68cbf 0x554398843a909b 0x213e08a81528e63 0xe0a406c80d044d)) (q (w 0x10da428c05b00a6 0x552429c3f90efa 0x1f42d5c5710b56 0x163c2f185fa90ab) (w 0x18b22fdc001066e 0x1e2c0ab462d8cc2 0xf740a9466187b6 0x654241846c87bb))))) (q (q (q (q (w 0x21661c5843a90af 0x184242dc1b30345 0x15c2345c5710d16 0x64c14a485d8d0a) (w 0x2186202873890bf 0x19f633e867f0d09 0x1a162a7867f8ae2 0x12f22f8c5f105d9)) (q (w 0x7ec25e4863889e 0x1846317861090cb 0x1a32433c38906d9 0x15c415b88698b36) (w 0x17462f285d090d7 0x17962b882870d1a 0xdfa436c38909d5 0x1542437c3830046))) (q (q (w 0xaca2a8c5710cfa 0x21bc18642d585aa 0xc341c0467d86fe 0x1cd639a872e90e3) (w 0xa4414980250345 0x21d6077815290e7 0x21de1af835b0889 0x14f243cc47708b9)) (q (w 0x654236487b890e 0x17ac176487d890e 0x11b4014830a8bd7 0xc24239487f88d6) (w 0x11ac3a184729103 0x220e23f85348e87 0x12ea442c0210709 0xada443c1c10652)))) (q (q (q (w 0xce433e48898246 0x22360db84949117 0xfea447c44f08b9 0x17bc17648918246) (w 0x118c0d5847c8bdf 0x18bc30e41ab88ba 0x18be43485708c3b 0x12dc25a805d067d)) (q (w 0x18be31782b290d3 0x10e231dc7bf0c75 0x101439bc5710e6e 0x15c441c83f88f7f) (w 0x224e17e836c9073 0x10ea40ac42b1029 0x11fc27d48958712 0x1de63bc8570912f))) (q (q (w 0xdc244cc07102a9 0x94148489b85ee 0x1ed40aa489d8526 0x2ec3e5489f80e2) (w 0x1cbe2be872e8177 0x109a3e5c0f310bd 0x163400044278b02 0x163e2c780008b1b)) (q (w 0x22c3c5870001 0x162c00045898b12 0x162e2d881768003 0x5da2d8c5b302ed) (w 0x16dc0bb45b38b6a 0x16d62f482ec82ef 0x15c2176c5ed05d9 0x1a242b845b78d1a))))))) (q (q (q (q (q (q (w 0x17a633b85f28ae3 0x161a2cfc6770b3d 0x19e42d845878cf2 0x16d633c85b48b63) (w 0x16222f6c6710c65 0x19c42d945898ce2 0x17ae33885ea8b67 0xbb2000c6590001)) (q (w 0x189c2c642ed8cb2 0x17be31385ee8b1b 0x163a2e4c5e30b91 0x6dc3b0458f8bc6) (w 0x17ce1ad880e8bc7 0x1972313c0030f85 0x15ec430463380b2 0x19762bd87be8cb3))) (q (q (w 0xdca338c2f706fd 0x180c1fe83df02a2 0x1a1c2b887a90c1a 0xcbc449467790ba) (w 0x1a263d485fe8cf3 0x1402346c5d70565 0x13841008179092e 0xb5608c82d48ec3)) (q (w 0x13fa3dfc01b0345 0x185c0aa47c386be 0x217e0c08294901f 0x2082430c11710e9) (w 0x1ecc0aa489389aa 0xd02451c3731143 0x22961c2837f00ae 0x13ec280820109c1)))) (q (q (q (w 0x15ac10284de914f 0x3b4074858e9153 0x179a456c1571157 0x1132457c2ff05f2) (w 0x1540f348b182de 0xe4c450836e9167 0x45c41948a180e2 0x14dc2328290916b)) (q (w 0x22e60d98290916f 0x22ee3a9859902a5 0xfda45ec15f113d 0x1eac1ed46898d12) (w 0x22fe1f880e307f2 0xf7a460c1171071 0x18fa461c2f701be 0x11741fb88c58c3a))) (q (q (w 0xfe2463c32f05fa 0x12742a748c98c2e 0x12763cb83f70a0e 0x15c001830d0709) (w 0x233633e83411197 0x22467c2e10ad5 0x92c3ac48d18042 0x235617c883e91a7)) (q (w 0x163c32248d785fe 0x236e265886891b3 0x1c42d5c1170b55 0x19562f7865491bb) (w 0x226246fc1f3098e 0x58c41948e18b5a 0x2396287853891c7 0x11fc29e48e78a0e))))) (q (q (q (q (w 0x23ae28c853891d3 0x17de2c785f70609 0x1464454c8a90acd 0x23be23f887e91db) (w 0x1034478c11907f1 0x23d612985e491e7 0xfe247bc2fd08b9 0x15b247cc117081a)) (q (w 0x9ec29148fb84f6 0x23fe3ef861891fb 0x15b241dc32f1075 0x12d247ec56711fa) (w 0x1144251490186a6 0x107420f82f49207 0x241e13e8568920b 0xff22c8c5910cad))) (q (q (w 0x144434246578246 0x153e260854e9213 0xb22485c48108d5 0x15142ba490d84ee) (w 0xc7418d84fa921f 0x13fc19084fc9223 0x24560ca82949227 0x245e1a5834706d9)) (q (w 0x24661a783470945 0x6fa48dc5110a9d 0xca41b741bf8066 0x11cc18e846c923b) (w 0xb2c1398262923f 0x4ac1654921859e 0x195a492c1e11247 0xbf41ec4927865e)))) (q (q (q (w 0x1e1c0ec84e29253 0x764165492b897a 0x21a42408454925b 0x24be2a084cb0ed2) (w 0x43c08880b701b9 0x24c62878536816f 0x11b423580290341 0x24d60cf82949267)) (q (w 0x12d249bc0e907bd 0x122c17a4939899a 0x24f6242846a9277 0x14f249fc2770a49) (w 0x133427d49418916 0x2516242853c9287 0x251e26987d90ad9 0x14da4a4c4d105e9))) (q (q (w 0xb7c2b6494b8a36 0xb6c2b5494d89a6 0x98a4a8c51b129f 0xb1c16589538186) (w 0x1a1c3ef850692ab 0xa5a4acc45112af 0x96c164495b84c2 0x9ec292495d85b2)) (q (w 0x258608988ba92bf 0x150426982e50ad9 0x25962a0857492c7 0x43a4b3c48d0a79) (w 0x7d412049698066 0x25b622788e692d7 0x14921c6c38d107d 0x14e24b7c49502f6)))))) (q (q (q (q (q (w 0x1f9c3b449718a36 0xb8c172817e92e7 0x25de4b8817e92eb 0x24a24a1c7e71285) (w 0x1f7c343468b8d16 0x140e11e850292f3 0x15a24bdc2050ad5 0xca4338497d89ae)) (q (w 0x18242e683d907ee 0x25fe0a583f88ce3 0xce417a498187b6 0x26160fd81e29307) (w 0xbdc4c3c45108b9 0x262e036875a9313 0x14e24c6c12307f1 0x23ac17a498f8a3a))) (q (q (w 0x264e04180089323 0xcde3cd85f9066d 0x17e6246847f0345 0x141c286826d0a2d) (w 0x265628c82f48a2f 0xb22476c8ed05e9 0x9ec1644997817e 0x74086499984ee)) (q (w 0x13ba4cdc30d004e 0x54182499d8c5a 0x5624cfc3db07b2 0x134447e49a18246) (w 0x20024d1c54105ea 0x1541c149a58a82 0x24e619c8938934f 0x108a2dac5b50be9)))) (q (q (q (w 0x61422f45f585e2 0x3bc0ab418588f6 0x26ae17b845c9353 0x1caa4d6c33d0705) (w 0xd5427d472b8672 0x26c619c837e935f 0x222a3fbc3a10fed 0xd543b0488b85de)) (q (w 0x26be4d788a68ec3 0x9623b0c7611041 0x92c28645c78b8e 0x26d60cf88809367) (w 0x19aa4c5c98b0709 0x143c28549b78c22 0x252e4a5817e9373 0x26ee17984d511f9))) (q (q (w 0xbd249ec3071279 0xbcc26f49bd86b6 0x109c31684f0937f 0x11dc278462d873a) (w 0xfdc3d583de9383 0x268a4e2c0e31387 0x17242f849a38f06 0x271e1e782f48b93)) (q (w 0x1a2619786890cf1 0x272608b880f1091 0x26424e5c59b0569 0x14e24e6c3a1074e) (w 0x11fc23549cf879e 0x19be2c6866e93a3 0x164e21b85930c55 0x18ae1ce899d084d))))) (q (q (q (q (w 0xb3a4cec1db0595 0x144436b49d383ba 0x46c08f858e93ab 0x474090858c93af) (w 0x106420a82f493b3 0x13224edc4450833 0x9cc16749dd869a 0x8ec11149df8596)) (q (w 0x15140ee82ca93c3 0x279611a822293c7 0x279e40681a5044d 0x17ea4f4c2730ad5) (w 0x1fcc11349eb8086 0x150c2b647f3844a 0x1ef607187bc93db 0x11b24f7c23b0449))) (q (q (w 0x1df41fb49f18322 0x1eac1ec477d886e 0xd5419f49f387fa 0x11224fac4bd096e) (w 0x18441ed49f7875a 0x50a4fdc75313f3 0x5224fec0cf0252 0x6924ffc1450172)) (q (w 0x6441104a01836e 0xb2c06182c69407 0x281e0fe84fe940b 0x89a504c11702a9) (w 0x19d422f4a0b8302 0x14f44b78538941b 0x18e631c850692df 0x1f3a507c27704c5)))) (q (q (q (w 0xefa508c179046a 0x2fc00443bf86a2 0x28560ed89209427 0x13f250bc19b0529) (w 0x6dc0d04a1983f6 0x1a6a0d0c46b08e6 0x261425a4a1b875e 0xc7c0844985897a)) (q (w 0x5ec1328292943b 0x1fa250fc2950346 0x142a510c18b0306 0x115425c4a2384a6) (w 0x289e2e18212944b 0x142a2b1c56312bd 0x814271495f91ca 0x8401184729453))) (q (q (w 0x229c18e83849457 0x11fc2364a2d874e 0x211e1c48846945f 0x112a518c4150749) (w 0x150c2b34a33874a 0x28de26d856c946b 0x28e60e384510949 0xd0251dc3070f05)) (q (w 0xc741864a3d86a6 0x29061398264947f 0x13ea521c5410f4d 0xd5425e4a458916) (w 0xe4c44f4a47896e 0x1f40378698913f 0x292e17e83709493 0x1f4a526c39309e1)))))))) (q (q (q (q (q (q (q (w 0x3bc1ed4a4f80fa 0x1bb40b3869694a3 0x1b7408a86b894a7 0x295e207843694ab) (w 0x1b0252cc4cf096d 0xe3c1b746c1822e 0x12dc51482ca94b7 0x1f43754a29948e)) (q (w 0x7342c685bc94bb 0x88402988d0839b 0x98c16248d18446 0x29860ed800894bf) (w 0x298e1658a0511a1 0xf3c2914a6583a2 0x29a62b68a678ad2 0xa5a535c1d102fd))) (q (q (w 0xd6c2704a6d81e6 0xb22537c4fd0a02 0xc2a538c2cf03ee 0xbf43774a73923e) (w 0x1504533894c94eb 0x11ca533c2df09a6 0xb7c4aa4a7785ee 0x204e409852294f3)) (q (w 0x29ee11381d50fe5 0x12da53ec4d71421 0x15040ea8a7f89a6 0x74440582ca9503) (w 0x148640985209507 0x1bfe1c8839d0dfd 0x204e20284070d89 0xdb2542c4cb09f9)))) (q (q (q (w 0xcbc1b74a87865e 0x2a2e20286d89513 0x10a2546c54513e9 0x79a547c447105a) (w 0x11443684a918a8a 0x2ac1ae806a9527 0xd7c26f435d8146 0xd861b0806886bf)) (q (w 0x12f2546c1dd1519 0xbc42144a9583ba 0x204c3eb442985de 0xd7e1af856a8faf) (w 0x77453748138ad2 0xee417a4a978442 0x941124a998766 0x2a765098a9b803e))) (q (q (w 0x108a54fc2950522 0xf3c48283590f06 0x29660ea8a589543 0x1494178888d0a79) (w 0x164164488d8a72 0x15cc13b827b109a 0x7ec10082209547 0x89402a81e8954b)) (q (w 0x2aa623b84ec954f 0x200626588fb1001 0x23ee2b48aa10ad9 0x1f62550c47f09f9) (w 0x132c2b44aab8652 0x2abe19783fa955b 0x2a3a558c3bb05e9 0x2a3e2b98447079e))))) (q (q (q (q (w 0x117231dc63b08b9 0x71c25246398c72 0x2ad6243846c9567 0x4ca55bc48505e9) (w 0xd4c4524ab980b6 0x2aee2b9867d061a 0x1edc385857f0e3d 0x20be41786ec8f6f)) (q (w 0x2af648282e50add 0x1cfe228873f0ae1 0x2afe37383f10d4d 0x88a560c3210931) (w 0x2b0e190849509f2 0x2b1617882f30781 0xa42563c32f0e31 0x196c2754ac984ee))) (q (q (w 0x2b3602a82209597 0xa5414880bf04c9 0x2b461f486f4959f 0x1a2566cacd0449) (w 0x5242b6804d06c6 0xef45244ad38286 0x26dc2864ad58756 0x6dc11249b787b6)) (q (w 0x2b0c1c24ad78376 0xbbc5164ac3947e 0xbbc1a08722945b 0xb2c0ed8a1295b3) (w 0xe3c3664adb8592 0x1440354add8daa 0x6600c803a95bf 0x1a92570c0d30221)))) (q (q (q (w 0x8042f94ae381c6 0x158e1e785628be7 0x24924a8c54312a1 0x15044a649258a8a) (w 0x206e2bc881a929b 0x29124fec2d913f9 0x15dc3414ae5874e 0x205e2bc88168d07)) (q (w 0x2002573c1d513c9 0x15044a348018a82 0x22d60ae88b4928f 0x24aa533c17d14cd) (w 0x15f439a492b8a8a 0x18ae2c0862a8e6b 0x23e04780030121 0x24607b800501f1))) (q (q (w 0x285207bc57d1235 0xbbc49740f9800e 0x24be4068ac29237 0x1fa50ac1fb09bd) (w 0xf62561c5890b42 0x114422f4ae98c12 0xa42338a0095d7 0x1740fd81e895db)) (q (w 0xbf423044b18962 0x2bc60c0822495df 0x2bce13280050345 0x2bd638082fd0e25) (w 0x2bde37b84c10949 0x290257cc05d0b09 0x290614a8291017e 0x27ca57dc63d130d)))))) (q (q (q (q (q (w 0x2bf61c182f70652 0x2bfe236891f0931 0xa962d885d30549 0x16c638984770e3d) (w 0x2baa2e9c195159d 0x1740f14b018302 0x15d2581c4b7096a 0x9ec29b4b058a8e)) (q (w 0x12dc52384e28a6f 0x1c3423b871689c7 0x29ce5398472960f 0x20a6194832f1051) (w 0x2c26001833d0b09 0xff2574cae90c51 0xcbc2544b0b865e 0x2c3e002812c961b))) (q (q (w 0x882588c0bd0259 0xd8c0354b1383aa 0x13fc1bb84b4962b 0xb1454882c8962f) (w 0xa3a548c007017a 0xa3e00280bd0346 0x15b2534c54314d1 0x14844be4b1989ae)) (q (w 0x7ec1634b1b89ae 0x2c7e12d817e963b 0x2814165805b0259 0x2c8e22888789643) (w 0x14ba47bc45111ed 0x774531452f88ee 0xe7421c4b258a8a 0xb2c16e8b1e964f)))) (q (q (q (w 0x2141134b29859e 0x2cb601382949657 0x64c597cb1f0525 0x150c2b44b31804a) (w 0x2cd62a284b69667 0xb1a290c5211665 0xfc41ed4b3785a2 0xd7e1af8b329673)) (q (w 0xd7a59dc41b0259 0x26fc291435f8a86 0xd7e1af85430a42 0x26fe010801f0529) (w 0x149259ec3210a79 0x6641134b3f84b6 0x2d0e0fe8acc9683 0xb145a2c0bd0525))) (q (q (w 0x80425b4b4784c2 0x66c1484b4989c6 0xa540ca8b1e9697 0x6545394b4d8526) (w 0x15dc33f8682969f 0x150c16d82c88cff 0x1d4c30283728d07 0x2d4e0c7829496a3)) (q (w 0x1c45aac5ad0eb5 0x2d6612e829096af 0x1422571c0ef15c5 0x19262288ab30c92) (w 0x19223ffc5410ffd 0x11fc499464984a6 0x24c623a89309267 0x20da2ecc1c70bb1))))) (q (q (q (q (w 0x11442864b5b865e 0xa142e587ed16bb 0x1cda5afc18904a6 0x15fc39d4b618afe) (w 0x2d9608b86b496c7 0x38c3534b678246 0x58c0b2869a96d3 0x8543aa875a96d7)) (q (w 0x289c2db475580de 0x2db61d78500944f 0xdca5b7c5790ae1 0x2dce17e8b7180fa) (w 0x29fa5bac0ef0511 0x9bc0bb4a7f83b2 0x146c3dc426f8352 0x113c2834b77905e))) (q (q (w 0x2a8c548800896f3 0xa4c012827b02fa 0x2682548c2770522 0x19c21049a180fa) (w 0x1632210c143027e 0x23942a94b7b80ea 0xc8c04c803a91cb 0xbf4197870c96fb)) (q (w 0x1bca5bfc37106de 0x62438647218e42 0x2e0610b875d0da6 0x15cc2238559151d) (w 0x2940dc8242951f 0x1bc0aa4b838152 0x71c3aa4b858246 0x2e1e28887348eab)))) (q (q (q (w 0x21625c4c1eb09c5 0x3cc14a43f587ea 0x674440419f833e 0x11b456b8afe90b3) (w 0x2e2e09480089103 0xb225c6c061027d 0x21c3ee4b8f8252 0x2e465ac8ace8fbb)) (q (w 0x12925b0c40716c1 0x101421c4b93900e 0x2e5e0458222972b 0x160a5ccca2b14e5) (w 0x64455a4b9b823e 0x2a840fd8a6e956b 0x13045c98b6e973b 0x272e4e585b696df))) (q (q (w 0x8e45cfc23502fd 0x2e8e1d6844a9743 0x105454c4ba58856 0x5625d3c44b088e) (w 0xe745ca477f8efe 0x2a64225439d8af2 0x2ea60758582972b 0x2412542c4831509)) (q (w 0x2eae26b856d1226 0x43c08880c901f5 0x28060108a00975b 0x11325d7c40711e1) (w 0x143c4d24bb19532 0x2ed6129862e9767 0x1ca2297c57d0a5d 0x3ac0ab4bb78e92))))))) (q (q (q (q (q (q (w 0x118c18a847c9773 0x544145431588be 0x46c5cd447d8432 0x2e6e0738ba88237) (w 0x154a3b9c42b0ee5 0x10545194ba9880a 0x28ce229850c882b 0x2dea5ddc229042d)) (q (w 0x18dc5194b7b80f2 0x2ef626584fe9467 0x5624bcc9790a11 0xeac2804bbf8b5a) (w 0x2f0e3c184469783 0x2f160fa82010975 0x13fc28084d91275 0x24ee1da8ab089b3))) (q (q (w 0x71c1584ab189b2 0x2f2603280a8978f 0x285c1488acd1539 0x11445b74a9d8336) (w 0x14e413b888c96df 0x2a7e5668a9e9797 0x1ce25e6c91311f5 0x3c40044bcf87fe)) (q (w 0x2ede5db85b697a3 0x13225e9c0350219 0xca41c045918b22 0x2f5e59e88fa97ab) (w 0x12a25ecc4770d01 0x11445edc85d0c8e 0x2f7e0c78ace97bb 0xbd2322c6450629)))) (q (q (q (w 0xffc4484be1891e 0x1e0c21e891a97c7 0x2f9e02b833e97cb 0x2f125f4c171088d) (w 0x196437b4beb80ae 0x2fbe202871e97db 0x1b2a5f8c0711351 0xb740bf4bf39352)) (q (w 0x2b445f64bf585b2 0x76c4914bf782b6 0x1e363c68b749247 0x15cc59481f9028d) (w 0xfa432c4bf985ba 0x2ff62418b6c97f7 0xb2416781f705d5 0xaf411142eb8ae6))) (q (q (w 0x55406f806d0526 0xb2a5ffc11302a6 0x300e1028c0183f6 0x2392602cbf70dd9) (w 0x1b1a3cbc5a50f2e 0x301e10788e5844a 0x3026114806d0302 0xe02605c0ef0fa5)) (q (w 0x16d41824c0d85ee 0x16d620288c8860b 0x63c5e58235163d 0x1b1c14a8bff142e) (w 0x5540a9806f01be 0x22c4064bff8226 0x2fe65fc817e981f 0x13c0a34c118f96))))) (q (q (q (q (w 0x283a609c5730596 0xcc0864c158186 0x306654186c6982f 0x14f2595c1dd1655) (w 0x218260dc2f50922 0x2a8260ec1171192 0x26e260fc20503fa 0x18644dcc5390fbe)) (q (w 0x9ec29c4c2187f2 0x15cc17582c91847 0x308608b8c2085d7 0x16d608985b502a5) (w 0x2fc08681bd0075 0x98c17880d5000a 0x14e429e82770a4a 0x309e56b853c984b))) (q (q (w 0x302c036806f0d8e 0xb6416e817f0d96 0x16d42b98c250592 0x1bdc34b86cb01de) (w 0x16d60ad816b105e 0x21842d287a911f1 0x16d437b86b702b6 0x2ffa2dacc050d96)) (q (w 0x304a5ffc1131192 0x19ec004855305a2 0x142c06a86631822 0x2ffc29c850f167e) (w 0x1bdc0ad824b04b6 0x2a8c5fc45538faa 0x14e400481b70256 0xa4408280f30a7a)))) (q (q (q (w 0x154a082c7d50526 0x5d408286f7080a 0x1a5c2da8c05105e 0x103c1258c20820b) (w 0x154e37b816b0d6e 0x54c02c8b370f2d 0x37c07981130012 0x56c2a9829305d6)) (q (w 0x1adc20787d50ae6 0x16d408286f702d6 0x89a082cc05105e 0x1bc3e942eb811a) (w 0x26e4343455381de 0x41608286ec8b6b 0x10da331c1170d21 0xc9401d479787d2))) (q (q (w 0x2a8e551817e9373 0x218a59bc3d706e1 0x86423183290382 0x218e0c482fd16e6) (w 0x11c23d0c5730f41 0xf3c49f4487890e 0xb2249fc1050a72 0x4f62b9813d026e)) (q (w 0xfa45f64425884a 0x109449f8bf6967f 0x158c29c4105820a 0x41608286ec884b) (w 0xebc246823f0a01 0x24fe11982228ac7 0x20643544bf783a2 0x2fe603e81569033)))))) (q (q (q (q (q (w 0x63c1124bff81c6 0x16e442e4c05846e 0x2ec05f810c9817 0xcc29c851904c6) (w 0x143c60540bf92e2 0xb2c0bf85730eca 0x16e23b2c24b0ae6 0x26a429c85a50a1e)) (q (w 0x5ac365869700de 0x16e612586c702b6 0x5fc16f89530ec9 0x25c42dc8175017e) (w 0x18341ed40bf820a 0x218420388308b73 0x5fc2688c1a8ecb 0x15ac0fd851903ce))) (q (q (w 0xb1c3d089510ada 0x20c62b982e1027a 0x1e1a4a9c61d07f1 0x45c46449839306) (w 0x304635b8861080e 0x16b44304c138d96 0x20c460986cf0d76 0x2fe0ad8105017e)) (q (w 0x304e44e87a10011 0x306e11e84d709fd 0x17ea4a4c9491305 0x92c6054983868e) (w 0x309629c850f1843 0x30a63d082df02fd 0x25c429e81b70012 0x1f546128291113a)))) (q (q (q (w 0x15b205fc105017e 0x122c48282f509aa 0x15cc29c853d0a32 0x1bb4612c5810de6) (w 0x2c7a615c10505c2 0x158c60e86cb1836 0x1adc3798407075e 0x30ac0ba86ed0b02)) (q (w 0x1b2a60dc10502b6 0x1d2443081530eb2 0x101c08b83f90c3e 0xb6c0bf4c1d8d6e) (w 0x30743764c2b85be 0x41405f8c1b1062 0x6243c740bf82b6 0x306e20388389063))) (q (q (w 0x9dc2904c1d822e 0xfa43b245219666 0x1d9637a86b70d96 0x1f7c1ff88050a15) (w 0x1bd41f486870e72 0x20160ad82e10ae6 0xf62361cc1d0d85 0x307435b4c2d85ee)) (q (w 0x4141258805185f 0x18aa402c0bf0f72 0x1bd434b86f307d2 0x7ec0f384cb0e42) (w 0x15b416387a1097e 0x15cc0b5813d05c2 0x56c3b2813d82b6 0x201408280bf0f72))))) (q (q (q (q (w 0x15cc16f8b1c8c57 0x2c763ac83da8ecb 0x37c618c3e913f5 0x4f436182931867) (w 0x2fc3dc88050c56 0x179a05fc6ed020a 0xb7c4964105872a 0xe3c39d413d8ae6)) (q (w 0x2fe05f842c8c57 0x1b0e2b982df1801 0x79c003897104c5 0x201636185730596) (w 0x7d428c8bcd09b1 0xb7c36182cb12fa 0xb7c58c44d98ae6 0x2552496c5730d87))) (q (q (w 0x15cc6014bcd8ae6 0x300e3a481549803 0x243261ac5830ca1 0x5fa486c57305b2) (w 0x7640bf4c3792ce 0x30ee4a089049873 0x146427f83b50845 0x24b44be84d7047a)) (q (w 0x20e21dac2df0ae6 0x48c60d44238246 0x56c2a986ca92fb 0x10c41fc45538d8e) (w 0x169c3d4860d07b6 0x48c3ab80ef0b4a 0x1b6c36586ed02b6 0x154e05f86970aa6)))) (q (q (q (w 0x1b2c2a9816b1821 0x21aa2a9c15b0dda 0xb9458c4c11838e 0x306e0e389ca9633) (w 0x14f261ec971159d 0x17e6148889d0bf2 0x56c34b85ad1709 0x5ac4be86b6987f)) (q (w 0x1b6c37686c7187e 0xb44346497d817e 0x5d45c28c250b4a 0x20bc376815b0d2e) (w 0x2c0a346c1230f72 0x2ef444b823d08aa 0x2eba612c5730996 0x71c15b85db0c3a))) (q (q (w 0xebc35b8c250de2 0x1b1c091868d02d6 0x92c41780bf0db6 0x1bb42c086f30bf2) (w 0x10b42a9897d0f72 0x2ef448983be817f 0xefe2b984cb0976 0x4122a9c11d0bcd)) (q (w 0xf9c41c8737023a 0x8f45e4410587c2 0x17e648685388bb7 0x1cdc3d4834507f5) (w 0x5fa346c40310ba 0x25f61d785630bb6 0x2e2a4aec57312b9 0x1940a24b8b8256))))))))) (q (q (q (q (q (q (q (q (w 0x2c3e0018b0e9793 0x15cc60081d9096d 0x5fc58f8682984b 0x1940fa80a2987f) (w 0x1f2c4df817f1652 0x25764ae8573005a 0x43a5e7cbcf0289 0xebc2ed4c418036)) (q (w 0x311632c86d89887 0x2f22623c1230d91 0x250417a4bc985ca 0x312e02988709893) (w 0x41a626c0d50281 0xa340874c4f81a6 0xbd44a2832510e6 0x314629e85390a32))) (q (q (w 0xb942b9841f146d 0x314e0da8294946f 0x86262ac4050845 0x34c08545bf8b7e) (w 0x2ff611f8bfc98af 0x21ca5c7c261171d 0x82262cc17b04b6 0x82603281d9099e)) (q (w 0xb224fac57313e9 0x1482402c56d100a 0xf4c08545218ae6 0x44262dcc490a72) (w 0xb8c0bf4c5d81aa 0x318606a810a98bf 0x1492631c50f1445 0xe2c39d4c6581a6)))) (q (q (q (w 0x318c29c438b87ce 0x31a620085f098cf 0x6d43df4c6b8806 0x31b620287188f7f) (w 0x31be17482030281 0x15cc25b81f71605 0x12d41a9856c98e3 0x31d6638886918e7)) (q (w 0x31c62b98c7118e5 0x31d2629cc53021d 0x1dc435b4c738ae6 0xffc203856b18eb) (w 0x255a63bc5490ae6 0x143c4ab4c798a22 0xf6a63dc4510a72 0x31fe37a8c7d87d2))) (q (q (w 0x1d4c30880ef18f6 0x218a63dc6ef0de2 0x218e2b986eb14ba 0x32062b989391891) (w 0x2522641c57314fd 0x1464641817f0922 0x25264b8853d0a72 0xf6c36d83e90dea)) (q (w 0x1bb422a86cb04a6 0x3bc14587530c22 0x321636585b70ba2 0x14e41a4850f0d09) (w 0xf9c1f08047066e 0x18441ed883d07f2 0x321e20287530c3a 0x1d4c30883db15a2))))) (q (q (q (q (w 0x218c1b38c850dee 0x126c0c486ed01de 0x16dc2e187530c0a 0x1bbc36585710c7a) (w 0x1b2c36386ed18f6 0x13fc11e869690c7 0x23ea63dc3890722 0x13fc48986db05be)) (q (w 0x85c10c8229038e 0x31ec1b786070b86 0x25c44b3817f09ae 0x1bac3768573065e) (w 0x20bc377818914ba 0x1bb42c086f30f72 0x2f541fb46078de2 0xf6c1ef843105ee))) (q (q (w 0x141a218c61d0c22 0x19ac22f89319262 0xebc22884310c7e 0x624036806f0d2e) (w 0x1b2c07785810de6 0x26a421a83da8863 0x3bc37685990c22 0x1e641534c7b8d96)) (q (w 0xa2c0f681ad04d2 0x173c10b821916ea 0x3bc2188c7b0b82 0x62407e86f10c0e) (w 0x15fc3dc86cb0dde 0x320c63944318dda 0x25c44b3817f08aa 0x1bcc3dc882f0996)))) (q (q (q (w 0x218c21886ed0b02 0x7d40bf45c18d8e 0x2ef44b889670b9f 0x15cc3ff84b506ea) (w 0x1704303c4550996 0x1ee42c086f30862 0x1b1c3768863105e 0x6045dd80aa8863)) (q (w 0x6842398a2b0036 0xe4417b869708ae 0x170c1b783730712 0xcbc3a985b70c0a) (w 0x1bb405f86c70de2 0x1b1c52e86eb0862 0xf9c12a85f68b83 0x18441ed85b507be))) (q (q (w 0x158c49947998ea6 0x1e403a879890c7 0x3bc1b386c708b2 0x24144024bbb8d96) (w 0x1fa2402c57305c2 0x8540d681870456 0x92c0e085e50516 0xb4413882c90596)) (q (w 0x101426088170d0a 0x1b6c37988050dee 0x48408e86b710c6 0x58452981130246) (w 0x24f45dd87d302b2 0x3bc21886ed0ae6 0x170c3a985990d96 0x1ccc33d85b70ba2)))))) (q (q (q (q (q (w 0x31fc36386f10b82 0x184436580ef0dda 0x41439c41878ea6 0x61e22b8186820b) (w 0x29da2e0cc8302fd 0x1e6436546858302 0x1bd23ccc36708b2 0x1b2c07787991862)) (q (w 0x1e66363807500f2 0xb3c2fc887b1871 0x56435b86db0226 0x16640b0824b04a6) (w 0x15cc3a987d30b6a 0x10b43cc86cb01de 0x61e3768431030e 0xfa436580ef13f5))) (q (q (w 0x61e37681870dea 0x16d62c088e90de5 0x1bb421881870f72 0xbf41f483d8830f) (w 0x2c72218c6870c1a 0x14e437a879987d2 0x255c286850f0496 0x1a1c3ef860d08a2)) (q (w 0x61c37686f10dde 0x205e52e86c6900b 0x3124431c98f02fd 0x133c2668a7792ce) (w 0xca41c784b50de6 0xbf42b98b7306e2 0x1b1c37586ed0ef2 0x115440286ef102e)))) (q (q (q (w 0x1bac21886ee902f 0x10c637688170dea 0xcdc2fd82fb126d 0xfe41fe84010806) (w 0x1f544928008866f 0x126c643877112ba 0x1adc1ed8ad10db6 0x44c08b812302a2)) (q (w 0x1bc03c8697066e 0x1a1c306849b00ea 0x26122fdc85d0f52 0x3b41948337007a) (w 0xaa4091815907fa 0x2f2a19bc49b0ae6 0xa4c14a8c611902 0x321c47c80df0d6e))) (q (q (w 0x1b6c24d89490dee 0x1d4c2cc85fb066e 0x1a1c306885d0f52 0x1bbc1b384550d8e) (w 0x14cc0d682a4866f 0x86422d851303da 0x604286850b042e 0xa0414982950496)) (q (w 0xfa41ec83db01be 0x1f7c2fd83370dea 0x1a1c33987850c1a 0x1b1c07e87330ae2) (w 0x1ada19bc6ef06ce 0xcdc218445b82c2 0x61c37680bf100a 0x10c64b38872866f))))) (q (q (q (q (w 0x2c7a285c1c71111 0x1a5c2b1897d076a 0x55a1dac06d00de 0x19b43a489b7086a) (w 0x1fbc10b44358a1a 0x316c0c084d50742 0xed421a80df052a 0x166c28586db18b2)) (q (w 0x1144286866d0b86 0x92c05f86c70dde 0x1604379842d0862 0xcdc41787b90dda) (w 0x10b430386f1030e 0x20bc3dc85810de6 0x1ada19bc6ed066e 0x92c45b43b5880e))) (q (q (w 0xa52218c50d0a1e 0x30ba21ac4731186 0x31444b8817f146e 0x21f4343860d086a) (w 0x75c0bf453388ae 0x1f542fc8b290012 0x1adc08981230db6 0x21743d488f907f2)) (q (w 0x67c2b9845710fa 0x1bb429986f7080a 0x14ce05f8187066e 0x31c22dac5b50dd9) (w 0x183421a8c5109a2 0x17e64a4887d0d0e 0x1a1c4ab87df0861 0x412218c5f9089e)))) (q (q (q (w 0x1ea41fc81210296 0x1014643885d01da 0x10c437b88e90de6 0xd9c2da85330936) (w 0x61c37680bf085a 0x25fc39c40bf866e 0x14b4285850f18ee 0x11ac14984750496)) (q (w 0xf641ed82f701be 0x1ccc33983e908ae 0x1ea42eb86870c1a 0x1962082c6f110ba) (w 0x41437b84051302 0x1a1c30686ed07d2 0xff2082c85d0f52 0x1b1a218c121066a))) (q (q (w 0x1ee419b8187020a 0x862082c0bf0dea 0x16345bd83fd0092 0x1434229863513b2) (w 0x37c07482930496 0xf641ed8181002a 0x1f7c3d485c3086a 0x1a1c42e85b70c1a)) (q (w 0x12624d86c708b2 0xf6c21ac8d30a19 0x113c343860d0fbe 0x1ee437a83e90092) (w 0x2fc0c38337020a 0x6ec2e740498dda 0x4160c48aea817f 0x61e37e89290e19))))))) (q (q (q (q (q (q (w 0x228219bc4511619 0x1a7a285c32f022e 0x1a62299c6e3170a 0x59c34845b5970a) (w 0x3bc36645f982c2 0x181e3ad86e88bf7 0x142a348c07d0db9 0x48c4e5450b82be)) (q (w 0x1d6c50486b48d33 0x20160af88e08fdf 0x2f4240bc15f0d75 0x4b243ec293113a) (w 0x1aa2444c2c90f42 0x38c4fd48b782ca 0x238635488c387d6 0x2526217820b0092))) (q (q (w 0x1a3a4aec0e31671 0x1bd20b2c16702ca 0x185c557468f8a72 0x132c581497d82aa) (w 0xf6c3c5872892ff 0x27ee3fd8b08936f 0x28de0bd85d308a9 0x1a52581c1230dd1)) (q (w 0x55c0a9806f0246 0x16d62da86dc963b 0x12f22e9c17b0ba5 0x1ccc3f24b2983c2) (w 0x54c09186908fcb 0x11dc3f2469182ae 0x2eee2418a6e970b 0xa925e8c22b02ed)))) (q (q (q (w 0x3c441a42a58362 0x1ff623b87fc906b 0x2b3a618c0290345 0x18b2579c87315e6) (w 0x6ec236462d845e 0x1d8c10a4c39832a 0x31261f586a68ec7 0x2c52411c3531045)) (q (w 0x5c5be4b15840e 0x1c86105872096fb 0x2aa2628c28115c5 0x8f41044aa98afa) (w 0x25fe2a0897e8413 0x2c6a3fec57d0ff9 0x30c1474b1b82fa 0x28a62a28a28851f))) (q (q (w 0xfd220ac42b0829 0x15ec5d443f58afe 0x82616e82089753 0x2eaa558c23d1561) (w 0x7ec0bf4bab85ca 0x316e0fa81e698b3 0x12763d487ed0939 0x2fa233fc40d0cfd)) (q (w 0xe4c5254c7187fe 0x138e10284e298e7 0x2bfa63bc2610011 0xfa436f4c7b8336) (w 0x171e00085c698ff 0x1a6a640ca9d0d8d 0x2c222fcc5f9102e 0xfa4385469b8116))))) (q (q (q (q (w 0x289410e8382902f 0x321e0ea8222990b 0x2822644c17b17bd 0x322e35a869500de) (w 0x882439c8b910e5 0x31fc37348b9954e 0x59e0b384268dcf 0xa4c07a80bd15b5)) (q (w 0x2e1e5c386f6954f 0x1bca63fca5d0431 0x30325c3c6ef170e 0x8043ed4c0d8712) (w 0x22c1118a250706 0x2e1a646c1df067a 0x20c5844b8787d2 0xb2c16f8c3e9613))) (q (q (w 0x1a0c5354c8f8a86 0x22535c543059e 0x150c1708923171e 0x2e3e0958c2e9247) (w 0xb840b58061179d 0x1a5c0048c1d0d6e 0x18b637784770c5a 0x98416482e1185d)) (q (w 0x18b636385430c5a 0x2e3c0048129185d 0x75c61f462d8c5a 0xfa43164b8f991e) (w 0x24940eb835e8c5b 0xb24130825b0012 0x58435b82e10596 0x2e2c35b41d78a86)))) (q (q (q (w 0x18b40eb8bcf82c2 0xb220ebcb8711c2 0x75c379462d98ee 0x37c5db86da83af) (w 0x31a2617c1d7183b 0x1c50f4c3f8732 0x26b604189ac98d3 0x2e0c01a89051791)) (q (w 0x30bc6344c8f814a 0x37c1ed4c2f83ae 0x241462682f498d3 0x20c64783a90746) (w 0x29d41b843a980c2 0xea452e86eb071e 0x1a5c45b81610d6e 0x1d4c32d86050ffa))) (q (q (w 0x56c36386ef0e66 0x10ea1d4cb87185e 0x163c1f48423187e 0x16643ad807900ea) (w 0x1ccc3a9868d0c52 0x1b6c3638c2f8246 0x50a61fc009015e 0xd44828bc918be)) (q (w 0x313606481070066 0x294c07881610d6e 0x2461f815b116e 0xea40eb8b87085e) (w 0x3240b5810682c3 0xe044c486f08753 0x18ac1c486eb135a 0x1a1c33a847716c6)))))) (q (q (q (q (q (w 0x1ff434b83e91313 0x1bbc36387330cb6 0x30ba61fc05b00a6 0x1b1c61f8009015e) (w 0x31a450f4c2f8db6 0x1c1f487530c22 0xea4019828e987f 0x1a5c05e88b7025e)) (q (w 0x24399865b0ffa 0x1b1c3778c2f187e 0x1ff605e8008851f 0x1bcc0eb828f02c1) (w 0x1bac1c78b6082c3 0x76c35b817f181e 0xb2c17082db05be 0x1e6a0ebc54303b6))) (q (q (w 0x1fc1cc84010b3e 0x18ac5b18739084e 0x1a341f487330c52 0x2edc3ad8123001a) (w 0xf43a985990db6 0x5845c381d70416 0x2624213869683af 0x1bbc1f487330c52)) (q (w 0x75e0eb805b00a6 0x1bac34b80891809 0x29ac1f4862b084e 0x1ccc314800904c2) (w 0x29ec5ac817e851f 0xe1417b87c70302 0x1bac34b8089180a 0x2d8c31584270712)))) (q (q (q (w 0x1a1c33a87330c52 0x4fa213c00907d2 0x109c377459f82d6 0x75c0b08b87051e) (w 0x77413082ce851f 0xe1431488949313 0x27cc1fe82f70b9a 0x1ce244ac5850652)) (q (w 0x4a44f9c3e9076a 0x29ae14781d70012 0x1cf437d80891129 0xfa40898b630c56) (w 0x75c5358427051e 0x248c22d41d782c2 0x56c5c6845a851f 0x1e64132827304ea))) (q (q (w 0x1d4c308842f14a6 0x18b2147c009051e 0x294a213c54305c2 0x3c422d842f189a) (w 0x2e1c147815b116e 0x116a0b0c1d702c2 0x9d4085428f8256 0x1c0ad829304ca)) (q (w 0x1baa39ecc33116e 0x1cf23ccc6f11616 0x30c5a2428f851e 0x58414780090e7b) (w 0xe6c03f416183ae 0x16242f885a10716 0x1fe00680e90b1e 0x1bca0ebc04307f9))))) (q (q (q (q (w 0xca41fe416182c2 0x5860b086f4851f 0x10dc2c782fb18d5 0xf6c07680e907b2) (w 0x1ddc30886ef07d2 0x3a417d85e68717 0xe6e1ed83d901da 0xe2c3a945898c22)) (q (w 0x1744d3438b807a 0x27cc2138b3e8b43 0x2624004438b8716 0x1cfc37847778a8a) (w 0x307450f48958dde 0x1d6a491c38b000e 0x16243a9407f80fe 0xf439c84030802))) (q (q (w 0x162403f86e08b13 0x1844200840307b6 0x1d4c39c8b630b32 0xe2c1f4820b007a) (w 0x224c17a407f9246 0x61c218839a8b13 0xf6417b898a9127 0x18742cc88930712)) (q (w 0x10dc20184010876 0x1d4c30887330c52 0xff2449c38b0db6 0x160c4cf81270666) (w 0x54188879b0bd2 0x1c3405783db07b2 0x187430888930012 0x10ec03f86db0ea6)))) (q (q (q (w 0x18a421b84030802 0x49e1f4838b0e66 0x25fc3ff81f71635 0x115459f83338a82) (w 0x49e0b081270716 0xdfc17783551041 0x10c42c1438b914a 0x1e6c1c58187086f)) (q (w 0xf6417b80150622 0x24057838907b6 0x184430e84010806 0x5843a987390e76) (w 0x89200ac07f07d2 0xcfc11c818f162e 0x12d440089bb02fe 0x1df221dc5410996))) (q (q (w 0x12d4194843b07fe 0x2cfc53e85410996 0x49c03f83e9002a 0x88200ac45502c2) (w 0x18b203fc239031e 0x9dc4f44127933a 0x224e18f810c8877 0xdfa491ca750dd5)) (q (w 0x75c1cd497f8fee 0x55432c84010e26 0x1664308861d0696 0x44c3a987390e76) (w 0x1e7c4c4c3e9002a 0xff419786fa9317 0x10042c281870736 0x14c01e8ab90226)))))))) (q (q (q (q (q (q (q (w 0x187430880150266 0x1ce439d834b0ea6 0x1baa0c3c3e91316 0x61a1cdc6ef0d16) (w 0x26244b280150e7a 0x16c0298584802b 0x61e449830c80b7 0x1bc43778a390db5)) (q (w 0x224e1bb833e8e7b 0x29402f80351195 0xe6c1d785a10106 0x22dc529845b00c2) (w 0x584004815b085e 0x26024c4c01507d2 0xc324c0c6f7080a 0xe6c1d7838b143a))) (q (q (w 0x116c07880c907d2 0x10bc4c488b714a6 0x262600a815b02c2 0x18b416c896902fd) (w 0x25a607885450412 0x217430687a91301 0x25a419989818d0e 0xfa41cd8b090012)) (q (w 0x11540ad81611312 0x116c2178a53116e 0x2e40844969802a 0xe2c004830d063e) (w 0x26041d7833300b6 0x31f41f4839b01be 0x294c45b845502b6 0x2f3c343860d085e)))) (q (q (q (w 0xc7e00a816112d2 0x1baa199c3af1359 0x25a63788337866e 0xe1405580350619) (w 0x56c1cd8089075e 0x10bc529823b116e 0x58418f801507d2 0x1fca0b0c6f5002b)) (q (w 0x2343f9431f803e 0x18e24c0c1990737 0x56c225498988a2 0x26760ed89e69317) (w 0x26324d3c8190d95 0x1ab24d6c7290c2e 0x1aa20b2c16516d6 0x16fa0aec6b702ba))) (q (q (w 0xd643e145bf8312 0x1f0e1a98bc50d5b 0x18524f4c5790de5 0x5c422549f3865e) (w 0x1ec43794a1d8772 0x116e22d86ec8f63 0x17d251cc23b1225 0x160437945f585de)) (q (w 0xace09182b294d7 0x1ae253dc7ad0ded 0x16fc3654ab991f2 0x2eea58bca5d0dde) (w 0x1940f34b3f82f2 0x6442434b5980c2 0x2d864f486f6890f 0x1bc25b1ca490429))))) (q (q (q (q (w 0x194a4e4c6b71392 0x123427d45ed8bda 0x2cbe5a98b2e8ca7 0xa34004801f044d) (w 0x7c5a04b6b84c2 0x1e765a1879c9683 0x1b1a5a1c0e307b9 0x1b40398b878446)) (q (w 0x2cb60148b2c971b 0xdca3dec1630f79 0x13fa31dc2fd0c76 0x1a5a5ddc4cf178a) (w 0xc51e4bcf82c6 0x223a607cabb0cfa 0x1e2c1ef488f8cea 0x307601081a48f17))) (q (q (w 0x30be1d884f310d1 0x28061108a010445 0x2d9255ccab90e01 0xf7a5b2c1530e52) (w 0x1c40ab4c3385fa 0x77459084bc987f 0x29e62a18a789643 0x14e2626c0610281)) (q (w 0x1f41b84c5f9592 0x2b26564888298d3 0x3d6001800701e9 0x281a635c1a90425) (w 0x120c0df4a0789ae 0x146444141bf832a 0x225c100884498fb 0x32462678aa0991f)))) (q (q (q (w 0x12ea09dc13b0149 0x5c42264c9389a2 0x224e1a88892992b 0x324e2a083391925) (w 0x1d2a392c22f0e49 0x22c0044c978332 0x58c3544c9985d6 0x8845f582269937)) (q (w 0x15140ed828d163e 0x143447f83fc97d7 0xa4c0cc8c76993b 0x144437b4c9f852a) (w 0x274e2a289d29943 0x1e4652587911251 0x248c494c19b08e5 0x150c5024ca385ee))) (q (q (w 0x323e1d58c8e994b 0x5624a4c9490dd9 0x11546174ca78f16 0x15cc55084fd09fe) (w 0x8d45794c2f8856 0x225c27d848d02fe 0x1d72654c51b09fe 0x5fc11a86c71492)) (q (w 0x23ec48989670452 0x1bb45358ca91276 0x15cc2b485190a36 0x32ae36d87b9105e) (w 0x1642656c57317ad 0xa663548299053a 0x1b1c0248b5f0e7a 0x1f0c0f582350de2)))))) (q (q (q (q (q (w 0x123417a817f0686 0x225c27d8a450dde 0x15243658cad09fe 0x15b43768a6b0b02) (w 0x15cc2b485190a36 0xa7636d87b9105e 0x32a239ec9690ddd 0x1bb4535829d17ae)) (q (w 0x15cc41787b90ad2 0xca4524836e853b 0x1bc411a8bc50d8e 0x1bac4b38cab02fe) (w 0x1fdc2e186051226 0x19341c4893b11f6 0x29ac14e8ca90c9e 0x15a428c851b0dda))) (q (q (w 0xa763dc882f0ae6 0x320c5e28633067d 0x244c4b3817f027a 0x15b447d83590fee) (w 0x15cc2b485190a36 0x194c22a85c08c9b 0x15a428d864d112e 0x254c33545c18ae6)) (q (w 0xb1c089824b0a12 0x11440bf81f509b2 0x225c27d86ef091a 0x15a428d850f09fe) (w 0x1bc42b9856d07fe 0x1bb4535829d0b82 0x15cc5eb87b9105e 0x192214ec7b9105e)))) (q (q (q (w 0x1bc436d8b5f0532 0x1f0c4aa86c70092 0xd0c0f581f5046a 0x1bbc24682f502fe) (w 0x13fc44b84fb148a 0x146414e86cb195a 0x15a42b6850f0a36 0x20bc2a487b90ae6)) (q (w 0xa663768a6b0b02 0x1bb453589670f71 0x166c08a87a4853b 0x1bc422885090cda) (w 0x24ec3fb83bf04a6 0x20bc3dc850f0a32 0xb4429c86ed14d6 0xb7c36d81fd03ee))) (q (q (w 0x1bb45358c1f0dde 0xa6417286b70f72 0x14e43dc4343905e 0x18fc3028a8889b3) (w 0x2e34378845108be 0x1a5c37583bf0302 0x146449d87f7159e 0x11d41a186cb09b2)) (q (w 0xb7c60f84fd0dde 0x1bb453581f703fa 0x20bc14c8c230712 0xa740bf43438f72) (w 0xa643dc8c230686 0x1234611817e853b 0xa6414e84fb140e 0x20bc3dc86ed14d6))))) (q (q (q (q (w 0xa765bb85388533 0x11ac53a43438f72 0xd0c61b43bf85ee 0xa643768a6b09ae) (w 0x248a14cc7b9105e 0x169c30683df10f6 0x1a5a1a1c2990856 0x56c0b1844d1532)) (q (w 0x1a5c54c88b082c7 0x1adc20d8163187e 0x14e428c8343116a 0xa64071842b0dd6) (w 0x227a0b1c96716c2 0x5c435b8697022e 0xd44226815b0ece 0x114437884d1096a))) (q (q (w 0x11543c182f50c72 0x23ac28784750922 0x1bcc5b086ef1246 0x259c43d85390a7a) (w 0x10bc2b981630d52 0x58e14c842b0dd6 0xec44a184830b11 0x25ca1a1c2ef05e6)) (q (w 0xbdc634449197c2 0x1b1c1c486030b13 0x8e43b4866908e2 0x2a1424185070366) (w 0xd0c434844f08aa 0x10ac37585730996 0x58c3d88a7b0532 0x14ac30883d88687)))) (q (q (q (w 0x114428386390cd6 0x1bac43f83bf0dde 0x26222e0c2990856 0x120c324c6ef1246) (w 0xbc422b85c108ea 0x1ec437a82990856 0x143c1a186f102c6 0xd0c0bd85228687)) (q (w 0x11c4491434382c6 0x1adc08b88a305ee 0x1a5c03987550ee2 0x6cc11c823f0d8e) (w 0x1134280815b0452 0xcbc2b9856b0f5a 0x1ec41a189a50de2 0x10ac375816314f6))) (q (q (w 0x45c63a45c18532 0xefc433464d8246 0x128c22786030b82 0x15cc2b384bf100e) (w 0xd0c4d286f1065e 0x1bac0b18a7b0f62 0x1b1a2e0c2990856 0x6dc377822116e6)) (q (w 0x7042e084830376 0x12fc3018807094e 0x1bc419785730ace 0x29ec3d88343134a) (w 0xa6421586eb02c6 0x170430d83fc8b83 0x15ac378832f0c9a 0x1bac2b98343134a))))))) (q (q (q (q (q (q (w 0x1eb453d82990856 0x25f21a1c1630f62 0x2dc34b807302ba 0x8e40dc823f0d8e) (w 0x124428081170de2 0x10fc21e86b7091e 0x106c2098783082e 0x10ac375834307fe)) (q (w 0x1ec453d817b0532 0x281c0bf416382c6 0x19221a1c56d1012 0x1bc4476850f090a) (w 0x81426984db0ad6 0x10ac2b9897102fe 0x1ec423a81630532 0x157c29c449196c2))) (q (q (w 0x12465b087b10922 0x2b22afc3931179 0x18e22e0c1fd0406 0x143c22a8869048e) (w 0x157c34b85c10ad2 0xc9408b86ef1246 0x10fc21e86b7090a 0x15cc20d8783082e)) (q (w 0x11d414c842b0dd6 0x12444b8817f0de6 0x91e0b187b116c2 0x17063cc8aab07f9) (w 0xf7c0e38ca30d8d 0xa4c25b80df0de2 0x141c365824b089e 0x1f7c3d282b3056a)))) (q (q (q (w 0x187c30c859b0c1a 0x193428786db0b82 0x159c16882df03ee 0x25c40bf82470ada) (w 0x1ec45b089e90922 0x58c14c842b0ae6 0x16943d485c0848f 0x1adc34b815f1132)) (q (w 0x5fc50382e5077a 0x15cc2b688090c9a 0x58c14c842b0dd6 0xca45dd42b38a92) (w 0x1cc0af88a31392 0x29f411e86c70d2e 0x1adc08b86eb0ae6 0x1ce14c842b1246))) (q (q (w 0x27242d3888f10d1 0x15cc038815f1132 0x1adc08b842b0dd6 0x221c45144918532) (w 0x45c2b989c90ec6 0x10ac375807d0d6e 0x9e448345c18532 0x1b1c2e0815d0222)) (q (w 0x5fc24886971472 0x1bbc491822900e6 0x122c24083251226 0x1e0c20b843f087a) (w 0x15cc15983ff0836 0x11d40b182990856 0x2bec30d4073848e 0x120442486ef1246))))) (q (q (q (q (w 0xffc20d87830d6e 0x11d414c842b0dd6 0x91c03984cb0de2 0x1aa41f88b428923) (w 0x228c0388697192a 0x1d243ab86ca8b83 0x1e64363861f153a 0xb4416d86db0bb2)) (q (w 0x120417a851f0ad6 0x12fc2b985c11246 0x1bc419784f509aa 0x56c21586eb0996) (w 0x1bd42798299089a 0x135c0bf849112e2 0x12060b1824700e6 0x1b6c35b890d0ad5))) (q (q (w 0x44c09181170c9a 0x135c0bf84910902 0x58c2b9854900e6 0x30943784073848e) (w 0x243431c817f08a2 0x1bbc23a81630a1e 0x11fc22a842b1246 0x44c123807314f6)) (q (w 0x14e414c81230db6 0x2bc2240c07314f6 0x1a5c36384610476 0x1b40388a5d0c7a) (w 0x1bac1ef8ca70c1e 0x11fc49186ef08ea 0x10ac123807314f6 0x318463244918532)))) (q (q (q (w 0x1aa429c87670216 0x120424880df01c6 0xa640398a7b085e 0x118442f86ca8903) (w 0x124431e80df01de 0x1adc47c81170c36 0x11fc37789230902 0x91c03986f714f6)) (q (w 0x1ce14c842b08ea 0x1cc123c53d14f5 0x13ec21e82b28903 0x1b2a159c0730532) (w 0x3bc37786c7142e 0x270c2288a5d01be 0x128c22783bf06e6 0xfec30d8603100e))) (q (q (w 0xcbc25f807307fe 0x120415984cb0de2 0x124614c842b0dd6 0xefc1ef87ab0f31) (w 0xa4c06f85c188ae 0x1cc14c842b0dd6 0x5fc248843b0996 0x12040b182b309ae)) (q (w 0x170437544918ae6 0x3bc03982990856 0xacc26584910d96 0x14f43d842b38902) (w 0x1b2a039c0730566 0xace06f80ef0526 0x15ac165890d18b1 0x120420d89750ada)))))) (q (q (q (q (q (w 0x48c08b86db0d6e 0x15cc0b180730226 0x8e436340738532 0xa662158be482c7) (w 0x231a240c61707f9 0x30d4264449188a2 0x1aa417b89c48b83 0x1cc04d8171070a)) (q (w 0x20541ff83ab0ee6 0x5ca2eccb61105e 0xf444ed87731336 0x122c33e835305ea) (w 0x23a403983ab048e 0x2d8453d882f102a 0x282448786b482e7 0xe14036860f8eb6))) (q (q (w 0x1dcc0ad85d902e6 0xd4c465834113b6 0xca41fb861f0e92 0x23a403983ab0cfa) (w 0x29ec123848b07fe 0x17665b0882f102a 0x56c03680730c1d 0x1cc1d589db0ee6)) (q (w 0x20bc53d82470916 0x74053460f96c2 0x183c1c28a3f02e6 0x1d242ec84ff162a) (w 0xd4c1fb83410c3e 0x276c33e83291196 0xffc47482470916 0x2d8403983ab102a)))) (q (q (q (w 0xcfa0b9c82f14f6 0x2d9c1fc45d986a6 0x3bc1ef860b0f52 0x78c10d8c5f0d96) (w 0x1e1c51281f502fe 0xffc43b86ad0ca6 0x1cc22288e908aa 0x183e4178a7b16c2)) (q (w 0xf3c30bc53914f5 0xbf42ec860f05ea 0x5cc37588e90dde 0x2d8403984450852) (w 0x2ca22ecc82f14f6 0x318c30b460f8a8a 0x182c3f6860f0db6 0x3bc4e183df0652))) (q (q (w 0x28940ef88728c1f 0x21dc356835304ee 0x185c1e782f50a4a 0x10a42ec860f0d96) (w 0x1bbc17e845507fe 0x20bc039844511d2 0x5cc3758a7b16c2 0x10a44a084188853)) (q (w 0x2d844178073088a 0x1244378442994f6 0x1bac425849188ea 0x23a437783ff02e6) (w 0x2d844178073088a 0x2092214c42914f6 0x6041ef80df01de 0x1804306867508c2))))) (q (q (q (q (w 0x11fc37782fd1496 0x29ec036824708ea 0x10a41c481730dd6 0x1cc2ba45d996c2) (w 0x185e3f6895e8c1f 0x3bc12983df0c16 0x2b9c0bf464994f6 0x14e428e8af30c9f)) (q (w 0x1b2c4b3854511d2 0x176421487e70c92 0x2d8430785450db6 0x1bba2ecc82f14f6) (w 0x29ec2ec82fd11d2 0x17665b081730dd6 0xbdc17e89d10ddd 0x5cc3758a7b16c2))) (q (q (w 0x8d450c89e48c93 0x18fc3028a868d5b 0x1bac123847508ba 0x1bbc22886490712) (w 0x10a41db845711de 0x2d842ec86f102e6 0x30fa0b9c82f14f6 0x5fa123c0710f6a)) (q (w 0x1bc2214c53516ee 0x176652986970eaa 0x5ca31fca6b0dd9 0x11543ff464991d6) (w 0x1d8e0b9896b0eab 0x244c3b1821d0ea9 0xe2c1c284fb091e 0x20543c188111222)))) (q (q (q (w 0x1ec43dc83ab00e6 0x14ac4c3475582e6 0x186431e860d07b2 0x1bbc35b88f10c36) (w 0x106c1ff86f10dea 0x105c452830705ee 0x1cc0b988150f06 0x14ae3d887b90756)) (q (w 0xb2c50288510259 0x1ec43dc83ab00e6 0x159420d852b0db6 0x20543aa84cb0ab6) (w 0x14ae3d887b902e6 0x16840f3821d15b1 0x229418e8bc10a56 0x1e0c3aa84d70996))) (q (q (w 0x1ec41d58815082e 0x14ae0b980730f72 0x1fdc30dc5190a69 0x1e7c0f4475589f2) (w 0x7d40b980730b42 0x1d563aa81728ec7 0x2b5c29f85190f11 0x18fc1228249043a)) (q (w 0x5cc0fa87630eaa 0x18fa29fc52b06ce 0x5cc47587558f12 0xc57c476386ce) (w 0x1fda3b8c1e71166 0x14ac3b186498c92 0x122c1a0867c8ec7 0x13fc28085a109aa)))))))))) (q (q (q (q (w 0x14d42954787908a 0xf7c00988d88f13 0x18f430884630356 0x192c334866b066a) (w 0x1c5438784510a0e 0x19a42738b928027 0x1bbc22885070c72 0x1e2428780130de2)) (q (w 0x28fc004830f015e 0xd0417b886f0cfa 0x70429385a1114a 0x18fc222841707fe) (w 0x14ac29f87630f0e 0x2292009c17300e6 0x105c00980af9476 0x1d8c3c3863f088a))) (q (q (w 0x14ac0b980730a7e 0x4c52181728027 0x225c44541ab8c7e 0x23ac57287f705ea) (w 0x6ac265852b00e6 0x1b1a009c01302e6 0x192429541ab8442 0x135424588cc861f)) (q (w 0x2ef427f88450a02 0x139e5bb853488c7 0x5ca29fc4f50a79 0x199c40143438686) (w 0x2bcc0e386cb08a2 0x146c0bf82350d8e 0xd0c2a185390db6 0xd041a986f10dde)))) (q (w 0x123419488cb0ffe 0x225c27d867d08aa 0xc3c231853f15ca 0x4c295817300e6) (w 0x27 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,132505043861633),(10,614087780911355058662230925409),(12,900812294585450633),(36,123160269013145),(45,8486502186833526481030),(57,1826945),(63,1085468127255675049),(71,113261375783055),(72,12215058583),(87,5132029055486026292725938774466764),(91,7822230223157177032840),(93,116560246309013),(95,128105185681579),(122,10201784459),(123,14020088512500718198876),(124,9224214310052397531275),(130,13208350699117684908079),(141,213858971246598),(147,75564800543959785588080774),(151,12483526811),(152,1396215943801389078),(157,547232367410423296172934414472),(158,9335110969817562456218),(174,10470228001),(176,74961887318280646809354337),(177,132503030800430),(178,123155504037921),(179,1585329197751664657),(185,2064513),(187,222104838832168),(194,13208413748962376736809),(195,8486398574354947539078),(207,127005875183751),(208,8523413684433464967302),(213,96768433111086),(223,72846303851798961763590289),(230,17531121683048928624328710),(235,190217256558603),(260,8892389092256384262289),(290,131953275027600),(291,2951834874649145163793),(311,1819518574713471015),(327,23221329946),(332,9335137998014946992349),(334,136904231526529),(338,3874072990348069928984),(343,111838994239001605540634651),(345,1458199),(362,1414199006430904349),(373,932341341542989959),(374,220457719136328),(386,30830707804499984368852998),(394,891425031574052344718489354278),(399,70729023424472431063023751),(409,8892389111500119351435),(411,1630416321987272746),(417,75566756119528323721527425),(430,435806883542358030672054009992),(431,626472622134709627167821955244),(432,995390085313699978),(453,614091105900292574227858055366),(454,34155253821952662949740550),(461,70729798237268071574225031),(462,12987070839973862440977),(466,123709286916303),(468,5792966772361025167496),(474,10469777501),(479,127558516072519),(494,396355252263272470),(506,12987052816778052313120),(522,1013431426086076573),(524,123709890822301),(528,5111721881337825933207185560600721),(529,8590688315),(530,16711917757),(531,76471457997153916479946886),(532,9187523506977753071745),(536,23220543499),(538,203421932863511),(539,1752090477739524102),(541,1139548159443640499),(557,15033663521),(574,767614100285683728870908674075),(576,19260850202),(579,1121523314097250473),(584,1053970412822298703),(590,15385161086953331712092),(600,130305752514731),(620,16376397953),(625,623997346519062210572633743530),(627,1121523865597943937),(641,8892393620597372199057),(645,508965587066789905),(651,13726043990879808274516),(656,76473708738657975461699763),(661,136353334558849),(663,13872496542763753201720),(665,86446830016421184703684640),(667,136904768463029),(679,114852675792886373922201692),(680,576529479565672508),(681,3099395317539115450374),(687,4169319983513774276625),(689,1121528812259319953),(696,3473536),(705,213856219643910),(706,8486502186836680622214),(707,216055242899462),(708,1504311682318065711),(709,213308745809960),(710,222652312666118),(711,224851335921670),(712,37480832969660159670714408),(713,316950433453469273120892747808),(714,3449143),(715,3481969),(716,3514655),(717,3547451),(718,4722929492202869047356),(719,56825306493165181198278796),(720,999913480378474635),(721,3383583),(725,70370891898894),(726,2351232),(728,9298276032309361516649),(729,218256548134952),(730,86445796998753055089745952),(731,3539072),(732,28253552662),(735,4722830383870988599310),(736,307042983687456023622700843014),(737,3547439),(739,17531416866987303042629638),(740,168780672630856),(742,3383643),(743,98967926169768),(744,3547447),(745,127006076756137),(747,3416379),(748,8634085111981398163503),(749,72845455256526777952116878),(750,13208332681418425950255),(753,136355079839911),(754,576491542320398358),(755,3099395317538511470598),(756,3187015),(757,218258695880776),(758,2990435),(759,222656742391880),(760,224306009833544),(761,130307833077937),(762,123160135016604),(763,30830486416546749686562822),(764,123155772473377),(765,113261912113175),(766,3023183),(769,3481935),(770,3514703),(771,10552672619530864033806),(772,3383639),(774,3449175),(775,2048129),(776,3514711),(778,13356005721448725102666),(779,27986436146),(781,139104932921557),(782,3514715),(787,67103057766501668680491147),(789,4722875442959758254112),(790,75564800543959784178663558),(791,576493741612089370),(793,1126029664449683595),(797,3837386691974577864718),(798,3481959),(799,16107962497),(802,1010267275345448851108805279782),(803,3416427),(806,12684591131),(807,8892389088408227872910),(809,1121528814205796521),(810,200666509836360),(811,23220273211),(812,68725987016736),(814,68725986951200),(815,8523206506205483950226),(816,48380659286030),(817,85771570864144),(818,203418040737842),(823,205060126621702),(824,15238010518364467462232),(826,3449191),(827,70374046384198),(828,1504261106326700111),(830,8486502187386772472008),(831,68727597400093),(832,576522881690370096),(833,1139513522210095258),(834,127008760193063),(835,3440768),(836,481941791152144463),(837,70375657111631),(838,576514083785015322),(839,1998968),(840,10552465453942837608470),(844,70372771192874),(845,8671005664617468125323),(854,1085495065290580110),(864,131951865233435),(865,9335178533709792370861),(883,1117015865373171770),(895,1080977166776803345),(912,131951059410991),(913,999912930287362190),(914,1360149213027319825),(915,9150621011627119288416),(916,157234122457110),(917,8670969627573977489550),(918,123157785346075),(919,13872496542763753201752),(920,38689205292379183065022478),(921,3383424),(922,544999334170386520),(923,576514084792041504),(924,576514084792107040),(925,576514084523606048),(926,1630431723405295658),(927,576519583088295974),(928,1035907085977903119),(929,9150666051479267770566),(930,1139548159443116093),(931,116562259992721),(932,3547423),(933,1058448728514674830),(934,11142297321521979711530),(935,100617059221639),(936,100617059246215),(937,3506304),(938,1080980472828272718),(939,157234122645536),(940,12282380311),(941,157234122457102),(942,11142315338119512449038),(943,8302034746099316695182),(944,623996742093032377856596467912),(946,9335119977016817238189),(947,88521223381088),(948,1139543212648366288),(949,1044962122311065775),(950,8338468814851498491950),(951,9335178533710799323338),(952,70730646949642641522131115),(953,132506252337312),(954,1139513522008596634),(955,71031291808897980798419078),(956,2744448),(957,1085491220154228896),(958,4722803382616941215776),(959,173174826385422),(960,139103322103968),(961,139103322218696),(962,3481903),(965,19260817430),(966,157783677132838),(967,576487143736918030),(968,463919145500139534),(969,1040432131183337622),(970,1117015865104736310),(971,12987084355170791555104),(972,190231216767002),(973,213310893555784),(974,8228090126223656927371),(975,16980361403),(976,1004406083547447435),(977,1139514072368496794),(978,1414163272303042586),(979,16779059407),(980,3416411),(983,1139547611097473246),(984,16644964481),(985,2744607),(987,138555109933185),(988,16644833409),(989,103916131229862),(990,396355251793436686),(991,126455515504777),(992,1040432130981970062),(993,9224457533572421099693),(994,842269348726947979),(995,13208413754460270542886),(996,1053965465020031072),(997,100616656593031),(998,932347939015483531),(999,9150670557827942449320),(1000,134702658117778),(1001,70370891841550),(1002,102816619372691),(1003,138553498763357),(1004,1126029113016426669),(1005,1135039063399211180),(1006,8523395675534191108231),(1007,3449203),(1008,8634076139426088599690),(1009,6494024117452704669832),(1010,576527279736946744),(1011,132506252378321),(1012,1918659564040838266886),(1013,32340684347767820887670790),(1014,3416435),(1015,1288131758478589966),(1016,11142315338119445266446),(1017,8633913992245169733770),(1018,1396148323836420118),(1019,132505379938511),(1020,1126029114626760843),(1021,1126029114626662539),(1022,85222285721734),(1023,1139543212648317098),(1024,1139543212648267957),(1025,203416228290615),(1026,576504184959090705),(1027,3481963),(1028,1139548160517701813),(1029,103915594293390),(1030,96218677321870),(1031,190767415115790),(1032,1085497268072218825),(1033,76473782561672416254722220),(1034,132506252443855),(1035,1135030259722166361),(1036,136349642858551),(1037,13577366650333239574576),(1038,85770296074299),(1039,1080963428250878096),(1040,9150670557827942711496),(1041,128657693171867),(1043,102261762416683),(1044,1126029660623855691),(1045,15705358435),(1046,123709957972128),(1048,4722830383871055749134),(1049,157232310468633),(1050,100617461899411),(1051,414371851607998486),(1052,8590688282),(1053,70375925579855),(1054,8389402698),(1055,3099408829990284967942),(1056,127007620407462),(1057,1135037413930541228),(1058,1121528813870252208),(1059,132502963167313),(1060,1558304301116940317),(1061,9298244509318241820880),(1062,1126034609567867050),(1063,1288061931168702486),(1064,999913480378343563),(1065,4722803382616940871706),(1066,576504186167099418),(1067,1085494518957400233),(1068,1040455772629491847),(1069,1035925232752582790),(1070,3408000),(1072,157233854021661),(1073,136903493255336),(1074,9224439519174247137453),(1076,9224435015574619799756),(1077,576493191252230170),(1078,13577744960948678787176),(1079,999913480378728583),(1080,69520909405732027682111622),(1081,1035928531555983534),(1082,157233854021658),(1084,13208413754460270772294),(1085,16711999657),(1086,100617260572810),(1087,1044962122311254216),(1088,74962256293718159898493070),(1089,136905574195431),(1090,8191291231262276378759),(1092,75566091820550744108662930),(1094,9298280541413661114535),(1096,190221686227003),(1097,114912589373578),(1098,1053968765232398374),(1099,1121528814205984976),(1101,1504311682318065678),(1102,12282380423),(1104,4169319985712998858769),(1105,2914918868503589240846),(1106,8634076139976448901318),(1107,9298244509318241714380),(1108,76473782561672416254984396),(1109,27447713802),(1110,1842129479904903178),(1111,3099408830539973672970),(1114,19193372697),(1115,10201341985),(1116,8633913992795529773222),(1117,70370891874326),(1119,66526627708953),(1120,8590688285),(1121,8590729241),(1122,2941275),(1124,19260997658),(1127,9335178535359059812509),(1128,792729753094414482),(1129,12281339927),(1130,3099408829990217859078),(1131,378345804442165266),(1133,76473782548158868056817868),(1134,576504185160441873),(1135,33853944816845430664527933),(1136,10201596001),(1137,157231907807249),(1138,96768164479022),(1139,24832319586),(1140,16712081639),(1141,16980582613),(1142,626473226929687874697927688392),(1143,9187564043226314293448),(1144,190221686104093),(1145,190223900696605),(1146,576493191654989846),(1147,1612347497450889295),(1148,23220690973),(1149,9335178530960275210428),(1150,9335178537559157080276),(1151,3039579),(1152,9224435015574619922637),(1153,1630362445917511754),(1154,139103053611165),(1156,576529479901216860),(1157,1085494518957547718),(1159,15772401851),(1160,132506990485703),(1162,127005875314838),(1163,1504253408134668358),(1164,1630361895557636173),(1165,9335137998013806002377),(1166,1504313881341321230),(1167,127008761258150),(1168,9224214310052061986962),(1169,15436726343),(1170,1058449279075721355),(1171,190222692900923),(1172,1040455772025577647),(1173,76171182131347189529133243),(1174,9335137991417541386413),(1175,576949579732901759349121204358),(1176,203426362105954),(1177,75264524642109965081100456),(1178,127005875159175),(1179,22951804947),(1180,9224457533572756660429),(1181,132505379938449),(1182,1121523315976560841),(1183,788225053955334286),(1184,16712081609),(1185,8892389116998885998797),(1186,16711999689),(1187,1139539913106604205),(1188,123160268636207),(1189,1139547610493059240),(1190,1139539913106481325),(1191,9335178535359059812533),(1192,1139547609687875765),(1194,9224218816401273946282),(1195,8590884962),(1196,70376529682535),(1197,842273746773524627),(1198,22952222745),(1200,85220741349398),(1201,1139539913106366621),(1202,16980467934),(1203,16712081577),(1206,24832319715),(1207,9298280541413661376712),(1208,16980582581),(1211,139104932429992),(1212,70376529608754),(1213,9335178535360200933549),(1214,3948017606372419125262),(1215,8892330559207405863110),(1216,70729798237272470224715911),(1217,32039965665507386935296006),(1218,75566534713553545852207242),(1219,1612347497450889286),(1221,123709957996577),(1222,23220420667),(1223,16711852213),(1224,139104932692168),(1225,932325396946477190),(1226,1139547611365736648),(1227,9224218816399394660499),(1228,1126034609567867034),(1229,1035937878813909140),(1230,69520134529876093897367686),(1231,12619041175976855322696),(1232,1288072928097067030),(1233,9335169523212338495688),(1234,1139544862318485724),(1235,136351656902713),(1236,157233854021646),(1237,1612398074985767010),(1238,50581494562838),(1239,9298244509318241714379),(1240,8670969628123868012742),(1241,24831746146),(1242,1040455772629557383),(1243,48382471307286),(1244,1049431081818857606),(1245,9335178537559492624589),(1246,130306356682952),(1247,12282093703),(1248,111225898316026437949849648),(1251,134705007132872),(1252,8633778838620776693774),(1253,576493741612023834),(1254,1139547611097342159),(1255,16711917781),(1257,1058448728716075162),(1258,1116992771535577142),(1259,224854087524358),(1260,27179311110),(1261,1013431975909327005),(1262,13429788193594314203180),(1263,1126002723327918234),(1264,1085463728873414798),(1265,1058449279075868826),(1266,1085463729074946190),(1267,8486322025257252274310),(1269,32039412254177976394047494),(1270,1139540462862303419),(1271,1085463728604979342),(1272,1044962122311000233),(1273,13356005721448725102671),(1274,8670987650768647307402),(1275,8302034753246746378385),(1276,28790423574),(1277,75566534731581140917411979),(1278,8117409665079062012051),(1279,8117414157133615882380),(1280,8597218666330316988586),(1281,1040428282691272873),(1282,1126003273486385299),(1283,1139543210836074669),(1284,157232310493198),(1285,96218677100583),(1286,1896072624640639014),(1287,134702389682322),(1288,9150670557827942441133),(1289,98416425255046),(1290,1080994218401956011),(1291,127005875363990),(1293,8892339564757392293904),(1294,1013431975439179921),(1295,69520097640890996886749318),(1296,31131758528153741401669642),(1297,203417436250167),(1299,576487143736950822),(1300,76171182131347188388020378),(1301,127008760782983),(1302,76171219020329538498928782),(1303,1121528813870399654),(1304,1013431426220679325),(1305,1837672064732676146),(1306,1139544861982818491),(1307,124807053500585),(1310,128657693171850),(1311,128108541304966),(1312,103916332572838),(1313,139103993340111),(1315,1126029114627170474),(1316,113259361722383),(1317,1504258905759932430),(1318,111225898279992691517685777),(1319,576504186167099414),(1320,22951952439),(1321,15033565217),(1322,927843788289327131),(1323,106390195055573522660458525),(1324,9224457533572756398253),(1325,12322934001327489499150),(1326,13824811023),(1327,56826413423925238221193362),(1328,842269349062525062),(1329,9224218816400871252138),(1330,9224218816400871252141),(1331,1139547060938694829),(1332,9335169523759611076788),(1333,16107184225),(1334,824256599484997767),(1335,9298244509318241452204),(1336,1126002723126616218),(1337,1040455772562309254),(1338,15435685959),(1339,136905372565676),(1340,9334894774494990540970),(1342,9335169526511208620205),(1343,9335178530411660140717),(1344,1139539913509036205),(1345,9224214306203972616334),(1346,9335137998015349260457),(1348,1504261104783187982),(1349,1135007168165814326),(1350,8670987641421523443850),(1351,1130538211745202332),(1352,9039909001651203514542),(1353,1035927977034801206),(1354,9224430507025579335855),(1355,623994626140594960057253593254),(1356,123709286916241),(1357,96768768532615),(1358,127005875372207),(1359,100617126535334),(1360,1121528814205984944),(1361,9039909001650465210507),(1362,130303873360038),(1363,619026846056118565188234576006),(1364,13577348635934797389872),(1366,9335178535360469491900),(1367,1558304301116940314),(1368,1121528812594897041),(1369,13355929156955920621615),(1370,1121523315976298665),(1371,1121524415823773900),(1372,1558384023360995406),(1373,621516630368206037593225756806),(1374,9335151509361906786461),(1375,1116994972370542650),(1376,1117024664621293736),(1377,23575750664013640577925126),(1378,1080981022584717456),(1379,1135035757279961163),(1380,9187564043223428407462),(1381,15200693639618629533776),(1382,96768768655499),(1383,102266863780006),(1384,16643792985),(1385,5132068666241372136679530912972944),(1386,1085491219280551951),(1387,128104850071694),(1388,8634076139426289926282),(1389,75564800543955386132258950),(1390,8855364996965891448886),(1391,918845935957803149),(1392,815239504021627016),(1393,12215058455),(1396,23690149958),(1397,1612347497450889254),(1398,128106460790951),(1399,1612345848116142118),(1401,8486340044054479618216),(1402,1135033563760001095),(1403,13356577678601401155626),(1406,67103057766501116172501018),(1407,9150666051479267508390),(1408,1612380483001057383),(1409,138550948364315),(1410,138554170392762),(1411,9150639029324163661929),(1412,8671005664617467879563),(1413,190222692900890),(1414,1630361895557521450),(1415,10470252679),(1416,85772310077578),(1417,1058442681200779430),(1418,130302598029450),(1419,8486430115493780512810),(1420,9335178533709792256157),(1421,9335178537559492362413),(1422,10552375358860546015254),(1423,842273747646120104),(1424,75566534713545849337929884),(1425,13208413754460539248710),(1426,1058449279075877039),(1427,106390195001530327400448017),(1429,8670811983992216232071),(1430,13356163207),(1431,842273747377684630),(1432,842273747176317063),(1433,1139544861982556347),(1434,1062978719843836074),(1435,12322825905590583353358),(1436,188024608727062),(1437,9335065932719629418634),(1438,16711819465),(1439,9298244509318174343337),(1440,824254950485975175),(1442,100617260589203),(1443,846779546565165203),(1444,76171551088751611135533226),(1445,127005875388591),(1446,1040434330542112918),(1447,8523413688831578546310),(1448,576504187979350030),(1449,100617059377302),(1450,70372703862798),(1451,576504186972405777),(1452,8633859946850014077069),(1453,3948017606374231113750),(1454,203416832630834),(1457,11142761241211866308650),(1458,1288131758478589974),(1459,12483526683),(1460,102264782405655),(1461,56524034381555443589898378),(1462,1085495067438088337),(1463,563012083009773610),(1464,1504245711217672239),(1465,1504258905692782639),(1466,170428060852262),(1467,134705208270977),(1468,24832139380),(1469,222654258888719),(1470,114910240563337),(1471,12323479009999991726094),(1472,747786514375139103323181146126),(1473,594274089419844137426158207116),(1474,4722911480553876947000),(1475,96768432914478),(1476,76171551088751611135475757),(1477,102814874558598),(1479,9334894775043940892811),(1480,102266863665299),(1481,1914089222441812010),(1482,1013431976177434769),(1483,932341891634380939),(1484,1040455772562309263),(1485,213858702778378),(1486,623997044324487282614945054891),(1487,1085466478122492072),(1488,132503232192687),(1489,1013431975841890449),(1490,123708950970513),(1491,1013431972687749265),(1492,1711436585662947388),(1493,9335178533706839466141),(1494,6715335505092587618438),(1495,190222021648413),(1496,1013430876665806993),(1497,1139543212648267893),(1498,576493741612130330),(1499,70372703862806),(1500,1288059732145324039),(1502,1139543212648169648),(1503,70370489188366),(1504,1085495068646301872),(1505,1139534415682666656),(1507,11585037196439035723823),(1508,76472675437228434505547921),(1509,9298280541413661106343),(1510,8228094636420958159018),(1511,9663946777),(1512,14905478146905801613352),(1513,905307647808536721),(1514,936862535235256395),(1516,4722911480553876881456),(1517,576519582752784426),(1518,576519583088328746),(1519,837770148085883049),(1521,190230343270459),(1523,113263389532303),(1524,1013431976714248337),(1525,581888342498510284646044065931),(1526,138544975380512),(1527,1135043453593067613),(1528,1288072927828508689),(1529,157242376847374),(1530,103916399558813),(1531,842269349196734606),(1532,1288072927291637782),(1533,68727597703200),(1534,1085494517682217105),(1535,1288072927291637785),(1536,1067475719784079514),(1537,238046415110158),(1538,824254950418817166),(1539,6494001589552519897103),(1540,3288653839),(1541,8590884914),(1542,932356183070220359),(1543,621516630368210548339745874120),(1544,4722848400468722704410),(1545,8228094636421025251474),(1546,134702389682331),(1547,761192459732680849),(1548,9224214305103185821742),(1549,4722848401019082498074),(1550,1035927981128999055),(1551,1121528813870096557),(1552,12013535348),(1555,136900943093902),(1556,76472786180754268071723147),(1557,139100906021032),(1558,22952861784),(1559,75264524664632913906360496),(1560,1035937327380496551),(1561,188023401209878),(1563,136905372369068),(1564,1040455771018895529),(1565,1139547611097440413),(1566,1139547607406141606),(1567,1288072926284922897),(1568,752189108969980039),(1569,72845418363038630533013646),(1570,9297978721614015414304),(1571,102266795638811),(1572,837753100084912186),(1573,569515289851756770772730863750),(1574,66496823744058005491163275),(1575,6678442016945168629896),(1576,10200997911),(1577,824251651280019606),(1578,70377133580347),(1579,815239504021627030),(1580,130304208887976),(1581,1053939631262097546),(1582,959354692097482888),(1583,136901480063142),(1584,959354692097482902),(1587,203426361729079),(1588,1504246261309030447),(1589,11142090152090762821673),(1590,1135035756072149085),(1591,5111711970866114490478215791067284),(1592,1013431972217888861),(1593,12322934004626023915534),(1595,842273747645841542),(1596,70377133776994),(1597,74962256293718160435437736),(1598,1139547611097522389),(1599,1360200340318011430),(1600,127005875372078),(1602,4787230567801684267853193982386351),(1603,1058442681200779406),(1604,102266863739049),(1605,86445058993882116544389152),(1606,623994324020014200917109104779),(1607,9187564043226247192749),(1608,9187564045425672847533),(1609,1139539912234213546),(1610,1013430876397314193),(1611,8670811988390866698375),(1612,7637740269920173834383),(1613,10200817681),(1614,53881036226586),(1615,842273747377504394),(1616,16912425077),(1618,1139514072368496787),(1619,38484651982862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111429c85590f4d 0x14ac009863f00e6 0x23ac295430f82e6 0xd9c187875502e6) (w 0x94c37240138026 0x16943238902861f 0x14ae11386c688c7 0x4c1d783ad0c7d)) (q (w 0x244404d83848a7f 0x2324419463989fe 0x2292324c6a907fe 0x105c3c18535063a) (w 0x1ec431f84450ab2 0x14fc30781730a82 0x18e43c1453580e6 0x156c2ac84d9174a))) (q (q (w 0x14fc30781730026 0x5fa26cc53500e6 0x158c27f823d053a 0x14fc26c84450f72) (w 0x4e29a801300e6 0x1ee400985570a71 0x183c0b984d9088a 0x2aba009c0730a7e)) (q (w 0x4c375429d8c3a 0x14d612b8c9c89b3 0x72e0e581c50b81 0x252a092c1250a69) (w 0x5cc27c82350472 0xad229ac63f0f72 0x1b6a29fc1f303de 0x38c35445c18246)))) (q (q (q (w 0x106c0b784468c73 0x1aa463883f88c97 0x182c3a487a9116a 0x45c03983db0c26) (w 0x5cc039864b0d6e 0x1c4330460b8c7e 0x111c20d86b68c27 0x1a5c309815b02be)) (q (w 0x18fc0b980730c16 0x184e4a386f08c17 0xd440b686b70a16 0xbd40bf8445088e) (w 0x1bbc4a2887b0f06 0x1cc1c980710f22 0x14644b886f30c7e 0x182c07186a90a72))) (q (q (w 0x1e0a333c7b102e6 0x19ae5f48669943a 0x38c35486670d2e 0x18fc0b980730c16) (w 0x28740ae86488c17 0x192c35b81170f06 0x192603981730c7e 0x1ec422288eb1531)) (q (w 0x1cc0b9863f0c92 0x21ec4a389768c93 0x228437889230652 0x5cc08b850b0abe) (w 0x1a5c37987b10026 0x1cc223815b0c92 0x10441fc455f8c7e 0x20fc2f5811d0c46))))) (q (q (q (q (w 0x1ea4301836f0656 0x91c2d285a905fe 0x38c1f783e502ae 0x157c35b816d0d52) (w 0x1524039844702b6 0x182c31f8a6b02e6 0x1a5c03886f30726 0x232450442478c92)) (q (w 0x106c35b815f022e 0x1a5c038824707fe 0x91e31f81730c92 0x2f0a2afc74b0d8d) (w 0x194c1a145eb8ef6 0x12d446d835106a6 0x1ee400981730a82 0x117446283fc8687))) (q (q (w 0x188e1e283d48c17 0x18fe3c184431235 0x38c354816d0d6d 0x56c3dc81571412) (w 0x236c2878b788c93 0xcbc3788541134a 0x16a43f6860306de 0xec422186490b4a)) (q (w 0x1ee42f580130712 0x110e0398173048e 0x110c22280130c7d 0x5cc12387b90bd6) (w 0xffc20d89c900e6 0x17ac0ad8443088a 0x1cc0b982470f72 0x2c540278a628887)))) (q (q (q (w 0x1bc45ad80a70db6 0x38c19285650ab6 0x13fc5de83ff0f06 0x8ec22286a90a02) (w 0x1a5c1de864b02e2 0x1b403e80710d8e 0x1ee42f5815b0886 0x110e123817300e6)) (q (w 0x18341fe815107bd 0x19e42ff86010f52 0x236a2d4c32f05fa 0x17fe63e854108aa) (w 0x1bbc2ff86890de1 0xe241ac893b18fa 0x91c221801302e6 0x1244377401387fe))) (q (q (w 0x4c4228501177a 0x8ec221817307fe 0x11443054013848e 0xcbc4a886db0246) (w 0x135c37882fd02fe 0x2ef43778475091a 0x5cc422850109fe 0x1bc2248c443048e)) (q (w 0x31f44d286ef0b52 0x12441c4893b0a32 0x1b1c34b823b0026 0x91c0b9807d00e2) (w 0x22dc37640138886 0x110c4b382468923 0x5cc03985ea8b53 0x13f22ffc15b048e)))))) (q (q (q (q (q (w 0x139c0bf84d7047a 0x110c12381730c03 0x180e2ff8a530b52 0x135c55e85191561) (w 0x180c24589770c17 0x5cc2ff8a5308b6 0x17fe2d48443048e 0xcbc3ad84bf08c5)) (q (w 0xb8c37886db0ade 0x5fc5bb880112a2 0x11fc30586ef08c7 0x110c12381730916) (w 0x18042ff85a90026 0x16a4221824702e6 0x14d42ec86c68c03 0x13ec27e86db0452))) (q (q (w 0x135c4b18b190a86 0x91c0b984e702fe 0x139e30085a90886 0x1bc419784510c75) (w 0x4c0b989630a6b 0x139c23f86ef08ea 0x1bbc2318443048e 0x91c0b984e708fe)) (q (w 0x17fc2d480130886 0x12a448c81ca88c7 0x191c18081250946 0x16944be88a308a2) (w 0x1b6c197875b0246 0x152440089510de2 0x17fc00984e502e6 0x110c123847f0dde)))) (q (q (q (w 0x11541a18534824b 0x1bbc092817f09ae 0x91c0b9847508fe 0x4962d480130886) (w 0x5521a1c1170d6d 0x4c23183430902 0xcbc30940138bfe 0x10a40b980130652)) (q (w 0x4e2d48443024a 0x183a092c5390885 0x4c0b981250ab2 0x4c3d784428027) (w 0x4e0398173048e 0x1ce09184810eb5 0x2642009c01309b1 0x49629e848b09aa))) (q (q (w 0x1e14645875d0a65 0x1d4c2b882cd0b32 0x99419d805f00da 0x15645298c4b0596) (w 0xcec1b289050f06 0x14e4009851905ea 0x1b1c0ff823d0452 0x7d422a87ff046a)) (q (w 0x30dc503800909fe 0x5ce29e848b024a 0x13fc42d8ca5159d 0x1b8441886c8848f) (w 0x28fc1c243439702 0x1e141a1806d0ae6 0x5cc12386c70ae2 0x11543ff853d046a))))) (q (q (q (q (w 0x8a461b81f5140e 0xd96009812509fe 0x146417a835310e1 0x1b41b285690ada) (w 0x4c2b887850686 0x91c36382290916 0x1ffc11a853d02e6 0x30dc0fa8a0708aa)) (q (w 0x91c53c812509fe 0x13fc11a81f502e6 0x5ce0928c37140e 0xb342b6882310dd) (w 0x141318543179a 0x5945718b1c848f 0xbd41a9886f0092 0x15a42b685190f06))) (q (q (w 0x261c3a041658d8e 0x205417b8a530a66 0x5942b98c0f070a 0x16643c2834300da) (w 0x1a1c3a985710cea 0x11d400986c7048e 0x8f4114853d0916 0x7d422a87ff046a)) (q (w 0x30dc503817309fe 0x8d44394165824a 0x2414587424789fe 0x9942a182cb0ada) (w 0x5cc0028165048e 0x13fc61b8a0703ea 0x25c429e848b024a 0x59600987d2824b)))) (q (q (q (w 0x2d92092c8e90249 0x273409241738b5a 0x91e26588fa824b 0x21a2131c3eb0e75) (w 0x29921a1c4b506a2 0x7dc2b64365846a 0x10a626b87ff0f86 0x1baa221c1250dd5)) (q (w 0x63c54f44638856 0x21fc18d846a8903 0xc2c011874a88d7 0x1172234c4690636) (w 0x292410b44a985f6 0x2b5c23644d58302 0x21aa26ccaff1732 0x4c42e44e78026))) (q (q (w 0x14ca29ac7a90a67 0x4c3a945598fda 0x15662ac8a228b4b 0xf7a2d4c1d5127d) (w 0x4c4ab45ad8c22 0x17fe2b98a708bb3 0x17fa300c721144d 0x14d41fe4603968a)) (q (w 0x1c64309c32f0c1f 0x18ee2ff811308c6 0x30a43b28b3b0ad9 0x15cc301863b05be) (w 0xbc05646038bfe 0x1b1c03e82150e42 0x7040e881f503f2 0xbe004812d0596))))))) (q (q (q (q (q (q (w 0x2e3c10ac1131071 0x16dc2e18783005e 0xffc21e843f0836 0x15cc16f801308c6) (w 0x5f42a4860304c2 0xe245bf402f82f2 0x18140aa815b089a 0x1f43a986038b32)) (q (w 0x298c29186c7128a 0x5f4009857305e2 0x1d4c43f86028c77 0x298c363849900fa) (w 0x115c215846311da 0x5e462c820109b6 0x15b4600811302fa 0x136e00982df0ae6))) (q (q (w 0x10241fe84310aa5 0xbfc17c87a90816 0xcbc33b885d1076 0x180e03e81588aa7) (w 0xdac1ef463f8d8e 0x1b1a324c3fd02b2 0x1154546464b942e 0x199e1d784fe8ca7)) (q (w 0x1a26042802d0155 0x111a3a0c0330221 0x3723aac77b0832 0x5f412140dd87a2) (w 0x15e42a8424382f6 0x226c23843d18982 0x280c11381bb00da 0x307411045518322)))) (q (q (q (w 0x4c39945798446 0x1d8e0ce82ea8ebb 0x204a3b2c06d1805 0x11ba3bdc17d0a36) (w 0xde6112850106f2 0x150c16d884d1665 0x1e1e0ee87fe88df 0x15c4403832f094d)) (q (w 0x1d560b687548f13 0x1b3c3ca840f0b25 0x1edc35986d90dae 0x1b3458586d2881f) (w 0x1fd42948a228b27 0x187c2e880ef14a2 0x186630c87df0c1a 0x1e463a9861d11e1))) (q (q (w 0x1fa23d5c8790ddd 0xad4020800d038a 0x1d4c2cc88bb02aa 0x17c2020c85d0bae) (w 0x19e20e2c3e107ce 0x28ac3e042b58ef2 0x89c04082488be3 0x14c5b54679959a)) (q (w 0x1afa146c28d044e 0x1e3a3d6c719081a 0x1594421478f8302 0x3bc14547af840a) (w 0x1ed611a86c68f63 0x1ede0bc84d70f9d 0x280a3dcc25310d5 0x4543bf47c38472))))) (q (q (q (q (w 0x15041a042d585aa 0xcf40ef84bc8eff 0x6d60da80a28f9f 0x1da2409c0bd132d) (w 0x2612411cbbd0376 0x4b4165482588aa 0x88c0d9874a905f 0x21345e6485f83ba)) (q (w 0x280c32948678ad6 0x77411b80890102 0x15c449486990be 0x21de094813e90e7) (w 0x26a209bc1370275 0x1a1a09dc0ef0f16 0x2e7c110478b941a 0x25e2443c25b00fe))) (q (q (w 0x4c45d488b88a2 0x253449684da911f 0x224e3908b6289b7 0x1f6e2b987db0685) (w 0x14ca44cc013149d 0x226e12586178c2e 0x2b7a3e4c7c90e05 0x23ac1d2435786ae)) (q (w 0x294c0958c4c874b 0x294a44fc15b08b6 0x1692450c15b0146 0x22c617b88a38b5a) (w 0x784459c7f91451 0x154c37848b58ae6 0x22de00986eb0dee 0x26b245ec1dd1669)))) (q (q (q (w 0x130437848c5880a 0x231e00984eb0dee 0x2aa465c39306e1 0x118c5d148cd82de) (w 0x16a46cc36702de 0x1f0402d48eb8006 0x63c45c405b80b2 0xd441c248ed82fe)) (q (w 0x30c44424351870e 0x38c35541a38346 0x23c644d8290910b 0x1bba47dc3ad0d2d) (w 0x1c3a481c6f116ba 0x240a387c71516ba 0x243634389078fbe 0x4c378888b0ddd))) (q (q (w 0x244e0be8a789117 0x1402397c3e90e5d 0x57c34b491b891a 0xbcc4a1415f8d6e) (w 0x24fe2a08aac925b 0x12424a1c5451529 0x15ec52b494781fa 0x6fe11f81be8af7)) (q (w 0x29fa4a5c581164d 0x4c4a449538a8a 0x562bf80149293 0x236a2bfc1711749) (w 0x4c0b048db8a82 0xa3615e828c82c3 0x2f6202dc05300b5 0x774111495f8afa)))))) (q (q (q (q (q (w 0x56293801492d3 0x2e12214c5410851 0x4c44a457d8afa 0x15de2bb8908912b) (w 0x18aa02dc00300b5 0x150412345818b02 0x18ae2a28b20848f 0x2c5a433c54310cd)) (q (w 0x26f41c149098026 0x171411847238e46 0x321c36342318b66 0x1b1a2e2c06d00fa) (w 0x8a43c7496b93ca 0x63e0c786c68f1f 0x22d44b9c1d913e9 0x25d63bc8c72916b))) (q (q (w 0x1e2e38187c90f15 0x1cea4bbcb7f0dd5 0x2dfc2da49798026 0x16d62cc86051492) (w 0x5fa4bec7fb10bd 0x25f454649878876 0x203e40783f892fb 0x26263fd8b490445)) (q (w 0xd0c27f80bf09f5 0x52205fca47099a 0x4be099812f009a 0x280a4cbcc6f0285) (w 0x1b1a4d6c9f10376 0x48c36e49bd97ee 0x159e4bd85668dbb 0x15e24bdc4670a79)))) (q (q (q (w 0x26244fa49c383aa 0x74c11349898ae6 0x2fc46d49c58fe6 0x22262b98888817f) (w 0x1bac34b8b570db5 0x6ec27d49c98026 0x1b442f49cd89fe 0x50a4e8c1570d8e)) (q (w 0x3264113412f825e 0x3c450981df13d3 0x27c650b8b4b0336 0x12d625a8c590979) (w 0x5c435b88dd0d2d 0x2376009815b02da 0x1112503c3ab0b41 0x24b44418945138e))) (q (q (w 0x24b623f842b0756 0x1154286824b0f25 0x1d4400449c7889e 0x3bc3684a0d906a) (w 0x246e11c891a9433 0x120233cc1df0cf1 0xb840ae44818472 0xf4628883d0943b)) (q (w 0x212a43bc0c910ed 0x1132512c4fb0ab6 0x13e424a4a29967a 0x142c3694a398642) (w 0x142e36a86b30d26 0xe7c050815b1391 0x15cc222844713da 0xe7e0fe82010ada))))) (q (q (q (q (w 0x5e419089951581 0x269c5718130932b 0x43406f8b648263 0x17440ad813102da) (w 0xec00985b70e92 0x1d0c23683090302 0x150422b89ed02f2 0x265430d83d305e2)) (q (w 0x284562856f073e 0x15b42b98445088e 0x1f82098c1fd0402 0x1fbc03689e70006) (w 0xc260ad816d1336 0x2b8c3548b390de9 0x1a1c3a4860d0612 0x27b40fa80130b6e))) (q (q (w 0x186c1e982f10a82 0x2b142b7839f132a 0x15cc22284470142 0x4c40fe82010ada) (w 0x111422380a1048a 0x7f4100856d0ae6 0xc2629e85228263 0xe7c4ca817d0262)) (q (w 0x15bc2b68573088a 0xc22098c1fd0402 0x270437a430982fa 0x266e00986f30dde) (w 0xc2430d85710b2e 0x4c400982450ed6 0x15bc114839f132a 0x2841c4854108ae)))) (q (q (q (w 0x15b42b98445088e 0x1692098c1fd0402 0x21fc363815b0b6a 0x13e411a83b70756) (w 0x150422b89ed0262 0x111422380a10712 0x7f4100856d0ae6 0x916009883a8263)) (q (w 0x4c420b8413156d 0x2ccc4528a548613 0x4c41c89570a1e 0xe7e23181fd0402) (w 0xe7c22888a50df5 0x105c20d83ff08c6 0x14d41fb439f8262 0x28e4122839e8a6b))) (q (q (w 0xffc1848783063a 0x20e2184c13102f2 0x1e8c371439f8026 0x1afc1cf81130232) (w 0x7f420d81f50612 0x12da184c13107fe 0x15043c1848508aa 0x4c410081f50612)) (q (w 0xe4c4cd41318a7a 0x7d637986970dd6 0x2222184c2fd1645 0x2dc08880bb0196) (w 0x186e40988888b6b 0x12f41218b4b08a9 0x1d4a121c5730996 0x13d419382f70b5a)))))))) (q (q (q (q (q (q (q (w 0x13c07d824309be 0x2ac03583570006 0x5f406f8013014a 0x2b43c786c68487) (w 0x3ec02580810522 0x90c036801f0012 0x9f405d80cb0ad2 0x44408780b704f2)) (q (w 0x105c209841b0ae6 0x1e0c009843f087a 0x2dc13c85b48487 0x15cc30d40b78222) (w 0x43c06f817286af 0x90c0af8013087e 0x10fc20980b70836 0xffc41c40b78836))) (q (q (w 0x5ce36d80130246 0x281462c853d14d1 0x24192817f05be 0x5cc3c180390062) (w 0x42a121c573016e 0x90c16d80cb1026 0x5cc21f85730012 0x90e05b87830062)) (q (w 0x2ec58f80fb0215 0x2ee0be82db1112 0x3ec58d8a67005d 0x374192810b0a7a) (w 0x1c05d817f05be 0x15cc209843f0062 0x5cc3c1841b0072 0x2d92017c243016e)))) (q (q (q (w 0x5741ff8b671192 0x54a018c41b005e 0x4f435f40399192 0x45c35c817f1076) (w 0x10ac01880390226 0xbc0ae801307fe 0x230435140b78836 0x106c1ff80b701c6)) (q (w 0x1afa05bc013005e 0x2ffc363883b10be 0x1b408b86b90d46 0x10ac01887d31176) (w 0x106c017815d07fe 0x2ee00987530b32 0x1f45048bff0d45 0x2d4c363888501bb))) (q (q (w 0x166405d80df15c6 0x574009842b0ea6 0x2de05b841b005e 0x278a05dcbff13a1) (w 0x118c52786c712c2 0xb6c20d815d0026 0x3ee0178ae3016e 0x6043638b830c01)) (q (w 0x7040ee806b0126 0xb1c3d08b0f052e 0x3ec12d868306ae 0x106c21585730532) (w 0x4c21f843d082e 0x3ee05b82db02fa 0x12fc36687890da5 0x4c4d38521050e))))) (q (q (q (q (w 0xb2c0e089710496 0x174445d81130d06 0xb6c00985730b6e 0x1a0a09ec15d15c6) (w 0x10ac09e825b042a 0x106c017801307fe 0xc205bc0fb016e 0xbe05b802f0c72)) (q (w 0x2d9c018c0e3111d 0x1b2a05bc6a902ba 0x1f7c0bf8a231912 0x1b2a07dc0130d0e) (w 0x37c077817f18a6 0x1f43f7815902b6 0x16645b380fb0d8e 0x143c36d80130ea6))) (q (q (w 0x15cc01780b70ad6 0x1134191811081f7 0x147c3cc88dd1346 0x2d9c07d851b04fa) (w 0x15ac00987530c3a 0x10ac2b9802f016e 0x18743cc40fb88c6 0x3ec269813d8ea6)) (q (w 0xbc21585730ada 0x4f207dcb670026 0x20d4311413d8026 0x1f642b082e704f2) (w 0xff454c83291052 0x18740e0844d0d96 0x1a6446e8bb50d2e 0x1b6c09e88050ea6)))) (q (q (q (w 0x3ec16886b70dd6 0x4c2b9802f0856 0x1b5a05bc0b716ce 0x3a4149883f07da) (w 0xf2406f80ef01da 0x2e1a07dc3d907be 0x325210ac06d00fa 0xef464a42439532)) (q (w 0x1e943a28a2284f3 0x1692143c7ed0bae 0x2d1436542998b32 0x15ac13e812f0286) (w 0xb9e4c3817f05c6 0x1b1a1abc9630279 0x1b2c52e8697180a 0x56c1ab82e700da))) (q (q (w 0x48c0a9815911c6 0xbc21585730532 0x255a173c6a9016e 0xf24345835788a6) (w 0x188431a8411079a 0xcac19885830b1a 0x187449383fd131a 0x1aac00981230b4a)) (q (w 0xb9c07680e301d2 0x4d4215842f0a92 0x4c47a42e7816e 0x104e1738c511032) (w 0x14e4287855905cd 0x5fa173c6db0826 0x81c03481090066 0x50c0a48007017a)))))) (q (q (q (q (q (w 0x148c17980d5025e 0xbc1218ad280d3 0x2dc173816d0ae6 0x50e3bc8b7e825f) (w 0xbc2b680690ad5 0x2dc173816d0ae6 0x4c4ba86ee80d3 0xbc226420780e2)) (q (w 0x90e05b82e702da 0x50a143c123050d 0x174c0d980bf042a 0x1b2c0e08a41146e) (w 0x15cc09182871396 0x1bac36d801305a2 0x14cc034802f0856 0x6cc1c482428367))) (q (q (w 0x2dc03482e502fe 0x6540cb8bac8367 0x113462e89a31082 0x2dc173816d005e) (w 0xcc56289a2832f 0xf12121c42b0646 0x35408483d50182 0x1a8423b869c8183)) (q (w 0x2a6437984eb040e 0xd0c25f85610182 0xe24121819708aa 0x15cc017842b089a) (w 0x1a405b82e702da 0x15c42cb81b308c6 0xa4c2c940c18026 0x11320cbc0df01de)))) (q (q (q (w 0x148c47e88a906b6 0xb9c0b68573005e 0x30606081b3016e 0x35422687410781) (w 0x10ac06082f105e6 0x2dc173816d005e 0x1a4172817f0366 0x147c0974069816e)) (q (w 0x5f417180d30ad6 0x2dc173802f0ae6 0xd6c51482f48183 0xb9c0b6844d0ada) (w 0xbc2b58519016e 0x4be06080690ae6 0x11520d9c5610a71 0x15cc0bf834310f6))) (q (q (w 0x1f456b86c6840f 0x21ec29e8b7f00da 0x18140bf844d0712 0x118c0d982070ea6) (w 0x1a422680130856 0xb9c0b6802f0182 0x1a605b812f05ca 0xf7c14184611431)) (q (w 0x19d436589231816 0x1d4c34388f10c22 0x143c0098475036e 0x10ac43d85390a7a) (w 0xbc034895102fe 0x3060ca88f0816f 0x2a12097c0dd0d8d 0x232c34b41b38472))))) (q (q (q (q (w 0x11c430282f70de6 0x280c00981bb0ea6 0x217c22a806d0322 0x15cc0ee886912fa) (w 0x90e07a8b4c840f 0x325412189bf0125 0xe2419484bd08aa 0x15cc017837106e6)) (q (w 0x23c03685a50c0a 0x10ac0348463040e 0x11d44368c94850f 0x12fc0ca84710486) (w 0x15c3fd84bb08aa 0xa1c17b89bf0126 0x81c2b9802f011e 0x196c215806908c6))) (q (q (w 0xa4202bc0130e66 0x65429987ed1366 0x1adc52e85aa811f 0x148c22688cf02b6) (w 0x15cc18582f10636 0x4c034802f0856 0x2d3c227808e832b 0x29c390408f8856)) (q (w 0x6f424984ed0642 0x90e00984750376 0x7d201bc037064d 0x4c399865b0e42) (w 0xde1dc803683eb 0x36e64a80db07a9 0x36c1c4892306d9 0x90c0fa80371346)))) (q (q (q (w 0xf1416582e10ac2 0x1c3fc832900a2 0x12dc4fa84bd097e 0x15cc0ca808f08aa) (w 0x81c36385a50c0a 0x1ccc32d842b08c6 0x5fc02b80b70026 0x11c2028c02f00d2)) (q (w 0x4c27584750b12 0x2ac0b7806a811f 0x26cc149406b814e 0x1ac39040ab804e) (w 0x11d40dd81bd09da 0x23c1c480ab08e2 0x15cc19f84bb097e 0x14cc3f6801308c6))) (q (q (w 0x113c0c985a50c0a 0x10ac00189f508aa 0xbbc17989a28157 0x1b1c02b80510156) (w 0x1a4231817f040e 0x4c399865b0856 0x2c3c4904051816e 0x1c8426a4057800a)) (q (w 0x10ac244803708e2 0x29240af81548157 0x23c11481b48487 0x36c1c4844109de) (w 0x158405589a30486 0x1fe43198455097e 0x44c096804d00a6 0x18142cc83c51242))))))) (q (q (q (q (q (q (w 0x170c399865b0b4a 0x15c0ca80130b6e 0x15cc028886705c2 0xbc0bf82070d8e) (w 0x2dc215806908c6 0x12ec2b083d4809b 0x10ac2b982f3067e 0x122401b40ab805e)) (q (w 0x31412180ab1346 0x16942cc81130172 0x2dc23182070d8e 0x27d422a806905c2) (w 0xb3a01bc42b000e 0x27d422780371366 0x15c0ca804d000e 0x15cc028886705c2))) (q (q (w 0x81c36385330fda 0x1a4231802f02fe 0xde37980b70856 0x740dd838900d5) (w 0x21fc5cc8a73011e 0x196c231842b0e86 0x4c3a986050e66 0xdc40c5838c803b)) (q (w 0xefc377893716e2 0x60400e849314ba 0x1844302846318fe 0x16dc2e188930ea6) (w 0xf1c379842b0026 0x1344255852305e2 0x15cc2b6856b097e 0x5fc10386c703c2)))) (q (q (q (w 0x7040348463005e 0x7621580b7006e 0x297432682b302b1 0x1b1c2cc801d0572) (w 0x81c2a480130ea6 0x10ac034846302fe 0xa44484401d806e 0x170c63f818115fe)) (q (w 0x12ac00985b70d8e 0xb6c16381c103ba 0x740bd88090876 0x1a42b9802f0856) (w 0x3ec1fe401d816e 0x1e24386883905fa 0x1d4c30885330f52 0x1264089887f0026))) (q (q (w 0x10ec17781c10d06 0x12fc26f884d02f6 0x15cc2b6856b06be 0x65c45d403788ae) (w 0x5743a0815e809b 0x1934026405182b6 0x1ea40098051009b 0x132028c42b0a66)) (q (w 0x13629987a90026 0x2a641d983d31151 0x15cc0178051089a 0x10ac026815f02b6) (w 0x5fc03482e10a92 0xbc034803705b6 0x10ac05b8463003a 0x24540fa86c6809b))))) (q (q (q (q (w 0x37c077850b16a6 0x54c61f866280a3 0x1d4c2cc815f00a2 0x14621584630026) (w 0x1f4c36382370429 0x4c3a9859901ba 0x2b8c597812e80d7 0x5c403580df011f)) (q (w 0x1d4c2cc846302b6 0x287404740ab8026 0xb8400987530b32 0xcc084408f81be) (w 0x1aa047c0df011e 0xf4c0478741143a 0x113454c83b31152 0x13415c80510156))) (q (q (w 0xdc16d82e102fe 0x7423180690856 0x762b9802f016e 0xb2401bc1130279) (w 0x1362b980690856 0x132028c0131815 0xbc2b5850f1842 0x57a026c0130ae6)) (q (w 0x4f2035c15d04f2 0x1524026842b0c9a 0x1bac5ff86a8809b 0x8e40dc86c70222) (w 0x1ac2208a850b32 0xf4c22a875305c2 0x15b447e817f139a 0x269446d88010026)))) (q (q (q (w 0x744dd804d0996 0x1a42b9802f0856 0x201c251401d816e 0x4c378832f0ae2) (w 0x28244d486b2809b 0x1a426d801c80d7 0x7ec089863b005e 0x118c2b68c010402)) (q (w 0x742b3894d05be 0x762b9802f00d2 0x4c3c8402f8f3e 0xd342514069880e) (w 0x6a422f408f868a 0x114437040ab8362 0x2a4c36940b78dc6 0x3161f4873a8173))) (q (q (w 0x1d3206dc5790091 0x4c2db40dd838e 0x4262de81ce81f7 0x1504265890111b5) (w 0x5c623b8104825f 0x326a0c5c1bd1371 0x1da20cac6970eaa 0x28344704197848e)) (q (w 0xbac1128c050b9e 0x252437686c70332 0x6a604380130856 0x3cc354849104c5) (w 0xb220dac6ed0026 0x1b6c0b58bc9163e 0x19341ff83b50326 0xfdc01581130246)))))) (q (q (q (q (q (w 0x18743bf802d07fa 0x230c3a986f70d52 0x1bb41948013107a 0xe241d68087036a) (w 0x21c1a88387070a 0x2459680090352 0x21e23a89aa8057 0x25220c9c3290cad)) (q (w 0x326c3e941a98856 0x6d600980df01e6 0xadc354824b14d9 0x7043a4859b11c6) (w 0x1b6c34b80130b6e 0x48c004819905d6 0x2cb41c341b98db6 0x1d4c30e83fd0652))) (q (q (w 0x1b6c09181a90026 0x240dc89bf0d8e 0x1b1c0d4890e8373 0x325a0d4c02b0372) (w 0x6e400481a9011a 0x3a40ac41a98056 0x1bc21885c7016a 0x1144481895704da)) (q (w 0x18743f689b50dde 0x115c2d2885d0b32 0x2c00982810d8e 0x6e415486970012) (w 0x7d60d486f10056 0xffc2a58a350ded 0x129405a84bf1072 0x15c419a88070b8e)))) (q (q (q (w 0x14144da86ef17ba 0x2c009828108ae 0x9b428786f10552 0x81e0cc82eb0382) (w 0x81c22b89b51219 0x256437742078026 0x1bc40098457136a 0x6e40d481f5040e)) (q (w 0x1c4a015c0090056 0x6e62538bdd0982 0x656529819502bd 0x7d600180050055) (w 0x21ba103c4050aed 0x230a121c35906a6 0x3cc14942478026 0x98e00285390fa2))) (q (q (w 0x9e63588b031065 0x2672143c0031301 0x882159c0030116 0xade0cc81d1046a) (w 0x116c1d6898b08b5 0x168402f42e382be 0x20c428833b00c6 0x18e00e866a80bf)) (q (w 0x2202173c17b103d 0x1262175ca2b033a 0x12da0dec325037a 0x14541ab431b89c6) (w 0xcbc2c6883f0c6a 0x17f452643238662 0xc6c5a48b24864f 0x15ea19dc54503ba))))) (q (q (q (q (w 0x4741fe433f87d2 0xde21a2c7530c3a 0x64624181910472 0xd46012801f0e95) (w 0x2552150c2a10511 0x151442643538a8a 0x6dc45c435783ba 0x3a4324435f82f2)) (q (w 0x16041c78b3686db 0x88c1be84bc86f3 0x1743f0438d8ae6 0x11fc5ce43b3870e) (w 0x6640cd8014878b 0x894576838487ab 0x67459544138a02 0xeac5f384b8887f))) (q (q (w 0x13f427f84650762 0x66c4438b4a8763 0x144447886f488cb 0x92c42e87ed0a12) (w 0x152419d844f1696 0x774232819b0026 0x30fc3d985508907 0xb8434b815f0726)) (q (w 0x278c0408beb0dee 0x37c14680090906 0x27a43758a17137e 0x1bcc0cd874b04c2) (w 0xa365a581dd08ca 0x1f92029c0530ff9 0x1c40da44658026 0x162a0dac23b0d2e)))) (q (q (q (w 0x46c27682b103e6 0x16dc435865b0b36 0xa8c0da86f30e66 0x11c40e0847508ca) (w 0x9c5a086eb0452 0x6a4133800b1536 0x4c13282950012 0x2d2c12586db0336)) (q (w 0x974567411b851a 0x6a65a5828d0336 0x6a414a80f50235 0x28ca07ec0fd0336) (w 0x21ac42e89d70fda 0x240058b410382 0x5ec0be8ac90cf2 0x1bd40d48265052a))) (q (q (w 0x66c22c801301fa 0x2d2c12586db0936 0x317c56740fd851a 0x3f41f886f50237) (w 0x1b1a07ec28d0336 0x56c61f41a98352 0x1adc336813f0e92 0x113c28882d50a12)) (q (w 0x12c34b86f50dee 0x1bac539806d00a6 0x1f0411d8ac9127e 0x37c0ef867913e2) (w 0x240be827304ea 0x6a43e88265052a 0x92c36d819b1912 0x3f435487511696))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c54e86c7051a 0x1b1c10e8c808097 0x1b1c0cd8c5e80a7 0x48c1f483dc81fb) (w 0xe0c21586ed14a6 0x2bfc11d84f914e6 0xa5406f80fd0dea 0x1fcc2e7800300ba)) (q (w 0x1b6c2e98053044a 0x24a417b876b0336 0x14e363804b08ae 0xa5456d8c391535) (w 0xafc15c82bd163e 0x115c0cd805303a2 0x1b1c5a586c70096 0x1f4c0448bce80a7))) (q (q (w 0x1f040458a7281fb 0x14c02584570be2 0x1ef20d4c6c70336 0x2407886a907e2) (w 0x2bfc11d86970352 0x88449482f70dea 0x115c2f889ad0336 0x14c3e0806d0096)) (q (w 0x3f435441a98d8e 0x66c00980f114e6 0x232a07ec0df00da 0x2043758697064e) (w 0x1db407e80090116 0x4c14081a90a4e 0xbdc3b5847508b2 0x12c22b85f11252)))) (q (q (q (w 0x88411487c100da 0x285c363819b00a6 0x944286404b8d8e 0x13242c886510b06) (w 0x440f881af09d2 0x2bac10c8a270086 0x15c431e85b70b86 0x2f6c1a4885d0fda)) (q (w 0x10342bb405388a2 0x6a61af850081fb 0x111a0dac24b1695 0x11444f941f18836) (w 0x3f626080fc8443 0x9463a986111865 0x97620084030f35 0x9ce34980710d99))) (q (q (w 0x2ba13ac1c112a9 0x742f540af803a 0xa8e1d58382851b 0x125c18e83a70715) (w 0xae62678c2e8563 0x12a15ec29910e9 0x152c4ab42d58416 0x15c440384a31076)) (q (w 0x5fa18ec013065e 0x277c42f83279506 0xd7e0ee85450693 0x33c09f836113f9) (w 0x57c0be812905b2 0xf44379436182b6 0x2ba1d3c6f70de2 0x10341cf40af882e))))) (q (q (q (q (w 0x57c03186f7022a 0x45635b845b02ba 0x26221e8c01310a9 0x8dc0bf43dd83aa) (w 0x1f45bf44038466 0x1814463847508d6 0x1ccc3a986f30cb6 0x118c22b801d0712)) (q (w 0x218a20bc0130856 0x88c0e987e30066 0xef422084170d8e 0xef420b44659532) (w 0x120e4c784030d8e 0x105c040c0810d8d 0xef454c848308ca 0x202c53289c8882f))) (q (q (w 0x1b456a817f0d8e 0x15cc0af8ab916fe 0x181429987a90712 0x4c00e842b0ea6) (w 0x202c0fc814888cb 0x2df408841f98446 0x7e60fc817e8907 0x7e43638a4912ed)) (q (w 0x181423280d50906 0xe2422b88ef0ea6 0x259c4c782f1087a 0x4c220842b158a) (w 0xbc415c817e85e3 0x10ac5628967131e 0xbc627c853c8573 0xae62158ac50572)))) (q (q (q (w 0x1f9c59e801d12dd 0x6408844838572 0x21ec292827d0216 0x7429c8b3d0906) (w 0x2dfa00cc2b90882 0x15cc0368873096a 0xcc24a42b98712 0x14e41e9853d0222)) (q (w 0xef4220801d12de 0x1b6a019c0190772 0x113c2ec4115822a 0x1ccc56586f28907) (w 0x15cc2418343097e 0x143c1de83890856 0x6429c853d08ea 0x45445d44838026))) (q (q (w 0x2f42ff814116ce 0x105c509817f0012 0x37c016809d0906 0x14941e9810b0222) (w 0x64220843d003a 0x4c29c803310f6 0xcc28e8a988067 0x1c7200cc0190a72)) (q (w 0xce00987150aa6 0x1b1a04ec0130d01 0x10f40368ad503f2 0x1d4c30289770882) (w 0x14741e98c2f08ca 0x14e41c4842b0fce 0x123427988e9077a 0x2f6009853d09f2)))))) (q (q (q (q (q (w 0x1bc422788b50fb5 0x10ac37b855312ae 0x118c29c850f003a 0x164a05ec013017a) (w 0x48c324414190ea 0x1ea435486db01c6 0x1664343860d0a66 0x2f423180130ea6)) (q (w 0x7641a940198032 0xc8427983c0817b 0xdc41a183bf06b6 0x1d4c4ab8605089e) (w 0x118c1c4842b0ae6 0x1bdc00c86f50a22 0x154c3788013003a 0x7434b86f700e2))) (q (q (w 0x1f6a0ecc01308c6 0x50c194834310ca 0x74215857306de 0x7641de84630712) (w 0x2c1c38a41438026 0x12d410a891c83f3 0x5f40bc81fb0402 0x10ac2b983430fb6)) (q (w 0xef42318389003a 0x48c09e432183b2 0x1f43638bf7016e 0x2b0423581430572) (w 0x64215817d02f2 0x118c3a986050642 0xae600981d9077a 0xd0e0fc8aef0e19)))) (q (q (q (w 0x6e6009832f0371 0x7e41a18c090139 0x641c481430372 0x15c440386870cea) (w 0x1d4c30283210066 0x740ec83bd08c6 0x13645ac41b98026 0x6ec05187e306ba)) (q (w 0x6f42f1830b0046 0x6e423587430932 0x64220842b0382 0xc840ec83b9077a) (w 0x8e00987530c0a 0xbdc0dd821506e1 0x10ac23587430932 0x118c1dc80190712))) (q (q (w 0x2c1a051c1d9077a 0x8a4277809d093e 0x28c0a181b9042a 0xc8401982b90046) (w 0x1ccc3a9865b0c0a 0x118c00c8389003a 0x8e00981d9077a 0x1c64019c01318f1)) (q (w 0x7401180190e2e 0x1c440198712813b 0x85411b8ac108d6 0x2c3403e81c10d8e) (w 0xe2421582b51512 0x7641de84630032 0x742b888070046 0x1de40098321013a))))) (q (q (q (q (w 0xcc41fe40238026 0x4741b6409d8242 0x50e22780328147 0x1bca0dcc0190de9) (w 0xcc0dc41bb8f56 0x14320dcc023089e 0x6d6011844f036a 0x6d436388d718d1)) (q (w 0x2c0c40183fd0db2 0x2a641e3844f0dd2 0x741c481d908c6 0x235c1b741b58046) (w 0x7e603e8c69037b 0x3bc52885290511 0x2d2c23886d90302 0x6d443484691582))) (q (q (w 0x113c4ab850d0496 0x1b1c38f87df0b2a 0x187405181b903f2 0x1814343860d0b32) (w 0xf1c21580190ea6 0xef423180231532 0x4c00e838903b2 0x1c4c57a845c836b)) (q (w 0x6e438e81b50b62 0x8c3438675089e 0x10ac00c81d9077a 0x8c22b8013003a) (w 0x8e11a8b128033 0x14b20dac0130a61 0x4c27541b98026 0x7e6009855483b3)))) (q (q (q (w 0x13c210ac0130871 0x4c2ce42b98026 0xc8600987388617 0x214a198c0130bc9) (w 0x4c33b43438026 0xd76009868686a7 0x1a2a1b6c0130ae1 0x4c39f436f8026)) (q (w 0xefe00987368773 0x2d421e0c0130c5d 0x4c51343c78026 0x105e009842287a7) (w 0x1a32211c0131061 0x4c4e544398026 0x11060098bb4887b 0x1272227c01316a9))) (q (q (w 0x4c5db44658026 0x11ae009877c88d3 0x1ee2238c0130b7d 0x4c02044838026) (w 0x122600985528083 0x2f6a246c0130b55 0x4c3c444938026 0xad600982b4892b)) (q (w 0x2efa24bc0130f2d 0x4c62a44998026 0x127e009878a893b 0x3042252c0130e61) (w 0x4c2a744a78026 0x12d60098c1a8957 0xd12191c0130645 0x4c06243458026))))))) (q (q (q (q (q (q (w 0x14e0098052818b 0xd72009c01304a1 0xcdc37742518b2a 0x103414e85a4866f) (w 0x946128828a853b 0x12e61b684511725 0x1bc225dc0cf028d 0x86c1e244c9895e)) (q (w 0x125437543c5945e 0x132626481c1097e 0xc3206cc0d9028d 0xbcc4bf814785de) (w 0x13841d0835510de 0x7ec25784c90ae6 0x37c3c9806a89a3 0x1114367406b82ae))) (q (q (w 0x4ec06f83e90f26 0x18342b983df07b2 0x12ec1b0806b0b4e 0xf1459f86f518b2) (w 0xaec15f845709a2 0x22410e80090586 0x7a40f382f700da 0x16844bf838310de)) (q (w 0xbcc1d0835506c6 0x12bc2b9884309c2 0x125a035c4c903f6 0x1bb420383e915d2) (w 0x17e444186f50d6e 0x156c2ae865f01b2 0x13c02c80070aae 0xbdc1d78723140e)))) (q (q (q (w 0x2b342588055070e 0x13242b985a10be6 0x1ac2a181e503d2 0x60444a84af03f6) (w 0xe1c2f982f7159a 0x79425880550b42 0x15cc035854303d2 0x13e26481fb095e)) (q (w 0xd6c2a185a103d1 0x13240278a1509ba 0x13e2b984af03f6 0x2f1c02ac27100a1) (w 0x1ae07d859b049e 0x3664ff81330289 0x1b22099c47715d5 0x4ee37186e1020a))) (q (q (w 0x51636582531115 0x1bbc37881050d95 0x79603d8158820b 0x1692138c50f0bb1) (w 0x7f4174435b93f2 0x106406a8bb085d3 0x5bc5d34361806a 0x13841aa838086c7)) (q (w 0xebc5b6866715da 0x140a1e2c089044a 0x150c36143bb8776 0x5f416f8a68892f) (w 0xa34172845a895f 0x56c14644b182b6 0x12ee1f4835a851b 0x132637686f501de))))) (q (q (q (q (w 0x1322268c5731635 0x12c40ad84d10bd6 0x182c24583ba8963 0x12c422d8a5309ae) (w 0xad4370428d851a 0xe2402882530dc6 0x2a8411a8932856b 0x288c09d43bb82f2)) (q (w 0x1f7c11a84750d8e 0xd7427f84fb0cea 0x115c22183bb056a 0x125c2b789630a1e) (w 0x30ec17284d70502 0x2414488890a8277 0xb9458d854108ae 0x1b6a15ac4d70276))) (q (q (w 0x4ec28784af0ab2 0x135c17282b50ade 0x1b6c06e86ee856b 0x8a407d85c30de2) (w 0xad453e87b70d8e 0x135c2578b1b0a82 0x108a06ec13b05ca 0x48c15e413b80de)) (q (w 0xa3636d828d056b 0x74c5cb448b8a86 0x12c60c483d2892f 0x13260bc81d10af1) (w 0x10a6214812511b5 0x110c37882751619 0x1b6c37882df08a2 0x122c0be82810852)))) (q (q (q (w 0x9d61b6880708aa 0x134626b84af0db5 0x27b41ff88490885 0x1b8438686bd05be) (w 0x1ea4268842904ea 0x115406e84d70a66 0x15a4287814484eb 0x11040e082d10ffe)) (q (w 0x135c14081190906 0x1adc13a84550916 0xedc2fa411981ba 0x307c22b81970ada) (w 0x135c1dd847f112e 0x514257828c828b 0x37426b82810232 0x113c36440dd8916))) (q (q (w 0xd40ad8ae08233 0x5162488a53120a 0x2b611e80650159 0x5fc11f848f0a01) (w 0x24ec01a8145015a 0x56c5298491120a 0x15f2056c45b083a 0x106c248414587d2)) (q (w 0x44c09f419782ba 0x743348196847f 0x17620cbc45b02be 0xc642544275879a) (w 0x2a40308008851b 0x5fa18cc23b0d12 0x311436743b795ae 0xf360ee84568777)))))) (q (q (q (q (q (w 0x2453981df08ad 0x120e4a4804a8853 0x216221fc43f0011 0x1ada1e6c763079a) (w 0x1bd2245c6f70cfe 0x17b426343a7874e 0x207437b448f88a6 0xe7c2a680508953)) (q (w 0xd6a257c2530882 0x82c57944c781c6 0x4ee117813a89a3 0x592117c99314a5) (w 0x2f3c35444d581be 0x5ae0b58c4c89af 0x1b6a26cc8170e3d 0x101458144a98952))) (q (q (w 0x92226dc3bf111e 0x34c09f44dd9912 0x39607282a089bf 0x23c20dec1bd06e1) (w 0x228a150c17d1662 0x18f41b6437181de 0x10ac057844489c3 0x138e492862c815f)) (q (w 0x13a603b812102a9 0x124a275c54508ad 0x922276c49b1056 0x217c0d244ef83fa) (w 0x7741a444f18e96 0x13ce0bc89c28693 0x138a02ac26b00a9 0x442fb426b8a8a)))) (q (q (q (w 0xf9c01f811d09c7 0xd6c0b2888f1146 0x4be097880089eb 0xff401f89170bcd) (w 0xf8c41f83c707ee 0x138422f43c787da 0x7424487128a07 0x142638686fb085a)) (q (w 0x6de29e81b711e1 0x2fa285cc0502fd 0x44c1a440bf825e 0x4be4d4887500da) (w 0x22ca05ec2dd0179 0x167a0f0c1e10a8a 0xa0c1ef434980ce 0x62407242838772))) (q (q (w 0x112c518844681cb 0x14661ff844c8a2b 0x109a28dc16d0a29 0x109e00380050252) (w 0x27da28fc3ff073d 0x151409745218856 0xa40108380825f 0x148e2a188ce8703)) (q (w 0x111a294c5410edd 0x5f405e452d8856 0x2fe2a080be817b 0x1b2a05dc0e30175) (w 0x57a220c6db0882 0x14c60ad845b174a 0x2c022a5c2550515 0x153629e8b9108ea))))) (q (q (q (q (w 0x10a650b80f10851 0x2c3425181ef0399 0x66c56441cd865e 0x13862708aea83df) (w 0x153e0cd808913dd 0x1b6c37881230c25 0x37c113863e8aa3 0x60427382950382)) (q (w 0x1bcc37a87c70246 0x92c53a86db0dde 0xdb42cc863d113a 0x139e23189bf0b4a) (w 0x166449a80df1341 0x118c36d804b0b4a 0x2092273c4e70aa7 0x1bac2a88b710652))) (q (q (w 0x82c2d286051246 0x15cc21585530006 0x283426b89c88aa3 0x8944f782390b9e) (w 0x15443638199044e 0x139c4df842b0006 0x248c451422784c6 0x139e071842b04c7)) (q (w 0x139c02582990c05 0x1bac354812301c6 0x89e21582270db6 0xa66457840b07ed) (w 0xf6c45183e511aa 0x2c07186030242 0x1664308861d0146 0x12c00e86f70b4a)))) (q (q (q (w 0x142273c42b0dd6 0x67c35445518496 0x37c13144e789ce 0x98e14a842b09ce) (w 0x2922a9c2271662 0xb2c524812d02de 0x316c0fe81ff042e 0x15cc00280030452)) (q (w 0x170c10582270032 0x20ba052c42b01f6 0x29e05388cd0406 0x84c10b81c11492) (w 0x642b980050006 0x10ac07d85c3044e 0x80e2158a5c83ff 0x15cc0028003014d))) (q (q (w 0x3002053c2270032 0x29c39084ff006e 0x7fc10182190382 0x6043df8021014a) (w 0x82c113801904c6 0x10ac27380fb0b86 0xc2a989730aa6 0x139c22a82270856)) (q (w 0x30cc06f8c9e8043 0x8436384630006 0x10ac2d286110a12 0x27ba01bc22709ce) (w 0x194c01b4085810a 0x89c27380210d8e 0x1d3a010c0030856 0xd8c34b401f803e)))))))) (q (q (q (q (q (q (w 0x1bac4278c3f0d6e 0x1400186db0056 0x37c07d87490042 0x66400f874b0e9e) (w 0x135c5d3815c800b 0x3cc010800502b6 0x14fc0fc40058e9e 0x209c378401f85a6)) (q (w 0x19417281488057 0x2962608494806f 0x30ca029c0530971 0x10cc1cf40a781be) (w 0x5260a7814d07b6 0xf720a7c30f0da9 0x44c2ff41999502 0x1ec180837283f3))) (q (q (w 0x386070889883ff 0x5fa101c23314a5 0x199201bc0c9006e 0x5aa10bc3f911fe) (w 0x224363416b81aa 0x98e10386ec844f 0x4fa169c23b0d8d 0x1bb2172c0d305b2)) (q (w 0x3240884301880a 0xd8e2a1894e861f 0xee21b9c11d111d 0x31aa007c00f0022) (w 0x2a9c54843db835a 0x96c29c857304f6 0x744363427b8542 0x1bb41f586a88543)))) (q (q (q (w 0x44c0368c1887bb 0x15cc44781651132 0x130642f86c6892b 0xfc635483f10de9) (w 0x20ca273c51907ed 0x9ec2d285990b82 0x17140bf450987e2 0x1a543718c050806)) (q (w 0x1c403684690912 0x166434886c702ca 0x38c36e842b0b4a 0x16942cc842b1066) (w 0x16942cc801d04f2 0x5fa038c50907ba 0x226c2ff4495892a 0x1664419811302fe))) (q (q (w 0x142403881b70b4a 0xa62038c6a907e2 0x184405188a3107e 0x1664419803f0c3a) (w 0x1b740b2807b0b4a 0x16942cc842b1066 0x1664571801d04f2 0xf941f783dd0b4a)) (q (w 0x266429c427980e2 0x121c36342998ae6 0x1b6457a80e1092a 0xbdc215801d0e02) (w 0x2ec243870c81c3 0x125461984890d8e 0x1694308859917fe 0x38423188a305ee))))) (q (q (q (q (w 0xc408982991146 0x1c457183f104f2 0xd7c357403187ba 0x1a9c03681130d8e) (w 0x5944478bf90912 0x1ac435586a50eae 0x2b8c2d285990062 0xf74215801d00e2)) (q (w 0x1c61ab85388063 0xfe205dc5c1073d 0x9ec0bf889b03f2 0x56c22683ff036e) (w 0xc42d2861d0032 0xe7a070c3f107ba 0x109416441f98226 0xcc412581f90ae6))) (q (q (w 0xffc0b980e10d96 0xf7400c815b089a 0xc408180ff07e2 0x10644a286ee81c3) (w 0x23e40a586a31866 0x38435886ab07f2 0x1694308861d07e2 0x11341ff842b003a)) (q (w 0xf7400c803102b6 0xbac3634031898e 0x3fe1af86c681c3 0x5fa018c0310d51) (w 0x40e4a1837d10be 0x9720b9c0111585 0xf64188899f0bd2 0x169419089790c22)))) (q (q (q (w 0x9e648d86c683f3 0x2213dc43704b9 0x1b43e282eb8faa 0x22188c03102ae) (w 0x67c17543318f3a 0x1ca403686e70f8a 0xc4024819b02ae 0xd5e06f8a1685d7)) (q (w 0xbae018804905d6 0xdcc01f831309c5 0x3bc4d488751146 0xd9c22c82eb0f2a) (w 0xfe21685a50b32 0x1b43e0819f0851 0xbae0cd803102ae 0x10b41b381f90dd9))) (q (q (w 0x23c201fc03f08b2 0xfc01880490336 0x15cc14c832686bf 0xc9e27a872c8533) (w 0x594089806d0532 0x21ec22c8049111e 0x10b41b38031007e 0xff44f58154807f)) (q (w 0x169430e85990872 0xf9619683f687bb 0xfc1f7c0ef0d95 0x47c24c403f86be) (w 0x6342dd858700ee 0x94c3fa828b053e 0x1b2a08fc0fb0ba2 0x1bb41f48a510906)))))) (q (q (q (q (q (w 0x6362d286110dea 0x1b6c14c83cd1715 0x1b2c30b825310f6 0x22422d818d0906) (w 0x10b452980310092 0xf940e2403f807e 0x45c01c418d8866 0xa7e07789b68073)) (q (w 0xd7e5408b490719 0x5fa1e6cbdf02fd 0xf960188a0d0902 0xfc63688bf10d39) (w 0xc420cca0d0799 0x10a6400817e884b 0x24240c83502fd 0x10b43e784248907))) (q (q (w 0x12401f845514b2 0x1b6a243c5730062 0x34c08680df106e 0x5fc19283ff0bea) (w 0x208c3b488210852 0x14a419483750886 0x10b452c83670996 0x1242b9803f08aa)) (q (w 0x3bc46243258062 0xd0a214c79509b2 0x10a4091829f1516 0xa7e19284870db6) (w 0x1b64192c2530c2d 0xd0c1f788c48687 0x121c50681028687 0x115452c842d0f9e)))) (q (q (q (w 0x15cc0188049007e 0x24e453b829e8853 0xfc22a8a59085a 0xa7e2b980310092) (w 0x121e36f82b50d9d 0x43214fc429053e 0x15c1a8801b01a6 0x40c1be84f10e96)) (q (w 0x10a414f81dd1286 0xc4024842d14b2 0x15e01f84550ae6 0x7562b981d506bd) (w 0xc450681030799 0x1e5214fc5730f9e 0x3b41ee435f856a 0xd7c09189b701d2))) (q (q (w 0xa7c1b3849b0db6 0x1154216805703aa 0xd7e0188049007e 0x160c561825d1295) (w 0x59418983030242 0xf7c1ad888f06e6 0x169407786290c22 0x1b9437086c90eba)) (q (w 0xf3601880490416 0x113c29e806d076d 0x75414f834312e2 0xfc22a842d00ae) (w 0xd9c1e680310092 0x10b402b81d5053e 0xc4024803f08aa 0x75414f848706be))))) (q (q (q (w 0xfc22a842d00ae 0x4da1a1c0310092 0x13c41b1862b005a 0x277c42682db0492) (w 0xe341be837502f6 0x7744a181030676 0x15c0ea829f0686 0xc40248573085a)) (q (w 0x118202bc03f08aa 0x4de17e8a4b108e 0x118403684750d59 0x4de11a82fd026e) (w 0x13d421c88ab0389 0x261c5f6417b83f2 0xd6c06f85730526 0x3224568832107fe))) (w 0x105a1a1c0310092 0x239c22880b718da 0xd7e29987ed12e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(2,1058469619772547207),(7,58830784421895),(9,6912860182),(10,8486502173637977514081),(12,15101321425),(14,16980386015),(15,114859537981668596111482906),(16,123710024900743),(17,1085496714558021798),(21,128655343083563),(23,16980385979),(24,1826968),(25,8389599330),(27,5131994377749018893908951772061841),(28,50579682598934),(31,15503982815),(32,264937304471315608136763785234),(36,123160269013145),(37,15503646766),(38,128650109009999),(39,16846266539),(40,950322),(41,37480648475195075696345126),(42,499765),(43,129207650476064),(45,8191286714466965872779),(47,8191291231262745960587),(49,139103321661585),(52,6510043165),(53,58827831943215),(56,1121525512382357679),(57,40685889912846),(63,1085468127255675049),(64,79724190720046),(66,1085463728604979335),(67,1612416773058781282),(71,1630361895557537869),(72,12215058583),(78,23220314123),(81,1558433506752323603),(82,563012083009577002),(83,188026622632015),(85,1612345298024603689),(86,1139543211910078497),(87,9335106470618532020431),(91,1053968769124950074),(92,1053968768856514614),(93,1523804),(94,1058448728984494237),(95,1139543212648317134),(96,136904701305001),(98,66526963695648),(108,66497856892333821558620298),(109,569520126145240954462455267481),(110,139104395567159),(112,9150666051479267237934),(114,11437526317883374034969),(122,10201784459),(123,14020088512500718198876),(124,9224214310052397531275),(125,432),(126,563016481458970653),(127,1058448727105191982),(129,581900131001117160564703223980),(130,13208922725544895512623),(132,14905446625006609326090),(138,12483526689),(140,837769589873180686),(141,136901681406118),(143,2454424125688328239786590503845894),(146,139104932995279),(147,75564800543959785588080774),(151,10552596058890377289760),(152,1139547610023338157),(153,13208413754460539248678),(155,886466022326388966941323288614),(157,508963386433069073),(158,15705161754),(160,104582635988231160192040986),(161,15234736249),(162,544997684231807032),(163,126457596141702),(164,188022998179855),(167,1080966177365033011),(174,10470228001),(175,10470162465),(176,9150621010532305518689),(177,132503030800430),(178,2147663886),(179,1585329197751664657),(181,66498779098929819039178891),(184,108203325476540737525309487),(185,23576673127319215200657418),(187,222104838832168),(189,3763572683083704647690),(194,13208413748962376736809),(195,8486398574354947539078),(197,128102769434758),(198,15054101468448446685217),(199,100616656707630),(200,8892371099300633370793),(201,23221329979),(202,132506050494497),(203,139103053250593),(204,72544220164528519129718957),(207,127005875183751),(208,8523413684433464967302),(209,69521425919072438211379367),(212,72846414644858892733243561),(213,96768433111086),(217,9335137998015349252265),(218,1693419988130136120),(219,16711606441),(220,1693419988130267224),(221,13208949747138566045766),(222,12322803387592446459918),(223,8892371075658583056529),(226,224306882355276),(229,2515296122368783587787465577086982),(230,7342497225311909192203862630547462),(234,72544220164528519196827821),(235,190217256558603),(236,1657386792527921232),(240,9298240006267967332491),(242,1288072925882269703),(247,9187564043223428407471),(248,1139534415682338973),(250,13893034119),(252,459420494211956768),(255,1504258905692782599),(257,1008903635055517729),(259,68727597793377),(260,8892389092256384262289),(266,1585320401323032608),(267,563016480049217562),(272,13356005721448725143631),(275,113809185431598),(279,8265073670418691309601),(280,4132304886632550826000),(287,6936696433976766726171),(289,999920627204333703),(290,7181402191),(291,794649),(296,30239925518358),(302,213311766110280),(305,123153691910252),(309,71031328720404924974973062),(311,1819518574713471015),(312,2007138),(313,927841588460568591),(314,6577430613),(316,1121528812326428718),(317,104576031436797493433745414),(321,12618054888207008849971),(323,8634008573885799587975),(326,1612345298024800329),(327,23221329946),(332,75263860361136889446744206),(334,563008782595235866),(335,71032730835097309370769580),(336,102815948431406),(337,8892344075503846113422),(338,3874072990348069928984),(343,111838994239001605540634651),(344,614091105900306089425726202024),(345,8486434621845811880075),(346,3959873568),(347,8892172917275381571719),(348,1657386792259289136),(350,3691249690),(361,132503030603822),(362,15503646895),(369,122059683495969),(370,56523960509000859153277068),(371,131953543487632),(372,1135011022429913265),(373,708171526165495961091894935574),(374,220457719136328),(376,136905372606641),(384,15033409629),(386,30830707804499984368852998),(388,13208413754460539248719),(389,563009333223833660),(391,720662262310920328),(392,5801321324425933384387613738401814),(394,891425031574052344718489354278),(396,4888575750432803563758522981294222),(397,76171551088751611135631530),(398,68726658187343),(399,70729023424472431063023751),(400,53332488683552),(401,37782695354573805538394118),(402,16710590519),(403,67706708546624698829725718),(408,67404514314024197549080710),(409,8892389111500119351435),(411,1630429522770616362),(413,9298240006267967332527),(415,12987070844371908952093),(417,614085967559532662605757554720),(418,606227),(420,61964384938171274156474513),(424,1058448728514551943),(425,5302206534),(427,127005875363863),(429,720918),(430,420),(431,75264266383167343219761249),(432,68007981018575742270840969),(433,1139544860908806325),(434,9224457507731615899821),(438,424),(439,6912933967),(440,573495),(441,2147663891),(444,100949475338874791158538254),(448,936862535503896711),(453,614091105900292574227858055366),(461,70729798237268071574225031),(462,12987070839973862440977),(463,753690),(466,1139547610023600335),(467,1135043461647253564),(468,5792966772361025167496),(472,4888645093211510583189242364878991),(473,8634076139426088837262),(474,10469777501),(476,58830784872486),(477,9298167919527609155616),(479,53332488618016),(480,32989308665882),(482,5111763977948954719381432126767249),(483,856755456955933901406236459014),(486,39881505382420858148614102291187187744),(488,43433863675930),(489,26391433527334),(490,8191178623677325320289),(493,1360118426701742121),(494,32040113239436337648648198),(498,8892335046861966901386),(503,1490967),(504,86446682424454196249616416),(506,12987052816778052313120),(513,98967926202513),(519,623996741465608851477984886816),(521,596754201993319784273983955086),(522,1013431426086076573),(523,753723),(524,6863013050370573410442),(528,5111721881337825933207185560600721),(529,463901001410535438),(530,8228085627022210334858),(531,1139513522344140947),(536,23220543499),(538,203421932863511),(539,1752090477739524102),(540,53331481591834),(541,1139548159443640499),(542,32989308600346),(543,71032915140390865211629706),(544,102266795687962),(545,139104932995150),(551,3959685134),(557,15033663521),(561,15101321294),(562,1878069771875737692),(564,3959685142),(565,436899747296002080),(567,1139540460647653546),(568,463901001343385614),(574,767614100285683728870908674075),(576,824253301084332179),(577,6752283042482849136774),(580,8389484623),(581,138548935073852),(582,2147721230),(583,33853944816855327812714540),(584,15033630753),(585,58830449360938),(587,932341891634405515),(588,1745010702),(590,8389402683),(591,8634112177562647789606),(594,3579064711049474424846),(595,481917599077490714),(596,138550948626493),(597,14020088509751939129436),(599,68723436609562),(600,463901001410535466),(602,481918149437284378),(604,59380809392170),(605,8120967190),(608,1058448728111824942),(612,8486344547104082747565),(616,8486340044054479568943),(618,10133700622),(619,10201727009),(621,9297996736011987845142),(622,72542412189929220768891024),(623,56826191963904516446953612),(624,58830852251686),(627,1558369180088270922),(628,157235464634379),(629,16846184635),(630,126451018448938),(631,1080967826297389200),(632,71032878246906568029356166),(633,8671005642625155195053),(634,459420493540491286),(641,57181517660198),(645,6752319075129433923726),(650,1013431975841890461),(651,13726043990879808274516),(653,1013431975841865881),(655,1810458),(656,1013430876330262673),(657,1139544860908806301),(660,1139543212648317130),(661,93469629595694),(662,123709823770784),(663,13872496542763753201720),(664,13892812833),(665,416),(666,753738),(667,136904768463029),(671,1414190210337841178),(677,1396146123604934675),(678,108208048171828164363640935),(679,8892371088853662294161),(680,1466484),(687,1058448727910498350),(689,1121528812259319953),(691,1139548161054572717),(700,8486322025807343861928),(703,123708950913169),(705,213856219643910),(706,8486502186836680622214),(710,222652312666118),(711,224851335921670),(714,3449143),(716,3514655),(717,3547451),(719,56825306493165181198278796),(720,999913480378474635),(721,3383583),(722,428),(724,1058442131310518414),(729,218256548134952),(732,28253552662),(736,1523739),(737,3547439),(739,17531416866987303042629638),(740,168780672630856),(742,3383643),(743,98967926169768),(744,3547447),(745,127006076756137),(747,3416379),(748,950370),(749,72845455256526777952116878),(750,13208332681418425950255),(755,3099395317538511470598),(759,222656742391880),(765,113261912113175),(769,1288072927291588630),(770,3514703),(771,10552672619530864033806),(772,3383639),(774,3449175),(775,606234),(776,3514711),(778,13356005721448725102666),(780,190773388075063),(782,3514715),(787,67103057766501668680491147),(798,3481959),(802,1010267275345448851108805279782),(803,3416427),(805,127005875159086),(807,8892389088408227872910),(810,200666509836360),(812,68725987016736),(814,68725986951200),(816,48380659286030),(818,203418040737842),(819,1085497266461343889),(823,205060126621702),(824,15238010518364467462232),(826,3449191),(828,72544219934816898037104779),(830,8486502187386772472008),(833,1139513522210095258),(834,127008760193063),(839,1998968),(845,8671005664617468125323),(864,131951865233435),(883,1117015865373171770),(895,1080977166776803345),(903,13651671607113933520946),(914,1360149213027319825),(915,9150621011627119288416),(917,8670969627573977489550),(918,123157785346075),(919,13872496542763753201761),(922,544999334170386520),(926,1630431723405295658),(931,116562259992721),(932,3547423),(935,100617059221639),(936,100617059246215),(938,1085491220153868441),(939,157234122645536),(940,12282380311),(941,157234122457102),(942,413),(943,8302034746099316695182),(944,623996742093032377856596467912),(945,1040445325121503367),(946,238053864243226),(947,88521223381088),(952,70730646949642641522131115),(953,132506252337312),(954,1139513522008596634),(955,71031291808897980798419078),(957,76473782584190414391574709),(959,1139548708125892746),(960,139103322103968),(961,139103322218696),(962,3481903),(963,9335137998015013806255),(966,157783677132838),(970,1117015865104736310),(975,16980361403),(979,16779059407),(980,3416411),(982,1135035759427666013),(983,130307833176253),(984,170427993702438),(986,132503030833198),(989,103916131229862),(991,126455515504777),(992,1040432130981970062),(993,1085494515534741673),(995,13208413754460270542886),(996,1053968771675086944),(997,100616656593031),(998,932347939015483531),(999,9224430507025914781835),(1000,134702658117778),(1002,102816619372691),(1003,138553498763357),(1006,8523395675534191108231),(1007,3449203),(1008,8634076139426088599690),(1012,1918659564040838266886),(1013,32340684347767820887670790),(1014,3416435),(1016,11142315338119445266446),(1017,8633913992245169733770),(1019,132505379938511),(1020,1126029114626760843),(1021,1126029114626662539),(1023,1139543212648317098),(1024,1139543212648267957),(1025,203416228290615),(1027,3481963),(1028,1139548160517701813),(1030,96218677321870),(1031,50579682574350),(1032,1085497268072218825),(1034,132506252443855),(1037,13577366650333239574576),(1045,15705358435),(1046,123709957972128),(1049,157232310468633),(1050,100617461899411),(1055,3099408829990284967942),(1058,1121528813870252208),(1061,9298244509318241820880),(1064,999913480378343563),(1067,1085494518957400233),(1068,1040455772629491847),(1069,1035925232752582790),(1072,157233854021661),(1080,69520909405732027682111622),(1082,157233854021658),(1083,56826413324833400894414988),(1084,13208413754460270772294),(1086,100617260572810),(1091,72844680538322124993282214),(1093,128658296438834),(1094,9298280541413661114535),(1095,2147696662),(1096,190221686227003),(1098,128658296061990),(1103,8265132239754171080737),(1104,8264934056631018258465),(1105,573462),(1106,8634076139976448901318),(1107,9298244509318241714380),(1110,1842129479904903178),(1111,3099408830539973672970),(1112,1630230),(1115,16913350862),(1116,8633913992795529773222),(1118,1062978719843836079),(1119,66526627708953),(1128,792729753094414482),(1129,12281339927),(1132,123708950945937),(1135,33853944816845430664527933),(1138,96768164479022),(1139,24832319586),(1140,16712081639),(1141,1035949973978701963),(1142,70729023460508926341406892),(1144,16711606438),(1145,190223900696605),(1147,1612347497450889295),(1148,23220690973),(1149,123709085573136),(1154,139103053611165),(1155,231462903005234),(1156,1035941176207073322),(1159,15772401851),(1161,1139513522277163178),(1164,1630361895557636173),(1167,127008761258150),(1168,9224214310052061986962),(1169,15436726343),(1171,190222692900923),(1172,1040455772025577647),(1173,76171182131347189529133243),(1174,9187564045425673248975),(1175,576949579732901759349121204358),(1176,203426362105954),(1179,22951804947),(1182,1121523315976560841),(1184,16712081609),(1187,15032655897),(1193,1139539913509134509),(1194,9224218816401273946282),(1197,842273746773524627),(1198,22952222745),(1199,544997684231667760),(1201,1139539913106366621),(1202,16980467934),(1203,16712081577),(1204,1058448728581857422),(1205,1085462629361762350),(1206,24832319715),(1208,16980582581),(1212,53332220182560),(1213,136904701436071),(1214,75566534713555744942579881),(1217,32039965665507386935296006),(1218,75566534713553545852207242),(1220,623994324019996187068288327850),(1222,23220420667),(1223,16711852213),(1224,139104932692168),(1227,623988277582909994478114914452),(1229,13577920662914648899632),(1232,1288072928097067030),(1235,136351656902713),(1236,157233854021646),(1238,1040455770481967273),(1239,9298244509318241714379),(1240,8670969628123868012742),(1246,842268247806033966),(1250,8633913992245639692430),(1251,1666456668979191958),(1252,113262181089312),(1255,16711917781),(1257,1058448728716075162),(1258,1116992771535577142),(1260,27179311110),(1261,1013431975909327005),(1262,13429788193594314203180),(1263,1126002723327918234),(1264,1085463728873414798),(1265,1058449279075868826),(1266,1085463729074946190),(1267,8486322025257252274310),(1268,932341341542989970),(1272,71032915230467257751773318),(1277,75566534731581140917411979),(1280,8597218666330316988586),(1282,1126003273486385299),(1285,96218677100583),(1287,134702389682322),(1288,9150670557827942441133),(1291,127005875363990),(1292,126456051843095),(1293,8892339564757392293904),(1295,69520097640890996886749318),(1296,31131758528153741401669642),(1298,9261351021170822717648),(1301,127008760782983),(1302,76171219020329538498928782),(1303,1121528813870399654),(1310,128657693171850),(1311,128108541304966),(1312,103916332572838),(1313,139103993340111),(1317,1504258905759932430),(1320,22951952439),(1321,15033565217),(1324,9224457533572756398253),(1325,12322934001327489499150),(1326,13824811023),(1327,56826413423925238221193362),(1328,842269349062525062),(1329,9224218816400871252138),(1335,9298244509318241452204),(1337,1040455772562309254),(1342,9335169526511208620205),(1350,8670987641421523443850),(1351,1130538211745202332),(1355,623994626140594960057253593254),(1361,9039909001650465210507),(1362,130303873360038),(1364,13577348635934797389872),(1368,1121528812594897041),(1369,13355929156955920621615),(1370,1121523315976298665),(1372,1558384023360995406),(1373,621516630368206037593225756806),(1375,1116994972370542650),(1377,23575750664013640577925126),(1378,1080981022584717456),(1379,1135035757279961163),(1383,102266863780006),(1384,16643792985),(1388,8634076139426289926282),(1390,8855364996965891448886),(1392,815239504021627016),(1393,12215058455),(1397,1612347497450889254),(1403,13356577678601401155626),(1406,67103057766501116172501018),(1407,9150666051479267508390),(1408,1612380483001057383),(1409,138550948364315),(1410,138554170392762),(1412,8671005664617467879563),(1415,10470252679),(1416,85772310077578),(1420,9335178533709792256157),(1423,842273747646120104),(1431,842273747377684630),(1436,188024608727062),(1438,16711819465),(1443,846779546565165203),(1445,127005875388591),(1446,1040434330542112918),(1454,203416832630834),(1459,12483526683),(1460,102264782405655),(1463,563012083009773610),(1465,1504258905692782639),(1466,170428060852262),(1469,222654258888719),(1470,114910240563337),(1475,96768432914478),(1476,76171551088751611135475757),(1477,102814874558598),(1480,102266863665299),(1482,1013431976177434769),(1485,213858702778378),(1488,132503232192687),(1491,1013431972687749265),(1492,1711436585662947388),(1493,9335178533706839466141),(1495,190222021648413),(1497,1139543212648267893),(1500,1288059732145324039),(1504,1085495068646301872),(1509,9298280541413661106343),(1512,14905478146905801613352),(1513,905307647808536721),(1514,936862535235256395),(1521,190230343270459),(1524,1013431976714248337),(1526,138544975380512),(1527,1135043453593067613),(1529,157242376847374),(1530,103916399558813),(1532,1288072927291637782),(1533,68727597703200),(1534,1085494517682217105),(1539,6494001589552519897103),(1542,932356183070220359),(1545,8228094636421025251474),(1546,134702389682331),(1547,761192459732680849),(1555,136900943093902),(1557,139100906021032),(1558,22952861784),(1561,188023401209878),(1564,1040455771018895529),(1566,1139547607406141606),(1567,1288072926284922897),(1568,752189108969980039),(1569,72845418363038630533013646),(1571,102266795638811),(1572,837753100084912186),(1575,6678442016945168629896),(1576,10200997911),(1579,815239504021627030),(1580,130304208887976),(1584,959354692097482902),(1587,203426361729079),(1590,1135035756072149085),(1595,842273747645841542),(1597,74962256293718160435437736),(1599,1360200340318011430),(1600,127005875372078),(1602,4787230567801684267853193982386351),(1604,102266863739049),(1606,623994324020014200917109104779),(1607,9187564043226247192749),(1608,9187564045425672847533),(1609,1139539912234213546),(1615,842273747377504394),(1616,16912425077),(1619,38484651982862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd623a8aeb18d9 0x1bbc0bf835f0685 0x15c01880491912 0x18742184343807e) (w 0x48c1afc5a502f6 0xfc1bec70d0dc2 0xe36216836700ae 0x11d42708bfb0e2d)) (q (w 0x1b41bd86070a02 0x2a940fd818113ca 0x12411a8a7d1422 0xfc2d285990062) (w 0x92c43e43b780ae 0x10a601886e316ba 0x1afc20b8bab18d9 0x24c457544878ae6))) (q (q (w 0x10a45d7848708a2 0x14cc3f685a50c3a 0x2b3c0c0835d0cea 0x125c02b83b702fa) (w 0x1242168343046a 0xe36376838d0062 0x88c102837b09fd 0x74611a81d106ca)) (q (w 0x259c29c8aa30011 0x2cbc07883e90dea 0x2cbc06f835b0062 0xc4024842d03ea) (w 0x1242b9842d03a2 0x3cc18841d18062 0x88e018804901be 0x2cbc4ad82b70661)))) (q (q (q (w 0xade01880490446 0x9b42e380b306e5 0xc0c5ae84310bb2 0x1fb415b81810772) (w 0x169429985990c3a 0x74438287030f92 0xfc140838d0552 0x9418f41d180ae)) (q (w 0x6a611c81a8856f 0x250445c84f910e1 0x2b444b381a50a7a 0x22c4f3805d00ae) (w 0xc0188049007e 0xf6211cc1d1085a 0x17411c8979181a 0x124001808b13ce))) (q (q (w 0x169430881d10062 0x43202ec42d007e 0x1b400480cb09aa 0x1244f3817f0076) (w 0x15c0f4803f0062 0x43406981748077 0x5fc15b801b021e 0x250411d803b0736)) (q (w 0x12456889670af2 0x10b401f81d10062 0xee02b805d03d2 0x1bc422888030231) (w 0x279c03680570db6 0xd6c50c85330fda 0x7a401f81d10076 0xc4024805700ba))))) (q (q (q (q (w 0x20241ba84fa8233 0x6041c0834106aa 0x6a408c839b02fe 0x25e450c83ff0712) (w 0x17401d835b0642 0x15cc1ae8675085a 0x15c01f80310092 0x138437e403b83a2)) (q (w 0x19d42d28605026e 0x17ec0b2405d86ba 0x604112806d1496 0x169430286ef00ba) (w 0x13fc1c484fd08ea 0x5e411a80db03f6 0x15c01880490076 0x286202ec1d1007e))) (q (q (w 0x31b426d89c51602 0xffc2b6805d06f6 0x13fc23a8389077e 0x36c0fd81f709fa) (w 0xec33a8179046a 0xc4024857306ba 0xee0e88057007e 0x1f2429987ed1005)) (q (w 0xfc01d86df0d9e 0xa6201dc1d100ae 0x54c0b2811300da 0x132202ec5a50b32) (w 0x286427a40db846a 0x10c413385c68233 0x3b4369817f16ba 0x259c02e80ef01d2)))) (q (q (q (w 0xaa401880490dea 0x14cc3f685a50c3a 0x9ec369413787d2 0x18743088a5101d2) (w 0xc841ec82fb0606 0x46409b817586b6 0x12406d842d06ce 0x184401d81d10062)) (q (w 0x1bb402b803f0b4a 0x3a407684368077 0xf5c234413784ba 0x6042818461016e) (w 0x2b4429e8acf08ea 0xd9c1be835d0cea 0x5f401f8057085a 0x114413840b78686))) (q (q (w 0x15cc5f787170ace 0x9bc099417987fe 0x17bc37981450e6a 0x1bc42288275051a) (w 0x25e41a5835d0cea 0x143c2a841458642 0x5e40d4c5390526 0xd6c19080df028a)) (q (w 0xdf41a181eb016e 0x15c01d842d06ce 0x6dc02e40b7807e 0x37c1ad83e90dea) (w 0x5e60188049165e 0xb7c028824b1825 0x14e43ea888d0a1e 0xc41f486f511e2)))))) (q (q (q (q (q (w 0x6a437a41b782fa 0xd6c06f81f9028a 0x2dc0bc81eb036e 0xfc01d842d06ce) (w 0x234c5ae40b780ae 0x14cc3f686df08d2 0x5e61118296828b 0x60424f85390e4d)) (q (w 0x1764125850f02f2 0x1c1c3e4814516ba 0x166405b87050e06 0xec29987ed0b4a) (w 0x1c3a05bc057007e 0x51629987ed029e 0xf3420b813708d1 0xd9c2d2861d0de2))) (q (q (w 0x15c01d80b7085a 0xe644bc4137807e 0xec0a2813707ce 0xee05b8057007e) (w 0x1b3c3e488030dbd 0xfc29987ed0076 0x309a01dc0b700ae 0x3bc4d4805d00da)) (q (w 0x239a02ec5a50b32 0x12437a805d0172 0xfa429987ed0062 0xfc05b80570076) (w 0x10b41b3811902ea 0x15c01f85a50c22 0x75201dc6ed016e 0x15cc216829f14b2)))) (q (q (q (w 0xfc22a80310092 0xc6400381e880af 0xc44f083af1886 0x2de1f4868e80bb) (w 0x143c05b875906b5 0x2d7422885d90496 0x1fb402b86f10dde 0x1bd205bc03f0a66)) (q (w 0xa440c085390266 0x15c382803f0e06 0xf9209bc0b70e0e 0x8ec621805d0f9a) (w 0x1764125850f026e 0x294c216808916ba 0x56c018804908b6 0x1f2438287030076))) (q (q (w 0x14cc3f680b700ae 0x15e01f835d0cea 0x1b2c37a83e914a1 0x1b6c038810280bb) (w 0x2242d4805d18ce 0xc40248a53085a 0xec02b86cb08aa 0x14cc3f685a50c22)) (q (w 0x163c0c64049807e 0xa0c1818a510862 0x1b2c3778b5d04aa 0xec02486f100ae) (w 0x1fb42d2861d0c22 0xee376803f0a66 0x29cc4e380df05d5 0x166421580210336))))) (q (q (q (q (w 0xec29987ed0b4a 0x1adc16e826a807f 0x37c2e0848d169a 0xf445fc807d0226) (w 0x166401f86c70042 0xfe01d84630b4a 0xca425e81df0849 0xbf42b98a5906a6)) (q (w 0x2c7c3fc89d28093 0x10ac2b98a8d12fa 0x15c02486ee80af 0xfc22a857314b2) (w 0xec21586eb0076 0xc5c1e5883e8093 0x3b4525836f00a2 0x2c4149824b16e6))) (q (q (w 0xf445fc807d01be 0x169430285990dde 0x1bac02486c7007e 0x1062024c03b0856) (w 0x262419d819903be 0x146215801d0062 0xa4c2e081e118ed 0x16641e88bf901be)) (q (w 0x118c02886c70b4a 0x7401f84550092 0x1bc2010c03b0042 0x8400e86f70912) (w 0x2fca010c03b08c6 0x1d5c374403f80fa 0x122436940498db2 0x21d409785c080a3)))) (q (q (q (w 0x118c01f86c70d96 0xec01085a50b32 0xec00e86f6807f 0xdac0b684e680af) (w 0x218424488a30d7e 0x3bc30e80190062 0x1442d285991352 0x8401d8463007e)) (q (w 0x147c226402180ae 0xc60ad88a30296 0xfdc2058409115d 0x27417f82f90646) (w 0x166400c80a30062 0x11642d2861d0c22 0xec00e80210dee 0x1bbc17e8030803b))) (q (q (w 0xec00c8021003a 0x6601d842b0dd6 0x311c0bd81d7089d 0x169430e86cf0d92) (w 0x3bc1938874803b 0x762d28599003a 0x13ca010c23509fd 0x1e344d440318466)) (q (w 0xefc1b483fa8077 0x16640aa86ed076a 0x116c29985a50f52 0xd5c447403f96ce) (w 0x2c64404817e80af 0x132c0d9851f00bb 0x14fc24740718a82 0x1c437b82630066))))))) (q (q (q (q (q (q (w 0x249c1fe86f10656 0x116436d86f50246 0x1ea42eb803f09ca 0x2ecc37b403f8a66) (w 0x18dc22980330bb2 0x3b41ff86f10b1e 0x26844c68927013a 0x116436d86f50146)) (q (w 0x18442cc85330f52 0xfe01f86c70b4a 0x3142038c01912c9 0x285c36589c900c6) (w 0x11a41e880df0d8e 0x1b6c091803f06ce 0x12a43b3844a816f 0x27242208c51077a))) (q (q (w 0x37c3638a170d96 0x48c05b846907a2 0xfc21783670db6 0xef422540b78032) (w 0xfc05b815b032a 0x260c1fe403f8032 0x1d403c839f01d2 0x1694234844f0c3a)) (q (w 0x1e0c22240b78246 0x1baa081c3ab1022 0x2054373412f807e 0x2d9c09183d9120a) (w 0xbdc2d280570c22 0x4de0cd8929123e 0xca40bd8a1b0705 0x1b403a806f07fa)))) (q (q (q (w 0x1164299844f0f52 0x51636d80190246 0x4bc09b86c7007e 0xa8a09bc07108ae) (w 0x1ea403683fd0652 0x1b6c0918533089e 0x4de00c812f026e 0x132c37581030039)) (q (w 0x6409b803f08b2 0x52e22c801c8207 0x1bac0a583ab015d 0x2be01f81370206) (w 0xc5c1a683f311bd 0x197432c82071752 0x1b1c05b86da8207 0x2de01f849b05aa))) (q (q (w 0x2c0c39686e70cb1 0x1b1a09bc0570246 0x4bc01f8137028a 0x2dc2a387a7015e) (w 0x2afa05bc0af025e 0x29443ab86b50a36 0x7402486cb11f2 0x1ea42cc86110dd6)) (q (w 0x2bc05b85330b4a 0x7600c803f08b2 0xe243068c2d06fd 0x1cc25285a70652) (w 0x12600c81230eb6 0x1ce00c8afd0709 0x176265854100b9 0xb44627809701b1))))) (q (q (q (q (w 0x20c25a80f1006e 0xfa43788073045e 0x124405686ed00ba 0x1f740ad878117fa) (w 0x1b6c2a786c7075e 0xa9201bc0190dea 0x166c0da81b9003e 0x187c339867b049e)) (q (w 0xfa41fc8671042e 0x14444a386ed080a 0xffc45f401f8032 0x7c3aa84490d52) (w 0x1b6c37a80370dee 0x6541d7815b0b82 0xfc37582e30502 0x329a00fc019003a))) (q (q (w 0xe0c1bf806d05ee 0x1bd430c83fd0652 0x1bac1d785c10db6 0x1b2c0778195007e) (w 0x7600c801d003e 0x22411d85db0789 0x15c363401f875e 0x1d40bd403787a2)) (q (w 0x116422780570d8e 0x15d201fc12306ce 0x5bc29040578032 0x1b4227405d8836) (w 0x1b4147838280e7 0x48c2d2844f0c3a 0xf8c18240838032 0xd6c0ac83130022)))) (q (q (q (w 0x3ec3a486031146 0x169430e83fd068e 0xdc1f74097873e 0x1b6c2e086eb08d2) (w 0xfc1b3814a806f 0xdc01fc6db0dda 0x20c03788fa815f 0x20e36d804b089e)) (q (w 0x2bc04182b50d95 0x6f201bc6db006e 0x2be1c781490802 0x114c1c982750379) (w 0x16342d7863502d2 0x1f44d080ed0002 0x1d2405180af013a 0x1814308861d01f6))) (q (q (w 0x79408f40018b4a 0x402586cb01de 0x184430e80a312ba 0x3ec2d280bb0e92) (w 0x1164375813d0936 0x45409a86db0b82 0x2641874001806e 0xbdc1c3837f045e)) (q (w 0x1bb40fa83e907b2 0x640ad86f514a6 0xff435483290a5a 0x184430e80e307fe) (w 0x12c2d280970176 0x4540ad85c108b2 0x743798001006e 0x12ec37640978dea)))))) (q (q (q (q (q (w 0x1e0425786f68133 0x25c36580ef0132 0x1bcc01b815b0002 0x742e086db0dea) (w 0x3d43dd84de8003 0x285c201805900c2 0x66c11287f30f82 0x2e44004401d8112)) (q (w 0xb4425a40378336 0x146c29084d680b3 0x72a04bc01902b6 0x3424984a3068a) (w 0x22441a78469089e 0x3a41ee40998946 0xca41a28ac2813b 0x82c3f08387007a))) (q (q (w 0xf600c806d06ce 0x40a057c7f30d8d 0x1d5205bc75d0cf6 0x2f8c2b641038032) (w 0x14a419485410996 0xb442e0843c823f 0x11543ff81c1023e 0x42d2861d0db6)) (q (w 0x1b6c2e0853e823f 0x2cc1278040825f 0x1432020c88f0782 0x1bbc36d84b90556) (w 0x1bc4415835d0fbe 0x27741f98654826f 0xefc190808f062e 0xffc138856e811f)))) (q (q (q (w 0x4dc25f81f3011e 0x191c37b84e505a2 0x4de378882b0a66 0x223c00a80df0e9d) (w 0x2acc36385c10882 0x20ac29986470db6 0x72a0a2c0190de2 0xf040aa800d04ae)) (q (w 0x24642e0888f087a 0x4dc0a2812f011e 0x166427286f50db6 0x191c07d859b0b4a) (w 0x1bc4000882b0a66 0x1baa047c6f7023e 0x55403682a3009a 0x128c25c8329055a))) (q (q (w 0x191c2d285990dde 0x64378882b0a66 0x12841518336809b 0x55403680990652) (w 0x139436d804d0b82 0x191c2d2861d0b32 0x1bc4000882b0a66 0x23c37686f7023e)) (q (w 0x282c270404d8032 0x1b1c0e0806d08f6 0x12d421e81550082 0x47c378804d0b82) (w 0x1bd436d85a50b32 0x10637b80010dde 0x248c00c80730709 0xe2400086db05ee))))) (q (q (q (q (w 0x5540368c06809b 0x60411485a50b32 0x76402687c70b82 0x1bd437984771552) (w 0x19d43ae865b0dde 0x136000804106ba 0x12fc37b851f0ad9 0x10f40e084b6811f)) (q (w 0x12fc2e0808f05a2 0x1b6c22a8541009a 0xe1a026c0010dee 0x6403684ed0652) (w 0x7040e3852a811f 0x1b417b8923011e 0x16942cc85c102aa 0x19d423b845f0302))) (q (q (w 0x1b6c377882b06ba 0x13441581bb0de2 0x104379835d0cea 0x2da020c0010dea) (w 0x126c37a80410a22 0x20cc354404d89ca 0x1b6c47986b70eaa 0x642d285990c3a)) (q (w 0x10402686ed0b82 0x1d74339872e809b 0x144400086ef0de6 0x2722047c6f50082) (w 0x42c08783610a2a 0x1b6c47986b70ece 0x37c2d286ed0c3a 0x4043548019111e)))) (q (q (q (w 0x14bc04785c1111e 0x1bbc02686f30e6a 0x19cc37a80410a22 0x2c12026c0010eba) (w 0x10402680190a92 0x1aa408186b68083 0x23e14386c6809b 0x28b400c87610545)) (q (w 0x199a04cc0190756 0x3b41e340b78476 0xdbc17e80a31866 0x187430886050b32) (w 0xbb431240a38b4a 0x7d40b041018822 0x16e2085c0190dda 0x42c365811f81de))) (q (q (w 0x1bbc1ae80a30dd6 0x1bd437683e90002 0x1bbc05186f4825f 0x6ea09bc0010dd6) (w 0xffc04b41459056 0x4bc08ac1150176 0x2ee2020c041026e 0x16a4285407b80f6)) (q (w 0x4de02784fe825f 0x1694302837902c9 0x6840128c408297 0x6428d402588e6) (w 0x5662c685e0829f 0x641d780890825 0x95412687ea8113 0x594145807902d3)))))))) (q (q (q (q (q (q (q (w 0x4220bac35d0b2a 0x108c02281ed0b1a 0x39c075815108e2 0x5540238a5a808b) (w 0xe74372404780ee 0x1b6203bc6950dd2 0x6422241098cba 0x5ee00c838482f3)) (q (w 0xe1a0c6c019088d 0x641c141998032 0x6ce00c86268343 0x19f20dac01910a1) (w 0x6441641b78032 0x6ee00c879e8373 0x22920dec0191361 0x644ed41cb8032))) (q (q (w 0x75600c890e83a3 0x2b620ebc0191459 0x6449741d98032 0x79600c858483c3) (w 0x1caa0f4c0190fb9 0x645f441eb8032 0x7de00c844a83e7 0x32120fdc01913f5)) (q (w 0x6400a42078032 0x85e00c838a802b 0x582111c0191919 0x6434d41618032) (w 0x8ce00c85a0844b 0xcca11ac0191611 0x643b842398032 0x98e00c87e08477)))) (q (q (q (w 0x16a137c0191729 0x64475405b8032 0x68e00c81a284eb 0x90a13dc019174d) (w 0x6402f42438032 0xa0e00c82b080bf 0xa8a143c0190765 0x641ea428d8032)) (q (w 0x65600c8194852f 0x7c214cc0190ebd 0x53c35b40198032 0x77e0ef86c683e3) (w 0x1b1a0eec1dd0d8d 0x674363408d811a 0x78e10581e2833b 0x9020f3c20b03cd))) (q (q (w 0x76c36342418416 0x66e0cd86c683b7 0x24a10fc21f0d8d 0x22c36340938416) (w 0x87610e86c68117 0x1b1a11bc2370d8d 0x74c363421b8436 0xa7e3e686c683a7)) (q (w 0x1b1a0d9c1b30d8d 0x279c36342a3901a 0xaae1058984854b 0x1b1a156c20b143d) (w 0x298c36340f981f2 0xad654b86c68563 0x1b1a15bc8d10d8d 0x278436342d5951a))))) (q (q (q (q (w 0xb8e3e086c685bf 0x1b1a0f0c1e10d8d 0x81c36342eb98f6 0x1fe03f86c6840f) (w 0x1b1a111c2230d8d 0x8943634127824e 0xbb63bb86c6844b 0x1efa17cc20b10b5)) (q (w 0x2ad436342fb8416 0xc1632786c685ff 0x8ea187ca010d8d 0x327c363423b8416) (w 0xc5e4f186c68623 0x1b1a18cc9d30d8d 0x1e1c363431f917a 0xc8e3e786c68643))) (q (q (w 0x1b1a193c5790d8d 0x1d8c363432b8f86 0x16e02d86c68663 0x1b1a199c9690d8d) (w 0x2d2c363433791da 0xd2e44386c68687 0x1b1a0d1c20b0345 0x27a4363434d93e2)) (q (w 0xd5633c86c6869f 0x1b1a1abcba10d8d 0x644363435b935a 0xd863a886c68323) (w 0x1b1a159c2b30d8d 0xd44363433b8676 0x8e01186c686a3 0x1b1a14bc2970d8d)))) (q (q (q (w 0x2164363436594c2 0x36e06d86c686d7 0x1b1a1b7c43f0d8d 0x13c43634373892e) (w 0xde626e86c686eb 0x1b1a0f7c1ef0d8d 0x80c36340218042 0x21604286c68407)) (q (w 0x1b1a002c0050d8d 0x4bc36340898112 0xdee64486c6825f 0x1b1a01ec03d0d8d) (w 0xc43634037806e 0x7e00f86c68063 0x1b1a05bc0b70d8d 0x82c012401d803a))) (q (q (w 0x82e2428990804b 0x179a1bec54700ad 0x65c0c6437f87da 0x12ba00cc15b0032) (w 0x1c436d86f70246 0x5be0b7827a8703 0x25e0ad8415012d 0x13fa009c0ef0025)) (q (w 0x13341d08339040e 0x6661948198840f 0xf7c1fb806d05ee 0x1d2430485cd02ae) (w 0xc2a19cc6310c52 0x12f425b8329097e 0x22616980888617 0x1dca1c1c02d15c1)))))) (q (q (q (q (q (w 0xfa40fc438582b6 0x14f20fcc6f50dda 0x25c298420b8416 0xe04483835c870f) (w 0x1bc2129c6db04a6 0x1bdc37986eb0442 0xc9400042218dde 0x1bb2000c2530db6)) (q (w 0xc1c17a42538e5e 0x1bd4650888a860f 0x9e409b8326864b 0x9e61de81f6826f) (w 0x1bda193c0010d95 0x31221c0c6db093a 0x1964113812f106a 0x7d437480770012))) (q (q (w 0x1de3ae862900e2 0x1dc039819303c9 0x88c0fa85330f52 0x1de376832700e2) (w 0x1004218866f0a2d 0xd743ef841701d2 0x11a4227800d08d2 0x1b6c37886ed1056)) (q (w 0x169430e85490a4e 0xff20c9c0770082 0x1f7c2d2861d055e 0x88e299864706ba) (w 0x1de03b819306f9 0x1bc437b882b0c29 0xe0437641938de6 0xcde1b98336855f)))) (q (q (q (w 0xc9c0cd8c3d0081 0x77c01b437380ee 0x22c01b438185c6 0x7d41c0c381006f) (w 0x44203bc077064e 0x1d1c06b809f0142 0x8cc07a85cf06f2 0xb8c05788e503a6)) (q (w 0x27e0cd837b0c96 0x1de1b9807706f9 0x241138835025d 0x8940fa8a530922) (w 0x403b86cb0143 0x7941948222815f 0x294c377822708a2 0x2bc06bc6f103ea))) (q (q (w 0x403b86cb0db6 0x7d41a68490815f 0x294c00e845a81eb 0x436580f502b6) (w 0x14f200ec077015e 0x140f284b303c2 0x104193801d00ae 0x2da40a786b480ef)) (q (w 0x1b40398165091a 0x741c3801d00ee 0x1dfc098833680e7 0x5ec0d081470f4e) (w 0x744b883a502fe 0x1cc2a38073011e 0x1de00e87a706f6 0x59435a816d16d1))))) (q (q (q (q (w 0x742278781091a 0xc9c020807700da 0x1cc00e87a70a8e 0x98c0ec830c80e7) (w 0x741c3807280ef 0x74002838080e7 0x27a002c073064e 0xc9c002808f006e)) (q (w 0x263c17a400580e6 0x7610383051282 0xde193800506f6 0xce406f810d16d1) (w 0x1fdc5be821501a2 0x120462440738712 0xca4256846b0042 0x1c4374840500ae))) (q (q (w 0x844a081b68043 0x244078b6700e6 0x101401b806d0116 0x1c40fa86df0dd2) (w 0xc9c002804106f6 0x62c066810c8043 0x20d4078853d0a4a 0x101400486b10a72)) (q (w 0x48c024880f07d6 0x89c036807103ea 0x1041bd801d0116 0x1bb40108005064e) (w 0x20544e782f4803b 0x104103801d1282 0x494002401d800a 0x7402b85470082)))) (q (q (q (w 0x115c3da8c90803b 0xdec010ca2f02fe 0x66c002804103de 0x28200ec327003a) (w 0xe1c06b4037870a 0x1b2c00280370db6 0x8200ec001003a 0xdec00e819b03de)) (q (w 0x436580050082 0x760ad8780800b 0x223c227800d0139 0x126c1b385c10dda) (w 0xffc29a400d8db6 0xe9415581790652 0x104006854103f6 0x1ada010c00508aa))) (q (q (w 0x1ea4479869711b2 0x1bdc227853300de 0x3401086db000a 0xde04183268043) (w 0xbd2006c021001a 0xd40c38747037a 0x3c41d480c918c2 0x56c0fa82350012)) (q (w 0xd62488a5308b6 0xe8c02f896303c5 0x14105841f1926 0x294c01a82af0082) (w 0x454006832708b6 0x1e40ac400d801a 0xcd4261825705ae 0x129c0358069089e))))))) (q (q (q (q (q (q (w 0x170424984b9096a 0x1bc401586ed1056 0x3436d86f30dde 0xd61578549000a) (w 0x84c5bd822d02ed 0xd2024ca210fe2 0x54427a4035807e 0x5ec02f8306807f)) (q (w 0x3a402440698e8e 0x223c03585c30986 0x170419a80fb0972 0x1bc436d84ed0dde) (w 0xdc002800d0056 0x86201ac6f3006a 0x177c03a85b30306 0x95c12782d70092))) (q (q (w 0x170c2e084a7096a 0x12e4261854901f6 0x4d43778005038e 0x3436d86f10a62) (w 0x36201bc0350de6 0x19c02f812300b2 0x24f410589050746 0x56c0028041006e)) (q (w 0x1bc436d8a530a62 0xabc01a800d08ae 0x3601a8531012e 0xd61578041024a) (w 0x90201bc9af0341 0x1b414640498136 0x13b42e0832902aa 0x166400286f10056)))) (q (q (q (w 0x8400680350b4a 0xa34024818c8043 0x26bc42584571872 0x323c4968845024a) (w 0x14193802108fe 0x3401a83ab0082 0x1408a8034800b 0x3617b817a800b)) (q (w 0x1baa010c071055d 0xae0028a5d0296 0x14e4149854d0fa1 0x1042e0888f01be) (w 0x12c377835d0cea 0x1bcc376802b0de2 0x1a7a010c021064e 0x7cc354402b987e))) (q (q (w 0x170405d883307fe 0x272407d87490042 0x29c1494021800a 0x2040ef852b1796) (w 0x223201ac0710dde 0xd40048b91106a 0x169430886eb00e2 0x1b2c0208361000a)) (q (w 0xd601084910002 0x2e4423a87d10a75 0x11440c0845d0522 0xbf401a86f10772) (w 0x1bbc1b6863d0dd6 0x43658041000a 0x1b2c05382ac806b 0x184400286eb0002))))) (q (q (q (q (w 0x1342024c6ef0b4a 0x3cc01687cb189e 0x12e00086cb02b6 0x2e4407882fb0751) (w 0x124422d804b0092 0xd401080010d96 0x7cc1e7826e806b 0x12613d815d0a72)) (q (w 0x84020815b006a 0x2cf40dc82f4806b 0x1452981f7158a 0x12e010804102b6) (w 0x3c4004835508ad 0xd845398203046e 0x140cd8c810c96 0x1b2c248804b006a))) (q (q (w 0x99202cc0010042 0x1b2c0ad829318ae 0x1baa02fc0010042 0x37c36d80051342) (w 0x16942cc845b00be 0x17e01080590922 0x265c1ac82e90151 0x30c17a80650b3e)) (q (w 0x31841498bd302fe 0x3c406488350126 0x14038805f000e 0x67c02c845b02b6) (w 0x124402580350ba6 0x17e00080210d96 0x92c030823f094d 0xa445c880d30012)))) (q (q (q (w 0x31fc0c08a41159e 0x67c02f86f1038e 0x116c025803502b6 0x436584910db6) (w 0x141b6878500b2 0x56c02580490042 0x212010c0210082 0x46a01ac015052e)) (q (w 0x14f423a84610302 0x1bbc491836d0c7a 0x600280010d96 0x102002c4d50529) (w 0x23a401040018002 0x312000c0410002 0x1c5c37e869f0722 0x10659c86a88043))) (q (q (w 0x1c7a024c2a90001 0x12e38d871116de 0x202cc25b0001 0xb6c000405f84be) (w 0x1ae16c800080cb 0x2039c5450001 0xb04000408183ba 0x21609580008107)) (q (w 0x2047c2c30001 0xb1c00040938252 0x27616580008137 0x204fc2cd0001) (w 0x150c00040a18592 0x2a61708000814f 0x2057c2cf0001 0x1240e740bb858a)))))) (q (q (q (q (q (w 0x31602482588187 0x2066c2bb0001 0x76c00040d18542 0x35e15f800081a7) (w 0x206cc2610001 0x1f5400040f385ba 0x43614f800081eb 0x2088c1bb0001)) (q (w 0x2814000411583aa 0x48e49580008237 0x207cc0f90001 0xad400041298562) (w 0x4be52f80008257 0x2098c2d50001 0x256c00041478abe 0x56658f80008297))) (q (q (w 0x20c1c6830001 0x30ac0004187968e 0x67e4de80008317 0x20dcc2090001) (w 0x49c00041bb9716 0x6f61768000824f 0x20e3c3110001 0xc5c00041cf92aa)) (q (w 0x75618c800083a7 0x20ecc46f0001 0xc7c00041db97ea 0x77e190800083bb) (w 0x20f1c4c10001 0x254c00041e5913e 0x7ce199800083df 0x20fbc34b0001)))) (q (q (q (w 0x244c00042039242 0xbe0178000840f 0x2104c5230001 0x1242e3420b8566) (w 0x85619d80008427 0x210cc3510001 0xd94000422393be 0x36e06d8000844b)) (q (w 0x2119c36f0001 0x13ac000423598ee 0x9061ba8000847f 0x207fc0ff0001) (w 0x2f4000424f84d6 0x95e2138000817b 0x20e6c0490399 0xb9400042598eea))) (q (q (w 0x97e1b1800084b7 0x112000c8770001 0xa8c0bf40458092 0x2cc05c850c8093) (w 0x1d9407d40b381ce 0x63e0c788f084c3 0x141a132cbcb11e1 0x9ae05c86d913aa)) (q (w 0x1b62137c16302fd 0x88213dc6d116de 0x422146c36d100e 0x23c02b410995ba) (w 0x1cc3fc8130811f 0x1b445882628523 0x3ec3a480ef1352 0x10e40e28166852b))))) (q (q (q (q (w 0x3b436a8ac30b1e 0x21d40aa804301d2 0x3ec3a4860f02a6 0x4c2074c75d0c52) (w 0x172207cc29101f2 0xf8413680c5065a 0x2d7430a850707ce 0x1b4c05c86d90776)) (q (w 0x46414a811d0daa 0x201c105836701d2 0x8541ae87df06da 0x6ea05cc11108aa) (w 0x732062cb110432 0x1144023807b068a 0x1c4c38c8701158e 0x1d2422a82150e3a))) (q (q (w 0x201c2d2860501f6 0xda40b9404786da 0x47409083f707be 0x1bfc0a080ef1352) (w 0x1874023865d080a 0x169408487490c22 0x2e422a821501f6 0xe0c02440478222)) (q (w 0xc404082270482 0x1ee00986ea8063 0x124422d8a530062 0x11c365815b0dde) (w 0xb4013810e8063 0x82c113807704c6 0x124452980130dd6 0x56c36580310dde)))) (q (q (q (w 0x3e2009c6ed008e 0x29ba013c07308aa 0xda016c0db061e 0x5940368263010e) (w 0x1bdc32e80ef0712 0xdb431e86ef1056 0x4c08a81110416 0x22452986ed0d96)) (q (w 0xc7437840138026 0xc637b86eb1056 0x4c365807b0ddd 0x11e0fa81608027) (w 0x11c098800302c1 0x123403681e28007 0x11e22a82150316 0x77c38587d70615))) (q (q (w 0x116c35d82d1008e 0x6f411a81bb0136 0x1cc00981f50646 0x3fa023c4550102) (w 0x11c09882910ff6 0x1cc00984550006 0x11e08580128007 0x1bbc37583090de9)) (q (w 0xdb431e86f30de2 0x160c12e824480f7 0xcbc27483f5068a 0x3ec3a480210dd6) (w 0xd4005875d0c52 0x1bd401a8a53002a 0x11c001801300f6 0x1c2405186f88007))))))))) (q (q (q (q (q (q (q (q (w 0xe02380030e06 0xf2005c1150de1 0xee40b282f7001e 0x23c4149818101be) (w 0x254113819f02b2 0xe7434b4021831e 0x843ae86290dee 0x78429b40218222)) (q (w 0x564069805b0176 0x89c0cf817f00ee 0x1bca01ac1f5031e 0x1bbc00581150042) (w 0x86113819e8017 0x2e1a01ec03514a5 0xb4c11380b7009e 0x68419483f6808f))) (q (q (w 0xefc1c485a50c3a 0x59411a8758809f 0x7d4027806d0116 0x16e10f88f0809f) (w 0xf40888c6d009d 0x13e0098003022a 0x114401b808702f5 0x11441388538806f)) (q (w 0x10c40a888ac80f7 0xe5c27a839f038a 0x1a7420286590cba 0x1d2430e807b0e26) (w 0x4441b380fb0b4a 0x13c0058057008e 0x4c0018115007a 0x7fc0e640038dda)))) (q (q (q (w 0xd4a005c32f08a2 0x1bbc37582fd065e 0xe08a80030de2 0x2f02009c407073d) (w 0x290c10a8357061e 0x1cc04080270446 0x29c3d3403d88aa 0xbdc0a240478006)) (q (w 0x12c1b6863d050e 0x3142025c1c10de2 0x1b40ab848d03e2 0x1664378827b0096) (w 0x70400186f30b4a 0x12e001803d0222 0x4aa027cae307bd 0x23410f821d147e))) (q (q (w 0x12c1d58099042e 0x4440688003007a 0x1ee0e0873c8097 0xf4025836d100e) (w 0x92c192404b8006 0xb44044c0bb010f 0xf4025802f074e 0x212c40a408d8006)) (q (w 0x58c01883ab0506 0x12c0468111005a 0x2fca018c003007a 0x1b5201ec5a50b32) (w 0xc2025c6d304f6 0x174124408d811e 0x90415181f3161e 0x98c014852a80bb))))) (q (q (q (q (w 0x984014c20b054a 0x2340188113022a 0x28e01780028133 0x28c04c80270519) (w 0x6940818b0e816f 0x2e1c139816318a2 0x55403682df0a56 0x16640898003111e)) (q (w 0x23404c80b70b4a 0x106c10440318062 0x46c04d812d182a 0x26643a86ca811b) (w 0x5e00b801b028d 0x6e2d285990131 0x5fc083823709ad 0x56c035813901e6))) (q (q (w 0xf7c17b82628133 0x1bbc5b786f68137 0x1dcc0e086f10de6 0xc408a801d02b6) (w 0x53c26b401d8006 0x74014822702be 0x7608a80030062 0x2de0ad82790329)) (q (w 0x7408a81110519 0x760018031016e 0x5e2018c06d0079 0x74c05cc3770aca) (w 0x2e404640db81fe 0xcf426980db00ba 0x12f40ee8027042a 0x115400180730102)))) (q (q (q (w 0x3bc036809a80bb 0x1694308804b007a 0x17402381c10416 0x11c0188028808f) (w 0x191c110402980ba 0x17429980290146 0x11e089801a8053 0x2aec0db82430681)) (q (w 0x1e9c1d58941102a 0xc00e820b0097 0xb202ec1150052 0xb6013807b05e2) (w 0x11d41f888f70055 0x74429e82d31572 0x191c4a0802d026e 0xdb431e85a50b32))) (q (q (w 0x6c0a885330f52 0xa40888027007a 0x15c02e8003003a 0x1b1425586be8037) (w 0xe1c00d401d8d82 0x6411040298006 0x9c05b836d100e 0x6e001801b0052)) (q (w 0xe7c1fe832f0f59 0x1adc14e86f6804f 0x49a014c6f10dd6 0xe9a015c0a70152) (w 0x37c0a5402d85a2 0x1dc036821f02ae 0x16942cc80d3044a 0x22400d81f5022a)))))) (q (q (q (q (q (w 0x6c0fa802b005a 0x1e9c001402b822a 0x12340368076807b 0x1adc08a81f501a6) (w 0x2ea015c01b0056 0x21c016c0a7005a 0x45401e80a70056 0x34c02d80768057)) (q (w 0x71a01ec01b03ea 0x1dc036815701be 0x4542d2859903ea 0x13bc086405b8036) (w 0xf40c780bb00b6 0x6c0158115006a 0x3645e5834e806b 0xac088803d006a))) (q (q (w 0xc1c3801b022a 0x28fc10e85008057 0x6c0fa80d300ee 0xd600183ab042e) (w 0x5640578a251029 0x1fc14185010f6a 0xc1d5801b006a 0xf60258002806b)) (q (w 0xf404581d70365 0xac1d580350222 0xae08a801b0006 0x45401580a30519) (w 0x13a41a2800a806b 0x1bbc37886eb065e 0x201c2d286050b32 0x2dc08a802b06da)))) (q (q (q (w 0x23c005c003006a 0x6d41c4899a8057 0x7d415b82290012 0xe9c16881870036) (w 0x1d7432d80a30016 0xd6015801b022a 0xf60898759111d 0x16e00d804b8016)) (q (w 0x201c05180350441 0x12a01ac11506da 0xc00d8035016e 0x3641ab82b68097) (w 0xac01a804b00b2 0x4f2015c00b0036 0x454001805b070e 0x99201ac00b0226))) (q (q (w 0xac0018035005e 0x20c01e402b8036 0x2c01580b700ae 0x1e52001c01b0006) (w 0x169430883d906e2 0xa1c10f84728017 0x75422b800b05ee 0x2184365400b8006)) (q (w 0xa22015c6b70037 0x2b8c4d3804f0d0a 0x174401586cb029e 0x169407d85990c22) (w 0x2c0ea84570006 0x1bc2005c00b070e 0x4441d3402b95ee 0x1bda017c1d505a2))))) (q (q (q (q (w 0xd637886eb014a 0x1bcc01780a1014e 0xbe0ea800b0382 0x754017802d015d) (w 0xb406b8056805b 0x1b2c0778250805f 0xc1ad8aff0302 0x115c017802d0496)) (q (w 0x88c0bf402d822a 0xcfa017c0a7040e 0x1bdc35b86ed0c52 0xa1a01ec9a90b46) (w 0x12e04088e508ce 0xdac112805f0015 0xb4001819102fe 0x2e040845701a2))) (q (q (w 0x13e36c80510d99 0xa635b81170051 0x22da028c4890dd5 0x2e00580810222) (w 0xec422d803d081d 0xd5c05e8023099e 0x88c03682d102fe 0x1cc37a80ff03a6)) (q (w 0xc016832b005e 0x76c24540238016 0xc19586f505a2 0x1adc2068038807b) (w 0xe636580ef0dee 0xcac017803d0175 0xf60058003005a 0x1bb407783e90cc1)))) (q (q (q (w 0x269c01d40598d96 0x60402c81030d96 0xd5c4b581ab00da 0x1bd4001832b02fe) (w 0x1fb433286f68077 0x1b2c077828b0b96 0xec02f834f0302 0x22dc01c86f50496)) (q (w 0xb4195802f007a 0xee011800b0006 0x294c37b801f00a1 0x56c05b86f108b6) (w 0xcac01780230076 0x2e01680030016 0x4c367401f811e 0x4e44780ef0d66))) (q (q (w 0x24c04283310011 0x1b4c07e86d88047 0x44435b82bd0daa 0x44c00186f50046) (w 0x8e08a801f0016 0x166400581130281 0x45401185a50c3a 0x4a4032817e8047)) (q (w 0x6d4004402d814e 0x1940ec811b09ee 0x29c103802d04de 0xb600183310656) (w 0xc19881bb0071 0x2c00f8023005a 0x2c0898115027a 0x5742bf815e8047))))))) (q (q (q (q (q (q (w 0xcc40dd8530805b 0x8c00f800b0006 0xb9c04c81ce805f 0xadc11980c5002e) (w 0xc04980850376 0x50c37a401780e6 0x57c03182150dee 0x2c00b845b02ba)) (q (w 0x6ea00bc023003e 0x2ae201dc00301c2 0x18740898027804e 0x44422b803b0b4a) (w 0x5e0058017005e 0x116c1698093056d 0x8c00b80b7032a 0x3202005c01f0016))) (q (q (w 0x15a00bc2eb1872 0x2c00b801f847e 0x5641a140178006 0x204068845710ae) (w 0x8e001800b002e 0x66c01181f70685 0x2e001800b002e 0xc005804b0a79)) (q (w 0x31c28e83c2802f 0x32c011c05f04fe 0x1b40b280df15c6 0x5fc02b80cd002e) (w 0xc040845705fe 0x22da00bc00b01a2 0x5fc00b805f0306 0xc040845705fe)))) (q (q (q (w 0x5e112800b01a2 0x147417a834905cd 0x17c011827f0122 0x72011c0cd019e) (w 0x19ec29c850f022e 0x2043eb875d0026 0x68451e81788027 0x1d7432d82b90712)) (q (w 0x15c01180130de6 0x89402f818301a6 0x8a406882ff02fe 0x86c2368475123e) (w 0x874005808108ae 0x1bca009c003002e 0x17c0c18013006a 0xbfc0bf81c1044a))) (q (q (w 0xc005808108ae 0xdc4027401381a2 0x6741b5847305ee 0x20422b80030222) (w 0x108428e827e802f 0x116c52980cf00d6 0x17c0058111070e 0x1bcc01a801d82b6)) (q (w 0x44400b82250026 0x115c17f817f0382 0x344001800b0102 0x283c29c4013811e) (w 0x8fc1ad81db0176 0x2c08880390406 0x98a00bc0130006 0x2e1a011c52b12f6))))) (q (q (q (q (w 0xc4011402f8062 0x4c001800b022a 0x13a00bc017000e 0x7f401740238f62) (w 0x115c1ad817f0176 0xbe0098003022a 0xbc011c24b0045 0x3ec2e88a730302)) (q (w 0xc088811508ae 0x14e4005402f802e 0xbc03580bb04ee 0x44401440318026) (w 0xbc018822300e6 0x5e0238013002e 0x674295801f1455 0x841138048803f))) (q (q (w 0x841c38a528043 0x76c01180ba8043 0xa407d85d10302 0x115c1ad802114e6) (w 0x7c00b8111022a 0x9a011c0030026 0x842d2861d0376 0x4440118113022a)) (q (w 0xc009801f002e 0x294c030825a8043 0xe1c29880090922 0x44445b815b003a) (w 0x4c00f80170042 0x14e200ec1150006 0x6ec22d8057151e 0x7c00b815b003a)))) (q (q (q (w 0x23a4001800b0026 0x23c2009c0030016 0xc00580130336 0x1b2c1f4811e8007) (w 0x4fc22d400b8dea 0x15fc34b401382b6 0x3bc39286ed0082 0x18441ae86f50016)) (q (w 0xc1b687850b4a 0x1bcc00189090d96 0x1140aa40178382 0x5c4378401d82ca) (w 0x7e37786f50d96 0x1aa4282806304a5 0x39414586970a06 0x3bc09d818908ee))) (q (q (w 0x1d7433986ef0dea 0x1b2c001835d0b2a 0xc6c04f40218de6 0x624039828b0496) (w 0x1154377801f01de 0x1654379836d0c7a 0x5c01086cb06ba 0x91c15340178006)) (q (w 0x5bc2ea824d0dda 0x1adc4ec828b034e 0x21d40778b7502fe 0x7403c81ef10c2) (w 0x5c29384550936 0xd742ca85a50b32 0xc36586ef0312 0x7e0778174802f)))))) (q (q (q (q (q (w 0x41444a847900a6 0x62434b80170de2 0x152437786cb0276 0x1bcc001836d0c7a) (w 0x93423e860e802f 0xf4c116822b02ee 0xd742ca836d0f0a 0x2e2406140238312)) (q (w 0x2dec2de80230382 0x7ac0918329068a 0x1a5c0368a5d00ea 0x1154377813b003a) (w 0x16942cc80730936 0x7a013c6cb0047 0x4140c48b6f08f2 0x18f437786f70de2))) (q (q (w 0x9c365801f86da 0x5e00180170de6 0x70423881490dd9 0x3bc145824b013e) (w 0xd742ca85a50c22 0x2a43778189014e 0x66365801908b6 0xf4c1ed8b7b17a1)) (q (w 0x6241b6878508e2 0x9c0e080ae804f 0xa2c1258255049a 0x1654377818916ea) (w 0x1b2c077807306ba 0x5a2013c6f30006 0xee423c828b0606 0x1bc4082818916de)))) (q (q (q (w 0xa607786ef0dee 0xdb431e86cb0006 0x64013835d0b2a 0x5e00b86f30006) (w 0x1fac12685131115 0x14c0ba80b301d6 0x4140c4847b0772 0x1bbc37a86cb0de2)) (q (w 0xd743ef836d0c7a 0xc2a480710033 0xc609280be805f 0x72418a8b9b0c81) (w 0x5fc02981a702ea 0x20ac0c480dd0bba 0x139437786cb0de2 0xc41b6863d0a92))) (q (q (w 0x1154001802f0a4e 0x166400e402f802e 0xa6c142401d8b4a 0x6140bb4031849a) (w 0x7240e184510b1a 0x11c400e80b301d6 0x1f7c1b6863d02ca 0xd742ca81890062)) (q (w 0x7242c786448063 0x11c405980eb035e 0xd743ef81650846 0xdb431e818908be) (w 0x361d7800c806b 0x1bc52e8697112a 0x624018803980da 0xc600186ef0dea))))) (q (q (q (q (w 0x3c26280430fd1 0x3e23884b90926 0xd743ef803104d5 0xee0178017022a) (w 0xd742ca81890f61 0x6c45ba403d8006 0x1060c4845f062a 0x18f423084750a79)) (q (w 0x158c34e404386da 0x11603e806f0df6 0x7600e84510069 0x114434f800d0085) (w 0x9545bd86430082 0x18f429384e5007a 0x6241ae859506da 0x36001806f00da))) (q (q (w 0x2ac007c7eb001d 0xa2414580b504d2 0x1c0422880ef111e 0x1e403e800d0dfa) (w 0x149c2728189003a 0xd742ca836d0c7a 0x26a201ac003001b 0xd02020c5a50b32)) (q (w 0x81462c812f000e 0x2ac40d084ff05e6 0x1a740bf83af047a 0x1f403780450df6) (w 0xc01a804100da 0x5c01d802f022a 0xbe1d78036800f 0x8c2003c0070d95)))) (q (q (q (w 0x108c23881ad03da 0xd62728195012a 0xa24145824d0072 0x165436580ef0312) (w 0x454377800306ba 0x1e0038017006f 0x1bbc01e824b0305 0x8c3794017800e)) (q (w 0x5e3658003002e 0x29c032877b0031 0x7c37940238a92 0x2f54249401f8046) (w 0x257c10882f70712 0xdb431e813310f2 0x7c365402380da 0x5e0038003002e))) (q (q (w 0x1a5a00fc0e70a95 0x1b452e86f1005e 0xc201cc06f005f 0x1bbc08a8017001a) (w 0x1f4221400d8006 0x13940018527003a 0x1bbc00685490032 0x1b2c0018115002e)) (q (w 0x187414784bc801b 0x108c2d281c1029a 0x115400186ef0962 0x5e00686cb00e6) (w 0x1bbc04a802f0845 0xc1b6863d032a 0x5e00686cb002e 0x1bdc01a8011001d)))))))) (q (q (q (q (q (q (w 0x6b441588950de2 0x1bbc0c48b75003e 0x454001835d0b2a 0x1b2c0038267002e) (w 0x106c0cb400f801a 0x7940f34011815a 0x97c04f827d031a 0x19400888010876)) (q (w 0x5f4001800f014e 0x36006815b000e 0x18f4014400f804e 0x1b2c1ae859506da) (w 0x343798003001e 0x1943bd80208023 0x340078011014e 0x14c1dc4007800e))) (q (q (w 0x1c08982bc801b 0x2974020400f8d96 0x5bc37640118006 0x1a5c00d84f50d6e) (w 0xc2d2859900de 0x116415e815106ce 0x1b2c00780110082 0x44408a88b6801f)) (q (w 0x834107800c8023 0x19741ca81c4801b 0x22b40a786ed17da 0x1bdc24681210d6e) (w 0x1aa42d2859902aa 0xd7a00bc16501c6 0x1adc0b786ed007e 0x169430e836711f2)))) (q (q (q (w 0xc037869708b2 0x5e37886f7002e 0xd743ef843502c9 0x2254606881a8033) (w 0x640368211041a 0x1bbc415832916de 0xc37980170326 0x14cc323875d0cb6)) (q (w 0x6a200bc6f10dee 0x1bbc01c816501be 0x454001801711d2 0x3c008835d0cea) (w 0x15410940178222 0x1e0437b83a70cca 0x48435486b702da 0x7e407680e3091a))) (q (q (w 0x55405883670dea 0x1f7c0b285a50b32 0xff200dc28106ba 0xbdc19488a302a2) (w 0x1a5c1d682990342 0x169430e836703f2 0x45400d806f00da 0x3c008800308b2)) (q (w 0x34011401b802e 0x4cc0c08549000a 0x19d437986f10dea 0x84400c400586ba) (w 0x20ac09980050056 0x1bd437886ef0de6 0x14cc323835d0cea 0x5c00d81150006))))) (q (q (q (q (w 0x132002c00f0022 0x1bdc0fc88f912ba 0x44422c83670dea 0x5c2d2861d0c22) (w 0x4b2006c011000a 0x8ec08d809d04ea 0x229c51287af0836 0x13ec17788150402)) (q (w 0x85c51f830d1782 0x4540fa810b0756 0x3c0018005001a 0x1bb2002c0170022) (w 0x25b4012400b8016 0xbdc1ae87df02b6 0x1b40cc400d9146 0x169430e849907fa))) (q (q (w 0x1b2c077800c801f 0x3600280030922 0x18404280d50025 0x76c117800900d2) (w 0x340fa80c101ea 0x124422d8a530022 0x2c1ae400d800a 0x21420e816a8017)) (q (w 0x95c117800900d2 0x7d4248845b14a6 0x1bdc18080f68027 0x2c08a86f10026) (w 0x1bd4379875d0cf6 0x360088005001a 0x5e002802d0021 0x5c00280970021)))) (q (q (q (w 0xbdc007400d801a 0xd1c080400f9146 0xff418984330792 0x294408988a307f2) (w 0x1844365800701de 0x1400685a50c3a 0x8bc03088a0802f 0x3a00cc2fb05f2)) (q (w 0x1b2c00380ef0226 0x22003c00d0022 0x7d447880f50032 0x340088003000e) (w 0x14248845b14a6 0x15240858016800f 0x116c09a800d0022 0x94a007c005000e))) (q (q (w 0x1bd400786f70a22 0x19cc37786f3000e 0x441c3800d0eba 0x23a40054007800a) (w 0x8e4241400b800e 0x36248845b0372 0x24dc1ec80ed06fd 0x3e2d286111146)) (q (w 0x76c11780670001 0x3c17b817b0396 0x10c423284090816 0x56c2d285330c3a) (w 0x14440f4849108b6 0x3437880130dee 0x23a437a800b037e 0x440ca83af03d2)))))) (q (q (q (w 0x60028491000e 0x2e0038005006e 0xebc2b181a311e1 0x32460b817e801b) (w 0x93c004806b01e2 0x115403981fb0372 0x96437b40098376 0x1f245ae80330496)) (q (w 0x540dd80090de2 0xd743ef800d0dea 0x4377800b03ea 0x44001845b0922) (w 0x1dcc0028007032a 0x44003800502b6 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h107 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),(R u45 Z2330 45),Z3683⟩,⟨Z329,Z1341,Z2679,Z3880⟩,⟨Z575,Z1765,(R (R Z2910 u119 119) u128 128),Z4113⟩,⟨Z917,(R Z2007 u119 119),(R u63 Z3272 63),Z917⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1177 u95 95) u119 119),(R Z2376 u109 109),Z3742⟩,⟨Z399,Z1404,Z2710,Z3916⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1837 98),(R (R Z3013 u114 114) u121 121),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z964 u81 81),Z2040,Z3385,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1229 u96 96),Z2470,Z3793⟩,⟨(R u65 Z447 65),Z1492,Z2755,Z3957⟩,⟨Z719,(R (R Z1903 u97 97) u109 109),(R u127 Z3152 127),Z719⟩,⟨Z1023,Z2060,Z3542,Z1023⟩⟩,⟨⟨Z275,Z1273,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R u15 Z518 15),Z1536,(R Z2804 u114 114),Z4059⟩,⟨(R u15 Z781 15),(R u98 Z1949 98),Z3221,(R u15 Z781 15)⟩,⟨Z1069,(R u43 Z2224 43),Z3603,Z1069⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1126,(R u45 Z2335 45),Z3716⟩,⟨Z336,(R (R Z1366 u31 31) u59 59),Z2683,Z3884⟩,⟨(R Z613 u108 108),Z1791,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4139⟩,⟨Z935,Z2011,Z3321,Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2380 u109 109),Z3758⟩,⟨Z403,Z1447,(R (R Z2726 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z650,Z1852,Z3087,Z650⟩,⟨(R u18 Z972 18),Z2044,Z3464,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1234 u96 96),(R Z2485 u128 128),Z3805⟩,⟨Z486,(R Z1496 u95 95),(R Z2779 u50 50),Z4034⟩,⟨Z723,(R u34 Z1911 34),Z3177,Z723⟩,⟨Z1039,(R u34 Z2128 34),Z3561,Z1039⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),Z2636,Z3839⟩,⟨(R u43 (R u15 Z525 15) 43),(R Z1548 u96 96),Z2872,Z4064⟩,⟨(R Z803 u32 32),Z1962,(R Z3225 u128 128),(R Z803 u32 32)⟩,⟨(R Z1074 u81 81),(R u43 Z2229 43),Z3633,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,Z2355,Z3722⟩,⟨(R Z351 u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2693,Z3896⟩,⟨(R (R Z617 u92 92) u108 108),(R u34 Z1800 34),(R u57 Z2966 57),Z4156⟩,⟨Z950,Z2020,Z3328,Z950⟩⟩,⟨⟨Z176,(R Z1208 u32 32),Z2447,Z3764⟩,⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2736,Z3939⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z1867 45),(R Z3094 u59 59),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z985 18),Z2051,Z3488,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1245 57),(R u57 Z2499 57),Z3810⟩,⟨Z492,Z1500,Z2787,Z4044⟩,⟨(R u15 Z735 15),(R u98 Z1932 98),(R Z3199 u61 61),(R u15 Z735 15)⟩,⟨Z1051,(R u98 Z2161 98),Z3579,Z1051⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z541,(R u98 Z1736 98),(R Z2884 u55 55),(R (R Z4074 u32 32) u96 96)⟩,⟨Z821,(R (R Z1983 u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z821⟩,⟨(R u18 Z1089 18),(R u43 Z2233 43),Z3641,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),Z2370,Z3737⟩,⟨Z386,Z1397,(R Z2699 u114 114),Z3906⟩,⟨(R u45 Z628 45),(R u34 Z1811 34),Z3003,Z4161⟩,⟨Z960,Z2028,Z3337,Z960⟩⟩,⟨⟨Z187,Z1215,(R Z2459 u47 47),Z3786⟩,⟨(R u65 Z437 65),Z1478,(R Z2749 u119 119),Z3949⟩,⟨Z703,Z1881,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),Z703⟩,⟨(R u82 Z1008 82),Z2055,Z3496,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u17 17),Z2594,Z3823⟩,⟨Z504,Z1532,Z2795,Z4049⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1942 98),Z3209,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1058,(R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59),Z3594,Z1058⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1331 82),Z2654,Z3868⟩,⟨(R (R Z563 u79 79) u107 107),(R u43 Z1751 43),Z2904,Z4105⟩,⟨(R u82 Z906 82),Z1991,(R u63 Z3266 63),(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61),Z3661,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1119 82),(R u45 Z2331 45),Z3684⟩,⟨Z330,Z1355,Z2680,Z3881⟩,⟨Z584,(R u43 Z1766 43),(R Z2911 u128 128),Z4135⟩,⟨Z924,(R Z2008 u119 119),Z3317,Z924⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1179 u95 95) u119 119),(R Z2377 u109 109),Z3745⟩,⟨Z400,Z1414,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1838 98),(R (R Z3015 u114 114) u121 121),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z966 u81 81),Z2041,Z3460,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1230 u96 96),Z2476,Z3799⟩,⟨(R u65 Z449 65),Z1493,Z2757,Z3959⟩,⟨Z720,Z1905,(R u127 Z3154 127),Z720⟩,⟨Z1027,(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3543,Z1027⟩⟩,⟨⟨Z277,(R (R Z1285 u81 81) u121 121),(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u43 (R u15 Z519 15) 43),Z1545,(R Z2805 u114 114),Z4060⟩,⟨(R u15 Z782 15),(R u98 Z1950 98),Z3222,(R u15 Z782 15)⟩,⟨(R Z1070 u81 81),(R u43 Z2226 43),Z3613,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R u45 Z2337 45),Z3718⟩,⟨Z342,(R (R Z1367 u31 31) u59 59),Z2690,Z3885⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1794 u97 97) u107 107),(R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61),Z4140⟩,⟨Z936,Z2016,Z3323,Z936⟩⟩,⟨⟨Z139,Z1186,(R u127 Z2416 127),Z3759⟩,⟨Z404,Z1452,Z2733,Z3928⟩,⟨Z652,(R u45 Z1854 45),Z3088,Z652⟩,⟨(R u18 Z974 18),Z2045,Z3465,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R (R Z2486 u108 108) u128 128),Z3806⟩,⟨Z488,(R Z1497 u95 95),Z2781,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u15 Z725 15),(R u34 Z1916 34),Z3194,(R u15 Z725 15)⟩,⟨Z1043,(R u34 Z2131 34),Z3574,Z1043⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),Z3840⟩,⟨(R u15 Z529 15),(R Z1552 u96 96),(R Z2880 u55 55),(R (R Z4067 u32 32) u96 96)⟩,⟨Z814,Z1971,(R Z3226 u128 128),Z814⟩,⟨Z1076,(R u43 Z2230 43),Z3635,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),Z2367,Z3724⟩,⟨(R Z352 u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2694 u114 114),Z3901⟩,⟨Z618,(R u34 Z1801 34),(R u57 Z2969 57),Z4157⟩,⟨Z951,Z2021,Z3331,Z951⟩⟩,⟨⟨Z184,Z1211,Z2448,Z3769⟩,⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),Z2746,Z3944⟩,⟨(R (R Z670 u79 79) u109 109),Z1868,(R Z3096 u59 59),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z2052,Z3489,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u57 Z1248 57),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩,⟨Z497,Z1509,Z2788,Z4045⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1936 98),(R Z3200 u61 61),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1052,(R u98 Z2163 98),Z3582,Z1052⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z546,(R u98 Z1739 98),Z2897,(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z1984 u47 47) u55 55),(R u127 Z3255 127),(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),Z2235,Z3642,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,Z2371,Z3738⟩,⟨Z387,Z1398,Z2700,Z3909⟩,⟨(R u15 Z630 15),(R u98 Z1826 98),Z3004,Z4163⟩,⟨Z961,Z2029,Z3339,Z961⟩⟩,⟨⟨(R Z190 u66 66),Z1218,(R Z2460 u47 47),Z3787⟩,⟨(R u65 Z440 65),Z1482,(R Z2750 u119 119),Z3952⟩,⟨Z706,Z1882,(R (R (R Z3121 u92 92) u108 108) u123 123),Z706⟩,⟨(R u82 Z1009 82),Z2056,Z3500,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2597,Z3826⟩,⟨(R Z506 u66 66),Z1533,Z2799,(R (R Z4050 u32 32) u96 96)⟩,⟨Z777,(R u98 Z1943 98),Z3211,Z777⟩,⟨Z1063,(R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59),Z3595,Z1063⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1332 82),Z2656,Z3873⟩,⟨(R (R Z564 u79 79) u107 107),(R u43 Z1754 43),(R (R Z2906 u119 119) u128 128),Z4108⟩,⟨(R u82 Z907 82),Z1993,(R u63 Z3267 63),(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3670,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1120 82),(R u45 Z2332 45),Z3686⟩,⟨Z332,(R (R Z1363 u31 31) u59 59),Z2681,Z3882⟩,⟨Z592,(R Z1769 u33 33),(R u57 Z2921 57),Z4136⟩,⟨Z926,(R Z2009 u119 119),Z3318,Z926⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1180 u95 95) u119 119),(R Z2378 u109 109),Z3746⟩,⟨Z401,(R Z1415 u32 32),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R u45 Z637 45),(R u98 Z1841 98),(R (R Z3016 u114 114) u121 121),(R u45 Z637 45)⟩,⟨(R Z967 u81 81),Z2042,Z3462,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1232 u96 96),(R (R Z2482 u108 108) u128 128),Z3800⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2762,Z3960⟩,⟨Z721,(R u34 Z1906 34),(R u127 Z3165 127),Z721⟩,⟨Z1032,(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3547,Z1032⟩⟩,⟨⟨Z287,(R (R Z1286 u81 81) u121 121),Z2624,Z3835⟩,⟨(R u43 Z522 43),Z1546,Z2859,Z4061⟩,⟨(R u15 Z784 15),Z1955,Z3223,(R u15 Z784 15)⟩,⟨(R Z1071 u81 81),(R u43 Z2227 43),Z3620,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1132,(R u45 Z2339 45),Z3719⟩,⟨Z345,Z1381,Z2691,Z3886⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1796 u97 97) u107 107),(R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61),Z4153⟩,⟨(R Z940 u17 17),Z2017,Z3325,(R Z940 u17 17)⟩⟩,⟨⟨Z172,Z1189,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3762⟩,⟨Z405,Z1455,Z2734,Z3931⟩,⟨(R (R Z666 u79 79) u109 109),(R u45 Z1860 45),(R Z3092 u59 59),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z981 18),Z2046,Z3467,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z1239 57),(R (R Z2487 u108 108) u128 128),Z3808⟩,⟨Z489,Z1498,Z2782,Z4038⟩,⟨(R u15 Z726 15),(R u34 Z1917 34),Z3196,(R u15 Z726 15)⟩,⟨(R Z1044 u17 17),(R u34 Z2134 34),Z3575,(R Z1044 u17 17)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2881 u55 55),(R (R Z4070 u32 32) u96 96)⟩,⟨Z816,(R (R Z1979 u47 47) u55 55),(R Z3227 u128 128),Z816⟩,⟨(R u18 Z1077 18),(R u43 Z2231 43),Z3637,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1153 u31 31) u55 55),Z2368,Z3733⟩,⟨Z353,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2696 u114 114),Z3902⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),(R u57 Z2971 57),Z4158⟩,⟨Z952,Z2025,Z3333,Z952⟩⟩,⟨⟨Z185,Z1212,Z2454,Z3773⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R Z2747 u119 119),Z3945⟩,⟨Z671,(R u45 Z1872 45),(R (R (R Z3118 u108 108) u123 123) u128 128),Z671⟩,⟨(R u82 Z999 82),Z2053,Z3491,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u57 Z1251 57),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3816⟩,⟨Z498,Z1510,Z2793,Z4046⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1937 98),(R Z3201 u61 61),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1053,(R Z2166 u108 108),Z3586,Z1053⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1322 82),Z2647,Z3861⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2898,(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R Z827 u79 79) u96 96),Z1986,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1103 82),Z2240,Z3644,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1158,Z2374,Z3739⟩,⟨Z392,Z1402,Z2706,Z3912⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1828 98),Z3007,Z4164⟩,⟨Z962,Z2031,Z3341,Z962⟩⟩,⟨⟨Z194,Z1224,Z2463,Z3789⟩,⟨(R u65 Z443 65),Z1490,(R Z2752 u119 119),Z3955⟩,⟨Z713,Z1894,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),Z713⟩,⟨(R u82 Z1012 82),Z2057,Z3524,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1264,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R Z510 u66 66),Z1534,(R Z2801 u114 114),Z4053⟩,⟨(R u15 Z778 15),(R u98 Z1944 98),Z3212,(R u15 Z778 15)⟩,⟨Z1064,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3596,Z1064⟩⟩,⟨⟨(R u15 Z320 15),(R u82 Z1334 82),(R Z2673 u50 50),Z3874⟩,⟨Z565,(R u43 Z1763 43),(R (R Z2907 u119 119) u128 128),Z4109⟩,⟨(R u82 Z910 82),Z1999,(R u63 Z3269 63),(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61),Z3680,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),(R u45 Z2333 45),Z3688⟩,⟨Z333,(R (R Z1364 u31 31) u59 59),Z2682,Z3883⟩,⟨(R Z612 u92 92),Z1778,(R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61),Z4137⟩,⟨Z934,(R Z2010 u119 119),Z3319,Z934⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1181 u95 95) u119 119),(R Z2379 u109 109),Z3756⟩,⟨Z402,(R Z1420 u32 32),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R u45 Z638 45),(R Z1850 u108 108),Z3071,(R u45 Z638 45)⟩,⟨Z970,Z2043,Z3463,Z970⟩⟩,⟨⟨(R u1 Z212 1),(R Z1233 u96 96),(R (R Z2484 u108 108) u128 128),Z3803⟩,⟨Z455,(R Z1495 u95 95),(R Z2776 u50 50),(R (R Z4019 u32 32) u96 96)⟩,⟨Z722,(R u34 Z1910 34),(R (R Z3175 u109 109) u121 121),Z722⟩,⟨Z1038,Z2117,Z3559,Z1038⟩⟩,⟨⟨Z288,Z1288,Z2630,Z3837⟩,⟨(R u15 Z524 15),(R Z1547 u96 96),Z2870,Z4063⟩,⟨(R u15 Z786 15),Z1958,(R Z3224 u128 128),(R u15 Z786 15)⟩,⟨(R Z1072 u81 81),(R u43 Z2228 43),Z3632,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,Z2345,Z3721⟩,⟨(R Z350 u79 79),(R (R Z1388 u92 92) u95 95),Z2692,Z3895⟩,⟨(R (R Z616 u92 92) u108 108),Z1799,Z2965,Z4154⟩,⟨Z948,Z2019,Z3327,Z948⟩⟩,⟨⟨Z174,Z1192,Z2435,Z3763⟩,⟨Z406,Z1464,Z2735,Z3935⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1866 45),(R Z3093 u59 59),(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z983 18),Z2047,Z3472,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u57 Z1242 57),Z2488,Z3809⟩,⟨Z491,(R Z1499 u95 95),Z2783,Z4041⟩,⟨(R u15 Z729 15),(R u34 Z1922 34),(R Z3198 u61 61),(R u15 Z729 15)⟩,⟨(R Z1048 u17 17),(R u98 Z2160 98),Z3578,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1303 18),(R Z2643 u119 119),Z3848⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1735 98),(R Z2883 u55 55),(R (R Z4073 u32 32) u96 96)⟩,⟨Z818,(R (R Z1982 u47 47) u55 55),(R Z3229 u128 128),Z818⟩,⟨(R u18 Z1083 18),(R u43 Z2232 43),Z3639,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),Z2369,Z3735⟩,⟨Z380,(R (R Z1393 u95 95) u123 123),(R Z2697 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1810 34),(R Z2991 u50 50),Z4160⟩,⟨Z953,Z2026,Z3335,Z953⟩⟩,⟨⟨Z186,Z1214,(R Z2458 u47 47),Z3774⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R Z2748 u119 119),(R (R Z3946 u32 32) u96 96)⟩,⟨Z701,(R Z1875 u33 33),(R (R (R Z3119 u92 92) u123 123) u128 128),Z701⟩,⟨(R u82 Z1000 82),Z2054,Z3495,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1254 57),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3817⟩,⟨Z501,(R Z1526 u32 32),Z2794,Z4048⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1938 98),Z3208,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1057,(R u43 Z2179 43),Z3591,Z1057⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1323 82),Z2652,Z3866⟩,⟨(R (R Z561 u79 79) u107 107),Z1746,Z2901,(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1988,(R u63 Z3265 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),(R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61),Z3651,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1167,Z2375,Z3741⟩,⟨Z398,Z1403,Z2707,Z3913⟩,⟨(R u15 Z632 15),(R u98 Z1829 98),Z3010,Z4167⟩,⟨Z963,Z2039,Z3382,Z963⟩⟩,⟨⟨(R u1 Z205 1),Z1227,Z2465,Z3791⟩,⟨(R u65 Z446 65),Z1491,Z2753,Z3956⟩,⟨Z718,(R (R Z1900 u97 97) u109 109),(R (R (R Z3123 u92 92) u108 108) u128 128),Z718⟩,⟨(R Z1021 u92 92),Z2059,Z3540,(R Z1021 u92 92)⟩⟩,⟨⟨Z244,Z1267,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z512,Z1535,(R Z2802 u114 114),Z4056⟩,⟨(R u15 Z779 15),(R u98 Z1948 98),Z3220,(R u15 Z779 15)⟩,⟨Z1065,(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z3601,Z1065⟩⟩,⟨⟨Z323,(R Z1337 u92 92),Z2678,Z3875⟩,⟨Z572,(R u43 Z1764 43),(R (R Z2909 u119 119) u128 128),Z4110⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2005 u119 119),(R u63 Z3270 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),Z2329,Z3682,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
