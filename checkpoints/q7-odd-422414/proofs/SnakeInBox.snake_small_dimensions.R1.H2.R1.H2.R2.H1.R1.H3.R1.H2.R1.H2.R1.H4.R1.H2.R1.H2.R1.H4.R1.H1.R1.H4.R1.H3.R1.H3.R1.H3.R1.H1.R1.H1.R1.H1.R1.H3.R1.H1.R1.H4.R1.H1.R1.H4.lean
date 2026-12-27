import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s1768377 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 13872528070710125068344) (lf 141838208024582) (lf 141838208024582)) (node (lf 160532187676712) (lf 3391859) (lf 160532187676712) (lf 160532187676712)) (node (lf 1441222253529727008) (lf 1753174) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1810525)) (node (node (lf 9731956875) (lf 8658067569) (lf 9731956875) (lf 9731956875)) (node (lf 1360113478899417126) (lf 3506559) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 7315628109) (lf 1612345848116297766)) (node (node (lf 10201768082) (lf 3522871) (lf 10201768082) (lf 10201768082)) (node (lf 102816619585683) (lf 102265050841116) (lf 102816619585683) (lf 102816619585683)) (lf 62127843385361) (lf 68727060930605)) (node (node (lf 7896026202252887867526) (lf 3424599) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 117659958689846) (lf 8120639529) (lf 8120639529)) (lf 1777753) (lf 16174940336))) (node (node (node (lf 9799024774) (lf 16711876792) (lf 9799024774) (lf 9799024774)) (node (lf 100617059360903) (lf 3424633) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1884262) (lf 1630279) (lf 1630279)) (lf 1810589)) (node (node (lf 113811198713999) (lf 1056881) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510351) (lf 1179664) (lf 97318524510351) (lf 97318524510351)) (lf 114912858300615) (lf 135255904018598)) (node (node (lf 47832447000599) (lf 3408193) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (lf 131955422773392) (lf 16040943823)) (node (node (lf 1310862) (lf 3359079) (lf 1310862) (lf 1310862)) (node (lf 1414163272303001626) (lf 131953610063926) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 66526426865689) (lf 8389599349))) (node (node (node (lf 11208417415) (lf 14020102025498287898684) (lf 11208417415) (lf 11208417415)) (node (lf 3825606697) (lf 3391869) (lf 3825606697) (lf 3825606697)) (node (lf 126457663250566) (lf 2064508) (lf 126457663250566) (lf 126457663250566)) (lf 14832836769)) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 95667712540696) (lf 1450033) (lf 1450033)) (lf 131405532717199) (lf 1925227)) (node (node (lf 14429659287) (lf 3547567) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277846) (lf 1425454) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 14363025554) (lf 16040714415)) (node (node (lf 2214830105) (lf 3391851) (lf 2214830105) (lf 2214830105)) (node (lf 12550815914) (lf 117660227125306) (lf 12550815914) (lf 12550815914)) (lf 136903762043033) (lf 16577781975))) (node (node (node (lf 13624270987) (lf 25636634718) (lf 13624270987) (lf 13624270987)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 136355146301546) (lf 15772278987) (lf 15772278987)) (lf 14765654176)) (node (node (lf 14161191059) (lf 3359023) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 128653061865496) (lf 7583703057) (lf 7583703057)) (lf 1071971074416623758) (lf 15973834954)) (node (node (lf 12282159239) (lf 3342661) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 136351119769646) (lf 3825655833) (lf 3825655833)) (lf 119311441748119) (lf 13577380161132188794928)) (node (node (lf 1319069) (lf 3441009) (lf 1319069) (lf 1319069)) (node (lf 8389107741) (lf 131953878499386) (lf 8389107741) (lf 8389107741)) (lf 14765670602) (lf 2039929)))) (node (node (node (node (lf 1138823) (lf 13872528070709319761976) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (node (lf 1441222253529661472) (lf 128657222615126) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 68725718556701)) (node (node (lf 9731956871) (lf 1056893) (lf 9731956871) (lf 9731956871)) (node (lf 1360113478899417102) (lf 3539327) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 1695823) (lf 1612345848116068390)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 12215279762) (lf 113260167282716) (lf 12215279762) (lf 12215279762)) (lf 16174948559) (lf 16175194343)) (node (node (lf 32437539397643) (lf 3490135) (lf 32437539397643) (lf 32437539397643)) (node (lf 8120639513) (lf 1490998) (lf 8120639513) (lf 8120639513)) (lf 66526426882133) (lf 203417436569682))) (node (node (node (lf 10134610055) (lf 14020102025498824900700) (lf 10134610055) (lf 10134610055)) (node (lf 100067236438150) (lf 3449251) (lf 100067236438150) (lf 100067236438150)) (node (lf 56630687948871) (lf 1917034) (lf 56630687948871) (lf 56630687948871)) (lf 16980353181)) (node (node (lf 11745222795) (lf 3326211) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 128652524994576) (lf 97318524477583) (lf 97318524477583)) (lf 131405666967755) (lf 130857387475110)) (node (node (lf 10268893331) (lf 3440961) (lf 10268893331) (lf 10268893331)) (node (lf 1396146674501828630) (lf 138548935098396) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 1728595) (lf 16040943791)) (node (node (lf 10738647182) (lf 3424615) (lf 10738647182) (lf 10738647182)) (node (lf 103366643826858) (lf 136351656640566) (lf 103366643826858) (lf 103366643826858)) (lf 66526426767385) (lf 16712130791))) (node (node (node (lf 13355901063) (lf 2072796) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (node (lf 126458200121478) (lf 128658296356966) (lf 126458200121478) (lf 126458200121478)) (lf 14832771233)) (node (node (lf 13892968591) (lf 3547567) (lf 13892968591) (lf 13892968591)) (node (lf 3288719377) (lf 100065759117336) (lf 3288719377) (lf 3288719377)) (lf 1071971074416656582) (lf 1630362445917470794)) (node (node (lf 12282159251) (lf 3195205) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685179542) (lf 126455514972206) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1761367) (lf 1974385)) (node (node (lf 2214830097) (lf 3285391) (lf 2214830097) (lf 2214830097)) (node (lf 1548349) (lf 1523770) (lf 1548349) (lf 1548349)) (lf 16711884953) (lf 16577781943))) (node (node (node (lf 13624500363) (lf 2023663) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 3408255) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (lf 14497218720)) (node (node (lf 12013723795) (lf 3408175) (lf 12013723795) (lf 12013723795)) (node (lf 11879694480) (lf 136349643374616) (lf 11879694480) (lf 11879694480)) (lf 1071970524325265550) (lf 15973834922)) (node (node (lf 14429642887) (lf 3211591) (lf 14429642887) (lf 14429642887)) (node (lf 8120639543) (lf 138550143057966) (lf 8120639543) (lf 8120639543)) (lf 1108004270019068054) (lf 13577380161131920359472)) (node (node (lf 1319065) (lf 3457393) (lf 1319065) (lf 1319065)) (node (lf 16912982202) (lf 136351925076026) (lf 16912982202) (lf 16912982202)) (lf 1802450) (lf 66527500640313)))) (node (node (node (node (lf 1204359) (lf 16712122584) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 3375481) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441222253261226016) (lf 131955757547606) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 68725718491165)) (node (node (lf 11745239183) (lf 8658034801) (lf 11745239183) (lf 11745239183)) (node (lf 1360113478899384334) (lf 95667175669776) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 12322848423588720623686) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 12483715218) (lf 117658213859356) (lf 12483715218) (lf 12483715218)) (lf 14027448465) (lf 16175194319)) (node (node (lf 990895282853224596) (lf 3318163) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12416630936) (lf 126456051843126) (lf 12416630936) (lf 12416630936)) (lf 66526426882121) (lf 203417436569650))) (node (node (node (lf 11208351879) (lf 14020102025498824900668) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504774) (lf 3219847) (lf 126455515504774) (lf 126455515504774)) (node (lf 12027664488512367419398) (lf 1966192) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 6376054863)) (node (node (lf 13892706443) (lf 3350935) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 131951059927056) (lf 96218744414351) (lf 96218744414351)) (lf 114912858300559) (lf 66528037642343)) (node (node (lf 10268893319) (lf 3473729) (lf 10268893319) (lf 10268893319)) (node (lf 1396146674501730326) (lf 100067235512366) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1522263958689046546) (lf 16040911055)) (node (node (lf 1228942) (lf 3309929) (lf 1228942) (lf 1228942)) (node (lf 12617998514) (lf 138550679928886) (lf 12617998514) (lf 12617998514)) (lf 16711885015) (lf 16712130775))) (node (node (node (lf 13356032135) (lf 16980345020) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 3441021) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973352521) (lf 136354877866086) (lf 5973352521) (lf 5973352521)) (lf 14765719760)) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 102264782405656) (lf 7583703087) (lf 7583703087)) (lf 936862535504150670) (lf 1630362445917274154)) (node (node (lf 14429642899) (lf 3260741) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 128654538260526) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12617996333166656897046) (lf 13577380161132188991568)) (node (node (lf 2214797329) (lf 3375473) (lf 2214797329) (lf 2214797329)) (node (lf 4094124061) (lf 126456320278586) (lf 4094124061) (lf 4094124061)) (lf 136354006220952) (lf 16577650871))) (node (node (node (lf 1171471) (lf 2015470) (lf 1171471) (lf 1171471)) (node (lf 128654538793098) (lf 3441023) (lf 128654538793098) (lf 128654538793098)) (node (lf 128656686538890) (lf 138555109113976) (lf 128656686538890) (lf 128656686538890)) (lf 7181492323)) (node (node (lf 14161207443) (lf 3522863) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 68727060930667)) (node (node (lf 14429905047) (lf 3457359) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (lf 1108004270018969750) (lf 16175186128)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 16912982172) (lf 138550948364346) (lf 16912982172) (lf 16912982172)) (lf 1802442) (lf 13872528070710125199448)))) (node (node (node (node (lf 1204363) (lf 16712122552) (lf 1204363) (lf 1204363)) (node (lf 56628540137479) (lf 3408249) (lf 56628540137479) (lf 56628540137479)) (node (lf 178126521466952) (lf 138552827412566) (lf 178126521466952) (lf 178126521466952)) (lf 2072797)) (node (node (lf 13892722831) (lf 1056889) (lf 13892722831) (lf 13892722831)) (node (lf 97318524510375) (lf 100065222246416) (lf 97318524510375) (lf 97318524510375)) (lf 12322848423588720623630) (lf 135255904018630)) (node (node (lf 30238247673863) (lf 3375425) (lf 30238247673863) (lf 30238247673863)) (node (lf 4094107701) (lf 1277980) (lf 4094107701) (lf 4094107701)) (lf 16174948497) (lf 16175194287)) (node (node (lf 1310870) (lf 3514795) (lf 1310870) (lf 1310870)) (node (lf 16644513944) (lf 128655075131446) (lf 16644513944) (lf 16644513944)) (lf 66526426882073) (lf 203417436438578))) (node (node (node (lf 13355835527) (lf 14020102025498824769596) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 3375485) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 2031736) (lf 127008023109831) (lf 127008023109831)) (lf 14832836817)) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 136349106503696) (lf 131403384971407) (lf 131403384971407)) (lf 113813078204559) (lf 13282160193960348811304)) (node (node (lf 12282175639) (lf 3522881) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685277862) (lf 117659421818926) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14430134419) (lf 16040911023)) (node (node (lf 1318945) (lf 3359083) (lf 1318945) (lf 1318945)) (node (lf 12617998506) (lf 113262180548666) (lf 12617998506) (lf 12617998506)) (lf 14564384921) (lf 16712130743))) (node (node (node (lf 11476787339) (lf 1056863) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 3359103) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 131957099724906) (lf 1663051) (lf 1663051)) (lf 14765719712)) (node (node (lf 5570453523) (lf 3326245) (lf 5570453523) (lf 5570453523)) (node (lf 62125695688721) (lf 1245208) (lf 62125695688721) (lf 62125695688721)) (lf 1071971074416656526) (lf 1630361895557480490)) (node (node (lf 118209782145171) (lf 3293509) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (lf 12617996333166656798742) (lf 13577380161132188991536)) (node (node (lf 10805813393) (lf 3408241) (lf 10805813393) (lf 10805813393)) (node (lf 8389107771) (lf 128655343566906) (lf 8389107771) (lf 8389107771)) (lf 14765670602) (lf 1117028512710705334))) (node (node (node (lf 43433863553039) (lf 8658067577) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094042157) (lf 3473791) (lf 4094042157) (lf 4094042157)) (lf 6241787981) (lf 1612345848116297798)) (node (node (lf 14161436819) (lf 3359031) (lf 14161436819) (lf 14161436819)) (node (lf 3959873587) (lf 100066027552796) (lf 3959873587) (lf 3959873587)) (lf 62127843418129) (lf 68727060930637)) (node (node (lf 118209782145159) (lf 3277139) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639541) (lf 113261912113206) (lf 8120639541) (lf 8120639541)) (lf 1108003719927611542) (lf 16175186096)) (node (node (lf 10805813401) (lf 3359091) (lf 10805813401) (lf 10805813401)) (node (lf 1441222253529727024) (lf 1687630) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 1720522) (lf 13872528070710125199416)))))
set_option maxRecDepth 65536 in
private def p1768377 : Prog := (q (q (q (q (q (q (q (q (w 0xa9605c80b50549 0x91a18fc29904d1 0x8cc12743218532 0xc8e1458288849f) (w 0xa2c13c43258496 0x2e408242798512 0xc9e14c82388513 0x8620fec1ad03f9)) (q (w 0xa5a194c235052e 0xa64121432b8532 0xa1619582848487 0xc8411c432b8432) (w 0x9d614c82748473 0x862050c0850141 0x13403542a18542 0xcb604a80a2809b))) (q (q (w 0x1b2197c07d00d5 0x9d4134433180ba 0x8740d2815c84d3 0x696121824682bb) (w 0x972121c03300d1 0xa4c124425d84fa 0x9f608182758522 0x8dc083822d04b1)) (q (w 0x8de14e8218845b 0x8fa14ec327051d 0xc9410043338532 0xcce1998246866b) (w 0x7d406840cd819a 0x9861458260866f 0xa42119c2330479 0xcc036423d8526)))) (q (q (q (w 0x8bc14081e68673 0x8be01e817a83cf 0x19a140c02b00d1 0x53c0ad404b8096) (w 0xcf6015806c8677 0x19a19fc1d10439 0x3d4165434180a6 0xc8414b434381ee)) (q (w 0x3e414bc2190206 0xaf407c82da868b 0x68e0d681a2857b 0x9ea134c26903b5) (w 0xa6413743478462 0xa0e14582828693 0x91c13fc29904fd 0x404190826e8533))) (q (q (w 0xcc08e817e84df 0xd2e0f4820e8643 0x83c13ac2750201 0xa1e11e8286841f) (w 0x1b21a6c2470201 0x694074434f8086 0x27407840e98202 0x696060802d013b)) (q (w 0x8e605182390205 0x25410b80b301ee 0x4ec0f9811286a3 0xc003811b00c2) (w 0x8f413b40618436 0x186030806c8277 0x8ea117c22f00d9 0x2fc065423b8526))))) (q (q (q (q (w 0x91c11a823f04ef 0xaea11fc101046b 0xb6215dc0d901b6 0x4121a9c2fb012a) (w 0x6b4101435581b6 0x8c6118824c86af 0x3a610b80f501d1 0x19a118c23104f5)) (q (w 0x91c082404f809e 0x40419980ca84f7 0xd6e149827086b3 0x13211dc23b04e1) (w 0x64c0be404d8062 0xa2610b828884e3 0xa9416b80b30559 0xd5e10b835686bb))) (q (q (w 0x3b21afc1bd0421 0x4440af436181fa 0x7660de81d88223 0x842135c28b04d5) (w 0x2540de80a3053a 0x23406a4211842e 0x21413481a08517 0x1a2134c217035a)) (q (w 0x63417f40218042 0x8b4040429d8602 0x85c11a81048103 0x32c1998104845b) (w 0x8641428200846b 0x3e4080428583d2 0xcd408043338446 0xa6c10c4335844e)))) (q (q (q (w 0xa44149829a86c7 0x96408342918432 0xa3e147820c84b3 0x65a131c26704c5) (w 0x944120426780f6 0x86406582a30483 0x4dc00781328197 0x94603d8066801f)) (q (w 0x3e099800f0225 0x342099c32b03f9 0x95c08340d1807a 0xa4e06c810484af) (w 0x1820fec22503f9 0x7c40ae4061805a 0xa6e111834482bb 0x41a000c22b0001))) (q (q (w 0x954083422b84a6 0x94e1518218820f 0x8aa10cc29f0431 0x9cc083422b851a) (w 0x9561328256820f 0x692000c2450001 0x45404041a58066 0x1401e828a822b)) (q (w 0x9161948246800b 0x41212bc1cd0439 0x52c0bd4245848a 0x9ce0f9821c84cb) (w 0x1aa145c11902f9 0x45c0be40238046 0x7040df808080d7 0x6fe02180668103)))))) (q (q (q (q (q (w 0x70607180f70669 0x76a0dcc1190371 0x120edc1050462 0x1440ad4005807e) (w 0x8c613781b282b7 0x532137c1bd0415 0xde0f281e3006e 0x3c20a6c1e904dd)) (q (w 0x4740be41e58186 0x4760bd8151000e 0x40a137c0c501a9 0xa0c0f1428d81ee) (w 0x30406a4283846e 0x9c6138806881ab 0x43e0e6810f034d 0x5e20d3c22b04b5))) (q (q (w 0xcd2097c15f025e 0xf4004417983d2 0x24c05140118022 0x28e03c8066807b) (w 0x22a115c0e305d5 0x4e2045c00d0156 0x2c00440ab8066 0x15403641398076)) (q (w 0x85c06c835884b7 0x36411a429f81ea 0xa8e0668104846b 0x402175c03b0011) (w 0x15403340cd819a 0xcae0a781108203 0xbe017805b00d9 0x8d21a2c09703c9)))) (q (q (q (w 0x71c10e4235842e 0x85c15d80cc86b3 0xa8e06c82a2819b 0x40e07a80730205) (w 0x6d21b2c0750511 0x23413743678476 0x3e413e835e811b 0x78e0ce81e284fb)) (q (w 0x4321b4c207061d 0x2dc134410d834e 0x9a605a8292834f 0x9be046800d04dd) (w 0xc6a146c0b30519 0xab416b831706a2 0x5440bf429385f2 0x87218dc11b055b))) (q (q (w 0x3c2098c17f0262 0x91c05e8327007a 0x2d410b8269046a 0x33c02c82ea807b) (w 0xa1c106417f81a6 0xa1e05f829e84d3 0x59c082832506ad 0x87214fc21701c6)) (q (w 0xfc06242eb839e 0x96e190825a864b 0x25c0178009029e 0x17403340978132) (w 0x1a400b80ee8643 0x1a409c80ec864f 0x6ac0fb4139864e 0x31c08f811483ef))))) (q (q (q (q (w 0x82c0ea809f0122 0x24611081d7041a 0x4da04fc1ad03ad 0xb3a014c1450052) (w 0x7bc0fa82d902ce 0x872063c2cd0562 0xec06241158396 0x43a062c0d3019e)) (q (w 0x74401440cf83e2 0x43e11081d88053 0xd7a08fc21f0695 0x1c414341d58442) (w 0x4ce112813283af 0x83a0ecc21f0509 0x7240dc420b8446 0x536112814c8373))) (q (q (w 0xd12107c2230519 0x4640144285800e 0xa1e07c820a8053 0x6740d0428d85fa) (w 0xac60f982ea8343 0x22167c0570655 0xcba044c17f0112 0x5a4086417f804a)) (q (w 0xc3c0f48310821b 0xc9e0d681fe85d7 0x4ee0ea813b021d 0x34a087c347021d) (w 0xcda006c00d0016 0xa4408f432b80ae 0x464007411f843e 0x2541b3832c8233)))) (q (q (q (w 0x6cc11d80a4843f 0xb7417a819d010a 0x70c0d44085843e 0x6a60058066814b) (w 0x19a10fc0db0489 0x8ee03c81398272 0x9161a4806b036d 0x22148c07b0335)) (q (w 0x894193432d8032 0x5840378196864f 0x91c0ce8244865f 0x43e087824c848b) (w 0x8ae15d822b0565 0xc3a126c3530631 0x6da159c2e301b6 0x7cc12b41b78692))) (q (q (w 0x57c00a811084af 0x6401a401581a6 0xd6016806c8033 0x3b203bc0770041) (w 0x72408c403b8076 0x27e112809e8233 0x2aa00ac1f50029 0x89c10f40ab83a2)) (q (w 0xcdc192801482bf 0x7260c38194802b 0x27e04f827903f9 0x7a40de826903f9) (w 0xb5416d82d3018e 0x22063c2d705b2 0x7a404f41d18182 0xbe417a8167037a))))))) (q (q (q (q (q (q (w 0xbdc15a82f105fa 0x7f60158330813f 0xcaa040c0810121 0x15c19d40918182) (w 0x87e08d817c80af 0x6ea112c06f0641 0x3b2113c1cb0132 0x86c06940ed83a2)) (q (w 0x746029833881a7 0x3b400d80070559 0x5c198400781de 0x7d402b401b81de) (w 0x34601f80d080af 0xa72003c01b000d 0x6e02c806d0062 0x6c02cc16d0409))) (q (q (w 0xa7c18b40ed83de 0x9a618c83130572 0xabc16482450205 0x93416c80b3042e) (w 0xabc17d83150632 0xb6c15e81788207 0x1ec073800c848b 0x7d4076806700da)) (q (w 0x80a00dc01b00be 0xc7c191819f021a 0x4fc0a082470496 0x6b405c81db0512) (w 0xb0202fc0e3042e 0x9c409a40ed851a 0x24089811b005a 0x3b41a1820a805b)))) (q (q (q (w 0x43619f800481db 0x84a076c0e301d9 0x53c196411b830e 0x174088806d02fa) (w 0x6c016413583ea 0x4fc086817a827f 0x4fe04a8238821b 0x27c1348343018e)) (q (w 0xa4c15283010206 0x1e403e801d034a 0x8bc0e8806f00f6 0x32410b80090682) (w 0x87c08d81b90036 0x1409840c7821a 0x9141a1813e8207 0x85c0b380e3013e))) (q (q (w 0xbec07c8210813f 0x27c18e82d90592 0x694180829304d2 0x1f400e82b706ba) (w 0x744036806f00f6 0x46c0dc80530682 0x27e06381890302 0x27c063c31b0011)) (q (w 0x644097409f8036 0x24033800500ae 0x17401a833900da 0x1600d809f03ea) (w 0x3f4003409f853a 0x1e400481fd011a 0x1740888067029e 0x6c002809f03ea))))) (q (q (q (q (w 0x6c06340058236 0x744081806c800f 0x140f7800700a6 0xd402b8008800f) (w 0x6c003805d02da 0x7bc02c829d000a 0x50c0ee4005800a 0x1600281c5000f)) (q (w 0x83c04a81b7048d 0x14e002829c806b 0x3f202bc1f5059d 0x1e40778135030e) (w 0x2400b802b04de 0x17402b833100ce 0x1402981f50036 0xa74015c257000b))) (q (q (w 0x73c00c817c80a7 0x174033807d04e6 0x1401580530662 0x39c06940198036) (w 0x640c8821d02ba 0x7cc02e806700f6 0x7cc02c8053000a 0x8fa002c053000a)) (q (w 0x9d41064019842e 0x5b4187401b842e 0x14e07c81d48057 0xa9c166835105b9) (w 0x1bc00282ed05ce 0x71c05d405780fa 0x66403e81dd03c2 0x80410982ea811b)))) (q (q (q (w 0xacc144824b0646 0x234186830f0552 0x1bc0b08005042e 0x8a046c19900fa) (w 0x14171402380b6 0x3e40388334812b 0x27e18882eb058e 0x3740c4818702c2)) (q (w 0x254015816f056e 0xa44115408d811a 0x2340ca4095800a 0x31e08080088177) (w 0x3e4105806f0335 0x62418882c705d6 0x23404a80bb0302 0xa74046c08d0392))) (q (q (w 0x1ec1158332812b 0xa8a05dc00500de 0x2e402f8087008e 0x1ec03e82b70552) (w 0x14171821700de 0xaec175828680bf 0x1ec16382e30622 0x66c0c0818900de)) (q (w 0x21e00281c9032a 0xa5419180db0401 0xc3418582eb029a 0x58410b81dd0372) (w 0x60400282e3061e 0x66404a81870622 0x21c046817500f6 0x12c026802c81a7)))))) (q (q (q (q (q (w 0x5d403d80d3039a 0x12e0468095010e 0xb0a026c0b90275 0xbf2043c2c5031a) (w 0xb6c02481d7007a 0x1417683070596 0x8d201ec07900de 0x63416f408d8092)) (q (w 0x81a04ac00505c2 0x37600280d381ca 0x7b414e40e380f6 0xbba071c04b01c6) (w 0xc040c6804903ae 0x3740254095812a 0x14c17b410380f6 0xf4024822d0582))) (q (q (w 0x1e400e829300ae 0xd740828249047a 0xc0410b806f00fa 0xbe402982fc807b) (w 0xd202bc2c105ee 0xb9415382cd033a 0x15c11682ed05ce 0x4dc08b806d0086)) (q (w 0x60403c8005007a 0x7ac0f6807b056e 0xd740828249047a 0x61c081821b03ba) (w 0x1bc03e804b01c6 0x14c1834035842e 0xf61628303060a 0xba2021c06f0119)))) (q (q (q (w 0xbb417382bf00a6 0x27405e803d0086 0x414124823d006a 0x1e40378005042e) (w 0x7b403082b70302 0x86c0ee835d00f6 0x12c07181870206 0x9f4174403580fa)) (q (w 0x36417682e7057e 0x1410b835d006a 0x60403e807900de 0x86c0ee807b056e) (w 0xce201ac1870206 0xd405581130026 0x40c0f581ed01c6 0x4e07181b90096))) (q (q (w 0x3640de819d0461 0xc24186831101f2 0xadc0ee830b0426 0x5f408b82e3058e) (w 0x85c081821b03d6 0x1ec03c806f000a 0x4c145804b0026 0x5b414e401381c6)) (q (w 0xd602580130336 0x4c0cd817301b9 0x3f401d403d8096 0x2dc0de8067010a) (w 0xc4401682a905a2 0xcc18681170616 0x3c00e8031004e 0x86c0f5806903ba))))) (q (q (q (q (w 0x61c0c48035007a 0x66c0b68199000a 0x34a00ec04b0026 0x7401a811903d6) (w 0x4c0cd816d02e6 0xd92009c0050096 0x4c09e80b9021e 0x9e0b78266803b)) (q (w 0xb6009813d034d 0x77c045834f0199 0x6bc0e180a5011e 0x7fc01b819d0612) (w 0x9fc191826d04be 0x92c0b58255020e 0x27c0c18185048e 0xadc14380f90176))) (q (q (w 0xc2c18682eb058e 0x1ec115830f05c6 0x1410b806f00f2 0x1cc143403182a6) (w 0xce0c08189058e 0x3cc01ac13905e5 0xadc03a81790382 0xcc0cb802702c2)) (q (w 0xacc0a382eb0552 0x14018830f061a 0x412018c3110026 0x52c03a81e30532) (w 0xcc013817b056e 0xacc0a380b10552 0xc340ef82eb0612 0x86c0f8830b0622)))) (q (q (q (w 0x4c00282170062 0x8401180c6804f 0x9c0e9814900fa 0xb42010c11b0026) (w 0x67402f802d0486 0xc3415480cf0612 0x51418782e30616 0x1401081230286)) (q (w 0x162010c1530026 0x86010802383da 0xa72013c0f90099 0x9c163402d8042) (w 0xc3418582a90622 0x6240168143028a 0x4f4013c181030e 0x50c18640318026))) (q (q (w 0x87400881f68067 0x4b4095812900da 0x1410f817b02fa 0x4c01680310042) (w 0x7606c801c8023 0x822010c0330025 0x7415b403181ca 0xb8c18582a90622)) (q (w 0x1401681450042 0x254043401d8026 0x7608d801c8043 0x1ec0b98027032d) (w 0x4c09e8011003a 0xb1c03880ec8023 0x604187831105d6 0x8200ec2b70312)))))))) (q (q (q (q (q (q (w 0xadc00e81890046 0x9640318000803b 0x484022804701d2 0x64163816902d6) (w 0x1e40e0820b0036 0xb8c05f80f700de 0xe40204001800a 0x58404f806502f6)) (q (w 0xbcc07d8001032e 0x8ac187831105d6 0x615b801d000a 0xa7401581ed0409) (w 0x22000c00103f2 0x1406180f10136 0x15414e40198022 0x19c034800b0032))) (q (q (w 0xd82005c0130326 0x53c00280790186 0x65c0ac8066800b 0x2c14e817b000a) (w 0x6e400840018002 0x14412840018002 0x440dc829d0002 0x1619480018236)) (q (w 0x552005c00102ad 0x409340118002 0x6600081248027 0x76200dc0010535) (w 0x4065401d8002 0x9e00082528043 0xd8a015c001046d 0x4150402d8002)))) (q (q (q (w 0xde00082188067 0x4ca01cc0010505 0x408f403b8002 0x106000815e807b) (w 0x2a000c001052d 0x88c188400b84c6 0x11603580188087 0x9ea021c11b0085)) (q (w 0x141a64047800a 0x136079804b8086 0xb2023c0b5008d 0x10c000405183ce) (w 0x884002828e8003 0xfc0614057837a 0x11e1148046807f 0x6aa002c0430009))) (q (q (w 0x2c01940598436 0x3440a8400b8216 0x16605380588067 0xc6202bc1e900ad) (w 0xb1a02fc2e706aa 0x10c01340618316 0x18e0d48068804f 0x37c07081fb0101)) (q (w 0x1a605c82aa80cb 0x13a035c17102b5 0x71c168407380f6 0x2fc132805080f3) (w 0x1ee02180fe80a3 0xaa010c0430041 0x10c016402b8086 0xde0218036805b))))) (q (q (q (q (w 0x2a01cc0430071 0x10c02f400b8086 0x10e021805080bf 0x146064809703c9) (w 0x36c18781ed0229 0x3cc080806f0096 0x1aa03ec05101de 0x36418c82b903da)) (q (w 0xfc03e804b01b6 0x32407780f101e6 0xfe028810100de 0x17c03481df062d) (w 0x14123821d03da 0x94080806f0192 0x15403680a9015e 0x9601f809900a2))) (q (q (w 0x940d8825b00a1 0x3aa012c051029e 0x35406b80ad009a 0xb8c04881f50182) (w 0x154080806d00de 0x9601780250012 0x9601281fd0509 0x15402d82810011)) (q (w 0xbe037806700de 0x91a01fc1ad0341 0x852002c07b000a 0x1c4163404d80c2) (w 0x8f40164051856e 0x86c003405583aa 0x1fc19982c6800f 0x6241b0405b80de)))) (q (q (q (w 0x8413b80bd05e6 0x65c0df80270482 0x7bc171803100b6 0x93c188820901ae) (w 0x3a010c11b004e 0x6cc08b8177031e 0xc3418581bd033a 0x4400381b90296)) (q (w 0x2c130835b05fe 0x46c188802b005a 0x5840b982b70092 0xc2418082e30042) (w 0x86c0f581ed03de 0x62407c82c68017 0x604005830f007a 0x36c193400f8622))) (q (q (w 0x8602182f28023 0x6d4079809301de 0x6e41858057037a 0x45c016835b0622) (w 0x89c010403182fa 0x3c1878031023a 0x86005815305d6 0xacc023832f0039)) (q (w 0x84168800b061e 0x76064800f0622 0xc040f880110611 0xbac0158323003a) (w 0xc9a008c00b061e 0xd1c0b1816500ca 0xdc01d8323047a 0xc24180802b005a)))))) (q (q (q (q (q (w 0xb8c0f981f505d6 0xc44005830f0022 0x4f408580448023 0x97417f821b03ba) (w 0x164168401d806e 0x4c00c801f0212 0x5f408e81170376 0xc2417f813d0436)) (q (w 0x3c01b825d003a 0x7740a382a903be 0x4418680070436 0x94168400782a6) (w 0x24c02180a105e6 0x7d4171821b0376 0x9c11981f10612 0x67413280388027))) (q (q (w 0xc2417580130616 0x2c4003830103e2 0x3c008830d03be 0x1e08d800b0436) (w 0x2005c0770011 0x4605a800f844a 0x1d41a0800b0551 0x2e15b806f00a2)) (q (w 0x3dc07a804d0621 0xcf4044401381e6 0x406b806f0682 0x5fc15480b9000a) (w 0x4c003801105a2 0x35c002401180ba 0x77c0a180b1002a 0x4c15881c703ba)))) (q (q (q (w 0x51c154401585e6 0x6605880b303c2 0x54168400f801e 0x4c008830d001e) (w 0xc32007c05d05e6 0x77a008c0b50032 0x56058801100f2 0x1c06b82070565)) (q (w 0xbcc009804a8033 0x8c18780db003b 0xb440088040803f 0x8c187801f004a) (w 0x3400b8008803f 0x3f407380c101de 0x46c198807306c2 0x17401180070146))) (q (q (w 0x3600f82e3001e 0x3e06480190039 0x3cc07c823b058d 0x5e08d83110096) (w 0x3e0648019001e 0x5ea00ec0070065 0x740bd401f8312 0xc44008801a8043)) (q (w 0x7400f82c70236 0x3c171801701ae 0x54186401b801a 0x89c18580550002) (w 0x840c0801b05a2 0x7400f82c701f2 0x46c188801701ae 0x5e00782e3001a))))) (q (q (q (w 0xbfa00dc00706d1 0x68c185810b0052 0x2e4154801b007e 0x54062830d0106) (w 0xac00080d704d6 0x1c15883090096 0xbcc009800f05c6 0x3600b800d0602)) (q (w 0x3416880110001 0x600b82f30026 0x6040c48053058d 0xcfc0e5830b023a) (w 0xc44016823d043a 0x1c1ac830d0236 0x1c0178000800f 0x3cc0098034800f))) (q (w 0x40378019000a 0x1600382d10022 0x1bc1a080630011 0x2a003c0050002) (w 0x40378003009e 0x5000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1768377 : (runProg 5 (evenMask 217) (s1768377,get4 s1768377 0) p1768377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h114 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u45 := (R u109 Z2276 109)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1768377 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z3094 u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3835,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R u114 Z4117 114),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,Z2329⟩,⟨⟨(R u79 Z328 79),(R u63 Z3266 63),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3885,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R u34 Z1922 34),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z3579,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1273,Z3945,Z1273,Z1273⟩,Z2030,Z2768⟩,⟨⟨Z562,Z3719,Z562,Z562⟩,⟨(R u32 Z1412 32),Z4039,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2223,(R (R (R Z2911 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z960,Z3860,Z960,Z960⟩,⟨Z1746,(R u114 Z4142 114),Z1746,Z1746⟩,(R u112 (R u109 Z2359 109) 112)⟩,⟨⟨Z336,(R u63 (R u32 Z3273 32) 63),Z336,Z336⟩,⟨Z1158,(R u114 Z3911 114),Z1158,Z1158⟩,Z1985,(R (R Z2642 u113 113) u116 116)⟩,⟨⟨Z522,Z3615,Z522,Z522⟩,⟨Z1341,Z3959,Z1341,Z1341⟩,(R (R Z2060 u100 100) u102 102),(R u127 Z2846 127)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),Z3784,(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R Z1470 u31 31) u61 61),Z4046,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2239,(R u57 Z2966 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3201 u61 61),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z981 18),Z3874,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4152 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,(R u112 Z2474 112)⟩,⟨⟨(R u79 Z344 79),Z3335,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1182,Z3922,Z1182,Z1182⟩,Z2000,Z2700⟩,⟨⟨(R u79 Z545 79),Z3620,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1390 u95 95),(R u114 Z4027 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R (R Z2114 u97 97) u106 106) u121 121),(R u127 Z2852 127)⟩,⟨⟨(R u32 Z789 32),Z3803,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z4054,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩,Z2259,(R u127 Z3061 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,Z3881,Z1064,Z1064⟩,⟨(R u109 Z1892 109),Z4160,(R u109 Z1892 109),(R u109 Z1892 109)⟩,(R (R u112 (R Z2485 u111 111) 112) u128 128)⟩,⟨⟨(R u65 Z441 65),Z3536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1202 32),Z3935,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R Z2009 u111 111),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u79 Z555 79),Z3641,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1400 32),Z4032,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2200,(R Z2883 u55 55)⟩,⟨⟨(R u112 (R u79 Z807 79) 112),Z3828,(R u112 (R u79 Z807 79) 112),(R u112 (R u79 Z807 79) 112)⟩,⟨(R u32 Z1516 32),Z4061,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3096 u59 59),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z3837,Z917,Z917⟩,⟨(R u32 (R Z1630 u31 31) 32),Z4119,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,Z2348⟩,⟨⟨(R u79 Z331 79),(R u63 (R u32 Z3268 32) 63),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3886,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1958,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z3949,(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R u112 Z2045 112),(R u127 Z2837 127)⟩,⟨⟨Z626,Z3722,Z626,Z626⟩,⟨(R u32 Z1413 32),(R u114 Z4043 114),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2226,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3198 u61 61),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z3861,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1763,(R u114 Z4144 114),Z1763,Z1763⟩,(R u112 Z2371 112)⟩,⟨⟨(R u79 Z340 79),Z3327,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1161,Z3913,Z1161,Z1161⟩,Z1987,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u79 Z539 79),Z3616,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3960,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,Z2064,(R u127 Z2847 127)⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z3787,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R (R Z1494 u77 77) u95 95),Z4048,(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,Z2243,(R u127 Z3049 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z3875,Z1023,Z1023⟩,⟨(R (R Z1796 u97 97) u100 100),Z4153,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩,(R u112 Z2476 112)⟩,⟨⟨(R u79 Z346 79),Z3339,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1190 32),Z3923,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R Z2005 u111 111),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u79 Z550 79),Z3633,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1392 u95 95),Z4028,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2170,Z2859⟩,⟨⟨(R u32 Z791 32),Z3823,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1500,(R u114 Z4058 114),Z1500,Z1500⟩,(R u112 Z2268 112),(R u127 Z3062 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u127 Z3257 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1069,Z3882,Z1069,Z1069⟩,⟨(R u109 Z1893 109),Z4164,(R u109 Z1893 109),(R u109 Z1893 109)⟩,(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨⟨(R u65 Z446 65),Z3538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z3938,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R Z2010 u111 111),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u79 Z556 79),Z3644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1401 32),Z4033,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2219 u111 111),(R Z2884 u55 55)⟩,⟨⟨(R u112 (R u79 Z810 79) 112),Z3829,(R u112 (R u79 Z810 79) 112),(R u112 (R u79 Z810 79) 112)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z4063,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3118 u116 116) u122 122) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3858,Z935,Z935⟩,⟨(R u32 (R Z1631 u31 31) 32),Z4120,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,Z2349⟩,⟨⟨(R u79 Z334 79),(R u63 Z3269 63),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3900,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R Z1979 u55 55),Z2639⟩,⟨⟨Z515,Z3613,Z515,Z515⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z3950,(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u112 Z2046 112),(R u127 Z2840 127)⟩,⟨⟨(R Z720 u77 77),Z3756,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z4044,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2231,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3199 u61 61),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z3868,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1768 u33 33),(R u114 Z4146 114),(R Z1768 u33 33),(R Z1768 u33 33)⟩,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z341 79),Z3328,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,Z3914,Z1167,Z1167⟩,Z1988,Z2652⟩,⟨⟨(R u79 Z543 79),Z3617,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1366 u31 31) u59 59),Z4017,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R (R Z2086 u33 33) u45 45),(R u127 Z2849 127)⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z3799,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),Z4049,(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z1496 u77 77) u95 95) u125 125)⟩,(R u112 Z2255 112),(R u127 Z3050 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3229 u118 118) u122 122) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z3876,Z1038,Z1038⟩,⟨(R u34 Z1810 34),Z4156,(R u34 Z1810 34),(R u34 Z1810 34)⟩,(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨⟨Z349,Z3341,Z349,Z349⟩,⟨(R u32 Z1191 32),Z3924,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2006 u111 111),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u79 Z551 79),Z3637,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1393 u95 95),Z4029,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2193 u59 59),(R Z2880 u55 55)⟩,⟨⟨(R u32 Z794 32),Z3826,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1503 32),Z4059,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R (R Z2273 u100 100) u106 106),(R u127 Z3063 127)⟩⟩,⟨⟨⟨Z300,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z300,Z300⟩,⟨(R (R Z1072 u81 81) u86 86),Z3883,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1901 u97 97) u102 102),Z4167,(R (R Z1901 u97 97) u102 102),(R (R Z1901 u97 97) u102 102)⟩,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z447 65),Z3543,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,Z3943,Z1235,Z1235⟩,Z2011,Z2755⟩,⟨⟨(R u79 Z557 79),Z3684,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,(R Z2221 u111 111),(R (R (R Z2906 u116 116) u118 118) u128 128)⟩,⟨⟨(R u112 (R u79 Z812 79) 112),Z3830,(R u112 (R u79 Z812 79) 112),(R u112 (R u79 Z812 79) 112)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z4064,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),(R Z3092 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z937,Z3859,Z937,Z937⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4123,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u112 (R u109 Z2358 109) 112)⟩,⟨⟨(R u79 Z335 79),(R u63 (R u32 Z3271 32) 63),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1156,Z3901,Z1156,Z1156⟩,(R Z1982 u55 55),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z520,Z3614,Z520,Z520⟩,⟨(R u18 Z1299 18),(R u114 Z3954 114),(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u112 Z2057 112),(R u127 Z2841 127)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),Z3763,(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z4045,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2233,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3200 u61 61),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z974 18),Z3873,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1789,(R u114 Z4150 114),Z1789,Z1789⟩,(R u112 Z2472 112)⟩,⟨⟨(R u79 Z343 79),Z3331,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,Z3916,Z1171,Z1171⟩,Z1997,(R Z2670 u50 50)⟩,⟨⟨(R u79 Z544 79),Z3619,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1389 u95 95),Z4023,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u109 Z2103 109),(R u127 Z2850 127)⟩,⟨⟨Z777,Z3801,Z777,Z777⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),Z4053,(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩,(R u112 Z2256 112),(R u127 Z3051 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u63 Z3235 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,Z3880,Z1063,Z1063⟩,⟨Z1852,Z4158,Z1852,Z1852⟩,(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨⟨(R u1 Z426 1),Z3496,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1192,(R u114 Z3933 114),Z1192,Z1192⟩,(R Z2008 u111 111),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z554,Z3639,Z554,Z554⟩,⟨Z1394,Z4030,Z1394,Z1394⟩,(R Z2195 u59 59),(R Z2881 u55 55)⟩,⟨⟨(R u79 Z805 79),Z3827,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u32 Z1504 32),Z4060,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3068 u121 121)⟩⟩,⟨⟨⟨Z310,(R u63 Z3265 63),Z310,Z310⟩,⟨(R u18 Z1087 18),Z3884,(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R u34 Z1916 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u65 Z452 65),Z3572,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u57 Z1248 57),Z3944,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2027,Z2767⟩,⟨⟨Z558,Z3703,Z558,Z558⟩,⟨(R u32 Z1407 32),Z4038,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R Z2222 u111 111),(R (R (R Z2907 u116 116) u118 118) u128 128)⟩,⟨⟨(R u112 Z816 112),Z3833,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u114 Z4107 114),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z3093 u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1768377 ok1768377)
