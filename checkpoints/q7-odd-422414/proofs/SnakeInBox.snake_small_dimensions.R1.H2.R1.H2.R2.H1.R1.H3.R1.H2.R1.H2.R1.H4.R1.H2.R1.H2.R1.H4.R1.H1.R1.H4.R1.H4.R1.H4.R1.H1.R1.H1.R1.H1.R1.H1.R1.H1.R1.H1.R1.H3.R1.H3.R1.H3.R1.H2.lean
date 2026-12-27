import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436636262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174686383) (lf 136903762026649) (lf 3457291)) (node (lf 3154239495) (lf 16711688377) (lf 1585337444088873040) (lf 3408207)) (node (lf 3959660571) (lf 15638012103) (lf 130307900334283) (lf 3277173)) (node (lf 15503515783) (lf 132506252353737) (lf 134156727894226) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 15033213024) (lf 11208351879) (lf 11208351879)) (lf 63225878470707) (lf 1558296054712582170) (lf 3227941)) (node (lf 7674638256168252833928) (lf 1581213) (lf 1859683) (lf 3440987)) (node (lf 981870491076804746) (lf 129207314768011) (lf 132507057873101) (lf 3539327)) (node (lf 1400875) (lf 7718199315) (lf 70926621122665) (lf 13087653934))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 53332555816989) (lf 3162419)) (node (lf 14161436819) (lf 811075) (lf 1612345848116068390) (lf 3359079)) (node (lf 19193348110) (lf 14027432077) (lf 70926084153393) (lf 133050571571216)) (node (lf 128654538793098) (lf 7852499029) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 24740957921293) (lf 35737953558581) (lf 14832853149) (lf 3375425)) (node (lf 1261056277933662216) (lf 6912811079) (lf 16712016103) (lf 3178861)) (node (lf 417827) (lf 6510223433) (lf 1085498367919587504) (lf 136349643374616)) (node (lf 792729753094504590) (lf 22951903302) (lf 8657969217) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 12953460881) (lf 136903761928345) (lf 3424537)) (node (lf 79174434898054) (lf 32439015923739) (lf 123710025179345) (lf 3539279)) (node (lf 3959644179) (lf 15638143177) (lf 129207851638955) (lf 3375481)) (node (lf 127005875298439) (lf 1008921229187940496) (lf 133605831098546) (lf 1597475))) (node (node (node (lf 13356032135) (lf 133055940280416) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 122610245066955) (lf 3211559)) (node (lf 5570256915) (lf 175926222979120) (lf 133606435250403) (lf 3244381)) (node (lf 1279038238836817932) (lf 1679437) (lf 16175194347) (lf 85771570872336)) (node (lf 58826892337163) (lf 120410819158163) (lf 70926621024345) (lf 126455514972206))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 1396146674501828646) (lf 53332555702301) (lf 3359031)) (node (lf 29139004497941) (lf 1859779) (lf 1071984270166999206) (lf 3506535)) (node (lf 106113677893777) (lf 5436432455) (lf 13577312604388730732592) (lf 95667712540696)) (node (lf 7315234859) (lf 14295916693) (lf 16443613405) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 123709890863261) (lf 3522881)) (node (lf 119307817394325) (lf 6912794631) (lf 16175145161) (lf 3285391)) (node (lf 1368103) (lf 6510223377) (lf 1990771) (lf 102265050841116)) (node (lf 1071952929991475342) (lf 5973385241) (lf 3187075) (lf 12885729344)))) (node (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 1080969475564880016) (lf 1117015867454455960) (lf 3359007)) (node (lf 88520417992841) (lf 1414162721943142426) (lf 123709890961569) (lf 3408215)) (node (lf 6107389979) (lf 7181279307) (lf 1062978719843958954) (lf 3219847)) (node (lf 1908903) (lf 1728595) (lf 13724904574675183108148) (lf 15704342563))) (node (node (node (lf 1188989885655097350) (lf 16107044965) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 133602945163411) (lf 8191345281055680184474) (lf 3309867)) (node (lf 10403094675) (lf 1441222253865271344) (lf 827491) (lf 3375457)) (node (lf 10805813403) (lf 6241787981) (lf 16040943791) (lf 105562780467216)) (node (lf 58827831861259) (lf 1089987672217763986) (lf 13872528070710125199448) (lf 136351119769646))) (node (node (lf 13624254603) (lf 101717107957911) (lf 123709890978005) (lf 3506487)) (node (lf 116558702747794) (lf 1745091) (lf 1071983720075411622) (lf 3309929)) (node (lf 123705863905425) (lf 183623811153990) (lf 132507192107217) (lf 13087473688)) (node (lf 26941189316623) (lf 16443482325) (lf 16376496348) (lf 119859250413626))) (node (node (lf 1140973575) (lf 66524816023577) (lf 15034212570) (lf 3227973)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 59930564976683) (lf 3506545)) (node (lf 56628540137479) (lf 62127843418129) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 62125695688749) (lf 8120901705) (lf 3326211) (lf 133053792796736)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 32439150206995) (lf 51133398212635) (lf 3490079)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 1013431976714764448) (lf 3539287)) (node (lf 120407060603019) (lf 99740291233316286277107722) (lf 62129722712109) (lf 3408255)) (node (lf 1515657) (lf 63228026200147) (lf 16443662549) (lf 100067235512366))) (node (node (node (lf 13490069641) (lf 131956831289446) (lf 13490069641) (lf 13490069641)) (lf 133053122240658) (lf 999919527894007962) (lf 3440943)) (node (lf 12013723795) (lf 106115221553312) (lf 1892455) (lf 3539297)) (node (lf 19193348110) (lf 14832738507) (lf 70926084186217) (lf 9664503824)) (node (lf 129205167055019) (lf 6241820755) (lf 136905641238745) (lf 13087719478))) (node (node (lf 11476885643) (lf 101167352135830) (lf 14832853205) (lf 3473723)) (node (lf 100065692762246) (lf 116561924391106) (lf 136905372803303) (lf 3441003)) (node (lf 1008894837687255184) (lf 1712209) (lf 132507057856689) (lf 126454038577176)) (node (lf 1360113478899384334) (lf 5973368903) (lf 8658034801) (lf 128655343566906))) (node (node (lf 3154239499) (lf 12416639129) (lf 12987084341976316444752) (lf 3162443)) (node (lf 7969822190145161560200) (lf 7047159881) (lf 1630362445917274154) (lf 3473779)) (node (lf 11745419399) (lf 101553901350691461164236816) (lf 134706483716307) (lf 128653330300956)) (node (lf 62126769446957) (lf 66526963769417) (lf 3514795) (lf 15033172035))))) (node (node (node (node (node (lf 1138823) (lf 15704342595) (lf 1138823) (lf 1138823)) (lf 106114751783057) (lf 136904298930377) (lf 3375377)) (node (lf 385039) (lf 136902151184537) (lf 123710025212121) (lf 3440975)) (node (lf 6107144219) (lf 14564335817) (lf 130307900334251) (lf 3309941)) (node (lf 100617059360903) (lf 123709085524113) (lf 134156727894194) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 63225610002451) (lf 1558295504352788506) (lf 3260709)) (node (lf 1204243) (lf 12886425756) (lf 63229100089443) (lf 3473755)) (node (lf 981886983818403986) (lf 981896882577490058) (lf 15906726093) (lf 3309953)) (node (lf 32438747504683) (lf 63228026183699) (lf 70926621122649) (lf 119858445107246))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 11363716797751741530132) (lf 51133398294557) (lf 3309875)) (node (lf 7748434236364146507923) (lf 1630403) (lf 1612345298024710182) (lf 3408231)) (node (lf 88521223381137) (lf 15906611405) (lf 62129454063665) (lf 136349106503696)) (node (lf 128655344099466) (lf 14564368595) (lf 136905573990584) (lf 128655075131446))) (node (node (lf 42333143965709) (lf 31339772813337) (lf 15101305045) (lf 3440961)) (node (lf 119307280507029) (lf 843847) (lf 15638257865) (lf 3244397)) (node (lf 811043) (lf 7583965257) (lf 1085498367919390896) (lf 10469269532)) (node (lf 1071953480082866342) (lf 1777753) (lf 8657838145) (lf 13087801408)))) (node (node (node (node (lf 1597579) (lf 16241279043) (lf 1597579) (lf 1597579)) (lf 16174817457) (lf 1008925627771322520) (lf 3244315)) (node (lf 95667109314694) (lf 172627285393450) (lf 123710025179297) (lf 3244369)) (node (lf 6107127827) (lf 8560262142083443769480) (lf 1071986469458690250) (lf 3424633)) (node (lf 1450151) (lf 1080978823225868432) (lf 2007157) (lf 14630469667))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 92487031319405306755432466) (lf 122610245001371) (lf 3309863)) (node (lf 5570453523) (lf 1441222253865271344) (lf 128658297348290) (lf 3293533)) (node (lf 10478164980977407000588) (lf 5436448843) (lf 16175194343) (lf 95667175669776)) (node (lf 32438747488267) (lf 133605361344659) (lf 70926621024313) (lf 128654538260526))) (node (node (lf 80396297311661228071944203) (lf 170428060852274) (lf 12839366271999406669900) (lf 3408183)) (node (lf 46731190542357) (lf 11953940565911115726914) (lf 8781695141208057757862) (lf 3539303)) (node (lf 123705863938193) (lf 5436432399) (lf 13577380161132188794928) (lf 100065759117336)) (node (lf 7315267629) (lf 14832836821) (lf 2007277) (lf 105565599039546))) (node (node (lf 112159850864778) (lf 35737953542169) (lf 15101304989) (lf 3547567)) (node (lf 119307280490633) (lf 109964519030918) (lf 16712016073) (lf 3375473)) (node (lf 30239724199943) (lf 7583965201) (lf 64329148555347) (lf 105563585773596)) (node (lf 1450033) (lf 6510288969) (lf 3195139) (lf 126456722931776)))) (node (node (node (node (lf 4764803079) (lf 123159932829786) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 1794139) (lf 3408159)) (node (lf 114909770817679) (lf 12550824107) (lf 123709890896033) (lf 3424599)) (node (lf 50031738707987) (lf 7181393995) (lf 1071985919098699946) (lf 3416479)) (node (lf 1515697) (lf 6107603027) (lf 13724918087123332661300) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 133603213598867) (lf 999920078253867162) (lf 3326251)) (node (lf 12013707411) (lf 12953526449) (lf 860261) (lf 3440993)) (node (lf 121506572181645) (lf 7315529805) (lf 16040911023) (lf 13087408144)) (node (lf 90067113590792198824411146) (lf 1089990970752647314) (lf 13872528070710125199416) (lf 102266795671606))) (node (node (lf 10403045515) (lf 100617327796375) (lf 123709890977997) (lf 3522871)) (node (lf 100615582834835) (lf 1679561) (lf 1908841) (lf 3342697)) (node (lf 123708011454617) (lf 183623811153934) (lf 132507192074417) (lf 119856968712216)) (node (lf 25841409253391) (lf 14832803989) (lf 3129472) (lf 123157785346106))) (node (node (lf 3154255887) (lf 12953526455) (lf 1843297) (lf 3260741)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 58830516477995) (lf 3539313)) (node (lf 10846928735012479320070) (lf 62128917192777) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 35737416622097) (lf 5973286937) (lf 3350935) (lf 136352327729216)))) (node (node (node (node (lf 11208302727) (lf 131956025983066) (lf 11208302727) (lf 11208302727)) (lf 63225878454323) (lf 50033349713947) (lf 3522847)) (node (lf 7674638247921714299016) (lf 12953542813) (lf 1013431976714698912) (lf 3211609)) (node (lf 120409073868947) (lf 129207314784459) (lf 13429720636300764741676) (lf 3441023)) (node (lf 1908921) (lf 63227623530515) (lf 16712114389) (lf 102266258800686))) (node (node (node (lf 13490135177) (lf 133056342933606) (lf 13490135177) (lf 13490135177)) (lf 133053390676114) (lf 1810525) (lf 3457327)) (node (lf 14161207443) (lf 581699) (lf 57731273252903) (lf 3162467)) (node (lf 2342938) (lf 15906480331) (lf 62129722695729) (lf 126453501706256)) (node (lf 129204361715851) (lf 7852433491) (lf 136905641238713) (lf 119858981978166))) (node (node (lf 13624369291) (lf 101167352037526) (lf 121510733455517) (lf 3506491)) (node (lf 1253401) (lf 1630279) (lf 132506789404873) (lf 3457387)) (node (lf 1008911880453062800) (lf 6510223437) (lf 132507057660081) (lf 128653061865496)) (node (lf 1360112928808026126) (lf 188022394601542) (lf 8658034785) (lf 131953878499386))) (node (node (lf 122891) (lf 16711622839) (lf 1585320401323098192) (lf 3244363)) (node (lf 1269787) (lf 5973286921) (lf 1630361895557480490) (lf 3506547)) (node (lf 15503581351) (lf 132506252353741) (lf 134706483716275) (lf 131951865233436)) (node (lf 62126769446929) (lf 103972048137830297449857048) (lf 3547567) (lf 15033983072))))) (node (node (node (node (node (lf 1204359) (lf 15705071722) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 123709622395033) (lf 3457297)) (node (lf 96216999387275) (lf 16711622809) (lf 123710025212113) (lf 3457359)) (node (lf 32437539397643) (lf 15638077641) (lf 130307900137643) (lf 3342709)) (node (lf 127005875364007) (lf 132505178546321) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 128657893703776) (lf 11208417415) (lf 11208417415)) (lf 63225878437907) (lf 122610379350227) (lf 3309861)) (node (lf 5570207763) (lf 1581121) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 981886983818403978) (lf 1053954476615417994) (lf 16175177933) (lf 3342721)) (node (lf 58827026571307) (lf 102158438020455122562727954) (lf 70926621122617) (lf 123156980039726))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 1499191) (lf 51133398229021) (lf 3326259)) (node (lf 15944596496403) (lf 1663171) (lf 131407277777123) (lf 3424615)) (node (lf 106113677893785) (lf 15906480269) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 1053944579064422538) (lf 14832804051) (lf 136904768684216) (lf 131953610063926))) (node (node (lf 86321394720907) (lf 35737953558553) (lf 123709890928797) (lf 3473729)) (node (lf 88520954929289) (lf 581639) (lf 136905372803273) (lf 3309933)) (node (lf 434221) (lf 5436416017) (lf 1085498367650955440) (lf 95667980976156)) (node (lf 1071953480082866318) (lf 6510288981) (lf 14167680478939081080896) (lf 119859653066816)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 16174686353) (lf 1117015867454554264) (lf 3391773)) (node (lf 44531361882121) (lf 172627285393434) (lf 123710025113761) (lf 3342675)) (node (lf 3959644171) (lf 1663051) (lf 1071986469458690218) (lf 3449251)) (node (lf 1515687) (lf 1080987069898653840) (lf 66528306159701) (lf 15033172003))) (node (node (node (lf 13745036271623) (lf 15435874405) (lf 13745036271623) (lf 13745036271623)) (lf 102816619585683) (lf 120410684874907) (lf 3162411)) (node (lf 10109185075051814354963) (lf 175930450911288) (lf 133056343859394) (lf 3342685)) (node (lf 1279072873654468628) (lf 6241755211) (lf 16175194287) (lf 100065222246416)) (node (lf 58827831894059) (lf 1089990970819895490) (lf 70926620893241) (lf 131953073193006))) (node (node (lf 9597722763) (lf 170428060852262) (lf 12839352759550854397980) (lf 3424567)) (node (lf 86321931657363) (lf 1646787) (lf 1044962122311188646) (lf 3178857)) (node (lf 123708011454621) (lf 5436399631) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 1433647) (lf 16443449557) (lf 2007261) (lf 12482797626))) (node (node (lf 112160656171146) (lf 66524816023605) (lf 14832738461) (lf 3178821)) (node (lf 119307817394313) (lf 126457193447558) (lf 1117024664621465800) (lf 3457393)) (node (lf 56628540203047) (lf 62128917192781) (lf 64329148424243) (lf 10469531676)) (node (lf 35737416622125) (lf 8120967257) (lf 3227907) (lf 128655746220096)))) (node (node (node (node (lf 2617368583) (lf 14630559834) (lf 2617368583) (lf 2617368583)) (lf 32439284441139) (lf 51133398278219) (lf 3440927)) (node (lf 114908697043081) (lf 12550824091) (lf 123709622460577) (lf 3473751)) (node (lf 85232590957988797898440714) (lf 6107521035) (lf 1941613) (lf 3359103)) (node (lf 1450121) (lf 7718215763) (lf 16712114419) (lf 16241279011))) (node (node (node (lf 10268844169) (lf 16643981413) (lf 10268844169) (lf 10268844169)) (lf 102266796662930) (lf 999920078253801626) (lf 3359023)) (node (lf 14161191059) (lf 12953526433) (lf 893029) (lf 3490145)) (node (lf 14832345237) (lf 7315628109) (lf 1080995317913796782) (lf 119856431841296)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 13872528070710125068344) (lf 105565330604086))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 15101305051) (lf 3391803)) (node (lf 100615582834823) (lf 1745097) (lf 66528037642343) (lf 3359083)) (node (lf 123708011454609) (lf 183623811121166) (lf 132507191877809) (lf 123155503644696)) (node (lf 1360113478899417126) (lf 16443416725) (lf 1958111) (lf 12483076154))) (node (node (lf 139279) (lf 106115288719513) (lf 53332555800657) (lf 3293509)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 1630362445917470794) (lf 3391859)) (node (lf 10847144907794593103878) (lf 53331750363153) (lf 1666395641519685682) (lf 10469810204)) (node (lf 62126769446959) (lf 8120901657) (lf 3449251) (lf 14630469699)))) (node (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 63225475784723) (lf 1558296054712647754) (lf 3178789)) (node (lf 7674638256168252850316) (lf 1581243) (lf 1013431976446263456) (lf 3359067)) (node (lf 120409073868939) (lf 120410282221707) (lf 13429734148748914294828) (lf 3473791)) (node (lf 1908873) (lf 7718264915) (lf 136355885498580) (lf 105564793733166))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 53332555817045) (lf 3506479)) (node (lf 12013756563) (lf 614467) (lf 1612345848116297798) (lf 3309923)) (node (lf 19193348110) (lf 14832771277) (lf 70926084186193) (lf 128652524994576)) (node (lf 129205167022219) (lf 6241853525) (lf 136905641107641) (lf 123157516910646))) (node (node (lf 13624500363) (lf 100617260679318) (lf 14832853197) (lf 3522875)) (node (lf 1261056275853246472) (lf 598087) (lf 16175145191) (lf 3506539)) (node (lf 319523) (lf 7583965261) (lf 132506789224625) (lf 131951596797976)) (node (lf 97318524477583) (lf 22951952466) (lf 8658034753) (lf 133053390143546))) (node (node (lf 3154239495) (lf 136901614297241) (lf 1585337444088905816) (lf 3342667)) (node (lf 1946378259) (lf 14027399367) (lf 131407546245347) (lf 3539315)) (node (lf 12282290311) (lf 123709085556881) (lf 134706483585203) (lf 133051376877596)) (node (lf 12953460911) (lf 136904298930389) (lf 3383707) (lf 1597541))))) (node (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 132503030849681) (lf 136904298930329) (lf 3424531)) (node (lf 96216999387271) (lf 1531963) (lf 123710025212065) (lf 3490127)) (node (lf 50031738724379) (lf 14027399305) (lf 131407411962027) (lf 3252619)) (node (lf 127005338427527) (lf 132506252353681) (lf 1099011914909499570) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 121510733439179) (lf 3326245)) (node (lf 3422773267) (lf 70922862534705) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 1286173) (lf 1053962173196812426) (lf 131957302051020) (lf 83572547584016)) (node (lf 58827831877675) (lf 133605361361107) (lf 66528305946681) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 136355548954736) (lf 5033385995) (lf 5033385995)) (lf 31339772796967) (lf 53332555767837) (lf 3391797)) (node (lf 46732801122323) (lf 1728707) (lf 1071984270166999238) (lf 3457383)) (node (lf 123705863938201) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 10200834072)) (node (lf 3288703019) (lf 16443416787) (lf 1121530463204868280) (lf 133053121708086))) (node (node (lf 112710479093899) (lf 66524816023607) (lf 15101305037) (lf 3506497)) (node (lf 119307817394327) (lf 6912794631) (lf 16712081641) (lf 3342701)) (node (lf 1315106070263595042) (lf 7584096337) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 1071953480082833550) (lf 8120901717) (lf 3162371) (lf 123158187999296)))) (node (node (node (node (lf 106662426919046) (lf 16643981379) (lf 106662426919046) (lf 106662426919046)) (lf 132504104607889) (lf 1117012018828214424) (lf 3490077)) (node (lf 10035389090457605750792) (lf 172627285327898) (lf 123709890961617) (lf 3359063)) (node (lf 6107127819) (lf 6107537483) (lf 1071986469458493610) (lf 3187075)) (node (lf 1368201) (lf 1080987069898621072) (lf 66528305913909) (lf 15435874339))) (node (node (node (lf 40133852274697) (lf 15704342629) (lf 40133852274697) (lf 40133852274697)) (lf 133603213631667) (lf 999920078253867210) (lf 3244331)) (node (lf 10134659219) (lf 175930450911280) (lf 133056612294850) (lf 3318163)) (node (lf 1279072873654468620) (lf 7315497035) (lf 16040943847) (lf 102264245534736)) (node (lf 58827026554891) (lf 981901281160872082) (lf 66527500640313) (lf 133052584837166))) (node (node (lf 11476770955) (lf 170427993702438) (lf 12839366271999003951132) (lf 3473719)) (node (lf 117108525703317) (lf 1679555) (lf 1071984270166769830) (lf 3211625)) (node (lf 106113677861009) (lf 5033746447) (lf 132507192107241) (lf 105563317338136)) (node (lf 26941189349391) (lf 14564368533) (lf 1941725) (lf 13087752250))) (node (node (lf 1171471) (lf 66524279119897) (lf 15101321435) (lf 3195205)) (node (lf 6789122479188201341064) (lf 1646665) (lf 1925227) (lf 3482023)) (node (lf 56628003266567) (lf 53331750395921) (lf 63228563054643) (lf 13087506460)) (node (lf 26941189365777) (lf 6510288921) (lf 3293443) (lf 131954281152576)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 63225610018867) (lf 51133398278171) (lf 3473695)) (node (lf 6493974569610265067656) (lf 12550758555) (lf 1013431976714764496) (lf 3490135)) (node (lf 120407060603027) (lf 7181262859) (lf 62129722712141) (lf 3383707)) (node (lf 1908913) (lf 5704933395) (lf 136905641320661) (lf 16643981347))) (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 133053390700723) (lf 990912328639266970) (lf 3408175)) (node (lf 10403111059) (lf 12953460897) (lf 958565) (lf 3514795)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 1974385) (lf 123154966773776)) (node (lf 102816082649227) (lf 5973385299) (lf 13872528070709319761976) (lf 12214362166))) (node (node (lf 13624270987) (lf 101167352135846) (lf 123709890977949) (lf 3440955)) (node (lf 83573018345606) (lf 1745101) (lf 13282196226605860028488) (lf 3391851)) (node (lf 864779649611399312) (lf 183623408467982) (lf 132507057856721) (lf 10201374744)) (node (lf 1360113478899417102) (lf 9003002018649834406036) (lf 1949918) (lf 126456320278586))) (node (node (lf 3154255887) (lf 136902151184567) (lf 70925010280529) (lf 3342661)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 1630362445917470762) (lf 3424627)) (node (lf 12282355879) (lf 62127843385361) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 62125695688721) (lf 66526963769429) (lf 3482023) (lf 14631329882)))) (node (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 32439284424723) (lf 1558296054712647706) (lf 3195173)) (node (lf 7674638256168252850312) (lf 1532061) (lf 1013430876934635680) (lf 3391835)) (node (lf 837755303000948874) (lf 129206375243915) (lf 16175177963) (lf 3506559)) (node (lf 1044936280432230536) (lf 6107586579) (lf 2039929) (lf 11677491246))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 7852171315) (lf 53332555817037) (lf 3522863)) (node (lf 14161240211) (lf 680003) (lf 1612345848116297766) (lf 3342691)) (node (lf 2342926) (lf 15906513101) (lf 70926084186161) (lf 131951059927056)) (node (lf 102266259726474) (lf 7852466261) (lf 136905574121688) (lf 12214640694))) (node (node (lf 15944059559947) (lf 1515577) (lf 121510733389981) (lf 3350935)) (node (lf 1261056277933662228) (lf 6912811079) (lf 136904835915977) (lf 3539307)) (node (lf 352291) (lf 5436448785) (lf 1085498367919587536) (lf 133051108442136)) (node (lf 96218744414351) (lf 22951952454) (lf 8657969249) (lf 136351925076026))) (node (node (lf 122887) (lf 12953526425) (lf 1585337444088905808) (lf 3359055)) (node (lf 1946378251) (lf 14564270279) (lf 131407546245323) (lf 3178869)) (node (lf 15503646887) (lf 132505178579089) (lf 133605898215603) (lf 136349911810076)) (node (lf 11879702673) (lf 123709622493337) (lf 3326217) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e39b81f70f49 0x1e72426c4b50a35 0x1cc2427c1f703f6 0x213e427872b03ea) (w 0x12fa428c36706a1 0xb62429c15d02c6 0x7ec3a148558606 0x2166427854c90af)) (q (w 0x184242dc7170d81 0x217633086118e2e 0x1b1442fc70d0c71 0x208c26a882a90c3) (w 0x219638b866090c7 0x4ea433c85d055d 0x207c3ef88698222 0x19a62fd866890d7))) (q (q (w 0x198c385c70d0e15 0x21b608887d28cc7 0x18d2437c4a9098d 0x1c3435948718e2e) (w 0x21ce26a85b08d67 0x21d640b81110fad 0x4fc43bc6110d61 0x17f438a85d290f3)) (q (w 0x21ee38b86b08bfb 0x1ac443ec7170e29 0x2206240887f8ba6 0x21cc25e885b0e11) (w 0x17dc363485b89aa 0x962442c4c31107 0x222612e8887831a 0x174c43ec87d0e11)))) (q (q (q (w 0x18d643286349117 0x1baa446c33710a9 0x153438a888f8e2e 0x17ec30d48918ba6) (w 0x19c438386e29127 0x7a228dc2cb0a36 0x5b40ea48958372 0x3540c1825a912f)) (q (w 0x226e0fa82b09133 0x17e444ec71f0ba5 0x17ec390489f8c32 0x1bbc30b48a18ba6) (w 0xb2428548a38c76 0x44409e48a5858a 0x216626a8858914f 0x1532454c1ad03ad))) (q (q (w 0x8cc00748ab8b5e 0x18743878640915b 0x1b02114c1670452 0x228c09e4641911e) (w 0x22be33082ac911f 0x22c63f284550fcd 0x2232459c51f0abd 0x10cc24c849b0786)) (q (w 0x161245ac46f086a 0x217409f48b78b2a 0xa7c3e548b9855e 0x1adc35a48bb8542) (w 0x22f637786848d6b 0x22fe2e983550e3a 0x1272460c20b0571 0x1adc34348c38702))))) (q (q (q (q (w 0x1932463c63d118b 0x232612685f58bea 0x232e08b8119001d 0x1a7635887170d39) (w 0x1952466c5f90cb5 0x234630988cf8e26 0x1f4a466c8cd0d49 0x178c3e948d3853e)) (q (w 0x178c3f248d58f96 0x1fdc00748d79026 0x236e3f1800e91b3 0x3a46ec7fb001d) (w 0x17cc33b48df8f9e 0x174a470c6270596 0x228432948e38e36 0x119c23182d89143))) (q (q (w 0x239e0c281e291cb 0x764474c5f70c75 0x2409146658cca 0x3408f4123824a) (w 0xb1c21741258016 0x1c5c32448eb858a 0x23b633185b48c93 0xb2c34d87110cdd)) (q (w 0x12c425a84f48d37 0x23c62fc865091df 0x10ba479c619049a 0x11bc22a849b111a) (w 0x23de386869291eb 0x23ee1ef88f98c2a 0x1c2447ec7170d1d 0x24062fa861491ff)))) (q (q (q (w 0x240e30c88f1049d 0x1c72482c7b9001d 0x241e2e9863b0dde 0x76431fc5fb0c7d) (w 0x23dc34149098d32 0x242e0c2825c8d07 0x1f22486c45d05b1 0x1ac2487c7bd07da)) (q (w 0x17e430c491191fa 0x1f9c133882a8bf3 0x23ec09c49138f7a 0x245e33682ca922b) (w 0x17ce0b385f30c4d 0x170a313c0bb0865 0x6e40f149198b2a 0x24760dc850e9237))) (q (q (w 0x192a48fc8f707bd 0x2486127828d119e 0x1432491c5950b05 0x199415749258952) (w 0x1ac438b867e8ccb 0x1a7a493c3550cff 0x24ae34889298e26 0x12a42c4492d883e)) (q (w 0xb641bd8496925f 0x17142cd84e511ca 0x16542df49318b86 0x17642f087f29267) (w 0x24de45e8616926b 0x177c415493986aa 0x176c3f9493b8bb2 0x1774415493d8fce)))))) (q (q (q (q (q (w 0x133a49ec93d0bc6 0x1f2249fc17b09ba 0x1a524a0c7bd0bb6 0x217c32649439106) (w 0x217e0cb85c48c9b 0x9d40a982b9080e 0xf4c09a80d0928b 0x24e649c813e826b)) (q (w 0x18ec2fb8617027d 0x251e47d813e8c77 0x133a09ac0af0269 0x7a24a4c1850a66) (w 0xe7440b494b830a 0x219438a494d9076 0x7a2432c5d3055e 0xe743f8494f836e))) (q (q (w 0xb2426849518fca 0x135426049538586 0x255e3d0800e92ab 0x4da4acc4a31049) (w 0x40c409495b88be 0x176c41e495d8ee6 0x6dc0f2495f9046 0x258e31d81d892c3)) (q (w 0x79a4b2c1910ac9 0x25a60bb896783fa 0x25ae3eb81010eed 0x186438fc6b70e3d) (w 0x25be44f813e92db 0x24ec41385db108d 0x34c11682589277 0xc0c184856492e3)))) (q (q (q (w 0x25d62fb86ec92e7 0x1b524bbc3ed0f61 0x6b414746d58e2e 0x25ee38686f692f3) (w 0x25fe2b9897d8cae 0x13e0278055012d 0x205a4c0c5150ac1 0x76a4c1c7bb02da)) (q (w 0x1c3c2f3464d8c9a 0x59c000861d130b 0x26260d281af130f 0x76a4c5c7130de9) (w 0x1c4c361498d835a 0x18d4157498f8dea 0x179c000499183ae 0x233c36145e78bd2))) (q (q (w 0x1b0e13488c88bd3 0x19544c9c7130c6d 0x9941338760932b 0x1f7c0d687b0932f) (w 0x1e64133879c9333 0x17ee2fd865c9337 0x193a32ec16d0985 0x16c28945f78bee)) (q (w 0x15c289499d80b2 0x13542db499f80aa 0x268e28f850c9343 0x17424d2c58b0ba1) (w 0x116448649a78a3e 0x1bd24d4c42f121b 0x14544d246f59326 0x46c21949ab8ae2))))) (q (q (q (q (w 0x1b6e37786da935b 0x62c0f249af8cb2 0x17de2fb86c69363 0xa324d9c59d0ba1) (w 0x6b427c49b58442 0x13e44d7828e936f 0x26e638986d6935f 0xf1c1d849bb8c96)) (q (w 0x26fe0ff81e6937b 0x1bde37b870d0db1 0xa2a4e0c57109ea 0x5a426549c38bf6) (w 0x1b5e4c986d6938b 0x10e24c9c16d0491 0x12f24e3c2c5058e 0x1c3c33c49c989a6))) (q (q (w 0x1eb40f9873e8cf3 0x27360e681f51397 0x1baa4e5c84f1395 0x9a43f949cf91fa) (w 0x274e38686c493a3 0x27560ed88610985 0x130a4ebc45305b1 0x158a4ecc7eb0946)) (q (w 0xb624edc55f032e 0x6b43e549dd8806 0x275e22889d693bf 0x1fb24f0c3f50b69) (w 0x13d24f1c7eb0946 0x17dc12649ab9356 0x66c2e145f78982 0x23a40eb49e58b7e)))) (q (q (q (w 0x1d4400749e78cb2 0x44c2866c8ea3 0xbc016866d8596 0x37c07080cb018a) (w 0x14cc29884aa805b 0x85410f8986930b 0x27a61c082d8843f 0x9724f5c4a10b05)) (q (w 0xcf424c49ed845e 0xb5c20789ef893a 0x134c2e049f185a6 0x27d6117829893e7) (w 0x1262470c8e102cd 0x17424fbc49b0606 0x154416c89f9879a 0xe416c49fb86f6))) (q (q (w 0x27fe17f82ea93fb 0xe9c21983d10b01 0x1e64039872c87a3 0x249629789249403) (w 0x280e09d887708f9 0x281621c83390865 0x281e05e8295023d 0x184a504c22f0b11)) (q (w 0x234409e4a0b8e26 0x126a507c28d141b 0x16d2508c15506fa 0x11f243ec5d310fa) (w 0x24a438c487f90fe 0x28562e9841d1427 0x285e18783150cd9 0x286618282fd099d))))))) (q (q (q (q (q (q (w 0xa3a50dc4a90b01 0x287e09d8a1d91a2 0x16c1924a218202 0x4fa511c433085e) (w 0x1672512c24b1202 0x23b41564a278afa 0xa242bb48ed8bba 0x162c2d8428989f6)) (q (w 0x142414c4a2989a6 0x28b610585609457 0x1202517c4d90ac9 0x28c61ef89119222) (w 0x19b2505ca0b0d3d 0x174a519c39f0726 0x28de3778a358e3a 0xffc16c46c78d8e))) (q (q (w 0x134c2b24a39880a 0x9c415885b703d6 0x27761fe89dc9477 0x10824f4c37b13d1) (w 0x120251ec3130206 0x1d41b4813d10ee 0x2906080813a947f 0x290e09d83ef11f5)) (q (w 0x16d24d8c9b103d1 0x25b409e4a4584be 0x291e041896d8ba6 0x1a942b886b70df5) (w 0x292e291850a9493 0x11fa526c22f0b05 0x172c2c04a4f86ce 0x143417582d5075e)))) (q (q (q (w 0x1342528c4a90baa 0x29562638a538322 0xc8452884a90baa 0x12a42ea87a10a26) (w 0x6f411a4a518012 0x242548a510b12 0x295e109858494a3 0x1a5a450c8a10495)) (q (w 0x28dc34248f191e2 0x295a52dc35714b3 0x19442da824b0b16 0x1a5c38b86b70e12) (w 0xb8c1fa83df0d1e 0x1d241348a510f52 0x227c09d45b58f32 0x297649b813e94af))) (q (q (w 0x1d44b74a5f86a6 0x1eb2531c72b14c3 0x17541ac836b0aca 0x1d40ce81951272) (w 0x92a532c0350e56 0x299e09d89019202 0x1d942c281030426 0x3c412f80cf07aa)) (q (w 0x54453143d581ee 0x3641ff8a6507aa 0x16d43cc800908e2 0x29443d482e30f46) (w 0x170412f824a87ab 0x194436484bd09a6 0x16d61ef86970d6e 0xf8c17182130f32))))) (q (q (q (q (w 0x16042c284a113ca 0x1eb2532c7a90b2e 0x29ae2ec8a698a3e 0xf7c34986b308f9) (w 0x1e9421d82e312ee 0x29ac1ea846f086e 0x29443d48a650f62 0xf7447c813e87ab)) (q (w 0x29962ef8a688d67 0x16d2534c3670a89 0x161410989e507c6 0x16d63cc87a90b2e) (w 0x3ec47dc8fb0275 0x1082537c97714db 0x28cc50b83510662 0x1fc1f8839f14e3))) (q (q (w 0x1a940a083df07c2 0x1adc30c86870d2e 0x1e9423787a3113a 0xb8c2da87b114de) (w 0xed43d387810f3e 0x144c25080fb007a 0x1ea42ea83d500b2 0xb8c2da461994a2)) (q (w 0x128430c8a6b0f62 0x1ea41ea80590a26 0x27d21eac5d514a2 0x137426445b5837a) (w 0x16642c0461982fe 0x1202537c4a914a3 0xd9c3d64a7386c2 0x1c5c358851f0902)))) (q (q (q (w 0x11c253ac5d30e2a 0x27944ee83cb086e 0x29de3d082d70b2e 0x11cc53cc41308e1) (w 0x10dc21d887e94f7 0x29ee4bb8a7b0f46 0x1c84335861b0275 0x1e8c53ec5d30222)) (q (w 0x1e6c53d87a508de 0x29de1ea85b514ee 0x10043d28a430e91 0x1e842cb89e513ba) (w 0x1ea417180fb05ae 0xb8c5364a7b94de 0x16642c24a6d92ee 0x1e6a540c22f14ff))) (q (q (w 0x11bc3d18a8114fa 0x29bc3d48a6d0f4a 0xf561ea8a7714f6 0x27944ee8a650f49) (w 0x299653587b10b2e 0xf5616b87a107aa 0x1c4c536c7190ba5 0xf542808a5094ef)) (q (w 0x174c38f869687ab 0xb8c53dc3df0e3f 0x1ea4541c3e31503 0x165c2c084a913ca) (w 0x16242818298950b 0x25dc53a4a87915a 0x1fc1f88a7094eb 0x5041ef83e100f6)))))) (q (q (q (q (q (w 0x186c34f86930d0a 0x19ac389870d0dde 0x1c8438c871b0e3a 0x11bc3d185d30222) (w 0x1e6c1718a750f4a 0x1e9c3c0879f150e 0x1e8400780a3076a 0x29fa538c7a90f62)) (q (w 0xf540078a71017a 0x6fa538ca850f42 0x17542c48513115a 0xb5c3d08a6494eb) (w 0x12a4538ca7114cb 0xf563d083d514ea 0x174c38d8977123d 0xbac52a491f85c6))) (q (q (w 0x1e841ea850114e2 0xa7c3b243d58baa 0x290a53ac44114e3 0x29e43d1843701f6) (w 0xf2c3a482e30f4a 0x165c4f289dd0802 0x29e63d482d70f42 0x29fe0be827904b5)) (q (w 0x29fa33bc6770595 0x11940364a7f81aa 0x5440198099093e 0xd6403780750e56) (w 0x1d2450b835106ae 0xf8c1f883f5073e 0x1a1c34b83df07c2 0x11bc3d1889d0d6e)))) (q (q (q (w 0x1ec4171891f0f4a 0x1e9c3c0879f14f2 0x4400183b505ae 0xc8a343c7a907aa) (w 0x1e9253cc2d70f42 0x165c53c846f123e 0x1ea434385010b02 0x13221eac3d50006)) (q (w 0x29941ea46878052 0x128428943d594de 0x1b1e36384bc94cb 0x16fa537c7ad09aa) (w 0x13f42eb4a798aae 0x139c2e04a858b02 0x151432084bc950f 0x1a5e35b86968c83))) (q (q (w 0x2a12544c07f0281 0xe2a1eac3d50b32 0x54424e4a8582a2 0x2a361ac83509517) (w 0x1cac547c0751271 0x126424b815106b2 0xa442fd87209523 0x19ac3294a938ba6)) (q (w 0x2a5613488a08ca7 0x2792548ca910e91 0x185409d4a978b2e 0x2a42349c6930e1a) (w 0x4f2548c3e307ea 0x9ec2e24a9990ee 0x1bb651b86ec9537 0x21ca51bca83092d))))) (q (q (q (q (w 0x4445494a839116 0x19062698640953b 0xf5454fc52305b1 0xf1c4f243d58f42) (w 0x15144e783da9543 0x13542ef836705c6 0xf6a4e7c7b112ee 0x24441ed4aa385c6)) (q (w 0x129c320491186ce 0x1abc14286bd0b8a 0xf943a482cb0cea 0x125a320c3eb07de) (w 0x2a82552c343067e 0x16da550c2d913ba 0x14a42eb4aa79116 0xf8c32089769553))) (q (q (w 0xca41b382e31222 0x15a43d387810f3e 0xf541c8851509de 0x19063d685df0f52) (w 0xf0c1e389e5139d 0x14543d0864105b2 0x1eb43d483d50722 0x244626a84bc8c83)) (q (w 0xf824e7c19304b5 0xf541c88aab8e3e 0x2a82556c7a905c6 0x2ab453587b10a46) (w 0xf543d086410f4a 0x2abe47b83dc8c83 0xf6a558c27304ad 0xb8c555471f8e3e)))) (q (q (q (w 0x1ec255ac3911567 0x2ab45358ab793ca 0x148416c83c3078e 0x19061ea87a10c82) (w 0x144a556c0bb04b1 0x6342e24ab9861a 0x132255dc4e10992 0x14bc2eb4abd82fe)) (q (w 0x19c633882ca957f 0x131c264802905d5 0x2b0e088828e9583 0xa3c32aca770ca9) (w 0x144c149823494ef 0xb5c1e383230b06 0x14013825b075e 0xbac0c8819b0006))) (q (q (w 0xf543d084131582 0x1904254852f14aa 0x1e8c1d38a9e8c83 0xf561ea87a10c82) (w 0x1d22320c4d90b7d 0x16542e84a9f82a6 0x684186850e958b 0x2b260888290958f)) (q (w 0x1c5438b86b108fd 0x23945624acb8ba6 0x2b363d085df0f4a 0x10ba567c3671595) (w 0xf7a568c31b08a6 0x11e435887170d1e 0x1caa347c36705c6 0x1a3c3d24ad380ea)))))))) (q (q (q (q (q (q (q (w 0x279421d846707c6 0x12f2347c595158a 0xf8c1ef4ad58942 0x2b6607d828e95af) (w 0x1ea41ea8acd0d1d 0x1a3e3d687a105b2 0x160256dc6750595 0x12f42c58add8942)) (q (w 0x1c3438486c510e6 0x176438a871b0e2e 0x1b162ec85d309aa 0x1ac423c843b0ba1) (w 0x216c360858b0e2e 0x1ea426a85d9097a 0xab223cc7ad06ce 0x72c28d471b84e2))) (q (q (w 0x1af425386c690b7 0xf9c16586750d5e 0x1e7c17186c507e2 0x13bc2b487a70f02) (w 0x1ec426a85d90652 0xb6434787a90f5a 0x135c25e46758f42 0x1b1655486748d1f)) (q (w 0x157a363c37b13b5 0x2b1419e8adf89ce 0x186c09f4ae18a52 0x2b8433a4ae38cd6) (w 0x2b961ea87a105b2 0x4440818a710f35 0x176c03a896d14e3 0xdfc3d2872b0f62)))) (q (q (q (w 0xf5457289db13d2 0x19d429487a105b2 0x1bbc30b813c95cb 0x1d41aa8ae78d0a) (w 0x1d4493848095d3 0xfb42ed82e30e56 0x276c3d2835906fe 0x2b843d886c508de)) (q (w 0x19d42948ae50f46 0x1ea41ea87a105b2 0x27941e58ac48ceb 0x1e72362c59707aa) (w 0x1adc3524927855e 0x1b1636286748d4b 0x19d2570ca830f59 0x29bc3d44ae58b32))) (q (q (w 0x2b8657087a895d7 0x1e741fa827111d9 0xe2c0a881550e92 0x23b624c849705ae) (w 0x29be3d482e314dd 0x14a42c084a10f62 0x2b962eb8ae50d8a 0x1434285805d0645)) (q (w 0x195632a828c95db 0x1664577c4630ba1 0x2bce2ed87a515e3 0x1cac342807506a9) (w 0x276c1c386ef06b2 0x2bcc2e98aeb0e3a 0x11e2342c5d50f62 0x1ea417185810942))))) (q (q (q (q (w 0x120443d86c088f3 0x1ea42b084d3097a 0x276c1ac8389041a 0x1a143d2897708f2) (w 0x2bcc3d482d705c6 0x160425085d50f62 0x1b143d88af315ca 0x22fa23cc3d50cea)) (q (w 0x166423c468580ea 0x284c20f44798cea 0xf2c24e46758ba6 0x23942e846c18936) (w 0x1c7617183508d8b 0x6fa43dc2e310a1 0x11bc2eb4a138526 0x142c02e8a1295cb))) (q (q (w 0x249425485890a5e 0x157a23cc3d508f2 0x40c20f4a1389b2 0x174c38c87130d3e) (w 0xf8c171871e8d3f 0x1e842bc86c48e33 0x2b82575c47907aa 0xcdc24b8af587c6)) (q (w 0x162c1e387b105b2 0x144447286c5158a 0x175423c83d50f42 0xf6a575caeb0a52) (w 0x266c54885b711fe 0x2ec0df8889053a 0x1ec41d784d50012 0x1b1456283c70afa)))) (q (q (q (w 0x1e841718aeb11ca 0x1ea423c839107aa 0x23fe29487ad0baa 0x40c4cdc0750279) (w 0x21640a687651523 0x1c5c33586eb0c36 0x174c39587150e42 0x125c24c835906fa)) (q (w 0x19ae16d83548c37 0x1c5612c802504ad 0xd643d482e30d09 0x114c24b837d0e56) (w 0x1a141f1871e8d0b 0x23fc1d382d905c6 0x1ea423c83910f42 0x17643d846858baa))) (q (q (w 0x1eb43428717959a 0x170a342c3d50a52 0x2ad423c485984ee 0xb2425648ff8f52) (w 0x2ad605980d0895b 0xbb21d7c2c7075d 0xb0c17542ed8586 0xc8e162832285d7)) (q (w 0xec21d6c2c70759 0xb1c1d943b1858e 0xc9616283248767 0x2232193c2c5064d) (w 0xa944e5488d858a 0x26f616389bc9397 0x6d24ffc2c313fd 0x176443941b582be)))))) (q (q (q (q (q (w 0x164625b859090e7 0xc62566c5e30901 0x12cc26b4319857a 0x164e25b859289af) (w 0x89a115c1610455 0x5740b9422782c2 0x147625a851c82e7 0x6ca1d2c2bf0749)) (q (w 0x5740ba41b382be 0x12960b184a482eb 0x8a2253c163094d 0x57c4c4422982c2) (w 0x285e15e8a169313 0x28ca4fdc48f13f5 0xfbc5184a33857e 0x17be2f7800095d7))) (q (q (w 0x22f8c5f10001 0x17b400045eb8bd6 0x12e300804a8003 0x59a056c6070159) (w 0x187c0b345ed8c3a 0x181e31081668c03 0x59a30ec62302cd 0x191c12141678c4a)) (q (w 0x187e33782ca8487 0x174a165c6730595 0x1c8c2f245d38e42 0x179639285e48c43) (w 0x90a306c7130c19 0x1c3430442438e26 0x2b638680ac8c13 0x12a302c6ef0c09)))) (q (q (q (w 0x1adc307404b8dde 0x188e38786ba8c1f 0x17aa312c70f0c59 0x1c4430045eb8e22) (w 0x187e388861e8c03 0x181a000c7070001 0x1c1c33846078e0e 0x1876374861c8c5b)) (q (w 0x1aaa165c6e90595 0x1abc2f746478d5e 0x19be3578ada8bdf 0x18ca2ffc65f0bfd) (w 0x197c32246338cbe 0x17c632f85f08c8b 0x129a252c2c10949 0x12c425244a78582))) (q (q (w 0x129e25884a6894b 0x289a32fc2c90955 0xb240074671878e 0x1aae3c4800e8ce7) (w 0x3a357c7fd001d 0x203400746b79002 0x1ba6404800e8d77 0x3a377c76f001d)) (q (w 0x201400747079022 0x1c3e399800e8e1b 0x12f2388c38113f5 0x1c861f087139286) (w 0x11e416c83c70d89 0x19ba391c7a107aa 0x1eb21f3c3f107ce 0xf5447f87170d8e))))) (q (q (q (q (w 0xeba1f8c6850e46 0x2afc1f846858182 0x141758a528d8f 0x2b0419182d7075e) (w 0x142c02e86c708de 0xfc425489250a5e 0xfc63d083d508f2 0x22f4363c3130e39)) (q (w 0x12ac528471d946a 0x1eaa391c3f10f42 0x1c963d483f10e3a 0x2bcc2ec85510f59) (w 0x23fc55087b091ff 0xf0c24b83590e4a 0x1e8416c8723078a 0x24a434047238f46))) (q (q (w 0x23fe467828c8e4b 0x16024a1c2510469 0x27ee1f887a10956 0x288a391c7230bad) (w 0xb6439183a708a2 0x108a391c3f10f42 0x294e0888a278626 0x12ac342c6850b05)) (q (w 0x1c8c16b83f10f42 0x24a453649fb93f6 0x28561898a149543 0x125c1bd861b0f59) (w 0x1c8c3d487b108ce 0x2b6e1bd85348c37 0xac2570c37b15c1 0xadc4934af384e2)))) (q (q (q (w 0x16c4269856703d6 0x174c2fe86690e12 0x2b8424d8af50a4a 0x1ec42c5872308ce) (w 0x1e8c4fd861b07c6 0x222230dc9fb0b2a 0x40c3b24ae18176 0x2bde0e0829895eb)) (q (w 0x198257cc009017e 0x2b6c2eb4afb8bfa 0x19a41574adb892e 0x44403a8a0e95fb) (w 0x1cac109829d0f36 0x1e742338a110b12 0x1e8425587b10bba 0x4ea57fc3f10e46))) (q (q (w 0x2c060818a3d1416 0x251a581c20b0acd 0x165457f4b0580ea 0x2c1e505813c95ff) (w 0x44418980750846 0x2844395829d0f36 0x1ec42ee879d08ce 0x190e2f786429613)) (q (w 0x2bfc1c885951611 0xfc43d589fb0c36 0x47a30dc7a30e46 0x162405e82950262) (w 0x2bfe2fc813a93f7 0xc7419b89fb0935 0x1e842558a05085e 0xc7421a49fb88a6))))))) (q (q (q (q (q (q (w 0x1c642298ada9613 0xfc43d489fb0722 0x103a38cc7230c36 0x126c24b89fb82a6) (w 0x17643ce87ad06f6 0x114c16b87b10bba 0x2b6e38c87230c36 0xcfc1bd87170f59)) (q (w 0x2c362ca85809617 0x1cac587c075027d 0x92c132879d1422 0x52c5694b1188a6) (w 0x1e6c09f8a410eca 0x84c5888799045e 0x114c585849b0b06 0x1a6444986530b2a))) (q (q (w 0x1d2458683911546 0x2c2c24b83e3080e 0x12ac3d4871915b6 0x186c22983f10f42) (w 0x23fc309461b8e46 0x1a0c1ab47198426 0x2b6e081813a8e47 0x1eb4588c52513b5)) (q (w 0x160c1e385889627 0x2aac1c88a50962b 0xbdc1ef4a5185c6 0xd5c03d807f1466) (w 0x227445e86970d8e 0xb641948aab146a 0x12ac3c087a714a2 0x1ea417183130f42)))) (q (q (q (w 0x1eac30d846f0f46 0x23341464a5187e2 0xa74538879b0846 0xf0c55b85dd0f3a) (w 0x84c2cc85810722 0x1e8425582d9162a 0x186c23787a30626 0x2ade52883f10f56)) (q (w 0x2c4a58bc7a111c9 0x2b9c1ab4b138bb2 0x1d9403a81031633 0x2c6e0aa814d0e56) (w 0x160458985950f61 0xfc42ea87a10956 0x294455b8b0b0c36 0xf84495842294a3))) (q (q (w 0x30457c879b0222 0xb5c5288391075e 0x1e8c18982e3156e 0x1eac3d4861b08de) (w 0x1a9451e461b87e2 0x14ac2eb492b913a 0x6ca55bc7ad14a3 0x14545774b138226)) (q (w 0x128451a86db09ea 0x29444764b1d8626 0xf342cb87b10c36 0x1e8c58e88ed8b16) (w 0xb6423187ab1446 0x23b258ec3f10f42 0xb6458e858108c6 0x2c4c2f348ed8f42))))) (q (q (q (q (w 0xcd433789170c62 0x10417282dd0392 0x13d427d841d0846 0x1b6c352835306a2) (w 0x1e9c51a889d117a 0x2c4e18987810f3e 0x2bba58eca0b0845 0x42c2f74b1f8a4e)) (q (w 0x108c35e82e5007e 0x1a94252835306a2 0x28d444e8b13117a 0x15a418987810f3e) (w 0xd641da84b90f56 0xf0c3d18463092e 0xb644768391074e 0x23b61f8861b0f42))) (q (q (w 0x19b22cbc5970c81 0xd4a589c2e505ba 0x2b4e1ac838715a6 0x2b7251dc3f51475) (w 0x26e421184f50722 0x29c428a8a6d1252 0x1e8416c859915de 0x23b423787a30626)) (q (w 0xa32476c3f10f56 0x52c24f4add8222 0x2c8605d83ae95df 0x1afa0c4c18904b5) (w 0x52c24d46bf8be2 0x2c96234837d1647 0xac2593c07514bd 0x28341474b2995f6)))) (q (q (q (w 0x1a362f8868c9657 0x2cb610983910b09 0xaba597c07506a5 0x272c4324b318cc2) (w 0x5443ce8a511667 0xad427085c0966b 0x29c452b4b378b2a 0x2cee1b5854a9673)) (q (w 0x1d4573cae706a5 0x2cfe3958a71167b 0x2cfa5a0c26910f9 0xdac5734b438626) (w 0xb6c53d4b4580ea 0x2b6c3b24b4794aa 0x29c409d4b49829a 0x13d410989ea9697))) (q (q (w 0x184c46789b9051a 0x27ae14e879b0276 0x2d3630a83f5155d 0xf725a7c23d0451) (w 0x2d4e44e8b518d2e 0xf8c1fa8a9f13dd 0x2ce43d1846f16a6 0x16bc5a94a9f91da)) (q (w 0x1984375854d0556 0x2a7c3ce884f0bfa 0xdec21787ad0722 0x11bc1ac837d066e) (w 0x23b459c87a308a6 0xb5c4fd42ab8f62 0x11bc22984970936 0x27ee1c883dc8b5f)))))) (q (q (q (q (q (w 0xb5c30d8b35081d 0x11bc22984970936 0x2ce43d182ab0b5e 0xf8c1ee42ab91da) (w 0x2a7e0c582568b5f 0x10d459ac0fb14ad 0x3ec1c8843296ab 0x17e434b813b07ba)) (q (w 0xcec5aa4b57913a 0x11bc22982ab158a 0xaae4768b390f46 0x2cfa2cbc3fd0b2d) (w 0x23b624f8359070e 0xc4c4f5ca7113d5 0x1e7436285150f56 0x2c7c2cb87b10bba))) (q (q (w 0x1e8416c859907e2 0x288a2cbc61b0556 0x165c3d1846f074e 0xfc43d082d908c6) (w 0x2cfe2ec8ab68b2f 0x1ec42f08b370f39 0x2c5c30d849b167e 0x2adc15585971616)) (q (w 0x13742af4ab78c36 0x186c2ec87ad0a4a 0x175415585971616 0x16544f54b37956e) (w 0x1c5c2f085150f3a 0x11bc3d183130556 0x1ec41f887ab156e 0x14942af43f1966e)))) (q (q (q (w 0x1ec41f887ad09b2 0x186c55b85d5166e 0xaae15585971616 0x1caa1f8c6690559) (w 0xe7434f459786d6 0x1c5e0818a568d3f 0x11943b2843b0d3d 0x1e8416c84510f46)) (q (w 0x1b22228c2ab0f5e 0xb8c25e841d0d4a 0x2bec15649eb8626 0x2c2e505841e956f) (w 0xe7433a4b378276 0x2cfe47c81388ceb 0x22ba5aac7170ec9 0x1ea2457c5fd04e2))) (q (q (w 0x2d345a44b5994aa 0x2d6e0a98749073a 0x2d762e885150a89 0x2d4a5afc021001d) (w 0x285a5a9c39d07c6 0x42c1728b6185ba 0x2d9633786d096c7 0x1b4a5b3c3f50d65)) (q (w 0x262c2b84b698be2 0x2db60a38b5496d7 0x1a625b7c3f50e92 0x9c45b8c3dd07e2) (w 0x1e745b78b6d0e92 0x25b25b7c39d16b6 0x1b6c34a4b738206 0xb8c25183db09ea))))) (q (q (q (q (w 0x125a5bac39d0626 0x2afc3d44b778716 0xb8c03a891496f3 0xfd45428748922b) (w 0x10cc1c88b70950b 0x1d241388a5701f6 0xe2c0aa81510f3a 0x11bc24c8497150a)) (q (w 0xb8c5ac4a8588a2 0x2a143d84b5985b6 0x266a542cb390f46 0x2dee07d8b71913e) (w 0x2df63a4807516cd 0x23145694b7f82a6 0x2dec21a830d113a 0x114424b83870e56))) (q (q (w 0x2ce43d18a8508de 0x10400b8986950b 0xd44112821b038e 0x152c146828f06a6) (w 0x227437585fb118a 0x14543cd85fd0ba6 0x1e7c3d385d1053a 0x126a020c7ad0f02)) (q (w 0x22bc3ce804106b2 0x10cc07d842f061a 0x165c020422588de 0xc34457879d02aa) (w 0x11bc21980fb085e 0x2b92020c2250f5a 0x1e8451182258a52 0xf343a4804108de)))) (q (q (q (w 0x1e8c54283c307fe 0x11443d082d91672 0x10615587af0f62 0x2d62228c1011335) (w 0xb8c45f45978942 0x29c65388422917f 0xff4542c59b13c9 0x1e8416c804115a7)) (q (w 0x2b9629385d08083 0x166c2e84b398b36 0xe44186842e96f7 0x2e0e1f083511703) (w 0x12f25c2c0fb0275 0x165c1aa4b8785c6 0x22744bd88c50ae2 0x1cac03a89a511c6))) (q (q (w 0x127c1ac837d067e 0x27bc2ea839d162e 0x165e15587af0082 0x1caa4d2c0c115c1) (w 0x24a451e49ef9522 0x1d22548ca6d0f56 0x51c3ce884f15e6 0x2df43954ae1829a)) (q (w 0x2bce5aa814b028e 0xaac3d78b6f0f61 0x2b822cbc7a30b2e 0x292420e4ae18296) (w 0x2c5e269855e9493 0x175447b8b5907b5 0xcfc257849b11c6 0x119c15587a10a46))))))))) (q (q (q (q (q (q (q (q (w 0xaac3d7839d0082 0x119c15582d71366 0x165c1f187a30082 0x2d6635a848096ab) (w 0x1e725b7c07f0cd9 0x83c4934b7d855a 0xc3420e4b8983d6 0x12a429783910a16)) (q (w 0x17cc3734b8b88f2 0x27e61e589f8971b 0x2e3e1f1887f0f49 0x15c25c8c9f91365) (w 0xe741ee4b93873a 0x2bb25cbc697172b 0xc142b04b9985a6 0xac43ce4b9b8ac6))) (q (q (w 0x21ba5cec1eb041e 0x2e645c5486f8a5e 0x104c3d0852f0952 0x2e6610785649717) (w 0xf7a5cfca810f51 0x12a42854ba185ca 0x21925d2c52f1747 0x9042c84ba783d6)) (q (w 0xd425d4c5b10b6e 0x15925d5c331065a 0x1cac2958b8909ba 0xd642e986690f52) (w 0x2ea248fc91f06d2 0x188c26386ff09a6 0x1bfe25087a9094a 0x12025c4c34f0281)))) (q (q (q (w 0x227435a8977123e 0x2eb619d8324923f 0x1eb45d7c3671101 0x18b4354844c9763) (w 0x25dc48f8bb09767 0x148418d850a923f 0x25de10782b88a43 0xd541a880430631)) (q (w 0x2ed61b384809763 0x216a459c5291165 0x216e2a2854d066a 0xcb427a4bb789aa) (w 0xc341a94bb9866a 0x134418084c89777 0x2c5e58b84bc8603 0x2bb25dec07b0cd9))) (q (q (w 0x2e8e2548ba30672 0x22ca5dfc2390531 0xec25e0c3030612 0x2b445e1c435017e) (w 0x11bc16b84530636 0x2f1605e825895a3 0xf825e3c9e90935 0xe745294bc985c6)) (q (w 0xc545448a329797 0x2a26210841f061e 0x11bc5aa848b0b2d 0x2f361c883da96ab) (w 0x2be61d880c115f1 0x19a43d8871b0f39 0x554531471b8ba6 0x10143a4871b8e36))))) (q (q (q (q (w 0x125c1c18a62979f 0x2f4617183de94c7 0x21bc3d44bd38f52 0xd5418982e30f56) (w 0xbf4395807506a6 0x2f561ac8383060a 0x4d607b813501f1 0x125c1c0837b0081)) (q (w 0xcfc16b89b297af 0x2f664fb849b0082 0x1e8a5edcbc11185 0x11ac22a87650d3e) (w 0x247c3d28bd90876 0x2f0c217469f8f5e 0x26cc5ecc33b1787 0x2db42074bdd85ae))) (q (q (w 0x247c3d2804105ae 0x2f7e29289b296db 0x2f743d18b6d0b2d 0x1a7c48f87a50082) (w 0x247c53187a48b2f 0xc9421a4b6d8b2e 0xec400480bf17bb 0x1c6c3d24be19446)) (q (w 0x2f3c5b6471b923e 0x165c34f891f0f4a 0x1a7e2c5887c8b2f 0x22cc57684db0959) (w 0x1e8a576c51f0a52 0x11543b28b6d8e2e 0x1e942cb8be388d6 0xc242634597923e)))) (q (q (q (w 0xb6c171849f0f52 0x12bc50a8aab0876 0x1e841c08aed0f56 0xe745aa82d30baa) (w 0x1e942cb846f0f46 0x28625f2c7af123e 0x213c3d482b9031a 0x15142a584d503d6)) (q (w 0x127c28a83590706 0x2f9e16a87b11366 0x10ec2358af5083d 0x1a944ba85af17ce) (w 0x1eb444e8a350d2e 0xe745aa85d517ca 0x1e942cb846f0f46 0xe7457987af123e))) (q (q (w 0x1ebc2cb846f0f46 0x165e48f87a50f62 0x1d9421d8bdb1521 0x27dc22a87a308d6) (w 0x247c3d285970556 0xc3c370884c95e7 0xb8c25383510c46 0x165c2b487b114de)) (q (w 0x15142a681cb0f52 0x1eac43787a909aa 0xd6418282fd1256 0x1d9421d87b1093a) (w 0x27dc22a87a308d6 0x247c3d285970556 0x1eb451a8975117a 0x21bc5e9492b95e6)))))) (q (q (q (q (q (w 0x29be47188f70b2e 0xf8c17f83091522 0x11ac3b2843b1256 0xaac4fb84550f46) (w 0x24ae48f87a50b2e 0x5a4548c22f04ad 0x1ea41728ad495e7 0x2e2c50b850b09a6)) (q (w 0xe7c186851f1166 0x107c21087ab0726 0x11ac3b28103147a 0xbbc3c087a70876) (w 0xe0423787a30baa 0x1bfc27a4ad58556 0xe4c17185150626 0x16bc56b855f0f56))) (q (q (w 0xf8c17f83091782 0x24a44dc8ad5093e 0x29b447b89d30e16 0x17542b487b111c6) (w 0xe04495846f0f46 0x247c3d285970556 0x2bd65ea82aa95ab 0x2d56087807b0281)) (q (w 0x1eac27a85171466 0xb9453786ff142e 0x2b5c1c9839f05c6 0xf8c17f83090b5e) (w 0x15a43d887810f4e 0x17542cb82ab05de 0x1c2c47b846f0f46 0x17e453689b911c6)))) (q (q (q (w 0x24ac56a87ad113a 0x2a222d7c91f0f4a 0x10ec23587650206 0x17e457a85af093e) (w 0x28d444e8929117a 0xbbc3c087a714da 0x11bc3d185970556 0x16be48f87a51256)) (q (w 0x3dc07c80af01a1 0x5444f78764815f 0x1e7451d8749028e 0x1c2c2fc86691692) (w 0x1ec4471889d0ba6 0x165c15583810b5e 0x1e9423787a30baa 0x1c6c2d746ff923e))) (q (q (w 0x1bfc5eb84050e92 0x247c3d285970556 0x165c53182aa8dff 0x2f3c48f87a508de) (w 0x247c3d285970556 0x2b843b28b6d0b5e 0x1bfc3d685d30cd2 0x247c3d287b10b5e)) (q (w 0x16be49b83528b2f 0x247c3d28be30b2d 0x117c22d82d88b2f 0x1bfe2c585c088bf) (w 0x181e303862f0369 0x2e6c51681eb124d 0x166c18d82d909ca 0x147c29489a70a16))))) (q (q (q (q (w 0x19e448b462f8f42 0xb8c19686799762 0xef41b3887b07d6 0x1eb427288b28e37) (w 0x174248fc35906ce 0xc344d5492b8a4a 0x26ae21984350722 0x159a4f7c23b04b9)) (q (w 0x17142e4825f173a 0x1eb439584e50b7e 0xd641b3836907c6 0x165c21d847f10fe) (w 0x174c334889d0d6a 0x298e1d083e09477 0xe541b0835b1779 0x298c1ed835106ae))) (q (q (w 0x11fa537c2e31742 0x22f427784810e36 0xd9c44e86b5146a 0x131c17f8ac08e37) (w 0x102420082d89513 0x2b5e14085c095ab 0x2dba493c669124d 0x29bc1ab83e500f6)) (q (w 0xd6c1b082e314c6 0xf2c19e885494df 0x2b86080828e90ab 0x158457ac1930b89) (w 0x14bc28f84d91693 0x2dbe14285c496db 0xfac3a4885b09a6 0x11fc24083bd07de)))) (q (q (q (w 0x25d435a879f0f4e 0xd9c2778a35113a 0x2db62cb8b6d0f5a 0x1ae25c5c3e3175d) (w 0xd642408a2d124e 0x13642b0855f03d6 0x249e1f1852f0a3e 0x249c5c5cb8b0f59)) (q (w 0x1c6a493c59716da 0x18bc3d6879f0f4e 0x165c3d185d30cd2 0x1c6e14185c48c5f) (w 0x249c3d484ad0c5d 0x28ec486462f8f4a 0x1e8c3d0862f124f 0x1364544462f8f4a))) (q (q (w 0x1a3a5b6c52b1477 0x14ac55d4b9d85c6 0x23145378350977b 0x10da537c2e30d2e) (w 0xe44537830d170a 0x134c2df858b0ae2 0x1e7c3d382e3097a 0x22742cb85f90f02)) (q (w 0x128c471897b13a6 0x165c5de87818f52 0x97c1418b7c94df 0x1d242cb84e10b8a) (w 0x120433087a507de 0x12bc53787ad06ce 0x1ac43d787a30f42 0x1e9431787ab0bfa))))))) (q (q (q (q (q (q (w 0x1eac3d287af0f02 0x2d723c0c7a30c5e 0x2e2a537c4d30b72 0x2d762cb87a116da) (w 0x2e7a5bec69717a1 0x1e943c083e316ba 0x18be31787a1095e 0x18ba3c0c6d10d1d)) (q (w 0x1e943d187a1124e 0x249e18d8a4a8c5f 0x292e1428aeb0e91 0x2f0a5aec52f0959) (w 0xd4416a8b8b861a 0x11bc56882e30082 0x1fc2f8867c977b 0x298c1aa8bb100f6))) (q (q (w 0x2ef45bc467d85c6 0x125c1ac889d118a 0x18bc3d1846f08aa 0x2ec619b8bc296f3) (w 0x115424b8bbd85ae 0x2f3e31787a308de 0x2f46471897b0ae1 0x2f3c02082d517c1)) (q (w 0x11bc3d0845516f2 0x28125bcc7a30c5e 0x4ec1ee80fb0722 0x1a5c2fc83e308de) (w 0x1e8c3d089dd113a 0x18be317859716f2 0x162c2b884a11575 0xa0455b879c96f3)))) (q (q (q (w 0x165c27085c504be 0x2f4e2708a9a979f 0x147c29484e71691 0x18940da828e9693) (w 0x214437083150832 0x216c2a282df109a 0x97c0fc85c509a6 0x1e7c3d382ad055e)) (q (w 0x1e741b3843d087e 0x1eb453a879b0542 0x13bc22087651692 0x1bac33085970f4a) (w 0x233c44e88c50bfa 0x2f3c3d4862f14da 0x2d2452787ac836b 0x1e942fe86b1036a))) (q (q (w 0xb5c02041b58b2e 0x2de42e8462585aa 0x1e8402088e50a46 0x2de42df40418a5e) (w 0x238c4bd804109be 0xe742cb81b50a5e 0xf82020c62f0f5e 0x2acc3d441b58d2e)) (q (w 0x1ebc317839d0082 0x1e7e4f488b28083 0xc4c3d7839d14e1 0x1a9431780410f56) (w 0x9c4ff4041913a 0x21361ce8aa28f4f 0x102428c89d0d2e 0x10631787af16a6))))) (q (q (q (q (w 0x2a22317c97b11c5 0x216e3d084a90a5e 0x2b12538c3ab0b11 0x14bc26f83d51746) (w 0x24345624a758f42 0xf563d083d51567 0x2d4e1a1833b085d 0x1bc20c4c0d50311)) (q (w 0x1eb41b38a6f16b2 0xb62378c3e309b2 0x216c5cf433d867a 0x1602537c3e30082) (w 0x220c25e4b59979a 0xf6c2c186950942 0xf0c1d782e30182 0x29d423c87a90722))) (q (q (w 0x16541f184d30612 0x1042cb841314de 0x1ea41718a4a88f3 0xc2448f85c110b6) (w 0x1e9423c87a307aa 0xf5602085970b2a 0x23f41258b2d07b9 0x1e6415686610c92)) (q (w 0x97c140879d04f6 0x2e3c21d86f10b82 0x1042ca83e30f4a 0xe4438f44798b2e) (w 0x1ea425582e30b02 0xf8c2ca83d508f2 0xf562cb80410f42 0x159223cc1930acd)))) (q (q (q (w 0x149456246498326 0x1bc61d3890d05b2 0xf5438fc59513c9 0x16021eac5970082) (w 0x12f425086858d0a 0x216e47189d305c6 0x16fc1828be3092d 0x10415584030b2a)) (q (w 0x216a47ec3d50b2e 0x1ea4269862508de 0x100c2ca85bf09be 0x165c02083d50556) (w 0x166c16c404191fa 0x165e59c82d887ab 0xb62312c3050b7d 0x26ca42dc90d16f6))) (q (q (w 0x17ca47ec2d90a46 0x3ec09e491f83f2 0x2f044fc82d89497 0x13745164a6f8a3e) (w 0x8ce119829894eb 0x1bea381c66f0e05 0xb5c5ef4b2d8d2e 0x2de62708b6e9673)) (q (w 0x2dee2e8833f0a4d 0x2e3e270827b0b81 0x12042db85430561 0x17f435a870b0cc2) (w 0xf6a2a1c89d11c6 0x13542a645b7873a 0x1ace1ce86b2973f 0x2f0a466c8cd051d)))))) (q (q (q (q (q (w 0x23f25e6c9dd08a6 0x84c12b48fd91ca 0x89c3228676979f 0x82c2b24227847e) (w 0x178c3ce84e7047f 0x177c3d685db0f62 0xa041e685c08c8b 0x139c516852505b2)) (q (w 0x178c3ce87a10606 0x177c3d685db0f62 0x172c2e346458c8a 0x19142738a2d0502) (w 0x176c3d885e30f3a 0x171e3d285df0f5a 0xa045eac5cb0b81 0x174442a85be97af))) (q (q (w 0x108434e847a97b7 0x1d943cd81070882 0x1e741f182a1053a 0x171234ec3590bc6) (w 0x159c34e8bdf8502 0xc4c273820b17ae 0x1eb42e385290f56 0x176c2ef879d0f62)) (q (w 0x1a763d187a50bc6 0x1cac5f1c1031689 0x1e740a681550eca 0x23925f2c0410bc2) (w 0x2f9e24e849b0806 0x1ea25f4c5230ba1 0x1d43594beb85c6 0x2fbe1718ae897db)))) (q (q (q (w 0x166c23185570ba1 0x1b725f8c7a113d2 0x2fc42df4bf3918a 0x2fc63d089e90b36) (w 0x2fb60aa8bed0e55 0x162c5b5cb6b0d21 0x1eac2e8884d0946 0x14ac29485250f52)) (q (w 0x2fb43ce85e10f5a 0x124415587af073a 0x1e845f3840313ba 0x2c6a5f6c3e30082) (w 0x17743ce849b05c6 0x292258dc0410f62 0x128c1ce89eb0b42 0x172458149eb8626))) (q (q (w 0xc244f587af0d0a 0x2c6c21d846311ca 0x1ea43d584ab0626 0x1e743d6852b0a52) (w 0x2fb43d885dd0bb2 0x10434e85d70f42 0x2fbc3d444ab8f46 0x1cac297836b0206)) (q (w 0x1e7418981550f56 0x1d9424e85e117ca 0x175c255849708d6 0x27ae3d180410d3a) (w 0x1ebc251839d1491 0x16fc189858b0b2a 0x14a427287a90f56 0x10ec4f587ad0a56))))) (q (q (q (q (w 0x12ac24b87a111ca 0x1e8c020869d0bae 0x40c5838a3c93d7 0x1cac3d580751493) (w 0x1eb40aa85291607 0x1ec42ee85d90f3a 0x10ec235876513d6 0x1e8c255849d092e)) (q (w 0x12ae2eb80410d3a 0x1a640d085fb051d 0x1ea4256884d0a22 0x2d124f5c7af0a5e) (w 0x41c4f587ab0626 0xa74150879b0eca 0xcfc19b837d0e56 0x17843d8879d13ba))) (q (q (w 0x1c4415587ad0bb2 0x1043d083e30606 0xaac2ca862493d7 0x1eac2978bea8c4b) (w 0xc4c395810315d2 0x5345f281550eca 0x17843ce83590932 0x1e8c4f58bf10f5a)) (q (w 0x10434e85d70956 0x2c6e2e685be960f 0x1e8458388e5060a 0x1a742eb84ab13d6) (w 0x1eaa4f5c7a30082 0x1eb429483871686 0xd644f587b10bb2 0x10434e85d70956)))) (q (q (q (w 0x2f5c2b344ab8f46 0x1e7434ec4e70416 0x1eb42ed87b10bc6 0xf0c51149eb8bbe) (w 0x2c1e292851f05b2 0x216c4fc8ac51761 0x27ac1818855160e 0x176c2ef87b10f5a)) (q (w 0x2d0e25580410f42 0x1eb43cd81011689 0x1a7414e87650e56 0x1caa34ec14d02aa) (w 0x1ea4171820d160a 0x17843d68b6d0ace 0x17442dc869d0f3a 0x2f0c257830d0676))) (q (q (w 0x27741fe82ab15a2 0x126c1f187a10806 0x1e9402084ab08aa 0x2c1c5c8469d9686) (w 0x1e6e22a87a10556 0x2f04511839116fd 0x554395879b05a6 0x17742ec879d0f5a)) (q (w 0x1e8424d869d0f62 0x1045a187a508aa 0xff45d8469d8956 0x17643d64b0593ba) (w 0xaac58287b10f36 0x1e9422a869d0606 0x12ac02087a11686 0x1e9422a84968d3b)))))))) (q (q (q (q (q (q (q (w 0x1a74255804113d6 0x27ae17189388f37 0x178c3ce84e717bd 0x1042ef87ad0d3a) (w 0x2ef41c54b058f4a 0x115424c8155060a 0xad42e246258c4a 0x17843ce879b0c4a)) (q (w 0x12ac22a84990f5a 0x189658280410d3a 0xe042cd8a7910b5 0x18944f48b0786f6) (w 0x1a7425587a1160a 0x22f45dd46258f36 0x4fc1c88617085e 0x126403a835916fe))) (q (q (w 0x1e7434e84ab08aa 0x1eb41c3872b0bba 0x176c3d2879b0bb2 0x12ae02086250f62) (w 0x14942e885b90abd 0x1a644498b4a8c4b 0xaac3d7839d07ba 0x17542e383e30806)) (q (w 0xae23cdc4ab0082 0x2e442ac8b058336 0x1eb411f83090556 0x1ec42ee85d90f3a) (w 0x120c24584890f36 0x12ac2ea80410b8e 0x171e5eb8a2c8ab3 0x1e8c23786450f49)))) (q (q (q (w 0x12ac2ea80410ab2 0x27ac27087a88ab3 0x554395836b00ea 0x177c3d285e10f3a) (w 0x65c15c46458082 0x17843ce86450502 0x1e742ac8bdf0082 0x27aa322c0410bc2)) (q (w 0x139c2e3479b80ea 0x1eac25187208b8f 0xb8c3d78b49073a 0x136427287a90c36) (w 0x1e9423787a309a6 0x1eb42e3879d0bc6 0x1042ea85590c8a 0x27a4324461b8956))) (q (q (w 0x16fe2df85c50b36 0x1e742f187a50c36 0x1e8432287ad0b8e 0x156425585d50082) (w 0x127c2ae8b048b8f 0x245426d87a88abb 0x1ebc1fa81030556 0x2d6c3a4872b0eca)) (q (w 0x1e740a98155029a 0x1e8c2ec87ad0bba 0x1ec42ed87a508de 0x186e25580410b8e) (w 0x186c2ae84e911c9 0x176c3d285590f42 0x17643d685dd0f3a 0x157602085c70f62))))) (q (q (q (q (w 0x1eac189855911d9 0x17542ae8a2d14d6 0x17743ce85d90f5a 0x176c3d2846f0f46) (w 0x12ac02085c70f62 0x1564246823e8ab3 0x1eb42ee879d0baa 0x1ec42ed87a50bb2)) (q (w 0x157425580410b8e 0x2e645818764847f 0x10ec242846b1166 0x11bc3d1855d047e) (w 0x17643d2879d0f5a 0x171c3d885db0bba 0x10602084ab0baa 0x1d9a11fc30d10f5))) (q (q (w 0x1f22255c441053e 0x6e414c455984e2 0x171e25485128abb 0x186e1cf839316c1) (w 0x1082322c1a103c9 0x29c11446498626 0x42408685f08453 0x1d260f685ec8e43)) (q (w 0x1d96234846505b1 0xab23d0c3330a39 0x7b40b3426b84d6 0xf341e185808f53) (w 0x23b604381e68f57 0x1eaa535c20703c9 0xe744964b038952 0x2fc217492d8b6e)))) (q (q (q (w 0x81c0f34b05886a 0x2c861e18b209687 0x21325a5c31309f5 0xc8a5adc2e30e46) (w 0x2d86289850d0676 0x104233fc67f06a5 0x2ea2206c40d05aa 0x9fc15c44118e06)) (q (w 0xb625b6c2090e07 0x78a5bfca890612 0x1ac09b4ba982f6 0x2ec60fb81d680d7) (w 0x2c5a5ddc1030279 0x24342194b179106 0x2f5e28a84f6977b 0xe224c7c98f0ae1))) (q (q (w 0x94c14c4be5866e 0x2fb605c800e97d7 0x10e421a83c50679 0x2fc611a8588867b) (w 0x96a5fac1b7177d 0x6b44124bf7830a 0x26541454bf98fa6 0x2fee0df8512932b)) (q (w 0x1cba5fec16f130d 0x8842ba4bff83ee 0x300e31f81d49803 0x752602c2210491) (w 0x14a45fd46358c6a 0x30264ca81da980f 0x302e010802309a1 0x2f3a606c5b90ba1)))))) (q (q (q (q (q (w 0x7541458bcf82d2 0xec2607c63f0bf6 0x5b44114c11878a 0xb641d38bbc9827) (w 0x305e26c84c8982b 0x261e02f8061130d 0x293260cc4a30ae5 0xa4c2884c1b8b2a)) (q (w 0x10d2213c5d1084e 0x175a60ec5130baa 0x3072214c4ff0852 0x10a414985cf052a) (w 0x3043428235084e 0x1eac2ca85830b02 0x144a213c59513ca 0x2ba2214c50d0676))) (q (q (w 0x307e3978c1d86d6 0xd5231dc63b03b5 0xdac2a64c2185c6 0x241e48381da9847) (w 0x1ef2612c08312dd 0xdac39b4c279826 0xd9c33f84809853 0xb8c4a3467f8bbe)) (q (w 0x2abe55786149857 0x2ed234ec9930d39 0x4043bd49938bbe 0x64c2e04bb58fb6) (w 0x30be1b38352985b 0x20e4618c2e306ad 0x30d6449813c9867 0x174a534c5df14d1)))) (q (q (q (w 0x17bc31849c39386 0x80c3f846318366 0x1c941a94c378e82 0x78c0298b5e8e4b) (w 0x35412e4b5f83ca 0x14b40f1425d8306 0x30ee18082ea9873 0x1faa61ec4a909a1)) (q (w 0x12a42644c3f85c6 0x64c0c681e29883 0x10e450283249887 0x311e29885d6988b) (w 0x31260c9818d03c1 0xe22625c9850b05 0x27a42b24c4d85ae 0x314628f8560989f))) (q (q (w 0xd4a629c31306a1 0x14c45b04c558626 0x316629784ce98af 0x316e294852b0cbd) (w 0x1b262ec4a30f81 0x25e04b809f0682 0xc5618a830f1465 0x225262bc1b918ad)) (q (w 0x6e428948958a62 0xd061a0849a98bf 0xae2630c1b91885 0x11bc1d74c638502) (w 0x319e0bc88ec98cb 0x7fc0bc808703c1 0xdf41c182d882f3 0x7c01281e698d3))))) (q (q (q (q (w 0x95c5f685d518d7 0x6442e04c6d84b6 0x313616a8c4c98df 0xe361c682d3071d) (w 0xe3e0f380550385 0x31c60c9818d1886 0xd422a3c4d50a8d 0xc2639c3db0d06)) (q (w 0x12041aa82fb0026 0x1582009c369011e 0x288a018c4d90a56 0x16c08f42fb88de) (w 0x31d614f815680b7 0x313a63bc9e9092d 0x192263ccc770baa 0xb6263dca6d1252))) (q (q (w 0x6844734c7d870a 0x263e4c784bc91cf 0x132263fc1ad09ed 0x231c0ec4c8189c2) (w 0x2b6c43b847a9907 0x95a43bc3ef0882 0x221451a4c8584ee 0xfd43a648858946)) (q (w 0xfd43a54c878fbe 0xfd43aa4c898f92 0xfbc4154c8b87da 0xae2645cc8b0ec2) (w 0x323e0fe8c8d84e6 0xe2a648c2e30981 0x252a649c2d505ae 0xfbc3ad494b8a66)))) (q (q (q (w 0xfbc4144c95904a 0x1540f14c978ebe 0x95c05c823a80ab 0xd6424b4c9984b6) (w 0x15602a81e69937 0x32761698a391185 0xe745ca8b2d0aed 0x65c0c881e6993f)) (q (w 0x328e25d81d89943 0x32961f185c51915 0x175a653c17b0cbd 0x4043b34ca98a66) (w 0x32b622b88b49957 0x17c2657c083027d 0x12ba658c67700f2 0xb244c244af8592))) (q (q (w 0x14862948520930b 0x284a48ec5311239 0x53c5b64a138a56 0x29d62958a749967) (w 0x2ea249fc52b127d 0x14a46284ba98a66 0x293e2ef8a4e98a3 0x1bc2511c8eb1445)) (q (w 0x271c19e46f1858e 0x18c60af8630867b 0x2bb2541c5d91505 0x5745fe4aed859a) (w 0x2f864758be097fb 0xc8a5e6c3fd1799 0x32d6285850d00ba 0x2fd2575c5e315d5))))))) (q (q (q (q (q (q (w 0x14bc5d14bf58012 0x2bb61698aec9747 0x2eda5e6c46f1799 0x1dc1aa4bb78bb2) (w 0x27ba65bc2e306d2 0x1408f4cb98306 0x6342674cbb8006 0x12a434382ea997b)) (q (w 0x128c25f468790de 0x32fe1c781e290df 0x32fa42cc9dd10b1 0xb8c3bb4cc182d2) (w 0x331600f825a9987 0x2c60a890d1611 0xb5c1e28b769613 0x1740df4b7785aa))) (q (q (w 0x3326286850b198f 0x2e92665c62902e5 0x3262492c925198e 0x13642e04ba58316) (w 0xb861708a32998f 0x2122666c36b0e61 0x1342667c83b09aa 0xb8c41d4c3b9876)) (q (w 0x334e0bb825699a3 0x4e609c83130b5d 0x1b22d7c46f0869 0xe440614cd5868a) (w 0x336624a856699af 0x1d0266dc18b1521 0xcdc1924cdd86d6 0x3386654865e99bf)))) (q (q (q (w 0x261a671c4d50b65 0x4bc09680c50192 0x3fc07e85f0825f 0x339e29984c699cb) (w 0x29aa674c17f0959 0x21c0f44a6b8a5a 0x143c5ae851099d7 0x2a44012825896bb)) (q (w 0xfd45ca4ced845e 0x33160108cc499df 0x33c618283030b89 0x7a2679c40701ad) (w 0x14c44cf4cf58306 0x262c2b94cf7912a 0x33ee3008cca99f3 0x95a67ec6ff0ae5))) (q (q (w 0x5fc61d4cff830a 0x340e1ac83549a03 0x130a682c1fd1751 0x65409a4d0785c6) (w 0x4d60a982b90932 0xae2682c1b91a09 0x30ea684c27f02a6 0x8841254d0b830a)) (q (w 0x343e31785749a1b 0x96a433c5e310cd 0x344e13c8d1182ee 0x1d468ac89f114d) (w 0x159429283889a2f 0x4043b84d198ac2 0x347609e88a71a37 0x128c63f86f70ae5))))) (q (q (q (q (w 0x75268fc2210def 0x1de237ac5730dea 0xa2c14681ad0202 0x348668e8613119e) (w 0xc4c3ee8b5b0fad 0x3484691c7d90fa2 0x20c1d680c30426 0x56407380e90246)) (q (w 0x2c1402082d906fe 0x22342ea852d19e2 0x28b453a856713d2 0x172c2ca859b07c6) (w 0x342e085c50b9a 0x318c62882a1053a 0x1702074c20b09ce 0x32dc41241238b2a))) (q (q (w 0x76c0d6873d106e 0x347430b88e9117a 0x314453a81231a46 0x14b4020808307c6) (w 0x3b40cf8169053a 0x17042e58a2d0b8a 0x82c63182a102b2 0x17544d440ed89ce)) (q (w 0xe2416780ed137a 0x28b42b38cf117ca 0x48c07485c10b96 0x26ba076c20b09ce) (w 0x128c40b43ad835a 0x13ec083881d1353 0x1ac42fd86d5051e 0x110423d46b98d72)))) (q (q (q (w 0xc4c409447b8d72 0x1b561bf82d88d73 0x172c2cd856719e2 0x17044d7c4e70416) (w 0x139c0768c51100a 0x44468d4d218416 0xf8c0d6847a9a37 0x23742e280410626)) (q (w 0x288c46c88df0dde 0xb3c2ea852d06b2 0x159c00382c70016 0x172c4d78a2d14ea) (w 0x3b46908a870b9a 0x82c62882a1053a 0x3a6273812301d2 0x17042e285cb19b1))) (q (q (w 0x82c2738c6301d2 0x31fc4dd824881d3 0x3b611084a302da 0x135c19783bb16c9) (w 0x13ec2bb857305ea 0x6b407684bf0986 0x193c36d88830946 0x884124864b1316)) (q (w 0x14a44d140ed82da 0x3a614080e88493 0x17da23dc52d0081 0x6b43e145f782da) (w 0x176c565464b8f66 0x237422088d89347 0x176c44049af8dde 0x2a1e08187689377)))))) (q (q (q (q (q (w 0x2d960eb88a3114d 0x1cc66cc16d12c5 0xa3a690c72f0fae 0x231c1a949e793ce) (w 0x1cc5b248c783ae 0x300e60185d296cb 0x20f2692c2211091 0xd5a693c7c902da)) (q (w 0x34ae1718d298106 0xaba696c18b03d1 0x9941564d2f83ea 0x2f7e2708bde9a63) (w 0x229a699c08312c5 0x1e42f74d358106 0x30061ce8c009a6f 0xd4c1718313106d))) (q (q (w 0x213c3f74d3986aa 0x17744234d3b939a 0x99c5944d3d8bc2 0x350611785849a7f) (w 0x141e4c285070381 0x4f2466c8cd0841 0x35160888d4380e6 0x16ca5b2c1ad16c9)) (q (w 0x26941d7488b9116 0x352619085129a8f 0x3262539c3f914e5 0xbf45604d4b8ad2) (w 0x32842644d4d898e 0x354618082d89a9f 0x146a6a9c3a705b1 0x302c175451b866a)))) (q (q (q (w 0x2582180c30109a2 0x1b6c27b4961810a 0x355e08685e69aab 0x32026acc4070b85) (w 0x134c4c04c8182f6 0x12642328c689303 0x2c9451c8465893a 0x35760fd8c229ab7)) (q (w 0x357e2c48b15075d 0x19126b0c169049d 0x1bc0f3464580de 0x359629685d69ac7) (w 0x5ec1c7c38f1751 0x35a60b481e09acf 0x4041468aff0cb5 0x35ae26e8c5095ff))) (q (q (w 0x3626b6c25f156d 0x35be07b80f9019a 0x127a445c4d51115 0x177469f4d7187c6) (w 0x35ce2f188649a7f 0x16126bacb9b1219 0x178c55b4425884a 0x35e61328ab69aef)) (q (w 0x35ee0d081691871 0x27726bec33f1471 0xeec2c94d7f8a4a 0x139c56a85c49b03) (w 0x10ca6c1c2850a4a 0x13946274d8588de 0x36260d08a769b0f 0x31a26c5cc69093d))))) (q (q (q (q (w 0x363624c849b07fe 0x66c2968c5118e1 0x268e1b389a29b1f 0x36462c585d919c5) (w 0x2dc26c9c10116e1 0x17e45204d958bb2 0x26d26ccc65b1b2f 0xbd426b4d9b919e)) (q (w 0x355a6cec4bf0986 0x28341484d578212 0x283647481da8523 0x68c0d5816b043d) (w 0x36860d689c29b3f 0x126c24e846913b9 0x2b542918ab288d3 0x36042bb4da38812))) (q (q (w 0x12a42134d818ae6 0x2b5e2708ad69b4b 0x8d269bc07d1a6d 0x14a42b14da78182) (w 0x16646a84da98a3e 0x15ca6a8c52f0952 0xe1c591462f8c5e 0x36b62e585829b57)) (q (w 0x2e426d7c08303b5 0x115424d84991afa 0x36c647284989afb 0x13326d9c2831ab1) (w 0x75a6dacc59095e 0x12a461d4db79146 0x31f61bf8c7c9b73 0x2d3a6ddc1ad0515)))) (q (q (q (w 0x2d3e147828b014e 0x95c02a8c6b17d9 0x22e26dec18517ee 0x8046c74dbf8106) (w 0x31b602a8c6c9b1f 0x48a6e0c4a30aed 0x9c1754dc3832e 0x2af60cd8abc9b8b)) (q (w 0x2b1e1478ac70841 0x34ba6a8c5231aa1 0x14726e3c5fd0cc2 0xe142b24b8d971a) (w 0x7d46b944db89b6 0xcbc373851c9ae7 0x1b9e63f84fb0be6 0x22426e4c43b149d))) (q (q (w 0x10242e24dcb89aa 0x13ea6e6c27d09be 0x128c6e7ca6d1372 0x374e0888a469ba3) (w 0x23a591c4571645 0x34dc3d4402f805e 0x34de27482d8811f 0x26da6eac5f91a69)) (q (w 0x5dc64c49b78626 0x37664ee84989baf 0x36326edc38311c9 0x6b44f34d8d82a2) (w 0x3776133876693cf 0x2192115c6430455 0x1cc45c464383f6 0x60c6364ddf83e6)))))))))) (q (q (q (w 0x5dc02a4de1800e 0x7a403788b89bc7 0x379e16d84ce9bcb 0x211a6f4c06f12dd) (w 0x182c08a4deb949e 0x228c0ed40018002 0x182e0d0863a822b 0x4f2451c07312c5)) (q (w 0xafc1f0485d90ba 0xd3453d4ded8576 0x37c60f380409bdf 0x7ac037816903a2) (w 0x584053822a9be7 0x10da6fac07f0457 0x30940204df78762 0x36fe4e58dbe9bf3))) (q (q (w 0x274c6fdc2e30cb9 0x37fe13085ec9bfb 0x603d807f0001 0x170a675c1b919d5) (w 0x13ac2e24e0195aa 0xfac1b08a309c07 0x139c2e24e0585ba 0x382608187289c0f)) (q (w 0x1cfa705c3ed10fd 0x280a706c36906ce 0x6845324a038206 0x34ac0ed84c3061a) (w 0x532c16d05c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367541195838472207),(9,58492806812863093263833902528308846606),(22,381132868086438622484051445136945460682762),(23,82209907541635740163252238),(24,1121528814205984944),(32,1425454),(37,128451098641342737766514699),(39,6494024117452704669832),(42,1071953480082833547),(45,914332989407846546),(53,544755278406032920444406988938),(71,2028404388097315963414624241598479),(75,53198639723788536736989320),(86,15532527832722422530067),(87,65289816507427531120648328),(116,16712081601),(118,163354646046384696539016463816118745096239),(138,1292558934397468686),(145,136905507012792),(146,107214867234971),(151,47189622319125794414170373024674619398),(154,8302034751046783795353),(156,481935193276629006),(179,1819509228529090594),(185,1324087980348203014),(186,1324114368627269638),(188,96218677125255),(196,1040432681274515591),(217,10994520702001000833034),(218,28790374470),(271,2028404386284037923462672724082694),(274,132506923573467),(275,19441987887311658655405553198144315410),(276,34458075451054643992690715),(277,282270278373146871828672757766),(281,1094477525197996179),(287,1504313883556110433),(289,15385107005820423782420),(292,132506923581610),(302,824256600088977543),(309,1441222253865246745),(324,7505387856700126030729720984199195),(328,265739868624338958),(341,1094498417932353582),(357,14794739153262386675778),(368,2089335804690104027783202842165254),(373,13423403142),(374,15436669062),(381,70730462473201304657821890),(384,1071983720075149455),(394,30226503171627150095958022),(396,12175328519691929477130),(401,119860459298954),(402,128656552321162),(403,128657491845258),(414,8191340771957957787802),(416,8302034753246612160653),(454,131956429430928),(455,71939720383730712281735334),(466,12470512453668838203410),(470,3984978645767281827866),(471,119860996235410),(472,133055135768722),(473,133055538421906),(488,8966135555399117086874),(490,1121531011081502914),(499,14942407690241203339330),(504,238052857880632),(518,136354476007576),(520,511805949951477851509452113648690531991618),(530,9003105605290091569330),(531,1121529913650462902),(532,1071985919098724522),(552,157234122432529),(559,995415927595483293),(562,68010268680575800996765841),(564,75263934305757314929655965),(572,1085497268139327673),(573,16175194158),(594,194621209362531),(595,194621209395299),(597,6899901992032109551670),(598,16242229475),(599,16242262243),(619,1621361844068098120),(621,8892402627246401388689),(643,131406874632330),(653,269902968788200383292715319340),(654,1639371844329504812),(656,1085496717980950733),(673,38690090848694061415014456),(675,111225898316026438285582384),(684,9150404751430072582169),(686,1058448728716075162),(712,1675403390463148084),(713,1675405039931916340),(715,75264487762129319485833410),(727,1013430877135913114),(730,8966176068551893532811),(731,1540294300586934342),(735,75264524673638463893602498),(739,8966189605742276329642),(745,3539072),(754,15053124194477139558464),(755,14351864145614343323654),(756,2941243),(757,14499438098204019736582),(758,1747451634491162658),(759,14942159955973048975366),(760,15089733908562725388294),(761,1842027226665943074),(762,3449143),(763,3837386676579871416367),(764,3514655),(765,3547451),(766,3383424),(767,3350793),(768,1769969632628015138),(770,3481873),(771,262473513392659557448776171530),(772,3449113),(773,94011398602766),(774,3416349),(775,3514653),(776,3383583),(780,1085498367583994039),(781,30226503171627150028849158),(782,1805998429646979106),(783,14499591248083033849922),(784,14905550241887463145536),(785,3187043),(786,75264524673631866286899405),(787,8191345281051921670291),(790,14647165200672710262850),(791,576524531696156722),(792,163425616307353245215308726278),(793,3350827),(794,1445681871819456550),(797,25841342136334),(799,3547439),(800,1121530463808970968),(801,70376328011793),(802,1071953480081825807),(803,3318109),(804,1558304301117038618),(805,8633913996085943459883),(806,1400645325454360590),(809,3547447),(810,70372704010266),(814,13208332681418425950255),(815,15705358563),(817,3088705),(818,4722659243236857790478),(820,3547457),(821,183631797157902),(822,2028448957264014187361744988487686),(823,14942313105852063088706),(824,136355885244595),(825,124804368777350),(826,576523980396781594),(827,15052993570294320398402),(828,55497419007053436558229601451265015874),(830,56831271429371022594851248245039448098),(831,508960090112999438),(833,2810191),(834,1099011914909565140),(835,8966189605742343676104),(838,12507189738243388162054),(839,7302553858654636807934968194465862),(841,2809882),(843,3514711),(845,12728703817006916894786),(846,767589927746594993310368456754),(847,1103452285570842680),(850,3514715),(853,80273610948643),(855,80273610948709),(857,63228026224654),(858,3514721),(859,1035908187906162790),(860,1008926170479853643),(861,1089951383434608754),(863,13097485548602093813766),(864,1013431976244936864),(865,1896081967267758105),(866,1099008066551611586),(867,1504261106326790224),(874,8892285521561394888849),(875,2973999),(877,3481963),(883,492747478663925329136632426849514614505506),(884,1080944184179867760),(886,3022976),(887,702641815480746012),(888,9187573055922657452232),(890,287236849347309189185243791398),(891,287236849716500806075570077743),(895,136904768422005),(897,106114684551321),(899,1116972981198831736),(901,3449209),(902,1053922586415644778),(903,657604719695413264),(904,8892407127548567888066),(905,1544791853705740358),(906,101167352135815),(907,8590680093),(908,157791931555866),(909,1121523865061171353),(910,576519583088468048),(911,16712098008),(912,15089733922307694616582),(913,188571210792974),(914,190770636734478),(932,117269494144196338226946082),(936,684627416971264024),(946,1013431425616593053),(960,8194979881215310306588647251050566),(973,6912868369),(975,8892389116998885998786),(976,1639371844329545772),(979,14564253847),(980,122105197422654854925770786),(981,133605831155925),(1061,8264925050529462878257),(1062,1540294301392265304),(1063,864786795631353905),(1064,576523981134979160),(1065,196819561537571),(1066,121510599205058),(1067,9150233644884560453681),(1068,75264635295540715751743671),(1069,9187541518629631230146),(1070,21542158350),(1071,136903694680241),(1072,2941231),(1073,9150621011627119288416),(1074,8590467120),(1075,157786428678192),(1076,19193880635),(1077,1288165847501062264),(1078,1008908577555570715),(1079,13208386729564038815782),(1080,3383599),(1081,13872496542763753201752),(1082,1035947773545725979),(1083,436899197002948633),(1084,2891790),(1085,1504264404861722698),(1086,576527280542253112),(1087,70375254491224),(1088,70375254458448),(1089,3481959),(1090,4722884455657577693222),(1091,100617260687510),(1092,12282380438),(1093,4722911482203815600184),(1094,119311240405195),(1095,20334198798),(1096,576522881690370096),(1097,3547423),(1098,1058448728514674830),(1099,11142297321521979711530),(1100,828762948495417479),(1101,11806492730053185962031),(1102,3506304),(1103,2351232),(1104,70372502724658),(1105,26391433494545),(1106,130857723322563),(1107,157236270161934),(1108,11142315338119512449038),(1109,911162559004888571988586995760),(1110,8965991420966902775942),(1111,70376864882713),(1112,995401077208334400),(1113,132506923630800),(1114,8302025745496863408282),(1115,136905506832562),(1116,70373106647054),(1117,10536615994),(1118,3481935),(1119,70375657046030),(1120,132504104665248),(1121,8892344075504450085024),(1122,3514703),(1123,2951812344557387202574),(1124,231450956193830),(1125,986394981559394438),(1126,3394610777814538207258),(1127,3416379),(1128,2580767),(1129,123155839189050),(1130,1008911882130563130),(1131,1008926176184377434),(1132,981864992377716826),(1133,864771402066083904),(1134,1008886590141939808),(1135,837749804301860922),(1136,247613398103517356856889933858),(1137,3440768),(1138,123709890822338),(1139,8781690611216795689003),(1140,3481903),(1141,122060556427459),(1142,8781442908838572466311),(1143,199018786103370),(1144,2810167),(1145,157783677132838),(1146,68010158004624857327222944),(1147,3449175),(1148,2810143),(1149,5906153498),(1150,74962330098708305973674178),(1151,229252134223898),(1152,157783677132850),(1153,157783609983014),(1154,819735405792378934),(1155,576486593645559822),(1156,1544761063621574670),(1157,1040432131183337622),(1158,121510733349058),(1159,1117015865104736310),(1160,13208413754460270772294),(1161,9150593972441799458873),(1162,56630754623505),(1163,14315123807345938333762),(1164,136905506881720),(1165,8781708627814328426662),(1166,1062978718233223343),(1167,123616834470152191827386402),(1168,265742617940377626),(1169,136905506963634),(1170,8966180598543021457582),(1171,1071985919098839245),(1172,3416411),(1173,134156593627341),(1174,4243165518152600174618),(1175,1094503917571162290),(1176,75264524615086170575487160),(1177,136905507012824),(1178,136352327802993),(1179,2744607),(1180,5369282574),(1181,136355549806721),(1182,136354475802753),(1183,132506654916783),(1184,1117015865105063990),(1185,837771247530205330),(1186,1121520015226888345),(1187,5906153486),(1188,1044962120432017583),(1189,1040432130981970062),(1190,1089997568291422291),(1191,8781492448434473517195),(1192,1089990969476669504),(1193,130857387450534),(1194,13208413754460270542886),(1195,783706608773414958),(1196,8634085096041432768608),(1197,66196252509633430609363084),(1198,1008926173768187931),(1199,1117019166458519654),(1200,8781492448984833335435),(1201,26391433494542),(1202,1085498366040080551),(1203,1071962825931669646),(1204,1071962826468614286),(1205,1035930179346415643),(1206,8590147598),(1207,1048590),(1208,842274297670213779),(1209,1085498366644265136),(1210,3481969),(1211,1085473625417711761),(1212,1414189110826229786),(1213,3449203),(1214,3039547),(1215,1418697662014439474),(1216,1085498363892047977),(1217,8486484158686758821927),(1218,16040878255),(1219,2028404384167642876792489273040902),(1220,264949393987766175309473398790),(1221,3416435),(1222,11142315338119445266446),(1223,35063091988392191936053318),(1224,4722659243236857823246),(1225,193521630584920),(1226,166579971440682),(1227,1116976274834137143),(1228,9150422825756194070571),(1229,19193348113),(1230,1071985919098314891),(1231,1071985919098216587),(1232,113643749955255696299327544),(1233,66528037576796),(1234,14161469587),(1235,134156593750236),(1236,8486484121854260568154),(1237,7505387889043061214556849848541282),(1238,8191345281055680061587),(1239,67707889381477186628796509),(1240,130853629149326),(1241,1117025764334338260),(1242,1414193508872806426),(1243,13355929156955450859567),(1244,3416427),(1245,66526963761232),(1246,134706416476306),(1247,1071952929722867854),(1248,35063092006408789468790858),(1249,70372704010282),(1250,8781695141208057757735),(1251,122060489121946),(1252,1612416766616289350),(1253,1080959577744744497),(1254,1080943079768596527),(1255,100617193570454),(1256,9150449786876590481433),(1257,3449191),(1258,31133455732192963578871822),(1259,1013431426891710658),(1260,886434588447027815095504207910),(1261,132507124990160),(1262,1121520016837673154),(1263,7084387452663326171179),(1264,13872528070710124806169),(1265,8634112159971199967296),(1266,16712106200),(1267,3947868970543292301326),(1268,1085491219483205826),(1269,6912868366),(1270,1094477526070509718),(1271,8929061901822569136274),(1272,9150598492535645274264),(1273,136905573728361),(1274,1094477526070542490),(1275,1013431976714641568),(1276,15839469781),(1277,22952960088),(1278,954875284208885897),(1279,14564253830),(1280,819750799357165583),(1281,4722803382617142657053),(1282,999919527894032538),(1283,98416760938634),(1284,1094498968359362743),(1285,2842911),(1286,1914055682974597134),(1287,32438948675598),(1288,8302034753246612430993),(1289,1121528814205984976),(1290,576519582350270546),(1291,247615514018863101733507317766),(1292,1071983718934585510),(1293,1099011915513651410),(1294,157783878352922),(1295,3959767066),(1296,3959767069),(1297,8634076146574324023500),(1298,30790016974862),(1299,1558304301049856026),(1300,13873055053439984148568),(1301,8670992143371883397274),(1302,1085498367919587521),(1303,9187564047074940551344),(1304,576514084523606086),(1305,247615513981974117185715519494),(1306,3473536),(1307,8302034753246813225063),(1308,1013429226861772953),(1309,75264524673637914204905666),(1310,1558304301117038621),(1311,576514084523163665),(1312,19193618461),(1313,53331011780633),(1314,13872784779737511657560),(1315,8590319642),(1316,481935743770664974),(1317,19194404878),(1318,1099011914909311159),(1319,193521630584924),(1320,16175128798),(1321,1558304301049856059),(1322,130857387704518),(1323,1048602),(1324,2744448),(1325,70373710807054),(1326,2744334),(1327,5369315342),(1328,1048593),(1329,188024206442515),(1330,7261929673336221735282877984530446),(1331,30790016974874),(1332,1657386792527921249),(1333,1085463728873414798),(1334,3408000),(1335,1085496717376848066),(1336,1094498968963268755),(1337,1585337445699559497),(1338,132506990731457),(1339,70372703944730),(1340,9187577559523492823249),(1341,8590655558),(1342,8590680123),(1343,12282175623),(1344,8590778456),(1345,544999334170386520),(1346,16711876821),(1347,837755298705260571),(1348,8781695141208057913538),(1349,8302034751047790174353),(1350,183632468197446),(1351,5369282577),(1352,1094477526137757862),(1353,576493191252230170),(1354,576527276448301081),(1355,136905506881749),(1356,23689641998),(1357,136904768684215),(1358,576510784042319914),(1359,101167352135857),(1360,2842752),(1361,188023401283666),(1362,1067476821644869837),(1363,576527279736946744),(1364,16175161566),(1365,8590606406),(1366,950360688727310483),(1367,19260964946),(1368,106115154460838),(1369,9187573053173878292674),(1370,116560246309013),(1371,8590467128),(1372,1071985919098437707),(1373,1121527164602958040),(1374,1071983720075305143),(1375,15772475614),(1376,8781695141208057774274),(1377,172629432950826),(1378,136905507045596),(1379,7018491221147943374168108472688666),(1380,1414180314733232170),(1381,70375254491216),(1382,1585320401054597185),(1383,70376328274012),(1384,1090000317541212365),(1385,16711950549),(1386,1121515617918664857),(1387,136905574113473),(1388,172633727918122),(1389,19193880605),(1390,172629432950834),(1391,1121528814340243664),(1392,172627285327901),(1393,3547150),(1394,1099010266179010764),(1395,43985431379982),(1396,43985162944529),(1397,436893149018202137),(1398,8929309628392866971849),(1399,8302025743848535466129),(1400,133606502310101),(1401,1094477526137757735),(1402,136904768684209),(1403,8633918497494601515146),(1404,8929278090550621724846),(1405,2629760),(1406,238052857880624),(1407,3959832605),(1408,58830046847005),(1409,1094503917571219669),(1410,999920078253801619),(1411,616566985646772398556783976642),(1412,8966117539350064611467),(1413,1292583676697788442),(1414,136905506963666),(1415,2342929),(1416,132507124760781),(1417,247613398103512853256054390794),(1418,133605831123122),(1419,1052321879954918158025959948358),(1420,40686628061198),(1421,136904768725208),(1422,1292583126337929242),(1423,9003092100538791796940),(1424,119861331779735),(1425,8302034752697057648785),(1426,1013431975707648145),(1427,5369315345),(1428,70373106712624),(1429,32438411804686),(1430,3039575),(1431,183623811153937),(1432,226507985788976),(1433,1080959577745260609),(1434,1269888),(1435,50583642456090),(1436,1117025764669882573),(1437,13577380161132188532753),(1438,43985431379985),(1439,23018553358),(1440,4722911482202137485337),(1441,8892402596457726746766),(1442,62127373238289),(1443,1071983720074838104),(1444,136905372819672),(1445,1630361895557619754),(1446,157788039430169),(1447,777460802746692388027759951914),(1448,28790423634),(1449,1067475172176052429),(1450,19193880587),(1451,999920078253195352),(1452,12618671958332241805382),(1453,4243215057748501282830),(1454,1090000867967975594),(1455,71938244396500788295458962),(1456,8781708649257623699594),(1457,30226503176130749656219675),(1458,3948013091778749390865),(1459,66525956612110),(1460,13318846477486608433158),(1461,1544798451580813394),(1462,106113610752145),(1463,136904768684185),(1464,8590147601),(1465,70374851321870),(1466,4243237584543737929816),(1467,72543851211628798608564368),(1468,136904701575321),(1469,1099010266179010769),(1470,28790546520),(1471,71939609680765316733960386),(1472,999920078252826699),(1473,103375481002012110670659654),(1474,2343067),(1475,196819561537634),(1476,157235196518426),(1477,8929224051753676865611),(1478,33853944789819433242951714),(1479,136905574113463),(1480,1117025764334338265),(1481,1666395641519816795),(1482,188024206614616),(1483,235852962422872),(1484,8892402627796627103889),(1485,1085498367919333552),(1486,891425031574052344718624047176),(1487,111225898316026437949849648),(1488,22951952391),(1489,73450951463264434129682626),(1490,1089973376754573489),(1491,11879317569),(1492,127005405601962),(1493,183624683593798),(1494,130307833028746),(1495,70376328274008),(1496,11142342353119804006414),(1497,247616118703174372530829410332),(1498,1080966175620202523),(1499,500915750973232424705161973518060919259202),(1500,1630361895557636173),(1501,157236269916174),(1502,8191340772507579334810),(1503,8929066404872709161106),(1504,132506923507913),(1505,8929224051753676865738),(1506,828762947153215635),(1507,72846082666534654858248352),(1508,22952075346),(1509,1558308700170182715),(1510,75264561508572668794323138),(1511,101167351095335),(1512,576524531696156754),(1513,136904701575351),(1514,136905104359608),(1515,1630433364417462314),(1516,73148756843296081651073229),(1517,9187577556774378152130),(1518,70730351792736861997449354),(1519,136904701575361),(1520,73148646162831639393763532),(1521,508956790638223377),(1522,1008921229120831632),(1523,9187491980683265982624),(1524,134156190974157),(1525,6899906535768877908119),(1526,873796744135131270),(1527,56630217752593),(1528,8966135548799832473746),(1529,2974031),(1530,8929066404873044705419),(1531,1040432681274695830),(1532,8634085135073625366571),(1533,71939757254709658328088714),(1534,2089335797133173826439968242941962),(1535,6862837375892594237487),(1536,13651113095329869160503),(1537,576487143736950822),(1538,11437499272096421175334),(1539,72846451619420630209118346),(1540,2176941006520437751822),(1541,1071983720074961031),(1542,1121526065225498841),(1543,130873009199293903900368938),(1544,133055739748498),(1545,8486511133003174240295),(1546,73450434882357931407851674),(1547,9187564047074940698790),(1548,13651113095330943262770),(1549,1121529913046163639),(1550,62127104802833),(1551,6862837375893399617562),(1552,183625354706958),(1553,13577380161131920097297),(1554,1048623),(1555,8486511180284925698087),(1556,1008885488952279121),(1557,6912933902),(1558,136905574121649),(1559,1504264404458881038),(1560,183625354657806),(1561,12323506031599903391758),(1562,29058351118),(1563,8929021365024385925136),(1564,1085464278964977830),(1565,1071983720075149446),(1566,8966189605742276296870),(1567,126456722677824),(1568,8966189605742343676070),(1569,130854300278954),(1570,8634076146023963771018),(1571,15772401839),(1572,101716571013262),(1573,9003105614084372316335),(1574,123159598211216),(1575,72846562326919316359364784),(1576,132506923630768),(1577,1504261105521393734),(1578,1504261105521393678),(1579,8670987648018593210506),(1580,1058473471284658342),(1581,16175194339),(1582,8486321992267675230262),(1583,8781708649256550097071),(1584,1071985916481314991),(1585,136902151110816),(1586,1013432525933666450),(1587,1071953480082661511),(1588,1013426478418247825),(1589,1071953480082710663),(1590,589326863472449989976341733542),(1591,136905573728423),(1592,1071985366658392239),(1593,396361852554657862),(1594,864793943598104720),(1595,72846082666534655126831298),(1596,596757224935116684842315038896),(1597,576519582350270490),(1598,1085484072456175761),(1599,13355929156955920621615),(1600,1121527164602957999),(1601,1508732266602610702),(1602,1121502422369714342),(1603,1116994972370542650),(1604,1116992773347287094),(1605,136354475475033),(1606,106115154444448),(1607,106115154436256),(1608,196819561537574),(1609,131955691233424),(1610,1053965468308422745),(1611,1089994265327452249),(1612,1089973376754573478),(1613,1013431976714764369),(1614,72846082666524208289546393),(1615,517967839324995634),(1616,130857521504398),(1617,91277773661069779199713294),(1618,1044958271201542233),(1619,128658095595687),(1620,15503966383),(1621,819740898048262171),(1622,8302021228151058964634),(1623,2342959),(1624,16617053857906804222925970537476907014),(1625,12953264273),(1626,8781713157805590659276),(1627,1504258906900520977),(1628,73146875099735434166681735),(1629,102265051635847),(1630,1071984270166769849),(1631,8781704123664945242278),(1632,8781704123664945242151),(1633,126454306758684),(1634,101167351849095),(1635,1121530463808970936),(1636,8781713157805590397102),(1637,1765440743830511622),(1638,864770300876300352),(1639,9150675058121249792105),(1640,133056342933575),(1641,101167352135855),(1642,130302598029450),(1643,6567734527056520831059),(1644,463901001410535438),(1645,1094477526137757873),(1646,1089950282312196177),(1647,128656887865482),(1648,128658095980719),(1649,113643749955257346237980728),(1650,15089733908563463725062),(1651,1044962122311188655),(1652,133056142172327),(1653,71939757079054428111249543),(1654,1094477526137757831),(1655,1540297600732454937),(1656,136903225057464),(1657,9187491977930661314694),(1658,8781474434036232470663),(1659,8670987630975357599883),(1660,1878064824006230066),(1661,247604330274309425914209124358),(1662,111834825837838182355058738),(1663,1040432681274720431),(1664,1071983720075288710),(1665,183632468164622),(1666,1058472918978617519),(1667,196819494387750),(1668,123708011577497),(1669,8781690634856765448326),(1670,1396179110363332663),(1671,576524531696025650),(1672,101167352111254),(1673,100617059246230),(1674,70374851567630),(1675,70374851567633),(1676,72846562326918765798097040),(1677,119857236893723),(1678,1288149350664855566),(1679,287236849716500806075570118703),(1680,69520097465186833368743983),(1681,599233709661055669743544385550),(1682,9150674997644418801715),(1683,9150620988537844391975),(1684,183623408468015),(1685,183625354657839),(1686,1071954029838680206),(1687,1441222257086570543),(1688,1441222253865263129),(1689,3221610534),(1690,157236270161967),(1691,1085495617529675970),(1692,12323479010000729931790),(1693,8855301942176215605295),(1694,136355549028417),(1695,66524816007216),(1696,1099011913835569335),(1697,157233317101585),(1698,1288079525166833681),(1699,119860996235447),(1700,8781708649257690808459),(1701,837770698042949747),(1702,8781695141208057848002),(1703,8781690634856228503694),(1704,74055672636498179599646886),(1705,8966104024153404801218),(1706,1914089222441812010),(1707,14351864159359312551942),(1708,1121530462734844057),(1709,68010268581477917295583377),(1710,13577380161131920236561),(1711,1094498968896159890),(1712,170435509936178),(1713,1071953480082833423),(1714,16175055023),(1715,8781704148404627964079),(1716,792729753094307879),(1717,132506923622576),(1718,12416188481),(1719,534845714274322056791045767302),(1720,1013430876397371481),(1721,62128917061679),(1722,72846562344931516315353264),(1723,6510092344),(1724,70373106704409),(1725,1085464278963937319),(1726,614091407799670054111153488025),(1727,9187564046524782158018),(1728,112443752355270242096021554),(1729,1121528814272790681),(1730,1013430877135978650),(1731,616566986126414763871167856816),(1732,94016834592794),(1733,68010194893609404044935313),(1734,8302034753245873905809),(1735,132503634911407),(1736,13873054991866326212664),(1737,70372703838225),(1738,66528036995089),(1739,28790186013),(1740,21139775517),(1741,1878064270491967514),(1742,108816532174566936611143718),(1743,2028404386284037923464322595741730),(1744,576519580135342127),(1745,75264598447096812487065753),(1746,1121529913650503862),(1747,116010960470195),(1748,132506923434160),(1749,8892344075504718160017),(1750,133606569427122),(1751,166029410254886),(1752,8302034751047253639328),(1753,1121530462734917785),(1754,1089998668676251814),(1755,1292559484488859662),(1756,8966189605742276034694),(1757,1414189110826254383),(1758,71939609536631984769859759),(1759,8855220860889174908975),(1760,13651108587333000773682),(1761,136905506619569),(1762,13423403159),(1763,70376328011823),(1764,193528878473313),(1765,4722911480553876881456),(1766,1121523314298642585),(1767,576519582752784426),(1768,4722884455657577725994),(1769,70374851567663),(1770,235851351547951),(1771,1089973376754573487),(1772,75263934305763912670789792),(1773,1013431426220572817),(1774,6715317470896962609180),(1775,70373106638865),(1776,71939314343690258917744775),(1777,1071957328440713355),(1778,71937543393199438946639920),(1779,1071984270166507591),(1780,1171584),(1781,12987624852548561412188),(1782,2801731),(1783,70374650421263),(1784,1071953479478657070),(1785,130845172359183),(1786,282270278373146871828672798730),(1787,73148129640482377456369810),(1788,1425536),(1789,1612345298024587311),(1790,1896072074548928559),(1791,117269494144199087408644130),(1792,9187577539179641766041),(1793,136903694819512),(1794,8590729289),(1795,136905372663992),(1796,702640712814125072),(1797,70376865144924),(1798,131951059804241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf841db869b07f5 0xb8c1b2835f07be 0x138426743fb9842 0x383e2e685c28d37) (w 0xf2c708c3090815 0x36ba709c5c30b82 0x3856127864f11d2 0x1d2a70bc08303ad)) (q (w 0x1d3a2acc9970ab2 0x32ba4cbc99713a2 0x5dc0f349d18bf2 0x16543424e1983fe) (w 0x387647c8b949c37 0xedc195807d1961 0x107c2108bbb0746 0x21fc49482f71126))) (q (q (w 0x11045368acb0ba6 0x1cc3a14cb18206 0x211c28f88429c3f 0x1cfc28f873c9c43) (w 0x200c3c88cb09c47 0x38964208779105e 0xf72501c4411405 0x21fc52b8697082e)) (q (w 0xa7c0ad4417913a 0x16542128ac49c4f 0x139c1068560884b 0x148c56a4e298baa) (w 0x38b603b87409c57 0xb2419c8ad513c9 0x16542ea84270a1e 0x1dc4c84e2f958a)))) (q (q (q (w 0x360c7144e3183e6 0x177c3f187ef1c53 0x209a71ac5e31c67 0x1fec3f385e11c52) (w 0x389e6fc8e271c6a 0x38d63a182670e59 0x38de15782ad03e6 0x198471cc611195d)) (q (w 0x38f649e8df89c77 0x14145d64e279c4e 0xd9c3f7450580ba 0x38fe03b8730975b) (w 0x39061628321001d 0x206a721c08306a9 0x1b82722c77b0206 0x223c0eb4e478bce))) (q (q (w 0x392e01d80f49c93 0x19da726c7fb1b05 0x219a727c449088e 0x1f4c397813f03e6) (w 0xb6c68148678106 0x136426788251166 0x23a445e88231152 0x258c30b816902da)) (q (w 0x1cdc413813f03e6 0x30942f185e10f7a 0x219e2ea808310ce 0x320e0b68c831841) (w 0x25f64da897d1801 0x219e71388670081 0x147c41482130849 0x233c41289b5051a))))) (q (q (q (q (w 0x29045958613035a 0x1dcc41380830202 0x23542f185e10f7a 0x219c0a184711bf2) (w 0x109671e8e270082 0x219e020807712dd 0x76c0f781ab043d 0x133c0b48d33049e)) (q (w 0x1fac16d82e509b2 0x23a445e8cb706aa 0x4fc30a86170bea 0x1f843c387e90baa) (w 0x177c3f7807706d2 0x1043988867127a 0x10943e587b50fce 0x38cc49e48679c4e))) (q (q (w 0x10943f388671bf2 0x219e0c88c98884b 0x4fa681c5c51232 0x9f47034e338bf2) (w 0x394e10986549ca3 0x29da72ac17f1931 0x12cc2d84e57835a 0x62c2b045b1896e)) (q (w 0x393456284e71932 0x24f413e85d508c2 0x9640738e069cb3 0x4045074e5b84fa) (w 0x20c72c87731cbb 0x389c46a804108e2 0x17844138e5b0426 0x10946fc893d0bc6)))) (q (q (q (w 0x368e6d189189cb3 0x3324674cce91931 0x397e2ea851f158a 0x6b410989951151) (w 0x30362928c0c932b 0x39442048ad51a32 0x397c3f6899503d6 0x1f8c2ea815b08c2)) (q (w 0x1fbc72d827d0f96 0x37e449e87e70bbe 0x10472c8083084a 0x1daa0adc4711c4e) (w 0x20c0ad81431cba 0x84c71387cb0082 0x1f9c2ef87ef1cb6 0x10946fc893d1cb2))) (q (q (w 0x36a45cd8be482b7 0x10962ea851f0a1e 0x17124cac35906a5 0x6840ed4d1989b2) (w 0x39460bf8a909c4f 0x396616482c3098d 0x396e00180050241 0x3dc07783cf1569)) (q (w 0x20c2f1896e81ef 0x6c07b43cf8082 0x6e06a871504b6 0xb6207bc1110f65) (w 0x17142e1859b09d6 0x166c2e14e5d95aa 0x39862ea89da9cbf 0x116e22d80cf026d)))))) (q (q (q (q (q (w 0x48a72ec27d1cb9 0x96c11d8e638322 0x19c09b80e304b2 0x9f46818a7f001e) (w 0x63c077406788da 0x19c06680d304b6 0x397453f88cb04fa 0x38e4cc884280cf)) (q (w 0x76a11dc2c314a9 0x2c62465c15f02ba 0x208a732c2bb057a 0x62c1fd83df1bce) (w 0x17142b0873707c6 0x393414284e71c52 0x185c41388f7117a 0x309409f85e10c2a))) (q (q (w 0x10406d85d50106 0x20ac3fd87f91042 0x17746fc43cf879e 0x193412743cf879e) (w 0x19362f08dc687f7 0xde2033c0670545 0x76a1bcc62d0d16 0x6b46d0868b979e)) (q (w 0xa2a5e7c5d30c7e 0x12a4680468b8d16 0x6342644dc78baa 0xc02714c5d50336) (w 0x17545b043018baa 0x3936171891096c3 0x3242703c2851c0d 0x3435b4c9182da)))) (q (q (q (w 0x27242e24e678016 0x37766ee877e9393 0x2382734cdfb1071 0x238640a878b0fea) (w 0x38062e585231c01 0x160a735c5d51991 0x301a736c5811b4e 0x301e164800b058a)) (q (w 0x1daa737c2850245 0x13cc0ed4e719176 0x5b40418d2b1bf6 0x174c31f889d118a) (w 0x1e743f68a351106 0x39d60da86509ce7 0x84c2c0824f0722 0x1faa73bc9230b2a))) (q (q (w 0x20c5324e739ce6 0x22744628a658baa 0x28d444185d30c7e 0x299273cc7eb0f6a) (w 0x1a5431f88bd1106 0x39e47394a658d32 0x39ce1e787b50f3a 0x128c6fd8ae30d95)) (q (w 0x20c61f8e770fe2 0x1fb449e87eb02da 0x27aa571c7b50cbe 0x30fc53283df08ee) (w 0x1f9c3da87eb0106 0xf3c3ce8e7315c6 0x133c16d893888ef 0x3144459818b06b2))))) (q (q (q (q (w 0x39ba49cc5d509b2 0x62c01849eb89b2 0x17542648d8314cb 0x20c49c4ae389b2) (w 0x1fbc4f58ae3095e 0x11dc6fc893d0bbe 0xf3c3f1879d0fce 0x5bc5b484d688ef)) (q (w 0x221425e831706c2 0xb8c6958c2114c6 0x28d444188bd0946 0x1e1c29b88e311ee) (w 0x20c2cf87e70fc2 0x308226bc3cf0f3a 0x22f426b87ef06ce 0x1e743f38083146a))) (q (q (w 0x20c3ce44d7879e 0x2f3c60d87ca9273 0x24e43ce865f0fda 0x11dc13e84d70fe2) (w 0x135e1e787ed0fd6 0x5bc4f5c3950cd9 0xf6c18b831106c2 0x34ac6108a63110a)) (q (w 0x28d445e82e307da 0x2b8e04188e311ee 0x1e743f087870fd2 0x162c5228bce96d3) (w 0xe4450485810f96 0x238c38488f707b6 0x24e41f682e30bfa 0x197c3f38b690fe2)))) (q (q (q (w 0x1fb426b87f308ee 0x135e1e787eb0f3a 0x1fba522c1ad1539 0xc341b3850b0a3e) (w 0xb8c2ea8d2b06aa 0x1e743f38a59153b 0x135c3f58939079e 0x2a025b4c4ad079e)) (q (w 0x17025e7c7eb07da 0x5a426982570af6 0x2a7425084c3097a 0xb8c13e88bd1106) (w 0x1e7404187e7146a 0x1f9a54ec477079e 0x2da454e87f3179e 0x135e1e787eb09ae))) (q (q (w 0x1e41ee82e107bd 0x238c47b83ed00fa 0xb8421f887e85c3 0xa1c03342e187da) (w 0x4746fb40678fc6 0x236c16b845d063a 0x25c414f801b1cba 0x56c23880670f96)) (q (w 0x11dc49e827d0fc6 0x1a12033c3cf09ae 0x102420085810de2 0x9f403389190b2a) (w 0x177c3f78477127a 0x197c1e787e709ae 0x12b44938e5c80cf 0x11c413e85d51b46))))))) (q (q (q (q (q (q (w 0x24f41e787e300ce 0x2b22033c47709ae 0x11043b5415b835a 0x5fc2ea869a879f) (w 0x9f40c48dcd05d6 0x284a033c47700ce 0xfb44dd44018a4a 0x19e0338e3c88ef)) (q (w 0x385226bc16d10dd 0x1bc60b681ad0442 0x3242493c221049d 0x224c6574a9d93a6) (w 0x2da6080813c9593 0x2f3e04182a10ece 0x2eea60dc29d00cd 0x3a44214c918106))) (q (q (w 0x2ed41484d83907e 0x20c0d682210542 0x368e07487c50fb6 0x1dfc6e6c1011655) (w 0x1f7c4cc80830542 0x176c6c180411b46 0x368e0338df90bbe 0x368c42280e91091)) (q (w 0x37e403385df0bb6 0x1dcc08082909b47 0x8840d680830542 0x20943de87d31052) (w 0xa7402080671b46 0xc4c5f1429180ce 0x368e2ca8e6c97c7 0x37de3ec8d450e79)))) (q (q (q (w 0x38563e880831a39 0x17e41508b690efd 0x266404181db0c7a 0x25040b687df1086) (w 0x368c6fc895f0bb6 0xa4402080670cbe 0x38f613f88c09b47 0x397614184e10245)) (q (w 0x24ea737c18b0991 0x3732739ce3d1cba 0x20c3ef877f1332 0x51472e89998082) (w 0x177c2ed8d831ce6 0xa440338da31bf2 0x25e26d1c067053a 0x6b441f4e5d8202))) (q (q (w 0x133c41b4e738fb6 0x153427884d30976 0xd5416d8e730a96 0x7640eb816906a6) (w 0x28d4375863f117a 0x13c62ea85fd0ba6 0x1dcc73bc0831b99 0x13c273cc1ad028a)) (q (w 0x48c03b84f19276 0x8240cb87371852 0x1c0c0f5882704fe 0x38f441287d31cf2) (w 0x10403387d31cf2 0x306c6d188250522 0x368e13a88c08523 0x1de41f68101147d))))) (q (q (q (q (w 0x28fe3ec88430e7a 0x3264091808309e1 0x2db40cb818b1c1a 0x9d415c81eb1b46) (w 0x210c2ed8a3e89e3 0x37e42ed8998947f 0x13c40a780e9147e 0xa4403382a10082)) (q (w 0x4fc468828a89e3 0x39cc5da8b2a9333 0x20c6fc85df0fb6 0x10403382a109e2) (w 0x233c0d6868a89e3 0x1a2e30b88e90c26 0x1f6a51fc1ad1811 0x306c2784bff97fe))) (q (q (w 0x514228877289e3 0x1cdc041868b08a3 0x302613a82b9029e 0x18dc3b988cf15c1) (w 0x1cdc03b88a90542 0x6b460481eb1966 0xa4441280670fa6 0xa4660d84f10082)) (q (w 0x3472278c8c100cd 0x366c3094ae1913e 0x48c09e88451813 0x24ec3ed87c5176a) (w 0x20c0cb8c250bbe 0xa8402084f10572 0x304c0ec4c1b80ce 0x185c16d88e918b2)))) (q (q (q (w 0x1dc080813d15d2 0x65c0c58c290e6e 0x1f4c413877316da 0xa441508c1b0f7a) (w 0x10427882b903d6 0x15e421b44f180ce 0x6fc4d38b3900b2 0x2e6c284890d0712)) (q (w 0x301c2ea84251b52 0x15e628f8e6b01d2 0x5b45064b6d856e 0x1eec70a88170c2e) (w 0x349c08a8d44941b 0x30942ed87df0e86 0x31440d084dd141a 0xadc0748083084a))) (q (q (w 0x514148804116da 0x45603384f1029e 0x246471782c71c55 0x21140d08213116e) (w 0x233c4da828f051a 0x1f145da813d0c26 0x37e42ef893b0fb6 0x13c404181450522)) (q (w 0x45608a80670082 0xadc21281a1051d 0x134c2a444258fa6 0x143c411851518b2) (w 0x6840b4816d05b6 0x75c0ec8ae9061a 0x209c4258c29168a 0x233c4ba88e9084a)))))) (q (q (q (q (q (w 0x114408086130c2e 0x1ef43e987730e6e 0x5140a78083022a 0x10414885d509e2) (w 0xa74033827f00ce 0x223c0ec411580ce 0x3a212c0830202 0x13c612c871501a6)) (q (w 0x1c5639781010e51 0x1612447cbb503ee 0x12b42e585231aa6 0x1754289850f0592) (w 0xbb41858e410c16 0x3940b4819102fe 0x96412b80d301ce 0x29a4418460b94fe))) (q (q (w 0xc6433d862d096a 0x28367328353065a 0x2db67068083111e 0x2db42a68bb51419) (w 0x1ac423f8481077a 0x185c3088975117a 0xbbc5f6803d027e 0x24ec26984ed059a)) (q (w 0x3946e38d03033e 0x13bc12d8c9901ce 0x396706808314fe 0x2db433d84b30c59) (w 0xd5419682f30632 0x38340418e6506a6 0x11fc24083bd111e 0x143c1648e011276)))) (q (q (q (w 0xd4c18680490a26 0x1bcc47481db0342 0x30d454c86170d12 0x13bc2ea888f027a) (w 0x25aa024ce0d0106 0x17e4462813d1842 0x5fc02481d90c7a 0x383430580e502d2)) (q (w 0x1261c684130106 0x114408087190c15 0x1243e987370ee6 0x9d415c8579071a) (w 0x11c41508cb30106 0x19c14881150082 0x1cfc65b88388093 0x68428785150a96))) (q (q (w 0x25d447488bd03ae 0x1754706813f0c2e 0x4045f740e58106 0x1cdc3b988231852) (w 0x24ec07287d3104e 0x34c6e381231c82 0x65c0c5825b1932 0xa8402481eb0416)) (q (w 0x29fc13a829108e2 0x19c08a80411966 0x2062024c067053a 0xfbc20b40679bee) (w 0x13840918c9881cb 0x147c53a411582fe 0xc665da8a568523 0x1f7a20bc2e31071))))) (q (q (q (q (w 0x322a276c81f0222 0x1cc09f457988e6 0x19ee13988c08c17 0x1922379c0770e69) (w 0x1a1238cc13d1416 0x13ac20548c18f56 0x283609189190f56 0xfbc43f843b16ad)) (q (w 0x10461e084109533 0x33225abc0730d65 0x12b45b6c5290a3e 0x304e00f89ec980f) (w 0x211260dc0831855 0xda43a04d4586ce 0x19e62a80669aa7 0x10426cdc4d5154d))) (q (q (w 0x2a0c384836d06e6 0x13542fe89bb10fe 0x368e08187d08823 0x14545ae4df78ed2) (w 0x1bb63768c229c03 0x30825d2cba50571 0x295a70ac617117a 0x1f7c3bf8e2b8202)) (q (w 0x290443487709c5f 0x39060c582b89c7b 0x2ec273cc4a31355 0xfbc3ae4bb180ee) (w 0x39f61f7874c9cf7 0x39fe3b889b70ef1 0x186269dc1cd1a75 0x14bc2e346198a56)))) (q (q (q (w 0x136e29584da8b8f 0x37826aec5e11ab9 0x14bc3434de18baa 0x32761668c9c8d0f) (w 0x226a09ac27f0269 0x2614621489b8bc2 0x36f62998dbc9d03 0x31b22a3c5d90a8d)) (q (w 0xf0c5bb4c6d8baa 0x361e16a8d8696ef 0x367a28dc4b50a35 0x50c6ad4d9f82c2) (w 0x340e13d8d029ab7 0x2e3208ac27b0229 0x58410f4b8d896a 0x35f62378d7c843f))) (q (q (w 0x33aa539c5db14e5 0x166458f4ceb8a62 0x361e1668d86963f 0x3082228c15308a1) (w 0xb5c5ee4e8386d2 0xf1662283b1078a 0x2f7615d85b71015 0x14d2742c59b0815)) (q (w 0x13f432f4e87839a 0x32361048c8c9d13 0x1cf2745c2c70b01 0x3a360d68e7303ee) (w 0x3a3e24e86c1081d 0x21f24f8c9f10716 0x27dc4f84e9187ea 0x126c4468bc293e3)))))))) (q (q (q (q (q (q (q (w 0x3a561398e549d27 0x126474bc3ff178d 0x3a6e17188169d33 0x22d274ec3df172a) (w 0xdac6104e9f88aa 0x3a8e1fa8aa69d43 0x126a752c3f50eb5 0x7f40204ea788aa)) (q (w 0x175c29980409d53 0x3ab60818b3e9d57 0x246e0bb85311235 0x1d62757c3ed0fa5) (w 0x2ed409d4eb187ea 0x3ad662380409d67 0xfd43938d930e89 0x14cc4a98dbc9b27))) (q (q (w 0x35940204eb7830a 0xae275dcc251d73 0x323c0204ebd83fa 0x3b06298850c9d7f) (w 0x3b0e3eb8a410eed 0x4e21bbc3770cdd 0x37a40f04ec58206 0x3b2614a84349d8f)) (q (w 0xdda765c8931481 0x266c39f437186e2 0xa321bbc155176a 0x1cc7244ecd8202) (w 0x1f7472e88409d9f 0x9cc6eb4e5d8efa 0x3b4e2518e4c9da3 0x37e276ac9d31c99)))) (q (q (q (w 0x3b5e139829d1bae 0x3b6642383ed104d 0x2d62756cead19dd 0x3b0c54182e30b16) (w 0x197c1508b599c5e 0x3b6e44e86970bf2 0x38342fc81491d65 0x3b6c4138881113a)) (q (w 0x3b7675787de9db7 0x17ec14581a11d8d 0x2ac41098edd0ba6 0x3b6e76d81fd02ee) (w 0x22742fc869716b1 0x3b6c0a6865f0632 0xa746fc8ed7188e 0x321c6c98e2e96b3))) (q (q (w 0x5340a9815516b2 0xa7476b8c471db6 0x2d666fc8c8f1bf2 0xdda647c0750e85) (w 0x32bc0204377829a 0x2d6675d8b589b27 0x2d665ac8ca91bf1 0x221e117888713d9)) (q (w 0x29346af85cd0869 0x16d414c865f00ba 0x5dc6248a908b6b 0x8bc0db829900a6) (w 0x16d611785b49c5f 0x16d275dc3ed175d 0x193402045b58012 0x205c658883a9daf))))) (q (q (q (q (w 0x1e3c3ff882d0eee 0x280c14f86ee9963 0x23644e3800e8ddf 0xaba377c0d30dde) (w 0x50c07746358c6a 0xc346954a03819a 0x352276dc43b086a 0xa626a4c5310376)) (q (w 0x1f9276fc1b9045a 0x110470543cf879e 0x3b8e23084329dc3 0x289e3f68a270fc9) (w 0x5dc43281eb1d8d 0x29f440d4ee5836e 0x1fbc77287db1dcf 0xdc04c4ee996b2))) (q (q (w 0x21f4138875d0286 0x2ecc1da83c105b2 0x38345398319024e 0x10d402b8051063a) (w 0x26ec21d83590662 0x2c418880710fe 0x3b6420985fd0d62 0x1fbc2398ee51dd2)) (q (w 0x3b64377405196b2 0x9c40bb875d04aa 0x11cc1168d7704be 0x1ba45ac87ef1bf2) (w 0xe4455143199d76 0x21fc21d8ee70866 0x11cc76c889d0d2e 0x37e402883190fb6)))) (q (q (q (w 0x14659a8ebb1072 0x1ec218cc64d108d 0x2d643f988471ae6 0x110456746ef80a2) (w 0x2140bb81e0959f 0x21940f581fb0e86 0x1444238b590fe6 0x1dfa6b9c6ef036e)) (q (w 0x2b3e4238acf053e 0x1d84069817704a9 0x207c156825f1532 0x1fcc2fe8661159e) (w 0x35cc383822d16b2 0x1fca377c6ef00a2 0x17e44354a9990ca 0x144377889d10d7))) (q (q (w 0x10ec11f84348ddf 0x1ac446286ef149e 0x211c41e85fd113a 0x11843bf405180a2) (w 0x29c61188a708ddf 0x1df2028cb3500a1 0x2f742d8876315c6 0x21fc34b870b0882)) (q (w 0x238c6588e2507da 0x6f41244acf913a 0x2b3e5678040837b 0x2b3c7728ee10ed5) (w 0x16d42568b59037a 0x5840b18576959f 0x14414f8ace97bb 0x20543fa8ae2959f)))))) (q (q (q (q (q (w 0x2b8e40c88170f16 0x6f45718ee50f45 0x12b456787e5103a 0x6f60288b590b6a) (w 0x382a2dac08514d5 0x2bda4d7c473135e 0x37024d7c9af045a 0xa7c4d74acf873a)) (q (w 0x6f60288aa9037a 0x6e428982c5001d 0x35940de49af9dbe 0x33441ef41bd80a2) (w 0xb844534ae3972a 0xba41788a3285c3 0x2e541ef83dd0f2a 0x10fc2d88b951076))) (q (q (w 0x21fc4dd86970e16 0xfb401e889d11c6 0xb8c1898d289963 0x1e441704cd18fb2) (w 0x357c1098cd1148a 0x16c42fc865f0012 0x227446288e30e16 0x19b2170c04107da)) (q (w 0x2a4c7028ba10226 0x20dc0d68d5f0426 0xb843c787ff0fae 0x1a5c32f803d0012) (w 0x238c38585b1113a 0xfb443f843f087a 0x9b43d441138082 0xb863378ab710ca)))) (q (q (q (w 0x44e0de81131961 0x44a3ffcb1105b1 0x276a089c0511aca 0x14a44dd83590a3e) (w 0x291602884731dba 0x2914588cdd30081 0x22ca522c1bd0226 0x10ec1ac89a71452)) (q (w 0x238c43f89bb0e16 0x28a61008de29377 0x44e0898c471489 0x15dc5e882f1044d) (w 0x227434b839d0b6e 0x10f421f88e312f6 0x1ac4122847d0902 0x28c3e687d50bfa))) (q (q (w 0x3b743eb87d90946 0x2c443ee88df08e6 0x1622113c1bd0226 0x197c46f8231134a) (w 0x89c020889d1baa 0x26ea089c1bd0226 0x44e089805107da 0x142113c3390645)) (q (w 0xb82089c1131aca 0x14544d983b51c0a 0xcc40d684a309ee 0x220440c89b90876) (w 0x1fd44dd8a6d10fe 0x1f4440b878b102a 0x28a2170c3ed103a 0x10446c83238a5a))))) (q (q (q (q (w 0x1445ac87e505c2 0x8040bb81e28673 0x26ec0e189a58a5a 0x10419c800907da) (w 0x2d643f2805105c2 0x8a2170c1bd0226 0x3684147826d03da 0x20640d68ab710ca)) (q (w 0x20542e985fb1376 0x3ae41f685690fa2 0x2d6402887e5048a 0x44e0de811305c2) (w 0x1fb20decaa90fd9 0x173c6ba42299cf2 0xce60608aac85c3 0x26ee21d89fb0865))) (q (q (w 0x1a5c08989fb90fe 0x1fc2089c3ed113a 0x44a114c7eb0452 0xe445114113966a) (w 0x29162518b4a9453 0x116c04e80370da9 0x16d40328085009e 0x27aa027c2070016)) (q (w 0xca401640658742 0x116e0c981e6813b 0x16d616985230d89 0x326a362c1b70531) (w 0xb5c5ec46d587c6 0xc7408e843493d7 0x2af655e8e54955b 0x78a588c4a3131d)))) (q (q (q (w 0xe9c5114b3583d6 0xf0c5114bd985ae 0x32c60d68e309937 0x37a59dc1fb1675) (w 0x202416c40c98192 0xb1c0068bf081bf 0x147c65a4bf18592 0x34a64cb87b499a3)) (q (w 0x20c3f58cd90f69 0x25bc03a873499b3 0x107a6baca7d1ae7 0x21a45058dc18222) (w 0x233608388cc9417 0x34726eac1ad0626 0x346c041897911a2 0x32c665887349c17))) (q (q (w 0x241a712c20b18c5 0x31ec412490782da 0x250e05c894298f7 0x217e140885f18c5) (w 0x318a718c5310081 0xd9c40d4e5583fa 0x3aee13f8ebc9cf3 0x34d44094edf828a)) (q (w 0x2a2e1c18a8a9dc3 0x3b9640f85dd0fc9 0x24d649a8d3d0fdd 0x34f669488a10f69) (w 0x136a773c8f30275 0x14a45cd44db840e 0x14a43ff4b9b8a3e 0x177c2f187ee9dd3))))))) (q (q (q (q (q (q (w 0x210c2ec883e9dd7 0x207c2ec881a9ddb 0x38c2ed88249ddf 0x3bc61438041035a) (w 0x3bce40f85db1025 0x3bd641e85d91071 0x3bde2d585a90059 0x3be62ec836b0e85)) (q (w 0x11f2466c6b91199 0x2b5c32f4efb9dd6 0x1cec0b6872c9dfb 0x61e0c388ec9dff) (w 0x1a6e299817b0d35 0x3a476c5331901 0x5b43e24c81836e 0x7d470b4f019072))) (q (q (w 0x3c1603a872e9e07 0x32ba4d1c9a30fb5 0x29243f64f0791e6 0x32443bb4f098ed6) (w 0x1f1460e872c9923 0x370e0c98dc29e17 0x20944138be30e6d 0x1072786c8130ee6)) (q (w 0x152392c3130e4a 0x17540bb8a9b032e 0x3c00f81e89e1f 0x33d2788c22d04a6) (w 0x3a44224cf5803e 0x18944ee4f138bbe 0x361c2728af49e2b 0xb6278bc4031b0f)))) (q (q (q (w 0x3c664068525150a 0x3c5c4728f1515be 0x3c642e84f17901a 0x116c0204f198b36) (w 0x3c760f280409e37 0x23942cd8a790ba1 0x20344f483fd0702 0xe046d84f179e2e)) (q (w 0x3c7e2ea8be70e22 0x2c6a790c10713cd 0x239424884e589ca 0x2c6e4068f171e3e) (w 0xb8c1068e2d128d 0x17542aa849707c6 0x14b43d7852b1076 0x159a78fcb1b1e2e))) (q (q (w 0x35fe4f48c791afe 0x3c6616a83fd1e31 0x31dc6bf8c0d13b9 0x175458d8f1f1e32) (w 0x3a2a58dc80d1e2e 0x149416c8e8b8592 0xf6a78bcac50b2a 0x81402047138e26)) (q (w 0x348669087b29e33 0xf7a1fdc16d07f5 0x3c5a484c16d1212 0xb3478b4f1f8806) (w 0x31e657a8c789e47 0x3c9665789371a55 0x3c7c79184e718f1 0x31e41fe8a9698f3))))) (q (q (q (q (w 0x5a46f84a979636 0x3084260806f0106 0xb8c1ac88bd1106 0x23e647c83e098f3) (w 0x316c47289dd1b0d 0x118c23384550d0a 0x1f026c3c5951d16 0x29243b44f1f944a)) (q (w 0x2a5a524c7d10fb2 0xf7a54bcb1b1b0e 0x4944e347238e46 0x1f5c51087769b0f) (w 0x3c9e24585c29e47 0x205a794c1911871 0x22f4795cd391842 0x383c24b4f2d8c2e))) (q (q (w 0x4ec4348a869c1f 0xece05d83b2950f 0x1e6a797cc091481 0x1d04422883b19ba) (w 0x3cc603a8ea099bb 0x102200c37b0801 0xab412f81eb1b7a 0x2fda6dec2af1a5e)) (q (w 0x9ec34d84031b8a 0x21741574f3397a6 0xcd42a5485d8202 0xdb435886eb08fe) (w 0xd6c21f847e866b 0x4745f581e086db 0x64c6eb4beb836e 0x36de6db813e9e6b)))) (q (q (q (w 0x2406b4f3780e6 0x354c4144f398006 0xee4054866c9aa7 0x28be2958a2e9e77) (w 0x93279ec59b0c81 0x173c2b34f3f9b3e 0x3d0e6cf81d89e83 0x2827a2c33f16b9)) (q (w 0x3ae034813701d6 0x26c629881b91361 0x2ada549c1ad1525 0x3d261388f478bba) (w 0x5447a5ca39093d 0x176c78988489e9b 0x95c788825a9e9f 0x3c4629881b902ee))) (q (q (w 0x1f927a8c07506ad 0x2dc14c4f53972a 0x9ec12c4f55845a 0x3084341884c9eaf) (w 0x13460c284d09eb3 0x1fac2b084a317ad 0x12bc0e088ed0402 0x6842ea87f10fda)) (q (w 0x33c42054bd789ce 0x64c2cd80490b8a 0x139c2b08bdb0402 0x1f8c49e8bdb8baa) (w 0x30827adc7e71dd6 0x1242054f5d918a 0x3bac7ad8ade9ebf 0x3d6e49e85d50fce)))))) (q (q (q (q (q (w 0x209c49e85d515bd 0x2b7e7ad85e30bc2 0x216a7b0c1ad1b6d 0x2f6a1c2c38506fe) (w 0x178c2f088270ff6 0x216e49e8f5b15be 0x175403780831e35 0xb8c267882295bf)) (q (w 0x37c25edc5d505b6 0x17544a3806f0106 0xd546f982a89be3 0x19a432988bd049a) (w 0x2f6c1ef86990d2a 0x97c1f183590baa 0x170413d87bd031a 0x17844138a790aae))) (q (q (w 0x172c49e885b0fce 0x30b42b24a7990b6 0x381a5edc5d509ce 0x4045334f1b95aa) (w 0x30aa7adc22114cf 0x208c03b8f6387c6 0x132402085c50e6e 0x8040c9820d095e)) (q (w 0x2f6c2b285950316 0x29e428f85d509ce 0x216c3f385e1104e 0x131c61f4a79927a) (w 0x27627b2c5d505b6 0x10465f88ed02d2 0x147c3f6893d0baa 0x29e42f1885b1dd6)))) (q (q (q (w 0x7945fa8bd693b3 0x8344ec879d1c32 0x1a5439888830db6 0x3ec03780750106) (w 0x3d94521894707be 0x147c2ea87f1095e 0x24f4775885b09ce 0x276653c85e307de)) (q (w 0x290e16d84cf187d 0x48c0c9818d1be2 0x3bac27385d513b2 0x29e42f183ef127a) (w 0x14943f18f1b0e9e 0x216c53c8eeb0bc6 0x139c2df485b927a 0x120c2448f148b7f))) (q (q (w 0x30fa2dfc5d50b7e 0x15c41f084a11576 0x184c30a898b11ee 0xe744f2858b0baa) (w 0x276642d846f0fca 0x2c3c3988c6915dd 0x276456d876b08d6 0x27942cd85950fe2)) (q (w 0x216c23787e50fc6 0x128427a87ec93b3 0x1a1450d83150a2a 0xb9416e8ac50b2a) (w 0xf7c1c887f1187e 0x26e447b83dd172a 0x1e1c3f486130c2a 0x29e642d846f0fca))))) (q (q (q (q (w 0xeb40918c710f39 0x1fb408884e10626 0x148c45d829f0cbe 0x2b142ca86850a2a) (w 0x4445134aef8fca 0x1f942e885231176 0x22ea5ebc85b08de 0x1fb421481a11586)) (q (w 0x128454487eb0946 0x2f5c2c585b90ae2 0x1a442fd89291316 0x1fc41ce8b950d32) (w 0x29e456d876b15de 0xf8c24189dd07fa 0x1f943f185d513b2 0x3ba24ecc85b08de))) (q (q (w 0x29e616982d706f6 0x390a561cd370f3d 0xd6445e8aef85b6 0x22cc37c84cf0082) (w 0x13742b8818b0402 0x1fc4256839d1ad6 0x32d42508ac315e2 0x1f8c2ea851f14f2)) (q (w 0x24d442d846f0fca 0x1a5c2db4bd793b2 0x15c44c786fb0b52 0x2b047b287eb0946) (w 0x1f941ce87e30baa 0x2c422dbc85b08de 0x134c26e87eb187e 0x1fc4257839d0b6e)))) (q (q (q (w 0x11bc3f282d50b32 0x276449a87f310b6 0x16de2c58bd70fda 0x1dc16d8a5d1ea1) (w 0x834020830b0e62 0x13a46278201032a 0x2f5c3f683130baa 0x27a423787e50b16)) (q (w 0x1f8c4ec89350b6e 0x16dc4f487ff10b6 0x24d43f1885b0baa 0x290c58c419593b2) (w 0x2d9445d876b0206 0x834020873100ee 0x15940f5818b0402 0x269c3f683130baa))) (q (q (w 0x1f944ec8935032a 0x39c22dbc85b08de 0x2a3237dc1110206 0x128445e85b71eca) (w 0x174428a86db09ea 0x6544d387ed0626 0x11bc3f289d9126a 0x34ac02048bb90b6)) (q (w 0x6443f58c3914bb 0x68445d84dd032e 0x145445e86db09f2 0x269c3f683130ba2) (w 0x1f944ec8935032a 0x1cc245dc85b08de 0x23141ac8387165e 0x13d426e86dd0b6e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc42c084a10cbe 0x1a8c2118391073a 0x1fb418986fb1176 0x6542e889a70a2a) (w 0x24d442d846f0fca 0x1dc38c419593b2 0x80410680410e62 0x2b0c2b281030fda)) (q (w 0x119c242876b09d2 0x10ec235846311ca 0x1f943f185d5032a 0x276449a885b08de) (w 0x1dc5218946832b 0x80410680410e62 0x24d42ea85650316 0x65424483e313b2))) (q (q (w 0x1eac3f845b790b6 0x14543f6865f16ea 0x1fac4ed87ff1b52 0x16dc26e84e9032e) (w 0x24d40ca83e30912 0x1f943f185d513b2 0x2b020cac85b08de 0x2704251883909c2)) (q (w 0x20fc25782d30626 0xe7440485150a4e 0x2cb41f045b7908a 0x133c25082db0ae2) (w 0x17140c685d51576 0x10404186b28dbb 0x340c6eb88bb87c6 0x21144be87c504f6)))) (q (q (q (w 0x1f6c088858b0b2a 0x20e24ecc46f1036 0xb6c17180410d36 0x20fc47d8313075a) (w 0xf8c4ee85150a46 0x4444ec89e50ba2 0x24d440d88090fb6 0x216c0ca85e108de)) (q (w 0x2f6c24489e493b3 0x39b469289209487 0x5a40bb8ca70f92 0xeb40208201197e) (w 0x4445218e210626 0x16fa1d6c5150baa 0x3b92588c7df0f9e 0x2c441d687f70b7e))) (q (q (w 0x178423789a70ba2 0x216c0ca85dd13b2 0x15842448af4875b 0x16fe2ea84e70abe) (w 0x2ba43a14af58b96 0x20f41ac838705c6 0x17740cb84dd0ac6 0x32644be87c89623)) (q (w 0x62c0c985991092 0x2c442af856113d2 0x204440f87df0222 0xeb42c585cb15ea) (w 0x11bc2ea829f13b2 0x216c23581950bba 0x12842c08848875b 0x108c27a8391073a))))) (q (q (q (q (w 0x210a4ecc9291372 0x8040204af58946 0x118c2338ac29623 0x12845c98848965b) (w 0x17442c58cb50b32 0xdec237881f165a 0x20442ea89db13d2 0xd4c1898842965b)) (q (w 0x185c4c588bd165a 0x1d0c03a899b0c26 0x17544ed8359070e 0x4ea4edc46f103e) (w 0xc4c4ec8b2f8c26 0x276c28a8e210b96 0x11bc3bf881f0206 0x290a4ecc5e10bba))) (q (q (w 0x6541d689d90b96 0x16fc4ec49db90b6 0x276c42d8195075a 0x276603a873e8b7f) (w 0xe4425085811089 0x23dc21184f5172a 0x185418989291372 0x148c56d883f0c26)) (q (w 0x206c4f283e313ba 0x276e28a880908de 0x2f222dbc5230b6d 0x1b7430a883911ee) (w 0x37c4ee84eb0276 0x1654422839d0b6e 0x17544ed858b0b36 0x16de404846f1036)))) (q (q (q (w 0xc4c250850b107d 0x262c2118571061a 0x21141ce8b2f1252 0x279236ec58b0b2a) (w 0x16dc36e85d10906 0x39143bd89351036 0x11bc2ea83ad0b7e 0x6560ca85e110b6)) (q (w 0x14721d6ce1d0275 0x2c3c39845bf9c8e 0x276e0ec804090b7 0x194445e86971705) (w 0x6542eb464f8c9e 0x209c2f087e69487 0x3b43da4b2f9dd6 0x1f843f587ed0fe2))) (q (q (w 0x3b43de4b658fd2 0x1fe441188251052 0x178c5b24b839042 0x178c3f14b659706) (w 0x17743e54b838ff6 0x17744244bd78fbe 0x178c3f54bdb8fe2 0x17843f84d259046)) (q (w 0xe744584df1908a 0x17841ce881a9c3b 0x1fb270eceeb1c3a 0x1ed2723c8250bc6) (w 0x1f6a738c7bd0bc6 0x2c7456d4f158442 0x178c3f84f518206 0x100c5974f659052)))))) (q (q (q (q (q (w 0x17743f64f67926a 0x177446d4f699086 0x6545284f6b8e0e 0x2d9613d8b649edb) (w 0x37c2f087e305b1 0x24d430c8bbe9edf 0x1dec2f0876a9ee3 0x1f942f0881a9ee7)) (q (w 0x1d742f0874e9eeb 0x3de638f8df09eef 0x184c494841f1c3a 0x3dd449a843b0276) (w 0x145458b86949ef7 0x128c1718b75109a 0x6c40d385be962f 0x20842f187e88b7f))) (q (q (w 0x3d942ca88c09efb 0x24f41f188d716ea 0x16542e48be09183 0x30413d82349eff) (w 0x2d9449e89230b02 0x24f42cf85c104be 0x316c294852b0a6e 0x2354597852d0082)) (q (w 0x14a42e78be096cb 0x39c27c0c195165e 0xf6c34c86530d3a 0x160452682130722) (w 0x2d9412f8f811246 0xf8c0ca8f7f0b82 0x14b462d8529127a 0x2cbc2958d2505c6)))) (q (q (q (w 0x30b6616893c8d3b 0x30b42ca85cd17c1 0x2cbc294893d032a 0xc24460869d0ace) (w 0x349462d82d305aa 0x290c2948e470a56 0x153c5b2469d965e 0x2e0c597890d0ba2)) (q (w 0x14ac6928c5b1182 0x153e59785291c8e 0x159c1098a9f1ce1 0x3d942928d1f0dee) (w 0x16542dc85bd05b2 0x23542a7858b0b36 0x14ac6928b83127a 0x14b402085291c8e))) (q (q (w 0x153e34e8b2f1486 0x6bc04082df0cd9 0x274c0ea81d90986 0x1b7c36c83990c7e) (w 0x128c18984f51382 0x392400889888cdb 0x46c04188db0db3 0x24345568af701f6)) (q (w 0x6543f0866d0fca 0x14ac6928f7d1706 0x14b402085291c8e 0x2d960f58b2f0652) (w 0x46c00780830db1 0x24345568af701f6 0x178c3fc866d11ae 0x584111821716ca))))) (q (q (q (q (w 0x391c7be8b83032a 0x5b40f583290a52 0x14b4020852b1a4a 0xd3c27a466d965e) (w 0x220c36d81d90986 0x15cc37e86f90c7e 0x2a7c738816d0cda 0x3494251852d0082)) (q (w 0x2cbc2948e470a56 0x2434764466d83d6 0x13d4186831311ae 0x84c2b986f90db6) (w 0x149425185670cda 0x16e42de82d91eca 0x6542c5859b0b2a 0x14ac6928b83127a))) (q (q (w 0x2cbc52185291c8e 0x30b22a7c54f0d3a 0x159a2a9cb2f0aa6 0x19b6597893d09ce) (w 0xb6446083cb1935 0x153c2a9866d0a4a 0x316c5c181950d3a 0x14a4723852b1a4a)) (q (w 0x19b22a7cb2f1486 0x1bd2336c54f0a2a 0x1cda34ec16d0442 0x1b6603b8e3f0bc6) (w 0x15cc37e863f03ae 0x7ac5978213041a 0x7546fe86388deb 0x1bd454f8e7102da)))) (q (q (q (w 0x162c0f5852d0082 0x16547b284a30b7a 0x349449e866d0aa6 0x290c2948e470a56) (w 0x20464141d5965e 0x85c5c689890666 0x15c42b982bf0156 0x128c0f58f7d0a6e)) (q (w 0x6940af8d251eca 0x16540ea8e710082 0x14b42948e470b16 0x19b42a98b2f0a56) (w 0x20649e8a430a9e 0x1bf431f86d903b1 0x39c40b6820d0102 0x19b40f580411a4a))) (q (q (w 0x290c597852b0a5a 0x224c36c813e8103 0x84c10685730dfa 0x3d942518081153e) (w 0x154c2c585950b7a 0x349472380410cda 0x290c29585290a5a 0x290a040cb2f127a)) (q (w 0x2ae0408b2f0aaa 0x34947b28f5911ad 0x24f40188ac5070a 0x7561ac8b83165e) (w 0x23042a7ca3b1a49 0x1a044dc84f50942 0xd6446b831306a6 0x14541bf8a6f1c8e))))))) (q (q (q (q (q (q (w 0x2ac49e81d50aa2 0x2cbc1f18b8310aa 0xf0c5378a230102 0x2cbc0ca8c7d06fe) (w 0x7565c1808110aa 0x128c2b88c350df9 0x391c1c880fb0b16 0x1484217833d0ba2)) (q (w 0xe2419f8be5032a 0x2cbc6268f171eca 0x2fcc27d433d927a 0x128c18981ad06a6) (w 0x2cbc46a8b6d1c8e 0x292c14c4553839a 0x13ec2b981a10426 0x1a0444989b91316))) (q (q (w 0x128c18983530d12 0x162c2dc8c511c8e 0xcf446b85530ba2 0x3d940188d25095a) (w 0x31341c48f17067e 0x2cbc49e80ab03aa 0xc0c5c1885506b2 0x2dd42a740318102)) (q (w 0x391c1f185150aa2 0xdfc5378a2311ae 0x16047b2819510aa 0x2e0c63e83c3079a) (w 0x27e449e8b2f0102 0x2cbc5c1808118fa 0x2ac7b6865e8157 0x1b64055c37f14de)))) (q (q (q (w 0x2e0c0408b2f0062 0x2045c180aa8063 0x80459740ab965e 0x754606856083ab) (w 0x14b40558389067e 0x215418180310082 0x24f45978b830102 0x20144ee8f688063)) (q (w 0x2c6c5ed40818062 0x20f440089dc8157 0x75601887eb0bba 0x1c005800d1ed5) (w 0xdfe0ca8d64867b 0x155c5ba8a8903a9 0x29bc04087110a2a 0x2e441f1803106f6))) (q (q (w 0x29bc2578a231dca 0x123c0ca82d107fa 0xe2601880ab06f6 0x153e0ca833d178d) (w 0x154e26c852b1cb1 0x7547ac88eb0fed 0x3438780770aa6 0xf8c4f480070016)) (q (w 0xdfc020838706b2 0x12540ca854f06f6 0xe221bfc031091e 0xc4055837f0786) (w 0xcf438885d686ff 0x6541bf8569152e 0x316c2eb437f8062 0xbaa1c4c1950f56))))) (q (q (q (q (w 0x62c7b884cb000a 0x68429584dd0aca 0x14545ba84f903aa 0x3ec0888bd71722) (w 0x1a4436d89290846 0xdfc16a83e30d2a 0xe7425780810626 0x288c77283890156)) (q (w 0xb5c1e182d114de 0xc41fe81950796 0x132e52881d4892b 0x2ac1f18495109a) (w 0x29bc5118ee50712 0x6541e583c305a2 0xe2616b803107fa 0xa3a1e5cd3f0e85))) (q (q (w 0x156469444958392 0x155622a8be08a9f 0x24a45c8843b0839 0x2dd41ce86910a2a) (w 0x15547728313109a 0xc41f1819503aa 0x119c59c41d59ed2 0x1f242ee87b4883b)) (q (w 0x12bc2958b7e8cdb 0xcf420e8a6f03aa 0x75601880ab0712 0x10426181d31695) (w 0x1a5429688830db6 0x2d6c58b82e30946 0x1fdc7338313109a 0x277404080070aa6)))) (q (q (q (w 0x754055837f07c6 0xe240ca85550062 0x99415446d98062 0x1fac3ac87c10553) (w 0x1d6c15487c28deb 0x2a7c37a84a3037a 0x262c2b885750426 0x65434c86910cd2)) (q (w 0x6f61ce8ae303d6 0x3a742518cf90d21 0x2be414a8a051032 0x2a7c109818b1932) (w 0x1bcc48487ba8553 0xc3404187228de7 0x7ac02086f31786 0x35fc20381bd0552))) (q (q (w 0x162c2de82cf0b72 0xdfc312852d1256 0x75436c840108ce 0xf8c1c480310156) (w 0x35fc171820d032a 0x754167892b0b72 0x1b6401884670712 0x8841328f1e837b)) (q (w 0x1dc64c87d70f82 0x8340c5873b18ea 0x35fc0de87eb0eb2 0x14b42dc85bd0082) (w 0x119c312892b17ce 0x65436c82cf0802 0x101c055838906fe 0x269a0dec03103aa)))))) (q (q (q (q (q (w 0x14a445285b911ca 0xdfc0de851f1166 0x6f601881d50806 0x1ffc2968c1b0081) (w 0x2a5c19e838907c6 0xc41bf81bd0ad2 0x17743f541d58612 0x75426e82a9907a)) (q (w 0x6f40188569152e 0x39c12d8cd883ab 0x76446486388b7b 0xaa42a7866d02da) (w 0x64c2de820d1c7e 0x7ac29680410316 0x7542af852b0ace 0x2a5c1bf81950936))) (q (q (w 0x16f601881bd0ad2 0x19b666d8f6117ad 0x64c0f58f690b7a 0x15a454b820d1c7e) (w 0x1042b381bd0062 0xdfc0ea855f0a5a 0x1040f5866c8b7b 0x19b469389628cdb)) (q (w 0x64c2de85dd1c3e 0x14b40f58041041a 0x7542af85670a56 0x15a454b8f6906fe) (w 0x132a0eac031037a 0xf8c0ca894705c6 0x1040ea85250106 0x3ba20eac1951aca)))) (q (q (q (w 0xe241bf81d51782 0x6f42b48a97067a 0x22f469541d58062 0x1041ef83130d2a) (w 0x1a142e4855f0a5a 0x3db432f82a905c6 0x2f041848ee50102 0x754472845508ce)) (q (w 0x6f42b48a97067a 0xc41f1837f0712 0x6546708e1a8103 0xc4040893507fa) (w 0x24d20dec41309de 0x20e20eac08111da 0x1b1c61f837f8bc2 0xc4c04083e318e6))) (q (q (w 0x5405386308713 0x327c27d82890392 0xb8c5ba84c3007e 0x201c41c8c330946) (w 0x1a5436d8883117a 0x1a4449484231316 0x29e189839d07ba 0x178429e8b750fd5)) (q (w 0x22f40ea8389014e 0x7341f183dd0d2a 0x37c41ce84ef095e 0x1faa053c081037a) (w 0x29c45d41bd86fe 0x13d456486de83ab 0x2b1470d85150942 0x3dbc23381d51be2))))) (q (q (q (q (w 0x2047b3893507fa 0x10418984130062 0x2dac1ed40a7814e 0x3ec34983dc83ab) (w 0xcec5a984350722 0x128c67381bc86ff 0x262c65785710082 0x1a6434889ff1126)) (q (w 0xe441d883dd000a 0x13bc56284af1be2 0xdfc2e885b90b16 0x29c7ba819507c6) (w 0x3d9c1fe8f6f08ce 0xe2604089350062 0x19bc15380c90f51 0x5a41ca80411a66))) (q (q (w 0x131c26683dd0a66 0x18540de860911ee 0x3dcc16d82e305ba 0x3ec09888fb0276) (w 0x3a4c2dc8389140a 0x2b142e88df1095e 0x1e4c403883106fe 0x3ddc1f181950bc2)) (q (w 0x3dbc2338329080e 0xc47b3893507fa 0x2040538f7509de 0x1040d78dae8193) (w 0x17c4098c53302d2 0x19dc26384cd11d2 0xb9416e8c3f0c2e 0xf8c47d813b05b6)))) (q (q (q (w 0x1f843c387e90652 0x16e427784af0192 0x3dd40ca89eb0ba2 0xff47b78467014e) (w 0x37c41ca83a11ece 0x2abc0408031126a 0xf8c50280fb0276 0xff40ca8f671ede)) (q (w 0x20449a80a71eea 0x339c02042a78062 0x1b6c4c58caf0452 0x1a6434a86911126) (w 0x16e425783e307ba 0x119c0ca89eb0ba2 0xc47b383fd1ede 0x144ff8081126a))) (q (q (w 0xa9c1c8842d0762 0x3dbc23381951786 0xc47b3893507fa 0x3240538f7509de) (w 0x131432f40c98102 0x3241bf8ac48453 0xf8c0ca80a71eea 0x24d41fe8f6f08ce)) (q (w 0x29e01880811ece 0x3dd435980831d69 0x148c5628df115a2 0xf8c0ca85e1107e) (w 0x24d41fe8f6f08ce 0x20405380311ece 0x1f9437d83ac8193 0x148c5628df115a2)))))))) (q (q (q (q (q (q (w 0x119c05380c90fda 0x24d47b383fd1ede 0xc61f180310102 0x206235814b0931) (w 0x2e5434c889315b5 0x6540408f731ef2 0x29e59789350062 0x22f41ee831506a5)) (q (w 0x185c17282dd11ee 0x1d409f8a8f0c2a 0x29c398836b0193 0x29e3f787870fd2) (w 0x3dea153cb790379 0x2047b981030826 0xdfe0ca8031165e 0x125c1c4ca8518d1))) (q (q (w 0x1f8c1bf8395926a 0xdfe0ca8031165e 0x30fa1d0c03113c9 0x40c60e815716f2) (w 0x1cc43f78935024e 0x654018849906fe 0x113c20f43ad965e 0x285c316810b0d52)) (q (w 0x24a445e8353061e 0x185c1ec82e5085b 0xfa409f8a8f0c26 0x3dcc0a38f7707e6) (w 0xc40ca8499075a 0x1e1c3f48b2f1dd6 0x1fbc1b580a70fc2 0xeb61bf873100ea)))) (q (q (q (w 0x30745dd83d91615 0x10ec2358f730206 0xdfc3988075075a 0x29e3f78b2f014e) (w 0x55a1bfc3a11269 0xdfc2cd8c6916f2 0x126424b87e3126a 0xdfe59781950062)) (q (w 0x1f8c6348b270e61 0x22c424b830d06b2 0x6545978eeb014e 0xc41d0ca850062) (w 0x22c421a83ad926a 0x6540538f751dd6 0x2cbc040837e898b 0x165a1bfc031032a))) (q (q (w 0x2b146d28305154a 0xdfc64983b11266 0xe4405f83e1187e 0x2cbc24b87e3126a) (w 0x10ba05fc031032a 0x3dd449a80bf0742 0x22c409d861511ee 0x6540188eeb014e)) (q (w 0x30fa05fc4c501f6 0x10bc1c883e117a6 0x185447b80bf075a 0x22c47ba89350276) (w 0x6540188eeb014e 0xa9a053c4c501f6 0x1cfc7228ae905c6 0x202449a8d8d028e))))) (q (q (q (q (w 0x125c1ac80a70bc2 0x2cbc0ca80310932 0xf641f4842c817f 0x2c3c06486130c2e) (w 0x3bac0ab8075024e 0xd6441888070f26 0x6540188499092e 0x2fc7bb8f75165e)) (q (w 0x178439f82dd05ca 0x202449a8389014e 0xc424b80a70bc2 0xe5205fcb2f032a) (w 0x55e59781950062 0x2fc0ab8a8f0e7d 0xd6405385e11012 0x2cbc0ca8031092e))) (q (q (w 0x311c0b68040817f 0x6f4171864f049a 0x97c0c687c518b2 0xbf41828cf11536) (w 0x2f0c19b80df17c2 0x178449a89e50b2a 0xc424b8359014e 0x2a1405f8b2f032a)) (q (w 0x1a3a05fc9350062 0x160436881bd0942 0x19bc17285951436 0xe4c18a830f1be2) (w 0x108441f83911c3a 0x24a44e98a3d083e 0x391409d86130c2a 0x201c3c989350b3e)))) (q (q (q (w 0x2394177843b1062 0x3dd405385e11012 0x2fc2358f7308aa 0x172423c40a7965e) (w 0x55e4618db0817f 0x27a463b85bb017d 0x166c01881951262 0x149428f8a22817f)) (q (w 0x201429488a4837b 0xbf616d89c4854f 0x187c44186cf0d1d 0xbe415e83110df2) (w 0x27042b884b30b52 0x128c171898f03aa 0x23942498aec861f 0x1774398437f88aa))) (q (q (w 0x3ec57343898e86 0xe562178bbd061a 0xb8c1d0cac10551 0xe1c1c480fb15d2) (w 0x15444d383a7095e 0xe541e385d10aae 0x124c4f483590702 0xc449e833d02ae)) (q (w 0xe821d6c0a7032a 0x26e44c589ab0946 0x10d418683530d02 0x3da42a88557075a) (w 0x269c2e880ab095e 0xd641ca83c7074e 0xc40ab84930702 0xcf405389e9032a)))))) (q (q (q (q (w 0x2e4c0554395927a 0x3344578858b0942 0x3da4295851f134e 0xd4c61083130552) (w 0x184c30b898b117a 0x27a41ca8ee5027e 0x55c1ac837b0926 0xc4053893d067a)) (q (w 0x2e1c15440ab832a 0x33445d184d30942 0x147c294837f0f3e 0x18544e9846708c6) (w 0x2ac24b8455027e 0x29c49e833d02ae 0x1dfa154c1950062 0x3da47848a3d0bba))) (q (q (w 0x4fc30989290552 0x10ec22a846b1dca 0xc449e80ab092e 0x173c2b140ab832a) (w 0x14b41c38207092e 0x20c03a80410712 0xc40ca893d0156 0x396456040ab814e)) (q (w 0x2c006870e8553 0x6540418eb8867b 0x139416c437f814e 0x2ac5c1845d08b2) (w 0xe2622a8031014e 0x10bc32085951379 0x30841868d25160a 0x4fc30b88bd06a6)))) (q (q (w 0x29c018819506b2 0xe561c4837f0156 0x284c45985251efd 0xe863208f3d09b2) (w 0x22f41f08b8106ad 0x4fc30a861711ee 0xe541d08d2505c6 0xdfc05580a70062)) (w 0x31da1cac389032a 0x23ac1ca8497160e 0x29c01881950712 0x3898156))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222849156487367541195838472207),(9,58492806812863093263833902528308846606),(13,6789226065828324253831),(22,381132868086438622484051445136945460682762),(23,82209907541635740163252238),(24,14564196481),(32,1425454),(36,123160269013145),(37,128451098641342737766514699),(39,4888602985113667842125120987603083),(40,614090803521227667738425557089),(42,1071953480082833547),(45,914332989407846546),(50,2332724717515814161207132285911046),(51,55501070172588713777039523422826520590),(53,544755278406032920444406988938),(64,1013431976445845649),(71,2028404388097315963414624241598479),(75,53198639723788536736989320),(78,381150314447301925309646201818576234618890),(83,16107700353),(85,16644571265),(86,15532527832722422530067),(87,65289816507427531120648328),(95,75264672261098002080858241),(100,3689758690691881648145),(111,1080980472493310064),(113,9150639005139001606187),(114,70375254482969),(116,16712081601),(117,36558171682014199202284711022618157201),(118,163354646046384696539016463816118745096239),(123,837769592356388891),(137,614087780911355058662230925409),(138,136904701329591),(145,136905507012792),(146,107214867234971),(151,47189622319125794414170373024674619398),(152,11142909907836311789579),(154,1013431976446140569),(156,481935193276629006),(171,8892344075504450027680),(173,11585037213481465954351),(179,1819509228529090594),(185,1324087980348203014),(186,1324114368627269638),(188,96218677125255),(195,8781690607368437637255),(196,1040432681274515591),(202,14966849665),(217,10994520702001000833034),(218,28790374470),(222,8892398118700247113938),(234,4280162592939739594822),(271,247607957310063223078939344902),(274,132506923573467),(275,121510666264714),(276,131407344902371),(277,282270278373146871828672757766),(281,1094477525197996179),(285,130857387704515),(287,1504313883556110433),(289,15385107005820423782420),(292,132506923581610),(302,824256600088977543),(309,1441222253865246745),(324,7505387856700126030729720984199195),(328,132506923622593),(339,132506990436458),(340,1071984270166999240),(341,1094498417932353582),(357,14794739153262386675778),(368,8892402621750051356848),(373,13423403142),(374,15436669062),(381,70730462473201304657821890),(382,8781695141208056717351),(384,1040455773703159951),(391,2616718075720929563953662266081362),(394,30226503171627150095958022),(396,1117024657036812335),(401,132503433502859),(402,128656552321162),(403,128657491845258),(410,15200693639617891115056),(412,116010826260627),(414,107212048482320),(416,8302034753246612160653),(438,1585337444088897613),(440,122407908650548009959440401),(443,86447051553017398090276976),(444,2271877492634163252125911457742864),(447,12885958671),(450,75264524664624116739358865),(452,14698414209),(454,131956429430928),(455,71939720383730712281735334),(466,12470512453668838203410),(471,119860996235410),(472,133055135768722),(473,133055538421911),(482,73148646162831085275332746),(485,9150233614644098236432),(487,8043645193034236928064),(488,8966135555399117086874),(490,1121531011081502914),(499,14942407690241203339330),(504,238052857880632),(509,3800277004654618165262),(512,1121528813870391501),(518,136354476007576),(520,2596448045215476163395107301294146),(523,131956831289415),(526,1117025764669923533),(530,265738769448353821),(531,1121529913650462902),(532,1071985919098724522),(552,86445317270822096967524369),(557,1071958427885158542),(559,995415927595483293),(562,68010268680575800996765841),(564,75263934305757314929655965),(571,8120967248),(573,16175194158),(586,1414190210337841178),(594,194621209362531),(595,194621209395299),(597,6899901992032109551670),(598,16242229475),(599,16242262243),(616,8781690634857772146863),(619,108203104088588605979025455),(621,1085494517279613073),(630,1117012566838542363),(632,7158165463548002771082),(642,15906463915),(643,131406874632330),(653,32947139713123221101887532),(654,1639371844329504812),(656,1085496717980950733),(673,38690090848694061415014456),(675,13577348635934797389872),(679,1116998272919207993),(681,136905372786883),(682,73148646176343537787502796),(684,1116992773347090489),(686,1058448728716075162),(700,136349643186265),(712,1675403390463148084),(713,1675405039931916340),(715,75264487762129319485833410),(727,1013430877135913114),(728,1693423836756484184),(730,1099007516795838658),(731,616566683858066378107794989082),(735,18611402988577760685609519626504519686),(739,1094503917571096746),(745,3539072),(754,15053124194477139558464),(755,14351864145614343323654),(756,2941243),(757,14499438098204019736582),(758,1747451634491162658),(759,14942159955973048975366),(760,15089733908562725388294),(761,1842027226665943074),(762,3449143),(763,3837386676579871416367),(764,3514655),(765,3547451),(766,3383424),(767,3350793),(768,1769969632628015138),(770,3481873),(771,262473513392659557448776171530),(772,3449113),(773,19193520145),(774,3416349),(775,3514653),(776,3383583),(780,132506655146167),(781,30226503171627150028849158),(782,1805998429646979106),(783,14499591248083033849922),(784,14905550241887463145536),(785,3187043),(786,75264524673631866286899405),(787,8191345281051921670291),(790,14647165200672710262850),(791,576524531696156722),(792,163425616307353245215308726278),(793,3350827),(794,4722659243236857823270),(797,25841342136334),(799,3547439),(801,70376328011793),(802,1071953480081825807),(803,3318109),(804,1558304301117038618),(805,8633913996085943459883),(806,7583834159),(809,3547447),(810,70372704010266),(814,13208332681418425950255),(815,15705358563),(817,3088705),(818,4722659243236857790478),(820,3547457),(821,183631797157902),(823,14942313105852063088706),(824,136355885244595),(825,124804368777350),(826,576523980396781594),(827,15052993570294320398402),(828,55497419007053436558229601451265015874),(829,132504104657056),(830,56831271429371022594851248245039448098),(831,508960090112999438),(833,2810191),(834,1099011914909565140),(835,1094503917638443208),(837,86747216783386328040857614),(838,12507189738243388162054),(839,7302553858654636807934968194465862),(843,3514711),(845,136904701427887),(846,2353044271366085089298874074783786),(847,1103452285570842680),(850,3514715),(853,80273610948643),(855,80273610948709),(857,63228026224654),(858,3514721),(859,1035908187906162790),(860,1008926170479853643),(861,1089951383434608754),(863,13097485548602093813766),(864,1013431976244936864),(865,1896081967267758105),(866,842270998598467723),(867,1504261106326790224),(874,1013431976713723985),(875,2973999),(877,3481963),(878,616568195126079914778502586394),(883,492747478663925329136632426849514614505506),(884,1080944184179867760),(886,576522881690107921),(887,1117014218320576540),(888,4243233078742134218799),(891,287236849716500806075570077743),(893,105559223697435),(895,136904768422005),(897,106114684551321),(899,1116972981198831736),(901,3449209),(902,1053922586415644778),(903,657604719695413264),(905,3837386691975181910086),(906,837755302261776400),(907,8590680093),(908,481935743770640398),(909,1121523865061171353),(910,576519583088468048),(911,16712098008),(912,15089733922307694616582),(914,3948017612972844777486),(932,117269494144196338226946082),(936,684627416971264024),(946,1013431425616593053),(960,8194979881215310306588647251050566),(973,6912868369),(975,8892389116998885998786),(976,1639371844329545772),(979,14564253847),(980,122105197422654854925770786),(981,133605831155925),(1061,8264925050529462878257),(1063,864786795631353905),(1064,576523981134979160),(1065,196819561537571),(1067,9150233644884560453681),(1068,75264635295540715751743671),(1069,157243048853568),(1070,4722659249284238778382),(1071,136903694753952),(1072,2941231),(1073,9150621011627119288416),(1074,8590467120),(1075,1089999215412052151),(1076,19193880635),(1077,1932180594215043192),(1078,1008908577555570715),(1079,13208386729564038815782),(1080,3383599),(1081,13872496542763753201752),(1082,1035947773545725979),(1083,436899197002948633),(1084,2891790),(1085,1504264404861722698),(1086,576527280542253112),(1087,70375254491224),(1088,70375254458448),(1089,3481959),(1090,4722884455657577693222),(1091,133603213631638),(1092,12282380438),(1093,4722911482203815600184),(1094,119311240405195),(1095,72542412068313880431288347),(1096,576522881690370096),(1097,3547423),(1098,1058448728514674830),(1099,11142297321521979711530),(1100,828762948495417479),(1101,1441214007528063023),(1102,3506304),(1103,2351232),(1104,70372502724658),(1105,26391433494545),(1106,130857723322563),(1107,157236270161934),(1108,11142315338119512449038),(1109,911162559004888571988586995760),(1110,8965991420966902775942),(1111,70376864882713),(1112,995401077208334400),(1113,132506923630800),(1114,8302025745496863408282),(1115,136905506832562),(1116,70373106647054),(1118,3481935),(1119,70375657046030),(1122,3514703),(1123,2951812344557387202574),(1125,166029410197518),(1126,4543799525417410464698720420446237),(1127,3416379),(1128,2580767),(1129,123155839189050),(1131,1008926176184377434),(1132,981864992377716826),(1133,864771402066083904),(1134,1008886590141939808),(1135,837749804301860922),(1136,65889777961274712714018860),(1137,3440768),(1138,123709890822338),(1139,8781690611216795689003),(1140,3481903),(1141,122060556427459),(1143,199018786103370),(1144,2810167),(1145,157783677132838),(1146,68010158004624857327222944),(1147,3449175),(1148,19260915782),(1149,5906153498),(1150,74962330098708305973674178),(1151,229252134223898),(1152,157783677132850),(1153,157783609983014),(1154,819735405792378934),(1155,4722830383870988599310),(1157,1040432131183337622),(1158,121510733349058),(1159,1117015865104736310),(1160,13208413754460270772294),(1161,9150593972441799458873),(1162,56630754623505),(1163,14315123807345938333762),(1164,136905506881720),(1165,1058448729051627695),(1166,1062978718233223343),(1167,123616834470152191827386402),(1168,265742617940377626),(1169,136905506963634),(1170,8966180598543021457582),(1171,1396179110363324454),(1172,3416411),(1174,4243165518152600174618),(1175,1094503917571162290),(1177,136905507012824),(1179,2744607),(1180,105564793733135),(1181,136355549806721),(1183,132506654916783),(1184,1117015865105063990),(1185,102266997989527),(1186,1121520015226888345),(1187,5906153486),(1188,1044962120432017583),(1189,1040432130981970062),(1190,1089997568291422291),(1191,8781492448434473517195),(1192,1089990969476669504),(1193,130857387450534),(1194,13208413754460270542886),(1195,783706608773414958),(1196,8634085096041432768608),(1197,66196252509633430609363084),(1198,1008926173768187931),(1199,1117019166458519654),(1200,8781492448984833335435),(1201,26391433494542),(1202,1085498366040080551),(1203,1071962825931669646),(1204,1071962826468614286),(1205,1035930179346415643),(1206,8590147598),(1207,1048590),(1208,842274297670213779),(1209,1085498366644265136),(1210,3481969),(1211,1085473625417711761),(1212,1414189110826229786),(1213,3449203),(1214,4280162589089502519322),(1215,1418697662014439474),(1216,1085498363892047977),(1217,8486484158686758821927),(1218,16040878255),(1219,2028404384167642876792489273040902),(1220,264949393987766175309473398790),(1221,3416435),(1222,11142315338119445266446),(1224,4722659243236857823246),(1225,193521630584920),(1226,183632468197390),(1227,1116998270905163831),(1228,32438948806670),(1229,19193348113),(1230,1071985919098314891),(1231,1071985919098216587),(1232,113643749955255696299327544),(1233,8855274891438239481914),(1234,132503433502890),(1235,134156593750236),(1236,8486484121854260568154),(1238,8191345281055680061587),(1239,4827795385798770404393713549787270),(1240,129205167054990),(1241,1117025764334338260),(1242,1414193508872806426),(1243,13355929156955450859567),(1244,3416427),(1245,12618572865941468323928),(1246,134706416476306),(1247,1071952929722867854),(1249,70372704010282),(1251,122060489121946),(1252,108208048306936699987705926),(1253,1080959577744744497),(1254,1080943079768596527),(1255,100617193570454),(1256,3514415),(1257,3449191),(1258,31133455732192963578871822),(1259,1013431426891710658),(1260,131951059927055),(1261,1360182748199043086),(1262,1121520016837673154),(1263,7084387452663326171179),(1264,13872528070710124806169),(1265,8634112159971199967296),(1266,16712106200),(1267,3947868970543292301326),(1268,1085491219483205826),(1269,8929291606847666217165),(1270,1094477526070509718),(1271,8929061901822569136274),(1272,614090803336760247344040181904),(1273,136905573728361),(1274,1094477526070542490),(1275,1013431976714641568),(1276,15839469781),(1277,103371348917792510858502232),(1278,954875284208885897),(1280,819750799357165583),(1281,55616380669045303061651592),(1282,999919527894032538),(1283,98416760938634),(1284,1094498968359362743),(1285,50583642456123),(1286,9187573047676655567000),(1287,32438948675598),(1288,8302034753246612430993),(1289,1121528814205984976),(1290,576519582350270546),(1292,1071983718934585510),(1294,157783878352922),(1295,3959767066),(1296,3959767069),(1297,8634076146574324023500),(1298,30790016974862),(1299,104580717454782197068726298),(1300,8634076146574323974227),(1301,8670992143371883397274),(1302,1085498367919587521),(1303,1121528813870252208),(1304,576514084523606086),(1305,247615513981974117185715519494),(1306,3473536),(1307,8302034753246813225063),(1308,1013429226861772953),(1309,75264524673637914204905666),(1310,1558304301117038621),(1311,3947868971642804027406),(1312,19193618461),(1314,13355960682153648021546),(1315,8590319642),(1316,70730204065627242857185294),(1317,19194404878),(1318,1099011914909311159),(1319,193521630584924),(1320,16175128798),(1321,1558304301049856059),(1322,130857387704518),(1323,1048602),(1324,2744448),(1325,70373710807054),(1326,183630119624778),(1327,5369315342),(1328,1048593),(1329,188024206442515),(1330,1121528814205984935),(1331,265743168031834141),(1332,1657386792527921249),(1333,1085463728873414798),(1334,3408000),(1335,1085496717376848066),(1336,1094498968963309715),(1337,193522167455817),(1338,132506990731457),(1339,70372703944730),(1340,1085496717913727170),(1341,8590655558),(1342,8590680123),(1343,12282175623),(1344,8590778456),(1345,544999334170386520),(1346,16711876821),(1347,157242646298715),(1349,8302034751047320412305),(1350,183632468197446),(1351,5369282577),(1352,1094477526137757862),(1353,4722848400468722704410),(1354,576527276448301081),(1356,1116998269295067184),(1357,136904768684215),(1358,1896072624640286767),(1359,101167352135857),(1360,2842752),(1361,188023401283666),(1362,1067476821644869837),(1363,576527279736946744),(1364,16175161566),(1365,8590606406),(1366,8191345281055344517259),(1368,106115154460838),(1369,9187573053173878292674),(1370,116560246309013),(1371,8590467128),(1372,1071985919098437707),(1373,1121527164602958040),(1374,8929296115395498295479),(1375,15772475614),(1377,8892389113149722820802),(1378,136905507045596),(1379,7018491221147943374168108472688666),(1381,70375254491216),(1382,1585320401054597185),(1383,13651108587333000847410),(1385,16711950549),(1386,1121515617918664857),(1387,136905574113473),(1388,172633727918122),(1389,19193880605),(1390,172629432950834),(1391,122607962996751),(1392,981870489264152590),(1393,1540364128903454808),(1394,1099010266179010764),(1396,43985162944529),(1397,436893149018202137),(1398,8929309628392866971849),(1399,183631797157935),(1400,133606502310101),(1401,1094477526137757735),(1402,9150638968851158327395),(1405,2629760),(1406,238052857880624),(1407,3959832605),(1408,58830046847005),(1409,1094503917571219669),(1410,999920078253801619),(1412,8966117539350064611467),(1414,136905506963666),(1415,2342929),(1416,16174686254),(1417,247613398103512853256054390794),(1418,133605831123122),(1420,40686628061198),(1422,1292583126337929242),(1423,8966198612391372693708),(1424,119861331779735),(1425,8302034752697057648785),(1426,1013431975707648145),(1428,70373106712624),(1429,32438411804686),(1430,916150591364391132681964609656),(1432,226507985788976),(1433,1080959577745260609),(1434,1071952929991475249),(1435,50583642456090),(1436,1117025764669882573),(1437,13577380161132188672017),(1438,43985431379985),(1439,23018553358),(1440,4722911482202137485337),(1441,8892402596457726746766),(1442,62127373238289),(1443,1071983720074838104),(1444,136905372819672),(1445,1630361895557619754),(1446,157788039430169),(1447,777460802746692388027759951914),(1448,28790423634),(1449,1067475172176052429),(1450,19193880587),(1451,517963990832635921),(1452,1117014766332076160),(1454,1090000867967975594),(1455,71938244396500788295458962),(1456,8670987650769452613770),(1457,30226503176130749656219675),(1459,66525956612110),(1460,157234122432526),(1462,1085496717980680366),(1463,136904768684185),(1464,8590147601),(1465,70374851321870),(1467,8855450587356829737104),(1468,136904701575321),(1469,1099010266179010769),(1470,28790546520),(1474,2343067),(1476,157235196518426),(1477,8929224051753676865611),(1478,4132561606655254822946),(1479,136905574113463),(1480,1117025764334338265),(1481,1666395641519816795),(1482,188024206614616),(1483,235852962422872),(1484,8892402627796627103889),(1485,132506923376816),(1486,891425031574052344718624047176),(1487,111225898316026437949849648),(1488,22951952391),(1489,73450951463264434129682626),(1490,8929093428670436401312),(1491,11879317569),(1492,127005405601962),(1493,183624683593798),(1494,1080969470195408960),(1495,70376328274008),(1496,1360149213027319825),(1497,247616118703174372530829410332),(1498,1080966175620202523),(1499,500915750973232424705161973518060919259202),(1500,1630361895557636173),(1501,157236269916174),(1502,8191340772507579334810),(1503,8929066404872709161106),(1505,8929224051753676865738),(1506,828762947153215635),(1507,72846082666534654858248352),(1508,22952075346),(1509,1558308700170182715),(1510,75264561508572668794323138),(1511,10552406904949464023087),(1512,576524531696156754),(1513,136904701575351),(1514,136905104359608),(1516,8966171584196203208917),(1518,203417369329699),(1519,136904701575361),(1520,73148646162831639393763532),(1521,508965587872096273),(1522,1008921229120831632),(1523,9187491980683265982624),(1524,134156190974157),(1525,542274261241364605049249054859),(1526,873796744135131270),(1527,56630217752593),(1528,133603750527158),(1529,2974031),(1530,8929066404873044705419),(1531,1040432681274695830),(1532,8634085135073625366571),(1533,71939757254709658328088714),(1534,2089335797133173826439968242941962),(1535,8855274904080005603375),(1536,13651113095329869160503),(1537,576487143736950822),(1538,11437499272096421175334),(1539,8929309628393672097966),(1540,1292596318933803034),(1541,1071983720074961031),(1543,130873009199293903900368938),(1544,133055739748498),(1545,8965959893569615552647),(1546,73450434882357931407851674),(1547,9187564047074940698790),(1548,13651113095330943262770),(1550,62127104802833),(1551,6862837375893399617562),(1552,183625354706958),(1553,13577380161131920097297),(1554,1048623),(1555,8486511180284925698087),(1556,1008885488952279121),(1557,6912933902),(1559,1504264404458881038),(1560,183625354657806),(1561,12323506031599903391758),(1563,8929021365024385925136),(1564,1085464278964977830),(1565,1071983720075149446),(1566,8966189605742276296870),(1567,126456722677824),(1568,8966189605742343676070),(1569,130854300278954),(1570,8634076146023963771018),(1571,15772401839),(1572,101716571013262),(1573,9003105614084372316335),(1575,72846562326919316359364784),(1576,132506923630768),(1577,1504261105521393734),(1578,1504261105521393678),(1579,8670987648018593210506),(1580,1058473471284658342),(1581,16175194339),(1582,8486321992267675230262),(1583,8781708649256550097071),(1584,1071985916481314991),(1585,136902151110816),(1586,1013432525933666450),(1587,1071953480082661511),(1588,1013426478418247825),(1589,1071953480082710663),(1590,67404772608979124358602918),(1591,136905573728423),(1592,1071985366658392239),(1595,72846082666534655126831298),(1596,15680804434275210166375),(1597,70730425165314363635752986),(1598,1085484072456175761),(1599,13355929156955920621615),(1600,7158178969948368552070),(1601,3800389597394148646926),(1602,1121502422369714342),(1603,1116994972370542650),(1604,1116992773347287094),(1605,136354475475033),(1606,106115154313361),(1607,136349106503695),(1608,10552573523844911554607),(1609,131955691233424),(1610,1053965468308422745),(1611,1089994265327452249),(1612,1089973376754573478),(1614,8892344075503443116185),(1616,130857521504398),(1617,91277773661069779199713294),(1618,1044958271201542233),(1619,128658095595687),(1620,15503966383),(1621,819740898048262171),(1622,8302021228151058964634),(1623,2342959),(1624,539785383180780344018467250223),(1625,12953264273),(1626,8781713157805590659276),(1627,1504258906900520977),(1628,73146875099735434166681735),(1629,102265051635847),(1630,1071984270166769849),(1631,8781704123664945242278),(1632,8781704123664945242151),(1633,126454306758684),(1634,101167351849095),(1635,1121530463808970936),(1636,8781713157805590397102),(1637,1765440743830511622),(1638,864770300876300352),(1639,9150675058121249792105),(1640,8892402629447102709964),(1641,101167352135855),(1642,130302598029450),(1643,6567734527056520831059),(1646,1090003066655211634),(1647,128656887865482),(1649,113643749955257346237980728),(1650,15089733908563463725062),(1652,1089995916877168823),(1653,8670811983992216232071),(1654,1094477526137757831),(1655,1540297600732454937),(1656,136903225057464),(1657,9187491977930661314694),(1658,8781474434036232544391),(1659,8670987630975357599883),(1661,247604330274309425914209124358),(1662,111834825837838182355058738),(1663,1040432681274720431),(1664,1071983720075288710),(1665,136903694696631),(1666,1058472918978617519),(1667,196819494387750),(1668,123708011577497),(1669,8781690634856765448326),(1670,1396179110363332663),(1671,576524531696025650),(1672,101167352111254),(1673,100617059246230),(1674,70374851567630),(1675,70374851567633),(1676,1121528813870317752),(1677,119857236893723),(1678,1288149350664855566),(1680,69520097636370898410143791),(1681,599233709661055669743544385550),(1682,1035951072483483750),(1685,183625354657839),(1686,1071954029838680206),(1687,1441222257086570543),(1688,1441222253865263129),(1690,157236270161967),(1691,1085495617529675970),(1692,12323479010000729931790),(1693,1080969473349263407),(1694,74960485185570016955203634),(1695,66524816007216),(1696,1099011913835569335),(1697,157233317101585),(1698,1090003058870198353),(1699,119860996235447),(1700,1058470171944280203),(1701,837770698042949747),(1702,8781695141208057848002),(1703,8781690634856228503694),(1704,74055672636498179599646886),(1705,1089994264790581329),(1706,1914089222441812010),(1707,14351864159359312551942),(1708,1121530462734844057),(1709,8302034738949739716753),(1710,1657386792259166225),(1711,1094498968896159890),(1712,170435509936178),(1713,1071953480082833423),(1714,16175055023),(1715,8781704148404627964079),(1716,792729753094307879),(1717,132506923622576),(1718,12416188481),(1719,534845714274322056791045767302),(1720,1013430876397371481),(1721,119856432152666),(1722,119856432152635),(1723,6510092344),(1724,70373106704409),(1725,1085464278963937319),(1726,74962330053669009956798617),(1728,112443752355270242096021554),(1729,1053948423730757738),(1730,1013430877135978650),(1731,999919526887243932),(1732,94016834592794),(1733,68010194893609404044935313),(1734,8302034753245873905809),(1735,132503634911407),(1736,13873054991866326212664),(1737,2343086),(1738,66528036995089),(1739,28790186013),(1740,21139775517),(1741,4722911480553876947000),(1742,108816532174566936611143718),(1743,247607957310063223079140941863),(1744,576519580135342127),(1745,981886977240703003),(1746,1121529913650503862),(1747,116010960470195),(1748,132506923434160),(1749,8892344075504718160017),(1750,133606569427122),(1751,166029410254886),(1753,1121530462734917785),(1754,1089998668676251814),(1755,26391433527310),(1756,8966189605742276034694),(1757,1414189110826254383),(1758,96722588838731329404018753),(1759,8855220860889174908975),(1760,1558296054712647739),(1761,16712097969),(1762,13423403159),(1763,8966176092743833936006),(1764,193528878473313),(1765,4722911480553876881456),(1766,32438411829262),(1767,576519582752784426),(1768,4722884455657577725994),(1769,70374851567663),(1770,3948017612971301003293),(1771,1089973376754573487),(1772,75263934305763912670789792),(1773,1013431426220572817),(1774,9150404801458388541468),(1775,70373106638865),(1776,8228076619823022727303),(1777,1071957328440713355),(1778,71937543393199438946639920),(1779,1071984270166507591),(1780,1171584),(1781,12987624852548561412188),(1782,2801731),(1783,70374650421263),(1785,130845172359183),(1786,282270278373146871828672798730),(1787,981886983817609243),(1788,1425536),(1789,1612345298024587311),(1791,117269494144199087408644130),(1792,1090000315997306989),(1793,136903694819512),(1794,8590729289),(1795,136905372663961),(1796,702640712814125072),(1797,981870487854866479),(1798,131951059804241),(1799,9187491980683802968248),(1800,1049461873043996824),(1801,9187577550176569983128),(1802,157786831454222),(1803,166029477404714),(1804,1071957328373358734),(1805,1121529913046417620),(1807,1116971880478531599),(1808,1117023007769755754),(1809,1067432284041068560),(1810,136905372475552),(1811,1360181098864492558),(1812,127008761438393),(1813,8590417949),(1814,1089950282311655439),(1815,1094477526070583435),(1816,16040943662),(1817,3514382),(1818,9150404794861318774800),(1819,96723215973965199523192879),(1820,3383343),(1821,2629679),(1822,157244793782331),(1824,106115221479584),(1825,183623811121199),(1826,1080983767806246939),(1827,1053965470992965738),(1828,216198623455821838),(1829,7969898764532966408340),(1830,1612355194636263522),(1831,123314123386407213708361757),(1832,1094501715594903735),(1833,98414881103898),(1834,136902151102624),(1835,576519580135317530),(1836,130857454854339),(1837,119857237680263),(1838,94909606117824643493412911),(1839,136903694917816),(1840,132506990665936),(1841,136905506619559),(1842,4496506894),(1844,108207716328554185244467247),(1845,8707921672963121168558),(1846,1099011914909302966),(1847,1071984270166999217),(1849,8855491099955487432747),(1850,20871528518),(1851,32438747480093),(1852,1080983763846643793),(1853,1080947480969617497),(1854,837753100084912186),(1855,896339318646545811890508259356),(1856,124806986326186),(1857,1504258906900275214),(1858,9187582053775929049240),(1859,1080995317913796655),(1860,131407546204387),(1861,16376553667),(1862,594281947880267333963476230187),(1863,74961702850853658038632600),(1864,576527280541990937),(1865,599230989282822656998403375264),(1866,1089998116370202807),(1867,596755109204251895347549569177),(1868,72846082666534653650010265),(1869,126458467663943),(1871,1013430325702033562),(1872,1504264404861067278),(1873,576527279736684569),(1874,1053925883809448025),(1875,1013431976647590048),(1876,12953460782),(1877,15503966254),(1878,4464630029824584523790),(1879,1008908579233275962),(1880,1035911485299933273),(1881,1288161447306821744),(1882,15772401710),(1883,1040432681274704047),(1884,16175054894),(1885,106114617442457),(1886,106115221545120),(1887,106115154313262),(1888,1062978719843737770),(1889,1288155949748682854),(1890,481935193276653582),(1891,792729753094504576),(1893,29058621469),(1894,172627285393437),(1895,216198623455821841),(1896,1089977225179488431),(1897,13208413755560453562471),(1898,1896081971160604770),(1899,11677868097),(1900,1117024664016519257),(1901,100953497278563250831335471),(1902,1117015865373171770),(1903,106114617417881),(1904,10552546536331604877359),(1905,999919527893639322),(1907,30790016876570),(1910,1117024664687747178),(1911,1117024663614005338),(1912,74962034901235487602073643),(1913,1117015867520983130),(1914,1117024664419311718),(1915,3122279933602321780928363545304890647091748874),(1916,1116971881083052113),(1917,12987588797361719836760),(1918,1121530463339176129),(1919,8486322008206566809616),(1920,8855473083357954695207),(1921,1360149214235320362),(1922,102264245534735),(1923,30790016950310),(1924,70729244699792236700237838),(1925,8855256889682301468698),(1926,72544183262030420321108064),(1927,9187482970183798481035),(1928,71031550081334360990408842),(1929,9187568525928710422625),(1930,8855274888140710928435),(1932,132504104607790),(1933,1121528812058198169),(1934,1071953479747092526),(1936,32342123247851515010064398),(1937,1035930179346415658),(1938,6912819247),(1939,9187577550726460014753),(1940,1085495615113519274),(1941,12323479010009252757518),(1942,10589485067080554905614),(1943,517946396431851546),(1944,183626025984017),(1945,1121523315909255343),(1946,1089973376687415471),(1947,26391433527313),(1948,10201784459),(1949,16617236416925606785221221818539524102),(1951,6287794585089327899152525958701099),(1952,1085495068377874608),(1953,50180385245266858240042181398203031566),(1954,8929282592500579123370),(1955,8120705080),(1956,8120705049),(1957,68010194857576208979460249),(1958,68010194857576208979402897),(1959,1089977221353717857),(1960,50033282596893),(1961,12618554836696934580288),(1962,842273747041968275),(1963,136901480038550),(1965,517946396499173405),(1966,235852157026318),(1967,8265145767050023076014),(1969,14563467278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c4d388bd1a71 0x31dc09f83590b36 0x349440b8801092e 0xc41c4837f032a) (w 0x4fa1cac0ab014e 0xc4c72343a186fe 0xd6424b88b311ae 0x185c45e8c2106ae)) (q (w 0xc40ca82e30742 0x29c273838906fe 0x2d2425741958156 0x139c499852b1576) (w 0xe840ca83948743 0x65601880a70156 0x34e446b87f7017d 0xd6409f8617117a))) (q (q (w 0x17142e481930ace 0x139c1bf8b4913ca 0x2ac1c481950742 0x229a018c031014e) (w 0x125a053c111163a 0x185c21d88bd132a 0x2ae189813d0e32 0x1f9a05fc39d07c1)) (q (w 0x1f420cac031055a 0x32d21bfce3d150e 0x31b21c4c50b066e 0x1724342439582ee) (w 0x12a42378ba308c6 0x10b61fa83dc875b 0x28d459489751155 0x17541808d4e88f3)))) (q (q (q (w 0x13162ea89668603 0x170c2418be913b9 0x57c0b184fa8997 0x139e587872889cb) (w 0xd3c1f0455f82aa 0x36d22b1c4230282 0xc4432457185b6 0x21c019809e8b77)) (q (w 0x32743b28e988067 0x1726018889c8b7b 0x177626e852b0ac9 0xbaa1e9c3d301a1) (w 0x19ac26746418046 0x2ea40f4819700de 0x932327c17b0a66 0x398c0f1466b9be6))) (q (q (w 0x1a0606082388cdb 0x2394349c4051515 0xc6c48e46cf9b1a 0xc42fe46d98a46) (w 0x1bd62ec8a568de7 0xc2388c1b90491 0x51c2de4723853a 0x1f861238d9c8b7b)) (q (w 0x19023ffc031156d 0x329c49f81e71432 0x21564a88a26909b 0xf7468685a71801) (w 0x25ec47b86a70ca6 0x2ffa2d3c39d0d42 0x1a9e0ec81db1d1a 0x19da455c9110fd5))))) (q (q (q (q (w 0x1f0245dc3e507d6 0x23063e485d91342 0x245a461cb4b0f75 0x27621b7c36f06ea) (w 0x66404f437582aa 0x1cfc3d682030572 0xdd403780750106 0x130a464c3590062)) (q (w 0x20e43d684a702de 0x245c29785310c46 0xcac1c983151dda 0x24a41ab841f0c92) (w 0x1a5434888bd1106 0x1e4c40383df125a 0x6bc5a5416f9062 0x130e31185e7094a))) (q (q (w 0x13e425281af0d7d 0x130c48b833309ea 0xf745ca8393073e 0x20fc3d686db11ee) (w 0x14bc29986a30d42 0xb8c1a488390842 0x1154777816f05ca 0x1e4c40382ef0806)) (q (w 0xf8c21d88c91062 0xe7c261891682df 0x23dc1ee8b950726 0x1a8441f87ad0db6) (w 0x108429785330d46 0xbc417183491072 0x20c43c9880705ca 0x1a86235849a8d23)))) (q (q (q (w 0x1a42351c3e311f5 0x5bc35182d90652 0x206c1f1843b1012 0x1b0435084551c8a) (w 0xd642ea849d0936 0x3914210416f904e 0x1a4621d84551036 0x2d2c27a81a90f41)) (q (w 0x28cc337883f0dca 0x108442283310952 0x39142508ead0726 0x126c2378a551036) (w 0x26e447b83dd0d22 0x184c30a88391252 0xb9417882e30692 0x1dec4a3813f05b6))) (q (q (w 0x23244188793100e 0x1a8642383f506b2 0x1a84351c2a10061 0x16a425e88388d43) (w 0x188c1ef83ad094e 0xe4c1ce8917108a 0x107c1a4832b1dda 0x23dc4e986910c92)) (q (w 0x4f430986151252 0x39141778405093a 0x10ec22a88e51036 0x23244048831100e) (w 0xbbe1ac86a3108e 0x16d42bd8a9f0f89 0x10a41468d9f11fa 0xa740d087db1ce6)))))) (q (q (q (q (q (w 0x7ac3d68e4903b2 0x3aec13f88cf11d2 0x4f430986171a12 0xffc51c84051c8a) (w 0xbbc24d849f08de 0x201c35186a10eba 0x232401888091062 0x120c42f42ef86b2)) (q (w 0x39142db86dd0ba2 0x20245f3846f1036 0x217a20fc77b0062 0xd6420f45a9880e) (w 0x209c0b786a305de 0xbbe2548b6082df 0x20fc27a81a90a39 0x17c02581a105de))) (q (q (w 0x179c37284a5007a 0xb941a488390c46 0x26e442289170cde 0xe4c1cf8947122a) (w 0xfd430986171d5a 0xd944cd835f16ce 0x201c237881b1c8a 0x6a63bd88310f26)) (q (w 0x233c14e828f0fb5 0x2324018813d0c26 0x107e14e8bb485df 0xc40b7814d05de) (w 0x16c21942ef904e 0x14bc619405b885e 0x87c66987c48b6f 0x20fc58c81a705ce)))) (q (q (q (w 0x201c29985311072 0x39ca348c2131062 0xa3434887ad0b6e 0x233c15a829d0fb6) (w 0x4f430b88bd0c26 0x13022dbc14d083e 0x130612b81691dee 0x1f14134816d1dcd)) (q (w 0x14bc41c83490982 0x20c43c988071ce6 0x3bdc25e44c18656 0x20e441f834909e6) (w 0x13043d685330a62 0xa743ed828d0426 0x20c43c98807056a 0x1dec2db832b0062))) (q (q (w 0x274c3048613119e 0x175c20f813d0c2a 0x54c3ae88470352 0x23240a681550e7e) (w 0xbbc413803102de 0x1eb42988eec883f 0xa743ed81ab0362 0x6a42eb82ef083e)) (q (w 0x1cfc0a688c9108e 0x5bc0a9875d02aa 0x4aa0d4c031104e 0x251a177c0cb0772) (w 0xbba20fc2f705e2 0xfa406e83dd011a 0x107c1af866f0196 0xa9441888070c42))))) (q (q (q (q (w 0x5343bd81550e7e 0x6a42cf81530eba 0x23dc30486130c1a 0xfa6464813d0c2a) (w 0x107e413803102de 0x1792260c2b51c05 0x22f41ab82e519ca 0x1e4c403813f0c2e)) (q (w 0x6a43bd859f054a 0x5bc0a6841f1192 0x275a20fc031104e 0x11bc21a84910982) (w 0x53440480fb1c8a 0x6a4018882702de 0x5bc1f4841f061a 0x3721f4c8270062))) (q (q (w 0x32c17783b7011a 0x17542998050811b 0x3761398c6c8197 0x1fba20fc32f1719) (w 0x97c14e84c18ffe 0x302c4a544f39a22 0x97c26045b78a66 0x14c14c44c184e6)) (q (w 0x95a2f2c1b71892 0xc452b44c18982 0x13060bb84c08d23 0x31140f5806f17d5) (w 0x1a44722886512de 0x25ec2bb8391053e 0x20e425184f311c6 0xc44228531107e)))) (q (q (q (w 0x1754299829d0fde 0x130411782950426 0xc445c87ee8d43 0x78c03781eb03fa) (w 0x130412986a103d2 0xa4c26044f389e6 0xf8c4e444c189e6 0x128c4718a8113a6)) (q (w 0xa4c0f044f385c6 0x29b235fc1fd0d43 0x1e9c34d46c18062 0x99c3e546dd97a6) (w 0x4443ed47ad8fbe 0x8045d448b99036 0x23562ea8de29193 0x1c3c006817701b9))) (q (q (w 0x9cc4b48cc511aa 0x1c3a06ec5d503fa 0x23562ea80551bc2 0x1cc401881b71bc9) (w 0x8b446a81eb0baa 0x1d0a46bc17704ae 0x262c13885730dfe 0x1cec25186c11652)) (q (w 0x3c4439389490e7a 0x1c3c0038899004e 0x23540f5819711ae 0x96c109822d0e82) (w 0x1cc401882571522 0x1ffc39846ff82ee 0x37606e86ff04be 0xfd41ef88f11a19))))))) (q (q (q (q (q (q (w 0xb0427a88028dff 0xc0c04d42c1857a 0x37fa181c2d913fa 0x87c52b88a11aae) (w 0x16ea44cc2a50062 0x13403645bb854a 0x235e04f80a111ab 0x2d7428f8b771785)) (q (w 0xc842d7842f00b2 0xd6452f40598d76 0x2d9c4244321892e 0x1d7c190840311db) (w 0xe441d4815305b2 0x1d44068433116a 0x23c622a8b05061a 0x2d14484caa91089))) (q (q (w 0xc3418d88f101f6 0x115402c8455160a 0x3a447640598e82 0x2f0c186832091db) (w 0x1d0403a88ed16ee 0x12640a981550ebe 0x162190c39108aa 0x1554749800502aa)) (q (w 0x115419083c30762 0x65c45940599446 0x51c4fb43219b52 0x11ac0a3849a9167) (w 0x2ea42568c5691db 0x26c40dc81ff010a 0x24561328a2491e3 0x24607a809101e5)))) (q (q (q (w 0x10161ff840511f9 0x4fa2fbc4d50bed 0x178432148f991f2 0x24ae6ac80d6923b) (w 0xa74496c0311bd1 0xa9e28f82a69263 0x18ba49ac53118bd 0x33cc7af462f8946)) (q (w 0x15d44c586c0927b 0x236406b839d128a 0x20222bac6bb08de 0xc449fc5df01d2) (w 0x162c2ba88dd184a 0x84c4ab893d0b86 0x8bc16882cd04a2 0x33f2168c22d001e))) (q (q (w 0x128c471819712f6 0x13140f3870d0062 0x254c35b82d1126a 0x94c12882130baa) (w 0xb1411786bb0ce6 0xb46498822d001e 0x30922bac94501ad 0x15d62ba88dd127e)) (q (w 0x15d449ec0311849 0x15d6116800f12ae 0x7840fe803109e5 0x175c29986b70526) (w 0x9442ba88950e1a 0x8b411786bb04a6 0x2982168c2d11262 0x386406e85758062))))) (q (q (q (q (w 0xb446628253098a 0x208a262c2510baa 0xc46fc49319856 0x385a4a8c29d127f) (w 0x13144a849579a76 0x254614e893c898b 0x1d624acc9591045 0x39640b882301ca)) (q (w 0x10d44de84ff0ba1 0x173470949678866 0xf124b3c29512ce 0x8bc2eb8967052a) (w 0x131406a8251045a 0x23dc4fd496785a2 0x13cc412498f91c6 0x7ac35044f39052))) (q (q (w 0x2ebc65284d30a9a 0x28d44ba84f306ce 0x14b429984c101ca 0x24f402088950bae) (w 0x94466282530062 0x259c26282d101aa 0x3762072c29d045e 0x13ce3b28b250296)) (q (w 0x1fc205fc2e3017d 0x13846da46a19ea6 0x259e37d87e4927b 0x31140f58a5710ca) (w 0xec4149829503c2 0x383a1d8c03105ae 0x277454282d919e2 0x175c49e85350762)))) (q (q (q (w 0x1c129822d045e 0x3942628027198a 0x396168829d04a2 0x24fa1d8c3371e89) (w 0xa740728253112a 0x39612882d1198a 0xa742eb852d127d 0x2692072c4c501ca)) (q (w 0x14ac60b42d1836e 0x24f656a80d6898b 0x39416880e9127d 0x207460c88189343) (w 0x1df460c87789357 0x205a4d5c9ab0206 0x262c4d587770206 0x26ae01886c114ae))) (q (q (w 0x2536540894d07b9 0x209a4e0c8e311ee 0xb5c2cb49c59cf6 0x27262dc8f5f1c26) (w 0xa7c0188baf1e19 0x65c0ff85c507c6 0x94435f89a10982 0x94c07281b703c2)) (q (w 0x39400180d68d7f 0x175450249d7845a 0x33dc0db81e90d7e 0x8bc14a86dd095a) (w 0xd1a35fc25301ca 0x172c35f8057009a 0xe3449e89bd0b9a 0x65c0ff85c50b82)))))) (q (q (q (q (q (w 0x2c001822d045e 0x10407282511342 0x6dc01882531d8e 0x13614e804101ca) (w 0x13ac6238bbd1355 0xa5414f8f0f1e66 0x104072800b0426 0x35644de858b053a)) (q (w 0x101c2e2822f045a 0x13612889d7009a 0x35a072c5df1849 0xc7c5ae42518092) (w 0x1364a8804c84a7 0x209a18fc3fd1cbd 0x205a1c6ce0d1852 0x6e476046bf9a72))) (q (q (w 0x31b445281c28dbb 0x5dc139805503c6 0x229614e85d503fa 0x9cc6eb8e8b18d9) (w 0x22942e581fd02ee 0x1cc51f48a5853a 0x24f641287d30e6e 0x25460c58dc31931)) (q (w 0x204c52088d115b9 0x1d724d0c7d30ee6 0x177c40d877b10ee 0x10dc1ac89a1184a) (w 0x2b1466a85010136 0x27245038cc50afe 0x384c74584eb033a 0x3ce406b8159141a)))) (q (q (q (w 0x84c05c85950246 0x104642825b1932 0xae468188a50092 0xa7407489510542) (w 0x22c181409b84ee 0xae479c815900da 0xb4c16682770542 0x12414e8d030816)) (q (w 0x303c37e42cd914a 0x15cc0d68da10a7e 0x20a441286f712b2 0x1043e988271046) (w 0x25fa181c29d114a 0x39cc41f828b0946 0x177c78987db1072 0x3d5c1098303184a))) (q (q (w 0x3a44528041059a 0x39ac14e8277022a 0x162c2cd85cb19d2 0x26c0be8c6f1cc6) (w 0x9dc14e88a512a2 0x26c49d8df88137 0x84c56e4115914a 0x1862166c257119e)) (q (w 0x2094181ce950952 0x20c3e981150d16 0x229414e8041195e 0x124645893104e6) (w 0x2294020809b0106 0x38c181883c89d7 0x15e447d8a2105c6 0xa843bf81010092))))) (q (q (q (q (w 0x30942ed87df022a 0xa74452804109d6 0x176c3e941158136 0xd52181c0e31de2) (w 0x1d439644eb86d6 0x55410182b88a03 0x15fe2a988088a7f 0xf344b989e90815)) (q (w 0x14ac6638d19145e 0x1a2e0bb8cbe8b37 0x1ca237bc8a30e5d 0x554646460b8c16) (w 0x1bde5ff86f690ef 0x182a498c8771275 0x76431e85f916d2 0x1cdc2ed87428c17))) (q (q (w 0x26860808ece92ff 0x26ae688804d19a5 0x3214026c04d04b5 0x9c4f649bd84ee) (w 0x8460940298052 0x19cc1638a088043 0x141c50449c9801e 0x221c0048f550176)) (q (w 0x1fc456787e48a0f 0x1fc24ebc7ed0fd6 0xc43f687eb0c5e 0x288c1e38be08c5f) (w 0x34dc62749d99672 0x2b94338829893f7 0x36142d78aad00ba 0x11f202ec11d08aa)))) (q (q (q (w 0x1941ed49ff87da 0x4fc03d807f069a 0x1360268256940f 0x3540be827904a9) (w 0x12641e68e9284ab 0x16bc1288434942f 0x16641d3858484a3 0x11bc67f80489437)) (q (w 0x290e7a78030944f 0xc252fc1150061 0x14bc6204a8781d2 0x24c649880309513) (w 0x2ce2545c2d7163d 0x17846974a9788ba 0x61e2998186953f 0x3a9a557c2810061))) (q (q (w 0x297c6124ab788de 0x2b2633d80309583 0x27aa089c5db0225 0xa1c74643438686) (w 0xcd62ef833493d7 0x26ba065c52d0195 0x39646a649af8a62 0x181e0af860695a3)) (q (w 0x101237fc2690dfd 0x17646e54405880e 0x2bde2968cbe95cf 0x3cea2f0c5e11b79) (w 0x50c0754af9857e 0x19615f806481d7 0x13a2a1c5e30a85 0xc469e404f8286)))))))) (q (q (q (q (q (q (q (w 0x16fe0af85be8bc7 0xaba582c4b31ded 0x2c2e1528b078062 0x96c26687a71535) (w 0x1336270817f04f6 0x16d2089c59f0225 0x17646cd45b5859e 0x2c5e2948cd08f4f)) (q (w 0x2eba53cc2cf14f1 0x154c51d4b1b8bbe 0x13e08c804e8aa7 0x25e22aac46f0aa9) (w 0x1d447c49798222 0x138432f48f985c6 0x1b1608e86c49477 0x358a58ec46f18ed))) (q (q (w 0x32f40914b1f83d6 0x13e436b81da964b 0x36141c881d48daf 0x1dcc25182e308aa) (w 0x3ec3bc896b0efa 0xb8c51481d4964f 0x1f4c3eb84a308aa 0x1620eac7dd0fb2)) (q (w 0x2c9a02cc82908aa 0x6b40418b2b0202 0xadc2a8868b0082 0x23ac5288157092e) (w 0x28a418788229453 0xf0c2e883b50a2a 0x288c4ec8be10722 0x2a5c0ea82a10a6e)))) (q (q (q (w 0x2752514cb5914a2 0x326439b816900ee 0x104181856718fa 0xadc1718ed109d2) (w 0x208c4ac890d056a 0x11542e78ac90ff6 0x29445ac8a2908b2 0x1a624eaca9700b2)) (q (w 0x288c1c883db1d96 0x20dc3bc845505c6 0x29440ea89d5104a 0x3ac20eac2a1152e) (w 0x14dc0ea8ea5061e 0x1640a9839114a2 0x14541da8b590bb6 0x288c2aa89d90ba2))) (q (q (w 0x16622a859f152e 0xb8c63c869507b5 0x7545b3875883ab 0x20c02c85a10b46) (w 0xadc2a8868b0082 0x27641e185d1092e 0xe445288b590aaa 0x167c54b84551446)) (q (w 0xf0c14e815702a6 0x11544758a230aaa 0x1c4a02cc59f152e 0x145418785a10b46) (w 0x2f844ac85d1076a 0xb8c29b882513b2 0x176c4148a971046 0x159c1868a8c83ab))))) (q (q (q (q (w 0x3ec274817d04a2 0xadc147825704b2 0x1a642fd8ac9056a 0x2c22128c695117a) (w 0x1a6412885fb15b2 0x95c0be800f07c2 0x2b242be85cb056a 0x208c17183910ff6)) (q (w 0x196a0becd6514a2 0x160c109828b036a 0x29c46b2830302fa 0xb8c1c887d303aa) (w 0x2aa432f85db1046 0x3b820beca5116b2 0x41c147865b0bf2 0xa843e983030ee6))) (q (q (w 0x2aa46b287a5053a 0x756409811516b2 0xa7454b817d1445 0x16a128ca5f1276) (w 0x197c1288a7102fa 0x24ec150829d14a2 0x297c49d8aa914be 0x94608a8b5882fb)) (q (w 0x176c0ea417d82fa 0x5f60be82511276 0x2ac20eac1151ac9 0x76c6dd81690426) (w 0x32da187c63f0bf6 0x3bc441e830f0d12 0x1f7c554884314a2 0x7543d88e1f16b2)))) (q (q (q (w 0xc3e08a882b0e86 0xc3c0a48e770efd 0x2b243ef8aa91de2 0x7543d8811516b2) (w 0x22943d8430f853a 0x211c49d80e516b2 0x942072c82b061e 0x233440942519276)) (q (w 0xc4458284be861f 0xd4c25181050eaa 0x2314414828f08a2 0x233c30489d30bf2) (w 0x18dc31c863d0b06 0x1dc49e81db0426 0x31f40cf873702d2 0x13a42b38359060e))) (q (q (w 0x1dcc1878459121a 0x82c15085cf0b9a 0x197c181882504e6 0x10414e8aa90fa6) (w 0x1fe43c687fb03aa 0x294456485db1046 0x10ec128811516b2 0x159a072c0e502fa)) (q (w 0x1154072410589d2 0x1e6c36a8946822b 0x5f641e807505c6 0x23fa0eac3590f35) (w 0x1bdc3058613111e 0x5dc0208083027e 0x96412d821302d2 0x55414e814d04e6)))))) (q (q (q (q (q (w 0x13fc572425181ca 0x16bc33885d10676 0x35c0128cbb04ae 0x11bc02d85d704a2) (w 0xa740a68153022a 0xce2128c27301ca 0x2f12187c25104e6 0x9441878433016e)) (q (w 0x39408a846f04e6 0xc3e77c81a884a3 0x17643bf81010fbd 0x176439f4451976a) (w 0x89407245518e86 0x288c5388b38844b 0x5f43a1405b80b6 0x894528805902fb))) (q (q (w 0x11bc08a815504a2 0xb8c3ac405981ca 0x23dc0be842d07b6 0xf8c041813f0c2a) (w 0x2f646b28b1d0082 0x197c02d839100b2 0xa741288a51044a 0x23ac0a9814d02aa)) (q (w 0x16608a80e508de 0xdec1e18a6f05f5 0x2adc23788eb178e 0x3904338825680b7) (w 0xcfc47a82730ba2 0x16c498838b1926 0x2d6455b849913ee 0x454072846f11d6)))) (q (q (q (w 0x5342af405980b2 0x5f638b8728822b 0x2dc444981030229 0x2eec08a42258ba6) (w 0x35cc112817c822b 0x3940aa814d00b2 0x8960c28af682fb 0x94622284430cdd)) (q (w 0x233c41b89790fad 0x3a9447d42fb8c26 0xbec69582e30626 0x14b42958a090082) (w 0x22f408185d718b6 0x2b8a17dcbbb0c2e 0xbec3af83f514a2 0x2eec30a88f70722))) (q (q (w 0xc4c5b3875a85f7 0x184c49482fb0846 0x330a17dc1031776 0xfd42eb89470a56) (w 0x14ac74d43db8e8a 0x1d4c1fa85d7128e 0x1e8217dc3db05f6 0x129427d84f50392)) (q (w 0x23433786bd0dca 0x4aa046cb3d06be 0x179c030844b014a 0x18b448b88e10d52) (w 0x18640a87f50f16 0x1841778397130d 0xc5c188802d04de 0x1fd43c585d9011a))))) (q (q (q (q (w 0x1f42016c3f5102a 0x18240168d1b053a 0x184c30a860d1372 0x4fc16e82e305ca) (w 0x20641fa8b67128e 0x11cc3a987710e6a 0x5540a6815300b2 0x2341bc402d81ca)) (q (w 0x28f4762844511de 0x26e4494860d0626 0x399430a86090c26 0x3c6411240618206) (w 0xa743ec81ab0082 0xd7c519805f0096 0x1cf441b83150192 0xb940308791105e))) (q (q (w 0x251c1c982dd05c6 0x185c2ec83f5085a 0x186081861511ee 0x12c0208f1911cd) (w 0x245c3ac805f0986 0xb8c172839f1466 0x108c222844306ca 0xc4c51e8b3d1632)) (q (w 0x1d1c3ad87570e4e 0x26e4494861700c2 0x11cc0818e650c26 0xbec01681150baa) (w 0x1640a9814d02aa 0x113c38c404b81ca 0x28cc316810f0d52 0x3245d082dd06be)))) (q (q (q (w 0x2d9c1fa8393128e 0x1dd439487450ef2 0x23dc025876d0ec6 0x54c23981150c2a) (w 0xb40728155029a 0x6a4762883e8097 0x11cc016804b0ef6 0xb62ec80e5029a)) (q (w 0x20c43c983f50191 0x12e2ec85510eba 0x12c554848d0641 0x17e072815502a6) (w 0xd6418782b71b51 0x17c072815508e6 0x12341058da880bf 0x17c40d85290bae))) (q (q (w 0x17640728059005a 0x6a409c883e805b 0x17c77740619c8a 0x29d4256405f80b2) (w 0x17c28f841d162e 0xb42b4805901ca 0xa744b28c9880bf 0x175424682730416)) (q (w 0x236016856901ca 0x6b43ad8ead1031 0x145468d8e7f051e 0x125c1f18b911a46) (w 0x219c2b340a58ad2 0x3cac1ac80a50b9e 0x185c46789b9117a 0x54c02c813f0c26))))))) (q (q (q (q (q (q (w 0x23452880e5029a 0x3b44020820b04e6 0x17c0168569053a 0xb40308eee805b) (w 0x16423985d900be 0x258a016c0e5029a 0x5a40bb804103ee 0x1f7c56e82131562)) (q (w 0x233c0aa8743053a 0x5343bf8bbb0c26 0x211c02c881f01ca 0xd94128405f805a) (w 0x40c1898719167a 0x14a459685d680c3 0x18840308e211086 0x184c4c5805f0a6e))) (q (q (w 0x1dfc3a1881f1776 0xa94016880f106a 0x5540a6805908e6 0x227c08a402d81ca) (w 0x1646b980e5005a 0xb6072802d02aa 0x5f42a8852d12d1 0x1bc04180750e56)) (q (w 0xb60728155005a 0x17e01680831d7d 0x2e92030c02d0cf5 0x236139829d005a) (w 0x1cd440d8ea1102d 0x25e45dd8768814b 0x1f4468d8e56822b 0xa7402f8059022a)))) (q (q (q (w 0x22742fc8a6d119e 0x2dc4646873c822b 0xb408a87d91a36 0x1dea08ac059053a) (w 0x2cf2095c77f0bb2 0xc3c776831308a2 0x4544988eef0aa2 0xa74030805908e6)) (q (w 0x12ec77a411581ca 0x76428a854b0a92 0x25d4474850f0b8e 0x392430b830d0342) (w 0xdac09e8b4515d2 0x346c6d1413983ee 0x6c6e38ef482fb 0xc3c0258c2104ea))) (q (q (w 0x211c40d88bd113a 0x4f409c86170bf2 0x18402f847302fa 0x45404680e5053a) (w 0x6e01685d500b2 0xd4c25481a11571 0x23a445e87771762 0xdac0fb8a3515ce)) (q (w 0x6c3bf877b0bb2 0x2342ea806100be 0x2b84397401b822a 0x17c02c801b0aa2) (w 0x323200dc29d00c2 0xb475f801b005a 0x17643ef401b8542 0xb34309404b8fb6))))) (q (q (q (q (w 0x3904150812b1776 0xb402f82730096 0x18402c8eef053a 0x326200dc01b16b2) (w 0x171448c8191053a 0x6c13b894707c6 0x6c13b8950805b 0xb6171802c80b3)) (q (w 0xa7402fc0590571 0x3242d7881680c3 0x47c1f1849109c2 0x8c479c89190246) (w 0x9dc642825b1932 0x5dc020408d8036 0x3960b481d90193 0xd4c18685af0d7d))) (q (q (w 0x13842da873b06d6 0x47c00388590922 0x35c2ca89190246 0x96c64c82311e72) (w 0x23a445e80e5190a 0x4fc0ac829d0c2e 0x3a52072c01b04ee 0x6c13b84e10246)) (q (w 0x2340fb80c8822b 0xdac5a2830d01ca 0x1cec416896b0f1e 0x23614e8159022a) (w 0x396411829d0229 0x177c00d808d128a 0x2340aa80e4811b 0x9dc030808d8bbe)))) (q (q (q (w 0x18601681270036 0x16d40e181e10a69 0x21640018cc50bae 0x1654745892b1e4e) (w 0x321412d8c990172 0x39600d811504ee 0x16407280830191 0x197c5068ed0823f)) (q (w 0x53c1018eb70273 0x1d43d28737188e 0x56600d82770106 0x6c13b81150271) (w 0x47c52f81588273 0x6c13b805e82b3 0xa742ef815900bf 0xdd4413406180c2))) (q (q (w 0x5f603b873e82b3 0x20c0208c470271 0xa7403a873f029e 0x4e60ac847314be) (w 0x1eac12d80e71c21 0x5dc32f89190246 0x9dc62381151da2 0x384c56241598036)) (q (w 0x175c29a8a0d09fa 0x6c13b8c990b2a 0x3d8c54d41a9822a 0x56409c81a90322) (w 0x6c08a883914be 0x1cfc7068bee8407 0x20e4101814f176a 0x1844138127022a)))))) (q (q (q (q (q (w 0x4546108838829f 0xddc1f48617117a 0x18409c814f08e6 0xa7402f4061853a) (w 0x9dc720406180c2 0xb43bb41158036 0x534394807502fe 0xb608a815500c2)) (q (w 0x177c01682a10ee5 0xa843bd402d80c2 0x6a2016c061005a 0x96c64c891901ce) (w 0x6c4de805f04ee 0x17c0ac802d14be 0x6c01689bd14be 0x2a3c171808c81cf))) (q (q (w 0x1ca402f811f06d6 0x18415088770ef6 0x39c00d802d137a 0xb6020808312de) (w 0xa7415c80e502ee 0x16202fc01b04ee 0xb202fc05f053a 0xae414e809b02b2)) (q (w 0x16402f801b04ee 0x2964750402d853a 0x17e52c8f2a80b3 0xb2030c8bf1071) (w 0x196a00dc01b01d2 0x25da016cdbb13a2 0x32c43f2408d82aa 0x26c204dc0311032)))) (q (q (q (w 0x20aa072cc57133e 0x39e3de8755152a 0x1f7a08ac2671141 0xd1a08fc74d04e2) (w 0x287468e4139864e 0x37dc09e414f9a36 0x62c4e741599a3a 0x29e18980a68353)) (q (w 0x80e00280090111 0x8aa112c1030ecd 0x24a45294251847a 0x9be1338f4684b7) (w 0x562139c89f06fd 0x1eb43d94275913e 0x1fbc133884684ef 0x34b45af42b78f8a))) (q (q (w 0x48614c812100a6 0xb364158b1b108d 0x319a177cbf306a5 0x2a4217dc1ff0baa) (w 0xc460bb891b0326 0x7ac0ff83cb0e59 0xc56037807503ce 0xe3a193c5f902b1)) (q (w 0xd7e2ea865f194e 0xd7a13ac08304e9 0x2c3c39b435f83fa 0x25bc0878df486cb) (w 0xdd653e8a571142 0x1cd21bbcc4901e9 0x304421c437983e6 0x39d4127438f886a))))) (q (q (q (q (w 0xe5e01d80ae8727 0x19e21e5c3670fb5 0x1ed21edc32d057a 0x1fac3f78c3f0bee) (w 0x181a1f4c54f0fe6 0xa341458045038e 0xe5610083948887 0x2c407782971885)) (q (w 0x2c62ea8035016e 0x3be234838309e5 0x4e61be80690271 0xd52222c27d1ab1) (w 0x320a225c0831946 0x2392227c1f70106 0x11ac13f8a39072e 0x1fca1cbc46708c6))) (q (q (w 0xc43f787eb173e 0x1296648804088d3 0x1eea261cb290fe1 0x2c1c3f244f39eb6) (w 0x157c0f588d68abf 0x119c09f86110cc2 0xdc2358487090a 0x1fdc47285750e6a)) (q (w 0x2bec2af457d88de 0x15f4037809f03d6 0x23942ba8735006e 0x121c242846f0fee) (w 0x11ac46a455f8062 0x15c113457588ce 0x15d40c980a0844f 0x27a2bac487090a)))) (q (q (q (w 0x121c24285750326 0x121c231846b015e 0x2c5c10845758906 0x1c643e78805126a) (w 0x1f8c387807510ba 0x1c005800d058a 0x40c0f580310592 0x157c08186908423)) (q (w 0x16861d68c3e8afb 0x134c3f58c3f0979 0x1e7c4e983ad0942 0x3c2430a8aed162e) (w 0x11bc39880751776 0x121423384630876 0x2cc22d1c8e508d6 0xc42be876b0de6))) (q (q (w 0x390a2bec1eb08d6 0xdac3f888bd0b42 0x2eec3f786750c2e 0x1cc42d18f090206) (w 0xc421d87e30ed6 0x1686020808308d6 0xac44e6819b0ac9 0x10412f80310baa)) (q (w 0xc424285a115f6 0x16840c681e68b43 0x118c2ea857d015e 0x15d42af8483090e) (w 0x1da2057c92d08d6 0x23922bac1030222 0x23922bec46b0ede 0x11bc2ea85650422))))))))) (q (q (q (q (q (q (q (q (w 0x15f424284670876 0x168601a80ae8423 0x200406f88bd1d41 0x1d472c82110c2e) (w 0x34387819d1336 0x118c2ea80070016 0x23942be810308ce 0xec057855f0b42)) (q (w 0x346c6fb40af815e 0x2bc2438396833b 0xf4c13f80f28423 0x844003800d01b2) (w 0x6c241848708d6 0x10ec59b40af815e 0xb9430d842081e7 0xfd430988fb1252))) (q (q (w 0x20cc3ca875f0276 0x2bc21d80f3073a 0x84650587de81e7 0xa741c88b4d06fd) (w 0x207410983d38b0a 0x9a43e884f314ce 0x217c40f85cd053a 0x6c3b887bb0ea6)) (q (w 0x1ecc134824a8843 0x84c46785f515ba 0xdfc1e986130c2a 0x27f446b43d38036) (w 0x36543ae44f38412 0xf4e2ba83d30e4e 0x1d409782e509d5 0x20d43bf8761108e)))) (q (q (q (w 0xf4c3a18ded0f2e 0x185c30688f7117a 0x13cc1bf86130c2a 0xa747458e610aea) (w 0x10ec42f85cd0b9e 0x120c05784850842 0x11ac2318467090e 0xe7410843d388de)) (q (w 0xa742ba80f31092 0x2bc210843b10be 0x11bc23584870906 0xc413940f387a6) (w 0x846237846b01e6 0x1cd44fe81ff013d 0x1e8c4b7806f00ea 0x119c23187f7184a))) (q (q (w 0x3cc0188487090a 0x26c43bc427388de 0x32bc1ce8041142a 0x295c03781030efa) (w 0x11ac21d821112de 0xc444e85f904e6 0xab43a7427381e6 0xebc05d89ec87a7)) (q (w 0x22c21d7cd4102fe 0x174c33482ad0df6 0x153c018847314ae 0x197c1d780f3015e) (w 0x11bc23182110d0a 0x173424182730e3e 0x17346a38d40875f 0xa8c139846308de))))) (q (q (q (q (w 0x30fa210c0f308d6 0xc41fa88fb055a 0xab43f944878cce 0x121e3338031090e) (w 0x8ea1e9c03107a5 0x9cc2ea83ad0952 0x89c28743ad875e 0x89e4d881b90b9e)) (q (w 0x89c020889b07d1 0x199c1e984871c8a 0x89c02043d38a9e 0xeb41e985f9195e) (w 0xebc19084210422 0x11bc2ea82730e3e 0x2bc0798483090a 0x202c1ba40af88d6))) (q (q (w 0x2152079c7c7103a 0x502108c0311542 0x393440f42278bf2 0x20c78e4273902e) (w 0x3d321d6c5d500de 0xe1c7a643af98d2 0x2bc44f4832087a7 0x27a473043e98a3e)) (q (w 0x12c4db8eec8843 0x1e6c77a44839dde 0x9d613a8551061e 0x249473986f501c5) (w 0x7ac0ce8db704ea 0x7f410480410106 0x30841878a5684eb 0x3bd444e448580ea)))) (q (q (q (w 0x1cbc53e8734890f 0x121624384850aa2 0x3324180c17b0601 0x23ea2afc5d50952) (w 0xb8c0aa8c691ae2 0x17e445e8487090a 0x674239837f0c2e 0x6b45d480408aeb)) (q (w 0x12c776828f0342 0x17e42af88cf113a 0x9d41bf85750c26 0x16542cc85cb0842) (w 0x2fc4237819d08e6 0x9d605782a30036 0x390c15c82db1979 0x177426e8359091a))) (q (q (w 0x120a246c5d50416 0x26e445e848d15ae 0x5644b686130c2e 0x12a41af80410106) (w 0x6c736846f033a 0xd7e4ee871e82b3 0x23ec2fc82e3090d 0x120e0ce83e306fe)) (q (w 0x8d405983d70ae9 0xb8c1f083910b0a 0x18542fc88f7090e 0x121e00d8bf106fe) (w 0x121a246c2e31e15 0xfa4291835f0906 0x39b45f881590cbe 0x9d42e885150036)))))) (q (q (q (q (q (w 0x56605782a308de 0x1f2213ac20b0bb9 0x6c60487bb19de 0x36d21f4c61511ee) (w 0x93416d84dd02d2 0xfd413488fb15c6 0xfa440e87c71092 0x290430a85f511ee)) (q (w 0x2e2421144838036 0xe741f485a70dfe 0x1dc43be877f0ece 0xdfa241c01b0906) (w 0x1d2c3af84879812 0x11bc0ac819d0906 0xa8c0748d090036 0x23ec1a78f508907))) (q (q (w 0x1da4643839d0d66 0x3a424187d10fba 0x34242378159033a 0x2f7c3eb44838546) (w 0x2e541f083e305c6 0x185452b88f70096 0x1f743b48adb073a 0x564237819d0fa2)) (q (w 0x1f022bac4830546 0xdfc5ef8c09091a 0x67463181550916 0x2a52246c01b08de) (w 0x4ac3bf87670442 0x67424683e91482 0x33721f4c01b08de 0x318c0aa848b17be)))) (q (q (q (w 0x211452b85d91092 0xfa4243874a891b 0x34242418575091a 0x11bc0ce82a30036) (w 0x2bbc62c43e982b2 0x120e2428eed061e 0x12165ca89b50f75 0x121416d8db519b9)) (q (w 0x120c2e283e311f6 0x17e42378473035a 0x185447b8613119e 0x6c0a08617117a) (w 0x379c60f44838106 0x36dc24187db1a42 0x67400d85d5184a 0x64c0cb808308de))) (q (q (w 0x7f402081eb0316 0x5641f482090416 0x1fc51941598546 0x1cd40378e188547) (w 0x32bc587813f0082 0x11bc2ea81110f76 0xc444e85f90276 0x210a1f4c1590542)) (q (w 0x28ca241c75b13c2 0xf6403d807f1756 0x21f40a0864905f2 0x1d840888a530b66) (w 0x23142fc87530eae 0xf66471870b113a 0xf644f08375103d 0x1c2c36089290906))))) (q (q (q (q (w 0x227434b8ded11c6 0x265c450821502c2 0xca416543758062 0x164426e870115ca) (w 0xb6c17983bf099e 0x197c1c883e107ba 0x12dc2c58e6d0b0a 0x84c10a816906ea)) (q (w 0x17544cb88a1049a 0x174c3298569048a 0xc444e86971bda 0x138416d8b248597) (w 0x39b41f1865f07be 0x1a5c165859513ca 0xc412285d5113a 0x2b14291835e8597))) (q (q (w 0x21f441e4375815e 0x34c43b043bf9502 0x1d721ecc0310fe6 0xf641fa8eb119c6) (w 0x238c334870b077e 0x157c4cb80310ba6 0x29e42da85230b16 0xa841228bf106ea)) (q (w 0x222c3ac43bf82b2 0x207a1ecce910eba 0x11bc1ec848394fa 0x2bc456143d98062) (w 0xc424144858a3e 0x1fbc3d387ea8907 0x238a243c3f51e8e 0x121c3ae87591daa)))) (q (q (q (w 0xf642c58e6d0942 0xefc24289970062 0x2fc416583750906 0x56415080af048a) (w 0x1021dfc46f07d2 0x35440b4817b1e0e 0xefc254855f1cda 0x2fc41658375132e)) (q (w 0x564057846f0542 0x3ca165c3e9048a 0x9144508221042a 0x11bc4cb80f38062) (w 0x56415082cb07d2 0xefe12f80f286eb 0x1f921ecc2650ebd 0x1fc2241c75304ca))) (q (q (w 0x120c600875f1a62 0x174c079898b0cd2 0x11bc2c580310d82 0x56415082cb07d2) (w 0x1a845ca83d8890f 0x227407986970906 0x121c1df85c307c6 0xb2c1ba82a10062)) (q (w 0x3ce0ac846f07d2 0x25bc59486530cd5 0xb2e2ea82650ba6 0x1bc03a8e190e5d) (w 0x1754612896f0082 0xc43e582cb0f66 0x3d1a079c0f30e9a 0xa8407942cb823e))))))) (q (q (q (q (q (q (w 0xa840ac40f382b2 0x62c32084ce86eb 0x264050865f032e 0xb5c19f83450d0a) (w 0xf4c293434585a6 0x17542e58e8b068a 0x5640a380af08de 0x394a1a2c0f3006a)) (q (w 0x1fdc3e785890222 0xd1a1dfc2c9058e 0x1a409c809900ae 0x2bc41df83af18d2) (w 0x51c057846f068a 0xd41ba803102b2 0x6ac519413981e6 0x9cc3eb882d0f1e))) (q (q (w 0x34ac1ee81d705ba 0x18fc4e983571866 0x174c47188c50d2e 0x22c2508011113a) (w 0xf8c03780411992 0xc3402b81eb03fe 0xd1c050849f0132 0x148c034837d0abe)) (q (w 0x11bc2ea832914f2 0xc40ac8147015e 0x15e079803506ea 0x152c0a081f50df5) (w 0x1842fc89d304e6 0x17f4375889d11c6 0x3d3457883590a2a 0x3cc057846f075e)))) (q (q (q (w 0x121404183750062 0x31ac34384a10082 0x64c0cd858301b2 0x3e44a180bb04f2) (w 0x166406780f107ae 0x15c1d78a3905aa 0x2bc2ea80350272 0xefc0ac80f3028e)) (q (w 0x15e23783750062 0x17e43eb88a7102d 0x1d4018889d00b2 0x206c68b873e80b3) (w 0x3452030c0310fb6 0x24743e540a18062 0x28448e87e48273 0x102050c0750272))) (q (q (w 0x1bc04183ad1a5a 0x17e453b81a10282 0x1cbc39a889d0222 0xc42ea80610142) (w 0x28e2050c37508de 0x2bc24f8e610a4a 0x4e60ac80f3028e 0x1d42fc88c500cd)) (q (w 0x19c04d87d080cf 0x2b444268041113a 0xd64018807500be 0x1b02033c5570ab6) (w 0x1cbc39a8e2304b6 0xf5c1c8853700ce 0x166457880cf090a 0x4e424489e906f6))))) (q (q (q (q (w 0x17541df80570142 0xc407980af08de 0x35d202bc15906ea 0xed45b140678062) (w 0x27a409e835506a6 0x1f54397813900ea 0x19c3e787d10f0a 0x11bc44e88c50bf2)) (q (w 0x17a033c3750062 0xc8404f85dd00de 0x19c01a8387041a 0xc40ac80f3028e) (w 0x1f3a033c46f06ea 0x20143fb880d1796 0x19c1ac83210272 0xdd423786c11252))) (q (q (w 0x371462c406780ae 0x3e4078819b031a 0x35ba04dc2d5019e 0x28640c6817f0302) (w 0x127c2ea809b11fa 0x3cc0a380af080a 0x324c47e409b82b2 0xf5a050c307006a)) (q (w 0x4e606780f10766 0x1643a184d50e75 0x4e463480610a8a 0x12b41c485150b96) (w 0x127c1ac80a10136 0x51c05785d5080a 0x25d4033815901e6 0xdd4018846f146a)))) (q (q (q (w 0x4446c4405980ae 0x2c3fb87cf16c2 0xdd401880590592 0x2d1c4a6405988de) (w 0x1eea030c89d0d2e 0xf8c030409b81ee 0x26cc572833f093e 0x51c05785d50b3a)) (q (w 0x19c018815901e6 0x164257837508de 0x20c02f406180ae 0x3e46388e290082) (w 0x127c1ac838b006a 0xb5416b83ff019e 0x175402c84af00c2 0x5640798147015e))) (q (q (w 0x11bc02b83750062 0x172c4f2405780ce 0xe245bc84ac80b3 0x3284020405f8baa) (w 0x3cac037808300c3 0xd641428b790b8a 0x22744628407093e 0x11bc2ea805900be)) (q (w 0x101c24f83750062 0x3cc0a380af00ae 0x15c203871f02b2 0x35743a0405781e6) (w 0x37a02cc7f1108a 0x14541ac833f0a8a 0x32bc037806080bf 0x22742fc85d512de)))))) (q (q (q (q (q (w 0x25ba033c03100c3 0x63401880a195be 0x19e03385c501bf 0x37a050c18d0141) (w 0x28ea06fc057053a 0x386c74581230996 0x2702079c46f0b2a 0x3cc5ea80f789c2)) (q (w 0xa7401883e307fa 0x4e606f846f00ae 0x1a6c12980230111 0x6e40bd81e911e2) (w 0xaa44ee84af1bf2 0xf8c07b84031cb2 0xc42ea81391382 0x3cc1f18057053a))) (q (q (w 0x19c23783fd01be 0x372033c057053a 0x14c5df84c109d6 0x231416d80230ce6) (w 0xc40cb889d1b6a 0x80c682817b1752 0x3944d884ad00de 0x14e2ea81b911e2)) (q (w 0xe404c848b0615 0x34ec57e40398706 0x24fa04cc7ef0062 0xa74237805700a6) (w 0x26a440c405380ae 0xc0440b40dd84e6 0x20643268ed30082 0x12bc40e87e5103e)))) (q (q (q (w 0xc438b877881bf 0x3774669804081cb 0x97c72281030c9a 0x17f433082ad14ae) (w 0x206a079ca570df6 0xc407940df81be 0x274c02b829f01be 0x19c029803111c6)) (q (w 0x2c3c70440f388de 0x37c44e85f90276 0x11bc01888e313a6 0x3de0ff83ac81bf) (w 0x17e4657896f0082 0xa4c06f8031113a 0x14c02b829f01e6 0x14e02b829d00ce))) (q (q (w 0x37e01889a51bf1 0x37740f583ad1775 0xa4c06f82ad10ca 0x22742fc85fd0cc2) (w 0x1bec10840df8062 0x374430c84a481e7 0x1df46ee83950342 0x40c12f82990ede)) (q (w 0xc4c52b82ad01f6 0x12bc07980df01ca 0x22742fc85fd0cc2 0x10206fc46f0062) (w 0x1d4c1ca83d306f2 0x97c13382710f76 0x1f9440f82ad10ca 0x17f433080df0fee))))) (q (q (q (q (w 0x15c14e829f0062 0x2bc0298b3908de 0x8046c940df80ce 0x12b444e8d6b0bf2) (w 0x37c14e8b170062 0x2bc23780531672 0x2c5a029c06700ae 0x37e23784850592)) (q (w 0x162448282130229 0x343f188111412 0xb2400382c70016 0xeb409f40e58062) (w 0x7ac4fd8b150526 0xc444e88650bf2 0x19c02985d501ca 0x295a079c057053a))) (q (q (w 0x3cc081c7e50df6 0x15c14e846f0062 0x40e018810281e7 0x21341558e511c6d) (w 0x177412f82d5070e 0x19a40f582ad13f6 0x40c32f85d310ca 0x175406f80e501e6)) (q (w 0xc4237805300ce 0x108206fc057053a 0x37c16b82cf0a4a 0x3ce01482ea81bf) (w 0x5fc548819b099d 0x1ea41f388fa822b 0x1e4c13684171c8a 0x2a7c42388071062)))) (q (q (q (w 0x38e433082ad055e 0x35b412b81770556 0x175411780f3022a 0x3ce19482d308de) (w 0x22b40ef80b10531 0x258417d8097001e 0x2a7c71a804102a2 0xabc15b854f03f6)) (q (w 0x14c03385d5055a 0x37c14e8031053e 0x2c602b818b031e 0xc416780f315f6) (w 0x19c029829f053a 0xada08ac0df00ae 0x4e601882ad153e 0xc5471941419c76))) (q (q (w 0x5040208159913a 0x37c07985d5022a 0x14c14f829d0062 0x562079c05700ce) (w 0x1dda08ac5d502f6 0x5663bd877f1506 0xa7423780f30205 0x5446df40f380ae)) (q (w 0x9e4548818f01f2 0x319472d83c901ae 0x10459080bb13ea 0xc444448d410a06) (w 0x5fe237822f149a 0x2cd20c0c611027d 0x60433082af0162 0x1040dc89b100de)))))))) (q (q (q (q (q (w 0x5fc74585d50282 0x37c2e580f30a4e 0x14c14f829d0062 0x392a0bfc05700ce) (w 0x2d419c854f1472 0x67a05ac25f0176 0xb6401d84f10162 0xab412f886503d6)) (q (w 0x19c07285d30cd2 0x14c0bf8af10062 0x63e02b829d01e6 0x138c0c78e510ab1) (w 0x3c05a85890cbe 0xab412f82d9115a 0x19c07285d30cd2 0x14c0bf8af10062))) (q (q (w 0x2d602b829d01e6 0x63e2ac8f39110d 0x2ccc07a8e2f01b1 0x63c51c83af0076) (w 0xb6405a800901a2 0x174c33482ad04be 0xc406f806701ca 0x3cc029817f15e2)) (q (w 0x2bc02b829d053e 0xebc08a80a48077 0x153c02083151776 0x33b409c80b11bba) (w 0x19a4156825f0076 0x22742e985f9118a 0x3940798af10062 0xa7406f817f0baa)))) (q (q (q (w 0x14c02b829f015e 0x2cca01dc46f00ce 0xa4010819b0072 0x1574020814119da) (w 0x11bc0018e5b00da 0x21c44ab40298062 0x66c15680390cc2 0x272a052c03104be)) (q (w 0x5a40c886350072 0x22c0d080a51522 0x35c79c8f5500da 0xc418888890082) (w 0x26c403781808073 0x50415680410cc2 0xbb401880390a9e 0x80c09040298052))) (q (q (w 0x199201cc1b91362 0x504041827915e6 0xebc01c80411396 0x32d4254857b0052) (w 0x2bc407282d90076 0x19c2ea817f0ba2 0x11bc057829f00a6 0x37c02b829d0062)) (q (w 0x11bc081402981e6 0xa60148057053a 0xe604182270b91 0x9c43b3801b0ed5) (w 0xfac727403b84d2 0x1d12029c47f159a 0xbcc33b403b8076 0xcac19984f480cf))))) (q (q (q (q (w 0x1f6425187d680db 0x29662e87c28117 0x2c3c1b480751c29 0x2c60d68896815f) (w 0x131205ac52f1879 0x367c53b40d194ca 0x1ccc2de40d78caa 0x1c142c940df8e4e)) (q (w 0x20545c9883281cb 0x20ea079c4b70962 0x3d639d881716ae 0x221a081c0051971) (w 0x8bc5048d5f0176 0xc42ed8d82822b 0x4e601486ce8243 0x1342081c0d50205))) (q (q (w 0x15c41aa417f8a66 0x1e420c0c06f03ba 0x63e0af81631696 0x4fc09d80711aad) (w 0x77661287ae80e3 0x2afc41d41df9486 0x18542fa824f02da 0x83600d87c70276)) (q (w 0x84609d82691201 0x2772113c46f0091 0x3cda129c4991422 0x20c0a7425b83ee) (w 0x1f741508e0a84e7 0xaac55488408557 0x290c41480570f5e 0x7dc21242ab853a)))) (q (q (q (w 0x1d02167c1550e82 0x2f9c1048359089e 0x1f7440682cf18c6 0x15c55f883b02da) (w 0x6c3e387af053a 0x2b6a02bc2a10efa 0x41c147865b0bf2 0x21040d682a10efa)) (q (w 0x1ebc3ee881d00ae 0xaac42285d91092 0x15e5218829053a 0xae412f80d70499) (w 0x1f7206bc5d30ca6 0xa743d7881d1ba6 0x176406b405780ae 0xe2c4ee82091092))) (q (w 0x3ec02d8343108a 0x27dc45a84990ba2 0x202c22a8a17156e 0x6c3e3880d1066) (w 0x77c41487dd08de 0x35e3d7829d00ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222849156487367541195838472207),(9,58492806812863093263833902528308846606),(13,1581239),(16,1094477526070321287),(20,1843423),(22,58827831918639),(23,82209907541635740163252238),(24,1572993),(25,62870636662092568835793031),(28,12885286938),(29,702645112874147868),(32,1425454),(36,123160269013145),(37,1117024661466521658),(38,1121499123901980838),(39,72845861093901949281116299),(40,614090803521227667738425557089),(41,8276094666766854454060031758835741),(42,1071953480082833547),(43,1089990969544523890),(44,111230104709647032845746280),(45,8892344074405139914912),(46,614090803668815152573165559947),(47,911196413207928329047955734632),(48,15638192256),(50,284756435243629658348332335110),(51,123314123350373469155549250),(53,544755278406032920444406988938),(54,1630361895557537869),(56,14352854955127302537233),(64,1013431976445845649),(69,8634112156672665083962),(70,1085491218207932561),(71,2028404388097315963414624241598479),(72,65288783350142316842197135),(75,53198639723788536736989320),(76,15975961337305821478959),(77,981886985562406939),(78,381150314447301925309646201818576234618890),(80,14966792320),(82,8634112154473641828406),(83,481935193411117070),(85,68010268680527967609372686),(86,15532527832722422530067),(87,6913007633),(88,91277847448039477437923375),(90,1094503917571063974),(95,188024206712923),(100,12282290222),(101,74962219184029190067322977),(104,1121528814205984994),(107,1089977224373993586),(110,886440030163260558101455970394),(111,72846082666500015677177872),(113,9150639005139001606187),(114,1837534626517254196),(115,74961665777190734366769202),(116,16712081601),(117,4462667441652123926058495919726737),(118,163354646046384696539016463816118745096239),(119,75263934305749616066535569),(121,203425893269605),(122,73148498570822861913260079),(123,1004398935580745743),(129,8929061901823173140615),(130,1085497266528657584),(137,8486502173637977514081),(138,1094498968896233655),(143,9150422813657874776121),(144,1053913238821748833),(145,136905507012792),(146,107214867234971),(149,1117024659453255708),(151,47189622319125794414170373024674619398),(152,11142909907836311789579),(154,1013431976446140569),(156,123708078497937),(160,9150666030035837132847),(167,981870484633501710),(171,8892344075504450027680),(172,74962256289176073404088348),(173,11585037213481465954351),(179,1819509228529090594),(183,8855157802246981025873),(185,1324087980348203014),(186,1324114368627269638),(188,96218677125255),(190,1080943082922696719),(191,1040455772025577647),(192,827017094815050387731363520592),(195,1040428282691068039),(196,1040432681274515591),(199,199027308847139),(202,1441275038946558008),(206,119859250954267),(212,12282372246),(217,10994520702001000833034),(218,28790374470),(222,8892398118700247113938),(234,14026596369),(238,133052584951922),(239,133052584837217),(257,9866182799),(262,599234011597250038645832146970),(264,544965794837250073),(271,247607957310063223078939344902),(274,819740900195745819),(275,122610244763801),(276,131407344902371),(277,282270278373146871828672757766),(281,1094477525197996179),(285,130857387704515),(287,1504313883556110433),(289,15385107005820423782420),(292,132506923581610),(296,282270278373169389826809610246),(297,616562149832817967101484728465),(298,100617260572807),(301,62125561430033),(302,824256600088977543),(309,1441222253865246745),(311,8120705079),(313,981870484633542698),(314,132506654998721),(315,9150449853955188408377),(324,7505387856700126030729720984199195),(328,132506923622593),(337,247615513981974117185715560458),(339,132506923327594),(340,1071984270166999240),(347,9150666030035837517881),(352,199027308986435),(357,9150422813661632929850),(358,1117024664016584792),(359,40213710892548045415948414642781732893),(360,1085470326815842443),(368,8892402621750051356848),(373,13423403142),(375,199566729756686),(381,122607291736199),(382,8781695141208056717351),(385,74962034901242087692312619),(391,9150666003644001550417),(396,1117024657036812335),(399,136904298897592),(400,16175161552),(401,132503433502859),(402,128656552321162),(403,1932164099392897038),(410,1855545175393804336),(414,107212048482320),(416,8302034753246612160653),(417,1090001416851513549),(431,1121529912979194050),(434,157245196337248),(438,1585337444088897613),(439,117269494288329120636485649),(440,122407908650548009959440401),(443,534842993748474537060355653768),(447,157244794028188),(450,75264524664624116739358865),(454,131956428898385),(455,8929224051202779725970),(457,369333656042749990),(458,8892335052909884924079),(459,8302030235352528322713),(464,136905372786904),(466,12470512453668838203410),(472,1090000316467355818),(482,73148646162831085275332746),(485,1080966171660525626),(487,8043645193034236928064),(488,8966135555399117086874),(490,1121531011081502914),(493,55497419007054343473973257905394745414),(504,238052857880632),(509,3800277004654618165262),(512,1121528813870391501),(514,8929282601297477386393),(518,136354476007576),(520,2596448045215476163395107301294146),(523,131956831289415),(526,1117025764669923533),(527,4132561606105499009058),(531,1121529913650462902),(532,1071985919098724522),(534,188024609194009),(545,777458384895053156020363075630),(546,1121530462734835865),(549,100956448244176647748976687),(552,9150666026735557943323),(557,1071958427885158542),(559,995415927595483293),(562,68010268680575800996765841),(564,911198831170329078187952701488),(571,8120967248),(572,38690090848689662831632432),(573,16175194158),(578,8966203116540755804354),(586,1414190210337841178),(595,194621209395299),(597,6899901992032109551670),(598,16242229475),(599,16242262243),(608,1080966727188471920),(609,8929088893180273164336),(614,136904701657271),(619,108203104088588605979025455),(621,1085494517279613073),(626,199018785882147),(627,157240632934428),(629,1504264402646474766),(630,1117012566838542363),(632,7158165463548002771082),(633,524949448326766583789131104401),(640,100065222246415),(642,15906463915),(643,1094506113641406611),(653,32947139713123221101887532),(654,1639371844329504812),(656,1085496717980950733),(671,1013416031379906705),(673,4464621025927824416824),(675,13577348635934797389872),(679,1116998272919207993),(680,1117024658647949328),(681,9187564047074940698841),(682,8929278097697984381132),(686,1058448728716075162),(689,12766687287315840778266),(700,136349643186265),(703,136904701403248),(713,1675405039931916340),(715,75264487762129319485833410),(717,75264524642092373029290136),(724,1121520015226699929),(727,1013430877135913114),(728,1693423836756484184),(730,134156191015117),(731,8523413676186657964167),(733,532528),(734,8892344075502973329561),(735,2271899778879121177442568313651206),(740,3506368),(745,3539072),(750,132506654998704),(752,11806956645352945360961),(753,9150449851754151936050),(754,842274847090663563),(755,14351864145614343323654),(756,2941243),(757,14499438098204019736582),(758,1747451634491162658),(759,14942159955973048975366),(760,15089733908562725388294),(761,1842027226665943074),(762,3449143),(764,3514655),(765,3547451),(766,3383424),(767,3350793),(768,1769969632628015138),(770,3481873),(771,32040223802814887383883786),(772,3449113),(774,3416349),(775,3514653),(776,3383583),(782,1805998429646979106),(783,14499591248083033849922),(785,3187043),(786,75264524673631866286899405),(787,8191345281051921670291),(790,14647165200672710262850),(791,73148646198845036336513074),(792,163425616307353245215308726278),(793,3350827),(797,25841342136334),(799,3547439),(801,70376328011793),(802,1071953480081825807),(803,3318109),(805,8633913996085943459883),(806,7583834159),(807,1504329280880197712),(809,3547447),(814,13208332681418425950255),(815,15705358563),(817,3088705),(820,3547457),(821,11438053213201253146639),(822,75264598460588367164072106),(823,14942313105852063088706),(824,136355885244595),(825,124804368777350),(826,576523980396781594),(827,15052993570294320398402),(830,56831271429371022594851248245039448098),(831,508960090112999438),(832,133055068422323),(833,2810191),(837,8781704123665415012527),(838,12507189738243388162054),(839,7302553858654636807934968194465862),(841,1013431975439179921),(843,3514711),(845,136904701427887),(846,2353044271366085089298874074783786),(847,1103452285570842680),(848,12618662937386810015808),(849,1286273),(850,3514715),(851,747788327911460538984306098190),(853,80273610948643),(855,80273610948709),(857,63228026224654),(858,3514721),(859,1035908187906162790),(860,1008926170479853643),(861,1089951383434608754),(864,3408064),(865,1896081967267758105),(866,986391134678147211),(867,1504261106326790224),(875,32644945066118975328665614),(876,1058466322714157231),(877,3481963),(878,1062978719843836079),(883,492747478663925329136632426849514614505506),(884,1080944184179867760),(886,576522881690107921),(887,1117014218320576540),(888,4243233078742134218799),(897,106114684551321),(899,1116972981198831736),(901,3449209),(902,1053922586415644778),(904,1085496717980688559),(906,837755302261776400),(909,1121523865061171353),(910,576519583088468048),(911,16712098008),(912,15089733922307694616582),(913,1532033),(914,3948017612972844777486),(932,117269494144196338226946082),(936,684627416971264024),(946,1013431425616593053),(960,8194979881215310306588647251050566),(973,6912868369),(976,1639371844329545772),(979,544997684231733304),(981,133605831155925),(1008,7302553858654636807933865931235379),(1023,12885434424),(1061,8264925050529462878257),(1063,864786795631353905),(1064,576523981134979160),(1065,196819561537571),(1067,9150233644884560453681),(1069,157243048853568),(1071,136903694753952),(1072,2941231),(1073,9150621011627119288416),(1074,8590467120),(1076,19193880635),(1077,1932180594215043192),(1078,1008908577555570715),(1079,13208386729564038815782),(1081,13872496542763753201752),(1082,1035947773545725979),(1084,2891790),(1085,1504264404861722698),(1086,576527280542253112),(1087,70375254491224),(1088,70375254458448),(1089,3481959),(1090,4722884455657577693222),(1091,133603213631638),(1094,119311240405195),(1096,576522881690370096),(1097,3547423),(1098,1058448728514674830),(1099,11142297321521979711530),(1100,2028404388097574244851604672036870),(1102,3506304),(1104,70372502724658),(1105,26391433494545),(1108,11142315338119512449038),(1109,886434588447054839993682411584),(1110,8965991420966902775942),(1111,70376864882713),(1113,8302034753246343700633),(1114,8302025745496863408282),(1115,136905506832562),(1116,1080983769819512859),(1117,15052993577442018426946),(1118,3481935),(1120,931005871429744064899861381174),(1121,109415830275254040306040874),(1122,3514703),(1123,2951812344557387202574),(1124,132506654728362),(1125,166029410197518),(1127,3416379),(1128,2580767),(1129,123155839189050),(1132,981864992377716826),(1133,864771402066083904),(1134,1008886590141939808),(1135,837749804301860922),(1137,3440768),(1138,123709890822338),(1140,3481903),(1141,122060556427459),(1142,1013431975908974745),(1145,157783677132838),(1147,3449175),(1148,6912884753),(1153,157783609983014),(1154,819735405792378934),(1155,4722830383870988599310),(1156,1090000317339025520),(1157,1040432131183337622),(1159,1117015865104736310),(1160,13208413754460270772294),(1161,9150593972441799458873),(1162,292764215704494094),(1163,14315123807345938333762),(1166,7583834129),(1167,123616834470152191827386402),(1168,265742617940377626),(1169,136905506963634),(1171,1396179110363324454),(1175,1094503917571162290),(1177,136905507012824),(1178,1058470170803527855),(1179,2744607),(1180,105564793733135),(1181,136355549806721),(1184,1117015865105063990),(1187,5906153486),(1188,1044962120432017583),(1189,1040432130981970062),(1191,8781492448434473517195),(1193,130857387450534),(1194,13208413754460270542886),(1195,11142914389993918423082),(1196,8634112177563386011744),(1197,66196252509633430609363084),(1198,1008926173768187931),(1199,1117019166458519654),(1200,8781492448984833335435),(1201,26391433494542),(1203,119859652853787),(1205,1035930179346415643),(1206,8590147598),(1207,1048590),(1208,842274297670213779),(1209,1085498366644265136),(1210,3481969),(1213,3449203),(1214,4280162589089502519322),(1215,1117015862554927120),(1216,1085498363892047977),(1217,8486484158686758821927),(1218,16040878255),(1220,264949393987766175309473398790),(1221,3416435),(1222,11142315338119445266446),(1223,8191340741716421124184),(1224,4722659243236857823246),(1225,193521630584920),(1226,183632468197390),(1228,32438948806670),(1229,19193348113),(1230,1071985919098314891),(1232,2176931999321182937105),(1233,8855274891438239481914),(1234,132503433502890),(1235,134156593750236),(1237,1121499123901980847),(1238,8191345281055680061587),(1239,581900129672843494267743715462),(1240,129205167054990),(1241,1117025764334338260),(1242,1414193508872806426),(1244,3416427),(1245,12618572865941468323928),(1247,1071952929722867854),(1249,70372704010282),(1250,1080987066072694873),(1251,122060489121946),(1252,8965959893568273334406),(1253,1080959577744744497),(1257,3449191),(1259,916148777717380262760439873586),(1261,1360182748199043086),(1262,1121520016837673154),(1263,7084387452663326171179),(1265,8634112159971199967296),(1266,16712106200),(1267,3947868970543292301326),(1268,1085491219483205826),(1269,72544182901655031775617067),(1271,8929061901822569136274),(1272,614090803336760247344040181904),(1273,136905573728361),(1274,1094477526070542490),(1275,1013431976714641568),(1276,15839469781),(1279,1585337445699559516),(1280,819750799357165583),(1281,55616380669045303061651592),(1282,999919527894032538),(1283,56830297873708233372498620025991086114),(1284,1094498968359362743),(1287,32438948675598),(1288,8302034753246612430993),(1289,1121528814205984976),(1290,576519582350270546),(1291,74055635688959689088524448),(1292,1071983718934585510),(1293,133605361361074),(1295,3959767066),(1296,3959767069),(1297,8634076146574324023500),(1298,30790016974862),(1299,69823694316991195045576857),(1301,8670992143371883397274),(1302,1085498367919587521),(1303,1121528813870252208),(1304,576514084523606086),(1305,247615513981974117185715519494),(1306,3473536),(1307,8302034753246813225063),(1308,1013429226861772953),(1309,136904903041251),(1311,3947868971642804027406),(1312,19193618461),(1313,133049564938337),(1314,13355960682153648021546),(1315,8590319642),(1316,70730204065627242857185294),(1317,19194404878),(1319,193521630584924),(1320,16175128798),(1321,1558304301049856059),(1322,130857387704518),(1323,1048602),(1324,2744448),(1325,70373710807054),(1326,183630119624778),(1328,1048593),(1329,188024206442515),(1332,1657386792527921249),(1333,1085463728873414798),(1334,3408000),(1335,1085496717376848066),(1336,1094498968963309715),(1337,193522167455817),(1338,132506990731457),(1340,132506923573453),(1341,8590655558),(1342,8590680123),(1343,12282175623),(1344,8590778456),(1346,16711876821),(1347,16712081537),(1348,1094503917638443174),(1349,1094506666551681237),(1353,4722848400468722704410),(1354,576527276448301081),(1355,1117025764669874381),(1356,1116998269295067184),(1358,1896072624640286767),(1361,188023401283666),(1362,1067476821644869837),(1363,576527279736946744),(1364,16175161566),(1365,8590606406),(1366,8191345281055344517259),(1367,16711622785),(1369,9187573053173878292674),(1370,116560246309013),(1371,123709756670112),(1373,1121527164602958040),(1374,8929296115395498295479),(1375,15772475614),(1376,123160269086767),(1378,136905507045596),(1379,7018491221147943374168108472688666),(1381,70375254491216),(1382,1585320401054597185),(1383,13651108587333000847410),(1385,16711950549),(1386,1121515617918664857),(1389,19193880605),(1393,1540364128903454808),(1394,1099010266179010764),(1397,436893149018202137),(1402,9150638968851158327395),(1404,2028471242300489109506482273075206),(1406,238052857880624),(1407,3959832605),(1408,58830046847005),(1409,1094503917571219669),(1412,8966117539350064611467),(1413,21475369008),(1414,136905506963666),(1415,2342929),(1416,16174686254),(1417,247613398103512853256054390794),(1418,133605831123122),(1421,7584096344),(1422,72846082657526906116276418),(1423,1071952929722081295),(1425,8302034752697057648785),(1428,70373106712624),(1429,32438411804686),(1437,13577380161132188672017),(1439,23018553358),(1440,4722911482202137485337),(1441,8892402596457726746766),(1442,62127373238289),(1445,1630361895557619754),(1447,777460802746692388027759951914),(1448,28790423634),(1449,1067475172176052429),(1450,19193880587),(1460,157234122432526),(1462,1085496717980680366),(1463,136904768684185),(1465,70374851321870),(1468,136904701575321),(1469,1099010266179010769),(1470,28790546520),(1474,2343067),(1477,8929224051753676865611),(1478,4132561606655254822946),(1479,136905574113463),(1480,1117025764334338265),(1482,188024206614616),(1483,235852962422872),(1484,8892402627796627103889),(1485,132506923376816),(1486,891425031574052344718624047176),(1488,22951952391),(1491,11879317569),(1492,127005405601962),(1493,183624683593798),(1494,1080969470195408960),(1496,1360149213027319825),(1497,247616118703174372530829410332),(1498,1080966175620202523),(1499,500915750973232424705161973518060919259202),(1500,1630361895557636173),(1503,8929066404872709161106),(1505,8929224051753676865738),(1507,72846082666534654858248352),(1508,22952075346),(1510,75264561508572668794323138),(1511,10552406904949464023087),(1512,576524531696156754),(1513,136904701575351),(1516,8966171584196203208917),(1518,203417369329699),(1519,136904701575361),(1520,73148646162831639393763532),(1521,508965587872096273),(1522,1008921229120831632),(1523,9187491980683265982624),(1526,873796744135131270),(1528,133603750527158),(1530,8929066404873044705419),(1531,1040432681274695830),(1532,8634085135073625366571),(1533,71939757254709658328088714),(1534,2089335797133173826439968242941962),(1535,8855274904080005603375),(1537,576487143736950822),(1538,11437499272096421175334),(1539,8929309628393672097966),(1540,1292596318933803034),(1546,73450434882357931407851674),(1550,62127104802833),(1552,183625354706958),(1553,13577380161131920097297),(1554,1048623),(1555,8486511180284925698087),(1557,6912933902),(1559,1504264404458881038),(1560,183625354657806),(1563,8929021365024385925136),(1564,1085464278964977830),(1565,1071983720075149446),(1567,126456722677824),(1569,130854300278954),(1570,8634076146023963771018),(1571,15772401839),(1572,101716571013262),(1573,9003105614084372316335),(1575,72846562326919316359364784),(1576,132506923630768),(1577,1504261105521393734),(1578,1504261105521393678),(1579,8670987648018593210506),(1580,1058473471284658342),(1584,1071985916481314991),(1585,136902151110816),(1588,1013426478418247825),(1592,1071985366658392239),(1597,70730425165314363635752986),(1598,1085484072456175761),(1599,13355929156955920621615),(1600,7158178969948368552070),(1603,1116994972370542650),(1604,1116992773347287094),(1605,136354475475033),(1607,136349106503695),(1609,131955691233424),(1610,1053965468308422745),(1611,1089994265327452249),(1612,1089973376754573478),(1614,8892344075503443116185),(1616,130857521504398),(1618,1044958271201542233),(1619,128658095595687),(1620,15503966383),(1621,819740898048262171),(1622,8302021228151058964634),(1625,12953264273),(1629,102265051635847),(1631,8781704123664945242278),(1632,8781704123664945242151),(1634,101167351849095),(1635,1121530463808970936),(1637,1765440743830511622),(1638,864770300876300352),(1639,9150675058121249792105),(1643,6567734527056520831059),(1646,1090003066655211634),(1647,128656887865482),(1650,15089733908563463725062),(1653,8670811983992216232071),(1656,136903225057464),(1658,8781474434036232544391),(1659,8670987630975357599883),(1661,247604330274309425914209124358),(1663,1040432681274720431),(1664,1071983720075288710),(1667,196819494387750),(1668,123708011577497),(1669,8781690634856765448326),(1670,1396179110363332663),(1671,576524531696025650),(1673,100617059246230),(1677,119857236893723),(1680,69520097636370898410143791),(1685,183625354657839),(1688,1441222253865263129),(1690,157236270161967),(1693,1080969473349263407),(1695,66524816007216),(1696,1099011913835569335),(1697,157233317101585),(1698,1090003058870198353),(1700,1058470171944280203),(1701,837770698042949747),(1703,8781690634856228503694),(1705,1089994264790581329),(1706,1914089222441812010),(1707,14351864159359312551942),(1709,8302034738949739716753),(1710,1657386792259166225),(1711,1094498968896159890),(1712,170435509936178),(1714,16175055023),(1715,8781704148404627964079),(1716,792729753094307879),(1722,119856432152635),(1723,6510092344),(1724,70373106704409),(1725,1085464278963937319),(1726,74962330053669009956798617),(1728,112443752355270242096021554),(1730,1013430877135978650),(1731,999919526887243932),(1733,68010194893609404044935313),(1735,132503634911407),(1736,13873054991866326212664),(1739,28790186013),(1740,21139775517),(1742,108816532174566936611143718),(1743,247607957310063223079140941863),(1746,1121529913650503862),(1747,116010960470195),(1748,132506923434160),(1749,8892344075504718160017),(1750,133606569427122),(1751,166029410254886),(1753,1121530462734917785),(1754,1089998668676251814),(1756,8966189605742276034694),(1760,1558296054712647739),(1764,193528878473313),(1766,32438411829262),(1767,576519582752784426),(1768,4722884455657577725994),(1770,3948017612971301003293),(1771,1089973376754573487),(1773,1013431426220572817),(1774,9150404801458388541468),(1775,70373106638865),(1780,1171584),(1781,12987624852548561412188),(1783,70374650421263),(1785,130845172359183),(1789,1612345298024587311),(1792,1090000315997306989),(1793,136903694819512),(1794,8590729289),(1795,136905372663961),(1797,981870487854866479),(1804,1071957328373358734),(1805,1121529913046417620),(1810,136905372475552),(1811,1360181098864492558),(1813,8590417949),(1814,1089950282311655439),(1816,16040943662),(1818,9150404794861318774800),(1826,1080983767806246939),(1831,123314123386407213708361757),(1834,136902151102624),(1835,576519580135317530),(1838,94909606117824643493412911),(1844,108207716328554185244467247),(1847,1071984270166999217),(1849,8855491099955487432747),(1852,1080983763846643793),(1853,1080947480969617497),(1854,837753100084912186),(1856,124806986326186),(1857,1504258906900275214),(1858,9187582053775929049240),(1859,1080995317913796655),(1860,131407546204387),(1863,74961702850853658038632600),(1867,596755109204251895347549569177),(1871,1013430325702033562),(1873,576527279736684569),(1876,12953460782),(1877,15503966254),(1879,1008908579233275962),(1881,1288161447306821744),(1882,15772401710),(1883,1040432681274704047),(1884,16175054894),(1885,106114617442457),(1886,106115221545120),(1889,1288155949748682854),(1893,29058621469),(1894,172627285393437),(1897,13208413755560453562471),(1899,11677868097),(1900,1117024664016519257),(1901,100953497278563250831335471),(1902,1117015865373171770),(1903,106114617417881),(1905,999919527893639322),(1907,30790016876570),(1910,1117024664687747178),(1911,1117024663614005338),(1913,1117015867520983130),(1914,1117024664419311718),(1917,12987588797361719836760),(1918,1121530463339176129),(1919,8486322008206566809616),(1920,8855473083357954695207),(1921,1360149214235320362),(1922,102264245534735),(1930,8855274888140710928435),(1933,1121528812058198169),(1936,32342123247851515010064398),(1937,1035930179346415658),(1938,6912819247),(1940,1085495615113519274),(1942,10589485067080554905614),(1943,517946396431851546),(1944,183626025984017),(1946,1089973376687415471),(1948,10201784459),(1951,6287794585089327899152525958701099),(1952,1085495068377874608),(1953,50180385245266858240042181398203031566),(1955,8120705080),(1956,8120705049),(1957,68010194857576208979460249),(1966,235852157026318),(1967,8265145767050023076014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a46cf820d1081 0x202c16781f71762 0x1d0400d87c71066 0x2da430b88e90202) (w 0x38b40a6877d08de 0x3d0c4d0420d82aa 0xaae5b4861711d2 0x233c10689091cb9)) (q (w 0x38b43be8b690c26 0x11bc06b8155029a 0x1f743d781df1052 0x77202bc057053a) (w 0x1fc202bc0570062 0xabc3f840d78ffe 0xc42e9866903bb 0x8366bc875e83bf))) (q (q (w 0xf7a157c10b14ad 0x15a167c2e307da 0x2fb42ae42ed988e 0xc1e2968b428603) (w 0x7e012801f1129 0x772012c8d116d1 0x31420eec1eb040a 0x77402b430b8322)) (q (w 0x6460c88cbe83bb 0x962188c029188d 0xe7c2b1425984fa 0x20a45218a56862b) (w 0x37a40f2432b8052 0x20a452185d500ae 0x290c6f443338052 0x70a19cc0291052)))) (q (q (q (w 0x7e4422804f0616 0x2074432807f1132 0x202c3ca87dd0222 0x1c0c3f880571066) (w 0xcac01f8a430286 0x79c14f80291052 0xce44b785d500ae 0xa44148a430666)) (q (w 0x13c70c87c6809f 0x1d042ea80570672 0x20a452180a0809f 0x8ac12740a18052) (w 0x1fc0cf826102d2 0x25bc03085f507e2 0x25c43e388e30ba6 0x202c17d80350d76))) (q (q (w 0x15c4b080ff1486 0x1f7465987f10baa 0xa4414832b0202 0x1d04027877d0142) (w 0x20a45218a60806b 0x130a01ac0350052 0x13e2e2871b04be 0x11e461b80750025)) (q (w 0x19dc2ff804f1092 0xcd42a684d305f2 0x36c02b88331016 0x1bac358860303d6) (w 0xf8c51a88bd0bfa 0x290c5658881077a 0x2112009c0291052 0x17f4330801303ba))))) (q (q (q (q (w 0xa44148a43006a 0x13e0148d528027 0x15c02782071a89 0x4c0148829006a) (w 0x22046f7896e8027 0xa44148a43192e 0xabc2f840138026 0x22f462a807b00fe)) (q (w 0x22f46298067146a 0x4c1764035946a 0x202c3ca8034809f 0x10fc44083bd1066) (w 0x13c4208a431596 0x19e0d081e0806b 0x20ec5428b8b10f5 0x22f402b85d70a66))) (q (q (w 0x10ec44083e3146a 0x207452180131596 0xfb44244035806a 0xd601a8a431102) (w 0x15c29680130bad 0xd407fc8450143 0x4c6548056806b 0xbb66b2884483bb)) (q (w 0x4c02b8d651a89 0x6140894035806a 0xa943ff42f98306 0x16ec0fe87f08617) (w 0x20ea195c05703d6 0x5543a081dd0f36 0xcce1ac80351052 0xf8c42487a71089)))) (q (q (q (w 0xa7424c8c631b1e 0x20ec009880d11ca 0x20a415c825f03ba 0xcac1998057006a) (w 0x16c571881c8657 0x20a424c83e303ba 0x2a9a199c013006a 0xffc4248ccf0a9e)) (q (w 0x77401a882907fa 0x1d0219ac3e30062 0x211419a8c69123a 0x203447284990666) (w 0x91401a88290026 0xc444e86970fe2 0x34c43af43338656 0xd4414815182a2))) (q (q (w 0x1d0219ac5fd0cc2 0xccc19a833994c2 0xcae19580310fe2 0xd4414880d11c9) (w 0x2124203875e8667 0x20a45948d3f04ca 0xcd61528031006a 0xa940188333146d)) (q (w 0xcac0ee883b0026 0x6421a2c0351052 0x8142968565053a 0xcac02b83450fe2) (w 0x20344728496868b 0xcac01a88290026 0x7740aa8cdc868f 0xcac199849b068a)))))) (q (q (q (q (q (w 0xdd600980351052 0x19840fd81510e81 0xc43f885fd066a 0xd1c199849b06ea) (w 0xcac01a88290026 0x8320a8c345108a 0xd441480130d26 0x11ac459420d82a2)) (q (w 0x83432187408657 0x1b1c40e40ff81fe 0x21042aa81dd1076 0x227446282d505a6) (w 0xd4414815106b2 0x1df456d881c841b 0xd4414846b08aa 0x126c0aa83388667))) (q (q (w 0x20a407f87f1041a 0x224c1998013006a 0x8144b940ff8ba6 0x21242ec88450a5a) (w 0x15c406849d17ce 0xd441480310026 0x23dc1f18ae2841b 0x2b6c21d8615092e)) (q (w 0x1df442081dd1602 0x4c01a8829029a 0xccc2aa881c8667 0xc416a82d3041a) (w 0x3372106c0351052 0x8341c0838303ba 0xd441480ff02a2 0x9a43d3404f809e)))) (q (q (q (w 0x1f1c00d81de81ff 0x2b4c6344151809e 0x20340a881fb0e82 0x6c3f880351052) (w 0x1d7a0a8c04f0f8e 0x333c02c8139115e 0x203429b81511092 0x20a42fe86eb0fe2)) (q (w 0x1f1c00d8031006a 0x15c17681dd009e 0x6c06b40578026 0x1d7a06bc04f0f8e) (w 0x135413880590272 0x20ec01a8829101a 0x1f1c00d87f103ba 0x2f3202cc537009e))) (q (q (w 0x380c4244151861a 0x211406b825f00b2 0x203424b88e50142 0x15c01a88290026) (w 0x6c01885fd0dd6 0x2a02009c04f0f8e 0x13c3e3801b0062 0x4c1f181dd1076)) (q (w 0xd622b84988027 0x78a027ce8119fd 0x6e40c285330326 0x2c3c49b864e80af) (w 0x3c042873106d6 0x1f8c1168057198a 0x23243f78185112a 0x236a02bc01b0372))))) (q (q (q (q (w 0x13c05b8cf5133a 0x6e402b890b0aba 0x602027c5330036 0x2cfa02bcc2309a6) (w 0x1663f286a10222 0x6c0188de91295 0x1f9c43c89fe8143 0x10dc21c843b08de)) (q (w 0x30ec13d85090fe6 0x61467f85330062 0x6ec46d80b70176 0x2de00d890b0142) (w 0x6c1fa827b0fe5 0x35c497805881af 0x33fc02787cb016e 0x236c069874f0176))) (q (q (w 0x6c48580a10376 0x14cc0c2845b00de 0x3a8c3f9405999fe 0x36d43a784d304f6) (w 0x16401380d5016a 0xc44858cff04be 0x270a02cc1850036 0x27bc46d8cf50342)) (q (w 0x1f2c29981850062 0x6c02780590426 0x1bc16d89468143 0x6a40cd81e71292) (w 0x14cc0c280b91932 0x28202cc059009e 0x61402c89ef1e72 0x13aa02cc0db009e)))) (q (q (q (w 0x2f4c3f940a194b2 0x6c02c83e307ea 0x1e740278f3480b3 0x9e475b404f8036) (w 0x1e7402c874f009e 0x66c75b404f8036 0x13c0c28a89032e 0x342a027c01b0f3a)) (q (w 0x14cc55e40598a66 0x6c3ce804f095e 0x9c68540b58526 0x12bc05a817f1216) (w 0x6c3ce8533009e 0x12bc2db8058804f 0x6c3ce8027009e 0x8c1918088804f))) (q (q (w 0x6c3ce819b1292 0x8c1008eb68047 0x1a2a011c01b0f3a 0x61402a88db0042) (w 0x9c027879d0a66 0x134c37640218036 0x16639887ef0062 0x1644a482db0141)) (q (w 0x1fbc3ce803103d6 0x8400d87310046 0xc405040218406 0x1fbc0cb894905b6) (w 0x61401081e70e62 0x80400d879d0a66 0x14cc0c2802103ce 0x1cc2010c01b0f3a))))))) (q (q (q (q (q (q (w 0x8600d802100ea 0x8400d81ff0f39 0x35041fa869e8047 0x1d3c13d8c710fe6) (w 0x8c448580bb01a6 0x1540c3825f11b6 0x9c01080231d6e 0x1e740c28533009e)) (q (w 0x36e2010c01b0062 0xc3414440238a5e 0x11841c88435004f 0xe6c2bb404f9dc6) (w 0x1b8c2f3862d043a 0x14ec28e8b8d0dc2 0xbd402180170396 0x18fc43781db1806))) (q (q (w 0x262c51a88830ba6 0x128c6e7832f14da 0x16652c8c528087 0xa2a050c46b0931) (w 0x194c2fd8c051af6 0x10fc48b40b58442 0x109c00940b7887a 0x1d84074875c8173)) (q (w 0x175a06bc5db0bbe 0xb1449a40db8052 0x177c3de41818592 0x35c3aa41878f8a) (w 0x206c12d873481af 0x206c2ef88128337 0x9345be86508353 0x1ecc0d689a083bb)))) (q (q (q (w 0x1043b3872d0f86 0x39cc2ef8bf883bf 0x806020830301d2 0x4041348f3f0421) (w 0x17b46ab8a0e841b 0x5ac0e981a302be 0x6b4401882f1b3e 0x6c02082870c96)) (q (w 0x177c09041d38062 0x846543883e8243 0x1154014805b02ad 0x18542fa820c80b7) (w 0x1f0c0a687791482 0x200c41780310036 0x772106c121104a 0xf8c528883702da))) (q (q (w 0x1f0c134820d02ae 0xa440280310036 0x3a5a0eec121104a 0x54c64e815711ca) (w 0x38c01481dd0eb6 0x73401887d90422 0x20fc0908825100a 0x98c0e941dd8e46)) (q (w 0xaac4b18a2503a7 0x1de439e89eb0106 0x54c0a681550eb6 0x20bc00d87c3039a) (w 0x14dc14e87d91006 0xc4090882503ba 0x1a9c5458c68841b 0x1f0c1108d9f0026))))) (q (q (q (q (w 0x1f64401882f0036 0x8345f38031053a 0xa440285371dda 0x846090882503ba) (w 0x84412781d30495 0x185430b85f511d2 0x1f0c0e68083027e 0xc414e87d90036)) (q (w 0xe5c24c41d38eb6 0xa410681d3080e 0x20940ee85371dda 0x74e01888050242) (w 0x7760e682010061 0x10ec22a846b1491 0x5b452887d68403 0x1a24329820d849a))) (q (q (w 0x1d3403b826918aa 0xd641c383ff0e5e 0xa40ab849b178e 0x8463e7805b0fa2) (w 0x80210ec20f1e81 0xc2410e872f00ee 0x55c10888e5091e 0xa40e680e30096)) (q (w 0x1f3c018801b0c96 0x1c920abc1d3035a 0x24cc03b8013073a 0x1f4463483050e5e) (w 0x115423188e5091e 0x8061ac87cf0876 0x1f4462a86831729 0xcfc56280131786)))) (q (q (q (w 0xe2c1f1888d00ee 0x27dc24c872f1926 0x2f9c1ac820104a6 0xc43e7815701d2) (w 0xa7401481d3035a 0x389401841578062 0x88c10b89888403 0x846126824b02d6)) (q (w 0xc40ab829d03b9 0x1f142ec87c882af 0x19ba10ec0310036 0x18c1dc8371005e) (w 0x3f40568129025a 0x98c0b38989018a 0x18540d2815f144a 0x184c306896302d6))) (q (q (w 0x1cc09f86170c0a 0xf8c04e89dc805f 0x91c10880130e3e 0x185430485f5005e) (w 0x2ffc039813f12c6 0x5543a687690e5e 0x39cc0258153029a 0x1f543e787cd03ba)) (q (w 0xc400d87230c96 0x74c0d781ad02be 0x17d4106402f82ae 0x9a4014813f0c2a) (w 0x1d3439780e300e6 0x7740a98155150e 0x74c0d681cd0062 0xc414e802f02ae)))))) (q (q (q (q (q (w 0x6c39187b2805f 0x6b401780638062 0x35c018402f83a6 0x2b60908824813b) (w 0x31644b886109ad 0x26842a840d793e6 0x126c23384f281fb 0xbaa090c03118d2)) (q (w 0x2c3200ec19f003a 0x350a094c1231476 0x11442a8828b11a2 0xad4094812d8096) (w 0xa84109802f02aa 0xa7411a80c1046e 0x4b20abc0310036 0x2a2c0ab8c630242))) (q (q (w 0xa8411a8237001a 0xbc018801b053a 0x3f4025412d8426 0x30410481290256) (w 0xa741508235046e 0xacc0f5802f0036 0x3f6014812d0062 0x3612096c20b0061)) (q (w 0x22f462a415788aa 0x53c30b87d90fa2 0x59e1ac802f027e 0x103a0d7c3fb1e45) (w 0x126c2b3815309d2 0x17342e58599092e 0x59c2ee865f0b02 0x4b40ab80e90052)))) (q (q (q (w 0x8d406082a1017a 0x3f400d829d046e 0x1f7a05ec0830062 0x266207ec7d30bb6) (w 0x3a407e8213005e 0x20c05e8031053a 0x165477e8b0c825b 0xa7411a82370182)) (q (w 0x59e018801b1276 0x18ea05ec0bd025a 0x3732096c16d0106 0x29446141d380e6) (w 0x162400941dd8f86 0x836604813a8413 0x88443785e90515 0x1fec2ed88108423))) (q (q (w 0x76c7ae863c848f 0xd6463e897f00ee 0x6c4a0816d048e 0x2a7431c425b8062) (w 0x134c018801b1282 0x2c5412d85671b5e 0x5b432f820b017a 0x6c4a08a7512be)) (q (w 0x96e01880e9005e 0xc400d86f11281 0xaac12d80128557 0xa7407e8a7512be) (w 0x96e01880e9015a 0x197c12d80bd1b59 0xbbc27c42ab8972 0x28640b4863a8567))))) (q (q (q (q (w 0xc4c7798a1b05b2 0x2f401780830566 0x149428a8247015a 0x17741ac852b04b6) (w 0x82c07482ab12be 0xbf41aa42ab8062 0x17741ac8083147e 0x128c4af852b09ba)) (q (w 0x196445e86db09ee 0xa7407e82210516 0x82c00d80e91282 0xaac00984af0062) (w 0x2b4017825b0a2a 0xa746ea87ce84b7 0xc440287f70ede 0xbb6193863c8557))) (q (q (w 0xaac47289e90209 0x10ec22a84630b9e 0xc4150820b04b6 0x5b413a87d6820b) (w 0xc4c15986d706b2 0x1f643d987d10106 0x9cc01780310036 0xc4150829d005e)) (q (w 0x9ce08285d10a2a 0x260c3e180a700c5 0x29e018801b02da 0x29c41b8e0b0fad) (w 0x16241c882ed03b6 0x3a405e802f1366 0x172c0418a750cbe 0xc414e82a104e6)))) (q (q (q (w 0x2ac3ec40a7820a 0x76c4c1819d029e 0x20c05389f905da 0x6c13985cb14ea) (w 0xa7412d8029005e 0x25aa053c0310542 0x382055cb2b14a2 0x321c0cf82690056)) (q (w 0x2ac26e87df0e9a 0x4fc30a86091e46 0x82c01480e902da 0x1d9a015c1690062) (w 0xac031872d03a6 0x55415a80830c76 0x29c475805b02a6 0x6c14e82a1020a))) (q (q (w 0x96c014802f0062 0xa422a88ea8057 0x7dc14e81de80c7 0xc400d87c50e5a) (w 0x1f4a053c02b039a 0x1dca055c7db0bbe 0x5ba070c77b0bbe 0x4161a984f90a7a)) (q (w 0xe44250856f0411 0x101c2e68498829f 0x5be2ea81531b66 0x271c60a833f1565) (w 0x41c11081a90026 0x94147828b01f6 0x5bc0c380ab01c2 0xbc00d828319e2)))))))) (q (q (q (q (q (q (q (w 0xa8414e85d50056 0x10d4777419f8062 0x22344f380fb020e 0x4d40f583ff091e) (w 0x3bb4025812b1a12 0x1754015819f1276 0x4d601882a1053a 0x342477781eb1e41)) (q (w 0x12c0958153156e 0xac018893b1dda 0x248c1148122833f 0xa2c11080130353) (w 0x61c05580e1004a 0x4d40cf828302de 0xac05e802f0036 0x9601882a1053a))) (q (q (w 0x4c1108d990515 0x38414081a9026b 0xbc00d81870156 0xa8414e802b017a) (w 0x746da416f8062 0x76c0eb816903d6 0xa2c1108caa803b 0x4c018801b051e)) (q (w 0xdac0a888c6833f 0x2e543978bff0fa2 0x1f6c3e789dd1422 0x18e446788f7033e) (w 0x4c2e6801d0c6e 0x6a42e083e30806 0x2f4017828117be 0xa8414e85d50056)))) (q (q (q (w 0x3c0200ec16f0062 0x76c0eb8eff03ee 0xac01780310036 0x73400e853482a3) (w 0xac743401d8056 0x154200ec01d09c2 0xbc018815503a6 0x22d20b7c02b1276)) (q (w 0x41c777845500c6 0x27c20cfc93b01f6 0x201c3ae812f0876 0x15440fb87931062) (w 0x183c49d80250baa 0x5ac77689e70cb6 0xa3c32c88e903b6 0xa84095816f033e))) (q (q (w 0xbc018829d0096 0x96015801d043a 0x10bc24c83c30241 0xc4c777845500c6) (w 0x1b6c0128105061a 0x67c1478659117a 0x12c095847302de 0xa8400e893b1dda)) (q (w 0xac0178031053a 0x5f200ec0830baa 0x9603987370bbe 0x1a7412f858b01ad) (w 0x13dc15e853901da 0x18dc25989b909f6 0x167c44b84a3018a 0x208c2ef8838818b))))) (q (q (q (q (w 0xa400e85d681af 0x2f9c6ed8252820b 0x29a097c02902aa 0x61c3b3812f024e) (w 0xa84015801b0f72 0x165477e40a78062 0x3584264416b9246 0x5be110801d09c2)) (q (w 0x13dc0f78263083d 0x128c06280ed09f6 0x201c39f816f01ae 0xac01787931062) (w 0x35a076c0ad0b3e 0x177c42580c502de 0xac01781cd01da 0x940a840ed815a))) (q (q (w 0x102415440258056 0x2740128abb09c2 0x23a436d85f501da 0x88414586590cae) (w 0x4c25781050156 0xac05e802f02d6 0x29c018829d003a 0x3840b58134804b)) (q (w 0xac05e802f0156 0x29c01882a1053a 0x3142a08210813b 0x20143e7880102da) (w 0x4bc015802f1012 0x940538031053a 0x8ec097402f813a 0xc42b484af005e)))) (q (q (q (w 0x9604e8025003a 0xc4012816b0025 0x36c49d4025817a 0x76012802b003a) (w 0x1fdc171839d0725 0x2004031822102da 0x2fec2c4852f0026 0x740e687cf046a)) (q (w 0x3400582c70592 0xc400d87b9058a 0x1c7a012c031053a 0x13f42e88be7091e) (w 0x6c213859501b6 0x66a015c0290062 0xec40d080830d66 0xac00983e313ba))) (q (q (w 0x2f9c018812f003a 0xc442f80250052 0x324c4468bcc805f 0x115455b812f0932) (w 0xbc23780310056 0x961008025003a 0x3482015cabf0039 0xbe018801b17fe)) (q (w 0x27624885cd13c9 0x20e439d896b1689 0x12b4288830d1e4a 0x6ba053c01d0ad2) (w 0x4c11080a70342 0xbe041802f158a 0x27941f18c2b01e9 0x13fc2e584271786)))))) (q (q (q (q (q (w 0x53400d802f1d12 0xc7c00e80830e46 0x2a1c015809d056a 0x175c012803102aa) (w 0xc3470085488057 0x2d1460e83490896 0x26840d08101003a 0x1f043d9872d03ee)) (q (w 0xd7a017c0310036 0xba053c5950b6a 0x2afc3e0402f8972 0x23a445e80a7005e) (w 0x1ecc5b4861712ea 0x1f143b38a010e46 0x73400d802b0f72 0xc40a68155003a))) (q (q (w 0x960148025150e 0x2d42015c5d90eb9 0xa9c404402f8722 0x29e27788110bb2) (w 0x2f600e8029157d 0x12fa015c02b0ec1 0x188c4b184a70a82 0x68c10f85ed00fa)) (q (w 0x5b400e84ef0356 0x211c40788350442 0x233c4e98269051e 0x290430986151dce) (w 0x5b4490821502c2 0x67c05e8ef5043a 0x4ac018829d0096 0x211a062c0250d46)))) (q (q (q (w 0x4fc0fb86150d86 0x5542a880731146 0x87477a816d018a 0x1ce05e80250062) (w 0x29e4242829d180d 0x314039802a818b 0xc401280a7017a 0x350a012c01d039a)) (q (w 0x564344819f1126 0x162c610804b0542 0xb641f185b5053a 0x126c4fb84991926) (w 0x1dc0148153072e 0x4e4018830f0aa2 0x11cc00e80a7004a 0x740148abf1dea))) (q (q (w 0x941058d088057 0x54c2d4802b0062 0x3162012c031004a 0x22dc009402b85fe) (w 0x1b2c76580e080e7 0x134c0b684bf0542 0x109c09180d70942 0x6c0c3801d1b4a)) (q (w 0x2abc018829d0156 0x382053c025150e 0xa740558a410542 0x17e40188025150e) (w 0x4c110824f0ca2 0x61c14e80ab014e 0xc400d8025150e 0x61c06b816d014f))))) (q (q (q (q (w 0xc40128a870036 0xae26f802a817b 0x13840158e850b81 0x124053816917be) (w 0xc455780bd157e 0xae012801d039a 0x24ec00e82910061 0x2db2053c0250056)) (q (w 0x740e68031053a 0x2f6012802b1276 0x3163b985db0efd 0x2b1a06bc02b004a) (w 0x10ec1708ef3020e 0x82c39180fd048e 0x1b2435286cb0bf6 0x14a451684d3097e))) (q (q (w 0x5b449d801d0a3e 0x2f4250801b1282 0xa8406b80a712be 0x35e01880250056) (w 0x2f9403b8e270a1d 0x269c2cc8c7d12fe 0x12fc365863f01ae 0xc845168b9b09a6)) (q (w 0x147c29482470416 0x257c0b6893b003a 0x6c012802b1282 0x2f425684a10062) (w 0xa46b2401d814e 0x3cba012c01d0082 0x1eec3b887d1033a 0x3142015c0310036)))) (q (q (q (w 0x104298893b1942 0x7544bf4077803a 0xa4415c895f0126 0x1dc49d8da91b1e) (w 0xc400e8041053a 0x1de00e80410622 0x2ac1508d9701c1 0xc40748029053a)) (q (w 0x4c0d0866c8127 0x24c32d89b5051e 0x61c05580e10202 0x3a41408c470052) (w 0xa74150801b00ee 0x7402085310062 0xc400e804103fa 0xc400e8ea880ef))) (q (q (w 0x346c4be802a8127 0xae018829d0542 0x80c1c88d690725 0x25ac1e28a0505c6) (w 0xc740e1820d01f6 0xa741508bc317c2 0x274299815500ee 0x1040498c630052)) (q (w 0xa0406d831f003a 0x165400982210062 0x162c2ca80130056 0xd0c68d820c8057) (w 0x1dc57282a10026 0xac04e85d101d2 0xc4014809318c6 0x4a46d3816a8057))))))) (q (q (q (q (q (q (w 0xa7400d82810056 0x1542015c0770062 0x14b404ecef511f2 0x74020820303ca) (w 0x4ea053c0090386 0x124c5ec8d1b1e5a 0x1594627806f06b2 0x1dc1508f2903ca)) (q (w 0xae404e852d058e 0x32a41c8853f0126 0x10401580310052 0x346c50f40bd803a) (w 0x1594627849317b2 0x14b405e81910342 0x1dc14e82a1013a 0xb1c0148ca90056))) (q (q (w 0x10415c853f0722 0x2760188093003a 0x312c05ec5cd13e1 0xa414e801b046a) (w 0x7402082b5058e 0x2a2c09080a70062 0x27415a8d8f18e2 0xa7415082c70722)) (q (w 0x24c0158d0900ee 0xa400e80411952 0x48405e409d8062 0x363c5458bf10b02) (w 0xa74150801b056a 0x740208ca90cbe 0x29e03b80310052 0x233c14682130b11)))) (q (q (q (w 0x4ac080813b0c26 0xa4654865f0542 0x104015809d00ee 0x248205ec031003a) (w 0x161c0b48d1b0426 0x124c2e58cbf037a 0x14b40c885650ac2 0x27405382b9017a)) (q (w 0xa741508ca90cbe 0xac684802900ee 0x24c018801d0082 0x4ac080820c813b) (w 0xc401582a1004a 0x2482015c09d0026 0x14b465f822102d2 0x1dc018829d1276))) (q (q (w 0xac00e80410126 0x16ac080877e813b 0xc4150888310de 0x9042f980e4814f) (w 0x69c1dd84b70b4a 0xa2c2bb857302be 0x128c05386590df2 0xe4421b8ef2814f)) (q (w 0x13d42bb830d0836 0x29c05a86df0dfa 0x884251809d01f6 0x5a42e78515015a) (w 0x158465f817b12be 0xa7449d852d0322 0x10404980770062 0x31204ec02b003a))))) (q (q (q (q (w 0xc4150802b0202 0xba441a821e814f 0x69c1ee83e10b5a 0xa3c16083910362) (w 0x233c4dc88f70b0e 0x3b9c30986150426 0x4c053813b1242 0x329c0bd895f013a)) (q (w 0x14542e58cbf02d2 0x24ec29681910ac2 0xc414e801d0082 0x1dc01580ad0126) (w 0x5ac10680128127 0x24c074807702ce 0x13ea04ec0310056 0x272053c1b1062e))) (q (q (w 0x24c07480e10202 0xae01882a10056 0x6c4a080e9030d 0x9601280938062) (w 0x2ea445e8f310f81 0x288409d81a10c2e 0x874097872d0202 0x7f404980250f8a)) (q (w 0x6c01587b90ece 0xc4150801d0082 0x1f6c79887d6804b 0x7f463181550e5e) (w 0x3a4055801d0082 0x22f4018829d004a 0x14cc6b3402b8c2e 0xc414e81fd00ee)))) (q (q (q (w 0x2c3a049c01d0082 0x55439780930056 0x7402081fd18c6 0xa7401280e90156) (w 0x23cc09f402b8062 0x9a465f807502d2 0x234684872f0e9a 0x3f43ef852d1b1e)) (q (w 0x1ecc0fe802b0096 0x6c14e8077004a 0x76018801d0082 0x2a02012c5830025) (w 0x22f402b402b803a 0xdac09f861712ea 0x7ac03782d1108e 0xc600e80850e86))) (q (q (w 0x78c0f581fd1531 0x240c587404b803a 0x5a40c589610e86 0x84c4fa87c90096) (w 0xd74151404b8532 0x2aac4b7805786c6 0x1e5c41a881f0e3a 0x1de00e82e31086)) (q (w 0x21401b83e306ed 0x2bac3a18a310ec2 0x1fcc415891d06ce 0xa74584805d156a) (w 0xb8c03b83d1053e 0xa64119883d01b2 0x175401e800313ea 0x14b44238531130a)))))) (q (q (q (q (q (w 0x25ba025c01d0096 0x17600e8179191e 0x30e40438857108d 0x22b203bc1eb03c2) (w 0x204414c804b00ba 0x60c03b88648097 0x8e400e801b0fe6 0x20f202ec0050096)) (q (w 0x25ec0258013159e 0x1de00e821311c6 0x15e40f480910111 0x29ec12f816907c6) (w 0x20ac171824b110a 0x207c62285d508de 0x4c41e884300ee 0x20445f682130096))) (q (q (w 0x8b43e480b30182 0x174c329805d0e0e 0x1bc6184077803a 0x1dc49a830d1362) (w 0x12b441e889d118a 0x2dca03bc01d0096 0x7241d1863100fe 0xc4c5a5857709ea)) (q (w 0x5dc67b88430946 0x25ec36d829f0efe 0x203c40f88e3146a 0xf425681cd050e) (w 0x20f4009821317ea 0xf600e80770096 0x20ac0658ba700a9 0x6c3f9815702ee)))) (q (q (q (w 0x25ec2bb8391003a 0x352442184a311c6 0x17403b8bf5007a 0x12b4009883d0426) (w 0xf614c801d0096 0x80c00f8bf70471 0x310c4d882990112 0x5ec0cb8a890a62)) (q (w 0x6e401e8ba903fe 0x7c0188bf4803f 0x2ea40bd81971512 0x7e0dc803d1362) (w 0x37a2018c01d12d9 0x8cc009404b803a 0x7443287ee80ab 0x1de00e8a5680bb))) (q (q (w 0x2161428ca10b89 0x291a046c01d12dd 0x17544a74091803a 0x27600e8c248127) (w 0x7444840ab8082 0x2ce00e889c815b 0x35d205ac01d14c1 0x21a439740bd803a)) (q (w 0xc52062c0b50e6a 0x22ac3f740cb8216 0x884130844281af 0x38613c839481b3) (w 0x4a072c5850025 0x22b400940e98952 0x3d62b484ae81db 0xac207ec57b0025))))) (q (q (q (q (w 0x15a411c4105803a 0x48600e8480820f 0x4a094c01d08f9 0xe9c009412b8b2a) (w 0x4d61d58012825f 0x15120a8c01d0a95 0x8bc0094159803a 0x5862b4823682bf)) (q (w 0xab20b3c2310025 0x742a6416b803a 0x5f62b484ac82df 0x4a0c3c01d10fd) (w 0x7445041919412 0x67e56280128337 0x29ea0d1c01d1529 0x2a2c00941a9803a))) (q (q (w 0x6be2b489b28357 0x17f20d8c01d1555 0x7443e41bd803a 0x75600e85d283a7) (w 0x29b20ebc01d11c5 0x7451a41db803a 0x78e00e8a1483bf 0x2f0a0f4c56917c1)) (q (w 0x7442841ef8ad2 0x7f62b48b9083ef 0x4a100c7ab0025 0x74135420b9606) (w 0x85600e89908423 0x2fd210ec01d1101 0x7444242298ad2 0x8be00e8bd0845b)))) (q (q (q (w 0x4a118c01d1845 0x7456542339246 0x48e0918012846f 0x35f211cc01d14b5) (w 0x357c00942478ad2 0x96e00e8dd084a7 0x29f2131c01d1805 0x742d8426b803a)) (q (w 0x9d600e8e0484e7 0x375a140c01d0821 0x7402842838ad2 0xa16538801280a3) (w 0x2a5a146c5690685 0x15a455e428f8ad2 0xa8e00e89068523 0x1072153cbf10025))) (q (q (w 0x741b642a98ad2 0xab600e8afc8557 0x36d2158c01d0ce9 0x15a41e242b38ad2) (w 0xaf62b48554856b 0x4a160c01d1651 0x2c3400942d19c36 0xba6499801285c3)) (q (w 0xfc2176c01d08f1 0x746e742ef803a 0xbf600e8e2a85eb 0x27fa17fc01d0e39) (w 0x744c74303803a 0xc3e2b489d6860b 0x4a188c5690c5d 0x221c00943159392))))))))) (q (q (q (q (q (q (q (q (w 0xc7e2b48bbe863b 0x1012190c569142d 0x141c00943278ad2 0xcce00e8d0e865f) (w 0x4a19ac569071d 0x121400943398e3e 0xd0e00e8b3a867f 0x2a4a030c01d00c1)) (q (w 0x745a04345803a 0x39e00e80e6868f 0x17a029c01d00a5 0x746ef405f803a) (w 0xd5600e8e568693 0x3ca1afc01d18f5 0x15a408140f38ad2 0xdb62b486808207))) (q (q (w 0xaba08ac1150025 0x8c00942af803a 0x8e00e80428027 0x276a00ec01d00b1) (w 0x38d43984043909e 0xdc60a1895a80b3 0xdd63f58a450fc9 0x353a132c2650615)) (q (w 0x3d461d43778a66 0x128c6aa41bb8376 0x8b43eb437983be 0x1354437437b8fb2) (w 0xe0634b80b286fb 0x1f4a1c1c43b030d 0x1ef21c4c7db1636 0xd121c5c7c51636)))) (q (q (q (w 0xf8c0c343458442 0x1efc5398a06871f 0x48422487b70f06 0x288c1e181e88727) (w 0x224c34b839283d3 0x1d9c3e481d50166 0x2945ce439387c6 0xa344e98a130f82)) (q (w 0x1f143df81e903ae 0x14a431243958b3e 0x1b441ca439794de 0x1edc3df83610cde) (w 0xe4c1cb84470892 0xf8c09083590f8a 0x10ec3b384410f76 0xac3e043958f72))) (q (q (w 0xe542ea85530737 0x1f141c9839701ea 0x4841ac843b0f72 0xe4e1f1899307c6) (w 0xe3c1c981bd0d61 0xc6c22e81ee871f 0x14541a1431b85ae 0xe4e5cb80b28687)) (q (w 0xe5e1f183958f76 0x3d241468a390e95 0xa43dc87c903fa 0xe5c1c787bd08aa) (w 0xa7452087b2873f 0x2cc1cf85f90f6a 0x4c4032439f8ece 0xb7426383dd0566))))) (q (q (q (q (w 0x1a5c31f82db05ca 0x2cc0ea81a90f82 0x1f0c07a802b0b72 0xca4146831b0ba2) (w 0xe5c22a839f13ba 0x1efc1c787bd0052 0x4c61f187b90f06 0x3614146c0fb00ed)) (q (w 0x277422983dd0722 0x1a5c5ca87bb0f72 0x10ca16ec3e30166 0x2e541c887bb051a) (w 0xf8c0598697085a 0x1f243a5802908d6 0x1eea16ec13105ba 0x14041ac88c518aa))) (q (q (w 0x23b405982470f86 0x101c0a383270272 0x4c43dc802905ba 0xe3e14f813085bb) (w 0x33e06781331b15 0x1d9403480951e95 0x33c0784095806e 0x392067c0691472)) (q (w 0x153c0b540f18426 0x21a43d9829b0f6a 0xe7e0a584648267 0x153c0b586631181) (w 0x6ac150820b0f6a 0x32241c38c690f8a 0xb740a580ef1ab6 0x82e3dc8029073e)))) (q (q (q (w 0x17e40de86610265 0x126c22b87bb0166 0x1ee46ad80ef0416 0x1cb2099c14b0052) (w 0x1f9a099c133016a 0x61a105c9130616 0x1f846c0438787da 0x18742f987010da6)) (q (w 0xe9e18583a384c2 0x13ac25d82b30fd5 0x18fc46284d30086 0x34ec0ea80b3015a) (w 0x1cc41b5879d0a6e 0x3c62c580f08087 0x87211ac1350469 0xb743de83e306b2))) (q (q (w 0xdae1f1839a8567 0x83c12f82c10f69 0xdac5178cc703d6 0x1ee415982d9079a) (w 0xda439683670f8a 0xb743de83e3043a 0x7ac58587b4841f 0x19842958a2f1732)) (q (w 0x83c184839b037a 0xd9c1b487c50e5a 0x1ef41f1821d0566 0x1894147420f85ba) (w 0x8741ac81870876 0x1ef458d87c50a56 0x7a2147c3e305ba 0xb6426d840d044e)))))) (q (q (q (q (q (w 0xa3c1078bb3076a 0x1eec3dc87b70f7e 0xcc421d8131024e 0x1cb458d87c5030e) (w 0x1ef41f1821d06d2 0xd8410e41e985ba 0xb743de83e303d2 0xe6c3dc841314de)) (q (w 0xf8c1cb8b1b0f8a 0x1f020f4c2dd0f7a 0x192c186825b051e 0x1eec18d81ef0f86) (w 0xf8c7af838f0726 0x1e6416b82d305ba 0x83e0f4813108da 0xcc08b81191209))) (q (q (w 0x1cb4103814301d6 0x10ec58d83690f8a 0xf8c10e8359030e 0xb4c205820f0262) (w 0xb743de81e905ae 0x13aa019c3e3072a 0x6ec00740eb85b6 0xf8c1c9411792a6)) (q (w 0x1f4c73e83888233 0x6ee56080208263 0x1ef43a583ef0715 0x83e133816a83d3) (w 0x562147c6dd0081 0xf8c55142b386b2 0x99c1f6854285bb 0xc6e1f181a88613)))) (q (q (q (w 0x496092845711d5 0xd21b0c0630271 0x11bc59140358296 0xe061c083dc86d7) (w 0xe3e3f384770fe5 0xd9212bc25f04ad 0x234037829b012e 0x84c11087d30bca)) (q (w 0x39540ea80e71126 0x1ef413f81990326 0x364401240978036 0x261438582131046) (w 0x31c40eb80e70a66 0x97c13f8097053a 0x3954415801b104e 0xa7463840979d7a))) (q (q (w 0x25c29682050572 0x1dcc0a48364812f 0x2cc03b85f90202 0x25e04b829d0fa6) (w 0xedc054868d0749 0x1fc171802b0362 0x2a60468077007e 0x6c2073c3e30671)) (q (w 0x165a0a4c2bf0576 0x2c7c09f419988b2 0x4163348893020a 0x6044d7811b001d) (w 0x29520c1c1831a92 0x278c17a42b98a5e 0x266c39d42bb89de 0x93401f8250857f))))) (q (q (q (q (w 0x194c09d813f049e 0x3182128c1491126 0xa423843658baa 0xe5e65f8040872b) (w 0x502100c20105a1 0x341c3c74141854a 0x212152c15d02c6 0x2162ea813f00de)) (q (w 0x11cc02481d51126 0x224c273439b87c6 0x2c3c39743a583aa 0x75444983a51482) (w 0x4861f78120874b 0x11d405b82f30039 0x52458943ab8292 0x4fc03789b0875b))) (q (q (w 0x73e0e78b68875f 0x2cc02e8a1f0bf2 0x5aa02ec77b0fb6 0xec633485fb169e) (w 0xece1468e7b0609 0x1c60a4807106dd 0xdc04f819301f1 0x334038873f0286)) (q (w 0xf940378bb508be 0x23403b85f906b2 0x1e4c0598237030e 0x2b543ed843b1062) (w 0x28142198827001a 0x209c1d98135051a 0x1c609a828d02ae 0x209c04fc28d0609)))) (q (q (q (w 0x2ed403b40f99db2 0x10cc07c84570287 0x1c60388135051a 0x140768a2b0411) (w 0x4d421c8071001a 0x246228009051a 0x20fa038c135051a 0x10dc186850905ea)) (q (w 0x39425081a10b9a 0x14076820900aa 0x4d41468009001a 0x209c181884681cb) (w 0x10207cc43b08de 0x4d403941938d36 0x2e8419485be86df 0xc3419284fb09ea))) (q (q (w 0x2cc34b80a30012 0xece0a481df0db6 0x3b641d980f9086d 0x11bc146883f06de) (w 0x1ac425080e50fb6 0x1c409a8209037a 0x209c167884681f3 0x1cc167c0b30d2e)) (q (w 0x82407c80e91072 0x1ce038846f026a 0x5a461d80a91071 0x1e4c0eb85f5049e) (w 0x175420980fd0292 0x1f14002821300e2 0x20e207cc07302ce 0xf8c1b7c02b09c2))))))) (q (q (q (q (q (q (w 0x66c12f85c30b82 0x59c3e2821301f2 0x3b7c3bd40f980e6 0x1d7415b8a41044e) (w 0x2cc0d1819b0bf2 0x59c07c88470f8a 0x1f6c03880730426 0xa740b0407181ca)) (q (w 0x66c1228071056e 0xf8c1b780738426 0x66c12f85c30b82 0x872039c21300e6) (w 0x2714072c1a9069a 0x89a07cc827011a 0x1f140b3c0f91a26 0x345f6846f00e6))) (q (q (w 0x1dea039c0050012 0x76c4678ecd1dc6 0x1f6c0608213051a 0xece57f877a86df) (w 0x3bea0b0c16100e1 0x3aca1dbc827138a 0x10cc21d83b708ae 0x2aa1dbc5f90036)) (q (w 0x2462283b9988e 0x1ce039828d0182 0x18412f85c1056d 0x3e411384c11aee) (w 0x11bc413829d0fde 0x26340478262844f 0x23e0a481df11d2 0x33941f283290ced)))) (q (q (q (w 0x1fc0728001064a 0x4fc09d8275086e 0x11bc11388270b9a 0x274020855d188a) (w 0x28c00480b30bf2 0xa1c20988310f26 0x26fa113c149051a 0x1bc39f853302f6)) (q (w 0x2740468b0f0082 0xf8420b80b30bf2 0x2cc34b82270722 0x1d407b873e844f) (w 0x10cc04e8041011a 0x30403982930b9a 0x59a039c28d044e 0x240068bed08de))) (q (q (w 0xdbc0398161000a 0x128c41f40f780e6 0x1ac41c883b682c3 0x59e0de83330166) (w 0x50c19980cd19ad 0x3dc0388073051a 0x1c4146816701a6 0x51c123422780e6)) (q (w 0x3412c82638286 0x34c07b807300e2 0xca62f7878084eb 0x220c086807f0ade) (w 0x2340d883f307ea 0x105c01581df00ee 0x52441887931072 0x242c05d81568667))))) (q (q (q (q (w 0x1d7404e80410666 0x28c2c5822704ea 0x1c403987db051a 0x15ac19440bb81ee) (w 0xfd4441810d00fe 0x2340d8816707e6 0xccc01581df00ee 0x1e4c0518839082e)) (q (w 0x1cc3ed828d1062 0x32a40a4875d00e2 0x98a0b3c09d0082 0x89e0398071001a) (w 0x89a04ac095019d 0x2ee05d8167088a 0x4dc04a834100d5 0x34066814708ae))) (q (q (w 0xecc22b86270012 0x1ae03987db051a 0x211c58780ef0e7d 0x88405981a30bf2) (w 0x1d448a40958f8a 0x5340a587ef0e7e 0x50c3e28221012a 0x1f14110806b0eba)) (q (w 0x1cc3ed800d0176 0x2eac11b406b80e2 0x22ec0ba835b05c6 0x3942f785f10c56) (w 0x1dc046810d00fe 0x52405988c5013a 0x17d405dc24f012b 0x20c43c980a303ae)))) (q (q (q (w 0x1f6c110806b104e 0x280a067c07100e6 0x10404c803704f2 0x14201bc01b01a6) (w 0xdc209bc90b04b2 0xdc16c809900d2 0x30c09b83a90082 0x34c0ea8143019a)) (q (w 0x3e406787c50036 0x34002806b104e 0xde07b8073051a 0x97c13e8f47108d) (w 0x3400d84f10fde 0x11bc07c80f70012 0x88405d4009806e 0x75c2fa80090f8a))) (q (q (w 0x28c01b846f104e 0x1cc3ed88310f26 0x1054551400980e2 0x2cc462869706a2) (w 0x1fba01bc839082e 0x1f6a034c29b04ca 0x206c034806b84d6 0x2d439f40698012)) (q (w 0x1a43ae8d5b00e3 0xcbc2eb4069801a 0x1f14004881b00d6 0x22e403b406980d2) (w 0x2d6107884680d7 0x464004839500d1 0xe7a034c0091036 0x1c400680690052)))))) (q (q (q (q (q (w 0x1a4722807680d3 0x5244c440698012 0x2ee0a485ee80e3 0x2eda061c1490be1) (w 0x5245d940cd8292 0x3de0a4866e819f 0x19da07cc149122d 0x52430f41198292)) (q (w 0x59e0a485e6826f 0x19f20d1c1490bd5 0x52439042278292 0x98e0a4863084b3) (w 0x339213ac14917f9 0x52410f429b8292 0xca60a48d56843f 0x393a197c1490a35))) (q (q (w 0x52411543338292 0x60a480008457 0x2262140c1490501 0x52445d43418292) (w 0x14e0a4805286df 0x2da011c1490045 0x52405440b78292 0x52615b830a8153)) (q (w 0x3c60e980f10335 0x23b2040c0290101 0xa44fb41d38052 0x16e031805a856f) (w 0x91a195c0290655 0xf94067424780c6 0x8dc5668bab07d6 0x6f435881df117a)))) (q (q (q (w 0xe560e4826286e3 0xece1898b4b09ea 0x2d421dbc0fb0121 0xd1c0cd80b30ada) (w 0xcc457c419b84d2 0x61c01f801705e2 0x1ac409f813b0242 0x1a5c1ee85f9037a)) (q (w 0x39404641218166 0x1fbc798873081cb 0x9ac40f42f18fd6 0xeee0888090868f) (w 0x2043c087060d 0x605f82e314c6 0x90a02ecbb500b9 0x9b42c780c70432))) (q (q (w 0x18a40d181370c02 0x277c3f640c782e6 0x5ce1db89c6826f 0xae411d85330381) (w 0x68e00782c30ce6 0x19cc16382930411 0x8c1bc41c1801e 0x1adc0d0812c8433)) (q (w 0x1ba2096c0410346 0x6c46d85291e06 0xc4c0b987f68477 0x8ec38684a309f6) (w 0x77c36d88e90baa 0x10409687b90d6e 0x68400781a30382 0x10ec52788dc825b))))) (q (q (q (q (w 0xc4c3fb88eb00c6 0x128c05982f50d6a 0x604296870d0dd2 0x3c0d081c1025a) (w 0x4b62ea81a30d6e 0x6fc09685310385 0x2fec0e2412d825a 0xb8c1f7894682e7)) (q (w 0x6fe46e80490ea2 0xe7405982e30369 0x6fc23788d9036b 0x4b42eb81a30d6e) (w 0xa8a0dfc0410106 0x5cc18a89050342 0x19cc00782c5025a 0x1040d186b7037e))) (q (q (w 0x287a096c0410106 0x6e40b9c8df0222 0x77c36d8a45100a 0x1adc096800f0342) (w 0x5ca0dfc8d90346 0x6fc46c81a10382 0x11bc1468c4482e7 0xd2c12d41bf858e)) (q (w 0x10dc21d82370152 0x6fc46e807701f6 0x104c16282c70d56 0x5cc0c0870d0342) (w 0x3c0d186b7025a 0xdbc1ad8236825b 0x3ec21b802b0876 0x2a453180c300ee)))) (q (q (q (w 0xb1416386af0d56 0x5cc03d807f0826 0xb8c0598697001e 0x271a0d1c1a30d6e) (w 0x68c3fd846f024a 0x4960078173025a 0x4b647584611b0d 0x2cc2fc8125027d)) (q (w 0x5ce1718238824b 0x8da0d1cf150f89 0x23141ad8353065a 0x8442c941bf8166) (w 0x1fc17383568383 0x1f9408887ca8387 0xbcc0b380b6838b 0x10641a88353002e))) (q (q (w 0x93a085cb550216 0x194c11085bb1be6 0x83c3f7421183aa 0x7860f080408477) (w 0x62e0c58197099d 0x51413f8ebd0155 0x51417e8778828b 0x9620a2c29d0fb2)) (q (w 0x4840d4419780fe 0x11cc4178791192a 0x8b2090c1450eb6 0xbd200bc015002e) (w 0x116a022c045008e 0x1040378ca5031a 0x175404e808d00c2 0xd9470182d8828b)))))))) (q (q (q (q (q (q (w 0xfd41a342438db2 0x516014814484b3 0x9fe3c580a9102d 0x37ec1278213029d) (w 0x394415414f82da 0x3d240dd8c3e8573 0x51400d81a90572 0x66c07287bc85b3)) (q (w 0x66e0a282d90572 0x1dca15cc0a91079 0xbc07842f388c2 0x514072402f8166) (w 0x20ac134802e81e3 0x66c0a280f10f7a 0x1da017c02905b2 0x66e09987bb044a))) (q (q (w 0xbc01480f10ea9 0x1d747988758805f 0x39441140f18e4e 0x7ac51742258056) (w 0xb6c0c9426986b2 0xbc0a281a9013a 0xbc0a28224805f 0x484412402f8052)) (q (w 0x24c4b8800e8243 0x4fc082806f04be 0x45a049c02f0baa 0x252c0c48bf701a6) (w 0x4fc082806f04be 0x6ec0c2802f0baa 0xdda082c02f0092 0x3b741d780f502f6)))) (q (q (q (w 0x17541f687f30422 0x414487813f00de 0x12405985f903aa 0x19ac1604117805e) (w 0x194c2ea89130fce 0x2cc2fc813f03aa 0x4144878117028b 0x45e05985f903aa)) (q (w 0x1844330891302d5 0x4140ea4185875e 0x1ef2082c0b30bf2 0x4140728145828a) (w 0x2ec3154105822e 0xf8c5bc40bb82ea 0x204a08bc02f020a 0xb6c34d417590da))) (q (q (w 0xbc02481a90313 0x3432082c117020a 0x9e46a5411781b2 0x22520bbc177005e) (w 0x60c6898cf50112 0xbc2ea81770372 0x80c18f40899a92 0x6e449a842b1362)) (q (w 0x6ee0698d128327 0x144a101c02f001e 0xb6600682c5024a 0xbc2ea81030406) (w 0x243c01542039a92 0x323c1f68224865b 0xd2e0828347811a 0x1243e980890325))))) (q (q (q (q (w 0x512044c471005e 0x12404482870406 0xd2c238817d005e 0x3abc0154089820a) (w 0xba0c9c7d70fbe 0x175408182d901c2 0x1f02070cd49005e 0xc1c0b48927065a)) (q (w 0x2340ea806f0ca6 0x64c082802f0092 0x11c4044871101c2 0xbc024810502fa) (w 0x10ac675830081c3 0x60449a81831a26 0x1240c98d49005e 0x60e238817d005e))) (q (q (w 0xfb4037867f00e5 0x10ac00f89b1063e 0x64c0dc8935061a 0x11c40be802f0092) (w 0x41404480e10306 0x1f9c0c287d2803f 0xbc0248183003e 0x89a00fc089020a)) (q (w 0x293c1b382e31756 0xfb476c883d0113 0x2600486e88307 0x231415281831635) (w 0x75c4e980b30d2e 0x11c40048413030b 0x240dd88dc8013 0x11c46a484ef0206)))) (q (q (q (w 0x26017804902fa 0x6140c1802b1071 0x2cc34b88c5054a 0x514081c1d713a6) (w 0xa1c0de86b10012 0x13bc08280e1003e 0x1cea004c4710826 0x1404741401f961e)) (q (w 0x1ce404a40e18e5a 0x7c0708927015e 0x231432989d3054a 0x7540eb81090bf2) (w 0x4fa00fc0770166 0x17543f587c10422 0xba057c0b30bf2 0x1c16c40e19e36))) (q (q (w 0x148407041838baa 0x1246a481830012 0x4140be8471005e 0xbc13e828281c3) (w 0xf941f583da830b 0x21ec1718a4f06ce 0x1f6c3eb87d50712 0x92c06c85ba8327)) (q (w 0x1fbc41881a30f8a 0x73405782a50112 0x6f4358802f0092 0x233c0598697118a) (w 0x274c0ea865303b6 0x13bc0c9810503ae 0x23140de86b10826 0x2407081850166)))))) (q (q (q (w 0xbc024810508e2 0x36608b85ba815f 0x1f9c41087d30f7a 0x75432981db119e) (w 0x13bc0e68185015e 0x2be01780490012 0x10a456a8a850485 0x240c180af0372)) (q (w 0x1242ea84711a92 0x26082817d005e 0x2be01781770091 0x1c1c0db811d0079) (w 0x38413e89aa81c3 0x354112847107da 0xbc0248d1301a6 0x12406a8092822f))) (q (w 0x12468987fb005e 0xb8c1164093805e 0x7542fc809302d2 0x1f9c41288230166) (w 0x2408280af022e 0x127 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846785747288804535275905835023),(4,1058469072701227123),(9,1058472917166243954),(11,517972787932028935),(13,1581239),(14,58829979648070),(15,8486322008211130687547),(16,127005874454574),(17,19109863487005265641663488428377161762),(18,134155586650226),(19,7505387883296789250697935456788507),(20,1843423),(21,843864),(22,58827831918639),(23,1826968),(24,213006),(25,119309226369078),(26,8302034752697594519697),(27,72544035183605948539928656),(28,12885286938),(29,702645112874147868),(30,74961887160650264221007992),(32,1425454),(33,4016392523092514450817533532962830),(34,58830448975883),(36,123160269013145),(37,143),(38,1121499123901980838),(39,503678055113035390572941681966875486412827),(40,74962256289212361784475745),(41,123323420558933361764605981),(42,842266599142613106),(43,279804675381667572573282623498),(44,9150449851753615007760),(45,132506252435616),(46,8855301948774091194415),(47,111230030909170938604486760),(48,1908959),(49,15101288643),(50,284756435243629658348332335110),(51,792729752825872427),(52,131956496031856),(53,131956026589296),(54,1630361895557537869),(56,32342455257719094366060550),(57,1080984319642722416),(59,26),(64,123709554925713),(66,10552659129079122223257),(67,1085463728604979335),(68,58492969225599454308442043683881828386),(69,8634112156672665083962),(70,14),(71,17780452845533653648742641614165655570),(72,385050),(73,1008928924963889267),(74,3689785696343975804946),(75,1053965471060451424),(76,15975961337305821478959),(77,981886985562406939),(78,47),(79,122060488319064),(80,1013431976445870237),(82,8634112154473641828406),(83,1630361895557357579),(84,62679075733538),(85,174),(86,62129386946608),(88,91277847448039477437923375),(89,428),(90,11807033231830612975671),(91,14315123814493904920648),(92,1121525514999611506),(93,30829305676286903606919174),(94,14630912059),(95,188024206712923),(97,1841990940500246534),(98,157244794028176),(99,312047499297970129331924029042210532482158355934167046),(100,12282290222),(101,1558433506752421907),(102,61146942257474661218891842470466420808),(103,30226576990133590396829724),(104,1121528814205984994),(107,886437612163876186140134916160),(108,6369444173131509922949790383398958),(109,1949921),(110,886440030163260558101455970394),(111,72846082666500015677177872),(112,614087780800692631159679533176),(113,9150639005139001606187),(114,794712),(115,16711041113),(116,129208120270962),(117,1504311684532150286),(118,7158178972145177116786),(119,75263934305749616066535569),(120,12323506031602588319768),(121,203424281813093),(122,15705333875),(123,1824012830304206920),(124,1747451636638908488),(126,134705409581170),(127,4464621029226359218201),(129,7140022271288909225866984858329178),(130,1040454674191745139),(131,100067571810419),(133,55501069840784209811181177627587395611),(137,8486502173637977514081),(138,1017933375104016498),(140,1837523629186318408),(143,9150422813657874776121),(144,128657894416490),(145,136904768422002),(146,94018043199622),(148,193520556802136),(149,16712114290),(150,122060489121978),(151,120410819158130),(152,1080987068354723898),(153,123707273224246),(154,120410684416114),(155,8633941019883402027051),(156,123708078497937),(160,1117024661197561903),(161,131953878859888),(162,9150593989484901482592),(164,9150666030035837517889),(167,13209264929290943127599),(168,1657386792527724592),(171,123709756686490),(172,1657386792527921232),(173,11585037213481465954351),(175,102816619585650),(176,8855491060922825105507),(179,1751918947952836614),(181,21475369016),(183,1657386792259289136),(185,6912819214),(186,1008926175781453851),(188,96218677125255),(190,15436898419),(191,1040455772025577647),(192,129205704024239),(195,6510313560),(196,136904701239367),(197,130857387475121),(199,199027308847139),(200,1017928977057505394),(202,1441275038946558008),(203,1842004685469474831),(204,616566683747358886576390734018),(205,123709689348150),(206,119859250954267),(207,136905037152370),(209,8855274924974552252467),(212,720966),(213,1080992568530608242),(215,1117022464725647475),(216,671814),(217,10994520702001000833034),(218,7718363227),(222,413),(223,6510190606),(224,112441907680863969713070105),(225,183625354657799),(226,981890284365807643),(231,10551803349481067733021),(233,123709018054809),(234,432),(235,420),(237,416),(238,896339319089546933522122850346),(239,424),(240,792727004046802990),(241,58830046847058),(244,1080987068086288438),(247,8191345281055814402163),(251,63228831555672),(254,1117022464725688435),(256,1121520566660702322),(260,124258908258418),(261,1117015865776586848),(262,63225878470682),(263,175929981149239),(266,292760367212609550),(268,2332742054721878693805620354924578),(270,6510280784),(271,30225322453892447099502598),(274,15436873816),(276,6899902034917157068915),(277,34456525915544701768908806),(278,517972787932479526),(279,63779392733266),(280,1657386792259026961),(281,136904365719666),(282,8080624266072955445362),(283,6510313552),(284,4966629390),(285,11806997176645919309879),(287,1504313883556110433),(291,9150598490883357876339),(292,132506923581610),(296,15975393810079520440326),(297,1017933374499733618),(298,100617260572807),(299,100617260679225),(300,1117012560328482841),(301,517972787932512298),(302,824256600088977543),(305,17531121683048928624328710),(306,4362526745),(308,1121528813869211697),(309,745531),(311,8120705079),(313,206716307021912),(314,255045873156951779398740230154),(315,9150449853955188408377),(319,126458467860570),(320,36574212409954727766007896),(321,837770698043023475),(322,1017933924591100018),(324,7505387856700126030729720984199195),(326,155),(327,1062978719843835950),(328,8781690634856966840435),(333,1841990941238583302),(337,463901001343385614),(338,24026857507),(339,107214867447922),(340,1117025213840203891),(341,193520556793933),(342,29058670640),(343,745491),(344,63228093358106),(345,1657439569421631592),(346,70730351788197524349730931),(347,123709823721632),(348,9150620954452581629986),(349,69520318695538267999698986),(350,8634089656822980509811),(351,1288155946929668122),(352,4362534960),(357,9150422813661632929850),(358,1117024664016584792),(359,1117024664016519271),(360,1121520566660661362),(366,188031051817042),(368,136904365981810),(372,136904768684146),(373,13423403142),(374,4464621021529241034800),(375,29058670648),(376,12323506031605272674368),(377,1008927827263488028),(378,58830449360938),(380,8191178623677325320289),(381,122607291736199),(382,483357),(383,58830785044560),(385,193522167455836),(386,999919524135051352),(387,1085463728604979342),(388,544997683828891703),(389,532536),(391,916146359718113023418067058738),(392,70730646814484620961644594),(394,6899906522572792053874),(396,1117024657036812335),(397,1777734),(398,102816619348082),(399,6899902032168378056819),(400,74055008486149284502438003),(401,132503433502859),(402,128656552321162),(403,8670983143869679607923),(404,1751932692922064902),(405,123708548292761),(407,4021867640762111950892),(409,15052993577442286829597),(410,8191340768106445422707),(412,16711876722),(414,107212048482320),(415,8892389113149185867890),(416,247607655078608315572683882502),(417,1657454962584068113),(418,4243233054552609906714),(419,1117019166458642529),(420,4362461201),(426,58827831894042),(431,8634085085595334041626),(432,123709756219537),(437,1013430326641533073),(438,116010692010099),(439,1837523630058840140),(440,30226724564083980647276572),(442,896338109720888330699430953002),(444,517973337956999210),(445,70730646787462470421659686),(446,108203325485551235583762470),(447,157244794028188),(448,720978),(449,14831853656),(450,75264524664624116739358865),(451,8120967260),(453,1080987068085764150),(454,131956428898385),(455,1117015865775751232),(457,7718264920),(458,32945368614000418885812230),(459,8781704123664945168430),(461,1121518913030201433),(463,8302034751046850683025),(464,136905372786904),(465,33801217360022313011377338762068873468206637219874),(466,12483526800),(467,4126125166018348756271647798104110530652635170),(469,117269752556264099083411545),(470,30226244885682719197118474),(472,1072090532096639916151027367978),(473,7342497225312351914061631659786246),(476,1925342),(477,6107389999),(485,1080966171660525626),(487,8043645193034236928064),(490,1121531011081502914),(512,1121528813870391501),(534,188024609194009),(564,911198831170329078187952701488),(571,8120967248),(573,16175194158),(586,1414190210337841178),(597,6899901992032109551670),(608,1080966727188471920),(614,136904701657271),(626,199018785882147),(630,1117012566838542363),(640,100065222246415),(642,15906463915),(654,1639371844329504812),(671,1013416031379906705),(675,13577348635934797389872),(679,1116998272919207993),(686,1058448728716075162),(703,136904701403248),(717,75264524642092373029290136),(727,1013430877135913114),(733,532528),(734,8892344075502973329561),(740,3506368),(752,11806956645352945360961),(753,9150449851754151936050),(761,1842027226665943074),(762,3449143),(764,3514655),(765,3547451),(768,1769969632628015138),(771,32040223802814887383883786),(782,1805998429646979106),(793,3350827),(799,3547439),(802,1071953480081825807),(803,3318109),(806,7583834159),(809,3547447),(814,13208332681418425950255),(815,15705358563),(820,3547457),(824,136355885244595),(837,8781704123665415012527),(839,7302553858654636807934968194465862),(843,3514711),(845,136904701427887),(850,3514715),(860,1008926170479853643),(864,3408064),(866,986391134678147211),(877,3481963),(883,492747478663925329136632426849514614505506),(884,1080944184179867760),(887,1117014218320576540),(906,837755302261776400),(932,117269494144196338226946082),(976,1639371844329545772),(1065,196819561537571),(1069,157243048853568),(1073,9150621011627119288416),(1077,1932180594215043192),(1079,13208386729564038815782),(1081,13872496542763753201752),(1082,1035947773545725979),(1085,1504264404861722698),(1089,3481959),(1097,3547423),(1099,11142297321521979711530),(1116,1080983769819512859),(1118,3481935),(1122,3514703),(1125,166029410197518),(1129,123155839189050),(1134,1008886590141939808),(1140,3481903),(1141,122060556427459),(1159,1117015865104736310),(1160,13208413754460270772294),(1161,9150593972441799458873),(1167,123616834470152191827386402),(1171,1396179110363324454),(1180,105564793733135),(1194,13208413754460270542886),(1195,11142914389993918423082),(1196,8634112177563386011744),(1198,1008926173768187931),(1203,119859652853787),(1205,1035930179346415643),(1210,3481969),(1213,3449203),(1216,1085498363892047977),(1217,8486484158686758821927),(1218,16040878255),(1221,3416435),(1225,193521630584920),(1226,183632468197390),(1229,19193348113),(1230,1071985919098314891),(1233,8855274891438239481914),(1234,132503433502890),(1238,8191345281055680061587),(1244,3416427),(1245,12618572865941468323928),(1251,122060489121946),(1253,1080959577744744497),(1257,3449191),(1262,1121520016837673154),(1265,8634112159971199967296),(1295,3959767066),(1296,3959767069),(1299,69823694316991195045576857),(1305,247615513981974117185715519494),(1312,19193618461),(1314,13355960682153648021546),(1317,19194404878),(1319,193521630584924),(1320,16175128798),(1321,1558304301049856059),(1326,183630119624778),(1329,188024206442515),(1332,1657386792527921249),(1333,1085463728873414798),(1335,1085496717376848066),(1337,193522167455817),(1340,132506923573453),(1343,12282175623),(1361,188023401283666),(1362,1067476821644869837),(1364,16175161566),(1366,8191345281055344517259),(1371,123709756670112),(1375,15772475614),(1386,1121515617918664857),(1389,19193880605),(1394,1099010266179010764),(1402,9150638968851158327395),(1413,21475369008),(1416,16174686254),(1421,7584096344),(1422,72846082657526906116276418),(1448,28790423634),(1449,1067475172176052429),(1450,19193880587),(1460,157234122432526),(1462,1085496717980680366),(1463,136904768684185),(1468,136904701575321),(1469,1099010266179010769),(1474,2343067),(1479,136905574113463),(1493,183624683593798),(1494,1080969470195408960),(1498,1080966175620202523),(1500,1630361895557636173),(1508,22952075346),(1511,10552406904949464023087),(1518,203417369329699),(1521,508965587872096273),(1538,11437499272096421175334),(1552,183625354706958),(1555,8486511180284925698087),(1559,1504264404458881038),(1567,126456722677824),(1570,8634076146023963771018),(1571,15772401839),(1572,101716571013262),(1578,1504261105521393678),(1579,8670987648018593210506),(1588,1013426478418247825),(1599,13355929156955920621615),(1600,7158178969948368552070),(1605,136354475475033),(1607,136349106503695),(1620,15503966383),(1622,8302021228151058964634),(1625,12953264273),(1629,102265051635847),(1631,8781704123664945242278),(1632,8781704123664945242151),(1637,1765440743830511622),(1638,864770300876300352),(1647,128656887865482),(1661,247604330274309425914209124358),(1664,1071983720075288710),(1673,100617059246230),(1677,119857236893723),(1685,183625354657839),(1690,157236270161967),(1693,1080969473349263407),(1709,8302034738949739716753),(1710,1657386792259166225),(1714,16175055023),(1716,792729753094307879),(1728,112443752355270242096021554),(1742,108816532174566936611143718),(1747,116010960470195),(1748,132506923434160),(1749,8892344075504718160017),(1760,1558296054712647739),(1764,193528878473313),(1774,9150404801458388541468),(1781,12987624852548561412188),(1785,130845172359183),(1795,136905372663961),(1816,16040943662),(1826,1080983767806246939),(1844,108207716328554185244467247),(1847,1071984270166999217),(1849,8855491099955487432747),(1852,1080983763846643793),(1863,74961702850853658038632600),(1871,1013430325702033562),(1876,12953460782),(1877,15503966254),(1882,15772401710),(1883,1040432681274704047),(1884,16175054894),(1885,106114617442457),(1889,1288155949748682854),(1897,13208413755560453562471),(1899,11677868097),(1900,1117024664016519257),(1901,100953497278563250831335471),(1902,1117015865373171770),(1903,106114617417881),(1905,999919527893639322),(1920,8855473083357954695207),(1922,102264245534735),(1938,6912819247),(1944,183626025984017),(1956,8120705049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c1168169060d 0x20f4025884305c6 0xfb4703802f0092 0x414112802f07c6) (w 0xf8c70340af8012 0x24c01781450056 0x2be08280af1046 0x1fc0d88bab00c9)) (q (w 0x1e5c41a8a4f05c6 0x23140de86b11db2 0xfc1f583ed0166 0x20e201fc08d00ee) (w 0xe4c40d40d59636 0x59c25980f8822f 0x3084251807f097a 0x2245d58a63062e))) (q (q (w 0x293c171887b06ce 0xdcc10e411d854a 0x20f40308b6e82ef 0x59c3664061805e) (w 0x4fc347817100f6 0x20c43e284a3045a 0xb8c08e8a63107e 0xfb41f283eb00c2)) (q (w 0x17e40de86b107c6 0x104c0598697118a 0x75c4e982a508e2 0x4140498009015e) (w 0xba030c105044a 0xf8c05985f9010a 0xb8c41580858352 0x274c01780491da6)))) (q (q (q (w 0x208c004882503ae 0x1840578827020a 0x1cc407580428013 0x2cc4628099055a) (w 0x10469d81d902d2 0x22021c1d50c7e 0x243c1c540098052 0xbc65983a480c3)) (q (w 0xbc0a98eba8127 0x3b7c04940af8012 0xa7401780490012 0x2605580af0012) (w 0xc8c4d280d30249 0x2be0178d1314fe 0x872075c3ed0501 0x4c65f4105871a))) (q (q (w 0x17540bd81ff05f6 0x54e01780490012 0xfb40724171874a 0x17e409f8c8f0307) (w 0x2eb41c741858166 0x149c23085d08327 0x3f40c582eb05a6 0x34045138eb70026)) (q (w 0x175413c8a7f015e 0x1240bd84710012 0x6140a24013805e 0x4e0a981710026) (w 0x1a6c5bc82db0635 0x4e01780490026 0x2be3c680a91045 0x2c2c0b581fb00b1))))) (q (q (q (q (w 0x3f63cb82b880b3 0x11c420980090306 0xe6c11241538026 0x54c0574171805e) (w 0x11c400480130826 0x54c009817082a7 0x11c42098009015e 0x2418a40138026)) (q (w 0x54c069831c82a7 0x240af86c504ba 0x34e238802f0092 0x9443f98df31615) (w 0x39403f890f07da 0xa1c00485d5011a 0x4c06981d50cd2 0x4e00980d3028a))) (q (q (w 0x12400981890109 0x4c0b88085805e 0x104c0048085015e 0x4e049800988e2) (w 0x240178edf0091 0x26004829d0026 0xdfa009cd350fc9 0x22017c0b30bf2)) (q (w 0x9cc41a40098052 0x1260878a328053 0x2942042c2fd0ecd 0x2462340938012) (w 0x34e0048d64815f 0x4e439741458082 0x5c60048aa882a7 0x5ee40f826f0f75)))) (q (q (q (w 0x19a440d87f70bc1 0x71403b418583aa 0x1ae049806a8313 0x17820c5c009157d) (w 0x19a403b81110f9e 0x24c0c2806b03aa 0x1f7c10787b280d7 0x9ac0c2c1d50cd2)) (q (w 0x6a4035817a8353 0x126a035c18900d6 0x6ac23582a718d2 0x2bc020417b8012) (w 0x6ee00485d68353 0x7e403d807f0681 0x2da20ecc5bb011a 0x1f4a0ffc60700f6))) (q (q (w 0x37aa101c7df1346 0x14cc14842118606 0x20c0fa8214844f 0x90e020884701c6) (w 0x94625984b514d1 0x90a139c1a70515 0x240c580931952 0x9e60048ca88487)) (q (w 0x1020c1c1830485 0x209c326824384f2 0x920c1c0930306 0x2404f40258942) (w 0x1f9c0498192813f 0x65c03b41838306 0x19343ed4193811a 0x232c1948748832f)))))) (q (q (q (q (q (w 0x2aa13ec13d1616 0x89e0c580f5044e 0x7d44e583610eb9 0xc647a485bb0082) (w 0x24c020818300d6 0x3594055428b84f2 0x39cc1d842918012 0x16ec0fa81ed1062)) (q (w 0xa4413c8041032e 0x89c122818b03aa 0x9e404e802084f3 0xc845bd8ab684f3) (w 0x16e004845500b6 0x16c52081470ed5 0x60c03582210bc6 0x2cc2fc87b50f96))) (q (q (w 0x1ae14582790316 0x1dac42d814b02f5 0x24c03587cb1482 0x62c14580b30bf2) (w 0x204a035c2790306 0x311c5b6417b86be 0x60e004806b02fa 0x10d213cc20f1055)) (q (w 0x2407d81010dde 0x9e1c880268517 0x3ec080804f0ee5 0x35a4020404f8012) (w 0xbb40e5832e854f 0x29a45398367087a 0x1f4c3ef82031326 0x6f437586b10fb6)))) (q (q (q (w 0x1f6c3eb87d109aa 0x13bc148806b0fbe 0xab643580b28407 0xab41f68b1b022d) (w 0x9ac40941178522 0x40a101c203022e 0x40e03581bd0d62 0x1984156c20f0f81)) (q (w 0xfdc06642b9837a 0xd9c58d8a4f14e6 0x13bc08140cd84a2 0x40e14882030826) (w 0x1dcc77183910361 0x2417180fb0202 0xb6e411807705b3 0x1ac08182030fa6))) (q (q (w 0x59c1cc80f88207 0x294c16f8bb9055e 0x2cc352817b014e 0x20843c688251026) (w 0x209c488837d0032 0x20943e9882b1046 0x274c08b895902ea 0x40c36089b903ae)) (q (w 0xb3207cc06b0522 0x20e208bc83d007e 0x1634067417b859e 0x3540148873024e) (w 0xfb465d833106e6 0x5ec15a821108ee 0x1440018005022e 0x40c0de87090d62))))) (q (q (q (q (w 0x3e4209829100d6 0x64c35640298012 0xef417e8bb9089a 0x211c16684a3149e) (w 0x1ac43cb883d1086 0x6406340cf837a 0x24440538bb903f2 0x29cc1b38a4f015a)) (q (w 0x1f0c3df80a506fa 0x214c4dc81bd0d62 0xc240eb89d309aa 0x61406781490572) (w 0x1b044dc80290282 0x104c03582910206 0x7ac033402981f2 0xd3c020816f09f6))) (q (q (w 0x6f4375864d069a 0x218c09e816900de 0x209c027891106fa 0x20943e9882b1046) (w 0x26e407c802912b2 0x1b042fc89d312f6 0xa4408180b303ae 0x9d4047402980d6)) (q (w 0xb408681090436 0x20d402080e306aa 0x2652027c8430f2e 0x11ac0408497191e) (w 0x2cc51088c50efe 0x684537830d0012 0x92429482a90a16 0x19e408817d0a3e)))) (q (q (q (w 0x3ec0888157103d 0x23e117839100ee 0x2960d381cb09ed 0x1b4c2968cc11b39) (w 0x90405285f3009e 0x20d42dd81eb011e 0x210c25185370f2e 0x19c0eb89d3107a)) (q (w 0x1b044dc830b0fbe 0x3ad2027c06b0052 0x207a033c0090c9a 0xa246e0830d0516) (w 0x7042b683c100ee 0x4e438287611b02 0x7ec1208743123e 0x1e5c41a85bb011e))) (q (q (w 0x1a940de86611022 0x128c0eb897b0166 0x26e403388430616 0x1f7c02788470d82) (w 0x13e014806b107a 0x243bb85bd0eb1 0x29e296868a811f 0x4e439783490082)) (q (w 0x16ec13b811f03d6 0x60c01487cf0616 0x31e09c8728815b 0x1dd425181ad0dcd) (w 0x33e3bc87770ec6 0x3772071c0091b55 0x3e629681eb0d16 0x3e4510864516d1))))))) (q (q (q (q (q (q (w 0x7ac05985f90a5a 0x33c0e78a2081f3 0x14dc07c804103da 0x9b42dd80b30bf2) (w 0x7ac05340cf8616 0x37a053c0290266 0x38c053804103e6 0x83c13880cf08d6)) (q (w 0x26e4056830b0b76 0x1ac0de86c10cc2 0x240c1804f0052 0x2b61c88156814f) (w 0x16ec08f81fb02a5 0x1f6c067c7cf0616 0x28206fc0a70052 0x20043bb8327028e))) (q (q (w 0x7fc51040a18012 0xaca07cc0b30bf2 0x52c0fe849b0a2a 0x3e401d846b0102) (w 0x7ec0fa81f90e4e 0x1d743ab875909aa 0x9c413681bd0dd6 0x7ec063403b8012)) (q (w 0x1fda040c77b0ede 0x91c1f1832703ee 0x20423581470932 0x16ec01d82fd0142) (w 0x29c02784ef0616 0x2406f802900d6 0x4e408882be8077 0xac2050c801102e)))) (q (q (q (w 0xde45c881b006e 0x180448880191995 0x128c1be80a503ea 0x1d743ab87470eb2) (w 0xbf404040c78eb6 0x17c0fe40f98b76 0xf8c1ff803709aa 0x16c24c83590142)) (q (w 0x11ac0a3832b03a6 0x9b413880c701f2 0xec18585bb041e 0x29c027802901be) (w 0x17e40de86eb0cc2 0x26e40eb89d30166 0xa6004806b0d82 0x2407d84350389))) (q (q (w 0x125415d830d006f 0xda01dc7cb0392 0x55a027c1c508aa 0x3ec0e2804f004e) (w 0xfdc07b86e4809f 0x61c03682f70f42 0xdc03b405b846e 0x13d418683870876)) (q (w 0x1fb44f186c11372 0x404230876a80bf 0x1f2c24a803b038a 0x11341da81ae8077) (w 0x10ec3e581110202 0x1474372864700ee 0x145401d805b1772 0x14dc3f987e900be))))) (q (q (q (q (w 0x1b044dc81d50bf6 0x60c3f6806b13c6 0x13c3e5403b8052 0x1b044dc81d712f6) (w 0x1fb401d87e700ee 0xa4035818313c6 0x1fbc06687e68077 0x1bac35887eb0fe6)) (q (w 0x13bc035803b037a 0x1ac61f404f8052 0x14c40f3405b8052 0x4f403781d10082) (w 0x5a40f580b30bf2 0x1dac1b58ccc80bf 0x255402f81c50202 0x151c0ac835900b6))) (q (q (w 0x1fcc3f784d50f96 0x274c0de86eb0fd6 0x13c035803b03ae 0xf1c0d7405b8052) (w 0x7140ab84550ba2 0x14c449c405f81f6 0x4f450f81a10a1a 0x13c02d851500be)) (q (w 0x2cc2fc87cb02fa 0xda027c06b0052 0x1dac2308ee3004e 0x1f2c07d81c50202) (w 0x1b044dc81d712f6 0x30fc06b40278012 0x75c4e9804f13c6 0x1ac01487f30076)))) (q (q (q (w 0x5c406688b88053 0x1bac35887d70fbe 0xcfa01bc4ef037a 0x33c45c403b94f2) (w 0xdc3e9803b009f 0x359452e40378f9e 0xc4c00480b3118a 0x1f6403587d10fae)) (q (w 0xd9c0858a4e8077 0xec45c828100b7 0x1f5c3ef87850faa 0x17e40de86b10fa2) (w 0xa401b80b3118a 0x16f4165403780d6 0x13c00487df0f9e 0xde0ce80370fa6))) (q (q (w 0x20c13e81650761 0x35940088041035a 0x2431f82450226 0xec137809a8077) (w 0x6f433081d5102a 0x5c440c80b30bf2 0xee088881f0222 0x205401d80eb1035)) (q (w 0xee088881f102e 0x38c02083490e69 0x3a3a027c0091aca 0x4e40a58c69056e) (w 0x1cd202fc00908d6 0x19c0d5805f1aba 0x11ac027881b09aa 0x6f4375803b02ea)))))) (q (q (q (q (q (w 0x44440f88170fee 0xa4035819d006e 0x10476d8128806f 0x1ac43eb8d6507da) (w 0x2405988c5037a 0x2c7201dc06b0fbe 0x11541c8812f05ba 0x271c01d87d302ae)) (q (w 0x2cc34b87d70052 0xa0201dc00900d6 0x1f7c3ea84731dba 0x13c06787d2809f) (w 0x1ac3eb803b0fb6 0x34ac41e403b8052 0x13e0a280b3118a 0x19e05988c5047d))) (q (q (w 0x20ac02f8f310e85 0x2314027884700ce 0xc34771812f0166 0x271c41e828b0efe) (w 0x13e004810101f6 0x3ec1f689bb0251 0x2cc34b81bd0d62 0x3b8c3b940678012)) (q (w 0x208a036c00902ae 0x1154179408f811e 0x514792808e8143 0x10b40508435061a) (w 0x1ac033806d0722 0x1a5c08080fb138e 0xec02780090166 0x1ac014803701f6)))) (q (q (q (w 0x13c1f6830480cf 0xa401b80fb0076 0x1ca2047c00900d6 0x135409c80810462) (w 0x1dcc3bd896b0e8a 0x29e0de86eb0202 0x3c2063c2d91045 0x31c656805f028e)) (q (w 0x23144e3806b014e 0xe44014842d025e 0x1a5c07d810100da 0x13c04780090166) (w 0xa401b80fb0076 0x2b9201bc06700d6 0xdc03b403b8676 0x13e0488eb4806f))) (q (q (w 0x3ad202fc1390a9d 0xdc0c44067832e 0x1fac3c380a880db 0xa401b806d0826) (w 0x274755402980d6 0x6fc22640378012 0x4ac5c7406b8d5a 0x23e03f813e80db)) (q (w 0x19a053c1b50fad 0xeec0d440678012 0x2d540b3406780ce 0x17e41d582e7055e) (w 0x2cc10e801d046e 0x1e143eb83cb0fb2 0x19c135801d8faa 0x472033c291006e))))) (q (q (q (q (w 0x231434b89d307d6 0x2cc0eb86b1077a 0x206c0de821d046e 0xdc03388171cf2) (w 0x80419c40c78522 0x31c033827e819f 0x5d40274067806e 0x3ae2027c00900ce)) (q (w 0xe600481750072 0x31e1b1835d1465 0xbfc0d8807b00ad 0xe441382e302e6) (w 0x204c02788250d72 0x19c411878d1042 0x29c3e84039806e 0x15e02d813a809f))) (q (q (w 0x3b5a033c0af0155 0x3a426640a782fe 0x89c036802881bf 0x3a61b7802a80db) (w 0xdc2078c27b0505 0x50c074812706b6 0xdc2074c2e31062 0x3a41b3825100a6)) (q (w 0xb8c0de86eb0d62 0x23403f807b0186 0x2cc34b82e314c6 0x3c6078804081d3) (w 0xa9407488390c9a 0xa414881d713a6 0x3de03680390826 0x274c15280a90fad)))) (q (q (q (w 0x2a441c40f983ae 0x40e0eb89d3054a 0x40c085c0e71635 0x3dc069806d0826) (w 0x1b605580290072 0x62c41281ad0429 0x32a4020808303ea 0x24c3e98009104e)) (q (w 0x1f4c01c82db00da 0xe146d4406d80da 0x2941d140d38a3e 0x14a052c4a30616) (w 0x4061806506b6 0xfac53181b100f6 0xb8c09f813b011e 0x1f543c287d7044a))) (q (q (w 0x1a5c2fc81bd0d62 0x12c46c040018166 0x4241308705012a 0x4ec493824b0326) (w 0x17d405985f90442 0x8b2029c1d712f6 0x1f043e182e31982 0x7c10380d300a6)) (q (w 0x75c4e9859f054a 0x2ac004852d025a 0xe403680930002 0x2de40f4401f8052) (w 0x2de409840338066 0x19601480e507c6 0x14e493815d00a5 0x75c2fa803300ca)))))))) (q (q (q (q (q (q (q (w 0x7c03680290b3e 0x1961de806a8067 0x1742035c0a50b75 0x162c1c88ae516a6) (w 0x3a2049c5730aee 0x402987c10f06 0x167c01981d70bea 0x1b401c84130052)) (q (w 0x39c04f4001803e 0x7e01480010072 0xce17082350465 0x32b2029c15d0175) (w 0x25c0204095829a 0x2ee1f6809e814b 0x8840848053049d 0x34e110802c80a7))) (q (q (w 0x2f3a072c2a10ecd 0x20c03240e98036 0x5b40c980d5149e 0x4040ae8c271e02) (w 0x3a41108345049e 0x2cc2fc81bd0d62 0xdc09081d70bea 0xd52032c4130036)) (q (w 0x93a04dc01b0136 0x26c110815b1306 0x7542fa85fb00ca 0x48401b801b03ae) (w 0x3ac01987c880cb 0x1f043df87bd0f8a 0x197c02080650036 0x7c410f4033806e)))) (q (q (q (w 0x5b41278bb500cb 0xa843bb87750162 0x4fc520810d00fa 0x10409080330276) (w 0x75c2fa80b30bf2 0xce01b81d50c7e 0xcc020809b0241 0x93c03e80648137)) (q (w 0x2c40b682a3102a 0x21d4088810d1172 0x18fc0eb85f5035a 0xdc04d835503aa) (w 0xce01980410242 0x1dc00d810101c9 0xdc150896a80cb 0xe446e484328137))) (q (q (w 0x1ac411084a30aee 0x240eb897b037a 0x39608880a88163 0x392074c2a10ec5) (w 0x3ec08080e90162 0x2c41508bb48163 0xa840ce409b8136 0x2cc2fc813b0136)) (q (w 0xcc04b812100ca 0x196186825a8067 0xce05580af0065 0xca04bc3f902ed) (w 0xde2019c0091aca 0xcc055409b9302 0x13d411183948067 0xe44186857705ea))))) (q (q (q (q (w 0x1f4421d8433086a 0x1f4c3d9801d149e 0x75c4bd81bd0d62 0x22c3ed81db1372) (w 0x1f6400d808d002e 0x2401b80330fae 0xdc3ec808b008a 0x5e07d81cd0066)) (q (w 0x1f5458d805b01f1 0x17e40de86b10f0a 0x5c3ed80b3118a 0x4ec01980370fa6) (w 0x1c200bc0b30bf2 0x93c03e8223042e 0x8640eb85f5011a 0x1f643c287d506f6))) (q (q (w 0x1f5c00d87b302da 0x8f4115401d806e 0x93c126807d00f2 0x74022c077011a) (w 0x1f5c00b804102da 0x6c0eb85f50f66 0x11200bc033006e 0x17d43d987d702da)) (q (w 0xdc00d803303ae 0x21ba00ec017028a 0x7940b481a10136 0x104296820503ce) (w 0x74046806f0106 0x75c4e987d90fae 0x5e00b80370066 0x1ec09e8047185d)))) (q (q (q (w 0x241dc8016803b 0x1d4c12c80fe802f 0x9ac45c887509da 0x3ec04a403380ee) (w 0x3a7a022c01700ee 0x3ec03a871502aa 0x11400b8077011a 0x1d3407f87de808b)) (q (w 0xf8c01987d70fb6 0x1146ad80ef073e 0x5c00d8133029a 0x1140628009006e) (w 0x11401780b30bf2 0x11e23580e28067 0x11c04680bd1e09 0xbc0198045002e))) (q (q (w 0x115c218402f808a 0x44408087f70ede 0x2416282c701f6 0xbc3e780770067) (w 0x8c32e4017802e 0x53c0d8402398fe 0x274c0ea865305c6 0x24049402f83ae)) (q (w 0x8cc6d382e0808b 0x1c60048496808f 0x23aa03cc0090871 0x24552407d8012) (w 0x25600489ac8127 0x44a04dc0091889 0x2402840ab8012 0x2be0048aac80a3)))))) (q (q (q (q (q (w 0xcd2058c0090569 0x2407740bd8012 0x38e00481ee818b 0xd2072c00905f1) (w 0x6e402040098012 0x3a60db8040806b 0x102075c9850081 0x312402040ef8452)) (q (w 0x3e60bc804081ef 0x10207fcc570081 0x29ac020410184ba 0x4464d280408213) (w 0x102089c55d0081 0x1b1402041178982 0x48629f8040823f 0x10201ec03d0081))) (q (q (w 0x39402041278302 0x4a6640804081cb 0x102021c1cd0085 0x3840204087810e) (w 0x137c1ea85c28083 0x4b600b802881c3 0x4be110816d049d 0x194c00b87cb0fd6)) (q (w 0x12c42b9413183aa 0x1934098413d896e 0x3c040d1824e8263 0x75432982450262) (w 0x5c01787ea8263 0xbc3268e68805f 0x91409880b90942 0x4b40d481d713a6)))) (q (q (q (w 0x6c407d80ac805f 0x754449813b009e 0x1cc2027c7d705c6 0x43e940ad8272) (w 0x31205cc0170f96 0x5c401741318296 0x3842e2402f8316 0xb540cc40e195aa)) (q (w 0x278c013820c8283 0x50e01780170fda 0xbf405089590089 0x25ec00b81430002) (w 0xbc05c822103ae 0x5c01c81428143 0x20da01cc0a10172 0x209441f8843019a))) (q (q (w 0x2860de86eb0d62 0x274c3c9806b1071 0x88409e81db1372 0xe2035c1d712f6) (w 0x4f40ec404f809e 0x58c0eb897b0442 0x2e6017801713c6 0x11405c81611071)) (q (w 0xbc0eb897b08aa 0xe602782210072 0x75c4bd8221061d 0x1e440ec883e808b) (w 0x274c15281d88173 0x75c4bd8221027a 0x2e4096859f00d6 0x75c4bd8221027a))))) (q (q (q (q (w 0xbc01c804f008a 0x540294039802e 0x249c09f813b021a 0xe61218038808b) (w 0x5c3e580d30fd9 0x65c027c02f0072 0xb441f40538072 0xe402982210c9a)) (q (w 0x11a01cc04f005e 0x197a01cc039048a 0xbc09680390486 0x13e08587ee8073) (w 0x51401cc09d0071 0x31fc109802480a7 0x962e88515005a 0x1ae0d281ed112d))) (q (q (w 0xe429b808b074d 0x274c3ea87850b3e 0x18fc03581d712f6 0x1f2c3eb812d03aa) (w 0x1ae01787d9002e 0xbc122865f008e 0x3842cd408b825a 0x3447378525031a)) (q (w 0x2e626c852b0992 0x33610e82690581 0xba409183e304be 0x22c26c80b901ea) (w 0x1f3c3e587d300a6 0x4b401c802f002e 0x5a458883968117 0x11ec0ea8653180a)))) (q (q (q (w 0xe8a068c039005e 0x7542fd84a304e6 0x25ec110813d13a6 0x5b401140d383ae) (w 0x1fb43f589e3035a 0x76c4dc89d30f0e 0x75c4bd8221027a 0x194c09740238616)) (q (w 0xb441b40e183aa 0xbc110802d81c2 0x197c02380530116 0x386096802f048a) (w 0x1fb43f383830049 0x652012c1db1372 0xf8c12f8025019a 0x3d409582e90246))) (q (q (w 0x3842bf84d90172 0x22c0de866100a6 0xe429b802f002e 0x1ac0294025825a) (w 0x5c01180d100a7 0x1872011c053005e 0x9046c0870104e6 0x1e1c3f6831113c6)) (q (w 0x25ec09e81d50bf6 0x34c06c406b83ae 0x224c493804502ba 0x4f40ea85fb0ca6) (w 0x14dc0eb897b0442 0x884011806b0072 0xbc096859f00a6 0x14c110802d002e))))))) (q (q (q (q (q (q (w 0x91432f8047005e 0xe82011c12d005e 0x8c2bf840113ba 0x4b401c8537004a) (w 0x9616b81408047 0x1ef2016c017026d 0x8c00b87b50002 0x1ed400f87bc8003)) (q (w 0x1da00fc023002e 0x844f18017004e 0x404e80170fda 0x5c000806d00ce) (w 0x1f9c00b804e8003 0x7c00b802900da 0xc3407140018002 0x1ecc0998084803f))) (q (q (w 0xf8c00440218046 0xbc4520802b0ed6 0x4ea004c0170f96 0x3b0c0a580c50066) (w 0x3c401040278fae 0x2a2010c12d0002 0x77c4418413054a 0xd0c39d402b8042)) (q (w 0x224c0138455033e 0x1fac0ef81d512ea 0x8401580170052 0x8420981030002) (w 0xa60d582d0804f 0x4b40d4865f004e 0x1ed2010c0210002 0x8c3e280170c9a)))) (q (q (q (w 0x20c5b4876a804f 0x1faa015c0170f96 0x2600080170012 0x4c4017cd3b0b75) (w 0xce0108001002e 0x24019864d00b9 0x77c05988bd0bf2 0x260108017025a)) (q (w 0x4e00b80130f95 0xbe0108017005d 0xbc0988d1b0121 0x17e400981970002) (w 0x84004812d0166 0x1f8c32688088013 0x2601080170012 0x8601380138486))) (q (q (w 0x255c02180df0059 0x4041802b0262 0x17242fc80210012 0x4b40ef88e9002e) (w 0x86009864d0026 0x5c02e81310131 0x4c096802103aa 0x29c40440018002)) (q (w 0xb2416187b90fc6 0x8c00b80090002 0x2607280868003 0x2aa000c1450001) (w 0x27400040098012 0x4e1b484768003 0x1d6200bc8430e7a 0x2010c753017e))))) (q (q (q (q (w 0x173c04a4023850e 0x9e00081070182 0x2015c29d0001 0x2d43e2402d853e) (w 0xce0de8661005f 0xaec06b834f027d 0x75444987f313c6 0x1ef201cc1df1106)) (q (w 0x20f2021c66104f2 0x1841128309007e 0x6f401c80330086 0x6a401580a10342) (w 0x72c31981b2807f 0x293c23481590666 0x1dac00e809709aa 0x1f9c3f58bad0072))) (q (q (w 0x1ac43f987e90fde 0x75444981bd0dd6 0xe601181df117a 0xc2c107826d19f5) (w 0x6f433084b50a32 0x2444429801914d2 0x6f437584d506fa 0x6625181df1106)) (q (w 0x266c02080f90e85 0x401e80fb0236 0x10400c82ac8083 0x75444981bd0cc2) (w 0x6f43308043005e 0x414f80a10072 0x660d4802b007e 0xa64077836d0135)))) (q (q (q (w 0xe6146802f8002 0x17cc00a82610499 0x4fc04f836f0536 0x1ddc28b85190276) (w 0x13e427287c1105a 0x194c44982bb04b6 0x560ef86db03aa 0x1cc41c80650179)) (q (w 0xd4000403f8002 0x1060768000806b 0x2021c2950001 0x57c00040458532) (w 0x13e0748000808f 0x2029c2930001 0x8c469405d852e 0x1960c8800080c3))) (q (q (w 0x2033c4ab0001 0x3bc000405580aa 0x1b6011826280d7 0x2039c0ff0001) (w 0x44c0004083815e 0x21e08b8000810b 0x2045c28f0001 0x1340004091823e)) (q (w 0x25618a8000809b 0x204bc31f0001 0xf40004099822a 0x27e0938000807b) (w 0xeca000c1290001 0x22441b40238046 0x104c412883f0f22 0x77c45e81bd0d62)))))) (q (q (q (q (q (w 0x2260d480b30d2e 0x293c21d801f0029 0x68401581bd0d62 0xb40d480250112) (w 0x2e1401f40158032 0x660d081d51126 0x3ec1f083910135 0x54411813b05c6)) (q (w 0x1a5c0ea88930032 0x22402781a90166 0x5442dd8bac802b 0x6f43758519038e) (w 0x5401c401980da 0x244c17740158352 0x4d4104401f8fce 0x3f2012c0010082))) (q (q (w 0x104c0ea801f0176 0xe4407383dc803f 0x7c05982e10d2e 0x540d4865f0056) (w 0x93c03782a6802b 0x7e3298893027e 0x144002804f0161 0x322c10e403980ba)) (q (w 0x11c01fc3670202 0xe604380510072 0x1064128ed31045 0x1d5202ec1df1106) (w 0x2540808391085a 0x174023828500ca 0xe441580b30d2e 0x5404381a90cbe)))) (q (q (q (w 0x322c0824039809e 0x176028825501f2 0x1402e80430161 0x20aa02ec0510006) (w 0x77c441805d0082 0xfc0284041810e 0x404645403f810e 0xfc41188dd1546)) (q (w 0x2441c880b30d2e 0x104023828500ca 0x6a400a865f0072 0x9ec064804c8073) (w 0x5600a8039007f 0x20f201cc0a50415 0x1061ee83ed1792 0x52023caf51079))) (q (q (w 0x19c3dd4015828a 0xb452783cf041e 0x6f435881d50cd2 0x10202ec02b009b) (w 0xaac0478a731466 0x1e4c418881b16aa 0x754449801500ba 0x2cc34b81bd0d62)) (q (w 0xb3402b881e8083 0x10441a8797108e 0x2cc44986b1118a 0xe400a81d5037a) (w 0x8ec3e24039806a 0xf40ea804d0cd2 0x82c01c80150056 0x267403940398056))))) (q (q (q (q (w 0xa3401c403d9c62 0xf403580728073 0x206c08e8816807b 0x16c05f88388083) (w 0xf94020839d17ba 0x3cc112813b07d6 0x231434b888312f6 0x77c0eb88930d62)) (q (w 0x33c0ea81bd0166 0x5401c81a90cbe 0x13615780228083 0xe44211806112b9) (w 0x8c4ac881305c2 0x1ae45aa808f055e 0x77c44986a50db6 0x197c41281d50166))) (q (q (w 0x10440980390352 0x5f401e4039802a 0xe60a28038807b 0x21c0ef888301b9) (w 0x7415780188083 0x754449801b148a 0x77c36d80b3118a 0x660288011010e)) (q (w 0x6600c83ed01a9 0x64023801d0099 0x2cc46281d51126 0x4404381df0db6) (w 0x66050804100a2 0x78a009c0130e69 0x59c08c80b70732 0x2d5453982af0186)))) (q (q (q (w 0x5c009818f0556 0x1ac40ea889301e6 0x25ec0ef86db037a 0x2ac004801103ae) (w 0x29140d081108013 0x1b6c41e881f1086 0x5400c800903be 0x8e2004c1a90072)) (q (w 0x2d54011807f05ce 0x20944ac86b9055e 0x1b6c00488231026 0x6a40ea81df1126) (w 0x6a432f8099002a 0xe401f8039002a 0x128c0e180228013 0x6ba008cb550626))) (q (q (w 0xf8c22a82bd0126 0xe441d4869707ba 0xd4000809b0166 0xba009c00900d6) (w 0x2c2009c0130352 0x4c0028097006a 0x13c012401380d6 0x19c423d8ae4802b)) (q (w 0x11540ab80db0106 0x5402a8045001e 0x4c0d4865f0012 0x2cc1f18b50801f) (w 0x16bc192833700e2 0x4e04d839108aa 0x5e2d78cdf00e1 0x3c00180130011))))))))) (q (q (q (q (q (w 0xec2d740038352 0x3e22a81450ba2 0x5aa00cc3750fd9 0x6400ec05900be) (w 0x1b6c0de86610056 0xcc00c402383be 0x77c36d802b0046 0x24001803d028a)) (q (w 0x93c28040238342 0x5a4022808d0426 0x194c07b81e10242 0x8c0258ea903aa) (w 0x198400e40258012 0x443f6401d837a 0x1a400e87e50fd6 0x17e401180970146))) (q (q (w 0x77c36d80b3118a 0x940018009007a 0x2b6c3b54011828a 0xb4034801d0fca) (w 0x605985f90002 0x323c125826705e1 0x2cc462808d0a02 0x66a011c1d50ca6)) (q (w 0x8c09c854f0496 0x75432982530426 0x197c0158001000a 0x440048003006a) (w 0x2f8c0564001828a 0x1f943f6876b0bc6 0x391409d4005803a 0x17e4015802d000a)))) (q (q (q (w 0xc00481a90166 0x51400080450426 0x10c1194001851a 0x214013808a8007) (w 0x140358012800b 0x16146800902fa 0x7ec09c8adb0e69 0x16ec72280210102)) (q (w 0x6403b802d04ca 0x1b044dc81a103ba 0xf405986970bf2 0x4600480050056) (w 0x16ec0f5801f0335 0x440228213061e 0x1b044c581d50012 0xa34002802b007a))) (q (q (w 0xc0074005828a 0x6ec0758e310256 0xa40048001000a 0x5140dd8e3101d6) (w 0x60048001000a 0x14c00a8101081d 0xc941e181fd05a6 0x11542d780170a0a)) (q (w 0x26c32f80010012 0x3a001c1a9009e 0xc02281570ce2 0xc2a001c1a90012) (w 0x77c36d801904ae 0x6c02980c90132 0xc0d480010cbe 0x16ec4b340058342))))) (q (q (q (q (w 0x1dc03781e103d6 0x754449801b027e 0x400280030192 0x90c1468001007e) (w 0xe0038001813a 0x2002c2c70001 0x3400040078016 0x2e16280008013)) (q (w 0x2006c7890001 0x24092400f8ffa 0xe02008c0070006 0xeb402481e3077a) (w 0x43c1b1835d05ca 0xc4c0188c5506ae 0x1a5c2fc80cb118a 0x3c00680b30d4a))) (q (q (w 0x1f421d82368027 0x1fda00ac0010ff6 0x1fec1b3801505fe 0x201401b88010dd2) (w 0x1c000809d013e 0x200ac0090006 0x31c0d8401780c6 0x1ec03f82e305fe)) (q (w 0x1fdc04f88050026 0x4006800f002e 0x2004374809d002a 0x1c0048001006e) (w 0x42419e40078006 0x4003806f00ea 0x1e2001c0110006 0x16002800b1496)))) (q (w 0xc4c0b982431001 0x2cc2fc80050fee 0x5c4402809d0006 0x1000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h79 h84 h94 h95 h107 h123 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4092,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u84 Z1215 84),Z2265,Z3366⟩,⟨(R u39 Z319 39),(R u84 Z1438 84),(R (R Z2460 u16 16) u47 47),Z3682⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),Z2732,Z3847⟩,⟨(R u84 Z953 84),Z2054,(R (R Z2959 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1248,(R (R Z2300 u47 47) u61 61),Z3491⟩,⟨Z405,(R u126 (R u94 Z1542 94) 126),Z2488,Z3737⟩,⟨(R Z666 u79 79),Z1898,Z2782,Z3886⟩,⟨Z1023,(R u43 Z2080 43),Z3082,Z4021⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),Z2333,Z3553⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1944 98),Z2877,Z3915⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨Z261,Z1395,(R u126 Z2365 126),Z3614⟩,⟨(R (R Z590 u11 11) u16 16),(R u43 Z1754 43),(R u84 Z2682 84),Z3810⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2016 39),(R Z2907 u128 128),Z3938⟩,⟨(R Z1176 u95 95),(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R u63 Z3273 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1225 84),Z2269,Z3434⟩,⟨(R (R Z348 u79 79) u103 103),Z1464,Z2466,Z3688⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),Z2745,Z3858⟩,⟨Z963,(R Z2059 u103 103),(R (R Z2964 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,Z2313,Z3500⟩,⟨(R u1 Z424 1),(R (R (R Z1627 u16 16) u30 30) u31 31),Z2525,Z3745⟩,⟨(R (R Z692 u16 16) u30 30),Z1905,(R u127 Z2834 127),Z3896⟩,⟨Z1033,Z2097,Z3088,Z4028⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1363 u31 31) u59 59),Z2344,Z3572⟩,⟨Z471,(R u98 (R u65 Z1695 65) 98),(R Z2642 u123 123),Z3791⟩,⟨Z817,(R u39 Z1959 39),(R Z2882 u55 55),Z3922⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),(R u126 Z3220 126),Z4048⟩⟩,⟨⟨Z288,Z1404,Z2370,Z3619⟩,⟨Z604,(R u43 Z1766 43),(R u84 Z2692 84),Z3823⟩,⟨Z917,(R u39 Z2020 39),Z2912,Z3945⟩,⟨(R Z1181 u95 95),(R u43 Z2227 43),Z3318,Z4071⟩⟩⟩,⟨⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R Z1232 u86 86),(R Z2274 u107 107),Z3460⟩,⟨Z384,(R (R Z1473 u31 31) u61 61),Z2474,Z3718⟩,⟨(R u15 Z634 15),(R u39 Z1855 39),(R Z2751 u125 125),Z3868⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2064,(R Z2990 u62 62),Z4007⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4145,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1277,Z2324,Z3524⟩,⟨(R u65 Z437 65),(R (R Z1631 u16 16) u31 31),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u94 Z700 94),(R u34 Z1916 34),(R u127 Z2847 127),Z3903⟩,⟨Z1043,(R Z2114 u107 107),(R Z3092 u59 59),Z4032⟩⟩,⟨⟨(R u65 Z227 65),Z1370,Z2356,Z3578⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1732 98),(R Z2646 u123 123),Z3799⟩,⟨Z821,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2888,Z3927⟩,⟨Z1135,(R u98 Z2160 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4055⟩⟩,⟨⟨(R u15 Z305 15),Z1413,(R (R (R Z2430 u79 79) u103 103) u107 107),Z3635⟩,⟨Z613,(R u34 Z1800 34),Z2710,Z3831⟩,⟨Z937,Z2027,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z1186,(R u43 Z2231 43),Z3327,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1241,Z2285,Z3465⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),(R Z2484 u128 128),Z3724⟩,⟨Z653,Z1877,Z2757,Z3882⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2070,(R u126 Z2997 126),Z4017⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4154,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1285 u81 81) u90 90),(R Z2328 u125 125),Z3539⟩,⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),Z2594,Z3764⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R u98 Z1936 98),Z2870,Z3910⟩,⟨Z1064,(R u34 Z2122 34),Z3111,Z4037⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R u126 Z2361 126),Z3594⟩,⟨(R (R Z564 u79 79) u107 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2678,Z3805⟩,⟨(R Z825 u79 79),Z2011,Z2898,Z3934⟩,⟨(R (R Z1154 u31 31) u55 55),(R u43 Z2172 43),(R u63 Z3269 63),Z4060⟩⟩,⟨⟨(R u15 Z314 15),(R u84 Z1428 84),(R Z2456 u47 47),Z3661⟩,⟨Z617,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨(R u84 Z949 84),Z2037,Z2946,Z3956⟩,⟨Z1197,Z2240,Z3337,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4093,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1216,Z2266,Z3392⟩,⟨(R u39 (R u15 Z320 15) 39),Z1439,Z2462,Z3683⟩,⟨(R u15 Z622 15),(R u98 Z1836 98),Z2733,Z3848⟩,⟨Z960,Z2055,(R (R Z2960 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1251,(R (R Z2302 u47 47) u61 61),Z3493⟩,⟨Z406,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2499,Z3738⟩,⟨(R Z667 u79 79),(R Z1900 u103 103),(R u126 Z2787 126),Z3891⟩,⟨Z1025,Z2083,Z3083,Z4024⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1311 u30 30),Z2336,Z3560⟩,⟨Z455,(R u98 (R u65 Z1689 65) 98),(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨Z814,(R u98 Z1948 98),Z2878,Z3916⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128),Z4045⟩⟩,⟨⟨Z262,Z1397,(R u126 Z2367 126),Z3616⟩,⟨Z595,(R u43 (R u39 Z1763 39) 43),(R u84 Z2683 84),Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2017 39),(R Z2909 u128 128),Z3941⟩,⟨(R Z1177 u95 95),Z2223,(R u63 Z3274 63),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4097,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1226 84),(R Z2271 u107 107),Z3445⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2468,Z3691⟩,⟨(R u15 Z631 15),Z1850,(R Z2747 u125 125),Z3860⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2060 u103 103),Z2965,Z3997⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1260,Z2317,Z3505⟩,⟨(R u1 Z426 1),(R (R Z1628 u30 30) u31 31),(R (R Z2537 u81 81) u114 114),Z3747⟩,⟨(R Z693 u16 16),(R u34 Z1906 34),(R u127 Z2837 127),Z3900⟩,⟨Z1037,Z2109,Z3089,Z4029⟩⟩,⟨⟨Z218,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2350 u62 62),Z3574⟩,⟨Z472,(R u34 (R Z1729 u2 2) 34),Z2643,Z3792⟩,⟨Z818,(R u39 Z1962 39),(R Z2883 u55 55),Z3923⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),(R u126 (R u94 Z3221 94) 126),Z4050⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1406,(R u126 Z2371 126),Z3620⟩,⟨Z606,(R (R Z1794 u103 103) u107 107),(R u84 Z2693 84),Z3826⟩,⟨Z934,(R u39 Z2021 39),Z2920,Z3946⟩,⟨Z1182,(R u43 Z2228 43),Z3319,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2276,Z3462⟩,⟨Z388,(R u94 Z1478 94),Z2476,Z3719⟩,⟨Z637,(R u39 Z1866 39),(R Z2752 u125 125),Z3875⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u43 Z2065 43),(R Z2991 u62 62),Z4009⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,Z1280,(R Z2325 u125 125),Z3525⟩,⟨(R u65 Z440 65),(R u94 Z1643 94),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z715,(R u34 Z1917 34),(R u127 Z2850 127),Z3905⟩,⟨Z1044,(R Z2116 u107 107),(R Z3093 u59 59),Z4034⟩⟩,⟨⟨(R u65 Z231 65),Z1381,Z2357,Z3579⟩,⟨Z541,(R u98 Z1735 98),Z2647,Z3800⟩,⟨Z822,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2892,Z3930⟩,⟨Z1141,(R u98 Z2161 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4056⟩⟩,⟨⟨(R u15 Z308 15),(R u84 Z1425 84),Z2435,Z3637⟩,⟨Z614,(R u34 Z1801 34),Z2719,Z3832⟩,⟨(R Z938 u20 20),Z2028,(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨Z1190,(R u43 Z2232 43),Z3328,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1242,Z2294,Z3467⟩,⟨Z402,(R u94 Z1529 94),(R Z2485 u128 128),Z3726⟩,⟨Z663,Z1886,(R Z2778 u62 62),Z3883⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2074,(R u126 Z3003 126),Z4018⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4155,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1286 u81 81) u90 90),Z2329,Z3540⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),Z2604,Z3765⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z2872,Z3912⟩,⟨Z1065,(R u34 Z2125 34),Z3112,Z4040⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2362,Z3595⟩,⟨Z565,Z1746,Z2679,Z3806⟩,⟨(R Z827 u79 79),(R u39 Z2013 39),Z2901,Z3935⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3270 63),Z4061⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u84 Z1429 84),(R (R Z2457 u16 16) u47 47),Z3665⟩,⟨Z618,(R u34 Z1814 34),(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨(R u84 Z950 84),Z2051,Z2947,Z3957⟩,⟨Z1202,Z2249,Z3339,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1217,Z2267,Z3395⟩,⟨Z329,(R u84 Z1440 84),Z2463,Z3684⟩,⟨Z626,(R u98 Z1837 98),Z2736,Z3849⟩,⟨Z961,Z2056,(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1254,Z2303,Z3495⟩,⟨(R u1 Z415 1),Z1606,Z2512,Z3739⟩,⟨(R Z668 u79 79),(R Z1901 u103 103),(R u126 Z2793 126),Z3892⟩,⟨Z1027,Z2089,Z3084,Z4025⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1341,Z2338,Z3561⟩,⟨Z460,(R u98 (R u65 Z1692 65) 98),Z2621,Z3787⟩,⟨Z815,(R u98 Z1950 98),(R Z2880 u55 55),Z3918⟩,⟨(R Z1075 u81 81),(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128),Z4046⟩⟩,⟨⟨Z275,Z1400,Z2368,Z3617⟩,⟨Z596,(R u43 (R u39 Z1764 39) 43),Z2690,Z3816⟩,⟨(R u18 Z894 18),(R u39 Z2018 39),(R Z2910 u128 128),Z3943⟩,⟨(R Z1179 u95 95),(R u43 Z2224 43),(R Z3290 u62 62),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1227 84),(R Z2272 u107 107),Z3452⟩,⟨Z366,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2470,Z3706⟩,⟨(R u15 Z632 15),Z1852,(R Z2748 u125 125),Z3861⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2061 u103 103),Z2968,Z3999⟩⟩,⟨⟨⟨Z146,Z4141,Z146,Z146⟩,Z1273,Z2320,Z3517⟩,⟨(R Z429 u11 11),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2538 u81 81) u114 114),Z3749⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1910 34),(R u127 Z2841 127),Z3901⟩,⟨Z1038,(R Z2111 u107 107),Z3090,Z4030⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1366 u11 11) u31 31) u59 59),(R Z2354 u62 62),Z3575⟩,⟨Z486,(R u98 Z1730 98),(R Z2644 u123 123),Z3793⟩,⟨Z819,(R u39 Z1965 39),(R Z2884 u55 55),Z3924⟩,⟨Z1129,(R u98 Z2157 98),(R u126 (R u94 Z3222 94) 126),Z4051⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1407,(R u126 Z2375 126),Z3632⟩,⟨Z609,(R (R Z1798 u103 103) u107 107),(R Z2694 u114 114),Z3829⟩,⟨Z935,Z2025,Z2922,Z3947⟩,⟨Z1184,(R u43 Z2229 43),Z3321,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1236,Z2281,Z3463⟩,⟨Z392,(R u94 Z1479 94),Z2479,Z3721⟩,⟨Z643,(R u39 Z1867 39),Z2753,Z3880⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u43 Z2067 43),(R u126 Z2992 126),Z4011⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4149,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1282 u81 81) u90 90),(R Z2326 u125 125),Z3536⟩,⟨(R u65 Z441 65),(R u94 Z1644 94),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u94 Z716 94),(R u34 Z1922 34),(R Z2855 u103 103),Z3908⟩,⟨Z1046,Z2117,(R Z3094 u59 59),Z4035⟩⟩,⟨⟨(R u65 Z232 65),(R Z1388 u95 95),(R u126 Z2358 126),Z3591⟩,⟨Z546,(R u98 Z1736 98),Z2652,Z3801⟩,⟨Z823,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2895,Z3931⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),(R u127 Z3260 127),Z4057⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1426,Z2446,Z3639⟩,⟨Z615,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R Z940 u20 20),Z2029,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨Z1191,(R u43 Z2233 43),Z3333,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1245,(R (R Z2297 u47 47) u61 61),Z3488⟩,⟨Z403,(R u126 (R u94 Z1530 94) 126),(R Z2486 u128 128),Z3733⟩,⟨Z664,Z1887,(R Z2779 u62 62),Z3884⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u43 Z2076 43),(R (R Z3015 u90 90) u114 114),Z4019⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R u18 Z1290 18),Z2330,Z3542⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1942 98),Z2873,Z3913⟩,⟨Z1069,(R u34 Z2128 34),Z3113,Z4041⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R u126 Z2363 126),Z3596⟩,⟨(R (R Z587 u11 11) u16 16),(R u43 (R u39 Z1751 39) 43),(R u84 Z2680 84),Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2014 39),Z2904,Z3936⟩,⟨Z1161,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),(R u63 Z3271 63),Z4062⟩⟩,⟨⟨(R u15 Z317 15),Z1430,(R (R Z2458 u16 16) u47 47),Z3670⟩,⟨(R u15 Z619 15),(R u98 Z1826 98),Z2727,Z3841⟩,⟨(R u84 Z951 84),Z2052,Z2948,Z3958⟩,⟨(R u84 Z1213 84),Z2261,Z3341,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1218,Z2268,Z3405⟩,⟨Z332,Z1447,Z2465,Z3686⟩,⟨Z628,(R u98 Z1838 98),Z2739,Z3854⟩,⟨Z962,Z2057,(R Z2963 u125 125),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,Z2307,Z3496⟩,⟨(R u1 Z423 1),Z1624,Z2513,Z3741⟩,⟨Z671,(R Z1904 u103 103),(R (R Z2802 u86 86) u114 114),Z3895⟩,⟨Z1032,Z2096,Z3087,Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4163,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1343,Z2342,Z3564⟩,⟨Z469,(R u98 (R u65 Z1694 65) 98),(R Z2641 u123 123),Z3789⟩,⟨Z816,Z1955,(R Z2881 u55 55),Z3920⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),(R Z3123 u128 128),Z4047⟩⟩,⟨⟨Z282,Z1401,(R u126 Z2369 126),Z3618⟩,⟨Z598,(R u39 Z1765 39),(R u84 Z2691 84),Z3817⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z2019 39),(R Z2911 u128 128),Z3944⟩,⟨(R Z1180 u95 95),(R u43 Z2226 43),Z3317,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4099,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1228,(R Z2273 u107 107),Z3456⟩,⟨(R Z378 u16 16),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2472,Z3716⟩,⟨(R u15 Z633 15),(R u39 Z1854 39),(R Z2750 u125 125),Z3866⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2062 u103 103),Z2981,Z4005⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,Z1274,(R Z2323 u125 125),Z3521⟩,⟨(R u65 Z434 65),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2539 u81 81) u114 114),Z3756⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1911 34),(R u127 Z2843 127),Z3902⟩,⟨Z1039,(R Z2112 u107 107),Z3091,Z4031⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1367 u11 11) u31 31) u59 59),(R Z2355 u62 62),Z3577⟩,⟨Z498,(R u98 Z1731 98),(R Z2645 u123 123),Z3794⟩,⟨Z820,(R u39 Z1971 39),Z2886,Z3925⟩,⟨Z1132,(R u98 Z2158 98),(R u126 (R u94 Z3223 94) 126),Z4052⟩⟩,⟨⟨Z300,Z1410,(R u127 Z2411 127),Z3633⟩,⟨Z612,Z1799,Z2700,Z3830⟩,⟨Z936,Z2026,Z2932,Z3948⟩,⟨Z1185,(R u43 Z2230 43),Z3325,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1239,Z2283,Z3464⟩,⟨Z400,(R u94 Z1481 94),(R Z2482 u128 128),Z3722⟩,⟨Z651,(R u39 Z1868 39),Z2756,Z3881⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u43 Z2068 43),Z2994,Z4013⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,(R (R Z1283 u81 81) u90 90),(R Z2327 u125 125),Z3538⟩,⟨(R u65 Z443 65),(R u94 Z1646 94),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z719,(R u98 Z1932 98),Z2859,Z3909⟩,⟨Z1063,(R u34 Z2119 34),(R Z3096 u59 59),Z4036⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),Z2359,Z3593⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1739 98),(R Z2673 u20 20),Z3803⟩,⟨(R Z824 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2897,Z3932⟩,⟨(R (R Z1153 u31 31) u55 55),Z2166,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4059⟩⟩,⟨⟨(R u39 Z310 39),Z1427,Z2452,Z3641⟩,⟨Z616,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u84 Z948 84),Z2030,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨Z1192,Z2235,Z3335,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1247,(R (R Z2299 u47 47) u61 61),Z3489⟩,⟨Z404,(R u126 (R u94 Z1536 94) 126),(R Z2487 u128 128),Z3735⟩,⟨(R Z665 u79 79),Z1888,(R u126 Z2781 126),Z3885⟩,⟨(R u84 Z1021 84),(R u43 Z2077 43),Z3071,Z4020⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1297 18),Z2331,Z3543⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1943 98),Z2874,Z3914⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z249,Z1394,Z2364,Z3613⟩,⟨(R (R Z588 u11 11) u16 16),(R u39 Z1752 39),Z2681,Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2015 39),(R Z2906 u128 128),Z3937⟩,⟨Z1167,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),(R u63 Z3272 63),Z4063⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u84 Z1437 84),(R (R Z2459 u16 16) u47 47),Z3680⟩,⟨(R u15 Z620 15),(R u98 Z1827 98),Z2729,Z3842⟩,⟨(R u84 Z952 84),Z2053,Z2958,Z3959⟩,⟨(R u84 Z1214 84),Z2262,Z3359,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
