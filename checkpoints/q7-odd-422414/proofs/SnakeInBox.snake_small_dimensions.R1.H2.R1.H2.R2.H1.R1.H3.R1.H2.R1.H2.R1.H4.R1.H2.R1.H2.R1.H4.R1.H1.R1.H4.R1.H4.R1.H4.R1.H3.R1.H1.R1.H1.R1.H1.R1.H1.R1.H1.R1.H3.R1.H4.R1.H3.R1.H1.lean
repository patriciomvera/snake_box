import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136349106503696) (lf 548871) (lf 548871)) (lf 15637749927) (lf 7047028807) (lf 133605831098546)) (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751733905) (lf 102157552558725185994768402) (lf 3162371)) (node (node (lf 5838659591) (lf 133055269191766) (lf 5838659591) (lf 5838659591)) (lf 66524279136309) (lf 119311441666201) (lf 3359031)) (node (lf 14832345237) (lf 95509714816837451367415836) (lf 827491) (lf 3457383))) (node (node (node (lf 1543626759) (lf 10201415704) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 8560262142083443769480) (lf 139104933028053)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3211529)) (node (node (lf 1253401) (lf 16643981408) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 121510733439131) (lf 3309885)) (node (lf 12886179992) (lf 7084401006900703232156) (lf 7047274537) (lf 3482023))) (node (node (node (lf 1122313) (lf 10469818396) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 5436448781) (lf 136905574121656)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 48934106587207) (lf 3244315)) (node (node (lf 50031738724379) (lf 16241279082) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 68725987057741) (lf 3162439)) (node (lf 1417385) (lf 680003) (lf 1630362445917274154) (lf 3506553))) (node (node (node (lf 5033271307) (lf 14630469667) (lf 5033271307) (lf 5033271307)) (lf 166029074677774) (lf 1663119) (lf 139104597278908)) (node (node (lf 10182981059645553156114) (lf 835651) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501828646) (lf 53332287348821) (lf 3326245)) (node (lf 837755303000948874) (lf 1548349) (lf 6510338135) (lf 3490139)) (node (lf 100616656707719) (lf 1745101) (lf 7047094321) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 7047159881) (lf 66528306159669)) (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (lf 105564995911824) (lf 133605361361107) (lf 3260675)) (node (node (lf 100615582834835) (lf 14630559834) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 1117012018962530504) (lf 3506487)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 1876195) (lf 3391851))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 102266058326154) (lf 12175328511995280900106) (lf 9298276040562678857908)) (node (node (lf 10035389090457605734408) (lf 12483076154) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 133603213631667) (lf 7852433429) (lf 3457297)) (node (node (lf 10330573028832560988168) (lf 868453) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101717107875993) (lf 120960977617050) (lf 3408193)) (node (lf 319523) (lf 35738222010417) (lf 8121032745) (lf 3391859))) (node (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 15906480331) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 12617996333166656798742) (lf 3522845)) (node (node (lf 6107127819) (lf 138554706460786) (lf 6107127819) (lf 6107127819)) (lf 11584825526706189451290) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 1876141) (lf 1728707) (lf 7315742797) (lf 3375485))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 401453) (lf 6510223437) (lf 1056863)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 66526426882073) (lf 3424553)) (node (lf 981886983751221386) (lf 68723839311931) (lf 778327) (lf 3375457)) (node (lf 1384489) (lf 1630279) (lf 1657395038596497456) (lf 102264245534736)))) (node (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 14564270279) (lf 112434528969722038816768052)) (node (node (lf 1171471) (lf 15369420854) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 133605361344659) (lf 3350935)) (node (node (lf 118209782161559) (lf 133055537627226) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 51133398278219) (lf 3359035)) (node (lf 157236471218198) (lf 139100906021037) (lf 57731273482279) (lf 3178861))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 14698504331) (lf 66527500640313)) (node (node (lf 7674638247921714299016) (lf 133053390143546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061901273753084066) (lf 14295916693) (lf 3178773)) (node (node (lf 14563877013) (lf 16643981413) (lf 14563877013) (lf 14563877013)) (lf 136902151184565) (lf 1810525) (lf 3522881)) (node (lf 1368227) (lf 1441222253865271344) (lf 136355080077480) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 12483584058) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 14027432077) (lf 14020102025498824900700)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 119311441649815) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 121510733389981) (lf 3293523)) (node (lf 3691323431) (lf 630857) (lf 8389500973) (lf 3359103))) (node (node (node (lf 10403029131) (lf 868387) (lf 10403029131) (lf 10403029131)) (lf 532529) (lf 14027432081) (lf 8658067553)) (node (node (lf 3691192343) (lf 16912449603) (lf 3691192343) (lf 3691192343)) (lf 828762948696850582) (lf 66526963769417) (lf 3408175)) (node (lf 51131384569877) (lf 68723570860061) (lf 12987084341976450695248) (lf 3514795)) (node (lf 7046832169) (lf 14430052551) (lf 1666395641519816786) (lf 117657408552976)))) (node (node (node (node (lf 1105927) (lf 10201333784) (lf 1105927) (lf 1105927)) (lf 3959775243) (lf 15638077641) (lf 136905641320661)) (node (node (lf 122887) (lf 136351656640566) (lf 122887) (lf 122887)) (lf 63225610002451) (lf 8929206034056095482002) (lf 3514795)) (node (node (lf 963853893275631750) (lf 1876064) (lf 963853893275631750) (lf 963853893275631750)) (lf 94298575369917379513745432) (lf 12765570287955625000986) (lf 3506491)) (node (lf 12953297049) (lf 106115557073053) (lf 1612345298024710182) (lf 3285391))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 6241755211) (lf 13872528070709319761976)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 3825639475) (lf 16443482325) (lf 3375385)) (node (node (lf 1946378251) (lf 868454) (lf 1946378251) (lf 1946378251)) (lf 7084382990303170461848) (lf 53332555816989) (lf 3227973)) (node (lf 368681) (lf 106115490054320) (lf 59930564976683) (lf 3252619))) (node (node (node (lf 1138699) (lf 1335363) (lf 1138699) (lf 1138699)) (lf 2886000655) (lf 8707854109071898132620) (lf 139104664527069)) (node (node (lf 14161240211) (lf 1597536) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 972895731106496662) (lf 3195173)) (node (lf 120407060603019) (lf 103366643826842) (lf 1135028616763703500) (lf 3539287)) (node (lf 6912663591) (lf 1745091) (lf 130307430383788) (lf 3473791))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 35737416572945) (lf 63227757764691) (lf 8658034753)) (node (node (lf 3691175955) (lf 14362124374) (lf 3691175955) (lf 3691175955)) (lf 100617260679318) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 10537361557) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 89464347826477860678582280) (lf 963880284776317062) (lf 134706483585203) (lf 15369109520))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548129792016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 5973352521) (lf 2007157)) (node (node (lf 9887797121270329483274) (lf 105565330604086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 105564995944616) (lf 102158438002440724053245970) (lf 3187075)) (node (node (lf 5838921751) (lf 136353804124246) (lf 5838921751) (lf 5838921751)) (lf 35737953558569) (lf 136903762043033) (lf 3408183)) (node (lf 12684861581) (lf 95509714830349899516968988) (lf 860261) (lf 3539303))) (node (node (node (lf 2617368583) (lf 133051108442136) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 1663051) (lf 139104933028021)) (node (node (lf 44533509398543) (lf 117660227125306) (lf 44533509398543) (lf 44533509398543)) (lf 102816619602099) (lf 7852466261) (lf 3227913)) (node (node (lf 48929945346057) (lf 16912449632) (lf 48929945346057) (lf 48929945346057)) (lf 106115288719529) (lf 121510733373595) (lf 3326269)) (node (lf 12886179984) (lf 9298010295745849426076) (lf 66527500755017) (lf 3506545))) (node (node (node (lf 9740205143287027277830) (lf 10469851164) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 15906218155) (lf 7315628109) (lf 136905573990584)) (node (node (lf 5570256915) (lf 15369502784) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 48934106587159) (lf 3375389)) (node (node (lf 3959644179) (lf 16643981418) (lf 3959644179) (lf 3959644179)) (lf 33539064487963) (lf 53332555702301) (lf 3211591)) (node (lf 1482921) (lf 811075) (lf 1630361895557480490) (lf 3539321))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 1630351) (lf 139104060407996)) (node (node (lf 954848893111279762) (lf 1597542) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828630) (lf 53332287348809) (lf 3162407)) (node (lf 981870491076804746) (lf 35738222026805) (lf 794719) (lf 3244381)) (node (lf 100066833784994) (lf 1876173) (lf 1657395038865129552) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 15637881001) (lf 5973286921) (lf 68727329415253)) (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 133605361377491) (lf 3285391)) (node (node (lf 118207768879251) (lf 15369715802) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 977398781112287384) (lf 3522871)) (node (lf 1812127759) (lf 139101174472891) (lf 1908965) (lf 3441003))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 14698520779) (lf 2039929)) (node (node (lf 11879456911) (lf 15369453626) (lf 11879456911) (lf 11879456911)) (lf 133602945163411) (lf 14564368595) (lf 3490065)) (node (node (lf 10268893333) (lf 1876074) (lf 10268893333) (lf 10268893333)) (lf 136901614297257) (lf 120960977551514) (lf 3440961)) (node (lf 352291) (lf 11806492703664571351088) (lf 108807751456828358694338600) (lf 3424627))) (node (node (node (lf 110510650499207) (lf 12214255651) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 13758980237) (lf 2072701)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 12617996332616565440534) (lf 3359007)) (node (node (lf 6107389979) (lf 138555109113976) (lf 6107389979) (lf 6107389979)) (lf 1414163272303001642) (lf 139103053766869) (lf 3244363)) (node (lf 1876149) (lf 1859779) (lf 7315742765) (lf 3391869))) (node (node (node (lf 5033385995) (lf 1335397) (lf 5033385995) (lf 5033385995)) (lf 4362477609) (lf 6510223433) (lf 25636634718)) (node (node (lf 1677910035) (lf 16241942642) (lf 1677910035) (lf 1677910035)) (lf 101717107957911) (lf 66526963769429) (lf 3162411)) (node (lf 1286173) (lf 33539064504349) (lf 53332555800657) (lf 3408225)) (node (lf 3825541159) (lf 56630687899719) (lf 1990771) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 3959791659) (lf 15638012103) (lf 112434676543674628493180980)) (node (node (lf 1140973579) (lf 12214648886) (lf 1140973579) (lf 1140973579)) (lf 63225475784723) (lf 8043744303020015894674) (lf 3416479)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 51133398278171) (lf 3391803)) (node (lf 157236471218190) (lf 139100906021021) (lf 1612345848116297798) (lf 3244397))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 981896882577490058) (lf 13872528070710125199448)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 8929043885775664726162) (lf 14832836821) (lf 3277077)) (node (node (lf 7969822186296669536392) (lf 16644874360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 53332555817045) (lf 3547567)) (node (lf 1400995) (lf 12953559225) (lf 128108407095464) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 3288686631) (lf 15906611405) (lf 14020102025498824900668)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 118211661586583) (lf 3490079)) (node (lf 102814874558611) (lf 103916399648939) (lf 139103053766813) (lf 3359063)) (node (lf 6912548903) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 3383707))) (node (node (node (lf 11476770955) (lf 1335402) (lf 11476770955) (lf 11476770955)) (lf 401425) (lf 14027399313) (lf 8658067521)) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (lf 101167352135846) (lf 53332287234073) (lf 3440943)) (node (lf 10478164980977407000588) (lf 35738221977629) (lf 12987084341976450662480) (lf 3539297)) (node (lf 3825541129) (lf 13490512007) (lf 1666395641519816754) (lf 119856431841296)))) (node (node (node (node (lf 1006706695) (lf 10201374744) (lf 1006706695) (lf 1006706695)) (lf 7181131819) (lf 15638143177) (lf 136905641320629)) (node (node (lf 9731956875) (lf 138550679928886) (lf 9731956875) (lf 9731956875)) (lf 63225878437907) (lf 5973385299) (lf 3547567)) (node (node (lf 963870386017198226) (lf 835680) (lf 963870386017198226) (lf 963870386017198226)) (lf 94300641405253634983526424) (lf 12765570287955624935450) (lf 3522875)) (node (lf 12953297041) (lf 139101174472877) (lf 1908841) (lf 3375473))) (node (node (node (lf 13355901063) (lf 10469769244) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 7315497035) (lf 136905641238713)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 14832803989) (lf 3424537)) (node (node (lf 3959660571) (lf 16241279078) (lf 3959660571) (lf 3959660571)) (lf 9150418326558640242840) (lf 68725718605853) (lf 3260741)) (node (lf 10773348927599370633250) (lf 1597507) (lf 58830516477995) (lf 3375481))) (node (node (node (lf 1006739467) (lf 1597603) (lf 1006739467) (lf 1006739467)) (lf 166029477363750) (lf 1712331) (lf 139104664395965)) (node (node (lf 14161436819) (lf 1876035) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 118761685827734) (lf 3227941)) (node (lf 120409073885339) (lf 103366643761306) (lf 995415378645057692) (lf 3211609)) (node (lf 6912532487) (lf 1679561) (lf 7315726417) (lf 3506559))) (node (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (lf 4362477609) (lf 63228026216531) (lf 1056865)) (node (node (lf 5838659603) (lf 15369683030) (lf 5838659603) (lf 5838659603)) (lf 1515577) (lf 136903762043093) (lf 3162419)) (node (lf 12684861595) (lf 68723839311901) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 11879653543) (lf 1646665) (lf 134156727894226) (lf 9664512016))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 7047094345) (lf 68727597867123)) (node (node (lf 9887797121271134789642) (lf 12214362166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318323159184) (lf 120410953392339) (lf 3195139)) (node (node (lf 47832446984199) (lf 138552827412566) (lf 47832446984199) (lf 47832446984199)) (lf 35737953558553) (lf 136903762026649) (lf 3424567)) (node (lf 14832607389) (lf 106115557187765) (lf 893029) (lf 3309929))) (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (lf 102266125508770) (lf 58829979607051) (lf 9150688575524852891828)) (node (node (lf 10035389090457605750796) (lf 119859250413626) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945179827) (lf 7852499029) (lf 3244301)) (node (node (lf 48932092846103) (lf 835685) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719513) (lf 120410684874907) (lf 3350935)) (node (lf 12886147216) (lf 9298023808193998979228) (lf 66527500754985) (lf 3539313))) (node (node (node (lf 9740205152083657170950) (lf 133051376877596) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12685025453) (lf 7315496973) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 12885737536) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 12617996333166656897094) (lf 3391773)) (node (node (lf 6107127827) (lf 16912449642) (lf 6107127827) (lf 6107127827)) (lf 33539064422427) (lf 68725987057693) (lf 3342663)) (node (lf 1876137) (lf 1630403) (lf 1941613) (lf 3187075))) (node (node (node (lf 2885804043) (lf 786467) (lf 2885804043) (lf 2885804043)) (lf 4362477613) (lf 114362766901390) (lf 1139544861982818492)) (node (node (lf 954862087250813074) (lf 868419) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 66526963769431) (lf 3211559)) (node (lf 981886983818403986) (lf 35738222026797) (lf 6376087639) (lf 3342685)) (node (lf 92370185240710) (lf 1876181) (lf 1657395038865129520) (lf 10939924496)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 7047028745) (lf 68727597867093)) (node (node (lf 112710479126669) (lf 12214599734) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 120410953375891) (lf 3293443)) (node (node (lf 100615582834823) (lf 14630568026) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 1117012018828214424) (lf 3211577)) (node (lf 157231907782670) (lf 139100906021045) (lf 1941733) (lf 3457387))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 13758980235) (lf 66528306077753)) (node (node (lf 11879456909) (lf 12483084346) (lf 11879456909) (lf 11879456909)) (lf 133603213598867) (lf 14832804051) (lf 3522833)) (node (node (lf 12416393367) (lf 16241279077) (lf 12416393367) (lf 12416393367)) (lf 136901614297241) (lf 990912328639266970) (lf 3473729)) (node (lf 417827) (lf 1441222253865304120) (lf 136904835670185) (lf 3473779))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 14832771277) (lf 68727329235005)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 119311441748167) (lf 3408159)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 121510733455517) (lf 3342667)) (node (lf 1026919682631073954) (lf 598083) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 5033517067) (lf 835619) (lf 5033517067) (lf 5033517067)) (lf 401449) (lf 53331750363153) (lf 8658067577)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 53332287332377) (lf 3309867)) (node (lf 51129237069845) (lf 68723570860085) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 2751782921) (lf 12027664485213765386246) (lf 64329148555315) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 7181017131) (lf 13490512009) (lf 112434676557187076642734132)) (node (node (lf 139279) (lf 12214681654) (lf 139279) (lf 139279)) (lf 32439284424723) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 118209782145159) (lf 138553095848026) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023593) (lf 50033349713947) (lf 3440955)) (node (lf 157236471185422) (lf 106115557138589) (lf 1612345848116297766) (lf 3309933))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 1679437) (lf 13872528070710125199416)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 8929061900174174208146) (lf 16443449557) (lf 3211543)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 53332555817037) (lf 3178821)) (node (lf 1466531) (lf 12953559217) (lf 59930565173323) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 12886237248) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288686607) (lf 14832738445) (lf 14020102025498824769596)) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3522847)) (node (lf 120407060603027) (lf 103916399648923) (lf 139103053717661) (lf 3424599)) (node (lf 56628540153895) (lf 1646787) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 35737416605713) (lf 114912656949392) (lf 1056889)) (node (node (lf 30238247673863) (lf 119861129461846) (lf 30238247673863) (lf 30238247673863)) (lf 101167352135830) (lf 66526963769369) (lf 3457327)) (node (lf 10478164998020038606868) (lf 68723839311925) (lf 1859683) (lf 3162467)) (node (lf 7046897705) (lf 118210990497927) (lf 1666395641519685682) (lf 9664462864)))) (node (node (node (node (lf 1543577607) (lf 15369175064) (lf 1543577607) (lf 1543577607)) (lf 7181000715) (lf 14564270217) (lf 139104664576213)) (node (node (lf 9731956871) (lf 105565599039546) (lf 9731956871) (lf 9731956871)) (lf 92484965266054652776169490) (lf 6241820755) (lf 3383707)) (node (node (lf 963870386017198214) (lf 868448) (lf 963870386017198214) (lf 963870386017198214)) (lf 94300641436780481642561560) (lf 12765570287405265141786) (lf 3244349)) (node (lf 12953264273) (lf 139101174472861) (lf 8121032807) (lf 3408241))) (node (node (node (lf 13356032135) (lf 10469810204) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 5167996941) (lf 136905641107641)) (node (node (lf 3422740499) (lf 119859653066816) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 16443416725) (lf 3490073)) (node (node (lf 6107144219) (lf 16643981414) (lf 6107144219) (lf 6107144219)) (lf 9150449853405299277976) (lf 68725987057749) (lf 3293509)) (node (lf 1384611) (lf 581699) (lf 1630362445917470794) (lf 3424633))) (node (node (node (lf 1812045835) (lf 14362001443) (lf 1812045835) (lf 1812045835)) (lf 166029477363726) (lf 1712327) (lf 139104597410012)) (node (node (lf 46731190542357) (lf 1597541) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 118211594469526) (lf 3260709)) (node (lf 120409073868947) (lf 846779546229620890) (lf 1135028616360984732) (lf 3359067)) (node (lf 56628540137479) (lf 1745097) (lf 7315726385) (lf 3539327))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (lf 4362477585) (lf 63227757748243) (lf 1056833)) (node (node (lf 47832446984211) (lf 14362132566) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 119311441764505) (lf 3277107)) (node (lf 14832345243) (lf 68723570810909) (lf 125359560868002) (lf 3408231)) (node (lf 12416524455) (lf 5436416071) (lf 134156727894194) (lf 9664544784))))) (node (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 5436416009) (lf 66528306159701)) (node (node (lf 86321394720907) (lf 13087719478) (lf 86321394720907) (lf 86321394720907)) (lf 105564995944592) (lf 133605092925651) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 14630518874) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524816023607) (lf 136903761928345) (lf 3473719)) (node (lf 121508719730837) (lf 106115557187757) (lf 958565) (lf 3342697))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 94569476931722) (lf 12175256454401242972170) (lf 9298262528114529304756)) (node (node (lf 10035389090457605750792) (lf 12483035194) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 102816619585683) (lf 6241820693) (lf 3326221)) (node (node (lf 10330573028832560988180) (lf 1876070) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136902151184567) (lf 120960977617098) (lf 3375425)) (node (lf 1335331) (lf 1581121) (lf 8121032777) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 14832738507) (lf 136904768684216)) (node (node (lf 82814444134824463330082835) (lf 12885770304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058227) (lf 12617996333166656897046) (lf 3490077)) (node (node (lf 3959644171) (lf 136355683172466) (lf 3959644171) (lf 3959644171)) (lf 32439015923739) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 1482925) (lf 1663171) (lf 8389501035) (lf 3219847))) (node (node (node (lf 5033287691) (lf 1335392) (lf 5033287691) (lf 5033287691)) (lf 3288702993) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 954862087519248530) (lf 1597546) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 53332287348761) (lf 3309863)) (node (lf 981886983818403978) (lf 35738222026781) (lf 778331) (lf 3318163)) (node (lf 100066766635142) (lf 1026937276964864194) (lf 1657395038864932912) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 8560118009301034123400) (lf 14027399367) (lf 68727597867061)) (node (node (lf 918828892453707914) (lf 12214640694) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 133605092909203) (lf 3326211)) (node (node (lf 118207768879239) (lf 14630600794) (lf 118207768879239) (lf 118207768879239)) (lf 35737953542169) (lf 1794139) (lf 3277113)) (node (lf 1288081172219478030) (lf 103916399599773) (lf 2007269) (lf 3539307))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 120410282221707) (lf 66528305946681)) (node (node (lf 14027202705) (lf 12483117114) (lf 14027202705) (lf 14027202705)) (lf 6863008549520194945170) (lf 16443416787) (lf 3490067)) (node (node (lf 14563877015) (lf 16242221170) (lf 14563877015) (lf 14563877015)) (lf 106115288703129) (lf 120410617757850) (lf 3506497)) (node (lf 811043) (lf 1441222253865304112) (lf 136355080077512) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 12482723875) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 15906513101) (lf 68726792364093)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 119311441748119) (lf 3440927)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 139103053766861) (lf 3162451)) (node (lf 1368103) (lf 630851) (lf 8389501005) (lf 3473789))) (node (node (node (lf 9597722763) (lf 1335398) (lf 9597722763) (lf 9597722763)) (lf 4362477585) (lf 6510223377) (lf 1056893)) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (lf 100617327796375) (lf 66526426865689) (lf 3359023)) (node (lf 51129237069837) (lf 68723570860077) (lf 12987084341976450695256) (lf 3490145)) (node (lf 3825606697) (lf 12027736542807803314182) (lf 64329148424243) (lf 13087408144)))) (node (node (node (node (lf 873787397950750854) (lf 119856968712216) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831877675) (lf 14564335817) (lf 139104933028083)) (node (node (lf 122891) (lf 133053121708086) (lf 122891) (lf 122891)) (lf 63225878470707) (lf 8929206032956583854226) (lf 3482023)) (node (node (lf 819738705199775878) (lf 827488) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023577) (lf 12765570287955625001034) (lf 3473723)) (node (lf 10537345169) (lf 139101174472885) (lf 1612345848116068390) (lf 3342701))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 4094009357) (lf 5436448843) (lf 13872528070710125068344)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14564368533) (lf 3277079)) (node (node (lf 1946378259) (lf 16913309820) (lf 1946378259) (lf 1946378259)) (lf 136902151184537) (lf 68725987057755) (lf 3195205)) (node (lf 1859747) (lf 12953526449) (lf 59930565173291) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 1597475) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288653839) (lf 15906480269) (lf 14020102025498287898684)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 118761685926038) (lf 3178789)) (node (lf 102814874558603) (lf 103366643826858) (lf 139103053652125) (lf 3490135)) (node (lf 3691307015) (lf 1679555) (lf 138554371768524) (lf 3441023))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 4362477613) (lf 1728595) (lf 8658034785)) (node (node (lf 47832447000599) (lf 14362083414) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 66526426767385) (lf 3506479)) (node (lf 10478164998020038606860) (lf 35738221912093) (lf 63229100089443) (lf 3309923)) (node (lf 7046766601) (lf 14430036103) (lf 1666395090623021106) (lf 9664503824)))) (node (node (node (node (lf 2617319431) (lf 10201382936) (lf 2617319431) (lf 2617319431)) (lf 58827831861259) (lf 15638012041) (lf 139104664576181)) (node (node (lf 79174434898054) (lf 12482797626) (lf 79174434898054) (lf 79174434898054)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3178761)) (node (node (lf 963870385950048390) (lf 16241279072) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288719541) (lf 121510733439179) (lf 3277117)) (node (lf 10470228112) (lf 139100905906333) (lf 7047274569) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 15369207836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 6241787981) (lf 136905574121688)) (node (node (lf 5570224147) (lf 12885688384) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 1761367) (lf 3522841)) (node (node (lf 32437539397643) (lf 16912449638) (lf 32437539397643) (lf 32437539397643)) (lf 1531963) (lf 53332555767837) (lf 3342661)) (node (lf 1417379) (lf 614467) (lf 1630362445917470762) (lf 3449251))) (node (node (node (lf 2885787659) (lf 14362632278) (lf 2885787659) (lf 2885787659)) (lf 166029477330958) (lf 1663175) (lf 139104597409980)) (node (node (lf 46732801187861) (lf 1876163) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 1777753) (lf 3309861)) (node (lf 120409073868939) (lf 102816283967642) (lf 6510338139) (lf 3391835)) (node (lf 88859811120682653817520134) (lf 1876169) (lf 7315529777) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (lf 106114751766673) (lf 63228026183699) (lf 8657838145)) (node (node (lf 3691175943) (lf 14362165334) (lf 3691175943) (lf 3691175943)) (lf 31339772813337) (lf 136903762043081) (lf 3309875)) (node (lf 121506572230805) (lf 95507501207548606221221916) (lf 1876069) (lf 3424615)) (node (lf 11342766217) (lf 5973286983) (lf 134156727763122) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd24a6c48b09a9 0x16142e9494f84e6 0x9cc13887ea92a3 0xef41e1859292a7) (w 0x6a40d7859492ab 0x256620b83e692af 0x1dea4adc09504b9 0x1f4c365495d8fa6)) (q (w 0x1bca4afc7270d97 0x167449049618f7e 0x13d440f49639236 0x1c9a4b3c59d12cb) (w 0x52c0c849698fa6 0x244c459855f12d7 0x25be03c809e92db 0x1cc24b8c0d106b1))) (q (q (w 0x259448d47318d36 0x1a643974965927a 0x1ef24b9c6d30762 0x1cae39589758f7e) (w 0x229a4bbc27d0761 0x105c28649798296 0x140628083e692f7 0x1eea4bec7d30ddd)) (q (w 0x1efc3b6497f8d96 0x15cc3dec7bd1303 0x26162b185729307 0x22b24c3c59d0c65) (w 0x1da24c4c90d0296 0x1f6c335498b8d96 0x263e3698699131b 0x1f443354991832a)))) (q (q (q (w 0x26563dd89938d3a 0x26124cbc7d30f75 0x1f4c3e849999316 0x15cc4cdc66b0ed2) (w 0x267e3e98710933b 0x1b7a4d0c46f0ff5 0xf4c0dd873d0ece 0x26964ca86369347)) (q (w 0x16643c0c6970f01 0x26a60fe82f4934f 0x261a4ccc9990321 0x25a437749ab932a) (w 0x25a64cb87008ddf 0xbd24cbc9950c69 0x122c29349ad85f6 0x26c63e9879a935f))) (q (q (w 0x167433585e90fa2 0x11c423983e68fa3 0x1b5634d86d49367 0x1ee43c949b58326) (w 0x174e1e985d30e72 0x1e8c355c7710d55 0x26de0ec825a8f27 0xd5a4dcc97d0f35)) (q (w 0x9c41d849bb8552 0x1bd43d086d0937b 0x270607482f4937f 0x270e2cc81cf05f1) (w 0x136a4e2c46f0ae5 0x52c0c949c7821e 0x1bc14482509393 0x3c0e680790136))))) (q (q (q (q (w 0x158c2b3890680df 0x273610d825c9397 0x15cc4e7c6310bd1 0x1c9c3b4879b0762) (w 0x6d4156801693a3 0x1bee3e286fa93a7 0x27560dd829f0dae 0xeaa4ebc30705c1)) (q (w 0xb3c31449d986d2 0x183c1b6865293b7 0x16a42f249dd8cda 0xbc02b49df84da) (w 0x103c20b84da93c3 0x1dee4d8877a881f 0x6524d8c9bf0325 0xb1415749e381e2))) (q (q (w 0x8fc121865e93cb 0x27a64cf872693cf 0x97a4f5c199117d 0x1b444f6c6970dea) (w 0x191a4f8c19513df 0x257c0ca49f38a06 0xe2445a49f5875e 0xcbc0e649f7919a)) (q (w 0xe741c9889c93f3 0x217c00b49f793ee 0x1dc43b749fb91a2 0x15c44ffc72f13fb) (w 0x1a5634a87049403 0x63c501c98b0ae1 0x1f343944a058ac6 0x1f4c3ae4a078f96)))) (q (q (q (w 0x1a6438c475d8ed2 0x282e3e687129413 0x28243b04a0d8d9a 0x235443180169413) (w 0x21fc479801690c7 0x22e442a801691e7 0x219c46c801690ab 0x2284428801690cf)) (q (w 0x1f5e3eb866a90a3 0x14aa4fcc33313f1 0x1402507c54f0856 0x27fc1d7450189fa) (w 0x284634b86f493ff 0xb924f6c9ed0e59 0x340b24a1385f6 0x540b0416582ce))) (q (q (w 0xf2429341678022 0x1f4c3804a15878e 0x285e4b482e48e03 0x1c9a50cc72b0c6d) (w 0x16f2380c2e50e02 0x1c2250dc5810b0a 0x1b4c1728a1d8d32 0x16342c7865c943f)) (q (w 0x288e3df87549443 0x289e2648a258d9e 0x1b3a3a9c7d30ea5 0x1a6c3d24a298d2a) (w 0x264c3934a2b8bd2 0x5a517c3af145b 0x1f62426c887109a 0x28c633586f50f42)))))) (q (q (q (q (q (w 0x1a6c37c4a3384be 0x22241838902946b 0x153c1f34a379176 0x222427288989473) (w 0x1d4c3b44a3b911a 0x28fe3e687ca947b 0x190a34cc6990da5 0x8040e646d38a06)) (q (w 0x290e10386409483 0x223445f83071241 0x1c343e386d8948b 0x21fc4fc4a478376) (w 0x29261c3838b126e 0x1b74150868b0df9 0x23ec42f81cc8d17 0x292e39a83d290bf))) (q (q (w 0x29360d981b506ad 0x293e2c6858f0cbd 0x7324fcca4d13f2 0x27e443fc93710fe) (w 0x1b82199c32f0666 0x14aa348c1bb0d22 0x185c32146e18862 0xee411e8356949b)) (q (w 0x186c5204a51870e 0x6c432186470b1e 0x29062c785fc8c37 0xe2c1ac4a538b12) (w 0x295e4cd857094ab 0x97c52cc97d0ed1 0x297624684d694b7 0x297e0d881b505f1)))) (q (q (q (w 0x29861e283c909b9 0xb9c1a68a0b0e05 0x299630b85fc94c7 0x1d7a533c9ed075d) (w 0x185c31f4a698f9a 0x19c4336892094d7 0x19d433d892094db 0x6364f7818c94df)) (q (w 0x39a382c9610e09 0x61e16884bb030e 0x652168c3c507f1 0xfe637a86970da2) (w 0x243237ac4310a4d 0xd9c424496188f6 0xdec51749ef86d2 0x22b41b3884094e3))) (q (q (w 0x210c1bd894494e7 0x29de2ce859694eb 0x17a24b9c9730329 0x291c18d4a798ef6) (w 0x297c00b431b9262 0x5fc0734a4794c2 0x23da0bfc0cb0976 0x246a52fc5690ac6)) (q (w 0x15dc48e4a7b8ac6 0x29fe2b1891f14fb 0x2462540c2c901cd 0x4f44834a838ac6) (w 0x163c2fd4a859076 0x6c40f24a878b12 0x22b409d884083cb 0x1f6e3b887da9513))))) (q (q (q (q (w 0x2a2e1c282a306ad 0x2a362c5858f0c81 0x2a3e08482a705e9 0x241a548c6970f3d) (w 0x2a4e41d89230a76 0x11d61ee83e108e9 0xdc454ac21b069d 0x7040e3833a952f)) (q (w 0x2a6e1ac88a69533 0x19a413789ed0761 0x2a7e4dc85e4953b 0x67a3d5c7bf0f55) (w 0x1f4c3d34aa182b6 0x78e0fe81e28f4f 0xeb23e9c3f7007d 0x2432551c655140e))) (q (q (w 0x2a72552c88b03b2 0x12141f34a9d83b2 0x1f343814aa78842 0xb341ac4aa98f52) (w 0x8fc1134aab858a 0x1a02556c35906be 0xc36b8aaf8f8a 0x85410e8ab18376)) (q (w 0x2ad630386369567 0x1ea255bc4f50c6d 0x1e9c3dd47a98f9a 0x2aee39383ae9573) (w 0x2af64a18307118d 0xeba55fc4230b79 0xa560c25d0dde 0x1e72340c6830d02)))) (q (q (q (w 0x18142fa4683947e 0xb944b486389587 0x2b163e686f092d3 0x12b42ae4ac78e26) (w 0xc1418388249593 0x27a64f4834e9597 0x982566c21b1165 0x1a6c38d4acf83b2)) (q (w 0x1c6e30286548d37 0x166255bc30d156d 0x267c3e44ad183b2 0x2b561af88a695a7) (w 0x17a256bc3070761 0x18e256cc46f04e6 0x1a5c3964adb8b3a 0x2b76301865c8e5b))) (q (q (w 0x1cb61d8872d0f3d 0x2b7e30183610cc1 0x2232570c5631031 0x152c51c4ae38ac6) (w 0x972572c5271473 0x2a7e334894f153e 0x1892573c56310cd 0xb2c3304ae9896a)) (q (w 0x17c42e28adc95d7 0x2bb604a87f495bb 0x2bbe29886030cc1 0x2472578c15d0a51) (w 0x1e843c64af38ac6 0x197257bc71715eb 0xd3257cc66305a6 0x1f343c44afb852e))))))) (q (q (q (q (q (q (w 0xd3c57b85be95fb 0x2bfe257849495ef 0xd3a580c5770b85 0x2c0e34983610e26) (w 0x972582c69b0695 0x2b143c449b99372 0x2b162e1825d0f13 0x14ba583c4b90cc5)) (q (w 0x1d3a584c3c70792 0x2c2e39a874f8f8a 0x2ab23a3c7c50e8d 0x2c361af8aad8366) (w 0x1982587c66912ed 0x19a456d4b118716 0x2c4e2e3865695b7 0x232a58ac28b05e9))) (q (q (w 0xfc426d4b17861a 0x2c6e2b188be9633 0x179a58ec48b0a5d 0x1efc3bf4b1f8b8e) (w 0x26a64d481e48eff 0x2c8623283f107cd 0xf9a591c3711061 0xf42324b258966)) (q (w 0x18fc4654b27806a 0x135a594c6030c0a 0x111c2944b2b8822 0x2cbe21583e6965b) (w 0x2cc625a841d07cd 0xbec18682f71105 0x2cd61fb84dc9667 0xbe2382c70504b5)))) (q (q (q (w 0x70419e4b378516 0x2cee10d889c9673 0x18fc32382cf0c4d 0x96c2c885be967b) (w 0x1e6c378878d0bca 0x1c5c34e86930d2e 0x171c1a787110e26 0x1a4e10d866906e2)) (q (w 0xa1e14481c1050d 0x231a144c28b06bd 0x16f234bc8c50aee 0x166c323469d95ba) (w 0x82c2d9471185f6 0x1be238bc63f0c86 0x7f40f246f99456 0x28ae4d482f88f1b))) (q (q (w 0x20264098809002d 0xf4c0018aaf0e69 0xa3414a8ab08e6b 0x76453c8594955f) (w 0xb4c3144a798b3a 0x19a453c4add8cb6 0x6f60de801694f3 0x2cfe31f858f1679)) (q (w 0x17f25a0c21b15ed 0xaa417c4b438aea 0x12d42ec865c968b 0xaa41af4b4787ce) (w 0x2d2e1c3835a9693 0xb9a5a6c4b50cb9 0x16b431f47058e0a 0x15f62c4857c969f))))) (q (q (q (q (w 0x14e0e2805307cd 0x27fe33f89ff0add 0x271a5a8c7710f45 0x12e42fd49c78a02) (w 0x2d56244852916a7 0x82e31f820b0c85 0x1f9a595cb2b09b9 0x1a2c0dd4b57812a)) (q (w 0x113422a80b08d17 0x111411d89a296b3 0x195c18883150952 0xeb40ba81770caa) (w 0x1b0e39386c30f92 0x6445adc98b0add 0x2cb6596852e96bb 0x2d7e2b480f30321))) (q (q (w 0x1b325b0c2a90c01 0x18144d24b638f9a 0x2d9e4cd856e96cb 0x1b0a5b4ca690fa9) (w 0x1b0e33c837b027a 0x4ec5af8a0d069d 0xb8c514819496d7 0x19cc1bd83ac96db)) (q (w 0xb2c2fc862496df 0x19e450c83ac96e3 0x170c1a385f69433 0x2dd62e385bc96e7) (w 0xc6018841500ad 0x2d8c3af4b778412 0x52c28d896b0ebf 0x1f663ec866a96c7)))) (q (q (q (w 0x4ec0c84b798f42 0x13d44c1863896f7 0x1d742b749838b3a 0x1c943a6475d8a32) (w 0x10a600184290d1e 0x17f23b7cb510edd 0x11ac2f14b518552 0x28743ab4b7d8b3e)) (q (w 0x2dfe4c78190943b 0xb8a5c0c36106b5 0x26042b74a299452 0x28940ca47558eaa) (w 0x137c4ce4981898e 0x40c5138190944b 0x2e0e27a856e944f 0x7925c2c53116cd))) (q (q (w 0x1f543354b8783f6 0x1f2c5c4c7cd0fab 0x2e2e0a58b7e8f97 0x1d5a5c6c0911321) (w 0x13243edc66b0fb6 0x2e462a28b66971f 0x19425c9c53716cd 0x1cfc1e94b958f96)) (q (w 0x2e5e29b8a568e7f 0x2e3a3abc7710ead 0x1a6c3ee4b8f8206 0x2dba5ccc66b06a2) (w 0x1ccc3854b6f8e62 0x19ac17187dd0e17 0x2e7607b830d1737 0x2e7e26a803b09ad)))))) (q (q (q (q (q (w 0x64a024c0490161 0xec17b4ba19316 0x2de43cf4ba3807a 0x7925bcc5e30f3f) (w 0x2e9617982f50072 0x6425d3c14b1731 0x265431c4ba98206 0x1cf43b387b4932b)) (q (w 0x164a5d5c3d30c26 0x288c2634bad8b3a 0xc8c1794baf8eda 0x1ce639c83d29763) (w 0x1c4a5d9c10305c5 0x2e261a787139712 0x19725dac2d306b1 0x157c5c94bb78c2e))) (q (q (w 0x2ee60a583509727 0x2d9a5ddc3e909b1 0x16ca5dec53109be 0x2f063238bbf8402) (w 0x146a5e1cbbf05ed 0x1cf41e94bc58296 0x180416586288e7b 0x8d42e94bc78bf6)) (q (w 0x174e3de8632846b 0x190a585cb0b07a5 0x1dc43b04bc98a0a 0x2f2e0af852e8ec3) (w 0x295a389c7130699 0x2da428c4bcd8a62 0xe241ac4b698cd6 0x2f4618283b0979f)))) (q (q (q (w 0x2f4e17a803905e5 0x27825eac3270c85 0x33454049e183fe 0x15f60db857c9503) (w 0x79a15ac1b50569 0xf2424941e78362 0x18962c786248927 0xaca313c58f0c4d)) (q (w 0xf2424b42b3836a 0x8960d98224892f 0x1252113c1b3044d 0xf2424c44958792) (w 0xac60da82b08933 0x276a157c1b5055d 0x163c31449db8b1e 0x8a60d982288c53))) (q (q (w 0x1762219c3c70865 0x162c2d845d98b1a 0x16be2c585ae8b63 0x175a2d9c58b0b65) (w 0x6d44f245d78b1a 0x2f5e1d3895293cb 0x2cc20f1c1b103c5 0xf2457f4b318b1e)) (q (w 0x2ba62c78ae895ff 0x2b725b8c58f16e1 0x19d44c34add8972 0x184e2c38612930f) (w 0x109a5ecc67f1309 0x6ac1104427877e 0x16ae2c185aa8443 0x184230ac5870c29))))) (q (q (q (q (w 0x6b415046118b0e 0xa7e0d6829e8543 0x120214ec1ad0539 0xf0424144818782) (w 0x77e0d481de8907 0xfb21f7c3bd07dd 0x6bc2bd43ed877a 0x15e60d785788af7)) (q (w 0x2ada4f1c56313c5 0x159c4b54ab78cee 0x271633d89c492d7 0xcca4efc67513bd) (w 0x6b44ea43339492 0xc6e43c831a93ab 0x10a2524c3171665 0x6ac5594429877e))) (q (q (w 0x26662b189989567 0x2e5a3aec55f0eb9 0x19dc4c14b338ac6 0x274633c89d09307) (w 0xa346c68d0005 0x1a14001468f8d1e 0x1a1e34380028d0b 0x31a001c6890005)) (q (w 0x1b5c0dd40c78d5e 0x1abe36c81ba8d13 0x6ea36bc6db0375 0x1b7c0dd46d98dba) (w 0x7e637481f88377 0xf4a36dc73707a5 0x1f7433543d38e76 0x1b163e686c48cd7)))) (q (q (q (w 0x7e235dc7bf0d75 0x1e8435441f98f7e 0x1af63b886bc8d53 0x31a363c7710d8d) (w 0x1ccc35640c78ee2 0x1afe39986be8d5b 0x1dd2364c7330d91 0x1f143a046dd8f8a)) (q (w 0x1b8e3e286e28dbf 0x1d22374c7c50dd5 0x1f1c34246eb8f8e 0x1abe3e386ae8d0b) (w 0x1a8a36dc7c70db5 0x1ee434346a38f72 0x1b5e3dc86d68d0f 0xa399c7b90e71))) (q (q (w 0x1e6436c40038f32 0xf4e3cc83d28db3 0x1a3239bc7670ea1 0x1d9c39e468d8ece) (w 0x1a9e39286a68e73 0x1a3a391c7250e45 0x6c400b468f8e4a 0x6de0db80168363)) (q (w 0x5a0d3c1a7002d 0x6d400b41b38366 0x6fe0df8016836b 0x5a392c859002d) (w 0x21bc00b473b90d6 0x1d0643b80168e7b 0x5a3a4c82b002d 0x21cc00b475190f6)))))))) (q (q (q (q (q (q (q (w 0x5e3f280168ecf 0x732004c0090399 0x4c0e6400f801e 0x73642d81cc8027) (w 0x15e22bdc3c30af5 0x16042bd45798786 0x15e62c085788af7 0x2dc22bec3cb0af9)) (q (w 0x163c56e4771895e 0x6de1e581b68eeb 0x1c920d3c857034d 0x237439d43bb8776) (w 0x73646f81cc8e4b 0x1cf239dc44f0bb1 0x23ac3a0473d91c6 0x1d2641a87488e83))) (q (q (w 0x1d9a3a8c8ef0ea1 0x1fbc00b476791ce 0x1e6633989d8802f 0x2ea23d0c38b13f1) (w 0x159c5b147b98ad2 0x1f163388b928f7f 0x2cca3e3c569171d 0xbac4f247cd8ce2)) (q (w 0x3c00481b48fbb 0x20ae21184648fcb 0x17f241ac3670759 0x268a42cc49301b6) (w 0x16944d1485b8806 0x171c328486b8b46 0x21ce03d822690df 0x21de1ac8357038e)))) (q (q (q (w 0x21ee00380d51455 0x237e1ac807b02c5 0x238e00680d91619 0xeba473c3e908c9) (w 0x1e7c2f349d98e62 0x2b7634686fe93f3 0x2d7a599c1cf05ed 0x14aa5b1c98d0d32)) (q (w 0x4ec1a6442f885e 0x2e3e09e87b896e3 0x18025a9c4ad16a5 0x17625c9c5fd095e) (w 0x1a3a5cbc661049a 0x2ea60ca810101f6 0xec25edc3790d21 0x3542494bdd945a))) (q (q (w 0x2f860f8869097bf 0x18e2341c6830ca5 0x17fa395c3b10e56 0x17544394be388ee) (w 0x198c5f2c35906ae 0x2fa610b89a297cf 0x26b25a1c28b1685 0xe2c33149ad8516)) (q (w 0x2fb62e389f897d7 0x198a5f7c077013d 0x1b42134bf18892 0x2fd60fd82f297e7) (w 0x131c09a84770a51 0x1d5c0798b5f17ef 0x2d225fcc98d0d32 0xeb2556c2a9155a))))) (q (q (q (q (w 0x12bc3304bfb945a 0x2ffe0748b7e97fb 0x1982600c361145d 0xbec1dc4c038726) (w 0x301e14589c0980b 0x268a604c6030be1 0xfba605c5d10b9e 0x1972606c68f0e8a)) (q (w 0x303e3108b97972e 0x135a608c1350a55 0xda45174c1388ee 0x21ee06d887a982b) (w 0x137260bc2d30c49 0x305c3314037806e 0x2c2c2414c178cba 0x15542ab83e68907))) (q (q (w 0x305c2598b4c9617 0x17a40f78634969b 0x35424b4c198b52 0x15ba60dc4db09aa) (w 0xb043094c1d93fa 0x121c2fd4c1f8c72 0x307c3194c218c3a 0x308e08884da983f)) (q (w 0x6ea612c61f0bf9 0xb6c14e4c27862a 0x1ccc3b185489853 0x17c406284808a93) (w 0x110c11a47638be6 0x8d62ce85e30bd2 0x10e622184390b79 0x21ba3c3c6910f0d)))) (q (q (q (w 0x2a040994c2b8c0a 0xd7c1c88226985b 0x30c61c5835a985f 0x27fa5d7cbaf0add) (w 0x15142b74c3386ce 0x30de16382b2986b 0x64261cc35f06b6 0x1c9c1d84a039406)) (q (w 0x14ac06c84949877 0x1b0e29d86c2987b 0x21ca471c0db11c5 0x31061ac8c3f847a) (w 0x304a621c5cf0bc5 0x11dc2fa4c4581d2 0xaa41794c478516 0x269456f83ac9893))) (q (q (w 0x312e34887b695bf 0x31362a8854d07cd 0x1a72627c3270771 0x14a429584770846) (w 0xbdc16282b48d3b 0x137c3214c5185f2 0x13fc27d83e698a7 0x141c28283e689f7)) (q (w 0x315e25c8b3c98ab 0x2566259844d12b1 0x149a62cc6270c85 0x48c0ca4c3d987a) (w 0xda41d64c5b814e 0x317e0aa852898bb 0x198a630c369075d 0xc843204c63873a)))))) (q (q (q (q (q (w 0xe343304c658c46 0x35c1594c678c46 0x30f2634c35706b6 0x1eac2f84c6b8846) (w 0xa9c17c4c6d8fae 0x31c62cd859698df 0x2dfa169c2d30c4d 0xcac3234c73826a)) (q (w 0x2826504851898eb 0x31de2d981c30c4d 0x198263cc4910c01 0x171432f4c7b849a) (w 0x31fe078819098fb 0x320622984490a4d 0x13ea641c54f176d 0xf9a642c48b1902))) (q (q (w 0xaa41ac4c87889a 0x13ec6428c829913 0x32161ba83ac9907 0xee242cc8590bf5) (w 0xaa45d24c8b870e 0x323e2158c3c991b 0x32461f485770b25 0x324e1ee86210e2d)) (q (w 0x17c42fb82bd0c29 0x303e60783e6992b 0x179a64bc3e1191d 0x31342954c998ede) (w 0x131401483ee9937 0xfc460d43ef898e 0x1ef42b74c9d87ba 0x327e36d87428f7b)))) (q (q (q (w 0x1a42650c3dd0ab5 0x1652651c27704f6 0xd5a652c5a503aa 0x40c0ca4ca78716) (w 0x32ae15c89d49953 0x32b639c87b50c21 0x14a2657c5530cc1 0x128c6564cb181ae)) (q (w 0x44c26b4cb38586 0x18642fd4cb5891e 0x194265cc487196f 0x1422659c6571966) (w 0xaba284c3db07c2 0x1bf414e4cbb858e 0x32f614585f68dfb 0x317a65fc7390f69))) (q (q (w 0x12ac24b4c5f8922 0x330e3dd86329983 0x17d22e9c5d30ae5 0x32fc64a4cc58c06) (w 0x133c5e18640998f 0x17625e1c20b0656 0x17841d84cc987c2 0x25d439385730c72)) (q (w 0x26343eb899313fa 0x1dbe3b785e89997 0x131a666c46f138a 0x11ec2624ccf88f6) (w 0x3cc23d898099a3 0x122c1f884d49303 0x3356048846499a7 0x190a66bc28b05e5))))) (q (q (q (q (w 0x12d43204cd98c46 0x33760788b6c99b7 0x14a266fc0db0929 0x92432f4ce182c2) (w 0x339613183b899c7 0x1904673c4b50c4d 0x11bc64c89c499d3 0x33ae0a085189933)) (q (w 0x18d2676c59b0bd1 0x3540d84cef948a 0xfdc26d4cf18072 0x1a24374822099e7) (w 0x226c1c9882c99eb 0x274267bc5370a72 0xd9c5174cf99326 0xdec2a289fe99f7))) (q (q (w 0x33fe18b889899fb 0x8e418a82bf0375 0x14dc5008c609a03 0x340e1b886569403) (w 0x34162d385a91815 0x341e0a181470d1d 0x1952642c3111909 0x34261ba83ad0582)) (q (w 0x342e132826b0d11 0x34360a281490d19 0x6ea619c5391865 0xd7a687c26504d6) (w 0x2132688c35b058e 0x344e4488013001e 0x344a68ac3150d21 0x12ac2fd4d138012)))) (q (q (q (w 0x34661f38d17896a 0x124a500c26f1401 0x19c2144d1b8956 0x14ac06c85268853) (w 0x2f7e2558bde9a3b 0x344a60fccbf183d 0x19fc4c64cbf9122 0x9c42ce872a9a27)) (q (w 0x347e4ba89868e57 0x348604e809b1099 0x221c42689d318f1 0xd6c06b83569a47) (w 0x5060a08a969a4b 0x349e09e85670325 0x2062694c07715cd 0x34ae1828a450a06))) (q (q (w 0x2c6a59bcb3715c5 0x2b8a696c38b075e 0x76459b4d2f85f2 0x28d43d3825f0bee) (w 0x2d0259bc7a50f36 0xcc2324b4186e2 0x2c4a698c3f7166a 0x2b4e1b88a9715a6)) (q (w 0x1e2c33087ab1811 0x2742324c0986c2 0x28e42944d3387ee 0x76450b8ada9a6b) (w 0x4545734a1794f6 0x1a7256dca5f0226 0x165234ecafd0f52 0x2fba69bc78b0efe))))))) (q (q (q (q (q (q (w 0x14bc4ac84651a62 0x18fa5f7c4d50a4e 0x31dc38b4c5798ae 0x180c3224b3d967a) (w 0x34e616582b298ef 0x17da69dc6d70e95 0x2aa41724d3d8512 0x191c30182fb0be2)) (q (w 0x33c426d4aa98c7e 0x5745734cf189aa 0x20ec56988a702be 0x248c09a8531189a) (w 0x117c572852f0a4e 0x19a426e8b3507e2 0x23644e58a5f1506 0x2e7a69fcaf30ac6))) (q (q (w 0x57c5738d3112b2 0x297c541852301a2 0x34fc2b188d91396 0x2b841868a169a83) (w 0x13ec2808a179242 0x2b6c26a8ae309be 0x2cb4297843108be 0x23644e58a5f1506)) (q (w 0x350e69f80e90ac6 0x34c46a2c09b15cd 0x13444ac8bef08ca 0x158c46c8a5f1506) (w 0x272c2918d3f01a2 0x2b4c4914bef9a86 0xfc46268a391076 0x35044538bef09aa)))) (q (q (q (w 0x297c54186690a62 0x2bcc2b188d91396 0x285a5f7cd43026a 0x2e7c08784df09f6) (w 0x2b6c573842b15c6 0x3445f786f50a4e 0x2a0c69f80e91a86 0x158c46c89cb14be)) (q (w 0x171c5a68922942f 0x2ae42f84bef8b8a 0x2cdc2f24ab9930e 0x2c9c6998091129e) (w 0x9342ec844f08ca 0x18144918c170cc2 0x258c5f78ab90c06 0x121423b86691242))) (q (q (w 0x133426f8563123e 0x29fc5798525099e 0x297c4e58a170916 0x2a7458d4ab994f6) (w 0x24195833515c6 0x166c32082fb059a 0x1fd44a78b370bca 0x11945938d330122)) (q (w 0x19842e2844f0baa 0x247c23b86690cba 0x29fc29284cf099a 0x29ec4e58a170916) (w 0x158c46c8a8309f6 0x31a54eca5f1572 0x1a1c06e80eb0526 0x1d2c41d87330dae))))) (q (q (q (q (w 0x854453842702b6 0x16f42df821b043a 0x219448b88d70a1e 0x4d42b1891f08ee) (w 0x285c2458a7f15e6 0x1ebc53d8a5f1396 0x34b2063c7ad15ea 0x229a06ec3610cd2)) (q (w 0x198c1b080dd152a 0x167c06385c50bba 0x29ec09a85630b42 0x1ec434d873115e6) (w 0x76417b8ae281bb 0x1e0406e8595039e 0x180c31e85f10f5a 0x133c48f8477153a))) (q (q (w 0x272c50b848b14fe 0x13ec21a801914f6 0x2b842b188d91506 0x37652f8ab90a06) (w 0x17942ca82530b7d 0x19a4548878115ea 0x73c0ec8d2e8daf 0x119c69947af94f6)) (q (w 0x1e6c2f285e3129e 0xa2c3d7859512ba 0x19a436b87ad0bee 0x2bcc2b1891f08ee) (w 0x272c50b848b14fe 0x96a4aeca7b14be 0x9a410a85bf0f12 0x182c3d7873f0d22)))) (q (q (q (w 0x17dc2f8828b057a 0x25742d0859f018e 0x2b8406e89230b8e 0x2ae427d8503086a) (w 0x236446b8a830032 0x247c23b8865122e 0x2bcc29284cf0ac6 0x272c50b848b14fe)) (q (w 0x198a063ca7b14be 0x97449186f11606 0x1fd44a780950d26 0x86c1f3844f08e2) (w 0x1194453883b082e 0x2b9c03b815f02b2 0x2a0c53d8af3018e 0x1214246856311b2))) (q (q (w 0x149409a8a5f099a 0x97a063c9cb142e 0x118429540dd8df2 0x34da230c0c71396) (w 0x2fbc01f85bd039e 0x13ec573841d12c6 0x108c215843107ce 0x29ec53f84610a56)) (q (w 0x236454180c715e6 0x1214245848d0ac6 0x297c26784cd1396 0x86c4dc40c7942e) (w 0x197c4914461963e 0x2c7c1b085c50c06 0x1e6c1a785bf0be2 0x25f45058afd0f52)))))) (q (q (q (q (q (w 0x19a410d825d0de2 0x285c245891f08ee 0x1a4e2b18a5f1396 0x76453c8aa91241) (w 0x229c0af8adb15c6 0x1fd44a780950d26 0x11dc233841908e6 0x272c50b848b123e)) (q (w 0x136c07481350ac6 0x34a237cca5f07e2 0x1be43c4c4650066 0x285c24683f109b6) (w 0x1e2237cca5f1396 0x272c50b848d09a6 0x3024491478994be 0x86c5a085bf15ee))) (q (q (w 0x1164453883b0b8a 0x2b9c038815f02b2 0x11dc3c484db07ee 0xf9c09a891f091a) (w 0x2bcc2458a7f0df2 0x1214063852b14f6 0x2a0c4e58a5f142e 0x6323c4c56311b2)) (q (w 0x57c56d8ae303b2 0x3a404a8693114e 0x11c426d87f5129e 0xf9c3c4846708ba) (w 0x2bcc09a8a7f0df2 0x2364541852b14f6 0x285c242848b0ac6 0x63606389cb14be)))) (q (q (q (w 0x2dd4491469388b6 0x1df457e869d0df3 0x29ec53f81d90b2a 0x2b8c34984210b36) (w 0xfc426d8adb005a 0x149457983e715ce 0x634211842b0862 0x123446c8a83018e)) (q (w 0x285c245891f090a 0x31e2b18a5f1396 0x158c10d8c39114d 0x148452f848b091a) (w 0x8444e58a17018e 0x258c27d863e831b 0x17c42ca86030b36 0x1bc437987a90efe))) (q (q (w 0xfc42328091159e 0x23645418a0f1472 0x1484245891f08ee 0x147c53d81d90ac6) (w 0x297c4e58a17018e 0x166404888e68d27 0x1e2c51a877f04c2 0x248c2e385bf0f1e)) (q (w 0x158c16b818d0d26 0x31c28f8a7b03b2 0x158c48e89cb142e 0x196432d806e8d27) (w 0x18fc193832b15b6 0x13ec632864709b6 0x1484507859b12c6 0x272c51c83f1142e))))) (q (q (q (q (w 0x297c06388d91506 0xa2c56a406f8ac6 0x19662fb82110436 0x1df451a87a904c2) (w 0x247c23b85950f06 0x29fc57980c70a42 0x272c50b848b0ac6 0x229a34eca7b14be)) (q (w 0x26c1af894f139a 0xa2c3d78adb00f2 0x1df451a87a90bee 0x148448f84770f06) (w 0x122c53f8af3018e 0x29ec52f89cb142e 0x1ec2379c5630122 0xe2c2fb8b1b13b2))) (q (q (w 0x1a141ad829306c2 0x87412988a70d22 0x19a4108821b042a 0x11dc432891711ae) (w 0x29fc5798521123e 0x272c52f8a170916 0x76c0e98563018e 0x2746a2429394f6)) (q (w 0x297c4e58a17091a 0x18406f81728efb 0x1b6c34886c500d6 0x10ec2e586f1084e) (w 0x253c54f825d158a 0x1d1437582930efa 0x1bcc2c983ed0e86 0x1bc34e81d303b6)))) (q (q (q (w 0xfc441d84650122 0x2a0c51c855307f6 0x245c46b850f0ad2 0x2b8c579853110ca) (w 0x158c46c8a7f0d26 0x31c28f8a7b0916 0x18652f89cb142e 0x86c3d68d3d114d)) (q (w 0x11dc54f86d70422 0x2bcc0638521123e 0x285c245856314fe 0x24453d8a5f1396) (w 0x2dbc3d8406b8efa 0xbec19385f71636 0x1be17c82f70516 0x7940e186271785))) (q (q (w 0x154441d806f164e 0x315c26784fb09fe 0x2a0c035859b12c6 0x2b8c48f848508ee) (w 0x29ec2458a7f0d26 0x2bcc03089230b8e 0x297c4e580c70a3e 0x1ae2b188d9142e)) (q (w 0x171c61586d70f9d 0x133459e892112c6 0x19a4035846507e2 0x14c448f84851506) (w 0x29ec2458a7f15e6 0x272c50b80c70a3e 0x158c030892314be 0x22fc193818c80c3))))))))) (q (q (q (q (q (q (q (q (w 0x1cc451a8b0f04ba 0xbec30185f10f62 0x17a44b186470c7e 0x119c48f84770cd2) (w 0x2544a7841912b2 0x29fc57984730fea 0x11341f38a7b0916 0x285c24280c700c2)) (q (w 0x158c46c8a831396 0x196412e406b94be 0x1e943cd8a350f4e 0x29ec5798a7f00d6) (w 0x247c23b894f012a 0x11cc3fa85210916 0x1214063844d07ce 0x2a0c4e58a5f142e))) (q (q (w 0x1862b1806111b2 0x202035c9e9075d 0xe92037c52b08aa 0x37e12280c7858e) (w 0x6d20b9c7010761 0x12b4643418d81a6 0xaba122c52f0a56 0xa4e30085fb0596)) (q (w 0x18022e6c5cd0ca5 0xb2c30046598916 0x2ac2334c48b0bf6 0xabc3004693845e) (w 0x5ca34ec48b0cd2 0x2b1c1a74173860a 0x1b5e10d891c8d8b 0x136a375cd2b1119)))) (q (q (q (w 0x1bce1fb8b350956 0xaca36bc6d7114d 0x1c061ad835f070a 0xbd23bec69505cd) (w 0x7940e181fd056a 0x261c490478398a2 0x76c0e98ab08f13 0x197c229855a8f17)) (q (w 0x151456947a78cc2 0x1ebe13987e88f5b 0x96c17382110511 0x180c34185e48513) (w 0x1a0e32386430b36 0x1a223d8ca8d1265 0x327c1f647cf8dd2 0x1ea42fa495d877a))) (q (q (w 0x272e51a825a9373 0x2f424ecc29705c1 0x1bbc12d49e984e2 0xf0c2c08ab08ddf) (w 0x106c20984da942f 0x1a1c352808294bf 0xb4e32d82d28107 0x93e121824f0101)) (q (w 0x16ba53cc6050c69 0x143426b45af94be 0x29fe30b85fa94f7 0xd62541c2110101) (w 0x76447e4a95985e 0x1254256852a953b 0x73c66b4a9f9796 0x28d434d825b0696))))) (q (q (q (q (w 0x2ae625684949553 0x34d2562c1d91235 0x34d2563c3e70912 0x2c241ee854b17fa) (w 0x2b560e7825a959f 0xdb6146836d0695 0x2b6e10d85770b7d 0x194a570c41305a1)) (q (w 0x1b940ef4ae38b8e 0x104416846e58d0a 0x2bce2bb85f295cf 0x98257bc61716a1) (w 0x28c413043f987f2 0x28ce0ec8a329607 0x2232587c7c51179 0x19f44f44ac5958a))) (q (q (w 0x2c6e0818b6c93d3 0xda4582cb050cd5 0x3c0048740966f 0x14c45f54b41925e) (w 0x244284b6f8b8a 0x2f0e00988ab001e 0x2f4629084ad092d 0x198c32f84b90c49)) (q (w 0x3c009885497df 0x276a5fec8c30012 0x18da4edc5fd1726 0xb341ab47bd8f7a) (w 0x30be1c88c689813 0x1892628c4ad0925 0x2c1e4f38243160e 0x197262bc9e7044d)))) (q (q (q (w 0xb146044c7b98f6 0x14dc29c88489813 0x211c27a8804990f 0x244c27a8816993f) (w 0x260e237898299af 0x15ea694c5d50cbd 0x29ea695c6910ef2 0x29ee1ed83e1092e)) (q (w 0x321c41c85451229 0x34be30289409a5b 0x34c640186050ffd 0x333a69bc6170cbd) (w 0x15dc44947558eaa 0x34fe22985d89a7b 0x2a4a5f1c60317c5 0x34fc3304a939a5a))) (q (q (w 0x2e7c08b4d2d8cbe 0x28e42ad4d3f89ae 0x350625c8b0b089a 0x1904321841b177d) (w 0x12d41ee8bc09a87 0x216a5e0cd430c4e 0x8cc0f782bf087e 0x179432986510bc6)) (q (w 0x7c02246518cde 0x16742f2485b8816 0x30a26a3c2711a8b 0xee2614c2b9017a) (w 0x1b7c3444d498716 0x197c6a086629a97 0x35363d585f69a83 0x353e030867f16cd)))))) (q (q (q (q (q (w 0x14a26a8c3351a91 0x171c5bc4d5382b6 0x13ec68d4b798cde 0x355e10d85be9aab) (w 0x184a6acc9db05e9 0xc9c6454d5b8f6e 0x248c33b894a9abb 0xe7c3334a6d94da)) (q (w 0xc145ee439f9616 0x269c3ec4d5f8cfe 0xc9c32349a78aee 0x139427488189ac3) (w 0x209427389209ac7 0x13d440a4d639ac6 0x36c15a4d6591ee 0x17ea6b3c2cb0bf2))) (q (q (w 0x35944814d698afa 0xb2c1794d659ac6 0x35b652389fa9ad7 0x35be48e84e71041) (w 0x35c641184e7123d 0xad26b9c57d0c01 0x35d617b82f301a6 0x191a500c6711401)) (q (w 0x35926bbc4d50826 0x2a4a6bcc4df0c8e 0x23a6bdc5310a52 0x4ec4164d7d80ea) (w 0x9fc1408cbe9aff 0x1cfc04b868e9b03 0x1cee124873a9b07 0xb4a5efc4cf17bd)))) (q (q (q (w 0x3645e842d38972 0x2efe2c58bbe97a3 0x31820f6c1ed10b5 0x159c5e2485b8ce6) (w 0x2c7e3378b1e978b 0x1c6a3f2c0130fc9 0x19bc589471b8cda 0x31862b28cce9627)) (q (w 0x32124e4c5671391 0x15a46544c858cda 0x1bae1d386ea9953 0x285a667c5631a25) (w 0xf246aa4a17835e 0x351e33a8d469a27 0x35da6aac67f0759 0x2c4e34d7789fe))) (q (q (w 0x2f1e5438bc6938f 0x324a241c3c10905 0x161c6564c9387ca 0x2b4e3378ad2995b) (w 0x1eb2122cb090489 0xf9456747ad8cf6 0x350e5468d42959f 0x28021cfc1c9073d)) (q (w 0x19d44d54a018abe 0x2d963368b649357 0x2a8a60cc6751831 0x16146054aa38ce6) (w 0x326633d8c989817 0x3422682c5831a09 0x159c4c04d098ce6 0x1e2e0d4878a9303))))) (q (q (q (q (w 0x174a435c58310d5 0x15a45d445d38cee 0x2d8e2b48b629753 0x472341c66f0d05) (w 0x1f9208dc11b000e 0x19ec5be411d839a 0x15962b28cd08fcb 0x30aa5bec4ff1939)) (q (w 0x157c6194c2b8cea 0x33463398c149867 0x1caa59bc673166d 0x19bc230472b8cfa) (w 0x8d633a823488c3 0x322a6c2c2430bb1 0x148c2194d879532 0x22ac5e1452380fa))) (q (q (w 0x2e4c31485fc9787 0xde01980369b13 0x362e002800702c1 0x268a6c6c5310a51) (w 0x15dc2ca4d8f8472 0x364e54c83b89b23 0x36563e085451839 0x7926cbc31f0771)) (q (w 0xbda6ccc2b5000e 0x7340d84d9b8066 0x1c3418c4d9d801e 0x16744a546af8d5e) (w 0x28e4217470d927e 0x16aa217c011158e 0x16744a347878f0e 0x16744a14ac79276)))) (q (q (q (w 0xe843304d9f9272 0x3c00987509b43 0x32626d1c9330012 0x318447b4da58b8e) (w 0x135a6d3c91f120e 0x107c02b4da9895e 0x36b60be819e9b57 0xd626d7c07706b5)) (q (w 0x71c545887390e6 0x44417a4a8b870a 0x36ce15489da9b63 0xaa46dac57d1b11) (w 0x36e623d85f09b6f 0x36ee64681fb1891 0x24cc4978605126d 0x23cc3028b409b7b))) (q (q (w 0x2400780130ea2 0x1e4c0534dbd9b7a 0x3c00981b68f27 0xd5a6dfc5890012) (w 0xa8c08e4dc18422 0x371600981b09b87 0x189a6e3c1cd001e 0x14ec4894dc9895e)) (q (w 0x1b6438f4dcb908e 0x373630288988e3f 0x34941ad807d02c5 0x37460798c609b9f) (w 0x18d26e9c4b91679 0x3643004dd58b3a 0x376624585fa9baf 0x1a3a6edc48b173d))))))) (q (q (q (q (q (q (w 0x14aa6eec139026e 0x180c6ec4ddf82b6 0x370c1c7835a9bc3 0x37965488b1e9bc7) (w 0x370a6f1cde306bd 0xd7a6f3c27f0502 0xe417a4de981a2 0xbd26f5c2a91892)) (q (w 0x37b601c81e11b86 0x19826f7cca30e7d 0x2c926f8c77117a2 0x135c26e8a610822) (w 0x2fbc6648624964b 0x32042ec4cc99a5a 0x366e01a8d9a9be7 0x37d620c84170c8d))) (q (q (w 0x189a6fbc3f308c9 0xd5a6fcc2a90546 0x9245f74dfb854e 0x37fe6a48dfd9992) (w 0x3632700c4230a5d 0xa8c6644d8d88ee 0x38162678b609c07 0x1c6e33687cb0e35)) (q (w 0x1f2e28c8be30ca9 0x35823edc7db18c1 0x45417b4be399d2 0x1904673864699d3) (w 0x13a407b896899cf 0xa5c1714969861a 0x38261c683589c0f 0x2c725dacbb516a1)))) (q (q (q (w 0x2022705c07b00fe 0x2440e800f0026 0x243b34e0d903a 0x383e4958013001e) (w 0x384600980090365 0x64c4e4813b1071 0x385630b86409c27 0x22ba70bc38b0cbd)) (q (w 0x3c440a4e19852e 0x86c44a4e1b8206 0x14e44314e1d9102 0x219a70fc74910ce) (w 0x388600780130012 0x20ba711c6771339 0x3cc4514e25827a 0x3cc4444e27901a))) (q (q (w 0x207a70dce1b1016 0x2722714c1d901e2 0x5a715c25d137e 0x24647104e2d801e) (w 0x296652c825c9c43 0x17025a0c0131681 0x38aa717c5c50846 0x272c3354e2b812a)) (q (w 0x22640ec893c9397 0x38ae10d8e2a9c63 0x122c5968b250a51 0x38d633787d89c67) (w 0x38de3fa826f075d 0x1a4a71cc10305c9 0x38ee12f825b00ca 0x179271ec13b18fd))))) (q (q (q (q (w 0x1cb46a34e3f92a2 0x180c5a1472d84e2 0x1dfc31a89d70b2a 0x1caa5a1c9750d2a) (w 0x84412d4e41862e 0x391613883ae9c87 0x6ea723c29505cd 0x39262c381eb0582)) (q (w 0x1a32725c32705e5 0x1d5c6d34e4d812e 0x9bc04a89729c9f 0x23d465788369ca3) (w 0x162c31f4caf920a 0x80c1414e538b1e 0x39562e38d568507 0x2f1a5eec30717b9))) (q (q (w 0x395e1e583c907b2 0x39661c382231375 0x2ce272dc2a90bfd 0x1aec3b64b39838e) (w 0x397604a81928edb 0x14f439c4e5f8296 0x355618b8d549cc3 0x1cfa5edc37517b5)) (q (w 0x11a46214e6388d2 0x399665187b69887 0x1cfa733c0650441 0x1842734c5410a7a) (w 0x97a732c2c11cca 0x3982733c25b1cce 0x43417b4e618a82 0x39b62f58d749cd7)))) (q (q (q (w 0x96c12e802303bd 0x11a411889509cdf 0x3452738c5e90bca 0xebc4de836506c6) (w 0xc043484d1584e2 0x1b8c7374e738616 0x12944c34e758d12 0x13ac3718b671cde)) (q (w 0x19ac39f8689146a 0xebc10d8d1506ca 0x1b8e4de83150622 0x16fa68ac19b106d) (w 0x14dc2b84e6f95ea 0x39e63478e689cef 0x39ee27584f11815 0x20da73ec1470d01))) (q (q (w 0x39bc71a4e7f8276 0x158c5fd4e818b8e 0x1c4c16d8b7e9d07 0x18045c984929d0b) (w 0x28fc53487ca9d0f 0x3a261cc885e8f97 0x1fc2745c19b0fe1 0x3a22746ce1b033a)) (q (w 0x11bc73b4e89872a 0x3fc3404e778cde 0x8420187349d1f 0x110402d84a9016a) (w 0x6442b785710caa 0x1f240bb81750326 0x267c363869913fa 0x4ec2a2834d0e32)))))) (q (q (q (q (q (w 0x16e338856306e2 0x158c0a585371405 0x11a46f740b58ce2 0x11066b289a482eb) (w 0x1852363c53919d5 0xb1c575449f893e 0x110603084409bdf 0x1982748c46f0bcd)) (q (w 0xa5c3894e938c2e 0x1c6429c8c1c9d2b 0x3a5e33a8dd4983b 0x217a74cc46f14ad) (w 0x3fc0ca4e9b8736 0x50c0a386810132 0x333c7428d0b0d32 0x3a0a742ce83145e))) (q (q (w 0x3342742ce8505fa 0x86c47f4e9d84e2 0x1c9c4be8a9d04b6 0x2224451827110b6) (w 0x3a2a74fc8bb120a 0x7641308ea1812a 0x7441704ea391fa 0x3a8c41b4ea58616)) (q (w 0x23fc10d834f0276 0x278c0cc88149d47 0x20dc338898d0d32 0xdc441b8ea106e2) (w 0x28d474f88891d46 0x23dc338866b0d36 0x3a7e4518061120a 0x3a86130818b05cd)))) (q (q (q (w 0x179273ec1431cf9 0x39f43444ea38b8e 0x3a841b781d703a2 0x28d45cc834b06da) (w 0x3a9e335869b0e16 0x2aba747c0f91d1d 0x84c10c81d703a2 0x2c1610d8b049d53)) (q (w 0x23e4467867f1d09 0x22ec47b806110ba 0xa2c5824e859112 0x16542ba8a6511fe) (w 0x76430b86410b36 0x3aae44487d70efe 0x17da742ce851145 0x15e424fc5f3093e))) (q (q (w 0x1a2434886dd0f6e 0x9ac04b8aae9d5b 0xd04130825b0042 0x28d438589d705ca) (w 0xd9433f81d90cd6 0x3a144818a3711fa 0x222403088f71176 0x233c47c885d1146)) (q (w 0x3abe73e8b98946f 0x15542a9857d10b1 0x1d722aac6171d26 0x185465784a3094a) (w 0x1a3405f85f50c06 0x1edc10c83450042 0x6ec348825b04be 0x276417383030752))))) (q (q (q (q (w 0x1c2c2aa8901052e 0x1f5433587a9146a 0x217447c88cf03b2 0x23dc33f80610c96) (w 0x20dc1b1836506c2 0x28dc47e862b06ce 0x222445188bb1d0a 0xe7473f45559d3e)) (q (w 0x62c17282fb0772 0xd3c12d826104c6 0x28d438588ff0436 0x7643ea866b1416) (w 0x32be1cb8e9a946f 0x28de33b8a3711f9 0x6ec2bc86090be5 0x28dc4514e858eee))) (q (q (w 0x15540308e9f1112 0x2aba51bc8f71206 0x233c17280970042 0x299274dc85d11f2) (w 0xb841458eb18afa 0x1c2c0ec8eab05f6 0x23fa755c8890cd6 0x240414b8eb3960a)) (q (w 0x3aae33d88891d56 0xf741f08b53181d 0x3ade51c86609d6b 0x1844518eab11f9) (w 0x28de47b8e9f146e 0x96a726c0991c99 0x184a109c2330426 0x18d431c87b509d6)))) (q (q (q (w 0x3a6c04b81f10d1a 0x98c60282e50042 0xa541a0826104b6 0x192c42e88cf051a) (w 0x240c33b85eb06c2 0x764109897511ee 0x3a6e0c58260980b 0x23fc10d8eab9732)) (q (w 0x28d43858c0505ce 0x240c33b866b0fae 0x30160ec88f700c2 0x71c75cc0db055d) (w 0x15f42ec8a650bf6 0x185c69b8e9308a6 0x155474f88a3180a 0x30164448a3706c2))) (q (q (w 0x3aae3358a351d55 0x1a2475582191d1d 0x27641738ea50602 0x19ac51a870b0426) (w 0x23e446789030cee 0xfb2180c29710ba 0x39c423587910dbe 0x1e4633d85970bd2)) (q (w 0x38ec38780ed0639 0x843c885a10db2 0x339415f81d904be 0xb9c17d8eab0436) (w 0x1dfc3cd821313b2 0x1f5c4c98a350e16 0xc04315867b0cd6 0x7646028901052e)))))))) (q (q (q (q (q (q (q (w 0x228c42e88f9119e 0x18474f864b1112 0xd842aa83a711ee 0x39343bb4213946e) (w 0x84c47e43018af6 0x179420285aa8427 0xc7611982390bce 0x155634884a31ab5)) (q (w 0x3a0a2d5c9bf04b9 0x9c460a47918cfe 0x228c47b867f00c2 0x1d6c27c49bf920a) (w 0x86c1a544f98db6 0xd2c0608caa8eb7 0x15dc7404a37869e 0x26fe4df88ba980b))) (q (q (w 0x30566a182cb1781 0x32ae16782cd0cbd 0x27ea672c5770bed 0x106c5854d5b8212) (w 0x39c65268e151d26 0x188c2d9841b0c85 0xb1c6964c6598ca 0x26f2741c1c70c46)) (q (w 0xa946124a2d945a 0x3a7e2988660984b 0x18d431c84a30c25 0x3aae04a87f09d4b) (w 0x2744234846b0dc5 0x39fe73f88a28dc7 0x1b8a75dc271145d 0x19fc4c987270f76)))) (q (q (q (w 0x1edc24f46e384e2 0x19c3c586910536 0x170c4e6825b03d6 0x2bf43d48a110762) (w 0x264c3ea87d90e4e 0x23e446789010aee 0x216275ec21b10ba 0x185c75a8e930aa6)) (q (w 0xd9c1b188371d7a 0x23f42be8a2f06ca 0x18ac32588d111f6 0x34b275ac8ff04e2) (w 0x2bf42e14ebd8c46 0x1b8a75fc5770faa 0xb5c42e88f9119e 0x240c47b80610426))) (q (q (w 0x3aea371c8ff1146 0x22ec03088f70cfe 0x3ad44514ec186c2 0x19fc03086e31d82) (w 0x1b8e4df88bb11ee 0x26fe16382cd05e5 0x14a263cc2ab18f1 0x188c6ba4eb582f6)) (q (w 0x73c07482f69d83 0x3b161308ec3832a 0x1b1610d86c51399 0x19c429b8b5b1cbd) (w 0x17c11d808296b7 0x195c07580ef088a 0x28fc5bd8177069e 0x1dac36a86c90d36))))) (q (q (q (q (w 0x17e09d83710ee6 0x20e42286051091 0xa820bbcb0f1199 0x14dc489444595ba) (w 0xbc09946c99296 0x2c3e0ab8de295bb 0xd62763c4e50f89 0x8fc1d24c019802)) (q (w 0x542764c35906be 0x132a0a8c6870d82 0x1112360c3bd0782 0xec2222c1ad0182) (w 0x28a43dc4ecb84f2 0x1c7c1c04ecd8206 0x3b3e02781328e3f 0x2642662ccc50c85))) (q (q (w 0x2543f04ed1812a 0x3b5627288009da7 0x2d2a02ac41f00a9 0x2d7220fcc8b047a) (w 0x11bc2b84b5d827a 0x3b6604a8ed49daf 0x25da25cc4b91bf1 0x142a4bbc9930e4e)) (q (w 0x190c32084b30836 0x3b6e00882268967 0x33fe5658cff1015 0x2b2e5658b17101d) (w 0x30c031802502a1 0x2d7c0ca84c70992 0x1dcc3b486d50ea6 0x3c708475381e6)))) (q (q (q (w 0x12742a44b17839a 0x1d8426185189c23 0x3b7e04a825e9dbb 0x126c21b80991b05) (w 0x146428d8d2708fe 0x2d9c53484030daa 0x14e43ea8a570cd6 0x3b864808d83827a)) (q (w 0x24a447288711b05 0x2dfa771c9411086 0x3b765b3898d1dba 0x14e45ae4ee5827a) (w 0x1d5c28984c696bb 0x144e4c68b6716fe 0x1cd2773ca87125d 0x21cc1ab4ee988d2))) (q (q (w 0x2d064978b4090e7 0x3bae40083070fcd 0x2882776c1b105e5 0x14dc3f94eef8ab6) (w 0x12f45404ef19006 0x26c64d8825c9de7 0x3bd62a1853f0e7d 0x3b7256ecadd03c9)) (q (w 0x4ec5bf4ef78296 0x3b96772882e9df3 0x270614589c116f5 0x2f6277dc21b1731) (w 0x9544e44efd88ce 0x26346688b890d32 0x18ca77fc14b06d2 0x1a92780c5870b06)))))) (q (q (q (q (q (w 0xbec17b46a38d46 0x972781c1cf0d4b 0x3c0c1d84f05868a 0x9541a74f0384be) (w 0x3c1e3978719075e 0x222a784c56b0a31 0x1cd2785c8f50206 0x7cc3444f0d828a)) (q (w 0x5147744f0f8d02 0x13842718edd14ae 0x29a421b851a9dd3 0x3c4629a87d514ae) (w 0x58a789cdc31749 0x20da78ac005000e 0x23e442e88f51dc2 0x370c7044ee1919e))) (q (q (w 0x2f6c7344f17801e 0x240098e2c9e33 0xf5c2ae852c9c5b 0xf5e1e483d9078e) (w 0x5a6002800702d1 0x2202296c36104a1 0x9bc7154f1b8296 0x3bb60da8eec9e3b)) (q (w 0x250a78fc5351345 0x1ad40834f21959a 0x3c8e2028cac8d6b 0x3c9633c827117b9) (w 0x3aea77fc6731dfd 0x37e43214ebb8cfa 0x29c633f8a709bf3 0x33b2793c537127d)))) (q (q (q (w 0xc1c6d14ced8f36 0x154c3314f29997e 0x33ee33f8cfa9e57 0x243a796c5330e7d) (w 0x1a32797c9450a6e 0x20c20a7c14d029e 0x3ba45b349f793ee 0x1a3c788873e9dd3)) (q (w 0x3cc604b80990316 0x22745d3c21b174d 0x2ee2799c28b0552 0x14e44184bb98436) (w 0x524212851c9e6b 0x3ce611e8b169e6f 0x332279dc1d91b21 0x14542fb4f3d8716))) (q (q (w 0x3d0619b89f29e7f 0x3d0e4578e5f0ff9 0x3d164568dd51165 0x3d1e1cd83971b45) (w 0x3d260e383971a59 0x252c42381411225 0x2a5a0a0c8b31286 0x22cc4a588470276)) (q (w 0x136626f84d89e97 0x36c27a6c7a5163d 0xa12616c111185a 0x1f827a7c1c3038e) (w 0x3d4613987e90276 0x243a7a9c13b1711 0x39dc3f84f439e86 0x3b9677b8ee49eab))))) (q (q (q (q (w 0x2ffa7abc12f05ed 0x2e2c4064f59826a 0x3cc2894f5b902e 0x3b443f8451389ce) (w 0x3c00488629da3 0x2d7442340138026 0x3be44524f5d9226 0x3be67ad85131072)) (q (w 0x201440b85391dc9 0x1b9277ccef901e6 0x17a412f85a90352 0x242c00946e584e6) (w 0x3d6e27a88b28027 0x316a761cec304bd 0x329a62dc6d50d5a 0x1fe47164f5f962e))) (q (q (w 0x38b60cd87de8ff3 0x252a7b0c0950fd1 0x2d9a7b1c82709ea 0x3d6c4064f659526) (w 0x3d9e0798b7a9eb7 0x37da7b4c545108d 0x139c4824f6b8866 0x3da44a54f6d904e)) (q (w 0x397672e87f09ed3 0x2f8a1ebc16707ad 0x70c0fd82071892 0x2d945a04f6f8646) (w 0x3dce4df8d749ee3 0x25c04c81431cf1 0x1ec408e4e7988d6 0x2dfc5118bf69eeb)))) (q (q (q (w 0x14c45fc4bf78fae 0x3dde0cd884297f3 0x1fea5fccbf916cd 0x39e44ce4f798336) (w 0x234c4848b7f1322 0x3cc29b88a510c2 0x9cc6d24e7997f2 0x36963258ef11e5e)) (q (w 0x16ca7bdc11d14c9 0x16b42854f7d8836 0x3dfe70a8a4d1a2e 0x2ab27c0c3271919) (w 0x3e0e08c800d01a2 0x3e161548deb05ea 0x144c5b38e791229 0x2fe273cc4e717f2))) (q (q (w 0x3cac0cf4bf989ce 0x3e1e1dc827f0492 0x10fc4ba84a5183d 0x1f5c2ce89ab08d6) (w 0x131a7c4ce2316ce 0x288c21f846b1c22 0x2674469890902d6 0x144c77c8b670fae)) (q (w 0x48473c864b17f2 0x2d12708c0f309ce 0x66c6d24e798066 0x144c5b389151526) (w 0x2d8a5fcc4e717f2 0xe2c1548359026a 0x293c7c38f129b4b 0x17546c24ef98716))))))) (q (q (q (q (q (q (w 0x30c41ac8beb1b86 0x2dfc5b381350a62 0x38445fc838b149e 0x462789c0f309ce) (w 0xbd430081e10922 0x198a7c5c3231762 0x359c0cf85531be6 0x7041dc8d2d0502)) (q (w 0x338637a8ce09be7 0x354c1ac8acf19bd 0x2712567c15b0aa6 0x1fcc43088d30ea6) (w 0x67c0b58513159e 0xe2c6d28d490502 0xc8c708833f17f2 0x48425f84e71e26))) (q (q (w 0x2fe668b8bc68ea7 0x26945b3864d1609 0x228c4818d6511fe 0x11bc2304cdf920a) (w 0xee43f88263012a 0x16c41b8e890336 0x233c42e8ba50516 0xa2c66f4da591f2)) (q (w 0x15f417d832713b6 0x11bc139846099bf 0x20dc7458461812a 0x36947c5828b00b6) (w 0x228c47f857d19be 0x241442e88cf11f2 0x15c13f80b099bf 0x67c4ac807100ee)))) (q (q (q (w 0x5f41eb81611b16 0xf5e2458b1d0a4e 0xf5c597c3c7165d 0x35dc65c85b31ac2) (w 0x2a1c32c811d0556 0x149a1ebc6690916 0x345c5a9894d08be 0xc9c1eb4cb98916)) (q (w 0x122c2be8cb9178e 0x362e140819e87af 0x7040e183a30772 0x2c740be85269b4b) (w 0x35dc6d28b2f0916 0x2a1c2be8cb9178e 0x632597c3230916 0x2cbc1eb4cb98dea))) (q (q (w 0xf5e3a9812119be 0x2f5432084ff0b65 0x91c0c44b2f864e 0xee2123c3990772) (w 0xe6613f80b10496 0xe642ac8247033d 0x25ec1ed83df023a 0xf401784db0a1a)) (q (w 0x5a408a8d9b05ee 0x1da45c1814082d3 0x2a4c36686cb1416 0x52c27a875c8283) (w 0x21fc5e18da30a6e 0x2f7c5ea42478026 0x66c6d243999ace 0x13b427984829787))))) (q (q (q (q (w 0x2ee428c856f018a 0x10dc5058a690ed2 0x1efc05a86cd0d96 0x2d60a5853712d6) (w 0x1c640cd89fd1ea9 0xa2c02d8bb9106e 0x23fc05a80e905ea 0x217446788f91146)) (q (w 0x3162f588f5120a 0x15bc3dfc46f1de1 0x2ee43fe4bd58ae6 0x65404a87f30fd2) (w 0x2f543b986d50d36 0x22d40a5891499bf 0x28fc0c886551c23 0x15bc3b9876b0daa))) (q (q (w 0x66c6278a9306c2 0x358426f8cdf04fe 0xe643018d770b66 0x2cbc14582a5023a) (w 0x1dae54680e9174a 0x35de4a184611001 0x3a267ad8f6309ea 0x327a745c12119be)) (q (w 0x5045b38f5b16f6 0x3a2c0cd81419526 0xf5c0908ba50516 0x1d4c1eb80c50ed6) (w 0x39dc400476b81d2 0x4847b184f519ae 0x39459781689d17 0x79459a86f31ace)))) (q (q (q (w 0xbd415582a505ee 0x1d4c09080c50ed6 0x2d447f40c587ae 0x23d448288f91146) (w 0x5a62be89da816b 0x5a20a0c1210281 0x5a6062832705d6 0x15bc3f8805f1a29)) (q (w 0x228c6b2853716b6 0x23d4482885d119e 0x9cc3f9405f8242 0xd440c5814b04ba) (w 0x2f523b5ca350d36 0x86c3b54bd59d16 0xf5c4cd8bd48ed7 0x35662be8d589d17))) (q (q (w 0x2a1a778c19b1ec9 0x91e08e824708ee 0x15c5bb841d09b5 0x11c468c84da96ef) (w 0x3466530845d08e6 0x2ddc04d80890161 0x10742864a47948e 0x1bcc04e84db0fa6)) (q (w 0x9fc68c8a4707ee 0xaac17482470392 0x17c2be8e8b1ab2 0xf5c3a9812102d2) (w 0x17e0628327063e 0x186c2be84cf0c01 0x31619181c11762 0x118c0c1817b0101)))))) (q (q (q (q (q (w 0xf1462781bd08be 0x137c6b084d5040e 0x314145839919be 0x45407481c1044a) (w 0x52c3f440c58226 0x6540c880950fe6 0x2f543b986d502d3 0x1d4c07480b5018a)) (q (w 0x2f0c6d283d70bd6 0x2d6090805f0646 0x228c3f88d7916b5 0x202062c8f5120a) (w 0x359c21684dd08c6 0x70430d8d4309f6 0x3147458011038a 0x35b41dc818302f6))) (q (q (w 0xaac10081e103f6 0x89405a82f505ee 0x1d4c0908da51786 0x17c19181c107ae) (w 0x2d61f0850c80bf 0x36d2062c1c31b69 0x5ee1548a8b1f02 0x2d847c2848b17bd)) (q (w 0x36dc17a857d1ac2 0x5ec1918bb10402 0x48402f82a91516 0x67c1ca8d9680bf) (w 0x2e920bdc1c7050a 0x4ec5694183864e 0x1d9c3a482478a8a 0x3b42174c85111e6)))) (q (q (q (w 0x228c02d88370336 0x241442e88cf11f2 0x34c15a82cb165e 0x17c3a981830516) (w 0x3dc46d1418381d2 0x263c0b4439590fe 0xf5e7a589428733 0x10760cd8e7f16fd)) (q (w 0x1ffc4008b651005 0x3a2222fc195012a 0x263c22f47d38242 0x2c222fc0e90fa6) (w 0x267423384650062 0xba4218809b0112 0xe54778827f0336 0x250c5668c048063))) (q (q (w 0x13d44b289470113 0x44c08a80311ec6 0xbec18f845f083a 0x17c3a98121174a) (w 0xf5a018c18301d2 0x1b2c50587691706 0x149c0c885310d9a 0x119404084d3026a)) (q (w 0x45417481410862 0x2b405780ab0336 0x365c112817b083a 0xbbc15a89bf038e) (w 0x3a40c1803101a6 0xc602f87530242 0x2a3417a8c1505ed 0x16c42340ab864e))))) (q (q (q (q (w 0x23b443c89311296 0x151468a40ad9166 0x35942308b670fe2 0x2be48288a311fe) (w 0xbd417b817b1b31 0x22cc6bb894a8283 0x26942378d3082f7 0x50417d817b133a)) (q (w 0x48401880ab0fa6 0x1514386414180be 0x25d44d286390106 0x261c420417b8fae) (w 0x86c4a240838106 0x20c2a28183916a 0x15bc3eb89cb12ea 0x66c131899b015a))) (q (q (w 0x136c16384df0772 0x794003803d056a 0xbd417b828b039e 0x15bc0bd8f6885d3) (w 0x3da4569894282f7 0x3d8c27a8c9f0276 0x66c4cd817b1eb6 0x2bc0a082e905f6)) (q (w 0x1d4c09080310156 0x13b439f403180be 0x24f2055c46908d6 0x2264a589470112) (w 0x28d413080690325 0x25c4c6866b0d32 0x5062e38ada815f 0x1ff43ff88030fd2)))) (q (q (q (w 0x26844fe8afd138a 0x224711898d0faa 0x7140908bc31782 0xc8c02f81c31aea) (w 0x21ec26b40898062 0x2544c880e90f06 0x8046bc8d611002 0xc8c0e18d7503c2)) (q (w 0x13d41918bc309be 0x17c09080310112 0x2261518a8a8063 0xba66e18de71915) (w 0xba41798a511b39 0xf7420d8c5885df 0x2e941518be30b66 0x261c4934395864e))) (q (q (w 0xa8c6d18dc31b7a 0x26846988986883b 0x724174445f9002 0x10761ca8ba5083a) (w 0x107417d819b02f5 0x264c3dd898d13fa 0x271422f417b872a 0x264c4fe87bb02f6)) (q (w 0x17c1ca899d131a 0x10c4047417b8062 0x2a4c058852b0896 0x2d9c04884670a62) (w 0x3a40cf8991133a 0xbdc725838906aa 0x2f8c5e08c4f041a 0x7140e081c31ede)))))))))) (q (q (q (q (q (w 0xb4058441d8646 0x10c421581bd011e 0x2854294852b10f6 0xa041dc83891526) (w 0x4d4048809508be 0x7040748b7f1322 0x14c44ce84670646 0x23e4c987bb16ce)) (q (w 0xe241aa86e11525 0x7ec1538d6d0772 0x23c17b82f503c2 0x1d4c20e8b670a62) (w 0x17c018817b0646 0x11a44ae417b8242 0x96412a85990bce 0x250c2bb85c70b7e))) (q (q (w 0x24c407489910132 0x1f5457e89930f36 0x250a0dec7d70efe 0xa2c2fb841d8aee) (w 0x136c23b83f71456 0x1f543d481bd09ae 0x3d8c6b28965128e 0xc402f8121072a)) (q (w 0x13d427984ed09be 0x25123e9c75302f6 0x19544a4893f15e6 0x264c3ea87c90f52) (w 0xd54257828b1af6 0x189c72583610712 0x190c5e083b90c06 0x7140e184df1ede)))) (q (q (q (w 0x269c4a146278646 0x136c17b83e9039e 0x35944b28947037a 0x1f4c19186271ec6) (w 0x137c27684f309ea 0x48402f803102f6 0x2451540318ea6 0x3acc451405f823a)) (q (w 0x5f42908f1482f7 0x7340048dc4837b 0xe5c57541cd801e 0x3e1c42f4627856a) (w 0xd840bd47d3995e 0x1f4c7c5828b1be6 0x23d20bdc57d184a 0x1f4e451817b1716))) (q (q (w 0x32e24cdc39b1f0d 0x4746f98775142a 0x376454386171336 0x34b24cdc48b0cb2) (w 0x2f7c2fd4a4799c6 0x2432543c617149a 0x307a545c84116ba 0x167478084a512aa)) (q (w 0x1dfc234846b1356 0x264c3eb899d0f76 0x66c7ae8a8b16ce 0x4544cd8a870732) (w 0x192c2be8c250fa6 0x240a3e9c0e90bd6 0x26947ae44418882 0x110432c83990336))))) (q (q (q (q (w 0xbac2be85fd0c06 0x3a43e982fb064e 0x110601887530242 0x135c26e84110a19) (w 0x122c61086170823 0x5ee2be817b1bb2 0x228c47f8ba711e9 0x2b4e30b8d428fa7)) (q (w 0x25ec1ed8433164d 0x141fb8cf10a1a 0x22c03a8b208a1b 0x298468c809b0162) (w 0xee41ce819e92f7 0x7140ff81fb12f6 0x2b4c2868d6d03ca 0x5ec3e98a611842))) (q (q (w 0xbdc14582ab0afa 0xc43a9812105ea 0x16744ca47d38882 0x2bae47e890315b7) (w 0x298417c850d1455 0x22b44c187e88a1b 0x1dcc3b589839166 0x263c1cc856f1e86)) (q (w 0xe74330819b0a62 0x4741f18eee8ed7 0x359c3b587a70736 0x1044245850d0516) (w 0xc8c2be8aeb1842 0x1f4c17d831f064e 0xc43a981210882 0x2e940fd83b887c7)))) (q (q (w 0xa2c1b0844185e6 0x1b345058bb9069e 0x266c66b814b12d6 0x3d6c7908943022a) (w 0x3a426f8a4d1aca 0x1c723b5c57d184a 0xaec1c185350e66 0x2ee41a786c70a32)) (q (w 0x25ac3668a0b14d2 0x8ac66b84770296 0x250c6d186590c02 0x3d6c47689311e42) (w 0xc9c19182eb1aca 0x3a42be8c250ed6 0x38ec64b074e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(24,76169447903163196956721177),(27,118211594018951),(36,62870636635062723996123271),(41,7822338328240803946633),(42,1049431081818857606),(45,309515236545801054768156917789),(47,8412539555310954938518),(48,95),(53,38688024574646132289126426),(55,66196252698791761784455307),(65,113648325292745171887915036),(68,106115422937269),(71,2810231495335905927381355382355454186629087320),(85,123314123386405015289085977),(86,76171477058537498595827762),(87,70375052722187),(90,1117012018358452376),(98,1135043461848121513),(99,9298023808193931870364),(110,4722834901214578393102),(111,9298023808193931911324),(141,117659959230615),(142,1026919683100868776),(160,13356005722548236771387),(167,122407096840672632358789126),(168,1825580289944514897476308764278790),(178,119859250954395),(179,107214867234971),(180,10552519497144876122134),(185,38688024552122086167093270),(186,16617317549041412627748213487919570978),(187,9298140903428007329856),(189,2821375058466302329825643508798677301410381910),(191,121508115734677),(193,138550948364331),(195,121508719665298),(198,873796744135131270),(211,80273610948643),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(221,14905419600110310195234),(222,121510196109447),(223,873793445264703622),(230,1026919682631073959),(239,10847144912192706764806),(241,12416630951),(242,11275657350),(243,12215181446),(246,1188999232510689289),(252,127243279689435022388150280),(261,136905573990569),(265,117660227911766),(272,10994736881380184383498),(274,12483657899),(275,11544125578),(276,12483649674),(282,500916249595990120877827675837286534676546),(290,8412701700842472407194),(291,563008783803441181),(295,8744666513181148037259),(321,105565532856492),(323,12886352016),(324,767614105156092543089925996566),(329,8966135548799832473746),(334,11289668611578937106450),(335,11289920813158069854226),(336,11289920815357093109778),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(360,117661167575174),(361,134706416558269),(372,564558995484840857727816499345),(375,37886912847968799182903890071195361414),(384,34458149440700617502900239),(397,614054529363309102598229131288),(398,911232676960712169855595683880),(409,7121285487298574753916),(438,11585118260682304167978),(458,76171514204247570609791144),(460,8043618164841483321366),(463,76473561164692741804105885),(477,80273610948675),(489,14794739153262386675778),(491,11585690321747621150840),(497,4929103434764322766730612370505753),(502,1468220762355195910),(503,846849518089057878094811643976),(508,423361457267326990),(519,118211527385238),(520,9150553451042148909206),(526,1116958686003912803),(527,869297544769151130),(531,1486237360156401674),(532,32039338462675541940101126),(535,76473524235186243129000075),(537,119860459298954),(540,1630361895557636173),(544,869298094525046962),(546,282270278373146871828672757766),(559,7626810007715157599873078458458128),(560,563008783803441169),(570,14295900304),(576,12470404365078758055954),(577,282280555275775397087943393298),(585,981902380739747986),(586,1089988771796639890),(587,1089990970819895442),(588,1089990970954113170),(591,921139219441970303187357696050),(601,9187577548526832779416),(604,9298262516566905512115),(620,968389381894357081),(636,2434136767347830231678982132613144),(637,9187505488733838868674),(640,8412692696941886718105),(644,136354006221005),(646,614084153875772429073357406358),(649,4722803383716654276633),(657,121509726740635),(662,8707655931444491026493),(676,2515266406971510306941989988876316),(682,2515308503280075520234416035397666),(690,12618090910408166268998),(700,194620672491619),(701,194621209362531),(702,227),(725,157783140155406),(727,136355079970966),(728,16644907176),(729,15638003880),(742,114852675792886373519163437),(745,36574286156395327020269648),(747,16913375436),(748,15906472108),(776,13724918087124272185396),(777,13724936101522781667380),(778,13724936103172250435636),(781,9187573042176412975271),(786,1117027414004367540),(787,76473487305655004100452498),(788,1135043461982617780),(808,4237642504136466479389822913818292476390613026),(812,1094498968963571890),(820,1094498968963571893),(821,28992077918),(832,14351864145614343323654),(833,75263602093181566812913712),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,2312442300355490579888528234397714),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,16616688737389691836617105506075492358),(842,3449143),(843,105560834596928),(844,3514655),(845,3547451),(846,73450582456316567458594962),(849,2203913),(850,100616455241785),(851,3350797),(852,3481873),(853,3514641),(854,3547409),(855,2028399433919380983149711151349784),(858,118477903405421912725274630),(861,3449113),(862,3514649),(863,3547417),(864,1540282755446235158),(865,68457777383735339923533166142359355421),(866,3947873480190300733454),(867,104575662488404121520398365),(868,9298276025712023183453),(869,3383583),(873,1121530462063755417),(874,3547423),(875,12483035179),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,3187015),(880,120960977158283),(881,117660630597718),(882,33617905245380423748739733119783545603611502395398),(884,3186987),(885,8006855301971831169081),(887,176474837827622),(889,118211795402887),(890,120960977617035),(892,13356577675302262276170),(893,3186995),(894,14757656497436332810258),(896,73147133372170714242826386),(898,2029367054480517152790),(901,3547447),(902,138555109113961),(904,136903694032953),(905,4722789854223926706202),(907,1121530462936432840),(909,4612231017210527318076),(910,23112704443565419390731292976442351592413818683464),(911,2515266397298923014271456770277404),(913,3350845),(914,80273610948709),(917,544992185666773048),(918,4722911477805097689144),(920,3547457),(922,2028448957264014187361744988487686),(923,3318099),(924,14942313105852063088706),(925,15906513073),(926,80273610948710),(927,15052993570294320398402),(928,1089951383434608754),(931,3187019),(932,702641815480746012),(935,3187027),(936,1116972981198831736),(937,58337422881250920301781017),(938,2596433184796368979650289248952342),(939,3514711),(941,1414189110893436978),(942,38689205310399632647012378),(943,2842911),(944,3514715),(945,916177787583101432530488442964),(947,80273610948714),(950,2892057),(951,1589841044185940016),(952,136355885244595),(954,136355885326525),(957,3023207),(958,1896045683048497174),(959,3449191),(960,3481959),(961,8929061901821495361670),(963,2434149150677748454006948261855266),(964,13873068499915758108760),(965,255045873673483131460744527882),(966,12416508038),(968,53330676514872),(969,13614057440757258764296),(972,11806479192865622130736),(975,24764219486),(976,9334921798841869369497),(979,9335151499467107565724),(980,3416435),(981,3449203),(982,4612167956917790154778),(983,102264245534769),(984,15369437304),(988,157236001693722),(990,316949224343182218854402818104),(991,9298140877039728304209),(994,68725987041368),(995,576509136654090295),(997,69290938346567771454956415572857290778),(998,68725987041360),(999,11031603344631304355874),(1000,4722911475055714762800),(1002,27918336094),(1003,28186771550),(1004,28455207006),(1005,38689869402193485445652502),(1006,837771247530205330),(1010,1657384043413250121),(1020,810742502202146832),(1028,684627416971264024),(1045,114362498007115),(1050,11806492703664504242205),(1062,819735405792378934),(1064,837749804301860922),(1066,864771402066083904),(1068,9003105606939157643476),(1069,1441220604597854256),(1071,963869287847886934),(1073,981864992377716826),(1075,80273610948704),(1077,2454431560583041301546289728946210),(1079,14020102025498824892508),(1081,103366643826860),(1083,103366643851442),(1085,14161469587),(1087,1135006073687965820),(1135,65893393987040003142942866),(1137,14161502355),(1139,114362766442567),(1145,1134987379708313724),(1190,1094495120471548102),(1191,9664462897),(1192,13429788191944845393964),(1193,12886081585),(1194,196819561537603),(1195,196819561537571),(1196,1026942225639678146),(1197,166029477363729),(1198,30226318708690562383929350),(1199,2629919),(1200,981847947531182163),(1201,16643858528),(1202,136349643227225),(1203,684613670861021273),(1204,38690090808156164995727385),(1205,157236270161942),(1206,86447346669393527331102742),(1207,94017909022854),(1208,846779546229465235),(1209,38689094508318756312367118),(1210,3449209),(1211,576512433712463889),(1212,102261024579611),(1213,40379925320970337562318173262224384136),(1214,3383599),(1215,3088671),(1216,4243161012903637884942),(1217,614074479849259890679734534169),(1218,1585337444088873040),(1219,1693419988130259032),(1220,119859250511899),(1221,2892063),(1222,28723642462),(1224,70375052591118),(1225,27717009502),(1226,4722911475605470642232),(1227,4722911482203211546680),(1228,4722803380417380696086),(1230,576514084926324816),(1231,3383611),(1232,79171683098705),(1233,2028448957264014187371642338213922),(1234,4722911482202540408888),(1235,38689869460746878073749542),(1236,824256599552082054),(1237,544999333499224152),(1238,100615380738099),(1239,1094495670428688586),(1240,423364756070678542),(1241,1026937277300359313),(1242,238050575859726),(1243,1360143716006101034),(1244,1878064824006098994),(1245,1094478076094898346),(1246,175930450911288),(1247,103916131229862),(1248,86444985328475523921633309),(1249,108205613165563492789141574),(1250,1585320401457315857),(1251,8412683683694915035271),(1252,157236270161934),(1253,576512432571498534),(1254,1360145915297792014),(1255,111225898316013242266624048),(1256,124523823969273488976912432),(1257,8965991420966902775942),(1258,282280554095039643588122443794),(1259,11437526296992653131814),(1260,11437499272096421175334),(1261,9298276039463032791218),(1262,14020088512500382261301),(1263,202318260568105),(1264,109962371203209),(1265,1288082823433101326),(1266,837771247731761298),(1267,139104596893867),(1268,175926222970905),(1269,86321931223104),(1270,176474837794830),(1271,1134992872366907451),(1272,423364755802210318),(1273,1121523864993988761),(1274,38689094508320955335622670),(1275,7084400972808057208860),(1276,576520132240212016),(1277,963850593868234838),(1278,3514721),(1279,29319919527920163474604080),(1280,37782510941179012280967185),(1281,38689205319407381120237590),(1282,38689205310393581171818510),(1283,3121473),(1284,11621872155385632800794),(1285,3416379),(1286,2580767),(1287,139102919434394),(1288,3481903),(1289,1396217593001721878),(1290,14765744323),(1291,29922832695026112912244742),(1292,4464634531777360658488),(1293,199018786103370),(1294,2810167),(1295,1292563883072208918),(1296,16980418780),(1297,3449175),(1298,977351494393905232),(1299,3468384250458058186778),(1300,1292563883072307222),(1301,100617260548230),(1302,70375052943416),(1303,576512433712496688),(1304,20335034462),(1305,4722830405312002261006),(1306,3547439),(1307,52174511276858908223245567086349860904),(1308,9335079443522806939842),(1309,1117010367546597430),(1310,2892119),(1311,3416445),(1312,133606032556210),(1313,1121530459983323305),(1314,1116998272918749241),(1315,139104597016753),(1316,7084297404314104045593),(1317,14315123807345938333762),(1318,1139547611231617208),(1319,16980418748),(1320,869297544769192109),(1321,16309330098),(1322,1139516821147631770),(1323,576514084926357584),(1324,194067023872014),(1325,194067023839246),(1326,986407080079573139),(1327,128107534688406),(1328,14430003350),(1329,18136064257745605194104854),(1330,1139547611231699122),(1331,4722659249833994665998),(1333,1139547611231748312),(1334,16913465473),(1335,2031745),(1336,4612122919272651816989),(1337,837755299443515453),(1338,1134992875118403645),(1339,1612355193964904486),(1340,113643749973274493660758072),(1341,614091407541384104182428123282),(1342,63228831621216),(1343,1139547611231699154),(1344,116560246309013),(1345,7453178238195995861035),(1346,119857237196827),(1347,76473745663672971553079447),(1348,102265051201563),(1349,539789009958216673758091608086),(1350,16711983288),(1351,842274297670213779),(1352,3481969),(1353,138553096110173),(1354,1139513522008572042),(1355,11585118287070851473434),(1356,1116994424628682904),(1357,846774596816076858),(1358,117653515984935),(1359,599229175598864247485581377675),(1360,986391133134454928),(1361,4612208486566060326968),(1362,119858981978151),(1363,315819923942893322480624768467412882833544),(1364,130873009199294454394388522),(1365,102816753819802),(1366,1094477526070411402),(1367,16616688732438838669006218255830958086),(1368,2028404384168011861222355525255174),(1369,264949393987766173110248816646),(1370,113643749955256794804297784),(1371,13872496542762679066649),(1372,1089992620221554834),(1373,1855553419583389744),(1374,1116998267818156087),(1375,1630414672786972770),(1376,4722659249833994698766),(1377,13651153631026661179442),(1378,12214599719),(1379,136355683123305),(1380,1135028616293875868),(1381,1116998270905163831),(1382,1116994970223206443),(1383,76473487301162949479456925),(1384,1612345298024710199),(1385,1139547611231355047),(1386,166037463367722),(1387,11806492734451232464944),(1388,1657395038596636689),(1389,4722911475055714828344),(1390,65288783417705657437175956),(1391,6490997537324055928356931486883896),(1392,128107467563142),(1393,14020102025498824892476),(1394,76472970792326687528386754),(1395,119311374540934),(1396,1117027414004408500),(1397,74961296599082991776088120),(1398,9664462863),(1399,139100838338653),(1400,990912328639144083),(1401,13651113095330943262770),(1402,3481963),(1403,9335174031210079281335),(1404,139104060407989),(1405,11585073225236054728730),(1406,3416427),(1407,1103514963975757970),(1408,13355960682153647882282),(1409,576512432168812558),(1410,4722848419710847377458),(1411,76473708765660331235451051),(1412,14698438810),(1413,9335079443521531822237),(1414,102816283836554),(1415,68915671624569631903293579),(1416,1139544860908855483),(1417,1711436585058926652),(1418,101167351906355),(1419,1026919682631098536),(1420,118761685852310),(1421,3468379729814993911822),(1422,1094495120404332698),(1423,1657393389530382384),(1425,7084252354570109820987),(1426,8412710711340798935190),(1427,114362766647431),(1428,70125667395848190443806784),(1429,118211594494102),(1430,120410617782426),(1431,9187577545226888601768),(1432,1103501219409182857),(1433,101167351906343),(1434,118211594076295),(1435,4612109392530448465962),(1436,1116998273120706712),(1437,864793390217691179),(1438,76171514204266814009671880),(1439,9298280542513307254996),(1440,1089970077414260850),(1441,69955552220664109067963232467118645286),(1442,1094477526070509718),(1443,626466576767665238676866613420),(1444,1094477526070542490),(1445,869297544030929050),(1446,9335169527061367455961),(1447,1121530462131003561),(1448,1099011914909311159),(1449,133605831188693),(1450,1094498968963555482),(1451,100065222246415),(1452,8154384215269987958920),(1454,38689205319406831901319190),(1455,157236001456153),(1456,1094498968359362743),(1457,70374582861849),(1458,4612231017210527285304),(1459,576514084926357592),(1460,4722789871818260496410),(1461,3210003717241516040217),(1462,3468240117676453838862),(1463,1139516821147066461),(1464,1414163272303001629),(1465,7505387856700126030729720984199195),(1466,1630371791766306890),(1468,563008784273490000),(1469,1288081174434127894),(1470,1121529362753708233),(1471,70375052623894),(1472,102815746965565),(1474,995365892903387224),(1475,11879637126),(1476,4722789854223926640666),(1477,576512435457318934),(1478,78623672090646),(1479,1288079527045947421),(1480,4722929486155689426973),(1481,133605831123122),(1482,4722929496601989464156),(1483,139104597278924),(1484,4722789853673566847002),(1485,4722789852024635015190),(1486,38690090763120168722120729),(1487,118761685926023),(1488,194070110748686),(1489,109413756493959),(1490,101167352135848),(1492,123623216985055448723996682),(1493,2515308503280075497729613917339700),(1494,1612355193965133894),(1495,316941969976585270539126980630),(1497,1396163716999209010),(1498,73450582312183786861117594),(1499,1139547611231781084),(1500,1414189112973811762),(1501,972895731106103367),(1502,995414823251222622),(1503,15638003879),(1504,76171514204266811861926055),(1506,1558296054712582203),(1507,9298276039463033012434),(1508,1121530461929537689),(1509,986403780672577675),(1510,995365892903387216),(1511,869297544366366874),(1512,133055739748507),(1513,101167352135815),(1515,9664208945),(1516,1585320401054597185),(1517,123617277192009961460531234),(1518,4722911470105966075952),(1520,123616539322239865447612450),(1521,623997044361371742119478616244),(1522,9335119967121279770802),(1523,9335043405927614472370),(1524,145657470096019569166547312004427082432546),(1525,1139540462862344379),(1526,4722929491653247500336),(1527,9335169527061367193780),(1528,1139531665762771132),(1529,1486237360156401707),(1530,828762948696940713),(1531,66499000329221324648669206),(1532,9298276039463033053394),(1533,576512433712496696),(1534,864790096045736000),(1535,83021718601754),(1536,56523849801498872185888816),(1537,1139544860908806301),(1539,101167351095319),(1540,102816753819818),(1541,309517956149306867213540851746),(1542,252561531298705554139634548742),(1543,76473745596115677668245698),(1544,120960977551387),(1545,118761685434451),(1546,76171514204266811861917863),(1547,9335169527061367455956),(1548,13873608934620693921833),(1549,8929206035155875692742),(1550,95207631098035764162396189),(1552,1139544311555875029),(1553,972895730301067417),(1554,1139544311555612853),(1555,1000292125438272184708288053282),(1556,1378133375638200343),(1557,14020088512500852416604),(1558,534855084556336815274632355976),(1559,76473487157030168680571050),(1560,1139516821147566234),(1561,29319808829428677921341469),(1562,106390195055573523063570461),(1563,1089975025887764626),(1564,8929066404872709161106),(1565,1855553419583356976),(1566,8929215044004330766538),(1567,11879669915),(1568,846779546229678251),(1569,13577380167728990265421),(1570,118761684885527),(1571,1666447872617250931),(1572,1094477526137757862),(1573,13761721467540317995042),(1574,8412710713539151020189),(1575,1121502422705299632),(1576,995415378779332754),(1577,136905573728345),(1578,9187505488733100589209),(1579,139104596877450),(1581,1072084487061781021328693927950),(1582,11806492736650255753272),(1583,1094495670428213395),(1584,12618090910408166268950),(1585,1139540462862344349),(1586,9335173998771600531624),(1587,1139547609687875765),(1588,8929070911221921120426),(1589,8929215044004330766411),(1590,4722888963654916227154),(1591,842273746773524627),(1592,1612416766616059942),(1593,85220741857302),(1594,1121523865061089449),(1595,1121523865061097589),(1596,1094498968963309715),(1597,139104597278893),(1598,139104597016685),(1599,1288081174165667865),(1600,130306826453197),(1601,626472924476817990714052501698),(1602,1441220608355999797),(1603,1134992874514653275),(1604,1094478076094898330),(1605,869297544769175725),(1606,1094477526137757864),(1607,8929215044004330766541),(1608,13208765036330985783399),(1609,139104932790485),(1610,921139219441970303187357958226),(1611,1089992070801309901),(1612,3984933620768070565905),(1613,68916852301775236653883546),(1614,1089990971088363721),(1615,9150287705671201398812),(1616,995415378108162204),(1617,15089887047994768236578),(1618,13208413748962376736809),(1619,1139516821147631786),(1620,157236001693710),(1621,139104060121269),(1622,297140974714950986839901093940),(1624,990912328639078547),(1625,4237315833064303522959802078134545244209348674),(1626,1094493471136735379),(1627,1121529913046376658),(1629,851282596369686674),(1630,1666430276136091730),(1631,819754099772031030),(1632,1089990971155439762),(1633,15200693644017212915800),(1634,111834825765780588316999730),(1635,503638508511097500995821946896978467684418),(1636,9335169527058145902764),(1637,38690090776634818109644856),(1638,38689463587336311984750609),(1639,28723388481),(1640,563001634830377008),(1641,1094495120471548105),(1642,114362766901263),(1643,9150566928848098377817),(1644,1139547609419415733),(1645,1121523865128444088),(1646,3468240117676453863438),(1648,8117553796211801292946),(1650,13651108587333000773682),(1651,9298280542513306992820),(1652,968375087236694151),(1653,104575551798932480008347677),(1654,1855611148171870256),(1655,7626800087267668160892827654226016),(1657,118761685434503),(1658,2150183023526277184971203076702218),(1659,57128644878783260614418486),(1660,38690090776634817572773936),(1661,3579091724402713559069),(1662,37782510954694209209499677),(1663,1116992773347090489),(1664,1000292125770471208420668547106),(1665,114852675792881974466011165),(1666,309521583849251543470790049826),(1667,15089733922307694616582),(1668,14020966716625669070901),(1669,14315123796898967068706),(1670,14942272563556993163270),(1671,14905419607257672720418),(1672,102816485294234),(1673,75264044968212307621019794),(1675,133605831155925),(1677,981904030141407378),(1678,120960977551507),(1679,1896081971361931352),(1680,819735406262214710),(1681,601707171482019217629267410998),(1682,103366643761299),(1683,157236269916174),(1684,1139544859902181549),(1685,282281160255261575416230772770),(1686,139104597016748),(1687,1089939837421527146),(1688,9298248963432396005392),(1689,968388282651123847),(1690,76472970792326687394119834),(1691,1139547611231781052),(1692,1103514961828012178),(1693,12212194965348715659298),(1694,819718361281486902),(1695,7969961829223346929810),(1696,76473265980763713637466300),(1697,136905573728423),(1698,13577380165530235494448),(1699,1657391190574424129),(1700,1139516821147680944),(1701,12064621012759039246370),(1702,1896078671618916402),(1703,53332488683585),(1704,9335174003719671251113),(1705,990912328639144093),(1706,11806461196059701379097),(1707,1630362445917470779),(1709,64684283546847403920375894),(1710,9187347846252058771629),(1711,3579091724402445123609),(1712,1121523865061171383),(1713,136349643120727),(1714,136353804386393),(1715,134704335896755),(1716,16376553682),(1717,1103483076057931942),(1718,6752183951195412414550),(1719,83569997979735),(1720,1089954680358510679),(1721,16309174450),(1722,8929061902373466046630),(1724,1044952773643403353),(1725,1135022565288525917),(1726,918845935957803149),(1727,819740898048262171),(1728,7121262966551994310710),(1729,2596433185703174033832901165203485),(1730,15906472107),(1731,74960522101592658407694488),(1732,9298276039463032750258),(1733,869292046204240024),(1734,120406858768467),(1735,18112759891526742782501747786997104674),(1736,13208386729564038815782),(1737,74960522106096258035064984),(1738,113945981428164955405484061),(1739,869298094457921712),(1740,8929061900174174257319),(1741,101167351849095),(1743,16643866729),(1744,626471412470831097305934168220),(1745,1116991675178483832),(1747,103372086783084842814472214),(1748,1103500670391722134),(1749,1049431082355728518),(1750,121506437988496),(1751,846779545692528779),(1752,968375087236792473),(1753,76171477315281164759933111),(1756,13651113095330339184727),(1757,1094477526137757873),(1759,124806650757288),(1760,103366643826731),(1761,8412557571359201657000),(1763,8412526040113757872262),(1764,1135041812513841332),(1765,9150566931049000927325),(1766,9150404784419448447030),(1767,8043694750228364476572),(1768,12618090910408166268953),(1769,623997044472097261801946415304),(1770,13872528070710125191224),(1771,1094498966211616915),(1772,1099011914909573335),(1773,1094495120471548039),(1774,15089733908563463725062),(1775,990912328102273181),(1776,1094498968963571829),(1777,68915671624569631903293594),(1778,1914098568290500656),(1779,68915893003520062491336849),(1780,842270998262898835),(1781,1094477526137757831),(1782,68915671629080378624761991),(1783,139102986346675),(1784,76473708765672976156090523),(1786,136903225057464),(1787,936859786657513607),(1788,623997043402050974995499638963),(1789,846779546565165203),(1790,9335169527058145902769),(1791,626472622208311955877938004148),(1792,120410617364555),(1793,626472622208289437329776861356),(1794,73450582447309368270971031),(1795,11437499272096421175318),(1796,1139513522210095258),(1797,1094495120404078731),(1798,810742502202212376),(1799,98967590600810),(1800,1135026965348057115),(1801,10552519480648845975566),(1802,1139547611231748280),(1803,1139544861982597307),(1804,837732759723499571),(1805,117659959230487),(1806,102266795638827),(1807,8043483057952845250653),(1808,98967590600800),(1809,544988887534731344),(1810,837755298705260571),(1811,963872585039691799),(1812,83566575018007),(1813,481935191867523089),(1814,869281049946030096),(1815,1630433370859986986),(1816,136351656640551),(1817,8966144560948835467414),(1818,28455182430),(1819,11806564795895641546812),(1820,1396163716999208998),(1821,411077715929231053555777610326019267510278),(1822,10551960980966120595481),(1823,7464827993182615970489868801671212),(1824,544992185666773017),(1825,166037731803174),(1826,175930450911292),(1827,11437247068317056942099),(1828,14905496164052754554914),(1829,1121502422369714342),(1830,1823994135250616335),(1831,129666223359703027364331542),(1832,4722789856972504219665),(1833,16711983320),(1834,1630371791766306875),(1835,138555110088899),(1836,8965986917367544127627),(1837,1099011913835569335),(1838,10552501459653266948122),(1839,1288081176581857297),(1840,122408351372412926619615298),(1841,123314123386402266510065730),(1842,2434178864865468816027776591470626),(1843,91284894117785883143143462),(1844,123315045737123898500644930),(1845,828762947891437703),(1846,6863017558368784269427),(1847,1914089222441812010),(1848,626472924476817976968210743453),(1849,123617129618052973334986786),(1850,50180425894264476946820392258879422498),(1851,12987070831177568575505),(1852,8965959893569615552647),(1853,2535600814892773518725530872250402),(1854,14351864159359312551942),(1855,963872585308356635),(1856,563008783870836778),(1857,139104932503731),(1858,549957784193497929607120731413282958934050),(1859,8966135553199758000274),(1862,7896075758337100275728),(1863,14351864157160289263626),(1864,13577380158382671265809),(1865,1139547611231649980),(1866,38689869402176441069002778),(1867,1693419988130259000),(1868,576514084926357521),(1869,1360110179760431127),(1870,68725785501755),(1871,139104597016669),(1872,93702893101279751723859995),(1873,13577380167729191649328),(1874,7627107077052457967525339045756980),(1875,21270183481375530474336865483927928866),(1876,247607957310063223078872473634),(1877,117657408552975),(1878,4125806661722910743014263376384913609589063714),(1879,7890174276882748849167238816874502),(1880,139104933011634),(1882,990912328639160477),(1883,76473561128674390548431036),(1884,950361788171845811),(1885,6308765756),(1886,1139547607540342956),(1887,38689869460746878073782314),(1888,626472924550667999259517182118),(1889,91284451747277607612579854),(1890,91284451747277607612530702),(1891,563016480385097815),(1892,76169411027718040785748122),(1893,11806492703664302792721),(1894,391843957598208026),(1895,65288783422201560281809041),(1896,7895855052269082558486),(1897,85771570872335),(1898,9150233632238566301712),(1899,12987084341976450695185),(1900,9150233632238566301711),(1901,13087637675),(1902,38689205319407381858934810),(1903,166029477330961),(1904,599228873367202145806010007638),(1905,73145768047355095379853403),(1906,460560847443929816517009170519),(1907,15369650290),(1908,174241189181094296831908329615223142039558),(1909,9150404794861318774800),(1910,7158165463545855164550),(1913,134702188167317),(1914,123314123386407213708361757),(1915,38689205319407381858934843),(1916,626463855688311806795829280920),(1917,4722848419710780194842),(1918,1585381974309797953),(1919,563001636575256635),(1920,1693423836756484184),(1921,792372905794208221733037932558),(1922,11142108172536653242382),(1923,129359785358015156426326031),(1924,856683827105006567344938033178),(1925,981902378725490711),(1926,16617195854582279560451134473835200518),(1927,16616688727486171559200521059907477510),(1928,4722803383716654194714),(1930,119857237680263),(1931,626466575550026989830371754123),(1932,20771215915288153484462613428554760226),(1933,837769592356388891),(1934,481935192270266385),(1935,136129065544313701107162930590431700123682),(1936,136351925076011),(1937,2434178864865653283477311055216692),(1938,66526762246199),(1939,1134963187700703323),(1940,74960116241692341310070841),(1941,1139540462795194525),(1942,1010189298781447905144931418178),(1943,1135026959979126877),(1944,1427383821771524477168996784050499618320039951),(1945,4929100957977402257311998572978240),(1946,7084252339178893434944),(1947,12765628835850292445195),(1948,1026919682966642856),(1949,13208386729564038815799),(1950,76473708765663080484339884),(1951,111829881506892948152139803),(1952,1121523864994062489),(1954,113648177466575609580175416),(1955,9335169500120178032760),(1956,139104597057717),(1958,1945623765682094128),(1959,12148154512),(1960,837755302261956635),(1961,4722789854223926640669),(1963,977382286491435161),(1964,85222285639774),(1965,9150422813660022513722),(1966,5030577370715572562877469703208982),(1967,626466575771405937512113602728),(1968,102264245534735),(1969,9298275989428407902297),(1971,10551960996359551819801),(1972,9298275991627162722397),(1973,65894131933376787627720839),(1974,9298122867041077305433),(1975,76171513983567890065268905),(1977,8929075414271926919334),(1978,6789212565475876470904),(1979,106112603734044),(1980,106113409007632),(1981,626472924476817994559859818664),(1982,15638143144),(1983,626472924476808980763803721880),(1985,73450139590326015885500550),(1986,8966081492959786098840),(1987,76472638633827674608738456),(1988,21270163250965454466994218360239751234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec72f897b1001 0x27843a881e50d32 0x2ee41f883f70e32 0xaac66b84db1842) (w 0x35947ad89430516 0x1ec417a82f702f6 0x5ee2be84df149a 0x14341f38d671a51)) (q (w 0x135c61083f10916 0x23bc7a38da309b6 0xc9c1918d651266 0x1c742be8c2502f6) (w 0x137c27684f309ea 0xc43a9812107c6 0x1764256866682f7 0x29ec24b81c7072e))) (q (q (w 0xf8e06d8d67056a 0x7945d280070569 0x190c3118d750402 0x14fc4ae450d9ac2) (w 0x16542c9883703b6 0x355c3f885db0336 0x2bf43bf846f08d2 0x26745b3857708d6)) (q (w 0x228c47f87d50fae 0x199e47c890111fa 0x2e9459786230569 0x1bd450a81b08e3b) (w 0x119421684fa8e67 0x119c70f80910022 0x1ccc4ce8b671322 0x7ec627839d05a6)))) (q (q (q (w 0x1c740e18d751a86 0x45408984d1099e 0x1c762868a8d01d2 0x24444228c1d0eb5) (w 0x2642399c9411162 0x1cfc34780ef0132 0x6bc1e18581093a 0x11ac39985f30bea)) (q (w 0x26745b380af0f52 0x313c1b0839d0faa 0x35c0f28a0f03f6 0x10d415a8b350166) (w 0x13ec30186231ace 0x298414581cf1a86 0x199c38e82f505ee 0x6c2057ca8d0a1a))) (q (q (w 0x4d4179852b0862 0x4540898b7f0c4e 0x32c20d8ca1501d2 0x189e17a862710f6) (w 0x377441741b18362 0x2554252873f1a0e 0x11ac2ce89ab12ae 0x2647ae8a8b1e02)) (q (w 0xe645bf89910336 0x1f5c3bf89930f76 0x1c764ce8b67087e 0xf941f081c1168d) (w 0x137420881e507e2 0x29841f18b3509ae 0x1c7407482f505ee 0x199c5b385310362))))) (q (q (q (q (w 0x341a057c121015e 0x3a45bf89910132 0x1ed464a847709ae 0x170c21d87390e7e) (w 0x15dc57e87a91aae 0x24c479089430faa 0x25944a388ed10f2 0x14341f1cd651eb6)) (q (w 0x137c27684f309ea 0x2be3258121015e 0x14a426984cf154d 0x4a409a8041141e) (w 0x263435e80e916fe 0x36a43124041942a 0xe6c330873395d2 0x106510804100be))) (q (q (w 0x66c7ae8adb1515 0x360c41f43998732 0x4c780886911b6 0xe6c7a3805f1682) (w 0x3a43998e9f073a 0x119c29880410732 0x264c4ce8b670f76 0x16c418f82fb0cce)) (q (w 0x4e05783270646 0x13b427984f507c5 0x2bc193801309be 0x192c3a9812102f6) (w 0x6f40d940138062 0xf2443d804197d6 0x15f41138b610486 0xaa44dd835900f6)))) (q (q (q (w 0xc4009838b00bf 0x1ccc5928660815f 0x378c0be8bea82f7 0x370c0cf823d0492) (w 0xbac6f884d6837b 0x352412183571862 0x37f46648bef1aca 0xbdc0fd8dc28733)) (q (w 0xe2c5278d4905ea 0xa2c1408ba487c7 0x1ea423785f30fe2 0x23fc3ea899d0aee) (w 0x6f22d8c90111fa 0xc9c5278ba505de 0x30c20dec38b189e 0x293c0be8b0b1db6))) (q (q (w 0x2e3423242ef8716 0x2fac2ec873b0892 0x358427f84d105de 0x7041408207033e) (w 0x3a408a8113037a 0x6f61c58c4f0112 0x67c5be8b0b17d5 0xf8c6f38f870492)) (q (w 0x16c40de82f514c2 0xc9c6278a470c06 0x2baa0dec38b149e 0x30c41758df102f6) (w 0x175412182fb06ae 0x37f46648bef1a92 0xe2c5278089037a 0x2542378c5a837b)))))) (q (q (q (q (q (w 0x2df46f387f10cd6 0x81c2d98ef9174a 0xc9c6278d6104c6 0x6f426f838b149e) (w 0x4c3a98121015e 0x137c04483990062 0x4c1c580af037a 0x4e09087530062)) (q (w 0xd6412180d90081 0xaa472c89bb16c2 0x2e844e240318716 0x210c3fe813b012a) (w 0x91c3f04041915e 0x2be2e38c990fd2 0x86c04a8a591389 0x10405788b51006))) (q (q (w 0x6646278263033a 0x1fa43d687e0837b 0x2be05782731ea2 0x4ec04a82730d89) (w 0x2bc45a88491006 0x91e0ce87fc815f 0x2544e2827314b5 0xe66124828485df)) (q (w 0x1f822d8ce7f1cb9 0x254762466780b6 0x1b345058a968e67 0x1b9601386e48e77) (w 0x1d4e7b48e991001 0x243c3f984611149 0x1dae5498ee5122a 0x1fc448284611145)))) (q (q (q (w 0x167456c47ad91fe 0xf406d87828fa7 0x36c426d84d705ee 0xfdc0f2487b8222) (w 0x44426e82f712f7 0x266e01e81e4931f 0xbdc24381ff1859 0x1f9252cc11109ae)) (q (w 0x1c3c36c83d30ba2 0x2654306860f0632 0x167462187bb130e 0x16a18cc9930f36) (w 0x201c40d88051382 0x36646ba460d9022 0x4ec39d470f974a 0x38b2306c8050c1a))) (q (q (w 0x19ac34c8a350e66 0x208410d860d131a 0x1836009880d104e 0x24fc49c84610ff5) (w 0x171c6a24461915a 0x1832399c8030ffa 0x16c420473b8332 0x24fc43688e1124a)) (q (w 0x359c321405b915a 0x263e5d28503131e 0x359c1ed855d19c1 0x358432185b30c32) (w 0xd8405749c18556 0x270426f8041037a 0x18344c787ad0ed6 0x1fa2057c73b174a))))) (q (q (q (q (w 0x25543fb88030cce 0x1dfc2ce87d312ae 0x2b44c987d70f36 0x2e94145805b015e) (w 0x254399405b8e76 0x2b44c989910f36 0x3a4097828b1ac2 0x7ec23082f705e6)) (q (w 0xe8c1dc8263040e 0x16c056c1c30382 0x18340ce873b0c1a 0x2be2e38d2e80b7) (w 0x24e40dec60515c5 0x365a1d1c93f1276 0x1c3c0e382c7050a 0x16c30680ad174a))) (q (q (w 0x16e306819d0e76 0x7e412f801b0085 0x1a840dd81d304da 0x18d436d87390c1e) (w 0x13ac27887d31886 0x26543cd87bb146a 0x16744c9866b0fae 0x201c40d82fb103e)) (q (w 0x8ac19388251022 0x209c191831f1c1a 0x4c02d83250087 0x51c0a186e480b7) (w 0x11bc4c8819304be 0x263434c809504e6 0x7e63cd87d2815b 0x11864128993103e)))) (q (q (q (w 0x1f7c40e88131ce2 0x16c1ce81990336 0x33b46b0460d8026 0xbbc12f84df12fa) (w 0x11bc04a8d75039e 0x1f7c7a7860d08c2 0x6641dc819b04c6 0xbbe009805b073a)) (q (w 0x1e6c51a87d30159 0x1f7c056c9930cd6 0xbbc19388250336 0xb5c0cc8811101a) (w 0x301c5cc42ef8026 0x183610d846196fe 0xa2c1a8821b1041 0x19ac074869b05ea))) (q (q (w 0xbbc402813b16fe 0x1bfa307c013101a 0xdac0c9829f1c9a 0x2e645c48699017a) (w 0x208410d8b7f131a 0x204440382d70bd6 0x203417788050276 0x1e2c4e5436b8026)) (q (w 0x39340dd826d103e 0x64c05e8291012e 0x263410d86991732 0xdac411882116fe) (w 0xc7c1918e0d0456 0x2034402813b0c1e 0x4c40d88071022 0x2b4c7ab436b85de))))))) (q (q (q (q (q (q (w 0x1182307c325149a 0x22cc423813b1e42 0xdac19282ef0c1e 0x6743f4446180b6) (w 0x2d9c2988bf68c1f 0x139431586678e3a 0x4ec4198f888db7 0x67402046e59512)) (q (w 0x3c043728b990436 0xa2c372c9930f76 0x139436d80e905ea 0xdac19282ef0c96) (w 0x1b6e230805b0bd6 0x1b6c47f8e7f0c19 0x18361b5832505de 0x183c36dc2731999))) (q (q (w 0x22b4451859d09ca 0x1836230836b0c1a 0xbdc52c897b09b5 0x192c372460f8222) (w 0x3e2445646e58bd6 0x137c37288a9113e 0x18346d8828b0c1e 0xdac19282ef0c96)) (q (w 0x1186230805b0bd6 0x18365bd896b1071 0xd42307cee3121d 0x86c0c580e9162a) (w 0x2292372ce130c1a 0x227c41788b11b06 0x183c372884f1152 0x19ac34d898d0d32)))) (q (q (q (w 0x2c2462a850c8c1f 0x2dec09a8847141e 0x1ec44c6869916fe 0x137c28646e5864a) (w 0xd42020c9430082 0x674020821b1d36 0xbd417b828b039e 0x1a6c51a86e501d2)) (q (w 0x106192860f0cd6 0x141c62a8a39191d 0x22cc28685050a06 0x1ec430780411142) (w 0xdac23082ef064a 0x6742d8404180b6 0x14c407486268a0b 0x18ac2728b670cce))) (q (q (w 0x21ec5de81b08a1b 0x16c307850d0a0a 0x1a641b5832505de 0x1062308041131a) (w 0x186a02dc21b1601 0xbd47c2857d1c0a 0xc9c1548c4914a2 0x151458988208363)) (q (w 0x1f241b08389100a 0xe547b78993189e 0x4c41388250362 0x171c5ca41b18082) (w 0xdae0ce875285df 0x8040978d610189 0xaa46248c8d05ea 0x1040d88461864a))))) (q (q (q (q (w 0x1f2432a88028a0b 0x35ec52b899308de 0x444321860315fe 0xd841aa819d025e) (w 0x2f041dc8e4b05ee 0x2a3c1ca81c31ede 0x1041928199151a 0xe540cc836a872b)) (q (w 0x38321b5c1b10a0a 0xaa40448a51018a 0x7e64c981f8818b 0x4c40f819b0fbe) (w 0x18141778820872b 0x20142a280c51046 0x209c3158041072a 0x4c021836b0026))) (q (q (w 0x3162a2883e8087 0xe5602084610085 0x383c08e80c51855 0x1fea062cb4110fe) (w 0x4d40c980950e66 0xba4131823d1696 0x1a6406281c91916 0x264c4c6879b0f92)) (q (w 0xc940cc8ba50546 0xdac1ca80410086 0x23c2728ed0818b 0x18ac02080e90222) (w 0xe54062804306d6 0x1ff46c887fe811f 0xd841d187d30b3a 0xbdc0e781fb0772)))) (q (q (q (w 0x3140218325011e 0x1dfc4c987c90f36 0x6741b583950fae 0x5f461840438086) (w 0xa141cc823d17d6 0x3582047c19f1a92 0x7e441240c5944a 0x81c237881f018a)) (q (w 0x352400987df011e 0xbda047c0410086 0x2dfc26f80e915ba 0x37d46a040c596ce) (w 0x14c409a80c485d3 0x2fac70b8ef31862 0xa141cc8a51047a 0x10c04781991a92))) (q (q (w 0x35846fe40c58082 0x70c1c583e3025e 0x7ec62482070382 0x1046a480c5011e) (w 0x3a44400408f8086 0xa040448e0c818b 0x3524047819d04fe 0x23e02180410026)) (q (w 0x84409a82731361 0xe2c15489bb06b2 0x11bc4fc436b812a 0xdac5f785c504e6) (w 0x10418f83270716 0xc21b5c08f0086 0x2b6a018c8130afa 0x202459a881f1aca)))))) (q (q (q (q (q (w 0x34941758df102be 0x90c40b83571862 0xc44118bef1b06 0xdac3ef819b100a) (w 0x206c4038811104a 0xc9419383231c1a 0xe2c04782fb063e 0x4e02080130086)) (q (w 0xc946b0812f07c5 0xf1c2188eec8063 0x10e23787e08083 0x228a047cd6f11fd) (w 0x20da18fc80d09ce 0x26aa1b5c80509ce 0x260c40643958c0a 0x118622385228747))) (q (q (w 0x3922282c20d1b55 0x157c363450d8352 0x16c62b18b7a8a47 0x25c2307c5671e6d) (w 0xa8c5da462781a6 0x1b1e33e89bc8ccf 0x3512372c66f1885 0x157c73b471d8cea)) (q (w 0x1cee2c187868e67 0x3aa23a9c5691635 0x15a4513476b835a 0x1e1e5848c9a8ad3) (w 0x1cb22b1c5631405 0x6e418e472d8cfa 0xc760d68aae8373 0x3b5a3d6c55f16b9)))) (q (q (q (w 0x157c3aa45618ac2 0x1f4e1938be28eab 0x2f0241cc393159d 0x2a3460a487b951a) (w 0x157e2af8d8292e3 0x2fb24bdc67917b9 0x159c79949838cde 0x117e237845e8acf)) (q (w 0x263e2f285c70ff9 0x27063f985390fc1 0x3d7a4fcc243162d 0x15dc39e4a03823a) (w 0xe5c7a78d96944b 0x2966020852a944f 0x2c92534c23d044d 0x171c48e4a8997a2))) (q (q (w 0x253c04a8ec29517 0xc940ce8aa78fea 0x25c23e8c0c955f 0x65426384c90132) (w 0x26ac31980f30b4e 0x248446b8d631032 0x1b544c987bb10ca 0x2abc3eb8a230cd6)) (q (w 0x1f643358a110daa 0x247c00989210c0a 0x2abe00988f71246 0x4ec40c89eb1075) (w 0x1dd41ac4acf81e6 0x229c23b82a91cb6 0x2a1409d84c717ee 0x26345bf8757026a))))) (q (q (q (q (w 0x66c3fa4ad99076 0x3cc4c88ad9012a 0x2abc47b8d651032 0x4ec4534add8026) (w 0x1a6417a81930552 0x2544c8898d01d2 0x6744f587f51076 0x4c1d38add064a)) (q (w 0x2246ff4aaf955e 0x20ec09d88a70716 0x3cc40c832513d6 0x1a641d389910326) (w 0x36145f749eb931a 0x283c1c580891862 0x4ec6d38135114e 0x206441d80f316be))) (q (q (w 0x1fd40ce819b1aca 0x1a643ab89eb012a 0x27ae00988f7131a 0x2fbc61882431e79) (w 0x27ac5574add8716 0x2644567819293d7 0x2d7a567c98d0d32 0x359440c863712fe)) (q (w 0x180c52882fb064a 0x1ec62b8135044e 0xe2c15489bb06b2 0x2b624bfc8f71242) (w 0x66c6b2881901e6 0x2b3c04a87f5033a 0x27ac1d3897f114e 0x25fe00988f7155e)))) (q (q (q (w 0x1f645088327154d 0x4c4f5c98d0d32 0x179412a85be954f 0x1f4c2e385770b36) (w 0x2dec45380891236 0x206441d80f31322 0x1a64553819d0336 0x1f644c68a9115ea)) (q (w 0x248c47b897f123a 0x25fa553c013123e 0xd624f5c01313d6 0x229c1c58d491bce) (w 0xc9c54681350276 0x20640798b7f1076 0x2a9c4f5819d0336 0x2a9e00988f712fe))) (q (q (w 0x294430d812f1f09 0xc9c1548c4905ea 0x20647b3883a8c37 0x1a644f5819d0336) (w 0x23dc30d88a7131a 0x186e009897f154e 0x1ff24bfc3c90bf5 0x1c724f5c21b04e6)) (q (w 0x20ba3cfc5c70f3e 0x1c32553c8a50a76 0x349a557c99516ca 0x200c48a8849012a) (w 0x70c10387d2959f 0x27742c08d2a8fa7 0x2b662e38e5513be 0x2752360c6c1119d)))))))) (q (q (q (q (q (q (q (w 0x39544ee80c10b02 0x171c582821b069e 0x228c27288a693bb 0x1bf600186fc9147) (w 0x2abe4ca8aaf158d 0x66c31c8d95105d 0x229c45683a30b3a 0x21021d1c8b3116a)) (q (w 0x26745c889a10336 0x2412563c93f1236 0x24fa571c92309ca 0x1e7c48e4aeb9f12) (w 0x4c48d89211246 0x6f448e479f84c6 0x1f24009891f1246 0xee41b089211326))) (q (q (w 0x258c4cb41bd8026 0x4c48f89230c0a 0x1e7c0de892105f6 0x2246c441bd8026) (w 0x1fea3cfc2a90afa 0x1e7c0de499784e6 0x35d40fd870e8f3f 0x2b1e4b28ac69603)) (q (w 0x109a3a2c74507d9 0x74c4d14b158a1e 0x37645534b1b8b92 0x2a9e32986570c06) (w 0x2774553819b0f5d 0x98c13483b906c2 0x17ac2e3871d13be 0x2774009891c93bb)))) (q (q (q (w 0x15f416b80131246 0x1f243cd866b0d36 0x186c3ea8afd1326 0x2aa24eec1bd0f3e) (w 0x98c10d8ad906de 0x246a553c86d0bd6 0x180c6ec890d0a6e 0xee41b08b130ca6)) (q (w 0x2a4457a87c9154e 0x38d42e3866b1326 0x277449f88ad1272 0x6f43cf857d0c36) (w 0x2a9e10d8aa893bb 0xbec4538f5b0745 0xe8e3cf89dd064a 0x1f7a554cc9f1075))) (q (q (w 0x272256cc4f508de 0x2b6448387f50146 0x340c55440a38336 0x2de42e380a31526) (w 0x179431a86031bb2 0x2a4436a87bb0f92 0x38d4335899315b6 0x15f430d85c70746)) (q (w 0x277419282fb037a 0x13d448e40a38b3a 0xbec051882115b6 0x248a051c9dd064a) (w 0x28c56d83a39ec6 0x2b1c4ee832505f6 0x372a051c9dd064a 0xdc468186531bc2))))) (q (q (q (q (w 0x14c475a49dd908e 0x244c52b83b90916 0x314399846f04c6 0x1da40cd89211002) (w 0x38d454885c71326 0xc940d889209553 0x264c3e489dd1552 0x250c2e388b30c36)) (q (w 0x15f40de80a31296 0x3d3c58040a38f3e 0x6f660586508363 0x304a3cfc37116e1) (w 0x37c40bd49dd89be 0x17544fc8ca705d6 0x2fbc6fe81c11916 0x293c0448add1992))) (q (q (w 0x17c051861b0716 0x3bea02fc0a30716 0x229c48e828b0276 0x70c0cd8ba51076) (w 0x4c1db8b010362 0x182458d408980be 0x13bc27b8d570b2a 0x258c56d85770c6a)) (q (w 0x219440c891d0456 0x246c490891711ae 0x2bf44538e21123e 0x1f5c3bf89750faa) (w 0x365c17d83250646 0x22402f80130772 0x24744b18d908113 0x73c3bf891f1236)))) (q (q (q (w 0x2241d98f730fae 0x1a22044c05f0026 0xafc2e5828b1d5e 0x76c31a871d05e6) (w 0x25d454881cf03a6 0x1f5c3ec8aa71396 0x24744b1821b0cd6 0x248448b88d710ca)) (q (w 0x2e920bdc8a71236 0x180c0bd41b197ea 0x4c1dc8263148e 0x2ee20bdc0a300be) (w 0x37642fe89070516 0x1a6c4ba86350c06 0x24744b1866b0fae 0xbec2be88a71242))) (q (q (w 0x17c30d801302f6 0x86c7a940898112 0x4c453891d1076 0x17c0448361073a) (w 0x31f438e405f8146 0x368c2728e208113 0x228c45940a390be 0x250c2e380c482f7)) (q (w 0x117c4ce40c59296 0x29e2192c7d712ea 0x3d8c3dd88230b3a 0x2abc4c984f512ca) (w 0x17fc25a8410876f 0x123c65a82ab0226 0x13be0898a5c88bf 0x1cf442a8e411011)))))) (q (q (q (q (q (w 0x2c404381a089ef 0x7fe0ff81e48c37 0x231446683951191 0x207c1ca88229147) (w 0xe564518317104e 0x207c4118605130d 0x264c18b87bb104e 0x35944518d65076e)) (q (w 0x199c6c44a7980be 0x2d12333c2a90afa 0x3e0c553c2a91352 0x3a7445e4aa994f2) (w 0x2baa563c7c5114a 0x3c045638add91e2 0x14aa563c9930f76 0x2c062188aeb970a))) (q (q (w 0x359402f85eb158e 0x68258dca791552 0x17ac6b28ac702b2 0x17c53c8aa91636) (w 0xaac2488d729637 0x17ac5638b1b09ee 0x359453c8aa900be 0x29e623388e68557)) (q (w 0x28aa1cac395076d 0x1942554c2a70226 0x255c40d88210b8e 0x13ac4b28f6312aa) (w 0x1dfc318862f09ea 0xedc1ca879b0f92 0xe5602f89930fae 0x28ac0748c730ccd)))) (q (q (q (w 0x13da1dbc3950552 0x117c294852700fa 0x2d9c56385310916 0xaac1ca85eb00be) (w 0x321465142ab876e 0x1c9c372873f19a2 0x203c71a89931522 0x259c40d88071022)) (q (w 0x13ac2788f5b1ec6 0x17c1db82ab09ea 0x2a3c3c68c6e8557 0x2e440cb8082872b) (w 0x268a041c9930f76 0x181c2e583b791e2 0x25244a289ab0e3a 0x3c04041887d127e))) (q (q (w 0xc54188846908d6 0x388c192879b0f76 0x20e1388993155e 0x228a192c1090729) (w 0x20e155805f0106 0x44426b8c471455 0x233446488bb0c0a 0x21c44728c0a872b)) (q (w 0x21f41db445f85de 0x161411c845f076f 0x18c431783150bca 0x1b1c15f856b08d2) (w 0xe541388ebb13a2 0x13c427584e509be 0x1ea44c9879b0e4e 0x20c155805f0faa))))) (q (q (q (q (w 0x6dc6d98eec8107 0x15f474343959cae 0xe54333845f82be 0xaa455383250222) (w 0x302a1cac2ab0106 0xedc1b4889f109e 0x179423485850472 0x18c418a831113a2)) (q (w 0x1e6c39386c71d76 0x9c427884eb1326 0x277c2e388c6876f 0x233471a83191522) (w 0x22dc4608853118a 0x193c6a388ac8633 0x1eec7808add1d3a 0x264c75d8b670f36))) (q (q (w 0x17c09083190bd6 0xe54155808305ae 0x13de0ac87868633 0x292c0ed814d0d01) (w 0x1d843728a770a32 0x14dc4c68a910f02 0x22f42ce8e3500b2 0x2314466889d10aa)) (q (w 0xedc45b88c110a6 0x11dc65a84f109d6 0x135c24584db07d2 0x137c27286e30222) (w 0xaac1ca80830632 0x26a4637408380be 0x196c29541db854e 0x15f403f8b511d0e)))) (q (q (q (w 0x3c5a155c35906be 0x1d5218cc35b0722 0x10c454f43958a72 0x23241ca88bd076f) (w 0xaa415543959176 0x194603f8aea8557 0x134c51c847308c9 0x26c218852f0a56)) (q (w 0x1d5645c88c30dcb 0x14d423580991e19 0x388c4c88b7f0c0e 0x22f43c6c9ab16ce) (w 0x214c46088b70eaa 0x3a42ce86db0fd6 0x22dc3258f8900b2 0x1eb445e47559182))) (q (q (w 0x228e0ab815f1062 0x13d442a81190eaa 0x2a523aac0e9101e 0x1d5400682a701a2) (w 0x26c30d4755918a 0x29242338b8703fe 0x1b6c3f58adb1c46 0x203c27a88c50b3a)) (q (w 0x22f20ffc75510aa 0x57c3aac8310abe 0x57454a49a382ae 0x2aa445d8513117a) (w 0x203c0ff800d054e 0x26a60cb883083ff 0x228c1558395872a 0x3a4088810910aa))))))) (q (q (q (q (q (q (w 0x10e4235873e9147 0x2d9c7118afd0c0e 0x231c2bb87d51356 0xe5407d81010d1e) (w 0x214c46088b71176 0x23142ce86db0fd6 0x26a21cac0591192 0x230445b8a498abe)) (q (w 0x61c0994a8f90a6 0x10c4507852b0a02 0xd6c18c8329009e 0xe5454788bd0ca2) (w 0x228c45c88c310aa 0x23142ce86db0fd6 0x228c55383251192 0x23142ce86db0fd6))) (q (q (w 0x230445b89a2830f 0x54c3aa439590a6 0x61c1ca885502ba 0x1fac4518aa71192) (w 0x214c46088b70db6 0x1faa0c3c8c50b3a 0x292445e41f983f2 0x232442988c1116e)) (q (w 0x1d561948ece8ca3 0xc6618c82231e2d 0xca402781971859 0x7e432884850632) (w 0x215455388c9072a 0x22ec192811109ae 0x230c0c384df09ca 0x20c02f81ff118a)))) (q (q (q (w 0x1b6c18b87de809f 0xaaa0c3c59d0e56 0xc5c72841f9801a 0x61e0c3881f0ff6) (w 0x6520ffc0110dc9 0x1e3441142ab8d96 0x205c40888071036 0x351c2e28664872b)) (q (w 0x180c29883610ca3 0x26ac5b38a2f0f36 0x1e3613886e59326 0x1e3440f83171459) (w 0x208a451c04f0106 0x204440288170abe 0x24ea4d1c81b100e 0x2494420890d0abe))) (q (q (w 0x164a524c86d11c2 0x2642bb846912ba 0x264441089d10efe 0x9c441189930fae) (w 0xd8475d4a8f9036 0x2a3c1548359155f 0x13c427584f509ca 0x2541554a8f81d2)) (q (w 0x9c456c87df13a2 0xd8455d42ab89ea 0x6444d189bb0d96 0x4d40ab815f00f6) (w 0x13d413880e9151e 0xd6c6c2866480f7 0x268c24b8393095a 0x283c1f34a7b94f6))))) (q (q (q (q (w 0x2aee2428a8f87e2 0x13d440e881314f6 0x137c6b284db09ae 0x55c0af89a294f7) (w 0x135c515877114f6 0x2aa4404807b154e 0x13d46b2896512ce 0x13c04188a309be)) (q (w 0xd641118e0280f7 0x2abc04181f906b6 0x2026027807b0222 0xd6c1088b331395) (w 0xbec4b3caaf1147 0x259a4d1c2710e56 0x268c49383190652 0x13c03d880904e2))) (q (q (w 0x1f6c47548098106 0xd6c1ac81b30552 0x1d263d687490726 0x2c240d9818d06bd) (w 0x4244fd874910c6 0x972084c0e90222 0x3ec252846b1e62 0x26ac5b38e23146a)) (q (w 0xeec431866b0e92 0xa9c6b68725034e 0x6361ad83590422 0xe4c4ff83251c3d) (w 0x424138818d06c2 0x1cf41538c008213 0x6ca084c2710212 0x6361ad8359054e)))) (q (q (q (w 0x1cac17d83251dd9 0xc94471873c864b 0xd844ff85310a52 0x20240848b09031a) (w 0x1ec02782710106 0x180c29886508213 0x264c4d58b670f36 0x2a9c3c68a488777)) (q (w 0x20c0ab815f17fe 0x19460848135009e 0x1d2639e81531491 0xe4c0b180150649) (w 0x3d6455387490776 0x574372873c864b 0x20c0848651064a 0x42603d804f04e2))) (q (q (w 0xe4c0e181c11991 0x7e447d8ee10632 0xbec51643258222 0xeee55782711146) (w 0x1ec0278083064a 0xeda192c10909ca 0xede006811103f2 0xeea328c7550345)) (q (w 0x13c0418325076e 0x4446ad432580f6 0xbc44be8ad4876f 0x2c5c1d783290e4e) (w 0x23ec1b083910422 0x2aa40c6835f1c12 0xedc6b68015054e 0x13c1388083064a)))))) (q (q (q (q (q (w 0xbc608484e500f6 0x17140f286a50e59 0x1dc425886650ca2 0x135c1aa849717a2) (w 0x2a9c5248ee11456 0x340ab815f17fe 0x3b82192c13500be 0x35b4554815d02a6)) (q (w 0xbc419283b7154e 0x20c08484df09ca 0xeba027c07b009e 0x2c0445e407b8dde) (w 0x206c4088f888213 0x3aea178c72b062e 0x7fc45e432594e6 0x13d436d87eb1716))) (q (q (w 0x231444e880f0b3a 0xe52194c0e91186 0x1cac17883170bd6 0x22b45c5890c85e3) (w 0x3d6c5c58cd6872b 0x7fa178c39505e2 0x61c3958317103a 0x7fc15543bb81d2)) (q (w 0xaae07484f5103a 0x61c1dd892703fd 0x46419482f10556 0x13c041864b00be) (w 0x61e0748059001a 0x139444e8b8b0211 0x13943c683948213 0x11dc2988bae83ff)))) (q (q (q (w 0x10c4155c52f0a56 0x1b8c272810903fe 0x17c07481870222 0x3cb2084c04f0106) (w 0x15bc347818788d6 0x7fe27a80eb0ae6 0xca62b785391351 0x29dc05e82591731)) (q (w 0x13ac278895d1e62 0x7fc407832909ca 0x1dfc3f589c90132 0x2b478887690d32) (w 0x2e2c4c9898d0fae 0x231444e88bd0296 0x16445b88c110a6 0x27443b08f088653))) (q (q (w 0x52c4c9898d08ee 0x3d6c6b28cd709ae 0xe56138878d09be 0x27f45ec846903fd) (w 0xc5c07786c70e5e 0x24944b2881f121a 0xbc41ca886d11c2 0x363a178c0590c96)) (q (w 0x255c18a83110b0a 0x1b1c6a3846912aa 0x1c9c3cd89d10efe 0x9c44c987d71d76) (w 0x13ac27883958b3a 0x65c3fd43bb8f1a 0x2682056c8e1015a 0x2b44204651832e))))) (q (q (q (q (w 0x1b12056c2711866 0x29cc49c87611e0e 0x22b42b586510a32 0x1a961388cf88ca3) (w 0x1b8c26b84770ca2 0x52c05684df09ca 0xbc41dd88ad121a 0x17c16b832904e2)) (q (w 0x2b6041804f0212 0x1b8c26b8abb09b5 0x2c04178c4df09ca 0x27fa194c0111186) (w 0x1b84298855314e6 0xeec49382f104e2 0x17c08480ad0652 0x2b6008804f0106))) (q (q (w 0x139477b81870ae5 0x1a3c00186b7020e 0x272404c809703fe 0x263478887690d32) (w 0xe0a58b8b1326 0x16e211805b118d 0x15bc7c485310a56 0x264c3b488c1116e)) (q (w 0x2972083c7d515fa 0x1b8c40781098222 0x41c26f84e509ea 0x192c16b8003117a) (w 0x227442988c1116e 0x231402f88550166 0x2b4027808300be 0x3e2430389aa820f)))) (q (q (q (w 0x25541ca858509d6 0x1e6c3bf846b1a8e 0x9c44c987d70fa2 0xb5c00141878b3a) (w 0x22b449288e110da 0x207a0ffc90d0166 0x26843638317032e 0x3aec711872714e6)) (q (w 0x42437142f19326 0xbc426f84e512ca 0xeec39e805f03fe 0x41c056804f0106) (w 0x119464888c6815b 0x22dc7118f8908ce 0x1f5c3bf859d1182 0x178c2da8234820f))) (q (q (w 0x167428e85190ad6 0x1e0a084c4f109d6 0x164c08488bd0916 0x136c26b83e908ee) (w 0x13d4371880f0222 0x1dfc08384df09ca 0x26343eb879b0ec2 0x230445b864b1326)) (q (w 0x1dc00688c50b3a 0xa083c13500fa 0x2cc42988c1116e 0x22f402d8d1c8007) (w 0x2d9c7c485310006 0x2bf446088b70c96 0x135c37140038faa 0xc02dc4df09ca))))))))) (q (q (q (q (q (q (q (q (w 0x41c42a80d101b2 0xe462889d05ae 0x11ac39c8c270d8d 0x1c9c1b283630a66) (w 0x3aec5b38e231e22 0x4d448681079326 0x22b449288e110da 0x17c0568003030e)) (q (w 0x42602780830c96 0x61c08481590649 0x17c02780ad0006 0x2432084c0830c96) (w 0x1dc46ec83511412 0x28ac3c1821b0516 0x135c23b857d1272 0x1a9437181110ad6))) (q (q (w 0x42426f84e512ca 0x4d43258187115a 0x20c02780ad0006 0x41a084c00d00be) (w 0x22b449288e110da 0xc92083c64b030e 0x16c083890d02aa 0x61c39e80d101b2)) (q (w 0x2b400181350c96 0x42402f8083009e 0x13e24385fe8007 0x14a202dcf351179) (w 0x154c37040838aa6 0x41e05e8680815b 0x16fc04d84231505 0x21c2e3857716ea)))) (q (q (q (w 0x2bf442380c51286 0x264c3ea8a710f36 0x24f44a58667128e 0x172c62540c584e2) (w 0x250c2bb85bf093e 0xa2c1548211128e 0x1b1c1ac835b057e 0x1c9c57e87a906c2)) (q (w 0x21e44c987d51d76 0x192c18c81e91262 0x31649e8933018a 0x31475d83610319) (w 0x3a744a540c591de 0x16842cf8f1e8213 0x27142f48a570942 0x264c3cd876908de))) (q (q (w 0xc4c3c58e3a830f 0x2640cb882501d6 0x23b443c896d1392 0xd9402c82711262) (w 0x244c45988cb06c6 0x21e448981871002 0x263434c893111da 0xd8c1b2866b146a)) (q (w 0x22cc67d88471d76 0x264c39386c704e2 0x211c056805f1196 0x17c465827119f6) (w 0x22cc49e81091166 0xc02f88cb018a 0x16845668e3e815b 0x1e2c3ca81bb04b6))))) (q (q (q (q (w 0x272478880971c9a 0x24c447688790296 0x264c3cd8e9d0166 0x19ac51a898d0d32) (w 0x22cc75d836306ca 0x42602f88cb04e2 0x251c4a18f211d7d 0x154c68e8c5f0846)) (q (w 0x211c4a581091226 0x232c1388cfb1d3a 0x2b43a888b300be 0xc465893d018a) (w 0x168418d40ad80be 0x42605f8482818b 0x20020c3c3650d21 0x277428c418d832e))) (q (q (w 0x7fe4c6876116ce 0x240c5bf81011dd1 0x8d649888ed10f2 0x7fe5bf80e903fd) (w 0x211c4898539046a 0x4d4001815702be 0x267211ac0ad00b2 0x1e2a178c46b09c6)) (q (w 0x272c1b28363017a 0x3c841388ebb1772 0x1a6c5c5893111da 0x24f44a188b30cd6) (w 0x17c465823500b2 0x26b218dc0031226 0x2dfc3c8871301d2 0x232c459884706ce)))) (q (q (q (w 0xc6c0ac832580be 0x2b409a8003046a 0xc6e76e8902846b 0x211c489853903fe) (w 0x1d4409a815302ba 0x54e0568003046a 0x11ec194c363053d 0x19428e8b891732)) (q (w 0x1cfc37f868f00ce 0x272408085330e72 0x1a643b0896d0636 0x240c4c68f1105e2) (w 0x4d449888ed10f2 0xbc648988b30166 0x14cc2358f311391 0x7fc4ce8b8b0d32))) (q (q (w 0x24c44768879131a 0x135c26f80b3026a 0xb5c17880d101b2 0x8d43a888b31226) (w 0x54c001805f1196 0x55419240d1815a 0x8d43a8815301a2 0xe05681350006)) (q (w 0x2b60d681af0bed 0x231a068c47b19c9 0x54e46288c9134e 0x22d20aac3151d95) (w 0x1c9c56f41ff8f8a 0x151441842359326 0x8b44ea42f1919a 0xc9606b8dd68637)))))) (q (q (q (q (q (w 0x37aa1cacc7b1b41 0x125c59a43bb9b66 0x13a241c0070de6 0xe84696404f8c3a) (w 0x5741538a948743 0x340af8a9e82bb 0x15ce18b872c8a33 0x16d61e483c509a9)) (q (w 0x18761f084491879 0x1946363827113d9 0x1792333c48d15e1 0x10c428c46a584e2) (w 0x1b166e987168d6f 0x1a0a36dc37b1625 0x2a5c44046838b8e 0x2412372c895105a))) (q (q (w 0x1bbe41b88ff0db6 0x220a067c0cf01c9 0x3c440e46f39596 0x1844c6472d9122) (w 0x1d2605e89d48e5f 0x33423a8c06116cd 0x18477f475580c2 0x1840ec8b028f1b)) (q (w 0xc2c0ea82e48f23 0x1e5606987dc8617 0x2f3238bce530e2d 0x18452b47ad80c2) (w 0x1f7633887508fb7 0x271a32fc24b0cbd 0x1844c943f587ea 0x1bcc5cd88829013)))) (q (q (q (w 0x34c30048a380c2 0x6424aac4d70526 0x32824b3c061143e 0xc44344498d87b6) (w 0xeae13883aa9327 0x15ba4d1ccff0761 0x184517456f80c2 0x26b60308bfa9353)) (q (w 0x31fa4eec0611d75 0x20944238899027a 0x281c72249ed80c2 0x1fec0ec87e6940f) (w 0x287e0308a309413 0x2eea517c9d31619 0x2a2c4914a3188ee 0x281e5038b129493))) (q (q (w 0x223252bc3071685 0x28b252ec89b0f8a 0x98c7214a2d80c2 0x19ec337892294e3) (w 0x5ce078817294f7 0x1f5a541c2c30e3d 0x1844bd47d780c2 0x34b45238d8692f7)) (q (w 0x237c6534a978716 0x1845b448df8716 0x2abe6df8f7a953f 0x6423dec0610f79) (w 0x1840ca419180c2 0x131603084c4832b 0x63a0c9c0610325 0x1844e2418f80c2))))) (q (q (q (q (w 0x146e030851a938b 0x15c228bc0610a2d 0x1842b6457180c2 0x132603084c88adb) (w 0x131a265c0610995 0x18428e44c780c2 0x274603089d08a3b 0x26424fac06113e9)) (q (w 0x1844f8499180c2 0x25ce030897293e3 0x27fa55dc06116d9 0x1845b249ff80c2) (w 0x2b2e0308b7a958f 0x2e7256ac0611735 0x1844d24ad980c2 0x19ae030866a934b))) (q (q (w 0x1f623eac0610fa9 0x1845cc47d980c2 0x2b7e0308b7e95bb 0x26721f7c06107dd) (w 0x18459b499d80c2 0x2c060308cfc95d7 0x2de2581c06119d5 0x1844d34b1b80c2)) (q (w 0x2c860308c6c934f 0x357a2e9c0610ba5 0x1844d54b2f80c2 0x2cce0308c7e9357) (w 0x1c6a59bc0611729 0x184389471b80c2 0x2d0e0308e3c8e27 0x38d25a3c0611c45)))) (q (q (q (w 0x1847404b5b80c2 0x2c160308b0496bb 0x3a724c1c0611305 0x1843e54b6580c2) (w 0x2d9e0308ea68f97 0x272a5b4c0611d7d 0x18477b49cb80c2 0x28ce0308a3296db)) (q (w 0x2e225b8c0611e21 0x1847284b7780c2 0x2dee0308c5a96f3 0x144a4dac0611369) (w 0x184792451380c2 0x2e0e0308cdc96ff 0x3e225c2c0611d29 0x1844d84b8780c2))) (q (q (w 0x4e03080129363 0xbba56dc06115b5 0x1841fc42ef80c2 0x1836030860c87f3) (w 0x30d20b4c06102d1 0x1844ca4b8980c2 0x2e360308b90932b 0x17a360c0610d81)) (q (w 0x184001405f80c2 0x25de03089768007 0x332a0a9c06102a5 0x1843e84b9180c2) (w 0x2e2e0308b8a8fa3 0x8d2155c0610555 0x7644f8406180c2 0x2e5636a8190846b))))))) (q (q (q (q (q (q (w 0x13221e5c3cb12fd 0x1864105497f8eae 0x22741b8875a9733 0x2e6e46688c71062) (w 0x2daa0b3c1671611 0x25ac7124b6b8436 0x8d447e4b9d8322 0xcc46344ba19112)) (q (w 0x6525d3cd490716 0x13cc39f4baf812a 0x35ac3214bb189da 0x257c0c94bb58642) (w 0x2ef60cb88449777 0x1e6c2b884430bcd 0x33ca221c4690ed2 0x11bc0534bc1822a))) (q (q (w 0x2f362988b129787 0x64a5eaca5f0b65 0x56c6f14bdd8276 0x2542d5819497bf) (w 0x1400681188b57 0x1274061873497c7 0x2fb60f5825a8187 0x129e25380b70e69)) (q (w 0x17411b801d1e1d 0x29405381930176 0x7615f8095032a 0x1a401381eb0d25) (w 0x64c12f825d0176 0xafc36a8a35032a 0x86c42d8950846f 0x25460fa873a8d27)))) (q (q (q (w 0xeba5facbed1ce9 0x8de39883b1046e 0x6425fbc6990321 0x2de0758127016e) (w 0x2fee3988a351e05 0x191c2098bbf05ed 0x2ffe281832d09b6 0x1f52600c6d50cd5)) (q (w 0x4c40724c05947e 0x1cc0c484b70592 0x55c006835b06b2 0xb2610d8adc8263) (w 0x144a030c67900c1 0x9cc4ad4c078cf6 0x302e119869092b7 0x37a2609cc611179))) (q (q (w 0xd845e64c15854e 0xe940c2852a979b 0xaa42be81f91d0e 0x118423241859912) (w 0x2a1c6418a4c83f3 0x2a1e23d8a9e88c3 0x27da60ec7570ac9 0x14724fbc14b027a)) (q (w 0x1d7c28e4c1f88f6 0x1fd4715891c8a3b 0x19ec33e88be8ebf 0x30266048c68984b) (w 0x1462613c6171ad1 0xd3a28cc22700fe 0x1bca619c2390462 0x16d446846f399fe))))) (q (q (q (q (w 0x146628c82248b6b 0x30ea61acc450be9 0x2540c94c3b9012 0x7642bb88969887) (w 0x2642623c5970b26 0x186c0d24c4b8122 0x316609a8ade834b 0x10c42974c5b8a52)) (q (w 0x18345ce88a498bf 0x18ee31d8ba48c1b 0x2e762f987ab0fad 0x31b604b8e8f0321) (w 0x164a637ca910fb1 0x3cc2634c7387d6 0x2a444e744e989d2 0x1c224e7c7d91876))) (q (q (w 0x14ec3e54c7b97ee 0x31f63ab84ca8f97 0x194a63fc70b0cd5 0x30943974c83980a) (w 0x323e3018b20991b 0x170a4dcc9b90fa9 0x2cca648c1ab035e 0x30944d44c99827a)) (q (w 0x327e75581929937 0x15ba650ca3311f9 0x257c0c84caf8a6e 0x3a3c181868892bf) (w 0x32d61c4835a9963 0x2e6265ccaf50fb1 0x19bc6414b999a2e 0x332e3018c838b8e)))) (q (q (q (w 0x2642666c25705c9 0x1e043ec4cd19c36 0xd40f34cdd8b2a 0x5ce138817283cf) (w 0xa2266fc13d15bd 0x32c2144ca350e16 0x2b7c61d837706e6 0x29321b9c27113ba)) (q (w 0x19ec61d4cb198aa 0x4dc5594ce384e2 0x23e447f89cb06e6 0x76413888cf10ba) (w 0x20dc671830305fa 0x22ec0b98815032e 0x3aac33d888903b2 0x2b7a0b9c099012e))) (q (q (w 0x23fa1b9c0f9026e 0x272c46788f91566 0xdcc72681bb04d2 0x217447c82ff0612) (w 0x20dc04c81d9119e 0xdce0ce88150336 0x29c66a48a711861 0x15145c480ab0ae1)) (q (w 0x28444fe8a71120a 0x4d46ee87070e12 0x386c1b9896705ca 0x66c0ce8837102a) (w 0x19ec755809902e6 0x233c42e88f90426 0x2ae47b888903b2 0x2e840c981391d1d)))))) (q (q (q (q (q (w 0x5ce44488cf10ba 0x65c41b83770d12 0xbf437b88150d32 0x97c53383050606) (w 0x309445d82710ca2 0x22240ec885d11f2 0x67433d8cd086e7 0xdce055837311ee)) (q (w 0x3740fb840d0089 0x1bdc355846f1786 0x23dc33d827304be 0x1bdc34c81730d3e) (w 0x3c407f81d904be 0x1fc413980ab1742 0x23da0b9c88906e6 0x299c00e870788de))) (q (q (w 0x66461288bb0ca2 0x2e8470d8173106e 0x1aac467885d11f2 0x9cc12f86f70d32) (w 0x22240ec83730fe2 0x3d2200ec8fd0156 0x377473140ab8596 0x5ce20184ed0132)) (q (w 0x152c1f083dd181d 0x194606d82b286e7 0x28b2538c46f0ae1 0x338e17d8cd18cfa) (w 0x19ec66f4ce5803a 0x386c0cd88f7106e 0x337e67288bb033a 0x1fc41398eab1741)))) (q (q (q (w 0x2c1e5838c089743 0xcdc48186751941 0x3aac1398ba11c36 0x744448cdf0fe2) (w 0x372650cce51176 0x19d42ce82730e0e 0x67448187f11d56 0x29bc2b740dd866e)) (q (w 0x34dc2988d6511ee 0x30c45078d8517d6 0x259c384813513fa 0x76406e8e1b05ca) (w 0x7417d888911fa 0x84c67288bb0716 0x146206ecca111ea 0x302465088f51532))) (q (q (w 0x22ec1c5801d01ba 0x1d4228cc21319ca 0x264456f87db02e6 0x14c441b88f70cf6) (w 0xcc44fc8beb0336 0x386c5d08519066a 0x233c42e88f9102a 0x7406e8c0911f6)) (q (w 0x84c67288bb0716 0xcbc583833282e7 0x7406e8173066e 0x339445d838b0c96) (w 0x31fc17040dd8426 0x9cc74682e482e7 0x222433589cb0e16 0x2414337801d05f6))))) (q (q (q (q (w 0x2a74444432f81ba 0x5ca197c32f0667 0xbec44483570516 0x374482866f003a) (w 0xcbc10883330426 0x22ea0b9c01d0766 0x24143378173145a 0x7600e82fb01ba)) (q (w 0x1a2a06ec0bd0d15 0x2dbc2f341738576 0x1112109c46f14e2 0x1514377432f85fe) (w 0x3af2199c837120a 0xc344d243b3838e 0x1bbe2a981a28a33 0x12b429080d90925))) (q (q (w 0x195e60286568e0f 0x97c13089eb0f5d 0x126c03387348f5f 0x2dc45818bc5017e) (w 0x1a640c980210ec2 0x100c09d8adf0e5e 0x109a24dc7db0ea2 0x85c5584437886e)) (q (w 0x64c1a780650042 0x282c397869915be 0x138c39f42178faa 0x282c3ea44e189c2) (w 0x261451e8c608e6b 0x15143ed481589ce 0xd9c64d48378ce2 0x25fc3974889874e)))) (q (q (q (w 0x241613e875491eb 0x2cda32bc3690cad 0x9e44c9497f8c0a 0x9d61d783ad04ea) (w 0x9e652f8e33167d 0x1f524c9cc2515bd 0x32e42e149eb984a 0x159478584c8947b)) (q (w 0x22cc183889c8993 0x287e50f825e94bf 0x184254ec27104b5 0xda432b8653094a) (w 0x2c2558c8090f92 0x14e1f38053082e 0x2504581c21b1395 0xd8c0dd4b079162))) (q (q (w 0x2dbe60089c8967f 0x29a41138d5d0565 0x2e2a5d0c35b06b2 0x154c6ef4bc581e2) (w 0x31fe02681329813 0x6421dbc10d076d 0x2544f8498b9316 0x14ac564852e93e3)) (q (w 0x326e6008aca9593 0x328617a828b0e25 0x264265cc4cf0d89 0x36bc04f4cdf94f6) (w 0x322c1c3823d1bce 0x2a3401982a3023a 0x1dc6184c8b85d6 0x35446f3896f013e)))))))) (q (q (q (q (q (q (w 0x2a3404880e919be 0x27e0198c8b05d6 0x309404880e91321 0x106c6fc496f813e) (w 0xaa467385b307ba 0x15dc5ce4c8b8546 0x17cc512876699bf 0xaa43a0828b0c06)) (q (w 0x3bf44334a25854e 0x289432184df08ca 0x309442a872f13fa 0x25bc1e383c505d6) (w 0x4a512c2a7036a 0x219e4338ce58cf6 0x219c4f587a91449 0x379c5504a25854e))) (q (q (w 0xaa41c58d491742 0x246a550c2a3054e 0x12e42594a7d94fa 0x2e8625586428973) (w 0x682675cdc9092a 0x33ac6a98a7b0026 0x12e415482a70546 0xbac512810d022a)) (q (w 0x2a8441c81a099db 0xbac1548a8d19da 0x33b65128115021a 0x288c3a88d8d098d) (w 0x9c458f4cf18fae 0x12e4675852899e7 0xa8c1538adf026a 0x45415482eb01d2)))) (q (q (q (w 0x33e6512810d184a 0x127c4ee82bf0d8d 0x37743d587b714fa 0x202456f87d70e4e) (w 0x33e432588391076 0xa2c3158c25117e 0x219446b801901d2 0x45467682a9123e)) (q (w 0x29ec62d4cf9944a 0x33e455084b919d6 0xa9c1548ced1232 0x43417580e90546) (w 0x22ea25cca25022a 0x232445e880f102a 0x35e42cd85e904e2 0x22f240acc25130a))) (q (q (w 0x254c1d7899313ee 0x198c10383610162 0x191c59e85b30c96 0x111c224844b0a16) (w 0x119421983db07c2 0x1cc4546881508ce 0x27f43ec8a910cd6 0x4340168c250e5e)) (q (w 0x366c08a803b0972 0xaa407482eb144a 0x1eac53e85f6902b 0x23dc483847b0fae) (w 0x4541458815123e 0x289461282a90972 0x241c5428a86902b 0x4c549891f11ee))))) (q (q (q (q (w 0x35241dc8a7b0712 0x1ea46624a878552 0x6544c086cd09be 0x241c3fa847b012a) (w 0x339448f88f71032 0x3a41458a871bce 0x43408a82a90972 0xbac5128815151a)) (q (w 0xaa43e98c8a8973 0x171c13888c68fa7 0x26062258d7c902b 0x9060588241044d) (w 0x28964648c131175 0x462543cc6f0bd1 0x243a550c4fb18aa 0x210a609c91115e6))) (q (q (w 0x304c09e884515e6 0x210409e890c95e7 0x27ac56f87a915e6 0x29243524af3984a) (w 0x26a2352cc25117e 0x12bc24b4c1397ae 0x4c62ab813098b7 0x190a637c2711199)) (q (w 0x17a2660ccc118b6 0x2432662c59704ae 0x1dfc3528cc51e4e 0x20243eb89910f36) (w 0x30145894cc587d2 0x57c0ab8a92980b 0x1040378ac899d7 0x29ec0098adf150a)))) (q (q (q (w 0x3a41a983550712 0xa9c25c809f000a 0x81c645406f85d6 0xaa4673806f0772) (w 0x191a037c2a305d6 0x198c097898d0b66 0x2c3c1cc815f033e 0x352454683191e72)) (q (w 0x4c40cf409f8716 0x81c6b080311542 0x44002809f0382 0x379c1c58d49151a) (w 0xa8c153806f1a92 0xc61758a8d0972 0x16b420981f90631 0x2bca037ca8d1bea))) (q (q (w 0x440378a391616 0x190c3018647151a 0x6242958af280df 0x4d41ad807300fe) (w 0x2962039cc2515be 0x69204fc00502be 0x306c2d9845d040e 0x1408c8505193a)) (q (w 0x4c409580728263 0x180c310806f013e 0x3a414586430c8e 0x12e415482eb0062) (w 0x1344168406f854e 0x11942278d4080e7 0x2a841ed842d00e6 0x2a34008800500de)))))) (q (q (q (q (q (w 0x1be15382eb0972 0x1cc040845108c9 0x1455083db085a 0x27c57940738022) (w 0x1cc321860305a6 0xd54546839301d2 0xc4145806f06a6 0xaa415382eb0972)) (q (w 0xc461280e91896 0x2f2c65c852a80df 0x140af86b70082 0x11c430d4041951a) (w 0x4ae00880051542 0x119c66285710d49 0x44409584d50c36 0x339c2cd8a8d01d2))) (q (q (w 0x20243cd8c8d13fa 0x2bca095ccc1184a 0x4bc3218603032e 0x14074812b0232) (w 0x2544c788028257 0x10409589531322 0x16b410688090f36 0xa9c1458c8b040e)) (q (w 0x166c61284b901d2 0xc415182eb19ce 0xc64b7806f0552 0x208441382711d45) (w 0x1be4a98c3a8083 0x474195897105ed 0x4ae01882a30552 0x240a098c6770f79)))) (q (q (q (w 0x6420d2c9130a26 0x67440f420781d2 0xe266008bdc854f 0x27c2209cb051239) (w 0x12e63fa845d929e 0x104e0098413114d 0x241a268c0e91941 0x205463745058ebe)) (q (w 0x178e61285e90bc6 0x254230dc53716d9 0x2aac58b475f880a 0x2c9c17b47bd83fa) (w 0x14164a78504902b 0x66c4538c9b1075 0x253c581891c92a3 0x3a40098951114e))) (q (q (w 0x4c4a8496f839e 0x185c523495181d2 0x247410d85aa931b 0x98c00988a70fea) (w 0x254402f80e9189e 0x263e5498b1292a3 0x2544209c3610825 0x25bc02f8e4b0516)) (q (w 0x7ec13f8f7492a3 0x25bc20983b892df 0xbd414582f70c56 0x104e02f832712a2) (w 0xbdc20982cb1a85 0x17c193895105ea 0x253c04a8a1e8827 0xbdc0e784130fea))))) (q (q (w 0x4c02f832712a2 0x12dc06480e28827 0x188c1cb8cd905aa 0xa0413f8dc68193) (w 0x219c04d8072872f 0x4642678ce102ca 0x23da039c327151a 0x247441d881916d6)) (q (w 0x1cc0898ce5114e 0x350c5698c7505a6 0xe6c6e38201044a 0x3241cb83b906c2) (w 0xe453d819b033a 0xc9c5468e4b05ea 0x738826 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1116993321895460961),(4,1026919682631073927),(7,1026919682631073931),(9,106115154051169),(11,657604719695413264),(14,14362787926),(24,1121499123834839191),(27,118211594018951),(32,111230473248176552771330072),(33,702640713217220636),(36,62870636635062723996123271),(39,1139544310817661106),(41,37887399687702333822171507468845301900),(42,1049431081818857606),(45,8043645193034236928064),(47,136352395354240),(48,9335043359741414219832),(53,38688024574646132289126426),(55,864770301882802232),(57,9187347845702302974097),(61,4722659249833994698790),(65,1139531116342124698),(68,111230510556028852398514224),(71,117657945587801),(79,66499000594983187062603915),(81,9150548929847785488473),(85,139101174407347),(86,203417369329699),(87,1089939837421527149),(90,1117012018358452376),(91,10552798666439797186579),(97,16617236416925606785221221818539524102),(98,5030334719053145807302963176505368),(99,9298023808193931870364),(103,954879131560116373),(104,111829881547431942942285874),(110,2312442300355490579888528234397719),(111,9298023808193931911324),(131,117570471157442691138142214),(132,282280555275775397087943393303),(141,117659959230615),(142,1026919683100868776),(149,76171514141193877023252652),(152,4464634536726975152184),(160,13356005722548236771387),(167,122407096840672632358789126),(168,1825580289944514897476308764278790),(169,8929088893177320439846),(170,11806492734451232350225),(174,9335038892432046579850),(179,120409610993820),(180,1288149352678817814),(185,2312442301262406305528384630046738),(186,16617317549041412627748213487919570978),(187,9298140903428007329856),(189,1117010367815032890),(191,121508115734677),(193,138550948364331),(194,330790021593561598422757692982840100274315),(195,1012665177679282912195445588002),(198,1116979029519302672),(199,157231907782670),(200,19193348118),(201,19193348110),(202,19193315342),(210,74961444560363843251609625),(211,80273610948643),(216,101167352135857),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(220,111234457636805684796825645),(221,14905419600110310195234),(222,284383374490713565741235274140450503101979439223078946),(223,873793445264703622),(230,1026919682631073959),(237,842273745699758214),(239,10847144912192706764806),(241,12416630951),(242,11275657350),(243,12215181455),(246,1188999232510689289),(252,995409880146993294),(255,9297996736012726501434),(259,19194372122),(261,136905573990569),(265,7464798320403150999807370216210449),(267,174242352316368503129464844244816872292370),(272,10994736881380184383498),(274,12483657899),(275,11544125578),(276,12483649674),(282,463901001410330638),(283,1072094763337013074250898358286),(288,62870636644069923250847880),(290,8412701700842472407194),(291,106113140604944),(295,8744666513181148037259),(314,7870367246532081557997141132328977),(316,41875732751783013835124621889850523798),(321,105565532856492),(323,12886352016),(324,130873119749151757940604950),(329,8966135548799832473746),(334,11289668611578937106450),(335,11289920813158069854226),(336,11289920815357093109778),(339,106112603701272),(341,542278793643060787966204633110),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(356,576519580135342106),(360,117661167575174),(361,134706416558269),(372,626472924218563568183016915128),(375,576529479565664348),(376,9298023790046486437952),(384,34458149440700617502900239),(389,11437526317883373985814),(396,76472970648196653763477643),(397,2312442299146564760276648040136722),(398,2028404386284037923462673126735878),(399,7896044216647773003834),(402,133605830647955),(404,757653760826863226768471777298),(407,18942837722587165978532398015749111814),(409,114857250986259009885618241),(437,7895909108658951888924),(438,11585118260682304167978),(441,9335174022963272523970),(452,70372703838222),(458,76473561092630749182853276),(460,130304007536784),(463,76473561164692741804105885),(464,76473560966526660678877340),(465,1135043455740772441),(469,1441222253865304120),(473,139104932561077),(475,824242854582894678),(477,76171477315281164759916679),(485,16376553667),(489,14794739153262386675778),(491,11585690321747621150840),(497,76471679376112044857458838),(502,1468220762355195910),(503,103375185313602399407587400),(506,8412683683695116361863),(508,23092294500366),(519,118211527385238),(520,9150553451042148909206),(521,106115355828352),(526,1116958686003912803),(527,869297544769151130),(531,1486237360156401674),(532,32039338462675541940101126),(535,76473524235186243129000075),(537,119860459298954),(539,1486237360491945994),(540,1630361895557636173),(544,869298094525046962),(545,1855553421731012656),(546,282270278373146871828672757766),(558,648571125449801745),(559,73450139590323267307716747),(560,5132066197314093011453614564507799),(570,14295900304),(576,12470404365078758055954),(577,1089990971020722311),(585,981902380739747986),(586,1089988771796639890),(587,1089990970819895442),(588,1089990970954113170),(589,2596396046595116626748401967710237),(591,921139219441970303187357696050),(595,16617236399593237087901235419493253126),(601,9187577548526832779416),(604,79171279962134),(610,1540279456911474758),(611,1540279456911474710),(612,846816881224395287228716867654),(613,1540278906820018198),(616,55617339787097661344268311),(620,968389381894357081),(624,123314123386405015691821122),(628,1540297598853333017),(631,986407080079843475),(635,8412701696994047139979),(636,2434136767347830231678982132613144),(637,9187505488733838868674),(640,8412692696941886718105),(642,119856431890491),(644,136354006221005),(646,1819518574713471015),(649,576514084724989977),(651,1558296054712647754),(652,4722911482202137485337),(653,1558296054712582170),(654,1292583126337929242),(657,12765583798204147130397),(662,8707655931444491026493),(676,2515266406971510306941989988876316),(682,2515308503280075520234416035397666),(687,316947410364156984900922392605),(688,12987084341976316436497),(689,4722803382616403951638),(690,12618090910408166268998),(691,601696894284350861488281051200),(692,396364600662482970),(694,12987084341976316444752),(695,1585337444088905816),(696,1585337444088905808),(697,544994935452475417),(700,194620672491619),(701,194621209362531),(702,227),(725,26391097819153),(727,136355079970966),(728,1288082823701569558),(729,15638003880),(730,14497112150),(742,114852675792886373519163437),(745,4464634540575601393744),(747,16913375436),(748,15906472108),(753,1657463214223196240),(774,1288149352678916118),(775,1558304301049856011),(776,13724918087124272185396),(777,13724936101522781667380),(778,13724936103172250435636),(781,4722929486155488092219),(782,8929291605748087439565),(786,1117027414004367540),(787,103366643605651),(788,1135043461982617780),(797,9187582058721449492648),(808,1089987120515678387),(811,4722929492202868973627),(812,1094498968963571890),(815,1139544861982433421),(819,990912328974688403),(820,1094498968963571893),(821,3539072),(832,14351864145614343323654),(833,75263602093181566745804848),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,2312442300355490579888528234397714),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,7383589410300383460056998363889707),(842,3449143),(843,105560834596928),(844,3514655),(845,3547451),(846,73450582456316567458594962),(849,2203913),(850,1657463214223196256),(851,3350797),(852,3481873),(853,3514641),(854,3547409),(855,2028399433919380983149711151349784),(858,118477903405421912725274630),(859,1089991520709730443),(861,3449113),(862,3514649),(863,3547417),(864,188030850195478),(865,68457777383735339923533166142359355421),(866,76171514204266814345248968),(867,21475369016),(868,9298276025712023183453),(869,3383583),(873,1121530462063755417),(874,3547423),(875,12483035179),(876,14794739135668052885538),(877,14020088504802727174173),(878,3187043),(879,3187015),(880,120960977158283),(881,117660630597718),(882,94907539848284712645083162),(884,3186987),(885,8006855301971831169081),(887,1139532216458018960),(889,1116998272919207993),(890,120960977617035),(892,13356577675302262276170),(893,3186995),(894,1338782651207984607975840436797446),(896,73147133372170714242826386),(898,2029367054480517152790),(899,121510397894811),(901,3547447),(902,138555109113961),(903,8929061902373466046632),(904,136903694032953),(905,576493741612089370),(907,136905573990600),(909,563016481593065532),(910,1657391190574424112),(911,2515266397298923014271456770277404),(913,3350845),(914,80273610948709),(917,544992185666773048),(918,125906296438807),(919,3506304),(920,3547457),(921,1585335794821455889),(922,2580608),(923,3318099),(924,14942313105852063088706),(925,297137347494716228791800496162),(926,80273610948710),(927,15052993570294320398402),(928,1089951383434608754),(930,1837515931799576582),(931,3187019),(932,282280554095039643588122443799),(935,3187027),(936,70375254491224),(937,391843957598208014),(938,68723839295536),(939,3514711),(941,1414189110893436978),(942,38689205310399632647012378),(943,297137347494756763937762803746),(944,3514715),(945,916177787583101432530488442964),(947,80273610948714),(949,30225580726326077035995175),(950,2892057),(951,1589841044185940016),(952,136355885244595),(954,136355885326525),(957,3023207),(958,1896045683048497174),(959,3449191),(960,3481959),(961,8929061901821495361670),(963,8412701696994047139994),(964,13873068499915758108760),(965,255045873673483131460744527882),(966,68725584175163),(968,576517380843585550),(969,13614057440757258764296),(970,102266997989527),(972,11806479192865622130736),(975,1414199006430904349),(976,9334921798841869369497),(979,9335151499467107565724),(980,3416435),(981,3449203),(982,121504625598544),(983,1360189351711260686),(984,15369437304),(988,157236001693722),(990,68915671633577930871070874),(991,9298140877039728304209),(994,68725987041368),(995,576509136654090295),(997,8458366497383761163933457907425306),(998,68725987041360),(999,11031603344631304355874),(1000,576527279669772336),(1001,623997042553388155964841418929),(1002,3408000),(1003,3440768),(1004,3473536),(1005,70375254491216),(1006,68725987049560),(1010,1657384043413250121),(1020,810742502202146832),(1028,3383424),(1034,7674755362955254218887),(1045,114362498007115),(1050,11806492703664504242205),(1051,68725986951197),(1052,9335142492817742848157),(1062,819735405792378934),(1064,837749804301860922),(1066,864771402066083904),(1068,9003105606939157643476),(1069,1441220604597854256),(1071,963869287847886934),(1073,981864992377716826),(1077,2454431560583041301546289728946210),(1079,14020102025498824892508),(1081,103366643826860),(1083,103366643851442),(1085,9298280542510085734567),(1087,1135006073687965820),(1092,35738087718941),(1105,614076294640189578897028169750),(1135,76472601740338977031028882),(1137,14161502355),(1139,114362766442567),(1145,1134987379708313724),(1146,576509136654090262),(1154,68723839295505),(1190,1094495120471548102),(1191,9664462897),(1193,12886081585),(1194,73450582442805770187129014),(1195,196819561537571),(1196,1026942225639678146),(1197,20267221009),(1198,30226318708690562383929350),(1199,21542158358),(1200,981847947531182163),(1201,16643858528),(1202,136349643227225),(1203,252231818252861462),(1204,38690090808156164995727385),(1205,157236270161942),(1206,86447346669393527331102742),(1208,9298280542510085726375),(1209,4722659247634971279374),(1210,3449209),(1211,70373106712593),(1212,102261024579611),(1213,66524816007216),(1214,3383599),(1215,4722929499351238410332),(1216,111611974221965),(1217,68726658039856),(1218,1585337444088873040),(1219,1693419988130259032),(1220,119859250511899),(1221,23689642006),(1222,1139547611231387825),(1223,114857251004273410274320444),(1224,8590114830),(1225,12885114902),(1226,576527279736946744),(1227,9664512049),(1228,4722803380417380696086),(1229,13356040359),(1230,70375254458448),(1231,3383611),(1232,79171683098705),(1233,96723215973969597569703984),(1234,576527280542253112),(1235,4722884455657577693222),(1236,70373106745392),(1237,66528238952536),(1238,70373106745400),(1239,1094495670428688586),(1240,26391097851918),(1241,1026937277300359313),(1242,29058351118),(1243,1360143716006101034),(1244,576524531696025650),(1245,1094478076094898346),(1246,175930450911288),(1247,103916131229862),(1248,8043483056850581823504),(1249,108205613165563492789141574),(1250,193520556769297),(1251,8412683683694915035271),(1252,157236270161934),(1253,70371965747238),(1254,1360145915297792014),(1255,4722911467358193721392),(1256,15200662105623265550384),(1257,8965991420966902775942),(1258,282280554095039643588122443794),(1259,11437526296992653131814),(1260,11437499272096421175334),(1261,9298276039463032791218),(1262,532540),(1263,202318260568105),(1264,109962371203209),(1265,1288082823433101326),(1266,837771247731761298),(1267,139104596893867),(1268,175926222970905),(1269,3408064),(1270,86447346507247450219020379),(1271,1134992872366907451),(1272,26390829383697),(1273,1121523864993988761),(1274,4722659249833994534926),(1275,7084400972809869197339),(1276,1067478468093370536),(1277,963850593868234838),(1278,3514721),(1279,3579082729848245289008),(1280,37782510941179012280967185),(1281,76472970675220451356410024),(1282,38689205310393581171818510),(1283,4722929491653113159740),(1284,100065222123536),(1285,3416379),(1286,2580767),(1287,139102919434394),(1288,3481903),(1289,1396217593001721878),(1290,14765744323),(1291,29922832695026112912244742),(1292,4464634531777360658488),(1293,199018786103370),(1294,2810167),(1296,16980418780),(1297,3449175),(1298,846824134927031085112714854422),(1299,1139516820879220880),(1300,1292563883072307222),(1301,100617260548230),(1302,8590467128),(1303,8965991420965225054342),(1304,972895727079022663),(1305,576517380843634702),(1306,3547439),(1307,52174511276858908223245567086349860904),(1308,9335079443522806939842),(1309,1117010367546597430),(1310,576519582752784426),(1311,3416445),(1312,133606032556210),(1313,1121530459983323305),(1314,1116998272918749241),(1315,139104597016753),(1316,16912326752),(1317,14315123807345938333762),(1318,1139547611231617208),(1319,16980418748),(1320,869297544769192109),(1321,16309330098),(1322,1139516821147631770),(1323,8539496120686536751460355525763110),(1325,194067023839246),(1326,1135007167763120182),(1327,9150449853946866901047),(1328,14430003350),(1329,18136064257745605194104854),(1330,1139547611231699122),(1331,4722659249833994665998),(1332,11879669898),(1333,1139547611231748312),(1334,16913465473),(1335,2031745),(1336,1585337444088905745),(1337,837755299443515453),(1338,1134992875118403645),(1339,1612355193964904486),(1340,111060204527687),(1341,2064513),(1342,7718330464),(1343,1139547611231699154),(1344,116560246309013),(1345,2515308499047396165929477815418908),(1346,119857237196827),(1347,70375724154928),(1348,73148424797396405465604246),(1349,8389501024),(1350,16711983288),(1351,626466576730762747728172171418),(1352,3481969),(1353,138553096110173),(1354,1139513522008572042),(1355,76473708774670279739097240),(1356,1116994424628682904),(1357,846774596816076858),(1358,166030618214438),(1359,576511335945879578),(1361,4612208486566060326968),(1362,119858981978151),(1363,1094477526070378630),(1364,968376736503980166),(1366,1094477526070411402),(1367,76473745663674068514472104),(1368,7545373322991838050063339166851124),(1369,264949393987766173110248816646),(1370,113643749955256794804297784),(1371,13872496542762679066649),(1372,1089992620221554834),(1373,252231819058135054),(1374,1116998267818156087),(1375,1630414672786972770),(1376,4722659249833994698766),(1377,13651153631026661179442),(1378,12214599719),(1379,563016481593032760),(1380,9298145413631751454874),(1381,157234122432534),(1382,1116994970223206443),(1383,10552672637125198479484),(1384,1612345298024710199),(1385,1139547611231355047),(1386,576491542320398358),(1387,11806492734451232464944),(1388,4722911466257004249113),(1389,576527279669837880),(1390,576493191252230170),(1391,8590147606),(1392,128107467563142),(1393,1135024762164027481),(1394,76472970792326687528386754),(1395,119311374540934),(1396,1117027414004408500),(1397,562985691509047338),(1398,9664462863),(1399,139100838338653),(1400,990912328639144083),(1402,3481963),(1403,9335174031210079281335),(1404,139104060407989),(1405,11585073225236054728730),(1406,3416427),(1407,1103514963975757970),(1408,4612122915974116933661),(1410,576519580202524722),(1411,8929061871582508875814),(1412,14698438810),(1413,9335079443521531822237),(1414,102816283836554),(1416,1139544860908855483),(1417,1711436585058926652),(1418,1486308278656393226),(1419,1026919682631098536),(1420,118761685852310),(1421,68726658236496),(1422,1094495120404332698),(1423,1657393389530382384),(1424,576524531696156754),(1425,7084252354570109820987),(1426,8412710711340798935190),(1427,114362766647431),(1428,70125667395848190443806784),(1429,118211594494102),(1430,120410617782426),(1431,436884901674221593),(1432,1103501219409182857),(1433,157233853972505),(1434,118211594076295),(1435,576529479565672540),(1436,1116998273120706712),(1437,864793390217691179),(1438,76171514204266814009671880),(1439,1000285777286429109445917474850),(1440,1089970077414260850),(1441,1288061932712206361),(1442,1094477526070509718),(1443,66526963761232),(1444,1094477526070542490),(1445,869297544030929050),(1446,9335169527061367455961),(1447,1121530462131003561),(1448,1099011914909311159),(1449,133605831188693),(1450,1094498968963555482),(1451,100065222246415),(1452,8154384215269987958920),(1453,3473533),(1454,68726658187306),(1455,157236001456153),(1456,1094498968359362743),(1457,70374582861849),(1458,8389140539),(1459,2596457944502815885660049914544162),(1460,4722884455657577725994),(1462,4722803382617142648891),(1463,70374851567630),(1464,576514084724908058),(1465,7505387856700126030729720984199195),(1466,1630371791766306890),(1467,576493741612023834),(1468,576496490189602833),(1469,130869503854043088608698382),(1470,1121529362753708233),(1471,8120705079),(1472,102815746965565),(1473,252231819058159630),(1474,4722884429816101527578),(1475,2596455474971368953490505170878530),(1476,12987084357369814777885),(1477,70374851567638),(1478,576529478290440221),(1479,1288079527045947421),(1480,4722911471756777103416),(1481,133605831123122),(1482,29058351126),(1483,139104597278924),(1484,1121529913046376617),(1485,94909974863554933334474802),(1486,576524531696156722),(1487,118761685926023),(1488,1121530461929758904),(1489,109413756493959),(1490,101167352135848),(1491,626472924439766858985140256938),(1492,123623216985055448723996682),(1493,2515308503280075497729613917339700),(1494,1612355193965133894),(1495,19193315345),(1496,123314123386405014953541657),(1497,1396163716999209010),(1498,1121515066753458342),(1499,1139547611231781084),(1500,1414189112973811762),(1501,21542158350),(1502,1089955232194904092),(1503,15638003879),(1504,118761685704839),(1505,10035465651651271049224),(1506,576510784042360857),(1507,9298276039463033012434),(1508,1121530461929537689),(1509,986403780672577675),(1510,1711489367120257131),(1511,869297544366366874),(1512,133055739748507),(1513,101167352135815),(1514,128107534418070),(1515,9664208945),(1516,1585320401054597185),(1517,123617277192009961460531234),(1518,157234122432526),(1519,68916852234211894783967389),(1520,123616539322239865447612450),(1521,117657945956491),(1522,9335119967121279770802),(1523,9335043405927614472370),(1524,145657470096019569166547312004427082432546),(1525,1139540462862344379),(1526,1360118426768850985),(1527,9335169527061367193780),(1528,1139531665762771132),(1529,1486237360156401707),(1530,50180425894265383714990096123265630242),(1531,28789915670),(1532,9298276039463033053394),(1533,130872972157224903070056462),(1534,864790096045736000),(1535,1121514516997415062),(1536,2351232),(1537,1139544860908806301),(1538,576529478961561660),(1539,53332421566489),(1540,1139531115805499549),(1541,123616354679158742884614178),(1542,252561531298705554139634548742),(1543,76473745596115677668245698),(1544,120960977551387),(1545,79173427667004),(1546,842273747041968275),(1547,9335169527061367455956),(1548,13873608934620693921833),(1549,8929206035155875692742),(1550,15827824379233628250182),(1551,12765664862997775466522),(1552,1139544311555875029),(1553,972895730301067417),(1554,1572993),(1555,139104933011666),(1556,1378133375638200343),(1557,14020088512500852416604),(1558,534855084556336815274632355976),(1559,76473487157030168680571050),(1560,1139516821147566234),(1561,1414190210337841178),(1562,111833608276130740463616023),(1563,1089975025887764626),(1564,8929066404872709161106),(1565,70373106712624),(1566,8929215044004330766538),(1567,11879669915),(1568,846779546229678251),(1569,19193348113),(1570,118761684885527),(1571,108207789899354949592866886),(1572,1094477526137757862),(1573,9597616150),(1574,8412710713539151020189),(1575,1121502422705299632),(1576,995415378779332754),(1577,136905573728345),(1578,9187505488733100589209),(1579,139104596877450),(1580,10402922518),(1581,1103514964244193426),(1582,11806492736650255753272),(1583,120410617364619),(1584,12618090910408166268950),(1585,1139540462862344349),(1586,9335173998771600531624),(1587,1139547609687875765),(1588,8929070911221921120426),(1589,8929215044004330766411),(1590,117578587792400663361830927),(1592,1612416766616059942),(1593,13208337187768711700553),(1594,1121523865061089449),(1595,1121523865061097589),(1596,1094498968963309715),(1597,20871069718),(1598,1932092074401251350),(1599,65289410679054060817121415),(1600,130306826453197),(1601,68727262240828),(1602,1441220608355999797),(1603,1134992874514653275),(1604,1094478076094898330),(1606,3506368),(1607,1103452285168271442),(1608,199018785882147),(1609,139104932790485),(1610,921139219441970303187357958226),(1611,1089992070801309901),(1612,1288079524898250777),(1614,1089990971088363721),(1615,1288147150836514842),(1617,15089887047994768236578),(1618,13208413748962376736809),(1619,1139516821147631786),(1620,157236001693710),(1621,139104060121269),(1622,297140974714950986839901093940),(1623,12987084357369814802520),(1624,626472924476817982466171535513),(1625,4237315833064303522959802078134545244209348674),(1626,869297543829495962),(1627,1121529913046376658),(1629,851282596369686674),(1630,1666430276136091730),(1631,819754099772031030),(1632,9187568539678109270162),(1633,15200693644017212915800),(1635,503638508511097500995821946896978467684418),(1636,9335169527058145902764),(1637,134698563887164),(1638,11437233557518913028111),(1639,28723388481),(1640,532536),(1641,1094495120471548105),(1642,114362766901263),(1643,9150566928848098377817),(1645,1121523865128444088),(1646,576517933821083686),(1647,4722888963655520280626),(1648,8117553796211801292946),(1649,1515585),(1652,968375087236694151),(1653,1135009920837574749),(1655,7626800087267668160892827654226016),(1656,66194370797589734380724246),(1657,1657393389530382401),(1658,2150183023526277184971203076702218),(1659,57128644878783260614418486),(1664,1000292125770471208420668547106),(1666,309521583849251543470790049826),(1668,14020966716625669070901),(1669,14315123796898967068706),(1670,14942272563556993163270),(1671,14905419607257672720418),(1672,102816485294234),(1673,75264044968212307621019794),(1677,981904030141407378),(1678,120960977551507),(1679,1896081971361931352),(1680,819735406262214710),(1681,601707171482019217629267410998),(1682,103366643761299),(1686,139104597016748),(1688,9298248963432396005392),(1689,968388282651123847),(1690,76472970792326687394119834),(1691,1139547611231781052),(1692,1103514961828012178),(1693,12212194965348715659298),(1694,819718361281486902),(1695,7969961829223346929810),(1697,136905573728423),(1699,1657391190574424129),(1700,1139516821147680944),(1701,12064621012759039246370),(1702,1896078671618916402),(1703,53332488683585),(1704,9335174003719671251113),(1705,990912328639144093),(1706,11806461196059701379097),(1707,1630362445917470779),(1714,136353804386393),(1715,134704335896755),(1720,1089954680358510679),(1722,8929061902373466046630),(1725,1135022565288525917),(1727,819740898048262171),(1728,7121262966551994310710),(1732,9298276039463032750258),(1733,869292046204240024),(1736,13208386729564038815782),(1737,74960522106096258035064984),(1741,101167351849095),(1743,16643866729),(1750,121506437988496),(1753,76171477315281164759933111),(1756,13651113095330339184727),(1757,1094477526137757873),(1759,124806650757288),(1760,103366643826731),(1766,9150404784419448447030),(1767,8043694750228364476572),(1768,12618090910408166268953),(1770,13872528070710125191224),(1772,1099011914909573335),(1773,1094495120471548039),(1775,990912328102273181),(1778,1914098568290500656),(1781,1094477526137757831),(1782,68915671629080378624761991),(1783,139102986346675),(1784,76473708765672976156090523),(1786,136903225057464),(1787,936859786657513607),(1789,846779546565165203),(1792,120410617364555),(1795,11437499272096421175318),(1797,1094495120404078731),(1800,1135026965348057115),(1802,1139547611231748280),(1804,837732759723499571),(1805,117659959230487),(1806,102266795638827),(1807,8043483057952845250653),(1808,98967590600800),(1811,963872585039691799),(1812,83566575018007),(1815,1630433370859986986),(1816,136351656640551),(1817,8966144560948835467414),(1819,11806564795895641546812),(1820,1396163716999208998),(1821,411077715929231053555777610326019267510278),(1824,544992185666773017),(1826,175930450911292),(1827,11437247068317056942099),(1830,1823994135250616335),(1831,129666223359703027364331542),(1833,16711983320),(1834,1630371791766306875),(1835,138555110088899),(1840,122408351372412926619615298),(1842,2434178864865468816027776591470626),(1843,91284894117785883143143462),(1844,123315045737123898500644930),(1845,828762947891437703),(1846,6863017558368784269427),(1847,1914089222441812010),(1848,626472924476817976968210743453),(1849,123617129618052973334986786),(1852,8965959893569615552647),(1853,2535600814892773518725530872250402),(1854,14351864159359312551942),(1857,139104932503731),(1858,549957784193497929607120731413282958934050),(1859,8966135553199758000274),(1863,14351864157160289263626),(1865,1139547611231649980),(1867,1693419988130259000),(1872,93702893101279751723859995),(1874,7627107077052457967525339045756980),(1877,117657408552975),(1878,4125806661722910743014263376384913609589063714),(1880,139104933011634),(1883,76473561128674390548431036),(1884,950361788171845811),(1888,626472924550667999259517182118),(1891,563016480385097815),(1892,76169411027718040785748122),(1894,391843957598208026),(1897,85771570872335),(1898,9150233632238566301712),(1900,9150233632238566301711),(1903,166029477330961),(1907,15369650290),(1909,9150404794861318774800),(1910,7158165463545855164550),(1913,134702188167317),(1914,123314123386407213708361757),(1920,1693423836756484184),(1922,11142108172536653242382),(1930,119857237680263),(1932,20771215915288153484462613428554760226),(1933,837769592356388891),(1934,481935192270266385),(1936,136351925076011),(1937,2434178864865653283477311055216692),(1940,74960116241692341310070841),(1941,1139540462795194525),(1943,1135026959979126877),(1949,13208386729564038815799),(1951,111829881506892948152139803),(1952,1121523864994062489),(1954,113648177466575609580175416),(1956,139104597057717),(1958,1945623765682094128),(1959,12148154512),(1968,102264245534735),(1969,9298275989428407902297),(1972,9298275991627162722397),(1973,65894131933376787627720839),(1974,9298122867041077305433),(1979,106112603734044),(1980,106113409007632),(1982,15638143144),(1983,626472924476808980763803721880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29bc53d832718c9 0x9fc62740c98826 0x32408e41138736 0x29ec0898327151a) (w 0x3262098a6f00e6 0x180c48f8a7d0be5 0x3a417b8d4315a6 0x1c5434c87ab1596)) (q (w 0x20ec09d834d0e32 0xee41b0867b114e 0x66c53d80c90502 0x29bc19380730516) (w 0x141445340738826 0x196c15a80d70a52 0xee46a18ad31ace 0x1cc17b82f503f6))) (q (q (w 0x104c33d83230386 0xe74097819e8193 0x7ec10083b918ea 0x44e064832300e6) (w 0x15f42308b990a15 0x106c30b83cb038a 0x35d470a8a4d025e 0xc8c0e180c90226)) (q (w 0x32453d84128193 0x104a064c41314de 0x3df4526411394de 0x289c0b2c70f1c2a) (w 0x44c0648073064e 0x3263118f4880e7 0x1ce209807314f5 0x2b7a089ca6d00bd)))) (q (q (q (w 0x29f45ce419f89a2 0x291c48f828b0c06 0xc9c6278dbb0362 0x1cc1c5805f0026) (w 0x2fac17481f880bf 0x794124841f1b36 0xbdc1f181fb1336 0x293c46c81b10062)) (q (w 0x1cc1c58c4f064e 0x17e02f8a6f0cf6 0xc9c62787d30881 0xbcc6658d428363) (w 0x6c41b083870256 0x24740898327151a 0x17c53d80131246 0xc417b401380e6))) (q (q (w 0xf401d8b448063 0xd601a8e7880bf 0x1ce60a823f0c4d 0x8fc3de8dbf1481) (w 0xb340fe82a91692 0x64c3e586cc8227 0xeb441888bd119a 0x2d820d8cc251776)) (q (w 0x6ce0d981b70792 0x3460a8073044d 0xbe40898c8880e7 0x2a9a089c2a905ea) (w 0x2c02039c00700e6 0x1f7c40187e109ce 0x3aac04a87f50fd6 0x3d3446641fb92a6))))) (q (q (q (q (w 0x7ec53389b5118e 0x119423389b312a6 0xcb426d8e870a4a 0xe441c783bb0c7a) (w 0x73c0398c2506c2 0xf245c98113026a 0x2401a805f16c2 0x7f42fe82cf0b1e)) (q (w 0x80615482f905ea 0xcb44a981fb1361 0x198c23283bb1366 0x3a1c383815b0a4a) (w 0x2d841e48b93026a 0x17c15485fd0b1e 0x8fe4dd8211006a 0x271c33185571e29))) (q (q (w 0x122c31e833d1b12 0x26ec4fc823f1782 0x44c039805f0402 0x163c5b082f903fa) (w 0xaa417a85fd059e 0x15f40098aa70227 0x1b446f288c683fb 0x806612819112e6)) (q (w 0x7ec10089731199 0x119423389b312a6 0xd408a8f150a4a 0x4d40748c2500be) (w 0x2d841e482a91726 0x158c57640358afa 0x119423389b319d6 0x1f403b84d30362)))) (q (q (q (w 0xd40df811902be 0x36cc17d83c9065a 0x15f45d28b611726 0xd840748073184a) (w 0x3b2409a81c90382 0x71c1c882a9071e 0x7944df40358026 0x4b4776405f8386)) (q (w 0x4640db8b610792 0x7f4039845f00e6 0x257c72241b18552 0x22fc04a89f4837f) (w 0x11944d989530fea 0x2bdc269858f0006 0x13c2be8b610bfa 0x55c03e8077074a))) (q (q (w 0x3a40098c250022 0xaa402f803506c2 0x2152027c1fd0362 0x309409a804f037e) (w 0x7f407480730026 0xc576404f86c2 0x1ec0e78c490656 0x16ac3f5407b9582)) (q (w 0x11944d9895300f6 0x3a4612811909a6 0x1ec088818480f7 0x17f45c9858f162e) (w 0x1fc008857d16c2 0x2d2410881b300f2 0xd840398013009e 0xaa402f81fd006a)))))) (q (q (q (q (q (w 0x1d642638902809f 0x22ea02fcb951432 0x359402f880f16c6 0x180c2c780090656) (w 0x2d842fe813508ee 0x4c612857d155a 0x37ac17d80050552 0x37ac0868115059a)) (q (w 0x3a41b08035009e 0x4c4c9403583fa 0xd4644813501d2 0x34445e403583fa) (w 0x231c46288bb1192 0x17e6128a2c809f 0x231c4628cdf1191 0x315463f4073984a))) (q (q (w 0x16b431d407b865a 0x6c62a78c96830b 0x261a0d9c1c7185d 0x5743a041bf89ca) (w 0xf743108eb683f7 0x806272856e83fb 0xbca11fc4e51309 0x27c77640318062)) (q (w 0x576006815c813f 0xaa61ee84851a69 0xc215ac54f1511 0x27e2174c1e10656) (w 0x19c45c443238b1a 0xe1e0038aa8864f 0x39121c7c67318b9 0x19ec53843978cfa)))) (q (q (q (w 0xe963388cae8737 0xa0fec3e503f9 0x114c30e43bb8cee 0x76e00381da87c7) (w 0x110a1fac3db07e9 0x19e40aa44138cf6 0xaa61f282a882ab 0x281a220c3c5151d)) (q (w 0x19bc17744438cde 0x117e3388b8c85df 0x30a230c6750fa1 0x71402940c38782) (w 0x12de25f84c880a7 0x2cf203dc3d500f5 0x19fc5c843d59ca6 0x134661288a28993))) (q (q (w 0x1a4a282ce530d89 0x19e452b42318462 0x9e627f82788b5b 0x18761d38c25075d) (w 0xeea0fec3d903f9 0xf7c1fa43bb8c56 0xf7e33a8ada87b3 0x25fa0a9cc2502a5)) (q (w 0x19cc32b43f58cda 0x195e1908c648c77 0x2ffa03dc10d00f5 0x30942b3465b8222) (w 0x157e33b855e8acf 0x376a339cc6d0325 0x65c40146798a06 0x19fe22484328cfb))))) (q (q (q (q (w 0xd6458887070bfd 0x139409845ff8716 0x39e0bc80e68d27 0x17320bcca9914a1) (w 0x3a40ca45cd86de 0xe2c5278a028d8b 0x1c560e780308d9b 0xdaa3accd671a85)) (q (w 0x1ef64ce8f6d106e 0x27f439389851c6d 0x243a3e5c719133e 0x25143fe891d1402) (w 0x14dc4ff47d18eb6 0x22d43f488a504de 0x1f2e3e587d1114e 0x246c48f8a7d19b9))) (q (q (w 0x205c078888a8fa3 0x219e0788ad48fa7 0x223440c8921061a 0x20645e288a69147) (w 0x180247bc907111a 0x2642247c48f055a 0xae4222490381e2 0x257e17382e512a3)) (q (w 0x29bc490896319dd 0x25be52f888092c7 0x26f224dc5390935 0x9345db49738e62) (w 0xc1c1c7424d9d26 0x22d24c9c91312ff 0x266e4f7882f06f6 0xec24dac09b0345)))) (q (q (q (w 0x1cfc0dd8ca30626 0x14ba27cc4f90e72 0x13da4ddc52b1572 0xfa42cb44f78862) (w 0x76404885e108ca 0x26f62338791136e 0x132e1738a1d0995 0x724dfc1031125)) (q (w 0x1ea371c6e30026 0x1dec5d640e781ce 0x376c371477b8e3a 0x250a4e3c4df09ca) (w 0x27be463889515ae 0x1832105c6170415 0x86c5bb49f58d32 0x27fe78d888a93f3))) (q (q (w 0xf6c1ee8625172d 0x280e13885e69403 0xc5c41680131061 0x391a402c805061a) (w 0x7ac2ca40fd81fa 0x3a3c34f4a0783ea 0x7b40c9882d00ba 0x4c5e180a504be)) (q (w 0x1aa45088b7b0d32 0x2644397866b1062 0x9cc5ad899d012a 0x2124419882916ca) (w 0xe22050c0a10086 0x2860508389812a 0x29ec05083891075 0x102c3c985e88143))))))) (q (q (q (q (q (q (w 0x5bc05243898812 0x11bc35589fd0736 0x394c1668aae8813 0xb367498a4d0416) (w 0x102e24384fd09ad 0x22b227ec671166d 0x2252338c8af0aee 0x2d0c422469f9a7a)) (q (w 0x14842ad46a98336 0x1e4e33085fb095a 0x26da50ccecd1119 0x101c2534a1d8436) (w 0x289e3768220943f 0xb3201bc48b006d 0x167479d424d849a 0x185c65884b2859b))) (q (q (w 0x29364d087da9483 0x39aa02ac20d00a9 0x13945a3420d865a 0x176c55f846494a3) (w 0x30944c24a5788ce 0x20243b488bf0026 0x1e040e78d9114ae 0x30943ec8af5007a)) (q (w 0x4c46388c90aee 0x323c31f403d813a 0x232c01e84df0982 0x36444d3859b0b3a) (w 0x231c2bb88bb039e 0x30943ec87811192 0x139c45f403d8026 0x4c323832d101e)))) (q (q (q (w 0x1edc30a463f89be 0x8ac211869116ea 0x2d3c2398bfd08ca 0x180c15e84a30e2e) (w 0xfa42608b210bee 0x166c6c8859303a6 0x23043158bb50c7e 0x231c2bb809d10a6)) (q (w 0x2bd43c088c9118a 0x30943ea87a90fb2 0x22fa260c4df0026 0x4c26088cb09ca) (w 0x18fe2b788be8983 0x28940d88b970a62 0x181417b88cd01d2 0xf7c4c382fb0c06))) (q (q (w 0x20243dd8769118a 0x261e0098c251192 0x2d7c512813519e1 0x1a6445d880f01e6) (w 0x4c612872f0eae 0x261c465820d117e 0x1cbc3ab803d0982 0x22ec42a8c25118a)) (q (w 0x4c45f403d8026 0x14c412688ca8983 0x1f6c21984df138e 0x177c22588cd130a) (w 0x98c2e080b10b8e 0xbc59389cb0846 0x231c10d809d039e 0x2bd44048769113a))))) (q (q (q (q (w 0x6fa4c3cc250fb2 0x2edc32e88cb0c06 0x232c106880e8cbb 0x30942b7820109ce) (w 0x233432e85310026 0x108c2e085c50b8e 0x20c232ec013118e 0x22f409a813b0f0e)) (q (w 0xbe414585670592 0x19742328df70076 0x231c10d88c51186 0x20243dd8769113a) (w 0x309401a87d915ea 0xd404e89870026 0x159c45e42f98026 0xa2c1648135048a))) (q (q (w 0x11cc22d89b31726 0x3094463857d05f2 0xd444e88b91186 0x22ec01e84c10026) (w 0x1faa01ec01310aa 0x1f64508821b12b6 0x227417cc013184a 0x310a2b3c013118e)) (q (w 0x18fa32ec7eb026a 0x20243b489910986 0x2540098531184a 0xa2c2fb84770a52) (w 0x1a643f5865d161a 0x30943ea87a9191a 0xd446488c50aee 0x231c45d803d0ace)))) (q (q (q (w 0x3ec0c744c38026 0x25430786fd0182 0x22f423d8b21057a 0x23142bb84c3009e) (w 0x1f5434c87610f52 0xb5c01a88c9191a 0x6442988b7184a 0x159c19f87eb10aa)) (q (w 0x4c46388bb007a 0x8e469d8426807b 0x2102027c5850876 0x16042bb8bf506ee) (w 0x6a40f5804f0b7e 0x28d412e89cb00ce 0xafc3ec8af50cd6 0x1fec21e80a8831f))) (q (q (w 0x281c0f98437084e 0x11f43478ab30e9a 0xa2c2f985f70b0e 0x8442dd821d06ae) (w 0x1f643c0818f0356 0x30ec15f87d50f52 0x2a61df89a906c2 0x1ffc0c7c095046d)) (q (w 0x2a4496887503e7 0x7ca054c66b077e 0x11f465e41f391d2 0x281c1088ab306ae) (w 0x1f643c0857716d2 0x1fec21ec7d50f52 0x19ac0f98c430fda 0xd8461d82bf193e)))))) (q (q (q (q (q (w 0x1f6457a8c911352 0x56c64f80a91436 0x1f6457a850f026a 0x2fd421e81f28153) (w 0x8ac75585850786 0x89c12e85c1147a 0xafc1b0835b0422 0x28d416b8c3b1352)) (q (w 0x1f6457a8c910cd6 0x26ec2118013184a 0x6461282d70152 0xf464686990d56) (w 0xf413880350026 0x63e137818e8153 0x239449488710ffa 0x4c612866b0152))) (q (q (w 0x11c45cb40a9807a 0x26743c4891a8987 0x1b1a2b3c8090f76 0x434023813305f6) (w 0x12d425e85671aca 0x1cc423384c30c06 0x26cc0098c250cd6 0x11cc2388a39181e)) (q (w 0x14c451044c38016 0x309426189190fb6 0x31aa261c4670026 0x15dc3ed8b750a62) (w 0x249c4958919126e 0x1f6457a83e5125e 0x4cc1968f6887cb 0xccc086804709ca)))) (q (q (q (w 0x149c6ef84b10f7a 0x137c3ed88090f92 0x309439789fd130a 0x12f432244b18026) (w 0x434023832d0266 0x26cc22d84b08acf 0x309401a846707ca 0x280a1f2c00b0026)) (q (w 0x12c60098c251492 0x3094404879b07ca 0x12c43d684670026 0x119c404879b0986) (w 0x1be21f2c013184a 0x25ca258c91d14fa 0xb417b866b05f6 0x3094023804b13c2))) (q (q (w 0x29a412044c38026 0x278401682f68483 0xd841ad82410096 0x27436389dd05f6) (w 0x4c612866b0e62 0x9045c089dc8097 0xf40cb804a8b77 0xf405483e502b6)) (q (w 0x24fc1bd88408097 0x6fc0578d468c7f 0x10f2057c943128a 0x15dc5ba88f1126a) (w 0x1e6c2588333015e 0x2bd440487c90f76 0x151436d40af8fb2 0x2504422891f1292))))) (q (q (q (q (w 0x119401d8814837f 0xafc057863e8667 0x10f617d8ba2815f 0x4c17b810d0341) (w 0x12f457481328963 0x28045108b9707ce 0x12f40fc85ba897b 0xbc5d282a30342)) (q (w 0x4c25881e10072 0x10ac01a800b000a 0x4ca258c09d0666 0x3bcc1f381a10a0e) (w 0xe40178d4306e6 0xba40188a8d174a 0x2c00988390962 0xccc21e842b006a))) (q (q (w 0x27401e83e505f6 0xe600280070152 0x27740df8355015d 0xfc17a89710b76) (w 0x12c26181a1021a 0x10f440487c90072 0x309417d83330846 0xf9401a80190026)) (q (w 0x1c054809d007a 0x4c02f4039800a 0x1401e80390097 0x10647b54039800e) (w 0x63a054c00507b6 0x1fec470886d124a 0x24b46dc88f8815f 0x6fe2c385811212)))) (q (q (q (w 0xf40098c2500dd 0x1be17d8005000e 0x1fc4467885d031d 0x19ac0028007007a) (w 0x30943ea87a9037e 0xdce01a80390026 0xcce19980331029 0xf963fd80d10ff9)) (q (w 0x2544728871046d 0x2be05783e501a2 0x2184469818f0fe5 0x2f5c1b98c25015e) (w 0x19ac0028007007a 0x30943ea87a9037e 0x2be01a80390026 0x2f5c057887503e5))) (q (q (w 0x19ac0028007007a 0x30943ea87a9037e 0x2be01c80350026 0x1bc057828b17a5) (w 0x1cbc4ce8e4e80df 0x24f411f891a815f 0x144c3fa40d191fa 0x8fe3f887f30fbe)) (q (w 0x24821b9cbd71875 0x248440c83170e56 0xf472081a487cb 0x4c6128005000e) (w 0x1ce468041a58072 0x27746a384c908d6 0x209440388110a66 0x1d4421f81a5102e)))))))) (q (q (q (q (q (q (q (w 0x1c01e83e5133a 0x6fc404879b000a 0x4c61287d50f52 0x13220d2cd650072) (w 0x24f448d881f062e 0x1c01e8d65034a 0xfd20d2c035000a 0x142dd43e58a6e)) (q (w 0x65c78a809d008e 0xe40028007007a 0x31221ec1a500de 0x1b1c2308a87057e) (w 0xb5c068827113ba 0x19ac3988c8d13fa 0x280a062c013184a 0x119c06289dd0472))) (q (q (w 0x484404879b087a 0xf40098c25034a 0x159a062c005000e 0x11c44d985b318aa) (w 0x274546824108e6 0x2c002804705d2 0x65c0b140d1865a 0x244b8839106b6)) (q (w 0xbd415180d1151a 0x4341968deb0062 0x1bc01c8005000e 0x2fc2068c0c505d2) (w 0x11942dd843303f2 0x350c1c886211366 0x1c01e800b12e2 0x2e8c037809d000a)))) (q (q (q (w 0x37b40178deb0072 0x3141748ba50062 0x1c025803c805f 0xbe01782fb000a) (w 0x1d5c72984df1ba1 0x20745a88b41191a 0x163c0e488fb1216 0x4c01781cb0b12)) (q (w 0x34406282e90072 0x229c3aa8922805f 0x24540a58adc80df 0x2292062c7550306) (w 0x9c403780c503fe 0x3460c18adc80df 0x1ea0d2c18f0cd5 0x2c1f3855d0302))) (q (q (w 0x137c1b087ca80f7 0x113c323852704a2 0x16cc143844d08a2 0x116c6fa89b307ce) (w 0x2c0098c2508ce 0x6060028229151a 0xf40098c2500dd 0x10ac0178005000e)) (q (w 0xf6c2d9864709be 0x21ec30c81810666 0xb2c0b28a8d039a 0xbd41458d431ace) (w 0xbc10681e1021a 0xcb40028007007a 0x39c03d852880df 0xccc03783e70866))))) (q (q (q (q (w 0x73443d86190302 0xa2c6b382cb02ca 0x78417a8a8d1a86 0x2c086832d041a) (w 0xbc0028007007a 0x1ee7138ade80df 0x4d403d836901a1 0x22bc138868280f7)) (q (w 0x22d2073c735069a 0x4d403d80e701a2 0x1a942738d4e81a3 0x14c4404879b0082) (w 0x2a40b280d10a52 0x166c2d98d670596 0x4c61286470c86 0x1b8c0028007007a))) (q (q (w 0xa2c6cd806f005e 0x2d944914041974a 0x1ec4ee40a9914e 0x19042198d670a52) (w 0x146fa841b1bee 0x16cc66d40d18516 0xf6c06840e78a16 0x59405487510a62)) (q (w 0x39c20d86410596 0x366c5d2804109be 0x1c01e8013184a 0x106037802f000a) (w 0x104025c2fb0095 0x1060028007007a 0x3147b6807b19e1 0x1b8c13889dd16ca)))) (q (q (q (w 0x6ec3f2873880f7 0x353c2e3853d06f2 0x9c44ee8413061e 0x213c45a88af063e) (w 0x1ec45488ad101a 0x2a43ab879b0d82 0x3dfc02f8c8d1012 0xbcc6ba80e90516)) (q (w 0x7a40f0832b05ee 0x30942be80410386 0x14003803d0026 0x14b2020c06f005e) (w 0x1be1d883ad04c6 0x2cd417b875905e9 0x106020807b822a 0x198a062c04b1519))) (q (q (w 0x13ec2ea83910a9e 0x4542418ded12e2 0x37ac0188ba51782 0x104005802f05d2) (w 0x16a020c04b018a 0x11240048177073e 0xc84195863d0856 0xbe4233807b1a66)) (q (w 0x309444e899d0ea2 0x13ec27f84df117e 0xf400588c31782 0x4c4638005000e) (w 0x34cc3f540098082 0x2674215846708de 0x15f400481130906 0x137c08a88bf184a)))))) (q (q (q (q (q (w 0x4c4618bc109f6 0x1c020803d0016 0x1342104009800a 0x45459a404187e6) (w 0x9c44e78b468097 0x1ee5fc8b9e80b7 0xf7a062c4e50991 0x18c40de40d189ca)) (q (w 0xfd2073c311062a 0x20243b4856d0bb6 0x2f6c0ce88308227 0x20f402185db0ca6) (w 0x302a0b2c1f51052 0x60632985e7057e 0x174468282b91d09 0x39840b281810b8e))) (q (q (w 0x18cc0fa85a71cd2 0x20cc414883d1356 0x1e6c402853d0c0a 0x1eac40487c90f76) (w 0x20b20b2c6750fae 0x17440dec0131ce6 0x39c60c81811062 0x594278856b1cd2)) (q (w 0x20243cd87bb0f92 0x19d44198829107a 0x20c20b2c53d0c0a 0x20bc4cd836f037a) (w 0x6063258829107a 0x12020decac7108d 0x20b456182e3017e 0x20c434880130576)))) (q (q (q (w 0x320c4c18bdb0466 0x1c2c3d587630af2 0x37542d4866b0fae 0x1d3c40487bb0c6a) (w 0x39a47308a4b0eee 0x6f427284f10ad6 0x321c29e854102ca 0x19d44198829107a)) (q (w 0x20ec42386050c96 0x341415d8e8482cb 0x19d431a8dd50b52 0xdfa0dec5d10c0a) (w 0x39c15f8181067e 0x1cfc39c8723037a 0x1f243d585d10b9e 0x1f5c38d83f50f36))) (q (q (w 0x20cc414883d1012 0x1eec30282ef0cea 0x19d427584f11012 0x6060b2883b108e) (w 0x60440481131985 0x181433a883b02ca 0x26dc1804113908e 0x15ea0b2c21b139a)) (q (w 0x6ec36e8e4d0f22 0x594134826d0d12 0x21520b2c21b1caa 0x19220c0c8f316ca) (w 0x1dbc2b8405580aa 0x7363db8ab0837b 0x16fc5758ca30bda 0x2d6c57a85c706da))))) (q (q (q (q (w 0xda4641866b0d36 0x73665181cc83c3 0x1cc40ffc2fd071d 0x52c2a3420d8cd6) (w 0xa5c57d846b0f3e 0x328c0e687650e7e 0x10fc1b4866b0d36 0x1792106c20d0c76)) (q (w 0x2bac0f085ed1e46 0x2bd4548836d0b7e 0x1294335869b16b6 0x18ec21f83691906) (w 0x10145f441e18b8e 0x1794181843f03c2 0x2d6c54887991306 0x320c252866b0e62))) (q (q (w 0x7862e3863b06d2 0x23b439f859f1279 0xda464184a51262 0x8a645985c70c76) (w 0xf4421c85770e75 0x18ec5ad8af50452 0x19bc2e381cd1946 0x9ec43c82771166)) (q (w 0x83458d41cd9262 0x23b443c81e1039a 0x320c252866f1262 0x250c2e3863b06d2) (w 0x19ac39881ff1166 0x174a0e6c8b30cde 0x7862ee85df1cf6 0x247a0ffca331275)))) (q (q (q (w 0x225c0ff820d8cf6 0x1ffc13980950026 0x8a633d899083ff 0xd6c3a882d318a5) (w 0x8ac29482270a62 0x326472689110376 0x24b44748875032a 0x208c078891f0cf6)) (q (w 0x19ec6008013112e 0xbfc1848947123e 0x19ec43382fb061a 0x208c0cd891f108a) (w 0x35c06d81ff033a 0x4c44b800d0166 0x76449d41ff8516 0x98c078866b0512))) (q (q (w 0xb1461b88970772 0x83400981ff0566 0x74413386888457 0x3a3c108826104ba) (w 0x1b540c981390e02 0x21d4114866b146a 0x4c44b892d11d2 0x1ffc04a88450cf6)) (q (w 0x26c420486f68273 0x8a604a827312b6 0x247c0ce81990271 0xacc15b822b1046) (w 0x208a09cc01303fe 0x2b7c07881ff833a 0x8ae09a8013112e 0x8ac3ff8c011885))))))) (q (q (q (q (q (q (w 0x247c09c81350cf6 0x2ccc1868a288273 0x19b45c6422b81e2 0x9cc52d839a8473) (w 0x25242a2893b03b2 0x25400988970716 0x9446e0822884a3 0x67442287ff123e)) (q (w 0x225a114c1390332 0x8a441180131206 0x30144a04251841a 0x31642a2835906c2) (w 0x2952133c67b1292 0x211433d826718b2 0x3c43ff819b123e 0x4c44b8251012a))) (q (q (w 0x4e611488230272 0x1a82114c15b179d 0x86c4ad42518d0a 0x6543688a111282) (w 0x4c44b80f1012a 0x225a133c1391162 0x83460080130d52 0x4e445882670ffe)) (q (w 0x2543c841ff83fe 0x225c49d89410436 0x1ffc09c88b10026 0x17a09cc20d03fe) (w 0x208c09c88c9062e 0x25242188c0880bf 0xde43a088451162 0x24277837706ca)))) (q (q (q (w 0x104c44b890109f2 0x13b46b884f30e4e 0x2024597830f09be 0x9c451689dd0ea2) (w 0x309449688e910ea 0x251c09c88c91046 0x3b0433041ff80be 0xd8417d81cf1292)) (q (w 0xec4583885b112e 0x1cc44648b2f075e 0xcfc09c8c250cd6 0x8446fd809e841b) (w 0xc40e789cb0012 0x2324138853111d6 0x99e09c8c2506c2 0x225c133820d1161))) (q (q (w 0x28b44ee8b2f05f6 0x23244118c2504e2 0x14c402f89470272 0xc14516405f83fe) (w 0x208c09c8c251192 0x22c438a8a9c83ff 0x1a44106c365045e 0x284423589470e7e)) (q (w 0xc5c18785330a6a 0x1f644ce82fb0626 0x21d451689dd0ea2 0x2324612892d11d2) (w 0x13e2133c9110272 0x28443938413041a 0x1f6440482fb061e 0x21d41388a2d13ba))))) (q (q (q (q (w 0x2324612892d11d2 0x251c27984ed0272 0x208c1338d7109ea 0x17e0ff889700be) (w 0x7fe13583131875 0x24b443a81f30cd5 0x23243ff826f184a 0x17c48f41f38272)) (q (w 0x19cc09b868080bf 0x7ea106c3030d12 0x137c61686b7005e 0x28e42a5875100a2) (w 0x21141bd89490a62 0x247c51682fb032e 0x24bc4758c2500be 0x7ee09c88c913ba))) (q (q (w 0xe400483f70961 0x2324475815d013e 0x7f44a340398272 0xe423389b300b6) (w 0x2524106889703f6 0x65c422837706f6 0x247c02f88eb125e 0xd8417d872f0d32)) (q (w 0x25c51689dd057e 0x23a433582370132 0x3094496887504e2 0xb2201cc1391192) (w 0x1a2473e8adf020e 0xd944a08b0703d6 0x277415f80391162 0x8dc04c8097145a)))) (q (q (q (w 0x21d413888e90cd6 0x4e44648c25125a 0x7ac16e87488073 0x24b44a08b071772) (w 0x4e461288b11716 0x1f5450588b106ca 0x9c451689dd057e 0x16e09c88c9184a)) (q (w 0x2404241865b0005 0x3a407c80fb112e 0x247c612814515be 0x27e488805f0272) (w 0x96c2f285b90a35 0x7ac0fa8539027a 0x247c4a081bb0702 0x2844548872f0ec2))) (q (q (w 0x28b44ee82bf0fb2 0x3094496887504e2 0xcfc39081391192 0xddc5de405b80b6) (w 0x4e446489dd00be 0x13e4251886e80bf 0x1f34733840309c2 0xc541d2878d0a6e)) (q (w 0x17c0dd805b03d6 0x1f64508872f13fa 0x104c39387d5147e 0x277415f891f1012) (w 0x25c3478911145a 0x27c72686ed0132 0x23a433582370072 0x2324612892d04e2)))))) (q (q (q (q (q (w 0xe60f988750272 0x18202dca0d17b9 0xb044d6405f8a62 0x1866518bdb1906) (w 0x2b7c4d6834315a9 0x26b204fc3a7184a 0x41e1d38c250c5a 0x14ac09cc42316e5)) (q (w 0x7ae041855308ee 0x8442958bcd06b5 0x171c5ba85bf0846 0x36442ee89ca83e7) (w 0x2a5a0fdc7d90f02 0xdc438d41fd8026 0x99e3028c82841b 0x222137c7b51929))) (q (q (w 0x205a044c3610752 0x14d45254287827a 0x86c5b342a38a66 0xa3414a81648583) (w 0xb0451a8af5052e 0xe20b2c66b0fb2 0x1da410942958cb2 0x17e458842138f36)) (q (w 0x2b1425c42e98e0e 0xbfe33d888c85f3 0x2b543d5869f0be5 0x19ec53e43018fae) (w 0xb8c38187a90be6 0xa2c01c830105fe 0x180c0098e1b14aa 0x90c5f7833713ce)))) (q (q (q (w 0x8f41dc82fb038e 0xc06009838b0366 0x2062184c9a11235 0x2b144b343138cf6) (w 0x386c56f82ff0cf6 0xcdc18081350026 0xbec0e3824317de 0x4c0d9823d0772)) (q (w 0x185c6c941b38716 0xe2c00989e7047a 0x3a4c1cc8d928603 0x7041c5801317d6) (w 0xc865ab8192863f 0x1f0c199cecd0daa 0x286433b84e50c6e 0x40c5378ade86db))) (q (q (w 0x2fac2988693111a 0xdb414583570486 0xbec0ce838b003a 0x1d4a1b6c013066e) (w 0x1a4c44687f5012a 0x90c1458beb0a62 0xdb409a8c3114aa 0x4c17d819d003a)) (q (w 0x804199877286db 0xa2c5a581351432 0x17fc4f3853114de 0x741b686031622) (w 0xbec0ce80130366 0x38c471c4333866e 0x2540ca86cf0d2a 0xccc44c88010206))))) (q (q (q (q (w 0x4c00e82fb066e 0x15844904333833a 0x30021b6ca6f1002 0x1ee4190436f94de) (w 0x34dc09a801306de 0x352411e82491696 0x4c00e819d0666 0x2062124c1b30716)) (q (w 0xcce3a8888d15b2 0xcce19987511241 0x352413f8dad063d 0x6cc12483011696) (w 0xcec1748c26863f 0xc7c5a581c1038e 0x6cc124830106ae 0x34b20d9c0130716))) (q (q (w 0x9260d9838b0c2e 0x21cc113800d0565 0xe2c009862318d2 0x290a180c2490366) (w 0xc043668d510406 0xb1425942038366 0x38a101c3010406 0xb52065c4bb0196)) (q (w 0x362c6a840e38662 0x5f406580e30d9a 0xe2c180820306b2 0x19ec48340cb8366) (w 0x80e1c5887281c7 0x3411342d58366 0x319c63482d51a72 0x4c12480cb1622)))) (q (q (q (w 0xd62065c1b30716 0x1d4445142d598b2 0xa2c6f785310603 0x4c537838b05aa) (w 0x32c6b280131c36 0x386c5378990863f 0xcca1b7c0130196 0xa0402443338026)) (q (w 0x3204232823f05a2 0xf6c2248457089e 0xccc2988beb0bb2 0x24404a8d2d0ee2) (w 0x29bc6b2838b06de 0x32c0d9831f0d9a 0xb541458013003a 0x32c537838b1c36))) (q (q (w 0x19dc4c240498026 0x4cc78a811e8197 0x176477985091902 0x2b143be423f9a5a) (w 0x6442b186cf111a 0x47c01981f908ce 0xb56298813501d2 0x1da412f856f1589)) (q (w 0x64c36886cb1422 0x137c4ac81f90122 0x14c40bf82d50266 0x664527823f17d6) (w 0xa14102813504c6 0xd5c174828b1a4a 0x4c634824914de 0x1e840ce8d491e9e))))))))) (q (q (q (q (q (q (q (q (w 0x5fe024838b0366 0x2b143fa810308b9 0x3b542b44205911a 0x282211fcb57012a) (w 0x1b2c508825f0426 0x81411f81930da2 0x29bc6a482630026 0x31a4124817f07d2)) (q (w 0x3d3c09a8013003a 0x1e846a4838b033a 0x352461f81b30092 0x5fe02481b30f42) (w 0x25423785311409 0x58c29381030cf6 0xf1c44388d90fde 0x5fc1e48011002a))) (q (q (w 0x4c0cc801d026a 0x84a0b1c049033a 0x5fe33d895b12fa 0x1f9c0818a090e09) (w 0x40c0bf888c8427 0x98c00982130b56 0x29541458c310422 0x1e846a4819d02c6)) (q (w 0x4c00e81b30092 0x264409d8f608093 0x58e4c88ed315be 0x1fd20bfc67b0dad) (w 0x19ec48e41b38cf6 0x5f42be87928427 0x185c69b8e9308a6 0xe2c61883b318d2)))) (q (q (q (w 0x30940098a7b14de 0x24fc139823482fb 0x8440be4235812a 0x34534417f82fe) (w 0x291c1d98c691a72 0x8fe4c68c250026 0x263411f83b30561 0x29ec612801314de)) (q (w 0x7427d84d6847f 0x1e3c38582e301ee 0x36c53f85750b7e 0xc8c0be879513ca) (w 0x293c1e584530b8a 0xa2c30b8e931a6e 0xbfc10982c505f6 0xcdc18983350026))) (q (q (w 0x135a0becc2514de 0x1b3431389e70c7a 0xacc3288049174e 0x29bc19a817d0562) (w 0xee4162817f0026 0x5f653d823f184a 0x32ec15880db184d 0x4c5378a7b0716)) (q (w 0x36e0be82c7184a 0x2fba0bec6010071 0x256c3fe423f8bd6 0xfe433d8ac48493) (w 0x4c17f817f01e2 0x29bc19b8313184a 0x329a142cc250772 0x19ec45342b19882))))) (q (q (q (q (w 0xb1e33d883a858b 0x2ee409d80e30106 0xd442fa813508ee 0x263401c82c5052e) (w 0x4c1098a6f05fe 0x1ea45058a470c06 0x5fc131825d0de2 0x309406d82850562)) (q (w 0x3ac401c40e394f6 0x16c1a582970427 0x29bc17f82c5058e 0xd8406d817f0026) (w 0x38c53d839d0716 0x19ec710405b984a 0x5fe04a81b281c7 0x309413f828101c5))) (q (q (w 0x4d409d8a9a81c7 0xc4c16380f112ce 0xee40ce819b05f6 0x6ce612801305fe) (w 0xa5c18980f114c5 0xb14163819d0276 0x6cc1b0838b073a 0x15f45628a650072)) (q (w 0x38c00982ff01b6 0x29ec064805b02fe 0x16e33d8c2514de 0x1c62064c61f1e91) (w 0xe206dc34f17ee 0x17f401c40e39b12 0x6ce02d8c0082ff 0x312a12ec0910329)))) (q (q (q (w 0x16c335427f80b6 0xa1602d89908503 0xac64668267118d 0x2a1a162c05b0755) (w 0x2eb445642c780b6 0xba6638864685ab 0x13d428c8aef0ea1 0x122c01c42ff80b6)) (q (w 0xa9615280388627 0x189218fc5fb0071 0x274c01c43238bd6 0xd2e02d83b08667) (w 0x125a159c5eb0565 0x16c4c243578bd6 0xdfe02d856e86df 0x18da1c0c6170071))) (q (q (w 0x16c31c439980b6 0xeae02d8632873f 0xe21d6c05b0c69 0x122401c43af890e) (w 0xf462f584948763 0xe21fac5eb0931 0x17e401c43f98922 0x10f602d85e68813)) (q (w 0x194a224c05b0bc9 0x16c2b8444d80b6 0x114602d8654889f 0xe222bc6190071) (w 0x16c2f442ad855a 0x120658e803888bb 0x2ba2243c5eb15fd 0x16c55a44898bd6)))))) (q (q (q (q (q (w 0x124602d87508917 0xe224acb550071 0x16c56a4497978e 0x12c602d89988933) (w 0x1f1a259c05b0eb9 0x17ac60b44b980b6 0x12f62f58c1a8977 0x2022261cc210071)) (q (w 0x16c4d244ed80b6 0x13e602d87d689df 0x1cba27fc05b0fa9 0x16c3ec451380b6) (w 0x14b602d8adc8a37 0xe22a0cb530071 0x16c56f45479726 0x158602d8cb28a9f))) (q (q (w 0x30f22b1c94d0071 0x216401c45678bd6 0x15b62f58c9c8ad3 0xe22b7c5eb1699) (w 0x17ac5be457199a6 0x15ee02d8ac08aeb 0x1e0a2c4c69d0071 0x19a401c45a78bd6)) (q (w 0x16ce02d899c8b57 0xe21eac5eb07a9 0x17ac16945b99a46 0x16ee2f58bd085a7) (w 0x21ea2e7c05b134d 0x16c59045d18bd6 0x176e4ed80388ba7 0x34c22f2ca650071)))) (q (q (q (w 0x376c01c45e78bd6 0x17b66ec80388bd3 0x1f6a217c42f0071 0x34dc01c45f980b6) (w 0x17f672b80388bf7 0x33222ffc05b12d1 0x17ac6f846018bd6 0xa4e14980388c2f)) (q (w 0x1c4a30cce0b0071 0x38cc01c461f80b6 0x188e02d8b048c43 0xe2312c05b1351) (w 0x39c401c46279d26 0x18ce74380388c63 0x6e231ac05b1d49 0x16c4e541b980b6))) (q (q (w 0x18e602d8b6c8c6f 0x28ca31dc05b1e01 0x16c5b8464180b6 0x194e02d8b768c93) (w 0x31a232ac05b16f1 0x16c7a246598bd6 0x19a602d8b848cbb 0x1c3a335c05b170d)) (q (w 0x16c4ca466d8bd6 0x19ce02d89768cdf 0xa0a9c5eb02a5 0x31e401c400380b6) (w 0x19de02d8b8a8ceb 0xf8a155c05b0555 0x17ac24143e38bd6 0x19ee2f586b68907))))) (q (q (q (q (w 0x1e42192c3250071 0x16c4d1468380b6 0x1a764aa80388d27 0xe2350c9af0071) (w 0x16c54f45ad8b5a 0x14162f585048d53 0x8da35bca2f0071 0x17ac623423780b6)) (q (w 0x1b4602d8c3a8d83 0xe236bc05b17f5 0xf2c01c46db94fe 0x1b7653580388797) (w 0x85a378c05b1069 0x16c5e2421780b6 0x9d602d82748df3 0x126a380c05b1479))) (q (q (w 0x17ac64b449b80b6 0x80602d82008e0b 0x23d2387c05b19e1 0x16c30d471380b6) (w 0xd601a80388c37 0x67a38ac5eb1981 0x17ac039419f80b6 0x6c62f581b080e7)) (q (w 0x1f4238cc5eb1871 0xe2391c05b0bd6 0x16c4dc46798cf2 0x1cd652980388e5f) (w 0x173239dc5eb18b5 0x17ac15a45cd80b6 0x1d0665b8038856b 0x26f23a7c5eb1375)))) (q (q (q (w 0x16c609475180b6 0x1d6602d89ac8ea7 0x21ba164c05b0591 0x16c28c475d80b6) (w 0x1d9602d88a28a33 0xe23b7c05b16dd 0x16c47b420b8416 0x123e24780388eef)) (q (w 0x27ba1c4c05b0711 0x16c0ff477d80b6 0x69602d81a483ff 0x27e23c1ca410071) (w 0x16c526478780b6 0xdce02d83728f13 0x6fa0dec05b0379 0x93401c41bf8bd6))) (q (q (w 0x102e2058038849b 0x280a0c7c05b031d 0x16c037478d80b6 0x19462f5865080df) (w 0x2ba03dc07b0071 0xe2057c05b0bd6 0x16c0354037806e 0x18602d806080d7)) (q (w 0xb020fdc05b03f5 0x16c0b242c180b6 0xc0602d830082cb 0xe202dc05b02c5) (w 0x3bac3f540398192 0xd24116861c8193 0xbf416d868906ca 0x58e34d87310606))))))) (q (q (q (q (q (q (w 0x144a054c0a9117d 0x17e4491434993ea 0x1e3e27687c88bd7 0x13423c8c6050759) (w 0x15dc73744d18c4a 0x139448947938a36 0xb0c3974795920e 0xa0434d82910eb6)) (q (w 0x248429188468eb7 0x1e662ce8d908a47 0x1d7e21e875f0891 0x220232bc1c30cad) (w 0x1e7e45788ad1e76 0x12420bac46b02e9 0x3cec44147ad8a62 0x1f0e3d9849e8f7b))) (q (q (w 0x1ef646287bd118d 0x226a3e3c2970591 0x137c41687cb88be 0x137c3d647d1911a) (w 0x117c44647ad911a 0x2faa3eac82d09be 0x2f9a3ebc38b17ca 0x13ec63386670566)) (q (w 0x27723ecc891110e 0x1f5c44187d906c2 0x13ec63386670566 0x1242333c891110e) (w 0x137c333888b0a72 0x1f2c416888d0f5a 0x1f2e41684df111a 0x8e23ebc4df0921)))) (q (q (q (w 0x8e644c882d09be 0x2c4424482cb10ed 0x8e611c889b0716 0x27743cd86030111) (w 0x226c39584ed1356 0x223411c88830faa 0x1eb43e588991126 0xf6c05a408989be)) (q (w 0x16f410f8436816b 0x2bd4449869f0f26 0x223c52587470a36 0x137c2d98239910a) (w 0x2e5a165c89507f6 0x2d416583e7096a 0x150c29f856f0b8a 0x124444d85310a72))) (q (q (w 0x137c443889108be 0x223409080891102 0x11dc64a4121905a 0x10ac3d985270d3e) (w 0x14fc445846b07a6 0x16cc3d585310a72 0x223c27c845f0922 0x20b444684df110a)) (q (w 0x48427d84350c56 0x832090c891110e 0x11ac11c420d8a8a 0x15bc2e288950b66) (w 0x1eb41bf85390a7e 0x13b43b4820d1136 0x140428184351132 0x220444681211016))))) (q (q (q (q (w 0x137c44388910112 0x79c0294089905a 0x18f465f8d81041e 0x17644c084bb15f2) (w 0x12d41f3841b1662 0x14e4438891172e 0x315409d8e1b0a9d 0x159c02981c70646)) (q (w 0x1f9c3828b97096a 0x14c44438891138a 0x137c41685391116 0x14e04480491102) (w 0x198c090c3610c49 0x108c2de85c50bbe 0x303c1ee85670d3e 0x225438288871122))) (q (q (w 0x18920f3c51b15ea 0xc440ba869106ee 0x79c44c84c9062a 0x14c441846b1dea) (w 0x2214425888f06de 0x14fc298808909be 0x14e41685391116 0x14c044c4ed0ed1)) (q (w 0x14e3e8888d0fae 0x79e6308a2309f1 0x137c44c86f3158d 0x1a043078894841b) (w 0x2f6424883fd0546 0x212c44781991106 0x223402984df110a 0x144c3b084ed0ed2)))) (q (q (q (w 0x64c0338c1e841f 0xff415186810292 0x3ec0808b470922 0x144c3b0869903ce) (w 0x1d5c10784b68473 0x79c289810101f6 0x222c26f801d08f6 0xd945f086d0841f)) (q (w 0x1824083862d0e7e 0x223c0d241078c0e 0xb2e3f388851096 0x1244235862f0ac1) (w 0x13b43e485f909fa 0x10140fa8f188647 0x1124191843d03eb 0x1e6c31286d10826))) (q (q (w 0x1e0428d432389da 0x106e18382c486ef 0x244a21bc0950c81 0x1d6444e44b58a46) (w 0x2f415e868a8977 0x222a291c2e105ca 0x1882293c8810ede 0x162414a832501a6)) (q (w 0xd6c30c8a68864b 0x4c417d86f31a92 0x22643ba8497111a 0x221c26f850109f6) (w 0x224419285ed0c06 0x14c4596857d092a 0xf9c2b883130a52 0xc4c4438495165a)))))) (q (q (q (q (q (w 0x1b3a098c8910afa 0x226444981911a3e 0x137c07486030db6 0x14a409a85ed0ac6) (w 0xc9a2b3c31309ba 0x4d42b3889b1316 0x3a46a98529105a 0x223426f831309ba)) (q (w 0x159e44883250ac6 0x1b2c0c880e91669 0x17a426f837f0ed2 0x4c409a815f0b72) (w 0x14c444883250626 0xfdc2dc4131911a 0x4c4294856702be 0x15f41898891064a))) (q (q (w 0x171c3c988928263 0x159e44d88951c3a 0x10ac02985511bbe 0x16f410f84268aa3) (w 0x2204449869f0f26 0x14c1f384ab1aa6 0x221c44a85c70a1e 0x13fc57e85311122)) (q (w 0x14f42358a4b0e8e 0x137c2d98491087e 0x87e442888f111a 0x1a7c3c98bf30b79) (w 0x1d1c2e388951126 0x221444783fb1496 0x16cc21f821f112a 0x124429e84ff15fa)))) (q (q (q (w 0x137c44687c51116 0x11e425285d2843f 0x1ce423d826e88f3 0x11ac34f84790a92) (w 0x14c0b58885111e 0x137c2d98491087e 0x18ac27c87ab111a 0x224444384fb003a)) (q (w 0x1014639421f843e 0x21ac2e6829c84df 0x17cc1d582b908fa 0x373456386ff0ba6) (w 0x11e413785490e72 0x212c44788930d3e 0x10fc029816b110a 0x223426f85b30922))) (q (q (w 0x13e43d5877f12ea 0x225444c84ff147e 0xfbe23d83ee853b 0x66c23ec46f0fcd) (w 0x22342d980530957 0x8e425b453d89be 0x10140838a82896f 0x19bc27781f10466)) (q (w 0x202c37986931aaa 0x220c25b801d0a02 0x288c39388990a7a 0x16cc10f87c50a6a) (w 0x222c24884f909da 0x2214425888f09be 0x14c0b58891110e 0x10142a44107911a))))) (q (q (q (q (w 0x834379848b0cde 0x14c0b58885111e 0x16cc21f84f912ea 0x226426f888d0922) (w 0x224444385010956 0x87c083850f00a6 0x83626f888d0b66 0x143c106829d0039)) (q (w 0x83a083c21f020e 0x155c1c9866307c6 0xf841ed850b00a6 0xb0c30a420d820e) (w 0xa6c0a685f50c3e 0x1a0404b89c8829b 0x1ce452587b5029a 0x1594299802907fa))) (q (q (w 0x16cc24881e708f6 0x1a6427c87ab1446 0x6c444540298a26 0x18ac10688810052) (w 0x223c26f801d0a12 0x10d444688851096 0x17c2014c1071136 0x1524252849d0d3e)) (q (w 0x10d40b58885111e 0x1244287810700a6 0x13e43d584df111a 0x223426f85b308d6) (w 0x2d40cb8052829b 0x2d62d9847d020e 0x331a0d8c88d09be 0x11b429987ab0a22)))) (q (q (q (w 0x16cc24884f90e02 0x2254442888f0d3e 0x83631584351c3a 0x225470e869f0e01) (w 0x38743c9420f8846 0x116444985c5112a 0x1f9c0468467041e 0x222c0d884df041a)) (q (w 0x226c0298557029a 0x137c2d9888d020e 0x14442de408d911a 0x124427f8afd0ba6) (w 0x171430186671116 0x2234601869f112a 0xe4c331802909be 0x226c0298557011a))) (q (q (w 0x223426f80b5020e 0x192c2a881068053 0x137c01487c51116 0x18f42444029911a) (w 0x2363d584f880a7 0x144a05ac6c91241 0xac4465410798fa 0x266c59188cc829b)) (q (w 0x8363c78b128363 0x67a107c5c70f25 0x27745fe421f85f6 0xa760e481c50396) (w 0x72c39a8eb91dcd 0x7143128bfc8563 0x3121f1c1c90396 0x5d42fc40c5860e)))))))) (q (q (q (q (q (q (w 0x116608a848282eb 0x9c41f18361149d 0x7240e581c517fa 0xda413883e288db) (w 0x7145fe846d10fe 0xf8e45581c90396 0x3ca4236cbc10775 0x124426f86451266)) (q (w 0xbec48c858b0b1e 0x72c0e28bfd19a2 0x7d4224447d8392 0x21a42bf864f0f1a) (w 0x2774138891911b6 0x72c0e28bfd19a2 0x11f4276879b0392 0x7d4332893683eb))) (q (q (w 0x27741b0847d0a62 0x7145fe858d0b1e 0x10f20fac1c90396 0x1c3a23ec46f04fa) (w 0x7d442f84e701e6 0x242c2a2883f02b6 0x2464510887f0a6e 0x7240e283e30a62)) (q (w 0x65c40e40f38396 0x193c23e87f901e6 0x20fc276879b053a 0x14c4510887f0a8a) (w 0x72c0e4891917fa 0x394c05140f3838a 0x7240e281cb09be 0x3cc48c849103ea)))) (q (q (q (w 0x187c09d883e8147 0x293c14b8361073a 0x1b3445588910562 0x72c0e480a30026) (w 0x9a429140f3838a 0x277c0ec862f0e3a 0x24ac17785c71856 0x137c7298933124e)) (q (w 0x2244434857f0922 0x714079887f0026 0x28c19f81cb0392 0x1c2c27687c90f36) (w 0x21fc29b81f58502 0x72c0e481c501e6 0xe760cc80a2853b 0x126417d830d0f61))) (q (q (w 0xa2c1ce881d0e5a 0x7d42a2883f0452 0x4c448829d1216 0x714079887f0146) (w 0x249a0fac1cb0392 0x2d6c57a82b10282 0x7d407988ab10fe 0x72c05180130392)) (q (w 0x10da051c92b038a 0x28c48c40f384e6 0xd433d83f48147 0x26c4d984648283) (w 0x22fc1388982838b 0x2e5c0018923123a 0x11cc25784ad0e2e 0x119423389b308e2))))) (q (q (q (q (w 0x28c5e080130792 0x72626780e904fe 0x72e04880e90509 0x5c77682fb0ca9) (w 0xa120fac01310aa 0xc46b3427f812a 0x37d43238bbf05e6 0x1f7c18b88010c86)) (q (w 0x3a436882fb04fe 0x4c4a98111099e 0xac613f87ea853b 0x7240e58465053a) (w 0xac20e4c01301d2 0x52c28e41cb8026 0x1fcc3f48169053b 0xac4090835a8563))) (q (q (w 0x1fc03e81cb04fe 0xf244a981f50862 0x486211801308ee 0x25aa0e5c3170eb1) (w 0x3a409041f5853a 0x7242678bc101aa 0x35466888548243 0xbec2678bc10026)) (q (w 0x2a2c2e38f2e853b 0x6241b08aa3089a 0x6443068e110ab2 0x1c9c39486cb147e) (w 0x33c2eb860300de 0x1be1d785e502fe 0x1bc2b6873b0e2d 0xbec5da832b001e)))) (q (q (q (w 0x3e051857d06be 0x15c655856d0bb5 0xa0c0588209067a 0x2272037cb390bb2) (w 0x11dc00788bd03ea 0x15f4037835f0026 0x108c5e0801308b6 0x1d4218842d0136)) (q (w 0x334444e400f80fa 0x354074800e80df 0xbac1768111099e 0x1fc0e4829d0242) (w 0x15ca007c1c9053a 0x22fc48d88191492 0x12b40018b971242 0x4c25e873b0e2a))) (q (q (w 0xc5c66840cf9782 0xc49088bf1032 0x10240c241218026 0x4840bfc6430c8e) (w 0xf2406783af07ce 0x10b421880a31782 0x72408884cf01aa 0x2f040078eed001e)) (q (w 0x3e06a83c9099e 0xf240868ce31dd9 0x359426340cf81aa 0xbc37184f91446) (w 0x3a406781190012 0x3c06a803d08ee 0x4660d98168819f 0x504090c349032e)))))) (q (q (q (q (w 0x3c0678be301d2 0x28c0e2416981aa 0x716218805b030b 0x1400980030151) (w 0x141c196817e8393 0x13dc29585530392 0x3a41d881c502b2 0x3540a08be30792)) (q (w 0x33c0b48431001e 0x30442a7417f8146 0xf440e4c4ad038b 0x5a421880e902fe) (w 0x3e00780d5019e 0x1b8c1f48477020d 0x3540748141019f 0x27ea0a0c00f09a6))) (q (q (w 0x5041f48477020e 0x35400784d30076 0x3cec3fe400f81d2 0xaca0a0c7e70ff6) (w 0x1c645868227038e 0x5fe5d787fc82d3 0x65404a89831005 0x8d611a88028507)) (q (w 0x24e20d9c1b30505 0x6cc44a87fd01e6 0x2b8c4a541b392a6 0x6c44cd889c8507) (w 0x38c42728ac48363 0x31c12580b0853b 0x31e1af835b01be 0x31c1eb84e50151)))) (q (q (w 0x5ec5658846818f 0x1dc44b18b0d09ca 0x9040638b970c06 0x1a6c34c84ed0f76) (w 0x144c3ab84c70502 0x2332063c01d08ee 0x27742b588c705de 0x6c4276879b0bc6)) (q (w 0x166c1098b0d0d4a 0x191c30184870812 0x1d5c26380c70c86 0x10ac27685130f36) (w 0x11dc23285250a3e 0x63c005003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136351723864161),(4,16711606407),(7,14161469591),(9,1581239),(11,657604719695413264),(14,14362787926),(20,119309226369078),(23,117660295028871),(24,1121499123901980838),(26,12550856818),(27,986406525491798130),(28,139101174407282),(30,963870935370252352),(32,8560262142083443400839),(33,702640713217220636),(36,139102583791803),(37,118211594346631),(39,269898132162440588308129267722),(41,1103501218133999731),(42,75264635254997320633229446),(45,102265051545622),(47,9334597487985141751864),(48,1012672735015357649503190843426),(53,2398346977998698528794),(55,105565598990392),(57,864754907847589938),(61,76171477238713925323776114),(65,1139531116342124698),(68,353),(70,371),(71,117657945587801),(79,292766415130648598),(80,138548934565905),(81,229),(84,138551351525472),(85,139101174407347),(86,203417369329699),(87,8043744249685446623254),(90,1135043460169924701),(91,10552798666439797186579),(97,2028471242300489109506482273075206),(98,544988887064780855),(99,10998806476697860097675633092256943118093461248936927294447638),(100,9150449851753615007760),(101,1585333595798175824),(103,963886332090204182),(104,544992186270933048),(109,270248416054034454),(110,2312442300355490579888528234397719),(111,9298023808193931911324),(113,9298276030114096889970),(115,34714767393886764328908164866588571771221077073954),(121,6912663569),(126,11437373171306787553299),(131,47834259308566),(132,282280555275775397087943393303),(137,1116978477884399644),(140,119859250855958),(141,117659959230615),(142,1026919683100868776),(144,119859250929686),(149,76171514141193877023252652),(152,986406528108871734),(156,7505387883296789250697935456788507),(160,13208688491080775958544),(166,9298276011418036207676),(167,122407096840672632358789126),(168,1825580289944514897476308764278790),(169,864754355071877158),(170,1441218405574451217),(174,1139531114798833811),(177,71952335094392443547660377490425331735),(178,37782879916585186134253602),(179,120409610993820),(180,6899902023371748098163),(185,2312442301262406305528384630046738),(186,2028481148541181607582222806032418),(187,9298140903428007329856),(188,74960522101592658541912216),(189,1117010367815032890),(190,124258908258418),(191,157239827316758),(192,9298023784551680098363),(193,138550948364331),(194,7822329323242250182795),(195,1012665177679282912195445588002),(198,1116979029519302672),(199,15975330764083454820369),(200,19193348118),(201,19193348110),(202,19193315342),(207,828762940777127962),(210,450396250983120913),(211,80273610948643),(216,1135012671697158205),(217,9298023804343291609110),(218,873796743799586950),(219,124804368777350),(220,13578425000093626638381),(221,14905419600110310195234),(222,468427693735149616),(223,1666451723256750181),(226,120960977551382),(228,986405430544121878),(229,66524816048153),(230,9150422798818158846007),(237,102816619348115),(239,10847144912192706764806),(240,20771641892936388288001621821544005666),(241,12416630951),(242,11275657350),(243,517963990832963606),(245,503678055741790088286143465109240276279323),(246,1188999232510689289),(249,940943845724080294949532033122),(250,409872651033993238),(252,995409880146993294),(253,4243242088143364898854),(254,9335169528157993132184),(255,4362412057),(256,1585333595798208599),(257,1139516821147631788),(258,100065222590551),(259,19194372122),(261,1139547609419292786),(262,68726658138172),(263,563013182521401386),(267,17780452848009836217045239751548026898),(271,824191721117523994),(272,10994736881380184383498),(274,12483657899),(275,11544125578),(276,986394433817034909),(277,544965794837250073),(280,901317066687058527838989058091),(282,1134986279256514582),(283,130869909619371662828126222),(284,20106906160968600185674331473817649186),(287,9335169523759611019379),(288,7674615729923577430152),(290,8412701700842472407194),(291,106113140604944),(292,166035920338986),(294,1139547609688113266),(295,8744666513181148037259),(296,9777071615334374522886),(302,19194306582),(307,563016481593188412),(311,13208332681419567013961),(314,960738189015586725194300145681),(316,5111783783176637426540236437143702),(319,180241),(320,432),(321,1135043459901522009),(322,180238),(323,981868283596857368),(324,130873119749151757940604950),(329,8338874179505261527154),(330,1017933926738837618),(334,1116992769119412263),(335,11289920813158069854226),(336,11289920815357093109778),(337,117269494288334069109948482),(338,100617462112370),(339,106112603701272),(340,9335038907827223019674),(341,66196141802114400809312278),(342,102816350888050),(343,837769598330101906),(345,819754100241612915),(346,626466576804567740067834151027),(352,309517352276665844811805638690),(354,175926223011896),(355,6979977264),(356,58827831918618),(357,100065222336566),(358,13208413755560050876471),(360,117661167575174),(361,134705007009907),(362,13208706492833760591930),(372,108208048306936699987476518),(375,68727262240860),(376,9298023790046486437952),(380,100065222590486),(383,9334899244553942261785),(384,9150404799261177479218),(388,9664512081),(389,11437526317883373985814),(393,120410953375858),(396,76472970648196653763477643),(397,2312442299146564760276648040136722),(398,2028404386284037923462673126735878),(399,134155586912370),(400,1288129558650208282),(401,2535583483430102784991265139589154),(402,68917110632761708053446770),(403,1585335794821431325),(404,757653760826863226768471777298),(407,18942837722587165978532398015749111814),(409,7158178972145177116786),(421,175926222979120),(427,981901281160478835),(437,7895909108658951888924),(438,12987624799772003237975),(439,193520556769360),(441,9664208952),(443,359),(447,193520556802136),(448,139104933027954),(451,118210050842771),(452,3283880773225885605902),(455,1441220604597854264),(458,76473561092630749182853276),(459,21475369020),(460,1693419988130136120),(461,193520556802065),(463,1693419987324829752),(464,76473560966526660678877340),(465,1135043455740772441),(466,1585335794821455960),(469,1693419988130267224),(470,1693419988130267192),(471,118211795902578),(472,120410819158130),(473,139104932561077),(475,824242854582894678),(477,100614307520609),(485,16376160370),(489,14794739153262386675778),(490,9298280528218313785459),(491,11585690321747621150840),(492,118210990121095),(495,66527366414392),(498,4612231017211466883163),(502,1468220762355195910),(503,846849518568709254457613541448),(506,981902380672106611),(508,120410684416114),(516,134704335839346),(517,968391028141899890),(519,118211527385238),(520,9150553451042148909206),(521,226505905512496),(525,1441218405574606903),(526,1116958686003912803),(527,869297544769151130),(531,1486237360156401674),(532,32039338462675541940101126),(535,76472970792321186748522610),(537,119860459298954),(540,1630361895557636173),(542,202317387923504),(544,76472970792329436978536602),(545,563008783467946044),(546,282270278373146871828672757766),(548,202317388120112),(550,1711436585663037500),(551,193520556802128),(552,1711436585662906428),(555,136905641074802),(556,981902928548782195),(558,202317119488048),(559,68725987016733),(560,66527366348848),(566,972895729293926497),(570,14295900304),(572,517967839459205205),(576,986406529451376754),(579,1103499570611110003),(581,13872496542212319518776),(583,1017931725836279922),(584,6510313560),(585,981902380739747986),(586,1017933926604423282),(587,9298276030116244635762),(588,30790016974870),(589,30226724568579882954801181),(591,921139219441970303187357696050),(595,16617236399593237087901235419493253126),(600,436897547735482390),(601,3579082731499056414746),(602,104581233963596472277155899),(604,48384350666807),(605,864793387063525432),(606,8043753311868605218931),(608,12281708608),(609,1139534964968824946),(610,1540279456911474758),(611,1540279456911474710),(612,544988887131889720),(613,26297162157928486757777430),(616,614076294640189541512693284886),(620,968389381894357081),(624,123314123386405015691821122),(628,1540297598853333017),(630,413),(631,66528238829624),(635,1026941124986773643),(636,420),(637,9187505488733838868674),(638,563013732344275036),(639,416),(640,8412692696941886718105),(642,9298280530967361290355),(646,1819518574713471015),(649,428),(651,1558296054712647754),(652,544999332492271641),(653,424),(654,1292583126337929242),(659,981886985562406926),(662,32438948806682),(672,124259646742642),(675,124259109585010),(676,2515266406971510306941989988876316),(679,213014),(682,2515308503280075520234416035397666),(687,299616249814161661052334653469),(688,517249969341432039186687935647780430217282),(689,986407080079966322),(690,12618090910408166268998),(691,1135009372893503542),(692,9003029041347177382002),(694,981903480452620403),(696,986407080079990898),(698,1121516168412733555),(700,194620672491619),(701,292766964349485070),(702,227),(723,6863013036624933077107),(725,1017933926738862194),(726,1042382087290659613793833115686),(727,136355079970966),(728,1288082823701569558),(729,6510280784),(730,14497112150),(732,559615093345517799776568885302),(733,121510196109427),(742,14020088509751536082989),(743,517972787932479526),(744,9298280510623979987059),(745,63779392733266),(754,1139547610090455154),(755,9297807598024261525520),(757,138546787352656),(758,1099002568590942322),(764,6510313552),(765,1139547610761625714),(766,138555109695602),(767,4464580488031405129753),(768,9335169497370795016307),(775,1558304301049856011),(776,13724918087124272185396),(777,13724936101522781667380),(779,76473708626048742719709299),(780,986406527370879090),(781,563003285842878523),(782,175926223011888),(783,32989308665882),(784,8412701704137785655410),(785,58827899101234),(786,4362567728),(787,1139547609687883890),(788,1135043461982617780),(792,626472923923262529070790058098),(793,8338910223695174844530),(794,931043344219167655751412285492),(795,3221569574),(796,436899747497435195),(797,206716307021912),(799,1134992874849968189),(800,56628540211214),(804,53332421484570),(808,950359589014364275),(809,32989308600346),(811,139104932520117),(812,6936818044912748806259),(813,136903627563161),(814,13873068538399537184824),(815,1139544861982433421),(820,517946946456313882),(821,307045703955139225257006268482),(822,6863017558368784285811),(823,66527433523256),(824,102262299713594),(825,4362534929),(826,1017933924591100018),(827,6107389974),(828,9187464955233519591538),(829,986405978688807027),(830,1134993428028817424),(831,130306759286922),(832,14351864145614343323654),(833,56628540162062),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,3449143),(843,105560834596928),(844,3514655),(845,3547451),(846,68312278770055771986509938),(847,100063276458038),(848,990912328974811250),(849,2203913),(851,3350797),(852,50583642456090),(853,3514641),(854,3547409),(855,2028399433919380983149711151349784),(858,118477903405421912725274630),(859,7158178958401281769586),(861,3449113),(862,3514649),(863,3547417),(864,108205575988324929412849734),(865,68457777383735339923533166142359355421),(866,19194372110),(867,21475369016),(869,3383583),(872,4362534960),(873,1121530462063755417),(874,3547423),(875,15975704609032015052814),(876,14794739135668052885538),(877,1139547610090717298),(878,1139547610493419634),(879,3187015),(880,120960977158283),(881,14362820694),(882,94907539848284712645083162),(884,3186987),(885,8006855301971831169081),(887,1139532216458018960),(888,1441187618846343197),(889,1116998272919207993),(890,120960977617035),(892,50031738937369),(893,3186995),(894,1338782651207984607975840436797446),(896,58830449360938),(899,121510397894811),(901,3547447),(902,138555109113961),(903,8080367511959618904086),(904,136903694032953),(905,48384350666774),(907,136905573990600),(908,6899902032168378056819),(909,563016481593065532),(910,1657391190574424112),(911,2515266397298923014271456770277404),(913,63228898705446),(914,80273610948709),(919,63779392602162),(920,3547457),(921,1585335794821455889),(923,3318099),(924,14942313105852063088706),(925,1103501769634365555),(926,80273610948710),(927,15052993570294320398402),(928,1121520566325100658),(930,1837515931799576582),(932,282280554095039643588122443799),(935,8080637785666051260531),(936,108210003598713586719318058),(937,9664208956),(938,68723839295536),(939,3514711),(940,4362567736),(941,517972786523103285),(942,1711436585663029340),(943,7464223872398003729398358012690466),(944,3514715),(945,916177787583101432530488442964),(946,1116992773347344434),(947,80273610948714),(949,30225580726326077035995175),(950,2892057),(951,6107389966),(955,981886985563209824),(957,4464598511228893577264),(958,11807033205447031865392),(959,3449191),(960,3481959),(961,5132066192780362879432480383238258),(963,58827899101210),(964,79171683098716),(965,255045873673483131460744527882),(968,13872514559911175979064),(969,517973337956999210),(970,1117012560395837527),(972,13208413755560050876454),(975,13208706526370006368314),(976,9334921798841869369497),(979,9335151499467107565724),(980,3416435),(981,3449203),(983,1360189351711260686),(988,157236001693722),(990,13208733547967770591296),(991,9298140877039728304209),(993,990463861641951598581708652594),(994,68725987041368),(995,517972784979566618),(998,68725987041360),(999,11031603344631304355874),(1001,981884784526180375),(1006,68725987049560),(1010,1657384043413250121),(1045,114362498007115),(1051,68725986951197),(1062,819735405792378934),(1064,837749804301860922),(1066,864771402066083904),(1073,981864992377716826),(1092,35738087718941),(1135,76472601740338977031028882),(1137,14161502355),(1139,114362766442567),(1145,1134987379708313724),(1154,68723839295505),(1191,9664462897),(1192,282270278373169389826809610246),(1193,12886081585),(1195,196819561537571),(1196,1026942225639678146),(1197,20267221009),(1198,30226318708690562383929350),(1199,51509897194785923004818461721001803782),(1200,981847947531182163),(1202,136349643227225),(1203,252231818252861462),(1206,86447346669393527331102742),(1207,9150449853955188408377),(1210,3449209),(1212,102261024579611),(1213,66524816007216),(1214,3383599),(1215,11806479223652350386231),(1217,68726658039856),(1220,119859250511899),(1223,114857251004273410274320444),(1225,792356586586802898517442912311),(1227,9664512049),(1231,3383611),(1232,79171683098705),(1237,66528238952536),(1240,26391097851918),(1241,1026937277300359313),(1242,105563586420875),(1243,1360143716006101034),(1247,100062403944471),(1248,8043483056850581823504),(1249,108205613165563492789141574),(1250,193520556769297),(1256,15200662105623265550384),(1258,282280554095039643588122443794),(1259,11437526296992653131814),(1260,11437499272096421175334),(1262,532540),(1265,1288082823433101326),(1267,139104596893867),(1268,175926222970905),(1269,3408064),(1270,86447346507247450219020379),(1272,26390829383697),(1273,1121523864993988761),(1275,7084400972809869197339),(1278,3514721),(1279,981886985562406939),(1283,1612345298024603689),(1284,100065222123536),(1285,3416379),(1287,139102919434394),(1288,3481903),(1289,1396217593001721878),(1290,14765744323),(1291,29922832695026112912244742),(1294,11142315362309506523184),(1295,136128400686889749762659555718424179056646),(1297,3449175),(1299,14905446625006609326090),(1301,100617260548230),(1304,972895727079022663),(1306,3547439),(1307,52174511276858908223245567086349860904),(1308,9335079443522806939842),(1309,1117010367546597430),(1311,3416445),(1314,1116998272918749241),(1316,16912326752),(1317,14315123807345938333762),(1320,66526963753040),(1322,1139516821147631770),(1326,1135007167763120182),(1328,14430003350),(1332,11879669898),(1337,837755299443515453),(1338,1134992875118403645),(1339,1612355193964904486),(1340,111060204527687),(1342,7718330464),(1344,116560246309013),(1346,119857237196827),(1352,3481969),(1353,138553096110173),(1354,1139513522008572042),(1358,166030618214438),(1362,119858981978151),(1369,264949393987766173110248816646),(1371,13872496542762679066649),(1373,252231819058135054),(1374,1116998267818156087),(1378,12214599719),(1380,9298145413631751454874),(1381,157234122432534),(1382,1116994970223206443),(1383,10552672637125198479484),(1384,1612345298024710199),(1392,128107467563142),(1394,76472970792326687528386754),(1395,119311374540934),(1397,562985691509047338),(1400,990912328639144083),(1402,3481963),(1405,11585073225236054728730),(1406,3416427),(1412,14698438810),(1413,9335079443521531822237),(1414,102816283836554),(1416,1139544860908855483),(1417,1711436585058926652),(1418,1486308278656393226),(1420,118761685852310),(1421,68726658236496),(1423,1657393389530382384),(1426,8412710711340798935190),(1428,70125667395848190443806784),(1429,118211594494102),(1430,120410617782426),(1433,157233853972505),(1434,118211594076295),(1437,864793390217691179),(1439,1000285777286429109445917474850),(1443,66526963761232),(1445,869297544030929050),(1451,100065222246415),(1452,8154384215269987958920),(1454,68726658187306),(1458,8389140539),(1465,7505387856700126030729720984199195),(1466,1630371791766306890),(1469,130869503854043088608698382),(1471,8120705079),(1473,252231819058159630),(1479,1288079527045947421),(1483,139104597278924),(1485,94909974863554933334474802),(1488,1121530461929758904),(1492,123623216985055448723996682),(1493,2515308503280075497729613917339700),(1494,1612355193965133894),(1496,123314123386405014953541657),(1497,1396163716999209010),(1500,1414189112973811762),(1504,118761685704839),(1508,1121530461929537689),(1509,986403780672577675),(1511,869297544366366874),(1514,128107534418070),(1515,9664208945),(1517,123617277192009961460531234),(1518,157234122432526),(1519,68916852234211894783967389),(1525,1139540462862344379),(1526,1360118426768850985),(1528,1139531665762771132),(1530,50180425894265383714990096123265630242),(1539,53332421566489),(1542,252561531298705554139634548742),(1543,76473745596115677668245698),(1550,15827824379233628250182),(1551,12765664862997775466522),(1553,972895730301067417),(1556,1378133375638200343),(1557,14020088512500852416604),(1560,1139516821147566234),(1561,1414190210337841178),(1562,111833608276130740463616023),(1569,19193348113),(1570,118761684885527),(1574,8412710713539151020189),(1576,995415378779332754),(1578,9187505488733100589209),(1579,139104596877450),(1583,120410617364619),(1585,1139540462862344349),(1595,1121523865061097589),(1597,20871069718),(1599,65289410679054060817121415),(1601,68727262240828),(1602,1441220608355999797),(1606,3506368),(1609,139104932790485),(1612,1288079524898250777),(1618,13208413748962376736809),(1620,157236001693710),(1622,297140974714950986839901093940),(1626,869297543829495962),(1638,11437233557518913028111),(1639,28723388481),(1640,532536),(1642,114362766901263),(1643,9150566928848098377817),(1648,8117553796211801292946),(1652,968375087236694151),(1657,1657393389530382401),(1658,2150183023526277184971203076702218),(1659,57128644878783260614418486),(1668,14020966716625669070901),(1669,14315123796898967068706),(1670,14942272563556993163270),(1671,14905419607257672720418),(1672,102816485294234),(1673,75264044968212307621019794),(1677,981904030141407378),(1678,120960977551507),(1680,819735406262214710),(1686,139104597016748),(1689,968388282651123847),(1690,76472970792326687394119834),(1695,7969961829223346929810),(1697,136905573728423),(1699,1657391190574424129),(1700,1139516821147680944),(1701,12064621012759039246370),(1702,1896078671618916402),(1705,990912328639144093),(1707,1630362445917470779),(1714,136353804386393),(1715,134704335896755),(1725,1135022565288525917),(1727,819740898048262171),(1736,13208386729564038815782),(1743,16643866729),(1767,8043694750228364476572),(1782,68915671629080378624761991),(1792,120410617364555),(1795,11437499272096421175318),(1800,1135026965348057115),(1804,837732759723499571),(1805,117659959230487),(1806,102266795638827),(1807,8043483057952845250653),(1812,83566575018007),(1815,1630433370859986986),(1816,136351656640551),(1820,1396163716999208998),(1821,411077715929231053555777610326019267510278),(1830,1823994135250616335),(1840,122408351372412926619615298),(1842,2434178864865468816027776591470626),(1843,91284894117785883143143462),(1844,123315045737123898500644930),(1846,6863017558368784269427),(1854,14351864159359312551942),(1857,139104932503731),(1863,14351864157160289263626),(1867,1693419988130259000),(1872,93702893101279751723859995),(1878,4125806661722910743014263376384913609589063714),(1884,950361788171845811),(1891,563016480385097815),(1900,9150233632238566301711),(1903,166029477330961),(1910,7158165463545855164550),(1914,123314123386407213708361757),(1922,11142108172536653242382),(1932,20771215915288153484462613428554760226),(1934,481935192270266385),(1936,136351925076011),(1941,1139540462795194525),(1949,13208386729564038815799),(1951,111829881506892948152139803),(1952,1121523864994062489),(1959,12148154512),(1969,9298275989428407902297),(1979,106112603734044),(1980,106113409007632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c22d81c91365 0x674097812d032e 0xb408d83c901d2 0x35408f80330076) (w 0x712063c0a3001e 0x154c0d941c98e0e 0x12402d42138332 0x84c0d1855d0497)) (q (w 0x724122852b07b6 0x28c233845b08ea 0x13943e485608393 0x117c27685c70a8a) (w 0x11bc3f687f71006 0x10c23787fd08d2 0x76413989f08087 0x84e44a87fd1272))) (q (q (w 0x84c58d82351135 0x166c12582050086 0xec41f383fb0082 0x10e051801d0792) (w 0x68c021816900b5 0x9344014043800a 0x11240bf88010b8e 0x1e6c34c84e5012a)) (q (w 0x13b4289870f050a 0xec41f380410b36 0x28c10289530792 0x1c3c76c82848083) (w 0x81402084870c86 0x147c21580430332 0x4b40e484650a4a 0x46c00e80e9025e)))) (q (q (q (w 0x35408f80330076 0xb9a01dc0c7001e 0x1c2c2638a3b053a 0x144c140828b0eae) (w 0x7438b857d0a8e 0x124c1fa84af07ba 0x11dc074803b1a36 0x17e201dc00f01aa)) (q (w 0x3a412e40418a62 0xbe402081c48087 0x10c23284671366 0x3c07485130d32) (w 0xec1e484d3090a 0x31dc40040438146 0x15dc3cc859b0ba6 0x1dfc07987fd0282))) (q (q (w 0x284c063c1d909f2 0x47e140870b03b2 0xa12097c27f0ff5 0x3a4097811f16ae) (w 0x1bf208fc4cf08ee 0x2dcc03182bd0182 0xa142a785d30bee 0x213444a869f0032)) (q (w 0x13e43d5884b110a 0x47a0e2c4ff15fa 0x47e01d8313001e 0x21442bb8b730f8d) (w 0x38c20e4c7670e7a 0x180c40f8643061a 0xb9c2fa82fb03b2 0x166c3cf82971c0e))))) (q (q (q (q (w 0x724016810f0842 0x1dfc3d58afd02d2 0x13e427f81c50e16 0x3a408f89b30502) (w 0x134c26780d508ee 0x10ac1f385250846 0x10c21883c9090a 0x28c01d8313001e)) (q (w 0x222c0fa88808087 0x140908116823f 0x3c02180d501d2 0x13e414b8d4c838b) (w 0x1d9c39e88510aee 0x16cc3e68cd68393 0x1ddc5cb87171c22 0x43c23284670a9e))) (q (q (w 0x213211ac0e90066 0x71421982350392 0x35439d856d08ee 0x134c25e84ad07c2) (w 0x3c01d8043099e 0x153c09a8168838b 0x71400780d501d2 0x4d403f871882d3)) (q (w 0x2e5c54941c98a9e 0x7242328467089e 0x153c2768769150a 0x3220e4c2850122) (w 0x664172859b0c8a 0x2d5c5048141025a 0xa1404a81c9032e 0xa0427c870b0efe)))) (q (q (q (w 0x7140b48005022e 0x12f439d83e1095a 0x133c00780d501d2 0x32601d804309a6) (w 0x2643f68a0912bd 0xcfc02c8b57012a 0x153c142870b025b 0x5a60cb81418502)) (q (w 0x3c002811701d2 0x37a0e2c0c901aa 0xd7a06fc409172e 0x2c40ce80df00fa) (w 0x1d41f38dcf00a2 0x26c0c2842d00fe 0x50405183c91366 0xebc02180e9038a))) (q (q (w 0x45c01d84d30192 0x1d606a800f000a 0x156c21681850281 0x10c074807502d2) (w 0xec26980c9075e 0x3c00281170792 0x3a4090407581aa 0x1408b804300ea)) (q (w 0x200a03ac0d5001e 0x1fdc3f187fd02ca 0x46203fc7e90fda 0x5a06fc04301d2) (w 0xcbc172401784fe 0x7643f687df05ce 0x1c2c0318b57012a 0x4bc140854f050a)))))) (q (q (q (q (q (w 0xcfc00b8019021e 0x3c06a80e901be 0x5e01d80c900ea 0x47c28b8cf706b5) (w 0x111206fc88b111a 0xa241a382b9113e 0x7644db82e705ca 0x1c2c09a806301be)) (q (w 0x153c1428761146a 0x6423b85130502 0xed438b84d081bf 0xd6c145840906c2) (w 0x64208bc26306be 0x22b408b81350a3a 0x98c06f890d03ea 0x10cc1ed844b0162))) (q (q (w 0x43c69982410846 0x11dc074802d0066 0x1d402184cf001e 0xebc1e480171366) (w 0x5e051803b0192 0x19dc09a86b710a1 0x3a400b88630a9e 0xf2403a804301aa)) (q (w 0x147c62840178192 0xce25a88b2805b 0x222c41685390735 0x287201dc88d0fce) (w 0x1fd448d88a704e6 0x17e451a888d123a 0x41c53c80438502 0xe7c302828280eb)))) (q (q (q (w 0x28c1f340c9875a 0x37e051850081ab 0x13ea08bc0a31471 0x28c60741198146) (w 0x4860518958823f 0x3152097c0a31899 0x28c58541418146 0x716051824482d3)) (q (w 0x2b9208ec0a30239 0x28c69a41c98146 0x8d60518d1283eb 0x37b2122c0a3085d) (w 0x28c592424b8146 0x9fe051862084bb 0xc62144c0a30c61 0x28c220429d8146))) (q (q (w 0xbae0518bde8563 0x9e2176c0a31365 0x28c09542798146 0xad605182b48257) (w 0x1e0a179c0a309ed 0x28c19242f98146 0x18942528e648147 0xc66641820d0eb2)) (q (w 0x10fc0938a1f0251 0xcae2668ae6864b 0x32a446380131129 0xe6c3b986d5031e) (w 0xc4c29588ff0a62 0x24a443888e50a5e 0x64c0b78084831f 0x2163558699014a))))) (q (q (q (q (w 0x172439f86a70a26 0x128421e85850b96 0x7b20b7c2730712 0x6a401380bb04a2) (w 0x97c0ca8193014e 0x28d436a86ad16f6 0x2714227816f0f4a 0x292013c08904e6)) (q (w 0x256c02e86f70d56 0x176139821d1362 0x48c04286a30089 0x10f422e823b03ee) (w 0x29c0ca89c5089e 0x1a644fe879b014a 0x9cc37b897d0d56 0x7b43518084808b))) (q (q (w 0x6544e2844f0246 0x1aac053869913fa 0x97c4ad82150a26 0xf3c00083cd008a) (w 0x174000c273004e 0xb7436840278122 0xefc10d8700808b 0x166202ec89f0786)) (q (w 0xf0c1de81d906ee 0x2261178cf4810b 0x17da042c08511c1 0xd4442408d811a) (w 0x17447240a5810a 0x152c08f405d814a 0xf041e1808c814b 0x1dfc4e1405d80ba)))) (q (q (q (w 0x23602e84f90516 0xd0c17d8031113d 0x17445b86250da2 0x13e43bf8599039e) (w 0xf0c04288850026 0x23b412b88e1077a 0x233c2cc81150776 0xa142a781070efe)) (q (w 0xf041e183bd09f2 0x238446b8085110a 0xef4470808d01d2 0x17604288850786) (w 0x2164918049117d 0x153a046c6970e01 0x17da053c81901e2 0x58205dc5931462))) (q (q (w 0x1242091c52b1a3a 0x30c263416189ea 0x38e4031895082df 0x1c2c3dc8ca905ce) (w 0x12420f6c05d0daa 0x241445341f78f7e 0x8ee45f87f51246 0x94613d83030695)) (q (w 0x14e40bac05d02e9 0xcbe13b827b0e3e 0x17429a85331755 0x26412b81ec867b) (w 0x40c14282810da2 0x5140128c0c83db 0x153c08384e300c6 0x17423d81e7050a))))))) (q (q (q (q (q (q (w 0x164c1ff83aa84af 0x10d406a43478b46 0xd2e27280ca8693 0xdba10fc21f0eb1) (w 0x31ec171438989ce 0x35c2be8294873b 0xb140f78a3681af 0xeae398869b0c3a)) (q (w 0xcf20d2c05d0349 0xdfc1d282bd080a 0x25d43b48399073e 0x12c41ce86cf0d96) (w 0x42c26b433d8322 0xe6602e8ab28217 0x1a1a1d2c05d0d85 0x17434643b580ba))) (q (q (w 0xefe02e868e877b 0x15221e0c05d1751 0x1741e943c380ba 0xf3e02e8738879b) (w 0x1cfa1e8c05d1495 0x17434043d380ba 0xf9e02e868487c7 0x32b21fac05d0ac1)) (q (w 0x17468643fb80ba 0x108602e878a87ff 0x38ea216c05d1cc1 0x174734442f80ba) (w 0x10de02e8e4c8867 0xc72220c05d1d1d 0x17473e431d80ba 0x113e02e876a8897)))) (q (q (q (w 0x54222dc05d1de9 0x1742af415180ba 0x111602e844488bb 0x19aa0a7c05d029d) (w 0x17411b447180ba 0x11ce02e8bb0846f 0x85a23ac05d094d 0x174270421780ba)) (q (w 0x120e02e849a88fb 0x782073c05d01cd 0x17437e41e180ba 0x59602e8164890f) (w 0xa8a244c05d1e31 0x17416042a380ba 0xc8e02e83228583 0xc9211cc05d0471))) (q (q (w 0x43c59a405d80ba 0x14e1678052864b 0xefa0bcc01302f1 0x25400042cf8132) (w 0x63f588c7117e 0x2e6c249c1b113b9 0xa2c6b382a5072a 0x1427f8a0b1456)) (q (w 0x564290800f006a 0x3c1430e43958026 0x1cc451a81930937 0x128664682810d32) (w 0x33c01080fb077d 0x11f43f583c1030a 0x124434c846908de 0x16400885130bf2))))) (q (q (q (q (w 0x14ac298852f0762 0xd421884810dc6 0x22fc00988c110a6 0x8f411240cf8026) (w 0x21c20a80810162 0x4404d82ed030a 0x350c17b40878862 0x1b4411d82fb0006)) (q (w 0x145eb8a2b1ace 0x154c00980cf001e 0x14bc1d880870a56 0x202043c0350862) (w 0xe844f3824f0cbe 0x145158d67054a 0x14bc00780350026 0x21c2ae89b50862))) (q (q (w 0x14ac29783b107b6 0x2472007c0130862 0x60c22187fd031e 0x24404d8bd70af6) (w 0x21e218852b0a62 0x6c404382d108c9 0x3c12281c505e6 0x33c2408035000a)) (q (w 0x229a007c0130862 0x1b6c001891d0592 0x15f40be828b0aba 0x4d400283db07ba) (w 0xe54006815919c2 0x22ba043c035001e 0x33e44e88b50886 0x1f2422883971199)))) (q (q (q (w 0x33c1a6899f0e4e 0xc7c0be86030516 0x338429881350afa 0x21c0e481b1001a) (w 0x4c00883950862 0x3e0078159006a 0x231a043c0130925 0x21c44e80130f0e)) (q (w 0x21e09a80130362 0x1429780170b4d 0x33e0078431001a 0x5640674087810e) (w 0x24404d87ae831f 0x21e0c780868477 0x1fac000846f117d 0x6920c7c7530003))) (q (q (w 0x22fc3fa8865122e 0x88c09582458006 0x140c7836106b6 0x1dea095c01300b2) (w 0x248453e891b04e2 0x141400188bf1492 0x6141f483f10656 0x1451580130256)) (q (w 0x2f2c2428011002e 0x19ec0af84310a56 0x912043c00f010e 0xac40c284db0232) (w 0x2f2c50782a9002e 0x44002867b02be 0x21c00780130862 0x1352067c0cf010f)))))) (q (q (q (q (q (w 0x45c1f881f9082e 0x1a64103412b8b76 0x33c09a85130b4e 0x21c007800d000a) (w 0x1fdc2e38322801f 0x11bc00088030fc6 0x1d3c0d982050426 0x3c2188059001a)) (q (w 0x21e08184bf12a6 0x3c04382cb1105 0x22341cd87e6810f 0xbec37580c6819f) (w 0x41cd83731236 0x628989fd019e 0x1fec03f857703e5 0x33c00088030ffa))) (q (q (w 0x14bc29584770a62 0x13b43e4851313fa 0x7424084ff15fa 0x3c2188059010e) (w 0xac420784648003 0x14ac29784ad002e 0x4377852a810f 0x25fc4a140018862)) (q (w 0x251444a88c7115e 0x28433882d4818f 0xbcc28283d700fe 0xfa41f8832b0562) (w 0x14021846708ca 0x1a6c006874f095a 0x33c27c877f0502 0x14c4297851313fa)))) (q (q (q (w 0x10e00784310a56 0x29f43c485770491 0x256c2f3880080ff 0x71426684648143) (w 0x12b4050827907aa 0x343a780170a56 0x10c42978281146a 0x174c2fb828b14aa)) (q (w 0x10c38c821100fe 0xa0427c8a350f56 0x14c423b8001001a 0x10c4297800f0a56) (w 0x2b9c09084648003 0x32a409680748087 0x1c2c06787b90206 0x144c140869913fa))) (q (q (w 0x11dc0008313003a 0x14bc007852b0a62 0x386c08340018862 0x6c44ee814c80eb) (w 0x8f45ac8057033a 0x115404082250382 0x2b240c2832b0a0a 0x1b84256812f022e)) (q (w 0x440008431000a 0x2ca4177405798be 0x1b0203fc8cd118e 0x2a7431f8e310b3a) (w 0x17aa040c9dd14ea 0x28644d893f0ea2 0x284106871b1285 0x13e43bf8281146a))))) (q (q (q (q (w 0x17e43a889648143 0x17dc3b283010d3e 0x2841b083590516 0x844040807f033a) (w 0x28d4298800d0e32 0x13e43d5877f0502 0xcac28283e90b5e 0xbcc0e2811708ca)) (q (w 0x5c02b867b0a56 0x10c40028c5f08ee 0x15e0088001001e 0xf740c283f10e9d) (w 0x10c4006801100ae 0x65c03a40578002 0x3c23b855d003a 0xb441ed83e90a56))) (q (q (w 0xec40c28481000a 0x10c400080570a5e 0x28ec26240758022 0x41c28981030eae) (w 0x14bc1f4801d08ee 0x2b8403a86dd0902 0x14ac1d88043030a 0x402b84810a5e)) (q (w 0x3c2188011000a 0x8ec2488ac48003 0x118c26d871909be 0xa0451a8079001a) (w 0x4007852b0a62 0x14bc00b84310902 0x11bc01340438862 0xa12013c7e7112a)))) (q (q (q (w 0x9c04880578206 0x10c00e80010136 0x15c4464027801e 0x740008091004e) (w 0x1fa2000c00f0086 0x310c5ab87fd0f8e 0x9e28986990326 0x16c34c81030641)) (q (w 0x9c051801d0a26 0x57c0ac8135001e 0x220a013c57d0002 0x20b444082631112) (w 0x386c08180b1033a 0x6142a782d1082a 0x7414983b105da 0x3400880050146))) (q (q (w 0x1dc0ac81350862 0x57c2be802700e2 0x109a021c00f0002 0x355c380874d0b92) (w 0x225470e8881077e 0x40c07d884b0d3e 0x198a02bc4ff15fa 0x226c2e283610256)) (q (w 0x1b944408d57069e 0x4434f88951c3a 0x1a6c03b8159026a 0x57c27f8afd0502) (w 0x173a02dc00f0002 0x7641df859f0e8a 0x1f1c456884f0f3e 0xd9c0ce88c680e3)))))))) (q (q (q (q (q (q (q (w 0x22bc42188210cd2 0x16c07c80f100e2 0x64c0108057003a 0x13e42a786990efe) (w 0x143c01380430a26 0x57c0ac813500b2 0x194a000c00f0002 0x20b4440889b06e2)) (q (w 0xc4c294400f9c3a 0xa641f183d0804f 0x28a021c2e30916 0xddc6c84057891e) (w 0x16e11b828080b3 0x941fe843f0185 0x1ee41c4849100c6 0x1a64276876913c6))) (q (q (w 0x144c3ab80f7098e 0xde418a868880e3 0x1c9c64286250da2 0x1104344407589da) (w 0x187c16d854e80ef 0x6c29a847480f3 0x49c1bf836f080e 0x1c2435e89fd0252)) (q (w 0x2e0c171839d00c6 0x52402e407f81e2 0x278c1bf836f0036 0x1a644fe81290322) (w 0x12ca00dc0f10d7a 0xa840a485350bde 0x1acc37d83e3079a 0x2e425480e10d62)))) (q (q (q (w 0x4a4093840d003e 0x10c2224081857a 0x5240118535080a 0x6444f1837f06de) (w 0x1ae435f86cb0ee6 0xe7c17282bd0102 0x6c3e08709156e 0x6e27a80f100fe)) (q (w 0x10e36e820b17a9 0x1e4a040cb3b118d 0x154c0b3409b83f6 0x137c2d940a1942a) (w 0x2e607583bc8163 0x30e45e814b1139 0x1ad2070c3e30545 0x14ec08940f787ce))) (q (q (w 0x6ea095c62b0e36 0xf9c3a1412d886e 0x44e0898848825f 0x38e0db81b501c5) (w 0x3520acc57d092d 0x252a0b3ca611656 0x3641ab4185839a 0x63e00b84d481b3)) (q (w 0xd720d8c69107a5 0x18c21041b38566 0x13b439386370936 0x16a0e2c281146a) (w 0x3114354405b84e2 0x3cc12341cd8a9e 0x7e649c8013112a 0x12e20fdc1350e1d))))) (q (q (q (q (w 0xfa4174407180e2 0x5c17284d505f6 0xfdc3b3420781d2 0x426b84db091a) (w 0x32647bb82128447 0x144c34c889501e2 0x84e0fc88210026 0x137c04782070445)) (q (w 0x2a5470c80a2811f 0xb9c09a88ff0516 0x21c4078854f00e2 0x42be88211252) (w 0x1dfc109890f011e 0x764140870b09f2 0x4c44a81f91272 0x251422f8f7680e3))) (q (q (w 0x23c4e287fd00e2 0x1c2c3bf8213121e 0x13b414084f90ed2 0x225449c81d903f2) (w 0xa5c19e40718026 0x3c400d807f0296 0x2254186892910e2 0x1c44a184f50026)) (q (w 0xf0a00dc1f91042 0x1294202843f0c9a 0x1da455b839f06fe 0x1b3c36580db12ea) (w 0xe744b38191089e 0x3c427a830d0962 0x23e0cd817e80ff 0x32c1bf801f00b9)))) (q (q (q (w 0x1a543b4812905ca 0xc3436786cb0d76 0x1fc0a3808f09ea 0x1c44a1892910e2) (w 0x2254078801b1086 0x7e0fc88210026 0x1af434c80b702a1 0x2e0c38480630132)) (q (w 0x8a4145822b05c6 0x21c4078801f115e 0x13d40098895061a 0x7e441080711286) (w 0x6e00d890f1086 0xd8409f8219069d 0xefc58882ff115e 0x14c422d89451416))) (q (q (w 0x117c27f84050c06 0x2d1c28c866f0922 0x13d4186892910e2 0x3d400d80711286) (w 0x2084009889501da 0xaf424c401f83f2 0x1761e787b50c26 0x10341b7876d0251)) (q (w 0xc34337805d080a 0x1c44a1801f09ea 0x4c44a81f91042 0x15142a1853f1252) (w 0x250c27a85190036 0x22540fc882100e2 0x250c27a84910026 0x1760fc882100e2)))))) (q (q (q (q (q (w 0x208403881611285 0x5c457d407f83f2 0x1af4505812702da 0x23e70387090e06) (w 0x23c457838b05fd 0x17403f8545128a 0xc3427a801b003e 0x7e441080711286)) (q (w 0x251200dc013112a 0x14c430186050cc2 0x27642c88578803f 0x116c29a871f0ec6) (w 0x1a4439b83cf0ef2 0x30d4171405d8376 0x7c4244805d051e 0x24a4438801f075a))) (q (q (w 0x13fc3d484ed0f76 0x13c426f82810e16 0x23fc00d88c709d6 0x7e119836109ca) (w 0x5d202ec5e10759 0x7c2fc805d0c12 0x13ac463877d0eb2 0xb5c49488710036)) (q (w 0x18ac27687bb0e4e 0x1760a2854e803f 0x8e01180250b9d 0x2fb203fc3ff1a1d) (w 0x17c248408f83de 0x333c11c8c1c80bf 0x18c21f816e816f 0x12443ab83fd004a)))) (q (q (q (w 0x144c389854f050a 0x218448480af120e 0xec43a040af83ce 0xfbc36f82a28197) (w 0x16cc3ab856507fa 0x247206dc5130922 0x183c1f1407180e2 0x3d60cb882c81db)) (q (w 0x64a093c979120d 0x1a643248c1f0852 0xefa094c5130ec2 0x192423e80fb0202) (w 0x183a06dc0db04ae 0x52c28980db0ec2 0x24344b08939115a 0x26fc12b40db90da))) (q (q (w 0x3b209fc86d121a 0x18e415180fb0202 0x25b44a1887908f6 0x138c272817b0f2a) (w 0x2dc46340ed8dc6 0x1e620a8c90f10e2 0xf3c06889ab0a1a 0x5442bb847904de)) (q (w 0x16cc21f84f90efe 0x11ac2d940d18922 0x5b61de8d0e82c3 0x5be0d581a904c1) (w 0x22620b8c4e508e1 0x5d6449888f08e2 0xeaa0cbc60305dd 0x9c412f41e784ca))))) (q (q (q (q (w 0x81e31d893083f3 0x220441684831115 0x84e446888f1096 0x2de371817b016d) (w 0x9d40aa8365167d 0x1bfa0aac3e3077a 0x1fd210cc29f086e 0x2f410c42239382)) (q (w 0x186c44642258576 0x9f423789d08453 0x25bc26488a68457 0x21c409642399166) (w 0x1122096c9d50592 0x2fd211dc5830b0a 0x61c10b423d8436 0x14cc23580fb07a6))) (q (q (w 0x18e452886770c92 0xc54447884b112a 0x52c1838a450622 0x85e1de86ec830f) (w 0x9164598201114d 0x10dc21786e703bd 0x77e25086250132 0x4ec1b380790de1)) (q (w 0x9a123c4ed0e4e 0x12442a78531026a 0x7ee0fd854e8493 0x9c418a831103bd) (w 0xa0451a88710992 0x93e0d48a9c83bf 0x7ea12bc0a10bf9 0x112c685425f89ca)))) (q (q (q (w 0x9be0c9849b02de 0x3820c2c3070309 0x11ec04b83fd015a 0x144c3ab876f0aca) (w 0x16cc24884f90f56 0x3860a88942815b 0x4e207bc29b01ed 0x7ac41d413988ee)) (q (w 0x2da0a8c1350276 0x229c459884f1152 0x13ac304832e816f 0x8e44bd841b0cba) (w 0x1a220f5c88112de 0x9d60a5844b1212 0x34205bc0b71149 0x2b46ab89130b96))) (q (q (w 0x38407d8577016e 0x6fc06d80ed015e 0xc00c84590dc6 0x1eac28987610d32) (w 0x2b64f58afd09f2 0x213c45981eb1149 0x13b43dd87271152 0x22640a587c6816f)) (q (w 0x3da068c9131286 0x2ee404b8187062e 0x149c33b802319a2 0x2254449884b1116) (w 0x2dc06882810d36 0x3445bf80ad0c96 0x2b632580ad016e 0x172c1b1829b0841))))))) (q (q (q (q (q (q (w 0x351c4ee8bb9012e 0x248448d876f0f32 0x241c48e88a7122e 0x1dfc276879b015a) (w 0x2b6140869b09f2 0x137c00f85770175 0x7e26486e301d2 0x25c12c804f0e01)) (q (w 0x1e644ee8311062a 0x19c4037805b1a8e 0x213c45988af115a 0x1dfc276879b1152) (w 0x281c02740b789f2 0x1c042df809706c6 0x16c2bb89dd19a2 0x21e449e89431e42))) (q (q (w 0x2ee27c877f1262 0x24e4492886d0479 0x8c414d852c81a3 0x1a243cb844b07c6) (w 0x351c4ab85850d22 0xc5404b80d10b3a 0xd8c1b284a10826 0x2ec4ee827119a2)) (q (w 0xb5c0018019016e 0x1dfc276879b0e4e 0x2bf41408a3509f2 0xfb205bc50f13d6) (w 0xac13b82c31a96 0x106c062865d09e2 0xb543cc8ca512f6 0x19c4440896f0472)))) (q (q (q (w 0x213c45988af115a 0x13b43dd87271152 0x2ea015c4f90efe 0x2dfc44940bb8a1e) (w 0xd8c04b804e81b7 0x351c027c1d30e02 0x1e6470e89dd00b6 0x1e6c44a888f0d3e)) (q (w 0x36c2ce895709da 0x27a070c4f90efe 0xa5c18380c5003e 0x2ec06d859d01c2) (w 0x1eac3bf80b70056 0x143c4f58afd09f2 0x13c4ee401f815a 0x13b43cd8d470436))) (q (q (w 0x246c0a887990326 0x247445388651242 0x2b4287801f14fa 0x1a643bf87ab15fa) (w 0x7e28984f913d6 0x13ac27880e70759 0x26ac3cd87bb0f92 0x22b42ce860509da)) (q (w 0x22a442788b3116a 0xa0c61183a28057 0x43401f404f89be 0xc5c413809d008e) (w 0x252c1dd804f073e 0x11dc26c40478e1a 0x17dc26480c901d2 0x226c14b83070932))))) (q (q (q (q (w 0x200c0e783e9008e 0x1c341158799175a 0x24fc4a589450aee 0x1eac3bf84ed0f76) (w 0x1f94219404789f2 0x250c58980610b8e 0x1e6c4988879127a 0x782027c4ed0f92)) (q (w 0x3214226826710e2 0xe3c0f7804f0c0a 0x1f2402383690eaa 0x7c01584ed0e4e) (w 0x10e424e81b08057 0x32141a385cd03de 0x1dfc57e87590e36 0x174c39387bb0f92))) (q (q (w 0x13e44f583690eaa 0x246c491860509da 0x229c43289171242 0x7c0158a7d123a) (w 0x8403383bc803f 0xd042a781930e02 0x1edc24f829b0686 0xd8c1b286910376)) (q (w 0x13e43d585130d32 0x153c03b86ae8057 0x1e4c0368345045e 0x13e43bf8a070b7a) (w 0x14ac0614047857e 0x3bc05c404f826a 0xd14117854f0376 0x16f43c9804700da)))) (q (q (q (w 0xafc27c877f140e 0x20c09c804e808f 0x30c09d88310aa6 0x13e43d5889d026a) (w 0x1082027c9eb15fa 0x14b4033829b0522 0x86c46288c1011a 0x13c0c98d570b96)) (q (w 0x16742ca85130d32 0x2bf434b84f90efe 0x231c44e88c513d6 0x18600f88cb119a) (w 0x53474b85c7008d 0x1eec57e8697118e 0x230442984ed13d6 0x181432588c5113a))) (q (q (w 0x7e00f88cb00c2 0x106c32e82c3065d 0x11b4440896f12f6 0x11c426f817b09d6) (w 0x22b4459884f1152 0x13b43dd8727114a 0x275a023c8a7003e 0x3fc13a806183aa)) (q (w 0x27c11983630686 0x21844bd83070836 0x1a5427687270296 0xf641a4406789f2) (w 0x1b8c1db83d10816 0x139427584f119ae 0x1400c844b08e2 0x242443088d50776)))))) (q (q (q (q (q (w 0x244c486806713fe 0x7c02381270296 0x158c15482b0808f 0x2c2423884df02f6) (w 0x229c45a88b31152 0x712033c01f115a 0x9c4036c36306ca 0x50c4988f2113ba)) (q (w 0x40c04f4083927a 0x15c2046ca45111a 0x7d4298849109be 0x27e5848313004e) (w 0x1294277831104dd 0x11dc26283fd0786 0x10fc0c581010a52 0x804103870f0a62))) (q (q (w 0x27c37184e514a2 0x1da4393813b0a1e 0x1d5c34c84ed0f76 0x20c1408a350a26) (w 0x7c023813500ce 0x9c410d806c813f 0x246c48b891d13ba 0x4d4033809f0286)) (q (w 0x19f41d1406d808e 0x24d449f84710456 0x13b403688491246 0x11c033813b0106) (w 0xeea023c135003e 0x11b2036c27f022a 0x229c041c47109be 0x27e45988ad1152)))) (q (q (q (w 0x2b63718171114d 0x22cc45688a9013e 0x9dc1618554813f 0x12ec1ef865d04f6) (w 0x27c440896f12f6 0x22a400f84ed0f76 0x27e45688b3109e 0xbb4699867f0cc5)) (q (w 0x3c74035880106c2 0x14c413889431e42 0x11dc1d784df0966 0xc002804b1782) (w 0x16490891311de 0x18cc566828b0a59 0x1ae003857d1286 0x1403580031241))) (q (q (w 0x24c2208162800b 0x6342a782810ce6 0x91c37c8847104a 0x244c00288990ede) (w 0x7c49888791296 0x552002c09f008e 0x1024330406b8126 0x14c40cf82f506c2)) (q (w 0x137c02f849105f6 0x153c074846d0096 0x11c40ef405f8776 0x139414582070592) (w 0x17c371863301f6 0xb5c1dd80070afa 0x1427687bb0a9e 0x17e023801f013e))))) (q (q (q (q (w 0xd94049c3150e91 0x277466882c906c6 0x2de16b891d122e 0x34409685851a8d) (w 0x9c41b18365062a 0x2da05cc9dd19a2 0x1400f854f00be 0x14b202fc047013e)) (q (w 0x223c1b183650126 0x2dfc4ee8e1d19a2 0x153c04f8005003e 0x248a02fc04700be) (w 0x1449f89350106 0x248a041c05f003e 0x20c049c6e302e2 0x17c49f8935003e))) (q (q (w 0x19f44134083800a 0x3e4078884900d6 0x1c9c041889b048e 0x1dbc276854f0042) (w 0x17c49a887d122a 0x1604f8047000a 0xc4c06b804b10a1 0x19c056805f8002)) (q (w 0x1445488b3115a 0x6d414a4067803e 0x19d400083130096 0x1e1c37f832880d7) (w 0x21e44a184370592 0x12c0db806a8107 0x2cac06b81c900fa 0x153c074831304fe)))) (q (q (q (w 0x5f437a81b480fb 0x2e416b8082813f 0x64c03e86e301f6 0x153c3cd8699146a) (w 0xb5c27685130502 0x35c479407d84ae 0x4189827f0096 0x24d42a780e90126)) (q (w 0x19c03e893f1296 0x19e0028047003e 0x1b8c03ec57d0145 0x2232041c8990206) (w 0x1ee44df888f02e2 0x14041807d0dc6 0x153c2898699003e 0x1d62002c04700ce))) (q (q (w 0x1112023c89900f2 0x38e45d9814903ba 0x2294440896f0f72 0x351a033c01f115a) (w 0x22bc276879b0b8e 0x20e00288b3115a 0x49c1dd801902d9 0x24243aa87590622)) (q (w 0x51c0a1891310c2 0xda410f83690296 0xb8a00cc0050106 0x1a22049c30b02e6) (w 0x3fc220844500c2 0x1860a481450126 0x14dc3e284df0399 0xde403088a70127))))))))) (q (q (q (q (q (q (q (q (w 0x22044b78c850836 0x213c45988ad114a 0x1c9c27c86951152 0x7c00c800509da) (w 0x27fc0a5899280c3 0x1841b48787015b 0x192c2768727018e 0x19a030c019000a)) (q (w 0x222a033c8b3190a 0x19c05687b90452 0x1a6434a80610dc6 0x13b428984f90e4e) (w 0x229a00cc0050032 0x8da030c8b300da 0x13141f5842d1a1e 0x62c294806788ee))) (q (q (w 0x5ec122870f0a62 0x22b442788a9114e 0x144c3ab87690502 0x22cc2768727190a) (w 0x4d403086e3026a 0x18600f8019000a 0x1d202fc05f04fd 0x25c21b83e31a1e)) (q (w 0x1d62768727190a 0x8402f86e301f6 0x1842a7819301d2 0x7c00285130d32) (w 0x22cc42788a90032 0x211c2a6815880bf 0x1b40e5881880c3 0x9fc013811100c2)))) (q (q (q (w 0x79a013c1350626 0xa043aa82d71e42 0x1d2030c93106d2 0x942728865122e) (w 0x1d5c1428107098e 0x81c13740258a26 0x245c137406d89ca 0x940c5810100da)) (q (w 0x15f424a849708ee 0x1c9c3718143026a 0x144c34c84ed0f76 0x1841888281146a) (w 0x192c09d80270eb2 0x1614226402586d2 0x7c01240278b0e 0x96002805f0032))) (q (q (w 0x18612b857d00d5 0xae4116802713a9 0x194c0f787c901f6 0x13b43ac854f0c3e) (w 0x9403086e30eaa 0x7c16b805f06d2 0x2262012c019000a 0xda43ac864b030a)) (q (w 0x17e00280250106 0x11dc21983fd0989 0x14c40c585290782 0x28ec1008a510e1e) (w 0x17c4bf884b011a 0x1da43938135028e 0x9c28987570d32 0x1f437184ed0f92))))) (q (q (q (q (w 0x64012808306d2 0xc6a00cc01f000a 0x194c2a78311017a 0x6402380790c3e) (w 0x1d640f787c9004e 0x20c1b4875509da 0x1600f8005004a 0x6606f8b1901a9)) (q (w 0x13c427581090d51 0x23340bb85370c36 0x22f432486771182 0x11dc3078440804b) (w 0x11b434e83d11106 0x1b8c26f84f109d6 0x94325817108e2 0x2304429801f0c92))) (q (q (w 0x15f406188c51196 0x227445e8677118e 0x22fc00285130ec2 0x1ac0514025800a) (w 0x220c33a803c808f 0x1b8c27281fb0206 0x232c45c8001008e 0x142be801f004a)) (q (w 0x8da002c005117e 0x108200fca3502de 0x24fa012c1470286 0x2d7443e404795d6) (w 0x17e0d581af10e2 0x2f22030c19d1019 0x6c48e406b88ae 0x2494160893e8037)))) (q (q (q (w 0x1f1c75081a903b2 0x1a5410d8567052e 0x1b61408a3509f2 0x21a03cc55318c5) (w 0x3a470d8091056a 0x48c2d88bdd022e 0x1f9c03c819d105a 0x170c4ad85c50846)) (q (w 0x224c34f888d0f26 0x28d428986990436 0x28427f8afd0502 0x6c000801300da) (w 0x21044ad8f7880fb 0x1f1c750813b03b2 0x6c10d807d052e 0xa0451a84f90d2a))) (q (q (w 0x20e1de872080fb 0x25c05e82910706 0x2ee43c38c330132 0x149c3c9816b0cee) (w 0x212c109888b13fe 0x1a6c10d83a71126 0x3a82043c0130502 0xa5c3e38bb9154a)) (q (w 0x1b4325807d010e 0xa0434a8a350d36 0x6c10d801309f2 0x66c6bf800e80db) (w 0x6c10d895b0fce 0x3e0098281146a 0x1b6c2f283f9055d 0x192c01c81711132)))))) (q (q (q (q (q (w 0x224c447888d001e 0x1b400980a30dc6 0x59449f400f8afa 0x9c49a4039924a) (w 0x9a41738343063a 0xe450e81d904da 0x1f2400d814700be 0x28d427c869509da)) (q (w 0x2643dc81030502 0x9e28986991952 0x154c03c8e2f0a55 0x9b4134831c80bf) (w 0x28740ec82e700f3 0x9c02f8841107a 0x2b2c09a81470132 0x3c08187b91952))) (q (q (w 0x28c371801b0436 0x1a54289869900da 0x2bf41408a3509f2 0x3e009857d09fe) (w 0x19dc16482250f0d 0x27fc445884b0a4e 0x3c036801b0026 0x21844848164804f)) (q (w 0x165202fc14b1c22 0xe403c85830b02 0x18dc0d684f90efe 0x3fc16f80970436) (w 0x17c2a782c90326 0x1e201cc5130d32 0x1a0c4848ea10132 0x52c0a38a1d03b2)))) (q (q (q (w 0x13e434a821b1312 0xc7202fc281146a 0xcc31a858303e2 0x11dc119838302d6) (w 0x5f431b87210f6a 0xb6c04b84370bca 0x6b4145828d05be 0x1e1c0c980f901fe)) (q (w 0x192c02f854f0592 0x1eec34c87610072 0xe9c01384ed0a26 0x1b400d821b0afa) (w 0x11a41fa400f801e 0x2434049893e804f 0xe627881608067 0x2f415d82190325))) (q (q (w 0xb243c3854f0d32 0x4bc1f6405f8a26 0x1b608180ff01f2 0x26414c828f0731) (w 0x13e434a828505ce 0x1b8c7a0880c80f3 0x26c03c810301e2 0x1e642cd85a11166)) (q (w 0x1dfc45788a90f3e 0x4c44081d909f2 0x3c4030407d915a 0x220445680f30fd2) (w 0x1112030c00f0026 0x26404b80878572 0x153c14282e705ca 0x22b40ec807d00c2))))) (q (q (q (q (w 0x4c27c86951102 0x21c172400f801e 0x18c0ec809905ce 0x8b41de8a2680c3) (w 0x62c341864100d2 0x29da034c0f901fe 0x63c00c407d80da 0x6606a83f101be)) (q (w 0x1c2c0c880610329 0x1ccc49f40618daa 0xd42043c1d91412 0x1a6c148875b0a2a) (w 0x1234085408d8502 0x179475c86da8147 0x11dc7008700815b 0x2de27c87ab0bee))) (q (q (w 0xfea05cc59d0bfd 0x3a426e40bb86fa 0x3262058018818b 0x62002c00f0009) (w 0x10ba06bc1191926 0xb9c07e81ab020a 0x246a06fc1d9136e 0x324c06a40e1827e)) (q (w 0x22206ac5750232 0x22b432089b700ca 0x21b47564089909e 0x22414b836501be) (w 0x27741288cd1057e 0x28d4276872704e2 0x13e43d582810e16 0xbec14487a68113)))) (q (q (q (w 0xe044ee8cd106c2 0x161c2c085f281bf 0x88405e821681cf 0x19401081ab045e) (w 0x26dc4ec82e105ca 0x3ab2032c1d90c82 0xd944ec836303a2 0x194456886d052e)) (q (w 0x31da032c271058a 0x11dc2cb872f0b36 0x3a426d84d707d2 0x1dfc140870b05ce) (w 0x3b600e850309f2 0x24fc044882703b2 0x33445b289e905f6 0x13b4393862b05ae))) (q (q (w 0xa5c27c87ab01ce 0x3de0ec82e681df 0x29207ec2710891 0x140c05140a587ba) (w 0x1b6414c87c28147 0x2a7411780230732 0x16841cb82fd03f2 0x227403781d90b3a)) (q (w 0x22b4338879f115e 0xb5c007884f1152 0xa0451a84ed0e4e 0x8e27c87ab0efe) (w 0x1ef450e85dd1aad 0xb5c46288c70d2e 0x76417d80ec8203 0x24e403288210112))))))) (q (q (q (q (q (q (w 0x1c2c276872705ae 0x4043d5829701ce 0x1dfc27f8afd0046 0x3c1408a3509f2) (w 0x2dfc4f489430c56 0x8c08084ed0e4e 0x13e43bf84ff15fa 0x1960078281146a)) (q (w 0x76450e83a913b1 0x2a92044c2970c46 0x75c2e2814f1e56 0x94454e875f0376) (w 0x36c539827119a2 0xd841b183650112 0x86c3e38623049e 0xa5c073810100ca))) (q (q (w 0x1c9c16b800f0046 0x1c2c51a84ed0f36 0x13e43d5877f0502 0x8e32584ff15fa) (w 0x28d400781011139 0x2bf427c877f0502 0x119c66a406589fe 0x7e406dc3e90846)) (q (w 0x7645688b7519e6 0x22b433888af116a 0xa0451a84ed0f36 0x13fc57e84f90efe) (w 0x31a073c02300ca 0x1c9c16b800f01de 0x39c011806509da 0x86c0448046818f)))) (q (q (q (w 0x8c07380c7052e 0xa0451a870b00ca 0x11e0d5824e8047 0x1962e383790ebd) (w 0x22608b8a0f023d 0x2b2063c2710ef9 0xb5c056c5e51d06 0x39e002857d0046)) (q (w 0xbbc24884a30c21 0x3be07c842e81db 0xbf41818a350132 0xa0402d81d900c2) (w 0x213c4568cd113ba 0x3c44e82711152 0xde43cd875e8203 0x33444ee84ed05fa))) (q (q (w 0x402082cb7f04e2 0x214c0b240238046 0x233446380231182 0x24fa080c00f01ce) (w 0x9c45b28945143a 0x39c0118281146a 0x2d944a240238202 0x85413289b681cf)) (q (w 0xdd413580dc8203 0xb1436882e105ca 0xa0438584ed0e4e 0x24c30d86e281bb) (w 0x227446688bd0186 0x1a5c5ba4107801e 0x10a084c8c7119a 0x41c45f410b802e))))) (q (q (q (q (w 0x1f940134107801e 0x14dc3e687c5021b 0x22d445388a50b8e 0x1e6c45488af115a) (w 0x292088c4ed0f92 0x3c04040a587c2 0xac51a808e8103 0x1a7c14089dd19a2)) (q (w 0x2b444a888f1096 0x220c002862b0afa 0x226c70e8881001e 0x22044418b650046) (w 0x28aa015c023001e 0xd442a7828b01d2 0x27ac4668a0b009e 0x231c0408697041e))) (q (q (w 0x24007889d118a 0x127a027c02b000a 0x25c21b84870f6a 0x1ea415f808f8132) (w 0x2cc4f589dd00b6 0x22a4338806f10a2 0x18ac011800f109e 0x401580050012)) (q (w 0x285c1a085f2815b 0x350c0f486370c06 0x39b433680b3039e 0xbec04c80971dda) (w 0x12843d4836306ca 0x3c4f589dd19a2 0x195c000800904e2 0x192c05680050056)))) (q (q (q (w 0x2641cc40ad809e 0x16c503820f0166 0x22b433888b510a2 0x13e43bf88a9115e) (w 0x47e66889dd057e 0x24d40c184210c6d 0x2d9406880b3012e 0x47c0c084a106ca)) (q (w 0x334451a82bf008e 0x8c007828113ba 0x2402780ad04e2 0x13e000802b000a) (w 0x5445080a10301 0x240078001009e 0x20a027c0050056 0x172c14d83830132))) (q (q (w 0x234241876f084a 0x1c043c987870592 0x22fc34b80c3117a 0x230446288c70102) (w 0x13c007889d10a6 0x11fc05e85f68103 0x1ea415f808f00ba 0x22944f589dd00b6)) (q (w 0x213c454867100de 0x143158023001e 0x4a41fe83ec8107 0x1c8c2cb82c7121e) (w 0x18dc2d0821b068a 0x13e43bf84210376 0x26421b83e70e86 0x13b43cd823b012e)))))) (q (q (q (q (q (w 0x1b8c32d8820811b 0xb242a780fb01d6 0x286002829b0286 0xafc1b2808d01a1) (w 0x9c44ee8cd10942 0xa0451a8023001e 0xa0451a80470142 0x13c04080830056)) (q (w 0xf3a041c64b0103 0x1f9423481bb0c16 0x281c29b821509fa 0x171c67989dd057e) (w 0x19c403788a5041e 0x11c45488af115a 0x1e6c51a877f16ca 0xa0427c80a90102))) (q (q (w 0x13c083800f09da 0xd94012404f8106 0x86c02f863706c6 0x69c392827113ba) (w 0x1d9c42a88510e7a 0x8c00780010cea 0x962be80050012 0x214c46380c300bd)) (q (w 0x3e011800f113a 0x1b6c17d8ba101bd 0x444037ccd10702 0x15f4002862b1142) (w 0xe041e5806e8103 0x14012800f0afa 0x384402f80e6800b 0x11c0408b65000a)))) (q (q (q (w 0xa0451a8025001e 0xfd41bf40058046 0x11a44fe8a3f001f 0x6f43d1879d08d6) (w 0x104c00740238892 0xaa007c7690f92 0x192002c04f000a 0x31441264025857e)) (q (w 0x1c44163402b9a36 0x1b6a027c27119a2 0xcfc002405f8056 0x24f4107894a80cb) (w 0x367c55e879080df 0x1eec44a8943128a 0x29243c9408189da 0x12041c91d1236))) (q (q (w 0xe34002408d870a 0x2a619980048143 0x12056c15f0009 0xd5400240c382b6) (w 0x39e0ab800481a3 0x12075c35b0009 0xe4c002410786b2 0x47e1af80048223)) (q (w 0x12091c0650441 0xab400241278716 0x4b61a980048253 0x12097c3910009) (w 0x238c00241398f42 0x4fe57880048277 0x120a1cbeb0009 0x30c400241459796))))) (q (q (q (q (w 0x52e2dc8004828f 0x120a6cd490009 0x194614414f9696 0x5566a9800482a3) (w 0x399a0abc24b0009 0x19438f415980ca 0x57e20f800482b7 0x120b0c3870009)) (q (w 0x76c0024163853a 0x5ae0fe800482cb 0x120b6c8df0009 0x1964002416f961a) (w 0x5f6175800482f7 0x120c0ccb50009 0xd40024183979e 0x5e60bc8004806b))) (q (q (w 0x12018c0310009 0x57400241858e32 0x61e247800482bb 0x120c5ca550009) (w 0x124002402f805e 0x6360f980048093 0x120c7cd110009 0x21400241958406)) (q (w 0x67e03281ec810b 0x1a2002c1b30009 0x1940b9406980ca 0x186032806082e7) (w 0x23a06ec06501b9 0x1a7c2fb406580ca 0x23e07c80bd017e 0x15c2d5807b01c5)))) (q (q (q (w 0x2fc40e440578626 0x1ee5958167022e 0x34606885210c4d 0x15c31485410de9) (w 0x15e2d585ed0626 0x226a071c41d1279 0x3aa08bc893041e 0x324c06c416786c2)) (q (w 0x171c1fa40d989ae 0x69e447889508d2 0x4ca0b4c1690311 0x83c487405580aa) (w 0x2252099c90d122a 0x83c3fd4117822e 0x99c44d41898ffa 0x1b6a0d4c899112a))) (q (q (w 0x210a068c5e501a2 0x3aa0d7c8490eba 0x842a741b38422 0x8628986990326) (w 0x6d627281f714a1 0x7320dbc3310771 0x5320dec4df027a 0x135c5348c5700a6)) (q (w 0xacc32880d3001a 0x244a029c18b0092 0x21c562418b93da 0x4ac4134087954a) (w 0x624567418b8316 0x3264621818b033a 0x44c0008133027a 0x41c0c1816f06c2)))))))) (q (q (q (q (q (w 0x41e2898699022e 0xcec170819d1411 0x89c1dc81c105f6 0xacc006895b14d2) (w 0x1a54083828b025a 0x45c28d84f91422 0xa1a006c0530422 0x153c542836b09ce)) (q (w 0x66c0ce8e1b015e 0x2a1405340af803a 0x29e26f80290922 0x1c5c09e8603035d) (w 0x13b43e48575039a 0x745c7836a820f 0x2a4c24884df020e 0x45c0ce819b0106))) (q (q (w 0x41e09985130d32 0x2544cb820f1005 0x1c404382610c6e 0x284428989fd022e) (w 0x97400e41138a36 0xbec5d9813f165a 0xa2c159865101a6 0x4113816f02be)) (q (w 0x44c1088106825b 0x84408b800d025a 0x3627c869500a6 0x1d945898f630921) (w 0x14e27687c90036 0x4ec09f8531033a 0x2a4c029410786c2 0x6040bd810706c2)))) (q (q (q (w 0x6140ce81470516 0x6a029c00d023e 0x4ac4874107931e 0x3cc400411384ce) (w 0x1c3479d412b927a 0x4fa096c93f128a 0x4b4089871b0a62 0x4ec0d480530256)) (q (w 0x6040bd818506c2 0x146c3c0800d028e 0x44e096889a80a7 0x226c49f8e1b01ed) (w 0x4fc5968b1304ba 0x2bc05384d681ef 0x6740388d7b01ee 0x13e434a84ed0f92))) (q (q (w 0x152053c13b06c2 0x386c0bf40558282 0xb4c12e805501ee 0x1a6409f8b2d0a62) (w 0x1a5427687c90a26 0x1e003836109f2 0x29c0038107159d 0xa2c06680d3066a)) (q (w 0x47c08e83610276 0x6040a7817b030a 0x1f242898699028e 0x1e006805309da) (w 0x226c49f80f31005 0x20c422e88be801b 0x232c42988c1117a 0x14e1b0811113ba))))) (q (q (q (q (w 0x1560978001044d 0x29e11f82430c01 0x14c053405580aa 0x285a029c00700aa) (w 0x83c462405580ba 0x1bc08b811316fe 0x1c28d87810102 0x64a029c0530422)) (q (w 0x231a034c28500d2 0x23144658883059a 0x1bc0b389dc80df 0x14c003851b0f02) (w 0x7428184da80a7 0x3a40788103101e 0x16841f4809b00f2 0x76446387bd02a6))) (q (q (w 0x1c46288831182 0x1be28d878100a6 0x20611787cf02b1 0x24342f985cb00a9) (w 0x166c507860301fa 0xbec4f980d70da6 0x2644ee8cd1057e 0x11c1408237012e)) (q (w 0x9c411d851b1422 0x90202ac4ed0f36 0x404482ed00a2 0x15400e80e1014a) (w 0x207c3fd804505b2 0x8444db8a9d1272 0x8dc04881a519a2 0x146c50880470502)))) (q (q (w 0x27a43cd82710476 0x116276872704a2 0x1e140dd81d90371 0x1405983bd085e) (w 0x14c3158251008a 0x1c9c00389eb0f52 0x277466882bf06c2 0xa0411b80970132)) (w 0x8ec28d8a11008e 0x1bc276879b04e2 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1794187),(1,136351723864161),(2,56826228947471803238989939),(3,7158205995395027517555),(4,16711606407),(6,138550680092796),(7,68457777381263691712646473134606188592),(9,1581239),(11,1728663),(12,968390481808998553),(13,1581162),(14,14362787926),(15,1950113618595282958),(16,212999),(17,2535598340524258118425578281074736),(18,61147023404444538569972634036977664034),(19,517249969341432039186687958167428707000392),(20,119309226369078),(21,76473745551076383328977010),(22,995413179554685074),(23,14362796167),(24,136901547188390),(25,9298140916072726667290),(26,1499250),(27,986406525491798130),(28,8120967241),(29,12987489712676319395894),(30,963870935370252352),(32,14831853648),(33,9335174016365933805682),(34,76471716247079993169829943),(35,20267409443),(36,16980295873),(37,118211594346631),(39,136903693828161),(41,9150458858955286462579),(43,623996741539562493403622457458),(44,517972787999858726),(45,54979943743502),(46,6107086867),(47,76473745587107379572523122),(48,1950121317726871574),(50,61479310120983581590543893978222313487),(51,324040308940108578148240853980553780310834752652591118),(52,10552015048350904893454),(53,1121513417552896114),(54,2656650932426570391562),(55,7158156454697869664320),(56,16711688298),(57,864754907847589938),(58,309521583517029978667911077894),(59,247604632505755320172889169930),(60,284758551490908690920822325270),(61,626463856500081150324123336854),(62,7261402250729301507741829480767498),(63,247615513317783231496731189254),(64,50180507023905007173686413099050254370),(65,138546183405610),(66,117656066457664),(67,106394770266985300977180711),(68,9335174018014194974874),(70,12953559221),(71,1666431925402918931),(73,968342645871697946),(77,517972787932250150),(79,559615396757690455727971287154),(80,16980091061),(81,1121516718168154259),(83,9335169497370795008115),(84,873796743262683250),(85,139101174407347),(86,14698111115),(88,14563418192),(90,1135043460169924701),(91,66194370739048437453832234),(92,4464575984431777759257),(93,2535598341431173753980246311804957),(97,14698127515),(98,118211594469399),(99,11807033205447031865409),(100,7933018792681987555442),(101,1121520566727778418),(103,1585367134056972342),(104,9335174021863760420978),(106,76473745551076932615422067),(108,626472923554426741629861937267),(109,44535254671375),(110,2535583481010959689023213676052514),(111,76473745551075282676236353),(113,136347495850083),(115,10537361547),(117,12617859226),(118,921065172587917928564853014580),(119,411077715827804150257047833642984221630470),(121,6912663569),(122,819739254552182812),(126,202317388120129),(128,11142315362309909176365),(130,4612172463266599460898),(132,13356577722032647127104),(133,9335174016365934305394),(134,4237642504136547623884727028474177380089012305),(136,16980091037),(137,13209003800233792995443),(139,1135007169373454378),(140,1121515618656944322),(141,117659959230615),(144,121510599205058),(145,1342130966025822218),(147,16980123837),(148,12013690994),(149,136349106503735),(152,986406528108871734),(153,1135026960583049258),(156,1139516821013364889),(161,139104060408001),(162,120410617757835),(163,139101174317210),(165,68312389301861840631775286),(166,139101174431920),(168,168229104672791),(169,864754355071877158),(170,120960977617053),(171,828762948294205575),(173,307039355139001662269479469084),(174,139102919254163),(176,14429905043),(177,1139511322314227851),(178,12282151059),(180,626458113327566614208942604428),(181,1139547061542723736),(182,9335034392130618622098),(184,37481165033586331208130647),(185,282280554353289553171869614098),(186,74960115989458871575576630),(187,9298140903428007329856),(188,1116998822406758552),(189,846776797584769139),(190,986388935117963421),(195,124259243548786),(198,114861309292472126491418722),(199,12148097178),(200,19193348118),(201,19193348110),(202,139101174382764),(203,134698563887196),(207,513458190638579767),(210,54979943743505),(211,517259440192328911824290200913621813887030),(216,247613398103517349159771635746),(217,12617728043),(218,9298140877041338949719),(219,1121502422705283248),(221,14905419600110310195234),(222,968324503527170077),(241,12416630951),(242,11275657350),(253,986341650614378518),(255,4362412057),(256,1585333595798208599),(258,100065222590551),(261,1139547609419292786),(262,68726658138172),(263,563013182521401386),(273,981870490338172944),(282,9187460452737296728210),(283,15975330763532558155790),(285,24696889392),(292,8080642240883341328406),(295,166030618214435),(296,175926222970921),(303,986354845357891606),(319,986406526230118514),(320,432),(322,180238),(330,1017933926738837618),(339,106112603701272),(341,66196141802114400809312278),(359,1841990940500287498),(375,68727262240860),(376,9298023790046486437952),(380,626472923665098192828168077426),(383,9334899244553942261785),(388,9664512081),(393,120410953375858),(396,309521281802273096545872609314),(402,118211594100871),(403,1585335794821431325),(421,1585333595798167632),(438,12987624799772003237975),(448,139104933027954),(459,21475369020),(460,32342455257716895141478406),(461,193520556802065),(466,8356662278288005361759419627749405),(473,139104932561077),(474,1787947744971800582),(488,1747451636638908488),(495,66527366414392),(498,4612231017211466883163),(511,1824007879146037254),(516,134704335839346),(520,9150553451042148909206),(521,226505905512496),(525,1441218405574606903),(528,31133529438102815655477258),(534,14942425704640249831496),(535,50180385232885341968700090921890496518),(539,222653386473487),(542,202317387923504),(544,1751930493898776586),(545,563008783467946044),(556,981902928548782195),(559,68725987016733),(560,66527366348848),(568,37481165033586331208130648),(569,15052993577442018426905),(580,2535548817784198423395765091368994),(584,6510313560),(591,921139219441970303187357696050),(608,12281708608),(609,1139534964968824946),(613,26297162157928486757777430),(628,1540297598853333017),(630,413),(636,420),(639,416),(649,428),(653,424),(679,213014),(692,9003029041347177382002),(698,1121516168412733555),(702,227),(726,1042382087290659613793833115686),(729,6510280784),(730,14497112150),(743,517972787932479526),(744,9298280510623979987059),(754,1139547610090455154),(758,1099002568590942322),(764,6510313552),(765,1139547610761625714),(779,76473708626048742719709299),(780,986406527370879090),(787,1139547609687883890),(799,1134992874849968189),(800,56628540211214),(813,136903627563161),(828,9187464955233519591538),(836,14315123789751604543522),(842,3449143),(843,105560834596928),(844,3514655),(847,100063276458038),(848,990912328974811250),(866,19194372110),(867,21475369016),(872,4362534960),(873,1121530462063755417),(874,3547423),(875,15975704609032015052814),(877,1139547610090717298),(878,1139547610493419634),(884,3186987),(889,1116998272919207993),(896,58830449360938),(901,3547447),(903,8080367511959618904086),(910,1657391190574424112),(919,63779392602162),(920,3547457),(939,3514711),(946,1116992773347344434),(959,3449191),(960,3481959),(969,517973337956999210),(972,13208413755560050876454),(980,3416435),(981,3449203),(988,157236001693722),(990,13208733547967770591296),(994,68725987041368),(998,68725987041360),(1001,981884784526180375),(1006,68725987049560),(1010,1657384043413250121),(1045,114362498007115),(1051,68725986951197),(1066,864771402066083904),(1139,114362766442567),(1191,9664462897),(1198,30226318708690562383929350),(1202,136349643227225),(1213,66524816007216),(1217,68726658039856),(1232,79171683098705),(1237,66528238952536),(1243,1360143716006101034),(1259,11437526296992653131814),(1262,532540),(1265,1288082823433101326),(1269,3408064),(1275,7084400972809869197339),(1278,3514721),(1287,139102919434394),(1288,3481903),(1290,14765744323),(1297,3449175),(1301,100617260548230),(1306,3547439),(1309,1117010367546597430),(1311,3416445),(1326,1135007167763120182),(1338,1134992875118403645),(1339,1612355193964904486),(1340,111060204527687),(1342,7718330464),(1344,116560246309013),(1346,119857237196827),(1352,3481969),(1353,138553096110173),(1358,166030618214438),(1373,252231819058135054),(1402,3481963),(1406,3416427),(1418,1486308278656393226),(1423,1657393389530382384),(1430,120410617782426),(1433,157233853972505),(1466,1630371791766306890),(1471,8120705079),(1483,139104597278924),(1494,1612355193965133894),(1504,118761685704839),(1517,123617277192009961460531234),(1539,53332421566489),(1557,14020088512500852416604),(1569,19193348113),(1599,65289410679054060817121415),(1602,1441220608355999797),(1620,157236001693710),(1638,11437233557518913028111),(1640,532536),(1652,968375087236694151),(1657,1657393389530382401),(1668,14020966716625669070901),(1680,819735406262214710),(1686,139104597016748),(1695,7969961829223346929810),(1697,136905573728423),(1699,1657391190574424129),(1714,136353804386393),(1805,117659959230487),(1807,8043483057952845250653),(1812,83566575018007),(1816,136351656640551),(1891,563016480385097815),(1903,166029477330961),(1949,13208386729564038815799),(1951,111829881506892948152139803),(1959,12148154512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x222c10880c1016d 0x23c02e80050a9e 0x1a7c44a80650166 0x14c3158237008a) (w 0x27ac3d482810c96 0x146c5088047000e 0x277466882bf06c2 0x1e6c03782710476)) (q (w 0x1ba4091404589da 0x156036807880a3 0x173c2cf85a1043a 0x231c3de81d9041e) (w 0x231442988c1119a 0x24fa032c51b0f02 0x12037c939004a 0x26dc21782110166))) (q (q (w 0xbf404c806f03b2 0x94411d823706c2 0x9c44ee8cd1008e 0x1e6c393828100ca) (w 0x1628d8a1109da 0x2dd412c80db0b9d 0x45c44a805b19e6 0x224c44d88830d3e)) (q (w 0x2bf4002884b111e 0x18ac276879b13d6 0xa3c17e82e0800b 0x1c0228004814b) (w 0x1824039400580a6 0x23c07f8399051e 0x7642d2809b00f2 0x220c46088c70f7a)))) (q (q (q (w 0x146c3c088c51196 0xe62003c4f90f56 0x3fc13580590b06 0xa143208069011e) (w 0x2943d585130d32 0x1160d584f90d2a 0x14e12c8253003d 0x1a2202cc211031d)) (q (w 0x20454e405180a2 0x9c44ee86c70606 0x71c055819480d3 0x2ae107801a8103) (w 0x2aa057c7991049 0x146c3c0811300b2 0xf9404140ab8102 0x1704211852b0266))) (q (q (w 0x14c42e3851b15ea 0x1f2449f89391856 0x2ac49e805909da 0x1644db40838102) (w 0x16604681b704c6 0x18c09b82cf08e5 0x2ccc22f841313c6 0x24fc40f891b1082)) (q (w 0x66c02c886d124a 0x6dc1318f4f033a 0x13b404680810106 0x146c50885130d32) (w 0x874200806c80b3 0x8ec03c8f3b0b9e 0xc0c0638a9d0752 0x1c4ee86c7008e))))) (q (q (q (q (w 0x1e6c39380a10766 0x146c3c08a1109da 0x168402a400783b2 0x10042c1821d0356) (w 0x173c28d87811e76 0x25c028405583b2 0x11411d822f00aa 0x1b1c0238303153a)) (q (w 0x1c9c032827113ba 0x146c50884ed0f36 0xadc003804583b2 0x1bc1d9893c800f) (w 0x2774363830706c2 0x1c43688c504e2 0x13b43cd872700b2 0x2040d98116800f))) (q (q (w 0x20ac3804047811a 0x118412c83e908ce 0x146c3c08799175a 0x239c2e740518122) (w 0x2dd402984670846 0xecc44d811719e6 0xd8404880511132 0x220c4ee805b04e2)) (q (w 0x224c34f8895008e 0x2bd4003884b111e 0x13b428d82810f36 0xa9c3fd4005800a) (w 0x1e0c88c4301e2 0x94417e82dd085d 0x2314363839704e2 0x1a023c86d124a)))) (q (q (q (w 0x1e09a85130d32 0x3cec2e7859f00d9 0x7643fe87e300a7 0x136c281880680ab) (w 0x173c2cf83e900da 0x3c4074801b1e76 0x2bc410405983b2 0x1e0402a8059033a)) (q (w 0x153c0788c430a36 0x1ee400e8193012e 0x76409a85130d32 0x11a003c005000e) (w 0x146c50884ed0e4e 0x16609a854f0042 0x76403280a50089 0x153c047800700b2))) (q (q (w 0x1eac34a8005026a 0x674023400789f2 0x2082022c7fb103e 0x5ec0ce82110136) (w 0x1e04093808100aa 0x76404b80f10a36 0x6ac1278852808f 0x14e0ec805280ab)) (q (w 0x24a446380a500d1 0x764023805500a6 0x23c0788097008a 0x153c62180210326) (w 0x28d42768727026a 0x1dfc140870b0daa 0x1400384f90f56 0xafc028849e800f)))))) (q (q (q (q (q (w 0x1b1c4ee827102a2 0x13e43d584ed0e4e 0x2254449869f1106 0x23c21b87b50dfe) (w 0x64c27c87ab0a9e 0xa0436a8005026a 0x11632580071096 0x1e4c06c843b1629)) (q (w 0x5ec10880a70e02 0x11402481270102 0x225444980290d3e 0x23c1da874b01d2) (w 0x25c27c87ab0a9e 0x212c14086d50326 0x1409a80070042 0x108c53c85988043))) (q (q (w 0x2dd412c8255087a 0x13b43cd81170b8e 0x13fc57e84f90efe 0x24444a88930d3e) (w 0x1c0c980211136 0x1409a82810daa 0x6ec07f83fe800b 0x22fc76388ca800f)) (q (w 0x12241004021917a 0x3f423580250b52 0x9c467986c713ba 0xa04398851313fa) (w 0x962e384ed0f36 0xbda014cc8500fd 0x1b1436b404582ae 0x2841d940478daa)))) (q (q (q (w 0x2f405f872e80a7 0x18e04c807480b3 0x70430189f71a59 0x40b18073117a) (w 0x59451588550516 0xa140c980e9026a 0x144c34c80090026 0x57442a40658c96)) (q (w 0x5a2034c0130002 0x22c0d0811101ce 0x15d41f0885501ca 0x4c32d80d502c2) (w 0xc2036c0050012 0x203c301832d1a86 0x22ec23d8c070be2 0x13e43d588bf00da))) (q (q (w 0x2543f5869700a6 0x2403488bd00ca 0x11a032c0050026 0x153a023c28104e2) (w 0x10bc0ad813700b2 0x2a7430181e9045e 0xc40e78d4303ca 0x277413882fb057e)) (q (w 0xa0451a805519a2 0x161407e40598026 0x26402c80698b06 0x243258065008e) (w 0x11e00284ed0f36 0x6341458f3f1179 0x64c07481351456 0x144c34c8013050a))))) (q (q (q (q (w 0x13e43d584ed0f92 0x2c7a02cc4ff15fa 0x96412a815314f2 0x108c10780590122) (w 0x2408488c50d2e 0x13fc57e84ed0f36 0x1400988c7119a 0x70c2e84059808e)) (q (w 0x334417d803103ca 0x1402380590012 0xc600184c08013 0x29f402d827100a1) (w 0x1a448d891d1242 0xc01884ed0f36 0xa0451a801300aa 0x33a2001c0050012))) (q (q (w 0x1e641ef81cf05f6 0x4c46588c7118a 0x185c2db8a748063 0x18b4075817d01fa) (w 0x17dc2fa821101c6 0x7040e7828b04b6 0xd840228ce905ea 0x33444ee827105f6)) (q (w 0x1eac3cd8281146a 0x11dc08a845909f2 0xc4276802f0096 0xc0178bc109be) (w 0x2400284f90efe 0x1601088cc8007 0x262a2837b0885 0x86042894f163d)))) (q (q (q (w 0xa02017c0030069 0x116078803180c2 0x11e368826501b9 0x2e2025c30519a1) (w 0x220c46288cb03b2 0x1463798cd1101e 0x203c44180451189 0x37c022c003006a)) (q (w 0x15f426183810bda 0x334402240598006 0xd402c80658de6 0xaac10240598006) (w 0x82c01f84df013a 0xb40f183390412 0x2241f98b9705f2 0x406880a9141e))) (q (q (w 0x179436d81290056 0x386c00e80530702 0xc01a857d0236 0x16400e805100b2) (w 0x7a015c003006a 0x13b4140879b00d2 0xc182819e803f 0x20842e38104805b)) (q (w 0xb60168807104e 0x10ac23281210d41 0x2a408c83f7006e 0xc4c0c382951a7e) (w 0xde0008003006a 0xb600180310059 0x22342cf842d01d9 0x2f6c07e81bb0f6e))))))) (q (q (q (q (q (q (w 0x27743cd830f06f2 0x171c2768cd103fe 0x202c44988951136 0x114016884b111e) (w 0x15f401b801d1c36 0x18ac0158003006a 0x12c018881e805b 0x1084217404b8006)) (q (w 0x26404b830f06f2 0x33444ee805d146a 0x226c140828503fe 0x223c40588931116) (w 0x12e138804b1096 0x38a407c8303085d 0x49452e4051857e 0x1a402a80511016))) (q (q (w 0x1f4c3cd8a350132 0xa0466889dd003e 0xc01a804b09da 0xb4015804504e2) (w 0xae001803500ca 0x5dc29b810d0f99 0x1f243cd88c10006 0x231c2e388bd09da)) (q (w 0x11c4a5402d919a 0xc49888791c62 0x7470d870e806b 0x222c41681310186) (w 0x223444d8a5d08be 0x5c11a8042808b 0x17ec01b86db08a6 0x15f40c381270c4e)))) (q (q (q (w 0x10e001802b0092 0x3a426f82490ec9 0xa5403d8d3f0516 0x61c26181270626) (w 0x10c00180490afa 0x246a023c02b0026 0x12e40f893d05fe 0x1f7c204819b02d9)) (q (w 0x18407480f10822 0x61c261804701e6 0xa040b580490afa 0xac09380430096) (w 0x5e40ca40478006 0x26ac44c404b8056 0x34fc26f80471126 0x5ac301804b0812))) (q (q (w 0x1242be81870086 0x10e01580130006 0x119417d80911575 0xa2c204851f0c86) (w 0x20dc2798026808f 0x171c4208545064e 0x24fc48d87fb0336 0xa140308095124a)) (q (w 0x1da4140800301e2 0x1f32025c4ed0f92 0x205c29b87c5004e 0x1843f28e1b006e) (w 0x209c40f88190b8e 0x10c009804b1036 0xa04038857d0c56 0xac27687c90f36))))) (q (q (q (q (w 0x69c3e640278006 0x7401b888b0a6e 0x11444684e709e6 0x226c405857d0c56) (w 0x4c01384ed0f92 0x9e001802b0086 0x259448d87c51219 0x7ec48d4037927e)) (q (w 0x7470d8d6500c2 0x15f4021800300ae 0xac00980270502 0x524278807c808b) (w 0x209440c80930f8a 0x3c43e98807104e 0xdc0ec80611c36 0x13e4140877f008a))) (q (q (w 0x4c01380430006 0xc01840378056 0x11dc274801c8063 0x20b444581550262) (w 0x124422f87c50a62 0x223427c8a2309ea 0xdc40588991136 0x4c0018043004e)) (q (w 0x11bc40140278056 0x246a015c5f905de 0x6b40b940378062 0x7642d689d70b06) (w 0x2434763893e8087 0x40c018893d1236 0x1b7420c8046808b 0x141c5cb83e9008f)))) (q (q (q (w 0x40c0448a0f0996 0x17b41458477003a 0xe042f286db01a2 0x7642be80270006) (w 0x128c05d404b918a 0xbbc106840308d2 0x2334178845f106e 0x231c31580030096)) (q (w 0x9fc00e404b9062 0xc4028c0e90206 0x22fc462804b0186 0xfcc023404b8006) (w 0x283c0548507172e 0xe0401380010112 0x1b6c06880510006 0x11e2be80030bca))) (q (q (w 0x27c0a284470ab9 0xc4c05182950152 0xc06580270cf2 0x1c9c31f839680a7) (w 0x7408184ed0062 0x14e023857d00a6 0x9c1898b2d0031 0x166001857d0196)) (q (w 0x246c49c8025127d 0x74018892510da 0x14c061805100b2 0x960258003008e) (w 0x78c01f8d210345 0x141c63f83f3009a 0x404480170296 0x1b6c06881291502)))))) (q (q (q (q (q (w 0x20b4004889b0bca 0x22544468883004e 0x26001857d0196 0x5e08885530c4d) (w 0x3f400785a10911 0x13b44c1879b08d6 0x5c44d85c70632 0x212c31582710012)) (q (w 0x22544468883111e 0x2601280031126 0x4a402f85030215 0x9c00185e50db6) (w 0x22fc01688c4802f 0x7640778030804b 0x264034805500de 0xc0c17e879b1422))) (q (q (w 0x2774276851b003e 0x5c012827119a2 0x7e004862b0afa 0x8c2cf84ed001d) (w 0x9c444d85370b8e 0x223c3158003002e 0x22542be88931116 0x2400f8883111a)) (q (w 0x22fc12f88ca8013 0x7e0bb88be801f 0xa5400083250151 0x15f401380030626) (w 0x97c018893c8003 0x7408180370206 0x11c2011c0090002 0x226409888931476)))) (q (q (q (w 0x192c011888f111a 0x24f2011c0090006 0x3c018819f060e 0x552007c0030206) (w 0x20b4642806300ce 0x1d5c39380fb0a62 0x97c14087dd08be 0x224c51d851309da)) (q (w 0x220c44688991136 0x74007884b111e 0x15f4001802300ae 0x13ac4ae400f8012) (w 0x10d4238803914ee 0x40c07f801d0192 0x13e4018877f01d2 0x22fc46588c503b2))) (q (q (w 0x2401380031182 0x40403b40238c96 0x24f417e80970062 0x2dfc668805b04a2) (w 0x1c9c063806900aa 0x146c50884ed0f36 0x6c2011c0090046 0x5d46a384eb0b96)) (q (w 0x10d418a83110072 0xc261801919a2 0x212c325857d004e 0x224c44c8895111e) (w 0x72012c4ed0f36 0x2264449802502e2 0x8c4478883111a 0x8e00480030c96))))) (q (q (q (q (w 0x10d40a4844107a1 0x7407480c90126 0x1401884eb09e2 0x233446288bd003e) (w 0x214c46088bf1196 0x8c00480270006 0xc0c0034005801e 0xc408080931a12)) (q (w 0x252c48980b5006a 0x24f443c89211286 0x284427687271262 0x1e022801d0a36) (w 0x24fa00fcccd0509 0x21b448680330052 0x962768727124a 0xa634a80030085))) (q (q (w 0x3fc01480251235 0x994135801f01f2 0x1c183897b0836 0x28fc0028045003a) (w 0x1a54276872713d6 0x24007802309f2 0x13c41d280f4800b 0x222c0d287c50fce)) (q (w 0x220c44688991136 0x13b4002884b111e 0x24013800f0046 0x18640a34005805e) (w 0x140248003015a 0x9cc11185f8800f 0x146c548843d129e 0x1ec08780a88013)))) (q (q (q (w 0x9c1898007052a 0x12400184c3024e 0x1c741844007800a 0x2409c814d04c6) (w 0x130c00c85c50baa 0xec095851b1522 0x4c27687690332 0x15f400380170092)) (q (w 0x9c002819d0006 0x1f840de84908013 0x310a007c7f50fe6 0x14c4007839b150a) (w 0x6740cc80090286 0xa0436a8049004e 0x15f400384ed0ed2 0x6740134007800a))) (q (q (w 0x2a440104009800a 0x141d3851b0bf2 0x20b40818060802f 0x1400980031082) (w 0x4c2a2800c8033 0xc44d0401f800a 0x7c06780170206 0x144c14089fd0032)) (q (w 0x24003801b040a 0x140098001003a 0x1b4c0cb800c8003 0xcdc00480070026) (w 0x36002801b004e 0x15a410286030055 0x6c2be800d003a 0x9c001833700d6)))))))) (q (q (q (w 0x2a4c00480050026 0x3b7a001c0070002 0x28d413980cf010e 0x144c140800f13fa) (w 0x1c0008a930012 0xdb2006c0050026 0x81428981b513fa 0x2a4c001800d003a)) (q (w 0x1c00280130002 0x9c00281990012 0x2001c00b0003 0xf1400040058792) (w 0x260088000800f 0x2005c0150001 0x215c000400d878e 0x4646e8000801f))) (q (q (w 0x446c80411429 0x234406282848027 0x160008007000a 0x32a402d803d110d) (w 0x142898699097e 0x4400080090016 0x2c42da4005801e 0x66445c400f8002)) (q (w 0x23bc26f8e1f009e 0x27f41a585b30bf2 0x235460388130a26 0x119c46c800f0026) (w 0x4002809108ca 0x1c00580030012 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h39 h55 h56 h59 h61 h79 h80 h95 h103 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z244,Z4034,Z244,Z244⟩,Z1225,Z2086,Z3317⟩,⟨⟨(R u15 Z530 15),Z4121,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1398,Z2258,Z3572⟩,⟨(R u80 Z710 80),Z1525,(R u34 (R u18 Z2551 18) 34),Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3935 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,Z1850,Z3003⟩,⟨⟨Z353,Z4052,Z353,Z353⟩,Z1260,(R u34 Z2128 34),Z3352⟩,⟨⟨Z565,(R Z4139 u112 112),Z565,Z565⟩,Z1424,Z2309,Z3603⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1547,(R u56 Z2654 56),Z3830⟩⟩,⟨⟨⟨Z141,(R Z3955 u115 115),Z141,Z141⟩,(R u82 Z1108 82),(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2172,Z3445⟩,⟨⟨Z628,(R Z4159 u117 117),Z628,Z628⟩,Z1452,Z2343,Z3642⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3997,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u119 (R u103 Z2000 103) 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),(R Z4091 u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3496⟩,⟨(R Z665 u79 79),Z1500,(R u63 Z2388 63),Z3739⟩,⟨Z951,(R u98 Z1739 98),(R u56 Z2878 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u34 Z1813 34),Z2969⟩,⟨⟨Z276,Z4039,Z276,Z276⟩,(R (R Z1233 u87 87) u120 120),Z2096,Z3323⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,Z1402,(R Z2270 u112 112),Z3578⟩,⟨Z722,Z1529,(R u98 (R u82 Z2577 82) 98),Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1075 u87 87) u117 117),(R Z1875 u39 39),Z3017⟩,⟨⟨(R Z379 u16 16),Z4057,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1274,(R u34 Z2137 34),Z3395⟩,⟨⟨(R Z590 u16 16),(R Z4143 u117 117),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1428,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,(R u56 Z2665 56),Z3835⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R u82 Z1115 82),(R u98 Z1937 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3458⟩,⟨⟨(R u15 Z633 15),Z4166,(R u15 Z633 15),(R u15 Z633 15)⟩,(R Z1468 u31 31),Z2354,Z3663⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1694 65) 98),(R u56 Z2756 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 (R u23 Z1186 23) 56),(R u56 Z2025 56),(R u63 Z3235 63)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1369,Z2233,Z3510⟩,⟨(R Z670 u79 79),Z1504,(R u63 (R u15 Z2401 15) 63),Z3758⟩,⟨Z970,Z1746,(R u56 (R Z2884 u55 55) 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3926,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,(R u98 Z1827 98),Z2989⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,Z1242,Z2109,Z3328⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,Z1407,Z2281,Z3589⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1535,Z2598,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u103 Z1893 103),Z3091⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1283,(R u98 Z2152 98),Z3412⟩,⟨⟨(R u80 Z604 80),Z4149,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1433,Z2329,Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1631 u16 16) u31 31),(R (R Z2695 u115 115) u120 120),Z3841⟩⟩,⟨⟨⟨Z185,Z3986,Z185,Z185⟩,Z1126,(R u98 Z1944 98),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),Z2205,Z3464⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),Z2364,Z3704⟩,⟨(R u23 Z922 23),(R u34 Z1719 34),(R u56 Z2768 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4007 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u56 (R u23 Z1191 23) 56),(R u103 Z2041 103),(R u63 Z3267 63)⟩,⟨⟨(R u15 Z518 15),Z4101,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1388 u95 95),Z2240,Z3538⟩,⟨Z690,Z1510,(R Z2459 u16 16),Z3763⟩,⟨(R u18 Z983 18),(R u103 Z1777 103),(R (R Z2933 u59 59) u61 61),Z3907⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3931 u112 112),Z88,Z88⟩,(R u23 Z1037 23),(R u98 Z1837 98),Z2994⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z4048,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,Z1251,Z2116,Z3337⟩,⟨⟨(R Z560 u79 79),(R Z4134 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1415,(R Z2299 u61 61),Z3595⟩,⟨(R u80 Z815 80),Z1540,(R (R Z2620 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),(R u34 Z1910 34),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z414 1),Z4066,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3432⟩,⟨⟨(R u15 Z620 15),(R (R Z4153 u115 115) u117 117),(R u15 Z620 15),(R u15 Z620 15)⟩,Z1441,Z2333,Z3635⟩,⟨(R u18 Z890 18),(R (R Z1654 u95 95) u128 128),Z2710,Z3854⟩⟩,⟨⟨⟨Z194,Z3991,Z194,Z194⟩,(R u23 Z1141 23),Z1955,Z3220⟩,⟨⟨(R u65 Z450 65),(R Z4086 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,(R Z2220 u123 123),Z3489⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),(R Z2376 u112 112),Z3724⟩,⟨(R u23 Z935 23),(R u98 Z1732 98),(R (R Z2802 u117 117) u120 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1199,Z2067,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z524 15),Z4116,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1393 u95 95) u123 123),Z2247,Z3543⟩,⟨(R u80 Z698 80),Z1515,Z2511,Z3774⟩,⟨Z995,(R Z1796 u115 115),Z2948,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3917,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u34 Z1810 34),Z2965⟩,⟨⟨(R Z270 u2 2),Z4035,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1230 u87 87) u120 120),Z2088,Z3318⟩,⟨⟨(R u15 Z531 15),Z4122,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1399,Z2259,Z3574⟩,⟨(R u80 Z711 80),Z1526,(R u34 (R u18 Z2557 18) 34),Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,Z1852,Z3004⟩,⟨⟨Z363,Z4054,Z363,Z363⟩,Z1262,(R u34 Z2131 34),Z3353⟩,⟨⟨Z574,(R Z4140 u112 112),Z574,Z574⟩,Z1425,Z2311,Z3604⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1551,Z2655,Z3831⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z3956 u117 117),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u82 Z1109 82),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),Z2174,Z3451⟩,⟨⟨(R u15 Z630 15),(R Z4160 u117 117),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1453,Z2344,Z3644⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R u119 (R u103 Z2003 103) 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z507 u66 66),(R Z4092 u115 115),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3498⟩,⟨(R Z666 u79 79),Z1501,(R u63 (R u15 Z2392 15) 63),Z3745⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1740 98),(R u56 (R Z2880 u55 55) 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1011 82),(R u34 Z1814 34),Z2971⟩,⟨⟨Z277,Z4040,Z277,Z277⟩,Z1235,Z2102,Z3324⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,Z1403,(R Z2271 u112 112),Z3579⟩,⟨(R u15 Z735 15),Z1530,(R u98 (R u82 Z2583 82) 98),Z3805⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u103 Z1880 103),Z3071⟩,⟨⟨(R u80 Z387 80),Z4058,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1277,(R u98 Z2145 98),Z3397⟩,⟨⟨(R u80 Z592 80),(R Z4144 u117 117),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1429,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1628 u31 31),Z2671,Z3837⟩⟩,⟨⟨⟨Z174,Z3983,Z174,Z174⟩,(R u82 Z1119 82),(R u98 Z1938 98),Z3177⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3460⟩,⟨⟨(R u15 Z634 15),Z4167,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3665⟩,⟨(R u82 Z914 82),(R u98 (R u65 Z1695 65) 98),(R u56 Z2757 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4003,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1187 23),(R u56 Z2028 56),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z513 15),Z4098,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1370,Z2235,Z3517⟩,⟨Z671,Z1506,Z2446,Z3759⟩,⟨(R u18 Z972 18),Z1754,Z2912,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1025 23),(R u98 Z1828 98),Z2990⟩,⟨⟨(R u15 Z302 15),(R Z4044 u115 115),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1245,Z2112,Z3331⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,Z1411,Z2283,Z3591⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1536,(R (R Z2615 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),(R Z1903 u117 117),(R Z3092 u59 59)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,Z1285,(R u98 Z2154 98),Z3417⟩,⟨⟨Z615,Z4150,Z615,Z615⟩,Z1437,Z2330,Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),(R u80 Z1644 80),(R (R Z2696 u115 115) u120 120),Z3847⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,(R u23 Z1130 23),(R u98 Z1948 98),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2211,Z3465⟩,⟨Z650,Z1478,Z2365,Z3716⟩,⟨(R u23 Z924 23),(R u34 (R Z1729 u2 2) 34),Z2778,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4008 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u56 (R u23 Z1192 23) 56),(R u103 Z2044 103),(R u63 Z3268 63)⟩,⟨⟨(R u15 Z519 15),Z4102,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3539⟩,⟨(R Z693 u16 16),Z1512,(R Z2460 u16 16),Z3764⟩,⟨(R u18 Z984 18),(R u103 Z1779 103),(R (R Z2934 u59 59) u61 61),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3932,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1038 23),(R u98 Z1839 98),Z2995⟩,⟨⟨(R u103 Z330 103),Z4049,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1254,(R u34 Z2119 34),Z3339⟩,⟨⟨(R Z561 u79 79),(R (R Z4135 u112 112) u115 115),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1418,(R Z2300 u61 61),Z3596⟩,⟨(R u80 Z817 80),Z1541,Z2647,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3952 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1095 18),(R u34 Z1911 34),Z3112⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3434⟩,⟨⟨(R u15 Z621 15),(R Z4155 u115 115),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1444,Z2339,Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),Z1659,Z2719,Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u119 (R u103 Z1987 103) 119),Z3222⟩,⟨⟨(R u65 Z452 65),Z4088,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R Z2377 u112 112),Z3726⟩,⟨(R u23 Z936 23),(R u98 Z1735 98),(R u56 Z2871 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4014,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u56 Z1200 56),Z2076,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u15 Z525 15),Z4117,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1394,Z2252,Z3553⟩,⟨(R u80 Z700 80),Z1516,Z2512,Z3784⟩,⟨(R u82 Z997 82),Z1799,(R (R Z2959 u123 123) u125 125),(R Z3912 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u34 Z1811 34),Z2966⟩,⟨⟨(R Z272 u2 2),Z4036,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1231 u87 87) u120 120),Z2091,Z3319⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,Z1400,Z2265,Z3575⟩,⟨(R u80 Z713 80),Z1527,(R u34 (R u18 Z2560 18) 34),Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1071 u87 87) u117 117),Z1872,Z3015⟩,⟨⟨(R Z377 u16 16),Z4055,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1265,(R u34 Z2134 34),Z3375⟩,⟨⟨Z575,(R Z4141 u115 115),Z575,Z575⟩,Z1426,Z2320,Z3613⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1552,Z2656,Z3832⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3958,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1113 82),(R u34 Z1924 34),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z426 1),(R Z4073 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3452⟩,⟨⟨(R u15 Z631 15),(R Z4161 u117 117),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1455,Z2345,Z3651⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1689 65) 98),Z2753,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3999 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1184 23),(R (R u103 Z2006 103) u111 111),(R Z3228 u125 125)⟩,⟨⟨(R Z509 u66 66),(R Z4093 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3500⟩,⟨(R Z667 u79 79),Z1502,(R u63 Z2394 63),Z3749⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1742 98),(R u56 (R Z2881 u55 55) 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R u34 Z1815 34),Z2977⟩,⟨⟨Z288,(R Z4041 u112 112),Z288,Z288⟩,Z1236,Z2103,Z3325⟩,⟨⟨Z546,(R Z4127 u115 115),Z546,Z546⟩,Z1404,(R Z2275 u112 112),Z3582⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1533,(R u98 (R u82 Z2586 82) 98),Z3806⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),(R u103 Z1882 103),Z3086⟩,⟨⟨(R u80 Z393 80),(R Z4059 u115 115),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1280,(R u98 Z2148 98),Z3399⟩,⟨⟨(R u80 Z597 80),Z4147,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1430,(R Z2327 u125 125),Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1629 u16 16) u31 31),Z2693,Z3839⟩⟩,⟨⟨⟨Z176,Z3984,Z176,Z176⟩,(R u82 Z1120 82),(R u98 Z1942 98),Z3196⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),Z2198,Z3462⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),Z2362,Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1714 34),Z2762,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4005 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 (R u23 Z1189 23) 56),Z2029,(R u63 Z3265 63)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1375,Z2236,Z3524⟩,⟨Z678,Z1507,Z2456,Z3760⟩,⟨(R u18 Z973 18),(R Z1768 u39 39),Z2921,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u23 Z1027 23),(R u98 Z1829 98),Z2991⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R Z4045 u117 117),(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,Z1247,Z2114,Z3333⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,Z1412,Z2294,Z3593⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1538,(R (R Z2616 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z1905,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1286,(R u98 Z2157 98),Z3424⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1438,Z2331,Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),(R u80 Z1646 80),Z2706,Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3988,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z1132 23),(R u98 Z1949 98),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z651,Z1479,Z2374,Z3719⟩,⟨Z926,(R u98 Z1730 98),Z2799,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1196,(R (R Z2063 u112 112) u120 120),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,(R (R Z1390 u95 95) u123 123),Z2242,Z3540⟩,⟨(R Z694 u16 16),Z1513,Z2488,Z3765⟩,⟨(R u18 Z985 18),Z1781,(R (R Z2935 u59 59) u61 61),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u23 Z1039 23),(R u98 Z1840 98),Z2997⟩,⟨⟨(R u103 Z333 103),Z4050,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1256,(R u34 Z2122 34),Z3341⟩,⟨⟨(R Z563 u79 79),(R (R Z4136 u112 112) u117 117),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1420,(R Z2302 u61 61),Z3601⟩,⟨(R u80 Z820 80),Z1542,(R u56 Z2652 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),(R u34 Z1912 34),Z3113⟩,⟨⟨(R u1 Z420 1),Z4069,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3437⟩,⟨⟨(R u15 Z622 15),(R Z4156 u115 115),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1446,Z2341,Z3639⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3995,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u119 (R u103 Z1990 103) 119),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z472,Z4089,Z472,Z472⟩,Z1349,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z663,(R Z1498 u125 125),(R Z2381 u112 112),Z3733⟩,⟨Z937,(R u98 Z1736 98),(R u56 Z2872 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4015,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u56 Z1202 56),Z2080,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z528,(R Z4118 u115 115),Z528,Z528⟩,Z1395,Z2253,Z3559⟩,⟨(R u80 Z701 80),Z1519,(R (R Z2537 u115 115) u117 117),Z3786⟩,⟨(R u82 Z998 82),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R Z3913 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u34 Z1812 34),Z2968⟩,⟨⟨Z275,Z4037,Z275,Z275⟩,(R (R Z1232 u87 87) u120 120),Z2093,Z3321⟩,⟨⟨Z536,(R Z4124 u112 112),Z536,Z536⟩,Z1401,Z2269,Z3577⟩,⟨Z716,Z1528,(R u34 (R u18 Z2561 18) 34),Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3939,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1072 u87 87) u117 117),(R Z1874 u39 39),Z3016⟩,⟨⟨(R Z378 u16 16),(R Z4056 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1273,(R u34 Z2135 34),Z3380⟩,⟨⟨(R Z588 u16 16),(R Z4142 u115 115),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1427,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨Z830,Z1606,(R u56 Z2664 56),Z3833⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R u82 Z1114 82),(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z429,(R Z4074 u117 117),Z429,Z429⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3456⟩,⟨⟨(R u15 Z632 15),Z4165,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1464,Z2351,Z3661⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1692 65) 98),(R u56 Z2755 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4000 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1185 23),Z2011,(R Z3229 u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4094 u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3505⟩,⟨(R Z668 u79 79),Z1503,(R u63 (R u15 Z2398 15) 63),Z3756⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 (R Z1745 u66 66) 98),(R u56 (R Z2883 u55 55) 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1021,(R u98 Z1826 98),Z2978⟩,⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,Z2106,Z3327⟩,⟨⟨Z547,(R Z4128 u117 117),Z547,Z547⟩,Z1406,Z2276,Z3585⟩,⟨(R (R u15 Z746 15) u16 16),Z1534,(R u98 (R u82 Z2587 82) 98),Z3809⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z1887,Z3087⟩,⟨⟨(R u80 Z399 80),(R Z4060 u117 117),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1282,(R u98 Z2151 98),Z3408⟩,⟨⟨(R u80 Z598 80),Z4148,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1630 u16 16) u31 31),(R (R Z2694 u115 115) u120 120),Z3840⟩⟩,⟨⟨⟨Z184,Z3985,Z184,Z184⟩,(R u82 Z1121 82),(R u98 Z1943 98),Z3197⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),Z2200,Z3463⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2363,Z3697⟩,⟨Z917,(R u34 Z1715 34),(R u56 Z2767 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4006 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1190 23),(R u56 Z2031 56),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u15 Z517 15),Z4100,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1381,Z2239,Z3536⟩,⟨Z680,Z1509,(R Z2458 u16 16),Z3762⟩,⟨(R u18 Z981 18),(R Z1769 u39 39),Z2922,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3930,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1032,(R u98 Z1836 98),Z2992⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z4047,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,Z1248,Z2115,Z3335⟩,⟨⟨(R Z559 u79 79),(R Z4133 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1413,(R Z2297 u61 61),Z3594⟩,⟨(R u80 Z814 80),Z1539,(R (R Z2619 u55 55) u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1093 18),(R u34 Z1906 34),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R u98 Z2158 98),Z3427⟩,⟨⟨(R u15 Z619 15),Z4152,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1439,Z2332,Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),(R u80 Z1649 80),Z2707,Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3990,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1135 23),(R u98 Z1950 98),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4085 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),Z2375,Z3722⟩,⟨(R u23 Z934 23),(R u98 Z1731 98),(R (R Z2800 u117 117) u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u56 Z1197 56),Z2064,(R u63 Z3270 63)⟩,⟨⟨Z522,(R Z4115 u112 112),Z522,Z522⟩,(R (R Z1392 u95 95) u123 123),Z2243,Z3542⟩,⟨(R Z695 u16 16),Z1514,Z2499,Z3773⟩,⟨(R u18 Z986 18),(R u103 Z1790 103),(R (R Z2938 u59 59) u61 61),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3934 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1043,(R u98 Z1841 98),Z2998⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4051,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1259,(R u34 Z2125 34),Z3351⟩,⟨⟨(R Z564 u79 79),(R Z4138 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1421,Z2307,Z3602⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1546,(R u56 Z2653 56),Z3829⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,(R u82 Z1107 82),(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4070 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2170,Z3439⟩,⟨⟨Z626,(R Z4157 u115 115),Z626,Z626⟩,Z1447,Z2342,Z3641⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3996,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u119 (R u103 Z1996 103) 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z478,Z4090,Z478,Z478⟩,Z1355,Z2223,Z3495⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3735⟩,⟨Z941,(R u98 Z1737 98),(R u56 Z2875 56),Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1222,Z2083,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z529 15),(R Z4119 u117 117),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1397,Z2257,Z3560⟩,⟨Z704,Z1521,Z2541,Z3787⟩,⟨(R u82 Z999 82),(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
