import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11289920815357093109778) (lf 136903762043081) (lf 3342709)) (node (lf 5570453523) (lf 35738222026805) (lf 57731273482279) (lf 126456722931776)) (node (lf 88521223397525) (lf 7047094345) (lf 138554573168844) (lf 88521223397525)) (node (lf 32438747504683) (lf 63228026200147) (lf 136905574121688) (lf 32438747504683))) (node (node (lf 84122371432583) (lf 4094107701) (lf 14832853147) (lf 1245208)) (node (lf 47832447000599) (lf 103916399665309) (lf 66527500755017) (lf 138553901154406)) (node (lf 2214830097) (lf 7181393995) (lf 64329148555347) (lf 2214830097)) (node (lf 4094042157) (lf 5973385299) (lf 139104127525053) (lf 4094042157))) (node (node (lf 13624369291) (lf 30790016974886) (lf 8389369885) (lf 126454307012636)) (node (lf 48932092846103) (lf 35737953509409) (lf 1080992019110232232) (lf 48932092846103)) (node (lf 1368103) (lf 14832738507) (lf 2007157) (lf 1368103)) (node (lf 35737416622097) (lf 1761367) (lf 3178789) (lf 35737416622097))) (node (node (lf 114910844559501) (lf 66524816023593) (lf 6241787937) (lf 119858445107246)) (node (lf 50031738707979) (lf 14228750536) (lf 1062978719843958954) (lf 50031738707979)) (node (lf 819750800968704134) (lf 663625) (lf 136905641074869) (lf 819750800968704134)) (node (lf 132504104607913) (lf 972895731106496662) (lf 3342661) (lf 132504104607913)))) (node (node (node (lf 9799024774) (lf 102816485367955) (lf 136903761928345) (lf 83572547584016)) (node (lf 10403111059) (lf 33539064504349) (lf 56631426072614) (lf 138551351017536)) (node (lf 121508719763613) (lf 15638012103) (lf 62129655578672) (lf 121508719763613)) (node (lf 58827026554891) (lf 12470404365078758055954) (lf 2072701) (lf 58827026554891))) (node (node (lf 92919001391241) (lf 7852236853) (lf 14698504347) (lf 117657945423896)) (node (lf 100615582834835) (lf 139101174472885) (lf 13282196222757367775272) (lf 133057014022256)) (node (lf 4362346513) (lf 129207314784459) (lf 63779392733234) (lf 4362346513)) (node (lf 1433647) (lf 6241820693) (lf 139104060407996) (lf 1433647))) (node (node (lf 112709673787531) (lf 100617327796375) (lf 121510733389981) (lf 1425454)) (node (lf 119307817394325) (lf 35737886392352) (lf 58830516477995) (lf 119307817394325)) (node (lf 56628540137479) (lf 15906513101) (lf 68727597867061) (lf 56628540137479)) (node (lf 62125695672337) (lf 48384350765126) (lf 3326245) (lf 62125695672337))) (node (node (lf 114910844690577) (lf 32989308665898) (lf 6174670880) (lf 128655075131446)) (node (lf 120407060603027) (lf 56630687899719) (lf 68726792478797) (lf 120407060603027)) (node (lf 3288670247) (lf 7583965201) (lf 1135041812513849524) (lf 3288670247)) (node (lf 1080969475564880040) (lf 8120901719) (lf 3342667) (lf 1080969475564880040)))) (node (node (node (lf 2617434119) (lf 133603213631667) (lf 1794139) (lf 105562780467216)) (node (lf 14161240211) (lf 35738221977629) (lf 127008828350631) (lf 126458467762266)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 132507057856689) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 118211795902611) (lf 68726792364093) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 6241869901) (lf 131951596797976)) (node (lf 118209782161559) (lf 1135012671898730676) (lf 136904835915977) (lf 138555109113976)) (node (lf 106113677861009) (lf 128657491845258) (lf 134706483716275) (lf 106113677861009)) (node (lf 97318524510375) (lf 14295916693) (lf 3227907) (lf 97318524510375))) (node (node (lf 112159850864778) (lf 100617260679318) (lf 1135028616763703500) (lf 1753174)) (node (lf 972865490711134356) (lf 12953551008) (lf 58830449360938) (lf 972865490711134356)) (node (lf 127005338443943) (lf 15906480269) (lf 139104933028083) (lf 127005338443943)) (node (lf 62126769446929) (lf 14564384979) (lf 3309867) (lf 62126769446929))) (node (node (lf 936845490254913676) (lf 103916399648939) (lf 194620672491619) (lf 105565599039546)) (node (lf 120409073868939) (lf 127008023060679) (lf 13429788191944845393964) (lf 120409073868939)) (node (lf 11879653543) (lf 132505178546321) (lf 66528306077753) (lf 11879653543)) (node (lf 1466419) (lf 8120901717) (lf 3318163) (lf 1466419)))) (node (node (node (lf 11208417415) (lf 1089971177462849682) (lf 50583642456090) (lf 131951059927056)) (node (lf 117108525703317) (lf 68723839311901) (lf 127008761233574) (lf 138553095848026)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 132506990543024) (lf 8117414157133615890572)) (node (lf 128655344124075) (lf 981902380739747986) (lf 68726725247036) (lf 128655344124075))) (node (node (lf 10403029131) (lf 1499191) (lf 8389369941) (lf 102265050841116)) (node (lf 963853893275631750) (lf 1581121) (lf 136905372803241) (lf 963853893275631750)) (node (lf 105563922038928) (lf 6241787981) (lf 134156727894194) (lf 105563922038928)) (node (lf 11745444006) (lf 16443482325) (lf 3350935) (lf 11745444006))) (node (node (lf 385041) (lf 66524816023607) (lf 1794263) (lf 1966192)) (node (lf 1269787) (lf 178126521466952) (lf 129207851638955) (lf 1269787)) (node (lf 100617059360903) (lf 5369315398) (lf 139104664576181) (lf 100617059360903)) (node (lf 106114751783057) (lf 14430134471) (lf 3350935) (lf 106114751783057))) (node (node (lf 3422740499) (lf 103366643826842) (lf 15705358563) (lf 136351925076026)) (node (lf 981886983751221386) (lf 117661167575174) (lf 139104396091597) (lf 981886983751221386)) (node (lf 15637815465) (lf 131955422724240) (lf 66528238960696) (lf 15637815465)) (node (lf 32439284424723) (lf 8120901657) (lf 3309929) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 119311441666201) (lf 3252619)) (node (lf 10403094675) (lf 35738222026797) (lf 57181517660230) (lf 128655746220096)) (node (lf 121506840682651) (lf 7047159881) (lf 1974385) (lf 121506840682651)) (node (lf 58827831877675) (lf 63228026216531) (lf 16712106216) (lf 58827831877675))) (node (node (lf 92918464454791) (lf 3825639445) (lf 121510733373595) (lf 100065759117336)) (node (lf 47832446984211) (lf 139100906021045) (lf 66528037642313) (lf 131957099724906)) (node (lf 4362346525) (lf 6107521035) (lf 64329148555315) (lf 4362346525)) (node (lf 3288702989) (lf 7852466261) (lf 139104597410012) (lf 3288702989))) (node (node (lf 13624500363) (lf 30790016974870) (lf 139103053766869) (lf 131951865233436)) (node (lf 3246879176145877778452) (lf 35738154893360) (lf 1117020816129196200) (lf 3246879176145877778452)) (node (lf 30239724216359) (lf 15906480331) (lf 68727597867123) (lf 30239724216359)) (node (lf 62126769446959) (lf 48934106587159) (lf 3227941) (lf 62126769446959))) (node (node (lf 97317584773257) (lf 66524816023577) (lf 5973352481) (lf 102266795671606)) (node (lf 10404224881745549475850) (lf 1630279) (lf 129207784521898) (lf 10404224881745549475850)) (node (lf 1035923583082487942) (lf 7583965257) (lf 139104664330421) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 1777753) (lf 3342663) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 133603213615283) (lf 1117012018962530504) (lf 85771570872336)) (node (lf 12013723795) (lf 68723570860085) (lf 128108608643271) (lf 131955757547606)) (node (lf 103914386137229) (lf 13490512009) (lf 62129655382064) (lf 103914386137229)) (node (lf 10994520702001000833034) (lf 12470512451469814947858) (lf 68727329366109) (lf 10994520702001000833034))) (node (node (lf 110511187435657) (lf 12685058227) (lf 990912328639266970) (lf 119856968712216)) (node (lf 118207768879251) (lf 139101174472861) (lf 136905372803303) (lf 136355548954736)) (node (lf 88521223381137) (lf 129207314768011) (lf 63779392602162) (lf 88521223381137)) (node (lf 26941189349415) (lf 14564368595) (lf 3162371) (lf 26941189349415))) (node (node (lf 112710479093899) (lf 12282380454) (lf 139103053766813) (lf 1490998)) (node (lf 119307280490633) (lf 106115557105825) (lf 59380809351242) (lf 119307280490633)) (node (lf 10847144907794660253702) (lf 14027432077) (lf 13724918087124272185396) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 48384350765078) (lf 3162407) (lf 35737416572945))) (node (node (lf 792721505079361672) (lf 32989308665882) (lf 5906235424) (lf 131953610063926)) (node (lf 102814874558603) (lf 6912925767) (lf 68727060930637) (lf 102814874558603)) (node (lf 7046766631) (lf 7583965257) (lf 1135043461982617780) (lf 7046766631)) (node (lf 1080961229026295952) (lf 5973401625) (lf 3162451) (lf 1080961229026295952)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 51133398278219) (lf 119856431841296)) (node (lf 14161436819) (lf 68723839311925) (lf 127558852821190) (lf 128657491050586)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 132507057660081) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 133605361361107) (lf 68727262249052) (lf 129204361715851))) (node (node (lf 221195) (lf 16443220149) (lf 8389369947) (lf 136349643374616)) (node (lf 118209782145171) (lf 1135012671898730652) (lf 136904835915945) (lf 118209782145171)) (node (lf 88521156264080) (lf 1679437) (lf 134706483585203) (lf 88521156264080)) (node (lf 96768768688294) (lf 14832836821) (lf 3285391) (lf 96768768688294))) (node (node (lf 112160656171146) (lf 35737953558581) (lf 995415378645057692) (lf 1785946)) (node (lf 972861642219094152) (lf 106115489988768) (lf 130307900334283) (lf 972861642219094152)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 136905641320661) (lf 100616656707719)) (node (lf 106114751783081) (lf 119311441748119) (lf 3162419) (lf 106114751783081))) (node (node (lf 936845490254913672) (lf 103916399648923) (lf 194621209362531) (lf 119859250413626)) (node (lf 981870491076804746) (lf 118210990497927) (lf 139104396091627) (lf 981870491076804746)) (node (lf 11342766217) (lf 131955422757064) (lf 66528305946681) (lf 11342766217)) (node (lf 32439284441139) (lf 5973385241) (lf 3162467) (lf 32439284441139)))) (node (node (node (lf 13355901063) (lf 1089973376486105234) (lf 50583642390554) (lf 136349106503696)) (node (lf 954862087250813074) (lf 106115557187765) (lf 1908841) (lf 128658296356966)) (node (lf 1318945) (lf 1663051) (lf 132506722107568) (lf 1318945)) (node (lf 128654538793098) (lf 1089988771796639890) (lf 139104664527069) (lf 128654538793098))) (node (node (lf 11476770955) (lf 31339772796967) (lf 6241820701) (lf 105563585773596)) (node (lf 963870385950048390) (lf 35738222010417) (lf 132506789159081) (lf 963870385950048390)) (node (lf 160532187676712) (lf 5436448781) (lf 134156727763122) (lf 160532187676712)) (node (lf 1450033) (lf 14832803989) (lf 3162391) (lf 1450033))) (node (node (lf 385035) (lf 66524279136281) (lf 1786070) (lf 1982578)) (node (lf 32437539397651) (lf 1679561) (lf 129758144512202) (lf 32437539397651)) (node (lf 127005875364007) (lf 1712209) (lf 134706483601589) (lf 127005875364007)) (node (lf 132504104607919) (lf 14430134423) (lf 3178821) (lf 132504104607919))) (node (node (lf 5570224147) (lf 103366643761306) (lf 16242229475) (lf 138550948364346)) (node (lf 1286173) (lf 126457260597382) (lf 138554573168874) (lf 1286173)) (node (lf 15637749897) (lf 1728595) (lf 66528238829624) (lf 15637749897)) (node (lf 63225878470707) (lf 103972048106303450790821912) (lf 3244397) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 136903762043033) (lf 3187075)) (node (lf 12013707411) (lf 35738222026781) (lf 57181517660198) (lf 131954281152576)) (node (lf 103914386186389) (lf 14027399367) (lf 62129454063665) (lf 103914386186389)) (node (lf 32438747488267) (lf 63227757748243) (lf 16712106200) (lf 32438747488267))) (node (node (lf 92919001325703) (lf 7852204085) (lf 14698569931) (lf 102264782405656)) (node (lf 47832446984199) (lf 139100906021021) (lf 66528037642281) (lf 136355146301546)) (node (lf 2214797329) (lf 7181262859) (lf 64329148424243) (lf 2214797329)) (node (lf 7315267629) (lf 5973385237) (lf 139104597409980) (lf 7315267629))) (node (node (lf 909820593553113227) (lf 30790016876566) (lf 121510733455517) (lf 136349911810076)) (node (lf 119307280507029) (lf 35738154893344) (lf 1117024664621220008) (lf 119307280507029)) (node (lf 30239724199943) (lf 13758980237) (lf 68727329415221) (lf 30239724199943)) (node (lf 35737416605713) (lf 48934106488855) (lf 3260709) (lf 35737416605713))) (node (node (lf 114909770817673) (lf 1531963) (lf 6174736464) (lf 105565330604086)) (node (lf 10404368996933625331722) (lf 5839069255) (lf 1941613) (lf 10404368996933625331722)) (node (lf 1035927981128999046) (lf 925777) (lf 1135043461982863540) (lf 1035927981128999046)) (node (lf 132504104607889) (lf 5973401685) (lf 3162443) (lf 132504104607889)))) (node (node (node (lf 188423) (lf 133602810945683) (lf 977398781112287384) (lf 1179664)) (node (lf 14161207443) (lf 68723570860077) (lf 128108608643239) (lf 136353804124246)) (node (lf 121508719730837) (lf 14564335817) (lf 62129386946608) (lf 121508719730837)) (node (lf 10994736874783114616842) (lf 12470512453668838203410) (lf 68727329366077) (lf 10994736874783114616842))) (node (node (lf 110512261177481) (lf 12148170901) (lf 1810525) (lf 126454038577176)) (node (lf 100615582834823) (lf 139100905971869) (lf 132506789404873) (lf 138554572243056)) (node (lf 106113677893785) (lf 119860459298954) (lf 63228495937586) (lf 106113677893785)) (node (lf 3288719399) (lf 14832804051) (lf 3187075) (lf 3288719399))) (node (node (lf 112710479126669) (lf 12282380438) (lf 139103053717661) (lf 1523770)) (node (lf 720660063086346376) (lf 106115489988768) (lf 59380809351210) (lf 720660063086346376)) (node (lf 100617059377319) (lf 15906611405) (lf 13724936101522781667380) (lf 100617059377319)) (node (lf 62126769446953) (lf 48384350666774) (lf 3211559) (lf 62126769446953))) (node (node (lf 936836693155217544) (lf 32989308600346) (lf 1859683) (lf 136351656640566)) (node (lf 120407060603019) (lf 6912794631) (lf 68727060930605) (lf 120407060603019)) (node (lf 3825606697) (lf 7583965201) (lf 2039929) (lf 3825606697)) (node (lf 1080969475564880016) (lf 66526426882121) (lf 3342675) (lf 1080969475564880016)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 51133398278171) (lf 126453501706256)) (node (lf 86321931657363) (lf 35738221912093) (lf 127558852821158) (lf 131956025983066)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 132506990739664) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 133605092909203) (lf 68727262249020) (lf 129205167022219))) (node (node (lf 614411) (lf 16443154581) (lf 6241869853) (lf 138548666662936)) (node (lf 118209782145159) (lf 1135011022429913244) (lf 128108608430249) (lf 118209782145159)) (node (lf 105563922071704) (lf 5436448843) (lf 133605898215603) (lf 105563922071704)) (node (lf 11812593834) (lf 16443449557) (lf 3293443) (lf 11812593834))) (node (node (lf 139275) (lf 35737953558569) (lf 1135028616763703452) (lf 1884262)) (node (lf 972865490711134344) (lf 12953452704) (lf 130307900334251) (lf 972865490711134344)) (node (lf 127005875314855) (lf 663627) (lf 136905641320629) (lf 127005875314855)) (node (lf 97318524493969) (lf 14564384967) (lf 3277107) (lf 97318524493969))) (node (node (lf 7674638256168252833928) (lf 102816351084699) (lf 194621209395299) (lf 128655343566906)) (node (lf 981886983818403986) (lf 127007083520135) (lf 132507057873101) (lf 981886983818403986)) (node (lf 15637749927) (lf 114912656949392) (lf 66527500640313) (lf 15637749927)) (node (lf 63225610018867) (lf 8120901705) (lf 3342691) (lf 63225610018867)))) (node (node (node (lf 13356032135) (lf 1482805) (lf 50033282596890) (lf 138548129792016)) (node (lf 954862087519248530) (lf 106115557187741) (lf 66528037642343) (lf 131956831289446)) (node (lf 35736342732825) (lf 6107537483) (lf 1085497268139327664) (lf 35736342732825)) (node (lf 128655344099466) (lf 1089990970819895442) (lf 139104664527037) (lf 128655344099466))) (node (node (lf 13624254603) (lf 31339772698647) (lf 8389369933) (lf 117658213859356)) (node (lf 1253401) (lf 35738222010401) (lf 136904835670185) (lf 1253401)) (node (lf 1482921) (lf 7315628109) (lf 1099011914909499570) (lf 1482921)) (node (lf 35737416622125) (lf 16443416725) (lf 3162395) (lf 35737416622125))) (node (node (lf 385031) (lf 66524816023605) (lf 6241853521) (lf 2031736)) (node (lf 50031738724379) (lf 1745097) (lf 129758144512170) (lf 50031738724379)) (node (lf 127005338427527) (lf 663629) (lf 139104933028053) (lf 127005338427527)) (node (lf 132503030849681) (lf 118211661586583) (lf 3195205) (lf 132503030849681))) (node (node (lf 3422773267) (lf 102816283967642) (lf 16242262243) (lf 117660629778496)) (node (lf 3394471143134332141588) (lf 1646665) (lf 131957302051020) (lf 3394471143134332141588)) (node (lf 1044931881915957384) (lf 50033618231379) (lf 66527433523256) (lf 1044931881915957384)) (node (lf 63225878437907) (lf 136903762043093) (lf 3309933) (lf 63225878437907))))) (node (node (node (node (lf 1204363) (lf 133602945179827) (lf 136903762026649) (lf 3219847)) (node (lf 14161191059) (lf 68723839311931) (lf 57181517430822) (lf 136352327729216)) (node (lf 103914654638229) (lf 14564270279) (lf 62129655578704) (lf 103914654638229)) (node (lf 58827831894059) (lf 63228026183699) (lf 16712007896) (lf 58827831894059))) (node (node (lf 110512261111943) (lf 4094074901) (lf 14698569883) (lf 105563317338136)) (node (lf 10256777027746147745798) (lf 106115557138589) (lf 13282160193960348811304) (lf 138554169589866)) (node (lf 4362346521) (lf 12175328519691929477130) (lf 63779392733266) (lf 4362346521)) (node (lf 7315365933) (lf 7852499029) (lf 139104597278908) (lf 7315365933))) (node (node (lf 86321394720907) (lf 30239925518358) (lf 139103053766861) (lf 138548935098396)) (node (lf 119307817394327) (lf 35738154827808) (lf 1925227) (lf 119307817394327)) (node (lf 56628540203047) (lf 14832771277) (lf 68727597867093) (lf 56628540203047)) (node (lf 62126769446957) (lf 47834326425623) (lf 3309861) (lf 62126769446957))) (node (node (lf 114910844559497) (lf 33539064422427) (lf 6174736416) (lf 119858981978166)) (node (lf 102814874558611) (lf 6912811079) (lf 68727060930667) (lf 102814874558611)) (node (lf 1384489) (lf 663569) (lf 1117027414004367540) (lf 1384489)) (node (lf 864788446912512144) (lf 5973401673) (lf 3293515) (lf 864788446912512144)))) (node (node (node (lf 581639) (lf 102816619585683) (lf 1117012018828214424) (lf 102264245534736)) (node (lf 12013756563) (lf 68723570860061) (lf 128108608413863) (lf 138552827412566)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 132507057856721) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 133605092925651) (lf 68727329235005) (lf 102816082649227))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 6241869909) (lf 128653061865496)) (node (lf 118207768879239) (lf 864795044787683484) (lf 132506789404841) (lf 138554706460786)) (node (lf 106113677893777) (lf 128656552321162) (lf 134706483716307) (lf 106113677893777)) (node (lf 26391433527334) (lf 16443416787) (lf 3195139) (lf 26391433527334))) (node (node (lf 85771571798154) (lf 12282282134) (lf 139103053652125) (lf 1572928)) (node (lf 7969714099905612644488) (lf 12953551024) (lf 59380809154602) (lf 7969714099905612644488)) (node (lf 96218610196615) (lf 14832738445) (lf 13724936103172250435636) (lf 96218610196615)) (node (lf 62125695639569) (lf 47834259308566) (lf 3244331) (lf 62125695639569))) (node (node (lf 936845489248239752) (lf 32438948806682) (lf 63229100089443) (lf 138550679928886)) (node (lf 120409073885339) (lf 12027736550504451858438) (lf 13429734148749316948012) (lf 120409073885339)) (node (lf 7046897705) (lf 132505178579089) (lf 66528306077785) (lf 7046897705)) (node (lf 1080969475564830864) (lf 66526426882073) (lf 3211609) (lf 1080969475564830864)))) (node (node (node (lf 13355786375) (lf 837769598330101906) (lf 50583642456138) (lf 128652524994576)) (node (lf 99516339658901) (lf 68723839311917) (lf 127558852591782) (lf 136354072559706)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 132506990739632) (lf 8117414155484147122316)) (node (lf 102266259726474) (lf 133605361344659) (lf 68727262117948) (lf 102266259726474))) (node (node (lf 2885902347) (lf 1098981675319574676) (lf 68725718605853) (lf 1277980)) (node (lf 819738705199775878) (lf 1135012671898681500) (lf 136905372803273) (lf 819738705199775878)) (node (lf 105563922071696) (lf 6241755211) (lf 134156727894226) (lf 105563922071696)) (node (lf 11812593830) (lf 14564368533) (lf 3326211) (lf 11812593830))) (node (node (lf 139271) (lf 35737953558553) (lf 1135028616763637916) (lf 1917034)) (node (lf 972865490711117960) (lf 630857) (lf 130307900137643) (lf 972865490711117960)) (node (lf 127004935774343) (lf 663623) (lf 139104664576213) (lf 127004935774343)) (node (lf 132503030849705) (lf 14564384919) (lf 3309875) (lf 132503030849705))) (node (node (lf 1812127763) (lf 103366643826858) (lf 133606435250403) (lf 131953878499386)) (node (lf 981886983818403978) (lf 127008023044231) (lf 139104127639757) (lf 981886983818403978)) (node (lf 11879653513) (lf 131955422757008) (lf 66528238960728) (lf 11879653513)) (node (lf 63225878454323) (lf 5973286937) (lf 3211625) (lf 63225878454323)))) (node (node (node (lf 891803995751907463) (lf 4094074931) (lf 14832853203) (lf 85772107743256)) (node (lf 1237015) (lf 139101174472891) (lf 62129454243913) (lf 136354877866086)) (node (lf 2214830105) (lf 7181279307) (lf 1990771) (lf 2214830105)) (node (lf 3288703019) (lf 1744981) (lf 139104664395965) (lf 3288703019))) (node (node (lf 11476885643) (lf 30239992635415) (lf 6241755165) (lf 119857237147676)) (node (lf 31338296188951) (lf 35738221944865) (lf 1117024664621465800) (lf 31338296188951)) (node (lf 1474728) (lf 14027432139) (lf 133605831098546) (lf 1474728)) (node (lf 35737416622121) (lf 9003002018649834406036) (lf 3244315) (lf 35737416622121))) (node (node (lf 97316510998665) (lf 35737953443865) (lf 6241853473) (lf 2064508)) (node (lf 50031738707987) (lf 1745101) (lf 129758144315562) (lf 50031738707987)) (node (lf 127005875298439) (lf 7583965261) (lf 139104933028021) (lf 127005875298439)) (node (lf 106114751733905) (lf 14430036119) (lf 3293509) (lf 106114751733905))) (node (node (lf 5570256915) (lf 1548349) (lf 1892455) (lf 119859653066816)) (node (lf 3394471143134332141580) (lf 5973352521) (lf 138554371817676) (lf 3394471143134332141580)) (node (lf 1400875) (lf 63227757764691) (lf 136905641238745) (lf 1400875)) (node (lf 11289920813158069854226) (lf 119311441764505) (lf 3309941) (lf 11289920813158069854226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb82359c36506b1 0xfe431646b5861a 0x1aac1fc86308d6f 0x1a7e35b869e8d73) (w 0xb8235bc4770925 0x12742bb46bb8806 0x1a741b686148d7b 0x1b061b6860c8d7f)) (q (w 0x17c42e346c38cb2 0xb64362c13b0bbe 0x1b260ba84c48d8f 0x6e2365c33f0d69) (w 0x51c0d746cd8322 0x2b40ac824e8d9f 0x1b4e0e182c88da3 0x193236ac2850c85))) (q (q (w 0x11aa36bc6490322 0x15d428646d987d2 0x1b6e164846b0aeb 0x174a36ec2150011) (w 0x4ec0ff85c10c0a 0x174e12c824083ff 0xc236fc2870585 0x13cc28a4031802a)) (q (w 0x1b8e20285868dc3 0x197a372c5510a75 0xb52373c64f0556 0x3b400446e983c2) (w 0x3ac00446eb81d2 0xffc35d46ed81ce 0x1bbe0ad81b28d77 0x3d2157c2af0b49)))) (q (q (q (w 0x9aa07ac0f7000e 0x111c17040f783e2 0x1bce1f4865c8de3 0x4fa37ac4050b09) (w 0x74c09f46f782ea 0x8042d985d48df3 0x176c16c45b38b8a 0x4ec2dc85c88b8b)) (q (w 0xb6411186c48b73 0x17260c781b88447 0x9ea2eac5510b09 0x155437b46c581e2) (w 0x9da37dc5850b0e 0x137a37ec279007e 0x76c16746ff8322 0x1c0e2a885388e03))) (q (q (w 0x6da382c47709b9 0x13e428c470782b6 0x1c2e1c186528e13 0x1c360a884af092d) (w 0x8c41dd810d0139 0x1c3e115824a821b 0x6e2388c15b0df2 0xa14323471382b6)) (q (w 0xa641634715850e 0x1c6623786568e2f 0x8b404e471b8cb6 0x1c7e22481108e3b) (w 0x130a390c1750a35 0x1c8e28c8517061e 0x1c960a681d3036d 0x1c9e054820f0499))))) (q (q (q (q (w 0x1ca618683130a35 0x1aa395c3490a01 0xd2427f472d8076 0x9da397c51b0a2e) (w 0x16aa398c17f03e2 0x42e087338c0a 0xfe42bd47358276 0x197c2a1865c8e6f)) (q (w 0x16b42d580008e73 0x16b62a085948b57 0x18ca39dc015036d 0xb3a39ec25704b2) (w 0x1cfe09e81e1056a 0x165a3a0c25b0c41 0x96c39b47438a86 0xfc02084e28e8b))) (q (q (w 0x1d2627285948e8f 0x6e23a5c2590591 0x1d3e0a0874d82fe 0x1d462a0827f0b4d) (w 0x168a3a9c36d0a19 0x964327475589e6 0x1bc622186f08eaf 0x1d6621685410b4d)) (q (w 0x169a3adc1710369 0x7ec135475d8552 0x1d860c384ce8ebf 0x13f21cdc3af0735) (w 0x7540db45138a26 0x1d9627285a88ec7 0x12b428a476784fe 0x1dae0a382408ed3)))) (q (q (q (w 0x17aa3b6c3b90b51 0x1dbe2ed85eb8c0a 0x17923b8c49b0905 0x126c2be45e58c0a) (w 0xa7c2d347738a36 0x1dde0dd850a8eeb 0x1de6185830902f9 0x1a1a3bdc4e70b31)) (q (w 0x139c285477d84b6 0x1e06147863a8eff 0x6d23c1c3b305c1 0x5e42614785807e) (w 0xb82261c5150a32 0x126c2c34787875a 0x1e2e0bc85868f13 0x176a3c6c1930371))) (q (q (w 0x176e16c80010e66 0x1cce2cf82330ad5 0x9423c7c46d0a71 0x84413e47918422) (w 0x1e561da85a28f27 0xbe2016c02d05c1 0xb7c22b4797860e 0xdb4235445588aa)) (q (w 0x1e661dc853688af 0x1e6e25e84010b01 0x1ba2d9c5b30275 0x223cec347069e) (w 0x14fa3cfc0b3016a 0x81412647a18422 0x1e962a1857a8f47 0x176a3d3c433082d)))))) (q (q (q (q (q (w 0x14da18ec31d0646 0x14cc2b347a988ee 0xd3427f47ab845e 0x1ebe0f085168f5b) (w 0x146a3d8c4e70995 0x4b416847b38956 0x1ede24d851a8f6b 0x98c164857d0376)) (q (w 0x1eb63d685148f73 0x1eee117823304ed 0x1ef624e83f90af9 0x6e23dfc4330835) (w 0x84429c475b8eb6 0x1f0e15f85988f83 0xdae24f836b0a0d 0x4fa3e2c155027d))) (q (q (w 0xd9428347c7845e 0x1f2e21a84668f93 0x1e4a3e6c0470089 0x12bc24a47cf832a) (w 0x11aa3e9c1550fa3 0xfe423347d586c2 0x1f66208845a8faf 0xf323edc42d08cd)) (q (w 0x110423347dd85d6 0x1f8617d83e08fbf 0x119a3f1c153049d 0xa743da47e58866) (w 0x17862f082d88fcf 0x1ed23f4c0210199 0x55c3e847eb8556 0x155c3e8c13f0a02)))) (q (q (q (w 0xb123f6c5370ab6 0xf323f7c287024e 0x65436e47f18142 0x85c00381968fe7) (w 0x1fde1ad83588feb 0xb3a3fcc12708cd 0xd9428547fb83c2 0x1ffe00c81628ffb)) (q (w 0x1ffa400c24b049a 0x1ffe125824d027a 0x161a401c49d0905 0x155409f48058966) (w 0x138a404c585100f 0x55424a480b832e 0x81c29c480d8966 0x7417c480f8aaa))) (q (q (w 0x1262408c493092a 0x9e2364c4930d92 0x12ac2c048138466 0x205e2a885a2902b) (w 0x165a40cc1750981 0x81c29d481b8a82 0x177c16c481d8aaa 0x207e23685368bbf)) (q (w 0x14dc29f822f0ad5 0x208e1b785189043 0xb62412c4b9027d 0x2641df476f8ede) (w 0x110e22185a2877f 0x137426d80430659 0x20a62198468904f 0x65a415c2eb0d65))))) (q (q (q (q (w 0x12bc09f482d84e2 0x20c6259813e905f 0xb22419c4ab0a29 0x64125483584ae) (w 0x5cc0184837849a 0x1c76042871c8063 0x1f8a399c3b90e65 0xfac3f847e3815a)) (q (w 0x16d62da80008fe3 0x22dbc5b70001 0x16c400045af8b5e 0x16c62e0813a8003) (w 0x4ea2e0c5c30275 0x177416c413b8b8e 0x170e30285f285b3 0x16f22ddc6050b75))) (q (q (w 0x18142e545bd8c0a 0x16be30385ae8b8f 0x216cc60705b1 0x180c2e040018c06) (w 0x172e2f885e68b83 0x177a2dac5f10b69 0x17642db45dd8be2 0x17661d787aa8b6f)) (q (w 0xe62289c3490a25 0x177e049800905ee 0xb122f3c4ff0985 0xc8420b45f1850a) (w 0x180e1a685188be7 0x18161cc80930a71 0x3ca303c03f0335 0x20e613c87ab807e)))) (q (q (q (w 0x175a41dc19b04f9 0x13e426145d78b6a 0x1e661d68798907b 0x20fe29c83af0a7d) (w 0x16e227fc4ff0a29 0x10dc2cc4841852e 0x154c40a4843851e 0x207e1bd881e908b)) (q (w 0x93a423c08d0731 0x6ec164484982be 0xdec29d484b8a32 0x9e43038276909b) (w 0x213e0c186c68c0f 0x1eb23c7c1f10f1d 0x6ec16348518956 0x2156255851b10a7))) (q (q (w 0x92a42bc29f0b51 0xe1c18e485982e2 0x216e1c18418870f 0x169a3bbc4e50eed) (w 0x96c2bd485d854a 0x17e62ee85f890bf 0x17f627785dd0bf9 0xbac1e441a7834e)) (q (w 0x4fa431c38310c3 0x13ac3634865854e 0x6ec286486789da 0x7ae0f582d490d3) (w 0x168a435c4e70a0d 0x15042c2486d89fa 0x21c614382c690df 0xe2a439c12308cd))))))) (q (q (q (q (q (q (w 0x3c17748758ede 0x21de1b2846485df 0x15ec2bb816f094d 0x113422782e082df) (w 0x21e61bd85f2894f 0xefe2ab838f077d 0x1e5243dc155049d 0x78c09f47958766)) (q (w 0x21fe2a1859290fb 0x1294286816d0af1 0x220e1ec86c89103 0x13ba442c4e70b25) (w 0x12b424944ef8bf6 0x8bc13c488785e2 0x7ec23685289113 0x22360f282d29117))) (q (q (w 0x223e18483050a29 0x224628c830f0a2d 0x2082177c2ef06b1 0x11dc26d489388ee) (w 0x155c1c78536912b 0x22662ac8538912f 0x226e19c833706b1 0xd6401a800d0b6d)) (q (w 0xf3403d838c913b 0x22742f6489f8792 0xf241e6807b071a 0x22861a1832e871b) (w 0x227a451c171027d 0x4bc169476f8ede 0x22960ef813e913f 0x229e16882d50552)))) (q (q (q (w 0x14a429380810711 0x13d419484da8713 0x22ae0f282d49153 0xd419348ad825e) (w 0xcdc265403586b2 0x1e644104327867a 0x3c4195842a915f 0x126418484949163)) (q (w 0x22d614f827a9167 0x209a3ffc7ff0ad5 0x22de23b88950682 0x22e618683130dc1) (w 0x9ea45dc52f0b49 0x22fe0ca88bd81d6 0x230605780ab0011 0x1b7a45dc8bb104d))) (q (q (w 0xe62461c1cd04c2 0x165a462c32d000e 0x73416148c78ae6 0x15242a3886704c2) (w 0x141a464c5990b2e 0x15ea1afc35f09d6 0x12b423d48cb8a82 0x233627986e1104e)) (q (w 0xb12467c2110495 0x11a23a8c57b0ea2 0x111417048d18882 0xd3428044498892) (w 0xd6c23448d389b6 0x63242ac85511ab 0x11a20c6c5c10b9e 0x17942e245cf86ca))))) (q (q (q (q (w 0x12a219bc337006a 0xb0412044a98bf2 0x235e00e81608bf3 0x124a46cc4f90b45) (w 0x161246bc49511ae 0x237623388db87c6 0x237e20083fd05c1 0x238621c83e508c9)) (q (w 0x238e24983071021 0x2396204840705c1 0x161a473c3e308cd 0xd1c35a48e98956) (w 0x12dc2c346b58766 0x23b627b82e091d7 0x4fa477c2870589 0x157c2c148f18abe))) (q (q (w 0x157c15185a691e7 0x9ec047821891eb 0x123c1f048f784ee 0x161c2c2824f075e) (w 0x80c13c43af8162 0x8cc2b448f98542 0x23f6402813e91f7 0x35247fc4b90b0d)) (q (w 0x11b426e49018052 0xe061c083869207 0x1e5a1c3c80d027d 0xf5424947978036) (w 0x24162aa8584901b 0x2152483c6f1102d 0x2b44244855850e 0x242610882789093)))) (q (q (q (w 0x14ea485c36510d5 0x14da486c5550416 0x13d417046058c0a 0xa5e14b8734921f) (w 0x244625c84ab02c5 0x204a489c55d05c1 0x1e542054813845e 0x4fa205c4f31172)) (q (w 0xb7422949158552 0x71c0e685b8922f 0x246e29282429233 0x152a48ec12f05a1) (w 0x1e0a48fc5dd0bfe 0xd6c23249218682 0x249614f82d09247 0x8a611483a3123d))) (q (q (w 0x249e1c785530a6d 0x8a62cc82290b25 0x13cc45c879505c1 0x24a625787ae8f2b) (w 0x1e1a495c20d0a75 0xc4c36447878682 0xd6c235492d8926 0x24c612e85b8925f)) (q (w 0xb22499c2df09f9 0x1416235857d0a0a 0x9e249ac3830795 0x7c412549378dba) (w 0x24ee2af85849273 0x168a49ec55f0b4d 0x24fe27c85150afe 0x160c4a0c3b50ad1)))))) (q (q (q (q (q (w 0x15242a388669287 0x1e263c4850c928b 0x224a3c49b0a19 0x11e2046c019011a) (w 0x25260c881b702ba 0x68c19d83a50445 0x3f607f80fd02da 0x1f9207fc2630cd9)) (q (w 0x5fc0da41a387f2 0xcee1fc866c8447 0xe9625184a510cd 0xb1203ec07d03fd) (w 0xa4c16241ff84c6 0x8942cb494b84ba 0x16c24a6c293058a 0x1c224a7c1bd037e))) (q (q (w 0x6fc09d470986de 0x8ac13e4951837a 0xa14163495384f6 0x255e077827a92ab) (w 0x14da4acc4d50369 0x1124adc3b50756 0x256428b495d8326 0x25860ee81b492bf)) (q (w 0x256a4b1c19104f5 0x4dc066496588ee 0x25a611585a692cf 0x6da4b5c19d0371) (w 0x54424a496d83ba 0x211e1d5884692df 0xcb24b8c20b04ed 0x25ce27184dd0686)))) (q (q (q (w 0xb424bac1df05a9 0x85413c4977854e 0xa94073811292f3 0x454041811892f7) (w 0x25fe280889492fb 0x238c4c0c31305c1 0x14e24c1c47712ca 0x1ec24c2c20b0aaa)) (q (w 0x5440d94987903e 0x9ec04782769313 0x26360a081b89317 0x85a4c7c1210c6d) (w 0x264629f8537045e 0x5824c9c15b049d 0x2656249849902ea 0xd34229499785e2))) (q (q (w 0x266e2d385a51333 0x9a24cec1fb0481 0x167c47d41ab8356 0x9a40a0893891f7) (w 0xd6c3db4939835e 0x9a24cfc5770f6f 0x243a4d0c1f30516 0x123c0b1490f8e52)) (q (w 0x269627385949347 0x160a4d3c46f0a51 0x9c410b49a99302 0x16941a0822b09c2) (w 0x24c4d484f70b46 0x256c2a885390a6e 0x138a270c5510b0a 0x18121a1c4dd0686))))) (q (q (q (q (w 0x256c29b832907a2 0x26b602c860c9357 0xd4432489af80de 0x5ec4ad82e109b6) (w 0x26ac18984c102f2 0x85c4ad82e10322 0x24c18984c1027a 0x224d5c5390a6e)) (q (w 0x1d44d649b1803e 0xb844d583429367 0x197a4d5c95b0626 0x26de32989b58866) (w 0x19624d5c9ab0b05 0x13944dcc49b0f92 0x1814212889511c6 0x26ee4ad853707a2))) (q (q (w 0x109426d834906e5 0x256c29b83d10c0a 0x26ae4dd89ab061a 0xf4430288a91351) (w 0x26a629b895b1356 0xcb400182f91329 0x26a64d485849357 0x13724ddc9ad0c91)) (q (w 0x9a24dec3430a02 0xc6c35949bf850e 0x17424e0c4e30d67 0x215a0c5c18b0b6a) (w 0x159a2dac4e5085a 0x17462d485a50772 0x215e0ac80ad04a1 0xbe24e1c36708d1)))) (q (q (q (w 0x24429d49c59166 0x27261d68398938f 0x15962b2876d0acd 0x191e21984350c8d) (w 0x187e32283f90c3d 0x191634b83f90c55 0x145a3b6c4350c71 0xc841ac49cb89e6)) (q (w 0x5660ac8250939b 0x191c31f84410d31 0x18fe02c861284a3 0xb424e7c5510b49) (w 0xd3427e49d18536 0x169c2d2819113a7 0x275e0a781b693ab 0x4fa4ecc15d0371))) (q (q (w 0x6444b949db93ae 0x277e0c884e293bb 0x21324f0c0190d99 0x271c4bc484d8a82) (w 0x278e2738656938f 0x274e2d289d30b4d 0x6da4f2c4410c6d 0x276c00449e782ba)) (q (w 0xdca4edc1b5031e 0xdce1a4830f0a1e 0x4fa287c019036d 0x1bc422949e983ae) (w 0x27ae1dc84a7068e 0x160c2c283131031 0xddc16d83789033 0xde616f837486ef)))))))) (q (q (q (q (q (q (q (w 0x8cc3dd803f04f1 0x127428449ed845e 0x27c6298847a93df 0xb3a4abc2a512ad) (w 0x228c28d49f3853e 0x16944f585a89147 0x27d6255851693d7 0x27de2af82a30b49)) (q (w 0x114c4fcc3b30b09 0x160c25b86f1094e 0x27dc47a834d0abe 0x27f61b3846a93f7) (w 0x784306864f0252 0x160c2cd851d10fa 0x12e447f83e30d6a 0x28063f8862093ff))) (q (q (w 0x1b1a501c4b90b05 0x6841d482270672 0xb24061846b08ce 0x95c0508127058a) (w 0xb84328862105fa 0xf8c27c88df11ca 0x6ec28b40c38c96 0xa9431b8123058e)) (q (w 0x30e06185a904fe 0xb1c0dd892f0a39 0x9fc15286370246 0x1ca417041a18b52) (w 0xea638d8528844f 0x1254125865503e2 0x13e423e822702e2 0x68432d84b909e6)))) (q (q (q (w 0x1574061854107c6 0x12e44ff8a030aa2 0xf5c12740c382ce 0x193c0f089f28343) (w 0x4fc25c85870186 0xea432d40c393f6 0x27ee49d813e844f 0xba436349ff91fe)) (q (w 0xb14241818304be 0x11ac2338339099a 0x1c6c31b864f023a 0x256c13f82ad0552) (w 0x1944310839f0b4e 0x13e446f88e505c2 0x126c1f185a309ca 0x195c23c84b7043a))) (q (q (w 0x12ac32a857f0eaa 0xaa4439864e8307 0x18dc17084f90b4a 0x60c21684a70766) (w 0x12e425b857f027e 0x27fc1f180c30c9a 0xba643e89ac8307 0x1c6c439c1870999)) (q (w 0x13944f486550c92 0x145428d88a3092a 0x195c2c1855108fa 0x11aa451c64d0dc2) (w 0x784306864f0252 0x228c1ad83e310fa 0xb842ae85829407 0xc34501851709f2))))) (q (q (q (q (w 0x27fc061813f1146 0x30e0c188f30306 0x9e401f89c701e5 0xc84329418384ee) (w 0x14f629e865a861b 0xb82451c3210835 0xab42d348f386e2 0x13dc3598894938f)) (q (w 0x1ace23b89651042 0x45a501c4b30929 0x202a502c63704fe 0x5540a88217000e) (w 0x1fcc09f84af092a 0x281e23b84e312fe 0x54424a8179036d 0x34c3a085789413))) (q (q (w 0xb8c208832d0d66 0x197423b85370a82 0x1d0622c86528d67 0x5ec17c86590d66) (w 0x1254459849b095e 0x11dc09f819702a2 0x214045864b0086 0x14049820d0426)) (q (w 0x282e12782168d67 0x177c41086050ab2 0x6c00e832d05be 0x10c359800905ee) (w 0x156c5054a0d88ee 0xca417083930a6e 0xbd400e801b141a 0x10c23b86b30012)))) (q (q (q (w 0xef40698a008d67 0xb844c183930a6e 0x194417184770652 0x177c2d488209307) (w 0x260c45b832d05be 0xbdc17a80170036 0x84413886dd0c96 0x10c26b84770d66)) (q (w 0xbe400283988bbf 0xbdc1ca80088733 0xb8419483988d67 0x209c1cb80089307) (w 0x1acc4c182db05ea 0x10c2ef853f107e 0x222efc47709ae 0x28061cb89838656))) (q (q (w 0x270432c48c5918a 0xbd4462882109e6 0x137417182dd05e2 0x270623b85df0686) (w 0x14505c45905f1 0x28343e88008941b 0xe4c29b855b0aae 0x270417084dd0656)) (q (w 0x283623b85df0686 0x164c2ca84371409 0x14dc32f8541077a 0x10417c838f112e) (w 0x194c1968003007a 0x27041708799141a 0x177c26e834309ca 0x156c50345df88ee)))))) (q (q (q (q (q (w 0x20fc1c788970a6e 0x9324e0c47705be 0x131446b8a05840e 0x5ec4d74a07827a) (w 0x55424a8a0d82f2 0x15ac09f8539042e 0x13dc41083dd140e 0x270417084f50692)) (q (w 0x65401d82f90c92 0x225400180070326 0xf7623b85df09c6 0x1acc4e088ed1041) (w 0x177c44a847705ee 0xe6427b88209383 0x65a1ccc47705c2 0x1f44288820b036e))) (q (q (w 0xb7c271889512fe 0xf223e8c477107e 0xec4069862107de 0x1f442ab853706f6) (w 0x5c00d839912ca 0x194440882f9091e 0xb8c23b83dd1382 0xe662ef88950cba)) (q (w 0xec616f83930fd9 0x1bc30683690a0d 0xd2432c84c502f2 0xec417088a906a2) (w 0x204417c849b002e 0x11dc2ef889509ca 0xbe61cc84590732 0x6bc4d681bb00dd)))) (q (q (q (w 0x64c01d86490733 0xc142ef84e302fe 0xbe445981410616 0x166c21543b188ee) (w 0x14dc29f8821011e 0xfbc42f408f872e 0x23404380d30c42 0x192c40582150a7e)) (q (w 0x156409f815502a2 0x192a1eec54108ee 0x18841f7885f049a 0x24c046808701a6) (w 0x18142a083dd1042 0x19441d88009011e 0xbc417a830b1166 0x225417c82dd060e))) (q (q (w 0x21e23b865d0bbe 0x1554047c30711f9 0x20c440842f9810e 0x155423b86b305f2) (w 0x1fcc0cb42f9810e 0x12cc24a801d02a2 0xd0c0438477027e 0x21c2aa855305c2)) (q (w 0xbe404784770a7e 0x26a217cc0870aaa 0x11dc1d8c539040e 0xbd440884b3027e) (w 0x14e435980930012 0x21c23b82f90a6e 0xe1e103838685f3 0x11dc2a884e10a72))))) (q (q (q (q (w 0x11dc1c3808687bb 0xd0c04782e0870f 0x154c2aa82170fe6 0xbe4003800308ee) (w 0xe1c4d48387010e 0x26ba047c08708ee 0x1cac324817102e6 0xe1e0c9803b027e)) (q (w 0xd0c17082f11189 0x14fc17c800309c6 0x177e23b808f107e 0x125402183871129) (w 0xbe42ef813f0966 0x23c29c855507ba 0x20121c3c477010e 0xe1c27a82e10e52))) (q (q (w 0x4fc259849502e2 0x15542ef8043112a 0xbe40478539107e 0xb82043c477010e) (w 0x25fa047c4f5095a 0x156404784c505b6 0x14e441f855505f3 0x22544ca813f040e)) (q (w 0x5d400180430326 0x21c35b84770932 0x24c0ae8008870f 0x261429b8539032e) (w 0x5740cb45df8aaa 0x14e4049820b0012 0x156c17c46b38a6e 0x135c09f85df0d66)))) (q (q (q (w 0x1adc23b849902ea 0x15e217cc387010e 0x19740af864b04b6 0xcfc1a283988fa3) (w 0x18821ccc4ad05c2 0xe6449687d101a6 0x126c3248995002a 0x22540bf81410d6e)) (q (w 0x93411a854105f2 0x15642ad8821011a 0xe1c2ef86b3045e 0x23623b80870932) (w 0x57450087a70ca5 0x208432f837b011a 0x177c359855b0ab2 0xe1c04384770932))) (q (q (w 0x23617c88950636 0x4fa17cc42d0b51 0x11dc24c8175011a 0x902046c0870d6e) (w 0x64069862104b6 0x12640a081a9132a 0x1bc30643878c96 0x142428381bb06d2)) (q (w 0x19240ae8009007a 0x7c4103822d070e 0xc3c18b85590a72 0x1964262892d027e) (w 0x126c1ee84f30cba 0x21c35b849902ea 0x23426e84e509c6 0x2344de436988ee))))))) (q (q (q (q (q (q (w 0x45a1c3c36908ee 0x574004803d0082 0x194c42186371356 0x14dc326838f0726) (w 0x81c105822b045a 0x4fc3cc883f0ab6 0x197c1c384ad011e 0x1adc24c817506d2)) (q (w 0x13942718343010e 0xda623b808d09ba 0x23c09f820d107d 0x21c35b849902ea) (w 0xda423b808d09ba 0x5d4106813e870f 0x11dc04386b70932 0x1564280436986d2))) (q (q (w 0xe1c1b48539027e 0x5d404684dd0686 0x11dc04386b70932 0x2362c3865c810f) (w 0x4fa1b4c3e307d2 0x49c41a438782f2 0xf7623784888733 0x18ca2efc0dd0835)) (q (w 0x18a2319c3e907d6 0xfe4310462987f2 0x1f460e982d48d67 0x8bc29980930435) (w 0x202e1bd853e8fdb 0x18a631986290d19 0x86a319c22f0495 0x210e127824b0116)))) (q (q (q (w 0x225601280af01a9 0x142462c1930369 0x4642d4803906a2 0x78409f49658226) (w 0x1954043865a92ff 0x160c1da890e9357 0x6da487c5870e5e 0x27060bc89af82ea)) (q (w 0x142a500c4b90e5d 0x161c3144a0783a2 0x54409f4a0f87c6 0x12a2509c4791423) (w 0xa7416844a985ca 0x285e094860c942b 0x21438e829d042d 0x15ec15e85969433))) (q (q (w 0x142a50dc4330fca 0xd9443b842d0eca 0x287e01e8052943b 0x35a2b0c56105c1) (w 0x158c1704a21812e 0x28964728a209447 0x289e16d82df0819 0x23ea1e9c3d3108d)) (q (w 0x285c32748478772 0x25de096897691f7 0x110a4bac13112e9 0x2d40ac44438aae) (w 0x28661168a1882b3 0x1f7a1dfc3ff077d 0x5d41274a298246 0x12a617584a89457))))) (q (q (q (q (w 0xefa1d7c3fd075d 0xb6c46643bf889a 0x7fe09381fe919b 0x28b614f829b0ad5) (w 0x28be41f856b0a71 0x1872518c2a9059d 0xd9c3054a3386ce 0x28d60a6813e8c17)) (q (w 0x6740da4a37836e 0x28ee17584869473 0x28f60ad814d0e45 0x28fe127815b1031) (w 0x290624a88b30989 0x137426d8043032d 0x291625585829487 0x291e2c1822f0499))) (q (q (w 0x1262524c86505a1 0xc8426849c5938a 0x293604480f29497 0x9e2527c29b027d) (w 0x2c41264a518112 0x295626a851694a7 0x1aa252bc203027d 0xb3a52cc6ad0a86)) (q (w 0x1040794a5b83a6 0x15e2020c98b04f6 0x6440da4a5d893a 0x29860ae847a94bf) (w 0xb4416a829b1149 0x2996014813e94c7 0x46c0908a630c19 0x22533c1230c9e)))) (q (q (q (w 0x77c52b4a698da2 0x29b6108827694d7 0x84446780190499 0x29c652b824c94df) (w 0x22539c01902a6 0x3bc31b450f8a1e 0x1744499856694eb 0xbdc24b456793a6)) (q (w 0x108c020493388f2 0x108e05680d28083 0x15a610882030ad1 0x6da53bc0b10c41) (w 0x2cc1264a79829a 0x29f60ad824a94f7 0x271253fc13114c5 0x21342cb4a8182aa))) (q (q (w 0x1d2426e484d8832 0x250c2c34227844e 0x250e4a188048e93 0x299e14e8a670c6d) (w 0x23521c6c2eb0719 0x18dc14f865f0882 0x1662541ca67053a 0x2a0c542c51909ca)) (q (w 0xa7c32f844104fe 0x4fc0f0829d0c6e 0x299c2e74a838536 0x18dc14f865f0882) (w 0x299e5418659053a 0x15da541c0870cad 0xfb643383a507da 0x9e2543c1fb0485)))))) (q (q (q (q (q (w 0x5341274a898546 0x144628885829517 0x1692546c2050495 0x235a288c2cf0a22) (w 0x23c428848d78956 0x1fee48a85118ff6 0x12e42c1859d0f5d 0x160a288c7fb0a22)) (q (w 0x16430747af8aa2 0x1fee1b782e080b3 0x1692547c29f04ed 0x5940db4a91853e) (w 0x2a5609789ac9527 0x464089803900a1 0x28e60018a38952f 0xb4254cc0dd0c6d))) (q (q (w 0x7c44004a9b8552 0x2a7e0b881b8953b 0x1e3a550c1910eb5 0x15e42e984850a82) (w 0x226610588988f1f 0xb1a551c17f035d 0x29cc1274aa58386 0x1dc0fc8246954f)) (q (w 0x2aae1a885009553 0x8cc4f68a510011 0x8bc125824d0032 0x2abe2738872955b) (w 0x1c4036817703d1 0x2ace0ec82d29563 0x177255ac2110a75 0xa4c4204ab78872)))) (q (q (q (w 0x2ae6230877a9083 0x178255dc1d5027d 0x138a55ec43d0872 0xfd43ea4abf8656) (w 0x2ade21e8ab68fab 0x52a560c51f1085 0x2704520414b8022 0x1d342664ac3892a)) (q (w 0x2b1607380088e9b 0xb82563c07f10e9 0xe4c1704ac99166 0x2b360a384849597) (w 0x1b1219ec33d09e1 0x11c4ae44f1832a 0x18f2362c0ed0656 0x231c233463d8882))) (q (q (w 0x1f542dc8abd118f 0xb124a5c94b058a 0xd9423548c7918e 0x280e0a88a0292bb) (w 0x137a277c5c109dd 0xb82567c4f50652 0x4b416a4ad18056 0x2b560a881b695a7)) (q (w 0x2b4e56989770df1 0x20a256bc01912d5 0xc1428d4ad986da 0x239442282e095b7) (w 0x2b763d9836f06e2 0x1c0244fc1d9113d 0x139417c4adf8456 0xc5c188851a85f3))))) (q (q (q (q (w 0x284e50981b68623 0x12e4570c8e50b0d 0x169a572c4f915c7 0xdb42344ae78aa2) (w 0x2bae21a846895d3 0x1c144d484e50b59 0x16ec00680a68b5b 0x9140f981f9129e)) (q (w 0x9aa006c1470482 0x6ba053c1f91552 0x26fc36f81f38476 0x1ca41a682e083f3) (w 0x11dc2d6423b8a32 0x16ee1fa84648b5b 0x85a554c18704d1 0x13cc28c4aed8126))) (q (q (w 0x11dc2ab8ac895df 0x8ee1d9823a9593 0xfea578c1bd1295 0x23ca1fdc2d90bde) (w 0xa1c42945ef86de 0x206e40d88dc91e7 0x7a409e81791285 0x250e54e8aa883d3)) (q (w 0x2a7628c889113d5 0x129a579c0a90011 0x17543d78ae70626 0x2bde0a0848695eb) (w 0x146a564c4f71591 0x274a57cc4ad06e2 0x12742864afb8abe 0x1e261f1878895fb)))) (q (q (q (w 0x1d8257fc365143a 0x53442147618642 0x243e48785169603 0x1a5a100c5d70401) (w 0x34a2ebc6b10866 0x71409d4b03802a 0xb14163825304aa 0x46c37989fc960b)) (q (w 0x2c263f28652960f 0x22f2585c3c108b5 0x2c1c30648bd831e 0xfa43ef8636960f) (w 0x2c3e32e8b0d8cbe 0x2c1c588c11b0256 0x6b40db8648960f 0xb22589c1bb0282))) (q (q (w 0x2c1258ac2550396 0xf9c55e8ab71082 0x2c541b3846b08d2 0x4ac582c60d0236) (w 0x295a58ac65f0c96 0x5d452b4b17829a 0x16142c180c7049e 0x2c6e3f1813e9633)) (q (w 0x2c7613d803b022d 0x196a58fc4330b2d 0x194c537843310b6 0x36407580ef0012) (w 0x11ec113485b8e4e 0x9c409f84b30caa 0x2c6c0048b1d04fe 0x15a44a080990b0e))))))))) (q (q (q (q (q (q (q (q (w 0x8441018b190a82 0x161a113c72703e2 0xa84063813f02ea 0x89c13c824d0496) (w 0x197c5838b1510b6 0x250614c881a844f 0x34a58ac4b9121d 0x110440d4b198052)) (q (w 0x197c58ec6370532 0x89e1138b070236 0x18da583c1d513ad 0x2c8e08d8b219282) (w 0xf32592c8e50b09 0x2392593c2e507ce 0x46c58e4b298652 0x240108422963b))) (q (q (w 0x1c9c2c28569077a 0x2cae4f2881a8847 0x193a596c7e314ad 0x270c3064227844e) (w 0x2cc632f89e5165f 0xba58ac1e11629 0x46c5984317862e 0x2b32599c131025a)) (q (w 0x12ac3974acd88ea 0x2cde4f6813e966b 0x125a113cb33044d 0x2c1432f4b398966) (w 0x4ac5914b058c9e 0x197c113842d160a 0x119a582c64b0c9e 0x2cee32e8b2387d2)))) (q (q (q (w 0x89c216811b160a 0x4240818278960b 0x2cf61dc85688213 0x2cf4216811b11b9) (w 0x46c59d8227160a 0x2c42582c227085a 0x2c140848137163a 0x2ccc113865f0c9e)) (q (w 0x2c1600f87f2844f 0xecc588c3130819 0x188a58ec5850b06 0x189a07fc73d01fe) (w 0x188239ec73d0efa 0x75453c477d8142 0x45c27b80509667 0x86400380950336))) (q (q (w 0x34a59dcae70b52 0x157410c871d0116 0x24ec01485850baa 0x196259fc93b027e) (w 0xe0c2954b41954a 0x16142a086530cb6 0xa8c55685a49687 0x2d1e46585a4968b)) (q (w 0x9e2463c299118d 0xa9407788f51676 0x2cee09b89570896 0x51c5a4c2eb07b9) (w 0x16a421082789697 0x12e40f18516969b 0x2d464ae8658969f 0x2cfc0618b5387c6))))) (q (q (q (q (w 0x1ff25aac12b0236 0x2d5e32c87fd8386 0xda25acc4e50186 0x30c5a04b5b8936) (w 0x2d645a6827f16bb 0x116c59d864f16aa 0x192411383c10236 0x2d5627b88e49677)) (q (w 0x11a25afc6c308d5 0x2b945a74b618d86 0x24ec20486f095cb 0x135c0cd4b6391ea) (w 0x16a42ec842b0086 0xa9407785a704f2 0x19625b2c9570896 0x192c12c8b678da6))) (q (q (w 0x2dae12c82c496d3 0x119a5b4cb690cb9 0x2dbe2bd8b6d8eb2 0x169a5b8c4bb0a35) (w 0xfa421088cb9196 0x169c2ec842a96e7 0x66c02187db0bb3 0xfa412c8b7304f6)) (q (w 0x14da3edc64b0c0e 0x12ec25784791596 0x9fc5b5864a9597 0x2da4279865d0fb6) (w 0x9fc5b547db8c92 0x192c1f48259168e 0x193c08d87db0cba 0x1f6e1138b3b1616)))) (q (q (q (w 0x10ac02184d71141 0x169c57385a90736 0x255c22582a501de 0x19640e18afe89af) (w 0x80c572813e9143 0x192445084f30c0e 0x31c37b824e92af 0xa8c2ce85850b06)) (q (w 0x12f452b495792ae 0xee447282e10b0e 0x16a42d28b4d088e 0x2b9619584de888f) (w 0x196457fcb4f027d 0x27dc223827f154a 0x111e324811b12ae 0x193a4abc0ad154d))) (q (q (w 0x1c9c26b8137088e 0x89c1e0845b0fb6 0x93c5398008888f 0x29cc056800894e7) (w 0x22539c72701e2 0x159e2b38aa7832a 0xec378837100dd 0x66c02185d903c6)) (q (w 0xa43f1856709e6 0x84410185d1027e 0x1c9c539827b04f2 0x176641b80088acf) (w 0x1952139c0f104e6 0x4fc1f481550fba 0x233c126809f0cba 0x2d2432b4a738422)))))) (q (q (q (q (q (w 0x138a59dc65b0caa 0x55423d8b3b1306 0x93c0a0813f0fc6 0x260e13882a30e4e) (w 0x19545a3c3e90fb9 0xf0423e8a810cba 0x2b942798b409503 0x2b409f8a810012)) (q (w 0x9fc1388983013e 0x46c39382270546 0x6540aa8b3a9307 0x9f40a08009027e) (w 0x29cc4c1824b106e 0x19242b382a304e6 0x4dc3278727044e 0x2c2c113844716ca))) (q (q (w 0x173c32c42278fb6 0x111e22c865084e7 0x159e30e84330c25 0x1ab23edc3bd0e39) (w 0x22224c1c6430532 0x2c8432f48898542 0x2ac04887e094e7 0x4fa048c0f3000a)) (q (w 0x12ac59b80911026 0x161413984b9096e 0x116c12884050dc6 0x46c4dd812b088e) (w 0xd9c4144091844e 0x19744638636888f 0x1164128864f0cbe 0x2444d6812b0ca2)))) (q (q (q (w 0x24632482270236 0x4fc05580831631 0x2cfc37e827901e6 0x20e202893b08b2) (w 0x204e32c8aa50c9d 0x9fc09f86e30972 0x1944202893b0106 0x1782041c12b0236)) (q (w 0x16e221dc43f0876 0xd7416285e10522 0x6f40df83f107ea 0x10d43a58b6f08d2) (w 0x1974329863704b2 0x193c32484590c96 0x192c5b5865c8523 0xa4413f864f118f))) (q (q (w 0x4ac04186510523 0x46c32480911376 0x2c0c0b14083844e 0x5d420283af0132) (w 0x24637180b1049e 0x9320b1c2270ca1 0x1fc2d542278422 0x16c1aa841b082e)) (q (w 0x1c8412743af80ba 0x1964538841783c6 0x10d4234835b06ca 0x116408d86530c6e) (w 0x4ac04181630162 0x2cac32f40839376 0x30c32c41638e2a 0x2d72540c1c30e43))))) (q (q (q (q (w 0x10ea581c637050a 0x20c3264b0b8b72 0x11a413f82f89633 0xbe61b682c7140e) (w 0x281e09589550c6d 0x46c4d6812b02c5 0x2a0417c872082c7 0x2c640b1811b0c1a)) (q (w 0x4ac58142f98c92 0x46c58c816305f2 0x5e40f341638c92 0xbe621786c683cf) (w 0x193408d8a071375 0x24c41624a078106 0x11ac23383610876 0x197414283e90877))) (q (q (w 0x6fc306812b0c6e 0x193450381bd0382 0x20c32886490236 0x5c428b416382c6) (w 0x58e0b1864e9263 0x10d453985cf0e41 0x281e22c86530c6e 0x281c46380f714a5)) (q (w 0x4ac31b8a99050a 0x46c32686531376 0x193c0b184590106 0x58e27985a88107) (w 0x181a4fdc80513f5 0xd3c4724a078416 0x2224089810f0b0a 0x106a444c0970542)))) (q (q (q (w 0xcd62188469066a 0xd4427c83491561 0x175420488e5120e 0xa40b8806a94e7) (w 0xc00280f29607 0x3341db871c9633 0x295c5444b2181aa 0x2c0c09f4b2b827e)) (q (w 0x2c0e02388f9119e 0x1cb258dc8f91635 0x844467827d02e2 0x2cee4208abc966f) (w 0x2c8259fc2a3027d 0x2b441b824f002a 0x1cb40bc87489643 0x16125a4c13f0052))) (q (q (w 0x2894472802b0ac2 0x289422785a6944b 0xb825a6c55f055a 0x14525b4c8e511d6) (w 0x4fa0f3c51903ce 0xee40894b73897a 0x16145b982e10132 0x289447282b10b0e)) (q (w 0x111404c811096eb 0x2dde04b80cc888b 0x161c2c28b731225 0x210a489c8e51276) (w 0x2dce2c385d502ea 0x2de604b82ad12c9 0x1eba5bdcb73027d 0x934127821b02ea))))))) (q (q (q (q (q (q (w 0x240258111018a 0x113c5bd813f0fc6 0x93c0b980cc8097 0x12c04a80a9027e) (w 0x4fc00a8b768097 0x31605687e3049e 0x1bac0258b4d16f1 0x12e2258913018a)) (q (w 0x5d400a89a307c1 0x161412780d50fda 0x2c420286e314a6 0x1fb61038a528437) (w 0x247a489c09701a1 0x1bf42ec49a38602 0x14ac3ac84188bb3 0x12ac48747598706))) (q (q (w 0x2dd60268b74969b 0x294a5bbc36f0d75 0x101404885850ad2 0x24045bb84168123) (w 0xd943bf44178162 0x2de6091871696ef 0x21f426487f70a35 0x26140d784890936)) (q (w 0x11e40a382eb090e 0x21f2264c6570caa 0x19642648add140e 0x138a264c65716ee) (w 0x5fc236827b0852 0x51c17581af0912 0x132626480870caa 0x22c09f80290199)))) (q (q (q (w 0x222413c8219012a 0x2de431b47f781de 0x194432584c90fee 0x116c326865f135a) (w 0x28c14b82c28993 0x9642bd82430a92 0x7c4105813f02ce 0x196c31b80ef04f2)) (q (w 0x9641f487a51452 0x1934325865f0cba 0x174264845b0ca2 0xa5e041864900b6) (w 0x600085bf01c5 0x17cc3df80e380fe 0x1326190843316f2 0x2d642d441898312))) (q (q (w 0x48c16445bf8842 0x19745b282590c6e 0x21404580cc9113 0x4fc0148a730432) (w 0x22245b185bf04f2 0x8663248653135a 0x8622dfc3650a19 0x2d5449d42198106)) (q (w 0x864325488993ee 0x207c2f942198fb2 0x2b9c272842d0996 0x207e1908551139e) (w 0x273c503c4f71649 0x8643264a738aa2 0x2d244d64219852e 0x50412780ad0012))))) (q (q (q (q (w 0x216c13d817f035e 0x8441018b790c6e 0x1c9c328865f0bb2 0x1c6c4e28654852f) (w 0x150c0a085291636 0x5fc32d847d035e 0x9e413d81f10422 0x28a431b845b01de)) (q (w 0x194414b865d07d2 0x2cb40044b1b8cbe 0x116c0778279041e 0x28a431b8b1b117e) (w 0x194432f865d07d2 0xd342d34297852e 0x239429585410b4a 0x7c43298b430706))) (q (q (w 0x1c9c2ec82110cb6 0x228606188a09637 0x932592c2110c0d 0x6ba3acc75903e2) (w 0x5fc1278b2d8282 0x27c3ac80d904f6 0xa545854759926a 0x119c3ea825d04c2)) (q (w 0x18dc0918b6f058e 0x196c3ac865316ca 0x228432e83e9164a 0x13c400447598ca2) (w 0x1c9c58d84d71642 0x2b457944d78ca2 0x29b41088195049a 0x17465a285d089e3)))) (q (q (q (w 0x174427284f316ad 0x1d6426b84f10fab 0xa5e0418649052e 0x6260d7805d0311) (w 0x86610c82970c99 0x51426480330f7d 0x194c32f83210312 0x195214bc64b08b2)) (q (w 0x5fc0d7814711fa 0x101440f893b11ee 0x116432986570c96 0x10b422f88ca8993) (w 0x16c02e800088bf 0x117c2f9841b00fe 0x197412c874b0246 0xc84325864d0992))) (q (q (w 0xa5c22c86530cae 0x5fc48142978cae 0x13260a381af090a 0x12ac26bc5bf0cb1) (w 0x164c27284c90caa 0x1b8c2c2849b0a82 0x101422c865f136e 0x1cc40d745bf8c96)) (q (w 0xe0417747318ba6 0x1e9429383f508c6 0x178c32d84710a86 0x195442080870bea) (w 0x1cc40a281470286 0x197412c874b0586 0x131c32583c10b7e 0x50e22c86530cbe)))))) (q (q (q (q (q (w 0x23dc32a817f0d9d 0x1014539888913f6 0xd842dd42ef8c96 0x106c1c0841888c7) (w 0x90c03b80008703 0x36413c81f100b6 0x21c32d84630702 0x117c0a281470caa)) (q (w 0x19343a587310246 0x50c177865d04b2 0x194c326864b052e 0x504127407788b2) (w 0x116432980b10312 0x1f6c52941438cbe 0x1014048858501a2 0x5cc09f40918162))) (q (q (w 0x101449d80d5049e 0x5fc59641458162 0x4fa0c4ca6d0f22 0x196438d86550fa6) (w 0x9343fe84cb0406 0x62423e85d109ca 0xc840a181450cae 0x1164329864d0cae)) (q (w 0x3641c041438162 0x6bc0bf805d04f6 0x286c1fa824f0282 0x197c04887390cba) (w 0x13c432d80b1136e 0x1f520c4c4590ca6 0x50c2788189028a 0x192410c864d00ee)))) (q (q (q (w 0x261409f40778106 0x19520a1cadd08f2 0x196c23e8b4b11ae 0x19640dd8a010286) (w 0x195c0e0860d0386 0x126c39741438c96 0xfa40c4c57d028b 0x6ec0a1865d04b2)) (q (w 0x192c32881c30cb2 0x15f43db84648287 0xfa410ccb6f08be 0x50c540865d04b2) (w 0x19440e186590376 0x126c48742978c96 0x19540a382eb090e 0x48c4a042ef810e))) (q (q (w 0xbbc3fb863713ca 0x208a177c65f0c96 0xbbc22d438189ea 0xbbe32880830c92) (w 0x128428d8abd1245 0x15f42dc86550936 0x15ec32d8549010e 0x6fc0de81bb0f4a)) (q (w 0xfa432f81c30cb2 0x197412c845f8cba 0x192c32882ef0943 0x19640e0860d052e) (w 0xbbe0dd86490386 0x2bbc279837113d5 0x1964306829705de 0x7040e181bb0c9a))))) (q (q (q (q (w 0x11a214bc64900ee 0x145c1ad84e50f86 0x28ea177c1bb0a36 0xfa42be4527828e) (w 0x10cc17745bb84b2 0x13cc18789ea85df 0x161a187c9cb15de 0x295c2ec45bf8ee2)) (q (w 0x252a2f1ca010e4e 0x624367c2c10576 0x6ec2f1865d07d2 0x196432881bf037a) (w 0x108a0c4c65f0386 0x176459e839b1162 0xe6e47287270b0a 0xe6c32e86cf08bd))) (q (q (w 0x624278838108b6 0x193432c860d0cbe 0x6f40e181bb0ca2 0x1e920c4c1bf0382) (w 0x62403b439b8d9e 0x1c2a0c4c2970c92 0x1c6c13d852d01e2 0x1f4c00486550e5a)) (q (w 0x196c23e87e30052 0x7c4108820f14ae 0x13cc2e844238c0e 0x1834540842309e2) (w 0x6ec328864d0cb2 0xa5c0c481c10386 0x62603b80830c92 0xd6c2348b130bf1)))) (q (q (q (w 0x5fc26784e50a32 0x36413c827b03e2 0x195c19081bb0f7e 0x26dc32f864b0ca6) (w 0x21bc2c9429788b2 0x11b4413842389ca 0x12ac32a8147090a 0x2b3432a44f18936)) (q (w 0x196c4a780870b86 0x9642bc87390a92 0xbbc24d84f10cba 0xa5c26383810d76) (w 0x19640dd865f136e 0x194c0e0860d0386 0x90214bc64b08b2 0xc3c30381f1035a))) (q (q (w 0xa5c540865d04b2 0x70c32c81bb0c96 0x2c420b8a70852f 0x193432c860d052e) (w 0x1dc0e181c10312 0x2a9203bc0830c92 0x19520c4c77f1572 0x160c259849b0992)) (q (w 0x166415084e5027e 0x2c7c5bc85410c6e 0x62432b8653136e 0xd214bc27f0cbe) (w 0x13ac25485b90bd2 0x143412a825309da 0x62447082c30ffa 0x15b414b841106ca)))))))) (q (q (q (q (q (q (q (w 0x26aa14bc27f0cbe 0xfa42be87a5093a 0xa5c32e44a984b2 0x19640c486570952) (w 0xa5e32f827f0c92 0x4fc43e8a010cb9 0x18dc16182a104b2 0x9fc1638b79142e)) (q (w 0x23fc09f44a98cbe 0xe0415088e50993 0xb1c5bc8a170c6e 0x12a6254865f04fe) (w 0x285c31b82a110f9 0x13ae13f82c716f2 0x192c14b865f0952 0x96416142978ca2))) (q (q (w 0x192c13f82970cba 0x2794091881a852f 0x4fa254c65f0c6e 0x23fc25485938542) (w 0x18341c0827f11ca 0x70c32c81430382 0x128414b81bb0c92 0x193432582970286)) (q (w 0x50e03b86490ca2 0xb8414bc09901ad 0x18dc09182c68943 0x178e152827f0ba3) (w 0x2a0431b8123118d 0x9fc32482a50bc6 0xd943c488768bc7 0x1dc2f1864c8bd3)))) (q (q (q (w 0x150437a41438286 0x1164329865f163e 0x1aec14b45e384fe 0x2244199802905c2) (w 0x6ec2ee86590b26 0xb0c4a888c90c6e 0x151c2318123142e 0x197446382590a92)) (q (w 0x2c7c2cc84e50bc6 0x192c13f865f136e 0x2d7214bc4590ca6 0xa442f1c6370246) (w 0xa5c15286370246 0x1934041864904fe 0x1d20a1c0770286 0x2b9423d81e90e56))) (q (q (w 0x2c0c5a48047137a 0x62450b86570052 0x197c13f8659154a 0x50c39389570012) (w 0x194c03b85930542 0x92a0f4c0830c92 0x160c20381710ad2 0xa4625c88ff121e)) (q (w 0x216c14887d903d1 0x1dc32f86510b26 0x2ab446d41e98286 0x7a431b82b71452) (w 0x7a603b81430cbe 0x243c52b89110495 0x6ec0e186590522 0x50c324895703d2))))) (q (q (q (q (w 0x1ce40f8852883d3 0x196c13e829188da 0x195c3e78195137a 0x62632f86590312) (w 0x11c03a84450bdd 0xb1c2758a170052 0x216c004818908b6 0x18dc2c987e30e4e)) (q (w 0xfa432f827f1452 0x2c320c4c6510cba 0xa5e32e86370246 0x2459b839b0cb5) (w 0x1f8c014872710b6 0x6fc30682970b26 0xfa40c481bd0382 0x7a4328865f0cba))) (q (q (w 0x50c03b80830c92 0x17440de843a8313 0x48c2f1865d07d2 0x194409f863702ce) (w 0x62415282a304fe 0x62632680770c92 0x1d0c0f4c2270cb5 0x24432f89b70cba)) (q (w 0x24622c80b104fe 0x93c0b988e701a9 0x18dc5388123086a 0x19343298091054a) (w 0x20c0c484590162 0xf3203bc14300ee 0x294007848716b6 0x95412985b10b56)))) (q (q (q (w 0x29c0d786df030a 0x392048c287028e 0x1d7c296807f0706 0x16f432d847103f6) (w 0x195c2d885ad0b86 0x61c12a82530caa 0x1b7c048817f030a 0x604143864b03f2)) (q (w 0x1952048c64b03f2 0x243c24d84ab0a4e 0x2440dd81c30cb2 0x24632f80fb0c96) (w 0x51432c40a78ca2 0x6ec0e1845f0b76 0x39632e82590dbe 0x197c3258651014e))) (q (q (w 0x48c40d88c6814f 0xa1c05389e50c6e 0x2da426b40a78cbe 0x16142c3855d0936) (w 0x13943fe414391ca 0x2a040a1844f0b52 0x25520a1c0c30cb2 0x5ce31b81458246)) (q (w 0x232a0a1ca810286 0xfa412c845b0896 0x61632e86510c96 0x61431b81230be1) (w 0x29c0a1865d04b2 0x29e03b86490c96 0x1294251843105f1 0x2ca42c3414390ee)))))) (q (q (q (q (q (w 0x1434272849b09be 0x137a0c2c3650ffa 0x150427285851652 0x21ba0c4c5970b32) (w 0x139427a859511ca 0x10a45ba811483f3 0x62421681f909be 0x61c32b81850cb2)) (q (w 0x21c449c8a1702fe 0x197c14384a904ca 0x626041864900ee 0xa5e32b8a011285) (w 0xe045a78a25027d 0x18345a6829703f2 0x6ec0e181c10cb2 0x116c14384a90312))) (q (q (w 0x192403b80a70cbe 0x162c1f641898106 0xd9443b87fd11c2 0xd7427742f987d2) (w 0xd21cdc4650b32 0x10f455b846105ca 0x116c20882f90736 0x6042d8813b0bca)) (q (w 0x9741308939030e 0xa1c1f486df10e2 0x1f413642e58cbe 0x195c2a481871552) (w 0x1b3c22f857b0f4a 0xfa417281bd037e 0x8e432f865d050e 0xd940a1850c80fb)))) (q (q (q (w 0x8e61ad87728287 0x6ec23384650582 0x19240c4807c85cb 0x62605380770ca2) (w 0x2a040b9804b08b5 0xd54235404b84ca 0x195c15e8187099e 0x150427284f30af6)) (q (w 0x112c32c85a70b52 0x19741f4845b143a 0x5ce0a286370096 0x287422581630cb1) (w 0x24e40c3865708b6 0xfa40a2863702e6 0x267a0b1c04b0cba 0xb042d3846b0a82))) (q (q (w 0x19641728219085a 0xfa40b181bb0386 0x20c324804b0cba 0x62405380770ca2) (w 0x194404882b2814f 0x194432580e504ca 0x11145b440918cbe 0x137c214832916ea)) (q (w 0x195c0c2865903f2 0x24e450b817f030e 0x20c3248265058e 0xac2072c0770cbe) (w 0x2d3414b8381144a 0x70c0e086590c1a 0x1f422d80e50376 0x194404186490122))))) (q (q (q (q (w 0x1dc13282b304fe 0x10cc349407d814e 0x7cc55440918d4e 0x222c32d40e5830e) (w 0x168c40b8a430a82 0x17a43fe842d09ca 0x30c32c80e50cae 0x2a0413f82650586)) (q (w 0x1f403b80a70c96 0x1dc03e804b0c92 0x196a025c0830c92 0x11b40f881fb107e) (w 0xdc44398aa905c2 0x272c28d84e50cae 0x126c32c85170e12 0xb0c2dd81bb0386))) (q (q (w 0x192c12c88c7142e 0xcf443b41638cba 0x2bcc48041738ffa 0x1964279840b15ca) (w 0x17042fd845b02e6 0x604062813f0cae 0x24e4156817f030e 0x9741308637142e)) (q (w 0x16241618145058e 0x9fc0b1865d07d2 0x5ce0238008818b 0x934054818580d6) (w 0xab409f87e30052 0x62613f8aa903e2 0x12820f9c1230875 0xa4279840b1122)))) (q (q (q (w 0xab40c4813f0cae 0x183438481f30c6e 0x6f40e081bf0cb2 0xfa406281bb0386) (w 0x12c13f81630cba 0x1dc32880830c92 0x281a025c07d014e 0x6ac4ce407d8b3a)) (q (w 0x2bb429c40a783f6 0x7ec32d40c58a6e 0x624170864b077e 0x9b42728a991122) (w 0x194c0c38aa90ec2 0x58e384827f08b2 0x96400680a71355 0x1c8c246870e801b))) (q (q (w 0x343258417027e 0x195c27989cb1486 0x1964306865d02c6 0x6ec0e181c11502) (w 0x9fc1e08265017a 0x39449c864a814f 0x11ec52140e5830e 0x10142ea807d100a)) (q (w 0x6041f1814280fb 0x105c49c89010cb2 0x96412e864b0162 0x39432b807d0cba) (w 0x18dc50b82ad027e 0x29c0a282c70586 0x1164329826504fe 0xee4253845280fb))))))) (q (q (q (q (q (q (w 0x29e2d285a91122 0x139427987610cad 0x19643068709014e 0x194c0dd81c30382) (w 0x19741f88576814f 0x12042f689cf0716 0x19542db871b08de 0x17cc20d88b300fe)) (q (w 0x11b42a0842d094e 0x13440a085a50b52 0x6bc02d805d09ca 0x195c0c387610642) (w 0x14a4236882681cb 0x16942d48541089e 0x30c32c87fd09ca 0x192c539865b03f6))) (q (q (w 0x50e22c82650436 0xdc443e85591199 0x16a44dd84a71122 0x15920b1c4f30b4a) (w 0x129c043802b1442 0x12742d285a90caa 0x143427283e3142e 0xd943fe8a1d0db6)) (q (w 0x50c32e81630cb2 0x29c0a2863701ca 0x116432983c100fa 0x7c4236853c80fb) (w 0x2aa4268837b0a42 0x15040c383210be6 0x86c278864a814f 0x1c8a072c6bb08b2)))) (q (q (q (w 0x196c3258087082e 0x39432e8739001a 0x1834177851906de 0x6ec0e181c10cb2) (w 0x13941e08265017a 0x2c7c05386570b32 0x194c4db865f050e 0x60449c400d88b2)) (q (w 0x984464839b0c96 0x1974231857304b2 0x3436f82250dea 0xa1c58f8541014e) (w 0x194c03e865f136e 0x20c324804b08b2 0x1554522400d80ee 0x1de25e82e08097))) (q (q (w 0x160a006c00d0c9d 0xdec215407d8aaa 0x29e3f983428107 0x160a05ec37f0bb5) (w 0x10d431d40e58a62 0x58e09889ac8287 0x58c168418985aa 0x6be0ef89ac8357)) (q (w 0xb520e0c91505a1 0x70432481f3835e 0x706324800d02c6 0x177a0fcc1e51359) (w 0x86631b864d086a 0x7ec554827f0355 0x192400686570c9a 0x229416a421b8c96))))) (q (q (q (q (w 0x9760b18924844b 0x34130ca6705a1 0x34324821b02c6 0xc8410c421b8cb6) (w 0x19240fc82d48433 0x343248163001a 0xa5e15489d283f3 0x26ea12ec25d0c91)) (q (w 0x8cc29c42b383ca 0xf4406842e58456 0x8944dd42ef87b6 0xd4a112c00d12ee) (w 0xf2a033c06700be 0x107c03380cd013e 0xdec472845b084a 0x161429d865107c6))) (q (q (w 0x8ac11881eb0dea 0x89415a813d0aaa 0xb4416a84fb0436 0x7ae0e081f9001a) (w 0x15ac1de83b501ad 0x35c3cb80cc844b 0xb8417a800885f3 0x14ec2128353008a)) (q (w 0x414086810b1432 0x125c17c8099012a 0xb444bb80c508f2 0x5e40b88377044a) (w 0x13ec09f81df02ee 0xb544bb845b0332 0x2abc32f4045801a 0x192432b864d0cb2)))) (q (q (q (w 0xb4415a82e508da 0x7ac10d800d008a 0x4fa022c1c103f2 0xb544bb8105835e) (w 0x195c10c86528217 0x3402284590216 0x192400681630c92 0xb544e88104808b)) (q (w 0x58c0068649008a 0x1832022c649001a 0x61c49c4105931e 0x9fc0dd86570c9a) (w 0x192409882d105aa 0x19244d6800d008a 0x42e53f89ac808b 0x1160068649008a))) (q (q (w 0x19244d688a70019 0x17a41d2865c821b 0x279447085990a1a 0x9fc0ccc65f0cb2) (w 0xd9432c41c1843a 0x19444bb81c103d7 0x7ce0f9813e8383 0xb540dd82d10382)) (q (w 0x4340fc800d0c92 0x19bc3af86ae8383 0xc6c26f84e50b32 0x2a64136841b02fe) (w 0xbbc29d86530c9a 0x8cc115823104a2 0x1164168827f12ee 0x192402281c103e6)))))) (q (q (q (q (w 0x19240b1810d001a 0x42c3244045801a 0x26b2022c045001a 0xd940cc410b92ea) (w 0x25dc0dd86590ca2 0x3448a813f043a 0x4fa086c1f904fe 0x1140868a530456)) (q (w 0x6ac324800d0312 0x1924085800d0c92 0x15644e9400d801a 0x9e437e80f2808b) (w 0x43658e85a68217 0x49c34241638abe 0x49c31041898c62 0x6664068804824f))) (q (q (w 0x6ae310811f0c6d 0xb4416781e50265 0x5d456588428383 0x146428d8aef0b3a) (w 0x7ce0f082a9053e 0x169c2d283fd1331 0x77c09f855f0b0a 0x116416882cf0266)) (q (w 0x18841fc846a83f3 0x7e40b14219801a 0x77c09f82190cba 0xb3c32c813306ca) (w 0x58e00681c105a2 0x4cc384892f03e5 0x116c5a8897f05aa 0xfe40b189150552)))) (q (q (w 0x6a400686210cba 0x11643e5865283e7 0x188432e83f903e6 0x7ce0d4800d0c6e) (w 0x7cc2888b5316e5 0x58c53382a9122a 0x6a400681ab0352 0x7ce1fc867882c7)) (w 0xd9c30d83f90c11 0xb420fcc46708d2 0x58c1558219952a 0x1638c9e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,1425561),(22,954875282531164297),(24,109962371203209),(26,12175328519692197920838),(32,66800641758581733673107611),(34,9335147007963584495797),(37,1121529914053157045),(44,102264245534767),(51,71334740848004539675189385),(59,1121524414548639913),(62,136905507012789),(65,990912328102002771),(67,16309379303),(70,15571026040),(71,8892398125847945208020),(72,1135035763588415581),(83,73450914529229594131062918),(94,284752506234715910802440798214),(97,16980582641),(98,9003105606937009897652),(113,3062420740409147867142),(114,1121529913449144499),(122,119859250954395),(123,98410317701146),(126,15287927286549306779912201321480167450),(127,1116992773347090489),(130,10470162465),(132,995398333932773533),(133,8043627195683594010770),(134,9335174031759029797016),(147,10201079841),(157,222104838832168),(161,864776896603971648),(162,35738087718941),(165,10847144907794660253719),(172,968374537145409671),(177,139100502360111),(183,108807788399861599707005000),(185,707145415577936006),(193,73753441096000287909757084),(194,53198639728292686321483910),(196,1080969473886650401),(197,17531121683048928624328710),(198,32038452888361113923944458),(204,9187523510829668032681),(208,119311441518758),(209,563016479981961241),(211,33853944816845430664527933),(213,10470228001),(215,106114751733807),(224,1085473625686114456),(243,8892393607402158932112),(244,102816619348082),(245,1966161),(249,1116994968142430233),(252,1116976280136024096),(255,66524816048153),(256,34456525915544701164929030),(268,106115489833007),(273,11812593707),(275,133603213631638),(276,309521281802277595749064212552),(284,8892123343588780810296),(285,1085489020795486384),(296,138553096110173),(302,1139516821147599001),(304,12953542816),(313,16106881056),(328,1135043460774387827),(331,9335151511563211907253),(343,76473561164688343220781212),(345,132504104607918),(364,216059672625224),(370,133605830926517),(372,132503232192559),(375,968389929100058772),(390,14630608971),(391,1139543212648005808),(392,132504641470601),(395,1049431081818857606),(398,3357685765020355543046),(403,58830449516621),(410,50032946708506),(411,262471399174598938028843532358),(413,1116992769119141913),(431,68727060889677),(436,15569985623),(437,62129655570505),(441,15906709713),(443,16107839632),(444,117112015749264),(448,1085496716571312273),(451,15637840049),(452,102158511920029105136517204),(454,34458186293668466460885072),(460,35737819283481),(468,8929278037767620452402),(471,1751950838689570863),(472,9187577560622870315189),(489,119861331779735),(494,517972787932479526),(509,36271058496239748084465688),(529,1121526613839683676),(545,1139544312226996437),(546,66196547657538609962229900),(547,68725583904785),(548,121510733349021),(554,138553297944732),(555,62128312811537),(561,8120926281),(595,139103053611165),(609,9150670557827942711496),(612,136905372663988),(624,9335174031210683580598),(639,9298244509318241714380),(642,4464621020978478514208),(647,792729751819272330),(648,139104932995265),(649,130307833077937),(688,1121531011081502901),(691,1135026962529230864),(692,9298262511619103187123),(698,4464621021529240969264),(713,103916399558813),(725,213856219643910),(727,216055242899462),(729,34456525915544702910005266),(730,1139516821147066461),(731,224851335921670),(732,224853617901608),(733,544992735355478071),(735,1121515061384069190),(737,3187043),(738,213310893555784),(739,3186983),(740,102816082608267),(741,3318091),(743,7584055328),(745,544971292731129894),(746,139104933011672),(747,1135043460169924701),(748,846779546565230738),(750,222656742391880),(751,414381198463688733),(752,224306009833544),(755,623996742093032377856596476104),(757,3187027),(759,132505379938449),(761,58830046847058),(766,33853944816845430664527916),(769,1085489020191482032),(770,9003105606939157643476),(771,1053945679448522926),(773,85771571306524),(783,1116978479696125980),(788,136353804386393),(793,134702456807590),(798,963856090553622614),(799,119856431841327),(802,1117012564556595289),(803,138548934844507),(847,1117019161626460249),(857,10201538649),(858,14832836817),(859,1094503917638443206),(860,1117024659184681049),(861,119311441690777),(862,544999334170386520),(863,1080990364070625361),(864,9664602193),(865,16107307089),(866,8670956099179688108171),(867,3099395317540793450536),(868,9150666051479267770566),(869,119311240405195),(870,129205167055014),(872,100617059246215),(873,508942495779250208),(874,8855139778499468304443),(875,129204092354606),(876,66526292607008),(877,4464621016580431937568),(878,1094477525801844870),(879,562985691509096496),(880,1139543212648366288),(881,136904768675993),(882,1139547611231568050),(883,103914385932352),(884,132504104542368),(885,120407060603014),(886,102814874558598),(887,1040432131049119914),(888,139103053766856),(889,16643727447),(890,136905573982361),(891,15637840039),(892,106114953126063),(893,136905506881703),(894,103366643826827),(895,1062978718233223343),(896,132504104698031),(897,1139547611231699122),(898,1094504467595583658),(899,127005875372207),(902,1085494517078286505),(903,103916131229862),(904,8523265060698026549423),(905,127005875364010),(906,1134992872366907451),(907,562985690770702365),(908,128650578813027),(909,133056611278947),(910,116560246309013),(911,66196252509633430609363084),(912,16980582512),(913,9150670557827942449320),(914,106115154436265),(916,132505715417264),(917,138554573168849),(918,6494024117452704669832),(919,1135039612953886896),(921,136355885326525),(922,1918659564040838266886),(923,66528238567449),(924,138555109056627),(925,96768768417927),(926,1116998270905163831),(927,9298244486775166017692),(928,1761370),(929,563016481593065532),(930,66528238559257),(931,129207784136843),(932,1135044011537268916),(933,544971292731113504),(934,788221201503576162),(935,11744403495),(936,76472675203001665288863776),(937,62129386684433),(938,1139544862318485724),(939,105561236906039),(941,11745444009),(942,1139544860908855477),(943,517946946456313882),(944,486447589735489583),(945,96218610188433),(946,139102986403949),(947,139102985756733),(948,1085497268072218825),(949,463901551636135983),(950,837755298839748666),(951,282277533035026848158482759750),(954,1139544860908855483),(955,130304007086160),(956,905332938320978086),(957,563012083009683516),(958,83568722632727),(959,563012083009585200),(960,7084252354570109820987),(961,121510599164104),(962,96768768565387),(963,121510196502728),(965,136903694622889),(966,129204361674891),(967,601675432936124829964601581606),(968,1094477526070509718),(969,1094477526070542490),(970,1139543212648243404),(971,119311374540951),(972,133605831188693),(973,1121530462063894697),(974,995408229403074696),(975,118209782145162),(976,1094498968359362743),(977,100617461874835),(978,563016481593032760),(979,68725584314442),(980,1099011915513651410),(981,981878737481195666),(982,9298244509318241820880),(983,139104933011688),(984,563012083009732682),(985,1121528813870252208),(986,106115489833113),(988,72845455022300008735309849),(989,134702725243050),(990,544997684231471129),(992,1099011914909311159),(994,127005875404967),(995,16443138216),(996,7584186472),(998,7453250304037310570635),(1000,106114617516192),(1003,66526627758105),(1005,134702188167317),(1006,56630755123222),(1007,68725382578205),(1008,69521204589670402100478086),(1009,100616656593031),(1010,68725584363552),(1011,106115422724249),(1012,5903647236803349586055),(1013,139101174210713),(1014,1094492919233421465),(1015,562985691509096473),(1016,47833453879321),(1017,8966176068551625236614),(1018,6863008549520195043499),(1020,50583440990233),(1021,1085484072456224913),(1022,62129655259183),(1023,623996742240588306150480822446),(1024,1035928531555958952),(1025,544997684231815238),(1026,136904701575337),(1027,136905641320616),(1028,136905506881704),(1029,133605830836307),(1031,1121529913046130869),(1032,1044962122311319752),(1033,1080969467712102432),(1034,1121530463808970968),(1035,1139547611231781084),(1036,1121530463741853863),(1038,1121529911972389045),(1040,9298276039463033012434),(1042,136905372803252),(1043,1062978719844090060),(1044,68725584298016),(1045,62129319895114),(1046,851278747542053002),(1047,132506789404852),(1048,136904835915956),(1049,1121528814205984976),(1050,292764215570333721),(1051,12282380423),(1052,65893393987040003142942866),(1053,8633918497494601515146),(1054,76473708761179823231574216),(1055,133605831123122),(1057,1089973376687440038),(1058,9187573055923462799573),(1059,134706416558269),(1060,127005875183751),(1061,8892393607393635139616),(1062,73448811145479500027363354),(1063,264944558653512676857186967592),(1064,76171514199766513923891408),(1065,97311141625888),(1066,616566985867709920896671506464),(1067,824256600088977543),(1068,100617260769449),(1070,1139544860908806301),(1071,544999332492271641),(1072,56630755123282),(1073,517970588104065111),(1074,106115557032093),(1075,37783101318056363772248104),(1076,97314363211856),(1077,563012083009781840),(1078,9335151511563212128460),(1079,16711876725),(1080,562985691509030944),(1082,34457559077345613054541842),(1083,7584055384),(1084,116005658132571),(1085,127005875314838),(1086,132503232192657),(1087,563016481593196636),(1088,544999334170198057),(1089,74962256293718162583216328),(1090,563013732679901276),(1091,1085494518957662409),(1094,1085473625686147217),(1095,132506990485703),(1096,132506990485680),(1097,76171477315286115515269330),(1098,7969961806681882173575),(1099,1139544311555875029),(1100,1139544311555645621),(1101,6241755206),(1102,1842016232757452818),(1103,869298093920854161),(1105,58830046847002),(1106,106114953126033),(1107,139101174235281),(1108,1085496717980950733),(1109,132504104468625),(1110,132504104444049),(1111,9298276039463033086162),(1114,1139516821147566234),(1115,8966180598543021744346),(1116,1139543212648243401),(1117,626471110829865676385589756092),(1118,846779546028187787),(1119,1058449279075721355),(1120,118207768879242),(1121,4612231016109069262889),(1122,129204428857483),(1123,1116992767508578336),(1124,37783396483980339681173564),(1127,133603213631654),(1128,68724845707293),(1129,9298240006267967611082),(1130,14026506272),(1132,1139544862318362829),(1134,136905572974624),(1135,136903762043084),(1136,68725315903568),(1137,1044962122311344342),(1138,136903761952921),(1139,14563377184),(1140,136905372786904),(1141,136905372664009),(1142,1139541013624946888),(1143,562985691509096480),(1144,139104933028008),(1145,797205857883873312),(1146,1139547609687875765),(1147,8929070911221921120426),(1148,842273747780214938),(1149,12886081569),(1150,136904701575348),(1151,136905372663977),(1152,7969754636150751019153),(1154,136905506881717),(1155,9335174031210750632136),(1156,1094478076094898330),(1157,68727060914280),(1158,1121529911972421813),(1161,7969808679346547925142),(1163,995415378108162204),(1164,1842034374364004401),(1165,4317056072838673784854),(1166,106115489833105),(1167,36272091640008665385730100),(1168,121510599155912),(1171,1121529913046393045),(1172,1085497268072095913),(1173,1099011913835520147),(1174,9150666051479267909830),(1175,14026473504),(1176,1085497268139008167),(1177,8634121186418619629703),(1179,8965964399367460831366),(1181,139104932790453),(1182,1139547609687883957),(1183,76473745654662473696542925),(1186,37783396502006285545832488),(1187,128100688592944),(1188,8375664079363223412871),(1190,563000535318700064),(1193,102816485294234),(1196,1067482319538225327),(1197,133605831155925),(1198,7584022560),(1199,8892389116999019921583),(1200,132502896590993),(1201,1058449279075868826),(1202,76472675504782428916056208),(1203,58034195414786414059061384),(1204,1139544860908757171),(1205,1053944579131490442),(1206,132502896558225),(1207,1044962122311000233),(1208,1094478076094881962),(1209,1058470171877130378),(1210,106114214731921),(1211,106115020071065),(1212,1094478076094660755),(1213,76472675500278829288685715),(1214,8117414157133615882380),(1215,132504104632497),(1216,128107668996300),(1217,9298239962829606625341),(1218,1121529913046163637),(1219,73753440677124285508771914),(1220,1040428282691272873),(1221,103366643761299),(1222,11745443879),(1224,8966135548799832473746),(1225,127005875363990),(1226,8523413684433464967302),(1227,69823804979450584575099014),(1229,9335151499467107565724),(1230,517946396499173414),(1232,562982392705753130),(1233,297140974715045566830726447156),(1234,563013732679901244),(1235,522480785875066930),(1236,9187577560622870315190),(1238,1179695),(1239,128104917229737),(1240,7305658333200297050248),(1241,7674638256167917256751),(1242,16912195675),(1243,16913219677),(1244,16108036204),(1245,1425552),(1246,1135039063265132714),(1247,562985691509047338),(1248,15637799081),(1249,6174277649),(1250,1040455773099180166),(1251,1139544860908757149),(1252,995415378779332754),(1253,1139543212648366256),(1254,58829979648070),(1256,106115422920864),(1257,1139544862251368636),(1258,76473561182700542774075563),(1259,96768768680071),(1260,127005338452103),(1261,842272098177376402),(1262,8670987648018593210506),(1263,1058470170803527855),(1264,1058448728514551943),(1265,128651249983597),(1266,10470006877),(1267,127005405601927),(1268,132503232192687),(1269,1139540462124204220),(1270,134702725243019),(1271,544997684567400496),(1272,134705611301043),(1273,139101174456496),(1274,1121528814205984944),(1275,1139547610761617589),(1276,136905574031573),(1278,5905842193),(1279,139104932995288),(1280,9298280541963685331113),(1281,1121523315976298665),(1282,133602945179798),(1284,127008761045161),(1285,120409946644614),(1286,1049453073729159215),(1287,127557711364185),(1288,127005674037415),(1289,1053967119455486127),(1290,106115422748829),(1291,9664208929),(1295,112163810410637),(1296,7969808679346547925128),(1297,1139545409590984885),(1299,119311374590104),(1301,128105386942614),(1302,9150688559029829476539),(1303,9298276039463032750258),(1304,139101174407344),(1305,138548129792081),(1306,100617394970791),(1307,100617394978991),(1308,1053944579198673031),(1310,74962293209700666021634215),(1311,9187577558970112794774),(1312,9150666051479267508390),(1313,1062978719843827886),(1314,136905574195431),(1315,1121523862846480534),(1316,106114147680413),(1317,58830449500202),(1318,981870491076845706),(1319,106115557187752),(1320,846779546229465235),(1321,118209782366361),(1322,8892389116999019921579),(1324,9298249016208954138736),(1325,106115489980585),(1326,544999334170386488),(1327,129205167063215),(1328,1089995916138832007),(1329,106115422748817),(1330,98966315344009),(1331,12953559227),(1332,824254949345083530),(1333,7121285486199533084817),(1334,1094478076094898346),(1335,133603213631623),(1338,120409073868828),(1339,118209782145048),(1340,100617126535337),(1341,118209782366355),(1342,127005875388591),(1345,16309346410),(1346,8892267489015909548092),(1347,517946396499173398),(1348,1139513522210095258),(1349,100617059377302),(1350,100617462005907),(1351,1139516821147631786),(1352,1139544861982597307),(1353,8486322025807343845510),(1354,106113677893679),(1355,66498447197151379519078544),(1356,85768014356507),(1357,139101174407328),(1358,1139543212715114672),(1359,97318524502185),(1360,129205167055017),(1361,94011465785382),(1362,508942496047685664),(1363,1058448728246075526),(1364,481918149437308975),(1365,138554573168781),(1368,72543223887199210361200780),(1369,869298093920878737),(1370,1099011913835569335),(1371,222659493994568),(1372,4612194984014589165601),(1373,98967926202513),(1375,1058470171944239243),(1376,837770148085809267),(1377,9150666051479267565734),(1378,842259452384067718),(1379,34457559077345613054541851),(1380,76473598089726430331855014),(1383,1085496717511073962),(1384,954875281457422473),(1385,106114617417881),(1386,127005405601961),(1387,8633913992244163068039),(1388,563012081935450129),(1389,1085495067035623600),(1391,1085473625216540847),(1392,136904768585881),(1393,1121528812057993369),(1395,1139547611231649980),(1396,62128581246993),(1397,50033148035101),(1399,1139543212648169648),(1400,309521582225735383758389182496),(1402,1139547611231387805),(1403,91816201084998),(1404,1085494517279621265),(1405,9335174029561348718773),(1406,544997684231667760),(1407,1121528814205567121),(1408,8929061901823508865193),(1410,4929207425354548001194448855941256),(1411,96218610016391),(1412,119855156756512),(1415,1135043456008904736),(1416,1049458024551973016),(1417,401447),(1418,1135044011469840553),(1419,842273747646144679),(1420,119857237680263),(1422,1121530462466654360),(1423,68727262109756),(1425,66526628208672),(1427,5839069206),(1429,1139513522344231066),(1431,9664430112),(1432,138548935262240),(1433,100617059377297),(1434,9298280541963685781680),(1436,1121523314097201318),(1437,4612104892779514535976),(1438,9298262516566905512115),(1439,139100906021032),(1440,1080899648723738656),(1442,1139540460647669941),(1443,66527366406166),(1448,16106848288),(1453,7047159895),(1455,131951059730464),(1456,131951059763232),(1459,1080899648455303200),(1461,544971293066715168),(1462,1139514067670204448),(1464,1085481872895901865),(1465,76473745542053789032677545),(1467,68727060914224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86e31a83f90d61 0x16620f9c1f30c49 0xc841d181810bfa 0x2c7c13682ff06ca) (w 0xa3c23485df066a 0x187c10d81f31532 0x104412881a9001a 0x18a422c86448303)) (q (w 0x116431e868e83e7 0x279432f422584a2 0x10cc51942f588ce 0x173a17cc46b08ce) (w 0x70432f865913ca 0x34168811b0432 0x6bc16743298352 0x7e4219821a866b))) (q (q (w 0x68c32e42f985f2 0x10ac521832e8347 0xeac00380890a02 0x116c05c8b1d05be) (w 0x291425883d7081a 0x20dc2c28583091a 0x8cc387824d1002 0x6a4006813f0456)) (q (w 0x7cc17a40898652 0x119a17ac1a9001a 0xa9c17a86470302 0x293c044813f0652) (w 0x21940d540898652 0xca40d4800d0112 0x77c09782d48113 0xbd604489ad0303)))) (q (q (q (w 0x4f417a8a670569 0x1ae2044c3290112 0xbd6233846906ca 0x1834194c1250c41) (w 0x6ac19ec181065f 0x18c408f86428687 0xdfe3878842823f 0x43c08a83bb0135)) (q (w 0x58c044864e8717 0x58e43b86588113 0x27f21cdc2ab1239 0x7e417c85670c8a) (w 0xe96097807085f3 0x15f21d5c34708a1 0x1db433943b5893a 0xb440c088648777))) (q (q (w 0x21dc2c58506877f 0xfb61b2849d0d7a 0xca4306812f077d 0x115c30643298356) (w 0x101e257872e877f 0x28540d5440b83c2 0x1e8a214c11b082f 0x139c4f7443b8152)) (q (w 0x115e30e86170c32 0x1aa43518a59134d 0x121e3bd865888bf 0x229a250c7430cb9) (w 0x1afc3bf44a38262 0x12a615c8088894b 0x12c631883eb0d15 0x29420ccc4b30331))))) (q (q (q (q (w 0x10413d44d78116 0x13ae2888b148083 0xde2277c13d16e5 0x117c34e437985ba) (w 0xbac32a445f8d56 0x190406e869089e3 0x149e0ad8a408a43 0xba29ec1911379)) (q (w 0x12a432443118622 0x19240ed82d48acb 0x17ac2a283888aef 0x2c021c4c5c50276) (w 0x21644004545827a 0x162e3148b5e8afb 0x1a2a2d6c1d9059d 0xb3a2d8c6ab07d2))) (q (q (w 0x1f4409f45bd8df2 0x174621a85ce8b83 0x115a2edc20f14f5 0x1a6a22bc49d0ea6) (w 0x115e22b86a1094a 0x7fa252c1270c9d 0x2bf432a45df850e 0x1796219877a8bc7)) (q (w 0x233a2f4c3651399 0x29b4151813f029a 0x83c00445eb831e 0x3322f8c2790bdb) (w 0x93a2fcc0950256 0x64c55f45fb946a 0x18661c7853a8c2f 0x43a30ec2630af5)))) (q (q (q (w 0x50c33f461f8256 0x193c09186368287 0x17c615285f08c7b 0x45a320cac50c79) (w 0x75c0da4643877a 0x191e2f986568c8b 0x29e2345c83d05c1 0x5340d9469b83ae)) (q (w 0x6fc57846a983ae 0x1afe2c7865e8d5f 0x34a367c22f12d1 0xc62183c3070616) (w 0x2a5a016c4bb005a 0x228c32b430b8272 0x1c2e32989b70e13 0x190631e80eb0c81))) (q (q (w 0x197a393c901027d 0x1e6422847318e86 0x1c401587fa8ea7 0x2584023872d088a) (w 0xe1405e444583ba 0xe160f8880a817b 0x186213ec18f04f9 0xe5429f46198aae)) (q (w 0xbea109c2130eb3 0x29d413c43098612 0x19423b6c27f0532 0x1e1c46947718efa) (w 0x238a3b9c7991042 0x13cc413477d8956 0x1cf639e86648f0f 0x18ec34180dd1145)))))) (q (q (q (q (q (w 0x6da31dc6710cfe 0x191c32944918922 0x1e261bc83aa8c8f 0x18823d1c8710cfd) (w 0x1ede327865d0bbe 0x193c3dfc287118d 0x1f2e2e786948f87 0x133c45182670ef5)) (q (w 0x121a133c32109ce 0x121e32b864f050e 0x602b80550001 0x114207bc0f71099) (w 0x1f0a3e7c2db05ba 0x111c30847d391f6 0x6ec3d188fb10e2 0x1e64228834d0a32))) (q (q (w 0x23ec3e9885108f2 0x1fb43db44478f12 0x1eb442884af027e 0x130c0bc88088f47) (w 0x1e64228834d0a32 0x1eb43e787a308f2 0x1f0a3d1c4470f12 0x21143e147ad90a2)) (q (w 0x1eb63d6834708a2 0xd1c1a688f30a31 0x1ede23c879908a2 0x1abc43847ad8f5a) (w 0x1c1a357c2870cba 0x1abe357864903ba 0x211435747d390a2 0x1edc3e9834708a2)))) (q (q (q (w 0x191a357c7a30f5a 0x1abc32747ad86f6 0x1ede2168a848d5f 0x132c23184e910e9) (w 0x197407b864701be 0xe7c3cc884508da 0x10b43db834708a2 0x77432b83210a3e)) (q (w 0x1e8c252800d0782 0x323dbc2870d5e 0xd1c1a6851903ba 0x129423c879908a2) (w 0x193c35787a30f6e 0xd343a946af8ca6 0x247a3a9c8b708ee 0xe8c1ae8361129a))) (q (q (w 0xe8e58f87e508d2 0x1cd23d1c8250a35 0x121417681a502d2 0x15cc23684830586) (w 0xd1c23288270ade 0x166427284c306b6 0x2c7c07080df0a92 0xa1c216865d01ee)) (q (w 0x21bc58f42c38caa 0x1abc3a987cf0586 0x180a161c64f050e 0xb0c3294573868e) (w 0x120c2b886de8587 0xc742fe82ed034a 0x37c2a3859908c6 0x195407b8b1f0f4e))))) (q (q (q (q (w 0x22ba0d2c2870cba 0x21141d5431d88da 0x24144bf43ab90a2 0xd9c456860c8ae3) (w 0xd3426145fd88d2 0x46c1684603868e 0x1abc37488648d5f 0x115421685fd0236)) (q (w 0xee42c242c38586 0x15ca374c4510bfb 0x22c3f045718ae2 0x7941d24735800a) (w 0x197a1d2c34f068e 0x99c32b42c38586 0x99e161842d0cb2 0x37614780dd01ed))) (q (q (w 0x21dc442856f10d5 0x1a5c349828f86ca 0xb0c21682670d2a 0x15be231894484cf) (w 0x19642b788c30c9d 0x22022b7c5990b2e 0x1f241f888670b1a 0x12741b2887708c6)) (q (w 0xa1c14586850d02 0x10b43a9865d0ade 0xbe22b7c2670586 0xb4408d812f025a) (w 0x115421680f704fe 0x200c17685b6825b 0xfc41af846d0bc2 0xfb4231849d0ee6)))) (q (q (q (w 0x10b407080df0caa 0x1f3c2b78659025a 0x197416182670ea6 0x172c1738034825b) (w 0x152445b813b0d22 0xb5c1b184e509da 0x230c46485990b2e 0x1a5414384c7085a)) (q (w 0x8842bc40358d2e 0x5a44a288670b2e 0x17142e18475090a 0x1f24231850d07e2) (w 0x10b41af836507da 0x1a4424e84c70a3e 0xb0c34a82670ea6 0x193a096c12d0d2e))) (q (q (w 0x15042cb813b850e 0x5a6096842d0b0a 0x8862c0848b0a6d 0xb52133c9e30cb1) (w 0xbb609f82d78f16 0xbe6216811b08d1 0x155432c836505da 0x4b40b482c30b0a)) (q (w 0x21d40d2412d8cbe 0x37c2a384630c9e 0x4ec28f80f7163e 0x140c26d846d0782) (w 0x196207bc65d098e 0x197407b865507da 0x4ee252846681ef 0x1fb42234169880a))))))) (q (q (q (q (q (q (w 0x8ec38681dd027e 0x1ad41ea842d090e 0x11e43e7840f001a 0x4b41d983d11042) (w 0x3dc01a867e834b 0x2b4c0d287530c06 0xf8c216840f001a 0xccc3e7892108aa)) (q (w 0x4b41d98451069a 0x3de19087b0806b 0x10141f1842d0275 0x26ea01ac12d006a) (w 0x58c1d2823b03b6 0x115422886b5006a 0x4b41d983e3085a 0x4b643c8820806b))) (q (q (w 0x1c2201ac0350cbd 0xd5423441a59532 0x10b4161ca990836 0xd5605885fa85db) (w 0xd8e006835f8fda 0x19743a582070c95 0x6ec09f853b0c9e 0xc6428d859b02ee)) (q (w 0x129c17884ad0ed2 0xd94323865906f6 0xbb401a846906b6 0x77457c4447885a) (w 0x121e1c3851488eb 0x129c2cd85591122 0x191c32c837b0a6e 0x11e4234835b06ca)))) (q (q (q (w 0xbb401a842d088e 0x4fc1568044888f 0x24023806b03aa 0xdec1f080ab015e) (w 0x46c17884750c8e 0x1294015800d0c7a 0x774448448b91f6 0x25405580ce89db)) (q (w 0x264405887268a2b 0xdec29b85590a2a 0xac24584790c8e 0xd421684a5094e) (w 0x18f447d811b04ca 0x2242223c653088e 0x225c229448b89e6 0x151e45b8477069a))) (q (q (w 0x194a2a4c2db122d 0x22ec1f0456f85da 0xfe413f864b14ee 0x197423382c70e96) (w 0x122c44781bb0c9e 0x4fa2c0c27309e6 0x10b42c0458d8ab2 0x15bc227844d05c2)) (q (w 0x13b22b7c035088e 0x50400f44ed89e6 0x2424288c105e6 0x209c26f846d0326) (w 0x288406244858056 0x22dc23b83630b36 0x1214462832c86c7 0x1f2428684e50376))))) (q (q (q (q (w 0x197432c81eb093a 0x145427683630caa 0xb84252800d0056 0x23ec31e844f089a) (w 0x994223856f0236 0xd8e01a85d5006a 0xf82110c22107c1 0x6ac16144478922)) (q (w 0x2a6c4ba813e890b 0x1214161811b020a 0x6ac17642c38ca6 0xd421682c285db) (w 0xaac38042c386c6 0xd41b182c3090b 0x24a42cd853a8923 0x6405b81610116))) (q (q (w 0x12b417883e1092e 0x223c1f044ed801a 0x264429f859b0116 0x129c27684790a6e) (w 0xd421684910f5a 0x124613282c306c6 0x13b608d8ab3065d 0xaac3da856f85ea)) (q (w 0x160410c86488b03 0xb0c21684910556 0x163210cc03506c6 0x13cc24585a503c2) (w 0x2b4c216856e8923 0xd415584a70922 0x160635782f48adf 0x1244216856f001a)))) (q (q (q (w 0x86401a82ab094e 0x192210cc3630586 0xd7c17642c38112 0x86415c82c30432) (w 0x1592176c65306c6 0xd8c1768219090a 0x1244253435f806a 0x227c5b044858556)) (q (w 0xaac3da842d09da 0xbb415c82c3006a 0x17541af83630432 0x18f42334219806a) (w 0xb0e216821907c6 0xbb62a485470c05 0xf8c21686bb0275 0xb0c10c8035089e))) (q (q (w 0xd7e36a86848587 0x6920c4c8770311 0x223419741a5885a 0x10b4233811b06c7) (w 0x69410c82ab07c6 0x113c35d82c3006a 0x58c10c81a5006a 0x69610c83e3085a)) (q (w 0x10b422982ed02c5 0x8641d983e3006a 0x1e540b142c3834a 0x10b40d282c3089e) (w 0x194c10c83e3006a 0x1c0c11582ae834b 0x266c132883308f2 0xd341a380350aa2)))))) (q (q (q (q (q (w 0x8640d283b308a6 0x6260c48466855f 0x69420283e3055e 0x47a157c42d0432) (w 0x1444233846506ca 0xf8c21682af023f 0x8640d28035080a 0x6942008035094e)) (q (w 0xf4429d42af8432 0x1b8425c813f0456 0x10141f181890aa2 0xd1c20283e3023e) (w 0x15441d9899b08a6 0x6942168035055e 0x69420084a70432 0x18da01ac0350432))) (q (q (w 0x4763278621023a 0x22142f98541130d 0x2ac44d6411f8642 0x195c08f86588313) (w 0xecc428840e823f 0x82c09f41a58f9e 0x24da157c1090433 0xd432642c3917a)) (q (w 0x13b610c82788923 0x2b1a288c42d165d 0x1974323870b07e2 0xa8456a813e87e3) (w 0x7744f386ed0586 0x115424885110adf 0x14442b788fa8a23 0x20ea288c4550922)))) (q (q (q (w 0xfc4233456f8dba 0xfc6234835d06c2 0x1636216851f0782 0x57c2e1c0b50f21) (w 0x242401f8ac482bf 0xd1c0d245cb94da 0xeac1d9840508a2 0x12921d5c58d034b)) (q (w 0x14441d58405801a 0x14460eb89d68757 0x10b423c87ad1041 0xeac2c6c4790f32) (w 0x183c09489c28dab 0x19c4228857303ba 0x11e43cc8035085a 0x27a42b941298756))) (q (q (w 0x1e64094898508a2 0x4a636a83ab08f2 0x8a41d183f3034d 0x17cc17f86a70c5e) (w 0xe2a0d3c46708d2 0x36439a887d0272 0xdec13f88a30a7e 0x119c0d382c707c6)) (q (w 0x6ec23c85030a3e 0x3428c864f0cae 0x1f3c4c2856d085a 0xd3c1a683470666) (w 0x115436a849108a2 0x4a41d584790f32 0x932094c129080a 0x4a432941a787a6))))) (q (q (q (q (w 0x2b7c205813e8253 0xee43cc853b08f2 0x76c2b98451075a 0x11b427484ca8747) (w 0x11441cf879910ea 0x16403f81e50ae6 0xf043d388a308c6 0xe8c324851f085a)) (q (w 0x19ec33a83210252 0x16601a8679006a 0xa7420582190c0d 0xa7415982ce8433) (w 0x115409483a300b2 0x11441d289ba80b3 0xe8c0d284790f32 0x166094845500b2))) (q (q (w 0x8640ed82af05a5 0x11420d2c29d0816 0x18fa10cc1db0ae6 0x86433082cf03ca) (w 0xa740d284790f32 0x4a401a80590ce6 0xc7407b405988aa 0x19ec33b85f306f6)) (q (w 0x1312094c42d0cea 0x6960ae89331382 0x86645e8ac50585 0x23ec59741a5834a) (w 0xace0ea8ad4855f 0x694150813f055e 0x2082094c129085a 0x4a609487991106)))) (q (q (q (w 0x3428f84a507e1 0xf6c3c841a58782 0x692157cab502aa 0x1643e78129085a) (w 0x1a8a094c03508aa 0x69623485f306ca 0x11cc2fa89190efd 0x1dec1b282930f62)) (q (w 0x19ec33886770642 0x23f218ec47f0cea 0x14bc2c243a3921a 0x54459c43a38746) (w 0xf54486813f074b 0x147c18e83a307a2 0x57424c43a3885a 0x280c09f43ab85ee))) (q (q (w 0x10b418e83a3130a 0x4a402c80350a3e 0x19ec07b8676863b 0x46c23340f78cea) (w 0xf8c00480eb0716 0xe8e13387fc8717 0x26b21e9c79d1359 0xe2c110406d80da)) (q (w 0x82c29a85310076 0x9e413d8009016e 0x8862e586ed12f2 0x4241a3834f00d9) (w 0x16141dc853108a2 0x3dc17b83e10026 0x1b6324803508da 0x3dc03685350c0d)))))))) (q (q (q (q (q (q (q (w 0x4ea036c03508da 0x34110806d07c6 0x4a418e846d01ee 0x10b401a805908aa) (w 0x20141f1816880db 0x3dc03682a1027e 0xd402c845508da 0x2dda036c129085a)) (q (w 0x19c433b86490386 0x23f207bc6750cf6 0x4fa07bc0f7130a 0xf8c0b1413b8332) (w 0xc7403680f7085a 0x194c02c80350252 0x192454a8a1480db 0x13b408182d081ef))) (q (q (w 0x193407b829d14b6 0x1b622a803500da 0x5e40d940f78b1a 0x16408f865e8253) (w 0x127c114411f885a 0xd94273887710d6 0x147c21684510666 0x1a4c34c856d0f32)) (q (w 0x47c34880590d2a 0x166036847901ee 0x1b61a683410dfd 0x276a07bc645027d) (w 0xd9432a849d10d2 0x85407b86590cba 0xeb41dc853b0416 0x6443a9806d08a2)))) (q (q (q (w 0x1e3a07bc49100b2 0x51c32a411f84b2 0xcec3fc41698482 0x5a607f81690c46) (w 0x1a04332873d0ed5 0x14ec0f8816982d2 0x180c22883ad0772 0x3dc2168649001a)) (q (w 0x66602c87530f9e 0x9ec3c484d50985 0x1e641688103025e 0x66414e860308a2) (w 0x1d4c3e7849108aa 0xc8c100419980b2 0x106420d800b0102 0xa4c13c80d90dda))) (q (q (w 0x2e0f8851f04fe 0x3fc00584a50589 0x340b4865f0c9e 0x115401a842d0c92) (w 0x1643a980f70922 0x10b43f385808017 0x12440058199053a 0x424168400b88aa)) (q (w 0xeb41dc8ab48103 0x192430181888333 0xd1c3e784550212 0x1d4c0cc8451069e) (w 0x17620d9c21100b2 0x2ad41ca81b3053a 0x2c10881990ffe 0x115424880f70ea6))))) (q (q (q (q (w 0x6ec551400b80b2 0xd041a6857309be 0x114446f85fc81ef 0x18b2100c06d0367) (w 0x3dc0dd81470732 0x1144327864b0ae6 0x2bfc0f340f78bfa 0x1ad41e8834d121a)) (q (w 0x3432480f711be 0x2c3a9864d0402 0x173a07bc03500b2 0x343278659024e) (w 0x193407b81b300da 0x1640058035085a 0x3de2b886e880db 0xf4411d890d12fd))) (q (q (w 0xb5a07bc0f70d6a 0x15544f8813f0212 0x136c0b183e30b0a 0x3dc0d9834d0682) (w 0x1154216806d0922 0x2e02c87530016 0x137c53785db154d 0x1144036c34d0682)) (q (w 0x2c02c84910332 0x6ec3a5400b8ca6 0xcc0c540598ae6 0x228c14a81ad0022) (w 0x1ec16285d31496 0x9642f9874b0486 0x186423681f10cae 0x10b402c84530f32)))) (q (q (q (w 0xd4327865d0c6e 0x212a008c00b0c7a 0x146a019c347069a 0x6ec09f84af11aa) (w 0x114c30c820b0592 0x1a5c33f82590066 0x2c216863d0022 0x18f413940118922)) (q (w 0x192c21680110067 0xd1c2a4868a8023 0x4423c889708a6 0x4621680330016) (w 0x2312019c5470015 0x1bfc1bc832d03ba 0x1aa01ac4f30986 0x4d40bd832d007a))) (q (q (w 0x9c400689cb09be 0x186401a887d027e 0x27ac22983790546 0x152427982ed0986) (w 0x10b413940358016 0x440198491006a 0x11409f40118c7a 0xeac49984ad096a)) (q (w 0xd6152821902ba 0xb240dd8af91359 0x1924006827301fe 0x144409f403d806a) (w 0x69202cc4791132 0x100c05783e106f6 0x1643e582f305ea 0xa94253803d0432)))))) (q (q (q (q (q (w 0x10b424880110016 0x17cc1c2816880b3 0x3423c86570ca6 0x10b401e80590c92) (w 0x2c0088491094e 0x166583813e807b 0x86401a84791132 0x340934035854a)) (q (w 0x129c01e88fb006a 0xd600580110922 0x9dc1058a9f027d 0xf61528191036a) (w 0xba203dc1e31359 0x13cc24585a50ab2 0x1924006812704e6 0x129c2168035007a))) (q (q (w 0x2c0088491054a 0x1be44f940118c9e 0xa7c41c8a8e806b 0x3de1868656807b) (w 0x10b42c0829f0381 0x2c2488011053e 0x49e14f87008213 0x3409380450069)) (q (w 0x1244008829f0212 0x4bc0fc40358016 0xd421682d10236 0x2c2488011053e) (w 0x4424880350fce 0x13cc4f584c2806b 0x6d410586f88213 0x1f82093c191151e)))) (q (q (q (w 0x103c58c839509ae 0xa7c30c8279007a 0x14c426a8a90807b 0x4cc45289f282d3) (w 0xa7c01e820b05a2 0xcc093800d0a92 0xd400584910022 0xf614f80808067)) (q (w 0xf6c18c8175003d 0x209c2cd853707a2 0x4bc45a837702d2 0xb4417980270206) (w 0xf410586dd027e 0x22fc24284a7089e 0x4401a8033053e 0x17f2008c00b0922))) (q (q (w 0x12e43d740278766 0x11e425987ae8067 0x4fc2c283d10a6e 0x1544013899b0546) (w 0x9e00580110922 0x9c42c283d10dc9 0x114c2d0834109be 0x9c4fc85511336)) (q (w 0x2c00885510922 0xd60da800c804f 0x4401382a515e9 0x29b2008c00b0922) (w 0x1f0439989090f56 0xfc53640278426 0x1e7c3c8403d9212 0xaba040c15b0bd6))))) (q (q (q (q (w 0x84437e813f0b3e 0x89c05980f2824f 0x2045a281270ade 0x664229834d02be) (w 0x20423c80268103 0x9e00884910016 0x29b401e81590335 0x84401382a50b96)) (q (w 0x9e008800b0922 0xf61528a6f0b95 0x440cc806d08a5 0x2c0138491007a) (w 0x69c2ea40278022 0x12442a88211156a 0x2e0058011004e 0x1612008c7710c95))) (q (q (w 0x11c08840278aa6 0xfcc1fb85e0807b 0x206319858480db 0x11a2093c20514f5) (w 0x462097c35d0862 0xfa42324159894e 0x33c35a807482bf 0x186030811882d3)) (q (w 0xedc11680c90135 0x9e401d8117022a 0x62e075800704f6 0x26ea0ccc177003d) (w 0x19720d2c1d703c6 0x3fc39e41a78186 0x6b6255881081ff 0x209a0d9c4f313d5)))) (q (q (q (w 0xb220e0c4db067e 0x10dc06e41e78aea 0x7e637c81b681bb 0x806119822b0a75) (w 0x816366820b14c1 0x88612787970b0d 0x146a113c02100e5 0xdbc03a4229895e)) (q (w 0x17443294295809a 0x1032151c6370cb2 0x1e42d942af801a 0x904122829300f3) (w 0xb240e681c7058a 0x91410f80788527 0x7340e382c50482 0x16d428540798592))) (q (q (w 0x21aa0e3c36d15d2 0xc84267421f893a 0xf941f385e0848b 0xbb63ad816485af) (w 0x17e015805f02b1 0x25ca0acc2870b31 0xf8c2df42f388ee 0xc36175846f0fba)) (q (w 0x9ba18ec2c90c9d 0x7241c4426f83f6 0xc9c21c8ab7039e 0xdb41b58ad90efe) (w 0x99c32b871b15d2 0x196432a865f0cb6 0xe9c2a541c98c1a 0x73e14381590b2a))))))) (q (q (q (q (q (q (w 0xc8e57781790dc1 0x1e0a011c02300e9 0x1d606680d1062a 0x182193c0e7021d) (w 0x1ad411d406180d2 0x8ee1eb82ae80d3 0xb52157c72b0381 0x46c19784a514d6)) (q (w 0x18841f587dc865b 0x195432880ad013e 0x125a199c5ed016a 0x92410183331062) (w 0x197a00dc5ed0036 0xcce32b86591216 0x1d2219dc345143d 0x30c1088203104a))) (q (q (w 0x237c47280b8867f 0x2cf432185688683 0x6c12485c8869b 0x3419642498c92) (w 0xdb612481a9069f 0x129c08b800d0135 0x62a1b7c587097a 0x15741b78341089e)) (q (w 0x2cac13d803b13a6 0xee00188bf01d6 0xd0416d82df0475 0x4d44d9418b8006) (w 0x5e40bd89f3001a 0x6a41018351027e 0x13f42c383730492 0x6a4101803b0316)))) (q (q (q (w 0x83c00d833f0492 0x13dc03b813e8477 0x15742c385a90476 0x6a4101818b0b0a) (w 0x1de107801b0492 0xd1c09f8a0d0b0d 0x9ec078803908a6 0x1dc0c585850aba)) (q (w 0xcfc12481a90076 0xee00d820f0406 0x12f40bd83d305c1 0xec13a8b2b02f2) (w 0x16142c3855d00ee 0x6a400d820f0316 0x2cf446e403b8492 0x1de01d836d085a))) (q (q (w 0x161406483b70135 0x83c1a68117022a 0x11c4d640c98406 0x1dc12480eb0192) (w 0x9ca03bc03b0036 0x3405c845904a2 0x6c001820f00ee 0xcfc1b682490352)) (q (w 0xf7c24c403b8076 0x1a144c182c680ef 0x3422c80b88193 0x12a415b40b98006) (w 0x9fc14f881281d7 0x6a4006832d01d6 0xcfc124803b0406 0x62e4db827281d7))))) (q (q (q (q (w 0x2e407582a5069e 0xcfc12481a90076 0x197a00dc20f0036 0xee32c864f0746) (w 0x2e608d806b11f5 0x3ae32d83a90ca9 0x2d82107c1951379 0x46c380823b83b2)) (q (w 0x16a42168a9b1462 0x9ce22c800a8493 0x92652d8249027d 0x1e6429b841f0c09) (w 0xcfe392813e865b 0x92612483418552 0x6ec1a6c6c30a15 0x4fc3808a3103b2))) (q (q (w 0x9241a084e514b6 0x9261a087010cb2 0xb541a0c1d90209 0x1f44524811b069f) (w 0xb3a1b6c6490236 0x294c56f822b0476 0x8ec59186508477 0x1acc233423b8cba)) (q (w 0xcfc11d836f8cba 0x9244da864906da 0x14640f5423b8c92 0x11f4293436d86b6) (w 0x29f4040878d040e 0x115c22f437382b6 0x6ec0ec81b1137a 0xb3c23d82490cba)))) (q (q (q (w 0x8bc1158207147e 0x9344c981f115be 0x1b0c2864249849e 0x197432a8659093a) (w 0xde60ec81db0376 0x1f41c980c71621 0x1f622c881d120a 0xe162588947141d)) (q (w 0x894186850d0d45 0x126c36184690cb6 0xe142c389bd12ee 0x11ac1f180810362) (w 0x1164361807d08f6 0xde40ed81d90376 0x1f608d8249013e 0x11ac12889770709))) (q (q (w 0x6ec32c86c108d2 0xc3608d81d903b6 0x11ec0d889bd0391 0xf6c1eb881d0102) (w 0x76c03e830d0782 0x46c124837903b2 0xf5c063810c80fb 0x1952086c93b0abe)) (q (w 0xb2c1bc810d00fa 0x2d1c328407d8492 0x92404f86550cba 0xf8c3ee8650821b) (w 0x27c32a810d0b0a 0x1f416782330492 0x8ec0f98466821b 0xf5c05882250b0a)))))) (q (q (q (q (q (w 0xa9c119810d0782 0x6a403e8a31059e 0x2203ec11b0492 0x1b44063810d86e6) (w 0x76c5468249027a 0x31e03e815b0e0e 0x16140d8c3e316bd 0x29f411781db0b16)) (q (w 0x1c1c0ec811b018e 0x2d408640c780fa 0x2a340ed80c707ae 0x92403e815b0e0e) (w 0x20641bc407d827a 0xb4438782330e22 0x6a403e857705aa 0xcba03ec565067e))) (q (q (w 0x102063c11b1156 0x2a3c45a86cf0206 0x2c5c1264041853e 0x157c14b4103849e) (w 0x92c00d824e821b 0x8960eb8ad48393 0x146a11dc5ef1359 0x54c0e442498972)) (q (w 0xa9e53e800c852f 0xcb2165c5510a6d 0x24c39a430d84e6 0xb616e802c8127) (w 0xb2196c12b0889 0x3b4196402d86e2 0xcfe16d84be865b 0x7a13ec0f104f9)))) (q (q (q (w 0x1d5c325401f804a 0x37606e8636804b 0x19721b8c9b708d1 0x173c39083738fae) (w 0xde63298637086a 0x24142e784c90cb1 0xde432f81a3086a 0x116432986370356)) (q (w 0x197c3f283e30c42 0x188432981ab06f2 0x1b3c09f437988b2 0x1c1404789bd070b) (w 0x126400481510326 0xe3c29c83ab0d6e 0x1ea423b839507b2 0x27044e5438984e6))) (q (q (w 0x1c1404789bc8717 0xf6400486b70326 0x156c2ac8893072a 0x2772047c4770756) (w 0x140441343a3841e 0x70424385188753 0x225c28041c189ea 0xeb616f8459104e)) (q (w 0x197c32e85df0c99 0x6a4044800d0c42 0xecc34d86488767 0x20fc49388970422) (w 0x4721d9c3ad027e 0x197a1dbc11b0226 0x68e31086530346 0x9ea1e9c275076e))))) (q (q (q (q (w 0x68a1f8c9730e8e 0xf4c0f082d30236 0x4fc550800d07e2 0xbec05b83e087a7) (w 0xf4c13889730006 0xecc4c88aa1001a 0x21c04983ad027e 0x256c16e827308b2)) (q (w 0xef4493883f112e 0x19ba043c38f0a6e 0xeb635886350e8a 0x18ac34b87450ccd) (w 0x5c06943b38866 0x172200bc0af07c2 0x24176c18f05da 0xf4e049800d002e))) (q (q (w 0xeb413f83b30b2d 0xeb61d983ac87e7 0x11a417a835b0bcd 0x46c16884a48767) (w 0xf4c1f983ad0766 0x150449382df1322 0x21c1c78537077a 0x20fc049889708b2)) (q (w 0x19fa049c95b05ba 0xf4e31581f30c3a 0x18d410d861d0d11 0xecc2eb83d30866) (w 0xc4b543b3894a 0x2c41f082fb003a 0x1f410883b3001a 0x256c16f82dd0126)))) (q (q (q (w 0x14dc2a0883f124e 0x225c22c8087071e 0x2c443d813e8127 0x13fc15143b38126) (w 0xbc08d812b00ca 0x54424780d301a2 0x1c04583e112d6 0x341d583b31322)) (q (w 0x20fc4ad82df05ba 0x21c1c78537077a 0x196049889708b2 0x3e407a80390231) (w 0x3d615881128073 0x225c22c89270345 0xbd2032c065094a 0xeb409f840b0686))) (q (q (w 0x21c29b8541124e 0x1f444b809308b2 0x262216ec38f00ca 0x3437c813f033a) (w 0x1f44c8800705ba 0x24c043838f00ca 0x1b7450885c880cb 0x20fc03280930756)) (q (w 0x46c20b84a485bb 0x126400c83e085bf 0x5c4203434385ee 0x20bc24a416182c2) (w 0xb7c1a182f502c2 0x84416e800d075a 0x1504043809300ca 0x225c41f89270a6e))))))))) (q (q (q (q (q (q (q (q (w 0x19622c838f12b6 0xf6424c8a111329 0x21e10880651042 0x1252049ca09027d) (w 0x13e409f84af1262 0xb84550899682c3 0x84403280a7027e 0xbc449683e0814f)) (q (w 0x9cc43682e10a66 0xfe442f864a85bb 0x18c21a1c65d05e3 0xe3e315862f0bd2) (w 0xe3a10cc2a50431 0x14dc2a083438686 0xb6c36482e307b2 0x84405b845905ba))) (q (q (w 0x58417042dd842a 0x19405382dd110e 0x32043c13b010e 0x26da043c0870126) (w 0x2fc32e846715ce 0x904123825b0182 0x12640ab813e8127 0x1262043c08705ee)) (q (w 0x14fc1ec84930dee 0x193a043c087014f 0x2fe326865f10e2 0xf6410b87c50931) (w 0x3060538087072a 0x4fc0aa8077049d 0x2b244e08a4280ef 0x12bc0bd80d30686)))) (q (q (q (w 0x12542a88541027e 0x12641ea849905c6 0x2644045808508b2 0x14dc053808700ee) (w 0x12bc498408b8182 0x221c17084f9027e 0xb8c1798342814f 0x544249800d032e)) (q (w 0x22c053813f02ea 0x150403284590aa2 0x1dc4c880070a6e 0x208203bc0870182) (w 0x19406080770276 0x14c1a884da80ef 0x26b4038872d0676 0x14e0bc817b026a))) (q (q (w 0xf6c1ca83d91361 0xad410782710a7e 0x19240068053059e 0x26f42bf86fb055e) (w 0x26a409f817902f6 0xb54252405388b2 0x2aac41340878236 0x26b4037808b809a)) (q (w 0x4fc0bd817900a6 0x14e22c8649055e 0x29e3ed87590139 0x14c060c9c1027d) (w 0xd441a284da80a7 0x21c0378b5e8277 0x7541978b5e80df 0x4fc157813b00de))))) (q (q (q (q (w 0x161c37183e311be 0x5dc09f406f88b2 0x1bc2008031036e 0x26b2018c5870dc6) (w 0x8e16781350046 0x8c037c1710331 0x1fcc13a809b022e 0x14fc3fa821504e2)) (q (w 0x161c1e883d707aa 0x26f415783a90276 0x34032827308b2 0x14c09f80310c92) (w 0x45c12882f48047 0x26c1d482df0276 0x25cc416800d04ea 0x3141ca820f0746))) (q (q (w 0x8c517856b1042 0x8e032827308b2 0x243ff8297027d 0xc610782110f82) (w 0x1d1c08b81350311 0xea40cb82b10276 0x1f43248273055e 0x84c018800d0136)) (q (w 0x116403280770046 0x1d1c07c4031937a 0x4e4045811680a7 0x9cc04d837901ea) (w 0xac4109805300ca 0x1f401884590746 0x8c01883550046 0xc601689ac8047)))) (q (q (q (w 0x14e1ca82150a7d 0xc61e883d90061 0x2082045c8df0b0d 0x12ec324808b0062) (w 0x70409f806505c2 0x161a045c02308b2 0xb842b584bb0e52 0x2a840eb8065018a)) (q (w 0x8c0e0813f0116 0x22c0eb8a7908b2 0x682011c023027e 0x22e50088ff02e2) (w 0x1cba07ac171049d 0x20841ed80f51456 0xec324408b8116 0x22c03e8a37026b))) (q (q (w 0x4d209dc0650046 0x8c045814d00fa 0x5e409d408b80ca 0xf5c1ed88210b0e) (w 0x4fc045824f00ca 0x4d60db800c8117 0x10cc348821f0d29 0x26c04287588277)) (q (w 0x41c08082c2810b 0x66406a871d0137 0xf6409f817701a6 0x28bc41083d107b6) (w 0x1b8a080c00d00ca 0x340db8101070e 0x1fc09080008203 0xdc4385860d0be6)))))) (q (q (q (q (q (w 0x632b8653136e 0x184c0eb82490259 0xd6c1b3813f0ace 0x38a083c6570002) (w 0x17402d864701f6 0x11644db83790e16 0x9943b1864900b7 0x1760118101027e)) (q (w 0x192408386c306e1 0x19402e832f00b6 0x40413284590046 0x25d437d86b880b7) (w 0x119c36183e30b9e 0x5c40ba872f08d2 0x5c4167829d04a2 0x38e12b83fa80bb))) (q (q (w 0x242c24f82930276 0x199c33f895d06ca 0x10cc21c843d0d22 0xb9c12c80e281f7) (w 0x4bc4e6842f00f2 0x19bc344895d06ca 0x24407d86a10d32 0xe8443a40798b9e)) (q (w 0x1e9c20d82ff00fe 0x4bc21987e51052 0x1a8c35686950642 0x5c4397805d00f2) (w 0x504132851f02ea 0x5c4397405d827e 0x101203cc13f02ea 0x5c400089db14c6)))) (q (q (q (w 0x46c132813f03d6 0x14c02d805d00f2 0x8c03b84590782 0x1b8c04340018116) (w 0x16e09f817502e2 0x6aa02ec135010d 0x1b8c19784a50302 0x16e02d805d02f2)) (q (w 0xa2c363836b0d21 0x139c4d28673051a 0x2442198439087a 0x19640b3865f0b9e) (w 0x16e22c813f00b6 0x16c09f81a51401 0x406285410ad6 0x1dc03280230116))) (q (q (w 0x273400785aa8003 0x15ec181845d0b8a 0x18843f580250af2 0x3840d3864b0e8a) (w 0x10c42178a9901be 0xc842f9841d0c9a 0x2aa43b38760801f 0x198c3a286788047)) (q (w 0x3432480230c4a 0x7c4003819d0c8a 0x3c1bd853f1322 0x116413986530cae) (w 0x40628551027e 0x146411d8648801f 0xb84018813e8047 0x13e4324859d0a6e))))) (q (q (q (q (w 0x40328a370046 0xb842f78b708063 0x8c27c813f135a 0x40328a370c92) (w 0x69409f400f801e 0x3d4018400f801e 0x3142d383db027e 0x9cc00785410a6e)) (q (w 0x1294552400f8002 0x1aac0ff86308047 0x8e03e80890046 0x6ec19782c70c9d) (w 0x8c3248a3703aa 0x2c4545402380fa 0x1d843264031801a 0xde202dc6530cae))) (q (q (w 0x28dc0ea813912ca 0x16a4272805b0c92 0x4139802304fe 0x21403e800f08b2) (w 0x13ba011c0650062 0x8c165805b87a2 0x45431e40238002 0x7440f3405d8236)) (q (w 0x8e011813e80f3 0x19740128a5d0cb1 0x9432e407f8caa 0x1dc2a0807e810f) (w 0x401180c50aa2 0x46c151408b801e 0x16a43bb82ce8123 0x6ec04882d481bf)))) (q (q (q (w 0xd9406f82ab0bc6 0x197422c865904e6 0x3142a880770116 0x3e000800f0046) (w 0x5fc3298a9904d9 0xb3c13f859d09ba 0xde4006813f03a6 0x1164000800f018a)) (q (w 0x74c4dd40238c9a 0xaac1cd813f059e 0x1dc03f80010046 0x1e1a011c0c50a82) (w 0x1a7c4ae407f8382 0x98c3de408b8d3a 0x196432786210123 0x197403e84a50116))) (q (q (w 0x116403f813f0062 0x3c03f80770046 0x4fa011c4590002 0x8c16584e100b6) (w 0x1612007c001001e 0x42a882cb07a2 0x34401481368047 0xa9404e837901a6)) (q (w 0x19413985a70eea 0xf6c00780530002 0x7e0a7801e80b7 0x14c3ad818f0012) (w 0x341ec83db001e 0x189c3de86848117 0xc2a04ec6810d0e 0xb627c82e1005a))))))) (q (q (q (q (q (q (w 0x188432c83f912b9 0xb416f80e18cba 0xb3a071c2a50b52 0x1bf400480e300de) (w 0x22c0428379054a 0x14c000806504e6 0xf641ed8023001e 0xdd202dc05b0a66)) (q (w 0x146c27c85ef060a 0x6541f8406f8a2e 0xc17d82db09fa 0x38e11d851a8117) (w 0x3ee29f86dd001d 0x1dc00680af05da 0x406007805b0f42 0x13f2083c2a506f1))) (q (q (w 0x9ec526802d067e 0x2d9c04e402d8336 0xfc413a8121876e 0x41c2d4802d00fe) (w 0x6dc0be80ff0c92 0x1164000827313e6 0xf7c03b80230a7e 0x640018065010a)) (q (w 0x1e8408080b70026 0xb6007805300b6 0xb8418c806106f1 0x116403f84f703da) (w 0x42d48065010a 0xb2404e406184e6 0x7b4558811b00ff 0xc64170868b06a2)))) (q (q (q (w 0x19407f80610a26 0x16a40dd80770046 0xf7c0d782730002 0x1e8408080b70026) (w 0xb40bc800f00a6 0x4083805b0c92 0x1fa009c101001e 0x75407f8061865e)) (q (w 0x6ec00981f903ae 0x40405b8019005a 0x3c02d87a100a6 0x182009c0770046) (w 0x1b744eb81bb03aa 0x6607f85a90116 0x75c17084bb00dd 0x16f400c402d89f2))) (q (q (w 0x9cc08385a9005a 0x1e8429f84590002 0xf8403b8023001e 0x66032805b0026) (w 0x186316876b0c45 0x24a037c7370cd9 0x1840378655028e 0x41c19a806181fe)) (q (w 0x9cc22c80190c92 0x150429f81f10002 0x8c00787a10a6e 0x16f200cc05b00ee) (w 0x1d2c355406f945a 0x1b0c285866b0d0a 0x6dc08d81bb03aa 0x22c36e801d112a))))) (q (q (q (q (w 0x9cc2d484e5005a 0x3403780770f42 0x14dc00983e10032 0x3c011805b0a7e) (w 0x7603284590002 0x29c183801705f5 0xf8400c801d054a 0x19402d85370026)) (q (w 0x4e007800100ee 0x6d40bb81d512cd 0xa94053829f07ae 0x14fc29b827100ca) (w 0x4007801307a2 0x41528379001a 0x2c641764017801e 0xf4407d401981e6))) (q (q (w 0xf541eb801d803e 0x1e8400c827b031e 0x1dc029801307a2 0x66007801708b2) (w 0xf5c00c88bd0039 0x3c00b801307aa 0x13f40eb87288033 0x2a8400c840f05b6)) (q (w 0x4c011800f00ca 0x9cc00080170b52 0x3407f81208033 0xfc413a82cf0c92) (w 0x1e8422c872909fa 0x5c2d48077001e 0xf4429f82730002 0x3420782db010a)))) (q (q (q (w 0x4c01180650032 0x13f458283f0803b 0x784030401f82e2 0xb6c18a801d003e) (w 0x640068649081e 0x7c42a080170b52 0xf5429f85370f42 0x9cc00983d107ae)) (q (w 0x1164000807700ca 0x609f8023001e 0x3e235882903e5 0x193c31082570fdd) (w 0x4e325865f0c9a 0x188432e83f90ea1 0x5e07f84a50c9e 0x6ec00cc4e506d9))) (q (q (w 0x76438815908d2 0x197c4db864d0c9e 0x196442a865c803f 0x2a0c14385e503fe) (w 0x26dc326864f0c42 0x8e25286530cbe 0xb632c81d10c19 0x2ccc09f405b8c9e)) (q (w 0x1963b1813e80c3 0x47a037c0ab0bf1 0x195432e8659093a 0x272c0a0864b0c9e) (w 0x11dc03281750f5e 0x4fc0ea80610002 0x1fe4ac851880ef 0xa4042c6bb0a29)))))) (q (q (q (q (q (w 0x24e08d84a50117 0x18f2013c3fd004d 0x1fc1ad83710126 0x231458380090702) (w 0x145203fc45903aa 0x18f425283e30052 0x7ac1b884650236 0x2403b89b700fe)) (q (w 0x11640ea88c5160e 0xb2203bc001027e 0x23b203fc64f010e 0x154440b80270f36) (w 0x7441b8807f0127 0x193c30681eb0cb2 0x23ec09f827308b2 0x4fc1398092814f))) (q (q (w 0x29e03b80a68127 0x29e4125817901c9 0x24430440b7829a 0xefa072c61b0c2a) (w 0x11dc072865d00f2 0x11aa03cc8fb0002 0x1b0c47d80790d72 0x29c01880b70c9e)) (q (w 0x1de03b8001027e 0x75c0db817512bd 0x1de000813f00ee 0x3e235800f0435) (w 0x272c03cc00d094a 0x1294162864e814f 0x1e4084827f01fe 0x11dc09f80a70976)))) (q (q (q (w 0x1e603b800d0002 0x92c15885310ea9 0x170a053c175119e 0x13543c986ed02a6) (w 0x272c28b82b70562 0x4fc0008273014e 0x12944e5800e814f 0x12ec084800e816f)) (q (w 0x4fc03c80a7016e 0x34252800108ee 0x192409f807b00ee 0xba4071407980ee) (w 0x9c25c80770c92 0x68a013c079027e 0x12e422c8079894a 0xd6c1918077001a))) (q (q (w 0x146a053c13f004e 0x9c1ad80a700f6 0x9e03b8649027e 0x129403dc4590315) (w 0x19640e1807e814f 0x24c25280ff013a 0x19240008477014e 0x1fe0138077001a)) (q (w 0x196431080910cb9 0x423b80930caa 0x1fc0448027001a 0x129403d80770c92) (w 0x9e0138077001a 0x4013887b08f1 0x9fc5a04077827e 0x14c4044803b0b4e))))) (q (q (q (q (w 0x5e40db824b0c92 0x1dc1ef8497095e 0x9cc0188155094a 0x40138479027e) (w 0xc840c384d08077 0x1de3298a830c9a 0x9c000847908da 0xf542c3407b88b2)) (q (w 0x4a03fc4b3074a 0x1ec324807f002e 0x9c23c813f04e6 0x1b1a009c03b0002) (w 0xa04218842f07ea 0x231c234895d0506 0x7ac32c864d0cba 0x1ee32781670ca6))) (q (q (w 0x1ec044c76311f5 0x4c006815100fe 0x9c23c813f08b2 0x222009c03b0002) (w 0x2b5423c407b82a2 0x226000813f004e 0x354069809b026d 0x125c49983df07aa)) (q (w 0x2240bc817703aa 0x11e409f81510026 0x50a044c001004e 0x86407f82f50592) (w 0x6ec0bc8933001e 0x544009803b08b2 0x4fc013847900f6 0x6dc36180890002)))) (q (q (q (w 0x4fc013847902a2 0xacc23c400f8002 0x3c000813f004e 0x194c5258a82801f) (w 0x4fc03f800e8027 0x3e000802708f2 0x70c32588350c41 0x192432c864f094a)) (q (w 0x3e01d800f001a 0x146c42e85570bdd 0x26b40f18379080e 0x192400684af04e6) (w 0x423c800f044a 0x181a03dc13f004e 0xcc00b407f8a62 0x3c112800d04e6))) (q (q (w 0x423c803b027e 0x116403d8023004e 0x11e40078225001a 0x3e09f80270002) (w 0x1dc3ba829f00fd 0x11e420382250c92 0x784236827308b2 0x5e0078001027e)) (q (w 0xc8c24582ab0365 0x46c16a402383c2 0xde401181a3004f 0x13ac00b81e108b2) (w 0x32011c00f027e 0x78401180170716 0x1cfa019c00f027e 0x3456980331542)))))))) (q (q (q (q (q (q (w 0x3c09f80170046 0x2b4c55082b4802f 0x4fc00781d3059e 0x74c0008a13001a) (w 0x8e09f800f001a 0xeec244852104d9 0xb8c3bc814108d2 0x155c35d83e105c2)) (q (w 0x13c2d183530a5e 0x64c26a84d91182 0x11b4139845902fe 0x1b0c1bb8ad3020a) (w 0x5c167827f12ea 0x8c4f98a1308ee 0x409f800d03a6 0x340e981b5001e))) (q (q (w 0xde2000c00f027e 0x46c07040238556 0x9cc0118ae705a2 0x8e0008017001e) (w 0x7ac1bc833d06e1 0x3c000801708b2 0x197a000c13f0046 0x3e00082730eba)) (q (w 0x400785590cbd 0x11a438081ea801f 0x11644db81a3001a 0x46c2aa800f0b12) (w 0x5e000823305a2 0x188406383f902c5 0x162432e89b70346 0x46c1f18b088047)))) (q (q (q (w 0x24141e8820105a2 0x422c800f0046 0x82c14d81828047 0x1d0406e864c8067) (w 0x116400089770066 0x3e00b8023001e 0x2fa00bc0670d75 0x6ec007863d0b12)) (q (w 0xce11882ee8047 0x9cc36785a70a76 0x173c356403b8002 0x1164011803b04a2) (w 0x340ee800f0c7a 0x8c2ac80be8047 0x6ec007863d0002 0x13ec19880168047))) (q (q (w 0x23040c880d1019a 0x8d42ac89ed0f76 0x774000827308b2 0xcc0854017801a) (w 0x5c019c53b072a 0x422c80230416 0x42c11880d2802f 0x14ec1e883db072a)) (q (w 0x8e00084590416 0x13e1e883db01a5 0x804033c5a7017d 0x3c31e800104e6) (w 0x13c118806680ef 0x18f4000827300ee 0x322011c023001e 0x1564128846906ca))))) (q (q (q (q (w 0x77400b80630046 0x3c31e800108b2 0x35a00bc1bb001a 0x352011c0cd07ae) (w 0x8b429d83d107b6 0x8e0008023046a 0x182c30881450c1d 0x18f4031c46906ce)) (q (w 0x19e22c8251001e 0xec033820b0065 0x4dc0dd800108b2 0xba019c00f002e) (w 0x230400280d10806 0x4f422c89ed0216 0x18c1198235045e 0x8c019855904a2))) (q (q (w 0x6ec31e800108b2 0x5e0078017026e 0x8c39d83110545 0x18f4000813d08b2) (w 0x3c09b8017001a 0xb8446c82a2805f 0x14ec118804f0056 0x116436785a70c32)) (q (w 0x3c31e800104e6 0x5fc0094033805e 0x62a01dc479036a 0xe240da84d50e46) (w 0x3c31e8001027a 0x11640198017001a 0x41ca892a80c7 0x1164031803a80cf)))) (q (q (q (w 0x59201dc017001a 0x6dc010817f0026 0x14dc116804f036a 0x409e803b0a72) (w 0x11640178017001a 0x2446286468027 0x8b41bd804f0042 0x4c23685390a6e)) (q (w 0xbc00b800d0002 0x19c22c803304a2 0x7432640138dea 0xce31d801d8cbe) (w 0x14c055844708f1 0x5c019810b072a 0x119c1f18233045e 0x156422c800d04a2))) (q (q (w 0x3c31e80010026 0x34c0108a928067 0xcc04788c51182 0x1564128846707c6) (w 0xbc0098555046a 0x4f422c800d002e 0x4e007863d0002 0x1c5431c82990cf5)) (q (w 0x4e0098378802f 0x44a017c559138d 0x26dc00e40338072 0xcc08d801e803b) (w 0x82c116822b041a 0x4c017800f08b2 0x106200fc2730002 0x1c2201cc90d06f6)))))) (q (q (q (q (w 0xe40d1800d0322 0xa8413c827701b2 0x194c32789b7003a 0x4c139802f003e) (w 0x7622c8001001e 0x156c0268ad10045 0x7c100853b0232 0x129404b88fb0236)) (q (w 0x4009800f003a 0x129404b82ef04e6 0x3c009801d0236 0xf6c126400f8002) (w 0x4e000800f040e 0x14ec40e855900f1 0x1f410387ed0026 0x622c8001001e))) (q (q (w 0x3e19789770209 0x29a2009c12508d5 0x1f4447d401d8876 0x75c124401f8236) (w 0xe62aa83b08047 0xd6201dc49b15ed 0x13c41e4404f866e 0xdc0cf818c80a7)) (q (w 0x1972031c26b04d2 0x294c033c62104c6 0x1e617f80fc80ef 0x1ee14f82a50239) (w 0x129203fcabb14bd 0x1ee08d807b1566 0x25ec06786b500e5 0x276c152809509ae)))) (q (q (q (w 0x1ec0148abb0c7a 0x1ee55d89f30236 0x196432e80870769 0x54439788e50caa) (w 0x6dc4e083e30696 0x35c599807300d6 0x18f401489db012a 0x1ec08d87d100fe)) (q (w 0xb4c252407b9576 0xa740d5407f8236 0x129203fc07f094a 0xb4a03fc07f03b2) (w 0x2260ec87d1149e 0x1ee03f813d00f5 0x23e08d80890c79 0x9dc00482051379))) (q (w 0x22fc4c581dd1576 0x9940d486d714be 0xaf455c877e8123 0x33404f82430582) (w 0x82432580090042 0x193c08d81f10406 0x93812e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1990871),(5,133605495619799),(6,1425561),(7,106115019964449),(8,117659959230487),(9,48383880536081),(11,1135009371148263485),(12,11812053073),(13,1121499123834839191),(14,824258249356419210),(15,96218610008097),(17,1121528812326477993),(18,105565331071033),(19,12953452577),(22,131951059542065),(23,1139544311152943261),(24,118209782292633),(25,544759510679549847462585991314),(26,11812552857),(28,1121529913650462901),(29,128104312660038),(30,66496823744058005491163275),(32,76472048338016765945921697),(34,9335147007963584495797),(37,1121529914053157045),(39,32039965719555534427324486),(41,126449743487058),(44,98967791739015),(45,131954281414705),(46,8117432186925086769185),(47,5131915148679515103442208753328265),(48,100617394970769),(49,262461424392744853085664690216),(50,98967791911057),(51,136349642924089),(52,132505983983792),(54,224306345377817),(55,7932807100959110078600),(58,8154379702874804502676),(59,9150553435097082110009),(60,1866202061345908189909284039139354),(61,842269348928299041),(62,1581239),(63,842269347787448353),(64,1121515066753458342),(65,990912328102002771),(66,64987289796530653948436616),(67,136352328237113),(68,869297544165064849),(69,532375878345234023470672797841),(70,15571026040),(71,842269348055883809),(72,76170997452215827523936401),(73,2141126100346811028270293930222135699684810785),(92,864787894874734625),(94,34759827421229969580310534),(95,1135012671696273440),(96,15637840047),(97,16980582641),(98,9003105606937009897652),(111,9335043399330544099408),(117,1089999768120098866),(122,100617193595030),(123,15705260107),(129,102816619552918),(130,10470162465),(134,9335174029561348759733),(147,118209782390931),(148,1049434931854647462),(151,6107537440),(165,10847144907794660253719),(172,563009333223759931),(175,66526628208720),(177,16106881112),(180,4482848325663525781442146834940040),(183,108807788399861599707005000),(185,707145415577936006),(194,53198639728292686321483910),(211,16980516984),(213,10470228001),(214,9187564043226314358984),(216,131955959136288),(227,76471679376073003133829137),(228,136901748514982),(231,921065172587917929112461074484),(244,102816619348082),(245,1966161),(256,133604757184693),(272,9187523501482006995110),(273,11812593707),(274,132506654728361),(275,7674638256168789745799),(276,1085494517749383337),(284,8892123343588780810296),(290,59380809293866),(302,1139516821147599001),(304,12953542816),(307,131957099831405),(311,517946396431958042),(318,986391134678147211),(327,563016481458970716),(328,1135043460774387827),(330,72845344589573134576918664),(339,127005875388569),(345,127005338443921),(357,1139547611231699154),(363,224306345467980),(364,216059672625224),(370,133605830926517),(376,100063679250457),(380,14832377936),(387,905332936777318548),(388,128108541304966),(390,134156727894237),(391,1139543212648005808),(395,1049431081818857606),(398,105556874756128),(403,56826413324833400558870668),(404,12953255969),(406,72845861093901949281116299),(407,10201727009),(409,138554573144168),(416,869292046606893089),(422,1080943082990305328),(423,869290946088632353),(431,8855301932278463569979),(433,8892199941620918059041),(436,15569985623),(438,15839133777),(439,136349643145248),(440,138553095487520),(441,136345616121881),(447,1089975026156232870),(448,1085496716571312273),(450,139102986330280),(454,34458186293668466460885072),(460,35737819283481),(461,139101174210705),(466,1121523314097250473),(471,1751950838689570863),(494,517972787932479526),(502,563016481458937944),(514,12886327329),(529,1121526613839683676),(532,106115422683169),(541,100617461899411),(545,1139544312226996437),(548,121510733349021),(554,138553297944732),(570,1085494517279613073),(592,1116961434782892092),(593,139101174177937),(594,12886147105),(595,139103053611165),(612,136905372663988),(630,1094478076094775450),(631,9335174016363987919017),(632,15435751495),(642,4464621020978478514208),(647,792729751819272330),(670,9298240006267967332527),(674,1089973376687399081),(688,1121531011081502901),(697,132505983885488),(702,1035928531555983534),(713,103916399558813),(726,106115489980561),(727,216055242899462),(728,1117024663345430617),(731,224851335921670),(732,224853617901608),(733,544992735355478071),(736,106114953109664),(738,213310893555784),(739,3186983),(746,139104933011672),(750,222656742391880),(752,224306009833544),(759,132505379938449),(760,76471457997153916479946886),(765,100617394970774),(770,9003105606939157643476),(771,1053945679448522926),(779,1058470171944280203),(783,56825306493165181198278796),(788,136353804386393),(798,12886179873),(800,864793943195303969),(803,128657490935890),(845,132503433502889),(852,1085468127255675049),(855,12953550881),(857,10201538649),(858,14832836817),(861,119311441690777),(862,544999334170386520),(863,138546317598781),(865,16107307089),(866,8670956099179688108171),(869,119311240405195),(871,139102986346675),(872,100617059246215),(873,508942495779250208),(875,129204092354606),(876,66526292607008),(877,4464621016580431937568),(879,562985691509096496),(881,136904768675993),(883,103914385932352),(885,120407060603014),(886,102814874558598),(887,1040432131049119914),(888,139103053766856),(889,16643727447),(890,136905573982361),(893,136905506881703),(896,132504104698031),(899,127005875372207),(901,138554170359834),(903,103916131229862),(905,127005875364010),(907,562985690770702365),(908,128650578813027),(911,66196252509633430609363084),(913,9150670557827942449320),(919,1135039612953886896),(920,1134973634269118524),(924,138555109056627),(929,563016481593065532),(930,66528238559257),(933,544971292731113504),(934,788221201503576162),(935,11744403495),(936,76472675203001665288863776),(943,517946946456313882),(946,139102986403949),(950,8080516175280025903165),(951,282277533035026848158482759750),(958,9187564043226314383574),(959,563012083009585200),(960,7084252354570109820987),(962,96768768565387),(970,1139543212648243404),(977,1121528812326518960),(978,563016481593032760),(980,1099011915513651410),(985,1121528813870252208),(988,72845455022300008735309849),(991,9150404784415958327328),(993,9150449851752339955744),(995,16443138216),(998,7453250304037310570635),(1000,106114617516192),(1006,56630755123222),(1007,68725382578205),(1009,100616656593031),(1011,106115422724249),(1012,5903647236803349586055),(1013,139101174210713),(1016,47833453879321),(1020,50583440990233),(1025,544997684231815238),(1026,136904701575337),(1027,136905641320616),(1031,1121529913046130869),(1034,1121530463808970968),(1038,1121529911972389045),(1044,68725584298016),(1045,62129319895114),(1049,1121528814205984976),(1059,134706416558269),(1060,127005875183751),(1063,264944558653512676857186967592),(1065,97311141625888),(1067,824256600088977543),(1070,1139544860908806301),(1071,544999332492271641),(1072,56630755123282),(1073,517970588104065111),(1074,106115557032093),(1075,37783101318056363772248104),(1077,563012083009781840),(1078,9335151511563212128460),(1080,562985691509030944),(1083,7584055384),(1086,132503232192657),(1087,563016481593196636),(1097,76171477315286115515269330),(1101,6241755206),(1102,1842016232757452818),(1108,1085496717980950733),(1109,132504104468625),(1116,1139543212648243401),(1118,846779546028187787),(1119,1058449279075721355),(1122,129204428857483),(1123,1116992767508578336),(1128,68724845707293),(1135,136903762043084),(1136,68725315903568),(1138,136903761952921),(1139,14563377184),(1140,136905372786904),(1141,136905372664009),(1143,562985691509096480),(1144,139104933028008),(1145,797205857883873312),(1146,1139547609687875765),(1147,8929070911221921120426),(1148,842273747780214938),(1149,12886081569),(1150,136904701575348),(1151,136905372663977),(1154,136905506881717),(1155,9335174031210750632136),(1158,1121529911972421813),(1161,7969808679346547925142),(1164,1842034374364004401),(1165,4317056072838673784854),(1175,14026473504),(1181,139104932790453),(1182,1139547609687883957),(1183,76473745654662473696542925),(1187,128100688592944),(1188,8375664079363223412871),(1193,102816485294234),(1198,7584022560),(1201,1058449279075868826),(1205,1053944579131490442),(1206,132502896558225),(1207,1044962122311000233),(1208,1094478076094881962),(1211,106115020071065),(1213,76472675500278829288685715),(1214,8117414157133615882380),(1215,132504104632497),(1216,128107668996300),(1218,1121529913046163637),(1220,1040428282691272873),(1221,103366643761299),(1222,11745443879),(1225,127005875363990),(1230,517946396499173414),(1232,562982392705753130),(1233,297140974715045566830726447156),(1234,563013732679901244),(1238,1179695),(1239,128104917229737),(1243,16913219677),(1244,16108036204),(1245,1425552),(1247,562985691509047338),(1250,1040455773099180166),(1252,995415378779332754),(1253,1139543212648366256),(1256,106115422920864),(1257,1139544862251368636),(1258,76473561182700542774075563),(1260,127005338452103),(1261,842272098177376402),(1263,1058470170803527855),(1264,1058448728514551943),(1267,127005405601927),(1268,132503232192687),(1273,139101174456496),(1274,1121528814205984944),(1275,1139547610761617589),(1279,139104932995288),(1280,9298280541963685331113),(1282,133602945179798),(1285,120409946644614),(1291,9664208929),(1296,7969808679346547925128),(1297,1139545409590984885),(1299,119311374590104),(1307,100617394978991),(1308,1053944579198673031),(1310,74962293209700666021634215),(1315,1121523862846480534),(1321,118209782366361),(1322,8892389116999019921579),(1325,106115489980585),(1327,129205167063215),(1329,106115422748817),(1330,98966315344009),(1331,12953559227),(1339,118209782145048),(1342,127005875388591),(1347,517946396499173398),(1348,1139513522210095258),(1349,100617059377302),(1358,1139543212715114672),(1373,98967926202513),(1376,837770148085809267),(1377,9150666051479267565734),(1383,1085496717511073962),(1385,106114617417881),(1387,8633913992244163068039),(1389,1085495067035623600),(1392,136904768585881),(1393,1121528812057993369),(1397,50033148035101),(1399,1139543212648169648),(1404,1085494517279621265),(1405,9335174029561348718773),(1411,96218610016391),(1415,1135043456008904736),(1417,401447),(1422,1121530462466654360),(1427,5839069206),(1432,138548935262240),(1433,100617059377297),(1434,9298280541963685781680),(1437,4612104892779514535976),(1439,139100906021032),(1443,66527366406166),(1448,16106848288),(1453,7047159895),(1455,131951059730464),(1461,544971293066715168),(1462,1139514067670204448),(1467,68727060914224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc32982450cad 0x24c13b827902fe 0x46c044865904ce 0x22f404886570cbe) (w 0x1fc047807b0b26 0x364077870a8127 0x82428780748137 0x43c13c8113009a)) (q (w 0x25c04981dd0136 0x22f4048807f0236 0x4fc03d808f0b26 0x21c2bd407580f6) (w 0x3342a083e3015a 0x24632e823701ae 0x27c121409395f6 0x80c3258087019a))) (q (q (w 0x24049809b83e2 0x2bec04b88bd01ce 0x26c54440938b26 0x25c2c98afb0126) (w 0x244f080cc8127 0x9940d486d71316 0x2240ee805f0126 0x17e04b8593117a)) (q (w 0x2a2437680210121 0x297c57d8097045e 0x22652f89d30112 0x129c034802b1441) (w 0x242f782268123 0x24442e897b0ac6 0x22f404b805f0112 0x23c03a813f0b26)))) (q (q (q (w 0x17e08d807f00f6 0x1a0c334874b0d49 0xbac237880280eb 0x2261f787b880f7) (w 0x1eca047c1e10451 0x25c2048c9f50692 0x5ec18b40938536 0x276219815e8137)) (q (w 0x2b0a009c3670025 0x21ac32c40a782ba 0x18040e740b78cbe 0x13344df89190a46) (w 0xa1c4d284e71342 0x148c4d18508818f 0x268426689bf018e 0xce414389a5074e))) (q (q (w 0x213a063c4e702b2 0x95419c80c70602 0xe9c36f877f0a12 0x139c0ac8287134a) (w 0x3260c889d8818f 0x11ac21783610bc1 0x1b6097806d08ce 0x3360df825f0591)) (q (w 0x1f7c46880790589 0x1044e840798882 0x1f40c889df11ee 0x37620983588083) (w 0x125a070c12315d5 0x102071c17902e2 0x26bc28d4041853e 0x3ce20a852a81cb))))) (q (q (q (q (w 0x150c0fd87430ebe 0x10bc21885c481f7 0x37606e846481fb 0xd7423083af0b89) (w 0xbac1be80dd06c2 0x3fe1f1887681bb 0x4fc049855913a9 0xa7c4f981db03a6)) (q (w 0x258c078845a8203 0x32400440f1853e 0x262c020847b01e2 0x40414f89d30322) (w 0x37c2d8404183b6 0x76436182f908d6 0xa7c2af89d10236 0x74c09f804103b6))) (q (q (w 0x161a020c29f059e 0x27cc0bc842d11ce 0xa7c168811b027e 0x26ea064cb1d0abe) (w 0x23d409f89f303be 0x2d42064c0410192 0x326064811b0c52 0xa7c06481e5059d)) (q (w 0xb440208649135a 0x10412e40c9853e 0x14fc32d40418192 0xa240fb826a8193) (w 0x3c61bd83ca81bf 0x196a080c8df1275 0x432d40c5818a 0x193c016831c8003)))) (q (q (q (w 0x34214402d810e 0xcba083c00d094a 0x17c47d407f80fe 0x82c08385c10213) (w 0x1f9c1a041078236 0x1fc08d810905aa 0x6ac14e86068217 0x41c085800d080a)) (q (w 0x12940068328820f 0xca4252410b801a 0x1c1c1038aba823b 0x203c030411f94fa) (w 0x23ec085811f08f2 0x7c09f411f80fa 0x7e08588fb001e 0x1962090c1d905a9))) (q (q (w 0x197c326864b018e 0x2aec10e864f0cae 0x41c2b681bb03ba 0x42c00f8121023e) (w 0x126c2c140c78236 0x5642a08461016e 0x195c32c8267134a 0x41c326865f050e)) (q (w 0x42c00f81210c9e 0x201c29c40b78236 0x6d40bf89bf03e2 0x2dc59a8a0108f2) (w 0x41c327865f0c9a 0x46c085801f0242 0x156c3d4401f818e 0x94c03140b79126)))))) (q (q (q (q (q (w 0xe2031c16d03f6 0x13dc080403988ee 0x31e08689f70082 0x41e1fc8b6d10bd) (w 0x196a085c6b30cb9 0x82c32d410d840e 0x48e2aa865a823f 0x196a092c5590cb5)) (q (w 0x14ec32d412d8a6e 0x4d623b865a825f 0x196a09bc51f08f9 0x147c1ce41398a5e) (w 0x50e2a8865a8277 0x196a0a2c3930cb5 0x84432d4147872e 0x53e37d865a829b))) (q (q (w 0x196a0a9c51f08f5 0x110c32d4157903a 0x586302865a82b3 0x196a0b6c9050cb5) (w 0x147c4234177930a 0x5f6486865a82f7 0x196a0c0c9070cb5 0x203c32d41838baa)) (q (w 0x626172865a830f 0x196a022c0450cb5 0x147c1bf418b8f52 0x63e28f8544831b) (w 0x196a005c00b0cb5 0xb2c32d419589da 0x666100865a832f 0x196a025c04b0cb5)))) (q (q (q (w 0x147c075419b861a 0xbe017865a81d7 0x196a049c0930cb5 0x7c32d419f940a) (w 0x2de05b865a803f 0x19da01cc0390cb5 0x4ac38f41a186be 0xbec1848ada8347)) (q (w 0x95c16241a587c2 0x169c27c8a22835f 0xd3432c41b38b52 0x25f407c8114837f) (w 0x4560f8812e81f3 0x4b20e0c1350335 0x11b43a641cf86f6 0x34a0aec0a702ba))) (q (q (w 0x52c120409b8136 0x3c47d414b8486 0x46c4558104801f 0xaac1b141d18c7a) (w 0x5ba0efc11b03a2 0x17742fb85ff0a9a 0xe0c1be80dd05b2 0x8740af864706ba)) (q (w 0x16240ee887d0c92 0x23ec17e86530a06 0x100c32888b907c6 0x218c0b040dd894a) (w 0x147423c86550b36 0xc4c32880dd15f2 0x10b41f188b90806 0x12940d3844b0ca6))))) (q (q (q (q (w 0x11342f7844f05c2 0x21f206ec1d111f6 0xac06e80731442 0x46c47d84a50bde) (w 0x744226844f05c2 0xb344bb897e81bb 0x46c06e82ab03be 0xaac35740dd83a2)) (q (w 0x18f20afc1ab094a 0x5860af81050946 0x1c208ac5410229 0x774038c22702e6) (w 0x5fc4c6824082df 0x7ec3af826f057a 0x27140c9813682e7 0xd5c23541ab8012))) (q (q (w 0x6b43be88ea83a3 0x5c3c08688835b 0x9641f4850483bf 0xf6095803c83c3) (w 0x19c20f3c6d90d0d 0x2a00bc1df002e 0x1504096400b8276 0x51c0cc81128277)) (q (w 0x4cc13041df81d2 0x7b653385ac8267 0xdc432b80ef12c5 0x1964361865f0efe) (w 0xb3c38080c70376 0x296c03f8133027e 0x197a03fc1ed14ce 0x46c36180c711a2)))) (q (q (q (w 0xb44380813f03b2 0x18dc5338a5b059e 0x193403fc07f15a6 0x24c1488276818f) (w 0x1dfc32b86d70a7a 0xa6c32c81a90cbe 0x3c0e340938c9a 0x1b0c09f860d0126)) (q (w 0x76c0e981d90cb2 0x24e063864d0376 0x132202fc05f142d 0x194416b85b9043a) (w 0x72c02d81c508b2 0x183421e83e30572 0x6540eb8a008267 0x7c40df88e901d6))) (q (q (w 0x1db42c8858f12c6 0x162409982c704fe 0x18dc07783e300be 0xd9c23584690882) (w 0x30c32f860d001e 0x27a40ee81db0c9e 0x109c4a489528267 0x5f413e81470012)) (q (w 0x274a08fc11f02ee 0x15b459f855f034e 0x2d6c4ae4177827a 0x120a0bec6590666) (w 0x1954278849b0e32 0x5dc0be8b350e5e 0x1c5a0bbc9530322 0x23d432f876d00f2))))))) (q (q (q (q (q (q (w 0x3bc21082750c6e 0x17c0bb80d9036a 0x116406386510c9e 0xb2203cc11f04ca) (w 0x29544b7411f847a 0xc3a0bbc4af1312 0xb245b581bb04fe 0x1aa409f419584b2)) (q (w 0x71e2f78518838b 0x6920e5c00108b5 0x1ce417841a580d2 0x119c327815f00fa) (w 0x1974310810b0ff2 0x93c008415f885a 0x88424b41d3813e 0x161a0aac4b302aa))) (q (q (w 0x4a60c8814f0252 0x1b603680cd0b71 0x62a066c16512d5 0x5f205bc0b7024a) (w 0x194400f813f11fe 0x62e0b681830002 0x219a094c129027d 0x150432c859504a6)) (q (w 0x161447f828711de 0x4fc32f864d02ce 0x6460b681830c9e 0x23ec55d814f036d) (w 0x62c094864b0322 0x5b432883e707ca 0x600083e3001a 0x51c09687c70191)))) (q (q (q (w 0x4d405386170012 0x4a60c7800c8193 0x19440a7c6d90cb9 0x64608284590317) (w 0x6460c883670c19 0x14aa0edc1051661 0x36c0fe80df0a9e 0x15402b85b7017a)) (q (w 0x183416b85dd0bfe 0x60c31b843f0c9a 0x11a41f183e707ca 0x41422c865108d6) (w 0x76c2c481910ada 0x2394378893e80ab 0xd6c36189ff0812 0x1560c881db00aa))) (q (q (w 0x18841b383eb08d5 0x15408284590ca2 0x30c32f40578c1a 0x4c409040db83d6) (w 0x4860ba81c881bf 0xf3a0bac1d10799 0x17c20c8c3dd047e 0x39e003800501ce)) (q (w 0x4562bd81150485 0x276a005c00b1391 0x6ac08641c99576 0x264c15380a9027e) (w 0x1c4c0ad81551092 0xb5a0d5c00d08b2 0x28c1e2889d1136 0x90c29283ca83a3))))) (q (q (q (q (w 0x76e12d80a110be 0x7b612c891b0af5 0x1af44308541039d 0x9a401b826a839f) (w 0x64c3e681ee806f 0x7ce47280d683df 0x18f4252811b00e1 0x1e941c6407191f6)) (q (w 0x2761f4809d010e 0x2720fcc79501ad 0xe7c0398b3306b6 0x7e432f81f30cba) (w 0xa431e82950132 0x75c08d84a511f6 0x27632882250caa 0x21406780af0309))) (q (q (w 0xa5404c809d07fe 0x75c31e84a50052 0x1ca04ec11b11f6 0x1294014809d0bde) (w 0x27608d81d711f6 0x7ec54382bd04d1 0x6160a083dc819f 0x7ce21685a9136d)) (q (w 0x15f20fcc3990c95 0x7e447485850f8e 0x34327862106de 0x18340ee81e503c6) (w 0x11a41f1836703d6 0x6320f1c1bb08ce 0xa94156813f02e2 0x7c445f80ea831b)))) (q (q (q (w 0x92c5608009092e 0x5e405980b507be 0x72c09f80f502e2 0x19c16440b388b2) (w 0x2cc367893d14a6 0x150403e864f0376 0x10d431b818d0b4e 0x26dc21681cb0ca6)) (q (w 0x6fa059c45903c6 0x2d60dd839b12fe 0x7e404386e30c41 0x5e405a864f0592) (w 0x10d431b81bb027e 0x26dc0f984e50ca6 0x2d622c80b303c6 0x1d2c31087eb0c9d))) (q (q (w 0x2d449e865d0e8a 0x10b40dd85a70a82 0x194c21a8637136e 0x1164059864b03c6) (w 0x9fc16386e68167 0x10cc21a86370166 0x116432981bb03c6 0x29dc081800c8167)) (q (w 0x30c1b9836f004a 0x38416481eb034e 0x10d416382850c9a 0x116415c86530c6e) (w 0xc1c00583e0804b 0xe14253844d0806 0x19c03b80b1012e 0x2e093813d08b2)))))) (q (q (q (q (q (w 0xab449e844f0201 0x1dc005808680ef 0x2e01282c90572 0x13ba012c3e308d5) (w 0x7ac01285870242 0x57c3a840258186 0x9432e80670216 0x9622c81cb0062)) (q (w 0x1b8c32c81eb128d 0x1d2c310865d034e 0x4fc012864b03f2 0x126c046400b8016) (w 0x257428686db07c6 0x142c37387648063 0x11a421684350c6e 0x19e2c4865903d6))) (q (q (w 0x42c31b8ad30019 0x1de234846b086a 0xaa409881070c41 0x1954047813f05aa) (w 0x195c07b84cb08de 0xdb4577860d09ca 0x194c03b835b06ce 0x69c0e5807d0c96)) (q (w 0x193c03380778186 0x2cc22c86530016 0x18dc37382ce8017 0x1dc0f58469086a) (w 0x19e2c486530c9e 0x9040a584810a51 0x72203bc1f504a6 0x3cc135408d81ce)))) (q (q (q (w 0x234326828103ee 0x246410e80770c96 0xc0c07e85e10b8e 0x169c27285410a0e) (w 0x10b4217843103e6 0x257407084690c6e 0x70c32481cd0ca6 0x231c4d7858680ef)) (q (w 0x9fc156813f004a 0x38403b83e30c6e 0x16c0e1864912ba 0x194c0e5865903d6) (w 0x2cc00580670572 0x88c006407788b2 0x195c2728621048a 0x9fc0ca8a9d020e))) (q (q (w 0x19c329864b118e 0x1952046c1a70186 0x132c0bf846f0dde 0x1c3c54e408f848a) (w 0x3dc04740b5947a 0x2d427284f30cae 0x1882047c0c30ca6 0x192400681bd00da)) (q (w 0x9409f821d011e 0x2340e580670ca6 0x1164059800b00ee 0x964ef864c8017) (w 0x19e04888df1029 0x6643f801908d1 0x1b61ad87b303d5 0x119c1b683e30845))))) (q (q (q (q (w 0x72c00c865d1052 0x11644db80b30ca6 0x6ca005c00b0cbe 0x1d4203bc2ad094e) (w 0x9fc3af408d885a 0x8243208278811f 0x16002811b13a2 0x254193804d0109)) (q (w 0x4fc31e88fb0052 0x2c08d800505a2 0x23ec02c8008800b 0x46c1688059801a) (w 0x25c05787e8810b 0x3c4e8863d0012 0x14005811b010a 0x18f45318104800b))) (q (q (w 0x2c08d8005117a 0x2b4c0824005801a 0x46c169800f83b2 0x2bc01080d4810b) (w 0x2405580d08043 0x24643b83e30042 0x116428584e503e6 0x2aec04b81bb0236)) (q (w 0x77432c83650c7a 0x2c006808511f6 0x2c407f80d0815f 0x10b406c81730c96) (w 0x1c02380330c3e 0x11640e5864f015e 0x25c002864d0236 0x77432c863d1576)))) (q (q (q (w 0x2c006808511f6 0x2c635d80d0815f 0x2ac0d280670941 0xa1c00483910772) (w 0x15cc32f802108a2 0x46c0e580dd00d2 0x2bc002864d11f6 0x2c00680850c9e)) (q (w 0x1962010c459085a 0x46c21680210122 0x21431e809711f6 0x2c2010c00d0016) (w 0x3e4019804d0156 0x46c22c80970042 0x21447d863d000a 0x4fa010c00b001a))) (q (q (w 0x18f408d804d0116 0x214010805911f6 0x5a2019c00b001a 0x25405780ab14ca) (w 0x1401980f911f6 0x8402c84590236 0x2c00680850c7a 0xac04c82e0800b)) (q (w 0x2e4087805d068e 0x1c023878500e2 0x18f447d80af000a 0x34005811b010a) (w 0x129c398865c800b 0x9fc05c802b0b0a 0x72c002817b085a 0x23ec31e804708b2)))))))) (q (q (q (q (q (q (q (w 0x161425040218016 0x8455d82ad0cbe 0x34005863d11f6 0x140bd842d04fe) (w 0x1152010c4590396 0x1f44432402b82c2 0x1ad40b781628067 0xcc47d802107c6)) (q (w 0x46c22c842d0056 0x1c002800d0016 0xa404b813e8043 0x46c3c280b90222) (w 0xae31e88fb008e 0x193406c875f0c95 0x8ac150803d14a6 0x23ec0158abb012e))) (q (q (w 0x2c22c81cb0c7a 0x84002827f001a 0x84019834e8043 0x14006800b0236) (w 0x3400780268043 0x192c07d865c801f 0x294c37a865f0c9a 0x8ac11982ad0542)) (q (w 0x3c31e865304fe 0x2c22c81cb000a 0x164532806e800b 0x23ec31e8021000a) (w 0x2c08e800b001e 0x2e06c808e800b 0x116a010c23908d5 0x143284027800a)))) (q (q (q (w 0x141f586508067 0xe94324403d8c42 0x1660468466808f 0x19f413187a50d1e) (w 0x17603e80050d1a 0x193c1ad808903d5 0x197a033c46b0cba 0x1f4033406980b2)) (q (w 0x5d202ec03d00ba 0xf402e86510022 0x76c32e405d800a 0x1944252807d0c96) (w 0x176002803d00ba 0x119c2bd858f0589 0xf4131806904c6 0x129403e865d0c9e))) (q (q (w 0x3c408a406780fa 0x194401e817480d3 0x1a2037c0050022 0x17401e865d04b6) (w 0x19c328864b0142 0x7b41e5405d800a 0x17602e862080cf 0x1447a855f1639)) (q (w 0x5144c0406980ba 0x48c0ab8a270b06 0x174002813f02da 0x1ecc47980da80e3) (w 0x1934235835b03d6 0x4da044c05d007a 0x6b4419895309aa 0x18dc1ad81eb01de))))) (q (q (q (q (w 0x1a432f87df08d6 0x17401e80270112 0x2cec0d74069800a 0xb8c023408988ce) (w 0x30c32c87f10da6 0x95c59380890cbe 0x59c0aa864b0022 0x194402e803d027e)) (q (w 0x11e3278069000a 0x74c034c03b148d 0xf400287dd013e 0x13c43ee801100ba) (w 0x11c01e86510caa 0x21f43d14011800a 0x11ac306835b03d6 0x4402e803d0026))) (q (q (w 0x140aa80708023 0x6ec036401380ba 0x4c325839908d6 0x17401e80270c9e) (w 0xd843b740138022 0x119c235889b0872 0xf40618b50808f 0x11c32f405d80ba)) (q (w 0x13c4208803d00ba 0x4401380050ca2 0x1ba008c4a50026 0x42009c01100fa) (w 0x4631080130652 0x21a009c6f30065 0x18340ee80210e0e 0x1974235836703d6)))) (q (q (q (w 0x4e0098011001a 0x18a01ec1ab0021 0x193202eca870576 0xc40dd805d14be) (w 0x131c474865903d6 0x176008800d0352 0x23a42c288f102f9 0x1944327880500ba)) (q (w 0x1422d803d0c96 0x774306405d8026 0xd6c0f583670f66 0xf8c0e8805c80c7) (w 0x192c031846b08d2 0x44006845b007a 0x4e00286510026 0x4fc00e86c5026d))) (q (q (w 0x56c09486d1138a 0xda02ec011000a 0x17342d385af04fe 0x150439c814b0896) (w 0x15ec0b580a3014a 0x16ec03381fb133a 0x193402e864b010e 0x1974327805f07d2)) (q (w 0x11fc008800d0352 0x4c32888fb0c7a 0x91a01bc00508b6 0x1760fd80cf0e9e) (w 0x17d416b831f08e1 0x28c44e852d06b2 0x11fc02e83c3078a 0x19e0fd80050ca2)))))) (q (q (q (q (q (w 0x444028913027d 0x2c0d1406d8236 0x1aa005c04d0232 0x2c04b80cb1576) (w 0x27c03688e5009a 0x19c232842d00ba 0xf4031864d0c96 0x116c01b864f00be)) (q (w 0x18f408d8011001a 0x2e002801311f6 0x2a2a009c1d702ed 0x74004813f0152) (w 0x185c00886d10022 0xf61f48174806f 0x4400e869b027d 0x161425b856080bb))) (q (q (w 0x2b8c472813f15c2 0xdc013405f8022 0x2c0a98011001a 0x1d2c0dd8020806f) (w 0x197404383e90043 0x194401b864b0c9e 0x22a402f4067800a 0x2c0a98067004e)) (q (w 0xf941f3804e80cf 0x13c40f5895d08d2 0x194401384110cb2 0x2c03384c7000a) (w 0x195c0c2824e809f 0xbac32e8b47013e 0x13c32a80050ca2 0xec04040678016)))) (q (q (q (w 0x1a4127403b8b0e 0xec1f18175013e 0x19c09f865505d6 0x44006818f0ca2) (w 0x2201dc00b000a 0xfa432e801b04fa 0x2a4056817508b6 0x440068103013e)) (q (w 0x6e01d8033000a 0x161c4b682350135 0x23fc09f81650b0a 0x341f183e90cba) (w 0x2ec328800b0022 0x14001801b000e 0x14c2168082800f 0xfc021800708ce))) (q (q (w 0x9c002800b0ca2 0x6e40eb8164800f 0x340018007036a 0x1e005801b0022) (w 0x5606980150371 0x33409f809715ae 0x23fc0da81dd00ae 0x341f183e90cba)) (q (w 0x6c328800b0022 0x1c0ce8027000a 0x75c0724033809e 0x193c08f864a8077) (w 0x2fa01fc07507ba 0x54008840900ee 0x4fc02b8097007e 0x6d406681bb03ba))))) (q (q (q (q (w 0x27c1ad83c70076 0xcc0ba846b00a6 0x9c32a8007033a 0x6c3288011001a) (w 0x1e02780050016 0x5609f813300f1 0xf8c1f4865d11fe 0x116c3288011001a)) (q (w 0x21c0104033800a 0x6c32e864f0c96 0x6c01180148037 0x34019846b06b6) (w 0x1422d80070022 0xc458983dc800f 0x7ac32c865709e2 0x2b0200ac64f0caa))) (q (q (w 0x6e1258583045e 0x13c00580070029 0x1972003c0050ca2 0x25b432c807b0036) (w 0x50447d8011001a 0x1432882eb07ba 0x1c32b800b0caa 0x3bc47c8064802b)) (q (w 0xf7424d8141002a 0x23ec23782eb0906 0x3432a845b0c7a 0x14328800b0022) (w 0x5601b80070cae 0x13cc32f80870f49 0x17c32e872307d2 0x340ee809d1152)))) (q (q (q (w 0x23ec00a81530022 0x2c002865108b6 0xafc327401b800e 0x142c01281fb04d2) (w 0x136c27184e502fe 0x196441583650636 0x54c008800d0036 0x1400a864b0ca2)) (q (w 0x6e003800b0caa 0xc9405e81910a59 0x1964415849f063e 0x120c0a0814912da) (w 0x4400682eb07ba 0x1400a864b0ca2 0x2c32a846f11f6 0x1e003801b0cae))) (q (q (w 0x2e0ee88c500b9 0x4200ac0df00a9 0x3c008401b95a6 0x9c5698014801f) (w 0x86008800d000e 0x110404280190cb9 0x18dc53380c70126 0x994020865f15a6)) (q (w 0x44002800d0042 0x4341254007800e 0x12a00cc00702b6 0x7040224021800e) (w 0x1c01782ad024a 0x4940cd85a68047 0x71a012c0070312 0x7744f3403183ba))))))) (q (q (q (q (q (q (w 0x185c0a38009014e 0x340038135016e 0x4ba019c0270022 0x4942f78385028a) (w 0x1c397851b0de2 0x193c31e88c6806f 0x9401fc0170077 0x7740db8037091a)) (q (w 0xcc006801908ea 0xde013801100aa 0xfa025c27f0075 0xcc01b804b008a) (w 0x640138055000e 0xd4a01bc011001a 0x51c0048049125e 0x1234096819b084a))) (q (q (w 0xb1c0dd81b71472 0x26e42728181002e 0xf8c20488e50b06 0xe40b681230042) (w 0x4402a800d006e 0x9c003864f0c7a 0xc60ac8030806f 0xec0d081e10cb9)) (q (w 0x1944327863d0c96 0xdc09f403b800a 0x44159800c806f 0x4402a8037007f) (w 0x22a40284037804e 0x109c20f80c9022e 0x2dc01981890c2e 0x9c0068007026a)))) (q (q (q (w 0xba019c011012e 0x12600380458896 0x23ec025c7c30c99 0x197c008800d0032) (w 0x12601380370092 0x28e4027c1df0011 0xcb423a81dd0892 0x25c01380490256)) (q (w 0x1c008800d006e 0xb647d802c8093 0x13a025c04b0cbd 0x6ec216815d0056) (w 0x19645bb828f09ce 0x4ac025865d0cae 0x124011865f005a 0x6401380070066))) (q (q (w 0xdc0088097001a 0x46421381988033 0x2d7c095804d0346 0x23940118449003e) (w 0x5b401083e30812 0x25c01380190072 0x660038011006e 0x79a010c7bf0c99)) (q (w 0x1944010861106ce 0x6600c813e8043 0x1a6c011c6c3029d 0x4400680050ca2) (w 0x4c561402b807e 0x340a88007026a 0x4e443640138022 0x10c505842b05b6))))) (q (q (q (q (w 0x25ac0dc800301da 0x2b0c01b80070896 0x6dc0718027044a 0x4400681510026) (w 0x8432f40038032 0x23ec002802b0006 0x6c2001c019007e 0x23ec0018805044a)) (q (w 0x440068019007e 0x169c13f82c68007 0x4bc462841f0376 0x43409286d10012) (w 0x4400680070876 0x18f4327813f004e 0x112c017813e8027 0x4e01380070026))) (q (q (w 0x340ea88c50011 0x23ec01140198022 0x1f8c34d80a90032 0x3400980199516) (w 0x4e00286510022 0x3400e88531189 0x193c00b813f0022 0x1972009c0130c7a)) (q (w 0x23ec0028651007a 0x4fc003819f013e 0xcac0f788c4802f 0x3400e86d10dd6) (w 0x2c09f80270022 0x440068013002e 0x1944008800d0032 0x3044e5400b800a)))) (q (q (q (w 0x4fc008800d03ae 0x1c02b844b005e 0x140c54013804e 0x4e00986c311f6) (w 0x3400384f30061 0x4c01d80270022 0x4fc02280178016 0x35a00cc027000e)) (q (w 0x1c0ac80730d96 0xa400681d5004e 0x312011c0110256 0x8c003859d09a6) (w 0x4ac08981470856 0x231400480e9012a 0x4c583800703aa 0x4f42258011001a))) (q (q (w 0x9c00b800b0032 0x197c00280208027 0x5e009800b11f6 0x197427883e9008d) (w 0x143288411000e 0x9c009865f0006 0x1c8c26a812c8033 0x2741bd8541006a)) (q (w 0x21c029857b03ba 0x19541f483ed0cb2 0x1c00b80190cba 0x143288011001a) (w 0x4c32f800b0006 0x239427b81808017 0x1c00881830812 0x160c56784c08027)))))) (q (q (q (q (q (w 0x48c20488e50326 0x1c09e816d003a 0x5e0088027001a 0x66008800d00c2) (w 0x7600885fb0019 0x1934327805b10e1 0x2a40048193038a 0x5c00c88fb003a)) (q (w 0x3436880130cbe 0x9c00580030022 0x4e0098026802f 0x340ee838100bd) (w 0x23841c640198022 0x11c47d801903d6 0x4432a84f10002 0x143288411000e))) (q (q (w 0x2c00b80130cbe 0x28da005c0270006 0x27c32c819f03ba 0x341f48b47039e) (w 0x1c23c86510022 0x2c32a865d11f6 0x4fa009c003000a 0x7ac04f869b033e)) (q (w 0xfa4009846b0fba 0x34003865d0caa 0xc00286510022 0xdec09d857a8027) (w 0xfa40038053010e 0x1432880130cba 0x4e001800b08f2 0xd9c23580c106d1)))) (q (q (q (w 0x1432880610c1a 0xc0058479030e 0x440068013000e 0x5d41e38046802f) (w 0x14c1bd81970cbe 0x104400380110002 0x1400b84790ca2 0x4c00180270016)) (q (w 0x1c0c38060802f 0x31200cc011001a 0x7c0038143004a 0x4c00b88fb0032) (w 0x1c001800b08f2 0x2405481e88007 0x1c0a6827d10ae 0x260138011001a))) (q (q (w 0x1642bd86bf08cd 0x194432e83e9118e 0x243278087000a 0x5b447e400b8006) (w 0x34031846b07c6 0x4e00580070022 0x4235804701b5 0x1044003801109e2)) (q (w 0x140098651004e 0x600580030012 0x4400681090005 0x5400640018002) (w 0xe00080270022 0x6c0018041161d 0x143288011001a 0x1fc02b40038002))))) (q (w 0x3400d800301be 0x3c00080270022 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h48 h55 h59 h61 h64 h79 h86 h92 h95 h103 h112 h119 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1260 u17 17),Z2257,Z3849⟩,⟨(R u1 Z426 1),Z1501,Z2598,Z4073⟩,⟨Z698,(R u34 Z1811 34),(R (R Z2805 u86 86) u114 114),Z698⟩,⟨Z1025,Z2070,(R (R Z3118 u123 123) u128 128),Z1025⟩⟩,⟨⟨Z172,(R u18 Z1299 18),(R u111 Z2306 111),(R (R Z3919 u15 15) u79 79)⟩,⟨Z522,Z1532,Z2655,Z4157⟩,⟨(R u48 Z792 48),(R u39 Z1866 39),Z2920,(R u48 Z792 48)⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3223,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2345 48),Z3955⟩,⟨Z575,Z1623,(R Z2696 u114 114),Z575⟩,⟨Z917,(R u98 Z1936 98),Z2965,Z917⟩,⟨Z1190,Z2170,Z3488,Z1190⟩⟩,⟨⟨Z395,Z1412,(R u48 Z2450 48),Z4024⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z638⟩,⟨(R Z964 u81 81),(R u48 (R u39 Z2016 39) 48),Z3007,(R Z964 u81 81)⟩,⟨Z1226,(R Z2220 u123 123),Z3641,Z1226⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1267,Z2269,Z3895⟩,⟨(R u65 Z443 65),Z1506,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4078⟩,⟨Z713,(R u98 Z1828 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z713⟩,⟨Z1039,(R Z2086 u33 33),Z3177,Z1039⟩⟩,⟨⟨Z184,(R u18 Z1306 18),(R u111 Z2317 111),Z3929⟩,⟨Z541,Z1539,(R Z2671 u50 50),Z4162⟩,⟨(R u48 Z797 48),Z1886,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u48 Z797 48)⟩,⟨Z1129,(R u34 Z2135 34),(R (R Z3227 u125 125) u128 128),Z1129⟩⟩,⟨⟨Z277,Z1381,Z2364,(R (R Z3963 u15 15) u79 79)⟩,⟨Z604,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2719,Z604⟩,⟨Z937,(R u98 Z1943 98),Z2978,Z937⟩,⟨Z1198,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3496,Z1198⟩⟩,⟨⟨Z399,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z4045⟩,⟨Z651,Z1754,Z2761,Z651⟩,⟨(R u18 Z971 18),(R u39 Z2021 39),(R Z3016 u114 114),(R u18 Z971 18)⟩,⟨(R Z1230 u86 86),(R u48 Z2229 48),Z3670,(R Z1230 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1274,Z2276,Z3903⟩,⟨(R u65 Z450 65),Z1512,Z2636,Z4127⟩,⟨Z719,(R u98 Z1838 98),Z2898,Z719⟩,⟨Z1064,Z2094,Z3197,Z1064⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),(R u48 Z2331 48),Z3936⟩,⟨Z548,(R Z1548 u86 86),Z2681,Z4167⟩,⟨Z820,(R (R Z1904 u97 97) u103 103),Z2947,Z820⟩,⟨Z1156,(R u98 Z2152 98),Z3321,Z1156⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),(R Z2376 u112 112),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z614 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z614 u92 92)⟩,⟨Z950,(R u98 Z1950 98),Z2992,Z950⟩,⟨Z1202,(R u111 Z2197 111),Z3524,Z1202⟩⟩,⟨⟨(R Z403 u71 71),Z1478,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4050⟩,⟨Z664,Z1780,(R Z2778 u50 50),Z664⟩,⟨(R u82 Z997 82),Z2056,Z3086,(R u82 Z997 82)⟩,⟨Z1235,(R u48 Z2235 48),Z3756,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1285 u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3914⟩,⟨Z498,Z1516,(R (R Z2646 u119 119) u123 123),Z4132⟩,⟨Z723,Z1850,(R (R Z2909 u119 119) u128 128),Z723⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z2112 u97 97),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1341,(R u48 Z2341 48),Z3945⟩,⟨(R Z560 u79 79),Z1606,Z2691,(R Z560 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),(R (R Z828 u79 79) u112 112)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2160 98),Z3328,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1401,(R u127 (R u111 Z2420 111) 127),(R (R Z3977 u15 15) u79 79)⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2745,Z618⟩,⟨Z960,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2998,Z960⟩,⟨Z1216,(R u111 Z2207 111),Z3613,Z1216⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4063⟩,⟨(R Z670 u79 79),(R (R Z1794 u97 97) u103 103),Z2793,(R Z670 u79 79)⟩,⟨(R u82 Z1009 82),(R (R Z2062 u103 103) u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1009 82)⟩,⟨Z1247,(R u48 Z2242 48),Z3799,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,Z2258,Z3854⟩,⟨(R u65 Z437 65),Z1502,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4074⟩,⟨Z701,(R u34 Z1813 34),Z2859,Z701⟩,⟨Z1032,Z2076,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1032⟩⟩,⟨⟨Z173,(R u18 Z1302 18),Z2311,Z3923⟩,⟨Z528,Z1533,Z2664,Z4158⟩,⟨(R u48 Z793 48),(R u39 Z1867 39),Z2921,(R u48 Z793 48)⟩,⟨(R u18 Z1088 18),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2361,Z3957⟩,⟨(R Z588 u140 140),(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2697 u114 114),(R Z588 u140 140)⟩,⟨Z922,(R u98 Z1937 98),Z2966,Z922⟩,⟨Z1191,Z2174,Z3491,Z1191⟩⟩,⟨⟨Z396,Z1413,(R u48 Z2453 48),Z4034⟩,⟨(R Z639 u15 15),Z1746,(R (R Z2752 u119 119) u125 125),(R Z639 u15 15)⟩,⟨(R Z966 u81 81),(R u39 Z2017 39),Z3010,(R Z966 u81 81)⟩,⟨Z1227,Z2223,Z3651,Z1227⟩⟩⟩,⟨⟨⟨Z88,Z1268,(R Z2270 u112 112),Z3896⟩,⟨(R u65 Z446 65),Z1507,Z2623,Z4120⟩,⟨Z714,(R u98 Z1829 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z714⟩,⟨(R Z1044 u17 17),(R Z2088 u33 33),Z3194,(R Z1044 u17 17)⟩⟩,⟨⟨Z185,(R u82 Z1319 82),(R Z2327 u125 125),Z3930⟩,⟨Z542,Z1542,Z2678,Z4163⟩,⟨Z814,Z1898,(R (R (R Z2935 u59 59) u61 61) u185 185),Z814⟩,⟨Z1130,(R u98 Z2145 98),Z3317,Z1130⟩⟩,⟨⟨Z282,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2365,(R (R Z3964 u15 15) u79 79)⟩,⟨Z606,Z1646,(R (R (R Z2721 u55 55) u61 61) u181 181),Z606⟩,⟨(R Z940 u17 17),(R u98 Z1944 98),(R Z2989 u50 50),(R Z940 u17 17)⟩,⟨Z1199,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3498,Z1199⟩⟩,⟨⟨(R Z400 u71 71),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4046⟩,⟨Z652,(R u39 Z1763 39),Z2767,Z652⟩,⟨(R u18 Z974 18),(R u48 Z2028 48),(R Z3017 u114 114),(R u18 Z974 18)⟩,⟨(R Z1231 u86 86),(R u48 Z2230 48),Z3697,(R Z1231 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,Z2281,Z3908⟩,⟨(R u65 Z452 65),Z1513,(R (R Z2641 u119 119) u123 123),Z4128⟩,⟨Z720,(R u98 Z1839 98),Z2901,Z720⟩,⟨Z1065,Z2096,(R (R (R Z3198 u61 61) u64 64) u190 190),Z1065⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1332 82),(R u48 Z2332 48),Z3938⟩,⟨Z554,(R Z1550 u86 86),Z2682,Z554⟩,⟨(R (R Z825 u79 79) u112 112),Z1905,Z2948,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3324,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1395,(R Z2377 u112 112),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z615 u92 92),(R (R Z1656 u95 95) u128 128),Z2732,(R Z615 u92 92)⟩,⟨Z951,Z1955,Z2994,Z951⟩,⟨Z1213,Z2200,Z3553,Z1213⟩⟩,⟨⟨(R Z404 u71 71),Z1479,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4055⟩,⟨(R Z666 u79 79),Z1781,Z2781,(R Z666 u79 79)⟩,⟨(R u82 Z999 82),(R (R Z2058 u103 103) u112 112),Z3087,(R u82 Z999 82)⟩,⟨Z1236,(R u48 Z2236 48),Z3765,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1286 u81 81),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3916⟩,⟨(R Z509 u66 66),Z1527,Z2647,Z4153⟩,⟨Z777,Z1852,(R (R Z2910 u119 119) u128 128),Z777⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2114 u97 97),Z3220,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1343,(R u48 Z2342 48),Z3946⟩,⟨(R Z564 u79 79),Z1617,Z2692,(R Z564 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R u98 Z2161 98),Z3422,Z1182⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1404,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),(R (R Z3978 u15 15) u79 79)⟩,⟨Z624,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z624⟩,⟨Z961,Z2011,Z3001,Z961⟩,⟨Z1217,(R u111 Z2209 111),Z3632,Z1217⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4064⟩,⟨Z671,(R (R Z1795 u97 97) u103 103),(R (R Z2801 u86 86) u114 114),Z671⟩,⟨(R u82 Z1012 82),Z2064,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z1012 82)⟩,⟨Z1248,Z2247,Z3813,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,Z2259,Z3866⟩,⟨(R u65 Z440 65),Z1503,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4075⟩,⟨Z703,(R u98 Z1826 98),Z2878,Z703⟩,⟨Z1037,Z2080,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1037⟩⟩,⟨⟨Z175,(R u18 Z1303 18),(R u111 Z2313 111),Z3924⟩,⟨Z532,Z1536,Z2665,Z4160⟩,⟨(R u48 Z795 48),(R u39 Z1868 39),Z2922,(R u48 Z795 48)⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z244 u71 71),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2362,Z3959⟩,⟨Z595,(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2699 u114 114),Z595⟩,⟨Z934,(R u98 Z1938 98),Z2972,Z934⟩,⟨Z1196,Z2179,Z3493,Z1196⟩⟩,⟨⟨Z397,Z1447,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4035⟩,⟨(R Z640 u15 15),(R u39 Z1751 39),Z2753,(R Z640 u15 15)⟩,⟨(R Z967 u81 81),(R u48 (R u39 Z2019 39) 48),(R Z3013 u114 114),(R Z967 u81 81)⟩,⟨Z1228,(R u48 Z2224 48),Z3661,Z1228⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1271,(R Z2271 u112 112),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z447 65),Z1509,Z2624,Z4122⟩,⟨Z716,(R u98 Z1836 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z716⟩,⟨(R Z1046 u17 17),(R Z2089 u33 33),Z3195,(R Z1046 u17 17)⟩⟩,⟨⟨Z186,(R u82 Z1322 82),Z2329,Z3934⟩,⟨Z546,Z1545,Z2679,Z4164⟩,⟨Z815,(R (R Z1900 u97 97) u103 103),(R (R (R Z2938 u59 59) u61 61) u185 185),Z815⟩,⟨(R u7 Z1135 7),(R u98 Z2148 98),Z3318,(R u7 Z1135 7)⟩⟩,⟨⟨Z288,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2374,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z612 u92 92),(R (R Z1653 u92 92) u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z612 u92 92)⟩,⟨Z948,(R u98 Z1948 98),(R Z2990 u50 50),Z948⟩,⟨Z1200,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3500,Z1200⟩⟩,⟨⟨(R Z401 u71 71),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,Z4048⟩,⟨Z653,(R u39 Z1765 39),Z2768,Z653⟩,⟨(R u18 Z981 18),(R u48 Z2031 48),Z3071,(R u18 Z981 18)⟩,⟨(R Z1232 u86 86),Z2231,Z3706,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,Z2283,Z3912⟩,⟨Z486,Z1514,(R (R Z2642 u119 119) u123 123),Z4129⟩,⟨Z721,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z721⟩,⟨Z1069,Z2106,(R (R (R Z3199 u61 61) u64 64) u190 190),Z1069⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1334 82),(R u48 Z2333 48),Z3939⟩,⟨Z558,(R Z1551 u86 86),Z2683,Z558⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1906 34),Z2958,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3325,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u7 Z304 7) 39),Z1399,(R Z2378 u112 112),(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z616 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2733,(R Z616 u92 92)⟩,⟨Z952,(R u39 (R u7 Z1962 7) 39),Z2995,Z952⟩,⟨Z1214,(R u111 Z2201 111),Z3559,Z1214⟩⟩,⟨⟨Z405,Z1490,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4060⟩,⟨(R Z667 u79 79),Z1782,Z2782,(R Z667 u79 79)⟩,⟨(R u82 Z1000 82),(R (R Z2059 u103 103) u112 112),Z3091,(R u82 Z1000 82)⟩,⟨Z1239,(R u48 Z2240 48),Z3774,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1288,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3917⟩,⟨(R Z510 u66 66),Z1529,Z2652,Z4154⟩,⟨Z789,(R u39 Z1854 39),(R Z2911 u128 128),Z789⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2115 u97 97),Z3221,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1349,(R u48 Z2343 48),Z3950⟩,⟨Z565,Z1618,Z2693,Z565⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R Z2963 u125 125),(R u82 Z907 82)⟩,⟨Z1184,(R u98 Z2163 98),Z3441,Z1184⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1407,(R u48 Z2446 48),(R (R Z3979 u15 15) u79 79)⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z628⟩,⟨Z962,(R u48 (R u39 Z2013 39) 48),Z3003,Z962⟩,⟨Z1218,Z2211,Z3633,Z1218⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4068⟩,⟨(R Z694 u142 142),Z1799,(R (R Z2802 u86 86) u114 114),(R Z694 u142 142)⟩,⟨(R Z1021 u92 92),Z2065,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z1021 u92 92)⟩,⟨Z1254,Z2252,Z3816,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1265,Z2265,Z3868⟩,⟨(R u65 Z441 65),Z1504,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4077⟩,⟨Z709,(R u98 Z1827 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z709⟩,⟨Z1038,Z2083,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1038⟩⟩,⟨⟨Z177,(R u18 Z1305 18),(R u111 Z2315 111),Z3925⟩,⟨(R Z534 u15 15),Z1538,(R Z2670 u50 50),Z4161⟩,⟨(R u48 Z796 48),(R Z1877 u33 33),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u48 Z796 48)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128),(R u18 Z1094 18)⟩⟩,⟨⟨Z275,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2363,Z3960⟩,⟨Z598,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2700,Z598⟩,⟨Z935,(R u98 Z1942 98),Z2977,Z935⟩,⟨Z1197,Z2185,Z3495,Z1197⟩⟩,⟨⟨Z398,Z1455,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4040⟩,⟨Z650,(R u39 Z1752 39),Z2755,Z650⟩,⟨Z970,(R u48 (R u39 Z2020 39) 48),(R Z3015 u114 114),Z970⟩,⟨(R Z1229 u86 86),(R u48 Z2228 48),Z3668,(R Z1229 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1273,(R Z2275 u112 112),Z3902⟩,⟨(R u65 Z449 65),Z1510,Z2630,Z4123⟩,⟨Z718,(R u98 Z1837 98),Z2897,Z718⟩,⟨Z1063,Z2093,Z3196,Z1063⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u48 Z2330 48),Z3935⟩,⟨Z547,(R Z1547 u86 86),Z2680,Z4166⟩,⟨Z817,(R (R Z1901 u97 97) u103 103),Z2946,Z817⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3319,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2375,(R (R Z3966 u15 15) u79 79)⟩,⟨Z613,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),Z613⟩,⟨Z949,(R u98 Z1949 98),(R Z2991 u50 50),Z949⟩,⟨Z1201,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3521,Z1201⟩⟩,⟨⟨(R Z402 u71 71),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,Z4049⟩,⟨Z654,(R Z1770 u33 33),(R Z2776 u50 50),Z654⟩,⟨(R u18 Z985 18),Z2053,Z3085,(R u18 Z985 18)⟩,⟨(R Z1234 u86 86),Z2233,Z3726,(R Z1234 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3913⟩,⟨Z497,Z1515,(R (R Z2645 u119 119) u123 123),Z4131⟩,⟨Z722,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z722⟩,⟨(R (R Z1070 u81 81) u86 86),Z2109,(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1337 u92 92),Z2339,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z559 u79 79),(R Z1552 u86 86),Z2690,(R Z559 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),(R (R Z827 u79 79) u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2158 98),Z3327,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),Z1400,(R Z2379 u112 112),(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z617 u92 92),(R u34 Z1719 34),Z2736,(R Z617 u92 92)⟩,⟨Z953,(R u39 (R u7 Z1965 7) 39),Z2997,Z953⟩,⟨Z1215,(R u111 Z2203 111),Z3560,Z1215⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),Z2525,Z4061⟩,⟨(R Z668 u79 79),Z1792,Z2787,(R Z668 u79 79)⟩,⟨(R u82 Z1008 82),(R (R Z2061 u103 103) u112 112),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1008 82)⟩,⟨Z1242,(R u48 Z2241 48),Z3794,Z1242⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u18 Z1293 18),(R u111 Z2303 111),Z3918⟩,⟨Z512,Z1530,Z2653,Z4156⟩,⟨(R u48 Z790 48),(R u39 Z1855 39),Z2912,(R u48 Z790 48)⟩,⟨(R u18 Z1077 18),Z2117,Z3222,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1355,(R u48 Z2344 48),Z3951⟩,⟨Z571,Z1620,(R Z2694 u114 114),Z571⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114)⟩,⟨Z1187,Z2166,Z3445,Z1187⟩⟩,⟨⟨Z391,Z1411,(R u48 Z2448 48),(R (R Z3980 u15 15) u79 79)⟩,⟨Z637,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z637⟩,⟨Z963,(R u39 Z2014 39),Z3004,Z963⟩,⟨Z1225,(R u111 Z2214 111),Z3639,Z1225⟩⟩,⟨⟨(R u1 Z424 1),Z1500,Z2594,Z4069⟩,⟨(R Z695 u142 142),(R u34 Z1810 34),(R (R Z2804 u86 86) u114 114),(R Z695 u142 142)⟩,⟨Z1023,Z2067,Z3111,Z1023⟩,⟨(R Z1259 u17 17),Z2253,Z3848,(R Z1259 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
