import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 16241279077) (lf 141841429446674) (lf 141841429446674)) (lf 136902151184567) (lf 121510733389981) (lf 3359035)) (node (lf 3691192343) (lf 614467) (lf 136355549880520) (lf 3457387)) (node (lf 221207) (lf 13758980237) (lf 63228563054643) (lf 100065759117336)) (node (lf 62126769446953) (lf 119311441748167) (lf 1949918) (lf 126456051843126))) (node (node (node (lf 109960827576454) (lf 138554706460786) (lf 109960827576454) (lf 109960827576454)) (lf 103916399648923) (lf 1859683) (lf 3195205)) (node (lf 1253401) (lf 116561924391106) (lf 1071985919098699946) (lf 3424627)) (node (lf 1368103) (lf 7583965261) (lf 66528306159701) (lf 100066027552796)) (node (lf 16308953267) (lf 119311441666201) (lf 3285391) (lf 136351925076026))) (node (node (lf 936836693155217544) (lf 68723839311917) (lf 1612345848116297766) (lf 3342675)) (node (lf 3959644179) (lf 5436416009) (lf 138554371817676) (lf 3416479)) (node (lf 7046832169) (lf 120410953392339) (lf 2039929) (lf 12482723875)) (node (lf 2007229) (lf 1558295504352788506) (lf 3326235) (lf 14631329882))) (node (node (lf 14161191059) (lf 35738222010417) (lf 66528037642343) (lf 3473761)) (node (lf 981886983751221386) (lf 120410282221707) (lf 13577380161132188794928) (lf 12483428410)) (node (lf 4094042157) (lf 14564368595) (lf 68727329366077) (lf 14362722390)) (node (lf 101167352037526) (lf 8389369947) (lf 3244331) (lf 126458199326806)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 16711622809) (lf 1135028616763703500) (lf 3522875)) (node (lf 5838659603) (lf 1663171) (lf 1630362445917470762) (lf 3195245)) (node (lf 106113677893777) (lf 14832738445) (lf 1666395090623021106) (lf 13087473688)) (node (lf 132503030849681) (lf 119311441649815) (lf 8658067521) (lf 136351656640566))) (node (node (lf 13624254603) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 119307280490633) (lf 56630687899719) (lf 68726792478797) (lf 3309941)) (node (lf 100617059360903) (lf 114912656949392) (lf 13724936101522781798484) (lf 13087506460)) (node (lf 102816619585683) (lf 1117012018962530504) (lf 3449251) (lf 117660629778496))) (node (node (lf 7674638256168252833928) (lf 11658900736126696652828) (lf 128108608643239) (lf 3473751)) (node (lf 10404369013426366930962) (lf 14564335817) (lf 16175194287) (lf 3359103)) (node (lf 1342104577746755618) (lf 133605361377491) (lf 1693423836756607032) (lf 14630469667)) (node (lf 31339772796951) (lf 121510733373595) (lf 3440927) (lf 15704342595))) (node (node (lf 12013756563) (lf 1441222253865304112) (lf 66527500754985) (lf 3162467)) (node (lf 10478164998020038606868) (lf 1053954476615417994) (lf 132507057856721) (lf 14362476630)) (node (lf 97318524510375) (lf 16443449557) (lf 14020102025498824769596) (lf 15704899690)) (node (lf 35737953558553) (lf 68725718605853) (lf 3211569) (lf 136353804124246)))) (node (node (node (node (lf 11208302727) (lf 131957099724906) (lf 11208302727) (lf 11208302727)) (lf 33539064487963) (lf 1135028616360984732) (lf 3375425)) (node (lf 118207768879251) (lf 696397) (lf 130307900334283) (lf 3285391)) (node (lf 105563922038928) (lf 663627) (lf 133605898215603) (lf 126454038577176)) (node (lf 63225878470707) (lf 999917878962176198) (lf 1056881) (lf 13087752250))) (node (node (lf 86321394720907) (lf 1548349) (lf 133056612294850) (lf 3244363)) (node (lf 7969822186296669536392) (lf 118210990497927) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 100067236438150) (lf 63228026200147) (lf 16712114419) (lf 126454307012636)) (node (lf 1515699) (lf 1117012018828214424) (lf 3383707) (lf 128655746220096))) (node (node (lf 1812127763) (lf 12685107357) (lf 127008828350631) (lf 3391835)) (node (lf 120407060603019) (lf 15638012041) (lf 1080995317913796782) (lf 3473791)) (node (lf 129204361715851) (lf 8043744303020015894674) (lf 136905574121688) (lf 16241279011)) (node (lf 1396146674501828630) (lf 999920078253867210) (lf 3195173) (lf 16241279043))) (node (node (lf 1243039678253408274) (lf 106115288670369) (lf 108807751456828358694338600) (lf 3424615)) (node (lf 121506572230797) (lf 6241755211) (lf 1085498367919587504) (lf 15704653930)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 139104597410012) (lf 16912859260)) (node (lf 66524816023593) (lf 6241755165) (lf 3309875) (lf 128657491050586)))) (node (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 1414163272303001626) (lf 23623073872) (lf 3506497)) (node (lf 118209782145171) (lf 1745091) (lf 129207851638955) (lf 3482023)) (node (lf 417827) (lf 1712209) (lf 1099011914909499570) (lf 136349643374616)) (node (lf 11289920813158002606098) (lf 999917328870719638) (lf 3187075) (lf 126456320278586))) (node (node (lf 97316510998665) (lf 33539064438813) (lf 958565) (lf 3457359)) (node (lf 1946378259) (lf 1646665) (lf 139104127639757) (lf 3187075)) (node (lf 3825541159) (lf 63228026183699) (lf 139104933028053) (lf 136349911810076)) (node (lf 1548473) (lf 51133398212635) (lf 3424537) (lf 138551351017536))) (node (node (lf 5570256915) (lf 16980123837) (lf 1044962122311188646) (lf 3318163)) (node (lf 837755303000948874) (lf 58829979623499) (lf 62129722499121) (lf 10470162460)) (node (lf 1053944579064422538) (lf 6241820755) (lf 136904768684216) (lf 12483674170)) (node (lf 828762948696850582) (lf 999919527894007962) (lf 3326245) (lf 16912449603))) (node (node (lf 117108525703317) (lf 106115221553312) (lf 136904835915977) (lf 3309929)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1990771) (lf 16912613500)) (node (lf 130853696299174) (lf 188022327492630) (lf 1139544861982818492) (lf 13087719478)) (node (lf 12953526455) (lf 105181121517887267174711324) (lf 3424567) (lf 138553095848026))))) (node (node (node (node (node (lf 1138823) (lf 16643981413) (lf 1138823) (lf 1138823)) (lf 136901614297241) (lf 139103053766813) (lf 3391803)) (node (lf 5838675991) (lf 680003) (lf 1925227) (lf 3506539)) (node (lf 19193348118) (lf 14832771277) (lf 1666395641519816786) (lf 102264782405656)) (node (lf 1369155862660481064) (lf 119311441748119) (lf 8658067577) (lf 128655075131446))) (node (node (node (lf 109961364447366) (lf 138555109113976) (lf 109961364447366) (lf 109961364447366)) (lf 103916399583387) (lf 63229100089443) (lf 3227973)) (node (lf 1261038683667218452) (lf 1630279) (lf 1941613) (lf 3506547)) (node (lf 56628540153895) (lf 7583965257) (lf 68727329415253) (lf 102265050841116)) (node (lf 12550824083) (lf 136903762043033) (lf 3293443) (lf 138550948364346))) (node (node (lf 936845489248239752) (lf 68723839311901) (lf 1612345848116068390) (lf 3359063)) (node (lf 6107127827) (lf 14027399367) (lf 138554573168844) (lf 3473789)) (node (lf 7046897705) (lf 133605092925651) (lf 66528306077753) (lf 12885426211)) (node (lf 2007189) (lf 122610379350227) (lf 3490077) (lf 1597541))) (node (node (lf 10403111059) (lf 1441187618913452080) (lf 62129454243913) (lf 3490145)) (node (lf 1286173) (lf 129206375243915) (lf 13577380161131920359472) (lf 12886081600)) (node (lf 3288702989) (lf 14832804051) (lf 68727329235005) (lf 14631157850)) (node (lf 100617260679318) (lf 6241869853) (lf 3309867) (lf 128657222615126)))) (node (node (node (node (lf 1597579) (lf 133056342933606) (lf 1597579) (lf 1597579)) (lf 136902151184537) (lf 995415378645057692) (lf 3178813)) (node (lf 5838921751) (lf 1728707) (lf 1630362445917274154) (lf 3244397)) (node (lf 106113677861009) (lf 15906480269) (lf 134706483716307) (lf 117657945423896)) (node (lf 132504104607889) (lf 122609976631495) (lf 8658034801) (lf 138550679928886))) (node (node (lf 11476885643) (lf 103366643826842) (lf 133606435250403) (lf 3211591)) (node (lf 6789122479188201341064) (lf 6912925767) (lf 68726792478765) (lf 3342709)) (node (lf 127005875364007) (lf 1728595) (lf 13724936103172250566740) (lf 117658213859356)) (node (lf 133603213631667) (lf 977398781112287384) (lf 3482023) (lf 119859653066816))) (node (node (lf 1204243) (lf 12953559227) (lf 128108608413863) (lf 3490135)) (node (lf 102814874558611) (lf 15638077641) (lf 16040943847) (lf 3383707)) (node (lf 1342130966025822242) (lf 120410953375891) (lf 1693423836756508728) (lf 15435874339)) (node (lf 30239992635415) (lf 122610245066955) (lf 3490079) (lf 15705071722))) (node (node (lf 14161240211) (lf 1441222253865271344) (lf 66528037642313) (lf 3309923)) (node (lf 10478164998020038606860) (lf 1053962173196812426) (lf 132507057856689) (lf 14630912090)) (node (lf 131403519221931) (lf 14564368533) (lf 14020102025498287898684) (lf 16107552880)) (node (lf 66524816023607) (lf 8389369941) (lf 3244337) (lf 138552827412566)))) (node (node (node (node (lf 13355786375) (lf 133056611369066) (lf 13355786375) (lf 13355786375)) (lf 33539064422427) (lf 14967070935) (lf 3408193)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 130307900334251) (lf 3375473)) (node (lf 864779649611399312) (lf 663623) (lf 134156727894226) (lf 128653061865496)) (node (lf 63225610002451) (lf 999917878962176150) (lf 8657969217) (lf 117660227125306))) (node (node (lf 112709673787531) (lf 35738222026797) (lf 827491) (lf 3293515)) (node (lf 7969822190145161576584) (lf 127008023044231) (lf 110016824881924623227781164) (lf 3424633)) (node (lf 126455515504774) (lf 63228026216531) (lf 139104664576213) (lf 128653330300956)) (node (lf 1548467) (lf 1794139) (lf 3178773) (lf 131954281152576))) (node (node (lf 3422740499) (lf 16980091067) (lf 1071984270166999238) (lf 3473755)) (node (lf 120409073885339) (lf 1663051) (lf 1974385) (lf 3506559)) (node (lf 102266259726474) (lf 8929188018558074372242) (lf 136905574121656) (lf 16643981347)) (node (lf 1396146674501730326) (lf 999920078253867162) (lf 3227941) (lf 16241942642))) (node (node (lf 86321931657363) (lf 106115490054320) (lf 108807751488355205353373736) (lf 3457383)) (node (lf 121508719763613) (lf 7315497035) (lf 1085498367919390896) (lf 16107307120)) (node (lf 1071953480082866342) (lf 1761367) (lf 139104597409980) (lf 102266795671606)) (node (lf 66524816023577) (lf 8389369885) (lf 3326259) (lf 131956025983066)))) (node (node (node (node (lf 891803995751907463) (lf 136355548954736) (lf 891803995751907463) (lf 891803995751907463)) (lf 1414163272302936090) (lf 23623368796) (lf 3522881)) (node (lf 118209782145159) (lf 1679561) (lf 1071986469458690250) (lf 3506545)) (node (lf 811043) (lf 663629) (lf 133605831098546) (lf 138548666662936)) (node (lf 11289920815357025861650) (lf 136903762043093) (lf 3195139) (lf 128655343566906))) (node (node (lf 97317584773257) (lf 68723570860077) (lf 1892455) (lf 3490127)) (node (lf 3959660571) (lf 5436416071) (lf 139104396091597) (lf 3219847)) (node (lf 7046766631) (lf 102157552558725185994768402) (lf 16980582645) (lf 138548935098396)) (node (lf 1515669) (lf 1558296054712647754) (lf 3490073) (lf 14362001475))) (node (node (lf 5570453523) (lf 139101174472861) (lf 1071984270166769830) (lf 3375457)) (node (lf 981870491076804746) (lf 7181393995) (lf 62129454063665) (lf 1179683)) (node (lf 3288703019) (lf 7852433491) (lf 1121530463204868280) (lf 12886327360)) (node (lf 101167352135846) (lf 1810525) (lf 3162407) (lf 16913031292))) (node (node (lf 1237015) (lf 869298094524989600) (lf 136905372803273) (lf 3342697)) (node (lf 8117414157133615939724) (lf 14027432139) (lf 64329148555347) (lf 85772107743256)) (node (lf 130853629149350) (lf 188022327394326) (lf 1139544861982818492) (lf 117659958689846)) (node (lf 12416639129) (lf 139103053766869) (lf 3506487) (lf 15435874405))))) (node (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 12953526425) (lf 139103053717661) (lf 3440955)) (node (lf 47832447000599) (lf 811075) (lf 59930565173291) (lf 3539307)) (node (lf 88521223381137) (lf 15906513101) (lf 1666395641519816754) (lf 105563317338136)) (node (lf 106114751783057) (lf 122610110881991) (lf 8658067569) (lf 131953610063926))) (node (node (lf 10403029131) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 1261038683667218440) (lf 5839069255) (lf 68727060930667) (lf 3178869)) (node (lf 1324087979945549858) (lf 132505178579089) (lf 68727597867093) (lf 105563585773596)) (node (lf 16308986035) (lf 136903762026649) (lf 3326211) (lf 12885450816))) (node (node (lf 936845490254913676) (lf 68723570745373) (lf 1612345298024710182) (lf 3408215)) (node (lf 6107389979) (lf 14564270279) (lf 16175194347) (lf 3506557)) (node (lf 1400875) (lf 118211795902611) (lf 1693423836756607080) (lf 1597475)) (node (lf 1499191) (lf 122610379350171) (lf 3359007) (lf 15435874371))) (node (node (lf 12013723795) (lf 11806492703664571351088) (lf 62129454243881) (lf 3514795)) (node (lf 51131384569883) (lf 129207314768011) (lf 132507192107241) (lf 1179715)) (node (lf 7315267629) (lf 16443416787) (lf 14020102025498824900700) (lf 1425509)) (node (lf 1515577) (lf 68725718605909) (lf 3326251) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 1531963) (lf 1135028616763703452) (lf 3277117)) (node (lf 10256777044238889312274) (lf 1859779) (lf 1630361895557480490) (lf 3309933)) (node (lf 88521156264080) (lf 8707854109071898132620) (lf 134706483716275) (lf 119856968712216)) (node (lf 1466419) (lf 122609976631447) (lf 1056889) (lf 105565599039546))) (node (node (lf 13624369291) (lf 103366643761306) (lf 128658297348290) (lf 3342663)) (node (lf 7969714099905612644488) (lf 12027736550504451858498) (lf 68727060930637) (lf 3252619)) (node (lf 127005338427527) (lf 50033618231379) (lf 139104933028083) (lf 119857237147676)) (node (lf 133602945163411) (lf 1117012018962530456) (lf 3514795) (lf 12885729344))) (node (node (lf 1812111379) (lf 106115557187741) (lf 131407143526599) (lf 3539287)) (node (lf 120407060603027) (lf 15638143177) (lf 16040943791) (lf 3408255)) (node (lf 102816082649227) (lf 133605092909203) (lf 136905641238745) (lf 15704342563)) (node (lf 11437233557518980268054) (lf 122610245066907) (lf 3522847) (lf 16107044931))) (node (node (lf 14161436819) (lf 106115557171377) (lf 66528037642281) (lf 3342691)) (node (lf 121506840682651) (lf 1679437) (lf 132507057660081) (lf 1179749)) (node (lf 131403519221927) (lf 16443482325) (lf 139104664527069) (lf 16241770610)) (node (lf 66524279136297) (lf 6241820701) (lf 3162419) (lf 14630559834)))) (node (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 32439015923739) (lf 14967062742) (lf 3440961)) (node (lf 118207768879239) (lf 1646787) (lf 131407411962059) (lf 3408241)) (node (lf 319523) (lf 614471) (lf 134156727894194) (lf 131951596797976)) (node (lf 63225878437907) (lf 972895731106496662) (lf 1056833) (lf 119859250413626))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 860261) (lf 3342667)) (node (lf 7969822190145161560200) (lf 963880284776317062) (lf 139104396091627) (lf 3449251)) (node (lf 126456052375686) (lf 50033618214931) (lf 16980549875) (lf 131951865233436)) (node (lf 1466517) (lf 51133398278219) (lf 3211543) (lf 133053792796736))) (node (node (lf 5570224147) (lf 139100906021021) (lf 1071984270166999206) (lf 3490139)) (node (lf 120409073868947) (lf 6107537483) (lf 62129722695761) (lf 3539327)) (node (lf 128654538793098) (lf 8929206032956583854226) (lf 136905573990584) (lf 16912449571)) (node (lf 1396146124410372118) (lf 999920078253801626) (lf 3260709) (lf 16643981379))) (node (node (lf 10537312403) (lf 106115490054304) (lf 136905372803303) (lf 3506535)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 1085498367650955440) (lf 16241524850)) (node (lf 1071953480082866342) (lf 47834326425623) (lf 139104597278908) (lf 105565330604086)) (node (lf 66524279021593) (lf 68725718556701) (lf 3359031) (lf 133055537627226)))) (node (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 1414162721943142426) (lf 193522637176912) (lf 3547567)) (node (lf 819738705199775878) (lf 1745097) (lf 1071986469458690218) (lf 3359091)) (node (lf 368681) (lf 663625) (lf 2007157) (lf 10469269532)) (node (lf 12550856883) (lf 119311441764505) (lf 3227907) (lf 131953878499386))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 57731273482279) (lf 3162451)) (node (lf 6107144219) (lf 7047028807) (lf 138554573168874) (lf 3375485)) (node (lf 3825606697) (lf 102158438002440724053245970) (lf 16712114389) (lf 1425443)) (node (lf 2007225) (lf 1558296054712647706) (lf 3522841) (lf 14362894422))) (node (node (lf 10403094675) (lf 16980091037) (lf 1071983720075411622) (lf 3408225)) (node (lf 981886983818403986) (lf 12175328519691929477186) (lf 13577380161132188991568) (lf 1425552)) (node (lf 4094009387) (lf 5704933397) (lf 2072701) (lf 1425475)) (node (lf 101167352135830) (lf 6241869909) (lf 3309863) (lf 119861129461846))) (node (node (lf 1677910035) (lf 1597507) (lf 131957033582792) (lf 3359083)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 64329148555315) (lf 10200834072)) (node (lf 1450033) (lf 1540278906820018198) (lf 3129472) (lf 119858981978166)) (node (lf 16711622839) (lf 121510733455517) (lf 3522871) (lf 15704342629))))) (node (node (node (node (node (lf 1597575) (lf 128658296356966) (lf 1597575) (lf 1597575)) (lf 16711688377) (lf 139103053652125) (lf 3506491)) (node (lf 3691175955) (lf 1630403) (lf 1630362445917470794) (lf 3178861)) (node (lf 106113677893785) (lf 15906611405) (lf 1666395641519685682) (lf 10201096216)) (node (lf 132504104607919) (lf 122610110881943) (lf 1056893) (lf 133053121708086))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 119307817394327) (lf 6912811079) (lf 62129722712109) (lf 3277173)) (node (lf 1324114368224616482) (lf 132505178546321) (lf 13724918087124272316500) (lf 10469531676)) (node (lf 16308920467) (lf 136903761928345) (lf 3350935) (lf 13087801408))) (node (node (lf 936845490254913672) (lf 11658900734477227884572) (lf 128108608643271) (lf 3424599)) (node (lf 50031738707987) (lf 15638012103) (lf 16175194343) (lf 3539325)) (node (lf 58827831877675) (lf 133605361361107) (lf 13872528070710125199416) (lf 14362001443)) (node (lf 31339772796967) (lf 121510733439131) (lf 3408159) (lf 15436636262))) (node (node (lf 14161207443) (lf 1441222253865304120) (lf 66527500755017) (lf 3539297)) (node (lf 51131384569877) (lf 981896882577490058) (lf 132507192074417) (lf 1597584)) (node (lf 7315365933) (lf 14832836821) (lf 14020102025498824900668) (lf 15436464230)) (node (lf 35737953558569) (lf 68725718605901) (lf 3178801) (lf 133055269191766)))) (node (node (node (node (lf 106662426919046) (lf 138553901154406) (lf 106662426919046) (lf 106662426919046)) (lf 33539064487979) (lf 1135028616763637916) (lf 3350935)) (node (lf 100615582834835) (lf 696393) (lf 131407546245347) (lf 3342701)) (node (lf 105563922071696) (lf 5436432455) (lf 134706483585203) (lf 10201374744)) (node (lf 32439284424723) (lf 122609976533143) (lf 8658034753) (lf 12482797626))) (node (node (lf 13624500363) (lf 102816283967642) (lf 133056343859394) (lf 3162443)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 68727060930605) (lf 3375481)) (node (lf 127005875298439) (lf 63227757764691) (lf 136905641320661) (lf 10469810204)) (node (lf 133603213598867) (lf 1117012018962432152) (lf 3547567) (lf 126456722931776))) (node (node (lf 5570207763) (lf 139101174472891) (lf 131407143526567) (lf 3359067)) (node (lf 102814874558603) (lf 14564270217) (lf 16040911023) (lf 3441023)) (node (lf 129205167055019) (lf 133605361344659) (lf 136905641238713) (lf 16107044899)) (node (lf 1396146674501828646) (lf 122610245001371) (lf 3178789) (lf 16107724912))) (node (node (lf 7748434236364146507923) (lf 106115557105825) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 86322065875085) (lf 5436448843) (lf 1085498367919587536) (lf 15436218470)) (node (lf 131403384971431) (lf 16443416725) (lf 139104664527037) (lf 16644423800)) (node (lf 66524279136281) (lf 8389369933) (lf 3277107) (lf 126458467762266)))) (node (node (node (node (lf 13355901063) (lf 138554169589866) (lf 13355901063) (lf 13355901063)) (lf 1414163272303001642) (lf 193522637176912) (lf 3473729)) (node (lf 118209782161559) (lf 1679555) (lf 131407411962027) (lf 3457393)) (node (lf 352291) (lf 183623811153990) (lf 134156727763122) (lf 133051108442136)) (node (lf 11289668611578869858322) (lf 999917878962077846) (lf 3162371) (lf 12483076154))) (node (node (lf 112159850864778) (lf 68723839311931) (lf 893029) (lf 3359055)) (node (lf 1269787) (lf 1035937878814244998) (lf 132507057873101) (lf 3506553)) (node (lf 3288670247) (lf 63227757748243) (lf 16443662549) (lf 133051376877596)) (node (lf 2007219) (lf 51133398278171) (lf 3375385) (lf 136352327729216))) (node (node (lf 3422773267) (lf 12953559197) (lf 8781695141208057757862) (lf 3244381)) (node (lf 120409073868939) (lf 7181279307) (lf 62129722695729) (lf 10201727000)) (node (lf 128655344099466) (lf 1744981) (lf 1121530463204868280) (lf 12215238710)) (node (lf 100617327796375) (lf 990912328639266970) (lf 3309861) (lf 16644595832))) (node (node (lf 10537345173) (lf 106115489988768) (lf 132506789404873) (lf 3211625)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 1085497268139327664) (lf 16644178040)) (node (lf 130853696299178) (lf 188022327492678) (lf 139104060407996) (lf 12214362166)) (node (lf 11511056563710617518104) (lf 68725718491165) (lf 3408183) (lf 136354072559706)))) (node (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 103916399648939) (lf 23623368784) (lf 3178821)) (node (lf 963853893275631750) (lf 1745101) (lf 1071986469458493610) (lf 3391859)) (node (lf 1315106069726691362) (lf 925777) (lf 68727597867123) (lf 11678220316)) (node (lf 12282388627) (lf 136903762043081) (lf 3260675) (lf 133053390143546))) (node (node (lf 792721505079361672) (lf 35738221912093) (lf 1612345848116297798) (lf 3277139)) (node (lf 50031738724379) (lf 7047094345) (lf 131957302051020) (lf 3391869)) (node (lf 3288670217) (lf 102158438020455122562727954) (lf 16980549845) (lf 12214255651)) (node (lf 1548437) (lf 1558296054712582170) (lf 3244315) (lf 14630469699))) (node (node (lf 12013707411) (lf 1581121) (lf 1908841) (lf 3440993)) (node (lf 981886983818403978) (lf 129207314784459) (lf 13577380161132188991536) (lf 12214992950)) (node (lf 7315234859) (lf 7852499029) (lf 68727329366109) (lf 1597614)) (node (lf 828762948696850582) (lf 6241869901) (lf 3162411) (lf 14362124374))) (node (node (lf 47830433718291) (lf 581699) (lf 136355080093896) (lf 3391851)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 64329148424243) (lf 11678187544)) (node (lf 62126769446957) (lf 122610110882003) (lf 1958111) (lf 12214640694)) (node (lf 106115288719513) (lf 139103053766861) (lf 3211577) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a412c3490721 0xa1421f4827863e 0x143c1c9482984fe 0x46c220482b83ba) (w 0xb24150482d822a 0x20c6365866e905f 0x18422e2c6cb0b89 0x31408148338d96)) (q (w 0x20de3fb87a1106b 0x9ac30dc5af0c35 0x20ee35a86b29073 0x10ac229483d8c2a) (w 0x21061d082a0907f 0x1acc421c6b50cbd 0x211e2308544908b 0x21263f780c50f31))) (q (q (w 0x15f2425c5c50cb5 0x1aba426c5b10d92 0x1acc2a4484f8d96 0x1b2c36446b38b52) (w 0x214e2be865b10a3 0x20c43574855883e 0x215e2308847087e 0x175a300c6cb0c01)) (q (w 0xa4c08f86270cb2 0x216e2d5867290b3 0x2144357485d888a 0x211c42fc57d10a3) (w 0x218e42785f490c3 0x2196144828d0935 0x1a4a433c2fb105d 0x138c36488698d96)))) (q (q (q (w 0x16bc2e6486b8afa 0x21be0a7817a90db 0x21c6049812903c1 0x21ce3f983e30e69) (w 0x1b5243ac6d30af9 0x173443bc57d0b5e 0x21ee11a873490f3 0x77243ec2a306ed)) (q (w 0x4840f1487f80f6 0x2541cb4881888a 0x221632d841e9107 0x17b2443c1af001d) (w 0x6642e785ed8d72 0x7ac0e74889823e 0x99611b82649117 0x19ba008c0110045))) (q (q (w 0x1842434c4dd10d2 0x12d4277488d8c02 0x22461d18558911f 0x126a449c52d0a2d) (w 0x1ef40074895896a 0x22662d886bc912f 0x186444dc6650cc5 0x18e244fc41d113b)) (q (w 0x199431d46398d32 0x16a62d485f88c77 0x184a2fcc84b0839 0x3a450c6bf0d82) (w 0x193a451c0cd01a2 0x229e32d88a58d96 0x180a454c5ad0c0d 0x22ae2e386038d82))))) (q (q (q (q (w 0x1e32454c8a90ca9 0x16543d548ad8b2a 0x1e444518794915f 0x22c63e0800e9147) (w 0x228c06980cb019e 0x227e44f82689147 0x3a459c7db001d 0x1e4400748b58f4e)) (q (w 0x22e6367857c916f 0x210243bc8770bf9 0x2406e4841873a 0x3406c40dd81be) (w 0xa2c1e840df8016 0x1b2c2fa48bb8512 0x22f641e85488beb 0x74c45fc5f50c21))) (q (q (w 0x230e0c682189183 0x74c2fdc5ad0bf5 0x1ad432348c58b96 0xdec464c5c9118f) (w 0x233636586429197 0x3a467c5a90b91 0x7ac3f448d18ef2 0x78a469c7a90ef6)) (q (w 0xffc15048d58256 0x2366466865a91af 0x172a46dc6c10d7d 0xe8c2aa45ad8b5a) (w 0x237610181dc8b97 0x17540cd85a10bdd 0x237e30f82928b43 0x169e08f85a70bb1)))) (q (q (q (w 0x15522ecc14d02f5 0x14c42aa48e18a5a 0x2396127822a91c7 0x8ac473c02b0451) (w 0x227644e826891d3 0xe62475c14f02e5 0x127a476c2870516 0x61c13948ef829e)) (q (w 0x17de30185f691e3 0x1272479c52d0a29 0x4ac0bc48f58856 0x23e6365863691ef) (w 0x1b0432848fb8cb6 0x16242c187b691fb 0x1dc40c3881c91ff 0x240e29685509203))) (q (q (w 0x24163f284750fc1 0x241e2ca858d0f6d 0x1552484c58d0f11 0x6cc0ed490b8382) (w 0x2432487c16d121b 0x133c22d490d8256 0x4ac0bd49118256 0x8dc11a873a9227)) (q (w 0x9a441986c8922b 0x246612189178afa 0x246e39b82350f3d 0x2476143828d08b9) (w 0x3a2ecc57f0bb1 0x100407b491f8ebe 0x248e0a681769243 0x13cc27882cb08fd)))))) (q (q (q (q (q (w 0x1e6405d8730924b 0x1b4e33286d2924f 0x24a62c8858d1035 0x772495c19d0451) (w 0x13d2496c08f0352 0x1a5a497c2c9059a 0x1b2c33e49318b56 0x24d60be81789267)) (q (w 0xfa350c6b50d41 0x20cc33e4937804e 0x2284133467d84ce 0x226434e48338ad2) (w 0x6c40dc822a8d3b 0x1ac646d86b09133 0x165a446c88d0431 0x42e788a18d72))) (q (q (w 0x14842a44939823e 0x1a7e360869e9277 0x1ec249ec61104d1 0x249fc81503d6) (w 0x1a522cbc5990b2e 0x147c283459991b6 0x85c2fb81d49283 0x218c2a545f78322)) (q (w 0x7ac38c486383a6 0x7ac3ad494383d2 0x16bc30449458eae 0x251e28f85688b5f) (w 0x12824a4c1ef0a91 0x152a4a5c02b005a 0x12d424e494d908a 0x16ae2d58616929f)))) (q (q (q (w 0x5da30bc51d0ae1 0x16ac34b4951829e 0x147411885748b57 0x255625a857092a7) (w 0x255e3d381eb0fad 0x235a4acc1910a11 0x256e1e888d787f6 0x257628184a30c2d)) (q (w 0xf4a4afc51d0ae9 0x1a64340496181aa 0x15dc0e0857092c7 0x259e12c857492cb) (w 0x19fa4b4c1910431 0xd941a9467f8d82 0x25b62d7821692d7 0x13d24b7c4a309dd))) (q (q (w 0xa2c1ec497182fa 0x1ae431e49738512 0x10fa4bac61f0c7b 0x1ae4317497788be) (w 0x25e612785748c5f 0x1eda4bdc4a50ad5 0xd241ec497d83de 0x260635a867092ff)) (q (w 0xe624c1c23d0e49 0xa824c2c0150032 0x213c31b498786ce 0x262623f84ee909f) (w 0x262e2a881bd0ab1 0x1ec24c6c22b0f19 0x121a4c7c7af0846 0x14742a8495d92ba))))) (q (q (q (q (w 0x11f42a8499188be 0x26560a8817a9327 0x78a4cbc9630915 0x6e413b49998266) (w 0x1af42b5499b84f2 0x228430f45b18b62 0x10b230fc2930002 0x24e2450c4cf099a)) (q (w 0x6ac0f1499d831e 0x26860be84f6933f 0x1ee24d1c3690ae1 0xad24d2c5870b2a) (w 0x227420d49a7858a 0x103414f840e913b 0x103e332869a881b 0x8ac4d4c1b903b9))) (q (q (w 0xd241c949ab8356 0x220e4208882935b 0xe4a4d7c36d0a25 0x1dc24d8c399058a) (w 0x168408f49b38aea 0x23d626588f48b43 0xf4a4dac84b0835 0x40a4dbc3d905fa)) (q (w 0x6ac28d49b98106 0x26f60cf81dc9377 0x15224dfc6c10b8d 0x147c428c57d10a2) (w 0x270e429841a9383 0x15f41dd88fd0d99 0x271e16a861e938b 0x86a4e4c42b0a25)))) (q (q (q (w 0xb417448ab9156 0x15524e5c3d307a2 0x90c13349cd8372 0x22f413349cf8b12) (w 0xc1c26048bd8b1e 0x123410a850893a3 0xeec2d8864e842b 0x193e25284868b63)) (q (w 0x15fc4e9c47509e9 0x275e46c841e93ab 0x41c13a49d986f6 0x19464df865093b7) (w 0x26fe06283bf106a 0x277619a832d0c3d 0x1a64368c6d10af9 0x13d2339c67313bf))) (q (q (w 0x152c0be89e188be 0xefa4f1c1f304d6 0x13ba4f2c2db017a 0x1a6432949d193a2) (w 0xb6c24683bb0d02 0x6dc0e082288d03 0x279e425841e8d33 0x232a4f4c0bb0205)) (q (w 0xefa4f5c9b90106 0x229c20d49ed87c2 0x199435149ef877a 0x126a351c6550a06) (w 0x103c33149f18972 0x27ce0c084de881f 0x27d6231832309b9 0x146a4f9c46d13e5))))))) (q (q (q (q (q (q (w 0x14524fbc513036e 0x14dc28949f98342 0x7424fec42b13f7 0x23ec18b487790ee) (w 0x17ec32548fb883e 0x6c428b45fb83a2 0x40a500c1bd13ff 0x281605e8a0390f2)) (q (w 0x1dc2503c8cf03a1 0x6c42aa4a09896a 0x2826504876a9417 0x106a506c58b0b06) (w 0x2822323c6471086 0x40a421c5910b0e 0x282c28b49e793ce 0x283e297839b1413))) (q (q (w 0x40a508c31f09b9 0x107a465c08b1196 0xc7c3b54a13863a 0x196c25a8a15883e) (w 0x1b241f086cb0ee2 0x105250bc57d1386 0xf6c4e14a198766 0x19ac214843e9437)) (q (w 0x287e12d8274943b 0x1b04510c6cd0af9 0x28962b38a238d7e 0x192a513c0fd0e3d) (w 0xdec369c57d0da6 0x20d2515c2ab1453 0xfcc4e14a2d90f2 0x28c612a871e945f)))) (q (q (q (w 0x28ce1f083e30ee2 0x15924d9c3e11366 0xf6c4d94a359446 0x28de12689da9367) (w 0x1b3635f86c10d99 0x285e2098a170ec5 0x106a314c6290525 0x1afe35f86c10cba)) (q (w 0x14cc3b883e11469 0x68428b46c18a3a 0x28ee3ab85371473 0x28a251ec25b13b5) (w 0xaac51d8a3f8116 0x210c3b38a170ec2 0x19cc21f484393fa 0x27f63b584610ce7))) (q (q (w 0x10fa50bc0970dfd 0x123c2c0486990d2 0x21a2520c5131477 0x192a434c461063e) (w 0x1b342b54a438cca 0x16bc36a46cd8afa 0x291e2be821d148b 0x273a524c20504f1)) (q (w 0x17f2525c6670c36 0x278c3ad45fd8c3a 0xe4400b8392949b 0x27ee28689fa949f) (w 0x210c4fd8a3b0a35 0x105a421c8431482 0x54a4fdc4dd081e 0x8a43ac4a3b844a))))) (q (q (q (q (w 0x29462c8876a9483 0xe42529c5870ee1 0x1b7252aca4f056e 0x28d252bc17d008a) (w 0x16142898a598a3a 0x6c42a94a5b8ee2 0x1dac4fd845f14bb 0x1a5e4ef869694bf)) (q (w 0x1dbc23089df89ba 0x143418f8a5f14c3 0x1d9c3b5858514b6 0x12dc251877107c2) (w 0x1d7c42182a10972 0x296c52c851694b7 0x1dac2c284a307c2 0xa8425c8771096e))) (q (q (w 0x28ea52cc75f1086 0x28ee28d84a10056 0x117c3678981087d 0x80c2a98a5b8afa) (w 0x264c1d58a3f0eae 0x1d843b585850a1a 0x145a286c4210ece 0x1dbc2868a638a62)) (q (w 0xaac51d842110d2 0xf5c2bf84130ec2 0x128c52c876307a2 0x1dac2c2830705fe) (w 0x12dc3b384b90ee2 0x210e3af88430542 0x27da51dc31f13f5 0x210e4218a598856)))) (q (q (q (w 0x1dac2c8850f14bd 0x14c42c0848f0a2a 0x1dac42184a3063e 0x143e453841c891f) (w 0x229e11882371481 0x123a520c2030dfd 0x123e25c877107c2 0xa841b083651325)) (q (w 0x123e421875f091e 0x297e2c8831f13bd 0x123c3b784610946 0x1602247c7670ed6) (w 0x123e2478a65898a 0x275e18f89d706ed 0x1d9c421832b0556 0x1dc42c3876b14cf))) (q (q (w 0xd1c15084b70972 0x1d8c1a487610ebe 0x40a247c843091e 0x217c2a54a698116) (w 0x14744c98a6094d7 0x1dc41f08a230aca 0x1d8c150831f0972 0x1d7c209834306fe)) (q (w 0x123c3b388430946 0x299a247c76b0b22 0x123c3b0876b0b22 0x189c32c86a8891f) (w 0xc84530c2930a52 0x1abc4fa84dd0a8a 0x299e23085910d26 0xdda536c461087d)))))) (q (q (q (q (q (w 0xcac1558a6f8da6 0x12dc15083430ec2 0x1d9c421875f091e 0x29ce103855494e3) (w 0x28342c4876f0eb6 0xa841b0836514e2 0x123c25a84b70ee2 0x772247c8430ebe)) (q (w 0x132c2c04a7180ce 0x128253bc48f14eb 0x117c51d4a7982a6 0x27e251dc38b08a6) (w 0x27342ba4a7b8a62 0xa841b0836314fb 0x1d5a53fc4b90a5a 0x188c1494a419482))) (q (q (w 0xd4414f84c28c47 0x14c428a806d1476 0x123c265842b0946 0xf841d98a770ed6) (w 0x1d7c4218a7f0ee2 0x2a060d885149477 0x6cc5134a8391c6 0x14c41f98515036a)) (q (w 0xa8c229845f13f6 0x10ac19584a313ae 0x29fc3b8848f0996 0xc2c18f875f1086) (w 0xd1c1e187610542 0x28ec3b183cd0692 0x1dac421875f14ee 0x13742cc856493af)))) (q (q (q (w 0x115400c82b48b33 0x12042294a2788a6 0xc7c22f84dc9477 0x190c3658693144e) (w 0x29dc1c5876106ee 0x210c19584a30ebe 0x275c51d82a30ed6 0x275e247842b0996)) (q (w 0x154253bc1c10455 0xb9c53c4a8588ea 0x2a26098845c950f 0x6945438003056a) (w 0x1454265842b0342 0xa841a3834306ca 0x210c3af89d7096e 0x294a247c48f0856))) (q (q (w 0x123c506876f14fe 0x105a247c8430ebe 0x275e1f0884390a6 0x28362b883db1085) (w 0x294e4eb87710a5a 0x29fe3b5831f091e 0x210a543c52d0ae1 0x2a361ed8a8b863e)) (q (w 0x2a3e3b182df07a2 0x1dac3af82a114fe 0x2a46100875a94ff 0x1b24365865b082d) (w 0x2a5650d8a869527 0x104c3b1831f14a5 0x294e3b5848f14fe 0x1daa53fc31f1525))))) (q (q (q (q (w 0x2a3c1f08a939516 0x16443b5875f0542 0x2a345434a8f8ed6 0x1dac2c88a8f0ee2) (w 0x196450e4a8d891e 0x44ee85a308c6 0x19d43218377066a 0x198c32d86650d96)) (q (w 0x287618f82ab082e 0x28e2547c5911515 0x28743b14a398a62 0x1dc454383db11ae) (w 0x2a66210843e952f 0x286254dc0c5077d 0x2a343b5859114a6 0xdec46c84169433))) (q (q (w 0x1dac2c88a3e91b3 0x298a54ec7670556 0x8dc5484a638356 0x1434090821b03b6) (w 0x19c41eb8445016e 0x187435a83db0c12 0x15f436a86cf14fe 0x2a743ab8a630eb2)) (q (w 0x127c21081450556 0x28643b182df0936 0x294c3b0875f0542 0x1d9c247876b0b22) (w 0x1d8454b8a8d0afe 0x1cf43ae859114a6 0x123c24184f90eca 0x1d7c15082ed0ece)))) (q (q (q (w 0x189c149450d8ed6 0x10fc32c82a70c13 0x144c08f84210bae 0x138c28e8525027a) (w 0x19d434d88470a96 0x12bc33186650d6e 0x11842c589fb082e 0xb7c1e84525863e)) (q (w 0x14941ed83e10ec6 0x1d9c3b2873d0eba 0x1dac3af82a105da 0x144a313c50d0ede) (w 0xaac33946718842 0x1dac3b784610b16 0x19ce4fb84210ece 0x196c20b83db0ae1))) (q (q (w 0x215c337851d0d96 0x1d9c230858b087e 0x185a337c76b063e 0x1abc20b884707b6) (w 0x213430bc58b0cb6 0x1dbc2c5848f063e 0x1dc43b3876b0a1a 0xf8429246278c4e)) (q (w 0x1dbc3b2873d0eba 0x185e30b87708d6f 0x15f2367c8450a89 0x185c36586c90b16) (w 0x1adc3b3876b063e 0x1dbc17684130ec6 0x1d8230bc7670ed6 0x143431386170ce6)))))))) (q (q (q (q (q (q (q (w 0x1436247875f0542 0x10fc222813b08e5 0x189e0d985728c2f 0x1b72339c52d0a2e) (w 0x161c4e146b7864a 0x28663b886c987c2 0x1d62529c48f0ce6 0x28c606280bd1462)) (q (w 0x119c19a832d138d 0x190c21f831706ee 0x199436586750c6e 0x163420b86630cb6) (w 0x1adc4c446438556 0xa842478a5314c7 0x294e28684c50ebe 0x161c35b8a5b09dd))) (q (q (w 0x160420987610556 0x126c21086730ee2 0xa4a339c4c505be 0x19cc531497592ea) (w 0x14342628a530ec6 0x1d9c247875f0542 0x1d7c1cd8a548a1b 0x1b2c31b88268ce7)) (q (w 0x105c50e865b05aa 0xd9c543877107c2 0x29444c982ab063e 0x1cf43ae84c50ed6) (w 0x123c24184f90eca 0x195216ac52f0ece 0xb542c046378cca 0xb5628686730ec2)))) (q (q (q (w 0x12544c9836707a1 0x29142be4655898a 0x1d8c32a85808ce7 0x1434297851305aa) (w 0x1956507850c85ab 0x19541d9841505a9 0x161c31387708cab 0x2762365c52f0a2e)) (q (w 0xe9437f8a0f8106 0xaac3b58993063e 0x19d44bb4a458ece 0x192c18c866509de) (w 0x1bfc041837b13b2 0x22c0e8464b874a 0x192c52d855094a3 0x104c3b082ab148a))) (q (q (w 0x15fc36586550ec6 0x14bc289842105aa 0xb562868767091e 0x2872325c8610ed5) (w 0x1daa32ac3e1095a 0x1b0432a86cb94ca 0x1cf43ae8a550ec2 0x120c27c875f0eca)) (q (w 0x14cc3b883690ece 0x192c3b346558a1a 0x1b0626289888c97 0x213e413884f108d) (w 0x13144c4831911f5 0x1d84155884f0ed6 0x1d8c1e882d314aa 0x1dbc247875f0caa))))) (q (q (q (q (w 0xda428e876705aa 0x27ea32ac50d06da 0xf84292884f895a 0xf4418f84610ec6) (w 0x1d7426284950ed6 0x1dbc2c087650e7a 0x1dc4289876705aa 0x195428683670ae2)) (q (w 0xaac4fe4495891e 0x10843b787670ec2 0x1d7c52a84c50a26 0x125624a865505aa) (w 0x15c232ac07906e1 0x12542c043fb87f6 0x27ee525841a892b 0x127424d802f05cd))) (q (q (w 0x2876339821893fb 0x29163b38a6d0ed5 0x1184292831f109d 0x25140f98a168a4b) (w 0x157c42b484f8eb6 0x215e155852510d2 0x1dac42b866f0ee1 0x16343b2873d0eba)) (q (w 0x1d9c15585130842 0xf842b887708cdf 0x1d74321885787b6 0x1d5a321c7650e7a) (w 0xc644ec81a10116 0x1d9c155866f1312 0x1d842bf876f0b1a 0x1dbc2c684950a2e)))) (q (q (q (w 0x143429b848f05aa 0x1d741f085248a6f 0x1dac3b387650e7a 0xa8c03d83948a4b) (w 0x19d42e68a450206 0x198c33386650c3a 0x28c41ed8367083a 0x14943b885730ae2)) (q (w 0x17362c6876b063e 0xc644eb8a0d0ee1 0x1dbc2c685cd1312 0x198e11882728b9b) (w 0x14944c4831913ad 0x10842e685330ee2 0x14dc209876313fa 0x1dbc2c684950afe))) (q (q (w 0x1d7c286829f05aa 0x93411542d5891e 0x289c22f8544892b 0x3a286c76f0ebe) (w 0x296416a452580ca 0x14de23a84ee85ab 0x76a2e6c1210881 0x1552337c1dd002a)) (q (w 0xa3421746758402 0xd461458350885f 0xd5215ac2870569 0xa2417343558516) (w 0xd4e145835285cf 0xba215bc287056d 0xa2417542e98512 0x219e144886685d7)))))) (q (q (q (q (q (w 0x25aa434c41312fd 0xa1c4d3496b8516 0x52e08b814a92ff 0x11ba423c58b108d) (w 0x10e4294446f886a 0x269e2ca841e8a53 0xb72156c27f0559 0x10d423842dd8502)) (q (w 0x11ce21a847288e3 0x149a295c4390a55 0x4640cd45278872 0x66608c81988337) (w 0x4920cbc119032d 0x10dc2594125822a 0x12c621b84b08967 0xcea19fc283067d))) (q (q (w 0xa0c19e433b8506 0x52608b8148867b 0x109a093c115024d 0x46c21244278236) (w 0x10a608d8428884b 0x22224a4c58d1291 0x9b448648898232 0x271e14089c6921b)) (q (w 0x277244ec5951139 0x162448c49dd8506 0x22162c788849233 0x22d1c5a30001) (w 0x166c00045a58b4a 0x16762ce80008b37 0x47a000c59f0001 0x174408f459f8b9e)))) (q (q (q (w 0x17462e9811e8b9f 0x47a2e9c5d5023d 0x1884149411f8bae 0xa4e31282928bab) (w 0x16e22bec6d50af9 0x19942dd45b98d6a 0x170e33285c28b77 0x19a22dec61d0b79)) (q (w 0x1ae42ed45d78d72 0x177e35c85de8bb7 0x166a30ec6bb0d11 0x1aec2e7459b8d76) (w 0x175635d85d48b9f 0x17422cec6ad0b39 0x1ab431145d18d5a 0x634880008c43))) (q (q (w 0xa4a2e9c6910ba5 0x196431942938d22 0x168e32c85a28c47 0x1702304c6590c11) (w 0x183c2f245c18c1e 0x17ce30785f28bcb 0x109a2d2c60f0b49 0xa142124427850a)) (q (w 0x10a61428428884b 0x1092213c433084d 0x10cc21444258866 0x183e146842c8853) (w 0x3a312c28d001d 0x9f400746338e8a 0x19963e1800e8cb3 0x3a334c4cd1329))))) (q (q (q (q (w 0x1f4c00746898f8e 0x1ab63e7800e8d23 0x3a35ac729001d 0x1f2c00746b98fae) (w 0x1b56373800e8d77 0x243a132c58904c9 0x161c4eb426d84da 0xf04080837c8e53)) (q (w 0x288445c88fd118e 0x1f0e30182188e8b 0x2882487c23504cd 0xb6c4e249d791fa) (w 0x285e18384f2941b 0x29161a8806d0a29 0x292e233846910b1 0x5522a7c54f04e5))) (q (q (w 0x21343084a538056 0x1a5e34b84e094b7 0x17c22d5c5ab09c1 0x1f0c2e345f18b46) (w 0x298e25d89888f87 0x146a4d7c363135d 0x160253fc51506ca 0x31c0a44a8d898e)) (q (w 0x2a5e26084ee9523 0x1dac32789630da1 0x2a442cb4a9d8ed2 0xbe430488df0bc6) (w 0xeec1e082a502be 0x18dc18b8487091a 0x1b4443a863912c6 0xb6c39e875d0eca)))) (q (q (q (w 0x2a7e12085a69523 0x2792550c2a50c3d 0xcac3384aa393ae 0x2a9e2108486954b) (w 0x782554c06706a1 0x16ac134412f825e 0x2aae0a085a68b57 0x21f2556ca5b04d5)) (q (w 0x20f42a5487d8656 0x13bc0be845f04d6 0x1694320483d89e6 0x2ac61028274955f) (w 0x634559c32b0a2d 0x8ac5298228956b 0x154c22481da94a7 0x274623a89d0956f))) (q (q (w 0x198a55cc24f0aed 0x129434b466383ca 0x2af6159891e9577 0x2dc55fc32b07a5) (w 0xacc1cc4ac186f2 0x271e19c89c69587 0x16c2562c61b04cd 0x99a2d8c4a505b6)) (q (w 0xdbc07c4ac794b6 0x28c405e85750e3e 0x1ec1cb436f816e 0x15c425184dc9463) (w 0x21fe0c6887e9593 0x140a565c231158d 0x182433c4acd8a3a 0x12c4304868c959f))))))) (q (q (q (q (q (q (w 0x173c33b846e8d1b 0x293c031891e95a3 0xf4c0168ad38726 0x95c13a4ad587a2) (w 0x12bc256885895af 0x2b6625284dc895b 0x15c256dc1b90ae9 0x29a45204add897e)) (q (w 0x79428e85549483 0x14742cc4adf8ad2 0x2b8e11b891695c3 0x12fa351c6a30775) (w 0xa842998857091e 0x1db44218ae58ebe 0x2a42573c76b063e 0xc7c39e876513ba))) (q (q (w 0x10ac265850c9523 0x19ac2138a910ed2 0x105c23583dd0c12 0x21d441d889b0a8a) (w 0x1d743b287611172 0x10ec18f876d0ede 0x175431582ac95d3 0x18ec2a2882708d6)) (q (w 0x2bae45c88751076 0x2baa576c5350ae1 0x1dac3ae876507ba 0x1dbc325843b05da) (w 0x2bbe3b182db06e6 0x1904156828f0679 0xefc02c85a50c5a 0x23e445288270776)))) (q (q (q (w 0xb6c57784170cb6 0x1dac18f873d0eba 0x192c21d876315ce 0x2af2147c3730ede) (w 0xd3424d8a3b05c6 0x123c16a842b0996 0x192c574828f0ed2 0xbb43b5876d0ede)) (q (w 0x1382147c76315ce 0x128c185830514ae 0x226c349841710ae 0x1dac18f8875109a) (w 0x295e17e849a8c5b 0x2b9c147851d0c59 0x1adc277428f8ec6 0x12ec1ed8aec8d6f))) (q (q (w 0xaa41bb4abd9386 0x175c1958609084e 0x10842cf8513023e 0x1d642458487028e) (w 0xf7c42b89b30946 0x1db439e875d0eca 0x10b421d846e8baf 0xcac2ea85130cee)) (q (w 0x105c1dd82bf0636 0xa841ab85330bae 0x226c2a28143157a 0x231c41d88fd0cfe) (w 0x22e4510887510a2 0x1d943af876905b6 0x134c3b687630eba 0x28cc0a9849c8baf))))) (q (q (q (q (w 0xf6c42b85770a16 0x271616989c482a7 0x1d9c4c483190c85 0x1dbc210842b0a16) (w 0x190e26282d5091e 0x126c17181531389 0x1314195864313fa 0x1d7c2eb848f05aa)) (q (w 0x1d843b687630ede 0xddc0638aa08baf 0x144c0c6832b0432 0x121c150842114fe) (w 0x128c25d87590462 0xd7c42b89b30aea 0x1d943af83db07be 0xb6c28e873d0eba))) (q (q (w 0x121c0af84b2818f 0x1084345848d1543 0xc7418d85130c42 0xeec20b832b065a) (w 0x23f433f889b018e 0x288443a85af118e 0x1d9416d857d1172 0x147426987710eba)) (q (w 0x255452b89fc818f 0x1da424784c50c86 0x1d842eb851d018e 0x1db43b887630ebe) (w 0x1adc2bf882a8baf 0x15dc12d884f128a 0xf6c0f284bb10ae 0x2a9a321c3e30e3e)))) (q (q (q (w 0xd0c42b85130946 0x1d7c32182a10a66 0x15fc42783928c87 0x1ade27b84ef0316) (w 0xa8421085330a25 0x1adc25184bb090e 0x105c19583190dba 0x151422f86430776)) (q (w 0x20ec47e867f1136 0x22e4510887510a2 0x215a321c2db0ebe 0x20ae25d86b78a6a) (w 0x1bfc34281f31589 0x108403c84870eb6 0xdc4251823104b6 0xd0c42b85750a26))) (q (q (w 0x1c7c41582a10a66 0xdc63af83db07c6 0x5f412c889d0eb5 0x15cc181823109e6) (w 0x251625d84c70ae2 0xc7418d89750679 0xeec1df841700b2 0x121c34186371136)) (q (w 0x190c3b64abd8946 0x142c171849a8c87 0x25520a9c85702a6 0x10ac28589890606) (w 0x271424d42e3898a 0xd0c150815305c6 0x123c16a84c50656 0x1dbc3af86430ed2)))))) (q (q (q (q (q (w 0xb6c1b841538eda 0xb8e1ed89550ed2 0x1da419582db0775 0x15fc26288fd14aa) (w 0x15c418189891442 0xb8c3af84bb128a 0x2af431346438ede 0x145c3b4842105b6)) (q (w 0xd5c1a182d50a26 0x147417186430542 0xa3c2eb837302a6 0x1dbc3ae87650ebe) (w 0x54e3b687710ec6 0xa3e1ed8a330aed 0xb6c1e080510b49 0x142402985a480a3))) (q (q (w 0x18a43358051084a 0xa941ef83dd0c12 0xddc1bc84170556 0x231c35088fd1136) (w 0xc7c45c8a2110ea 0x1cf43ae87650ed6 0x190e3b082e38666 0xa941ef80510c51)) (q (w 0x23f41bb83790776 0xb6c45c8a21118e 0x12d4150876906ae 0x1d743b2875f0976) (w 0xf6c4b249c58e7a 0x271619989c51467 0xddc1dd830f082d 0x21d446388fd1136)))) (q (q (q (w 0x271455ec8b91442 0x190e3b083330c86 0x86a156c2ad104d 0x47c3ac823102b6) (w 0x1d9428e89b30aea 0x140a4d9c3db0e7a 0xee421289b3076a 0x18ac33582ad05b6)) (q (w 0x11b423585d50c12 0x1d9426e84e108c2 0xc7c1ee83df0eba 0x22e4350857d0b5e) (w 0x213434988750c76 0x18ae2518964855b 0xf6c1b9876f055a 0xc5c18e861e9367))) (q (q (w 0x151422f84530546 0xdbc1e0833909f6 0xa842118767098e 0x1d9425184bb090e) (w 0x10c416d873d0eba 0x1da43af84f90906 0x18ec519836f896a 0x21d441d88fd0cfe)) (q (w 0xf6c3b788b91442 0x26cc3b583dd07be 0x50c23746438c86 0x271642889b38a8a) (w 0x190e3b886431385 0x1da416d8423090d 0x2af2519c4a3096a 0x190c0a94ac58666))))) (q (q (q (q (w 0x101c15041538ec6 0xcac5064643880a 0x14cc1a1865495cf 0x2ba62d3868e8cab) (w 0x1dac3b782e30559 0x2baa156c3db0c56 0x21343168a670a3a 0xb6c3b5875d0eca)) (q (w 0x1dbc251848f0ed2 0x23d2171c76d06e6 0xee43b4821b028a 0x15f457585af05b6) (w 0xf741ef875d0eca 0x1474118864b0876 0xa3c42b85770eb2 0xa7c1d4837305c6))) (q (q (w 0xf74156876d15ca 0x1dac54983db07be 0x268a156c7710ede 0x19c424342e386ce) (w 0xee616d8a210cfe 0x18dc41d867f06dd 0x21d445c8a210c76 0x121a1b7c76f12ca)) (q (w 0x1bfc21081f30cfa 0x175c3af88410a26 0x15d4118825b0eb6 0xa8416d853306c2) (w 0x128c24784bb0ed2 0x1db43b1876f0ebe 0xdbc3b686b70ee2 0xf7c1ee83e30e3e)))) (q (q (q (w 0x54c15689c307b6 0xf020a9c7710ec6 0x147c51a42ad842a 0x138c09e854686df) (w 0xe2c51d45d788da 0x18ae25285648717 0x2152316c89b083d 0x19c1aa464b863e)) (q (w 0x12c2338c3970722 0x1a2c258467d82ce 0x131c23b84528d17 0x117c4b746b7855e) (w 0x268e0db822a91eb 0x9da533c32b0779 0x293437f4ae58316 0xc6436e81050212))) (q (q (w 0x1adc2638153083e 0x12d451984310ece 0x1dc427c83b30ebe 0x25943b788751136) (w 0x1443b441538ee2 0x259439e875d096a 0xde41bb82a50c52 0x19fc0a987610666)) (q (w 0x290c31b861b1076 0x21d42be88b91442 0xf7c1ed875d0eca 0x1dc41f1871f07ba) (w 0x192c3b589c307c2 0x54e21586b680a3 0x28ce27982cb09e1 0x20fa526c153091d))))))))) (q (q (q (q (q (q (q (q (w 0x62c27a483f8996 0x159425d877095d7 0x1d7c1ab835b0542 0xc6c30f4aed8946) (w 0x21d444d841715df 0xcb655e832d066a 0x126a19ac83f0ed1 0x2bce2658af18856)) (q (w 0x15da57ac17d122d 0x192c3b54af784ba 0x2bee1a1851295f3 0x1adc1b882a106d2) (w 0x1da416d84870842 0x20ac3af84a3149a 0x19fc57b83e10ee2 0xf8c38f83db1442))) (q (q (w 0x1db43b783e10ee2 0xdc64e18af900a2 0x1512415c53315f5 0x14a44284a4d8a52) (w 0x41400f80b28a53 0x213c0f986ff0742 0x9ea427c1e50eb6 0x213c084818b04b6)) (q (w 0x1a9c36e852903ca 0x20ac15082b90526 0x1d7c25a84bb085a 0xf7c3b6875d0eca) (w 0x1dc41f1871f07ba 0xc644d0427b87c2 0x151422f841f04d2 0x8c412d851d0eb6)))) (q (q (q (w 0x226c13d857710ae 0x22e443a861b1076 0x1dbc57c83710afa 0x1dc41f1871f07b6) (w 0x9ee02889c307c2 0xdc61bb83b5104d 0x1d9c2138a910669 0x1d94304866b0eda)) (q (w 0x293422f82ab0eba 0xa8c15282930d4e 0x231c41d863b06e2 0x1d743b288b910ea) (w 0xcd61ee83e107be 0x182415c80c70a19 0x121c21084270cd6 0x128c25a876905b6))) (q (q (w 0xf741ef875d0eca 0x131c3b683e10ee2 0x1d8419a876b0ece 0x1dbc02889c304f6) (w 0x288433f88b91076 0xf8c38f83db15ee 0x1464e183e10ee2 0xed418b831d13b9)) (q (w 0x21d4463863b06ee 0x1d8402882ab1172 0xf7c39e876504f6 0x14d428a40519386) (w 0x9ee18e8aee818f 0x1cf43ae8765083e 0xed604186fe866b 0xd6443a889b0669))))) (q (q (q (q (w 0x231c1bb837b00aa 0xc5a19ac2ab1172 0x1d82286c2f505e2 0x50c2944335866a) (w 0x19dc3548a4d08de 0x22e441d85d50c12 0xc3c55384528a53 0xa841bb84770546)) (q (w 0x1d7c294835706b2 0x131c269875d0eca 0x19fc45c88c70ece 0x7c408f45299442) (w 0x1d6c134826b047e 0x1cf43b2817d0316 0x85c27e8488909f 0x9a40f8818302b6))) (q (q (w 0x94c12c87590eb6 0x152c28e85750462 0x213c27a845f0a8a 0x18242f4865707f2) (w 0x1d743b285d50c42 0x1b7426384d307b6 0xa8c22949a18aba 0xd64150837708ee)) (q (w 0x13e421889a106ae 0x12d425d87690a52 0x1d9c263875f0aba 0x231c2be85af0c36) (w 0x288433f88b91076 0x20fa294c3190946 0x11dc54b8a5910fa 0xcfa43ec4c70536)))) (q (q (q (w 0x26861bb837b00aa 0x123c3b48487061e 0x1d9c3b6842710fa 0x270243ec3190946) (w 0x18f443e851f1366 0x182446f86770cd6 0x14a43b883eb0baa 0x1d743b2831d0636)) (q (w 0x134c3b080510ede 0x22e441d88c7066a 0xcfa294ca210cfe 0xddc1bd8055155e) (w 0x123c23b883e90fb 0x226c294841e9367 0x121c3b4452990ea 0x2684151830f1366))) (q (q (w 0x237c335863d084e 0x1d743b2831d0c12 0x26ce3b684a30ece 0x2712548c2a510f9) (w 0x107a553c8b91076 0x237c31e89a10626 0x21d4548889b0eca 0x1d7439e88b9118e)) (q (w 0x2abc17a841e955f 0x2a9a557c8751136 0x284c2eac5d50cee 0x1dc41f78aa78a3e) (w 0x1d743b28aaf12ca 0x1d841ed80510ede 0x21d444d833509a6 0x2bdc3b843358a52)))))) (q (q (q (q (q (w 0xcd41f683eb0e3e 0x268219ac3db0a52 0xd1c16a452992ea 0x9da4bac75f0542) (w 0x5842b34aaf8212 0x182408f84af09c2 0x147c2eb854508d6 0x288446d88b91076)) (q (w 0x15d2257c6d11262 0x195c1fc45d784ba 0xcac28943f98c42 0xcd619a8af88c43) (w 0x1414281805b0675 0xd240a982d48caf 0x12dc16f849a95df 0x2bf6209858095f7))) (q (q (w 0x247a57fc4b512c9 0xf441ea834b01a2 0x1d945534b018826 0x134c43a889b0eba) (w 0x2541cc4aa78876 0x2b4c48f83b10566 0xa6c14f82e1019a 0x2bbc4e583d107a6)) (q (w 0x1d7c553876d0692 0xcd420983db0ede 0xfac1f780510ec6 0x9a2553c3f30e3e) (w 0x47c120856702ca 0x2c0e0c5827895df 0x1b74577875b0212 0xfcc38f873d0eca)))) (q (q (q (w 0xb7418b4aef83ca 0x119c3048aee960b 0x270428f854508d2 0x15f430d875d0eca) (w 0x288446d88b91076 0x102577c3eb07de 0x4144208b078602 0xe6403e80130dfe)) (q (w 0x18a4081807b0b4a 0x1d943af8319063a 0xfac1f7873d0eba 0x1b7420f83f30e3e) (w 0xb4066891f15a6 0xd241e883d3016e 0xfcc38f841307b6 0x1754577876a9613))) (q (q (w 0x1d743b2831d063e 0x175628f83eb07de 0x1dbc5538aef0ecd 0x21d444d8b090eda) (w 0x1d8c19a857d10da 0x12bc3b54aa780a2 0x2c243b685d5154e 0x1d743b283ef07d6)) (q (w 0x1443b1876f0e7a 0x226c2be886d066a 0xc4420f44af90ea 0x1adc3b38423090e) (w 0x10c44e583410542 0x128c25a84bb0ed2 0x104c1ed875f12ca 0x226c510867f066a))))) (q (q (q (q (w 0x1d8c257877110ea 0x107a2eac4f900a2 0x175450a4aa7863e 0x223a2eac8751136) (w 0x213c27b488f898a 0x117c44789cb0976 0xfe430486a9149a 0xf6c3ae87650ebe)) (q (w 0x10227bc7710ec6 0xe641d88013020a 0x272c03d829b0602 0x117c48f888f0206) (w 0xd7c38f8545019a 0x1b7427b835707da 0xc7418f831b0ed6 0x2dc3b7875f0632))) (q (q (w 0xf4c1e8802d15a6 0xd24209877107b6 0x175420f87630eda 0x21b441d889b095e) (w 0x15f445c88750c36 0x2b0a028c051066a 0xbc424343018136 0xd2456a42f185f2)) (q (w 0x1444e143358826 0x12be16f897480a3 0xe4227bc3090081 0x147c31545d5855e) (w 0x2b0e0688868909f 0x2bc4247829b0985 0xb1c22a4ad38996 0x93c1164ad588ba)))) (q (q (q (w 0x2c2e069822a95df 0x27f2586c2351139 0x2c3e2158af105fa 0x2c4611781b30459) (w 0x223a2fcc5f90205 0x742589c2c9059a 0x142c2b94b15831a 0x2c5e067822c8a17)) (q (w 0xd4a285c50b13f9 0xdda58cc3d500d6 0xcac1bb4b1b8556 0x131c23b8a96963b) (w 0xba41ea4b1f8536 0xd4c004806b1643 0x6ac0ed4b239396 0x2c9e23b888e964b))) (q (q (w 0x254e428895304cd 0x2ca620083fd0541 0x2cae2e885e10295 0x223a596c53b12a9) (w 0xc6418f876b08f6 0x11c65678470965f 0x4c2567c55f090d 0x12ec2b84b318032)) (q (w 0xcac169895c9667 0x114a4aec3d307aa 0x782598c4551662 0x2cde0f18b358362) (w 0xc7c3b584c713a1 0x79413549d18632 0xcdc044837c9673 0xc5c197827a9677))))))) (q (q (q (q (q (q (w 0x9ee1558b3b06ee 0x2cf61cf839b0541 0x105a59fc4751315 0x2cfc57c4b4187d6) (w 0xb145134b4380a2 0x186c59c4b4588a6 0x62c33385530eb6 0x219c194841f06d2)) (q (w 0x13bc0be83190592 0x14416f849109e2 0xe9c1d282a08653 0x154c0db81dc9673) (w 0x1bfc3ab8203168f 0x2d2603d80830116 0x2d2e1eb80b713cd 0x1d6c5a6c2070aa5))) (q (q (w 0x197c28189a70a3a 0xde432288c70d3e 0x1d845a48b4b0656 0x191623a876d0826) (w 0x79445381b70aa5 0x186c3ad826b04d2 0x15f40be818b0926 0xc644ea84ef0dba)) (q (w 0x2d1421083290c8a 0x1443b8875f08ea 0x2d0c57c84130996 0x1b2a194c76314ea) (w 0x82c13c46458c96 0x1d94188827a8d97 0x104c3b0873d0eba 0xfbc20e46dd8ec6)))) (q (q (q (w 0x1b742ce8631160a 0x2cec241873d0eba 0x1d8c20987610556 0x231c31c889b0c8a) (w 0x1d9c45c86d110ea 0xca63b8876d0652 0x18c61b38303105d 0xf42194ca1b0651)) (q (w 0x14ec2a846459632 0x2be2417c45f0dbb 0x1562453c051165a 0x229c19449d58416) (w 0x8dc13343299436 0x11c60a08470914f 0xd2c58cc0cd07a5 0x104c58082e1123e))) (q (q (w 0x1dc44e183f30e3e 0x10c423a84530566 0x2c0602884c70ebe 0x2cf25a4c23704d1) (w 0x131c23a8b451602 0x1d7c2188b4300a2 0x1d942d34b0195f2 0x148c2b24b438e7a)) (q (w 0x11945a1862907d6 0x122426e84e102b6 0xc7c25282d713ea 0x1d743b2876b153a) (w 0x213435e86930846 0xb5e3b48a210cfe 0xaac1878acf0cad 0x237c33c863d0c2e))))) (q (q (q (q (w 0xc7418d83eb0c12 0x196c211841f1386 0x22e43508981109a 0xb5c2698a210cfe) (w 0x1d943b88b010ece 0x1db402885410eba 0xb5e19487690ec6 0x9ea32bc53b1509)) (q (w 0x290213dca430c76 0xb4c1eb80b71372 0x1474281832b04f6 0x10fc22f85590aa2) (w 0x1cf43ae87650556 0x264421f427b8b5a 0xe5c19582a30a06 0x2dc501807b0726))) (q (q (w 0x9ec3b0841312ba 0x1a844c0887500a2 0x108c510867f1172 0x9ee02886570ece) (w 0x1374251853b0ae1 0x1444c5831f08be 0xb5c13d876b0d26 0x1da4426876d0ec6)) (q (w 0x219c277427b8652 0x2cf41cd83d10976 0x114c5a283810826 0x15da433c4c708ea) (w 0x1534564499184b6 0x7f42a94a4188be 0x219c57c4ac98a76 0x1772433c0510ebe)))) (q (q (q (w 0x28fc09d81250b46 0xaac21f84451676 0x290c211873d0eba 0x16941ac86288277) (w 0x270c03e8503063a 0x15c4501851d083e 0x196c39e875d0eca 0x2b3e45c86a1109a)) (q (w 0x2dc56784bb1429 0xe8c4ae82ed0dfe 0x4ec3b08413167a 0x196c4c086a10cfe) (w 0x213443a88b91442 0x9ec43387670846 0x1d8c3b6805105ae 0xca43b4875f0862))) (q (q (w 0xb7c4f8413b9436 0x14ec129857484f7 0xca626c856a85af 0x2cec58285a50c69) (w 0x177c0a448678556 0x140a4f8c59f12bb 0x114a567c8b90d42 0x6a40f14af988be)) (q (w 0x2cee0fe85549603 0x8aa5a1c32b0729 0x280a5a5c251033a 0x1b2409d4b4f816e) (w 0x1425a9c77116a3 0x14ec2eb46578cae 0x2d561ed83e30e3e 0x2d4c32b876b1516)))))) (q (q (q (q (q (w 0x14232bc0510276 0x2d5609d8b5316aa 0x2b163b68ac50275 0x126c4fe82fd1659) (w 0x2d5e3af84b5098a 0x20be251882f09b9 0x19c25acc53b00a1 0xa6c16389fd0afe)) (q (w 0x2d4a338c42f08fa 0xa7433849fd96b2 0x20bc4fe85511326 0x1d845ab876b063e) (w 0x21343498b55158a 0x1d7c5a98657085e 0x195e09d83b300a2 0xc7c25284fb0b31))) (q (q (w 0x283416d876b153a 0x1da43b6813b07c2 0xa9c254861e89f7 0x1d9c211843f090e) (w 0x260433f84fb08ea 0x22e451083310672 0x1cf43ae8765141a 0x1da416d876d00a2)) (q (w 0x13ee22f813b07c2 0x1dc427d898b00a1 0x2bdc38f45998cae 0x128c54583db07c6) (w 0x11d43b5831f09ba 0x1a4c22f859900a2 0x1692338c13b109a 0x18a43ac82ad0672)))) (q (q (q (w 0x1d941ef83dd051e 0x121c251873d0eba 0x178c0628148851f 0x28341df83390b46) (w 0x121c153815f051e 0x1d9c211843f091a 0x2604350867f0ce2 0x21d445c8a210c6e)) (q (w 0xb6c3b6873d0eba 0x166409d86570ed2 0x1b742cc42ad88be 0x271a156c2ad00a2) (w 0x9742bd43318662 0xf6c1f184a30e3e 0x1a4c18f8a8b09ba 0x153423a884d0ed6))) (q (q (w 0x1dc4156813b08be 0x2cb22ccc05116a2 0x192c3b5888f0c62 0x166415680510ebe) (w 0x1daa32bcb510ee2 0x19c618c831f111e 0x2d443b88ac900a1 0x131c50a46dd8b32)) (q (w 0x213432d86dd1662 0x16643af8a750862 0x2d141c284528dbb 0x1b742bf86570862) (w 0x1666156875f0b32 0x2cf425c88570835 0x4ec426865b0ebe 0xab45a887710a9a))))) (q (q (q (q (w 0xccc58d42ad80a2 0xa9c147841a8caf 0xb6c2118771087e 0x117c156876909f6) (w 0x260431b884d0cb6 0x288433f88b90d42 0x21d452186570ec2 0x1db409d85990ece)) (q (w 0x1dc4338841e855b 0xab4426865b16a2 0xb6c153828e855b 0xc7414744fb8846) (w 0x1dc44e184fb062e 0x1da416d842316a2 0x18dc350867f055a 0x21d445c8a210c76))) (q (q (w 0x1db409d85990ece 0xa3e35088b88277 0xb145a2838105a9 0x1d7c41f842b0996) (w 0xb541638390855b 0x13ee2988b3a8703 0xe061a484130701 0x12be23c84af15a5)) (q (w 0x2a1a2ccc34f0a35 0x132c23c848f161e 0x235c54346578ebe 0x1b763af848f0ce3) (w 0x1c7a3acc2c9163d 0xf6c1f1857504ba 0x12ec26885808e3f 0x204081482f90ae)))) (q (q (q (w 0xc1c17f83d090af 0x271e1ff8a869317 0x4ba4fec07b0731 0x262c59e412f8126) (w 0x1a6a50ac3490826 0x1dac18f8a410c5a 0x12945704a4188ea 0x11d4223876b0a26)) (q (w 0x117c1638a5513a2 0xf6c3b887690ebe 0x6ac11549d18722 0x2b161bf8a64953b) (w 0x1d9416a82b90659 0xcac09d873d0eba 0x2c244e142b9957a 0x213443a865b0b5a))) (q (q (w 0xcb609d86c90ec6 0x188c3b5831f1609 0x10a424d866b098a 0x18e442d843f0842) (w 0x1d9c15583770c92 0xcac17682df15e6 0x120c16a848f12ea 0x2b62247c76309f2)) (q (w 0x2c742894623863e 0x2af63b3842d0556 0x290c311876b08ea 0x1da442688750d26) (w 0x117c166854d091e 0x4ec36480510ebe 0x21f2247c32d0ec2 0x21d45458a4307d6)))))))) (q (q (q (q (q (q (q (w 0xe9c1da4ad38556 0xddc1bd832b05aa 0x2b660d28516876b 0x1b4c1da4ae18a62) (w 0x14415687670556 0x123c19687610276 0xfbc5488470876b 0x2b4c5458b4109c2)) (q (w 0x196c18f84a50c46 0x21d4521884d0d26 0xc3c576837688e3 0x128c4d9848707d6) (w 0x107c18c831b09de 0x131c3ac8b450842 0x1d8427c875f0ece 0x21f2369c7690ee2))) (q (q (w 0xfac29449b39682 0x26cc18e831b1386 0x11c43b586d30556 0x196c35e8a430cfe) (w 0x1da442688751442 0xcb43b0848f076a 0x1d743b287710d92 0x4ec27c85410e7a)) (q (w 0x12e454a432d80a2 0xcb4028875f167a 0x216c21f43b58276 0xddc28a86490842) (w 0xd841a882ab00da 0x195c16a87670656 0x1d84296845f059a 0x18ec521837085ab)))) (q (q (q (w 0x1d9c15588750572 0xcb41d982d5055a 0xed43b0813b00a2 0xf6c4aa876a85ab) (w 0x14429682b905aa 0xed43b0813b065a 0x18d41488b048573 0x23e446685a510fa)) (q (w 0x105c46c865b00fe 0xa461ed8ada80ff 0xab43b382ab00fe 0xb3459786ff0aa6) (w 0xae43b186dd074e 0x1d7424183b50ec2 0x14429684f90e7a 0x2a2a03fc13b065a))) (q (q (w 0x14b423a876b0e3e 0xab609d832d00a2 0x14b454589450ed5 0x1c7c09d832d00a2) (w 0x4ec19680510a5a 0xdfc4178a0c8573 0xae421685130656 0x144296875f167a)) (q (w 0x1fc3b4813b065a 0x131c4b783b88573 0x2a2c19583190ed6 0x1442968a0d082e) (w 0x213432d813b065a 0x1c7c156807f0ed2 0x4ec19680510a5a 0x290c15c8761157a))))) (q (q (q (q (w 0x144296875f10ea 0xab603f813b065a 0xae659e8a15138d 0x290416ac1b90aa5) (w 0x14b44e183db0aea 0xdc6028813b065a 0xaac289832b14dd 0x1d841b88767085a)) (q (w 0x1fc15687630572 0x4ec3af832d0a5a 0x1884506407f80a2 0xcb62988550855b) (w 0xd2419a838113a1 0x28643b1832d0826 0xdc6028813b00fe 0x25d41558a9915f5))) (q (q (w 0x11d423d84c50ece 0x144549838188be 0x260409d8a190ec6 0xdc61b887611172) (w 0x4ec03f8a8300a1 0x11d41dac42d0a62 0xdc43b486230ed6 0x4ec028875f08be)) (q (w 0xcb442686930ee2 0xdc603f80510276 0x1da42578ad30ecd 0x1cf43ae84d30c46) (w 0x2134349877109f2 0xdc41ed83350ec2 0x4ec50c876300a2 0xed21dcc45f00fe)))) (q (q (q (w 0x11d445c89810702 0xdc41ed83350ec2 0x4ec03f8a190ec6 0x1d7c02883b90ed6) (w 0xdc60b085a6866b 0x14403f83350659 0x954205432d8276 0xcd62968a870ae6)) (q (w 0x270a1c0c1b90ae5 0xcb429685550522 0x146028813b00fe 0xa8203fca450a25) (w 0x173c2f4413b896e 0x14e415042918306 0xed60db8a76865b 0x106a1dccb2907a9))) (q (q (w 0xa74205442d908a 0x5fc0c085a688e3 0x11a40918440891f 0x117c0be84de895f) (w 0x42413a452984e6 0x182435485268bd3 0x195e17e89868c43 0x20d2369c24f1561)) (q (w 0x2641c946dd90da 0x14bc28946ff869a 0x1cf617f84ee8e3f 0x12d458982e30541) (w 0xa6c14f83a885c7 0x1d9604588348753 0x145a39ec73d152d 0x11e42a84767834e)))))) (q (q (q (q (q (w 0x20be30486a88ed3 0xd52422c34f1631 0x1abc2a2487d86c2 0x1b3e367841e91b3) (w 0x21524a2c4bb12c9 0x136c135496f8632 0x20ec308841f0a96 0x21d445c884d1136)) (q (w 0x25d620784e289b7 0xdda4d9c33306f1 0x118427149c78666 0x2856443822a93a3) (w 0x155250cc8a90435 0x14ec2ba4a418a76 0x15ca537c259148b 0x15341508259060e))) (q (q (w 0x29de1b3875f059a 0x29dc277856d1699 0x1dbc2ca875b14de 0x1dc42c8876b0b1a) (w 0x12ec196456d8b0e 0x11ec12c85770aea 0x14ec2ad432d8ebe 0x14ec2b94a6f840e)) (q (w 0x9ca541c25914ef 0x96454184eb040e 0x16543ad856d14de 0x16443b5858d0ede) (w 0x15da2b6c5870ee2 0xda42a94a6f84b2 0x29bc25d82a1040e 0x1d7c1648631065a)))) (q (q (q (w 0x16343b785950eb6 0x161c3b885910ed6 0xdb41504a6f8ada 0xcb412c83030ae6) (w 0xcb63af82cb09d2 0x81c2ad856f04e5 0x29bc1968a8309da 0x1dbc2ca875b0ada)) (q (w 0x1dc42c8876b0b1a 0x153c2b9432d8b0e 0x139627284e704b2 0x1394103853b0aa5) (w 0x1dbc3b58771065a 0x16342c885870eb6 0x14d42ba432d8b2a 0x13a629a857289cb))) (q (q (w 0x15c2028c32d00a1 0xcb625d84ef0a9a 0x1dba2a7c5a30d51 0x2fc1de456d8b1a) (w 0x54033800e8adf 0x1e2c12a87208d53 0x8b23afc3e107c6 0xfcc4fd4771829a)) (q (w 0x29be0f9878893f7 0x992541c42b0941 0x8f42b5426594b6 0x2a4e0a281769523) (w 0x16cc0384a958436 0x11ac23684ac80e3 0x16ce06085a4895b 0x24f254bc3e31619))))) (q (q (q (q (w 0x8b249ec84d046a 0x108457c4a9981a6 0xda41b08512957b 0x2bb612a857695a7) (w 0x5da57bc44902f1 0x53c1164af98312 0x13b627681769613 0xd42589c42b15a5)) (q (w 0x6cc2ba4b1986c2 0x2c7e22384ee963b 0x5e2596c15702f5 0xd845544b2f8312) (w 0x2cee0d282289553 0x128424e82ff05cd 0xeb414e83ae9683 0xebe4178a4c875b))) (q (q (w 0x8aa417c2571561 0x32c07c4a4d835e 0x2d462ca8874969b 0x3fa03ac0751699) (w 0x2bc202ec0fb00ba 0xb341504af18986 0x132c5898b45169b 0x14c428a4b138856)) (q (w 0x2a943274b53834a 0x8b40348228954b 0x2d5e183898896ab 0x9aa5acc1d7045d) (w 0x12ac2b348c19182 0xe4c16282b696b7 0x2d7e1a58b5d8732 0x27da5b0c3490a35)))) (q (q (q (w 0x5345884b638692 0x2d9e264817696cb 0x1e4a5b4c12b03c1 0x2dae11882370456) (w 0x2302089c1870225 0x100c39548c183d2 0x2dbe15782a096db 0x15d42b983070815)) (q (w 0x2dce22f844096e3 0x15ca5bac191039d 0x10cc49c4b77836e 0xb1c1cb4b79850a) (w 0x5c22e4b7b859a 0x1ac6358856696fb 0x4ea4f0c31913c1 0x25dc2a84b7f925e))) (q (q (w 0x2e06252856692ef 0x13ba5c1c4230a09 0x2d342a94b8588f6 0x12e43134b4d8362) (w 0x189c1458b4c8c4f 0x2b4c29685150a26 0x189e29685151416 0x2e1e24e82ff0941)) (q (w 0x11f25c4c14f00a1 0x22c1bc4b8b859a 0x2e3e2668050971b 0x2e2c52e4b918b02) (w 0x2ec39a4a5d8a2a 0x2e5652f8b938f3a 0x29a25cbc3f30835 0x297c4828b8d1192))))))) (q (q (q (q (q (q (w 0x1e125ccc45f172a 0x6d407e8b9914be 0xc2c22f81b3034a 0x2bcc5788b450946) (w 0x1fc1e583cd0786 0x10ec53a84cb06fe 0x144c195828b0c4e 0x297652e8ad30a2a)) (q (w 0xdfc03f8afb1699 0x2b4c52e8a65098a 0x282c28a85130516 0x16445084a0b8a2a) (w 0x2e1c261849c9423 0x8dc4b6857c8987 0x5242d185e292db 0x1bd40c287b494bb))) (q (q (w 0xf1c1b1835495e3 0x2d36094817a95e7 0x1452358c6b10a8d 0x13340bb4b99837a) (w 0x5ce26481729737 0x13c427a83050981 0x2e7e2648178973b 0xad25d0c42d0a91)) (q (w 0x10ac22e42b595aa 0x1ebc15587a89747 0x2e9e0dc8228974b 0x11025d4c06b0a2d) (w 0xd8c1a84bab9062 0x2e9e0d88ba6975b 0x2ebe1f083e30e75 0x1c8a5d8c8a10a29)))) (q (q (q (w 0x19b42134bb387c6 0xb6c18b4bb58b4e 0x2ee61a68b5c976f 0x2eee1ec89b705d1) (w 0x2d025dec12903c5 0x132c22d4b41899a 0x1cb41f987f8977f 0x147c37a4baf975e)) (q (w 0x14b42b94bc18df2 0x191e32389b29787 0x9d25e2c4230f01 0xc1c25f4bc78496) (w 0x15d42b9814f1793 0x2f360de8ba71797 0x5ea5e7c2530451 0x53c5a04bd1825a))) (q (q (w 0x21be266886e9683 0x2aca5e9c14f0941 0x2ea45264ab38a3a 0x15cc5e485749753) (w 0x92c5e682749793 0xf1e1e38bac979b 0x2f561c98a4f0139 0x5e25ebc12d02f1)) (q (w 0x14942bf8bd9802a 0x102a5edc1e103b6 0xdb4321830311ae 0x2f7e5c5855497bb) (w 0x16545564be18aa6 0x2f96155861697c7 0x8aa5f3c16903b5 0x6dc0e086990056))))) (q (q (q (q (w 0x2fae18f841c97d3 0x2b25f6c46109bd 0x95454c4bef803e 0x2fce127827297e3) (w 0x2f762b98bdd0aed 0x2fd623a84c709e1 0x15ca5fbc02d01b1 0x270a5fcc53b04a6)) (q (w 0x12d42b94bfb8b2a 0x14ec16a857497fb 0x2ffe16d83be85ab 0xf4a600c3270541) (w 0x12944ef4c0381a6 0x68450549df8b0a 0x11dc1504a0b8a2a 0xf6c2bb4c05896e))) (q (q (w 0x161c2c68822980f 0x302e10081da9813 0x30362ca81e91559 0x2176211885d0da1) (w 0x9b613a826d0b01 0x76a607c2db102d 0x133c4894c11836e 0x304e34984dc9227)) (q (w 0x160234ec69d0acd 0x5b41394c15899e 0xb1c52a416d8b02 0x5140b84c178722) (w 0x306e26685809833 0x2dfa60ec15102ed 0x15645ce855306d2 0xe44163855896ff)))) (q (q (q (w 0x82c1268274983f 0x308e18f87849843 0xa82612c0770169 0x8d444f453f8a7e) (w 0x2ce41048c24913f 0x10c61468430984f 0x1aa2450c28d1141 0xe0c55446a98516)) (q (w 0x2aa60358af28707 0x2bea412c4131049 0x13344774af3898a 0x14de263853691df) (w 0x195a417c107105d 0x41c61046578512 0xfee29983fa95f7 0x1d25a4c5891691))) (q (q (w 0x160c4a3407584a2 0x25ee2c2897a928f 0x19525dec09b1779 0x46c5bc439d873a) (w 0x2de62c88bea8cab 0x99a5f5c4cd1839 0xe7c60f4c1d8b2a 0x220e0038882983f)) (q (w 0x18824e5c8bb1395 0x164431146218872 0x297608b8a5c8c47 0x2702430c58b10c1) (w 0x162441949c18b06 0x12b621a84ac9067 0x1b3a525c4351495 0x22ec59146cf8b1a)))))) (q (q (q (q (q (w 0x20f62c7883c9647 0xb9a4f1c58f13c5 0xb9e24d849d005e 0xe724fac59113e9) (w 0x6bc5d4439d880a 0x213e2c5884e835f 0x2b8a587c4cb161d 0x16244b64ae38b12)) (q (w 0x142e145850a92db 0x3625d4c129166d 0x20ca610c003000a 0xf6c1e948338486) (w 0x30ae54984889853 0x4d2616c4230881 0x9ca225c0190896 0x30c60fc8c2f84b2))) (q (q (w 0x1302619c1f904e5 0x13242c044c18536 0x30de0ab8176986b 0x203a61cc12102f1) (w 0xadc1cb4c3b8556 0x13240958924987b 0x1306260847e987f 0x310632e88db12f5)) (q (w 0x146a621c12b17c1 0x310c0f04c4580d6 0x115456a8480988f 0x117c151891095ab) (w 0x173c2ff81f69893 0x203c230882283ef 0x312e23a85528bff 0x76a626c07701fd)))) (q (q (q (w 0x313e0d085311886 0x31464058461103d 0x314e40384611029 0xf0215ac2b508b9) (w 0x147c3f54c5585b6 0xb6c2464c578fce 0x316e1f087b898b3 0x152a62ec4c912a1)) (q (w 0x18c06d442d885a 0x3186031822a98bf 0x2e62631c09703b9 0xccc2814b998356) (w 0x916122811e8a07 0x319640e851f1031 0x319e39c83e90fed 0x27c2634c16904e5))) (q (q (w 0x1832635c11702ba 0x147c3c4460d8ba6 0x8b401680da98db 0x11842a34c6f96aa) (w 0x2e6e0a78b9a98e3 0x293a639c3490a25 0x2e42d24c758692 0x31066208b7898ef)) (q (w 0x31ca63cc0d307a9 0x132457c4c7b8a3a 0x31f60d5822895f3 0x77263fc063045d) (w 0x32060d58b25002a 0x261a641c48f0c51 0xe4c1cc88ed058a 0x6341188228990b))))) (q (q (w 0xacc22d4c878ace 0x31ba644c60f1142 0xb242ac43c98792 0x18c0ee42cb8596) (w 0x1282637c1a9044e 0x13045ce4c8b899a 0x323616983d88983 0x76a647c09903b9)) (q (w 0xcac6144c918256 0x251e51189469853 0x2acc2b44c938b06 0x18dc35e8ab3877a) (w 0x218a64ac875109a 0x742431c1ef010a 0x1a742824c978322 0x1a762c482370322))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(8,109962371203209),(40,174),(46,8117414157133615882380),(56,1747442836518903826),(58,990894733097410707),(63,9003105606939157643476),(99,139104530219186),(110,119859250954395),(111,107214867234971),(137,72844311567401956903420048),(143,1819509227992186914),(146,161631833489447),(147,161635054714919),(151,1040432681274515591),(157,8892398125846535667906),(164,163831125213227),(165,163834346438699),(169,8966203116541158547657),(182,8191223666821565898919),(185,1085464278964977830),(203,1378133375436873746),(204,1378164161762451474),(205,1378164162030886930),(215,1099011912359174291),(251,247607352773361932021327478808),(266,7505387856700126030729720984199195),(290,122106119917489474559557661),(306,4722929468561154310192),(310,67102504260587319712932000),(317,9335124487216131956941),(327,3039360),(328,4132521059414664609826),(329,14794739153262386675778),(342,73753441131996094210474075),(346,8781690634858845749382),(347,126457260597382),(348,76473745663669123195527362),(357,136903225057464),(362,139104932921564),(363,139104932823227),(366,1486246157188956235),(369,9335137998014409965762),(371,8781713157805590659276),(372,128656552321162),(373,128657491845258),(376,1630361895557636173),(384,8523395679382683443335),(404,940873120095311652825176965169),(406,626472924403076050965243756749),(408,34760307072608531540148258),(410,626472924476854018960980017339),(413,12470404365078758055954),(414,12470512451469814947858),(415,12470512453668838203410),(424,981902380739747986),(425,1089988771796639890),(426,1089990970819895442),(439,4722929499351238410332),(440,15089887045795543580706),(448,139104597409977),(449,119861331779735),(453,5030631864864080928439485368787144),(462,9335146994218279608473),(468,136354006221005),(470,136354006220952),(471,511805950012342414503419297276739015213122),(474,16443203738),(476,67103463572353292891824282),(483,995413179554291858),(484,66800641758581733673107611),(508,2515266406971510306941989988876316),(509,1139544312226996437),(518,138553297944732),(519,3023201),(530,194620672491619),(531,194621209362531),(532,194621209395299),(534,576527279736979512),(535,16242229475),(536,16242262243),(549,128106460790951),(567,13282160193960348811304),(568,995415378108162204),(569,13282196226605859799080),(583,15089945614032249954338),(586,869297544366366874),(598,309521583996843522005056110626),(599,13208413748962376736809),(600,13429734148749316948012),(601,13429788193594314162220),(608,623996742093050396105141698736),(609,9298240007917839073450),(621,576527280340738104),(626,139104530170044),(628,139104530301116),(630,8892402630545473134762),(635,8154397742012795330696),(637,136905506881719),(641,13651113095330339184727),(645,5132051340522759500811255714250940),(646,183624683593798),(647,190773858107472),(658,873796744135131270),(659,1675405039932162132),(660,911194295964322424820675256428),(661,1675407239156768852),(667,1121528814205984976),(671,1139545409590984898),(679,205063348043794),(694,16644423809),(695,12765561280206010277917),(702,3539072),(715,213859441066002),(716,1094498968963268755),(717,216058464321554),(718,218257487577106),(719,1747451633954258978),(720,282280554242609088729612304402),(721,222655534088210),(722,224854557343762),(723,1842027226129039394),(724,3449143),(725,38689795678261536532955184),(726,3514655),(727,3547451),(728,316950433158366403938015133756),(729,1842008535437951003),(732,3449113),(733,3514649),(734,3547417),(736,3350811),(737,3514653),(738,3383583),(741,1121530462063755417),(742,1612380482799722594),(743,1769969632091111458),(744,1787984030600593442),(745,1805998429110075426),(746,8523395679932775022793),(747,139104597278877),(748,1004405532986228875),(749,3186983),(751,3186987),(754,3350827),(756,869298094524833937),(758,3186995),(760,168779464327186),(761,3350835),(762,3383607),(763,34758831188952051322503190),(764,576511335207223318),(765,1544765462205054998),(766,3547447),(767,9298276032309361516649),(768,3383611),(769,3416379),(772,14942313105852063088706),(774,1427696060410953762),(775,15705358563),(779,7302553858654636807934968194465862),(781,3547457),(782,3219821),(783,30226244885683271100547090),(784,36272091640008665385730114),(785,1657393389933256808),(786,124804368777350),(787,1139547611231772898),(788,15052993570294320398402),(789,114852675792886373922201692),(790,28790751312),(791,3187019),(792,121510599205058),(793,80273610948643),(795,3514715),(796,3481935),(797,3514703),(798,3187027),(801,1139532215182966941),(802,73148203431966121018425546),(803,4722884447410435317782),(805,1048689),(807,13356005721448725102666),(808,2842911),(810,54428778692626),(811,121510599155912),(812,80273610948675),(817,106114683740217),(818,80273610948709),(820,129204361674891),(823,101167352135815),(824,76473745663678469178458306),(825,2580608),(826,1121530462130938039),(830,13429734148749316948029),(831,3416427),(832,3948044635120968810538),(836,1035908187906162790),(837,14610325769466728251436),(838,2271899778577775247328590166507564),(840,1089951383434608754),(843,576522881958805552),(844,16443203754),(846,309520072913351472564232740919),(847,3416435),(848,3449203),(849,35063091961364546388115530),(852,116009685147786),(854,1080944184179867760),(856,316950433453554850310979551288),(857,1896085819988279352),(858,702641815480746012),(859,1085494518957662409),(860,1116972981198831736),(861,1053922586415644778),(863,25569525852),(864,74962293209729256948105416),(868,1024091),(869,1121502421899804825),(870,576529479028670524),(871,66528238960720),(872,3473536),(873,1139516821147484313),(874,80274013634694),(878,238050374803478),(895,8966117537701804040339),(911,1121529913046376658),(916,8389353552),(926,76171219038350535755956427),(930,4722776358269995270214),(940,9298244509318174679241),(943,6973711533054328791094),(946,1288079527045980215),(947,134156727763091),(948,1121530463137759433),(952,846779546028163211),(993,1292566082363998234),(1042,1094495120471548102),(1043,183626025746502),(1044,196819561537603),(1045,1139544311555875029),(1046,196819561537571),(1047,12953297049),(1048,3383655),(1049,4612208486566060294173),(1050,157236270161942),(1051,10552654622728702066710),(1052,1950129011758137392),(1053,3449209),(1054,72846562344924362912047160),(1055,1094503917638443206),(1056,977399330331181209),(1057,8590688336),(1058,8966117539901095518355),(1059,1693419988130340967),(1060,1035947773545725979),(1061,2892063),(1062,3383424),(1063,114852565094406983399596124),(1064,70376865300536),(1065,2891904),(1066,1048656),(1067,157233853972505),(1068,247613398103517356856353030178),(1069,3481959),(1070,4722884455657577693222),(1071,3088512),(1072,66528239034471),(1073,38690090808156164995727385),(1074,130857723322563),(1075,465561775549407417097021457150760245018658),(1076,1094495120404332698),(1077,576522881690370096),(1078,3547423),(1079,129205167055014),(1080,828762948495417479),(1081,1080983767806247005),(1082,3506304),(1083,576491542320398358),(1084,2351232),(1085,8855139778499468304443),(1086,1089990971155439762),(1087,101167351095319),(1088,108205613165563492789141574),(1089,8191322754810400415879),(1090,226507516149825),(1091,8965991420966902775942),(1092,34458075451054093767082002),(1093,11437526296992653131814),(1094,1445688469694595098),(1095,1139543212648366288),(1096,1121523864993988761),(1097,1139547611231568050),(1098,9335137999664885547210),(1099,963850593868234838),(1100,12550873242),(1101,3514721),(1102,50581897445424),(1103,38689020788901404425453597),(1104,16040878255),(1105,707150362641645626),(1106,3383643),(1107,11806492736650255753272),(1108,2842939),(1109,1292566082363932698),(1110,105565599572026),(1111,119859653386330),(1112,981864992377716826),(1113,1134987379708313724),(1114,864771402066083904),(1115,837749804301860922),(1116,3440768),(1117,122060556427459),(1118,544999330948808760),(1119,2629943),(1120,38688024552122086167093270),(1121,1414228693312036890),(1122,1292563883072208918),(1123,3449175),(1124,2810143),(1125,47833453879322),(1126,3383639),(1127,2547999),(1128,819735405792378934),(1129,9150548936445525671993),(1130,1040432131183337622),(1131,1139532216458084546),(1132,1855553423341944936),(1133,3416445),(1134,1121496924475826326),(1135,14315123807345938333762),(1136,1139547611231617208),(1137,136905506881720),(1138,1139516821147631770),(1139,846779546229497995),(1140,103366643826827),(1141,8781708627814328426662),(1142,122060220686486),(1143,1062978718233223343),(1144,1085473625686343855),(1145,1139547611231699122),(1146,1085498366039531625),(1147,1071983717189550255),(1148,3383631),(1149,70374113493062),(1150,3416411),(1151,136352327803005),(1152,1135013220848730224),(1153,1139547611231748312),(1154,9187528005075795230806),(1155,16644571265),(1156,136351656714294),(1157,136903694721208),(1158,8523265060698026549423),(1159,11806492703664504242205),(1160,1044962120432017583),(1161,127005875364010),(1162,1134992872366907451),(1163,70373106745392),(1164,68723839205405),(1165,8929061886975671803965),(1166,130857387450534),(1167,95667310641286),(1168,66196252509633430609363084),(1169,1071959527463968907),(1170,9150670558927857172656),(1171,1035930179346415643),(1172,16644964481),(1173,103366643867818),(1174,842274297670213779),(1175,1085498366644265136),(1176,3481969),(1177,3383659),(1178,130853629116465),(1179,6494024117452704669832),(1180,3689646076509257220114),(1181,13872528070710057934904),(1182,576496490391142429),(1183,9150639008432972570679),(1184,13651153631026661179442),(1185,1116976274834137143),(1186,139104395952333),(1187,4722929499351238279228),(1188,1693419988129865753),(1189,1071985919098314891),(1190,1589841045326987320),(1191,9335137999664885547178),(1192,1071985916481241263),(1193,96723400612533925896003640),(1194,1139544862318485724),(1195,1116999922856960055),(1196,13651108582383788974135),(1197,76472749431397803013767362),(1198,213858904277035),(1199,139102986403957),(1200,8191345281055680061587),(1201,3481963),(1202,16980476124),(1203,139104597278913),(1204,11585073225236054728730),(1205,1103514963975757970),(1206,562985691509047338),(1207,1712256),(1208,1085498367650955313),(1209,122060489121946),(1210,13023977838920633810992),(1211,108208048433055081740124230),(1212,1139544860908855483),(1213,14020088508102268911676),(1214,9150449786876590481433),(1215,119311374540934),(1216,3449191),(1217,7084252354570109820987),(1218,999917328870465671),(1219,995414828352340162),(1220,74962293218737005958660296),(1221,1067475172176052429),(1222,7084396498901283635258),(1223,8634112159971199967296),(1224,1139540462862344349),(1225,9187577558973267247304),(1226,1071985915675852939),(1227,1914089222441615402),(1228,8486326530506415587462),(1229,12953452704),(1230,247607957310063223078939590690),(1231,1094477526070509718),(1232,103375628089504463476916294),(1233,134702792401050),(1234,16913006721),(1235,23622975553),(1236,103916131205270),(1237,1094477526070411414),(1238,8966117539351138853014),(1239,133605831188693),(1240,999917328870744214),(1241,1540294300586926102),(1242,19261292636),(1243,999919527894032538),(1244,157236001456153),(1245,1094498968359362743),(1246,101167351906451),(1247,414381198463688726),(1248,68727597850680),(1249,1048668),(1250,931039717589282765553613455432),(1251,1540294300586926150),(1252,1099011915513651410),(1253,8634076146574324023500),(1254,136905573990589),(1255,1441220604597829661),(1256,111225898316026437949849648),(1257,9187564047074940551344),(1258,1121523865061171353),(1259,2842752),(1260,576508586428514326),(1261,869298094524833945),(1262,30226503189645946920697890),(1263,563012083009781840),(1264,1085498363892015185),(1265,931027632500577751654765961241),(1266,1558304301117038621),(1267,70374113099798),(1268,157234122432534),(1269,47833453641753),(1270,1558314196654440474),(1271,576511335945879578),(1272,3689610047712439631906),(1273,111225898316026438285271081),(1274,1657386792527913033),(1275,16309305554),(1276,134156727894199),(1277,576529476142694429),(1278,999917328870719511),(1279,134156727763129),(1280,16309174457),(1281,8590147606),(1282,70374851321878),(1283,1292563883072307222),(1284,1121530463943065810),(1285,1121530463943221474),(1286,576519582350270546),(1287,576508586428514329),(1288,202317723697256),(1289,23623368777),(1290,73449401725068866288173190),(1291,8892402621749313249456),(1292,1562782060006162458),(1293,1810560),(1294,576493741612089370),(1295,1139516820946157725),(1296,3408000),(1297,3121280),(1298,576529479565672508),(1299,71939646596776410226426050),(1300,70374583222294),(1301,70375657103382),(1302,70374851567638),(1303,8590958621),(1304,999917878962077719),(1305,1085498367919333552),(1306,576529479565672540),(1307,869297544769020057),(1308,136905506832567),(1309,74962256325246109491986630),(1310,1139516820946133145),(1311,70374583222327),(1312,139104932790456),(1313,3514711),(1314,139104932823228),(1315,576493191252230170),(1316,106114684551321),(1317,299613227610234533880162254882),(1318,1094478076094660755),(1319,999917878962176135),(1320,1396163716999209010),(1321,1053945679448522926),(1322,69521425955105635693035714),(1323,8781713157805590683853),(1324,133606435250386),(1325,2629760),(1326,297269464196800530),(1327,7584186472),(1328,307044495029306091031447011394),(1329,626472622171621152804904214728),(1330,16175161566),(1331,1558361475721682970),(1332,157236001693722),(1333,70376865202232),(1334,13208413754460270772294),(1335,9150404751430072582169),(1336,950360688727310483),(1337,136905573990593),(1338,15772475614),(1339,139104932954300),(1340,71939757254709658328088714),(1341,136905506963639),(1342,1139547611298758872),(1343,133605831123122),(1344,134156727894201),(1345,8966189605742276329642),(1346,1121530463808970968),(1347,1139547611231781084),(1348,71939609680754869359984774),(1349,8590860380),(1350,16175128798),(1351,925788),(1352,114852675792881974466011165),(1353,130853696299051),(1354,94909458282657221672656922),(1355,409863304178434077),(1356,986391685037899933),(1357,1558296054712582203),(1358,1094478076094898330),(1359,123617277192009961460531234),(1360,7383693401798483610300883088785451),(1361,576519582350270493),(1362,896342341883292443312474710090),(1363,23623368817),(1364,133055739748507),(1365,15089909585234157207586),(1366,70373106712624),(1367,869298093987963025),(1368,106115489857689),(1369,63145348115199028455494669118218928154),(1370,134156726722611),(1371,75264635322574957228515506),(1372,1139540462862344379),(1373,4722929494952654798896),(1374,1071983718195601507),(1375,999920078253408339),(1376,103371348922331841861738518),(1377,8966104026352293486731),(1378,1085496717376938195),(1379,70373106745400),(1380,139104932921527),(1381,103912439291960),(1382,1666466560019808338),(1383,576524531696156754),(1384,277330306866276256178097160226),(1385,133605831155925),(1386,9150666055327894225062),(1387,106115221422237),(1388,134156727763131),(1389,139104597278905),(1390,9335151511563212128460),(1391,940909693458729988909940834361),(1392,136905506832571),(1393,68723839295536),(1394,1085473625686147217),(1395,950329897300754523),(1396,1643868842524737570),(1397,8892402627796627103889),(1398,1139540462862295197),(1399,1139516821147566234),(1400,1089968428347703360),(1401,1085496717980950733),(1402,97315369525308),(1403,8781699644807752057007),(1404,132502896590993),(1405,1121502422637977753),(1406,15973703895),(1407,139104396075228),(1408,842273746773524627),(1409,1085473625417711761),(1410,100957481266341228285886534),(1411,7674768884197953249416),(1412,1058449279075868826),(1413,986391685037965469),(1414,414366903805804573),(1415,73450951463264434129682626),(1416,12550750362),(1417,73450914551754191149826242),(1418,1396214294534086678),(1419,846779545692643467),(1420,981904030141407378),(1421,188023401275474),(1422,139104597278899),(1423,72846562344937014410477767),(1424,70730351792736861997449354),(1425,599233709365916789913845137612),(1426,1094477526137757862),(1427,9335137998015349522633),(1428,995415927595483293),(1429,3911160127781303812130),(1430,8781704123664878059658),(1431,1085498363825406097),(1432,8781695141208057626798),(1433,1139544862318362829),(1434,100617327788182),(1435,12282282134),(1436,1121515617918664857),(1437,133603280773290),(1438,1121515618656944322),(1439,136905372786904),(1440,8670987648018593210506),(1441,972895730300797011),(1442,71939646596776410427867330),(1443,1121523862913605782),(1444,1441220604597854256),(1445,102816619405466),(1446,1071957328373563527),(1447,10402922518),(1448,3506241),(1449,136905506963643),(1450,103366643761299),(1451,614091106047866526267778638024),(1452,6899906535768877908119),(1453,114852675792886373519163437),(1454,8486502191235264069766),(1455,69521425968616430548181126),(1456,1094498968963571890),(1457,133605831172311),(1458,102816082509963),(1459,132502963740842),(1460,1040432681274695830),(1461,64684099083895969310842941),(1462,9335047917225567240220),(1463,8523364152535621886146),(1464,9335151499467107565724),(1465,1612416766616289318),(1466,11437499272096421175334),(1467,139104060145843),(1468,23623245916),(1469,1049460773398061206),(1470,8781690634855624401031),(1471,5111783787106347415652768666812592),(1472,114852675792886373922201660),(1473,13651113095330943262770),(1474,9187564047075276095689),(1475,1071985919098724522),(1476,15772115115),(1477,131957033582809),(1478,188022327492663),(1479,1958123),(1480,1925342),(1481,1080966175620202523),(1482,8855274910680431263771),(1483,193522637447197),(1484,1094498966815842487),(1485,129205167063215),(1486,9298244511517399384240),(1487,132502963740838),(1488,576527280542285880),(1489,8966189605742276296870),(1490,1035945574924869696),(1491,12550873258),(1492,100617059221639),(1493,1860043827621675046),(1494,995415378779332754),(1495,138553096110173),(1496,9003105614084372316335),(1497,837755298839748666),(1498,34458149445222359743397922),(1499,1504261105521393734),(1500,73450730043779953600913542),(1501,8634076146023963771018),(1502,968374537145409671),(1503,1058473471284658342),(1504,1135040156668993653),(1505,1139547611231781052),(1506,8486321992267675230262),(1507,106115422945440),(1508,1139544862251368636),(1509,76473561182700542774075563),(1510,9335133471323024908448),(1511,139100771729578),(1512,1071983716652630151),(1513,8781708649256550097071),(1514,67103352950441142543122578),(1515,1071983716719779975),(1516,1071953480082710663),(1517,552179897212756986745675104394),(1518,9335115465721481019580),(1519,9187577558973468688568),(1520,1121530463741853880),(1521,4362534960),(1522,7302553858654636807934968194588744),(1523,6789226075725338370219),(1524,16443203723),(1525,129204428857483),(1526,111225898316026438285582384),(1527,65289410570967669760229521),(1528,1139531114798727325),(1529,1139516821147680944),(1530,1121528814205984944),(1531,914332989407846546),(1532,139104932954299),(1533,753729),(1534,1139544862318485692),(1535,1558304301117038618),(1536,8892285521561663324305),(1537,8191345281055680061597),(1538,72846525446946367144100034),(1539,139104060145757),(1540,16913465473),(1541,1121502422369714342),(1542,35737819283481),(1543,1135035757280059467),(1544,134702523932838),(1545,15200693639618629533776),(1546,15503966383),(1547,70428415494743934782554306),(1548,96768768655403),(1549,15772401839),(1550,175926223011896),(1551,9187478466036227449016),(1552,102265051635847),(1553,131953609809974),(1554,7969822190145430036616),(1555,75263159416379038799962248),(1556,999919524135018579),(1557,109416568118032774990749794),(1558,13208386729564038815782),(1559,139101174431920),(1560,139101174423728),(1561,106115490046128),(1562,16175055023),(1563,8781704123664945242250),(1564,130853696299047),(1565,1135033558256771143),(1566,69521425955105635021537414),(1567,74962293209700666021634215),(1568,563012083009683516),(1569,75264635363083714307678375),(1570,1094498966211616915),(1571,75264635363083714307678358),(1572,1040432130981437511),(1573,1121530463808970936),(1574,8117414157133615931532),(1575,9187573055370552598703),(1576,9150675058121249792105),(1577,9150639029324163661929),(1578,1558304301049856026),(1579,9298249001915302977622),(1580,1630361895557619754),(1581,1135012665455501376),(1582,1085496715363352751),(1583,981870491076845706),(1584,846779546229465235),(1585,968375087236792473),(1586,9298249016208954138736),(1587,9150566931049000927325),(1588,7121289990348647784615),(1589,450393501734363176),(1590,9150404784419448447030),(1591,6936818046012461760659),(1592,113643749955257346237980728),(1593,1099011914909573335),(1594,8966117539351138852999),(1595,1842008533760188443),(1596,8191345281055143190685),(1597,1094498968963571829),(1598,1094478076094898346),(1599,842270998262898835),(1600,1094477526137757831),(1601,2292159898610742275262897157709858),(1602,8191349782456284315798),(1603,940890953411425507378065145907),(1604,70730720759141332610760839),(1605,1058470170803429546),(1606,999919527893614667),(1607,968375087236792467),(1608,1040432681274720431),(1609,563016481593065532),(1610,601692661014597148005957599258),(1611,11437499272096421175318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a264cc2530455 0x2f5a017c02b005e 0x13ac2a94c9b8afe 0x327e0cf81da993b) (w 0x15ca650c0bb0e59 0x96429d8273193a 0x328e2648050993b 0x1fba652c52d0aa5)) (q (w 0xc941504ca78846 0x32860628ca09953 0x2cc2655c2db137d 0x93c1144b31898e) (w 0x253e262894e995b 0x3272598c4751661 0x4d40bc4c9d840e 0x22c040870a995f))) (q (q (w 0x32ce2c688429963 0xda65ac58d1385 0x32de07f80f9004a 0x30da65cc58d10a9) (w 0x2f43914c378006 0x32f661b81349977 0x32c438080830ef5 0x26dc64283d29963)) (q (w 0x1b4265fc4130692 0x22c0e94cc18b0a 0x331605d88569987 0x99a663c1a5018d) (w 0x52c10b4cc983d2 0x10e409c811e9997 0x24404a800e999b 0x269429d8906999f)))) (q (q (q (w 0x2fa4630800e99a3 0x76c0ee80150382 0x25b2669c1b7037a 0x10f45ba4cd58322) (w 0x15f435785fd0a8e 0x17cc3554cd7909a 0x287266cc1990a4e 0x16241324cdb8176)) (q (w 0x33760f58aac84cb 0x27da66fc18504ed 0x145a670c28d0516 0x125c0aa4ce38356) (w 0x28641df44979142 0x217e42f854699cb 0x1822673c61b1839 0x7cc60e4ce987d6))) (q (q (w 0x33b60a2848a99d7 0x210a677c48f0d55 0xca642686bd0652 0x159c1f783eb0c41) (w 0x18a2678c4a512f6 0x270c679c3ef07d6 0x1a4c4fa848f19eb 0x149a67bc4a5109a)) (q (w 0x159c1f58cef99de 0x1a5444d88db083a 0x128234ac4dd0d36 0xfbc67444a185ca) (w 0x2ed628f8bb48d37 0x8aa674c2bf0a89 0x4740934cf98346 0x17d40c88b751996))))) (q (q (q (q (w 0x32c44b411d8c02 0x33ee095886e8c03 0x11024b0c34f12c1 0x176c0934cfd9872) (w 0x216c67e4cff8b3e 0x258c2444d018da2 0x34161f9872a9a07 0x341e118824d12f6)) (q (w 0x196c50985a719e9 0x19cc10d4cf5909a 0x13c40e38b729a13 0x184442d817d04ce) (w 0x21343688ae312da 0x1084249842b0fc2 0x51411b85890a2a 0x1ef45d8877b0fca))) (q (q (w 0x26725b9c7a90fc6 0x2b8c4b6817f0302 0x1dec3a387df0f76 0x2dce0a28b730f52) (w 0x1f9a685c8d3158d 0x16245634cd599aa 0x234c45e4d0d846e 0x22f63d482370fd2)) (q (w 0x63c2b381651271 0x21344b68ae30d7a 0x16243a387df0f76 0x14c445e418f846e) (w 0x1a2a45ecb730a3a 0x22f466a468b8ba2 0x22f60a287a90ef6 0x342a5b9c0bb0e55)))) (q (q (q (w 0x33563d482370b12 0x343e2528d031981 0x1d641b082090755 0x343c3f28c4b150a) (w 0x120c0a2855d19aa 0x145c241860f0842 0x1d663c988bd0a2a 0x184413381e7031d)) (q (w 0x63e11b8589109a 0x14740a287a90ef6 0x25b23acc7590f26 0x1d643f38191028a) (w 0x1d663c987a90ef6 0x2b1a45eca4b0881 0xb7c3ee4d11846e 0x2ce425b86c9093e))) (q (q (w 0x7a438588e30f7a 0x344e2668d0d03ca 0x344c3f285890c95 0x14745124d138fc6) (w 0x1dec6898cd49a2b 0x5f40bb4cd58f52 0x2dd2132c2651a27 0x178c08e4d178bfa)) (q (w 0x325c04385a30bba 0x345c363411d8bea 0x1ac42b3869d087a 0x15743f488d318ae) (w 0x1f9c3d482370b12 0x34542aa443d8ef6 0x7940f4870b1672 0x1274251843d1a1a)))))) (q (q (q (q (q (w 0x1ef43f0842f170e 0x1ea411b85890ef6 0x4743088266887b 0x8dc2c487470f76) (w 0x4763bd87e70f52 0x17862e885e11995 0x25b42d78ae302b6 0x16243a387df0afa)) (q (w 0x4740f3869d846e 0x1f8c3d4843d0876 0x33543bd87e70322 0xa4208ec7e3099a) (w 0x63c571814719ee 0x16243a387df0f76 0x79c28a851d0fc2 0x1ea43bd860f1a1a))) (q (q (w 0x624374418f8906 0x11d426784f5087b 0x1b1e2988a848d63 0x1ac63588319134d) (w 0x1ac43f2831f134d 0x99626782648d63 0x1ac65a8889b0d61 0x1ea40c7826511a6)) (q (w 0x18fc19d418f823a 0x141428485d30a46 0x1a7c0a380c1018a 0x1624510896d143a) (w 0x34343d44265846e 0x51c06086549997 0x1f7c4b68a1d04ca 0x64411b85890e8e)))) (q (q (q (w 0x63c3f38ccb03ce 0x1ea43bd8759023a 0x14745c0411d8f26 0x996187843e831f) (w 0xc3e28d8a7f06a1 0x2aca32ac1451a25 0x1f8a3acc8db11fa 0x13345d887e5031e)) (q (w 0x236c2c087bd0992 0x30d43f2418f9442 0x1ba20c7c18f0b0a 0x4244cd4ab3830a) (w 0x1cac665cab30dd2 0x335608e87930176 0x2acc339c6731529 0x63c2bf858719aa))) (q (q (w 0x47a0c7c793023a 0x27d42328cd58d36 0x47268ac4a50c46 0x1e4c11e872b1996) (w 0x16bc54a418f831e 0x345e09081709997 0x20bc0a28cb103aa 0x17f42d7872b042e)) (q (w 0x161c50e857d0176 0x2acc3bd87e70322 0x161c43b4d198f26 0x32c4559827303ca) (w 0x8c411e872b105e 0x1dec3f381911a32 0x47608e818f0f26 0x29ca0c7c3f31085))))) (q (q (q (q (w 0x3042cb4d198a62 0x1f8467b81829a37 0x1a742e886b10bd6 0x2b1c0ad88d303ce) (w 0x1f7c3dd8ae312da 0x8dc2c4877b0e8e 0x1e4c08e818d0f52 0x17ae44d841a8ba3)) (q (w 0xfcc34ec2190c0e 0x1ac62c3823d0176 0x21da557c185155d 0x614084827903ca) (w 0x32c42c386e90ef6 0x634358872b105e 0x4762e88793023a 0x17460d981b111e1))) (q (q (w 0x305267bc25d0fd5 0x4143744d1d882a 0x299e53385169a3f 0x1ba43f4801f184d) (w 0x1394321840719ba 0x97421e87e50b26 0x1fac3bd87bd02fa 0x33da613c7a9023a)) (q (w 0x13943f54d21823a 0x347409a4d23823a 0x28cc25a8179186e 0x132469184030c86) (w 0x347608e87eb0f7a 0x270a641c3211905 0x23f45334d258b26 0x348c1ed8d2494cf)))) (q (q (q (w 0x309c6908d1d0fca 0x3372613c7a91a3e 0x347e3f48d1d8b1e 0x10f43f285931279) (w 0x1ea4613872b02fa 0x2ec3394d218f26 0x1ea439582350b2a 0x22844798d0a9a47)) (q (w 0x1cac11a85951a46 0x309c08e87eb0f52 0x32ca613cd210f26 0x25243f44d0b863e) (w 0x33dc2ba851d0a5a 0x20ec41a87dd0806 0x9ac30886150b8a 0x5f40f487eb0b2a))) (q (q (w 0x171442b46158ef6 0x2ec13189498c22 0x5f430a872b046a 0x2b2a131c77b03d2) (w 0x1fa230ac7a90b2a 0x2b2e28e852d10a2 0x31441a8a670b8d 0x15d41ed84030fba)) (q (w 0x1e4c2ca86151596 0x7a4658811d0fd6 0x309c3bd87a90e16 0x51409081728c2b) (w 0x164c10d81d30fca 0x180c2d486111992 0x7a42e385c90b8a 0x1cac11a80bb10ae))))))) (q (q (q (q (q (q (w 0x1c2c65882630c2a 0x4743bd8793184e 0x7c02341738f52 0x164e12e84e484c7) (w 0x245a30ac3e30add 0xd6c2954a678b2a 0x176e2ed859e8a57 0x20d4565c0870b2d)) (q (w 0x222c09b8cfe984f 0x24e267bc2330322 0x14ec4694cff82b6 0x175c2ca87a9158e) (w 0x175e08e87eb0f52 0x234c66e8cd719ed 0x1ea43a387df0fd2 0x1a7c282857d0bfa))) (q (q (w 0x1dec3f381911442 0x8c42ba851d0a76 0x1ea408e87eb0b2a 0x335e0b985d70f26) (w 0x1dec3f3819119b5 0x1cac2ca87a9046a 0x1e4c0b987a919ae 0x175c66d872a99af)) (q (w 0x16543c98cd7031a 0x6dc2ba45d78f52 0x1fac66b85d70462 0x5cc3f345d7823a) (w 0x1dec3c9818d0322 0x3142ca869c82e7 0x1a761ed84030fba 0x27a2446c0bb1119)))) (q (q (q (w 0x3ac0b1859f1596 0x86430385c30b5a 0x1eec134826703ce 0x1ea43bd87470fbe) (w 0x22342ca80bb07b6 0x3ae3d4869d0e56 0x309a0b1c5eb0c31 0x1eec0f3859f136a)) (q (w 0x16543bd87470fbe 0xc9c13145eb8f52 0x60437487e5020a 0x1f7c3dd8c270b3e) (w 0x9ac4da817d0e8e 0x1f742ca81630bd6 0x8d439584030c86 0x1dec3de80eb0466))) (q (q (w 0x26d2075c3db0f52 0x100c3ee88350b2a 0x1f0c662426387b6 0x98c39582350176) (w 0x175c075870b1962 0x1fac3bd879302e6 0x5da075c7a9023a 0x14b42ba41738afe)) (q (w 0x175e0c88a1c84c7 0x15d22f5cab301d5 0x424374469d837a 0x1fac12d82770f87) (w 0x9ca446c0eb023a 0x1e4a34ec2590d3a 0x1fa42c684c90ce6 0x309e11887930176))))) (q (q (q (q (w 0x309c3f2831f1971 0x17ac446872b0fd2 0x309e08586e8911b 0x3ac08e869d0fd5) (w 0x162c638469d8bd6 0x33145b687dc98e3 0x106c333886d106a 0xf6c3bd870b1962)) (q (w 0x9cc10287e90b1a 0x4743f58793111a 0x17ae34e85eb01d6 0x3ac08e82590fd5) (w 0x2ec18f85f8911b 0x82c65887c30e56 0x2acc446827704e6 0x32743f287930b22))) (q (q (w 0x1a741ed80eb0bd6 0x2dfa075c11d0fd6 0x1f944828bf5098e 0x1d8208ec7e10f7a) (w 0xaf423940eb81d6 0xa82239c441088a 0x17ae279892f060e 0x110234ecd1b0b3d)) (q (w 0x9d2214c66b0852 0x14ac284466b840e 0x1aac212852b8a0a 0x1f0e2158626884b) (w 0x1092446c8d70ae9 0x131427944258cda 0xd9c2f54905896a 0x2efc21884588bd7)))) (q (q (q (w 0xf84062875888b3 0x1e4c68887ea8eb3 0x16545634b6d8b2a 0x335e0bf8d14977f) (w 0x132426687e50fc6 0x1a4c60a85810fc2 0x1eec4268ae31386 0x1e4c2ca87470fbe)) (q (w 0x3042f9819899b7 0x284c54a896d19e6 0x196c2d7817d02b6 0x21342be8ae319ea) (w 0x15fc2ca82371386 0x1d1c3ef87bb19b6 0x1fa40f88793038a 0x2db43b080eb09f2))) (q (q (w 0x33a442a4a958fd6 0x159c0b285a719e6 0x213457186af0d7a 0x1eec11b85951926) (w 0x1fa43c987470fbe 0x7c454a8c570fce 0x2a563f587e916da 0x1d6606288c30eb1)) (q (w 0x1862461c2db1535 0x1b1266dc31f0c5a 0x1a542318cf10c5a 0xc7c2528cdb1692) (w 0x13343f087e50fc6 0x1eec2c08c150992 0x8dc2ca87470fbe 0x2a542a087930fd6)))))) (q (q (q (q (q (w 0x624279462d89f2 0xa841a38a388d2b 0x13cc27a84b708f6 0x22242f046c58f7a) (w 0x2d2411b856b02ca 0x18be3178b048bc3 0x12c43468687054e 0x18bc35244b182ca)) (q (w 0x159c3108527054e 0x17841f783eb0962 0x332c47c88db0182 0x199c32d865d0b5e) (w 0x120c3628319083e 0x7143a387df0f76 0x15fc07584f90a82 0x134c08e813d0766))) (q (q (w 0x2d240be8b6d03ca 0x165411b862d14b6 0x12c654a87930fd6 0x13d4471854d13f1) (w 0x2b4c2aa454d81d6 0x1ba419282a10a5e 0x12c4307854d0596 0x1ef4269811d0876)) (q (w 0x2d240be81e50afe 0x165454a862d14b6 0x313c5b687930fd6 0x3ac5b681e5152a) (w 0x3002165c62d082a 0xb2c3b044b1864a 0x8dc2ca8af48597 0x296a2a6c7930fd6)))) (q (q (q (w 0xc7418b45e18b2a 0x18d431482dd054e 0xfbc1f585b305bb 0x19cc31d80c517f6) (w 0x99c0f2811d10ea 0x1eec241854d0bc2 0x8dc2ca87470fbe 0x1d8454a87930fd6)) (q (w 0x1a6c33c462189a6 0x21742208473057a 0x26045fd8c390846 0x79409e811d1172) (w 0x15342f082671692 0x1f7c3dd86210fc6 0x1e4c3f582370b2a 0xb2c3f38a950a82))) (q (q (w 0x1faa08ec4d30ec2 0x1f822a6c79315c6 0x123c16e45e191ee 0x18e406283ef07d6) (w 0x1eec66086730652 0x8dc2ca87470fbe 0x17840be84830ec2 0x1e4c3f5854d02fa)) (q (w 0x4743f280eb0ec2 0xca62118d0e85bb 0x5dc09581450fc2 0x1f8c2a6817d02f2) (w 0x1d8408e87e505ba 0xb2c3f387eb01d6 0x1a4c66b411d8f52 0x1f8c4268bfb15c6))))) (q (q (q (q (w 0x133c26687e50fc2 0x1d1c3ef87bb0992 0x1e4c08e87610b2a 0x86208ec7a90fd6) (w 0x2fac5ed42cb90fe 0x6f41c042dd987e 0x1c2c4b789e28703 0x213435786110fd2)) (q (w 0x153607581fb0b2a 0x299425a843d05b9 0x183a16ec0eb0f7a 0x17860d080c71922) (w 0x19fc49284a31855 0x23dc3f084231442 0x1f8c2f087e7087a 0x3ac2ca854d05ba))) (q (q (w 0x28cc5ee42dd8fca 0xb743d4443d89e6 0x7f407542dd823a 0x190c586872a8a9b) (w 0x2b2457f847b07b6 0x3ac3c987bd02fa 0x77403d89e68bc3 0x225c395819f0176)) (q (w 0x2f6c5ee812904ba 0x24145f58a330632 0x1ef453284b50bc2 0x153407585950f26) (w 0x178611889168a9b 0x245c1ed82310af5 0x2b2429d84eb1386 0x3ac3f2859502fa)))) (q (q (q (w 0x1f9c2118d008af7 0x183c5648a7b08be 0x1f8c07588f70fc2 0x1f942ca854d0af6) (w 0x47608e87a905ba 0x192a16ec08f112d 0xc7c442454d8b2a 0x1ea22bdc595109a)) (q (w 0x4763b0811d0a9a 0x18864708b8b1949 0x329413182cd0c85 0x14ec5ef462d91c2) (w 0x6cc5e4462f9592 0x48422146738a76 0x1b1657484b28d1b 0x13d2259c2f30965))) (q (q (w 0x2f22193c477064e 0x19fc246487f8a76 0x15343f2496f9442 0x47608e87a90992) (w 0x1d824fcc3db1489 0x6e40ed411d823a 0x13243b04a958366 0x2ba65bf84f09593)) (q (w 0x66a5b6c1eb0e41 0xf843fb45f18be2 0x1b243fb4b7f9046 0x53458b4bdb9046) (w 0x16742df80c8962f 0x3242e086408b3b 0xdf2064c059067e 0x14219fc27f0506)))))))) (q (q (q (q (q (q (q (w 0xdf60be812102f2 0x16fe08c80570be1 0x17060458a0714d1 0x15a2123c60d048d) (w 0xc744ec45f187c2 0xfcc37c460d854a 0x281e429841b0db2 0x2f7e3c084750f09)) (q (w 0x1bca600c2d10041 0x30245034c2b863e 0xd9c16683aa987f 0x1c02627c5550aa6) (w 0x1c12537c94314de 0x141a4bec94312fa 0x8242aa428f851e 0xd641fc45078a76))) (q (q (w 0x335e296807e9997 0x336e37984b50de1 0x334e1298cd30ae5 0xde266ec1fb03b9) (w 0x270c5018a43076e 0xf1411543b790ea 0x30ac42a4ce98aee 0x33d6615884299e3)) (q (w 0x33de37b81eb0dbd 0x103e5bc840f1421 0x25d618f897516f1 0x340637c83e10dd5) (w 0x344639a82431039 0x345639a80bd0fe5 0x268e05b82511345 0x18a2690c2b70729)))) (q (q (q (w 0x1f22691c3f107da 0x349614187bf141a 0x2872693c19d19b9 0x10d42a24d29831a) (w 0x22c3be4d2b8872 0x30c30f4d2d8fba 0xa3414384529a5f 0x294e0d28a529a63)) (q (w 0x210c47e82ef077d 0x1802699c3df1442 0x1406d4601819e 0x67464c4d358006) (w 0x34e61188af49a6f 0x1e2a69dca9f19e5 0x3143b94d3d8d92 0x350600f80409a7f))) (q (q (w 0x1e61fe807901ed 0x3e26a1c0770155 0x351e03b8d4584ba 0x2326a4c3db15fd) (w 0x684631408d8b6a 0x19bc00745b583f6 0xb6c3994c6391d2 0x353618f84e29a97)) (q (w 0xcc61df83310779 0x11126a7c20911c5 0x6941154d518556 0x2db65b687389aa7) (w 0x24f26aac31d10a9 0x1f3442c493d8b2a 0x1fc26abc74f0ffe 0x187a6acc81707c2))))) (q (q (q (q (w 0xf8c392432f865e 0x35761f189e49ab7 0x20526afc79b0e46 0x358640b8811193a) (w 0x2f226b1c20b1121 0x70428a4d6584b2 0xdfc0574d678366 0xe41864d69871a)) (q (w 0x161c40e4039807a 0x92c558403d8b22 0x2c0e0858b029563 0x774337808f001d) (w 0x1e4e5b987928cdf 0x36a5b9c5351791 0x15d26b5c22b11d2 0x20c1db4d6d989e))) (q (q (w 0x9cc0c5810c876f 0xaac4044d6f84ea 0x35ce0fe8a409ae3 0x2ebc2098d050fd5) (w 0x35d61f987389a0b 0x35de40e83f30e69 0x9e26bacd751045 0x231c5604d798212)) (q (w 0x2b0604188b91406 0x4245724d7b9436 0x17a612d85e89afb 0xbd441d835f075d) (w 0x22e423088610646 0x106a1d7ccb91386 0x4240224d7f9a02 0x114622883989b03)))) (q (q (q (w 0x360e3d180c50ff1 0x18926c2c29f0761 0x35da6c3c0990136 0x20626c4c41f063e) (w 0x106a6c5c81d1382 0x362c40d4d899b12 0x23841c185129b17 0xb141d84d8d8a5a)) (q (w 0x29aa1d8c3930732 0x2ecc3ca4d8f88c2 0x21342af8c129767 0xc7c2308861151e) (w 0x304e06282188abf 0xe2600b838912fd 0x26f24bfc0bd0f29 0x12945f649bd811e))) (q (q (w 0x1be46c8c6f10de6 0x20446328b829b27 0x147c5c04d959032 0x2024407880b100e) (w 0x27a441a872c9703 0x213432d8d889b2f 0x36662528a349b13 0x31d26cdc51f10c1)) (q (w 0x4546664c758826 0x2a0e2658a82999b 0x2d1a193c4c7064d 0x1946304b4783fa) (w 0x23de26788f680cb 0x5e25f6c58b17d9 0x45c4f84c618afe 0x2ed608d8bb493e3)))))) (q (q (q (q (q (w 0x1b12345c4370d15 0x42c5e346c5886e 0xee64b983b8978f 0x267244fc595113d) (w 0x161c4fd499d8232 0xf261e4822c93f7 0x284a6cec58d082d 0x161c2f84a138b1a)) (q (w 0x2ed621c8bb48be3 0x2aea4bac59112e9 0x161c3ac4abb8b0a 0x206c6ca88088eb3) (w 0xd8c14f8b209b2b 0x1bc21a9cbbb06a6 0x1522590c4df094a 0x27a26cfc81b18ca))) (q (q (w 0xa2c2894da18106 0x29ac4e085fe9b47 0x300e1958c029b4b 0x1eea54cc24d1531) (w 0x133c0284da7867e 0x2f9c1144da98b02 0x36ae2678ad497cf 0x36946284dad8256)) (q (w 0x53c2614c5194d6 0x35d45bc4da5899a 0x13044924d759036 0x36be0fc8ad68983) (w 0x362a6d8c4cd0939 0x61c4cd4c5198a2 0x6146784db380a2 0x1cc26dbc0511b6b)))) (q (q (q (w 0x36e651786ef0212 0x30ca6ddc1090ded 0x2b0436b4db79b6e 0x3cc4e18d010dd2) (w 0x1fca079cd890212 0x1f9438a86c91af6 0x36e44074ac1903a 0x3ce0798db69af7)) (q (w 0x3cc083810b140d 0x2c862308b2081e7 0x266a560c64b1581 0x9b413c4d89830a) (w 0x1440798ac103fe 0x61c26484c081e7 0x2b060798a6500a2 0x2b02216c42d0f41))) (q (q (w 0x76a079c0f3151a 0x2d3c11345cd8b9a 0x76c03d81690496 0x9ca113c19d03ba) (w 0x89e1138ac18496 0x1bda6dbc19d03b5 0x89c0284db9830a 0x2c846bd422783f2)) (q (w 0x1be4590c84d0d26 0x35ee510869f1b2a 0x205c40785ff1859 0x6346bd4dbd9042) (w 0x36f26bdc18502fa 0x76c09086f31642 0x260402881851af6 0x144136817d1172))))) (q (q (q (q (w 0x9b602881850dee 0x1cca4efc31313bd 0x277c3cd89e904ae 0x76c03d81210886) (w 0x21b423081b303ba 0x110e45c89810afa 0x76c1ac81211179 0x12ac211818d159e)) (q (w 0x365464985670952 0x1d3c3e68c651022 0x26045c084431032 0x288445c86bd0d3e) (w 0x1732221c231109a 0x108c45c89810366 0x207440b880f0bfe 0x118c42c45cd9042))) (q (q (w 0x2a54090844108ca 0x122429182f1028e 0x216c4b185670ad6 0x330425284230d7a) (w 0x20343d08815109a 0x1d4c3ea88031036 0x8c42e68443103e 0x7e4136822704e6)) (q (w 0x8c45d7897a84db 0x110c0848d008887 0x1474639823112f6 0x9e413982310ace) (w 0x3cc2528bed02fa 0x118e40283ae8887 0xb2e4f480bb0595 0x260441484f908c5)))) (q (q (q (w 0x3642231c4611172 0xb2a2e6c17d030a 0xb2e2be85af10da 0xb2c39981090de1) (w 0x173413c82730462 0x14423184430f36 0x183c42686930d7a 0x1bba165c26d044e)) (q (w 0x1fba221c051030a 0x159c28e8c7307c2 0x110c139823112f6 0x201c252884d0d7a) (w 0x183c07982cb101e 0x61437942cb84da 0x28bc40e444380a2 0x42437944638e6a))) (q (q (w 0xb2c221827908c6 0x31ec63342cb83f2 0x1ce411e8a910ace 0x7e46dd8ad68887) (w 0x213435e844308c7 0x205425287a101e6 0x9b416588231036 0x3ce5c882270c1e)) (q (w 0x3ca113c34907a1 0x175415040f39b52 0x7fe0ff827884db 0x3cc165cc3500a1) (w 0x110e0c2827281e7 0x1440798cf104b2 0x27a439845cd83f2 0x1440c38c308bab))))))) (q (q (q (q (q (q (w 0x3ce07985cd10b3 0x3a2e6c1690451 0x6745f348bd9246 0x2a466c986ee93bf) (w 0x1e743cc8d9b0f3d 0x6b46474b218f46 0x1ee46cd87b49703 0x1c5a5f3c7af0f66)) (q (w 0x1c5438d87111b36 0x2fb66288be703e6 0x2e64592816f0d31 0x33840d588a11762) (w 0x2e66099899e82df 0x33aa268c2e509a1 0x20743ce8715046e 0x3cc5f64bb18f66))) (q (q (w 0x16040b7805097db 0x2ec25f6cbed02df 0x3cc42686110c96 0x4cc5804bb197da) (w 0x13442c04133811e 0x1fcc1ed80cf07aa 0x28bc36489c30e6a 0x4cc32586ad103a)) (q (w 0x300c56741339762 0x108c1ed87350fe6 0x20444e18a2f0d92 0x319440c8c1b1012) (w 0x5bc099864b103a 0x147c26c85668267 0x203c405823715c6 0x123c119891682df)))) (q (q (q (w 0xd7c3048629023e 0x1184414882d10c2 0xc841918d2b02de 0x1abc35e898103e2) (w 0x22e46288cb91386 0x4cc5f38b21109a 0x59448b416f81e6 0xfac2a285671496)) (q (w 0x324c35786bd07de 0x20243e6874f109a 0x207411b881918ca 0x17c2190c0f317ce) (w 0xc82268c3e10d7e 0x5be0998b2102de 0x30ac08280310089 0x1fcc0be88450d5a))) (q (q (w 0x2b8c1ed83190e6a 0x270c65c8a2f0d92 0x192c3d9881d0f3a 0x5bc0998bb101e6) (w 0x5be0d4800e8267 0x25c16e43218456 0x17c643989c285bb 0x128626681510941)) (q (w 0x214235fc3430a2d 0x41407a480b83e6 0x20a66ad87aa81eb 0xf4a422c3e31385) (w 0x31543d54b018806 0x35543144b218f62 0x292a5d8c0890b4a 0x7cc6758a6b0466))))) (q (q (q (q (w 0x3da5f3c84d0c22 0x1bcc018810500ee 0xf6c1ee8be70e2a 0x17c43e6874f1386) (w 0x1e743f980c51a66 0x2fb607987b31a6e 0x287446f80530b2d 0x2e4c11a89e907da)) (q (w 0x1ffc3e6874f0e6a 0x300e3ce88750b5a 0x7cc38a81051a81 0xd5c1af82a110a2) (w 0x284c60180e307f2 0xf5401482e11856 0x32e41ed831905ea 0x2c3ff87cd1386))) (q (q (w 0x2fb41d9884d0cb6 0x3cc3d9855d1a6e 0x94c19040299012 0x192c356800d0266) (w 0x1cc0828d4497db 0xf745f387150de6 0x1f343a787f310e6 0x270c65c82f507b6)) (q (w 0xd2c58d87e49807 0xf6c60183d30656 0x1ecc43a8a431386 0x2fb43ce86ad01e6) (w 0x192c40481330052 0x33c06b85f08053 0x3132099c0290c96 0x1140be89170462)))) (q (q (q (w 0x2f9c38a86f3020a 0x32e41ed83dd0632 0x34cc3e6874f1386 0x3743ce80f30f66) (w 0x2f9e01280b70fe6 0x34240f8805319fd 0x8d449e8bbf143a 0x280c5f380d10e6a)) (q (w 0x3cc3d981330f3a 0x20243ff87cd0e9e 0x4ce01480b70c96 0x17c606580d50be1) (w 0x1f343a78bb10fc9 0x1fcc6998a030ffe 0x1fcc4e183dd16ba 0x1ab4031806b016e))) (q (q (w 0x2ec632580290266 0x2efc68481f119fd 0x33439a8235127a 0x12c2f8879d1762) (w 0x3cc3d981330d5a 0x192c3ff87cd0e9e 0x206a014c029016e 0x169a014c0290c96)) (q (w 0x6b42cc41338466 0xa741b08c3c8b33 0x46c28445f186aa 0x5340284bb18232) (w 0x17c62f88b5c97cf 0xa2531ca630541 0x18444a94bed8596 0x1dc41904953909a)))))) (q (q (q (q (q (w 0x1dc657a81768643 0x29c257ac105015d 0x6dc58e4a7180da 0x300e0ad8888963b) (w 0x332a4ccc4c91331 0x1a46224c3d8506 0x31462118c58988b 0x32a2639c9af0811)) (q (w 0x24dc03c8045003e 0x6240058af90062 0xcbe19b832e80f3 0x1d6630182370eb1) (w 0x8ba63dc099197d 0x14cc35f4ca9829a 0x2d7e04c8b5e8d7f 0x332e14582870721))) (q (q (w 0x191614f82ff0c89 0x16aa678c2c7056d 0xc1c24d45ab8946 0x90c4bd4cff85fa) (w 0x20946658b6e9a6f 0x2d1623a8b4496df 0x1f8c3f28d370fd5 0x2afc4a04d378e56)) (q (w 0x2afe25a82e69283 0x20724bec97d0ee9 0x1fe26a0c58b0b06 0x206a6a2c81717fe) (w 0xef26aac5830b0a 0x20d43288d5b818a 0x275e4eb8d5a8ca3 0x25ea6bdc18900a1)))) (q (q (q (w 0x1af42458bff0426 0x21d442689630c6e 0xb6c25285851982 0x230e46187f29983) (w 0x332264acd291929 0xa7420449499292 0x31464a4d918536 0x366e0c488f69b27)) (q (w 0x31ca6ddc9a51435 0x31ce587842b060e 0x23f454dc3111535 0x28261b68a089b7b) (w 0x356a50bc303142d 0x27da50cc0c51432 0xc1c3604dbf8842 0x9c44714dc18606))) (q (q (w 0x3602471c4c5142e 0xc2618483030316 0x210a6c0c5871435 0x1fe46deca211b7a) (w 0x36041ed89a51b87 0xf6c6048dc29b8b 0xc2437c4dc79b02 0x28226e4c4090613)) (q (w 0x371c6e48a0986c6 0x37162068d811b8a 0x32545ff82370f61 0xf6c0628a2111fa) (w 0x230e66088c29b8f 0x23f44618a8f1021 0x37141ed8d551442 0x330654787f29187))))) (q (q (q (q (w 0x230e6e283db1186 0x8dc6e4ca8f0f65 0xf6c6aa8d931b97 0x48c0e94d939b8a) (w 0x6140284dcd83da 0x4246bf4dcf84ee 0x9d26e8c8751136 0x8c41958dd11402)) (q (w 0x10341ed8c95077a 0x28066aa8a2111fa 0x280264ac31514d9 0x28066e28d93018a) (w 0x230c639855f0fdd 0x1fdc6e287f31aaa 0x31cc6e3455f9402 0x14746e585689187))) (q (q (w 0x288446d8d911326 0x157c6e283db1186 0x188c1518abc9187 0x24cc4988bb7090e) (w 0xc7c35e86c311f2 0x1b0e16d897b094a 0x230c2c285890f65 0x111c28948c39b8a)) (q (w 0x346446148f98aa2 0x23e41c8455f8abe 0x1fcc2c288428723 0x157c3f9831f07b6) (w 0x3504411455f9b8a 0x207401e8a8a9187 0x157e1ed8dc50abe 0x193a47cc31f0fe5)))) (q (q (q (w 0x61c028493385b6 0x183c57389f69403 0xc2401e4abd902e 0x10342048dbb1b86) (w 0xf6c2af83671b02 0x28342b787328613 0x220a2afca2111fa 0x18dc30a48838562)) (q (w 0x2b9e10d832b0c0e 0xa6c1818ca314c5 0x298e307882b0816 0x9b6136860f13ed) (w 0x40a32ac6550435 0x62419348c5918a 0x15fc0c48a32864f 0xf6c48389c2976f))) (q (q (w 0x12d42628a3298e7 0xc1c415840a9467 0x11c26a0cb0f0856 0xc441df44718536) (w 0x12d40c489249b03 0x2d0c6ad49258afe 0x21d4516863700f6 0x2ede25a8bb69b27)) (q (w 0x370e1b181b916e1 0x31cc29688e10722 0x183c54043918612 0x14b447083911b8b) (w 0x37121c8c30918e6 0xe446e3c64308f2 0x31cc296855111c2 0x16543d943918612))))))))) (q (q (q (q (q (q (q (q (w 0x2e441c84dcb8b22 0xe340d888928723 0x111c6e183949ba3 0x374429685511502) (w 0x14b44708dc511c2 0x14b42a888e11b8e 0x2a061c8830918e6 0x370e4c984b50701)) (q (w 0x14b447084711a82 0x8c4251850a9b8b 0x186c49882671422 0x1fcc5bc86670cc2) (w 0x372c6c98dcb0f56 0x154422f88e103ca 0x11ec16383950a5a 0x2a046e284070c86))) (q (q (w 0x15441c8857f1ba2 0xf6c639852d11c2 0xb2c6b243918612 0x2952285c3090722) (w 0x24a42af4a819b52 0x157c5bc87f28abf 0x2a04195884d0cb6 0x11c416583db1252)) (q (w 0x2a062c687f68abf 0x1fca4ebc92913ad 0xb2c49489d71516 0x14cc1ed826d0656) (w 0x142c184855f080e 0x3cc165892884db 0x9b65c8826c8a17 0x285c20585d10d7d)))) (q (q (q (w 0x157e028857f030e 0xe424ebca01142d 0x157e13683090abe 0x36f26c9c25917b9) (w 0x342c3f94da99252 0x157c1ed8da90fee 0xcac4528d5a8abf 0x174420d85170cb6)) (q (w 0xc241c883db0a6a 0x2044624d5b80a2 0x5e42c681210e32 0x23c413b81e5020e) (w 0x314484825b030e 0xe441848d5b00a2 0x9b62af826d0afe 0xf6c1368cb50fed))) (q (q (w 0x356e494841a84db 0x157c136825b16e5 0x13a2136c3090722 0x214c6ad4da9896a) (w 0x36a46adc92907b6 0x157c136830904b6 0xc241c888590722 0xf6c5578cf484db)) (q (w 0x144494830904b6 0x9b613683910abe 0xe44136852d14e5 0x35046e0426d8612) (w 0x21ec3d9439188e2 0x2166537826a8abf 0x15b661a856d1435 0x15fc02881870bd5))))) (q (q (q (q (w 0x102c1818c730ada 0x270a2b6c26d06ce 0xf6c2b6887b9252 0x15fc500892e8adb) (w 0xc2463986430596 0xf6c43d826d0ada 0x21ee0d988f28adb 0x14b45b885370c1e)) (q (w 0x102c18383030612 0x2806136856d06ce 0xef2539cdcb0835 0x16bc0628c13156a) (w 0x2ad632d88a50cce 0xcac2b78d4b0775 0x14460a860f0a26 0x2804539865b114a))) (q (q (w 0xf6c184856d0a5a 0x183c29b8a728adf 0x15bc1bf8513156a 0x8c420583070606) (w 0x15b4296836716e2 0x15be1ed830904da 0x28063078d8d188d 0x14b42b78c9d1ac9)) (q (w 0x17aa2b7c56d0612 0x5f420583031946 0x2dc411883db113a 0x15b4184852d06ce) (w 0x2802609c7ab04da 0x1df4609805111ee 0x186c60e81e503d2 0x227420d817d0cce)))) (q (q (q (w 0x8c41ed87ab115e 0xc24296836716e2 0x15b42b783a30e1a 0x3274660489d84da) (w 0x15b41ed856f113a 0xe7c18486430612 0x145a2b7c26d0ada 0x227629681b3158a)) (q (w 0x14b444e8ab514e5 0x188244ec2590462 0x199c30d8c1d03ca 0x8c43d58c1314e6) (w 0x14b41b38b71113a 0xf6c184856f1a82 0x2dc412c826d0ada 0x15b4184852d06ce))) (q (q (w 0x15b41cf864304da 0x1022136c30904da 0x9b2184c2970532 0x163c3dc426d99c2) (w 0x1c922b6c8ff1046 0x2a922b7c7b11546 0x3664506867f0a3a 0x230a44ec2db1442)) (q (w 0x87c28a48af9aaa 0x23fe05e88569187 0x1e8a500cb171429 0x29ce1368a158d92) (w 0x3a552c6c90df1 0x2b160678ab58196 0x2f5c56282511401 0x131c5528ac58312)))))) (q (q (q (q (q (w 0x1baa539c40d14e6 0x9b45398795158a 0x29ce02884c7081a 0x31f454e802b1569) (w 0x10241818b56954b 0x183c4d784c91b22 0x1b82562c05114e6 0x9b42048a170312)) (q (w 0x1324539860f135e 0x2b14539860f16a6 0x27cc5da4a7380a2 0x258c35e89330aca) (w 0x90432988a51262 0x129416d85b10776 0x1a0c44d8d9c8777 0x36fc49945b1863e))) (q (q (w 0x1e841dd832b0b62 0x1e6c3d1878d0f3a 0xeee2b6843b07b6 0x15b609684811911) (w 0x2c5c50080cb0c49 0xeee1dd82510ada 0x30541dd838b13ed 0x29cc6c88051099e)) (q (w 0x2de21c5c26d081a 0x5221ddc6831136 0x1796336856d8bca 0xeec327848b084e) (w 0xb6c36184a50482 0x1e6c3d1878d0f3a 0x20421ddc4cf0876 0x229432d868116f2)))) (q (q (q (w 0x8a405b8145077a 0x144412884210456 0x14461ed8ae10656 0xeea329c37f15c1) (w 0x14461ed84f90a22 0x133c159812d08b9 0x2c5c55a8a008cdb 0xeec2888b528d07)) (q (w 0x29cc13684f907b6 0xe2e028840d0716 0x4b422d845f081d 0x94426786830566) (w 0x1d8c3f987f1094a 0xf6c1c587f90f2a 0xe2e539840d04da 0x122c213815d0bc9))) (q (q (w 0x129436185b10c9e 0x1e8c3ce87a105b6 0x10ec27c83db0f36 0x120422d43bb899e) (w 0x93434182b3025a 0x364402884cf0776 0x10341c5826d14e6 0xeee53983db1982)) (q (w 0x1b0c1188aaf0dc1 0x1e8c3ce8051099e 0x3b433544278f36 0x109c22dc24d1aa6) (w 0x116c3ca442787b6 0x9b41c583bb084e 0x2af21c5ca73081a 0x29cc45783db0d92))))) (q (q (q (q (w 0x29cc1ed8cc10716 0x1e6c1ed889c8777 0x109e3d1879d0b0a 0x109a22dc14d001d) (w 0x183c539826d16a6 0x2a3a1c5c3bb0716 0xe2c53987f307b6 0x1e842c18a1a8717)) (q (w 0x23ba1ddc26d0f46 0x2b6217ec30705fa 0xbf4204836306da 0x29521ddc3bb0716) (w 0x142213c36306ce 0xdb467143bb8776 0x2e441c5451186c6 0x17961b18ae08b63))) (q (q (w 0x2cf4504464f8812 0x1e72204c3bb0812 0xf6c20489d7151e 0x36ec2d8857f04da) (w 0x193c471866a8813 0x270a327c24d0ca6 0x36ec204864f007a 0xeec20683db0b62)) (q (w 0xdfc51c438b8716 0x10264568a1a8777 0xab63cd860f0559 0x199c11881e919cd) (w 0xe8c20d8b710e06 0x1022206c3db06ce 0x18dc6ae440984da 0x1e5439185b190ea)))) (q (q (q (w 0x9b43d0858d0f36 0x194e55780508c9f 0x193c361c25b0dc2 0x193e1c5840904da) (w 0xf6c391850f1ab9 0xc7c2c8879b0f2a 0x9b41c58c9d0f3a 0x2cf43b482ac8a1f)) (q (w 0x164428784070c86 0x193c2968c9d0f3a 0x1e541c583db0812 0x118421642ad84da) (w 0x16341ed83910f3a 0xe2c6a087990f42 0x1184207439184da 0x15cc25184b50f3a))) (q (q (w 0x102c1b686bf0366 0xf6c6a087990722 0x1e340f582ad0716 0xdb613687a10ee6) (w 0x60430d824704cd 0x2de44ba866702fe 0x1574532879d08c2 0x7ac2c687970e82)) (q (w 0x38c3d087730f1a 0x29d41c583db0f32 0xe4613682ad06da 0x10263708bb700a1) (w 0x99c0bf8181048d 0x2de4333861b04d6 0x190c1c884090f3a 0x1e340f5836d01c6))))))) (q (q (q (q (q (q (w 0x1d041c5855d07b6 0x16343b982ad0f2e 0x26221b6c26d0f42 0x350423884b51b26) (w 0xdb45c8857f0716 0x168c2144391855a 0x196c1be80871062 0x11845bc85f912ea)) (q (w 0x2f41c8879d063e 0x35043cc8b910afe 0xe2c27c83db0e46 0x120c3c787950e82) (w 0x1e842c68773055a 0xe2c1b686c304da 0x370c470436d84da 0x1e342968471081a))) (q (q (w 0x103c3ce4391915a 0xe0422f847b0946 0x190c59e88e10aa2 0x1dcc1ed8391080e) (w 0x2dc21c8c7c30a5a 0x11c44c9836704b2 0x18b2206cc9d0a5a 0xe44206825b040e)) (q (w 0x9b4156836d0f86 0x2a8c40a42ad8716 0x5f468e436d8e72 0x1afa206ca170723) (w 0x1034207c40b034a 0x2be2214c4c7081b 0x102c35f8887029a 0x10b60c48bd7142e)))) (q (q (q (w 0x15bc1ed842906d9 0xab41c583db120e 0x1fdc20687aa8853 0xab41c584c70852) (w 0xc7c4f28734881b 0x10a6510884311fa 0x9ac0bf81810b3d 0x17e4333861b1596)) (q (w 0x204405e831f16f2 0x10a43a687fd0e66 0x34942b7836d03d6 0xdf4445436d920e) (w 0x17b4007804b0336 0x5dc2cf8bd7029a 0x9ac0be817f0302 0x199c267861b0bfa))) (q (q (w 0x1fcc0f58b790ec6 0x1fb43a487f70f56 0x10341b6890709f2 0x66e156826d07b6) (w 0x131c36f842d0ead 0x10346858784881b 0xe2c1ed819b0f12 0xe2c531819b855a)) (q (w 0x7ac4a68b78881b 0x1eac3f787f308c2 0x1034483836d0fee 0x1e120cdc3db0336) (w 0xf6c206819b1516 0x344c135419b920e 0xe2c17e840e86db 0x66e0cd82ad00a2))))) (q (q (q (q (w 0x19b4644847716e5 0xbf612a8683025a 0x183c663440d80a2 0xe2c321840d0853) (w 0x10a2206c2ad0336 0x53c59d42fd85fa 0xab4206805104aa 0x331a0cdc38b0336)) (q (w 0xab42c0840d9142 0x103a214c0510716 0x93c6b78271142e 0x9dc0c38a5284e3) (w 0x2dcc2bf824f04e2 0xe2c156819b049e 0x81447842718852 0x1445b9824f081f))) (q (q (w 0xab40cd824f04e2 0xbf432142718716 0x1441c582ad04e2 0x20ac67f840a84e3) (w 0x53c0d28cac85fb 0x331c24983808853 0x9c42148050885b 0x66e0cd82ad0716)) (q (w 0x2dc2138c60f16a5 0x10a629685e504a6 0xab2287c3a30a0d 0x10a61c5819b0852) (w 0x1422b7c37f1125 0x2f222f2c57f02ee 0x95459e855108f6 0x124c5d345ed8a5a)))) (q (q (q (w 0x101c31685ed0c4e 0x101419a82550c86 0xab40cd8429080e 0xac63e419b8716) (w 0xc1c669402b953a 0xe2c156c5110816 0x55219ac19b0c9e 0x2a9463e802b177a)) (q (w 0x193c0d5833504aa 0x2e4419ac19b0716 0x144649280508853 0x196c4ba837d1755) (w 0x14443ce8b7908c2 0x350421087990dc2 0xcd41c583db05fa 0x9b4214857f0f42))) (q (q (w 0x1e7422f8a5e85fb 0x2c3c0a9883f0946 0xe2a0a9c26d055e 0x33f2157c26d0812) (w 0x14425182e70842 0x20c4498817d1422 0x118432d866112ea 0x1e64157879d16f2)) (q (w 0xbf4203864302a6 0xf6c3d084290afe 0x54e19a838b04da 0xab61c582ad0335) (w 0x2a9463e842d1901 0xcd40a982ad04aa 0x13ea0a9c19b0716 0x1c8c156c407167a)))))) (q (q (q (q (q (w 0xf6c3cd88ad1546 0x1e541c581530336 0xb9e5c882af84da 0x62448286311b89) (w 0xab4028838b02a6 0xbf61c5819b02a6 0x1b8417e83bb1325 0xab417384711a82)) (q (w 0x14b40cd826d055e 0x772156c38b02a6 0x7f447082af8706 0xb9e29681ab19c6) (w 0x2cf418382591785 0x14b417382ad0cea 0x54e1c5819b02a6 0x1e9c4ab858f10a1))) (q (q (w 0x2c00689bb11a2 0xa2c289851d000e 0x17a20cdc7d7051a 0x163442886d503ca) (w 0x14b43eb819b0816 0x1e4418485130a3a 0xa64005800d052e 0x54c14680070516)) (q (w 0x264007415384da 0x20820cdc1e3177a 0x16442c38819193a 0xab61468da284db) (w 0x1462173c5fb06f1 0x32f40bc42af855e 0x37e06f897285fb 0xc2608188351975)))) (q (q (q (w 0xcd60fe8c110aa9 0x10721c1c19f191d 0x5c21c5c31b07be 0xeee0a680d716b2) (w 0x1692204cb7b08f9 0x104c5af440b80fa 0x7f46088c4a8853 0xc004809e885b)) (q (w 0xc2c18380fe88fb 0x14461d582a1014e 0x1661ac80590c3d 0x40a28cc4c713a5) (w 0x13603e80a3009a 0x17a607f80a90081 0xd407b80a90091 0x8e16780228153))) (q (q (w 0x207a2c7c58f12a5 0x1eaa136c58d04da 0x6a463f45ed9366 0x17ee5a6809e8353) (w 0x1b8a313c09b1169 0x4a40b7464f8312 0x11720b7c1e103ba 0x35420a466d8256)) (q (w 0x372c62589068d87 0x269453b89068ec7 0x14ac19c854e8ed3 0x181431b86a10c2a) (w 0x6444b484230c0e 0x1ec43078d670f6a 0x1d0c2ae89070a82 0x2fc3d782310f4a))))) (q (q (q (q (w 0xce64d2825d0e4a 0x10bc0a28ae70a2d 0x2fc19c849b093e 0x1c9446b86570f56) (w 0x9740d989650aaa 0x14dc5c281c10372 0x1e9c4d289070afe 0x2fe3b482311b96)) (q (w 0x6e44b286310aa9 0x1e9c4d289070382 0xe1c20a43398ed2 0x235c05f877503ba) (w 0x6cc4b2878d0aaa 0x2e1412981c10372 0x1e9c6e587690672 0x16544d289070afe))) (q (q (w 0x64405d85c0817f 0xb6416089dc8673 0xefc1de80a50832 0x171447e85b90cb6) (w 0x2044dc85c70b92 0x2dc062898c8583 0x1ec43a187ad0582 0x269405f8dcb096a)) (q (w 0xce43da42c18b2a 0x1c9411585170f1a 0x1eac20183c50786 0x15d41ed85950582) (w 0x317c69042c1934a 0x326447483631a6a 0x11ec3c682a10c86 0x1eac54285511956)))) (q (q (q (w 0xb043d48413167a 0x1ec43d384bb0102 0x79405f8dcb096a 0x1dd410487050362) (w 0xf6c2ca890703fa 0x33444d281b90aea 0x2e9405d89ea8583 0xb5c12e878d0e4a)) (q (w 0x1ea43828c4f0aea 0x15543b18b3d1672 0x12ec4838cd10582 0x269405f8dcb0f4e) (w 0x290c4e340bf8b2a 0xb6629d8a7c8583 0x47219cc4231029 0x6443ce441985ae))) (q (q (w 0x11d42638d308937 0x1b8c68e86f6893f 0x59c0af821a8a9f 0x1856537897c8c0b) (w 0x1542173c19105cd 0x1b522a8ca85182e 0xb2a3b1c00b001a 0x1e5205fcdcb017e)) (q (w 0x20a23b4cd970612 0x21945ee47c3977e 0x204460482b896a 0x289c16184529063) (w 0x21961be84408587 0xf9c1f28d2f0781 0x288450682a511fa 0x145a152c2db0e8a)))))))) (q (q (q (q (q (q (q (w 0x9ca1f3c1c10366 0x2b3a44ec24b13be 0x1232452c4390866 0xa92456c1170236) (w 0xccc3a288a504fe 0xb6c510867f115a 0x22961268aae854b 0x1b42023c01d008d)) (q (w 0x20bc08e48ad932e 0x238e1f0841a9183 0x1aca477c65b017e 0xe9c2e487e911a6) (w 0x2ac03d85110206 0x14741b481bd00ee 0x144605f80b70f7a 0x199c0be88d31071))) (q (q (w 0x101c20d80491672 0x15d41ed863101e2 0x180400e87bd0a22 0x73a024c7a9017e) (w 0x9ac19e813709fe 0x9040f2863f0b3e 0x2ac0008acb06b6 0x21c2b2856b00ee)) (q (w 0x40c30d88db00f6 0x17142fa86670cba 0xf8447788e313de 0x1d1c3ef80490fd6) (w 0x34c3ee80b70f76 0x180400e877b04a2 0x128c3d480bf1182 0x1ec03b80ac8093)))) (q (q (q (w 0x2d227fc0b70206 0xf6c2ba8077037a 0x5f40238319083a 0x3092288c0bf003a) (w 0x1fac288826b03ca 0x1714308865b11c6 0x34c3ee804909fe 0x2304300801d04a2)) (q (w 0x238a024c7a9017e 0x15cc30c87eb1136 0x2fc0f281bd04d6 0x3c42bb44ff8f52) (w 0xc6447780410fd6 0x1ec08189e70b8a 0x94406987dd016e 0x2fc4608601003a))) (q (q (w 0x13fc6a185118092 0x7412880d30fba 0x13fe02488c10c02 0x2ce40a0854b0fd1) (w 0x2b2c12080350b3e 0x186c41d8267007e 0x1714333865f0206 0x15cc3f588ef11c6)) (q (w 0x144405581e5037a 0x2dc3dd87470fbe 0x743bd80d30fba 0x5f405f87bd0c02) (w 0x1ea402484ff00ee 0x1faa288c8c104a2 0x17e407883e10aee 0x11c03d8319007e))))) (q (q (q (q (w 0x5f403b8511015a 0x2dc05f804909fe 0x7412880d30fba 0xfe41788c10c02) (w 0x3ac1288a1b01f1 0x41466f80bf00ee 0x41401f80eb04a2 0xf3458c403f8ec2)) (q (w 0x12942c28a248093 0x13fe18f8aba81e3 0x14464708b39189d 0x29fc03583cd06a1) (w 0x6946b3822b0a36 0x1596606870a86a3 0x2a9a2b5c0bf1099 0x15ae2b5865b017e))) (q (q (w 0xf02300c3db0831 0x186616d8c590a02 0x1ba432ec10b19bd 0x2acc5f9465f9a0e) (w 0x197c3f582050d67 0x1dec07581d31962 0x22e42d4856b0ec2 0x20e642686bd0fc6)) (q (w 0x9ca359c1e50d65 0x1acc3f58d071566 0x1af441c81e50fc6 0x15ac0758761109a) (w 0x2acc0bb46b38b22 0x1d8435984cd029e 0x1d822b5c56b01d6 0x15ac09080eb10de)))) (q (q (q (w 0x1fac6138bcc8d67 0x280c35e8cb10cbe 0x1d842698591109a 0x2dc35987e301d6) (w 0x20e60758d530cbf 0x14a2460c1b71791 0x1f8426784551132 0x1fac25284890846)) (q (w 0x1b4434989631182 0x1f9c2188591109a 0x8ac11681451072 0x3ac3b084d30cbe) (w 0x1acc3f1856b0242 0x93c68387ea8a53 0x3ac29486b30fc6 0x93c3f585851446))) (q (q (w 0x34da294c0eb0a52 0x161639587eb07e6 0x1c2c374803f04a6 0x3ac118826703d2) (w 0x120c3d484d30ef6 0x14a405f86bd0c22 0x134c241887e8cbf 0x1fa446984da8d67)) (q (w 0x20e629487a9017e 0x20e2477c323083d 0x335232fc65f0d66 0x6040bf8bfb11de) (w 0x1ba401f870b181a 0x1f7c32f87eb0b0a 0x134c3bd87bb0e8e 0x120c29487a9017e)))))) (q (q (q (q (q (w 0x2fc42686bd0cb6 0x21bc3f1403f8a52 0x1d842b58121007e 0x34743bd403f81d6) (w 0x15ae0a7894e8a53 0x79442a89e114d5 0x93c0c382730992 0x1f9429487a90b0b)) (q (w 0x1f92294c0eb007e 0x1634075803f0b0a 0x197e0a08ad08b0b 0x1d1c3ef8a1314d6) (w 0x99c0b0865b0876 0x14a401f884d0c22 0x161446987a90b1a 0x128c21e46b38a82))) (q (q (w 0xdb411881450912 0x1b44308896304ce 0x1acc3f08423109a 0x5f42c287a911a6) (w 0x1ef42a0858d0a52 0x15ac3f184c90fce 0xdb6075803f0fca 0x51424484a317f1)) (q (w 0x1c2c59c855a8a53 0x132429481768b0b 0x2fc368896301d6 0x14a601f87e5193a) (w 0x7a425d84eb0b09 0x9ac29d8bf903ca 0x2134308852902fa 0x1ef407587e10846)))) (q (q (q (w 0x1ea405f87e30ef6 0x14a601f87e5193a 0x82416283670755 0x106429d8553150a) (w 0x3274294847508a6 0x1f9c2b5836d0fd2 0xfc3f284c901d6 0x1ea40be883086cf)) (q (w 0x13241038b9d017e 0x154c104870b0242 0x1fa423a84c908aa 0x6dc2e68ae886db) (w 0x3ac1b681bd0382 0x11541b3877b0f7a 0x1f943f484750992 0x1a64625436d807e))) (q (q (w 0x1fa41b6814f174e 0xdb6075803f0fca 0x17d446d8c87039d 0x234c13586110c26) (w 0x4840be81870f52 0x128c3bd845509ea 0x1324075814f093a 0x5da20cc03f0fca)) (q (w 0x1f94229c4c909d6 0xb0c20c4455807e 0xfc3f284c90f7a 0x3ac0a7849d08aa) (w 0x150401f87e50992 0x34743d442c38b06 0x1f943bd817d030e 0x2d9c3f24419807e))))) (q (q (q (q (w 0x234c42f4455807e 0x79442f45298a82 0x117c294824b11e2 0x315c1618419173a) (w 0x1324075836d0b06 0xd9c3f5803f0fca 0x13240a784c08587 0x2d9a1b6c1870a82)) (q (w 0x3ac1b6856b830e 0x14a21b6c03f0fca 0x3ac0a78b9d08be 0x160c01f87e50992) (w 0x1f9426481770fd6 0xdb43d48391007e 0xdb616183670ef6 0x13ac2ad8b390ac9))) (q (q (w 0x2e1c24e8ba70d32 0xe460be84c90f7a 0x19ec0e3c1c708e5 0x1a840f38a9f0a0a) (w 0x22e4556891710b6 0x1f7c3f184230da2 0xe42239c7e10e8e 0x1f940be8473029e)) (q (w 0x216c43244eb8fd2 0x11cc21186d108be 0x11540a787e3173a 0x1dec05f87a909d6) (w 0x1f9426480eb0fce 0x1f841b387eb007e 0x2b02239c36d0586 0x14a60c384eb840e)))) (q (q (q (w 0x3ac1b687e908e6 0x3aa1b6c03f0fca 0x11ce01f87e50a52 0x12a42d382a70c51) (w 0x110424481230956 0x117c42d8963087e 0x1f8c5ce84230da2 0x3ac22a8145029e)) (q (w 0x1dec3dd87470fbe 0x1f8401f87e50992 0x1fa423980bf0a46 0x1222153c7eb0a3e) (w 0x1b4448b89630ac2 0x5140a787e30846 0x31ac24444558fc2 0x245c4b181e70ac2))) (q (q (w 0x1f8c21186d1155a 0xa9c0be84550722 0x1fa423980bf0f52 0xb0c3f0836d0a3e) (w 0x1dec3ef83670fd6 0xfc3f280eb041a 0x10643f442a78fce 0x2e9c34c8c4b02ee)) (q (w 0xfc3f284c9085e 0x3ac1538431029e 0x6bc1e342a78ec2 0xb0e64c89790a2e) (w 0x6946a983c70a2d 0xb6c4564367835e 0x14d41b3857486db 0x3ac12980eb054e))))))) (q (q (w 0xe4612580ea86cf 0x312c0bb860f1185 0x9a40f288d302fa 0xa9c2418a5b04ce) (w 0x1f941b387eb0b0e 0x3ac0288231007e 0x1dc21e3c3910f52 0x8c41b387eb0b0e)) (w 0x1f8c0a783910f52 0x2b240758051078e 0xe460e0803f0fca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(8,109962371203209),(17,119307213283462),(20,74962256289212361784475776),(21,1094478076094898315),(23,1094495120404078731),(28,71334740848004539675189385),(30,16913399937),(31,117659958911062),(35,7674638256168789745799),(36,8228225255655504830610),(38,1288183428814151699),(40,174),(44,247616118444883924502450552859),(46,8117414157133615882380),(50,103366643605651),(56,1747442836518903826),(58,990894733097410707),(60,4888602985113667842125120987603083),(63,9003105606939157643476),(70,14462634693044667080722),(84,36558171682014199202284711022618157201),(95,1572993),(99,139104530219186),(100,34457706651298201522634779),(110,119859250954395),(111,999919526887243932),(117,117660227911766),(120,563013732679901244),(121,1117014766332076160),(122,56825306493165181198278796),(137,72844311567401956903420048),(142,117660630597718),(143,1819509227992186914),(146,161631833489447),(147,161635054714919),(151,1040432681274515591),(153,123616354697178089867509794),(157,8892398125846535667906),(164,163831125213227),(165,163834346438699),(169,133605495619799),(177,21542994012),(182,8191223666821565898919),(183,58639802162356030840946826),(185,122607359090858),(199,70377133441053),(203,1378133375436873746),(204,1378164161762451474),(205,64986920965243517535568010),(212,842273747041968275),(215,1099011912359174291),(227,59822521210098784730594229708680224808),(251,247607352773361932021327478808),(255,869295345208918169),(266,7505387856700126030729720984199195),(275,8966117539901095993546),(290,122106119917489474559557661),(291,307039355139028683867243692060),(305,1139547611231649980),(306,13208337187768711651403),(310,133053860028530),(312,1121529913583386811),(317,9335124487216131956941),(327,576524531696025650),(328,4132521059414664609826),(329,14794739153262386675778),(338,4722929496052166516823),(339,133055269748822),(342,16376553667),(343,604188189753717388217981264050),(346,8781690634858845749382),(347,126457260597382),(348,76473745663669123195527362),(352,1932107468168159302),(353,626471413319480407737203384498),(357,1974494),(362,139104932921564),(363,139104932823227),(364,139104932823256),(366,6752197464743073595478),(369,9335137998014409965762),(371,34759827416717023030730774),(372,128656552321162),(373,128657491845258),(376,1630361895557636173),(382,71939720379227113057026223),(384,8523395679382683443335),(388,1288131758479073302),(391,8966135553199758000274),(400,58639839069354977142194310),(403,1085494517279613073),(404,4612203994514123972650),(406,626472924403076050965243756749),(407,284756435391235138336974192674),(408,856689267492560266759206354970),(410,136903694672038),(412,9150638968851158327395),(413,12470404365078758055954),(414,12470512451469814947858),(415,188022327369750),(424,1094498969231999163),(425,599233709365912283561411625098),(426,1089990970819895442),(435,139102583701590),(438,576520133112717354),(439,4722929499351238410332),(440,15089887045795543580706),(446,15972311079),(448,16980476089),(449,118209849516179),(452,14564253847),(453,193522637168717),(456,117660429238358),(462,9335146994218279608473),(468,136354006221005),(470,136354006220952),(471,316950131222090942203143422018),(472,74961592138866218084008086),(474,16443203738),(475,70374851797017),(476,8191340768109532520602),(477,66195588530440015264800907),(484,8154375214670621786268),(499,16309174461),(508,2515266406971510306941989988876316),(509,1139544312226996437),(516,8855486620552499224726),(517,1842008533760155671),(518,1139544312428060847),(519,1085473625686270105),(530,1010270902270517682980631920690),(531,69521425977623634031214786),(532,8486488680434569994374),(534,1121528813870047398),(535,16242229475),(536,16242262243),(542,76473450493255290010960048),(545,869298094524981393),(549,128106460790951),(552,69823841904471627846181014),(553,1085497817961980074),(556,1089998668676251814),(557,7158178969948368552070),(561,1116998822742171768),(567,13282160193960348811304),(568,121510666248348),(574,117657945956491),(583,15089945614032249954338),(586,869297544366366874),(587,131406874632330),(589,8855274888140710928435),(591,136905372786883),(592,1058470171944280203),(598,309521583996843522005056110626),(599,13208413748962376736809),(600,1085484072456175761),(601,13429788193594314154028),(608,76171477306280565729444016),(609,9298240007917839073450),(616,576529479565533244),(621,576527280340738104),(626,139104530170044),(628,139104530301116),(629,136902151200944),(630,8892402630545473134762),(635,8154397742012795330696),(637,136905506881719),(639,68727060914224),(641,13651113095330339184727),(643,139104932790425),(645,136354341593271),(646,183624683593798),(647,139104932782233),(648,5132066197616877846160935923237048),(652,1121528813870252208),(658,873796744135131270),(659,1675405039932162132),(660,1121528811319943343),(661,112443752373287390525800498),(667,1121528814205984976),(671,1139545409590984898),(678,925761),(679,1116998270368276528),(680,616567892931446430686386995394),(687,8855301932278463569979),(693,132504104591530),(694,224854020554795),(695,76473745663671322218782898),(701,8121098305),(702,3539072),(711,1139531660124495928),(713,139104530170013),(715,213859441066002),(716,1094498968963309715),(717,216058464321554),(718,27203266172774358056132626),(719,1747451633954258978),(720,282280554242609088729612304402),(721,222655534088210),(722,224854557343762),(723,1842027226129039394),(724,3449143),(725,71633577687600390967099440),(726,3514655),(727,3547451),(728,70375925571613),(729,1842008535437951003),(730,133605092679833),(732,3449113),(733,3514649),(734,3547417),(735,513446645296685083),(736,391843957598208026),(737,3514653),(738,3383583),(741,1121530462063755417),(743,1769969632091111458),(744,132504104624303),(745,1805998429110075426),(746,10552573523844911292438),(747,4722884429816101527578),(748,1004405532986228875),(749,1328616868608802850),(751,3186987),(752,103912439291952),(754,14966718634),(756,4462667441651496664702395689869452),(757,72846562277375322143342768),(758,103371201222221288014610454),(760,599232500440088165882096926854),(761,3350835),(763,34758831188952051322503190),(764,576511335207223318),(765,589324142983486947894005784722),(766,3547447),(767,9298276032309361516649),(768,9335174015264878207062),(769,3416379),(770,1414190210337841178),(772,14942313105852063088706),(774,70374583246870),(775,15705358563),(778,1116998272919207993),(779,7302553858654636807934968194465862),(780,896373164769245056595105497114),(781,3547457),(782,3219821),(783,30226244885683271100547090),(784,9335174031211019157688),(785,1657393389933256808),(786,124804368777350),(787,64986847178252377344000064),(788,15052993570294320398402),(789,114852675792886373922201692),(790,76473745663655377353769117),(791,9335174029561080250551),(792,121510599205058),(793,80273610948643),(795,3514715),(796,3481935),(797,3514703),(798,3187027),(801,1139532215182966941),(802,73148756843296081651089613),(803,4722884447410435317782),(805,1048689),(807,1085473075192258624),(808,414381199000559638),(809,106115489833105),(810,94909458278090400059498522),(811,121510599155912),(812,80273610948675),(814,869298093920821393),(815,277330306866276256178432737314),(817,106114683740217),(818,80273610948709),(820,129204361674891),(821,136902151209120),(822,8781690634857772146863),(823,7158165463548002771082),(824,76473745663678469178458306),(825,1139547611030438067),(826,1121530462130938039),(830,13429734148749316948029),(831,3416427),(832,3948044635120968810538),(833,73449401725068867697614982),(836,1035908187906162790),(837,33853944816841030470271010),(838,1612380482799722566),(840,1089951383434608754),(842,8892402629995650211985),(843,576522881958805552),(844,16443203754),(845,14942425704639981224002),(846,30225580726320028983771163),(847,3416435),(848,3449203),(849,35063091961364546388115530),(852,116009685147786),(854,1080944184179867760),(856,68723436568605),(858,702641815480746012),(859,1085494518957662409),(860,1116972981198831736),(861,1053922586415644778),(863,1139544310817661106),(864,74962293209729256948105416),(865,1004420377198420115),(866,37480832969660159133810722),(867,1121529914053157080),(868,1024091),(869,1121502421899804825),(870,576529479028670524),(871,66528238960720),(872,3473536),(873,1139516821147484313),(874,80274013634694),(878,238050374803478),(895,8966117537701804040339),(911,1121529913046376658),(916,8389353552),(926,76171219038350535755956427),(930,4722776358269995270214),(940,15385679000908801253435),(943,6973711533054328791094),(945,13087408262),(946,1288079527045980215),(947,134156727763091),(948,1288149352678916118),(969,963872585308356635),(993,8043645193033968222264),(1029,576527280542064665),(1042,1094495120471548102),(1043,183626025746502),(1044,981890282352779328),(1045,76473450493254741261877436),(1046,196819561537571),(1047,12953297049),(1049,4612208486566060294173),(1050,157236270161942),(1051,10552654622728702066710),(1053,3449209),(1054,72846562344924362912047160),(1055,1094503917638443206),(1056,977399330331181209),(1057,8590688336),(1058,8590680093),(1059,1693419988130340967),(1060,1035947773545725979),(1061,2892063),(1062,3383424),(1063,114852565094406983399596124),(1064,70376865300536),(1065,2891904),(1066,1048656),(1067,157233853972505),(1068,96723215973969597569703984),(1069,3481959),(1070,4722884455657577693222),(1072,66528239034471),(1073,38690090808156164995727385),(1075,465561775549407417097021457150760245018658),(1076,1094495120404332698),(1077,576522881690370096),(1078,3547423),(1079,129205167055014),(1080,828762948495417479),(1081,1080983767806247005),(1082,3506304),(1083,576491542320398358),(1084,2351232),(1085,1139547611231699133),(1086,1089990971155439762),(1087,1139547611030438076),(1088,108205613165563492789141574),(1089,8191322754810601742471),(1090,226507516149825),(1091,8965991420966902775942),(1092,34458075451054093767082002),(1093,11437526296992653131814),(1094,9335151500016058122428),(1095,1139543212648366288),(1096,1121523864993988761),(1097,1139547611231568050),(1098,9335137999664885547210),(1099,963850593868234838),(1100,12550873242),(1101,3514721),(1102,869297544769233071),(1103,3394561233270834855965),(1104,16040878255),(1105,707150362641645626),(1106,869297544165040273),(1107,11806492736650255753272),(1108,2842939),(1109,1292566082363932698),(1111,138555110064257),(1112,981864992377716826),(1113,1134987379708313724),(1114,864771402066083904),(1115,837749804301860922),(1116,3440768),(1117,122060556427459),(1118,71938244446040934287818886),(1119,2629943),(1120,1139542662825083059),(1122,252231818252861462),(1123,3449175),(1124,2810143),(1125,47833453879322),(1126,3383639),(1127,2547999),(1128,819735405792378934),(1129,9150548936445525671993),(1130,1040432131183337622),(1131,1139532216458084546),(1132,1855553423341944936),(1134,1121496924475826326),(1135,14315123807345938333762),(1136,1139547611231617208),(1137,193522637447259),(1138,1139516821147631770),(1139,846779546229497995),(1140,103366643826827),(1141,8781708627814328426662),(1142,122060220686486),(1144,1085473625686343855),(1145,1139547611231699122),(1146,1085498366039531625),(1147,127005875372207),(1148,131956025802833),(1149,70374113493062),(1150,3416411),(1151,1288079524898250777),(1152,1135013220848730224),(1153,1139547611231748312),(1154,1139543212648169648),(1156,136351656714294),(1157,136903694721208),(1158,8523265060698026549423),(1159,11806492703664504242205),(1160,1044962120432017583),(1161,127005875364010),(1162,1134992872366907451),(1163,70373106745392),(1164,68723839205405),(1165,8929061886975671803965),(1166,130857387450534),(1167,95667310641286),(1168,66196252509633430609363084),(1169,1071959527463968907),(1171,1035930179346415643),(1172,16644964481),(1173,103366643867818),(1174,842274297670213779),(1175,1085498366644265136),(1176,3481969),(1177,13356005721448725102683),(1178,130853629116465),(1179,6494024117452704669832),(1180,3689646076509257220114),(1181,13872528070710057934904),(1182,35738087718941),(1183,9150639008432972570679),(1184,7505041265227561212034497792335922),(1185,1116976274834137143),(1186,139104395952333),(1187,4722929499351238279228),(1188,4722659249834464329753),(1189,1071985919098314891),(1190,1589841045326987320),(1192,1071985916481241263),(1194,1139544862318485724),(1195,1116999922856960055),(1196,13651108582383788974135),(1197,76472749431397803013767362),(1198,213858904277035),(1199,139102986403957),(1200,8966117539901095764115),(1201,3481963),(1202,16980476124),(1203,139104597278913),(1204,11585073225236054728730),(1205,1103514963975757970),(1206,562985691509047338),(1207,576519582752784426),(1208,1085498367650955313),(1209,122060489121946),(1211,108208048433055081740124230),(1212,1139544860908855483),(1213,14020088508102268911676),(1215,981886977240703003),(1216,3449191),(1217,7084252354570109820987),(1218,999917328870465671),(1219,995414828352340162),(1221,1067475172176052429),(1223,8634112159971199967296),(1224,1139540462862344349),(1225,9187577558973267247304),(1226,1071985915675852939),(1228,72846599211377172497481862),(1229,12953452704),(1230,30225580726326077036003368),(1231,1094477526070509718),(1232,103375628089504463476916294),(1233,134702725046299),(1235,23622975553),(1236,103916131205270),(1237,1094477526070411414),(1238,8966117539351138853014),(1239,133605831188693),(1240,999917328870744214),(1241,1540294300586926102),(1242,19261292636),(1243,999919527894032538),(1244,157236001456153),(1245,1094498968359362743),(1246,101167351931027),(1247,414381198463688726),(1248,68727597850680),(1249,1048668),(1250,931039717589282765553613455432),(1251,1540294300586926150),(1252,1099011915513651410),(1253,8634076146574324023500),(1254,136905573990589),(1255,1441220604597829661),(1256,111225898316026437949849648),(1258,1121523865061171353),(1260,576508586428514326),(1261,869298094524833945),(1262,30226503189645946920697890),(1265,931027632500577751654765961241),(1267,70374113099798),(1268,157234122432534),(1269,47833453641753),(1270,1558314196654440474),(1271,576511335945879578),(1272,450391851527397416),(1274,1657386792527913033),(1275,16309305554),(1276,139104932560989),(1277,68723839270941),(1278,999917328870719511),(1279,134156727763129),(1281,8590147606),(1282,70374851321878),(1283,138548935262336),(1285,1121530463943221474),(1286,576519582350270546),(1287,576508586428514329),(1288,202317723697256),(1289,23623311433),(1290,138550948094010),(1292,3394610782212651966506),(1293,1810560),(1294,576493741612089370),(1295,1139516820946157725),(1296,3408000),(1300,70374583222294),(1301,70375657103382),(1302,70374851567638),(1303,8590958621),(1304,999917878962077719),(1305,1139543212648112304),(1306,576529479565672540),(1307,869297544769020057),(1309,74962256325246109491986630),(1310,1139516820946133145),(1311,70374583222327),(1312,139104932790456),(1313,3514711),(1314,139104932823228),(1315,576493191252230170),(1316,106114684551321),(1317,299613227610234533880162254882),(1318,1094478076094660755),(1319,999917878962176135),(1320,1396163716999209010),(1322,69521425955105635693035714),(1323,8781713157805590683853),(1324,133606435250386),(1326,297269464196800530),(1327,7584186472),(1328,307044495029306091031447011394),(1330,16175161566),(1331,4362567728),(1332,157236001693722),(1333,70376865202232),(1334,13208413754460270772294),(1335,1116992773347090489),(1336,116010826260627),(1340,71939757254709658328088714),(1341,136905506963639),(1343,133605831123122),(1344,136354072633434),(1345,1094503917571096746),(1347,1139547611231781084),(1348,71939609680754869359984774),(1350,16175128798),(1352,7464550728467797836682471907729456),(1353,130853696299051),(1354,12685074598),(1355,409863304178434077),(1356,986394433816969373),(1357,1558296054712639547),(1359,123617277192009961460531234),(1360,7383693401798483610300883088785451),(1362,73449401725068868234485894),(1363,23623368817),(1364,133055739748507),(1365,15089909585234157207586),(1366,70373106712624),(1367,869298093920854161),(1368,106115422748825),(1371,75264635322574957228515506),(1372,1139540462862344379),(1373,563012083009585200),(1375,76473450493254742402875596),(1377,8966104026352293486731),(1379,70373106745400),(1381,1751936542622105623),(1382,1666466560019808338),(1383,576524531696156754),(1385,133605831155925),(1386,9150666055327894225062),(1387,106115221422237),(1389,139104597278905),(1390,9335151511563212128460),(1391,940909693458729988909940834361),(1392,136905506832571),(1393,68723839295536),(1394,1085473625686147217),(1396,623997044324505297010971574448),(1397,8892402627796627103889),(1398,1139540462862295197),(1399,1139516821147566234),(1400,1089968428347703360),(1401,1085496717980950733),(1402,65288783368158364753363089),(1403,8781699644807752057007),(1404,132502896590993),(1405,1121502422637977753),(1406,15973703895),(1407,139104396075228),(1408,9335052420824926757018),(1409,1085473625417654417),(1410,100957481266341228285886534),(1411,7674768884197953249416),(1412,1058449279075868826),(1413,986391685037965469),(1414,414366903805804573),(1416,12550750362),(1417,73450914551754191149826242),(1418,1396214294534086678),(1419,846779546028187787),(1420,981904030141407378),(1421,188023401275474),(1422,16980345011),(1423,72846562344937014410477767),(1424,104580717454782197068726298),(1425,599233709365916789913845137612),(1426,1094477526137757862),(1427,9335137998015349522633),(1428,995415927595483293),(1429,3911160127781303812130),(1430,8781704123664878059658),(1431,1085498363825406097),(1432,9187564043226314096814),(1433,1139544862318362829),(1434,100617327788182),(1435,12282282134),(1436,1121515617918664857),(1437,133603280773290),(1438,1121515618656944322),(1439,136905372786904),(1440,8670987648018593210506),(1441,972895730300797011),(1442,616566986126441793166587379906),(1443,136904768413846),(1444,1441220604597854256),(1445,102816619405466),(1446,1071957328373563527),(1447,10402922518),(1448,3506241),(1449,136905506963643),(1450,103366643761299),(1453,114852675792886373519163437),(1454,8486502191235264069766),(1456,1094498968963571890),(1457,133605831172311),(1458,102816082509963),(1460,1040432681274695830),(1461,64684099083895969310842941),(1462,9150404801458388541468),(1463,601708682750118334242934653132),(1465,1139544312495554748),(1466,11437499272096421175334),(1467,139104060145843),(1468,23623245916),(1470,8781690634855624401031),(1471,1135043460169924701),(1472,1094492919300546707),(1473,13651113095330943262770),(1476,15772115115),(1477,131957033582809),(1478,188022327492663),(1479,1958123),(1481,1080966175620202523),(1482,8855274910680431263771),(1483,193522637447197),(1484,73450729886136376067539078),(1485,129205167063215),(1486,9298244511517399384240),(1487,132502963740838),(1488,576527280542285880),(1489,8966189605742276296870),(1490,1035945574924869696),(1491,12550873258),(1492,100617059221639),(1494,995415378779332754),(1495,138553096110173),(1496,203417369329699),(1497,981886983817895994),(1500,73450730043779953600913542),(1501,8634076146023963771018),(1502,968374537145409671),(1503,4362567736),(1504,1135040156668993653),(1505,1139547611231781052),(1506,8486321992267675230262),(1507,869297544768987281),(1508,1139544862251368636),(1509,76473561182700542774075563),(1510,9335133471323024908448),(1511,139100771729578),(1512,1071983716652630151),(1513,8781708649256550097071),(1514,67103352950441142543122578),(1515,1071983716719779975),(1516,1071953480082710663),(1517,138555109884024),(1519,9187527987483609186358),(1520,1121530463741853880),(1521,4362534960),(1522,7302553858654636807934968194588744),(1523,12550758539),(1524,16443203723),(1525,129204428857483),(1526,9150621010532305518720),(1527,65289410570967669760229521),(1528,1139531114798727325),(1529,1139516821147680944),(1530,1121528814205984944),(1531,914332989407846546),(1532,139104932954299),(1533,753729),(1534,1139544862318485692),(1535,1558304301117038618),(1536,128102769434758),(1537,282280554095035138888916336658),(1538,72846525446946367144100034),(1539,139104060145757),(1540,16913465473),(1541,1121502422369714342),(1542,35737819283481),(1543,1135035757280059467),(1546,15503966383),(1548,96768768655403),(1549,15772401839),(1550,175926223011896),(1551,9187478466036227449016),(1552,102265051635847),(1553,131953609809974),(1556,999919524135018579),(1557,16107307089),(1558,13208386729564038815782),(1559,139101174431920),(1560,139101174423728),(1561,106115490046128),(1562,16175055023),(1563,8781704123664945242247),(1564,130853696299047),(1565,1135033558256771143),(1566,307039356319764441215623823388),(1567,138555109376144),(1568,563012083009683516),(1569,75264635363083714307678375),(1570,133605830647955),(1571,75264635363083714307678358),(1572,1040432130981437511),(1573,1121530463808970936),(1574,8117414157133615931532),(1575,9187577548526832779416),(1576,13355960682153648021546),(1577,9150639029324163661929),(1578,1558304301049856026),(1580,1630361895557619754),(1581,1135012665455501376),(1582,1085496715363352751),(1584,122607359090854),(1585,58639839069355527435075730),(1586,9298249016208954138736),(1587,9150566931049000927325),(1588,7121289990348647784615),(1590,9150404784419448447030),(1591,6936818046012461760659),(1592,13872496542763753201720),(1594,1094495120471548039),(1595,1842008533760188443),(1596,8191345281055143190685),(1597,8966104026351018393747),(1600,1094477526137757831),(1601,2292159898610926742703634253226018),(1602,8191349782456284315798),(1605,1058470170803429546),(1606,999919527893614667),(1607,968375087236792467),(1608,1040432681274720431),(1609,563016481593065532),(1610,13208413754460270772299),(1611,11437499272096421175318),(1612,139100771729562),(1613,1040454121281675399),(1614,139104932995265),(1615,101167352037523),(1616,119857236893723),(1618,1139547611231748280),(1619,8486484121854260568154),(1620,842270998598467723),(1622,1139516821147631786),(1623,8781686107067412504710),(1624,117659959230487),(1625,8120926288),(1626,991324),(1627,66498447197151379519078544),(1628,991312),(1631,1094495120403939478),(1633,1396163716999208998),(1634,1288061932712206361),(1635,139104530219195),(1636,11806492703664571342873),(1637,122060287959235),(1638,1819518574713471015),(1639,968380582781444234),(1643,76473745663672971553325268),(1644,36272091640008663909163026),(1645,1139541007517220970),(1646,100617260572822),(1648,1990851),(1650,27808651491857247890653210),(1652,76473265958251212253388978),(1653,1441218405574606873),(1654,1630397080600928330),(1655,2434178864865948503441732975075362),(1656,128108541304966),(1657,15053106169082238533698),(1659,1116992772810219577),(1660,103366643630227),(1661,1058472918575931567),(1664,138553096011869),(1665,1914089222441812010),(1666,1135029712113606742),(1668,576493741612023834),(1670,68723839295544),(1671,563012083009732650),(1672,9298239962829606625341),(1674,1080983767806246939),(1675,96768768688167),(1676,136905506881729),(1677,1751936542890541083),(1678,66524816007216),(1679,9150548878163557408816),(1681,15052993575241854238749),(1683,102816619372694),(1684,806214706070511642),(1685,206716776947813),(1686,981902378725490711),(1688,130857454854339),(1689,70374851715098),(1692,103915728142401),(1693,2535548816574497813508442351271970),(1694,138550679658550),(1695,837769592356388891),(1697,6789122481387425939592),(1698,104581381609640741120475162),(1699,9335043381186522202265),(1700,139104396075101),(1702,1657395039200673840),(1703,136905506881689),(1704,1612345298024849446),(1705,133603280773274),(1707,72539681625894416395108392),(1708,1135035763588415581),(1709,16644964573),(1710,190222692999197),(1711,12766200843584865525818),(1712,8633945489401927565418),(1713,1121523864994062489),(1714,1139544862251368641),(1715,16309305533),(1716,67405547493827958780666004),(1717,8043627195683594010770),(1718,76473745668169972097417368),(1720,1080990361923018823),(1721,139104932790455),(1722,12987642871353170952312),(1723,1135039057962598493),(1724,869295894964707473),(1725,16174686353),(1726,1085473625686122641),(1727,1585405621930426496),(1728,1558296054712639514),(1729,1135026965348057115),(1730,1117012018358452376),(1731,1022435325195247754),(1732,106114617442449),(1733,9298276038914215903288),(1735,576527280341049400),(1738,7505115550093248009750285254524978),(1741,1085494516071653521),(1743,931007081019916751981895352376),(1744,1288077326143430681),(1746,9298240006267967332527),(1747,188030850195478),(1749,9150666051479267565734),(1750,9150666051479267631279),(1751,106115154313373),(1752,1062978719843737770),(1753,16174817440),(1754,1080970025320702080),(1755,102816686727334),(1756,1116998822339666040),(1764,131954280988736),(1766,11437526317883373985814),(1767,106115489857681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130460a8af706a1 0x1442648177029e 0xfc3f28367054e 0x254413843c781d6) (w 0xf1c23a80510992 0x3ac153803f0fca 0x8a40a7860e84e3 0x1d841e3c1a516a6)) (q (w 0xe4407582a708ea 0x2ab21c8c03f0fca 0x1440c387a911a6 0x161c138817d0722) (w 0xfc3f283670fd6 0x1ea468f877a84e3 0x2b840d780488723 0x354c1c886c70a62))) (q (q (w 0xfc3f2818702fa 0x178407582a7182a 0x5f41b387eb0b0e 0xfc3f281870f52) (w 0x161c69c87a88093 0x1f940c383670fd6 0xf1c68f4391807e 0x61c3d480490722)) (q (w 0xa9c01f87e50ef6 0x1263b0817d01d6 0x3174153c4c91739 0xfc3f2836704e2) (w 0xfe07587610092 0x1df43c1833318a9 0x3ae53687ae8093 0x278a138c1471271)))) (q (q (q (w 0x63a1b3c6110d5e 0x58449c418f8b0e 0x294135804d027e 0x29611b86cc809b) (w 0x4fe1e88bf707a5 0x206a1c8c8a500a1 0x147405f87b31016 0x1c545e48c3110fe)) (q (w 0x24ac693814f02d2 0x6744d443c784a6 0x4a43e7832087a3 0x33c356432187a2) (w 0x319441940cf8196 0x7f43d981af1036 0x20740f281f9037a 0x1fcc1f4816f0e6a))) (q (q (w 0x67447386ad01aa 0xf441e3881d0f9e 0x4a419080cf0e6a 0x6be6348c6e82df) (w 0x5be0b7819d03c5 0x1844026c04d04cd 0x21d442685bb0b5a 0x2fc3ff874f0f9a)) (q (w 0x1ec0fc83218f66 0x7ec38a816f03ca 0xf4605f8a02878f 0x1ec11780b70496) (w 0x93c45743e982de 0x5f41dd40f381e6 0xf4468a89171776 0x14246ca832b04aa))))) (q (q (q (q (w 0x5bc03d88b90d42 0x204440484230462 0x1ecc05f8819099a 0x6342bf84cf01e6) (w 0x5ec1f481ab0442 0x24ac0b783e903ae 0x94c3578d9e81e7 0x19bc38a81f3109a)) (q (w 0x2fc10f881b078e 0x1f3c079814d0f66 0x1aa430789ba82f7 0x5340a78b250256) (w 0x884125817a8443 0x5ee079816f078e 0x1c543d981f30641 0xeee1e38db68643))) (q (q (w 0x1ab404781af0641 0x1ec0bd83bb0252 0x5bc1e3814d1036 0x28ac40440f381e6) (w 0x5ee0b7807b099e 0x320411081a90d59 0xad2110c3c702de 0x28ac404812b16fa)) (q (w 0x10c41b9816f00f6 0x1ab20bdc17b0442 0x1f92110c0990136 0x5ee0b7822102f6) (w 0x53c0d48b4d0d59 0x5ea110c16f099a 0x6ba0bdc221017e 0x1ab40ed8c430382)))) (q (q (q (w 0x3cc0b787cf0a4a 0x546db41af878e 0x5ec1e3816f035e 0x5ee05f8a20802b) (w 0x3cc1e381c11885 0x540a682290776 0x561dd816f03ae 0xdea079c23719c9)) (q (w 0x1e320a6c9c71a5a 0x1e720b7c7a103d6 0x291a0d7c7f3018a 0x7e444e42218322) (w 0x159c1af85268643 0x213435e8237014a 0xeee565859e814b 0x2fc1dd869d1405))) (q (q (w 0x8cc0f383bb84be 0x2134308826904d6 0x99a1e3c25f017e 0x4dc09e81cf041e) (w 0x1cda133c25f017e 0xbec58343d18176 0x10660408a2c87d3 0x15d222ac10517dd)) (q (w 0x24c16e44738d32 0x12a631885ea85bb 0x247a291c4cd17a5 0xf1420a4527899e) (w 0x270c6148378878b 0x1daa2adc8b9118e 0x17b43d44565802a 0x2e0c3f845858f6a)))))) (q (q (q (q (q (w 0x17861b283548b9b 0x17ae3d98d1104d1 0x178643e85e10aa9 0x1422f6c14f1b61) (w 0x30ac65943218642 0xe0461888f1030a 0x54a1c0c57707b6 0x2e822fac57f15fa)) (q (w 0xf0c03f46138b1a 0xe0203fc9af0a26 0x30ac34b438184b2 0x30c40c2817d0b1a) (w 0x96425181f911e2 0x23c40c286f30702 0xe0612c81f91862 0xe061c08db91861))) (q (q (w 0x3684318c84b172d 0x1fdc20987e90e32 0x1a5c08581fe8d2f 0x1ce20ffc6f7030a) (w 0x270a0ffc1ff08c6 0x208c1f084639812 0xc843d0882303fe 0x33720ffc3811812)) (q (w 0xe0423146a98342 0x42437c446380a2 0x118c1f08baf1b5e 0x118e02883810766) (w 0x36b2359c31f1039 0xcd433481a10862 0x19a60fc812b1922 0x1b3636889311521)))) (q (q (q (w 0x5f40c281690986 0x10bc1c081ff1252 0x6cc0d08c471866 0x7745b485d1036e) (w 0xe060fc857f03c2 0x1bcc2308c2b09c5 0x24a437786d11262 0x6140c3817d03fe)) (q (w 0x61c01e8db48987 0xe1c0538d6c89c7 0x130c2718d730a76 0x9be1c081f904de) (w 0x1cc42ea85870c61 0x138e1908799101e 0x175651587931405 0x95c27183211812))) (q (q (w 0x1ec1378c3104e6 0x1e8a318c1f90702 0x30ec38d89eb0176 0x17542c3873b0fd6) (w 0x138c3188675014e 0x30c41c0807b0642 0x9bc13981c104ae 0x251c3fa44e383f2)) (q (w 0x7fc2318c090ff2 0xe1c68283e70cea 0x138c1b98413071a 0x9cc11882570382) (w 0xe040fc826f1862 0x118e334800e84df 0x327c1c08871014e 0x15fc48e88f7030e))))) (q (q (q (q (w 0x138e0fc826f0256 0x7fc6158bc10d9d 0x87437041ff88be 0x2dc20f86670b5e) (w 0xa7c01b80fd1856 0x19d462784790756 0x124c2b9803d03fe 0x2cb40a2891108ba)) (q (w 0x27c23e85fb002e 0x61c64f890d0642 0x6840da81b7031a 0xe04271810d1922) (w 0x4ac2bf88f7030a 0x118a04fc1f904de 0x61c04f83870136 0x4ac48e88f7193e))) (q (q (w 0x7e42bf838104de 0x24345f084c2813f 0x36cc13c82750382 0x14404fc1f9013e) (w 0x1ec69481dc83f3 0x14c415784fa83ff 0x9e2137c1fd0342 0x127c3e742af830a)) (q (w 0x2c7407683c88703 0xf261278cad15de 0x280a231c53b1ac9 0xa2c4dd41ff83fe) (w 0x194249c00f0c4a 0x19c24b89ba80cb 0x2e620d4c0090352 0x26ac62288a1089e)))) (q (q (q (w 0x6ac00281a903c6 0x14426484f48353 0xa7429c888c889f 0x130e0c484f4892f) (w 0x138e189832f06ed 0x2d841a484510c1d 0x1756648805088a3 0x2fa2fdc2551615)) (q (w 0x7e405f426d84da 0x89e20982268c63 0x1fa334c52d0a25 0x161c5cb407f8bea) (w 0x1d1e0fd89bc8dd3 0x25123b0c4c71331 0x14214477187fe 0x16262c488a68853))) (q (q (w 0x238a3bdc4cf17ad 0xac03247938b0e 0x1962c88aa68057 0x13423f0c58d17d9) (w 0xc1c32244d18b0e 0x202e14d88828c8b 0x109a418cccb14a9 0x45c5954427853a)) (q (w 0x197e21a865e9067 0x16241cc587145d 0x41405440598506 0x5361b9814c8153) (w 0x17aa197c283065d 0x165426d45eb817e 0x1e6082807889b7 0x9a22cac58d0d99))))))) (q (q (q (q (q (q (w 0x125a366c25f017e 0x15043f044978532 0x212e2c58d8e8fc3 0x2afa14cc299084d) (w 0x160c1b74427898a 0x160e0fe862e86df 0x2d12317c5910c95 0x104c5b7464b893e)) (q (w 0x1e6068807890bf 0x2ba2432c3a318e9 0x93c161488388ea 0x227606b8ca88587) (w 0xa842ba83071785 0x229e296847904a6 0x2b2456c1051899 0x3bc457c0351082))) (q (q (w 0x41400e822b115a 0x22b604a87c10dd6 0x142a461c23b16b5 0x964272450b83f2) (w 0x234e650897e89cb 0x6dc19a8b8b0aa5 0x14404f8c150402 0x5b246dc50b1816)) (q (w 0x27c60a8be10382 0x142c10088db00a2 0x2cf41928042813f 0x9e005847d004e) (w 0x4340138c1b02ad 0x77433a80a70046 0x4a42e882570382 0x13240fc817902ee)))) (q (q (q (w 0x1440c3827911e2 0x142c100809f0642 0x127c26388828047 0x27e4a68792804f) (w 0x29e38680810ef9 0x5b638d80810f15 0x38406e802501fd 0x3760f58bbe804b)) (q (w 0x1fe20fcc0c518a9 0x2045014201981e 0x5be0b787728643 0x1e143d981eb1035) (w 0x19d6317881a8a17 0x162206ec0dd0fed 0x236e3fb888383d6 0x1eaa342c6dd0d09))) (q (q (w 0x5b2471c7b90e52 0x22ba0b6c0a70e52 0x94434180ff003a 0x41403b80510bea) (w 0x6f41c685168d07 0x22be0d08c9111aa 0x17d458e856f05b1 0x280c2df88768adf)) (q (w 0x9ca473c0810832 0x34641bf83e71202 0x23be2c885870ade 0x23ba480c9671045) (w 0x161c2fa8901040e 0x14d441148ef8b1a 0x163447789078a62 0x42439d48ef8b0e))))) (q (q (q (q (w 0x9d40408a050df2 0xdfc1d183e70e36 0x346410387f90f16 0x243647784130ade) (w 0x1fe427c81ef11cd 0x42c6c448e78fb2 0x1c6c02886f91223 0x24044b3878b11ce)) (q (w 0x23bc2fa8413121a 0x240608586f891cf 0x184c37c8109175d 0x9d4480871b03de) (w 0x14d40e089070f16 0x104c473851d037a 0x214e4298d7e91cf 0x270a480c10b0ded))) (q (q (w 0x247e12b890d975e 0x247c4e18653175d 0x104c2ae88530aba 0x27b2329c8e711de) (w 0x16b43b481010622 0x2ebc42188750c6e 0x104c32980bf0aba 0xe601c884090a7)) (q (w 0x1cb43ca88f9113d 0x15745d788530f56 0x6240be86530826 0x8d42d5485380a2) (w 0x1e543f988f912ca 0x2fc3d587f90e5a 0x6e40df8d688b57 0x2c742ba8517113f)))) (q (q (q (w 0x2a5c3d148e78bea 0x16ac47387b90e76 0x194c2fa841310a6 0x16ae028818902fa) (w 0x104c2d585351219 0xe22d5c653017e 0x2bc05584bd05d6 0x1a646708ccf029e)) (q (w 0x6f40e1853517d2 0x1440c485f50826 0xd3444f8d6a8073 0x16ac0d280390a2e) (w 0xe3405840398826 0x15d448642eb86fe 0x17d420983e7097b 0x12f22d5c653017e))) (q (q (w 0x104c2d582eb037e 0x16ae32980bf0bea 0x104c2d581b90979 0x12f632980bf0bea) (w 0x210c308831f0bd5 0x12f429a8baf109a 0x104c0c480390076 0x5f40288653017e)) (q (w 0x2ac1c380b48073 0xdfc1c680b28077 0xec0e181b50a2e 0x1b8c49e86e08077) (w 0x2d632980ab8db2 0xd346b481bf1ad5 0x104c05a81a50a2e 0x194c01c810f02fa)))))) (q (q (q (q (q (w 0x2bc1d08020897b 0x2fa46b58ccf000a 0x7040e181b70826 0xec25e8ce10156) (w 0x194c01c810f02fa 0x2d41a68d6a8043 0x6f40dc81b10a2e 0x104c0be80390042)) (q (w 0xe6048806e8043 0x2ebc01dc0bf1385 0x2ae329841300df 0x43c055853511cd) (w 0x1a043cd40b58ca6 0x43e42188f91432 0x43c5d98ca11a11 0x3c0a281511666))) (q (q (w 0x7c00e81770542 0x1084195834d05d6 0x8c412981b9037e 0x15d406386bf0a2e) (w 0x17d4209857f163a 0x840288653017e 0xea010c2ad016a 0x8405acbaf0ca6)) (q (w 0xd343b340218826 0x8429a806e818f 0xea010c6530826 0x14d42ba82310f86) (w 0x17d420986150156 0x2d2010c0210ca6 0x8620980210ade 0x245439182430f45)))) (q (q (q (w 0x73445f858880df 0x29c3fc879503d2 0x2ae3be87ab0e1a 0x2ac11b85cb01b9) (w 0x1df43d587f90f2a 0x1d643b940ab8826 0x43e44580b58f16 0x1e3447183e11535)) (q (w 0x1d643d041bf8f72 0x16a40df810f1046 0x2fc0bd88b911fa 0x360c190871a821f) (w 0x43c2e586c90f16 0x194c05f84130156 0x6342fa80210b26 0x2ae0d881a5036e))) (q (q (w 0x43e0bd88fd037d 0x20143d1837d078d 0x4542bf86c90fb2 0x164c0d2810f0156) (w 0x194c20985f50042 0x694087817b016a 0x194c2fa80210b26 0x3743be40ab8826)) (q (w 0x1c340f48bbe816b 0x1e5411b80b50b96 0x2ac3be87ab0ff2 0x842c986530826) (w 0x6c40d281b70bea 0x9601280f88157 0xc444f688ad014d 0x3741df87f881bb))))) (q (q (q (q (w 0x37650188430622 0x43e38d83671039 0x21541f08319063e 0x15fc6808683014e) (w 0x2dfc501807b109a 0x3c0bd88fd01ba 0x2dc06588e919c2 0x2fc05582510456)) (q (w 0x17d401085930ca6 0x316c3d541bf8826 0x5ec47e80dd037e 0x2dc2098653017e) (w 0x17d42c98ce1001e 0x94411580cb11d2 0xf0206ec0210156 0x23f4053816d0622))) (q (q (w 0x1554104817b1406 0x14c4570832b06fe 0x94411580b701ba 0x17d42c980ab017e) (w 0x2ae20986530042 0x8c448380c70049 0x51446f8d091426 0x5dc5658077020a)) (q (w 0x1c6c680817d00a2 0x1e8c20c8a03078e 0x1d5440287b91b06 0xf741ef878b0fb2) (w 0x196c055857f07c2 0x164c32980bf109a 0x31e20985f50042 0x79429885cb0e19)))) (q (q (q (w 0x8dc2c480b51992 0x1df43d587f90f2a 0x842fa8593017e 0x8605584130ca6) (w 0x184401080c70075 0x8632980bf109a 0x2fac0be816304d5 0xa2c0288bbd001e)) (q (w 0x145430781e5069a 0x6841c681dd037a 0x43a01dc0210c62 0xc6418f88510ac6) (w 0x2dfc4268bbf10aa 0x7942da857f0076 0x7740de81b90aea 0x13ec2fa81a1071a))) (q (q (w 0x104c010863106fe 0x1eac36487b88077 0x15d401184130076 0xe340ee81bd0372) (w 0xee2fa80210342 0x8401d88af00a1 0x199c43687688077 0x2ae0888d7f004a)) (q (w 0x2d65d789b50ed1 0x2d40188b4f01f9 0x318c03d8d870156 0x14d46708b8103ba) (w 0x145c28d81bd0386 0x6842da803b07ce 0x17d401080230c62 0x21c400740218826)))))))) (q (q (q (q (q (q (q (w 0x208201dc1fb0e8e 0x86c10e82370322 0x2d604587808157 0x31e0c28207185d) (w 0xfa06ecb3913a9 0x1eca087c11d0046 0xb945614111863e 0x58e1d18392823b)) (q (w 0x282a0b6c31f0f39 0x189428d41bf8a62 0xe4c1e9852500c6 0x89c1a48a4f05ca) (w 0x117c34641cd8042 0xddc15580b4843b 0x265400742ad86f2 0x107c18e8cf285d7))) (q (q (w 0x56c41943218836 0x27443db437d842e 0xdfe05f87b30f5e 0x2b605981bb0159) (w 0x1e5405e80c50e45 0x195413441bb9942 0x15f42d7861b046a 0xe3604586de84d3)) (q (w 0x198c4b443a19406 0x16a42e38603192e 0x7a43d544198b92 0x34fc3be44bd8e1a) (w 0x1bc41b686ea89f7 0x1c8401187248a2b 0x4ba292c1ef03e6 0x6f456d456f8406)))) (q (q (q (w 0x1ce448086968b57 0x95c4118c090f42 0xecc4cd82590496 0xd7456580708b6b) (w 0x3a43b48857009e 0x286430385c30b5a 0x319c0b981450436 0x1d4c3ea85b50fee)) (q (w 0x208c11880230f12 0x14439c87a10176 0x2ec134404f84b2 0x2fc2bf87390f42) (w 0x9da038c0230f6e 0x2fc0c2810b009e 0x1fdc1f186f71386 0x29a438c810f0826))) (q (q (w 0x2ec038878910ae 0x13e3b787390f42 0x1c600280211771 0x270c36c83e30dd5) (w 0x5ce29286fa81d3 0x86e17782f7090d 0x9a60a181390881 0xbbe5fa83050a31)) (q (w 0xbde13181b911c1 0x1e62182c5871469 0x1e0a1aec79b0846 0x132c5d14525978a) (w 0x12d452b84268b6b 0x92c59d4427898a 0x144629685108b87 0x171e3f389b90e2d))))) (q (q (q (q (w 0x17d640782430e61 0x1fb440085030fbd 0xdba281c4390866 0x360c4dc460787c2) (w 0x7ec6a146318e36 0x1ac03389aa8ca7 0xc3e0d589bb061e 0x2fc2c685871ac1)) (q (w 0x198e0968ad48cab 0xdba340c0931751 0x213432d841709aa 0x2f1c11d8722882f) (w 0x159c54f87250b4e 0x1c7439786d909aa 0x138226ac14303ca 0x1354256856706e2))) (q (q (w 0x15140a1846b19e6 0x147c393871d0e5e 0x1abc349817307d6 0x5ce2c5884d0d7a) (w 0x1ce40b989c10e71 0x213420b88d882e7 0x1ce428f858b02e6 0xb9e19982e682e7)) (q (w 0x20c21b8c0210b01 0x8414e839b0686 0xe6e04088348687 0x155a20bc87b04c5) (w 0x8409f44ad93fe 0x133c33644d58692 0x162e18c88f48aaf 0x45c08d8c590e99)))) (q (q (q (w 0x1a0e0c382a68cdb 0x1b52346c24b081d 0x13040658179025a 0x174424a8b170992) (w 0x1a34086855d049a 0x20450240cb8a52 0x27c38c87890e72 0x117c01182071812)) (q (w 0x794065810b114a 0x27e2ae82a71336 0x27c065c24b11e1 0x26c59a8bbc813f) (w 0x136436742a78252 0x9b42d8452989ae 0x13345e845b18fea 0x9346be4697829e))) (q (q (w 0x1b5606984948d9f 0x18a23acc17d0951 0x21541ee8767863a 0x21d444d838b1386) (w 0x280c02a83c08edf 0x1f0e43a86370186 0x16fa3efc2ab06f5 0x7bc08181d10422)) (q (w 0x2f32429c7d10102 0xf260a785230792 0x204501821103a1 0x2cba43dc57d0bfa) (w 0x2cbc089489f8992 0x2dc588411382f2 0x27e0c3809e914b 0x63a456c4a30d29)))))) (q (q (q (q (q (w 0x34434848af863e 0x53c34c4691819a 0x23661368d08917f 0x238613682371a11) (w 0x8f439b8aaf0de9 0x23843da88d90462 0x352420e48d98eda 0x20aa470c9050632)) (q (w 0x62437a482b9466 0x1f4c21e48e38eda 0xf52473c76d0992 0xdb43fa84030d22) (w 0x132461b88130946 0x1152474c76d096a 0x1cc03386f5125e 0x171c1b2896b0542))) (q (q (w 0x1a44209857507ae 0x1f4c1b687f50806 0x16b4474876d0992 0x132461b84bb10ea) (w 0x204c24582d30eda 0x246c47384a3096a 0x342411888e3041a 0x1b444b188d91042)) (q (w 0x81443d871686cb 0x8c478878703ca 0x342411883650f6a 0x20621b2c26d0eda) (w 0xd963cf83650c5e 0xf842518aed1041 0x2ffc1b6873707b6 0x9b420987f50b62)))) (q (q (q (w 0x1c5c693878688ab 0x11543f380830116 0x288450188fd00f6 0x5141b2814f1026) (w 0x20621b2c26d0eda 0x1bd457c8af10a9a 0xd961b2876d0bca 0x11561ed8b1d03b9)) (q (w 0x16c62bf81770ed9 0x1e441088e102ad 0x5fc0b28819014a 0x245c68d83bb0d4a) (w 0x1e7c06282110fea 0x1db440087d10ea2 0x196c0828a490f6a 0x2961b2826d109a))) (q (q (w 0x63405282510455 0x74c0ea81e703d6 0x1db40bc8121016e 0x16c445c85a90afe) (w 0xd940828a490f6a 0x2ca43fa40a584da 0x24dc06280f7003e 0x2d2c01d879f0062)) (q (w 0x1f4c052878700ee 0x4141b280b70eda 0x1bd41b281010b62 0x4842df81d4803f) (w 0x22c45c85a902f2 0x248c3f3803b0f0e 0x2ec3fa879f0826 0x1f4400f8737017a))))) (q (q (q (q (w 0x9b42bf876d0fa6 0x9b442a401f86ca 0x3de18f8818814b 0x7c3b686f50312) (w 0x2d2c39b401f814a 0x16c65a482430f3e 0x16c441089f916f1 0x8c40f98787103e)) (q (w 0x245c5568c0d1032 0x196c37a8af10312 0x1db40be884d0c22 0x1c5c1b280b704da) (w 0x12a42c145b1803e 0x207c47b8d73148a 0x2ab460681f30f0e 0x9b42bf876d0fa6))) (q (q (w 0x1a4613689c28b8f 0x286c522858f103d 0x7c38b85c704c2 0x171e13682310b62) (w 0x31c3c38853103d 0x16b42e387b50046 0x1db445c88750b52 0x1bd400f871704da)) (q (w 0x20c0648378818f 0x104c3da87e7046e 0xfac39b87f5155e 0x1c5c3b680e507c2) (w 0x9b445c88c70462 0x20844e183650dea 0x31e00f826d018e 0x20c42a83131451)))) (q (q (q (w 0xf843fa84130fce 0x208438b826d0d22 0xf443cf40c9803e 0x1ed2072c25304ba) (w 0x16ac40f827319d6 0xf6c34843d1948a 0x394426861107a2 0xd9413680c70192)) (q (w 0x7e2d8801f0e2e 0x7c3b68c3501ed 0x4ac3f0401f814a 0x31e0bc80a58252) (w 0x21da064c82b1209 0x2fc5018ac70422 0x150c56340e584be 0x193207bc25f017e))) (q (q (w 0x9b63d585850dba 0xf5c0c483db1b91 0x9b415a84990dc6 0x18c0bc81bd1392) (w 0x5440cd88b500ce 0x133c09587a71226 0x1ec0118cfb0f1a 0x1eda0cdcc9111aa)) (q (w 0x116422f81fd14d6 0x7940cd80170b6a 0x8c05f88d51922 0x2fc535419b8256) (w 0xd96011864e84db 0x137c10b81670b3d 0x291c34985af1a36 0xd943d9884d0afa))))))) (q (q (q (q (q (q (w 0x51422f826d03ea 0x5c5a6817d08b2 0x2fc59b88b517b2 0x4ac3d687a50e86) (w 0x66c0c6878d099e 0x66a0fac02319f6 0x11f40fa426d833e 0x284095826d166e)) (q (w 0x85c2b0850483eb 0x16bc34f842509be 0x15f451085b30d26 0x117c2108a47109a) (w 0x2d3422c845d028a 0x26540be88b5002e 0x2cdc21688f70f66 0x2fc0fa87b704da))) (q (q (w 0x4ac21d87a50e86 0x6343c68483099e 0x8c67d801f0336 0x8c136875a802f) (w 0x133c09587a705d6 0x1d6c00b87050d02 0x6840cd40178046 0x67c3138b3683eb)) (q (w 0x4ac011891302a2 0x1d6c0fa80170336 0xe2419a40178046 0x5c21885570256) (w 0x2b520cdc0230eb6 0x5e459b819b0c9e 0x5c21884cf0256 0xdea0cdc0230eb6)))) (q (q (q (w 0x8c37141f59892 0x1eac3428c5884db 0x1e344898145005e 0x1ec45de8d870056) (w 0x235403d8a95002e 0x7f40958ad50842 0x133c0cd81a11922 0x9b4011875b0312)) (q (w 0x29ac52181f4802f 0x1edc00b87a910ea 0x324403d81e503fa 0x1d6c05f81a111aa) (w 0x1d6c47b819b0046 0xb4c10a40178046 0x100c19583d50057 0x324a0cdc0b71602))) (q (q (w 0x147c07841f5847a 0x8dc56f8588842b 0x9b62118932847b 0x2c4a175c56b00a1) (w 0x3ca1b2c42b15e6 0xf7c46f40f387c2 0x2cf442f438987ba 0x7a1e8c40107fa)) (q (w 0x327438a43fd96c2 0x1c6c2c685910e32 0x6f45e444258b0e 0x89429a82c2885b) (w 0x9cc0bb83711132 0x2f2a161c40d049e 0xb0c0c385c30a6a 0xa2429142c3849e))))) (q (q (q (q (w 0x105460d440d851a 0x11661278b0901ae 0x10bc22c8697001d 0x53c5aa840d0792) (w 0x61c161824f1792 0xfc49483a08587 0x2dc29d81850046 0x61c12781b70456)) (q (w 0xf142d542c38586 0x53c2168c351132 0x93c1618273174e 0x107a1e2c0510587) (w 0x164432a43c98b1a 0x11f612580be88b3 0x1e2a212c425017d 0x126605f80230b0e))) (q (q (w 0x1e8a2b0c58d0f41 0x161c39d456b8b0e 0x2ec4558cc48b0b 0x92c12b856b0b0a) (w 0x161e1188499017e 0x1f5a28dc51b003d 0xdc41e2458d8b1a 0x267410b45b1817e)) (q (w 0x31420c839a8b6b 0x1f1a1cdc0bf0102 0x16443e744199a62 0xb3425c89868b23) (w 0x14ec2a985730aea 0x14ee05f820704b2 0x2fa2b9c893003d 0x163421e45c3840e)))) (q (q (q (w 0x14449481870992 0xb9c00f443d817e 0xf1428b80850ac2 0x2fc0118909007e) (w 0x30e446242e7884a 0x2042b088e5016e 0xb9c1b8801f0736 0xa8446b83631502)) (q (w 0x13242c680231212 0x174425d818703ca 0x103c21288f1037a 0x10f44948051017e) (w 0x2044df856085cf 0x11c416d80ed1932 0x9dc01189091502 0x13240c380c908b2))) (q (q (w 0x2fc20784250ba2 0xd8e1ed892900a2 0xc9c1b184030219 0x103c0c3827705ce) (w 0x15d44948051017e 0x14405f88f1037a 0x8c17e410d9252 0xe52173c0bf00a2)) (q (w 0x8c09a8bd90032 0x14426480bf030e 0x2aa407684a90226 0xb0c2d888e512f2) (w 0x103c0de810d05ce 0x9dc478858d0ba2 0x132405f81870192 0x21fa00cc92900a2)))))) (q (q (q (q (q (w 0x3b605f8019193a 0x43605f82070031 0x2902089cb3d1481 0x164407680190a76) (w 0x2fc00c8c9d021a 0x306200cc0bf04b2 0x6460440ed8242 0xf417580be821b)) (q (w 0x6401e42598032 0x43410382788587 0x9e602880bf030e 0x4342e1890b04e5) (w 0x2fc02882c3030e 0x51461c85f685cf 0x132405f818704b2 0x6424c808b00a2))) (q (q (w 0x170c1f3827285d7 0x2fc49783ab06c2 0x27a217ec10d05ce 0x11f42b580bb1156) (w 0x22c13985850462 0xbf424c85c3020e 0x43400c82c304f2 0x8c01f8259028a)) (q (w 0x61c01e4279817e 0x6405f80510587 0x9e4264803c85fb 0x9e600c805105fa) (w 0x9e40108c350079 0x109213cc01900a2 0x51417383a30b0e 0x2fc2e1827304b2)))) (q (q (q (w 0xfa12cc10d0032 0x11f42b5825905d6 0x8c2e182730462 0x7c0868019017e) (w 0xb0c00c803d04f2 0x6605f80510032 0x2fe534803d90f2 0x7a086c0190af9)) (q (w 0x8543d9407180e2 0x245a12cc7b90f62 0x643ce87b30abe 0xb0e00c884484f3) (w 0x348a173c0191385 0x640808c770c1a 0x19045d289a085d7 0x2243ba85a5002e))) (q (q (w 0x1d0c1758a0314d2 0xfb43d487ad0f4a 0x21d42d688b9118e 0xb0c17384f90032) (w 0x1b2a175c0210e4a 0x6443542fd830a 0xe6e0b2868a86c7 0x20420b9c1730e69)) (q (w 0xc3c01f440f98a6 0xbcc51a430f821e 0x169431a8b050a1a 0x6443a863b062e) (w 0x3ae07587b2884b 0x5f421ec1450bc9 0x4f40c8837c88b3 0x6fe21581be86fb))))) (q (q (q (q (w 0x2fe41e284b90225 0x7a103c20708c6 0x68400f43498692 0x6960d2801e8343) (w 0x7a0d3c1a7003d 0x14d400f44638a62 0x1266289801e88fb 0x7a254c517003d)) (q (w 0x221c00f442b8856 0x10c627c84308a27 0xd52135c01904d5 0x6420f435589f2) (w 0x106e00c841a883f 0x7a28bc52d003d 0x642a4452d8a66 0x14ce00c854a8a63))) (q (q (w 0x151a29ac0190a89 0xd1c00f453b8032 0xd3e1a7801e868f 0x13821a6c34d003d) (w 0x6426e44e18032 0x137e00c84de89bb 0x10722a2c0190acd 0x642b4441d8032)) (q (w 0x6ae0d5801e8a8f 0x7a297c52f003d 0x21a400f41ad835a 0x10be27c842e8a93) (w 0x27622a5c0191275 0x27dc00f45618032 0x15a600c88fa8acf 0x7a2b5c01910ed)))) (q (q (q (w 0x267c00f457d950e 0x161e00c89e68b0b 0x28fa2c6c01913dd 0x20fc00f45918032) (w 0x170e00c87448b63 0x21422e3c0191099 0x644e245d18032 0xe761ce801e8bef)) (q (w 0x2882306c0191171 0x6443a46278032 0x193e00c86d08c6b 0x291a32ac0191419) (w 0x29fc00f46858032 0xfee1fd801e8d17 0x7a348c0191405 0x13e4591469f904a))) (q (q (w 0xae615c801e8d4b 0x7a365c019141d 0x2b4c00f46d18dfe 0x1bd65b1801e8dbb) (w 0x217237fc01910a9 0x293400f47178032 0x1d1600c8ace8e6f 0x7a3a8c8f3003d)) (q (w 0x64421475b98ea 0x17e600c85f88edb 0x7a3c3c4f918c9 0x64431479f99c2) (w 0x1f46652801e8f6b 0x7a017c02f003d 0x6450e46718ce2 0x1f9e00c8cc88fa7))))))))) (q (q (q (q (q (q (q (q (w 0x7a3faccbf003d 0x98c00f4801998e 0x18b6316801e84c7 0x7a310c621003d) (w 0x2a0c00f481394f6 0x207e4b0801e9033 0x2812410c0191a55 0x6469948258032)) (q (w 0x20fe00c8d089057 0xeda323c0190c8d 0x359c00f43b78032 0x175e00c85d69087) (w 0xeba422cb73003d 0x13e46c543af8032 0x21464e4801e909b 0x3652429c0191afd))) (q (q (w 0x64535485589f2 0xa600c802890bb 0x7a2ccc599003d 0x6451646bf8d7e) (w 0x191627c864490c7 0x7a2f8c4f90be1 0x644a4486998f6 0x54e0a9801e90d7)) (q (w 0x7a42cc01910b1 0x2a9400f4227844e 0x21de6a9801e90eb 0x7a363c6c7003d) (w 0x641c5485f90be 0xd4e27c83528717 0x7a43cccd7003d 0x240c00f46698cd2)))) (q (q (q (w 0x221e00c890e90f7 0x8821a8c351003d 0x6402642218032 0x224e00c8a2a809b) (w 0x25ba152c0190549 0x641b648998032 0xf9e1f3801e86db 0x28a22adc0190ab5)) (q (w 0x1fc00f48ab8032 0x178627c85e080ff 0x7a0ffc01903fd 0x124c00f48a7914e) (w 0x21f627c887c8927 0x7a228c451003d 0x64503486590ca 0x6a60d4801e9173))) (q (q (w 0x230a147c019051d 0x9bc00f48c38032 0x1c7e38f801e84df 0x145217bc2f7003d) (w 0x6407445158032 0xe8600c83a081d3 0x7a0e6c1cd003d 0x164c00f44e589ca)) (q (w 0x18ae00c862a8b27 0x7a055c4f90155 0x6419040218042 0x47608e801e8643) (w 0x7a462c0191a99 0x105c00f437186e2 0x135626a801e882f 0x140a288c511003d))))) (q (q (q (q (w 0x643b744f989f2 0x12b6256801e8a07 0x7a3b7c9ad003d 0x643e143438686) (w 0x6600c823c8f87 0x7a11ec365003d 0x13a400f436587a2 0x13a66a7801e87a3)) (q (w 0x7a354c6a9003d 0xc3c00f42eb85d6 0x236652c801e861f 0x1b8a00fc1bf003d) (w 0x131406441bf99ee 0x157e2af879c8193 0x1eaa470c1051241 0x8b2471c7af18a2))) (q (q (w 0x14ea22dc73708b6 0x6442b548e58a3e 0x55c58e822a91cf 0x15d425d853e91d3) (w 0x108c68144bb8aee 0x329c244453f8c9e 0x23be327896306da 0x2f7a479c1eb16e9)) (q (w 0xdb43c148f594be 0x23ee19581f891ef 0x17602e80e101f5 0x320a070c4611859) (w 0xf6c17340fb8646 0x2406317879c91fb 0x239a481c62f0f09 0x1ecc38a878503d2)))) (q (q (q (w 0x5a46d5878091cf 0x10c45f988f10a7e 0x22fc0de81450f06 0x25e455c84a30d32) (w 0x182412241bd849e 0x85423583f707ea 0x1e12122c1430c56 0x1dfc3c182450d06)) (q (w 0x117c3c587770e7e 0x8c42518544848b 0xfd60c388f109e2 0x14140c6824b0451) (w 0x53c1fa8da50842 0x14d422f8245099a 0x79435786bd0d42 0x31b44e085c70c1a))) (q (q (w 0x23f439081bd0f16 0x20e439041bd8f12 0xfd64a28902848b 0x1e2c47e87791082) (w 0x29bc2c743f7848a 0x1dd4122878b07ee 0x6f647e8789037a 0xcb4209832501d1)) (q (w 0x132441c878b186a 0x23f4390862f0f0a 0x1440de8779167a 0x3ec3b8878481d3) (w 0x1bfc1f183ed0efa 0x1cfc3bf893d05ce 0x3a439087730eee 0x18545df41bd8f16)))))) (q (q (q (q (q (w 0x97c3bc8b3d1082 0x3a43b98721046a 0xfdc12281bc87ef 0xfde14d8d84837b) (w 0x121c0a38a4b04c9 0x1cfc3c085250a7e 0x193c4b1860d1302 0x240a132c4830eee)) (q (w 0x120c21882650d6e 0xb8c48142658dfe 0x9963bc82650f06 0x994150836912cd) (w 0xfb44b284a307ee 0xb9c3c583db07e2 0x1dcc3bc87891072 0x2840de877501d2))) (q (q (w 0x327448142658e42 0x6f43ba88390f16 0x7d20dec2650e42 0x1dc448141f587e6) (w 0x1e2c20d83e30efa 0x1e242e3865b03ea 0x6f438088410746 0x1c843bc80e90ee6)) (q (w 0x1dfc50984e281d3 0x107c1f887770e7e 0x272c1b086a4837b 0x18d452181bc83eb) (w 0x1c84074803f0f12 0x1e042928be4837b 0x183432289810a6e 0x3a401f877f03ea)))) (q (q (q (w 0xcb20fac5410f0a 0x7d2132c2e3098a 0x1dfc18e86090cf2 0x9941f683f10eee) (w 0x107c18c8785037a 0xf6c39083e30efa 0x32c444941f58ef2 0x192c59c83618f02)) (q (w 0x10c40fa857f065a 0x1de43c281bd04ca 0xc641ed80e9007e 0x196a074c065083e) (w 0xb9c07481bd8b8e 0x3a4122878a81d3 0x916463860c83eb 0x6d411542659366))) (q (q (w 0x34c1f6c0f9065b 0x18544e043f183ea 0x9441f8446b8f12 0xe221f8c8fd03ea) (w 0x138e17382bb0b2e 0x1dfc57d8775134e 0x196c0fa87770e7e 0x138c65c44f18b8e)) (q (w 0x1e24271c2650112 0x224521814d09e2 0x1dfc01f82650c6a 0x13c63be87770e7e) (w 0x1d7c36f80350bd1 0x32e4173831907b6 0x13c442083a30f12 0x14de3be81f50ef2))))) (q (q (q (q (w 0x1022f4c2d707ed 0xdac15082cf0592 0x17a412a877901fe 0x3bc196404183ea) (w 0x1ec1d840ef84aa 0x3bc07c80b70d22 0x10412a807510fa 0xda40fa83f1075a)) (q (w 0xf6c0fa82550aea 0x1042f48b3c8083 0xedc01f877907b6 0xb9c1f8877d0e02) (w 0x2cf420382d68083 0x15d40e18cb680eb 0x10403a83f711fa 0xfc0fa877904aa))) (q (q (w 0xfc43be8701076e 0xfc43be85371a7a 0x7944af85d08083 0x2b5a03ac25b04ea) (w 0x1d43c589c103ca 0x3be3c481f50eea 0x3ec31481330d99 0x66c3be40fb8646)) (q (w 0x20fc10b80c509fa 0x1d9a099c1470466 0x25543c181330b4e 0x147c3c580fb0f0a) (w 0x14d40f8851d0a42 0x1ddc39f877f0a66 0x18443c4877303ea 0x16bc30686a10d5e)))) (q (q (q (w 0xbd43278963021a 0x171c32d89a705ce 0x8cc5558be281f7 0x148407b85430c52) (w 0x1d14447852481ef 0x17dc1ac878b0876 0x169c33b862919e6 0x1ddc39f877f0b9e)) (q (w 0x4ce26985c70d5e 0x8cc366817d089d 0x17440f889030266 0x3ec22f82bf01ee) (w 0x269c173831905ea 0x171c308865b01de 0x1ddc39f877f0f12 0x3be47e80410ee6))) (q (q (w 0x89a07dc42b00fd 0x10ac6d2413385be 0x85e12688768337 0x107213ac85b0c9d) (w 0xc643b642c987b6 0x19ec0e3852a859f 0x79c2e985a70d4e 0xc7c3608784838f)) (q (w 0x124459e85690632 0xac4159860f05be 0x843bc83990546 0x89c16986f50692) (w 0x1ec348432d8eb6 0xf4c05b832d06d7 0x1d5a196c0210692 0xadc228844d165a))))))) (q (q (q (q (q (q (w 0xb141b482a105be 0x1a41cc876f0952 0xcb4468881f00c6 0x1de411383d3005a) (w 0xb637a83490042 0x1a62e2865b0835 0x142016c8fd0059 0x13343ab42b79142)) (q (w 0xcb631c864e858b 0x1e2a1f8c0890c3d 0xd5c1f582a1164e 0x107c17a831907e2) (w 0x1cfc3bf841b1426 0xb401f87790eee 0x159a226c42b15e6 0x196c46683770656))) (q (q (w 0x8f43638789089a 0xb401f87790856 0x284c18d83f0889b 0x1cfc3bf87890dfe) (w 0x226c016803f0eee 0x10844bb444f8c6a 0x113c1d2871f0a5e 0xb46588357068e)) (q (w 0x1b7a228c60d1302 0x10fc22f84ef064a 0xc9657984b70842 0x113c20d83591635) (w 0x226c521802d007e 0x7942c4444f8c6a 0x3742ac8775096f 0x113c23d87791672)))) (q (q (q (w 0x260422883250542 0x1e2c086860d0c36 0x11343c08cb10ef2 0xb4162862f0f0a) (w 0x6243ab40dd8ee6 0x1bfc18c89050dbe 0x376317878501ba 0xd1c34581b710a1)) (q (w 0x240c57984770542 0xaac3c0842b0b62 0xfc3bc80dd0546 0x19e42fb40dd805a) (w 0x14d415f8609058b 0x1bfc17a83eb1076 0x1e2463682e70c1a 0x1ddc3bf843b1662))) (q (q (w 0x1bfa192c4310f0a 0xd8401f444d8632 0x11465f18774889f 0x312c0be818b03ca) (w 0xa841b4844f0a32 0x1de459c8b3d089a 0x1bfc36f831f0f0a 0xd8419387568317)) (q (w 0xc7c3c286df0316 0x2ce459e803f0dfe 0x2bac228418b8ef2 0x1b7c26381410286) (w 0x10ec18f878508de 0x14d21b0c45f0632 0xd84177878918da 0x1a6c19286790312))))) (q (q (q (q (w 0x1ddc3bf87710f16 0x1b7c306883b05ce 0xc9631787850dfe 0x1dfc34d8c6d0589) (w 0x142162c7890eee 0xfe41ab82a1064e 0x10ec192818b058a 0x1df43bc87770efe)) (q (w 0x183441d81f501c6 0x18bc3c282e705ea 0x1bfa192c6ff0dbe 0x1e2a192c325063a) (w 0x20ec18e82e3058a 0x183437f818b064a 0x1de421d83b305ce 0x42436f42e389a6))) (q (q (w 0xf6c0fa8075064b 0x1e2c0c5878905ce 0x53203ac77d0d92 0x3dc123436189c6) (w 0x17440a08161057e 0x185442c8ceb10ba 0xd8401f88410e02 0x18443c480750eea)) (q (w 0x62c36483df118e 0xb9c30685c70dfe 0x1ddc39f877f0efa 0x1d60fa80e30ef2) (w 0x152c42e82bf07f1 0x1ddc3bf846b0c2a 0x183441d81f501c6 0x1e2417386ff05ea)))) (q (q (q (w 0x104c42080ef064a 0x1d41d981f50ef2 0x11fc27a40f78316 0x1b7c1718189125e) (w 0x15fc028862f0f0a 0x62c226807501de 0x3be08286de80eb 0x7d407b83ad00ea)) (q (w 0x30d448140758316 0x62e364877c81ef 0x128c25c814511ed 0x101c12a857708e6) (w 0x104c3be818b0f16 0xbba171c07503ea 0xb8c07b42ef8312 0x1d414f829b0756))) (q (q (w 0x3be0fa80ef00a2 0xc7c3c282ef0dbd 0x14403a86ff01ef 0xfdc2098536864b) (w 0x3bc02080750752 0x3bc171804086c3 0x1e1434a86de85c7 0xcac1eb862f05fe)) (q (w 0xeac27882ad01a6 0x231c18c82e3007e 0xb9c30686ff07b6 0x1042bf8361064a) (w 0xa7c14d81f501de 0x2342020c05100ea 0x2a402380cd01a2 0x1e1436f8189020a)))))) (q (q (q (q (q (w 0xc6417383db0c5e 0x2a602881f50dfe 0x1d414f829b0756 0xf7415d83f081df) (w 0x3bc3be814d04ca 0xb9c30686ff118e 0x1ddc39f877f007e 0x140a077c07505da)) (q (w 0x1dfc431807d0b4a 0xe8c38087770e7e 0x536020877301de 0x55c0ba80110085) (w 0xd42648af30312 0xc31786df0f0a 0x4637f83190536 0x240c0c48135173d))) (q (q (w 0x3dc21780110dbe 0xe8c0a6877d0dfe 0x14403a81f501de 0x2a41fb40118082) (w 0x1e2a008c01100ea 0x443be86c907ea 0x4603a82e707b6 0x11c0228031001d)) (q (w 0x1a8430640318312 0xa5424084188083 0x54421840438afe 0x1d648e800f056a) (w 0x3072054c3130dfd 0x9643db40ef83d6 0x1bc4c187b881ef 0x5360f281fe826b)))) (q (q (q (w 0x136a0bacbbf016e 0xa9c01441f583d6 0x9961ed8b7883ff 0x1be09a806f0f19) (w 0x4d65d781bb0779 0x3144b488a90781 0xad60e084a8853f 0x8c001882f0139)) (q (w 0xb8e59e8bd4813b 0x33ba176c5c70d25 0x3c46208a6706be 0xc96453860e81e3) (w 0x3341a783e701f1 0xa04549889886bf 0x6243724361850a 0x14426383610753))) (q (q (w 0x1b9412b8d7c86c3 0x23342098da68757 0x1f9c06286110f7e 0x1f621d6c08110d6) (w 0xeb411882370192 0x1b940c48b9b0f1e 0xeac3d283610f92 0x100c35187be875b)) (q (w 0x14742bb83d107b6 0xa141408bfd096a 0x33407c43bd8506 0x31407940f99652) (w 0x1cc07c87be81e7 0x414193865901e6 0x1b940a28151025a 0xa041d485e502f2))))) (q (q (q (q (w 0xeac3d284c704fa 0xef43ec83ad0e0e 0x2e6a079c3610f92 0x1f24079878f0752) (w 0xa7c3c740f386c2 0xecc20a802104a2 0x3cc11882830502 0x3bc01387d481f3)) (q (w 0x186c12e81b90312 0x22c19f864d0dca 0x3e43df84130f76 0xeac3d280f30462) (w 0x27a45cd878e804f 0x1934372886d0312 0x1632079c08b067e 0x104c3df83e3017a))) (q (q (w 0x9c39380f30f76 0x1d741b087c90506 0x16241be8b48804f 0x8c406440f3846e) (w 0x7ac13580ef02fa 0xd8453287c88193 0xa144ac4027804e 0x1b9207cc0410506)) (q (w 0xc6422f81518986 0x18e442d8317087e 0x9fc0458da70c92 0x1f143dd82850502) (w 0x13141b884c5004e 0x54219fc0f9053f 0x1e3c0a785ed08a6 0xa7c21784c5067e)))) (q (q (q (w 0x13b42f64151804e 0x131407c878f029e 0x544013829f085e 0x162c24340f98eba) (w 0x18e44b1843f062e 0x9fc306864f1302 0x9c3e282850502 0x1d7426480f90f92)) (q (w 0xa0413f85c2804f 0xcb441340f98506 0x66a0a8c28104fe 0x14220cdc42b1002) (w 0x9fc41340418082 0x18ec01387cd0502 0x9141bb40278c6a 0x1f32122c28304fe))) (q (q (w 0x2be43ae415182a2 0xa7e01781510dca 0xc640f984911079 0x15a43ea85670e0e) (w 0x73416f8b3d1082 0x9f4140827f098a 0x8c3d281510692 0x73611380270eee)) (q (w 0xc0418bc60f0de9 0x841a480270eee 0xbec58f4301839a 0x1d8417483991316) (w 0x6b404c85990852 0x89c0e683010cb2 0x840a880270eee 0x2c320e6c29f0692)))))))) (q (q (q (q (q (q (q (w 0x1d843c787270eb2 0x26443480d5019a 0x9f400281ad0da2 0x9c3bb80230f4a) (w 0x9f61ed802102a2 0x1614642840101b1 0x19644c2809b0fea 0xd2401080270eee)) (q (w 0x73413e81cd053e 0x36412287ba81b3 0x7361f08bfa81b3 0x3643df80f90f75) (w 0x36401082ca81b3 0xbdc5998b3c81b3 0x3640a840f98a2e 0xa0c142804081b3))) (q (q (w 0x6dc46e404181b2 0x6344c0888081b3 0x1e3a0a8c0410c1a 0x2f8c10881e51b6e) (w 0x48402087a514ce 0x8c3068981088a 0x9fc14280270eee 0x22643e440418f8a)) (q (w 0x5e40b884cd028a 0x484020817d0eba 0x18343488981088a 0x1f14142828104fe) (w 0x9fc3e2815100f6 0x1060138777050a 0x54630d893504d5 0x209c3e68b2f0dc9)))) (q (q (q (w 0x133c196828104fe 0x1ddc3ae80410256 0x132c5444027804e 0x5c6013840a8083) (w 0x5c408180c30b49 0x1d0c3d687050a06 0x916013810d10da 0x2262128c25119f1)) (q (w 0x3e213ec483131e 0x12c427940f982a6 0x23e41f086b284ff 0x15e2140c6ff05ce) (w 0x1052141c369080a 0xa8c5a142858042 0x1e7214fc43f0a12 0xa641e94015802a))) (q (q (w 0xd0415042998682 0x148c096842e85d3 0x4b6206886f001e 0x32c217dc57f11d5) (w 0x21e2180c07b03c2 0x7a4686432d8dba 0xf7c1ee8a60867f 0x220c3ce4341804e)) (q (w 0x20743d987851036 0xda6316881c86c3 0x2bfa1b8c4670a69 0x35443a54377884e) (w 0x159a1d4c1150236 0x10c250800f069e 0x15fc21d842b0cc6 0x1b7c0fd8b688757))))) (q (q (q (q (w 0x144348807b0116 0x2efa1d6c413021e 0x1b8c11a814d829a 0xaac46586df0046) (w 0x1b8405d83ad0dde 0xeb6209810f0db2 0x1b8436c803d1b41 0x104c08783ad0dae)) (q (w 0xb5623a82d4877b 0x53217ec10b05f9 0x20fa1e8c2350176 0x8d405d8a6708b2) (w 0xfc6565838887bf 0x9c37f82e7063a 0x2d044a58b6487eb 0xfd43f743f78afe))) (q (q (w 0x1e0405a803f0826 0x40a202c7fb0e96 0x106a0e8c1d1119e 0x30543b5440b87b6) (w 0x207408586d28833 0x1fcc65c86c91856 0x2c42213c3a31036 0x113e0a78697019e)) (q (w 0x114606a80d70d59 0x11663d9855f177d 0x9e40ad813d1271 0x1ffc3a7883f08b2) (w 0x9e6013855f0f3a 0x35405b804b0046 0x58c40d4459819a 0x167c0918b7503da)))) (q (q (q (w 0x29a43f285970826 0x16a411c88570e2a 0x18d430687d30b5a 0x1ffc3a7804b0322) (w 0x1e740358063016e 0x2024066873501aa 0x48e01384590f0a 0x1f920b1c06300e1)) (q (w 0x2dc0b18467817e 0x48e09184590f0a 0x5c3c244198832 0x1f9434883df0116) (w 0x1cd409184190826 0x2dc06a80cd0f3a 0x206c0f78612819b 0xf4a091c3db073e))) (q (q (w 0x10661a780cd11fa 0x27a222cc08b0ab5 0xad439b406980d2 0x2400680050a26) (w 0x11ae1a780cd056b 0x12a2237c3110ed9 0x1232239c34f08c6 0x258c02582d304e2)) (q (w 0xf5a138c0270c9e 0x17440a1827111fa 0x2044239881b0a6a 0x1e7406687ff0e9e) (w 0x12a428e842108d6 0xd3c28d85c70d5e 0x7940ec87848287 0x1f7c2e8859100f6)))))) (q (q (q (q (q (w 0x18d452187e51036 0xc1433e854683b3 0x19dc33c861d0d36 0x109418d831d0c2e) (w 0x7642a08573103a 0x20246b884450242 0x216c0a184830856 0x14742e3864f0d7a)) (q (w 0x12c28d84a90842 0xd3c1d987ff0e9e 0x9c20c84130fca 0x110c1de4143834e) (w 0x20e440e41d98366 0x28dc1e282718e6a 0x276c0ec44198826 0x1c5402884190366))) (q (q (w 0x7140f2850b03de 0x22c0c6856b1036 0x15aa0ecc4130fca 0x106620987e50116) (w 0x1bcc0c281b304e5 0x3d2210c05103ca 0x20743588735006a 0x6cc37f888d1856)) (q (w 0x1c5459c81a30f3a 0xb3421087b303d2 0x10640f285550aa6 0x634066800d03b2) (w 0x80c623405f80be 0x2a445540f580a2 0x17c0cf87848153 0x67e285884c80bf)))) (q (q (q (w 0x29440ea85a31999 0x1daa0d1c0270116 0x1b40048bbb1836 0x35da02fc05f019a) (w 0x326406682e704a2 0x9e2036c05f019a 0x1e1c29841d99726 0x6dc02f42519036)) (q (w 0x6de066822b00bf 0x1b60db81c100d9 0x2a20dbc4231021 0x1f9438a81c18106) (w 0xb3604580a884f3 0x237401444198fca 0x1e14047876b11aa 0x17c00282790832))) (q (q (w 0x323c25b881c8833 0x8c3d981d91602 0xd2c02f80cd0096 0x1e742e386110832) (w 0xabc028442180da 0x1cd437981e50212 0x204662856b11ce 0x64431a85ad0e2a)) (q (w 0x8c432e42af8f0a 0x7643e986f300a2 0xabc01c80731726 0x12c21087850322) (w 0x50c036879d019a 0xe620c834b00be 0x206c128840b0b1d 0x19bc3d981e50406))))) (q (q (q (q (w 0x17c004800d0046 0x196c01c841304f2 0x17e0a185c70d5e 0x1f9402f82cd0f09) (w 0x160201cc0390826 0x8dc1b4405f8352 0x21d43ce406d8462 0x340028231046e)) (q (w 0x742039c0230f66 0x3363ce81af0322 0x50e16d8aa118b1 0x18843a884490fa1) (w 0x20740398d108353 0x772039c0230f66 0x7460fd808f035a 0xd6c2d78cd90431))) (q (q (w 0x1e4c268858d0cce 0x15cc40e807307c2 0x12c2a0805f0f3a 0x6b40e280390fe6) (w 0x207202fc021069a 0x17c1d886bf039a 0x1fcc010834d0132 0x8c3d981ad0072)) (q (w 0xaf41a0405f83a2 0x7cc29889eb0a66 0x172441d87ff1036 0x171432d87930836) (w 0x77a039c7e51372 0x15cc03381fd0352 0x196c3c9881d00e6 0x17c3f289b90b8a)))) (q (q (q (w 0x6b43d981d10e2a 0x17e01c87f30046 0x19e02f84670f09 0x106c3c982bf0681) (w 0x20ec32d85310a66 0x40c2c385c90b8a 0x6a601383f080e7 0x107c0d482bf10b9)) (q (w 0x6f43f987ff0e9e 0xe43f9881b00e6 0x6b602f87850ffe 0xe4c02e830b1081) (w 0x1c5451b8091020e 0x142c0f7825b0aee 0xf840d6881d03ca 0x3417383db10e6))) (q (q (w 0x1e1401c87f30012 0x206c033834d0042 0x2441c9405d80be 0x96c43587b2835b) (w 0xf6c40e82630462 0x1cd432d841b0f26 0x20408188250b8a 0x1c541d181ac837b)) (q (w 0x841a6805d037a 0x1fcc02f878500ce 0x9c000405d8072 0x17e01385a28003) (w 0xfe2033c0270b49 0x9c14941ad804e 0x73601388de837b 0x165a0e8c0270c51))))))) (q (q (w 0x9c2cd41d9804e 0x866013886683bf 0x2972128c0270b65 0x9c5254279804e) (w 0xabe0138cf28527 0x346a15ec0271595 0x9c69142bf804e 0xd0601385be8617)) (q (w 0xeba1a5c0270b39 0x9c1dd434d804e 0x136013804c86d3 0xc821d7c027078d) (w 0x321804e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(8,119309226369078),(10,1080964527627829306),(11,15503646784),(12,940931153109909574209830920251),(15,136904970133618),(16,14967038066),(17,1581239),(18,544759510679549847462585991314),(19,67),(20,9150666050929243381894),(21,7505387883296789250697935456788507),(22,986406528108871734),(23,986406527370879090),(24,4888575756175754622763221222834321),(28,131956093378672),(29,873798944769122442),(30,287),(31,14362787926),(32,71032915316043897478955142),(33,1117024663950090342),(35,7674638256168789745799),(36,856725237389530740534217719834),(38,6491079259499502787783911236902934),(39,10552654625477481431160),(40,174),(44,30226576958603994689978395),(46,1080944732324888602),(47,27179368466),(50,2883697),(51,27447803922),(52,50581494538262),(54,41377089627486734568253672773764227131),(55,1135012671697158205),(56,1035946121862733938),(57,36574212351401332587053078),(58,4827785478651235886601713935761523),(60,72845861093901949281116299),(63,1099002568859426930),(70,14462634693044667080722),(78,869281049879920779),(79,72846414577305448010981467),(82,999899734335611001),(83,981884784526180375),(84,712726),(85,777502511240898437642916806682),(86,972865490711134344),(90,1035927976699158551),(95,5838921754),(99,8781650078820149354617),(100,96723400707168341942870071),(101,1085473625619234991),(102,594277112176858300195111624726),(103,8855279414832968810608),(108,1121531009671831702),(110,71032472414033342697488407),(111,999919526887243932),(112,108203325485551235583762470),(114,292766415130648598),(116,9335029882482200567862),(117,886437612163876186140134916160),(118,96768767647783),(119,1441218405574606903),(120,2535598340524442599377112110956578),(121,6491148537296380846006412413198391),(122,9187577558970112614550),(123,623996742056138868812214173756),(124,76473745654661374050582642),(125,9003069580891253350514),(134,432),(135,14362820694),(136,131954280898624),(137,9335174015815440154808),(142,8670956121169920614514),(143,1819509227992186914),(145,4868325539965923759161477849079833),(146,161631833489447),(147,161635054714919),(150,71031845229234590057578611),(151,1040432681274515591),(153,8670960626972464095346),(154,104581381537565557043978322),(157,8892398125846535667906),(159,67103500542408130997485714),(161,901329760961728956335557140556),(164,163831125213227),(165,163834346438699),(166,824194469963718682),(168,15975952320762193911864),(169,121510666362994),(177,1035946122198278258),(182,131953878245434),(183,9150449853955188408377),(184,224852409786391),(185,9150666010240803037212),(186,824243948322521147),(189,3408064),(197,119858982264886),(199,8389263389),(203,1378133375436873746),(204,1378164161762451474),(205,8855495628299160641650),(207,76171477301751673844031600),(208,12282388594),(209,767558188647140692636528295954),(210,12550824050),(211,12013690994),(212,30226576994630591544836119),(213,102816619585650),(214,307039356319764441765379637276),(215,1080983769819512859),(219,8855491060922825105507),(221,119859250954267),(222,1805998431794724936),(223,1116998272919142457),(224,712729),(227,276899572657911084732245871725231149004965029429477410),(230,1747451636638908488),(232,1837523629186318408),(236,26105626642),(239,26374062098),(250,66528037314615),(251,247607352773361932021327478808),(252,1558304301049856059),(255,74962256289212363932360879),(256,1135035763588563019),(259,9335174029558664405179),(266,4612231017211802509372),(267,869297542957056114),(268,56831271429371022594851252093598662690),(269,1630361895557537869),(270,1612416770911297606),(272,517946396431958042),(275,990912328974811250),(286,596758131850837821648973348978),(290,105563317559360),(291,307039355139028683867243692060),(296,224854087581723),(300,623994323982949520452337795132),(305,1139547609687883890),(306,23624130673),(307,792375319292005981896594251817),(308,1612345298024603689),(309,175926222979120),(310,109412398879118454434881627),(311,1121520566660423794),(312,138554572505200),(314,359),(316,31888790347794),(317,9335124487216131956941),(318,69520318695538267999698986),(319,72846562344926566835159185),(320,16913400026),(321,9335115470120399896733),(322,14967062642),(327,63779392602162),(328,4132521059414664609826),(329,36573880323514957748863010),(332,8486502193434623385754),(335,61484056442545548688442607980019204146),(338,563013182521303127),(339,118209782341767),(342,1540357528612429906),(343,1837537374155546696),(346,945858736420970610),(347,1958115),(348,76473745555581632492617842),(350,213858702868503),(351,213858971303963),(352,1932107468168159302),(353,745501),(354,62478746290120709115741044169283010614),(356,23624130640),(357,1974494),(358,712759),(359,1712220),(362,1139547611097522396),(363,139104932823227),(364,139104932823256),(366,824242854582894678),(369,5050869701674220000043185760043154),(371,92),(372,8080642294216836841666),(373,1004408280489803840),(374,369),(375,9187564043224904753297),(376,1630361895557636173),(379,1139547609688113266),(381,8670974120176542671014),(382,1121502421832638609),(384,963871486468358167),(386,68727262249052),(388,1288131758479073302),(389,1837523629790265373),(391,1017933376915390550),(395,1053968771340492914),(400,224323995410532),(402,5132066194594194389263386376888434),(403,1085494517279613073),(404,4612203994514123972650),(406,76473745587107379774406770),(407,34760307054594133097775138),(408,856689267492560266759206354970),(410,136903694672038),(412,9150638968851158327395),(413,12470404365078758055954),(414,12470512451469814947858),(415,562985691509088281),(416,62676055515163),(417,1121522765482598514),(419,120410819158130),(420,120410953375858),(421,3320675160739683721234),(422,4575337528514627559524),(423,120410684416114),(424,1017936125695058034),(425,579423041849184339849221587059),(426,981901281160478835),(430,8634112156672665083962),(431,66499000473371151367823474),(432,792357796619945127609552519280),(433,62129386946608),(434,616563963184649408843139489906),(435,124528251822921401642786841),(436,30225543832837929147105314),(437,1237018),(438,59380809293866),(439,563016481593196636),(440,1693419988130259017),(443,1139543212648317146),(446,6368961373795883989433495803322417),(447,911198831170329078187952701488),(448,136904701403248),(449,118209849516179),(452,14315123812294747291714),(453,23623065677),(454,100065222516759),(456,106115422724241),(461,33853944816841030805815330),(462,9335020892325443477618),(464,100065222516762),(468,196828017123363),(469,614090803705735662868104601714),(470,8228234247457905778832),(471,3689641581156973805602),(472,74961592138866218084008086),(474,16443203738),(475,6107619353),(476,8191340768109532520602),(478,1004423125910388880),(482,139102583791803),(484,23623311440),(488,100609676501021),(495,122599909056541),(499,14094409842),(500,923349534779777160),(502,8117414171977224265882),(506,450409994207379479),(507,8670987650769452753071),(509,1139540462795399282),(510,1017933926738837618),(514,1035950522056359959),(516,8855486620552499224726),(517,2883805),(518,129205704024239),(519,9150666053128802877545),(523,1139547610090799218),(525,2883676),(526,23623073872),(527,2883664),(531,594277113321006837266853863536),(532,1035948325248360595),(533,129208120270962),(534,1139542662825083065),(535,15436898419),(536,15705333875),(542,14966718507),(549,128106460790951),(550,209),(551,72544220187026723976749168),(552,8855423546513719083120),(553,1085497817961980074),(554,1139511873076641885),(556,999919524134969399),(557,58639839069350577686233202),(561,16712114290),(567,753739),(568,121510666248348),(574,16980549746),(583,15089945614032249954338),(585,6899906522572792053874),(586,869297544366366874),(587,1139547609620979900),(588,134155586912370),(589,8855274888140710928435),(591,136905372786883),(592,1058470171944280203),(596,134154512908402),(598,9187577554574281162866),(599,13208413748962376736809),(600,1085484072456175761),(601,13429788193594314154028),(605,9335137989766931824828),(606,8043645190834743615543),(608,76171477306280565729444016),(618,66499000721085074328666226),(622,1657386792527921232),(623,1657386792527921200),(624,1657386792527724592),(625,299616249814134637255882981410),(626,139102986444914),(628,136903694426226),(629,136902151200944),(635,8154397742012795330696),(636,1666451723256750181),(637,981886985562406939),(639,68727060914224),(641,224307083698242),(643,139104932790425),(645,9150666030035837517881),(646,183624683593798),(647,139104932782233),(648,626472923665098192828168077426),(649,7158178972145177116786),(650,1053962169236684842),(652,1121528813870252208),(653,124258908258418),(658,8634112154473641828406),(659,1076487314333581446),(660,544999334170435633),(661,112443752373287390525800498),(662,139104664330354),(663,136905641074802),(665,206716307046456),(666,206716307144808),(669,1693419988130267192),(671,517973337956999210),(674,1711436585663037500),(675,1711436585662906428),(676,986406529451376754),(678,925761),(679,1116998270368276528),(680,616567892931446430686386995394),(683,1040455772025577647),(685,999919524134969366),(687,8855301948774091194429),(688,47834125090838),(690,131953946189936),(691,15168323698),(693,30790016974870),(694,224854020554795),(695,1121523313090437255),(701,8121098305),(702,1139547610761887858),(705,1139547611030405303),(707,5368922134),(708,1441220604597854264),(710,50583642456090),(711,1139531660124495928),(712,5839044663),(713,139102986150002),(714,76171182126845784897822768),(719,1747451633954258978),(720,282280554242609088729612304402),(723,1842027226129039394),(724,3449143),(725,16980345017),(726,3514655),(727,3547451),(730,6368924223503971487847260795256872),(732,3449113),(733,3514649),(734,3547417),(736,391843957598208026),(738,3383583),(739,413),(741,1121530462063755417),(742,916146359274931756155043266610),(744,8121122872),(746,127005942538418),(747,517946946456313882),(748,1004405532986228875),(749,1328616868608802850),(751,3186987),(752,9187460449436949430387),(754,14966718634),(757,96723363809152957745594416),(760,569519521498012310903213572211),(761,3350835),(762,9298194926832661831741),(764,50582903799830),(765,1139531114798792861),(766,3547447),(767,9298276032309361516649),(768,9335174015264878207062),(769,3416379),(770,1414190210337841178),(771,563016481593196635),(774,420),(775,15705358563),(777,66528238862392),(778,1116998272919207993),(780,896373164769245056595105497114),(781,3547457),(785,1657393389933256808),(786,124804368777350),(787,416),(791,113),(792,86447494243346119155220567),(793,80273610948643),(794,428),(795,3514715),(796,3481935),(797,3514703),(798,3187027),(801,1139532215182966941),(803,517964540790104086),(807,424),(808,414381199000559638),(809,6752228993240006836360),(810,58830046847058),(811,121510599155912),(815,33853797224871843596697634),(817,74962256325246109491781767),(818,80273610948709),(820,1139547610090717298),(821,136902151209120),(822,199027308847139),(824,76473745632143924662911090),(825,1139547611030438067),(826,16644964472),(831,3416427),(832,100617059246215),(834,32438948806682),(836,1035908187906162790),(838,1085473625619161241),(840,213014),(846,30225580726320028983771163),(847,986407080079966322),(848,3449203),(852,100615582826610),(854,1080944184179867760),(858,702641815480746012),(859,1085494518957662409),(860,1116972981198831736),(861,1053922586415644778),(865,1004420377198420115),(866,37480832969660159133810722),(868,1024091),(869,47834125090841),(870,175926223011888),(871,1085473625619013777),(874,986394433817034909),(884,23623344157),(890,124259512541298),(895,80),(907,517972787932479526),(916,8389353552),(926,76171219038350535755956427),(930,63779392733266),(931,12282175635),(936,1139547610090455154),(941,986407080079450226),(943,6973711533054328791094),(945,13087408262),(946,1288079527045980215),(948,1288149352678916118),(950,753744),(951,8191340775807120490610),(957,127005405601927),(963,9298239943588489093232),(969,23623344219),(975,1597554),(986,4464580488031405129753),(993,6107512851),(1001,32989308665882),(1007,188023401275414),(1008,1035949972367917177),(1018,986406526230118514),(1029,999917328266371207),(1033,136904365760626),(1036,1058472919582457970),(1040,25233924197),(1042,6107144214),(1044,981890282352779328),(1045,6107537434),(1046,196819561537571),(1047,12953297049),(1048,8486502191785355919560),(1049,477436539035803688),(1050,157236270161942),(1051,10552654622728702066710),(1052,1024029),(1055,32989308600346),(1056,977399330331181209),(1057,15168151666),(1058,1139542662825082994),(1059,1693419988130340967),(1060,1035947773545725979),(1061,66528037625912),(1063,114852565094406983399596124),(1065,193530959708304),(1066,7505115550093174195750185911320626),(1067,157233853972505),(1069,3481959),(1070,8121024568),(1071,69823546729544850863652978),(1072,66528239034471),(1073,6107389974),(1074,9187464955233519591538),(1076,8080642278820318175346),(1077,292766964819116057),(1078,3547423),(1080,828762948495417479),(1081,1080983767806247005),(1083,103366643630194),(1085,1139547610493419634),(1087,1139547611030438076),(1089,11806479223652350386231),(1090,226507516149825),(1091,1441187618846343197),(1092,34458075451054093767082002),(1093,11437526296992653131814),(1096,1121523864993988761),(1097,6912925718),(1098,9335137999664885547210),(1099,963850593868234838),(1100,58830449360938),(1101,3514721),(1102,986391134678147211),(1103,132502896558225),(1105,707150362641645626),(1106,12550750235),(1110,8892402614600272584813),(1111,8389533725),(1112,981864992377716826),(1113,1134987379708313724),(1114,864771402066083904),(1115,837749804301860922),(1116,16912711824),(1117,122060556427459),(1118,71938244446040934287818886),(1120,1139542662825083059),(1121,14020088509751536082989),(1122,202317723664432),(1123,3449175),(1124,2810143),(1126,3383639),(1128,819735405792378934),(1129,981886983817371675),(1131,1139532216458084546),(1132,129208120131698),(1133,792356586586802898517442912311),(1136,542279700448223087761007190156),(1137,896338109720888330699430953002),(1138,13872514559911175979064),(1140,76473192157747074961719434),(1142,122060220686486),(1143,8486484121854327742506),(1145,93696215650149293986603046),(1146,75264229273463527566000182),(1147,8633895941007986835498),(1148,131956025802833),(1149,1558361476728315963),(1150,221),(1151,1288079524898250777),(1152,16107651130),(1153,16107618358),(1154,1139543212648169648),(1160,106114617385105),(1161,127005875364010),(1164,68723839205405),(1166,130857387450534),(1169,1071959527463968907),(1171,1035930179346415643),(1174,842274297670213779),(1175,1085498366644265136),(1176,3481969),(1183,9150639008432972570679),(1184,7505041265227561212034497792335922),(1185,1116976274834137143),(1186,139104395952333),(1189,1071985919098314891),(1195,1116999922856960055),(1197,76472749431397803013767362),(1198,213858904277035),(1201,3481963),(1202,16980476124),(1204,11585073225236054728730),(1206,562985691509047338),(1208,1085498367650955313),(1209,122060489121946),(1212,1139544860908855483),(1213,14020088508102268911676),(1216,3449191),(1218,999917328870465671),(1221,1067475172176052429),(1223,8634112159971199967296),(1224,1139540462862344349),(1225,9187577558973267247304),(1232,103375628089504463476916294),(1233,134702725046299),(1240,999917328870744214),(1243,999919527894032538),(1244,157236001456153),(1248,68727597850680),(1251,1540294300586926150),(1254,136905573990589),(1255,1441220604597829661),(1258,1121523865061171353),(1262,30226503189645946920697890),(1268,157234122432534),(1272,450391851527397416),(1274,1657386792527913033),(1277,68723839270941),(1278,999917328870719511),(1288,202317723697256),(1289,23623311433),(1290,138550948094010),(1295,1139516820946157725),(1304,999917878962077719),(1309,74962256325246109491986630),(1310,1139516820946133145),(1312,139104932790456),(1313,3514711),(1314,139104932823228),(1319,999917878962176135),(1320,1396163716999209010),(1330,16175161566),(1331,4362567728),(1332,157236001693722),(1334,13208413754460270772294),(1336,116010826260627),(1340,71939757254709658328088714),(1348,71939609680754869359984774),(1350,16175128798),(1356,986394433816969373),(1367,869298093920854161),(1368,106115422748825),(1371,75264635322574957228515506),(1373,563012083009585200),(1382,1666466560019808338),(1390,9335151511563212128460),(1393,68723839295536),(1394,1085473625686147217),(1401,1085496717980950733),(1402,65288783368158364753363089),(1404,132502896590993),(1405,1121502422637977753),(1407,139104396075228),(1408,9335052420824926757018),(1409,1085473625417654417),(1416,12550750362),(1418,1396214294534086678),(1420,981904030141407378),(1421,188023401275474),(1422,16980345011),(1424,104580717454782197068726298),(1428,995415927595483293),(1431,1085498363825406097),(1435,12282282134),(1436,1121515617918664857),(1438,1121515618656944322),(1439,136905372786904),(1440,8670987648018593210506),(1443,136904768413846),(1445,102816619405466),(1448,3506241),(1450,103366643761299),(1454,8486502191235264069766),(1458,102816082509963),(1460,1040432681274695830),(1461,64684099083895969310842941),(1462,9150404801458388541468),(1466,11437499272096421175334),(1467,139104060145843),(1468,23623245916),(1471,1135043460169924701),(1476,15772115115),(1478,188022327492663),(1479,1958123),(1481,1080966175620202523),(1482,8855274910680431263771),(1486,9298244511517399384240),(1492,100617059221639),(1494,995415378779332754),(1495,138553096110173),(1496,203417369329699),(1497,981886983817895994),(1501,8634076146023963771018),(1502,968374537145409671),(1503,4362567736),(1511,139100771729578),(1517,138555109884024),(1521,4362534960),(1523,12550758539),(1528,1139531114798727325),(1529,1139516821147680944),(1532,139104932954299),(1533,753729),(1535,1558304301117038618),(1536,128102769434758),(1537,282280554095035138888916336658),(1538,72846525446946367144100034),(1539,139104060145757),(1546,15503966383),(1548,96768768655403),(1549,15772401839),(1550,175926223011896),(1551,9187478466036227449016),(1552,102265051635847),(1553,131953609809974),(1557,16107307089),(1558,13208386729564038815782),(1562,16175055023),(1563,8781704123664945242247),(1565,1135033558256771143),(1566,307039356319764441215623823388),(1567,138555109376144),(1568,563012083009683516),(1573,1121530463808970936),(1576,13355960682153648021546),(1580,1630361895557619754),(1584,122607359090854),(1592,13872496542763753201720),(1596,8191345281055143190685),(1605,1058470170803429546),(1606,999919527893614667),(1610,13208413754460270772299),(1611,11437499272096421175318),(1612,139100771729562),(1613,1040454121281675399),(1616,119857236893723),(1622,1139516821147631786),(1623,8781686107067412504710),(1624,117659959230487),(1625,8120926288),(1626,991324),(1628,991312),(1633,1396163716999208998),(1638,1819518574713471015),(1639,968380582781444234),(1645,1139541007517220970),(1646,100617260572822),(1652,76473265958251212253388978),(1654,1630397080600928330),(1656,128108541304966),(1664,138553096011869),(1671,563012083009732650),(1672,9298239962829606625341),(1674,1080983767806246939),(1675,96768768688167),(1678,66524816007216),(1683,102816619372694),(1686,981902378725490711),(1688,130857454854339),(1693,2535548816574497813508442351271970),(1698,104581381609640741120475162),(1699,9335043381186522202265),(1707,72539681625894416395108392),(1708,1135035763588415581),(1709,16644964573),(1710,190222692999197),(1711,12766200843584865525818),(1713,1121523864994062489),(1722,12987642871353170952312),(1724,869295894964707473),(1725,16174686353),(1728,1558296054712639514),(1729,1135026965348057115),(1741,1085494516071653521),(1746,9298240006267967332527),(1755,102816686727334),(1766,11437526317883373985814),(1767,106115489857681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a721ddc0270a05 0x9c69d43c7804e 0xfe601385b487e3 0x138a1c4c0270711) (w 0x23f41314027804e 0x98e364881d04a6 0xbe01781a5045d 0x3454348422f88a2)) (q (w 0x1ec004809d045e 0x17424a8d14845f 0x1ab428980630072 0x1fd202ec22f0f9e) (w 0x21cc2c6422f88a2 0xb9a20cc7f31a2a 0x8bc417842190e6 0x116c028442580ba))) (q (q (w 0x1c5447f8735049a 0x1fcc3c287cf084a 0x17411786350b5a 0x33c21044258046) (w 0x17602e822f084a 0xfa4113830309ed 0x1f3c42086f30216 0xd241cc80130eb6)) (q (w 0x14b41d840cf8042 0xf6c12782b90aea 0x1f3c374841b103a 0x1743ad83490042) (w 0x1c5442b85c50cb6 0x1740118785019e 0xc39a80db06d6 0x33e05b805d000a)))) (q (q (q (w 0x98c40d81ef00e5 0x1c5401187850ffe 0x20bc38a808100e7 0x1e1406780d30fe6) (w 0x1062067c0b70046 0x109c1c9832b105e 0x8be02e8021012a 0x345424a818d0ad5)) (q (w 0x206c0f7808100e6 0x1e1438a87f304c6 0x1ce11780cf0046 0x199c25485fd1629) (w 0x7bc091841b0a3a 0x195c17187151036 0x26dc03d809507b6 0x1d6c1ec87f507a6))) (q (q (w 0x1406780730692 0x1f3c011878500ba 0x16f4026405d8042 0x250c333861b10da) (w 0xb8c3c287150836 0x1ec04d809507b6 0x1ffc3fa83d3136e 0xd2401087cf0e9e)) (q (w 0x39c20d40738072 0x17142dc865b0146 0x20443588570b92 0x26c0f140a383d2) (w 0xb7c18b40cf8356 0x27ec159881d12b6 0x254420850b0732 0x28c38a880b10ca))))) (q (q (q (q (w 0x1cc05b80d30e6a 0x1d6c02e87b30f9e 0xd244c280cf0f0a 0xbc356405d8042) (w 0xbe01c805d08a2 0xe240ec83110f85 0x1ffc65c82e7063a 0x1fcc131881b0e9e)) (q (w 0x841a8402f805e 0x17607188d28043 0x272039c4130edd 0x133c331409d8012) (w 0x33e20982988147 0x39e3c685d70ee9 0x8c3dc83df0e75 0xc6c61e8b1a8247))) (q (q (w 0xb9c37f88c7063a 0xecc09180e30c1a 0x834209810f100a 0x78e04188928247) (w 0xd9c466831306f5 0x8be18c80831046 0x83408781c10e35 0x23c03a81a084c7)) (q (w 0x4ac2b78b690baa 0x104c2bf82031226 0x48c407429980a2 0x3c0ce889c8567) (w 0x1441018871125a 0x1e8c14c82b285c7 0x1e2a14cc7db05c6 0xace20987eb059a)))) (q (q (q (w 0x224a171c893101d 0xd4640783038116 0xb8c09581fd1b6d 0x1e8c02887eb0106) (w 0xacc14c871b04c6 0x4ac0a842998826 0x1b2c20f8c3b0cce 0x52159c0230f72)) (q (w 0x7cc159831f045e 0x1fac2bf871b04c6 0x5601187b91046 0x8be011854d0f71) (w 0x48c0ee819d0f45 0x22f20eec80f03ca 0x77443887a3011e 0x117c29981e50246))) (q (q (w 0xc6437c818909ea 0x1f6c32d86af0792 0x14400a88230afe 0x203c117881d0532) (w 0x1be200ac5c70826 0x58432f4123965e 0x21745df8be3063a 0x4ac09141dd8dfe)) (q (w 0x144117881d002a 0x1d540ee40158afe 0xa64411878b03d6 0x48e269843b002a) (w 0x2c0c08581b915c9 0x227a117c6f90373 0x13d422f87b50242 0x1c6c37f83190df2)))))) (q (q (q (q (q (w 0x48c3dc8187045e 0xa6441187eb0afe 0x48e00a878b0826 0x144091862f1039) (w 0x227c10e84f48247 0x216c40e80510312 0x192437c8319063e 0x203c61d87df0ac2)) (q (w 0x543c5808b0246 0x562bf84130fd6 0x732091c34907a5 0x183c2b3422f83b2) (w 0x121c0af827884c7 0x30b214cc2db18b2 0xbd402c427584ea 0x29a420f82e70576))) (q (q (w 0xde42d685c70cb6 0x21631a8a43010a 0x167a092c5db0249 0x1d3c3ff82b3857a) (w 0x1f4c0e4869085c7 0x216c35081c68393 0x18345f184230466 0x34745718a670c9e)) (q (w 0xd9e3a787ff1022 0x1f4c11082331065 0xda21b5c1e70322 0x88430885fd04ce) (w 0x20241b385c7021a 0x1e721ccc74f0ffe 0x40a1d8c1af0bae 0x6bc01e874f057a)))) (q (q (q (w 0xf263ff874f0b3e 0x167a1c4c1d90711 0x53c02043d983b2 0x1066252836c87d3) (w 0x22c2210c79f001d 0x43c4768413018a 0x16a40ea807b0116 0x6440a282210c1a)) (q (w 0xa1c22e8121116e 0x109631284cf001e 0x714212804102b1 0x10600782870c4a) (w 0x155c0ac84cb14f1 0xa1c31280410ef2 0x106210800f0512 0x3c143855700a1))) (q (q (w 0xfa443f41598c4a 0x10861298287093e 0x2254098848108ad 0x28ea098c14f0996) (w 0x128c1b644258c4a 0x13cc1ed82ce884f 0x11740b4842712ca 0x133c35d8145084a)) (q (w 0x564210813102aa 0x3c14a82870512 0x83445180410c4a 0x772167c0411932) (w 0x104c1e288b512ae 0x18cc51d8c3509a6 0x10ec14382950c4a 0x36c212c7d7099e))))) (q (q (q (q (w 0x5544688c99059e 0xa240ac84210262 0x18940078295050e 0x109c5bb40db8082) (w 0x36c21288b1028a 0x108409886bb02aa 0xa1c14a862504a6 0x564468800f0512)) (q (w 0x32c4ab40db8082 0x330c3e7838103ca 0x183434985a90c46 0x1aec22f81210b8e) (w 0x2a24698845d112e 0x18942c0841307d2 0x2344020800f050e 0x32e06d88b302b2))) (q (q (w 0x10e04f84eb0085 0x1f5c4ab851f0c25 0x27c20c8380813f 0x10ec31280210086) (w 0x146a021c6bb07c2 0x1ec0ea409f834a 0x225c2d4850111da 0xa9432a860d1132)) (q (w 0x5a402182db013e 0x2a2422e86bb0242 0xa2c312814507d2 0x2344020800f050e) (w 0x32c45883e102b2 0x10e29380db1166 0x132435d84190d59 0x25cc4588051081a)))) (q (q (q (w 0xf144ab409f8afe 0x15dc35781530a76 0x1ab425f85c708c2 0x87c14b840d186a) (w 0x15fc4b984990a3a 0x27c3ed86690fae 0x124c468851b044a 0xa2c0a280430d12)) (q (w 0x27e028800f0c4a 0xb6c3e082651175 0x108c31a88991136 0x103426486bb0d5a) (w 0x3c0a2809f00a2 0x27e2bf80430d12 0x14404f84cd02ad 0x32e03383ba813f))) (q (q (w 0x22dc0628685032a 0x258c62887cb029e 0x199431981450c9e 0x10c3448051001e) (w 0x1f0c06540db9162 0x18cc20686bb05b6 0x22c400780510cca 0x17bc1fa81988263)) (q (w 0x218c34280530002 0x51409888b7018a 0x36c45886650c66 0x146c251853e81b7) (w 0xf5c111822519d2 0xa2414581451176 0x1f3c456848a8263 0xb245bc83190622))))))) (q (q (q (q (q (q (w 0x20e43ed813107b6 0x18d4327889b12c6 0x1aec31286b5028a 0x27c02886e7081a) (w 0x3c021868901b6 0x228c20583d6813f 0xa2c31a889b013e 0x36c10683b30512)) (q (w 0x3374384409f801e 0x26e43bc807b031a 0x51453486910d0a 0x18d42d688b7001e) (w 0x55608088928263 0x10c344809f0262 0x104c47e88ba8087 0x3c06d8043112e))) (q (q (w 0x22ec20180de8087 0x36e24d8784813f 0x97452284070225 0x44e32d806481bf) (w 0x4c61fb844905f5 0x201444d8a130351 0x106a0acc3e10eaa 0x12ea0b4c3e31136)) (q (w 0x163a0ccc25d0c86 0x87e65a81a587b6 0x30c033422583e6 0x1dfc1dd81710d22) (w 0x1b6c06542878e7e 0x6146bc428b8dda 0x1a4412280c30516 0x144143808103d2)))) (q (q (q (w 0x2aba14bc1e50142 0x12f402886eb04ae 0x95e05082970efa 0x1bac3fb818509d5) (w 0x1da40f784bd00a2 0x16b405080a70efa 0x30c06541ef8c6a 0x23fc348872f0e3a)) (q (w 0x95c0f782870102 0x912065c6350b5a 0x5e40a8828b030a 0x74c2b581210326) (w 0x28414380510102 0x1eaa0c9c10d0bfa 0x4840bc8151030a 0x1df40e980510dd6))) (q (q (w 0x15fc0658193014e 0x32e08685fd0142 0x1eac3a487ed0099 0xc843fc41858046) (w 0x1f0432d872d01be 0x104c3a480670fda 0x37c5b2805c81bf 0x2dc3e08383001e)) (q (w 0x6140f987f703ca 0x16dc31a85ad0d22 0x8c3d585c70c22 0xa1406580510252) (w 0x2d2c3ca405d8826 0x17405c80c10e5a 0xa140658691016e 0xe1c19a405d8826))))) (q (q (q (q (w 0x1fdc02e81e10173 0x18440c281e503e6 0x18d42d685c70b6e 0xa1406580230f56) (w 0x14fc3f7405d8826 0x51425180df8fe2 0x2be427989050256 0xc643fc889f0312)) (q (w 0x19420f83210fe6 0x1bac02881710fda 0x196c2bf874900ba 0x104c14280cb0b8e) (w 0x1a4406181d880bb 0xc4c21f40cb82e2 0x1ffc40182d50ff6 0x10d42198821100a))) (q (q (w 0x18344c085c70d5e 0x2bfc3a7412987b6 0x734065866d0eaa 0xf7418e81290776) (w 0xb9c032841f07b6 0x258c02e838b0d92 0x1762e3864f0cb6 0x1bda065c0bd0661)) (q (w 0x1f402f41298312 0x4ac05c8b6880fb 0x1a1a05cc1fd00a2 0x108c0a187c303b2) (w 0x1c541bb871305b6 0x1c3432789630dfa 0x134c2c141718e36 0xe2c364871b02e2)))) (q (q (q (w 0x1c3438885c70cb6 0x29c42f04185885e 0x22441d18cf1072a 0x14404b820310e2) (w 0x104c14280b9030a 0x3143c640b980ba 0x41401241858f56 0x6d458e8baf1a02)) (q (w 0x1d1c66e819d0366 0x104c04b82e707b6 0x18bc3648170804b 0x25e388842f0e1a) (w 0x1c3431a889b0716 0x1c546cd86d682e3 0x104c14281710af6 0x9438c80230e0a))) (q (q (w 0x96028805d0172 0x5f427a845f10b9 0x2e618c81eb1a3a 0x196c1c58519012d) (w 0x1c5418c870d0b8e 0x2e46bd8719063e 0x1c0c37d86cf0e0a 0x1c3438080c5017a)) (q (w 0x25e36b831f0e2a 0x1a4405cc1a90661 0x1c3c18e8097017b 0x1c0431a86370dfa) (w 0x25e2bf86ff0e1a 0x5c610483b50b95 0x2320c9c10b1561 0xc12046c83503be)))))) (q (q (q (q (q (w 0x172c3c5851d07c2 0x443be82090a0e 0x13cc2518413050a 0x114a0d4c7850afe) (w 0x1e2c48288f7028a 0x1df40d487890c0e 0x62427984a309ea 0xa1402e809700a2)) (q (w 0xc642bf86df0826 0x9437f831f0f0a 0x1ac23888e88353 0xe54129810506aa) (w 0xfdc66784c1015a 0x104c142842f1246 0x24bc14e829502ee 0x1ae2bf80510312))) (q (q (w 0x11c409a85ab0161 0x414195835500c2 0x104c14280ad072a 0x2546574061853a) (w 0xb1c168806b00c2 0x6242bf847f125e 0x414018406180a2 0x218c18487910063)) (q (w 0x25c028807b0122 0x1bfc18c805d004a 0x104c14286350b5a 0x21041a2839480d7) (w 0x55c2258035180a 0x242f2889f008a 0x13d403081050062 0x18dc37f83190afe)))) (q (q (q (w 0x25c02881890c6a 0x104c142805d004a 0x8845d9400980d6 0xc442f283bf028a) (w 0xc631a86370376 0x1e443eb812111e5 0x20bc004891d0f4e 0x18408685fd0062)) (q (w 0x15fc028818909ea 0x18d431b86ff0632 0xa1402e80970352 0x1792004c0250826) (w 0xb9a022c00d0086 0xdb43fe80ad8712 0x3c02585e5028a 0x4c4491866d008a))) (q (q (w 0x13d4030877b0012 0xc64028857f0312 0x193c4b18637063a 0x25c37f84a30c6a) (w 0x104c142802500ba 0x66435b86ee8013 0x357424386d90846 0x12d466d843105b6)) (q (w 0x1b9c37b86070df2 0x18d431b831f0012 0x1bfc251864f12c6 0x2ba004c413050a) (w 0x41403b838f070a 0xc1c39a8a3b0b56 0x204425f8d5d0536 0x18d431b857f0862))))) (q (q (q (q (w 0x30ac012805d012e 0x128c40d8607103a 0x1bfc18f8413050a 0x2e406640458012) (w 0x20bc227850b035e 0x18d431b831d00a2 0x9402e80970352 0x1d3c3ff8413050a)) (q (w 0x11437f831f0012 0x1cd443980ca808b 0x3732030c74f0ffe 0x34740b0829107ea) (w 0x1143d9880901de 0x1ffc3a78061105e 0x9404b80091036 0x1bfc18e831f00ba))) (q (q (w 0x17f431b85c70c22 0xa140d48635021a 0x30c05640098826 0x1ffc3a783f50d22) (w 0x153a022c31d063e 0x13cc0be8189030e 0x1442bf8009008a 0x260d486ff0632)) (q (w 0x172c37089a30db1 0x82400c89190662 0x141c3718d010df2 0x6240c386ed0db6) (w 0x1bfc18e805102fa 0x18dc2e386bd0c22 0x25c00483a30c6a 0x104c142805d004a)))) (q (q (q (w 0x1b9c09d85148033 0x2bd401840458946 0x14f402281c300d6 0x5141d182090b96) (w 0x9404b805108a6 0x2427a847b00ba 0xc642bf801909e6 0x104c37f82850352)) (q (w 0x205c6ac83048063 0x172c28e803107ee 0x51447782090a0e 0x1464251842f08a6) (w 0x15fc00c84f309ea 0xe8c37f831900a2 0x17401280970012 0x2f200cc413050a))) (q (q (w 0xc631a8637063a 0xc405b8171035d 0x2400c87ff0e9e 0xc7c02e8025012e) (w 0x104c14281a90dfe 0xfdc0a280de8013 0x66251842f08a6 0x1fc41888ced0bc9)) (q (w 0x193c4b180190262 0x62427984a309ea 0x23e418c857f0dd6 0xc621e82208033) (w 0x222c11981370521 0x32ba022c0ef1a3a 0x11402387f70a32 0x328441781050f56)))))))) (q (q (q (q (q (q (q (w 0x643ca81910062 0x1d2447c86eb0312 0x18442fe80090fda 0xc7c0d485c7021a) (w 0x25c02886ff0632 0xa142bf805d004a 0x5cc39d40098826 0xe5c0098c008033)) (q (w 0xee2009c0090166 0x2ca4099402585c2 0x23b44d882a08063 0x2be402840478012) (w 0x1862d381d080bb 0x794448862f0e29 0x25e25c857c80d7 0x2042056c3a309d1))) (q (q (w 0x9cc0be84e7118a 0x205c1f985470462 0x1af4349845f0a3a 0x1ccc2c08a410b8e) (w 0x82c2e5800915f6 0x1cca057c3a313aa 0x2444f486bb013a 0xcac1c98a4f00f6)) (q (w 0x2bc3cd8191051e 0x147405686350b5a 0x1e0c1d1820b0b96 0x52a04ec0090046) (w 0x175c11c805f0bc6 0x27a405d80870442 0x2c60f6853a815f 0x2a34059c62f1021)))) (q (q (q (w 0x6e437840b98012 0x287c0578732817b 0x1bc44bc810b0f36 0x79443683db102e) (w 0x434173851d0a3e 0x2f440888611096 0x1e0c3a680b9100e 0x2be04e88150046)) (q (w 0x2e617386f51ab1 0x2e205ec0090595 0x15741a640cb8c1e 0x204440a87fd0196) (w 0x27405e80af100e 0x2f61fa8862813b 0x1cf4348844713f9 0xd240918227016e))) (q (q (w 0xf6c27280b91ab2 0x2437f82e70632 0x204404e84c7015e 0x2dc10b409d8c5e) (w 0x1e4c333886d14d2 0x209439983c5102e 0x2743f1808b0fe2 0x1e6a057c0230f06)) (q (w 0x1f8c04580af10c6 0x1fc40118783013a 0xf146ac8646815f 0x2bc01187830116) (w 0x2e604e87e30fe2 0xf8c0f28a3d0e65 0x31432885c11ab2 0xccc05c879b0322))))) (q (q (q (q (w 0x1f8c04587f1015e 0x2be0118783013a 0x1e0c04e80bf0fc5 0x41c6a340b98046) (w 0x2e405b80bb0e66 0x1a439940cb8f36 0x22c06583db0806 0x1e6c057809d0fc6)) (q (w 0x142034c0230f06 0xaec02c40af85fa 0x226c5c6837b083e 0xf453486351486) (w 0x1d3404e87e30116 0xfbc01187830ffa 0xf6034881705ce 0x1ccc083824d07d9))) (q (q (w 0x2dc17383db07e6 0xf41e288170172 0x2dc2ad403d813a 0x18bc61a881080b3) (w 0x1f8c042859080d3 0x1ff43a680690826 0xf438980230f06 0x96c55786f080d3)) (q (w 0xb9c40b83e30e66 0x14403487f10d92 0x216004841480d3 0xbdc43d847911ad) (w 0x2e644987ee813b 0xb9c0f981a50fd5 0x1fa43ee87a90d92 0x87c3f540cb8012)))) (q (q (q (w 0x1fa43d481f31382 0x52066c0230012 0x70406640df843e 0x4c665880a8819b) (w 0x240668133807e 0x32e01180ca819b 0x1fdc3d581f30099 0x16b430887490fda)) (q (w 0x18d42e383b70b76 0x32e06580230106 0x15fc095812902f1 0x1fa40418893101a) (w 0x4a633a80510012 0x1cac0698b6b177d 0x32c112801513f6 0x7cc066810f0356))) (q (q (w 0x4a400480230f52 0x17442b18bbe819b 0x1eba09ac1f305ce 0x4d406f413b83c6) (w 0x5c09d40df83e6 0x8c09480cd01be 0x2a401f40cb8196 0x37e0048132819b)) (q (w 0x1b2438d40cb8196 0x117c4b88a668253 0xc6418e853507e2 0x171c1738cb90d5e) (w 0x1c544e0857f03e2 0x1bf4387851f0c5e 0x79422a41338e32 0x87c173807b1962)))))) (q (q (q (q (q (w 0x2438587190152 0x9c16041358196 0x4d4382402796a2 0x32c09941358196) (w 0x32c38281350e36 0x18fc18989a08267 0xc7452183eb037a 0x1bfc31a82e70636)) (q (w 0x24385870f0d92 0x32c09a871b0266 0x32c4054870a8267 0x4cc01180090196) (w 0x32c30082e68197 0x1e4c3f541338012 0x4d631a889b0012 0x20e439580d31695))) (q (q (w 0x4cc3f581350fba 0x704004803f021e 0x16b4308804c8267 0x18d42e384bd0b76) (w 0x1d243f687ab0efa 0x204c0d08ab6809b 0x2d1a09ac1fd08c6 0x1ec180813b843a)) (q (w 0x2430688931302 0x224c65880cb03fa 0x268431e81cc8297 0x18e428683eb063a) (w 0x193c17386ff118e 0x8c06f41578c1a 0x2d1c65840df8266 0x2a4065800900f6)))) (q (q (q (w 0x32c317871508ea 0x4ce06f80090e16 0x143418e832f1635 0xb9c37f88c70c72) (w 0x586155860d0c9e 0x1bf438781330e22 0x4ce06f80090e16 0x1c2c06581350261)) (q (w 0x52a065c0df0012 0x1c2c06587110556 0x32e09980df0012 0x176406fc92d001d) (w 0x32c2bf815103ca 0x176409780de8263 0x31840be8be303ca 0x43c3de87a90256))) (q (q (w 0x37e0658009007e 0x4bc5b4808f00e9 0x15fc0a881e51226 0x5c09580cb0012) (w 0x8ba00bc10d00a2 0xc9c4a282a106ae 0x134c16286df002a 0x1cfc3bf87791426)) (q (w 0xf6c17a87891206 0x1bfc173808b0112 0x196c21d80510152 0x5c20a85c70d5e) (w 0x1d602880df0012 0x23e0a788a50205 0x37e093805f0bb9 0x49e00480170199))))) (q (q (q (q (w 0x22c0088b3f1205 0x5c01f8075024e 0x9841be40178012 0xb746934075992e) (w 0xfc0658009021e 0x40405441278012 0x143410c412f8742 0x4ce5bc831f0556)) (q (w 0x202409ac7ff02c1 0x18344c083a90c5e 0x32c3eb803a8297 0x1cc403c86ee82a3) (w 0x1e641e8803b02e3 0x32c02887c70f5e 0x13c03c86f68077 0x582027c0cb02a2))) (q (q (w 0x43c1d4804f1042 0x18d42d685c70d5e 0xec004860d1302 0xee00b808500a2) (w 0x1e6434483d102e1 0x2cda027c0cb0f5e 0x2604054807b0276 0x1d1c02782ab0c1a)) (q (w 0x144340810f0076 0x5c04280090196 0x67444e84148077 0x13e0288009024e) (w 0x32c693807b0151 0xee01d804f809e 0x1dfc045873f02c1 0x2a4202813b8116)))) (q (q (q (w 0xec0a8c03f002e 0x75c098403b8012 0x49c6938003113a 0x243de810f0196) (w 0x49e08680090f52 0x582098c62f1011 0x58630689810752 0x4c42e386af1042)) (q (w 0x19d406c80f482e3 0x49c054807b02e2 0x2400b803b082a 0x1fca00bc0cb00a2) (w 0x9e3d9874f004e 0x4c201dc3230dfd 0x54206cc0a90276 0x3ca00bc009002e))) (q (q (w 0x189c30185c70c22 0x1e2c3b287a281e7 0x24441d640f58ff2 0x4ee00b80cb024f) (w 0x4b20a8c82f0195 0x2c445aa83cf01ae 0x54409d814f0496 0xeb2096c017010a)) (q (w 0x5c0a880cb0372 0x53e00b80cb0d1a 0x30ac55d818f0e69 0x2ac4139810b02fa) (w 0x5c065824b040a 0x53c09d83c5002a 0xf4004808502a2 0x5e09680170196))))))) (q (q (q (q (q (q (w 0x14201eca690091 0x6840ed4017802e 0x5c065812b03f6 0x8242318c4a8093) (w 0x2112095c0170196 0x164c12e847d01f6 0x8dc07840fb802e 0x11f403f8574825b)) (q (w 0x1bfa09dc0171086 0x62413f414f9856 0x62464d41718afe 0xd3c40c80410146) (w 0x10ac46c84a10796 0x1060428051002e 0x12c458e83470951 0x2e7427a88d708fa))) (q (q (w 0x2db2051c0170afe 0xbac5df816f07be 0x5de0378173802e 0x5e405184490276) (w 0x1e7c2bf83270312 0x10400b80510092 0x28e04280cb075a 0x5da09dc23102e5)) (q (w 0x104051813b108a 0x12404283ad002e 0x2fa051c0cb00a2 0x4ee22f88f5172a) (w 0x3c019844d0619 0x126403f83cb069e 0x5f40bc8c370892 0x128c338806f14ce)))) (q (q (q (w 0xe9c59c85530276 0x13a4231812b0412 0x1243cf80a3003e 0x2408780510afe) (w 0xbac06583ad0876 0x5c200fc085002e 0x2bcc01b403387f6 0xf341e183ab01fa)) (q (w 0x236402088430942 0x21402880170856 0x43a01bc0cb00ee 0x1440248009025e) (w 0x30dc1af800e8083 0x1e419381891652 0x2142bf8041020a 0x1443cf801f00ee))) (q (q (w 0xd82020c0170196 0x186c31a889b00ca 0xdc02080fb021a 0xde00f80510092) (w 0x238407f83cd07cd 0x2ca40a78105006a 0x13a409583a71672 0x7c03b8085006e)) (q (w 0x7e00b80cb0f3e 0xd600480a9021d 0x5c06586a900f6 0x10604580dc806f) (w 0x14400b84b50065 0x10401a4033810a 0xdc004810f002e 0xc6c61e4035810a))))) (q (q (q (q (w 0xb9c15681571426 0x1e2415583df0dfe 0x2d43ba877f0ee6 0x2a4521889b0116) (w 0x43c1d980170c6a 0xdc00f8009010a 0x16443bf81568093 0x19a400a80a906ea)) (q (w 0xecc00b82ad0656 0x18d4521860f021e 0x21401a8009006e 0x33200fc049003e) (w 0xd600f804f0012 0x23441a786c30569 0x6fc0c489230ef6 0x1e24481862f03ba))) (q (q (w 0xd404587750e7e 0x21402880170afe 0x13c004803f0876 0x8f459f4037803e) (w 0x5c004840d0336 0x32a024c08500a2 0x52037c01709d2 0x154c22f83250c46)) (q (w 0x32c01084630412 0x1943308931002e 0xe9459c82ef0f0a 0x1de43c1838d00de) (w 0x32c02880350116 0x24027803f010a 0xd601b801f0092 0x1443ef88c9011d)))) (q (q (q (w 0xde004804f007e 0x55c1c680330029 0x2141d980171206 0x1de4004877f007e) (w 0xfc3c082ab006e 0x8200ac04f0012 0x7c00b80150c1e 0x13c01f82cd006a)) (q (w 0x14200ac009003e 0x5404280cb024e 0x540c980ca802f 0x54400b83c5187e) (w 0x22e200bc0150012 0x5c17e83bd078a 0x214065805102a2 0x200a004c009002a))) (q (q (w 0x36043b640159042 0x7e0048a8c802f 0x8640183f50f11 0x443c188fb0725) (w 0x50c3fe40338012 0x306a01ac6870866 0x1f0c0ec40378012 0x1dfc3c181cd05b6)) (q (w 0x2f415e80348093 0x841ee8a130092 0x19b444d838b002e 0x30d2010c6350d22) (w 0x12602880358012 0x2992027c7931b05 0x27043d140658012 0xaca037c7a102de)))))) (q (q (q (q (q (w 0xebc43182330302 0x1e2440d81910fa6 0x1de06288030ea6 0x1e602880091829) (w 0x1fe18d83ef0839 0x2165718d1d0f15 0x1602047c03700a1 0x6041b440a38012)) (q (w 0xba2065c3af02fe 0x2406883d3004a 0x336247830a804b 0x34621a84371421) (w 0x2ec11a81c9110d 0x1a4206ec5c70c22 0x166004808b00b2 0x19a07dc2510d21))) (q (q (w 0x1e5207dc0fb010e 0xa9c3f040fd9abe 0x1cb439780bc81ff 0x3f411080dd022e) (w 0x3f631a86370376 0x3144257815b048d 0x1e641ae8d1d01de 0x1e5c3a087a10f36)) (q (w 0x26042e386110f2a 0x1e40bd867f0c1a 0x8207ec0fd01c6 0x8631a8637018a) (w 0x1d243f680450fed 0x171c30881c50042 0x3f40c8860d0b52 0x14207ec17b0cfe)))) (q (q (q (w 0x49e06282211832 0x142015c32b0055 0x2402095c17d1a2e 0x2ea4014412f8092) (w 0x20dc3c4805100f6 0x4ee00486350b5a 0x43c27c862f004d 0x3fa013c60d0d42)) (q (w 0x9c48180ff8012 0x1e4024813b00a2 0x1de03b87f6829f 0x6bc15f80d10b3d) (w 0x54460c822082a3 0x8cc0908115026e 0x3474077888b02fa 0x7140c8805100ee))) (q (q (w 0x1a4c3088049029e 0x4bc30685a90b8e 0x53e00481fe80ef 0x43c0a780cb0f11) (w 0x1d4c401813300a2 0x196c40d87a1101a 0x18d4521863b0b8e 0x43a099c3b30906)) (q (w 0x3fc028414b8296 0x1e1406d8044829f 0x1d3c3ff814b029e 0x18342d485c70c22) (w 0x32c3c0404580f2 0x11206dc7fb0e96 0x12403b81330c5e 0x9a022c079025e))))) (q (q (q (q (w 0x1e40e2813b029e 0x3f43c240278092 0x18bc02280490aba 0x5840874027804e) (w 0x1ffc404814f00ef 0x14840d640fd8cea 0x4c400a884701c6 0x1bfc61082f50646)) (q (w 0x14407f83530836 0xc002867501fa 0x1abc32d855d0052 0x12403c80450b8e) (w 0xe00480270766 0x2efc257823305c5 0x142c3c2842301ca 0x18344c088091022))) (q (q (w 0x604092400580f2 0x38418f836302fe 0x118441687830efe 0x36c0fa860d1302) (w 0xc4808675000a 0xe03c8049008a 0x1e52002c17d1831 0xa63d180278d92)) (q (w 0x1be206dc39b0a89 0x14400480a5113e 0x3f62f9832081cb 0x3f40cb81c500dd) (w 0x226c350850500b6 0x147c31a87450c1a 0x1e5c3d087a306ba 0x49c320833a80b7)))) (q (q (q (w 0x484043835b0b4e 0x294428485050466 0x2dd4257817d0ad6 0x2140c881eb01de) (w 0x260435080e50f16 0x108c306861b0bfa 0x20143aa8817021a 0x11402d880f1046)) (q (w 0x1222037c0790006 0xa44042c1470956 0x2b8c5df867f027a 0x203440a842302f6) (w 0x8dc26988030ea6 0xc022805b00de 0x7c406d40e580f2 0x2fec5df86bd07de))) (q (q (w 0x1d3411b85c715c6 0x2426480c681b7 0x31e571817d00a2 0x1dfc39f837100c1) (w 0x7ac0f888c30f02 0x1abc35e83ef07d6 0x171c5fd8bbf01b6 0x394063851f046e)) (q (w 0x11402d84d300de 0x6a030c0790006 0x7cc38d801d0126 0x17fc41187e10a66) (w 0x7d43c5401b8012 0x1be409082a30036 0x207421180e114da 0x1abc4078823102e))))))))) (q (q (q (q (q (q (q (q (w 0x6e30689810b8e 0x1294037c9f5055d 0x205440d897b091e 0x1a4c4018753101a) (w 0x2042049c5c70d7a 0xdc46ab40c78a52 0x59406382151012 0x2fec2a283ef07d6)) (q (w 0x162409e80930a3e 0x1af400d823715c6 0x1842e386110d5e 0x114001807900b6) (w 0x122425988988007 0x1a3c355852b041e 0x183435082330b4e 0x51c0b284888037))) (q (q (w 0x50409b8274808b 0x108c5df8be30036 0x3fc4dc810e8037 0x16e29f80510426) (w 0xbc402d81670d89 0x1d0c3828615196a 0x18d42d687b70f1a 0x2604134817b0cfe)) (q (w 0x1e400187af0c1a 0x1a4415981f680b7 0x9a429f821302ba 0x32ca030c60d1302) (w 0x59c362821b05f2 0x1d0c02d80a100c2 0x19fc3db878d0f5a 0x18344c0826902f6)))) (q (q (q (w 0x16e03c80030f5e 0x1ebc3d680ff00ed 0x1edc03c861500a2 0xf540c240778006) (w 0x1f82049c009016e 0xf6c04980e70d02 0x121c02882d305ce 0x1ec44c7817b0cfe)) (q (w 0xb4c04940c78012 0x1e340af860504fa 0xb9c1ed82f10d8a 0x9a402d8077018e) (w 0x1d0c032898f0f62 0x260426987af0f6e 0x19fc08685af0c1a 0x16e03c800302f6))) (q (q (w 0x574348807d023d 0x9a429f80610426 0x14ca030c60d1302 0x15402f811f08d2) (w 0x57410786910a12 0x1eb43a1853f0426 0x171c35787af0f1a 0x1ec44c7860d0d42)) (q (w 0x128c60382e680ef 0x1de3dc823100ee 0x1a443f0807b1751 0xb9c1ed809301ce) (w 0x19fc243805105a6 0x243d8898f02f6 0xf6c4b287b880fb 0x1dc03e84a305ce))))) (q (q (q (q (w 0x19403c805b0f6e 0x18bc3d9405b8006 0x16e001805b00ef 0x100c580802b0125) (w 0x2dc0c280bb0e4a 0x19fc30686a10f1a 0x2502015c00902f6 0xdbc2a283db0422)) (q (w 0x1f600480b70a3e 0x304049c0670641 0x16c3c687ad0e86 0x31e00185c70cb6) (w 0xfac11d82930a69 0x1d0c1b7854507de 0x1af4357851f0f1a 0x65403340db8b8e))) (q (q (w 0x12740a286850642 0x10bc06380db0946 0x1ebc3c687ad0e86 0x171c32d87b700b6) (w 0x31e26280790006 0x1e43d788610f65 0xc3db805b0a3e 0x62426040c7818e)) (q (w 0x157402886e30992 0x1e4001805b018e 0x31c4252806081b7 0x1ec406d87b301ee) (w 0x171c35780c7131e 0x1ebc3c687ad0e86 0x16c28f855d00f2 0x6ba001c0030f6e)))) (q (q (q (w 0x1e843cb8049069a 0x16e03c80030f32 0x1fb4024834d0fe5 0x16c06287f70fde) (w 0x43a02dc00300f2 0x48c080832b06f2 0x2dc20d83db07a6 0x18d452185c70cb6)) (q (w 0x32430740618012 0x3a063c02d0dea 0x4042ad40c9823a 0xc030805a81b7) (w 0x2405281e080b7 0x20141a6880e80c3 0x6845de40e5903a 0x2404d87e081cf))) (q (q (w 0x12433a40f78fea 0x2f8c002868481fb 0x2945de81e5031a 0x1ec00487e100c2) (w 0x163a002c0510d22 0x106c03083db03ca 0x144052c5c70cb6 0x16c07e869100f6)) (q (w 0x1fcc05e878481ff 0x3fc317874f0ffe 0x194a07fc12f0092 0x106c6808105003a) (w 0x1cec002810f0c62 0x196c3fc87e10586 0x1ec31a85ad0b8e 0x1902002c0090d22)))))) (q (q (q (q (q (w 0x41619e801d80ce 0x1e407f8005025d 0x2f2002c05b01fa 0x1e2c3fc8755100a) (w 0x1609780ff000a 0xd245ae80e700a1 0x541a6876a817b 0x171c35780a50262)) (q (w 0x1a44024807b0cea 0x208c02480e4802b 0x16c0018079002a 0x31c425879c802b) (w 0x1dcc0b7808b021e 0xc03c87a10f32 0x11c16f860e814b 0xe741a486f5044e))) (q (q (w 0x1ce408787190806 0x1e2406e808b0102 0xd6411740e580f6 0xbd420d82ad1426) (w 0x1dfc39f86ff0836 0x31c0878a690112 0x18d42d68a430cb6 0x171c30880a501ca)) (q (w 0x1400a805b0d22 0x11a063c0790006 0x4fc16f84910506 0x183c46b895b0462) (w 0x1cc4d8816301de 0xd2401686f50fea 0x1e12023c009013e 0x29a405a877f069a)))) (q (q (q (w 0x3940638047021e 0x18440018005014a 0x18d42d6807b0b8e 0x16c03c80150d22) (w 0x183c0188840808f 0xd2437a80731362 0x20439d810f0e36 0x1f6c3c580dd0116)) (q (w 0x1a4403d80470f46 0x16c0018079002a 0x24a002c009000a 0x1d243f685c70cb6) (w 0x294200ac0c50182 0x1dcc0b78a690682 0x196c02740318006 0x11e3ca855d0b8e))) (q (q (w 0x1f0c1e083e50209 0x18d431b82db17fe 0x1d043ca879b008e 0xdcc001808f000a) (w 0x13e0308050808f 0x9c11b80150299 0x31446d4015800a 0x2343be405b89f6)) (q (w 0x1f4c0e4811900a6 0x1854050805b0d22 0xdcc02382370b12 0x171c30886350b5a) (w 0x62a023c015000a 0x43c018805b14d2 0x18442d685a9008e 0x542e386350c1a))))) (q (q (q (q (w 0x3dc3d04015800a 0xc40aa810e8063 0x1e640018015016e 0x2405e403180f2) (w 0x1d043cb8092808f 0x1ec023810f0112 0x171c32d80310d22 0x1e400a8003000a)) (q (w 0x1ae417282628063 0x1fd42a4809b01ee 0x11e05b834910d2 0x11c08781551019) (w 0x2a403d804e80b7 0x43c11b8bbf03ca 0x1512023c04700b6 0x11a027c439086e))) (q (q (w 0xc400a800300f2 0x13c4444047800a 0x4f435e805302b6 0x2efc34887d3107e) (w 0x8dc0e28ae30b8e 0x140018031008e 0x15ac02b834a8063 0x157420880e3008f)) (q (w 0x33c03d87730e82 0xd243fa8123136e 0x541d9800500f2 0x2dc018816f0006) (w 0x37342d0405b8012 0x15ac2d4824100ae 0x43c045860d177e 0x1e5c001800500b6)))) (q (q (q (w 0x1e43cc87a10e82 0x15e018816f0ee6 0x1004391405b8d22 0x210416f89fb044e) (w 0x1ec04080730e06 0x1e437a860f00b6 0x1e4400a80050006 0x16e018816f0ee6)) (q (w 0x15c02d80bf021d 0x1ae202bc0310ee6 0x4743fa80950122 0x7243078b6d016e) (w 0xb437a80dd1106 0x171c3088237177e 0x43c05b80da80b7 0x8dc5df861500b6))) (q (q (w 0x1400a803100ae 0x5600480790006 0x20fc34880531805 0x13c00a81c90fa6) (w 0x171c5df813d0d7a 0x1402b823715c6 0x18dc00b40058006 0x1541c440158c6a)) (q (w 0x1d0c59080151426 0x196c3d588630f5a 0x1edc31a86370b8e 0x14047878d030a) (w 0x5e04987b8802b 0x48c1958b1b021d 0x5c00484031602 0x2dc05d80c10e4a))))))) (q (q (q (q (q (q (w 0x1ebc3c687ad0e86 0x18d452185c70cb6 0xd41a687b2802f 0x43a018c55d0f5a) (w 0x19c04480578dea 0x14401887b90642 0x1eb43a180170d22 0xc00a87af0f6e)) (q (w 0x23c2e3865b0c1e 0x342001c079000a 0x604135400585da 0x1df406587f2802b) (w 0x5200bc7490fda 0x2014065401583ce 0x257434340318eaa 0xe2c243814302be))) (q (q (w 0x5ec32d88990cfe 0xd743cd85c705b6 0x18604c807080b7 0x19c0fc87fd0775) (w 0x17c45ae804b0656 0x18dc33f807b0cda 0x2431a817b10c6 0x23c02882a71202)) (q (w 0x271a025c04900f2 0x19c0e881310552 0x218c41583dd0112 0x2ec448080c505ce) (w 0x183452186a109f2 0x12c08783330c6a 0x1bfa025c04900f2 0x124025807191f2)))) (q (q (q (w 0x25c59e82f68097 0x236307826e8113 0x232048c32d05ed 0x12c0018079011e) (w 0x73c0be80ec8097 0x6441b583af0156 0x1e2c402875500a2 0x18342d480c50d92)) (q (w 0x1fe2046c10d0b5e 0x2343f6877d01e6 0x10bc24183770052 0x8cc13383c88053) (w 0x1e141d883af0442 0x171c308874f0ffe 0xa4317860d0b52 0xa44808017018a))) (q (q (w 0x2e2014c04b00f2 0xc440e408d9a5a 0x224018c6c90f16 0x22c481408982a6) (w 0x1e7c044810f10c6 0x19448080171202 0xa602580030052 0x134c3ca802700b5)) (q (w 0x14ac21983f4804f 0x19b40c880fb0d56 0x1ec08786c90066 0x15040628863007a) (w 0x1a8431a86370b5a 0xc0bd867f0c1a 0x134386405b804e 0x154419d83a3010e))))) (q (q (q (q (w 0xcac3be87c106e6 0xcdc0d1404d8012 0xd6c320804d021e 0x173428480fb0a3a) (w 0xebc0c88423008a 0x1d243f6877d0fe2 0x16a4013805b0fde 0x5ec33f860d0d42)) (q (w 0x1406540278006 0x25a41198399000b 0x18d431b80330cda 0x1ec062810d0b5e) (w 0x31401e810f10c6 0x5c31a86370b5a 0x5ec33f80271202 0x9e014804b00f2))) (q (q (w 0xce3c880f91429 0x43c155808b06f5 0x1dcc31a8a430066 0x1d541fa40338f32) (w 0x218c364878b100a 0xcc3078153082e 0x16b404880f48067 0x1b24173863507b6)) (q (w 0x183c019803d821e 0xcfc056870c8067 0x1363e080f90ff2 0x1df4026808d021d) (w 0xc2019c0330f2a 0x24043078153082e 0x5c307803d0066 0xa401380331202)))) (q (q (q (w 0x5e02580790006 0x2404f82b90139 0xa741cf885e804f 0x1242c140298536) (w 0x179a018c00300f2 0x53409e8183057e 0x8dc5718589010a 0x1d3c408881d0846)) (q (w 0xce31785c70c22 0xc401984a1001d 0x19fc214842f054e 0x124480813102f6) (w 0x3e028801700f2 0x4c4018c54d0269 0x43c30689810752 0x3e03c8049001e))) (q (q (w 0x3c024862f0f9d 0x19a401b860e801f 0xff40d88c1e8067 0x2ca404d80c90c1e) (w 0xf4c3fa89b70822 0xd24019834300c2 0x207411b81750012 0xd24019862f0f3a)) (q (w 0x5c007803500f2 0x80c03640338006 0x20c0a687150abe 0xc40488930202) (w 0xcc08789010c5e 0x3e007803500f2 0xf6c11b8c410f95 0x1f3c45980431916)))))) (q (q (q (q (q (w 0xa243c888bb013e 0xa34003800b001a 0x2400b8035001e 0x11c348400f80a2) (w 0x6c02281c68067 0x273424b401b8846 0x1ffa01ac2a10a72 0xf62e383af0226)) (q (w 0x1e145bc83db05b1 0x4600885c70cb6 0x20c44c9832b1599 0xac451840458012) (w 0xe41d786ad00ea 0x16bc30685a90ffe 0x11e0028009021a 0x11040f4845f00d5))) (q (q (w 0x45408d874b16ea 0x12e30689810b52 0x9ec59e80470069 0xc04f84cd0942) (w 0xd9a01ac0090906 0x20243ff88110036 0x15040288035000a 0x183435089810aba)) (q (w 0xc217817b0cfe 0x2b744c58570800b 0x1414284851d0656 0x4bc02580048037) (w 0x3c00b80490022 0xc2002c00300f2 0x43c16687810e7e 0x1240078079000a)))) (q (q (q (w 0x79c0ad83c6800b 0x8dc2c4896d0bae 0x1d3c3ff881d007a 0x460c885c70c22) (w 0x46c3a68d0f0ea9 0x18bc0084031822e 0x12400289031202 0xf6c26a4005801e)) (q (w 0x2dc45180630bf2 0x12b4297885f136e 0x1d6c34f807b088e 0x1bd41a483b300e6) (w 0x2dc2c340118012 0x2cf438189b70102 0x1e7c0b680110746 0x46004802d0692))) (q (q (w 0x9438a88650c49 0x207439a833f06ca 0x32a012c0290072 0x1a4c012803101a2) (w 0x10ac01385c701ba 0xb437a801f0022 0x1400780170f3e 0x79444340118006)) (q (w 0x100c1ff85110e42 0x9e02c8902804b 0x5c008810f003e 0x9420b4011801e) (w 0x7e01687730f3e 0xecc00f81570f15 0x1844016810f0efe 0x224c020860f0b8e))))) (q (q (q (q (w 0x1e04016810f0556 0x4e408a80de803f 0xe8c09480a6804b 0x30401281d48053) (w 0x2642012c191192e 0x1b243f9402d8806 0x8c4814035903a 0x15423283d88073)) (q (w 0x1a844c08509053e 0x224201ec07b0c1a 0x82c17e83a30026 0x1294083807d101a) (w 0x1e440789270e22 0x183435085c70d7a 0xd6c19d4041821e 0x108c023c5090a0a))) (q (q (w 0x20412886410082 0x1834350807b0116 0xc40c880c1018a 0x129c0a3853e8083) (w 0x942118505199a 0x10464b81d500be 0x183435085a90062 0xcea012c1910182)) (q (w 0x14140d1835b003a 0x207421180850a12 0x64401288090e9e 0x19fc30686a10b52) (w 0x30406280790c4e 0x1bd422c810e803b 0x144034860f003a 0x2405b80790072)))) (q (q (q (w 0x961578b78803b 0x9443f685c70cb6 0x360c3a484a513ea 0x31400e8849035e) (w 0x1e42e3869300d2 0x20342048d62803b 0x11b405840418012 0x1c442cf80410a3e)) (q (w 0x202408787fb101e 0x431f80470846 0x8840ae811703b2 0xecc37a85d70322) (w 0x183435085c70d5e 0x1b24407404b821e 0x12bc5ed404d8fde 0x10e401e859f0052))) (q (q (w 0x108c0ae8505057a 0x26042eb81910442 0x1a44040860d0d42 0x1fb40338024807b) (w 0x196c25286c913ea 0x2752012c5c70d26 0xa410582fd0026 0x208a009c07b0046)) (q (w 0x1cec0838013069a 0x1fe4402871b0586 0x8c018803d004a 0x1a44040808700d2) (w 0x204025804d006a 0x1a44087807b010e 0x1a4307801d14d2 0xe431a85ad00a2)))))))) (q (q (q (q (w 0xbfc25f401380f2 0x76201802d07aa 0x2405b8079124e 0xcac13283d28053) (w 0x196c0c884230a12 0x2430686a10b8e 0x1bd4181810e805b 0x2e4a016c0b7005a)) (q (w 0x183c014802d003a 0x7600480b700f2 0x6ec12d8aaf0dd5 0x137a00ec0c5003a) (w 0x7b42368b75026e 0x202438880410b3e 0x11c2198423090a 0x45c0ec80010c7e))) (q (q (w 0x175c0c8822102ba 0x171c34983b30dea 0x43c30686a10b52 0xb0c41787308053) (w 0x11a016c7ef0e22 0x182c31f824902d2 0x57408b82bd0002 0x175c0c882210846)) (q (w 0x16b4534860d0d42 0x634880870c6a 0x105c31780210fe5 0xa4016800102a6) (w 0x43c03d80870102 0x157400e8a690d22 0x189c2d6867f0026 0x8c12f80390c6a)))) (q (q (q (w 0x14403480790c1e 0x2461a8051006e 0x4e024890100a2 0x6a00ec7290ef9) (w 0x323444c401b8012 0x183435085090656 0x241cb40218012 0xa600483d48047)) (q (w 0x202a016c0091775 0x2463c40358012 0xde0b580508013 0x14201ccb6500a1) (w 0x3694028403d9682 0x10e421985048083 0x4c002878c808f 0x14600980028097))) (q (w 0x1ec44c7802b0001 0x157404780130f5e 0x60258013000a 0x129407d806f16f1) (w 0x1ebc3dc87b30f62 0x171c349865b0e86 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139537162045120567),(1,16644571322),(2,105565599457345),(4,990912328102273181),(7,105565600014401),(8,127006479433793),(9,1581242),(10,1441214007528054825),(11,119859653853249),(12,9298276037809067155484),(13,7505118023555179703296150748282930),(14,981884782714159158),(15,616563660879258891955993059382),(16,66194370739048437453832234),(17,118761685827734),(18,65891069363981306086834194),(19,131956093665367),(20,120960977551514),(21,5111761502069724743842480349732919),(22,1053962723422060682),(23,1080982120619196528),(24,138554169499683),(25,27202971015873524723318806),(26,118210990121095),(27,16040468651),(28,12550619275),(29,925769),(30,1058470171877269642),(31,14362787926),(32,1135039063265132731),(33,94018043199622),(34,7505108120034717828284770050531426),(35,203417369485362),(36,241),(37,12483190842),(38,138553901924454),(39,208915598712892),(40,2031802),(43,1017933924792156246),(44,14697553975),(46,16174629009),(52,15705055338),(56,16107913306),(59,16107700288),(60,231),(63,23623344205),(71,235),(81,238),(87,136902150922385),(89,16108044394),(102,279804675455405000477133520925),(108,1080990366620868695),(112,108203325485551235583762470),(116,9335029882482200567862),(117,886437612163876186140134916160),(119,1441218405574606903),(120,2535598340524442599377112110956578),(134,432),(136,131954280898624),(149,11408908327),(150,2535598340524442599377112110948386),(164,163831125213227),(172,129666591857668816911130647),(199,8389263389),(207,76171477301751673844031600),(211,12013690994),(215,1080983769819512859),(219,8855491060922825105507),(228,270248417060904986),(230,1747451636638908488),(250,66528037314615),(256,1135035763588563019),(259,9335174029558664405179),(266,4612231017211802509372),(271,139096341618744),(291,307039355139028683867243692060),(300,623994323982949520452337795132),(306,23624130673),(310,109412398879118454434881627),(312,138554572505200),(316,31888790347794),(318,69520318695538267999698986),(320,16913400026),(328,4132521059414664609826),(332,13355924648408021155858),(342,1540357528612429906),(345,3689596536913356144663),(347,1958115),(358,712759),(363,139104932823227),(371,92),(379,1139547609688113266),(389,1837523629790265373),(391,1017933376915390550),(395,1053968771340492914),(404,4612203994514123972650),(412,9150638968851158327395),(422,4575337528514627559524),(424,1135033558256771127),(439,563016481593196636),(447,911198831170329078187952701488),(453,23623065677),(456,106115422724241),(482,139102583791803),(504,309515236398254127075517857826),(508,777456570030584209828701618216),(519,9150666053128802877545),(534,1139542662825083065),(535,15436898419),(567,753739),(599,13208413748962376736809),(622,1657386792527921232),(624,1657386792527724592),(639,68727060914224),(645,9150666030035837517881),(647,139104932782233),(658,8634112154473641828406),(669,1693419988130267192),(671,517973337956999210),(690,131953946189936),(694,224854020554795),(708,1441220604597854264),(714,76171182126845784897822768),(727,3547451),(739,413),(751,3186987),(757,96723363809152957745594416),(762,9298194926832661831741),(765,1139531114798792861),(774,420),(775,15705358563),(780,896373164769245056595105497114),(781,3547457),(791,113),(794,428),(795,3514715),(807,424),(820,1139547610090717298),(821,136902151209120),(825,1139547611030438067),(826,16644964472),(840,213014),(848,3449203),(854,1080944184179867760),(866,37480832969660159133810722),(868,1024091),(870,175926223011888),(874,986394433817034909),(884,23623344157),(890,124259512541298),(907,517972787932479526),(930,63779392733266),(936,1139547610090455154),(943,6973711533054328791094),(945,13087408262),(963,9298239943588489093232),(993,6107512851),(1044,981890282352779328),(1046,196819561537571),(1049,477436539035803688),(1063,114852565094406983399596124),(1065,193530959708304),(1066,7505115550093174195750185911320626),(1067,157233853972505),(1069,3481959),(1078,3547423),(1083,103366643630194),(1090,226507516149825),(1100,58830449360938),(1111,8389533725),(1120,1139542662825083059),(1122,202317723664432),(1128,819735405792378934),(1137,896338109720888330699430953002),(1138,13872514559911175979064),(1143,8486484121854327742506),(1153,16107618358),(1183,9150639008432972570679),(1189,1071985919098314891),(1201,3481963),(1202,16980476124),(1223,8634112159971199967296),(1255,1441220604597829661),(1262,30226503189645946920697890),(1272,450391851527397416),(1274,1657386792527913033),(1289,23623311433),(1313,3514711),(1331,4362567728),(1332,157236001693722),(1356,986394433816969373),(1393,68723839295536),(1416,12550750362),(1420,981904030141407378),(1422,16980345011),(1462,9150404801458388541468),(1468,23623245916),(1471,1135043460169924701),(1476,15772115115),(1479,1958123),(1494,995415378779332754),(1496,203417369329699),(1511,139100771729578),(1523,12550758539),(1528,1139531114798727325),(1529,1139516821147680944),(1532,139104932954299),(1550,175926223011896),(1553,131953609809974),(1576,13355960682153648021546),(1610,13208413754460270772299),(1622,1139516821147631786),(1625,8120926288),(1672,9298239962829606625341),(1678,66524816007216),(1698,104581381609640741120475162),(1709,16644964573),(1710,190222692999197),(1722,12987642871353170952312),(1767,106115489857681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576200 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x401580130009 0x4c0258191008e 0x6047860d0d42 0x1ec2015c1b71011) (w 0x1ee43d987ab04da 0x1e4000404b8f5e 0x23c33987508003 0xadc051405b8002)) (q (w 0xfc202dc05100b6 0x150407882e70076 0x1e343cb874100a2 0x543cd80010026) (w 0x1e3404785c70c22 0x16c3d1879d0026 0x186009801080bf 0xfa031c01300ed))) (q (q (w 0x4c00b86f506a2 0x18c02d8001038a 0xfe2032c08f0c1e 0xc40bf812d1066) (w 0x13c571810d0b5e 0x16240f386bd046e 0x15a018c5c70c22 0x72401881af00b2)) (q (w 0x403282370b12 0x18c028854100be 0x16c2e386110c1e 0x1240318061011e) (w 0x2c645d682f68003 0x4c00287748063 0x4400f40058002 0x4c3ba8003002e)))) (q (q (q (w 0x3c03140018002 0x1600980050007 0x1400080130005 0xe00e878a8003) (w 0x834000c0490001 0x2fcc01b80a2800b 0x3e000824f085a 0x93c00788c11959)) (q (w 0x100c58e40118002 0x1b12009c0010bf6 0x3bc11f889905e6 0x204401584af0a7e) (w 0x1d3c404881b0e6a 0x216c2e386110f0a 0xc5407540178c9e 0x216c3db898f04fa))) (q (q (w 0x9944b2401d8c9e 0x171c32d853f0946 0x284c0668b78803f 0x20343fd87311a3a) (w 0xcac5d8801f0f02 0x1a842e3865b005a 0x356c4b2401f8c1a 0xde0a2853f0946)) (q (w 0x54348817f0565 0x20343a587fb1a3a 0x7c05b80370f02 0x4c00b85c70c22) (w 0x51400e855d028a 0x2f9c04780110166 0x5942b640138002 0x2de41bf84dd0616))))) (q (q (q (q (w 0x74392803b08c2 0x1eb43d987af0222 0x171c349865b0f6e 0x2c745e7401d800a) (w 0x196c0008b7907b6 0x142c10f401f8b8e 0x2cc00e801f1036 0x221200fc00117e2)) (q (w 0x4c00f40378b8e 0x22009c08f0022 0xdbc24583db05a6 0x108c406880f094a) (w 0x1b540c688550042 0x1a84327896301a6 0x208a00fc0010c1a 0x2392027c80d0652))) (q (q (w 0x205440b840f127e 0x1462e386af0f06 0x216c2118c951131 0x22bc40740578c9e) (w 0x226202dc05700b3 0xac02fc18f0622 0x206a02dc05b103a 0x6402d804f809e)) (q (w 0x7e0a28069003e 0x38401981cb0041 0x1ee440781eb0846 0x193c42d83b30f16) (w 0x541f84033800a 0x8543c087af0ff6 0xec0198329109e 0xce2e386bd0c22)))) (q (q (q (w 0xcc01587870e89 0x34c016832b1762 0x1834350805b0032 0x7c0008051009e) (w 0x7e000814517ce 0x2312016ca990001 0x1a4c23080e10256 0x164327885b0b8e)) (q (w 0xcc374881c8067 0x35d4019c5c70cb6 0x196c034802d0032 0x23c009801f0b8e) (w 0x964077878a805b 0x544f8403b842a 0x90c2fa878b00ae 0x6400e8047047e))) (q (q (w 0x8b411480d3031a 0x171c308803b0462 0x14400f860d0d42 0x6200ec001000a) (w 0x2c4441180d3115e 0x76000801f003a 0x3bc58880d31a21 0x743c287b31036)) (q (w 0x1844009801f005a 0x4e000808f0b8e 0x63437784230041 0x406986d50722) (w 0x7e1038000803b 0x760a2801d00d1 0x19ac37c810b0e35 0xa405b822310ae)))))) (q (q (q (q (q (w 0x108c1ed889905a6 0x196c3c5880f16f2 0x514086886d0b8e 0x22bc39840218002) (w 0x860a280210652 0x2074015805f0e69 0x51400f801d0042 0x76009808f00d2)) (q (w 0x1bca00fcb110001 0x1e140408715015e 0x7c05b86910c5e 0x200ec013003a) (w 0x35c00040219712 0xb606a80008053 0x2023c0d30001 0x8a40004057849a))) (q (q (w 0x17e115800080b3 0x522030c2550001 0x88c0004063800a 0x19e16b800080cb) (w 0x2035c75f0001 0x1413c40398072 0xf601e800080db 0x2037cbf90001)) (q (w 0x14123407397e2 0x1de43b800080eb 0x2004c0090001 0x1594000407d8722) (w 0x10602080008107 0x2042c3c50001 0x1414c4001805e 0xbe04780b2800b)))) (q (q (q (w 0x1be29f84a300dd 0x196c5bc83db00cd 0x2022033c0130b8e 0x4c033814500de) (w 0xf6c2374067805e 0x2644c82d30012 0x17ac4e781e70521 0x14fc25580090e6a)) (q (w 0x1ecc404881d0056 0x18bc3c2874f0ffe 0xbc03385c70c22 0x260a2801d011e) (w 0xf6c38b81cb0035 0x108c44c8b79062a 0x183435085c70cb6 0x6e00f80b70d22))) (q (q (w 0x20400d850f0e21 0x6e00f80b70d22 0x234401182b10089 0x1a8400d80e90a4a) (w 0xb401480730c1a 0x7c05b869100f6 0x138453381108037 0x1a4c253815b02ba)) (q (w 0x149428440238b8e 0xbe043805300aa 0xfc00d802300d9 0x1a4401780b301b2) (w 0x1834350801f016e 0xe8c01a80448037 0x29a4040803f0e2a 0x6c3c2802b0d5a))))) (q (q (q (q (w 0x1a84086886d0d22 0xb401480b70c1a 0x18bc138401b803e 0x2400d801f008e) (w 0x260478013003a 0x23c18b8027007d 0x18bc04140098012 0x2602480090027)) (q (w 0x203200dc2ad007d 0xdc3fb401d8672 0x5c5b68d5d063e 0x186c1188061183a) (w 0x238c31a8637021a 0x193c4b1855d0166 0x5c460805e802f 0x10bc01e8011028a))) (q (q (w 0x5e00f80090072 0x8e01d80ef0f09 0x1834350862f10a9 0xa60848852804f) (w 0x16c00c807d10a5 0x10bc02085c70cb6 0x10bc0208069009e 0x1e2c00a8074805b)) (q (w 0x9c08c84a5094e 0x186c02d8023033e 0x193c4b1804b021a 0x1444778437009e) (w 0x1040a2802d002b 0x5e004842f002e 0x9dc6e7817d0b29 0xcc00c80570052)))) (q (q (q (w 0x7a00cc5c70cb6 0x18bc0004017802e 0x1df2014c0850047 0x2de441480ef00d6) (w 0x43430d823100c2 0x1eba016c5c70cb6 0x1da019c7ad069a 0x6a01ac029005a)) (q (w 0xe2c509830f13ba 0x1d3c3ff87f30002 0x183c00b8009006a 0x290c2e3865b0042) (w 0x1eca00bc6750c6a 0xb430d878501de 0x7a00dc231021a 0x308c0014017802e))) (q (q (w 0x2400b82808007 0x4534830e802f 0x3843f940018f0a 0x9c02681cb0c32) (w 0x1a402780030d22 0x18dc00b80b7001e 0x193c4b1885b0c6a 0x3e01081450012)) (q (w 0x7e3c08c510ef9 0x32cc28e83db0af1 0x1abc26b84d90a76 0x1fca013c4a30b8e) (w 0x9a016c80918a2 0x1fda013cd1d03d6 0xb4013880d18a2 0x2cc47788e3003e))))))) (q (q (q (q (w 0x84032800f002a 0x193c4b18017028a 0x252c01e400f8012 0x2dfc5bc401f971e) (w 0x1a400880191036 0x7c00785c70cb6 0x460048017085e 0x6600d88c100b1)) (q (w 0x1fdc348802f0009 0x2dc0598019003a 0x1834350864f12c6 0x5c217801f001e) (w 0x1b32007c0110012 0xbc036815b02ba 0x3c00a804b0d22 0x258c350801f0022))) (q (q (w 0x434327860d0c36 0x5c05b8009085e 0x240a008c029001f 0x42ae803303ea) (w 0x19d4307810d10da 0x2dc047800f0022 0x3512008c009002e 0x20b401287f902b2)) (q (w 0x216c31a863708c2 0x5634880870c9e 0x543a980251045 0x1340598691010e) (w 0x21b400080110006 0x3c047860f021a 0x600b80b70012 0x18bc01580051021)))) (q (q (q (w 0x23c03880c3001f 0x1c2008c64f12c6 0x44081802f001e 0x258c086886d011e) (w 0x3e30686a10c9e 0x19a40d380230061 0x23c307800f0ea2 0x12000c0090002)) (q (w 0x205c10084230f86 0x10bc02087f9101e 0x18a002c64f12c6 0x27d40ad81cd0bbe) (w 0xca425284ff07d6 0x1fbc3f8807f16f2 0x1a4c32d87ed0fe6 0x10400286c90b8e))) (q (q (w 0xb3401f4005885e 0x400280030046 0x12400980490012 0xe003800180f2) (w 0x2002c00b0001 0xc0218007801a 0x18bc3564009800a 0x160038003000a)) (w 0x24002805d0ec5 0x30002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4147,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1427,Z2364,Z3589⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2699 u84 84) u114 114),Z3806⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1938 98),Z2932,Z3923⟩,⟨Z1200,Z2198,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4044⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4166,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1479,Z2488,Z3633⟩,⟨Z565,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2752 u125 125),Z3837⟩,⟨Z917,(R u48 Z2025 48),Z2968,Z3944⟩,⟨(R u90 Z1265 90),Z2258,Z3324,Z4063⟩⟩,⟨⟨(R Z401 u71 71),Z1515,(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R u15 Z630 15),(R u34 Z1812 34),(R (R Z2804 u86 86) u114 114),Z3875⟩,⟨(R u18 Z983 18),Z2091,Z3071,Z3985⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2302 u47 47) u61 61),Z3449,Z4084⟩⟩,⟨⟨(R u65 Z441 65),Z1617,Z2652,Z3761⟩,⟨(R Z670 u79 79),Z1887,(R Z2883 u55 55),(R Z3902 u8 8)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3195,(R Z4023 u23 23)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u48 Z2332 48),Z3521,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1436 90),(R Z2376 u112 112),Z3596⟩,⟨(R u15 Z525 15),(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3811⟩,⟨Z817,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3927⟩,⟨Z1218,Z2205,(R u63 Z3268 63),Z4048⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),Z2513,Z3641⟩,⟨Z606,Z1754,Z2761,Z3848⟩,⟨Z960,(R (R Z2059 u103 103) u112 112),(R Z2990 u26 26),Z3948⟩,⟨Z1273,(R Z2270 u112 112),Z3333,Z4068⟩⟩,⟨⟨Z405,(R Z1526 u26 26),Z2624,Z3721⟩,⟨(R Z643 u5 5),(R u98 Z1836 98),(R u127 Z2841 127),Z3880⟩,⟨(R (R Z1044 u5 5) u23 23),Z2102,(R (R Z3094 u44 44) u59 59),Z3997⟩,⟨Z1344,Z2311,Z3463,Z4093⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1630 u16 16) u31 31),Z2656,Z3765⟩,⟨(R Z694 u16 16),(R Z1901 u103 103),Z2897,(R Z3907 u8 8)⟩,⟨Z1156,(R u98 Z2157 98),(R Z3200 u61 61),(R Z4029 u23 23)⟩,⟨Z1400,Z2339,Z3546,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1453,(R Z2381 u112 112),Z3614⟩,⟨Z542,(R u34 Z1723 34),Z2732,Z3823⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 (R u7 Z1962 7) 39),Z2958,Z3934⟩,⟨Z1248,(R Z2217 u123 123),(R u63 (R u48 Z3272 48) 63),Z4052⟩⟩,⟨⟨Z275,Z1500,(R (R Z2539 u81 81) u114 114),Z3665⟩,⟨Z615,Z1781,Z2776,Z3859⟩,⟨(R (R Z964 u81 81) u84 84),Z2070,(R u90 Z2995 90),Z3955⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2275 u112 112),Z3341,Z4074⟩⟩,⟨⟨(R u1 Z417 1),(R u90 Z1532 90),Z2636,Z3735⟩,⟨Z653,(R u98 Z1841 98),(R Z2855 u103 103),Z3884⟩,⟨Z1065,Z2112,(R (R Z3118 u123 123) u128 128),Z4011⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2323 u125 125),Z3489,Z4097⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z1649,Z2671,Z3787⟩,⟨Z706,(R u34 Z1910 34),(R Z2907 u128 128),(R Z3913 u8 8)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2166,(R (R Z3224 u125 125) u128 128),(R Z4033 u23 23)⟩,⟨Z1412,(R u48 Z2344 48),Z3560,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1470 u31 31) u61 61),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3618⟩,⟨Z554,(R u98 Z1732 98),Z2745,Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z2962 u123 123),Z3938⟩,⟨(R Z1259 u26 26),(R Z2222 u123 123),Z3318,Z4059⟩⟩,⟨⟨Z391,Z1508,(R u34 (R u18 Z2561 18) 34),Z3684⟩,⟨(R u15 Z619 15),Z1799,Z2787,Z3866⟩,⟨(R u18 Z972 18),Z2083,Z3003,Z3959⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2285,Z3434,Z4078⟩⟩,⟨⟨(R u1 Z424 1),(R u90 Z1539 90),(R Z2644 u123 123),Z3756⟩,⟨(R Z665 u79 79),Z1860,Z2875,(R Z3896 u8 8)⟩,⟨(R Z1075 u81 81),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128),(R Z4018 u23 23)⟩,⟨(R Z1388 u95 95),(R Z2328 u125 125),Z3496,Z4101⟩⟩,⟨⟨Z498,(R (R Z1657 u95 95) u128 128),Z2681,Z3799⟩,⟨Z720,(R u34 Z1922 34),Z2912,(R Z3917 u8 8)⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R (R Z2193 u44 44) u47 47) u59 59),(R Z3228 u125 125),Z4037⟩,⟨(R u90 Z1421 90),Z2354,Z3575,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4149,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1430,Z2365,Z3591⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1668 1) 34),Z2700,Z3808⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3924⟩,⟨(R (R Z1205 u8 8) u23 23),Z2200,(R u63 Z3265 63),Z4045⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4167,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1481,Z2499,Z3635⟩,⟨(R (R Z588 u16 16) u44 44),Z1746,Z2753,Z3840⟩,⟨Z926,(R u48 Z2028 48),Z2971,Z3945⟩,⟨(R u90 Z1267 90),Z2259,Z3325,Z4064⟩⟩,⟨⟨(R Z402 u71 71),Z1516,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R u15 Z631 15),(R u98 Z1826 98),(R (R Z2805 u86 86) u114 114),Z3877⟩,⟨(R u18 Z985 18),Z2093,Z3086,Z3987⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2303,Z3456,Z4089⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1627 u16 16) u31 31),Z2653,Z3762⟩,⟨Z671,Z1888,(R Z2884 u55 55),(R Z3903 u8 8)⟩,⟨(R u18 Z1088 18),(R u98 Z2148 98),Z3196,(R Z4024 u23 23)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u48 Z2333 48),Z3524,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1439,(R Z2377 u112 112),Z3598⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨Z820,(R u98 Z1950 98),Z2946,Z3929⟩,⟨Z1228,Z2207,(R u63 Z3269 63),Z4049⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),Z2525,Z3644⟩,⟨Z612,(R u39 Z1763 39),Z2762,Z3849⟩,⟨Z961,Z2064,(R Z2991 u26 26),Z3950⟩,⟨Z1274,(R Z2271 u112 112),Z3335,Z4069⟩⟩,⟨⟨Z406,(R u90 Z1527 90),Z2630,Z3722⟩,⟨Z650,(R u98 Z1837 98),(R u127 Z2843 127),Z3881⟩,⟨(R (R Z1046 u5 5) u23 23),Z2103,(R (R Z3096 u44 44) u59 59),Z4005⟩,⟨Z1355,Z2313,Z3465,Z4094⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1631 u16 16) u31 31),Z2664,Z3773⟩,⟨(R Z695 u16 16),(R Z1904 u103 103),Z2898,(R Z3908 u8 8)⟩,⟨Z1159,(R u98 Z2158 98),(R Z3201 u61 61),(R Z4030 u23 23)⟩,⟨Z1401,(R u48 Z2341 48),Z3547,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1455,(R u127 Z2420 127),Z3615⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),Z2733,Z3826⟩,⟨(R Z829 u112 112),(R u39 (R u7 Z1965 7) 39),(R (R Z2959 u123 123) u125 125),Z3935⟩,⟨Z1251,(R Z2219 u123 123),(R u63 Z3273 63),Z4054⟩⟩,⟨⟨Z277,Z1502,(R u34 (R u18 Z2551 18) 34),Z3668⟩,⟨Z616,Z1792,Z2779,Z3860⟩,⟨(R (R Z966 u81 81) u84 84),Z2076,Z2997,Z3956⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2276,Z3412,Z4075⟩⟩,⟨⟨(R u1 Z420 1),(R u90 Z1533 90),(R Z2641 u123 123),Z3738⟩,⟨Z654,Z1852,Z2859,Z3885⟩,⟨(R (R Z1070 u81 81) u86 86),Z2114,(R (R Z3119 u123 123) u128 128),Z4013⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2325 u125 125),Z3491,Z4098⟩⟩,⟨⟨Z486,(R (R Z1654 u95 95) u128 128),Z2673,Z3789⟩,⟨Z713,(R u34 Z1911 34),(R Z2909 u128 128),(R Z3914 u8 8)⟩,⟨(R Z1177 u95 95),Z2170,(R (R Z3225 u125 125) u128 128),Z4034⟩,⟨Z1413,(R u48 Z2345 48),Z3561,Z4129⟩⟩⟩,⟨⟨⟨⟨(R Z139 u71 71),Z4163,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1471 u31 31) u61 61),(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3619⟩,⟨Z558,(R u98 Z1735 98),(R Z2747 u125 125),Z3831⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 (R u39 Z2013 39) 48),(R (R Z2964 u123 123) u125 125),Z3939⟩,⟨(R Z1260 u26 26),Z2252,Z3319,Z4060⟩⟩,⟨⟨Z396,Z1509,Z2594,Z3686⟩,⟨(R u15 Z621 15),(R u34 Z1800 34),Z2793,Z3868⟩,⟨(R u18 Z974 18),Z2086,(R u90 Z3004 90),Z3960⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2297 u47 47) u61 61),Z3437,Z4081⟩⟩,⟨⟨(R u1 Z426 1),Z1542,(R Z2645 u123 123),Z3758⟩,⟨(R Z666 u79 79),(R u39 Z1866 39),Z2878,(R Z3898 u8 8)⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),(R Z3123 u128 128),(R Z4019 u23 23)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2329,Z3498,Z4102⟩⟩,⟨⟨Z512,(R Z1658 u128 128),Z2690,Z3800⟩,⟨Z721,(R u98 Z1932 98),Z2920,Z3918⟩,⟨(R (R Z1181 u71 71) u95 95),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3229 u128 128),Z4039⟩,⟨(R u90 Z1423 90),Z2361,Z3578,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1432 90),Z2374,Z3593⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z2707,Z3809⟩,⟨Z814,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3925⟩,⟨Z1216,Z2201,(R u63 Z3266 63),Z4046⟩⟩,⟨⟨(R u65 Z225 65),Z1490,Z2511,Z3637⟩,⟨(R (R Z590 u16 16) u44 44),(R u39 Z1751 39),Z2755,Z3842⟩,⟨(R (R Z938 u3 3) u23 23),Z2053,Z2977,Z3946⟩,⟨(R u90 Z1268 90),Z2265,Z3327,Z4065⟩⟩,⟨⟨(R Z403 u71 71),Z1520,(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨(R u15 Z634 15),(R u98 Z1827 98),(R u127 Z2834 127),Z3878⟩,⟨Z1023,Z2094,(R (R Z3092 u44 44) u59 59),Z3990⟩,⟨Z1341,Z2306,Z3460,Z4091⟩⟩,⟨⟨(R u65 Z446 65),(R Z1628 u31 31),Z2654,Z3763⟩,⟨Z681,Z1898,Z2886,(R Z3904 u8 8)⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),(R Z3198 u61 61),(R Z4026 u23 23)⟩,⟨Z1394,Z2335,Z3525,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1447,(R Z2378 u112 112),Z3602⟩,⟨(R Z536 u3 3),(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨(R (R Z825 u79 79) u112 112),Z1955,Z2947,Z3930⟩,⟨Z1235,Z2209,(R u63 (R u48 Z3270 48) 63),Z4050⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u114 114),Z3651⟩,⟨Z613,(R Z1770 u3 3),Z2767,Z3854⟩,⟨Z962,Z2065,Z2992,Z3951⟩,⟨Z1277,(R Z2272 u112 112),Z3337,Z4071⟩⟩,⟨⟨(R u1 Z411 1),Z1529,Z2632,Z3724⟩,⟨Z651,(R u98 Z1839 98),(R u127 Z2847 127),Z3882⟩,⟨Z1063,Z2106,Z3111,Z4007⟩,⟨(R Z1362 u31 31),Z2315,Z3467,Z4095⟩⟩,⟨⟨(R u65 Z452 65),Z1643,Z2665,Z3774⟩,⟨Z701,Z1905,Z2901,(R Z3910 u8 8)⟩,⟨Z1162,(R u98 Z2160 98),Z3220,(R Z4031 u23 23)⟩,⟨Z1403,(R u48 Z2342 48),Z3553,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1464,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3616⟩,⟨Z547,(R u98 Z1730 98),Z2738,Z3827⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 (R u7 Z1971 7) 39),(R (R Z2960 u123 123) u125 125),Z3936⟩,⟨Z1254,(R Z2220 u123 123),(R u63 (R u48 Z3274 48) 63),Z4055⟩⟩,⟨⟨Z288,Z1503,(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨Z617,(R Z1794 u103 103),Z2781,Z3861⟩,⟨(R (R Z967 u81 81) u84 84),Z2077,(R u90 Z2998 90),Z3957⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2281,Z3424,Z4076⟩⟩,⟨⟨(R u1 Z421 1),Z1536,(R Z2642 u123 123),Z3739⟩,⟨Z663,(R u39 Z1854 39),Z2871,Z3886⟩,⟨(R (R Z1072 u81 81) u86 86),Z2115,(R (R Z3120 u123 123) u128 128),Z4015⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2326 u125 125),Z3493,Z4099⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z1655 u95 95) u128 128),Z2678,Z3791⟩,⟨Z718,(R u34 Z1916 34),(R Z2910 u128 128),(R Z3915 u8 8)⟩,⟨(R Z1178 u71 71),Z2185,(R (R Z3226 u125 125) u128 128),Z4035⟩,⟨Z1414,Z2348,Z3572,Z4130⟩⟩⟩,⟨⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R (R Z1473 u31 31) u61 61),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3620⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R Z2748 u125 125),Z3833⟩,⟨(R u18 Z890 18),(R u48 (R u39 Z2016 39) 48),Z2965,Z3941⟩,⟨(R u90 Z1262 90),Z2253,Z3321,Z4061⟩⟩,⟨⟨Z398,Z1510,Z2598,Z3697⟩,⟨(R u15 Z622 15),(R u34 Z1802 34),(R (R Z2801 u86 86) u114 114),Z3873⟩,⟨(R u18 Z981 18),Z2088,(R u90 Z3007 90),(R Z3981 u23 23)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2299 u47 47) u61 61),Z3439,Z4082⟩⟩,⟨⟨(R u65 Z437 65),(R u90 Z1545 90),(R Z2646 u123 123),Z3759⟩,⟨(R Z667 u79 79),(R Z1877 u5 5),(R Z2880 u55 55),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u18 Z1081 18),(R u34 Z2126 34),Z3177,(R Z4020 u23 23)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u48 Z2330 48),Z3505,Z4114⟩⟩,⟨⟨(R u15 Z513 15),Z1659,(R (R Z2696 u84 84) u114 114),Z3801⟩,⟨Z722,(R u98 Z1936 98),Z2921,Z3920⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4040⟩,⟨(R u90 Z1424 90),Z2362,Z3579,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1433 90),Z2375,Z3595⟩,⟨(R u15 Z524 15),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨Z815,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3926⟩,⟨Z1217,Z2203,(R u63 (R u48 Z3267 48) 63),Z4047⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),Z2512,Z3639⟩,⟨Z598,(R u39 Z1752 39),Z2757,Z3847⟩,⟨(R (R Z940 u3 3) u23 23),Z2056,(R Z2989 u26 26),Z3947⟩,⟨(R u90 Z1271 90),Z2269,Z3328,Z4066⟩⟩,⟨⟨(R Z404 u71 71),(R Z1525 u26 26),Z2623,Z3719⟩,⟨Z637,(R u98 Z1828 98),(R u127 Z2837 127),Z3879⟩,⟨Z1032,Z2096,(R Z3093 u59 59),Z3995⟩,⟨Z1343,Z2309,Z3462,Z4092⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1629 u16 16) u31 31),Z2655,Z3764⟩,⟨Z690,(R Z1900 u103 103),Z2892,(R Z3905 u8 8)⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R Z3199 u61 61),(R Z4028 u23 23)⟩,⟨Z1399,Z2337,Z3545,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4157,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1452,(R Z2379 u112 112),Z3613⟩,⟨Z541,(R u34 Z1720 34),Z2727,Z3817⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1959 39),Z2948,Z3932⟩,⟨Z1247,Z2214,(R u63 Z3271 63),Z4051⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u114 114),Z3661⟩,⟨Z614,Z1780,Z2768,Z3858⟩,⟨Z963,Z2067,Z2994,Z3953⟩,⟨Z1280,(R Z2274 u112 112),Z3339,Z4073⟩⟩,⟨⟨(R u1 Z415 1),Z1530,Z2633,Z3733⟩,⟨Z652,(R u98 Z1840 98),(R u127 Z2850 127),Z3883⟩,⟨Z1064,Z2109,Z3112,Z4009⟩,⟨(R (R Z1363 u31 31) u59 59),Z2317,Z3488,Z4096⟩⟩,⟨⟨Z455,Z1646,Z2670,Z3784⟩,⟨Z702,(R u34 Z1906 34),(R Z2906 u128 128),(R Z3912 u8 8)⟩,⟨Z1168,(R u98 Z2163 98),Z3221,(R Z4032 u23 23)⟩,⟨Z1404,(R u48 Z2343 48),Z3559,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1469 u31 31) u61 61),(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3617⟩,⟨Z548,(R u98 Z1731 98),Z2739,Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z3937⟩,⟨(R Z1256 u26 26),(R Z2221 u123 123),Z3317,Z4057⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1504,(R u34 (R u18 Z2560 18) 34),Z3680⟩,⟨Z618,(R Z1795 u103 103),Z2782,Z3863⟩,⟨(R u18 Z971 18),Z2080,(R u90 Z3001 90),Z3958⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2283,Z3432,Z4077⟩⟩,⟨⟨(R u1 Z423 1),(R u90 Z1538 90),Z2643,Z3745⟩,⟨Z664,(R u39 Z1855 39),Z2872,(R Z3895 u8 8)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2117,(R Z3121 u123 123),(R Z4017 u23 23)⟩,⟨Z1381,(R Z2327 u125 125),Z3495,Z4100⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z1656 u95 95) u128 128),Z2679,Z3794⟩,⟨Z719,(R u34 Z1917 34),(R Z2911 u128 128),(R Z3916 u8 8)⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3227 u125 125) u128 128),Z4036⟩,⟨(R Z1415 u26 26),Z2349,Z3574,Z4131⟩⟩⟩,⟨⟨⟨⟨Z185,Z4165,Z185,Z185⟩,Z1478,(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3632⟩,⟨(R Z560 u79 79),(R u98 Z1739 98),(R Z2750 u125 125),Z3835⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u48 (R u39 Z2019 39) 48),Z2966,(R Z3943 u23 23)⟩,⟨(R u90 Z1264 90),Z2257,Z3323,Z4062⟩⟩,⟨⟨(R Z400 u71 71),Z1514,(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨Z628,(R u34 Z1811 34),(R (R Z2802 u86 86) u114 114),Z3874⟩,⟨(R u18 Z982 18),Z2089,(R u90 Z3010 90),Z3983⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2300 u47 47) u61 61),Z3445,Z4083⟩⟩,⟨⟨(R u65 Z440 65),Z1606,Z2647,Z3760⟩,⟨(R Z668 u79 79),Z1886,(R Z2881 u55 55),(R Z3901 u8 8)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3194,(R Z4021 u23 23)⟩,⟨(R Z1391 u123 123),(R u48 Z2331 48),Z3517,Z4116⟩⟩,⟨⟨Z516,(R u34 (R u1 Z1663 1) 34),(R (R Z2697 u84 84) u114 114),Z3803⟩,⟨Z723,(R u98 Z1937 98),Z2922,(R Z3922 u23 23)⟩,⟨Z1197,Z2197,(R u127 Z3260 127),Z4042⟩,⟨Z1426,Z2363,Z3582,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
