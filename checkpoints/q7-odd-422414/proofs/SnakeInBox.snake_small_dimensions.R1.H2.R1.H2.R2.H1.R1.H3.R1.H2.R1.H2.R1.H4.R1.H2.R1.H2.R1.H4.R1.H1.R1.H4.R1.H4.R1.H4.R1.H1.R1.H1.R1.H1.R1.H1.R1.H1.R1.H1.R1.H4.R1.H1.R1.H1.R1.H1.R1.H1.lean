import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102266258800686) (lf 155655) (lf 155655)) (lf 26941189316623) (lf 6241820755) (lf 14020102025498824900700)) (node (node (lf 3288473615) (lf 138552827412566) (lf 3288473615) (lf 3288473615)) (lf 16443187381) (lf 1558296054712647706) (lf 3277107)) (node (lf 963870385950048390) (lf 68723839311901) (lf 1908841) (lf 3457383)) (node (lf 4362280977) (lf 58829979607051) (lf 132506990739632) (lf 133050571571216))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 48934106587207) (lf 8658067521)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 123709890863261) (lf 3350935)) (node (lf 1269787) (lf 8657575993) (lf 131957033582792) (lf 3285391)) (node (lf 30239724216359) (lf 14832771277) (lf 134156727894226) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 972895731106496662) (lf 3514795)) (node (node (lf 14161436819) (lf 138554572243056) (lf 14161436819) (lf 14161436819)) (lf 101717107974297) (lf 15101305041) (lf 3408207)) (node (lf 102265051635858) (lf 6912925767) (lf 129758144315562) (lf 3449251)) (node (lf 3288670247) (lf 6510223433) (lf 136905641320661) (lf 128653330300956))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 123709622509721) (lf 3326245)) (node (lf 3691175955) (lf 103916399648939) (lf 1892455) (lf 3473755)) (node (lf 990895282651824268) (lf 14027399367) (lf 139104396091597) (lf 83572547584016)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 66527500640313) (lf 1335386)))) (node (node (node (node (lf 1335431) (lf 11677679662) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 7852499029) (lf 139104664527069)) (node (node (lf 97316511015049) (lf 15704342618) (lf 97316511015049) (lf 97316511015049)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3424567)) (node (lf 5973155865) (lf 103916399665309) (lf 66527500755017) (lf 3228009)) (node (lf 319523) (lf 1679437) (lf 64329148555347) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 1540279456911474710) (lf 8657969249)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 1135030266232471756) (lf 3522881)) (node (lf 50031738724379) (lf 680003) (lf 59930565173291) (lf 3482023)) (node (lf 56628540203047) (lf 14832738445) (lf 2007157) (lf 10469269532))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3211543)) (node (lf 99516339626131) (lf 101717040857240) (lf 63229100089443) (lf 3178833)) (node (lf 6241624093) (lf 127008023060679) (lf 68727060930667) (lf 3375485)) (node (lf 7046832169) (lf 7583965201) (lf 134706483601589) (lf 138548935098396))) (node (node (node (lf 139279) (lf 16107044931) (lf 139279) (lf 139279)) (lf 3825639475) (lf 136904298930389) (lf 3244331)) (node (lf 5838921751) (lf 103366643761306) (lf 1612345848116297798) (lf 3244381)) (node (lf 1812127759) (lf 15638077641) (lf 1974385) (lf 95667175669776)) (node (lf 129205167022219) (lf 63227757748243) (lf 13872528070709319761976) (lf 15436374118)))) (node (node (node (node (lf 89070240874630) (lf 128654538260526) (lf 89070240874630) (lf 89070240874630)) (lf 96768768688294) (lf 14832836821) (lf 139104597410012)) (node (node (lf 114908697043081) (lf 16912449626) (lf 114908697043081) (lf 114908697043081)) (lf 31339772698647) (lf 68725718605909) (lf 3211577)) (node (lf 119309428007061) (lf 103916332548252) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 1368227) (lf 6241787981) (lf 1666395641519816786) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 11879694480) (lf 119311441748119) (lf 3187075)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 1135028616360984732) (lf 3293509)) (node (lf 6107127819) (lf 1679561) (lf 1630362445917470762) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 5033746447) (lf 68727329415253) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 15033172032) (lf 10403045515) (lf 10403045515)) (lf 133602945179827) (lf 66526963769429) (lf 3490079)) (node (lf 117110136316053) (lf 33539064487979) (lf 133606435250403) (lf 3408215)) (node (lf 121508719730843) (lf 126457260597382) (lf 68727060930637) (lf 3539325)) (node (lf 58827026571307) (lf 132505178579089) (lf 139104664330421) (lf 12215148598))) (node (node (node (lf 3154239495) (lf 14362034262) (lf 3154239495) (lf 3154239495)) (lf 7852204085) (lf 123709622395033) (lf 3408175)) (node (lf 100615582834823) (lf 35738222026797) (lf 128108608643271) (lf 3490145)) (node (lf 532509) (lf 15638012041) (lf 13577380161132188991536) (lf 9664225296)) (node (lf 3288703019) (lf 133605092925651) (lf 136905574121688) (lf 16107462768)))) (node (node (node (node (lf 4764852231) (lf 138550143057966) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 14832803989) (lf 3129472)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396146674501730326) (lf 105181121531399715324264476) (lf 3473723)) (node (lf 972878684850667668) (lf 4362575929) (lf 132506789404873) (lf 3539307)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 134706483716307) (lf 123155503644696))) (node (node (node (lf 109960827576454) (lf 12482986042) (lf 109960827576454) (lf 109960827576454)) (lf 32439284441139) (lf 14430134471) (lf 3326211)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 66524816023593) (lf 6510321753) (lf 3293515)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 130307900334251) (lf 3252619)) (node (lf 127005875298439) (lf 183623408467982) (lf 112434528969722038816768052) (lf 10469720092))) (node (node (node (lf 13624369291) (lf 16107044928) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 136903762043093) (lf 3195173)) (node (lf 3691192343) (lf 1414163272303001642) (lf 827491) (lf 3178841)) (node (lf 990878240020267148) (lf 7047028807) (lf 110016824881924623227781164) (lf 3441023)) (node (lf 58827026554891) (lf 132506252353681) (lf 2039929) (lf 1335360))) (node (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 12148170901) (lf 51133398278219) (lf 3522863)) (node (lf 118209782145159) (lf 68723570860077) (lf 127558852821190) (lf 3309923)) (node (lf 794649) (lf 7181279307) (lf 132507057856689) (lf 9664503824)) (node (lf 7315267629) (lf 117661972979858) (lf 2072701) (lf 16644333688))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677466670) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 7852433491) (lf 14020102025498824900668)) (node (node (lf 79724190736521) (lf 15033172058) (lf 79724190736521) (lf 79724190736521)) (lf 12685058197) (lf 1558296054712582170) (lf 3309875)) (node (lf 1253401) (lf 68723570810909) (lf 66528037642343) (lf 3506535)) (node (lf 6510092313) (lf 99740291233316286277107722) (lf 132506990543024) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 12214550582) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 48934106587159) (lf 8658034801)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 101167352135830) (lf 139103322218653) (lf 3375425)) (node (lf 3959660571) (lf 11806492703664571351088) (lf 136355080093896) (lf 3375473)) (node (lf 56628003282983) (lf 15906513101) (lf 134156727894194) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 1777753) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 15101272273) (lf 3440975)) (node (lf 102265051635850) (lf 5839052807) (lf 1062978719843958954) (lf 3506553)) (node (lf 3825541159) (lf 7583965257) (lf 136905641320629) (lf 131951865233436))) (node (node (node (lf 112159850864778) (lf 737347) (lf 112159850864778) (lf 112159850864778)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3211559)) (node (lf 5838659603) (lf 846779546229620890) (lf 57731273482311) (lf 3490139)) (node (lf 221207) (lf 14564270279) (lf 131957302051020) (lf 85771570872336)) (node (lf 102816082649227) (lf 63228026200147) (lf 13872528070710125199448) (lf 15033172003)))) (node (node (node (node (lf 1204363) (lf 123156980039726) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 14564368595) (lf 139104664527037)) (node (node (lf 114908697059465) (lf 16107044954) (lf 114908697059465) (lf 114908697059465)) (lf 1499191) (lf 53332555817037) (lf 3473719)) (node (lf 119307280507017) (lf 139100906021045) (lf 66527500754985) (lf 3260777)) (node (lf 352291) (lf 5436448843) (lf 64329148555315) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 91880723694654925561987088) (lf 1540279456911376406) (lf 8657969217)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 1008927826794610844) (lf 3547567)) (node (lf 3959644179) (lf 811075) (lf 59930564976683) (lf 3506545)) (node (lf 56628003266567) (lf 15906480269) (lf 68727597867123) (lf 10940022812))) (node (node (node (lf 10403029131) (lf 548928) (lf 10403029131) (lf 10403029131)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3244315)) (node (lf 117110136283283) (lf 136351858475188) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 86322065875085) (lf 118210990497927) (lf 62129722712141) (lf 3391869)) (node (lf 7046897705) (lf 101553901350691461164236816) (lf 139104933028053) (lf 11677319203))) (node (node (node (lf 3154255887) (lf 16241279043) (lf 3154255887) (lf 3154255887)) (lf 4094074931) (lf 123709622493337) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 102816283967642) (lf 1612345848116297766) (lf 3318163)) (node (lf 157231907782670) (lf 14027399305) (lf 62129722695761) (lf 100065222246416)) (node (lf 837765199679471754) (lf 63228026183699) (lf 136905641238745) (lf 15704342563)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 96768768688270) (lf 16443449557) (lf 139104597409980)) (node (node (lf 114910844559501) (lf 15033213024) (lf 114910844559501) (lf 114910844559501)) (lf 30239992635415) (lf 68725718605901) (lf 3359035)) (node (lf 119309428007049) (lf 138551150198964) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 1400995) (lf 7315529805) (lf 1666395641519816754) (lf 10201071640))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16107577518) (lf 14564384967) (lf 3195139)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 1843415) (lf 3342661)) (node (lf 6107389979) (lf 1745097) (lf 1630362445917274154) (lf 3178869)) (node (lf 100617059360903) (lf 183623811153990) (lf 68727329415221) (lf 10469507100))) (node (node (node (lf 11476787339) (lf 827456) (lf 11476787339) (lf 11476787339)) (lf 102816485367955) (lf 66526963769417) (lf 3522847)) (node (lf 117110136348821) (lf 33539064487963) (lf 128658297348258) (lf 3424599)) (node (lf 121506572181645) (lf 1646665) (lf 68727060930605) (lf 3359103)) (node (lf 58827831877675) (lf 132506252353737) (lf 1117027414004367540) (lf 12482723875))) (node (node (node (lf 122887) (lf 123159664394326) (lf 122887) (lf 122887)) (lf 7852236853) (lf 136904298930329) (lf 3440943)) (node (lf 118207768879239) (lf 35738222026781) (lf 128108608643239) (lf 3514795)) (node (lf 794653) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 117657408552976)) (node (lf 4094009387) (lf 118211795902611) (lf 136905574121656) (lf 16241279011)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 35737416622125) (lf 16443416725) (lf 8658067577)) (node (node (lf 936845489248256140) (lf 133055940280416) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396146124410372118) (lf 139103322218709) (lf 3506491)) (node (lf 7969822186296669536392) (lf 4362575921) (lf 136904835915977) (lf 3178861)) (node (lf 1482915) (lf 14832738507) (lf 134706483716275) (lf 10201374744))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 14430134423) (lf 3350935)) (node (node (lf 14161207443) (lf 138554169589866) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 6510288977) (lf 3342667)) (node (lf 102814874558611) (lf 5839069255) (lf 130307900137643) (lf 3375481)) (node (lf 819750800901554310) (lf 1712209) (lf 112434676543674628493180980) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 16241279040) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 119311441764505) (lf 3227941)) (node (lf 5838675991) (lf 1414163272303001626) (lf 860261) (lf 3359067)) (node (lf 990895282651873428) (lf 5973352521) (lf 139104396091627) (lf 3473791)) (node (lf 58827831861259) (lf 1080978823225868432) (lf 66528306077785) (lf 14362001443))) (node (node (node (lf 79174434898054) (lf 131955757547606) (lf 79174434898054) (lf 79174434898054)) (lf 16443154611) (lf 51133398212635) (lf 3178801)) (node (lf 963853893275631750) (lf 68723570860061) (lf 127558852821158) (lf 3342691)) (node (lf 532497) (lf 7181393995) (lf 132507057660081) (lf 126453501706256)) (node (lf 7315365933) (lf 133055269986450) (lf 68727329366109) (lf 16912449571))))) (node (node (node (node (node (lf 1138823) (lf 11677491246) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 6241853525) (lf 14020102025498824769596)) (node (node (lf 97316511015053) (lf 827482) (lf 97316511015053) (lf 97316511015053)) (lf 16443220149) (lf 1558295504352788506) (lf 3359031)) (node (lf 3825410071) (lf 68723570745373) (lf 62129454243913) (lf 3539303)) (node (lf 6510092305) (lf 129206375243915) (lf 132506722107568) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 47834326425623) (lf 8658034785)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 101167352037526) (lf 139103053717661) (lf 3440961)) (node (lf 6107144219) (lf 581699) (lf 136355549880520) (lf 3408241)) (node (lf 56628540153895) (lf 14027432077) (lf 134156727763122) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 66526426882133) (lf 3383707)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 123709823844560) (lf 3457359)) (node (lf 102264984453258) (lf 6912794631) (lf 129207784521898) (lf 3187075)) (node (lf 7046766631) (lf 7584096337) (lf 139104664576213) (lf 133051376877596))) (node (node (node (lf 112160656171146) (lf 15033172035) (lf 112160656171146) (lf 112160656171146)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3309863)) (node (lf 3691175943) (lf 103366643826858) (lf 57731273482279) (lf 3539291)) (node (lf 221199) (lf 15638012103) (lf 138554371817676) (lf 9663963152)) (node (lf 129205167055019) (lf 63228026216531) (lf 13872528070710125199416) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 11677769774) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 14832804051) (lf 139104664395965)) (node (node (lf 114910844559503) (lf 16241279066) (lf 114910844559503) (lf 114910844559503)) (lf 31339772796967) (lf 68725987057755) (lf 3506487)) (node (lf 119309428007063) (lf 139100906021021) (lf 66528037642313) (lf 3309929)) (node (lf 417827) (lf 6241755211) (lf 64329148424243) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 91882494649641645356941328) (lf 1540278906820018198) (lf 8657838145)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 1135030266232471708) (lf 3178821)) (node (lf 6107127827) (lf 630857) (lf 58830516477995) (lf 3359091)) (node (lf 56628540137479) (lf 5436432455) (lf 66528306159701) (lf 95667980976156))) (node (node (node (lf 11476770955) (lf 14362001472) (lf 11476770955) (lf 11476770955)) (lf 102816619602099) (lf 48934106505241) (lf 3408159)) (node (lf 99516339658901) (lf 136351858458776) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 121506572230805) (lf 127008023044231) (lf 62129722712109) (lf 3416479)) (node (lf 1400875) (lf 132506252353741) (lf 139104933028021) (lf 11678277678))) (node (node (node (lf 3154239499) (lf 16643981379) (lf 3154239499) (lf 3154239499)) (lf 7852171315) (lf 136903762026649) (lf 3326251)) (node (lf 100615582834835) (lf 1548349) (lf 1612345848116068390) (lf 3375457)) (node (lf 237593) (lf 15638143177) (lf 62129454063665) (lf 102264245534736)) (node (lf 1053937981793255562) (lf 102157552558725185994768402) (lf 136905641238713) (lf 15704809578)))) (node (node (node (node (lf 1543626759) (lf 133052584837166) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 14564368533) (lf 139104597278908)) (node (node (lf 114910844559497) (lf 126458870415456) (lf 114910844559497) (lf 114910844559497)) (lf 1396146674501828646) (lf 68725718605853) (lf 3391803)) (node (lf 828746454143238280) (lf 138551150149788) (lf 108807751488355205353373736) (lf 3441003)) (node (lf 1466531) (lf 7315628109) (lf 1666395641519685682) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 12482773050) (lf 84122371432583) (lf 84122371432583)) (lf 16107577488) (lf 14564384919) (lf 3227907)) (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 66524279136281) (lf 1835222) (lf 3293511)) (node (lf 50031738707987) (lf 1745101) (lf 1630361895557480490) (lf 3309941)) (node (lf 127005875364007) (lf 183623811153934) (lf 68727597867093) (lf 10469531676))) (node (node (node (lf 13624270987) (lf 15435874368) (lf 13624270987) (lf 13624270987)) (lf 133603213615283) (lf 103972048137830297449857048) (lf 3326241)) (node (lf 954862087519248530) (lf 33539064422427) (lf 133056343859362) (lf 3473751)) (node (lf 121508719730829) (lf 5436416071) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 32438747488267) (lf 123709085524113) (lf 1135041812513849524) (lf 12483584058))) (node (node (node (lf 385039) (lf 14362124374) (lf 385039) (lf 385039)) (lf 12416622771) (lf 136903761928345) (lf 3457327)) (node (lf 118209782161559) (lf 68723839311931) (lf 128108608413863) (lf 3162467)) (node (lf 204817) (lf 1663051) (lf 13577380161131920359472) (lf 9664413712)) (node (lf 7315234859) (lf 133604958691475) (lf 136905573990584) (lf 16241680498)))) (node (node (node (node (lf 4764917767) (lf 12214337590) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 9003002018649834406036) (lf 8658067569)) (node (node (lf 936845489248256136) (lf 136354475212896) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107957911) (lf 123709890928797) (lf 3522875)) (node (lf 972878684850667656) (lf 8657575997) (lf 136905372803273) (lf 3244397)) (node (lf 1474722) (lf 15906480331) (lf 134706483585203) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 118211661586583) (lf 3449251)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 12987084341976316444752) (lf 3490125)) (node (lf 102814874558603) (lf 6912811079) (lf 129758144512202) (lf 3408249)) (node (lf 1035923583015338118) (lf 6510223437) (lf 112434676557187076642734132) (lf 10469810204))) (node (node (node (lf 9887652997286160605194) (lf 16643981376) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 133602945163411) (lf 123709622509769) (lf 3260709)) (node (lf 47830433718279) (lf 1414163272302936090) (lf 893029) (lf 3391835)) (node (lf 990895282651873420) (lf 7047094345) (lf 132507057873101) (lf 3506559)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 66528306077753) (lf 14362632278))) (node (node (node (lf 95667109314694) (lf 133055269191766) (lf 95667109314694) (lf 95667109314694)) (lf 12685090997) (lf 50033349713947) (lf 3309873)) (node (lf 963870386017198226) (lf 68723839311925) (lf 127558852591782) (lf 3359079)) (node (lf 794641) (lf 6107521035) (lf 132506789224625) (lf 128652524994576)) (node (lf 1433647) (lf 1744981) (lf 68727329366077) (lf 16912769148))))) (node (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 7852466261) (lf 14020102025498287898684)) (node (node (lf 114908697059469) (lf 15435874394) (lf 114908697059469) (lf 114908697059469)) (lf 16443154581) (lf 1810525) (lf 3408183)) (node (lf 5972893719) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3178857)) (node (lf 10625756967207180632080) (lf 13691871370) (lf 1990771) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 1540279456911474758) (lf 8658034753)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 100617260679318) (lf 139103053652125) (lf 3473729)) (node (lf 32437539397643) (lf 614467) (lf 1925227) (lf 3457393)) (node (lf 30239724199943) (lf 15906611405) (lf 133605831098546) (lf 138548666662936))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 48934106603545) (lf 3244301)) (node (node (lf 99516071190675) (lf 138555109113976) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 1859683) (lf 3490127)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 1941613) (lf 3219847)) (node (lf 3825606697) (lf 6510223377) (lf 139104664576181) (lf 136349911810076))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 136903762043033) (lf 3326247)) (node (lf 5838659591) (lf 103366643826842) (lf 56631493189671) (lf 3178845)) (node (lf 188431) (lf 14564335817) (lf 138554573168844) (lf 10939924496)) (node (lf 129204361715851) (lf 50033618214931) (lf 13872528070710125068344) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 16443416787) (lf 139104127525053)) (node (node (lf 97316510998665) (lf 16643981402) (lf 97316510998665) (lf 97316510998665)) (lf 31339772796951) (lf 53332555816989) (lf 3522871)) (node (lf 119307280490633) (lf 139100905971869) (lf 66528037642281) (lf 3342697)) (node (lf 811043) (lf 7315497035) (lf 63228563054643) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 14564384979) (lf 3162371)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 1135030266232406172) (lf 3227973)) (node (lf 3959644171) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 5436432399) (lf 66528306159669) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 737344) (lf 13624254603) (lf 13624254603)) (lf 100617462112403) (lf 66526426882073) (lf 3440927)) (node (lf 117108525703317) (lf 1531963) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 121506572230797) (lf 117661167575174) (lf 68726792478797) (lf 3473789)) (node (lf 32438747504683) (lf 123709085556881) (lf 136905641074869) (lf 12214255651))) (node (node (node (lf 122891) (lf 16912449603) (lf 122891) (lf 122891)) (lf 4094107701) (lf 136904298930377) (lf 3359023)) (node (lf 118207768879251) (lf 35738222026805) (lf 1612345298024710182) (lf 3408225)) (node (lf 237585) (lf 14564270217) (lf 13577380161132188991568) (lf 9664200720)) (node (lf 1053944578863022218) (lf 102158438002440724053245970) (lf 136905641107641) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 136351119769646) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 16443482325) (lf 139104060407996)) (node (node (lf 792713258540826760) (lf 128657893703776) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828630) (lf 105180088500219139439820828) (lf 3440955)) (node (lf 972861642219094152) (lf 35738222010417) (lf 136905372803303) (lf 3457387)) (node (lf 1859747) (lf 100344827939109294114947084) (lf 1666395090623021106) (lf 10201284632))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 119311441649815) (lf 3293443)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 1843297) (lf 3342663)) (node (lf 50031738707979) (lf 14228750536) (lf 130307900334283) (lf 3342709)) (node (lf 127005338427527) (lf 183623811121166) (lf 68727597867061) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 15704342592) (lf 11476885643) (lf 11476885643)) (lf 133602810945683) (lf 123709622509781) (lf 3178789)) (node (lf 1237015) (lf 32439015923739) (lf 133056612294818) (lf 3490135)) (node (lf 846763051944411276) (lf 5973286983) (lf 110016824868412175078228012) (lf 3408255)) (node (lf 58827831894059) (lf 132505178546321) (lf 1135043461982617780) (lf 524323))) (node (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 12685058227) (lf 9150593986187708924056) (lf 3506479)) (node (lf 118209782145171) (lf 68723570860085) (lf 127008828350631) (lf 3260771)) (node (lf 532505) (lf 6107537483) (lf 132507057856721) (lf 123154966773776)) (node (lf 4094042157) (lf 133605092909203) (lf 136904768684216) (lf 16643981347)))) (node (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 1761367) (lf 8658067553)) (node (node (lf 936845489248239752) (lf 138553498501216) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617327796375) (lf 139103322218701) (lf 3277117)) (node (lf 972878684850651272) (lf 4362543153) (lf 136355549880550) (lf 3342701)) (node (lf 1368103) (lf 13758980237) (lf 133605898215603) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 14430036119) (lf 3482023)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 94298575369917379513745432) (lf 15101305049) (lf 3359055)) (node (lf 85772310036618) (lf 56630687899719) (lf 129758144512170) (lf 3424633)) (node (lf 1035927981061849222) (lf 7583965261) (lf 139104933028083) (lf 126454307012636))) (node (node (node (lf 86321394720907) (lf 16912449600) (lf 86321394720907) (lf 86321394720907)) (lf 133603213598867) (lf 136904298930391) (lf 3309861)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 958565) (lf 3440987)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 139104127639757) (lf 3539327)) (node (lf 90068884478223274941366282) (lf 50033618231379) (lf 66528305946681) (lf 737315))) (node (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 1558296054712647754) (lf 3162419)) (node (lf 963870386017198214) (lf 68723839311917) (lf 127008761233574) (lf 3424615)) (node (lf 794689) (lf 7181262859) (lf 132506990739664) (lf 131951059927056)) (node (lf 26941189349415) (lf 5973385299) (lf 68726792364093) (lf 100067235512366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232611182291005 0x23243b482210edd 0x232e1e283b29193 0x15d2466c367066d) (w 0x1d5437e48cf9192 0x23463a086728dfb 0x234e44a85031139 0x1aa246ac7550d45)) (q (w 0x48417346a98c86 0x1cfe3a0873e91af 0x134427c48d98d4a 0x2376232833691b7) (w 0x178a46fc7550cdd 0x1d4c30c48e18a06 0x1d543a948e38c8a 0x239e30c86ed11cb))) (q (q (w 0x1c02349c7550d25 0x23ae27788e98c7e 0x1864472c8e50e75 0x19be46a866e91db) (w 0x15d43a987550e45 0x190c32948d58c32 0x1abc39c871c91df 0x85a2abc32f0aae)) (q (w 0x6cc15248f183ca 0x96c17248f381e2 0x23de3ae861891eb 0x1d7a47cc6510c82) (w 0xa8a47dc6190c86 0x140c46748fd81ae 0x23fe0eb8204919f 0x24060bf817b0eed)))) (q (q (q (w 0x42481c1b709f9 0x19fa482c19504be 0x66412486570e8a 0x19fe15882948493) (w 0x175a483c2f50645 0x1542a049098502 0xbb446b490b8426 0x243613a826091af)) (q (w 0x1aba487c55b0afd 0x125c19786e90e72 0x244623385f6892f 0x1692489c4730bed) (w 0xc3441a49158b7e 0x1f74008491790be 0x191632287489233 0x1b1248dc6f30de1))) (q (q (w 0xedc3ad891d8e52 0x1bcc363491f8c32 0x1a2233bc6771243 0x4f4008463d8c7a) (w 0x1d5436d49238276 0x1a6a493c6ed124b 0x1d3434a49298c82 0x1b8a496c64d1257)) (q (w 0xc3444f49299252 0x188444f492f9076 0x1f863f080109263 0x42499c9250e91) (w 0x1f9400847d98fb2 0x1f563ea80108fcb 0x1984197863b0d65 0x24de3ac8618926b))))) (q (q (q (q (w 0xcda47dc8fb0d1d 0x237249cc49f0936 0x6d410848dd88b6 0x24f631f86749277) (w 0x50249fc6a7040e 0x1a120a0c1430016 0x8dc16d41438eaa 0x25063a086d28d0b)) (q (w 0x1d54367464f8c9e 0x251605b81009287 0x1d6a3e8c7d10021 0x19d630c86750e52) (w 0x190c33c4947840e 0x25264a086c28cf3 0x213441082b110fd 0x25360da82a69297))) (q (q (w 0x19424a7c74d0e95 0x119c2fa46418c82 0x2144158889c92a3 0x1f740ce4953904a) (w 0x2556356832e8fbb 0x19823fec7fd0339 0x17d231dc1990c76 0x170c0ce46618b7e)) (q (w 0x6444acc5f512af 0x257602b82e492b7 0x794108495f85ce 0x258e0f2854092c3) (w 0x168a4b2c92b0d0d 0x134429f49678b7e 0x25ae3aa86be92d3 0x1b444b6c74d0db9)))) (q (q (q (w 0x188430d885c8da3 0x25c62df85f092df 0x25ce311862b10b9 0x25d643d851710ed) (w 0x25de30f861b1139 0x21724bcc5610b05 0x22724bdc8510c4a 0x25ee4bd862d0c4e)) (q (w 0x1a224bec8e90da9 0x6d427e468991a2 0x25fe0da821691a3 0x260617a82f30f91) (w 0x260e42e850310b1 0x261642783e510b5 0x261e3d683011031 0x424c4c50309d9))) (q (q (w 0x132444b498b8f9a 0x263e13c80d4931b 0x26463dd81251105 0x1d720dec1910379) (w 0x96415149938de6 0xdb42c2499581da 0x18fc393499786ce 0x1642a084d69333)) (q (w 0x201c22488169337 0x267e1d18566933b 0x1cc2388c7550e21 0x268e34b89a18e82) (w 0x16024d2c7550e59 0xe8c2b249a78a8e 0x1a1a4d4c5850b02 0x8dc17246878e9a)))))) (q (q (q (q (q (w 0x191439649ab839a 0x9d413e82e68c8b 0x1cf64a7873c8e5b 0x18ba4d6c6890411) (w 0xc32b89af8e8a 0x7440ec89b18332 0x26d628085e49367 0xe2397c74d0e5d)) (q (w 0xac442b436f86de 0x18c43178002936f 0x18c64a787248c5f 0x19c24dcc5ab0b29) (w 0xac43d249bb8e9a 0xac440149bd855e 0x6a410449bf8ffe 0x190e321869c9383))) (q (q (w 0x13ba34ec4c70a79 0x65c26a49c38352 0x2716349874889ab 0x151231fc63f0d15) (w 0x15124e3c05700b2 0x14fa4e4c05300aa 0x16a42c949cb8ab6 0x273e2d48610939b)) (q (w 0x18424e8c9650529 0x259416c49d38ab6 0x2756394871692cb 0xa1430849d78d32) (w 0x18fc38049d98c2e 0x276e12082da8c7f 0x275e29989d705b9 0x1c524eec74d0e25)))) (q (q (q (w 0x164429787310e82 0x1cc632182d88e2b 0x1c4a4efc5190afd 0x6a414a47139376) (w 0x27862a3857e9377 0x1b2e35687450d95 0x1dfa4f1c50109d1 0x8844f2c813043e)) (q (w 0x23244f249e783fa 0x27a62a4860693cb 0x21724a1c9430e45 0x15242b949eb856a) (w 0x27be3a086fe93db 0x21724f8c411066d 0x27ce2d485ab0be2 0xcda4fac5230afd))) (q (q (w 0x80a4fbc45708ba 0x11bc19b46898d12 0x1a1e34386dc93f3 0x17524fdc54110ad) (w 0x27f62f885f70502 0xa624ffc44f0bcd 0xb2231fc4ed0c7e 0x14842f84a0184ea)) (q (w 0x28164ea85329407 0x281e34c893d0409 0x42504c1bd054d 0x26bc356478b8f16) (w 0x26c2356c32f0006 0x175a4d7c239047e 0x28363068a0b850a 0xa9a507c3d3066d))))) (q (q (q (q (w 0x96c1754a1184b6 0x24d649a81989427 0x285630f862d10bd 0x12ba50bc363069d) (w 0x1caa256c4ad066a 0x9f40ce44af8de6 0x96c17382a31433 0x287620b85a09437)) (q (w 0x287e07b80f90021 0xa8a510c25b0b4d 0x1d343264a23849e 0x186447285e6944b) (w 0x1d5a513c5ab11cb 0x186423f8a2992da 0x28b630f848d1457 0x9042408687052d))) (q (q (w 0xdf4356468787ca 0xd8427e4a2f86ee 0x13442d04a3186d2 0x286650c85f49467) (w 0x186251ac3a70ac9 0xb5c2cb4a378c56 0x16a42f142d78a6a 0x28ee2a4852e9473)) (q (w 0x1ab2512ca250db9 0x6ba51ec3e707be 0x141e27784e90a0e 0x1ca451fc75b0c31) (w 0x141c521c7011483 0xc31b86eb0cca 0x38c1be834101ce 0x5c2828a3d085a)))) (q (q (q (w 0x1b1427784e9076e 0x1d0439486d30dfe 0xdf41a087590eb6 0x11ac19b401786ee) (w 0x14042c2450788e2 0x11a44fc4a458432 0x283e1e68a0e93f3 0x291e1bd81250905)) (q (w 0x1b8251aca350afd 0x1c5e38b8a498e52 0x292e1bd853508fe 0x293613d828505c9) (w 0x293e3b0816f0f0d 0x179a528c48d0905 0x12bc3784a538552 0x169c13d819c895f))) (q (q (w 0xccc1fc8a558b42 0x67252bc4d1069e 0x9440ce4a598b92 0xcdc52c85a314b7) (w 0x1c9c524848494bb 0xf14400856f0266 0x12cc21d880b1436 0x20243e683dd07f2)) (q (w 0x204c40b862314aa 0x297419985190a36 0x13e427f85010376 0x286e2a384d10f9a) (w 0x294409281590f59 0x18043a487550db6 0x205c40c8625091a 0x17042e2841b082e))))))) (q (q (q (q (q (q (w 0x168440583370b52 0x295c21c84b30692 0x1642a388091436 0x14fc1ba8385009e) (w 0x2c26887cd0a8a 0x7a42e48260870b 0x13441c285a10b4e 0x16921c2c00b0f9a)) (q (w 0x23ec14b46db846e 0x29260bf88029437 0x3440ce4a579016 0x1b12068c46b0232) (w 0x297e1dc8a5d9482 0xb2c14082750b49 0x12cc0bc880a8597 0xa5c2d486da94c3))) (q (q (w 0x1bcc39d868d0bce 0x10ac36786d70eaa 0x29844038341089e 0xad41c2880f01b2) (w 0x295a36dc7ff0f1a 0x5f43b44a618966 0x34616580d094c7 0xb2e3b4817b1005)) (q (w 0x2062068c7cd01a1 0x4040684a658ab6 0x1b6c2ec800b096a 0x9d40ce40d194c2) (w 0xa5a533c5f50db7 0x13a428085f30552 0x1b5c379868d0e06 0x1a3611b87ff0856)))) (q (q (q (w 0x1a3423680df0f19 0x110c22c88070682 0x16842d284c714ce 0x203c3ff87cd0b82) (w 0x299653288128d1b 0x344534c6230c36 0x3461c2868d102e 0xe16314861f14c9)) (q (w 0x170422c8a670b49 0x29961e2856e8d1b 0x120a535c4b70969 0x28f451783b30722) (w 0x1cc22583e714db 0x29be0b5842b085a 0x1102538c1e91425 0x5e43c680f508b6))) (q (q (w 0x12cc40580d106a2 0x134452c85a094e7 0x29cc53bc7cd14eb 0x299c4fc84b494e7) (w 0xcd43e685c10b4a 0x14242744a7994e6 0x1bac37c84cf145e 0x133c2744a7b8c6e)) (q (w 0x29ec1dc4a7d8df2 0x39c07181670006 0x1b145378a7b8682 0x194c36e86d30dfe) (w 0x1aac3a687410e52 0x1d7c3ab87590eb6 0x205c40486190266 0x29c4400834114f2))))) (q (q (q (q (w 0x161c40687cb100a 0x201c01d83fd0a4e 0x34453b880f14e6 0x29e60bc878c94df) (w 0x299c4fc846d1016 0xcd43e685c10b4a 0x17242e2831494ff 0x248c12d85a505ca)) (q (w 0x13141ec8768862b 0x5ac409844300d2 0x13a453d85030856 0x1b1c36b87410dfe) (w 0x127437987590ca2 0x20240a088f70c32 0x205c535880b062a 0x1514263834114fe))) (q (q (w 0x201c537812100ae 0x1f343e5880514e6 0xff42938587101a 0x34453b880f0076) (w 0x27e41c2880a81a3 0x205c2e085a514ce 0x1f34068831594d2 0x1d5c30c40d1866a)) (q (w 0x1d2c491c74d070b 0x1eb2539c60314df 0x180c24a82ed02be 0x1d543a4815f8c02) (w 0x206453486190ea6 0x171420d8417102e 0x20242d085a90b82 0x34402780590a6e)))) (q (q (q (w 0x264c36b40d18a8e 0x264e21585378c32 0x1e3406f8a778682 0x299c407844308da) (w 0x16842d2880709a2 0x1a363e685c10d1a 0x24142d3853905d5 0x116c077844094f7)) (q (w 0x12cc1a8880b14f2 0x29e63e680d10022 0x1bc039844b14d9 0x1b140b5842b085a) (w 0x1ca432986dd0da6 0x1d6c355874d0e82 0x4cc3af87570eb2 0xd04404861901d2))) (q (q (w 0x1f2c4028a7b1002 0x4405083fd101a 0x201c40788170f9a 0x18042498a3c8ca7) (w 0x1d2403780730896 0x1d540b5842b085a 0x1bcc3a986510dae 0x202407488f70c32)) (q (w 0x16a42e288190682 0x194c09080bd0b4a 0x20144078a79100e 0x442a3880d0f96) (w 0x1a3440b87cd01a2 0x151448281ea8ca3 0x1f3418a46538b4e 0xd442204315866a)))))) (q (q (q (q (q (w 0x1b5c215468d943e 0x23dc3c686f3089e 0x97406180d701da 0x282250fc7cd0022) (w 0x201c1a08a1f016e 0x170420d88170d1a 0x1ffc12e85a50826 0x134440783150ca2)) (q (w 0x1f3406880110ca6 0x34619a80d1070e 0x2064328c30d0f59 0x1d5a329c48d091e) (w 0x1802346c74b0e9a 0x29b62468a1f94de 0x264a359c6b3065d 0x1f3452c4a7981d2))) (q (q (w 0x296452d85a494b3 0x12740324a598f9a 0x1da401a8099098a 0xee41dd806700d2) (w 0xf9c3c68a2f0766 0x10b4221844b089e 0x1bcc36386d70856 0x29643ff80e911ee)) (q (w 0xd04524880b1012 0x29fc40b8a61100e 0xcd440687cb100a 0x344009800507fa) (w 0x1f3453a8315101e 0xc56263854481a3 0x140c363ca4309d1 0x17c252cc8131487)))) (q (q (q (w 0x1bcc36b4a5b8aee 0x29d6039816a8daf 0x1a343034a7b81ce 0x190c3af468d8c32) (w 0x1a3a53fc61905be 0xad450d468f8d56 0xbec16d46ab81be 0x10ac39486d49503)) (q (w 0x15bc25784bc9507 0xa6a542c3c5095f 0x27e44054a878d1e 0x2a264098a030c52) (w 0x1da251bca371005 0x19c04082190136 0x16842d48a1e8103 0x28da545c8190c3a))) (q (q (w 0x12f437886f30eba 0x1d764098a030886 0x15bc393ca410e4d 0x290640b8503146f) (w 0x2a2c2cd83c50eba 0x123440788130c3a 0x157c2ae85471032 0x205a3aec0d1066e)) (q (w 0xf142b7850312ae 0x18043a5874d0e4a 0x12343ae85a50b52 0x204c30e85470f9a) (w 0x157c40c855d101e 0x10aa392c0d1066e 0x1d643a086d301b6 0x23823aec78d0c32))))) (q (q (q (q (w 0xb40de4a8b91da 0x1312546c2a10546 0x2a4653c8a8f8886 0x96c400813314fd) (w 0x15140e68a910ffe 0x11cc3ae4a93846e 0x205a3aeca030886 0x131c2cd875d1486)) (q (w 0x203c409861d1526 0x1c0654187008ebb 0x255c521c9091519 0x1d742d28a910ffe) (w 0x202c25988070682 0xe9c1ce87cd0e4a 0x2064409861d0746 0xcdc2ae880f0abe))) (q (q (w 0x2952068c80901a2 0x3463e680d109a2 0x109a392c40f1405 0xf141a0856f1286) (w 0x205c4ce85030c52 0x250e1a084268ebb 0x1b0c2b98081076d 0x1b4c3aa87410e46)) (q (w 0x2061e284270d9e 0x1c92361c9571405 0x17a2392c33713f2 0x280c5204a5591da) (w 0x123453786010b52 0xcdc1e2855f1032 0x151c1f8842f1012 0x204c314880f01a2)))) (q (q (q (w 0x110c361899c9483 0xe8c1d583410102 0x3441ee85470f9a 0x201c4098629101e) (w 0x280c3ae40819482 0x20419b840b081e 0xf742a38a41100e 0x206409880f01a2)) (q (w 0x131c361c50309d1 0x280c2d188170ebb 0x57c21385a90886 0x1d043a486d30dfe) (w 0x18643a987590eaa 0x206405f80c1016a 0x157c1d383ab07f2 0x3441ee8547066a))) (q (q (w 0x201c1a088091026 0x203c040880b0966 0x26761dd84c482bf 0x26741d94a418ade) (w 0x290439187550d7e 0x112c07380e3145e 0x140c29b8427085a 0xff4205840d102e)) (q (w 0x20140af83370e4a 0xf742a3880d0f96 0xd04404881301a2 0x20440584b3100e) (w 0x157c392415f901e 0x29a430e88171032 0x204c040880b02be 0x131c363408181a2)))))))) (q (q (q (q (q (q (q (w 0x17c453385010b46 0x1c9629b842682bf 0x28bc1dc81690909 0x1b1421680e701c6) (w 0x1d0439486dd0da6 0x1d5c3ac875b0e9a 0x1c9422586191483 0x20141a0815f102e)) (q (w 0xf7440687cd0f96 0x2024207840b07fa 0x157419b83f1100e 0x57e40780d10102) (w 0x57c392c6211005 0x206040855b1032 0x2a120afc1eb0a89 0x299e21c84f90a02))) (q (q (w 0x2a0e2e182510b45 0x102c2068a190c29 0x28662af85bf066e 0x159a542c3c50979) (w 0x1abc1974a93866a 0x2a563e689568d5f 0x299c549ca9307f1 0x151c54a85a30182)) (q (w 0x1234409808109a2 0x1f340688a191032 0x2a5e074829694cf 0x2a544ac86db0b45) (w 0x2042688a670886 0x255c2d146db8f9a 0x12cc54984d10182 0x286404086db1016)))) (q (q (q (w 0x1b6e40487cd01a2 0x1d2c3a686ef1509 0x15bc31886008ddf 0x13ec018834e8e97) (w 0x1404533c4f912b3 0x2a4e29284f8950b 0x1a5254cc13305b9 0x248e16e86959246)) (q (w 0x299a21cc43901a1 0x2a4c21c8a9b8a4a 0x10e604084d10db6 0x57a36dc5170be1) (w 0x6ec27f415f870e 0x9540af8005069e 0x168c268819d04a2 0x157419b83f1081e))) (q (q (w 0x134406887cd0872 0x103c2f8415f8102 0x157428b89f9066e 0x187430f88131016) (w 0x29a440b8a191032 0x3443e6808102be 0x34647384bc8103 0xb7a0afc5bf0c21)) (q (w 0xb1415244398266 0x202c49c815e91cf 0x286630e86291032 0x18dc28286eb14f9) (w 0xf9c00a8003147a 0xedc213842b06fa 0x1c0c35f86cf1196 0x1bc437686f30eaa))))) (q (q (q (q (w 0x1afe1e28341097a 0x1da2367c5210bed 0x1afc4054a6980d2 0x121c24f84431012) (w 0x20642df815f1406 0x280c2d486008d7f 0x29e427484430ad6 0x1bfc3a987550e92)) (q (w 0x29f630c87590e82 0xd7c54ec4c709d1 0x1cc1ba8a2f0a7a 0x2a4254fc3b70766) (w 0x1be42678a7d090e 0xf0c19786b10dd6 0xf9c1ef8a9f0776 0x1b4c37f86c5085a))) (q (q (w 0x1d643ad87410e52 0x149c0748a790c32 0x36c3c64a7d8682 0x11cc54fc42b1523) (w 0x4cc2414aa18886 0x28841ba88011547 0x5c1d94aa58a7a 0x2a9426384e90ad6)) (q (w 0x20343e588050c02 0x1d543a487ff0682 0x1d5c3a686dd0ea6 0x1b143ac87410dfe) (w 0x5a552c75b0e52 0x26741d983750d3a 0x280c2d48aa5090e 0x1ca436986c51542)))) (q (q (q (w 0x18643ac875b0e82 0x20141a084b514fa 0xe242c3880d0f96 0x28645308807066e) (w 0x202440780811026 0x286453088070d7e 0x161c40687cb100a 0xe2440780810a4e)) (q (w 0xcba00bc813066e 0x1bac19e869d8d62 0x664263865f09d2 0x16d42db81c70b42) (w 0x23842f485750b52 0x1bcc3a187030e56 0x12bc25e85530de2 0x12be1e285030c46))) (q (q (w 0x168235fc2bb0f19 0x13a42d486c5898e 0x1d0439d86ff11c2 0x188c3a987590eaa) (w 0x9ec2eb46f18a06 0x1862394c5a10b4e 0x1b1a378c6230de2 0x121c4e7472b8682)) (q (w 0x1bb439d84bd11c2 0x23b42f147438c46 0x154c0e0822a8eb7 0x15d4275817f02fa) (w 0x1d0439186ff0ade 0x18643a987590eaa 0xcbc35886eb0cfa 0x12bc263845308a2)))))) (q (q (q (q (q (w 0x20142fc848d0e52 0x140c311880d0f96 0x155a115c3c5102e 0x15d4229845103f2) (w 0x201439187430ade 0x20642818623101a 0x1d4c3118618895f 0x204c1e284af0eaa)) (q (w 0x8ac293880f0712 0xe24259880b1012 0x8ae4078813102e 0x1bac37c84cf0d8d) (w 0x112c222832f0d62 0x1f2c40283410de2 0xe242938587101a 0x204c40b85030c46))) (q (q (w 0x5c1158807101e 0x160a00bc081066e 0x71428a422b87a2 0x27d2257c4e909de) (w 0x9dc0ce467d879a 0x1ac62df85a50c26 0x13a426389570b41 0x18643ac87410dfe)) (q (w 0xd0428088030c42 0x12cc1e688070afe 0x1f34358881914ae 0x5c19b880f0102) (w 0x49432888008d63 0x298c40546518266 0x1ac44fa8a0f07a2 0x5e00b83370102)))) (q (q (q (w 0x1b8a197c6cb065d 0x140439546b18de6 0x292440589f90be2 0x17042d084c7066a) (w 0x203c5308807002e 0x202c31688028d8f 0x20640af849b0d97 0x5c04086c70e4a)) (q (w 0x1b8e54588128d8f 0x203a378ca59101d 0x33c20e46e38dc6 0x1d0e02d83868e57) (w 0xb6a3a9c53f0a7a 0x1b0c40946958d2a 0x126c3084755901e 0x206440585c511c3))) (q (q (w 0x2062476c61b0c4a 0xd0437849578c22 0x1a448f46f1901e 0x27d41ec83bb0ed2) (w 0x1d4c1a084c70de2 0x201c52b880f102e 0x5c19a881711da 0x5e53086c70102)) (q (w 0x1b1e30c8a290901 0xeca476c9390c21 0xb840f5491f8682 0x1d0e19a8742939f) (w 0x12cc53385eb0989 0xe6c1cc86170e52 0x273c2d08743066e 0x13442d3853d00b6))))) (q (q (q (q (w 0x1f34040801712d2 0x145c2bf401794ae 0x1b7409284808e87 0x1b7630c87570e9a) (w 0x1d36151802d0541 0x1d5e50c8623102d 0x5c040859f0ea5 0x109c1af84e88f9b)) (q (w 0x1d643a086d30dfe 0x131c1a086191482 0xff420787cd0b46 0x20343e58805066e) (w 0x203c403801707ba 0x2cc4c746d39012 0x134e0cb84d28dff 0x6ea132c19504c9))) (q (q (w 0x65c26b41bb8322 0x98e0ca826289af 0x7ba0f5c19303d5 0x64c0f641ef8326) (w 0x6fe0c881be83db 0x2432130c19504c1 0x105c5064741832a 0x77e0c581de8eb3)) (q (w 0x16ea288c4db0a21 0xc941a345bb89be 0xe0e1938382868f 0x144a0f0c18b03c1) (w 0x136c28a451389b6 0x16f626f85bc8a2b 0x92a2dcc4df0b71 0x634123424b831a)))) (q (q (q (w 0x6be0c481ae848f 0x15522acc4dd0ab1 0xca41f6455589ba 0xfbe19483ee87db) (w 0x6c20eec18b03b9 0x63c26641b18312 0x132e0c784ca899b 0x922267c18f099d)) (q (w 0x64c0ce4249831a 0x24360cb899a8f9b 0x28ba4c7c18b1365 0xca451e499b864e) (w 0x26004819c9367 0xa31bc6370005 0x18cc00146398c72 0xe31a80028c67))) (q (q (w 0x66231ac6570331 0x196c0cc46578cb2 0x196e32e81988cb3 0xe5a0ccc65f0331) (w 0x1d7c30c43978d7a 0xe5e37983968c33 0x18ca32ec7450de9 0x1d1c32b46338e8e)) (q (w 0x197e39c87088caf 0x1962001c7390005 0x1ce435746598e72 0x1af639086f68d5f) (w 0x196a379c7210e15 0x1bac35a465b8e42 0x1ae637586b88d6b 0x1a7231bc6eb0c6d))))))) (q (q (q (q (q (q (w 0x1a8432a469d8dd6 0x199e35086668cab 0x18e2336c6a10cd9 0x64400846398d42) (w 0x66e0cd80108323 0x420cbc1970021 0x65400841938326 0x1a863f48010832b)) (q (w 0x42375c7f50021 0x1eac00846f58fe2 0x1c263fc80108def 0x42385c7ed0021) (w 0x340ce40118ece 0x3e007819c801b 0x132a0cec32b0999 0xcac26744cb8656))) (q (q (w 0x67626c819c899b 0x1332265c4d90995 0x188448344cd89b2 0x1c8631188ce899f) (w 0x13a239cc0571219 0x1c94369474592fa 0x103c476881907e2 0x1b4e0408017066e)) (q (w 0x17c440b867d0ea9 0x109c27484430a02 0x131c49b894113de 0x1b4c1ee80810b46) (w 0x1a7233ec80f002e 0x109c3a3c44b088a 0x10b40b483b88eab 0x250448e875f890a)))) (q (q (q (w 0xe1449b8a3f12da 0x166429e83750ecf 0x20241ee80810cfa 0x1b4c19a83f90182) (w 0x12cc4038341002e 0x170c007467d901e 0x23a427484c70b46 0x1ffc074842d0daa)) (q (w 0x15fc28081bd054e 0x1d5c40983cd13ea 0x2ec06083410cfa 0x12cc40383f9000e) (w 0x203c00b83dd0102 0xfe233ec6d3066a 0x1b4e0608195069a 0x6ec1518281001d))) (q (q (w 0x3041a785a309fe 0xcd41fc80070176 0x14f402d84b3070e 0x5c33e84d112d2) (w 0xdec48f467d8102 0x1fa651f891d0f57 0x1d023f6c1291501 0x940de429d853a)) (q (w 0x3400481948fe3 0x1fe61bd84848feb 0x23dc35888cf8266 0x24364b68384920f) (w 0x160a4bec37b1455 0x3042d149cf874e 0x142c49a4a0d87f2 0x29bc30245098a12))))) (q (q (q (q (w 0x28a602b81ec9433 0x282600380bb1411 0xbaa515c1250f59 0x2c05f8a2f83da) (w 0x290647186a2947b 0x25b430288d70901 0x235e47183850e92 0x14ca52cc7270ae5)) (q (w 0xf744834a6385aa 0x29f63928818920f 0x18dc3414a818b7e 0x2a960cf82a49543) (w 0xe8c1e687571025 0x25264a483b88eaf 0x2a9e409856113e9 0x169a50ec40d1439))) (q (q (w 0x2672554c5a3081e 0x24742d087ab0826 0x28743b38a3f07ba 0x1eb2555c34106f6) (w 0x202424384a1148e 0x2abe51e83f8955b 0x67c40b88e70f19 0x178c3ff80d701b6)) (q (w 0xd7453c842b09da 0x1bc03989b306b6 0x16843d583b90b52 0x1cec48e88e90dae) (w 0x238c51f88f707ba 0x2aac19b83890ece 0xdec26987cb101a 0x203c25988070682)))) (q (q (q (w 0x1eae33e88111012 0x170440c861b102d 0x189c4014aab8b8a 0x296c4708a7c9563) (w 0x205c54484c51556 0x2aac2d0840b1562 0x19f42698337143a 0x2a9c3944a898f56)) (q (w 0x2a9e19a85d90c46 0x16845538a81102d 0x2a243ab867d09a6 0x1b4424247ab8f56) (w 0x20040748133085a 0x3045048a3d0ffe 0xcd43d583dd07f2 0x20241bd83411512))) (q (q (w 0x204440784b3100e 0x1ac452347ab8cfa 0x4d40ee4a0991ee 0x28f62b2857e826b) (w 0x204c51d89d5147d 0x4d43174a819022 0xe5434e89550cd6 0xfc1a1833b03ea)) (q (w 0x14bc29a847f090a 0x275435883b50766 0x203451f88f7123a 0xfe1bd87cb100a) (w 0x56209ac56311c1 0x23242b94a89809a 0x2ace17f863a954f 0x131c1d983391525)))))) (q (q (q (q (q (w 0x2ad647b8a811242 0x1ab255bc5c10db5 0xed255cc3430676 0xeec1ec8a6994d2) (w 0x291c38b8a3a9577 0x127450e87ad098e 0x28da55ec37b090e 0x2ad42e085f10a02)) (q (w 0x267440888130a92 0xcdc3d58813157a 0x19f4408880906f6 0x127450487ac956b) (w 0x12545234a09890e 0x248455d84c4957b 0xcdc55a8a0911ee 0x19f4408880906f6))) (q (q (w 0x1b161ee86c49413 0x25b44ee84850a5e 0x23843288547070a 0x206449c85c50c2a) (w 0x20241bd83371412 0x120a504c67d1022 0x4cc16d88190bfe 0x96c2a3880111c2)) (q (w 0x25b44ee87ff0a5e 0x8dc1c286ab1256 0x16943c68817098e 0x11ac4fc84130b42) (w 0x20241bd8a090816 0x204419b84b3100e 0x243455646ab8cfa 0x28262638a8491c3)))) (q (q (q (w 0x27743918a3b0ade 0x1b062a486c112d6 0x1a43b483cf0989 0x23844ce86c1076a) (w 0xdec25986ab0f56 0xfe2360c67d1022 0x23844084a858176 0x1b0440983cd098a)) (q (w 0xa92360c67d0d56 0x18e437d48e18372 0x2ad652e83b4955b 0x200a318c6310c05) (w 0x2afe239878d02ee 0x3400780091315 0x2b061ee85a49317 0xce4280819f09f9))) (q (q (w 0x3a453c85e90532 0x26ca4dfc7ff137e 0x7345264ac38676 0x169426385d70a6a) (w 0x2abe12d8aaf0e52 0x179c13382b90491 0xf9c2d285a90bae 0x121411b81d307ba)) (q (w 0x4cc17a82db05ba 0x26fc1458aaf1002 0x25b44ee873b0c7a 0xe1447189371256) (w 0x20442c3880d102e 0x26fe40188070bf2 0x11cc557c1770f19 0x12cc1bd8803137e))))) (q (q (q (q (w 0xcd43d586c10886 0x1b0633e88110d56 0x26fe1dd83cf14d1 0x14ba0e9c1d31269) (w 0x1a7426381990a9a 0x1404286840114ce 0x120c24282b9056e 0x16a432888e50bc6)) (q (w 0x201440688ed0c2e 0x127c1c487ab0f96 0x27744b6881706f6 0x12cc471873b070a) (w 0x204435586c11032 0x2a6a200c8030cfa 0x10042a3852f098e 0x27741bd87ab0886))) (q (q (w 0x19f440884b3070a 0x26fc24f84c51026 0x1b0440c88f71242 0x1aac33e881106f6) (w 0x23b42e3898a8803 0x1b0440c84010ac2 0x2afc26244018d56 0x127c200815f0746)) (q (w 0x100636088190d56 0x204440985490d19 0x1aae27982a08a9b 0x145c51a46c18be6) (w 0x26fe2a48a5891db 0x2ada200c4011011 0x204c40b8a5988d2 0x205a534c61d0c36)))) (q (q (q (w 0x4d452c8a9b9562 0x29a440c8aab0cfa 0x19f63d58401066e 0x1312534cab10801) (w 0x18ac4014aab88e6 0x29f255bc4011563 0x204c28b857f0ac2 0x1eac5348817156e)) (q (w 0x1006200867d0eae 0x266a33ec5470ea5 0x151c300475787d6 0x1204368842894d3) (w 0x2ade1f2844f01b6 0x164430084c70cf9 0x1b7c49289a10e92 0xf9436e467d8902))) (q (q (w 0x1eb424384b3100e 0x205419b8809093a 0x12cc40346dd8802 0x2b162a38582957f) (w 0x18143f6858d0901 0x2b1e2c686048fdb 0x235c39782370b29 0x4cc40088d7870a)) (q (w 0x20542d583e50cfa 0x159c3a94ac98802 0x1d52566c4d51597 0x132c54986f90672) (w 0x1cbc36b8591098e 0x2b34270838511ee 0x20642d58ac90926 0x149c40b8805101a))))))))) (q (q (q (q (q (q (q (q (w 0x1d56200881507ca 0x56a564c3e50d8d 0x49430a87ad0836 0x200a566c1210ca2) (w 0xcec2134acf82e2 0x126437486af0896 0x1b5c2428acf06ee 0x2b241c288f712da)) (q (w 0x12dc402880d159a 0x1d542fc83e507fa 0x205440b86dd066e 0x151c29e46af8802) (w 0x1abe3578abe8dd3 0x16443aac4c71595 0x2b46549880e959f 0xfc3b384c90672))) (q (q (w 0xeec40383e506f6 0xcdc1fe84c50966 0x135c40888150dba 0x1212357c6af0802) (w 0xa40c84ad392da 0x23f611b88fc95ab 0x23dc56bc6d70851 0x2b6e2218ad981b6)) (q (w 0xf942358add8f1a 0x205419b8457100e 0x266a357c6af0802 0x2b861a18adf8676) (w 0x1c3a386c69d0e19 0xf641654ae38c72 0xb2e35786dd098a 0x1abe2c88a090bc5)))) (q (q (q (w 0x205440383e515b5 0x115c235878d0802 0x10a2165c3370596 0x2ab4265445781b6) (w 0x14bc4ea86d49413 0xdec1a084c9084e 0xd045684aad87ca 0xb2c4044ad18672)) (q (w 0x23dc4908aba8597 0x2b6e2638ad09577 0x2b962a985511269 0x1acc0b1833b0859) (w 0x15442fd863b0902 0x15d42b781f9044e 0x16a42d985f10a02 0x25044d086b1159e))) (q (q (w 0x238c49b88f70e46 0x1f2c402880d1026 0x1da2573c5f907ca 0x200c57383d902f6) (w 0x202426283bb07fa 0x100440a84b3100e 0xcdc16584690dba 0x14042a38a3695cf)) (q (w 0x274c2f886111026 0xeec57388190b96 0xb2c23486dd098a 0x15242b74ae7866e) (w 0x2b34280881915d3 0xce4407848509f2 0x132439186b11026 0x238c47b8abb0ece))))) (q (q (q (q (w 0x204426b837b007e 0x201c40483e515ce 0x205426284b30776 0x11a436e83fd0802) (w 0x1fb201fc3370596 0x13a2165c4950252 0x261c40146dd8682 0x120449287490c0a)) (q (w 0x1eb440c81250b56 0xfc24384a11272 0x1fb6200881507ca 0x261e09284950901) (w 0x255e2d485ab12ad 0x24842c88adb076d 0x255c49b88f71342 0xe8c1e6876900d2))) (q (q (w 0x1fb426283bb079e 0xfc259880707ca 0x1fb62008815102e 0x174a4abc2850c2d) (w 0x1fb44044abb850a 0x2b3611b82e68fdb 0x1cfc3574adb8242 0x1b8e37189371342)) (q (w 0x15742bf85010eb5 0x1abc4074ae78b56 0x1d9c4d0873f0682 0x2b9c408837b126e) (w 0x130c40383e50dc6 0x16ac221803f0966 0x1abe40b8401102a 0x24dc4a08ad1084d)))) (q (q (q (w 0x10042af856109ae 0x2aec30b46e3807e 0xf943714abb8c22 0x100440a84b3100e) (w 0x127c20083351576 0x20243578819007e 0x14f2357c7ed0886 0xcbc1f746e38736)) (q (w 0x121c3298616865f 0x232c00c834687df 0x1ab2329c3c5076a 0xf1406847ed80e6) (w 0x178c0e5851095a3 0x18e435b4ae791ca 0x194c1f5803d0032 0x11fc24188cb076a))) (q (q (w 0x129c19b403d878a 0x2bae30b8653894a 0x1eb2576c2870c25 0x1946092865115d6) (w 0x11fa577c1650769 0xdd423f4af187ba 0x13441ee8af38a7a 0xb5c2424af5802e)) (q (w 0x2bde2d58a1e85af 0x143c2ba81c70bc9 0x2be62a48600838f 0x278257dc71d0aa9) (w 0x9ec1734afd8a02 0x2c061a484f895ff 0x1602581c3310ea5 0x2bd2582c58306d2)))))) (q (q (q (q (q (w 0x1ca257ac4d11606 0x541dc4b0389a2 0x14f2583c3430856 0x9c42dd4b0989a2) (w 0xfc42d042718bd2 0x9c42f145bb8b8a 0x2c2e2e385a284e3 0x2c361c8838d0765)) (q (w 0xecc02080150c71 0xce427c4b0f876e 0x1ccc28082709623 0x203c0ce865d09f2) (w 0x59c1db4271898e 0xecc02083828e67 0xe342974383876e 0x197c38e4b13872a))) (q (q (w 0x1c7631d870e8cbf 0x5e5818333002d 0x2c2404083310acd 0x13fc1b284fa8103) (w 0x2c5e03786ac962b 0x2c2458cc39b0ea5 0x166c3094b1b89a2 0x9dc1314b1d85ce)) (q (w 0x243a58fc2eb05d2 0xba2590c36706da 0x2b643c64b23827a 0x10b256cc44308e2) (w 0x9144cd834101ce 0x16442ca84850996 0xe144a089a112da 0x124434e86f9126e)))) (q (q (q (w 0xd4c099867d0926 0x201440686af0662 0x20642d585270f96 0x202c403880907ca) (w 0x91640a88171492 0x202433ec3e5119d 0x914408838512da 0x9164008815100e)) (q (w 0x2c9611382b9099d 0x6ec2d182810545 0xc405d80c1001e 0x146458a88db07f2) (w 0x2c9e19984d1002e 0x2a7e2218471153d 0x2ca652484c51015 0xddc1be8a7b1365))) (q (q (w 0x121c53dc4830902 0x25044b68a9f1652 0x186449b838511de 0x4cc593880f0682) (w 0x200440387cb101a 0xccc507880906a6 0x292440582450802 0x2cae26987289653)) (q (w 0x1214596c3dd0e51 0x28f428c813309a6 0x20441bd838512da 0xcc44008a0f1652) (w 0x202c12284010666 0x2bc2594c8091492 0x2bc6040801706ea 0x109c23f83770e8d))))) (q (q (q (q (w 0x133437c872907ba 0x203c3788341098e 0x2014406852715e2 0xccc2c38807102e) (w 0x292440582450802 0x25b449b89411012 0x120a3a3cb29070a 0x15341bd854914c6)) (q (w 0x200440c87471022 0xe144ee896d1012 0xfe22a6cb291026 0x20400b83870016) (w 0x205c29384cd0de2 0xccc1988587100e 0x124434e86f91652 0x15342498805101a))) (q (q (w 0x10041a988091032 0x5e524880b048a 0x1214040c4c71659 0x2044099837b1476) (w 0xe144b689dd002e 0xccc4048b291026 0x202c40082450802 0x235a00bc8191492)) (q (w 0x39c4cd4245890e 0x2b6412284c48a9b 0x20241f286af07a6 0x206440b88150b56) (w 0x29244058017100e 0x96c52185a4848b 0x29e421387ff07ba 0x4b42a64747900e)))) (q (q (q (w 0x1536240842d08fe 0x14042ed8a690afd 0xf7439484c709d2 0x121c3a384450a9a) (w 0x25b44a78a9f098a 0x24dc1c2894113de 0x1f2c406880f0682 0x5c4038819102e)) (q (w 0x10041e983530666 0x29244058809048a 0x14645938a3c8e8f 0x100419883d30e8e) (w 0x916524880b048a 0x110c23886bf144d 0x1d1e1ea8aa68d7f 0x15244084a638a92))) (q (q (w 0x2a9e46d880e94d3 0x203c2b988db14d1 0xda41b087211192 0x1c8620083bb07aa) (w 0x2b9415c82270645 0x181c30285b70b6a 0x25f40408a3a94d3 0x2061c289dd06f6)) (q (w 0x204457887550de1 0xeec53140818102 0x1afc56784c51022 0x204c40c85ab07ca) (w 0x28fc4cc89371342 0x2aba35fc8030662 0x205439084c508e2 0x201c40c88170d7e))))))) (q (q (q (q (q (q (w 0x9144098a3f1332 0x292440588090d5e 0xf9446b46bf9006 0x20440a47218b56) (w 0x205c35f84870e42 0x25b400b88071032 0x20241228813070a 0x202c35783330662)) (q (w 0x2a9c40840179492 0xed41db837b0682 0xda41b0876900d2 0x15ba040c3bb07aa) (w 0x5a122c3bf0aa2 0x5e524880b0966 0x1afe19885191479 0x1352390c5611575))) (q (q (w 0x156c48787530a32 0x203c1b684f88eab 0x121c19c8341098a 0x135c1bd897d0ece) (w 0xcc41e987551022 0x201c1f280170d5e 0x292440588090966 0xeec3a34755902a)) (q (w 0x11c454884288e8f 0x151c3a347698886 0x1d1e1998abb098a 0x121c2518a2b0901) (w 0x1ac44cc87690e8e 0x204c47b8a3f0dae 0xf9400b86af0eaa 0x202c40484b3100e)))) (q (q (q (w 0x6ba357c8151492 0xaf415a80dd0cce 0x17a4276842b0df6 0x1bc42818341099a) (w 0x205c29388db101e 0x27bc4a086af0b0e 0x37640989370e7e 0x2a7215ac25b0541)) (q (w 0x14f4280880f0686 0x156c4878af51336 0x20441ef83e706ea 0x49452384810906) (w 0x203424384a30f5a 0x12cc40383530f96 0x199e20083d31012 0x151c1bd82710a5d))) (q (q (w 0x15fc40883df0682 0xdb45908769153e 0x199c262844306c6 0x27bc39f896d13ba) (w 0x205c49b83851282 0x12cc40385870bf2 0x1abc20083d31012 0x199e00b8a491016)) (q (w 0x5aa040c0810801 0x152c4d9813100de 0x9c44cd88110a5e 0x10941a0834301ba) (w 0x2a7c3c683df07ce 0x11c41b1836d0ed2 0x205c3e5880d0886 0xd4c2c380170bf2))))) (q (q (q (q (w 0x202440386af0802 0x277449b873f1282 0x204c47b8641070a 0x292440584b30cce) (w 0x1eb40928a7a81bb 0x37426284870946 0x25b448e86410102 0x20341c28a3f11ee)) (q (w 0x10041a980170f96 0x202425988070d5e 0x35200bca491016 0x37608e811f015e) (w 0x9c629e83a70acd 0x199e32c866903bd 0x1842357c0310375 0x1abc27c46f18ac2))) (q (q (w 0x9d413246af89f6 0x10b23a3c2a7054a 0xcda3aac3e901c6 0x2c023b4c46308b2) (w 0xd8c53348178a36 0x11b419b48d789f2 0x1bc3f6447588ea 0x28ae20b89fc8fdb)) (q (w 0x2332524c5170db6 0x27f2466c4110742 0x15fa531c3330a3a 0x146c4fe4a7b8aba) (w 0x6bc31b86649523 0x17341858614835f 0xba405e82628ccb 0xda44fe4a9d85ca)))) (q (q (q (w 0x26842c84a9f8666 0x13244f14aaf926e 0x140427c4acf8682 0x2bc6096899a95b3) (w 0x1102580c3750dd1 0x17d4152840f09ea 0x103e16280f50bee 0xb9a593c2c30be9)) (q (w 0x1752594c309049a 0x17344c54b2d850a 0x1d4c1cd89d3165f 0x1312598c55b0a7a) (w 0x1ac45798b33890e 0x27f428b84d511ee 0xfc19a855d079a 0xf9400b8a5714c6))) (q (q (w 0xfa579c809102a 0x2c3a59ac333066a 0x1a7419d842d014a 0x6ba587c6f90df6) (w 0x70400d829306fa 0x10b427683b3014a 0x165458784cb0682 0x15d42b785fb0b22)) (q (w 0x20342438491133a 0x9141f287cb100a 0x6be1d184c4814b 0xeb42a64b0f874e) (w 0x11fc3e5880d0786 0x541db454d87ca 0x2b94317833b085a 0x15bc11382250c6a)))))) (q (q (q (q (q (w 0x2a4401854d0aea 0x16442cb85b10b66 0x2014406853d098e 0xdd424080450f96) (w 0xfc58783e508fe 0x268405286b11522 0x248436b893713de 0x1404471872311ee)) (q (w 0x2bcc4098b3513fa 0x149c52b80171032 0x266a2a6c8151012 0x18042b785b10786) (w 0x13b4051801b0dd2 0x203c26a8341085a 0x120423f83750a9a 0x1ac44f789a1014a))) (q (q (w 0x1c8c3a489210dae 0x140447188f7126e 0x203457989fd1026 0x2cd400b85270f96) (w 0x20541f2881914ae 0x6e52b8abf1012 0x24e42af8b2f0c21 0x131c3a940a5807e)) (q (w 0x1ba659785f08a9b 0x5c52b80a50a36 0x37c3ff40a58036 0x17d416382c30f1a) (w 0x1b5c216898b0b9a 0x294407834111ee 0x5c40a880907ca 0x6e52b8abf0036)))) (q (q (q (w 0xf142a485890e95 0x25f41bd88131502 0x204440a8809091a 0x10c2a786ac814b) (w 0x14d42978345067a 0x145c40784c909d2 0x27bc4ee8a51014a 0xe141f183eb0d62)) (q (w 0x20344be88f7126e 0x205400b87cb100a 0x2024246881106f6 0x173c4c540a58a02) (w 0x29400b89fd0be2 0x29600d880b1032 0x1eb430b830f1315 0xf23a5c487091e))) (q (q (w 0x25f456883e506ae 0x232c2b785470e96 0x138428b8813078a 0xdec00b87cb100a) (w 0x1c8c28080a51016 0x23dc358892111c6 0x2054404801b1022 0x76c1f58638807b)) (q (w 0xfbc359880105ae 0x2014406848b0912 0x14bc2a385350f96 0x19ac09981dc85af) (w 0x120c1f580430c6e 0xcf40fa82d712fa 0x13a429a852f068a 0x277401e880f0992))))) (q (q (q (q (w 0xe1435889ef1342 0x1f2c40288f7126e 0x6c408837b102a 0x1404052880b1012) (w 0x5c37480a4807b 0x121c4ce403d807a 0x25f42c48600814b 0x1c8c3a4856f014a)) (q (w 0xdec40a88e31502 0x204c2a4803d1012 0x140428b801b1022 0xf459a801713fa) (w 0xd0455f42d79032 0x13a428089fc87df 0x132449b89ef07de 0x204440a82d7101e))) (q (q (w 0xf459a80170036 0xf94328848485af 0x6c408837b102a 0x6bc55f82d71012) (w 0x24e401f88f70d62 0x5c28d803d05ae 0x267458883b2807f 0x24841f2897d090e)) (q (w 0xf401f881511ee 0x135c408880906f6 0xfe01e8abf0036 0x7d4257865f0ab1) (w 0x14d41ae83930ad6 0x27741d984e90a5e 0x24dc1c2892113de 0x203c26483ef11ee)))) (q (q (q (w 0xf416b85f9007e 0x203400d881106f6 0x205440480170bb2 0xf61f187568037) (w 0x250a01fc9270905 0x283c53d41af87ca 0xf942398adc83eb 0x5c52b845f100e)) (q (w 0x6e40488150036 0x24da16bc537035d 0x170c59343e39342 0x122607888e087df) (w 0x2ba2245c25b05cd 0x9542d244af878a 0x23a427445898b86 0x2a9a328c6d5098e))) (q (q (w 0x57a32fc3390682 0x16823a5c3370ac2 0x13a42638757941a 0x27bc25988070682) (w 0x203c2808b35126e 0x295c200878d8a36 0x20423d6c0170036 0x151c2a484c70ea6)) (q (w 0x1d244f7860109d2 0x201c1a088e3126e 0x140440c83310966 0x295c200851b101e) (w 0x1eb42d480170036 0x200612d8a8c8f5b 0x1202402c4d1102d 0x1cc4d9842d02d2)))))))) (q (q (q (q (q (q (q (w 0x197c1d983b706fa 0x15244088a61100e 0x1b5c35886010aa2 0x238c47b87491242) (w 0xd4c3e5880d1012 0x1eb42f885a91032 0x6c52b840108de 0x15342744169802e)) (q (w 0x204432f8af5101e 0x18042a385490ad6 0x24dc3a486b113de 0x12cc40388e311ee) (w 0x16a440c83311012 0x100423787ad0be2 0x5a400b801b14ae 0x147454a85f082d3))) (q (q (w 0x100423781691026 0x5a600b8a570036 0x12cc40380810989 0x121c40488f71242) (w 0x295c200846f02d2 0x17c2040c0170036 0x11bc04085bf0f1a 0x5c00d8a570802)) (q (w 0x6e17d82ca802f 0x13a2040c55d066d 0x173c2fa41698992 0x100628b81bc8597) (w 0x15362fb82c50d5d 0x2aea2b5c13302d5 0x181232fc3370abe 0xccc255478d8b56)))) (q (q (q (w 0x894113863a8f5b 0x142c0d284ea8f97 0x142e2c68296834b 0x163634e87350b71) (w 0x1632406c39b13e1 0x66240bc273080e 0x17042d048cb855a 0x1802493c3f111c3)) (q (w 0xe240bc607102e 0x28940b5498b804a 0x15324cec1330906 0xcd439049f18a2e) (w 0x283619a85628e43 0x109a512c3e50851 0x24141734a5787ca 0x11fc368842c94c3))) (q (q (w 0x24a649482dc94f7 0xa82540c9390cbd 0x23342f84a91846e 0x18dc39a4a958c22) (w 0x1c9639280168e6b 0x158430885eb0afd 0x204c3928819154f 0x130c25f89f91562)) (q (w 0x5c54d80170d96 0x1c9655880168d97 0x1d7a40cca7d002d 0x1c0c49086d70d62) (w 0x20441bd84c909d2 0xd0440a8b3107ca 0x147440787ab09aa 0x12cc40385010a2e))))) (q (q (q (q (w 0x200c316880b1012 0x5c39288131032 0x2a6c36588190dd2 0x104c2ea4017802e) (w 0x1ba61b685248d97 0x1c962db85b515c9 0x2a4a3afc1290901 0x78c17447ab89a2)) (q (w 0x203e0e682049013 0x1512408c2bb1061 0x2904267481389a2 0x29f61bd84829033) (w 0x2a6e286850f15c9 0x2ac6095812f0c71 0x2afe10d821d0c69 0x2b7609681310c6d))) (q (q (w 0x2ba6250849d066d 0x25e21c9c3930ab1 0x8740cc43d187a2 0x9dc17545598436) (w 0x343e8497985d2 0xc241744af3801e 0x2bce0048af295eb 0x168256cc4c715b1)) (q (w 0x852587c4130816 0x7941744b1180f2 0x4cc01f84bc964f 0x2cbe20583f8807f) (w 0x85a598c2770c29 0x7d44fc4b3583de 0x8bc10a4b3788d2 0x2a162058a849673)))) (q (q (q (w 0x6ba59dc37b0a69 0xe1a0d7c3411292 0x25262a2853f073a 0x56a59ec25f05cd) (w 0x582064c0c90276 0x2c22058c15d0162 0x170c2d14b3f8ace 0x176c3004b4184aa)) (q (w 0x1b163628a3a9687 0x2d1617480bd05c9 0x1e625a3c06302b1 0x2d26157895308ce) (w 0xb725a5c19f042d 0x28ac2f84b4d85da 0x2d3e29089fc9457 0x9825a8c0b90329))) (q (q (w 0x2d4e2d385a104f6 0xa9258fc1e3163d 0x64410b4b55836a 0x6ec27f4b578326) (w 0x2d265a4882496b3 0x15124e8c9d105b5 0x1c4c2994b5b83d6 0x2d761b684fc8e27)) (q (w 0x16525a6cb4d0c2d 0x18c42b84b5f8482 0x17dc2fa85010b52 0x2d8633c82028c63) (w 0x184a5b1c2410529 0x19bc1014b6584f6 0xcac26c89b08cdf 0x1a8c0a1829496cf)))))) (q (q (q (q (q (w 0x18363068b2c96d3 0x2cb6014802b09fd 0x180a548c19f1521 0x145c27d473d8e7a) (w 0x8e417b82d896d7 0x2064cb808096db 0x15fa5b7c4f50379 0xb841304b718a3a)) (q (w 0x184c1cd82770a86 0x1d5a170c55f0c22 0x168406082e10ed2 0xb8658785bf0b46) (w 0x150e2fa82750fe9 0x168c2d080c105c2 0xe742a242e18b7e 0x10bc3ab439d8a7e))) (q (q (w 0x2dd61a083b696e7 0x8225bbc3c90ae9 0x6a44a346758cea 0x2dee074842896f3) (w 0x2404428817d0edd 0x2dfe0bc87a696fb 0x2dce5878b730b41 0x2dcc2d180c10a85)) (q (w 0x18ac46045438b42 0x2e061e283b496e7 0x14fa532c62914c9 0x18625c1c39d0ace) (w 0x2e1617a87318e62 0x2e1e00680090dd5 0x1f5600680090fa9 0x240c981910421)))) (q (q (q (w 0x14456a4b89801a 0x1f5256ac2130422 0x2d1456a47d5801e 0x2e260078b889717) (w 0x174a5c5cb8b05d1 0x2e3630b8613082e 0x1f6239ec73d0bc9 0x78c0048b8f801e)) (q (w 0x240068b8e9723 0x6cc07882a6971f 0x168c55489089727 0x2e5e1bd884e972b) (w 0x13fa5cccb15069d 0xd044264b9b89a2 0x134427d4b9d90aa 0x2e8613e82e4973f))) (q (q (w 0x13fa5d1c0bf0b49 0x10341fc4ba58672 0x2e8613a8ba0974f 0x16125d4c191054d) (w 0x156c2c04bab941e 0x2ebe1bd83b2975b 0xee25d8c37b0769 0x6cc1534bb38672)) (q (w 0x2ede2df8612976b 0x2ee61be83771365 0x25225ddc3a70ac5 0x16a45604bbd83ca) (w 0xcc419984b09583 0x2cf65d18b3c977f 0x2e8e3098bbb0c29 0x8525ddc4b307f1))))) (q (q (q (q (w 0xc8a5e0cb2d036e 0xf5419b4b6996d2 0xb410a4bc3879e 0x2f1e5a88bc5804e) (w 0xa14526805705cd 0x140c2b84bc984f6 0xdc08b4bcb8442 0xccc50786be979b)) (q (w 0x156c4ab89d2979f 0x2f4628b858092af 0x184a5e9c37b1569 0x27742984bd58ab6) (w 0x29f25ebc1d7070a 0x28da5ecc38512da 0x185251bc61d0a92 0x75c2984bdb861e))) (q (q (w 0xdb41b188da97bb 0xd3c00383f897bf 0x19de33b820697c3 0xcda5f1cb950545) (w 0x185a5f2c55d0a32 0x18944634be7890e 0x21424bbc977113e 0x28fa498ca151262)) (q (w 0x29ea475c4c911d6 0x113c3c84a1587ca 0x113c3c74a7b908e 0xda42924be99062) (w 0x1674060826497d7 0xd042764bed84f6 0xccc19a83da97df 0x2fce1bd88ba97e3)))) (q (q (q (w 0x15ba5fac27b0541 0x19143014bf78e46 0x2fe602982108c8b 0xa9415080b904c9) (w 0x242e0f3890a97f7 0x18a5fccbf90429 0x58430b804b0756 0x104c0404bfd82b6)) (q (w 0x2062fb89a90be6 0xb9c17481e316a1 0x13e027806497ff 0x5aa600c5cf066d) (w 0x8c01c4c0380ea 0x301e066811e980b 0x47a604c475058e 0x302e291836d06e2))) (q (q (w 0x1832218c4311509 0x18744f6460d882e 0x32618480c893db 0x1e323fac00f0fe9) (w 0x18744f4478d8c36 0x2a1607c8bb493d3 0x2f2a5b3c18f16cd 0xca41974bb58c46)) (q (w 0x163626f858c865f 0x2a2a257c629095d 0x186c5134a8b8c46 0x2b463148ad0944f) (w 0x103a0e3c623038d 0x1374572440f88b2 0x2a6e26d8a9a88b3 0x1422392c4dd0e49))))))) (q (q (q (q (q (q (w 0x1874318450989b6 0x3f400380fe8c63 0x3fe30e824481fb 0x2c7a122c25f1679) (w 0x18845c2425f8016 0xf1c03583b695cb 0x175c2d1406b8682 0x6cc3a34b1f9552)) (q (w 0x236c2688958967b 0xc427a81be92b3 0x8445fc81ee89eb 0x2f2e0cf8214970b) (w 0xe1a606c6fb0999 0xd044594c0f8732 0x2fe403d82149823 0x305601382a49827))) (q (q (w 0x2e3a60bc0bf0b4d 0x15c56a4c1984a2 0x13ec58a85249837 0x140419c88d0983b) (w 0x195c34882be983f 0x22cc28188c6857f 0x308602d81ea8d23 0x2c22611c53f0a7a)) (q (w 0x144a610c9691842 0x145c2f945138e3a 0x309625186148e3b 0x309e2f9827b0545) (w 0x30a645685031171 0x1c22615c00f16ad 0x1c26004800d001e 0x27ea5cccb9909fd)))) (q (q (q (w 0x22024fdc37506f6 0x28f2616c87d0b56 0xb9a51ec57f0756 0x28a41734c2f816e) (w 0x30c607a82a29453 0x1642619c25b1729 0x12844fb4c3587ca 0x30de182819893ef)) (q (w 0x24006800f032d 0x30ee12687f49873 0x1ab261ec00f0321 0x196c34f454b8a96) (w 0x30fe2d588308d3f 0x16409f4c41905e 0x2892621cb4505d2 0x2fa44104c4581b6))) (q (q (w 0x311e28185e497d3 0x10b2624c1e51715 0x30ec1754c4b8dae 0xc2412682e2989b) (w 0xad401682a285c7 0x30ec1514c4f84b6 0x174a629c02d18a3 0x28365d18b8d141a)) (q (w 0x3156269834d09f9 0x17da60ac0291829 0x17521b3c36906ce 0x85a62bc25b049a) (w 0x4f41714c598366 0x316e05b82a285c7 0xa8262ec0f70545 0x29bc3c64c5f836a))))) (q (q (q (q (w 0x2b043024a6f8c36 0x1ac43a48ac18902 0x180a630c8f711c6 0xd042774ac5958a) (w 0x2a6c22585e298c7 0x2e62632c61b08b2 0x90414b4c67836a 0x1916322859298d3)) (q (w 0x30e2635cba11871 0x9043224c6d8586 0xb9a322c62105ea 0xb242fa4c6f8616) (w 0x253c3518a6898e3 0xc8a639c38511c6 0x3c3c5493f927e 0x165263ac009001a))) (q (q (w 0x243854c7787c6 0xa82385c00f001a 0x48c3dc4c79849e 0x75c38988fe98f7) (w 0x31f628b86ae8e27 0x275a63fc5bf0be5 0x1c3428a49d783ae 0x320626488868e1b)) (q (w 0x31ea641c37b1105 0x283c2624c7b8266 0x67c0e68210990b 0x3a406c8794990f) (w 0x18fe0d4863e9913 0x3400780090fc9 0x56c02580629917 0x36c410406382c2)))) (q (q (q (w 0x1e72644cc890f1e 0x20aa646c1a901b2 0x340084c8f9762 0x2e1e0078b868023) (w 0x1862503ca0705b9 0x187451f4b6196c2 0x324e03a83b89923 0x3a414c4c958682)) (q (w 0x19be3378322992f 0x81a64cc2551615 0x10c0ef4c9b80ea 0x159a64ec2d905b6) (w 0x3cc0c94c9f8756 0x17344bd4ca181de 0x171c44d4ca39262 0x328c47b4ca5913e))) (q (q (w 0x2f246178190994f 0xa84151802d050a 0x226a654c27b0502 0x1d42b54cab8b86) (w 0x2862656c8830ad7 0x2144651848705ea 0x48409187bb02b6 0xa142d4807502d6)) (q (w 0x19046564caf850e 0x35c654883b194e 0x202c140827b0546 0x328c4a98a1a995b) (w 0x226c1208cb1904a 0x32b441285c70b9a 0x190449888f69967 0x35c659889f195e)))))) (q (q (q (w 0x19046534caf9016 0xb9c090807502d6 0xa1413d8caf1076 0x32aa653c0d71016) (w 0xd7c2884caf8482 0x22744a985e70bca 0x2f4428b80808a23 0x225438785110b9a)) (q (w 0x8840d4863b1132 0x82410c81c10436 0x99c3f18893040a 0x214440582810b52) (w 0x24dc39f86190cf2 0x20665688251946 0xa6414d8caf12a5 0x164c6554511904a))) (q (q (w 0x1bec11f84cb1962 0x73c0cc863b0c6e 0x224c43281d503ae 0x26842d482670fc6) (w 0x6a40d381a1126e 0x328c30c868f0a22 0x904572470f904a 0x17342e1889f1136)) (q (w 0x31a42678ca49957 0x2041008cab12a6 0x1aa434785110e1e 0x32b4412880b0c32) (w 0x288cca310a2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1474695),(6,1474699),(7,1474707),(8,810728206940291088),(11,1425454),(13,7708172398800220013494626989596701),(30,284756435538809090376894529542),(31,316941969902793790644191576123),(39,112163810410637),(49,8117486230120816607376),(53,12322888965331752443921),(64,74054971407988255338348558),(82,123709554401361),(88,990895282651816076),(100,990894734506696851),(104,576514084792107088),(110,65289816507438526236926088),(126,117659959230615),(127,1657393389933232205),(154,76473561182725834091962572),(160,12483526811),(161,3383607),(175,1139547611231781084),(180,13208386729564038815814),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,99515601338502),(206,194621209362531),(210,13208413748962376736809),(215,34760417753075723381850126),(216,10847144912192706764806),(221,100067236438150),(222,126455515504774),(223,126456052375686),(227,113652604392412726822567977),(233,145657470096019569166547312004427082432546),(238,10994520702001000833034),(239,10994736874783114616842),(240,10994736881380184383498),(245,102266259726474),(246,128654538793098),(247,128655344099466),(250,8892389116998885998797),(277,1085497266327126161),(290,1099011912359174291),(291,11289668611578937106450),(292,282280554095039643588122443794),(293,11289920815357093109778),(303,8929066404873044705419),(304,837769598330101906),(305,1089971177462849682),(306,1089973376486105234),(312,9298240006267967611082),(334,837771247530205330),(346,1094477526137757862),(351,2028399433919380983149711151349784),(357,1121515068766748853),(363,4722884453457749278807),(368,9335174031210683580598),(369,6899906541816393212043),(394,129206173646947),(407,282280555275775397087943393298),(419,12027736550504451858438),(435,136903225057464),(439,119306676412550),(449,100957481266341228285886534),(450,3408000),(457,13429788193594314203180),(459,129661279064764051601571852),(462,129207784546474),(488,1139543210634641553),(497,3039360),(502,12470404365078758055954),(503,1121529912375042229),(512,9187564044322335940742),(519,9187518998433074962585),(536,14564352151),(540,1414180314733232170),(555,1540279456911474713),(556,2535581007851665260734022372622370),(570,136903761952921),(580,1040432681274515591),(581,1094478076094898330),(587,2028478672963555933725056765018140),(598,138553499295900),(599,13577366650333239771233),(613,194620672491619),(614,194621209395299),(615,11806479192865622130736),(617,15705358563),(618,16242229475),(619,16242262243),(634,128106460790951),(643,123709622419609),(644,2454431560583041301546289728946210),(645,93696068076206599713513494),(648,74054971407988255338487830),(649,2434149150677748454006948261855266),(650,13282196226605859799080),(667,2809984),(673,136905574211810),(677,153825742750172195952898288657786420150278),(678,75264192600716640590872729),(682,13429734148749316948012),(683,2515288693821595292415957181939756),(684,122105197422654854925770786),(693,1288079525166833686),(708,1121529911972421813),(710,297140974714950986839901093940),(732,13724918087124272185396),(733,1139544311555875029),(734,13724936103172250435636),(774,134706416558269),(780,3539072),(791,14351864145614343323654),(792,616559428347343398083389521968),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,3449143),(799,31435871654542306642878486),(800,3514655),(801,3547451),(802,309520072913351472564232740919),(807,2810143),(808,1544859473737998406),(809,139103053611165),(810,3350817),(811,14499591230488700059682),(812,14647165183078376472610),(813,14794739135668052885538),(814,3187043),(815,76473708765686172443377864),(816,1139547611231617208),(818,1139547609687875765),(819,2150183021712667094620374800023562),(822,3350827),(823,316932297315487604913977245734),(826,576486593645559822),(827,1508732266602610702),(828,3547439),(830,12765664871794137030715),(831,11437526296992653131814),(834,1414228693312036890),(835,2332704912893443004169322554933270),(836,1400645875545751590),(838,576529479028670524),(839,3547447),(840,9298276032309361516649),(841,3383611),(842,576493741612089370),(846,14942313105852063088706),(847,11695686131284848214050),(848,1035908187906162790),(852,3547457),(853,8597223194669492920498),(854,2028448957264014187361744988487686),(855,1044962122311057582),(856,3514715),(857,15052993570294320398402),(858,3318087),(860,3318091),(862,3285347),(863,9298244509318174605513),(864,75264635322574957228515506),(865,13208413754460270772294),(866,896342341883292443312474710090),(867,576511335945879578),(869,1135041812513890484),(871,9187559539076259971256),(872,2842967),(873,8523350641186648252554),(875,3514711),(877,1121530463808970968),(878,1612345848116297815),(881,1062978719844114637),(884,136355549880537),(885,1089951383434608754),(887,14056995507047899037784),(888,1139544862318362829),(889,3285353),(890,1080944184179867760),(891,702641815480746012),(894,3383655),(895,116560246309013),(896,1616840650576674838),(900,16644472952),(901,15704948842),(902,2434166482744992868098160277864488),(904,3383659),(905,32644945066125572801159182),(906,35063092006408789468790858),(907,2974043),(910,1121530463808970936),(912,9335169527061703000269),(914,2535600817311215543840439949131810),(915,3022976),(916,9298276039463033012434),(917,73752592536779443454320793),(918,102816753819802),(919,3416435),(920,576493741612089386),(921,183623811121175),(922,13761568335255637671942),(924,1090000867430719627),(926,316950433453554850310979551288),(927,3449209),(928,837771247731761298),(929,1121528814205984976),(930,1544791853705740358),(931,8929061901822569136274),(933,76473745663681218024734920),(934,101167352135815),(937,129758144512204),(938,1540294300318351379),(939,1099011914909532372),(940,136355885326525),(941,576527280542384216),(942,13208891140419489685574),(943,12765561280206010277917),(947,4722776358269995270214),(948,136903762043084),(965,684627416971264024),(966,14020088512500852293692),(981,74962367014719950362837190),(982,1008927826257715356),(997,123616834470152191827386402),(998,1474731),(1000,819735405792378934),(1002,12483723322),(1004,80273610948672),(1006,14362771542),(1008,80273610948698),(1010,1008886590141939808),(1012,4722848424660730306640),(1014,247613398103517356855681761295),(1016,126455515504777),(1018,1474739),(1020,1558304301049856026),(1022,16912908412),(1024,8966153550553824026798),(1026,9187573052624927908041),(1028,846779546028163211),(1030,121510599155912),(1031,1360181098931675150),(1032,9150404751430072582169),(1033,1094503917571096746),(1035,4237315833064303522959802078134545244209348674),(1036,4722929468561154310192),(1124,95667176218673),(1125,1000285777286411092848921640994),(1126,14832836817),(1127,1558304301049856059),(1128,1044962120432017583),(1129,9150621011627119288416),(1130,576522881690370096),(1131,1044962122311344342),(1132,3088705),(1133,1094503917638443206),(1134,119311441690777),(1135,3383599),(1136,1121529913046376658),(1137,3383424),(1138,576527280542253112),(1139,1121496923670519958),(1140,3481959),(1141,4722884455657577693222),(1142,76171514199766513923891408),(1143,3547423),(1144,1058448728514674830),(1145,828762948495417479),(1146,1094478076094898346),(1147,3506304),(1148,2351232),(1149,2547840),(1150,101167351095319),(1151,11142315338119512449038),(1152,15033565249),(1153,1044962120431952007),(1154,1094477525801844870),(1155,950329897300746299),(1156,1135043461982617785),(1157,1062978716488294539),(1158,2842752),(1159,1139543212648366288),(1160,1121523864993988761),(1161,1121523865665077401),(1162,1139547611231568050),(1163,851266649557827642),(1164,963850593868234838),(1165,3514721),(1166,3481935),(1167,1504258906229702730),(1168,3514703),(1169,576493741612023834),(1170,3383643),(1171,1121529913046393045),(1172,1562782060006162458),(1173,3416379),(1174,2580767),(1175,8264992611671437213754),(1176,16913268865),(1177,3121499),(1178,2028448957264014187371642338213922),(1179,3440768),(1180,139103322218696),(1181,1040432131049119914),(1182,3481903),(1183,316932297315487604913977212942),(1184,3449175),(1185,1540287703315832914),(1186,963870386218524806),(1187,576487143736918030),(1188,129207784259722),(1189,1117010367546572857),(1190,1040432131183337622),(1191,3416445),(1192,1121530462063755417),(1193,1117015865104793657),(1194,14315123807345938333762),(1195,1139543212648267957),(1196,8966176093294126874824),(1197,1121529912375050407),(1198,846779546229497995),(1199,103366643826827),(1200,1058448728581857446),(1201,1062978718233223343),(1202,1400652473420890154),(1203,1139547611231699122),(1204,1094504467595583658),(1205,3383631),(1206,3416411),(1207,16644055165),(1208,1139547611231748312),(1209,16644055153),(1210,9187528005075795230806),(1211,138555109933185),(1212,102816485294234),(1213,16644833409),(1214,576519582350270546),(1215,1040432130981970062),(1216,1134992872366907451),(1217,1117024656030490688),(1218,133046746112064),(1219,1558314196654506013),(1220,13208413754460270542886),(1221,109962371137673),(1222,8634085096041432768608),(1223,2170465435547780508135207559380998),(1224,123155772080155),(1225,576509136654090262),(1226,842274297670213779),(1227,132505715417264),(1228,3481969),(1229,247615514018863101733507317766),(1230,3394610777814538043406),(1231,138554573168849),(1232,3449203),(1233,3039547),(1234,3383667),(1235,132506721845357),(1236,1135039612953886896),(1237,103366642786347),(1238,1400645325454360590),(1239,16616688732438838669006218255830958086),(1240,2028404384168011861222355525255174),(1241,2028466291749516060052333485178886),(1242,13873000952519625441336),(1243,1053908840372183095),(1244,13651153631026661179442),(1245,11437445227251558137903),(1246,1116976274834137143),(1247,4722929494952654798896),(1248,11142297321521912561678),(1249,13208332681418425950255),(1250,3121467),(1251,129207784136843),(1252,129207784038539),(1253,1139543212648317098),(1254,1666466560019808306),(1255,1085489020191482032),(1256,18136064262251954405949466),(1257,1139544862318485724),(1258,3481963),(1259,32644945066126123295170586),(1260,139104060407989),(1261,11585073225236054728730),(1262,3416427),(1263,1085497268072218825),(1264,132506722107501),(1265,1612416766616289350),(1266,1080959577744744497),(1267,1080943079768596527),(1268,14020088508102268911676),(1269,1116927895785627673),(1270,13577366650333239574576),(1271,3449191),(1272,75264524642109967362801817),(1273,8560262096448073392192),(1274,9150670557827942711496),(1275,1013431426757615773),(1276,136904298930380),(1277,1062942976655319104),(1278,9298280542513307254996),(1279,113643749955257344492765209),(1280,101717040849048),(1281,9187577558973267247304),(1282,1914089222441615402),(1283,18136064226218758803505166),(1284,262474119589653374185372729350),(1285,1135043461982617789),(1286,76473708765688922161774772),(1287,132506252378321),(1288,1094477526070509718),(1289,1094477526070542490),(1290,34760011924705551143452694),(1291,119311374540934),(1292,576529479565541436),(1293,576491542320398358),(1294,133605831188693),(1295,576529479565672540),(1296,1094498968359362743),(1297,828762948898046099),(1298,12618090910408166268950),(1299,563016481593032760),(1300,8633923006042299809963),(1301,9298280542513307295960),(1302,563003285842837578),(1303,8633918497494601515146),(1304,127007620407462),(1305,1099011915513651410),(1306,9298244509318241820880),(1307,563012083009781840),(1308,13873054995715153789016),(1309,13356005721448725102666),(1310,9298244509318241714317),(1311,3473536),(1312,2629760),(1313,623996742240588306150480822446),(1314,132505110650929),(1315,1558304301117038621),(1316,76171514204273961841959128),(1317,3948044635120968810538),(1318,134702725243050),(1319,85772108693528),(1320,12765709902292852490266),(1321,13872784779737511657560),(1322,576527279736946744),(1323,12618090910408166268998),(1324,9187573055923462873301),(1325,9187577559523492823249),(1326,2744448),(1327,70373710807054),(1328,8965964399367460831366),(1329,9298280542513911234761),(1330,1657386792527921249),(1331,1044962122311319752),(1332,34714232180086052712446159812967899255549509206050),(1333,1753185),(1334,4722929496601989488731),(1335,563016481593065532),(1336,8966176068551893532811),(1337,576529479565672508),(1338,157231907782663),(1339,576517383058546710),(1340,576509136654090295),(1341,9150422813659485626426),(1342,1558304301117038618),(1343,576493191252230170),(1344,76473708765686172778922184),(1345,1121529913046130869),(1346,968374537145409671),(1347,1950088878576943126),(1348,8117337594290481823883),(1349,544999334170386520),(1350,1035929081647349934),(1351,123709823778905),(1352,101167351095335),(1353,9150666051479267770566),(1354,9335174031760506552529),(1355,1396163716999209010),(1356,1414180314800414762),(1357,2535600816102142132265419658395682),(1358,8929070911221921120426),(1359,9298280542512233455817),(1360,11326598117525976858630),(1361,1558296054712582203),(1362,101167351906343),(1363,76473745654662473696542925),(1364,133605831123122),(1365,1121520017039032473),(1366,34760602292582301121052759),(1367,576524531696156754),(1368,15089733922307694616582),(1369,1012672734756945604285477224482),(1370,70374113493006),(1371,36574249208860685067567129),(1372,2028456387322249135360833805762570),(1373,9335169527061367455956),(1374,1558314197728321565),(1375,117269494144196338226946082),(1376,63145348115199028455494669118218928154),(1377,2028466291749516060051783729364998),(1378,940907275312159028905834872892),(1379,940873120095320660024565923891),(1380,4722884447410435317786),(1381,1135039063265132748),(1382,103366643630131),(1383,13208918158718316372055),(1384,62128917282904),(1385,1878051077896093722),(1386,792729753094414482),(1387,1932092624492707862),(1388,127006881423459),(1389,103366642786331),(1390,14942272563556993163270),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1393,13318846477486608433158),(1394,562985691509047338),(1395,7627077366491404415415201427030088),(1396,123709890822301),(1397,1139540461520126109),(1398,1139540460714762389),(1399,183623811153947),(1400,247615514018863101733507391494),(1401,12215287862),(1402,842272647530389658),(1403,4722929499351238410332),(1404,114852675792886373922201692),(1405,14610325769466728251436),(1406,132505110683753),(1407,1103485275349622938),(1408,129207783759947),(1409,76171477315286115515269330),(1410,132506990485680),(1411,12619077197077225750535),(1412,1094504467595583690),(1413,1139544311555596466),(1414,183624683593798),(1415,133605831155925),(1416,792729752825897095),(1417,1630361895557636173),(1418,127008761258150),(1419,2028448957264014187361744988528646),(1420,1062978719844114635),(1421,1094504467595583709),(1422,76473524271219437389439130),(1423,9298276039463032750258),(1424,1139543212648243401),(1425,846779545692643467),(1426,96718677800186443045756969),(1427,1058449279075868826),(1428,842273747780214938),(1429,76171477315285565692346578),(1430,127008760782983),(1431,119311374639250),(1432,1139544860908757171),(1433,123709555343453),(1434,8633913992245169733770),(1435,9187564045425740357849),(1436,1085463728604979342),(1437,1630361895557619754),(1438,73146875099735434166681735),(1439,76171292834334579537576138),(1440,1121529913046163637),(1441,940873120095347690419899826265),(1442,103366643761299),(1443,66498447057536491931697290),(1444,67707852753721205614714937),(1445,96218677100583),(1446,94910011955220149545811994),(1447,623997044361407791259610415304),(1448,98416425255046),(1449,8966135548799832473746),(1450,1040432681274695830),(1451,788210208669253766),(1452,8523413684433464967302),(1453,8670987639222433071242),(1454,1040450824424702118),(1455,13651113095329265180727),(1456,576487143736950822),(1457,11437499272096421175334),(1458,1139540460714762419),(1459,29922832695026112912244742),(1460,316932297315487608762469318694),(1461,1121528813870399654),(1462,11585118260682304167978),(1463,1049448126262599814),(1464,1121528814205796553),(1465,1135039056150757441),(1466,1504258906229702670),(1467,13577380161131920097297),(1468,4722830383871055749134),(1469,1540279456911474743),(1470,1835152),(1471,138548666663009),(1472,1504264404458881038),(1473,1135039063265132714),(1474,1053944579198673062),(1475,16241819762),(1476,12081037487),(1477,846779546095444138),(1478,9335169527061367193780),(1479,1474624),(1480,842272098110234688),(1481,824256600088977543),(1482,9298276039463032791218),(1483,7181262912),(1484,1040455773099180166),(1485,1094503917571063974),(1486,126458199072832),(1487,1094503917638443174),(1488,102816753819818),(1489,1139544862251368636),(1490,127008760971335),(1491,121510397894802),(1492,6752310054184538947718),(1493,1085495068646342832),(1494,1139543212648366256),(1495,1504261105521393734),(1496,1504261105521393678),(1497,183631797108750),(1498,111225640025577860217970735),(1499,1139547611231781052),(1500,247615514129579596624601300998),(1501,123709286932626),(1502,1058470169796796554),(1503,138553297805468),(1504,1040455770549117063),(1505,123709286916241),(1506,96768768532615),(1507,806241102067851402),(1508,134702725243019),(1509,96768768458791),(1510,7969898747490334834833),(1511,9298244509318174744777),(1512,1121528814205984944),(1513,576519582283071502),(1514,1139544862318485692),(1515,4722852930459850465327),(1516,576519582350270490),(1517,1139544860908757149),(1518,13355929156955920621615),(1519,1094503917571219657),(1520,963886882651439303),(1521,76171477315281164491440278),(1522,8892398125847945208020),(1523,139104060145757),(1524,9150548930945954291766),(1525,136355549880529),(1526,134704335896755),(1527,1612345848116207654),(1528,131955691233424),(1529,1135035757280059467),(1530,1103483076057931942),(1531,15200693639618629533776),(1532,96768768655499),(1533,8929061902373466046630),(1534,9335043396579684941968),(1535,6936818041062713122950),(1536,1121531011081502901),(1537,157233317101590),(1538,109961297395849),(1539,7969822201690302128264),(1540,9187397382547679944840),(1541,9150634525729301405844),(1542,224308023345251),(1543,14027415690),(1544,1135033558256771143),(1545,792729752825888902),(1546,101167351849095),(1547,1094498966211616915),(1548,133602945163328),(1549,792729752087707787),(1550,1117024664487215270),(1551,1040432130981437511),(1552,8966180598543021457582),(1553,1062978719843827886),(1554,1139544861244358813),(1555,9187523484988258820246),(1556,9150639029324163661929),(1557,810744149724708998),(1558,9298249001915302977622),(1559,846779546229465235),(1560,968375087236792473),(1561,76171477315281164759933111),(1562,13651113095330339184727),(1563,1000293334364073782189368819741),(1564,1859764),(1565,12550856883),(1566,98967254810758),(1567,9150404784419448447030),(1568,9150675031733708955702),(1569,914334090999971996),(1570,12618090910408166268953),(1571,113643749955257346237980728),(1572,1058449279075877039),(1573,1932092074401251350),(1574,102816619511962),(1575,1094477526137757831),(1576,102816686727318),(1577,842274297670328455),(1578,8634121186418619629703),(1579,9298262511619103187123),(1580,824254950485901447),(1581,828762948696760467),(1582,968375087236792467),(1583,1040432681274720431),(1584,601692661014597148005957599258),(1585,1612345298024849446),(1586,4192710258614144095408718211193115768867061794),(1587,8523413693229625106566),(1588,11437499272096421175318),(1589,124807120625834),(1590,136904432885943),(1591,1139513522210095258),(1592,9187577545775906193560),(1593,174245343505405999321032553800880154443810),(1594,12080840728),(1595,576524531696025650),(1596,828762948898177171),(1597,10469466139),(1598,9187564043226314096814),(1599,1139547611231748280),(1600,1035891143395270746),(1601,123152483745867),(1602,1085491220020134100),(1603,96768767647783),(1604,117659959230487),(1605,15033860192),(1606,8486186851289478258711),(1607,100953939833753197487767566),(1608,28455182449),(1609,183623408468015),(1610,1504258906229653551),(1611,1396163716999208998),(1612,1139544311555645621),(1613,166029477404710),(1614,777516413555760094553181634604),(1615,138554573168781),(1616,968367938397724810),(1617,134705208270977),(1619,9039913501951691776096),(1620,134702725259445),(1622,9039913503051673354336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x464387c1770f31 0x22744a988e50886 0x32b414082870b52 0x32966518851194e) (w 0x664036c06d0c6d 0x69c100832305fe 0x286c14c82430342 0x1aa43f1889310ca)) (q (w 0x15c2121c6190d1e 0x2264280863b0aa6 0x132c63e84fb0df6 0xa3444a8593098e) (w 0x224c101819f0352 0x209440582670fc6 0x28fc4cc86190cf2 0x1552655c9371342))) (q (q (w 0x1814301871f072a 0x86c11083170c76 0x1d2412182ad1956 0x227c44d88e30102) (w 0x149c65285cd0b86 0x2f2452681cd03da 0x1f8c44985111076 0x209440585a904ce)) (q (w 0x90e6518851195a 0x110c06c81190f31 0x170c44e895311ca 0x329c14082870b52) (w 0x32b441282431946 0x2d9c0d0820681b3 0x73c34a85930636 0x20ec120813303aa)))) (q (q (q (w 0x19e44d081cd05ca 0x1d430c89370102 0x16a413380e101ca 0x2144405828504f6) (w 0x209412188831946 0x20606c889b195a 0xe206cc3e516bd 0x22b2121c36b0116)) (q (w 0xedc1da834106f6 0x279c46488588a23 0x1c7e31088188aab 0x202e3158627117d) (w 0x11843db84a10a0d 0x2326119809a9033 0x16924f3c1770f39 0x24a42414b5f84b6))) (q (q (w 0x220461287b69253 0x21c25b3c2f505e6 0xbf45594bc986f6 0x236646c83229567) (w 0x299a612c58717f5 0xb9a652c4f906c2 0x2d0c25e4ca784a6 0x32ae09d89189687)) (q (w 0x17762b885dd0c05 0x32b62f285fd0ae1 0x21c2657cb15066d 0xe442b74cb18266) (w 0x1f2c3928a690d66 0x17a42db85b506ae 0x253c39f86c30bca 0x24dc4cc88e90d52))))) (q (q (q (q (w 0x89c6488619070a 0x84a659c50305ea 0x32de4e48cb583ce 0x248a65cc1b30429) (w 0x32f64388cbb8266 0x32f2097c12f0c5d 0x73442682f50c42 0x11cc2fa4cbf906e)) (q (w 0x56440c81189983 0x196457d4cc3828e 0x33165f2858295f7 0x133a663c3d90b05) (w 0xd8435485850432 0x2f9430188db0ea2 0x168c55485a9066e 0x25a426885470aba))) (q (q (w 0x13aa664c2f50c42 0x8e424984910a12 0x84434a8c61033e 0x23a410c81f10266) (w 0x28fc38f8cbd10e2 0x1f6c43085a3098e 0xbd4664887710fe 0x14044d34cbd8c42)) (q (w 0x8644d3c5e50c06 0x238c38f873b0e92 0xbd43108cbd0b52 0x32cc38f4cbd90fe) (w 0x131c26888770c42 0x252c65e887b1706 0x1f6c43a886110fe 0x32ce42685f91042)))) (q (q (q (w 0x11cc2fa82c70fb9 0x21cc0bb8795197b 0x8645624cc982fe 0x283c471871f0e92) (w 0x21cc66485a90b82 0x2b1617a862102fe 0x11cc665c17f10e5 0x17d42e187dc999b)) (q (w 0xaa41578795199a 0x2f0c5554ac5958a 0x18143b98795090e 0x1c7c3a4822902ee) (w 0x33242d485c111c6 0xbd4310817f10e6 0xa3464e4aab90f6 0x1964263866909d6))) (q (q (w 0x180c2a385530a7e 0x28fc3a4864311d2 0xbd431088e30c32 0x16a428082ab055a) (w 0x1e5466685f50bee 0x21ec55582a9055e 0x1f6c43a8877158a 0x29ca555c87903fa)) (q (w 0x13442a385430b52 0x20846598aab12d2 0x21e442682f50c42 0x1d443478b629557) (w 0x1cf4301864509ca 0x17e443f894b185a 0x21f442682f50c42 0x188447144e59042)))))) (q (q (q (q (q (w 0x2a7c52d85208c8b 0x16a424384c50be2 0x19143a486030c0e 0x17e40bf887313f2) (w 0x13942a382f50c42 0x13541ce853f0a8e 0x286a272c84d10ee 0x1884322c69502c6)) (q (w 0x21f4120884d05ea 0x268c64e473d9042 0x196426386690b26 0x180c2a385530a7e) (w 0x25d42d488e30e92 0x332c23985f70bea 0xab415582af0f2a 0x138439e82a91296))) (q (q (w 0x18843ed887509ca 0x90443c884d05ea 0x7f4555882110fa 0x19662218b3289cb) (w 0x169c43883dd119d 0x134c310838512da 0xcba334c84d0a4e 0xee41da80e106aa)) (q (w 0x124c2488299090a 0x19c099837b1546 0x8441098871033e 0x1a3c48e896d0432) (w 0x186451f83850e3e 0x1cf62c3862110ea 0x20823a8c037066d 0x2f2451d473d8e7a)))) (q (q (q (w 0x1d2437d8711033a 0x152431886030f96 0x17d42fb85a912ea 0xabc3ca8ccb08e6) (w 0x1cf4154894b0556 0x21d42c3866909c2 0xbd431088210fb6 0x1a52272c4e5109a)) (q (w 0xbd431086699962 0x2084426887d0482 0x139641b8cbf09ca 0x2462114c22916ed) (w 0x2aa41fc473d80ae 0x2f1439e4a9f8b4e 0x120a39ec0b70426 0x2b02295c6070a56))) (q (q (w 0x842555c94f12da 0x24b40b54ac1833e 0x2b160bb8794925b 0x19a2599c0e50c5d) (w 0xbd431084e5046e 0x1f72272c837109a 0x16a44da4bc9861e 0x47c0628100936b)) (q (w 0x171c3ee4c9d823a 0x13944408cb38c2a 0x332601481be997f 0x1d7a659cbc91965) (w 0x100c2de475f891e 0x33361ec84c48b7b 0x20841208cb310f9 0x1edc0bf88730946))))) (q (q (q (q (w 0x1394440883702e2 0x19144104ccf909a 0x1312667c837199e 0x11cc2e58cd19786) (w 0xaa44a58cc119a7 0x21ec2398ccc99ab 0x3336313862b10fe 0x333466782ed197d)) (q (w 0x5c43db84a319aa 0x5dc3ca817b0ee6 0x2204426817f10e6 0x23c0b04cbf89ca) (w 0x35c0668281022a 0x5c43db8a1b0fba 0x1e540bd8773199a 0x335e0bf887302ee))) (q (q (w 0x1a3c0e68ac116c5 0x335c30c8a7f1583 0x2d9c65f887d0482 0x33546668ccf05da) (w 0x1edc25188710266 0x5c443987950ee6 0x20dc0bf817702f6 0x213427288811042)) (q (w 0x21ce120869489cb 0x17a25b3cccb1099 0x151c28086070cb2 0x1dcc1ec85830b0a) (w 0x864110821f10f6 0x238c38f873b0e92 0x18ba65fc2f50c42 0xa3c0b54ccd83aa)))) (q (q (q (w 0x1c7c47b86690c82 0x21c409982f50c42 0x333e1bd89d6851f 0xb7455f80e51999) (w 0x190c11c823f02d6 0x1864334828f0c82 0x1f6c43a886111ee 0x21c409982f50c42)) (q (w 0x2204426882100ea 0xa3e2728837100e 0x265c334c3a7066d 0x259414a4ccd8b06) (w 0xacc0d0829492cb 0x33560eb88788567 0xa4e104829302d5 0x2cca095c12b025d))) (q (q (w 0x6844d7412f81c2 0x2cce0e781d5034e 0x1cc266bc4530979 0x6844d8473183ae) (w 0x18e460681a49363 0x21ea0d2c23f135e 0x16f42cb4cd9975a 0x1cdc26585bd8b26)) (q (w 0x18d431d865d19b7 0xb8626882e099bb 0x13442d189b509f5 0x1a26344867e936b) (w 0x336209bc13710e1 0x13b410c85010a06 0x336600a801d040e 0x151c280857110f5))))))) (q (q (q (q (q (q (w 0x13444b484fb1396 0x132c2d7859292d3 0x81a66fc6f90332 0x544d74ce18432) (w 0x1b6038806c99c7 0x1212038c0c104c1 0x7244d788710082 0x169c2d483dd0bca)) (q (w 0x21d443084d10b46 0x1cfc47b86b10fb6 0x541018237126e 0x824410868f0532) (w 0x186433c84e5100e 0x1bec66d41c9906e 0x33962ad858299b7 0x87c43d877307b2))) (q (q (w 0xa62673c2190442 0x50c37e81a519b2 0x1a8c0ea81cf11be 0x21e467383230cde) (w 0x189c3ed887510c2 0x218403641a58352 0x58c14c46fd8fb6 0x19cc495863d05ba)) (q (w 0x156437e89c10ce2 0x8fc0d281d70cde 0x189c3ed88750472 0x339c66a41a58352) (w 0x692339cb6912ca 0x6a431386730482 0x237c3918bb4834b 0x339c2ad820310f6)))) (q (q (q (w 0x87467146fd8a8e 0x80c10482990082 0x277433c868f0a66 0x21e4101c3850c32) (w 0xb4430b85470dfa 0x189c3ed887510c2 0x128c17882ed0352 0x6960d282f30f6e)) (q (w 0x69433fc8fb0cfd 0x338a0d2c6270352 0x179414c887b0a1e 0x16a40a1873f1396) (w 0x1a940e681d5039e 0x24fc33785a30d46 0x218467384d10646 0x8dc31387db10ea))) (q (q (w 0x80a352c24110fa 0x1dcc1ec85830a8e 0x88410f821b10f6 0x21e40eb866f0432) (w 0x1f6c43a88610d4a 0x252c0d288770c4e 0xa3c5b3887f109a 0x20dc41084e5100e)) (q (w 0x339c46c89b48cdf 0x290419146a58c4e 0x190c09382dc8dfb 0x24e465987190f6e) (w 0x16142a3851917ba 0x19741ec819d0b06 0x2afc43d8773135e 0x864110821f0436))))) (q (q (q (q (w 0x2ccc35288790dfa 0x19bc0cf81a70342 0x8dc120823910fa 0x189c3ed887510c2) (w 0x21344a581a510ee 0x201c1478b6710fe 0x49e41b882109ca 0x18dc66f896910f9)) (q (w 0x28c0e681d5039e 0x266414b82db05b2 0x1a9c0a18693134a 0x21e467383230d46) (w 0x21dc3ed887510c2 0x6840d3819f034a 0x49c39886270ce6 0x21fc426894b0c4e))) (q (q (w 0x1394403828f16ce 0x722093c8371042 0x157c19b8b15033e 0xb4c178862709a2) (w 0x252c0d2887705a2 0x185c272880710fe 0x1edc25186150b8a 0xbb45b3884d05e6)) (q (w 0x2084120887d024e 0x80a0a1c28f106e 0x189c3ed887510c2 0x19740ce8bd68393) (w 0x21e40e481a10c6a 0xb4430b85470286 0x189c3ed88750482 0x201c43f894b034a)))) (q (q (q (w 0xbc4176882109ca 0xbcc3db84a305de 0xa3c4268837024e 0x1714657414396ce) (w 0xf8c2c941c989a2 0x197426581c910fa 0x1a240cf81a10c6a 0x21dc31387db10ea)) (q (w 0x18d20e4c5a910f2 0xacc14b8203825e 0x157c0e481d511f6 0x21e467386170c2a) (w 0x189c3ed887510c2 0x19fa0d2c4a3034a 0x4dc31b41c98c4e 0x218450d8a7f0146))) (q (q (w 0x69c0d081990fb6 0x50c0d281d70392 0xbc417982ef0f6e 0x252c313812705da) (w 0x20dc3ed8875109a 0xa3c27288071042 0x822051c87f16ce 0x1044666412780ea)) (q (w 0x50e33c8126826f 0x27320d2c8f902d5 0x73c10141c9898e 0x29fc0d281d50407) (w 0x1d43ed887510c2 0x2b142df8cbc85a3 0x90432242d3909a 0x4cc0d082d085e7)))))) (q (q (q (q (q (w 0x1864347887116c6 0x208417982ef0482 0x13ec0e486da85e7 0x6a44d0887712ea) (w 0x276c4e88697033e 0x21ec12084731962 0xbcc3158ac5063a 0x90416841c99042)) (q (w 0xc84658882110fa 0x21f40e482ad0556 0x201c410883705a6 0x28c5b3828f09ca) (w 0x4cc55540a3909a 0x13445cc41c9891a 0x4cc34281c8851f 0xb461bd8aa28393))) (q (q (w 0x2d541508bf9178d 0x9f430942d3836a 0x3b448c42f38502 0xc861eb89de863b) (w 0x16121f1c19f09d9 0x2baa1ebc51907ae 0x277429a43218642 0x191626484e5870a)) (q (w 0x19be13b827d0541 0x2a8a339c33d09d1 0xb4c291467f890e 0x8bc2c2809f0226) (w 0x3084616875a8d0b 0x15740fa89f50a02 0x75c503468990fe 0x1d434488790d27)))) (q (q (q (w 0x11c40308685100e 0x110c239846b0a0e 0x220417a86210146 0x5c43db88371962) (w 0x1dcc1ec81770f2a 0x1a265b3884d02f6 0x1a9658285470d19 0x1f74353c2c1180d)) (q (w 0x12742508337006e 0xf6434484c50dfb 0x5dc3db87730f2a 0x2d9c051817102f6) (w 0x333c4034689909a 0x1842ae868510f2 0x20dc23989970a0e 0x160c2a388710146))) (q (q (w 0xcda342cb6707b2 0x121c24e84a10d4a 0x1e541ec8685098a 0x5ec0bb87b70ee6) (w 0x1a2410c8cb102e2 0x20dc440862105ea 0x185a342c84d16ce 0x131428385611792)) (q (w 0x1dcc3ca84a307b2 0x5c40bd81770f6e 0x1a165b3884d0d0a 0x83c151810b0131) (w 0x3340b0866f04ee 0x2462107c7dd0582 0x1dc1518cc3017a 0x44c01a810b021e))))) (q (q (q (q (w 0x184107809f0136 0x1a9a107c4c50a0e 0x1c7a04ac7dd012a 0x562344c8370552) (w 0x47c04580910e7a 0x254344808b8232 0x83c2618bc3019e 0x5c43db88810146)) (q (w 0x5dc3ca817b0ee6 0x330a04ac84d16ce 0x42c087807d00a2 0x27c04d8113006a) (w 0x131428380610466 0x21fc1548cbe8217 0x2d9c42688371102 0x44e06b81a4821f))) (q (q (w 0x2f0c067810f0232 0x201c03a810b0986 0x20dc658862b012a 0x5c43db868510f6) (w 0x5dc3ca817b0ee6 0x1d4a04ac84d16ce 0x2fec43c852109e6 0x17042e785470a92)) (q (w 0x18c41ea83cf1786 0xb142628cc10bee 0xbd4051809508e6 0x1a1443d88371102) (w 0x5dc3ca817b0ee6 0x1f7204ac84d16ce 0x33c045810b8582 0x201c10784c31786)))) (q (q (q (w 0x28c04a82190442 0x5c43db868510f6 0x5dc3ca817b0ee6 0x1dca045c84d16ce) (w 0x22c25f817b0dfa 0x5c43db81770f2a 0x22e051884d16ce 0x2d3204accb30cbd)) (q (w 0x19c4389892b0a8e 0x21e40eb88ff06f6 0x11ac4038075012a 0x28c262820f08e2) (w 0x5c43db883716ce 0x5dc3ca817b0ee6 0x2f240b04095909a 0x33c085811f0122))) (q (q (w 0x252085c4c31786 0x83c23988070442 0x1dcc3ca810b098a 0x5c40bd81770f6e) (w 0x28c41b8cb110e2 0x1a1443d8b67109a 0x5c43db40958116 0x22c04a84a30217)) (q (w 0x1eba045cb67109a 0x2a8412540958562 0x46e012811a821f 0x3132107c1e31645) (w 0x345d4424b827a 0x18c661d800f0012 0x4e6001864b0271 0x804325c215002d)))))))) (q (q (q (q (q (q (q (w 0x80610c8067033e 0x197e0c680a9021d 0xe72183c69f060d 0x3a43d7467189a2) (w 0x1a261a089c28d0b 0x1a7e2ce859f0a85 0x13bc1ba81cd0629 0x6a41a08c950412)) (q (w 0x1a9630e8898862b 0x81237ec48d1431 0x20443c7471980ea 0x27ac3c9473d937a) (w 0x1f7c09c475b937a 0x1f6e20f8c888273 0x20462e682c70be9 0x4fa46ccc3912cd))) (q (q (w 0x22e246fc00f001a 0x18c247cc8bf0ab6 0x322a47dc2a30582 0x28a4172493f8582) (w 0x30e43e6853e9297 0x1e0c158876a92cb 0x25d60c882a092d3 0xeda4cbc009001a)) (q (w 0xc2457f49a580ea 0x1fd43e682ea936b 0x1f3446f82ea937b 0x218c4be886691bf) (w 0x46c0de48678652 0xa94233840f019e 0x23ea08dc2c501ea 0x19dc5ba440f9876)))) (q (q (q (w 0x268c06c46778352 0x7544d748fb93b6 0x26be4088b8e9347 0x178a4e1c2370d29) (w 0x23624e6c4df09b6 0x337444d48d98fea 0x225416d82e105de 0x20940d481a11666)) (q (w 0x225c43287e31126 0x27462ec889f039e 0x67c4e880f511cd 0x274628b85f691cf) (w 0x277e43880e91045 0x2a7a4f5c12d0d59 0x281e12d8c4f032e 0x1bfa50cc13d1955))) (q (q (w 0x105608e8115082a 0x4246fc7f511bd 0x26f2008c009001e 0x9ec3fa4a298616) (w 0xa9401284149483 0x51220ac0f10e9a 0x1a82550c005000e 0x3c61c800d18fa)) (q (w 0x30042fa46a18012 0x2b166048475006e 0xc3c56284a70c29 0x562562c2c70b9a) (w 0x14742fb4aeb80c2 0x47a57fc475066e 0x33c19b4b238072 0x2d8e0668114969b))))) (q (q (q (q (w 0x25d24cbc7f5132d 0xd541a34975832a 0xa544d5820896d3 0x7844e083469357) (w 0x2b7431c866b0d6e 0x786192812d0262 0x822075c64901d5 0x1102324c18b0312)) (q (w 0x4745f6802516de 0x244461885f5054a 0x19ae07a8467058a 0x270616082511861) (w 0x1f922c6c35d0b19 0x2a325b7c13d0276 0x2ed61268ba98582 0xbb418d880f05d1))) (q (q (w 0x2060408c8a901f 0xa6a5e3c55b112d 0x232c14c429b935a 0x8e4599816b00da) (w 0x190434781cf047e 0x23dc30c89230d2a 0x2a7a036c2f50c42 0x5aa0e7c2a301da)) (q (w 0x23dc320869511fa 0x1cc45488208847f 0x232e30c867903ae 0xdf41da8b690771) (w 0x1adc47ec16b025e 0x203c55986350242 0x26b603a82fd05fe 0x2b7430185530331)))) (q (q (q (w 0x145c0b585a91132 0xaac14889110bea 0xc8c15489531692 0x81c0d381a1135a) (w 0x248435486790e92 0x23dc30c88e30c82 0x107c43287e31126 0x2de444a889f1106)) (q (w 0x12d4412893100ea 0x1b6a4d6c17f002e 0xc246454a918102 0x22540d489ab9356) (w 0x1a3c33c84671522 0x26aa548c0170c32 0x26ae0b887bb00ea 0x14d41dc84c71749))) (q (q (w 0x2b7447e4b339906 0x1d42ac8abf0d6a 0x15642db89a68ab3 0x22744d581a70352) (w 0xc6c18f87bb1522 0x1a3c39d874902e2 0x238c32089210cf2 0x88444c88f70c32)) (q (w 0x24c444f89ad0432 0x107c43287e31126 0x5c25a80751106 0x11022acc17f104a) (w 0x17942cf889d08ce 0xc1c133827304c6 0x13fc191850103e6 0x3cc1a6829109fa)))))) (q (q (q (q (q (w 0xb940908b6f02d6 0x67c0d082e9168a 0x1cec1028207039a 0x225432086a90cf2) (w 0x2de447b861911c6 0x20ec03a87e31126 0x7ce3dd892f104a 0x7cc4bd8ac51915)) (q (w 0x17e40b889010f76 0x98e4088c8a83e7 0x22541908b33178d 0x67c0d481ff125e) (w 0x27540b889ab0f76 0x28fc49086790d1e 0x25ec4a988f70c32 0x1ddc1e888dd04c6))) (q (q (w 0x864110821f1132 0x20942ac85f903e6 0x20ec00b84b500ea 0x315c61841f382fe) (w 0x119c162811b0bea 0xa9401284008237 0x244444c81ff823a 0x25ec3158467058a)) (q (w 0x1054200427381ea 0xb14488811b054a 0x3d4207411b81ea 0x5fc41d81f3096a) (w 0x1344040854283e7 0xa464a9871e8103 0x226a183c1710f75 0x225414888730102)))) (q (q (q (w 0x225c498882516f2 0x1d444f82f50d26 0x5c44181f30266 0xaa411f408182fe) (w 0x1d444f82f50e3e 0x20400b88830266 0x2060f9817f1262 0x248c34a80e51345)) (q (w 0x1f8c449806d0523 0x87410d82f510ca 0xc864e08c8a80db 0x75c11e8afb0c05) (w 0x248c34a84930e92 0x10062d58a6f11c6 0x227420083211135 0x87403688250cd6))) (q (q (w 0xbd404082210436 0x1f8c4498931113e 0x7cc09982cf002e 0x1b60bf84b51106) (w 0x225c2a38c830e25 0x26c2040c2e1176e 0x39417882ef03aa 0xc8c102820701c2)) (q (w 0x1904354867902d6 0x224c4a988f70c32 0x75641288650fc6 0x26840eb88e7040d) (w 0x24dc53f86790c86 0x20444d82410c32 0x1d45bc889503aa 0x20942fc88830266))))) (q (q (q (q (w 0x25ec23382628103 0x226a040c08105df 0x754439889505c2 0x1a4c44b882516f2) (w 0x1d404082ed05de 0x3a040c8830266 0x67c15287470582 0xc8430c8679040e)) (q (w 0x9cc07a82cf00ea 0x12d40f980170102 0xa42040c06d02fe 0x23dc320816b0636) (w 0x87410d813300ea 0x75643287e31126 0x209418d893f047d 0x1d4131897b03aa))) (q (q (w 0xf4446e88830266 0x1ddc10c82211132 0x7cc0368081043e 0x1b600b817f096a) (w 0x2e32040c3a90131 0xd0436141d596ca 0x86e1e08cd683e7 0xf6241803d0901)) (q (w 0x87616385c30be9 0x45a10fc55d0455 0x1f1a115c4110832 0x3c37b4095812a) (w 0x1f5211fc00d0012 0x33c08c4273861e 0x3c37a429188da 0x165a170c00d0012)))) (q (q (q (w 0x24d2177c24107ca 0xbc644287df10c6 0x16842d180c10e81 0x168403885a28183) (w 0xc861638b8e80e3 0x2a5448743d198fe 0x1eca200c5170ab6 0x123c30a8419922e)) (q (w 0x1a82236c5f9090e 0x75c093448f89c2 0x156630c86790352 0x132442d8c99171d) (w 0xeec2c185470a5e 0x2e041da821910b2 0x1d4427837b16f2 0x28fc4ea88f71242))) (q (q (w 0x1bf2349c559106a 0xba44aa82ed0806 0x2ac09083bd0c5e 0xd541a281cd03b2) (w 0x8245168a51076a 0x1d4427837b0772 0x156441a869310be 0x186449086b10cf2)) (q (w 0x212c3eb885311ee 0x134c42b88030352 0x1d418a440390aa 0x186433c88f71242) (w 0x215440e8a3f11d2 0xdd45c08858862b 0x25c22acc5451396 0x2eb44c1469388ce))))))) (q (q (q (q (q (q (w 0x135427585010d26 0x1a4e42a8559098e 0x2a8c1e0834503c1 0x123452883b50772) (w 0x12f45a18816868b 0x13bc2c38359075a 0x131c26a854709d6 0xdd41bb85450a82)) (q (w 0x1a4c42f848d068a 0x82410c81cd03e2 0x213403a884f16f2 0x19e43a488e9062a) (w 0x28fc49086b11236 0x214c47b861911c6 0x6a4428884b0fae 0xc56293881d10aa))) (q (q (w 0x4843d9830d1639 0x100a1a2c16b02e6 0x20744018851062a 0x119c4d7431580da) (w 0x25ec4988403896a 0x27218ac06d062a 0x940cf869399c2 0x1a865ac84ff165a)) (q (w 0x20d438d812f0689 0x7440ec85470726 0x135c29a852f03ae 0xce43b786a1098e) (w 0xed41dc83bb078e 0x248433c89d51702 0x23dc30c8a3f0c82 0x207442587d706f6)))) (q (q (q (w 0x4be2fc880310ae 0xeec1e386a10edd 0x4bc42741d18672 0x200c03a831510a2) (w 0x7441da412f80da 0x2e5c0e8c8030772 0x23dc30c89210cf2 0x200c03a831510a2)) (q (w 0x9545c7434580da 0x48441a81cd05d6 0x27545288aa30a6a 0x123447b8a3f0d62) (w 0x213c263885106f6 0x4bc42f834509ae 0x2992097c06d10ae 0x19e439181d11602))) (q (q (w 0x23dc30c88e31242 0x27c42808859068b 0x214425a84670a9a 0x200c03a812f062a) (w 0xc84488439380da 0xf409981e08643 0x15040e68209034e 0xdd41ab85470aa6)) (q (w 0x2e045688a65076e 0x140428b8859078a 0x26bc42f848d0642 0x214c25a841f08ce) (w 0x1d429388510fae 0x23dc35889211006 0x238c39186190cf2 0xc541c984d110b6))))) (q (q (q (q (w 0x213c036881d025e 0x123442741e180da 0x99c0cc81f70c0e 0x217c1fe8b8f0d3a) (w 0xef41e0855b17ca 0xce41a283b710b2 0x68427d84ff0a02 0x151c1028209033e)) (q (w 0xdd42a2853d039a 0x212c3eb885303a2 0x23dc490881d1006 0x238c3a486190cf2) (w 0x16a417686128343 0x904099859310e6 0x734149859283a3 0x31bc17285a90242))) (q (q (w 0x2e3c18581d50c26 0x23dc32081d1106a 0x24dc4d086190cf2 0x746427855b10b6) (w 0xb7c0b585af0405 0x90409982b30b26 0x165c48b8acc83ab 0x5cc090847d0f66)) (q (w 0x1904401807502d6 0x20d449b89a111ee 0xd6451c846c8407 0x1adc1a384530436) (w 0x80c07080e50c72 0xdf425a841f03aa 0x214442587d710a6 0x246c320880300ea)))) (q (q (q (w 0x1864321868f11ee 0x24dc4d088e30e76 0x2e041db884f0bf2 0x21440e88859078a) (w 0x2174401807509c2 0x38642d88f71242 0x4840b580e50079 0x1bf410d82ed05ce)) (q (w 0x246c3588641091a 0x20d442785ab11ee 0x16ac2c982370482 0x134442d80e110be) (w 0x24dc4d081a1098e 0x207442887d710a6 0xf642e880300ea 0xf2070c3310f55))) (q (q (w 0x4bc18a806d03c2 0x39628b83d0807b 0x135c2008ca3091d 0x18a442c80e518fa) (w 0xc5401e893112f6 0x145201ec06d10a2 0xf040d581c515c6 0x1d5447584e906fe)) (q (w 0x13241a08c9516ea 0x250451f88e9123a 0x100c08d40e5926e 0x15a4072884d0cd6) (w 0x1764428884b0fae 0x1b4401803d00ea 0x21645cb8b8081cb 0x1d451f891d01ca)))))) (q (q (q (q (q (w 0x396036880310a2 0x5aa08dc0751005 0xa9433d80d70256 0x67c0d581a3045a) (w 0x232c47f820903ee 0x190451f893d03ae 0x200441a412f91ee 0x2dd403583c5025e)) (q (w 0x247442b884b0fae 0x6864018855147e 0x2544618866118ad 0xb1423389270cd6) (w 0x68c0d0884c8347 0xb14072885b0236 0x215c42a803d10a2 0x1ab2072c06d09a6))) (q (q (w 0xde41e081ab07c2 0x1d54475842706fe 0xd042248c9516ea 0x24dc4a08a3f123a) (w 0x75c20788348343 0x3d4427837b0a6a 0x28fc4ea81a1109a 0x1f5c42984c900ea)) (q (w 0x4ba0d0c8031096 0x168441a85a914a6 0x109c1e283dd1442 0x24744a083b700d6) (w 0x238c51f89370e76 0x11241a0884b0fae 0x21440d0885b0236 0x39442e803d09a6)))) (q (q (q (w 0x1b442a880310ae 0x4be4e08b8e80d7 0x68442d806b109a 0x215c072885d10a2) (w 0x1ae036803d10aa 0x11d457f82cb171d 0xf1429e88590aba 0xd0464a83b706ea)) (q (w 0x200c162885114ba 0x265a072c06d007a 0x21343358bb5132a 0xf4162811b01ca) (w 0x1354036806b10aa 0x103c01d8b5a81cb 0x39c1f086b30c72 0xdd41de83c101ae))) (q (q (w 0xedc3aa842b084e 0x24dc48e8941192a 0x212c3eb8853147e 0x112403a83411006) (w 0x135442d88551006 0x16ac536403b90ba 0x156429f885f0a8e 0x1fd208dc8f71242)) (q (w 0x67c15382a50582 0x19e408d81cd0412 0x3d403a884f0c32 0x39442e803b109a) (w 0xf4428885b09aa 0xee036806b1006 0xec5c782511751 0x1eca01dc06d007a))))) (q (q (q (q (w 0x7fc488406b82e6 0x12d4162846701ea 0x1b4428862910b2 0xee01e803b12f6) (w 0x19aa072c1d70871 0x12d416280f518a2 0x314441a41a1807a 0x200c30c864301ca)) (q (w 0x25ec6188237109e 0x1b401e80f50342 0x7461608b8e8347 0x215c01e84b50346) (w 0x58c24041a380da 0x12120eac3e5144a 0x15020f0c1310702 0x11942af8abb101a))) (q (q (w 0x110442f88dd08b6 0x165c2c983dd0b56 0x73408d84c709ee 0xa9411b819f0412) (w 0x186433c80f51862 0x213c49b89a110ba 0x12d403a81d110b6 0xec01e880310a2)) (q (w 0x1b40d181a112f6 0xec09784b48077 0x1f6201dc06d007a 0x5cc3d7403d827a) (w 0x1fd40078a9e80db 0x4be01681168237 0x168a0d0c7f5153d 0x4620d1c277050a)))) (q (q (q (w 0x23020ffc43b085e 0x22d2101c6290c3e 0x265a116c84303ae 0x1f344a44293801e) (w 0x171c5d142b39872 0xb9c4af813e8597 0x1e840c18858827f 0xc860bc8792862b)) (q (w 0x30e40d0434582fe 0x243f041a1801e 0xd121a3c00f001a 0x5b43e443938076) (w 0x12dc0fe8392877b 0xf1e3fa89668783 0x22421e8c0271421 0x22ea200c8490266))) (q (q (w 0x289a201c84903ae 0x7a42a244398552 0x340048c3c88a7 0x123e2818a5488db) (w 0x2fda28ac27b04c9 0x2a2c56888e30bf6 0x285a29fc3c50a06 0x20e221bc02f086e)) (q (w 0x288a2a6c7b1024a 0x1c9c5bb455981da 0x15c0ab45af8446 0x152450f45fb809a) (w 0x19ee0f489748cd7 0x472350c9e91115 0x8412146ad8072 0x15560fe85548487))))))))) (q (q (q (q (q (q (q (q (w 0x9ca35ac28b0fb5 0x18ac1144273861a 0x1ade1618c268453 0x86a389c0b9185d) (w 0x136c289421b8c4a 0x4e6431813889b7 0x2d0a289c61f0df9 0x18ac53446fd8c4a)) (q (w 0x4d62e281348e37 0x7222e2c61d137d 0x152444b41c98c3e 0x1c9e53d88368e3f) (w 0x1f0a3ddc1750ec5 0x5b43dd47db82da 0xd0444347bb949e 0x2dd2400c42b144a))) (q (q (w 0x113c52a48938792 0x3c0c88b989197 0x23f600488e7801a 0x113c3cf49019872) (w 0x6d460e490f90f2 0x21dc227879c9223 0x249e05d80fa922f 0xb723edc7db0f41)) (q (w 0x48c16d492f839a 0x16cc123493585f6 0x198c00081b08b67 0x60c686570492) (w 0x426c84dd17b9 0x8240fb826b0382 0x75c47f80e505ba 0x39626481f28003)))) (q (q (q (w 0x2ffa0d8c25918b9 0x1dc65a4249816e 0x195e0c98b8284d7 0x144a0dec1bd1421) (w 0x105c2d245138b56 0x65c61989748cc7 0x257e0bf8858927f 0x5cc3d9813b0079)) (q (w 0xb9c12c8192807b 0x3d418e417385d2 0x1ae0bf806a863b 0x1f624b3c17f10a9) (w 0x1fe4427497182fe 0xdbc08a498390ae 0x5fc01e436f8232 0x6340c78596807b))) (q (q (w 0x265e15d89fe932b 0x5ca4d1c1db05b9 0x9ec59841739012 0x269e05e8c169013) (w 0x2cea4d5c17f171d 0x287425449ad8992 0x29441c58508935f 0x25b42db85b5097a)) (q (w 0xe144728a550dda 0x7221c5c48d11c6 0x85a284c92b05ea 0x32b419149b18f9a) (w 0x195e0cb8656937f 0x20b24e5c0650131 0x235a114c76b0452 0x9fc06a49f18a2e))))) (q (q (q (q (w 0x1d4a06ac117023a 0xcac5044a238ab6 0x28e63ad881c9413 0x293e311861b1181) (w 0x294e45d8a7d1121 0x22fa350c6a11111 0x1d8a534c61b0c3a 0x12023b1c17b02e2)) (q (w 0x4cc5ec4a6d8266 0x2a2e4868a6c94f7 0x2a4644b817f10ad 0x214254ac17f109d) (w 0x24cc4f44abb8e1e 0x225c64182f51546 0x24ce42888991106 0x1dba55fc92514f9))) (q (q (w 0x1e4a562c017045e 0x2b8e3d98acd82da 0x1e1a57dc1710f81 0xb544f44aff82ee) (w 0x1ac43a4853314fa 0x324447b88e313aa 0xb561bd85490c3a 0x2c0642b81830f3d)) (q (w 0x1a8642782f50d41 0xfa377c88b0dde 0xdec0bf8859078a 0xfe25b86ef1522) (w 0x3182168c2d11115 0x287425846ef9386 0x2c7658d84d1074e 0x2cc619883330951)))) (q (q (q (w 0x2df2599c5c30db5 0x4cc3774b438966 0xbd449884871693 0x6a433a4b658966) (w 0x2da653d88568ceb 0x16941d0840d0951 0x8dc2d485470b06 0xb6c3028607045e)) (q (w 0x75c3218749002e 0x29f449486e5124a 0x121c548813306f6 0xbd42598b431262) (w 0x12cc498848716d2 0x249654a88828dcb 0x26ba372c4b30dca 0x24a658d84d1074e))) (q (q (w 0x103420b87f50b49 0xfbc117821f0952 0x19b40ef8a7e935f 0xff419786b3015a) (w 0x7f4117821f0952 0x86c1be83770076 0x246c17c8aa314da 0xe1447b86ef12da)) (q (w 0x149c2c38487083e 0xcba5a1c1330966 0x1d0427480a1067a 0x17c42d284c70a02) (w 0xff420b8a1d0bea 0x8bc4d7821f0952 0x29b41bb83dd0076 0x24dc4b689ef1546)))))) (q (q (q (q (q (w 0x161c243841f070a 0x2d0c42e84b3059e 0x214442a8b7d068a 0x24c45b288531096) (w 0x28625986e51252 0x2492372c3a1139d 0x225a050c4b30142 0xf74545474197b2)) (q (w 0xe841d389f4935f 0x2d0e0bf885e939f 0x2da62598b65913e 0xbd442b40a18142) (w 0xe144b686ef14fa 0x1bba5bbc4870266 0xb4217dc2fb0252 0x1d40ef42d585aa))) (q (q (w 0x29c3368a7f02d6 0xbe419786b3015a 0x724228837d06ee 0x86c0998aa314da) (w 0x228c45a88b915a2 0x246c43382d5112e 0x23dc477864312da 0x161c20f8619070a)) (q (w 0x28424384b314d2 0x19ac2ed8a36814f 0x12cc44183c515a2 0x726445888f1112) (w 0x2845348487014e 0x11642fe81c6814f 0x2b4410d8a6508a2 0x21544288503078a)))) (q (q (q (w 0xbdc3eb884b10b2 0x1c8c39d8b4905ea 0x29a447b88e31236 0x2174284838483bf) (w 0x12cc49481df113a 0x29c0508a69090e 0x1ae419e838283bf 0x16dc58d8199110e)) (q (w 0xcb41e185470aa6 0x2c9438d86070c0a 0x23dc354894f1242 0x149c2438619070a) (w 0xbd43ef888510c6 0xb56447888b14d2 0x179217bc4b31251 0x1c9422c860504de))) (q (q (w 0x197426684eb0382 0x86c2ba845112aa 0x220c1e2853f14ca 0x1cec4f780ff0966) (w 0x24dc4a7891b0e46 0x121c1c288f711c6 0x221443185270b0e 0xbdc44385030fbe)) (q (w 0x2844458a69014e 0x24a2053c1df111e 0x2ddc4028b1d15d2 0xd7c33941c1814e) (w 0x29fc1ff80ad065e 0x7340998a6d15a2 0x216442a8851098e 0xe241cd853d0a82))))) (q (q (q (q (w 0x12a42a384dd05ea 0x16a420b8a1f0c0a 0x2ddc2598b311406 0x24dc4b6894f13de) (w 0x121c20f81c1070a 0x29e05380a10b0e 0x14bc257833915b1 0x25ac3888999175e)) (q (w 0x15241e287490e9e 0xa720e0c37b13d2 0xb1461840b98172 0x1874310885883bf) (w 0x28605080a70437 0x284053c4b31249 0x12cc0bf889e8143 0xbde0bd8784853b))) (q (q (w 0x22ea050c0a116d1 0x293c463432f94f6 0xffe0b88afe867b 0x227201fc03f1265) (w 0x2262257c85d02fe 0x24c45a445098e3e 0x207414684ee8a7f 0x2a8c25e8c31075a)) (q (w 0x25b448d89ef046e 0x23dc49b8a7f0552 0x2154099838b070a 0xbe43eb884b10a2) (w 0x734498853f05ea 0x12bc29e8541098e 0x213c0c18882851b 0x2b4418a42f98f2e)))) (q (q (q (w 0x4dc1178b7c8717 0x23342218487007e 0x2cc423b803b12ee 0x12f60508411097e) (w 0x273c14682d5109d 0x121c23b84bd1252 0xe9c598880d0886 0x28420884bf0952)) (q (w 0x134c2f585a0851b 0xfa16ac8ed0afe 0xb4445a403f9262 0x11de1bd8a3a85a3) (w 0x12a41d382d5007d 0x110c21788cd0822 0x28425f828d090e 0xd145728850807f))) (q (q (w 0x15fc2f585a5046e 0x15040e688cd097e 0xb541c58aba85ab 0xa342338443090e) (w 0x2cc4217880d007e 0x104425f84a9074e 0xef43d3403f8142 0xfc050846113ee)) (q (w 0x2b444fa88c0851b 0xcbc44842d59252 0x110c243897705aa 0xfc44f8b31119a) (w 0x104414684a9074e 0x119c5bf42d58142 0xfc146889f05aa 0x202c42c403f8142))))))) (q (q (q (q (q (q (w 0x1ac43af40a192e6 0x225a146c3dd0d36 0xc1c42842d59602 0x320c551430780d6) (w 0x30e4488432f912e 0x12cc01d89c10717 0xcbe486832e877b 0xb2a1ebc22f07ad)) (q (w 0x3bc5a98c39061e 0x25b453683dd0882 0xd241eb83bd070a 0xd1401d8307059e) (w 0x12cc5be897b065e 0x12f61178b048823 0x13be06280ef022d 0x16842d385c70fe9))) (q (q (w 0xe144b68a6d07ba 0x121c329841109a6 0x12cc183897b007e 0x12aa208c4b3124a) (w 0x2c6c26883a70b76 0x18244d78a328957 0x14fe01f84871636 0x25c22ddc3310f59)) (q (w 0xddc2ab467380ee 0x29942ba8aa303f2 0x140c39186b108a2 0x238c47b83c515a2) (w 0x214c425885d10b2 0x12f22abc96702fe 0x67c01944bd8ab6 0x13ac650834b00f2)))) (q (q (q (w 0x150426381e70326 0x1d721a5c0370ea6 0x18242b785a1075a 0x2264469834b0a8e) (w 0x2a8c1ee8375097a 0x1c8c35889ef14da 0x24dc01d803709de 0x22543cc88e311ee)) (q (w 0x2274428853f02ee 0x2df44bd84871106 0x129c2528411066e 0xd2e01f84b3060e) (w 0x18240608c0700e1 0x155c58d84d1077a 0xd1401d8037097a 0xcdc1a9834b152a))) (q (q (w 0x2df418384a7094a 0x104429384b312f6 0xfc2fc82cf090e 0x18a431688588183) (w 0x22643158a8a8697 0x24521d6c88310a2 0xc1a05cc43b0172 0x9d43fa43bd8966)) (q (w 0x194c28d84d30b46 0x16fc2f88661077a 0x2592208c03f0182 0x12ac501855b05e6) (w 0x12cc2df86610b76 0x20441a283ac894b 0xd9422083dd11b2 0x104425286530a3a))))) (q (q (q (q (w 0x19842f884b30172 0xb3c24380c10b7e 0x1d40d240b9807e 0xc1c22e89388183) (w 0x22521d6c03f0172 0x2c845ef8899091e 0x21443cc82bb065e 0xd144bd8443113a)) (q (w 0xeb432984a711ba 0x121c01f80b9097e 0xeb425388dd05f2 0xbe605c803f097e) (w 0xbe423186530759 0x217a01fc03f0172 0x2e64b788c70c4e 0x2b8a17cc4b30959))) (q (q (w 0x16a4362432f87fe 0xe14335897d13ba 0x5c442f43ad86f6 0x5c442743ff8f92) (w 0x29a419e44118f72 0x2244310884e867b 0xdec4c387c088bb 0x5bc3b7446388fe)) (q (w 0x152430e8a1e894b 0x215433a881c894f 0x9543fa44ab80ea 0x12f61078a60895b) (w 0x20ea277c40d0cc5 0x12cc29fc83502fe 0x12b41734557807e 0x18a60db8b108b77)))) (q (q (q (w 0x4f409d819315a9 0x198e1848b888cc3 0x8bc3148661097a 0xbe4259855716fa) (w 0x15c09d81928cd7 0x1e6233ac8f50916 0x12cc42881770076 0x19ae33584b30726)) (q (w 0xf74259897d1521 0x287424380b90e52 0x1db235cc66b09a6 0x20ec372822f030a) (w 0xfc41a84b30952 0x61633584d3143a 0x3c006807b16ad 0x12a4372822f0012))) (q (q (w 0x28740c28b410966 0x61635c866b09a6 0x61401d83451915 0x1ae42ab84b31682) (w 0x616053866b09a6 0x2df2335c13b032d 0xeb444c46b99192 0x2162362c89f112e)) (q (w 0x2e442f8857075a 0x2e424386c502fe 0x27b2362c1850966 0xf1438887230636) (w 0x10c55f87228ddf 0x19b43e581dd13da 0x28ec299819d0df6 0xf1417f82fd0dde)))))) (q (q (q (q (q (w 0x20ec1bd81c10a92 0x20f442488351086 0x7f427087d31082 0x7762c48c388383) (w 0x30e41638a4b05a9 0xb5626382e5039a 0xb54336c3091871 0xf742cf85990bea)) (q (w 0xb56259848703ba 0x70416a842f03b9 0xb5624385870966 0x16661a681b709fd) (w 0x241409d819305c9 0x12f610784bd0b3f 0x166425e81511379 0x121c0e082d51682))) (q (q (w 0x12cc0c2803f0b0e 0x19aa0a8c2f90d8a 0x142444f41c1827a 0x14261a28aba85ab) (w 0x54625981510076 0x1e5a2cfc13d0b3d 0x544053466b82ee 0x1b140e48890814f)) (q (w 0x5460c28487067a 0x72610d8b7310bd 0x226210dc1e30325 0x257c44c4315862a) (w 0x7245b28a91075a 0xcf624381850966 0x28dc4a78505102d 0x2214431838515a2)))) (q (q (q (w 0xe241e285490c3a 0x121c25984a91106 0x22442ec8a1d0b0e 0x221c0c2888b1112) (w 0x29c2698151067a 0x5460bf8834814f 0x6161d3839b12c5 0x103420b84ad0b49)) (q (w 0x29c25981850952 0x5ec3bd433d8aae 0x286c6468294875b 0x1e3a282c9370c7a) (w 0x1cf428288250306 0x207451c89ba8a0b 0x24dc31e850510aa 0x105c2d282370a0b))) (q (q (w 0xec4e784a9081a 0x25dc598833d002e 0x1b1605384b31252 0xca4056837d021d) (w 0x167c24084830026 0xbb417e82e70242 0x2b611b818d0b0e 0x2b419182210629)) (q (w 0xc8442840ad8e7a 0x25b43518b65015a 0x25dc1c288e30a0a 0xfc24380170076) (w 0x24a419e855705f2 0x2b636280a70966 0x43e206841716bd 0x6f450880290d71))))) (q (q (q (q (w 0xe8459889cf0876 0x290c5af84a90752 0x96c0538929021e 0x155c19e84b3015a) (w 0x6f60bd876c815b 0x12ac17cc17f1575 0x80c352889e862b 0x10340ee8a1c8407)) (q (w 0x31c20eec1850952 0xcf620684170b12 0x86430c86790e31 0xe6c2a081cd0dca) (w 0x24c419e84a9074e 0x16243e68540867b 0x20343b4842f074e 0x77401d8017067a))) (q (q (w 0x2b4259853f1662 0x280a0eec03f014e 0x2cc42548769082e 0x7344988314867b) (w 0x6142a0803b002e 0x77419e83a70736 0x24a4056803f0a7e 0x1c6201fc4b3014e)) (q (w 0x6c433d41858442 0x14f42a08c6d189e 0x43c25483a70736 0x29c25980ad0aae) (w 0xfe2598925007e 0x2072053c17b0ee9 0xb2c00440ad82e2 0x6dc2cc8c550a32)))) (q (q (q (w 0x220d8c30d097a 0x12f40d884d31932 0xec17c41b1861a 0x194c25181b103bb) (w 0xb2e01f83bd0aae 0xbe60f284ad05c9 0x128c16581dd061a 0x77601f83bd0aae)) (q (w 0x6c642881b10725 0x21440d882f90725 0xc34251865303ba 0xfe01f8557077a) (w 0x15e245805711e9 0x6c63d881711069 0x1e3204bc09716f9 0x64a0eec2db138a))) (q (q (w 0xb2e1538a8501ee 0x18c461d8ba10545 0x654013821685f3 0x316218ac259053e) (w 0x2a9c4fc433d804e 0x17c42e68b868727 0x2e1a1d4c46f0a3a 0x172c2fa861504fa)) (q (w 0x2e1a254c561066e 0x12a430b8611050a 0xea449c83931272 0x2314310885a8727) (w 0x12a430843938726 0x216c31088c50b96 0xf4c5748a0f08d2 0x12a610980168753)))))))) (q (q (q (q (q (q (w 0x1f141ec816f0f01 0x28021c9c3930752 0x1574269871d18da 0x37c54387048753) (w 0x207442a84e90352 0x12b65ce8793109a 0x22cc06f82af0c7d 0x22043d38c111066)) (q (w 0x10aa256c4ad0c42 0x37c38045058dae 0x1e4c40e885509d2 0x6043c2453f973a) (w 0x8bc29f86210f4e 0x94405184ad002e 0x117c2218c3904aa 0x8dc237874b08e6))) (q (q (w 0x1d0c2bf8501098e 0x283c4fc83a90b06 0x28e23985a50b42 0x60644086211099) (w 0x22cc1d4c745084d 0xea442a44ad9822 0x6042568621173a 0x110c2698b370a02)) (q (w 0x11721d4c4c708be 0x1b544ea852f06f6 0x207406fc0df0852 0x20ca22ec79310ae) (w 0x188445d87a701be 0x151c636818108ba 0xea43a1871d09a2 0x117c22184c7141e)))) (q (q (q (w 0xf74237874b08e6 0x188440e40a38146 0x18843d340df9066 0x188442a43a98f26) (w 0x28c3ab445d9166 0x18843fe40a388be 0x14fe0ba876e895b 0x12b45c745578f26)) (q (w 0x28c2e1846f0e96 0x1d5c2e1811a8147 0x17c42e181a08237 0x28c642446f8a3a) (w 0x32241ee842c8147 0x31b413a82c70b4a 0x30e22ccc965095b 0x13a438186d7095a))) (q (q (w 0xea2256c341098e 0x3a406d80df058a 0x28c23484c48b3f 0xea40bb853e8b43) (w 0x9fc0598261058a 0x17042fa841d0b4a 0x1d40cf864a8753 0x23a45ba84ed00ce)) (q (w 0x14fe1a083bb123a 0x8dc5af8a9701bd 0x10b41ee85a50752 0x167c29f868b0daa) (w 0x57c0c0845d0682 0x16841ec8a5b0afa 0x17d428082a90966 0x170452c84690be2))))) (q (q (q (q (w 0x17d2051c3930146 0x12c450e85c1095a 0x1d5c2cc84d281bf 0x170c1d383350bea) (w 0xe9c1cd853d1872 0xea6269811a82bf 0xea429e865102bd 0x37c19a83a70736)) (q (w 0x37e0c0845d0682 0x17c42bf85c10cd1 0x140428b80de82bf 0x12fc2378ae902be) (w 0x28c1c984b30982 0x57e327842c81bf 0x11ba0c0c3410859 0xea624f893913f2))) (q (q (w 0x11762f8851d1271 0x37c2df83a908be 0x304a1c9c3930146 0x19c5ba43a9837e) (w 0x15dc3a944698776 0x3324109446f879a 0x135423744ad8422 0x14762c18bd10b02)) (q (w 0x14461bd851110f1 0x14fe4438b7510e1 0x15122c0c0691125 0x13a22ccc1e51886) (w 0xa0416446319822 0xb0c5fa85f48c7f 0x193e1848b868c97 0x19461618bf50e39)))) (q (q (q (w 0x19a6002800b01f5 0x346312844901a1 0x10aa224c17f10b5 0x53c04c467b8672) (w 0x1a961d185408d17 0x1ae631082f518e5 0x1982362c00b1835 0xec3d146618c52)) (q (w 0x141c26241838306 0x18ee0fb863a8ddf 0x213a0c1c1831135 0x23445ce4701944a) (w 0x5d43c947038672 0x3e607c87d882eb 0xa8c0d982590321 0x6d427f4705854a))) (q (q (w 0xf061e088508e23 0x166238fc2c10545 0x5aa2cccbbd041e 0x17345c7415f82be) (w 0x25ec49886130e4b 0xfac1c087348e8b 0x1d7c24185bd035a 0x23a435889a109d6)) (q (w 0x132434c869b0d2e 0x68c42d824113b6 0x25ec2ec885709a6 0x214442587d70bf2) (w 0x4a4133885505da 0x6b6498830f0f66 0x7342d2828d05b9 0x6b429e854109aa)))))) (q (q (q (q (w 0x121c406884f0252 0x9dc4ec85f50f66 0x2e3c142827d061e 0x1d0c2bf8b710a02) (w 0x21441a5893112f6 0x17d2094c74505da 0xa1413e89d9119a 0x24c44bd8b8f035b)) (q (w 0x10d425a428d8e8a 0x17d4094881d0546 0xa1413e8277106a 0x1d141468b8f0616) (w 0xc1a094c93112f6 0x2dc449886110ca6 0x4a4316862b1132 0x1734645428d92f6))) (q (q (w 0x18b4498897b051a 0x6b4309428d8252 0xa34498897b1946 0x4a6094862d1916) (w 0x1584387847504c5 0x4a4428862b1132 0xd120d6c97b1262 0x98e0d6897b058e)) (q (w 0x28942638b0b10b5 0x1b7c4ea89410a5e 0x11d4190428d8dc2 0x25ec65182630bea) (w 0x24c4094834b0ac2 0x2e72094c1ad0c5a 0x2e3a131c33909f2 0x4a60d6862d0252)))) (q (q (w 0x6b621684c704c5 0x1062190c4c50251 0x12121a5c133024a 0xa3442d838187ca) (w 0x185413b834b0b4a 0x1e4c209840b01b6 0xdec2838337171e 0x160c42b85470ac2)) (w 0x213c259884d19ca 0x4a426184bf0886 0x28d8bf2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(4,1474695),(6,1474699),(7,1474707),(8,12080775184),(11,1425454),(13,7708172398800220013494626989596701),(29,15033811097),(30,102814740168801),(31,16309264599),(39,112163810410637),(43,1094478076094898315),(49,8117486230120816607376),(53,1278049),(54,100066027905078),(56,9003105606937009897652),(64,8154397742011788673160),(69,14362820694),(74,9150404801458388541468),(75,1008903083084841096),(80,16644964481),(81,9187564039927376126066),(82,123709554401361),(83,9664413761),(86,12214255645),(88,990895282651816076),(92,16913465473),(96,70371898507286),(100,990894734506696851),(104,544988887400505424),(106,65289816381322892860866696),(108,111829918476942290041921591),(110,65289816507438526236926088),(111,9298280541963080966258),(112,74962367014719950362878150),(114,108203325485551235583762519),(117,118477903405421912725274630),(124,7932924193449842917440),(126,117659959230615),(127,1657393389933232205),(133,117658213859393),(135,1094496219781619895),(137,83021718044686),(141,1121529913046384852),(147,166029410254886),(148,1835137),(149,14351864159359312551942),(151,7969745625102869921927),(154,76473524289237686672859340),(155,1085489020795486384),(156,27202970889757340920266758),(159,846779546229506194),(160,12483526811),(161,238047421874214),(168,12483043386),(175,3210102802479558344718),(180,13208386729564038815814),(185,6936818045462168944774),(186,10201071633),(192,1540287703248683030),(193,1089994266803847233),(194,1360149214235320362),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,99515601338502),(206,194621209362531),(208,16309207220),(209,133605830926517),(210,70370489188366),(214,846821112464390124268190957590),(215,34760417753075723381850126),(216,12483526714),(221,100067236438150),(222,102264245592122),(223,126456052375686),(224,1022419930287661190),(227,113652604392412726822567977),(228,16913399937),(231,73450582433781526690152601),(232,101717107744832),(233,145657470096019569166547312004427082432546),(234,104584701487576381735501911),(238,309521584070553912365539541018),(239,1121514516997619865),(240,1558304301049856011),(245,102266259726474),(246,128654538793098),(247,128655344099466),(249,13208413754460270772311),(250,8892389116998885998797),(255,968389930710671508),(256,3288653839),(257,138554573062273),(263,846779546028187787),(269,842269349062525062),(270,1121529912375025817),(271,1085496716571312273),(276,111230030661435568656228406),(277,995412625906122888),(278,8855491099955487432747),(287,12080873500),(289,14026924169),(290,1099011912359174291),(291,11289668611578937106450),(292,6936818041062511763590),(293,842273747042017419),(303,8929066404873044705419),(304,837769598330101906),(305,1044959372725772352),(306,1089973376486105234),(309,1058442681200550027),(312,9298240006267967611082),(313,139100905775162),(326,76473450398659905418436672),(327,8966176092743229816966),(328,9187437916593593720982),(329,12349530292),(333,16624574905800796888285198),(334,138552894521409),(345,15772057738),(346,1094477526137757862),(351,2028399433919380983149711151349784),(357,64986515114354248252702858),(360,12766227891567956033595),(361,1040432681274704047),(362,9298240005718076661856),(363,4722884453457749278807),(368,16107602032),(369,6899906541816393212043),(375,111829881506892948957519927),(376,27203930336646697224339496),(377,139104060121269),(379,138548129792065),(380,102816619511958),(381,73446966471072129072193565),(387,1835164),(394,56524034381555443589898378),(398,6752197464743073595478),(400,120960776274049),(407,1278104),(414,824254950485975175),(418,1245281),(419,1474650),(435,136903225057464),(439,6789090952341408055430),(448,12765664862997775466522),(449,100957481266341228285886534),(450,3408000),(453,9150666051476381925551),(457,1121528813466951794),(459,129661279064764051601571852),(462,129207784546474),(468,8486322025807343648902),(470,126453501706305),(478,1761436),(480,15032909871),(483,1139547611231699124),(488,8965959893569615552647),(491,1085494517279613073),(497,1612380482799722566),(502,12470404365078758055954),(503,1121529912375042229),(511,16912711804),(512,138550948364315),(513,9298212957725321977899),(519,102816619372694),(520,1278042),(522,828762947220349063),(536,14564352151),(539,14564253847),(540,833234658661392472),(548,16241279073),(553,1058470170803527819),(555,1540279456911474713),(556,2535581007851665260734022372622370),(558,76473745668184817987723480),(561,104580717175522187203534930),(564,1504317184104259671),(566,1474727),(567,8892389117548709028049),(571,13356005721448725102683),(580,1040432681274515591),(581,1094478076094898330),(583,4722911480553876947000),(587,2028478672963555933725056765018140),(594,9664200733),(595,563013732679901276),(596,96768432914478),(597,8486321999411614703658),(598,1035927981665935530),(599,16644833400),(606,8965964399368870273158),(613,194620672491619),(614,194621209395299),(615,11806479192865622130736),(617,15705358563),(618,16242229475),(619,16242262243),(621,297137347494716228791800496162),(626,576519582752784426),(631,133605495578802),(634,128106460790951),(642,1932092624492609558),(643,123709622419609),(644,1835160),(645,93696068076206599713513494),(648,827014676889547573699134709774),(649,4612231017210728636476),(650,1103514962096447634),(654,75264561580639609889235120),(661,63145347830456800377835441619514777626),(667,2809984),(671,12323460986806060318734),(673,136905574211810),(677,153825742750172195952898288657786420150278),(678,102265050841115),(682,131951059410991),(683,10201727040),(684,828762948898070675),(693,1288079525166833686),(704,1504264404861640721),(708,1121529911972421813),(710,2434178864865653283477311055216692),(716,1058470169864003759),(719,9298280511170312593431),(720,75264598474121708987613313),(727,576522881690099729),(729,757657087291571744494617780242),(732,13724918087124272185396),(733,133603280773274),(738,563012083009585200),(750,63145794043468081231188187460934246448),(765,846770748727132299),(774,134706416558269),(780,3539072),(788,1040428282691068039),(791,14351864145614343323654),(792,886441238941028775907484778583),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,123616354679158742884614178),(798,3449143),(799,134702591033496),(800,3514655),(801,3547451),(802,4722884455657577725994),(804,166029410197518),(805,1121515066753458342),(807,1089975026223128690),(808,9187564043223428407462),(809,139103053611165),(810,3350817),(811,9298240006262598221958),(812,123709017530457),(813,14794739135668052885538),(814,3187043),(815,282270278373146871828672757766),(816,69822365957758154433585297),(817,851283145722814621),(818,1139547609687875765),(819,2150183021712667094620374800023562),(820,117657945956491),(821,10201284673),(822,124807254859933),(823,103916131229862),(824,1094503917571121322),(825,6457018031068129837153),(826,8965964399369407144070),(827,31133049948863736691679246),(828,3547439),(829,1540340479873966102),(830,12765664871794137030715),(831,1558366973212573755),(834,819740899927097367),(835,2332704912893443004169322554933270),(836,13208332681419566800943),(837,66800826086393288456257672),(838,576529479028670524),(839,3547447),(840,9298276032309361516649),(841,747778653221185014048957448206),(842,576493741612089370),(846,14942313105852063088706),(847,136905506840755),(848,114856808354456190638047291),(850,1058460825156141226),(851,7969817698090674757768),(852,3547457),(853,8597223194669492920498),(854,65289373785565913397985414),(855,1044962122311057582),(856,3514715),(857,15052993570294320398402),(858,83568722632727),(859,1121523862846480534),(860,20771641885506027784754795814830170146),(862,3285347),(863,9298244509318174605513),(864,75264635322574957228515506),(865,13208413754460270772294),(866,96768768565387),(867,576511335945879578),(869,1135041812513890484),(871,9187559539076259971256),(872,2842967),(873,8523350641186648252554),(875,3514711),(877,1121530463808970968),(878,1612345848116297815),(881,1062978719844114637),(882,132505983885488),(884,136355549880537),(885,1089951383434608754),(887,1013430876397731993),(888,1139544862318362829),(889,3285353),(890,1080944184179867760),(891,702641815480746012),(894,7708187196958688130282974519984208),(895,116560246309013),(896,12618090908758831530006),(897,8560253121138547810368),(898,6899911046515867697290),(900,16644472952),(901,15704948842),(902,2434166482744992868098160277864488),(904,1040455772025577647),(905,103366643605651),(906,35063092006408789468790858),(907,2974043),(908,166029477404714),(909,4237577169922119083631047376055497164277121058),(910,1121530463808970936),(911,824258249557745814),(912,9335169527061703000269),(914,139104933027904),(915,9150548933144977547322),(916,9298276039463033012434),(917,73752592536779443454320793),(918,102816753819802),(919,3416435),(920,4722848401019082522671),(921,183623811121175),(924,1090000867430719627),(926,1116992773347090489),(927,3449209),(928,70730425165314363635752986),(931,8929061901822569136274),(934,101167352135815),(936,954875281457422473),(937,129758144512204),(938,1540294300318351379),(939,1099011914909532372),(940,136355885326525),(941,136349642858551),(945,10470162497),(947,4722776358269995270214),(965,684627416971264024),(966,14020088512500852293692),(981,74962367014719950362837190),(989,10470228112),(997,123616834470152191827386402),(998,1474731),(1000,819735405792378934),(1002,12483723322),(1004,80273610948672),(1005,131951865561200),(1006,14362771542),(1008,80273610948698),(1010,1008886590141939808),(1012,4722848424660730306640),(1014,247613398103517356855681761295),(1016,126455515504777),(1018,1474739),(1020,1558304301049856026),(1022,16912908412),(1024,12618608837559453409302),(1028,139102986346675),(1031,91280799156778150899605518),(1032,1139547609419391129),(1033,1094503917571096746),(1036,8302030247994227081244),(1081,4722884429816101527578),(1097,12322934004626560786446),(1124,8855373999770321404044),(1125,4722911475605000618009),(1126,14832836817),(1127,1558304301049856059),(1128,1044962120432017583),(1130,576522881690370096),(1131,1044962122311344342),(1132,139104933011636),(1133,1094503917638443206),(1134,119311441690777),(1135,12550832284),(1136,1121529913046376658),(1137,3383424),(1138,576527280542253112),(1139,1040455773099294854),(1140,3481959),(1141,4722884455657577693222),(1143,3547423),(1144,1058448728514674830),(1145,828762948495417479),(1146,1094478076094898346),(1147,3506304),(1148,9335169524304802873450),(1149,287236849089221411937397956634),(1150,127008761364660),(1151,11142315338119512449038),(1152,15503900852),(1153,1044962120431952007),(1154,1094477525801844870),(1155,950329897300746299),(1156,1135043461982617785),(1157,1062978716488294539),(1158,2842752),(1159,8634040080387332194393),(1161,1121523865665077401),(1163,8486466127797655748697),(1164,963850593868234838),(1166,3481935),(1167,1504258906229702730),(1168,3514703),(1169,576493741612023834),(1171,963886328935800966),(1173,3416379),(1174,173174826385422),(1175,1414224295265525786),(1178,1414199006430904349),(1179,3440768),(1180,139103322218696),(1181,1040432131049119914),(1182,3481903),(1183,623996742166607659126263726214),(1184,3449175),(1185,1540287703315832914),(1186,963870386218524806),(1187,576487143736918030),(1188,129207784259722),(1189,1053945679448522926),(1190,1040432131183337622),(1191,3416445),(1192,1121530462063755417),(1193,1117015865104793657),(1194,14315123807345938333762),(1195,1139543212648267957),(1196,8966176093294126874824),(1197,1121529912375050407),(1198,846779546229497995),(1199,16107044961),(1200,1058448728581857446),(1201,1062978718233223343),(1202,15839617204),(1204,9150404794861318774800),(1206,3416411),(1208,80273610948705),(1210,828762946549137542),(1212,102816485294234),(1214,576519582350270546),(1215,1040432130981970062),(1216,1134992872366907451),(1217,1558374119434092570),(1218,133046746112064),(1219,1558314196654506013),(1220,13208413754460270542886),(1221,109962371137673),(1222,8634085096041432768608),(1223,2170465435547780508135207559380998),(1224,123155772080155),(1225,576509136654090262),(1226,203417369329699),(1227,113643749955257344492838937),(1228,3481969),(1229,247615514018863101733507317766),(1230,3394610777814538043406),(1231,138554573168849),(1232,3449203),(1233,11585037196439035527179),(1234,183623811121199),(1235,133605830647955),(1236,1135039612953886896),(1237,1474657),(1238,13355960682153648021546),(1240,98967791911054),(1241,2028466291749516060052333485178886),(1242,1103484725190959258),(1243,1053908840372183095),(1244,13651153631026661179442),(1247,511845830827585578781057061702583154311216),(1249,806214706070511642),(1251,129207784136843),(1252,129207784038539),(1253,62871669594184056575180936),(1254,1693423836756484184),(1256,1121528813870317752),(1257,1139544862318485724),(1258,3481963),(1259,32644945066126123295170586),(1260,139104060407989),(1261,11585073225236054728730),(1262,3416427),(1263,117659958722583),(1264,132506722107501),(1265,1612416766616289350),(1266,1080959577744744497),(1267,126454038577217),(1268,14020088508102268911676),(1269,16617195854582279560451134473835200518),(1271,3449191),(1272,9187564043226314383574),(1273,8560262096448073392192),(1274,9150670557827942711496),(1276,136904298930380),(1277,1062942976655319104),(1278,9298280542513307254996),(1279,113643749955257344492765209),(1281,9187577558973267247304),(1282,1914089222441615402),(1283,73450139590326567721648266),(1284,32040297801453765893636102),(1285,1135043461982617789),(1286,76473708765688922161774772),(1287,132506252378321),(1288,1094477526070509718),(1289,1094477526070542490),(1290,34760011924705551143452694),(1291,119311374540934),(1292,7896048723000072126550),(1293,576491542320398358),(1294,133605831188693),(1295,576529479565672540),(1296,1094498968359362743),(1297,1139543212648317132),(1298,12618090910408166268950),(1299,563016481593032760),(1300,139100906021018),(1301,9298280542513307295960),(1302,563003285842837578),(1303,8633918497494601515146),(1304,127007620407462),(1305,1099011915513651410),(1306,9298244509318241820880),(1307,563012083009781840),(1308,1116992773347082297),(1309,13356005721448725102666),(1310,9298244509318241714317),(1311,3473536),(1312,2007219),(1314,132505110650929),(1315,1558304301117038621),(1316,76171514204273961841959128),(1318,134702725243050),(1320,12765709902292852490266),(1321,12766281934764289785882),(1322,576527279736946744),(1323,12618090910408166268998),(1324,9187573055923462873301),(1325,9187577559523492823249),(1326,2744448),(1327,70373710807054),(1329,9298280542513911234761),(1331,1044962122311319752),(1332,136355549028477),(1333,1753185),(1334,1558296054712647739),(1335,563016481593065532),(1336,8966176068551893532811),(1337,576529479565672508),(1338,157231907782663),(1339,576517383058546710),(1340,576509136654090295),(1342,1558304301117038618),(1343,576493191252230170),(1344,76473708765686172778922184),(1345,1121529913046130869),(1346,968374537145409671),(1348,8117337594290481823883),(1350,1035929081647349934),(1351,123709823778905),(1352,15705309290),(1353,9150666051479267770566),(1354,794714),(1355,1396163716999209010),(1356,1414180314800414762),(1357,2535600816102142132265419658395682),(1358,8929070911221921120426),(1359,1094498968627724434),(1360,12483518599),(1361,1558296054712582203),(1362,101167351906343),(1364,133605831123122),(1365,8458366497383761163934009743867930),(1366,34760602292582301121052759),(1367,576524531696156754),(1368,15089733922307694616582),(1369,123617277192009961460531234),(1370,70374113493006),(1371,36574249208860685067567129),(1372,2028456387322249135360833805762570),(1374,1558314197728321565),(1376,1072109273214080733941170888747),(1377,2028466291749516060051783729364998),(1378,1085464821270691856),(1379,940873120095320660024565923891),(1380,4722884447410435317786),(1381,1135039063265132748),(1382,10201071645),(1383,13208918158718316372055),(1384,62128917282904),(1385,1878051077896093722),(1386,792729753094414482),(1387,1932092624492707862),(1389,103366642786331),(1390,14942272563556993163270),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1394,562985691509047338),(1395,7627077366491404415415201427030088),(1396,123709890822301),(1397,8117490716677812420753),(1398,1139540460714762389),(1399,183623811153947),(1400,247615514018863101733507391494),(1401,12215287862),(1402,842272647530389658),(1403,4722929499351238410332),(1404,114852675792886373922201692),(1405,128653330300993),(1406,132505110683753),(1409,76171477315286115515269330),(1411,12619077197077225750535),(1412,1094504467595583690),(1413,1139544311555596466),(1414,183624683593798),(1415,133605831155925),(1417,1630361895557636173),(1418,127008761258150),(1419,2028448957264014187361744988528646),(1420,1062978719844114635),(1421,1094504467595583709),(1423,9298276039463032750258),(1425,65289373785565913263767686),(1426,96718677800186443045756969),(1427,1058449279075868826),(1428,842273747780214938),(1429,76171477315285565692346578),(1430,127008760782983),(1431,119311374639250),(1433,9187573055923462799541),(1434,8633913992245169733770),(1435,9187564045425740357849),(1436,1085463728604979342),(1437,1630361895557619754),(1438,73146875099735434166681735),(1439,76171292834334579537576138),(1441,16912449633),(1442,103366643761299),(1443,66498447057536491931697290),(1445,96218677100583),(1446,918844285683703957),(1447,623997044361407791259610415304),(1448,98416425255046),(1449,8966135548799832473746),(1450,1040432681274695830),(1452,8523413684433464967302),(1453,8670987639222433071242),(1454,1040450824424702118),(1455,1099011913835569335),(1456,576487143736950822),(1457,6789217056979600720008),(1459,15034138710),(1460,16913195132),(1461,1121528813870399654),(1462,11585118260682304167978),(1463,8264983604474263158880),(1464,1121528814205796553),(1466,1504258906229702670),(1468,4722830383871055749134),(1469,1540279456911474743),(1470,1835152),(1473,1135039063265132714),(1474,1053944579198673062),(1475,16241819762),(1476,12081037487),(1477,846779546095444138),(1479,1474624),(1480,842272098110234688),(1481,824256600088977543),(1482,9298276039463032791218),(1483,7181262912),(1484,1040455773099180166),(1485,1094503917571063974),(1486,126458199072832),(1487,1094503917638443174),(1488,102816753819818),(1491,121510397894802),(1493,1085495068646342832),(1495,1504261105521393734),(1496,1504261105521393678),(1497,183631797108750),(1500,247615514129579596624601300998),(1501,123709286932626),(1502,1058470169796796554),(1503,138553297805468),(1504,1040455770549117063),(1505,123709286916241),(1506,96768768532615),(1509,96768768458791),(1510,7969898747490334834833),(1511,9298244509318174744777),(1513,576519582283071502),(1514,1139544862318485692),(1517,1139544860908757149),(1520,963886882651439303),(1521,76171477315281164491440278),(1523,139104060145757),(1524,9150548930945954291766),(1525,136355549880529),(1527,1612345848116207654),(1528,131955691233424),(1529,1135035757280059467),(1530,1103483076057931942),(1532,96768768655499),(1533,8929061902373466046630),(1534,9335043396579684941968),(1535,6936818041062713122950),(1537,157233317101590),(1538,109961297395849),(1539,7969822201690302128264),(1540,9187397382547679944840),(1541,9150634525729301405844),(1542,224308023345251),(1543,14027415690),(1544,1135033558256771143),(1546,101167351849095),(1548,133602945163328),(1550,1117024664487215270),(1551,1040432130981437511),(1553,1062978719843827886),(1554,6863017558368784269427),(1556,9150639029324163661929),(1557,810744149724708998),(1562,13651113095330339184727),(1563,1000293334364073782189368819741),(1564,1859764),(1565,12550856883),(1567,9150404784419448447030),(1568,9150675031733708955702),(1570,12618090910408166268953),(1571,113643749955257346237980728),(1572,1058449279075877039),(1573,1932092074401251350),(1574,102816619511962),(1575,1094477526137757831),(1577,842274297670328455),(1581,828762948696760467),(1583,1040432681274720431),(1584,601692661014597148005957599258),(1585,1612345298024849446),(1586,4192710258614144095408718211193115768867061794),(1587,8523413693229625106566),(1588,11437499272096421175318),(1589,124807120625834),(1590,136904432885943),(1591,1139513522210095258),(1594,12080840728),(1595,576524531696025650),(1596,828762948898177171),(1597,10469466139),(1600,1035891143395270746),(1602,1085491220020134100),(1603,96768767647783),(1604,117659959230487),(1605,15033860192),(1607,100953939833753197487767566),(1608,28455182449),(1609,183623408468015),(1610,1504258906229653551),(1611,1396163716999208998),(1613,166029477404710),(1614,534854781291855221996496420998),(1615,138554573168781),(1618,1044962122311319761),(1619,846779546430816403),(1620,134702725259445),(1622,62481180045575623294736281731837919280),(1627,1058470169058599051),(1628,824255500577259655),(1629,576510784109502506),(1632,1121530462734844057),(1634,72846451650961772264423600),(1635,1085497267669303441),(1637,123159664312385),(1640,1013430876934668433),(1641,76473745672679621185970321),(1645,8276139231400080858977336694308914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e41a5c9d9171d 0xdb409484bf051a 0x32540348ac4851b 0x147429e8375035e) (w 0x13a426488570aba 0x109c36a891d11d2 0xf9442a8b9d09aa 0x37c28b89f90b42)) (q (w 0x12cc426828d0172 0x12fc2218501109e 0x1eca0d7c1290986 0x1e4c5c7830f02da) (w 0x7242f584730c2a 0x4a425f81af0142 0xa3613e8614835f 0x2e3c1b6c5cd0bea))) (q (q (w 0x72405081af0817 0x2e3c408832e8833 0x6bc09484190946 0x17d220cc1c90142) (w 0x1eca23ac5cd05e6 0xa0c57644a5894a 0x2e3c179832f023e 0xd2c251893906e2)) (q (w 0x216a275c1af0252 0x1b843ab88e902d2 0x291c42a8b9d09a6 0x24e430487b30a32) (w 0x12cc24384a30936 0x215c2808129109e 0x5a620c84eb0ab6 0x13ac0b485770641)))) (q (q (q (w 0x2e3a0b4c1af0832 0x4cc41a8121136a 0x1cb45c74321909e 0x20d419085f509d7) (w 0x213c0d781210266 0x2f2a190c1690172 0x1dbc40184ed045e 0x19c034807511d2)) (q (w 0x1404216815f0daa 0x213c42680df07ca 0x2e428b8b9d10aa 0x4a4259841902d2) (w 0xa4406685d482bf 0x167c3c985f50232 0xc840af80d701b6 0x161c0d784b3109a))) (q (q (w 0x5a405c841901be 0x2a9440e41af8252 0x35c074859f09da 0x494370815f11d2) (w 0x2e740d787b3130e 0x37c28b83e510aa 0x10640b4885f0172 0x213c259884d0a02)) (q (w 0x167c0d6415f8252 0x11cc4f985f70b22 0x25044d0816d0f26 0x12541f284810dbe) (w 0x217c0e480b901be 0x4a442784b3109a 0x11cc197416982be 0x1c942f841ad8252))))) (q (q (q (q (w 0x1ecc0b4815f035a 0x15fc260834a835b 0x1a1a0d7c15f0252 0x207442d883501d2) (w 0x73416087571742 0x14bc2998793098e 0x120c37089d502da 0xa0430a84870936)) (q (w 0x215c5c7837b04fa 0x2840d785470ab6 0x12cc42682a9035a 0x1ecc0b48129109e) (w 0x200c5aa881c82db 0x1d406b80e910aa 0x216c1dc8a150992 0x14bc263875704c6))) (q (q (w 0x120c370891d13aa 0x2134243849b0c12 0x151c0b6815f0966 0x6bc2ad885706f6) (w 0x4a442787b302d2 0x10b43688982835b 0x68c42d83e50523 0x200c3818c5f09a6)) (q (w 0xbb4185883513ae 0x151c0af84b3109a 0x213c2ad885706f6 0x5b415180d70252) (w 0x6bc5c781ad1012 0xa42190c7b302d2 0x216c26b83e504c6 0xc8430a85c70523)))) (q (q (q (w 0x12cc42682a301ae 0x5b40af8129109e 0x2e3c0d688090ab6 0xc863d98169035e) (w 0x213c25982911099 0x14ba148c15f0252 0xf7426389830e2e 0xa442e385a51616)) (q (w 0x2024190881d01d2 0x215c5c7837b035a 0x21340d785470ab6 0x5a4094884f0966) (w 0x11cc56641698f66 0x5b40b480a10bee 0x5a60af81290f66 0x2e3a0b6c7250be5))) (q (q (w 0x128c2f7861504fa 0x128c0af816d0816 0x20720b6c1690252 0xa4406b80e90546) (w 0x202430a85c70502 0x6bc2ad8b8f061e 0x2134251816d0142 0x2860b481290966)) (q (w 0xa141438a3d02c1 0x12fc2618b370d96 0x2e3a0b6c5f70be6 0xa4459b85f10502) (w 0x37c2c3816d0b3e 0x5a405081c90172 0x57c09484b3109a 0x161c275816c8143)))))) (q (q (q (q (q (w 0x57c0e480b901be 0x1ecc09988350242 0x4a442780a1024a 0xba44da87cc82bf) (w 0x57c25182730c2a 0x4cc09288350f66 0x4a442780a10242 0x28431582e08143)) (q (w 0x172c4fc8c8482bf 0x189c0af85610e12 0x128c30a86170142 0x5dc3d041698252) (w 0x5c2bc8b8882db 0x27e41bd89d70be2 0x4cc38485470e16 0x1bc430887d5068e))) (q (q (w 0x284313815f13a6 0x17b414941ad8252 0x283c47d857f15e6 0x172c1a382730266) (w 0x16a417684a30146 0x57c0d687090c16 0x5a4176830d0116 0x128c05086270966)) (q (w 0x235c26240a38252 0x1c5426488b10a32 0xdec19b83e509ae 0x1c844618a0f0a4e) (w 0x21fc47c88bf111e 0x16a42e685c70ba2 0x276418785470c2a 0x4a425984a30146)))) (q (q (q (w 0x28e050862b0c4e 0x189c0afc1710f8d 0x6b60b880a082d3 0x27640d7c8df0621) (w 0x12fc23a81ae8393 0x2ab43df41af8392 0xdb413e84430e3a 0x183c305823f0f82)) (q (w 0x1edc0d785470ab6 0xe4c25981ad0f72 0x4a405080a302d2 0x13045b88938835b) (w 0x182422e41af8c2e 0x5c411f41c9897e 0xa460b486150b9a 0xa42190c1710f7d))) (q (q (w 0x6b40b481af0392 0x5a605180a10252 0x5a40d6c1710f85 0x28e050862b0146) (w 0x28431081710f91 0xf6417b41698146 0x1314310862b1182 0x37c2c38a6315d2)) (q (w 0x28c05c862b1182 0x5a405086210252 0x5a60bb87a681bf 0x28c05c80df08e6) (w 0x28609480a10c42 0x28e00680091855 0x2e62fa827d0f99 0xb7a06fcba11539))))) (q (q (q (q (w 0x2c5a34129846e 0x7261408bf4835f 0x2162148c73d1471 0x2dc3ec42df82ee) (w 0x102e1fd841c8697 0x120220cc51714cd 0xf94216445d87ca 0x14f41cc875288eb)) (q (w 0x146611b8a9689d7 0xd841a7802b11e1 0xcfc274436189ee 0x13de076840e867f) (w 0x2d7a2cfcae90989 0x113c22b45a19212 0xbee24a82fa88af 0x25242cc81a30019))) (q (q (w 0xb922ccc1e509a2 0x196453645bd861a 0xf9436b86b1144a 0x96c62d8a068bd7) (w 0x17ce0cf81268bdf 0x24840b584250771 0x189e25184108c1f 0xe12315c9a7153d)) (q (w 0x14441da462d8142 0x12140f089ea8a23 0xcec4b684930922 0x1d9c1c2897d0686) (w 0x9dc2d241e186f6 0x13645574659850a 0x63c29a468789be 0xc940f046978316)))) (q (q (q (w 0x1a5c1f287670d0e 0x7861bd838513ba 0x10b2343cc03002d 0x121434bc16b0762) (w 0x1e401a809c8d33 0x246450c8ca68d37 0x1f34117820f0d36 0x2134085822f1716)) (q (w 0x1b4618487dc8d97 0x1b2c42681710f6e 0x1b2c1ec8b668d97 0x5dc42646cb8116) (w 0x1b2e36587950dab 0x87c04f814f0ddd 0x9d450c894b006a 0xf643ee872d04fa))) (q (q (w 0x1e5404586cb0076 0x42e426810b0daa 0x1f7236fc1711099 0x17c04d805315ea) (w 0xdc57486ee80a7 0x1b8604d809d0756 0x1b8450c805300f9 0xeac28340538076)) (q (w 0xd4013809f023a 0xf642c186e100a6 0x42c36f87b70076 0x22c36586d50f2a) (w 0x58425f811680a7 0x42e01a8085004e 0x1bbc603814f0e59 0x2641d5c0610a0e))))))) (q (q (q (q (q (q (w 0x33418480350216 0x55c04783aa8217 0x1e54066810b1432 0x1f74184884d02ee) (w 0x332c1ec808b00a6 0x1b7c3db4053909a 0x20c08b405380a6 0x28fa041cbff02ae)) (q (w 0x1b44041408f940a 0x20e36f87b70116 0x42e25f8aeb0a0d 0x2464062808300f9) (w 0x1b7c3db81770f2a 0x1284575407d909a 0x1b2e36881568107 0x55401b8bff022d))) (q (q (w 0x3243ee46d195d2 0x22c36586d10193 0x1e5448c80c50216 0x1b7c3db884d02ee) (w 0xdc38981168da3 0x22c0648ae902aa 0x1e5448c80c50216 0x213436f87b702ee)) (q (w 0x56426088c88193 0x42c03e86d10192 0x1b7c3db8919018a 0x21340bb879500a6) (w 0x1edc02f86ca80fb 0x1f72062c08b0dbe 0x1edc03e80c5019a 0x21340bb87950dbe)))) (q (q (q (w 0x20845bc887680fb 0x3163748c1509fa 0x26404f80790465 0x1f401a80530193) (w 0x5dc3ca80cf1786 0x55636f87b7109a 0x55403081530ddd 0x1b7c3db80cf1786)) (q (w 0x55642681770f2a 0x42c08f872d0fb9 0x1e5403e803502aa 0x1edc426808b02ee) (w 0xc240b0407d8dbe 0x5c5e289b10126 0x35c01680270182 0x48405084c3022e))) (q (q (w 0x21340bb8795006a 0x1b7c3db807d1432 0x18406440938116 0xd402980930dde) (w 0x286442681770f2a 0x22c36f87b700fa 0x45c01380988127 0x24c40c84c1029e)) (q (w 0x21340bb8795006a 0x1b7c3db807d1432 0x31440340938116 0xa410c84730222) (w 0x131403380790056 0x5345e18099013e 0xd404980cf0296 0x1f450c81770f2a))))) (q (q (q (q (w 0x213404580a100a6 0x213466586df0f6e 0x14e3e682e88057 0xac3b9817b1099) (w 0x1f605088f68057 0x22e2f8863f0bed 0x24e2a4861d14e5 0x9540d1862b05cd)) (q (w 0x31605088e28183 0xdec59d858f0909 0x9545d385a48193 0xdec0474111848a) (w 0xb940f284d2811f 0x536114881c8297 0x1fe20a7c9851305 0x1b0c42a415587ca))) (q (q (w 0xf0c1df86b282b3 0x91617a868c8453 0xa8a315c4e9115d 0x18fe61d82e104fa) (w 0x1a363e1817110b1 0x5ce31f81b302e5 0x1b2e09d813d0de9 0x257438282c10fb5)) (q (w 0x1b2c31f8c3b05c2 0x21620b9c1b302e6 0x1dc31fc77f02f6 0x5cc0f182170da3) (w 0x1e40bd877e8dab 0x96437a824d1362 0x9360b988590daa 0x1e8212ccb2d12fd)))) (q (q (q (w 0xb0417042df85be 0x5cc12682a68dab 0x93636a82de82e7 0x2fe410b80770469) (w 0x1b7e12682a08dab 0x1b7c0d986cb0d19 0x1b4418a46cb85d6 0x5cc365829f042e)) (q (w 0x1bd407682de862b 0x2d4407882de8d97 0x5cc12681e30542 0x6cc365424d862a) (w 0xc540b981e3049a 0x9360f0888a82e7 0x215a18ac72f0c59 0x10aa365c7c102e2))) (q (q (w 0x251a368ca5713be 0xd644d946df833e 0x295453c8b7b034e 0x1ec415a80950f5e) (w 0x67c47b86d702e2 0x24dc39f89cd0312 0x5ac074881c834f 0x1ecc41a8125056a)) (q (w 0x5c40d387c68dc3 0x23fc0cf81d90dc2 0x19e44778207040a 0x21720d3c0a10c32) (w 0x69c365415f82be 0x210a0d3c4110056 0x29fa0ecc88b0266 0x5dc3b046e18482)))))) (q (q (q (q (q (w 0x24d4091892c8de3 0x180c20485b88247 0x238c3a482f5048a 0x22dc0eb8b608b73) (w 0xe4c46146f5908a 0xe4e30e861b117a 0x2a0218ec0f10639 0xd1a30ec46b08e2)) (q (w 0x233409b47038582 0xf9418a8594826f 0x16562aa8718862b 0x2252382c99f09d5) (w 0x5dc3cf470f931a 0x1c5e1a084748e2b 0x217a027c39f009d 0x1c04426439f82ee))) (q (q (w 0x1a9238cc85b0e03 0x141403e43998732 0x1a9625985088a0b 0x13fa38ec20f060d) (w 0x217a392cb99087e 0x215239ac8c10442 0x28743ab473d875a 0x1d16128871e8e87)) (q (w 0x215a094c1cd0251 0x15bc39a82210a92 0x1daa3a5c0a10aea 0x1cb43e6474f80d2) (w 0x1d7e16289128ebb 0xd561aa83590add 0x28421c9c3931189 0xf423b4c031005e)))) (q (q (q (w 0x1d7450943d18052 0x23d438981928ebb 0x96c3ae82a28327 0x1d7661d82a08e27) (w 0x12923b9c2210459 0xcd40fa44a58ec6 0x1d0e01f874283eb 0x156209ac3350269)) (q (w 0x15c0c945598582 0x64e0c5866680af 0x1b4230ec4730c39 0x188c6564667883e) (w 0x1eb60f282128da3 0x2bda247c623091d 0x1884122461b8c36 0x12ae05084aa848b))) (q (q (w 0x602000c1330001 0x237408b418181d2 0x139c59d462180c2 0x1446288853e89cf) (w 0xa9a29fc44f091d 0x11b400487f501f6 0x86436f40fb801e 0x1b7e00682b28c47)) (q (w 0x75c00084e70411 0x5ac21284848003 0x441b87b1024a 0x61bd83b906f6) (w 0x14420ebca5d1125 0x16460744e794ba 0x1f449085108fb7 0x1d428847dd80ea))))) (q (q (q (q (w 0x1f44908b748ff3 0x201e40487f4900b 0xcba405c7cd0739 0x1004529480d82b6) (w 0x50402581609023 0xc4c0ad404b828a 0x1e4415d88468283 0x2066025880c902f)) (q (w 0x2086003800b00f5 0x23a41bcbf31121 0x80c441889705aa 0x29f41bd8aee8407) (w 0xf743fa85a685ab 0x1ff41a3837b145a 0x1b7c2598c8b0e16 0x2d4c312890690cf))) (q (q (w 0xd1c64587d50e12 0x16fc259870b001e 0xa4a038c86700e2 0xc7415345bf859a) (w 0x11b43fa800d0b7e 0x219c1e38071083e 0xf1e0ae830680e3 0x288a038c6df00e1)) (q (w 0x16f446f45bf9016 0x219c03887f50f9a 0x104e20985d680e3 0x1c22dec37b0a5d) (w 0x14e425640719872 0xd431044ad8b06 0xfc18484bd02c2 0x1c406684b30076)))) (q (q (q (w 0x45421a811e897b 0x10bc21d811c886b 0x10d414382790b4a 0x3bc061442f80e2) (w 0x9401082148187 0x1ec418088488043 0x171c5ed40259302 0x12e025815a8603)) (q (w 0x95413c827704ae 0x10d601f83bd00e2 0xa040308751085d 0x19642d281610b92) (w 0x14240668b7d086a 0xfc03883bd0966 0x12f413e804a885f 0x10bc21d83f703fe))) (q (q (w 0xef45be8509019a 0x1c6038803f0966 0x15120ffc26f186d 0x2c6429e442f8f9a) (w 0x8dc4a64435898a 0x161c26384d50b2e 0x156447989748877 0x3a441444bd8582)) (q (w 0x18962e185428c43 0x18821f1c50107c5 0x1c2621484270682 0x215236ac1e70da9) (w 0x23a3a8c0a114ee 0xe5424b47d5839a 0x219e2d484a6872b 0x151243fc2c51981)))))))) (q (q (q (q (q (q (q (w 0x1d433b4893839a 0x28456442238446 0x22660508a3e8cef 0x4fa44ec4b30055) (w 0x37408f86ff018e 0x47413f8116827f 0x128c0248064917f 0x28a402948c9893e)) (q (w 0x49409987b10e5a 0x16943e240538242 0x120430483dd07ca 0x19343e0896d0a82) (w 0x26740b5837506f6 0x22fc11f4609890e 0x1ec41068608919b 0x25142ad82e70466))) (q (q (w 0x8fc16082f304ea 0x19344b68a7d0f82 0x233406b802702d6 0x1edc3d9832305da) (w 0x19c15480a1090e 0x22fa179c0530432 0x19c05084bf0226 0x18260b88b8e8227)) (q (w 0x27c02982f30226 0x130425184b31192 0x3143518627097e 0x354160810080a7) (w 0x194002800b001a 0x128c25980530132 0x12fc260849f0936 0x8cc62f84d480a7)))) (q (q (q (w 0x11d2089c55b0a8a 0xce447b86f50dae 0x8bc2bc801706e6 0xa840cf81130ac6) (w 0x864002804d0202 0x26404e8065009e 0x13601580d70142 0xa8404f8623002d)) (q (w 0x66c080804900ee 0x16940268067004e 0x31c09f861307f2 0x37414182870dfe) (w 0x12cc029811f023a 0x130424f849b0946 0x24e431380a1097e 0x24e2026c4a3094a))) (q (q (w 0x13425184a5006e 0x13e63d854c809b 0x136251804d065d 0x8fa029c1710f61) (w 0x2f0c2f540658c12 0x104425281710f8a 0x1c7c0b887ae818f 0x23dc06380d701d2)) (q (w 0x31e259802b0142 0x2a04262836b023d 0xa04063814f0c3a 0x20242e682870ba2) (w 0x23dc358804f00ca 0xcbc30a81b10142 0x19602684b30056 0x1ee43e2867d0f81))))) (q (q (q (q (w 0x37647b86b102e2 0xa0c2ac840b018d 0xdd42a083110c16 0xf9443984850f5e) (w 0x5c43dc87c50c3a 0x73447b86b101ba 0x14c34a82371246 0x194176804d065e)) (q (w 0x13c05084b30056 0x31e23989d080a7 0x376050890d029d 0xc4414185590815) (w 0x12145e189fb0c16 0x1ac40e684c5103a 0x23dc65d88730ede 0xf9406e861d02de))) (q (q (w 0x213c3d9883510b6 0x13403282ed00a6 0x13c05084b30056 0xdb442e4053865e) (w 0xc4426385070d86 0x15142af8855173a 0x12cc1ba89fb1026 0x213c029832f009a)) (q (w 0xf7432c831080cb 0x27bc03284850227 0x23dc49b81cd0d62 0x213c41a88591976) (w 0xbb4029804f0142 0x4fe320860e80cb 0x53e44381f3111d 0x1f3c4cd844b1061)))) (q (q (q (w 0x39c07182a3104e 0x10b420280d701d2 0xd04190416f884e 0x1b5c24286c702de) (w 0x222a0d8c8f70d62 0x24dc4f781b1029e 0x68c66084c709a2 0x13440485c704fa)) (q (w 0xc4402784b30056 0xcbc05080650226 0x88442b406580a6 0x1044074822d0002) (w 0x27540b582070412 0x248435886790c86 0x23dc30c8a3f0c82 0x1d402780a10056))) (q (q (w 0xa9c000882a8227 0x5ac20880d701d2 0x19e432189d5033e 0x44c32089210d62) (w 0x1d447b8619147e 0x602780a10056 0x44e0b581710d09 0xc8c0d1c1710129)) (q (w 0x44c03382130432 0x190435886a91306 0x7bc00b88f70c32 0x330400585590002) (w 0x196413e83dd07f2 0x13418888090b8e 0x13c05084b30056 0x4d41768587065e)))))) (q (q (q (q (q (w 0x12a2000c06500a6 0x1bba032c06700ea 0x12cc0d041139786 0x430a85c7026b) (w 0x1bba000c053009a 0x6c6252805387b2 0x4197804d0ac2 0x185c4ec83108003)) (q (w 0x2072000c04d0002 0xa1c025815b18b6 0x2e3c18786150502 0x40268177100e) (w 0x12c05b815a845b 0x185414082870546 0x1e3c63a8807061e 0x8b6000804d045a))) (q (q (w 0x682179c4cb155d 0x5dc3d243018602 0xc02190c85d0623 0xc062598001009a) (w 0xdb63d1817710b5 0x102e0508a1b0482 0xac11686b50eb6 0x102a23ac3010966)) (q (w 0x126e01586b50552 0x213a24fc2af0f45 0xdb2157c797055e 0x102c39782af01b2) (w 0xac2d486b50c5a 0x366180822d0966 0xabc38c8a25093d 0x110c47b840b0dae)))) (q (q (q (w 0x28406c849b0bea 0x8b435a830108ea 0x20d206cc4b30056 0x36606c879102ee) (w 0x174c067800f0095 0x2ff40308112845b 0x406c804d02c2 0x36409a822c855f)) (q (w 0x8b602686150002 0x2840eb817b10a9 0x5ec3b541d780d2 0x29c4274301903a) (w 0x6f60de8834814f 0x2e1c09981550e15 0x25b41a386df04e6 0x4d4000822d0c5a))) (q (q (w 0xfea0aac4b30056 0x33c08b841d0176 0x18542e882ae845b 0x364026830f019a) (w 0x1b7c2b142af8002 0x2e640eb440b8746 0x11b400482e10022 0x184466986df09ae)) (q (w 0x55423984c50816 0xac06c804d055e 0xe411640118966 0xf641e980090b96) (w 0x13142598011141e 0x134157815508e6 0x55446c800101b2 0xf940c04001855e))))) (q (q (q (q (w 0x1f3413982e48023 0x36616788df100e 0x556000804d0cca 0x606000804d01b1) (w 0x307415081850955 0x1e82093c127033e 0x49c42c81770226 0x186400b86790b2a)) (q (w 0x7340f285390142 0x185417282810ba2 0x2764404830b0abe 0x554000804d0302) (w 0x222c04788b48227 0xd040b78484824f 0x22dc4568ac907ca 0x18b44b6808f10f2))) (q (q (w 0x5be05088f70dae 0x22340a78c811111 0x49c0b7818190e2 0x31bc292812114ce) (w 0x29344048331039a 0x28342a385630502 0x27bc26b86170c2a 0x362093c0a1126e)) (q (w 0x4093816f8616 0x1340aa81130966 0x29c047877c8227 0x14c01580dd02f6) (w 0xb9c1728121039a 0x185c2a387210002 0x55408980a1009a 0x37602688070966)))) (q (q (q (w 0x18540008a4d01b1 0x265c3cb4127809a 0x284438884f111e 0x243c622879e830b) (w 0x8b645c8879116e 0x185c2a387d5024d 0x238c39d8185045a 0x37402686150b52)) (q (w 0x55405088f70dae 0x6c419740dd8966 0x3740d8c30d024f 0x13408987210002) (w 0x6c430b40dd82aa 0x44c39080dd0ab6 0x3760aa8001009a 0x69a089c769069d))) (q (q (w 0x1eac5ce41558552 0x16f457d41a78672 0x5ba0d8ca3f13aa 0x2b4a0b7c001009a) (w 0xdec316807d027e 0x171c06c422d80ea 0x13406e816f0c2a 0x39444340018002)) (q (w 0x136447888910e2 0xf945648adb18ed 0x22d40f0887a81b3 0x1cd411088bd1116) (w 0xb1424440dd8142 0x5be140828c81cb 0x1f62139c58714c5 0x14da146c0ef01e6))))))) (q (q (q (q (q (q (w 0x1b8c51142af8142 0xeec46a42e18ab6 0x2842d7430b898a 0x102e28088590ede) (w 0x215440e83c90445 0x1daa111c76f10b2 0xf260bd877b16f2 0xac07880750446)) (q (w 0xdc428d84b3023a 0x88e5be85550142 0x11cc2808ae90615 0xb1403a83c88617) (w 0xc2c28d82230816 0x2df425280a108e6 0x342111c63f0aaa 0xd409740d1891a))) (q (q (w 0xa0e141815c825f 0x22ca185c0f102e9 0xdc629986450a92 0x22144538c3510e9) (w 0xa9a1e4c4df09b2 0x1c59e440b9876 0x126e1608b6288eb 0x2a7c05f80bb0e25)) (q (w 0x237a24fc25b1442 0x1c42f7813b0502 0x5c437b44a38016 0x2c9463244a98fb2) (w 0x2c4c24b44ab8c06 0x1f042638af908ee 0x14043df8b9f09f6 0x1794623844b088a)))) (q (q (q (w 0x1cfc3da87bd11ca 0x1f2c4df44d9926e 0x112c2ed80ff0d66 0x16d42d283dd16f6) (w 0x67c26c85a90b6e 0x1a3c39f89410532 0x186449b894f0d52 0x1ef43d980a10c5a)) (q (w 0x8dc07487b50f52 0x266431689dd152e 0x28430c868f147e 0x295457e81b081ff) (w 0x3fc3df87c309a2 0x28407482b114ee 0xb0411f41b1898e 0x1ca40d887af082a))) (q (q (w 0x11cc5978bc302be 0x1c0bf844308d6 0x104400083ff083e 0x5c4183832f0ec6) (w 0x239420286008363 0xc8c55986b30b6a 0x143447187490d46 0x105647187230ae2)) (q (w 0x25615482b50129 0x18ea15ac0f108e9 0x9be301857304de 0x2a5a26cc4930d65) (w 0x30e45b545338562 0x16c4179453788da 0xdec31b899b0df2 0x94454f42f386fa))))) (q (q (q (q (w 0x63c59d87ea8a9b 0x1cdc2dc455b8316 0x2b943e5858b0abf 0x27542a48b6d0a62) (w 0x24c30c86431922 0x1f2c2af456185ea 0x1a540b182968abf 0x186434782ab0472)) (q (w 0x16342b8423985ea 0x14c457285610b16 0x32444ea899916da 0x24c20486190c86) (w 0x1524122839105ea 0xa5c1ae81d2852f 0x17142b882ad0722 0x1aa46488999099e))) (q (q (w 0xbd404984090c32 0xeca0e9c549048a 0x10aa14bc9210a5a 0xfb431b83b7002a) (w 0x165c51d84790156 0x1acc1ac835f052e 0x2484454886d0fee 0x32444ea88f70dae)) (q (w 0x15a453483850e5e 0x91417a80930812 0x1b3442381db0a92 0x2c4c26484da802b) (w 0x27542b68015065a 0x157c3e582451922 0x211c2b48a690a92 0x89c3fb82250332)))) (q (q (q (w 0x8a451b40159152 0x157c12089db002a 0x1fdc0e985610f96 0x186432188a910da) (w 0x24c204856914d2 0x22e42a4824505ea 0x15a45348239108e 0xc3447a4015908e)) (q (w 0x2ec410c80648333 0x124453e41d38b8a 0x67437c869d15ba 0x21ac3f983430682) (w 0xf9c3f64225914e 0x8943b383b907be 0x7340e983bf0786 0x21f41bd808f08ee))) (q (q (w 0x229c43587f30966 0x23dc35889210a92 0x22f41c98a3f13aa 0xf7c4be4225918a) (w 0x17a446142298922 0x121c262844308e6 0x16142a385010c0e 0xc6c45e83d9198e)) (q (w 0x1cfc40a82190442 0x2841c2894f126e 0x5ec3c08001118a 0x30e211cc85b06da) (w 0xd441789490936 0x1bac54b88b701ae 0x4f411b822d02d6 0x203c1728b450242)))))) (q (q (q (q (q (w 0x8141768845039a 0x1e0411c8323099e 0x5c40bd80750f8a 0x12cc44688c510fa) (w 0xdb442d88150002 0x24dc31e88f70c82 0x238c3518a3f127a 0x19ec27e42398142)) (q (w 0x1c6a14bc5010bc2 0x15c41e184590922 0x2e0c26a829711aa 0xac441782a501ae) (w 0x229c43587f3056e 0x266447b86d710b6 0x238c3518385129e 0x8140e688c50552))) (q (q (w 0x1d410381c3033e 0x28451f893d102a 0x29446a41c3917a 0x17dc2d485010c0a) (w 0x70c46184731982 0x253c45e8225116e 0xc6415480a1070a 0x223442d8239063e)) (q (w 0x21f400088c506da 0x298c2cf40a58966 0x92c42241c388e6 0x3c45a8816b0266) (w 0x20bc15082a501ae 0xf640e188c30562 0x81c0e6819f014a 0x1d43e28781040a)))) (q (q (q (w 0x4446817102f6 0xdb442d8815063e 0x28fc49e88f70c82 0x60c11c82a90142) (w 0x178438640a590b6 0xa220c1c1cb06be 0x79452641c3858e 0x1acc1c485648473)) (q (w 0xd0c19d85830c72 0x8a41dc83d9045e 0x1fcc45b837b044a 0x231405288a710d6) (w 0x2474259887d111a 0x89600080a1147e 0x2114112864f164d 0x4cc096813102ca))) (q (q (w 0x1f1444680a50242 0x2960bd878102e2 0x33c4b285cf0839 0x13141ec8bc3133e) (w 0x110c2258ae91186 0x22dc4d9899306a6 0x1041bb83b100e6 0x120c0b58a7d07ba)) (q (w 0x1f143c080a50902 0x5dc0b8817b0f46 0x21f444688a70fe6 0x19041c2896d0966) (w 0x89600080a111ee 0x10b41ad84790765 0x124c359833b1326 0x18e442d82250922))))) (q (q (q (q (w 0x1fcc0b3807300de 0x223446288a710d6 0x24dc4a084b310fa 0x40508a3f123a) (w 0x1c7c17a89c2844b 0x23142078b87108a 0x20bc42d80010142 0x35c06d80e90f46)) (q (w 0x12cc43e822502d6 0x89605088f70c82 0x8a61f380e30d31 0x12cc43e888d044a) (w 0xe144b689371282 0x89605088f70c82 0x29611280a510b5 0x29605284491135))) (q (q (w 0x2e3a112c5171351 0x92e61d8c5f1742 0x92a144cc6b18bd 0x1441a5424b83ca) (w 0x234421f866880a3 0x8d45c785790582 0x6d4108894d0a82 0x25fc02a807718be)) (q (w 0x55c19740558fb2 0x2e3c337807b010a 0x15400580ed015e 0x6d44bf821100a2) (w 0x121c4064055929a 0x1e4c4278133156e 0x217451980a5109a 0x1f3416182810cde)))) (q (q (q (w 0x2ec05b80ed015e 0x1540f382cb0fb2 0x25341258835036a 0x232c42e405598be) (w 0x1e4c426850118da 0x3c454284fd09fe 0x317c1548055005e 0x1560da80a1129a)) (q (w 0x1dba057c0a114a9 0x18d2108c22f0616 0x4ac2b882d903f6 0x186453f87230c86) (w 0xaf4108885911c6 0x13f40e68501015e 0x2f14017833d0432 0x1d1c3ec82670026))) (q (q (w 0x212c3eb80a104ca 0x8dc41a81b510a6 0x2fea057c24b00aa 0x92c0da824f059a) (w 0x2ba0fdc10300aa 0x6d40fd87470cd2 0x2be2ec81030496 0x7ee02a824f171d)) (q (w 0x15c416c85fd0b25 0x1c8c321872f19b6 0x238c30c83851562 0x73428084c714fe) (w 0xbc19e84fd09fe 0x1b5410c87d90026 0xb0c32882d310b2 0x7ec132874704ce))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c05080af10ba 0x149c0da84e11096 0x29402a8237106a 0x192c5c740af8496) (w 0x2bc221844f10ba 0x200a057c84d036a 0x55c3d941fb83f6 0x144024885f0246)) (q (w 0x1b544bf8bd500ce 0x9dc13c80d703ce 0x14541328747032a 0x8dc41a81b503f6) (w 0x2bc3c982b500aa 0x152024c8030496 0x1dc2ab40519832 0x1d1c60a8b5101ea))) (q (q (w 0x6d43fa824f04ea 0x25fc125805100aa 0x93c07c8746815f 0x6d405781e70f9a) (w 0x12402880550496 0xee2024c80300a2 0xce40248857172e 0x28fc48e88030e22)) (q (w 0x12426b80670142 0x6d421b864a80a3 0x200c02484d70e22 0x2e6407a817480ab) (w 0x15460e822f0ede 0x1f34002800b0e8e 0x6d40288215166a 0x30ec401804909ae)))) (q (q (q (w 0x66c337824880a3 0x155a02ac1e31722 0x2fe43e6822f0582 0xbc02a8c1d03de) (w 0x1c44028894d18be 0x200c0da804909ae 0x317c16187cc805f 0xbe017880300a2)) (q (w 0x12426b82590e49 0xbe40181b5005e 0x2d544a68275171d 0x10aa017c803005e) (w 0xfc40c4049983e 0x19bc54280f700ae 0x6d413f81d1129a 0x2e3c017825118be))) (q (q (w 0x1b5c024403f9006 0x213422788f714aa 0xb0c3c9885d007e 0x317c06b82a903a2) (w 0x2845c78251129a 0x24a01fc02f1006 0x29745d740498b56 0x156264847680a3)) (q (w 0x1e6202bcb9b0149 0x2a6c37e40af82fe 0x179425d84b908a2 0x1cec37685ab144e) (w 0x3de30f88e30e92 0xf943cb844f111d 0x29207cc42b085a 0x169c0524123972a))))) (q (q (q (q (w 0xf74263858f02eb 0x7461ee8ad6832b 0x76e0ed837f0a69 0x2920f7cb1f0149) (w 0x28453b41fb9552 0x22e45e9888e8423 0x1c405242498142 0x293405f841c8497)) (q (w 0x213a065c0cb12f2 0xc1c000885f05f6 0x2b1a127c0a10f66 0x238c34a86c70e92) (w 0x6c20842598142 0xe143a4892b12da 0x442f80a511c6 0x93c05087b3060e))) (q (q (w 0x93e59985368037 0x11cc162895b0eb9 0xf742c48b8e84cb 0x104409284950d8e) (w 0x6c000883507fe 0xa5e05083070f66 0x131424388670e85 0x131c0e681d30776)) (q (w 0x24742a48477011e 0x74e0508a3f13aa 0x134428086dd0f7d 0x11cc2a185f1098e) (w 0x5c34487ae8557 0x258c13287bf098e 0xe6c0128b1b086a 0x121c2588605074e)))) (q (q (q (w 0x16a42e08bc3098a 0x1d240e987c10556 0x104449b88e313de 0x5c40d6800107fe) (w 0x12941978473052e 0x12cc050802b060e 0x9c4e54265860e 0x8ae01a83350456)) (q (w 0x35425880270101 0x20601a84c10456 0x6b40d180ff0f5d 0x9940af806b02e2) (w 0x356183800107fe 0x29e41d9844b1771 0x214c40e8b9d130e 0xac06a87b30fae))) (q (q (w 0x28fc48e826502be 0x41ff838512da 0x68207fc0a1060e 0x104407f80f1117e) (w 0xcbc25280350026 0x6b40e987c081ff 0x2af442b41a382e2 0xe144b681a30f66)) (q (w 0xc1c208800107fe 0x2cfc07f41a38142 0xeec1e78c0f0346 0x12cc2548081098a) (w 0xc1c19784a50002 0xcbc3a2800c8103 0xebc1008574801b 0x69428189890906)))))) (q (q (q (q (q (w 0x2e74092849501d2 0x1ecc42c881d10aa 0x9940af802b01aa 0x238c391893713de) (w 0x41ff838512da 0x1a1a07fc0a1060e 0x8ae0f481e7009e 0x159c4cf83a70989)) (q (w 0x3406b822b0a82 0x447b86410346 0xc1c259841101fe 0xeec48f400d8142) (w 0x121c24a84c50f7e 0x164538804f0906 0x25b407f800d06ea 0xac51f8385123a))) (q (q (w 0x104400083ff0966 0x3605081a3060e 0x2b2c198834f0f55 0x9940d1800d09a2) (w 0x1418380010966 0xb9c25180fe801b 0x31842d382ed09a2 0x25b455e88570b4a)) (q (w 0x1b1c482838507ba 0x6c0928495106a 0x41ff84b30f66 0x20400383070822) (w 0x1efa02cc0a1001a 0x2f8c26384d103e6 0x24dc12e80ed13de 0x5c40d681a301aa)))) (q (q (q (w 0x4006808100b2 0x12cc015826502be 0x36050832f060e 0xf0c2ba831f14a9) (w 0x28447187230a1a 0x143c2fe841480b3 0xc6c18c86d111ca 0x238c39189370e7e)) (q (w 0x11642ee40818142 0x28419182b70572 0x1f2c2db88e481ab 0x124435980d5063e) (w 0x1d2402c80810e36 0x1ef447186a30e46 0x5c40d687a90f6a 0x29e440e40598142))) (q (q (w 0x16a442b8b5f034e 0x28442c860513d2 0x6402089b28103 0x3a453c81a506aa) (w 0x16a42fe8b5f103a 0x2841ee88530fae 0x287c54d85e28033 0x120c04083030032)) (q (w 0x1cfc391874912da 0x238c1c283dd07be 0x125441a86c7126e 0x212c00d8859024a) (w 0x104402c87b30fae 0x428383ff0712 0x11c4230802b02be 0xc1c197800d0886))))) (q (q (q (q (w 0x8fa006c0a104ca 0x1eba00cc473043a 0x43c11b8059952e 0xcdc012831909de) (w 0x27d42a383a70c0e 0x28424381710f92 0x43c04a8058804b 0x1b2c2798a7d009e)) (q (w 0x16945198237146a 0x25b42068417143a 0x2efc0128487070a 0x24dc31e88e30e92) (w 0xac0b884110032 0xf6419780010966 0x2840068307094a 0x7c0988ac2809f))) (q (q (w 0x81c53e837b0772 0x5c365846300ea 0xe9c10c822f1636 0x13c25883890dca) (w 0xf642438bbf004a 0x12cc01587bd0f52 0x1d2449b863d0032 0x28fc48e893d11c6)) (q (w 0x34208838512da 0xcbc25280010f92 0x7e0508171060e 0x4c45838ac30771) (w 0x118c53e837b02ca 0x247449b89410d96 0x2841c2896d147e 0x7ac65481ba804b)))) (q (q (q (w 0x1d5c405822f00b6 0x87c3388b091736 0xd3c19a84d10aba 0x1d40aa404f8662) (w 0x8bc280801714aa 0x12cc663857f0432 0xcbc0b8801902be 0x131422181270712)) (q (w 0x3425283d9003e 0x121202cc0a1060e 0x1ca437c83dd15ba 0x151c29784c7033a) (w 0x1b2c1bd8b0700b2 0x1ea42c384e1009e 0x24dc4a080190f6a 0x25b451f89d5123a))) (q (q (w 0x5c40008411070a 0x6c42218127066a 0xac1ec801f098a 0xcbc183800d0966) (w 0x2caa027c0a1094a 0x27d44a1855d07ba 0xcd4221804f0f7e 0x7c09384c50662)) (q (w 0xac1ec89371282 0x5c400c80010966 0x12941978307001a 0x134442b40198142) (w 0x874060822d13ea 0x1b941178b8f002e 0xcc41ec84bf074e 0x7d45818522803f))))))) (q (q (q (q (q (q (w 0x1f5c363802507ba 0x41ff849510a6 0x110c1c483350662 0x49400f84c508e6) (w 0x20d4208802b0f66 0xf6400c84b30036 0xc1c197800d094a 0x60c54b401f8142)) (q (w 0x2e7411b8a7909d2 0x1694263881d10aa 0x43c42b83771466 0x2af42418417143a) (w 0xf741ef80530962 0x7c31e89ef12da 0x125449b83850d8e 0xffc208802b024a))) (q (q (w 0x6c00084b3106a 0x643d9884b10a6 0xcbc183800d0ad2 0x84a006c0a1094a) (w 0x272454987530af2 0x66c199833503ce 0x1b7c13d82570eae 0x1c414784f509a2)) (q (w 0x13440708aca8033 0x1c406081a08037 0x2bc3c9401f89a2 0x137c26e8a1e804b) (w 0x32943fc404f8142 0x1c8c490874b0a02 0x12cc47188f70d1a 0x28426b80010776)))) (q (q (q (w 0xb1c2e78cc080a7 0x234051823280b3 0x402038c05907b2 0x45c08f8027058a) (w 0x5a040c8210486 0x23dc4908b890ff2 0x12cc26b8419011b 0x2fc402c83330776)) (q (w 0x1f7400b40958142 0x12cc04a8a591712 0x1b7c5f880590776 0x13ac3ee409580b2) (w 0x3561dd84b309aa 0x106c04080a30461 0x2fc404a857d0be2 0x20626184b300b2))) (q (q (w 0x68204acc970e9d 0x283c11a40e1843a 0x166c35540ff8102 0x169c14f84fe8203) (w 0x1ab40768bbb0202 0x130c2598489069e 0x42ea852106d2 0xda4162887f0102)) (q (w 0x1d34591410f8ebe 0x43a0aac27b050e 0xb141b48155141e 0x204261875f10fe) (w 0x5561118016821f 0x840aa415f978a 0x283c07f815f023a 0x8604084c30bee))))) (q (q (q (q (w 0x3401080391939 0x130c1b384b3021e 0x464602811e8043 0xd9c01085d5050e) (w 0x20426180011982 0x8416380088043 0x18f464b814c82ab 0x67c47189370e46)) (q (w 0x12cc0158bf9029b 0x53410a415f8142 0x12cc015815f00f6 0x235431f407b8142) (w 0x55403d80170aaa 0x44fe8501141e 0x3fc04084c30776 0x28401082a9021e))) (q (q (w 0x8416384b30342 0x1ee09781be8043 0x1b7c10a80670a21 0x159c27540818966) (w 0x3fe1ec83cf0002 0x1d40388081002d 0xeec03d80ff0a22 0x280c20d805909aa)) (q (w 0x248426183d5169e 0x401083d911ee 0x1b3c16280a10966 0x841ea83d90986) (w 0x17b461c8ca480b3 0x1ee25982c700b2 0x1ec20e800f07f5 0x12cc16384c30982)))) (q (q (q (w 0x14c5c4801680f7 0xcdc03d80cf00e2 0xf541e783d9058e 0x14e16386df0042) (w 0xd436f84d711cd 0x12cc2ea841b023e 0x330402c80210002 0x2f0a02cc4c300a6)) (q (w 0x14c66080590b9e 0x130c25980e10042 0x14e05088d48043 0xb2202cc4b31201) (w 0x1c2a038c4b301f6 0x1b7c3fe834703c2 0x1c203dc0a10002 0x1d2c16f40718042))) (q (q (w 0x44718723002e 0x93446040818142 0x20aa070c0a1116a 0xa64411883303c2) (w 0x8645e08b99033e 0x18f404080e10aea 0x135c47189370e46 0x12cc644802b014a)) (q (w 0x65a040c0a10002 0x21c04880bf0066 0x56c27984f100be 0x342d185a502c2) (w 0x2fc40640878982 0x21c5e1841d07f6 0x9d426083d91406 0xb0c07e827d04fe)))))) (q (q (q (q (q (w 0x17c41b480210966 0x21e26180710502 0xf6c1d281610f75 0x8413e827f0982) (w 0x1c414085f106d2 0x5a07dc0870986 0xfec06a80070752 0x15f4031841d001a)) (q (w 0xf3436d8a5b141e 0xb0c2f8808701f6 0x1c4140827f04fa 0x1c626184c10966) (w 0x173c2e0851d0119 0x17d41dd84b3141e 0x17dc2be857713a2 0x21e05080710986))) (q (q (w 0xdd406e8a4d085d 0x8241da8207039a 0x248403a80010966 0x28430c867911ee) (w 0x1d2c2a384ea811b 0x1c8c04688590ade 0x6d4279801711c6 0x43ae819f0a42)) (q (w 0x14041b385f50776 0x21c26180710bee 0x131c382408d8142 0xf940f08aaf10ae) (w 0x16a4000885f109e 0x21c26180710bea 0x284259802b014a 0x148418f808081ab)))) (q (q (q (w 0x15bc2a384eb0a02 0xd9c01083bb00a6 0x130c03885f70a02 0x1c8c06a808d010e) (w 0x840b680a111c6 0x19aa040c0d5010e 0x2042638aaf07ca 0x84259802b01aa)) (q (w 0x130c03885f50b52 0x15aa040c0a1014a 0x1e4c41a884f01b6 0x190416f80530442) (w 0x284280801711ee 0xf9434b8380811b 0x20d442780db0266 0x18b44b680a50f26))) (q (q (w 0x23dc32089371282 0x8f40c940d58142 0xb7434a8381008e 0x1e5c17a8a370266) (w 0x2940bb87910f4e 0x25b4495808d03fa 0x7e4316872f0792 0x89c47187230ade)) (q (w 0x17dc280805301aa 0xb7c1dd84c300e2 0x12cc040802b0002 0x860508021010e) (w 0x1c42fa85c30269 0x5aa010c0210986 0x325c26781330402 0x5ec4b487850eda))))) (q (q (q (q (w 0x12cc015800101d2 0x175c61c8756808f 0x1c601084b30002 0x9f40b083a500c5) (w 0x1344652408184fe 0x1dbc0e981d710ae 0xac261800110be 0x301408c40878966)) (q (w 0x23660380cd06d6 0x23406ac17b0de1 0x18fc04080a7010e 0x13040388a0f17d6) (w 0x1c600680210986 0x1d2411e84910955 0x31dc56486a30e76 0x16ac17a813311c6))) (q (q (w 0x1d943c2876d0ee2 0xf943c1876f0efe 0x29c0bd80818142 0x401084b30056) (w 0x2fac13183b6810f 0x23dc5578921098e 0x21c42f885d0b56 0x2041f283bb00d2)) (q (w 0x12cc01580a5014e 0x283c05080010042 0x1d3c647407180e2 0x6ba040c0e913be) (w 0xa1420e83fb017e 0x18e19a80d300c6 0x21e268846f12b1 0x1e14046c17b10bd)))) (q (q (q (w 0xed40738ade81a7 0x1ac40b58229076e 0x23dc4a086411242 0x4cc3eb8853126e) (w 0xac03480a702f6 0x262c15340fb8142 0x1a9c18940fd822e 0x3c4076804b0072)) (q (w 0x130c26080cf01fa 0xbd434a82370666 0x1dd409981770ec2 0xff406980fb0ede) (w 0x12cc00083bb00e2 0xcd426081270142 0xe60de807117e2 0x3a43e788271335))) (q (q (w 0x3ee099816b0452 0x1f4c0748af10349 0x213c07d881b107a 0xed419d834302f6) (w 0x12cc0158069076e 0x248432089371282 0xeec05088f70d62 0x1c601c807107fa)) (q (w 0x1dd43b580470edd 0x1a8c31e864100e2 0xe4471893711ee 0xb5201cc0a10042) (w 0x7343be808f0bfe 0x80410b88f10646 0xac1588095033e 0x1dac3ba87850966)))))))) (q (q (q (q (q (w 0x24dc31e88e30d46 0x19c47b86b11242 0x2840008075002e 0x1c60e980a4808f) (w 0x12cc01584c303c2 0x11c3b740958142 0x843c180390776 0x266c2228428808f)) (q (w 0xd0c23e80fb825a 0xedc1da81a50676 0x23dc4a08921008e 0x843c183bb126e) (w 0x3a43ba87650ef2 0x284259802b0ed6 0x15ec3ed8962808f 0x1304065897915aa))) (q (q (w 0x283c36f81e50986 0x2b7c1da40cb8072 0x23dc1fe8921076e 0x39c3e78827141e) (w 0x2841dd80e301d2 0x31dc054816a821f 0x29462086411336 0x283c04388f707fa)) (q (w 0x209c41988291366 0xf4c1dd88050f9e 0xac1a1833b021e 0x21e050837706fa) (w 0x62c0c681890535 0x47e1fe8a0e8153 0x47c4cd804f1155 0xcec0d2812d08f6)))) (q (q (q (w 0x21c05480a10686 0x23dc49083b5021e 0x10b405083bb0056 0x24840b583b508fa) (w 0x24dc47b89410c82 0x1a40658017021e 0x12cc0158021008e 0x13e05080010776)) (q (w 0x150400b81cd0b29 0xe4000899f12c6 0x13c1ba86190cf2 0x11c0348ab50142) (w 0x3ea027c0a10776 0xddc0b588a31366 0x156c19d834306fa 0xedc1da80811762))) (q (q (w 0x2504320892113aa 0x92449b88f7147e 0x12cc01583bb009e 0x28402380690042) (w 0x18c03d4047814e 0x29426184c10966 0x1df2027c4a5141e 0xa7c518406382f6)) (q (w 0xe641ed873905d6 0x103c078819703d2 0x18c38284d509ee 0x40f0804f133e) (w 0x28405280470072 0x284a027c00105ee 0x3b40cb81c11512 0x283c06780fd01e2))))) (q (q (q (w 0x3426184c107a6 0x12cc01c849f04b6 0x2eec5af4081808e 0x1c4c24580ed1416) (w 0x2eec2d040878002 0x21c09d813d0bde 0x4006808117e2 0x11c01c80210966)) (q (w 0xe402780a68073 0xf6a023c4b30056 0x98c1d183690aee 0x248426383b709d6) (w 0xf941dd88f7155e 0x16ac259884d109e 0x442f802110ba 0x1a40f088570142))) (w 0x21343b7884f10be 0x12cc01c80a5008e 0x1cc0a10002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,14647012050793696149510),(4,1474695),(6,1990812),(7,1474707),(8,12618090917005437362231),(10,614088988508747883508341940279),(11,1425454),(12,5030639291597696085481913452978310),(13,76171477315288864562929862),(15,133606435250363),(16,16711950545),(18,15033630744),(21,1753174),(23,1089998115698114606),(28,123709085130896),(29,15033811097),(30,102814740168801),(31,127005874454574),(36,4612231017211802509372),(37,8117414171427267051666),(38,886440030163260555902432714842),(40,576519582283071558),(41,62129386946608),(42,109412398879118454434881627),(43,1058472919313989746),(44,15503990964),(49,128652524994625),(50,11812552719),(53,1278049),(54,100066027905078),(56,68010046909775366771794011),(61,123707138662487),(62,428),(65,8301958157414907936913),(69,1121523865061081240),(70,16912449553),(71,576520133112717354),(73,563013732679901244),(74,8301976154218479575131),(75,1008903083084841096),(80,129),(81,12081029262),(82,1982578),(83,1179738),(84,247723820377620494),(86,12214255645),(87,123155503390744),(88,990895282651816076),(92,1121530462130905259),(96,1094498968627798197),(97,64987511238522682488291475),(98,413),(99,9187564043226247004313),(100,896373164769245056595105497114),(104,4612231007314721300560),(105,16912613500),(106,10201727041),(108,465521976776258930930501771351),(110,623994928667409458959724453935),(111,8929070911222122463402),(112,9298240005710761820247),(114,1121523313090437255),(117,118477903405421912725274630),(123,2535600816706752579986630627459106),(124,103372307846721725492936726),(127,1058470172347211921),(128,74055672618481581798391991),(133,68010083947400695183999121),(136,73753441109525380510212277),(137,8966081500107618345143),(141,1121529913046384852),(145,9298276030114432434290),(148,1414228700761120794),(149,14351864159359312551942),(155,132505983983792),(156,27202970889757340920266758),(159,15827698274045075341326),(160,76170444040882567483965588),(161,238047421874214),(165,8486524694388450672815),(167,108208011476459914353393751),(168,12483043386),(172,108207346902780901425987648),(180,138548666662977),(183,139102986379445),(185,1080966727188471920),(186,124258908258418),(192,886440030458426484283031822426),(194,13873068553795116367962),(200,91819019944070),(202,97863179329587),(204,9335146978823103660189),(205,99515601338502),(208,16309207220),(210,70370489188366),(224,1022419930287661190),(225,75264635128894884081246356),(227,113652604392412726822567977),(228,134702456807590),(231,73450582433781526690152601),(232,1932160244524965910),(233,73450545549268138234568795),(234,104584701487576381735501911),(236,131953878499355),(237,1630361895557357579),(238,309521584070553912365539541018),(239,1121514516997619865),(240,4722929496052166516823),(245,102266259726474),(246,128654538793098),(247,9298276030114096889970),(249,13208413754460270772311),(253,124259109585010),(255,1000293334364073784938147889181),(256,3288653839),(257,9298240005718076555306),(263,846779546028187787),(264,56630755123222),(269,842269349062525062),(270,1121529912375025817),(271,1085496716571312273),(274,9298280541963685781680),(276,104584702257691367991099411),(278,481935193746563098),(284,1103511113872875695),(290,563009333223759931),(291,11289668611578937106450),(293,1761394),(295,1121529914053157080),(300,37783175028475312430604314),(303,8929066404873044705419),(304,837769598330101906),(309,1058442681200550027),(311,37363873246775840956120998896548033385493688549410),(312,9298240006267967611082),(313,9298280541962477576307),(321,8117382630286755537036),(324,69823841746828046554751146),(326,968358042658750528),(328,136351656902713),(329,12349530292),(334,138552894521409),(343,343),(345,15772057738),(346,8929061901823173140615),(351,2028399433919380983149711151349784),(360,12766227891567956033595),(363,4722884453457749278807),(367,16107372656),(368,1139543212648317149),(369,6899906541816393212043),(375,111829881506892948957519927),(376,27203930336646697224339496),(377,11693407051768969978620065752717767249644155453446),(380,102816619511958),(381,8965694149300729634845),(384,12214992950),(387,1835164),(392,136349643374657),(394,522480784801194034),(398,824242854582894678),(400,16644243576),(407,1278104),(415,13208337187768711700553),(418,1245281),(419,1474650),(432,581901642305997168734142685359),(439,6789090952341408055430),(440,7342856267819662037427588050796586),(448,12765664862997775466522),(449,100957481266341228285886534),(453,9150666051476381925551),(458,2211030263823540322784191168659484),(459,129661279064764051601571852),(462,129207784546474),(463,16912449561),(469,4564057200401929059070350218862728),(470,126453501706305),(478,1761436),(480,15032909871),(483,1008927275427774604),(484,203425893236837),(488,1094477526070321287),(491,1085494517279613073),(497,1612416770911297606),(503,1121529912375042229),(511,16912711804),(512,138550948364315),(513,9298212957725321977899),(517,102816619479190),(519,102816619372694),(520,1278042),(521,1135043461982658740),(524,9187564043226314358984),(536,14564352151),(538,8707921672963255632080),(540,833234658661392472),(541,111834013960417611940257874),(553,1058470170803527819),(555,1540297598853333017),(558,12765664863547799822362),(564,1504317184104259671),(566,1474727),(570,8929061901823173116039),(571,13356005721448725102683),(580,1040432681274515591),(583,544997684231733304),(587,2028478672963555933725056765018140),(589,6752323568832181616776),(591,1094498968627798199),(595,563013732679901276),(598,596758131813980357348623253679),(599,16644833400),(606,824258249356419210),(613,194620672491619),(614,194621209395299),(615,11806479192865622130736),(617,15705358563),(618,16242229475),(619,16242262243),(620,1010196854678500961020067512386),(626,576519582752784426),(627,8634112172066700132366),(629,129758144512209),(642,48384350666774),(643,123709622419609),(644,1835160),(645,93696068076206599713513494),(649,4612231017210728636476),(650,1103514962096447634),(652,1396214296614469687),(661,63145347830456800377835441619514777626),(665,11437526309087952166962),(671,4464621029226292117529),(677,153825742750172195952898288657786420150278),(678,8966135550998654394514),(683,10201727040),(684,100617461899411),(685,199027308847139),(693,1288079525166833686),(704,1504264404861640721),(708,1121529911972421813),(714,1360219038525284394),(716,1094503917570973871),(719,1013428677374443677),(729,757657087291571744494617780242),(733,133603280773274),(735,1139543212648317108),(738,563012083009585200),(761,166037463359530),(765,846770748727132299),(774,134706416558269),(780,3539072),(781,563016481593196636),(784,1035927976699158551),(786,136905506963637),(788,1040428282691068039),(789,108207716328554185647472710),(790,416),(791,14351864145614343323654),(792,886441238941028775907484778583),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(798,3449143),(799,16107307120),(800,3514655),(801,3547451),(804,166029410197518),(805,1121515066753458342),(809,139103053611165),(810,3350817),(811,9298240006262598221958),(812,133604757184693),(813,14794739135668052885538),(814,3187043),(815,282270278373146871828672757766),(816,69822365957758154433585297),(817,851283145722814621),(819,12618392664777339625542),(821,10201284673),(822,124807254859933),(823,103916131229862),(825,6457018031068129837153),(826,8965964399369407144070),(827,517964540790104090),(828,3547439),(831,1558366973212573755),(835,157241839927318),(836,13208332681419566800943),(837,66800826086393288456257672),(839,3547447),(840,9298276032309361516649),(841,747778653221185014048957448206),(842,576493741612089370),(845,7674638264415126954119),(846,14942313105852063088706),(847,136905506840755),(848,114856808354456190638047291),(850,1761432),(851,7969817698090674757768),(852,3547457),(855,1044962122311057582),(856,3514715),(857,15052993570294320398402),(859,1121523862846480534),(860,20771641885506027784754795814830170146),(862,3285347),(863,9298244509318174605513),(864,75264635322574957228515506),(865,13208413754460270772294),(866,96768768565387),(867,576511335945879578),(872,7627097172625338603273428251639856),(873,8523350641186648252554),(874,1080993114930593931),(875,3514711),(879,1925300),(880,4722884429266077171738),(882,132505983885488),(884,136355549880537),(887,1013430876397731993),(889,3285353),(896,12618536779965415292950),(897,101717107744858),(898,1135039063265132753),(900,12618608874393092939858),(903,8634112177563386011744),(904,1040455772025577647),(905,1094477526070411414),(906,128653061865537),(907,12618090917005437362198),(909,4237577169922119083631047376055497164277121058),(910,1008909683174793355),(911,824258249557745814),(915,9150548933144977547322),(916,9298276039463033012434),(917,73752592536779443454320793),(918,102816753819802),(919,3416435),(920,4722848401019082522671),(921,183623811121175),(922,1135039055814598703),(924,1090000867430719627),(926,15436218470),(927,3449209),(928,70730425165314363635752986),(929,134156727894237),(930,1094475326912929942),(931,8929061901822569136274),(934,101167352135815),(936,1035876298645831702),(937,129758144512204),(938,1540294300318351379),(939,1099011914909532372),(940,136355885326525),(942,102816686727334),(943,1121523865665069209),(947,4722776358269995270214),(953,72544183090809514660061227),(965,684627416971264024),(966,14020088512500852293692),(982,1058448728581857422),(998,1474731),(1000,819735405792378934),(1004,80273610948672),(1008,80273610948698),(1010,1008886590141939808),(1012,4722848424660730306640),(1016,126455515504777),(1018,1474739),(1022,16912908412),(1024,12618608837559453409302),(1032,12766281934768450797660),(1033,1094503917571096746),(1035,9150422813657874776121),(1036,8117414171426931507346),(1051,138554169589835),(1081,4722884429816101527578),(1087,1121530462734835865),(1097,129207784521771),(1100,424),(1102,1843286),(1119,972877035583225992),(1127,1558304301049856059),(1128,1044962120432017583),(1133,1094503917638443206),(1134,119311441690777),(1136,1121529913046376658),(1137,3383424),(1138,576527280542253112),(1140,3481959),(1141,4722884455657577693222),(1143,3547423),(1144,1058448728514674830),(1145,828762948495417479),(1146,1094478076094898346),(1147,3506304),(1150,127008761364660),(1153,1044962120431952007),(1157,1062978716488294539),(1159,8634040080387332194393),(1163,8486466127797655748697),(1166,3481935),(1168,3514703),(1169,576493741612023834),(1171,963886328935800966),(1173,3416379),(1175,1414224295265525786),(1179,3440768),(1181,1040432131049119914),(1182,3481903),(1183,623996742166607659126263726214),(1184,3449175),(1185,1540287703315832914),(1188,129207784259722),(1190,1040432131183337622),(1191,3416445),(1192,1121530462063755417),(1193,1117015865104793657),(1194,14315123807345938333762),(1195,1139543212648267957),(1196,8966176093294126874824),(1199,16107044961),(1200,1058448728581857446),(1201,1062978718233223343),(1204,9150404794861318774800),(1206,3416411),(1208,80273610948705),(1212,102816485294234),(1219,1558314196654506013),(1220,13208413754460270542886),(1223,2170465435547780508135207559380998),(1224,123155772080155),(1226,203417369329699),(1229,247615514018863101733507317766),(1231,138554573168849),(1232,3449203),(1233,11585037196439035527179),(1234,183623811121199),(1237,1474657),(1238,13355960682153648021546),(1240,98967791911054),(1241,2028466291749516060052333485178886),(1243,1053908840372183095),(1244,13651153631026661179442),(1251,129207784136843),(1254,1693423836756484184),(1258,3481963),(1260,139104060407989),(1261,11585073225236054728730),(1262,3416427),(1264,132506722107501),(1265,1612416766616289350),(1266,1080959577744744497),(1267,126454038577217),(1271,3449191),(1272,9187564043226314383574),(1274,9150670557827942711496),(1277,1062942976655319104),(1278,9298280542513307254996),(1279,113643749955257344492765209),(1284,32040297801453765893636102),(1288,1094477526070509718),(1289,1094477526070542490),(1291,119311374540934),(1293,576491542320398358),(1294,133605831188693),(1295,576529479565672540),(1298,12618090910408166268950),(1299,563016481593032760),(1301,9298280542513307295960),(1303,8633918497494601515146),(1305,1099011915513651410),(1307,563012083009781840),(1311,3473536),(1312,2007219),(1314,132505110650929),(1316,76171514204273961841959128),(1320,12765709902292852490266),(1323,12618090910408166268998),(1327,70373710807054),(1331,1044962122311319752),(1333,1753185),(1334,1558296054712647739),(1335,563016481593065532),(1338,157231907782663),(1340,576509136654090295),(1342,1558304301117038618),(1343,576493191252230170),(1345,1121529913046130869),(1350,1035929081647349934),(1351,123709823778905),(1352,15705309290),(1353,9150666051479267770566),(1354,794714),(1355,1396163716999209010),(1356,1414180314800414762),(1357,2535600816102142132265419658395682),(1359,1094498968627724434),(1360,12483518599),(1361,1558296054712582203),(1364,133605831123122),(1365,8458366497383761163934009743867930),(1367,576524531696156754),(1369,123617277192009961460531234),(1372,2028456387322249135360833805762570),(1374,1558314197728321565),(1376,1072109273214080733941170888747),(1381,1135039063265132748),(1383,13208918158718316372055),(1384,62128917282904),(1390,14942272563556993163270),(1391,2028466291749552949036331521163270),(1392,247615514129584100224161562642),(1395,7627077366491404415415201427030088),(1396,123709890822301),(1401,12215287862),(1409,76171477315286115515269330),(1412,1094504467595583690),(1414,183624683593798),(1415,133605831155925),(1418,127008761258150),(1419,2028448957264014187361744988528646),(1428,842273747780214938),(1430,127008760782983),(1431,119311374639250),(1434,8633913992245169733770),(1436,1085463728604979342),(1439,76171292834334579537576138),(1441,16912449633),(1442,103366643761299),(1445,96218677100583),(1446,918844285683703957),(1448,98416425255046),(1449,8966135548799832473746),(1450,1040432681274695830),(1452,8523413684433464967302),(1453,8670987639222433071242),(1454,1040450824424702118),(1455,1099011913835569335),(1460,16913195132),(1463,8264983604474263158880),(1466,1504258906229702670),(1468,4722830383871055749134),(1469,1540279456911474743),(1470,1835152),(1473,1135039063265132714),(1474,1053944579198673062),(1476,12081037487),(1477,846779546095444138),(1479,1474624),(1481,824256600088977543),(1484,1040455773099180166),(1486,126458199072832),(1488,102816753819818),(1491,121510397894802),(1493,1085495068646342832),(1496,1504261105521393678),(1497,183631797108750),(1500,247615514129579596624601300998),(1501,123709286932626),(1502,1058470169796796554),(1505,123709286916241),(1510,7969898747490334834833),(1511,9298244509318174744777),(1520,963886882651439303),(1521,76171477315281164491440278),(1523,139104060145757),(1524,9150548930945954291766),(1525,136355549880529),(1527,1612345848116207654),(1537,157233317101590),(1539,7969822201690302128264),(1540,9187397382547679944840),(1541,9150634525729301405844),(1542,224308023345251),(1544,1135033558256771143),(1546,101167351849095),(1553,1062978719843827886),(1554,6863017558368784269427),(1556,9150639029324163661929),(1567,9150404784419448447030),(1572,1058449279075877039),(1573,1932092074401251350),(1574,102816619511962),(1575,1094477526137757831),(1577,842274297670328455),(1583,1040432681274720431),(1585,1612345298024849446),(1586,4192710258614144095408718211193115768867061794),(1587,8523413693229625106566),(1588,11437499272096421175318),(1590,136904432885943),(1594,12080840728),(1596,828762948898177171),(1603,96768767647783),(1604,117659959230487),(1605,15033860192),(1608,28455182449),(1609,183623408468015),(1610,1504258906229653551),(1611,1396163716999208998),(1613,166029477404710),(1615,138554573168781),(1618,1044962122311319761),(1619,846779546430816403),(1620,134702725259445),(1627,1058470169058599051),(1628,824255500577259655),(1634,72846451650961772264423600),(1640,1013430876934668433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4023c0d50aad 0x18dc56e82288073 0x73404784cd0df2 0x63c037807300ca) (w 0x139a027c0a10656 0xeec00084b30e0a 0x206050803907b2 0x1c1445787e91169)) (q (w 0xeec02782190ae6 0x24dc4a088e30e46 0x23dc04086b10c82 0x284000803907b2) (w 0x22cc0e988ae809f 0x130c1dd80010fd2 0x21e050803907b2 0x13a065cc291169))) (q (q (w 0x32c027c4eb0a8e 0x12cc2808ca5010e 0x161c01c83d90042 0x13e2c3804e81ab) (w 0xd044f7820109d9 0x22d4456893700a6 0x12cc043804f09ce 0x35401c83d90776)) (q (w 0x1494652404f8142 0x84259804f01ab 0x13e01c83d907aa 0xf641ea80210a49) (w 0x1c1444440fb8072 0x32944438503146e 0x223c448888b01f6 0xeec00084b3009e)))) (q (q (q (w 0x13e01c83d90042 0x22b207ec0ff0071 0xdc207fc0cb17de 0x14a087c0a106f6) (w 0x43c06580ff0402 0xeec25980810302 0x275449b89ef0042 0x29407e80e1147e)) (q (w 0x284000803907b2 0x12cc0e680d50197 0xe41ea83d90042 0x8425980d481ff) (w 0x35601c83d907aa 0x15cc02985291851 0x20406580650432 0x3f407080ff01aa))) (q (q (w 0x13c05288e30e46 0xf6401083bb0002 0x12cc01580a10072 0xf942d58aae809f) (w 0xbd416d40538142 0x14cc41540818266 0x22240408841093e 0x294554823710ae)) (q (w 0x22e445d8bc300a6 0xe401084b31112 0x24dc31e889d009e 0x28400086190c86) (w 0x22cc02980a48197 0x2fac65280871162 0x841dd84b30fd2 0x2274027803907b2))))) (q (q (q (q (w 0x28407e80cb0002 0x3ec652814e810f 0x24dc4f780871116 0xe41ec80210966) (w 0x13e050889d009e 0x287a043c14f10e1 0x1aec1c18b0d071e 0xedc02080730c72)) (q (w 0x28447b89210766 0x180c18b884e8083 0x289c1348c650ae6 0x71c1f480410842) (w 0x2942d58aaf0b26 0x27bc4d0808709a2 0x24dc391873b0e92 0x1f7c448888b11c6))) (q (q (w 0x131c438888f10c6 0xf640278bc307fa 0x12cc1dd80210072 0x10605085270002) (w 0x1ce098837d0909 0x172043c12d0451 0xe5c2b9812503ee 0x124c2a884830c0e)) (q (w 0x18e400186b30c8e 0x21c4cd83b500de 0x134445787e71142 0x190449086b1014a) (w 0x14c39187491282 0x131c471893711ee 0xd0c19d8341064a 0x136423f40038142)))) (q (q (q (w 0x21c039899b0c72 0x23dc4a086410d62 0x134405283e5126e 0xc45487f71162) (w 0xc941a0833b0686 0xbd442e40038142 0x84423813305ba 0x32e0ac885880bb)) (q (w 0x35642186c3107d 0xe41ec82f50195 0x35454c804f098e 0x17402980a509a2) (w 0x24dc30c89ef0c86 0x15040e68963098e 0xdd44d28017133e 0xff402080030766))) (q (q (w 0x1fc1ec804f1786 0x41dd80210072 0x1b5432b40038142 0x10ec15a81b501da) (w 0x294000803907b2 0x269202ec04f09a2 0x20cc02e801715c2 0x212420082ef0702)) (q (w 0xe45e183fd098e 0x43fd88ab0776 0x13c26880a507ca 0x269457083b480bb) (w 0x177c14c40cb80ea 0x20cc0cf80e916f6 0x7945f5828909fa 0x1e9c11b805d06c2)))))) (q (q (q (q (q (w 0xf9455784570b2e 0x18f426384d1014a 0x32c00b88c71342 0x21c00188ab0ff6) (w 0x24dc4a086410d62 0x12cc01088f71242 0x13c5e183fd0082 0x41dd803907b2)) (q (w 0x18c445940418142 0xc46080410d22 0x248449b89ef098e 0xe41ec804f11ee) (w 0xac05080010042 0x19b433a40038966 0x345f584fd0372 0xf6401084b30226))) (q (q (w 0x134c26b803907aa 0x112c4cd4041809e 0xd3c1d98a790026 0x13f202ec0a10672) (w 0x325c0cf805d0a4a 0x24843588087136e 0x228c31e89410c82 0x24dc47b88b90fd6)) (q (w 0xff41ea80951056 0x8401c83d91786 0xc26984b30776 0x176050889d009e) (w 0x5c4688b93069d 0x1c5404380cb0a4a 0x250432086b1046e 0x24dc47b8695123a)))) (q (q (q (w 0x210417a81331922 0xff43f588a310ae 0x17402081d30142 0xf645e183d50986) (w 0x12cc1dd80210072 0x13c00184d309ae 0xbf40c34041913a 0x24c25389ff0292)) (q (w 0x1acc2db865504de 0x14c40f8837905e2 0x2754287850d0a5e 0x1714391873b0e92) (w 0x238c51f8a370a92 0x221443187df1112 0x1fc25b8041111e 0x13c5e183fd098e))) (q (q (w 0xc1dd80210072 0x2c5a010c0a1113a 0x14bc1da80870a9e 0x1ac44ea833b0686) (w 0xdec4a086411242 0x24dc47b8a3f00a2 0x21a43f788a5116a 0x131c44e80211116)) (q (w 0xf640278bc307fa 0x28400183bb0072 0x14bc037854a8043 0xcec1a18bb1010e) (w 0x190449086b113aa 0x23dc51f80511282 0x230445d8837126e 0x22ac3fd886f1122))))) (q (q (q (q (w 0x131c00180211102 0xf640278bc307fa 0x425983bb0072 0x172451940038142) (w 0x134431240219606 0x10612880a48073 0x292027c2550149 0x170c052405184ae)) (q (w 0x1fe2d280a480bb 0x135a04ac4d10149 0x28419140cb8b0e 0x3ee05085e681ab) (w 0x179207ec0a10bc5 0xfc405240ff8142 0x44e1fa80a4821f 0x29208fc3f70149))) (q (q (w 0x2842b941258b3a 0x4be0508606824f 0x29209ac0a10c05 0x1704052414984b6) (w 0x53e2c38738829b 0x27f20aac58709a9 0x1ca405241598b0e 0x5b60508a1a82bf)) (q (w 0x29e20c0ca110149 0x2c0c05241838142 0x62e46d80a4830f 0x23920c9c0a10ecd) (w 0x28457341978142 0x68e0508618833b 0x29fa0d3c0a1126d 0x287405241ad8142)))) (q (q (q (w 0x6c62c38a48835f 0x2920ddcb090149 0xfbc05241bd8eae 0x71e05082d6837f) (w 0x1d1a0e9cb0f0149 0x2cfc05241d78b0e 0x7c62c3825e83cb 0x18320fac5871455)) (q (w 0x28447541f78b0e 0x8060508aae83f3 0x292109c9590149 0x23d40524223989e) (w 0x8a60508a1e844f 0x292115cb5f0149 0x2d4c05242318b12 0x8fe0508694847b))) (q (q (w 0x14aa121c0a114bd 0x28439842498142 0x94654180a4849b 0x29212aca9f0149) (w 0x29212bc0a11556 0x2f8c052425b9026 0x97e05089cc84bb 0x248a131c0a116f1)) (q (w 0x73c05242658142 0x9a60508872839f 0x292137c93f0149 0x16ec052427f8cea) (w 0xa3e05086c68513 0xa5e05280a105f5 0x29214dc69f0149 0x684052429f9426))))))) (q (q (q (q (q (q (w 0x37e2c380de8343 0x29208dc11b0149 0x166405240c18182 0xab605086e08557) (w 0x13920f0c0a103c1 0x44405242b58142 0x23e050808e8223 0x69215cc6590149)) (q (w 0x1d0c05241a58142 0xb2638980a4857b 0x292165c3d10149 0x189405242cd91c2) (w 0x3762c380dc85a7 0x29206cc0a101b1 0x153405241998332 0xb5e050874085ab))) (q (q (w 0x11d216cc5870791 0x28417942db8b0e 0xb762c385148143 0xba172c49f0149) (w 0x93c052402f8b0e 0x87610e80a4849f 0x292177c7450149 0x64052400d801a)) (q (w 0x6e00d80a48033 0x29200fc01f0149 0x8405241018202 0xe601c80a48043) (w 0x1a8a052c9690edd 0x5140ae42f1818a 0x12cc41240b18162 0x11cc644414580da)))) (q (q (q (w 0x2092179c06d104a 0x208a17bc06d0002 0xbee03e86d7144a 0xbcc0a2802b0886) (w 0x125441142f3828a 0xc1415f42fd8f1a 0x36c0b882fd0606 0x1d243d787cf104e)) (q (w 0x31439d80fd0396 0x289c0a2802b187e 0xbdc41982f31062 0xa4451342bf8886) (w 0xbdc41982f31062 0x7fc17e43038886 0xc0c28383890d3a 0x1414214835907c2))) (q (q (w 0x72c0368825057e 0x20c461f8a2701fa 0x1cec3a486d705e6 0xbdc41980c500fa) (w 0x209c3d781450056 0x1b6221881f0f9e 0x18bc09589a30995 0x154c0ce412b8cba)) (q (w 0x4d409587070c6a 0xbfc024412b85ea 0x1bcc32d84cb033a 0x4ac12386810d7a) (w 0xd644dc820109c6 0x207c3e78827084a 0x190c0d389a10e92 0x1cec07e81cb0346))))) (q (q (q (q (w 0x289c15b85ab018a 0x12607180e70886 0x29ba095c6670055 0xf8435984971566) (w 0xd640248a250852 0xac1c4881d0256 0x1f3c41384610a0e 0x12dc0368147103e)) (q (w 0x3f40e5807d0dae 0x289c2d580c50e76 0xe5409a40498886 0xa42036c5ab0f1a) (w 0x110c2ec8a270092 0xac64482fa8093 0x124418845f08e6 0x5dc40e40498886))) (q (q (w 0x4419412b8f1e 0xabc51240498092 0x20940bf881c828b 0x1bba0e5c001033b) (w 0xbc406a41ff8006 0x2b605687ae81ab 0x54e067815319a1 0x2ba403080910ddd)) (q (w 0x1d40d24091806e 0x141c0a981168403 0x11cc10e411780c2 0x2e842b5881a82a7) (w 0xdc5e68c0701ae 0xc0400184c515d2 0x1f432080ad019a 0x2eea157c19d1046)))) (q (q (q (w 0x12415c42b7817e 0x42c0308161056e 0x12625f850708d6 0x19e410281cd055e) (w 0x1d457980cd0346 0xc040ce80ad0ffe 0x1240ce410b8432 0x12605680cd0602)) (q (w 0x1cb45d0820d0d15 0x301c41886b91036 0x12841a980371812 0x124262848715d2) (w 0x42c1178af3105a 0x207c3e78827103a 0xc05681cb1066 0x1fa085c301033a))) (q (q (w 0x2ec17a813304b2 0xeac01387d11036 0x27413a828100be 0xdc5e68c07013e) (w 0x2074262848715d2 0x72c41980cd0092 0x6744118003015a 0x4ac579810b0602)) (q (w 0x27e11b807e8093 0x2d72056c0f30fc9 0x16a404f410b86c6 0x4ae1ae833e813f) (w 0x1a6c04d805f0321 0xa520c8c22f1672 0xab418c81cd1696 0x24ac0d3863d13b6)))))) (q (q (q (q (q (w 0x11fa0cec2410c5a 0x110c0a241cb95be 0x9661e0803e841b 0x42e28d810b0115) (w 0xabe1618c6d11f9 0xafe20c89f104e5 0x566199851b02b1 0x60a178c44301f9)) (q (w 0x312c03e42f38886 0x10f4216802a85ef 0xbee1ee80d70672 0xb9a17ec4b30075) (w 0xbfe17683190a32 0xc061618c530eb9 0xc0e432817f1095 0x12cc430819310c5))) (q (q (w 0xca419383250606 0x74e0e981bc8327 0xcd41c3801f16b5 0x92c12a8a41037a) (w 0x1c02b81b7012a 0x290412a4303800a 0x95414d8018860b 0x6a00cc095047a)) (q (w 0x14401c81fb198a 0x2c4a486df0416 0xc00082ab0032 0x62c04a8b590496) (w 0x308a00cc30300ae 0xb945ad89490a76 0xb54236401b8496 0x254125801b0016)))) (q (q (q (w 0x6602b8019036a 0xe1c0de800b0609 0xe7412d83370692 0xb3200dc019012a) (w 0x25400d81fb0536 0xe1c002834e8073 0x641ce825b021e 0x15e04a801b0666)) (q (w 0x64004824b069d 0x15c010801b0666 0x68200dc0010072 0x8604a82d30966) (w 0x7bc1a6811f0335 0x840c386d317c2 0x6404a87530662 0x6c0dd805b0002))) (q (q (w 0xe419a87528073 0x8545ad4039812a 0x2cb40188579003e 0x92c1a78213000a) (w 0xcd40f283330032 0x6c01c853b0002 0x92c5f0401f812a 0x400c8021030e)) (q (w 0x2c0f54021803e 0x2904357825505ca 0x7945d581bd0416 0xcc458a83650692) (w 0x14ec0008019012a 0x8400f801b0072 0x46428d82908033 0x325c19c82a909f2))))) (q (q (q (q (w 0x68c074868f05ee 0x97200dcae90092 0x67c006801b0236 0x2ec00380b51732) (w 0x6bc1ee83f9024a 0xaf4125802b097e 0x5d413d80588037 0x329a00dc01b057a)) (q (w 0x19b4144401f8612 0xc612584b48043 0x9540ef81770f15 0x4ec0e087d904de) (w 0xc240048149027a 0x210a01cc2270332 0x19ac427405782e6 0x25610889e680b7))) (q (q (w 0x2d606b82a51911 0x1fd2087c24b03a5 0xb9c174821b003e 0x47e17089568237) (w 0x1f9a092c3010011 0x4f60c4818f18c6 0x92c13f83090341 0x5360a6807e82e7)) (q (w 0x5d65de89c703e1 0x12d400081e11165 0x61e456888710ee 0x6b208fc11f0b7d) (w 0x25241208133039a 0x8bc0ba826b107e 0x5f43ce877b0076 0x55425b882902f2)))) (q (q (q (w 0x124c4aa4175910e 0x18bc050847f080a 0x1cc17b833b0686 0xf943848621010e) (w 0x5d444a84b310ee 0x1f432086d70d62 0x22cc44388a10fce 0x5d60c98155023e)) (q (w 0x109a0bcc1931571 0x12442498179151e 0x21c45087e7090e 0x1ac403986410dae) (w 0x2ca4159417d80fa 0x48441f837508a6 0x5f433b8a6d08fe 0x1f435889870f7e))) (q (q (w 0xc259887707ca 0x55408f88b3110e 0xbb40ae411f82ea 0x9c464f8547025e) (w 0x17e40aa811f0a7a 0x5d663c8c2482bb 0xbca048c091022d 0x124424984c502f2)) (q (w 0xd7c3154117890e 0x2ee426680190306 0x120c53e82d10762 0x18e437d811714da) (w 0x7640d28a7500de 0x222c45287ef1086 0x1ac40d188ef01d2 0x64c44c88e900fa)))))))) (q (q (q (q (q (q (q (w 0x13145e68ae8822f 0x626243867682fb 0x18da0c5c193131d 0x64c31c418f8326) (w 0x6be0c9862e8333 0x1c6a0ddc1930c65 0x64c54d41bd8326 0x77e0c9865e83a7)) (q (w 0x3da050c1930141 0x64c03640f78326 0xe601c829e80db 0x27e0cb809f02d9) (w 0xf7413681df0909 0x64e0b6809f032e 0x73a060c24b0181 0x12b426941cf8496))) (q (q (w 0x7960dc81d683bf 0x88c13f83090ff9 0x7ac16087fc83d7 0x217c0bb800d0f4e) (w 0xac428580fa83d7 0x35c17786de81f7 0x1e9c03e86411806 0x7ac200885f02ee)) (q (w 0x151425e87cc83df 0x13a40bb84c70f4e 0x220444c8c1111d2 0x161425983870a02) (w 0x5c117826b043e 0x2343c283d903de 0x22020f7c8b310be 0x140427684b31822)))) (q (q (q (w 0x23a45c28585033e 0x1e1444c83d9045e 0x7bc45981eb011a 0x12cc1168880811b) (w 0x23400b88bb1122 0x2360f5840103de 0x213c42b81330459 0x9d40d041eb906a)) (q (w 0x9c60a82a703ae 0xa625980070052 0x113c39380810f4d 0xc4402d89e7091e) (w 0x18b449582df0056 0x246048809883df 0x1e9a04cc2c10011 0x279c0bb85030da2))) (q (q (w 0x1cec39180d50622 0x32e400b40d5818a 0x35606a82190442 0x21543c9853f10b9) (w 0x1dba06ac2df01aa 0x7c642a88590b02 0xac154809901a9 0x35600080290966)) (q (w 0x81c10c809d13c9 0xa940cf87f100ea 0xc47980f1002e 0x1e9c040879683f7) (w 0x7bc40b821382ee 0x24f401484b303f6 0x4316892b1132 0x7be06a874d046e))))) (q (q (q (q (w 0x73406b82170d0d 0x4cc0cf81ad054a 0x216442e884f1312 0x7bc5ce883510aa) (w 0x23a406a874d046e 0x12cc03e88990c82 0x35c2b540d58052 0x1f400c864103ca)) (q (w 0xfc42781ef83d6 0x12cc0158007106a 0x100c00b41fb81aa 0x8dc59a81ad0102) (w 0x140f282a70032 0x4cc0dc8029000e 0x6b6000862d1256 0x5c17a892f042d))) (q (q (w 0x35c0788c030f4e 0x19044958177035a 0xa4000807d0c5a 0x35410dc1330372) (w 0x264244422383f6 0x88c0bb87910133 0x16a0fdc1fb01aa 0x26606a81fb0132)) (q (w 0xac00381ef007d 0x16206ac21b0966 0x5dc3c884890582 0x222206ac0d5106a) (w 0xa9c00c8237049a 0x5dc3cb80f103ca 0x213c17a81b9000e 0x79641c80011122)))) (q (q (q (w 0x5c0f7cb39014d 0xa40dc80d503ca 0x6cc0f740d58132 0x7ee38182a483df) (w 0x67c1038a4509d9 0x5dc3cb80f103f6 0x23a40f7801700ea 0x221c1a08899127a)) (q (w 0x2fbc1d641ef909e 0x7ee2c2809d0a02 0x1fc40fd82191935 0x7ee0fe8003033e) (w 0x234040c2370101 0x15ac06b81d7054e 0x2640f7800703f6 0xc259802b0052))) (q (q (w 0x23a449e807d0c82 0x354316892b1132 0xbbc5c741d78002 0x36c5ad879302aa) (w 0x324c2b5837501ae 0x24840eb8b9d03d6 0x140fe807d0c82 0xa404c80d503de)) (q (w 0x35600184b30056 0x1f340ebc4bd008d 0x5c0d982171672 0x264014800501aa) (w 0x1db401a80908133 0x3c40b8817b0f62 0x26441a81770f22 0x472048c0290006)))))) (q (q (q (q (q (w 0x11cc15288f30fe2 0x24416280e501e2 0x11c03a86928133 0xa40018899127a) (w 0x1e4206ac099033e 0x264197411d82ee 0x5c3f880d483df 0xa9c11b821281ab)) (q (w 0x18b4495811d01aa 0x28a06ac0990002 0x6cc16d82a70082 0x7940d6811c83f7) (w 0xa40fd801701aa 0x9e40ad40298132 0xb0c325874d097e 0x240488aa10cde))) (q (q (w 0xa6014802d03de 0x1ac42628bb90cfd 0x1f417b8443089a 0xc5ce88550422) (w 0x213c42987d70966 0x80401f409181b6 0x1e4c09980db0122 0x2640148835109e)) (q (w 0xa625980130056 0x2460a48019145d 0x2b7c0bc849308fd 0xf9438082f7088e) (w 0x300c09081310122 0xa4009800501b6 0x21c0fe88530fae 0x12cc42686d70d62)))) (q (q (q (w 0x217c427807d0c82 0xc52048c03f0002 0xa9c0c085ab046e 0x1e4c07280f110ba) (w 0x217c426884f0122 0x6e401484b30002 0x1fdc0f08a088123 0x16ac04380730b2e)) (q (w 0x190436b86b11342 0xf9403e81a7062a 0xa4078840e8133 0x16442d9859681ab) (w 0x63c37d86830996 0x21c03987890332 0x19041f2817703c2 0x268403e86b10dae))) (q (q (w 0xb3c009828b034e 0x3540b484e10052 0x12cc01580010122 0x131c28084fa8027) (w 0x16ac11b859301fe 0x122444782a70552 0x5dc3cb80e501e2 0x3140d3873b1342)) (q (w 0x6e400080131122 0x10c426240138122 0x19bc0e4807f0222 0xb2c0a480031362) (w 0xa425981b90302 0x6401c81ed0026 0xa40028013001a 0xac38b805a8027))))) (q (q (q (q (w 0x61c03e86d70123 0x215206ac4d305ca 0x1f436b809113ce 0x1fa048c0d701e2) (w 0x27d40e483331776 0x39600182330f9a 0x494072809d008d 0xb9400680390a72)) (q (w 0x3c406a80910292 0x35c011802d004e 0xa42598003000e 0x68a011c01303fa) (w 0xe40cf81cd0286 0x8c0148181001a 0x8c2058028805b 0x144a481cd0be6))) (q (q (w 0xb40d1867902aa 0x7b417c402d8026 0x7f40148005005a 0x15443c40238046) (w 0x35c205402d9102 0x15c026802d0e2e 0x8c00b81b3059e 0x23a403e86d7030e)) (q (w 0x134c172889913aa 0x49400080130966 0x1e459c402d8052 0x140eb80a28073) (w 0x102a023c1b30072 0xa40168047004e 0x9e01180170366 0x2ef447881550595)))) (q (q (q (w 0x8c00b81b3004e 0x1600280290026 0x462009c0790ce5 0xac233831d058a) (w 0x9a433b84af0092 0x8dc12b402394de 0x12dc011823f0c5a 0x12340358345019e)) (q (w 0x8e0a8800b1686 0x532013c051001d 0x92c01540298226 0x9c01484af01a2) (w 0x31a2013c3c5096e 0x12448e863d0e66 0xaa412c8c91034e 0x110408c833906a2))) (q (q (w 0xac077845b07e6 0x8c17a80270cee 0x33c19984b702a2 0x12341e2806b068a) (w 0xaa011c0071686 0x70c06184af01a2 0x105c206800f04a6 0x2a5425b813b02b6)) (q (w 0x3e0358345019e 0x3c0a881330045 0xf141768a951686 0xab46438294801f) (w 0x8bc024863d0482 0xaa417e8259034e 0x1104125811906a2 0x29ac077845b07e6))))))) (q (q (q (q (q (q (w 0x4cc00384b716fa 0xd140678333152a 0x17c4b8402380d6 0x1ac1a2809b0d36) (w 0x9e25b8b7d0026 0x90a014c4870c35 0x4cc41a402d8682 0x6ec0754047909e)) (q (w 0x66c03b819080ab 0x254c112820280af 0x324243829513b2 0x225c047854705ae) (w 0x1ae4128883039a 0x1ac090801f1321 0x1c3c31487e51916 0x67c44b837b056a))) (q (q (w 0x1eb43bb81cd03c6 0x19c0348065042a 0x1a3c03e86b11106 0x19e44c89d50346) (w 0x1ae0db86630235 0x225c27f837b1765 0x1ae03589610196 0xc640d18ac10559)) (q (w 0x214401d813304d2 0x12cc01888830a12 0x1c3c330806a811f 0x1f403382b51242) (w 0x31240e68a9106f6 0x220c284803b1716 0x198c5be83070062 0xa2c183808f1076)))) (q (q (q (w 0x19e25985090076 0x152035c4bd1915 0x1940b583b9003a 0x1c3c4d681db039a) (w 0xdec09987e3112a 0x24ec094894c803b 0x233c1f5801c80ab 0x9ac035401d9522)) (q (w 0x190c4ea8055003a 0x226432089210d62 0xec081807d0346 0x20945be80310a12) (w 0x20ea00ec8830266 0x209407a801d081e 0x12cc284841f00ce 0x194c17a829c803b))) (q (q (w 0x9dc0258037047e 0x33424d8133046e 0x322c41d85590e3e 0x3d44288b7d081e) (w 0x12cc4418509077a 0x2c4232865280ab 0x21403b889f117e 0xc1c0ce82f50112)) (q (w 0x142401d8b7d10a2 0x9a417682cf003a 0x220c09980550092 0x31a2032c4b30062) (w 0x1a3c03280d70632 0x15402481a304d2 0x4cc0188c8b10a2 0x2b2032c4b31106))))) (q (q (q (q (w 0x82c019406781de 0x45445f80df0866 0x33402a8079006a 0x20ec184820f00ce) (w 0x322c5be830700ca 0xc4284801d0076 0x7c3f2401d8966 0xc24107801d16de)) (q (w 0x322c18380651076 0x7625985090076 0x1c129803d05cd 0x1e00e8b450f9a) (w 0x25a004c00912e1 0x237401980610416 0x45445f80df0866 0x3340798035097a))) (q (q (w 0x2df4009830712e2 0xec00e80310012 0xec38e80070966 0xd445f40078966) (w 0x27ec33f400981e6 0x4e00585fb0096 0x29445518be716d1 0x12415681cd13f6)) (q (w 0x49c2a38013097a 0x31403e87230d62 0x3341e2817f0266 0x86411789ab12be) (w 0x2df41838a950062 0x74259803b02a2 0x237408c4013800e 0x2c45b4806102de)))) (q (q (q (w 0x2a540038487091a 0xa3418380cd16fa 0xcda019c4b3003a 0x4645e682810e56) (w 0x56c03080bf11ba 0x2df400380b10096 0x12cc1468307019a 0x3c011895e806b)) (q (w 0x3dc4af400f82a2 0x77400783370dca 0xb1c32984af16d2 0x4645e689710552) (w 0x99c0098b7d0012 0x2a540998307019a 0x124120828d0fae 0xec0a88031097a))) (q (q (w 0xd401980070966 0x257a003c01d02fe 0x1c221813715a2 0x740bf8033006a) (w 0x4c5c440078026 0x1e259803b000e 0xf1c1d080371699 0x1b14013809702ae)) (q (w 0x1c005805f00ee 0x741838b7d0026 0x12ba003c4b30076 0x9f44a88b690a26) (w 0xbb44d58285061e 0x740038307152a 0x1e35284b30062 0x26028805d00fd)))))) (q (q (q (q (q (w 0x2e140827500fd 0x3e03082830105 0x4e15d803f0521 0xad200ec17b0149) (w 0x12d2011c043008a 0x32a42fa4027800e 0x72a018c4430586 0x3e41f280870686)) (q (w 0x111c083888f0fee 0x3643934033889e 0xf9453685ab05da 0x1e943cb87a714de) (w 0x131424380010066 0x1b5c32084430006 0x1cbc16c807d0d62 0x1c01585090c5a))) (q (q (w 0x11c33b884e8067 0xd6003802b090e 0xc60198031171d 0xbac17381f70171) (w 0x48433b805a8077 0x1240b682370076 0xac0bb80350062 0xc2628487000e)) (q (w 0x41c01984430a12 0x5640ae40318212 0x1e7c1ba871715d2 0x11fc09081630f0e) (w 0xf9422e898703c2 0xcc01887970f4e 0x31436b86b10e92 0x1c015800100fa)))) (q (q (q (w 0x142400184c5090e 0x1c442040318886 0x442488430067 0x1c0df81a0806b) (w 0xf611b81948077 0x1c015844f0641 0x228c53a8bb88087 0x11dc0998aa314da)) (q (w 0x20442638035022e 0x400c801b049e 0x277400184c5090e 0x190436b80870c5a) (w 0x2ba2022c07d0d62 0xc262800d0216 0x142401880430076 0xf417b40518886))) (q (q (w 0x140442a8b9d09d2 0xa640cf808b00a2 0x68c0d3868f13de 0x424083817702da) (w 0xc4021803b0092 0xf6003802b0886 0x29b45dc842314e9 0x8aa021c1331546)) (q (w 0x7043ac82c9124e 0x14172800d04fe 0x1ac402187270062 0x1e94225807d0c82) (w 0xf43cd87890f2e 0x142400184c5090e 0x146003802b0886 0x1e843c38bcf15d1))))) (q (q (q (q (w 0x243c2638477157a 0x131401880190036 0x1e9c3cb84430006 0x18b44ee807d0d62) (w 0x1424000803d000e 0x5c11c85d680ab 0x8dc0d484d300fe 0x12740b6829902be)) (q (w 0x1a3c018800d0522 0x1ac402187270346 0x1e5c225807d0c82 0x1314243879b0f12) (w 0xf745f484430006 0x15448b834105ee 0x144644802b0f4a 0x1424000803d000e))) (q (q (w 0x1e1c1a98ae880a3 0xac01882970086 0xc2628487000e 0x1e5c3c4879b0886) (w 0x1f435886410f4e 0x1562848001007a 0x1e7c26384770f41 0x131400c801b049e)) (q (w 0x1e9c3cb84430006 0x18b44ee803100a2 0x17e2848001007a 0xbdc1ee82310341) (w 0x322402f879d0682 0x14402a87910076 0x110c018802b007a 0x28944474031800e)))) (q (q (q (w 0x1f40e8809e8077 0x1cec2d58184807b 0x1460a280c51122 0xe7c0288105144d) (w 0x1c01580010062 0x1d42028c3210a12 0x17e06d8055812a 0x1c01580510032)) (q (w 0xaa032c0310a12 0x5cc0f54067800e 0xa44009800500d7 0x14400683210576) (w 0x1424032806700aa 0x1ac01f40138062 0x34033800502ee 0x1ac01e804880d7))) (q (q (w 0xc8402880550026 0xc4284806500ce 0x62009c06701b6 0x1e5c108879d028a) (w 0xa8c11b8098807b 0x1e9401881c70872 0x4c3d380070f2a 0x664606812a80a3)) (q (w 0xb45ba837d1772 0x1b5c4f7894302ce 0x1e7403e81a71242 0x38c07380510032) (w 0x401e80d71912 0x1e6c0188797004e 0x149c00387950f12 0x3ec214403d8026))))))))) (q (q (q (q (q (q (q (w 0x14639f863d1282 0x1e4c0098001015d 0x7843cb40558026 0xf43cf80070f2a) (w 0x4c02a87a70026 0x1fc040879080cb 0x27843d040678456 0xc642808093026a)) (q (w 0x1e4c018819701fa 0x1d2439d80030f4e 0x1e943cf8025018a 0x9601e801300aa) (w 0x8dc3c7829102d9 0x10a41ee807f00ce 0x1e9c03287930062 0x24ac03e86d70f2e))) (q (q (w 0x15400387950c5a 0x9601285a90026 0x58c0b3813f0909 0xdec03e86b1004a) (w 0x1e7c00387950f2e 0x1b02009c013007a 0xa4c02e82510082 0x1ada012c007055e)) (q (w 0x27bc06b80b507c6 0xc400381a70422 0x51201ec0130586 0x1c015803101b6) (w 0x12fc40c405580b6 0x2403f85f504f2 0xf74118800b0572 0x32240d389410852)))) (q (q (q (w 0xc402c802500ba 0x142400980070056 0x17a009c0550013 0x4c003802b0062) (w 0x295c2488ade8027 0x1b5c35881d5090a 0x1f407180e702c6 0x1e6c01883e5028a)) (q (w 0x1e5c00387950f12 0x4c28480010f4e 0xf463a40098012 0x1e741a082111912) (w 0x1c3ca80310012 0xbfc03640098026 0x2504028803a8027 0x7a012c9410e02))) (q (q (w 0x12f4149401f8276 0x1612018c0090e06 0xee1178b3908d2 0x79c01584bd00f5) (w 0x400480071706 0x213c0f08856807b 0x81c06e8735109a 0x68c33c805180ea)) (q (w 0x2e640cf81b5002e 0x2244008883280ab 0x58c0c484c48023 0x1b5c52b82f70886) (w 0x126202dc3e500fa 0x29b42d68381071a 0x21fc12388c70266 0x165c2c885a904da))))) (q (q (q (q (w 0x1b9c37c86830996 0xd041a181af031e 0x21c0a3807300b6 0x22441ff87fb07ca) (w 0x1ac436b8641096e 0xa2c316872f00fa 0x1f1c02b878280bb 0x145c0bd805301da)) (q (w 0xbc263843b00b2 0x240fe871111a2 0x261c002862d0e5e 0xce403e86b107ca) (w 0xc003802b00b6 0xed424983ca805f 0x6bc05086c908fe 0x17e03e86b11242))) (q (q (w 0x11fc249849102f1 0x5c03a86490142 0xd0c19d802f00cb 0xf94043805b00e6) (w 0x1ac436b86410006 0xb640d1867900fa 0x1c015862d0e5e 0x3c0ff402f89c2)) (q (w 0x151c2438c23029e 0x20e417a813514de 0xb8a007c5ab0012 0x1f8402b800f03d2) (w 0x1640638559111e 0x213c20880a70e06 0x140628749005e 0x1c015852700ba)))) (q (q (q (w 0x2401380030002 0x8bc65b8030805f 0x121c18d812e8063 0x15740e681ff040a) (w 0xdd429e85450a8e 0xc400b8075192a 0xd0402d884f014e 0x1d240178155023e)) (q (w 0x19e403e8921018a 0xac293805d0346 0x9c0018001000e 0x1b6422a402f8012) (w 0x6342d88145035e 0x14c2cb859101ae 0x40c01e84c70876 0x18b439784b70012))) (q (q (w 0xd0c19d806507ca 0xf94043805b00e6 0x1ac436b86410006 0xb640d1867900fa) (w 0x1c015862d0e5e 0x317c36a8b508063 0x240da870316aa 0x223a029c027000a)) (q (w 0x2d4416e800f10fe 0xa841528175184a 0x2441c84cf0552 0x704626400f800a) (w 0x67c0e68b99001e 0x1d41108207040a 0x29c4458053002e 0x1384018884f0822)))))) (q (q (q (q (q (w 0x19e406287490d46 0x149c02e80050346 0xc00080070056 0x3e013802f0012) (w 0xc02d83410061 0x812018c0070056 0x325411083751126 0xc442788871116)) (q (w 0x55401e801700ea 0x149c02e802f001e 0x248400080030012 0xac0d1867900fa) (w 0x1312007c027000e 0xe042438163041a 0x224441b83e508fe 0x17a017c07d0d62))) (q (q (w 0x2840bd838102ca 0xd041a1833b10ae 0x156c0f0808700e6 0x1f435886d70c82) (w 0x15a41f2862d13ba 0x18b439782d9096e 0x16c000800f005e 0x9c00180070056)) (q (w 0x67c02880168063 0xd044568b990e22 0x16c19c803103c2 0x32c00281a30cf2) (w 0x1c015800f005e 0xc601380030002 0x140426285ab05e1 0xafc5338ae9111e)))) (q (q (q (w 0x40018007179e 0x99c0c5403d8196 0xd1c03a81ab040a 0xec2c280170432) (w 0x13a40cf8501038a 0xd04264875503f2 0x1cec001803d030e 0x1f436b8921018a)) (q (w 0x69c4f781a30cf2 0x1c316872f05b2 0x1402a403b9112 0x1044053803b0196) (w 0xc000802f0062 0x9c003802b001e 0x13244f1875e807b 0xf40c3804d0682))) (q (q (w 0x29c444803b01c2 0x3c01780310822 0x27bc00080030012 0x9c003802b034e) (w 0x16442038ade801f 0x1be424384cb08fe 0xd0c221818f098a 0x16c0a2808700e6)) (q (w 0x22443fd801107ca 0x1f435886d70c82 0x124074862d0e5e 0x1c5c1a180a08023) (w 0x5141ab807d0dae 0x18b439783e5132a 0x121c33b847f025a 0x16c0a28443098a))))) (q (q (q (q (w 0xc603e86b107ca 0x149c008804901d2 0x18b439782d9001e 0xc00080070056) (w 0x2ba40ff403d804e 0x2411783d7043e 0x11cc0d884c4809b 0x20e4225801280a3)) (q (w 0x94158844518d2 0x300c0908051111e 0x12dc004804d002e 0x19040628749034e) (w 0x3a40d1868f00fa 0x3c29380110092 0xac316872f05b2 0x10440018001000e))) (q (q (w 0xf44278171014e 0x186c4474013804e 0x121c574854704e6 0x200422184c5086a) (w 0x1f436b801302aa 0x149c008804901d2 0x18b439782d9001e 0xc00080070056)) (q (w 0x4e013803d0822 0x2423981590b3d 0xa2026c0010006 0x3fc262823b03a6) (w 0x16ac2228443152e 0x69c44780250562 0x68c34780c50e76 0x963ef884f01d2)))) (q (q (q (w 0x13140aa84a11595 0x222c0128473009a 0x4401e84110026 0x400180090a4e) (w 0x9c316872f05b2 0x3c02480070056 0x1cbc16c80308023 0x1c015802f0c5a)) (q (w 0x7d2009c0030002 0x1342628187159e 0xec070802508e6 0x4c20880a71112) (w 0x1240748011005e 0x40018009001e 0x1c01581a713de 0x14633400f804e))) (q (q (w 0x1041504011800e 0x3c00481b50582 0x7c597821c8027 0x3c00480070462) (w 0x13c184814a804b 0x2e22014c00f0182 0xaa017c38b045e 0x73a018c00703d6)) (q (w 0x400780090246 0x140b9403b804e 0x68201ec00f004e 0x13e007804d800e) (w 0x1312009c013005d 0x121c62f894d021a 0x25b44a78249046e 0xbd43168265047e))))))) (q (q (q (q (q (q (w 0x34c3b680630266 0xc0048013014e 0x3c01380190002 0x4e0fe803f02f6) (w 0x21fc3af82c50201 0x3c00480110026 0x1841b74011804e 0x12c0b08aa1016e)) (q (w 0xf7415c800b02b6 0x131422185070852 0xac0138003001e 0x4e00480cd000e) (w 0x91400a84dd0379 0x21c01a811705ea 0x1904001800f0ab6 0x68c354807d0dae))) (q (q (w 0x440880070056 0x1a8441c4015804e 0x45c0388856805f 0x1afc0178087002a) (w 0x12fc574881106a6 0x640068003090e 0x18b44a789dd12da 0x12403e86d70c82)) (q (w 0x4003802b001e 0x2f40a04015804e 0xf7403f82610166 0x4c22184130852) (w 0x340008003098a 0x1c0158027001e 0x1b5c0748015006b 0x1c015804900fa)))) (q (q (q (w 0xbc2ad8044802b 0x121c574881106a6 0x5423984c5049e 0x18b44b689dd129e) (w 0xc004804901d2 0x400680070056 0x5600780270032 0x2417780d70025)) (q (w 0x2ba4009c1a1001e 0x3400180070d7e 0x6400a807d0dae 0xfe0138001001e) (w 0x300c2b5803303b1 0x2ee2019c027001e 0x29f4241828f1146 0xcc0b180e7008b))) (q (q (w 0x2ba44088353005e 0x1c0158487097e 0x25b40078019001a 0x1f4320862d129e) (w 0x40d186790c92 0x4400b8075004e 0x1dcc103402f802a 0x1ba427e819f0412)) (q (w 0xfc01784c5142e 0x1c03a81a30cf2 0x6401880050006 0x4400b800f004e) (w 0x40400d4005802a 0x21fc3af82c5098a 0x2400a800508e6 0x9c0008003001e))))) (q (q (q (q (w 0x16a42a38228800b 0x2e9c605807f0afe 0xb042ac8041019a 0x3c004808d0342) (w 0x1c01380010006 0x8d44854011890e 0x12f43538567006e 0x9c00680010012)) (q (w 0x1b0c4604015801e 0x460888c71166 0xbe003802b004e 0x2ba40088015009d) (w 0x3c00684bf0942 0x27d2008c027000a 0x11c428380030aba 0x4a00ac009004e))) (q (q (w 0x1b5c007800d0022 0x2a32008c00700fa 0x3c00482c10082 0x1dec0f987828027) (w 0xac0f8863f02f6 0x4c0274031800e 0xaf2008c0050022 0x4007849d0bae)) (q (w 0x104c0874013804e 0x104019c013098a 0x4001800f0076 0x44269403b804e) (w 0x14007800d0076 0x74267876c8023 0x10c3a8401d82f6 0x34c00e8853106a)))) (q (q (q (w 0x25b410c822f014e 0x1aa403e86410c5a 0x4402480e90346 0xac0d389ef027a) (w 0xd4c2438005000e 0x3c006800115d2 0xa0415e401d804e 0x742c281df1816)) (q (w 0x33400880050006 0x3c013800d0012 0xdcc17d800a803b 0xc401b817d180e) (w 0x74565851f098e 0x24840018009019a 0x69c4f7807d0dae 0x2ba425084bf000a))) (q (q (w 0x9c007800d0002 0x7600780070342 0xc6443856b107d 0x6a4131831f192d) (w 0x1d460180470062 0xc6003802b01d2 0xf7445882b1013d 0x110c38487510422)) (q (w 0xc400b801d098a 0x1f436b86410006 0x3a400281a30d1e 0x9c00780110092) (w 0x46200ec0070056 0xa040af82550176 0x12fc24e827b050e 0x134c01a82bd0026)))))) (q (q (q (q (q (w 0x4402480e9003a 0xac004807d0dae 0x4007800d000e 0x132002c005004e) (w 0x14004802702a6 0x64c0534005801e 0xec401c80a50f06 0x6940db806f00d2)) (q (w 0x57c01081210382 0x60c5bd834307ba 0x2ba4262844308d6 0xb3c00180090d7e) (w 0x18b44b6801901d2 0x124000807d0dae 0x3c0068005007a 0x46003802b004e))) (q (q (w 0x82009ca750089 0x29c2ad80130242 0x27744b6801901d2 0x12403e86410c5a) (w 0x3c0068005007a 0xd4c003802b004e 0xadc0058c068027 0x2400380210342)) (q (w 0x4c01b8027001e 0x12fc00d849d15d2 0x340008009090e 0x4e0078027000a) (w 0x8437489030381 0x9c2388a93001e 0x110c0c183390012 0xc0088013098a)))) (q (q (q (w 0x34002803d0092 0x1c0158027001e 0x4e12f88a88023 0x4e200dc1311365) (w 0x4c00d88890046 0xf74055815f098e 0x2dec1c4833b0686 0x110c283846b0306)) (q (w 0x1f436b80190012 0x9c00080c50e76 0x4e003802b001e 0x16540e689790341) (w 0x1afc00381a30cf2 0x9c00c80010006 0x1cb46034019801e 0x6401b81a10012))) (q (q (w 0x48400984c515d2 0x5c03a80a91806 0x51c00180090022 0x1f432080e9059e) (w 0x34002803d0092 0x1c0158027001e 0x34014804c8023 0x4e0088005001e)) (q (w 0xbdc0d2847d0059 0x3a4053873d0682 0x34002803d0092 0x1d4003802b001e) (w 0x301c5d3800a8033 0x2ba401b804f003e 0x240038015098a 0x2e00780270006))))) (q (q (q (w 0x215445782ff0379 0xbc34488b11142 0x1aa434789ef0242 0x68c0d381a5129e) (w 0x1d405480110c5a 0xac0748013002e 0x1401e8049000e 0xd4c263800f001a)) (q (w 0x121c2508ae91596 0x2c0008003098a 0x4400980170032 0x3c013800d000a) (w 0x221c00d87088017 0x1b5c19d83431142 0x1f40d281830422 0xe24003802b01d2))) (q (q (w 0x2400584430a0e 0xac07480750152 0x1401e8049000e 0x5c013800f001a) (w 0xca003c0110026 0x4001800f0182 0x1c2694001804e 0x3c00680110002)) (w 0x940264001800a 0x3c002800d0002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1135,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨⟨(R u16 Z361 16),Z4123,(R u16 Z361 16),(R u16 Z361 16)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨(R Z564 u79 79),Z1516,Z2647,Z3789⟩,⟨(R u16 Z794 16),Z1872,(R (R Z2907 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2172,(R u63 Z3268 63)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2370,Z3613⟩,⟨Z618,(R u16 Z1625 16),(R (R Z2696 u84 84) u114 114),Z3823⟩,⟨Z922,(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,(R Z2220 u123 123),Z3337⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1423,(R u111 Z2463 111),Z3682⟩,⟨(R (R Z667 u79 79) u109 109),(R u39 Z1763 39),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨(R u18 Z971 18),(R u39 Z2016 39),Z2994,Z3956⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,Z1282,Z2256,Z3496⟩,⟨(R u15 Z524 15),Z1478,Z2594,Z3738⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),Z2793,Z3895⟩,⟨Z1048,Z2067,Z3091,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3220⟩,⟨⟨Z385,(R Z4128 u109 109),Z385,Z385⟩,Z1337,Z2330,Z3575⟩,⟨(R u16 Z584 16),Z1532,Z2655,Z3795⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2920,Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,(R (R Z2193 u47 47) u59 59),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,(R Z2376 u109 109),Z3619⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2707,Z3830⟩,⟨Z935,(R u98 Z1949 98),Z2965,Z3941⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1259,Z2229,Z3424⟩,⟨Z491,(R (R Z1441 u84 84) u96 96),Z2499,Z3689⟩,⟨(R u16 Z687 16),Z1780,Z2755,Z3873⟩,⟨(R u18 Z983 18),(R u39 Z2021 39),Z3001,Z3960⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4095,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u18 Z1290 18),Z2261,Z3521⟩,⟨(R u15 Z531 15),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u15 Z735 15),(R u98 Z1837 98),Z2859,Z3900⟩,⟨Z1069,Z2080,(R Z3096 u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4029,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z392,(R Z4132 u109 109),Z392,Z392⟩,Z1349,Z2335,Z3582⟩,⟨Z607,(R (R Z1547 u86 86) u96 96),Z2670,Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1229 u84 84) u86 86) u96 96),Z2200,Z3318⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1401,(R Z2380 u109 109),Z3639⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨Z941,(R u39 Z1971 39),Z2971,Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4070 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1265,Z2235,Z3465⟩,⟨Z501,Z1452,Z2525,Z3718⟩,⟨Z707,(R (R Z1795 u97 97) u103 103),Z2767,Z3879⟩,⟨Z1027,Z2053,Z3010,Z3984⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4114 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1303 18),Z2267,Z3538⟩,⟨Z546,Z1502,Z2623,Z3762⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z1841 98),(R Z2881 u55 55),Z3904⟩,⟨(R u18 Z1077 18),Z2093,(R (R Z3118 u123 123) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4033,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u98 Z2161 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z401 u80 80),Z4137,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1366 u31 31) u59 59),Z2355,Z3594⟩,⟨(R Z614 u80 80),(R u16 Z1618 16),Z2679,Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2946,Z3931⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4055 u109 109),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1236,(R u111 Z2207 111),Z3327⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1412,(R u16 Z2448 16),Z3668⟩,⟨Z643,Z1746,Z2733,Z3854⟩,⟨Z963,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2989,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4075 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,Z2252,Z3489⟩,⟨(R u15 Z518 15),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3725⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),Z2779,Z3883⟩,⟨Z1039,Z2057,Z3071,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z332,Z4119,Z332,Z332⟩,(R u82 Z1322 82),Z2281,Z3543⟩,⟨Z558,Z1509,(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨(R u16 (R u15 Z784 15) 16),(R u39 Z1855 39),Z2898,Z3910⟩,⟨(R u18 Z1089 18),(R (R Z2112 u97 97) u109 109),Z3177,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4019 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),(R Z3199 u61 61)⟩,⟨⟨Z380,(R Z4124 u109 109),Z380,Z380⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z565,Z1519,Z2652,Z3791⟩,⟨(R u16 Z796 16),Z1877,(R (R Z2909 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2174,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1390 u95 95) u123 123),Z2371,Z3614⟩,⟨(R u15 Z621 15),(R Z1628 u31 31),(R (R Z2697 u84 84) u114 114),Z3826⟩,⟨Z924,(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,Z2223,Z3339⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,Z1424,(R u111 Z2466 111),Z3683⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z1764 39),(R Z2751 u125 125),Z3863⟩,⟨(R u18 Z972 18),(R u39 Z2017 39),Z2995,Z3957⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4083 u109 109),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1285,Z2257,Z3500⟩,⟨(R u15 Z525 15),(R Z1494 u95 95),Z2597,Z3739⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1827 98),(R (R Z2802 u86 86) u114 114),Z3896⟩,⟨Z1063,Z2070,(R Z3092 u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4025,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,(R u98 Z2145 98),Z3221⟩,⟨⟨Z386,(R Z4129 u109 109),Z386,Z386⟩,Z1341,Z2331,Z3577⟩,⟨Z600,Z1533,Z2656,Z3797⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z2921,Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1203,(R (R Z2195 u47 47) u59 59),(R u63 Z3273 63)⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,(R Z2377 u109 109),Z3620⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1669 1) 34),Z2710,Z3831⟩,⟨Z936,(R u98 Z1950 98),Z2966,Z3942⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4065 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1260,Z2231,Z3445⟩,⟨Z495,(R (R Z1442 u84 84) u96 96),Z2511,Z3697⟩,⟨Z702,Z1781,Z2756,Z3874⟩,⟨(R u18 Z985 18),Z2037,Z3003,Z3981⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4097,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1293 18),Z2262,Z3524⟩,⟨Z536,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1838 98),Z2871,Z3901⟩,⟨(R Z1070 u86 86),Z2083,Z3111,Z4007⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z395,Z4133,Z395,Z395⟩,Z1355,Z2337,Z3589⟩,⟨Z611,(R (R Z1548 u86 86) u96 96),Z2671,Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R (R (R Z1230 u84 84) u86 86) u96 96),(R u111 Z2201 111),Z3319⟩,⟨⟨(R u65 Z440 65),Z4157,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,(R u127 (R u111 Z2414 111) 127),Z3641⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨Z960,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2972,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4071 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1267,Z2240,Z3467⟩,⟨Z504,Z1453,(R (R Z2537 u97 97) u114 114),Z3719⟩,⟨Z715,Z1799,Z2768,Z3880⟩,⟨Z1032,Z2054,(R Z3015 u114 114),Z3985⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4115,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u18 Z1306 18),Z2268,Z3539⟩,⟨Z547,Z1503,Z2624,Z3763⟩,⟨(R u16 (R u15 Z781 15) 16),Z1850,(R Z2883 u55 55),Z3907⟩,⟨(R u18 Z1081 18),Z2094,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1184,(R u98 Z2163 98),(R u63 Z3265 63)⟩,⟨⟨(R Z403 u80 80),Z4138,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2367,Z3595⟩,⟨Z615,(R u16 Z1620 16),Z2681,Z3810⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z2947,Z3932⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,Z1239,(R u111 Z2209 111),Z3328⟩,⟨⟨(R u65 Z447 65),Z4161,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1413,(R u16 Z2453 16),Z3670⟩,⟨Z650,(R u39 Z1751 39),Z2736,Z3858⟩,⟨(R Z964 u84 84),Z2011,Z2990,Z3952⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4076 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,Z2253,Z3491⟩,⟨(R u15 Z519 15),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R Z720 u80 80),(R u34 Z1810 34),Z2781,Z3884⟩,⟨Z1043,(R Z2060 u103 103),Z3085,Z3995⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4120,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u82 Z1323 82),Z2285,Z3545⟩,⟨(R Z560 u79 79),Z1510,(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R u16 (R u15 Z785 15) 16),(R u39 Z1866 39),Z2901,Z3912⟩,⟨(R u18 Z1094 18),(R (R Z2116 u97 97) u109 109),Z3194,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4020,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),(R Z3200 u61 61)⟩,⟨⟨Z382,(R Z4125 u109 109),Z382,Z382⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨(R u16 Z571 16),Z1520,Z2653,Z3792⟩,⟨(R u16 Z797 16),Z1888,(R (R Z2910 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2185,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1392 u95 95) u123 123),Z2374,Z3616⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2699 u84 84) u114 114),Z3827⟩,⟨Z926,(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,Z2226,Z3341⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,Z1430,(R (R Z2487 u80 80) u128 128),Z3684⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1765 39),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨(R u18 Z974 18),(R u39 Z2019 39),Z2997,Z3958⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4085,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1286,Z2258,Z3505⟩,⟨(R u15 Z529 15),(R (R Z1495 u95 95) u125 125),Z2598,Z3741⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1828 98),(R (R Z2804 u86 86) u114 114),Z3898⟩,⟨Z1064,Z2076,(R Z3093 u59 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4026,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,(R u98 Z2148 98),Z3222⟩,⟨⟨Z389,(R Z4130 u109 109),Z389,Z389⟩,Z1343,Z2332,Z3578⟩,⟨Z601,Z1536,Z2664,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z2922,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1208,(R (R Z2196 u47 47) u59 59),(R u63 Z3274 63)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,(R Z2378 u109 109),Z3632⟩,⟨(R u15 Z631 15),(R u34 Z1719 34),Z2719,Z3833⟩,⟨Z937,(R u39 Z1959 39),Z2968,Z3943⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4068 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1262,Z2232,Z3462⟩,⟨Z497,(R (R Z1446 u84 84) u96 96),Z2512,Z3706⟩,⟨Z704,Z1792,Z2757,Z3875⟩,⟨Z1023,Z2051,Z3004,Z3982⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4099,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1297 18),Z2265,Z3525⟩,⟨Z541,Z1500,(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1839 98),Z2878,Z3902⟩,⟨(R Z1072 u86 86),Z2086,Z3112,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z398,Z4135,Z398,Z398⟩,(R (R Z1363 u31 31) u59 59),Z2339,Z3591⟩,⟨(R Z612 u80 80),(R (R Z1552 u86 86) u96 96),Z2673,Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨Z172,(R Z4050 u96 96),Z172,Z172⟩,(R (R (R Z1234 u84 84) u86 86) u96 96),(R u111 Z2203 111),Z3321⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3649⟩,⟨Z637,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z961,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2977,Z3947⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4073 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1268,Z2249,Z3475⟩,⟨(R Z510 u66 66),Z1455,(R (R Z2538 u97 97) u114 114),Z3721⟩,⟨Z717,(R u34 Z1800 34),Z2776,Z3881⟩,⟨Z1037,Z2055,(R Z3016 u114 114),Z3986⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z4116,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u82 Z1316 82),Z2269,Z3540⟩,⟨Z548,Z1504,Z2630,Z3765⟩,⟨(R u16 (R u15 Z782 15) 16),Z1852,(R Z2884 u55 55),(R Z3908 u109 109)⟩,⟨(R u18 Z1083 18),Z2100,(R (R Z3120 u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4035 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,Z2166,(R u63 Z3266 63)⟩,⟨⟨(R Z404 u80 80),Z4139,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1370,Z2368,Z3596⟩,⟨(R Z616 u80 80),(R u16 Z1622 16),Z2690,Z3813⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u114 114),(R u98 Z1937 98),Z2948,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2211,Z3333⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1414,(R Z2456 u47 47),Z3677⟩,⟨Z652,(R u39 Z1752 39),(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨(R Z966 u84 84),(R u39 Z2013 39),Z2991,Z3953⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z4077 u96 96),(R Z268 u2 2),(R Z268 u2 2)⟩,Z1277,Z2254,Z3493⟩,⟨Z521,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R Z721 u80 80),(R u34 Z1811 34),Z2782,Z3885⟩,⟨Z1044,Z2064,Z3086,Z3996⟩⟩,⟨⟨⟨(R (R Z352 u79 79) u103 103),Z4121,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1325 82),Z2294,Z3550⟩,⟨(R Z561 u79 79),Z1513,(R (R Z2645 u119 119) u123 123),Z3784⟩,⟨(R u16 (R u15 Z786 15) 16),(R u39 Z1867 39),Z2904,Z3913⟩,⟨Z1129,Z2117,Z3195,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),(R Z3201 u61 61)⟩,⟨⟨Z383,(R Z4127 u109 109),Z383,Z383⟩,(R u82 Z1334 82),Z2329,Z3574⟩,⟨(R u16 Z572 16),Z1525,Z2654,Z3793⟩,⟨(R u16 Z803 16),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2912,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,(R (R Z2191 u47 47) u59 59),(R u63 Z3271 63)⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u95 95) u123 123),Z2375,Z3617⟩,⟨Z626,(R u34 (R u1 Z1666 1) 34),Z2700,Z3829⟩,⟨Z934,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,Z2227,Z3375⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1436,Z2488,Z3686⟩,⟨Z671,Z1770,Z2753,Z3868⟩,⟨(R u18 Z981 18),(R u39 Z2020 39),Z2998,Z3959⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1288,Z2259,Z3506⟩,⟨(R u15 Z530 15),(R (R Z1496 u95 95) u125 125),Z2610,Z3742⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1836 98),(R (R Z2805 u86 86) u114 114),Z3899⟩,⟨Z1065,Z2077,(R Z3094 u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u98 Z2151 98),Z3223⟩,⟨⟨Z391,(R Z4131 u109 109),Z391,Z391⟩,Z1344,Z2333,Z3579⟩,⟨Z606,Z1545,Z2665,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z2932,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u111 Z2197 111),Z3317⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,(R Z2379 u109 109),Z3635⟩,⟨(R u15 Z632 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨Z938,(R u39 Z1962 39),Z2969,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4069 u96 96) u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1264,Z2233,Z3463⟩,⟨Z498,Z1447,Z2513,Z3716⟩,⟨Z706,(R (R Z1794 u97 97) u103 103),Z2761,Z3877⟩,⟨Z1025,Z2052,Z3007,Z3983⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4101,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u18 Z1299 18),Z2266,Z3536⟩,⟨Z542,Z1501,(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z1840 98),(R Z2880 u55 55),(R Z3903 u96 96)⟩,⟨(R Z1074 u86 86),Z2088,Z3113,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4136,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1364 u31 31) u59 59),Z2351,Z3593⟩,⟨(R Z613 u80 80),Z1617,Z2678,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),Z1929,(R (R Z2938 u59 59) u61 61),(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1235,Z2205,Z3325⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1407,Z2435,Z3651⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3849⟩,⟨Z962,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2978,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4074 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1271,Z2250,Z3488⟩,⟨Z512,Z1464,(R (R Z2539 u97 97) u114 114),Z3722⟩,⟨(R Z718 u80 80),(R u34 Z1801 34),Z2778,Z3882⟩,⟨Z1038,Z2056,(R Z3017 u114 114),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z329,Z4118,Z329,Z329⟩,(R u82 Z1319 82),Z2275,Z3542⟩,⟨Z554,Z1507,Z2636,Z3771⟩,⟨(R u16 (R u15 Z783 15) 16),(R u39 Z1854 39),Z2897,Z3909⟩,⟨(R u18 Z1087 18),Z2106,(R (R Z3122 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2170,(R u63 Z3267 63)⟩,⟨⟨(R Z405 u80 80),Z4140,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1381,Z2369,Z3602⟩,⟨(R Z617 u80 80),(R u16 Z1623 16),(R (R Z2695 u84 84) u114 114),Z3817⟩,⟨Z917,(R u98 Z1938 98),Z2958,Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,(R u111 Z2214 111),Z3335⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1415,(R u111 Z2462 111),Z3680⟩,⟨(R (R Z666 u79 79) u109 109),Z1754,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨(R Z967 u84 84),(R u39 Z2014 39),Z2992,Z3955⟩⟩,⟨⟨⟨Z275,(R Z4078 u96 96),Z275,Z275⟩,Z1280,Z2255,Z3495⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨Z722,(R u34 Z1813 34),Z2787,Z3886⟩,⟨Z1046,Z2065,Z3087,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z353,Z4122,Z353,Z353⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨(R Z563 u79 79),Z1515,(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨(R u16 (R u15 Z787 15) 16),(R u39 Z1868 39),(R (R Z2906 u119 119) u128 128),Z3914⟩,⟨Z1130,(R u34 Z2119 34),Z3197,Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
