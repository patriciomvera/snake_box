import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1639532 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1071986469458493610) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 3482023) (lf 106113677861009) (lf 106113677861009)) (lf 1466419) (lf 1540279456911474758)) (node (node (lf 10403045515) (lf 139104933028053) (lf 10403045515) (lf 10403045515)) (node (lf 100617059377319) (lf 10469900316) (lf 100617059377319) (lf 100617059377319)) (lf 1414162721943142426) (lf 136903761928345)) (node (node (lf 10403111059) (lf 1949918) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649227) (lf 14362083414) (lf 102816082649227) (lf 102816082649227)) (lf 1745101) (lf 139103053717661)) (node (node (lf 6107389979) (lf 3522847) (lf 6107389979) (lf 6107389979)) (node (lf 792729753094504590) (lf 16241279088) (lf 792729753094504590) (lf 792729753094504590)) (lf 15906611405) (lf 1892455))) (node (node (node (lf 1204363) (lf 139104127393965) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 3416479) (lf 1400995) (lf 1400995)) (lf 102816619585683) (lf 119311441649815)) (node (node (lf 13624369291) (lf 136905641238745) (lf 13624369291) (lf 13624369291)) (node (lf 6715398561535624495238) (lf 11677728814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12550750362) (lf 121510733439179)) (node (node (lf 954862087250813074) (lf 991345) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8633859947400709554314) (lf 14630649946) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6912925767) (lf 14967070935)) (node (node (lf 981870491076804746) (lf 3506479) (lf 981870491076804746) (lf 981870491076804746)) (lf 1071952929991475342) (lf 1728595) (lf 1071984270166999206))) (node (node (node (lf 873787397950750854) (lf 16040911023) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482921) (lf 15369109520) (lf 1482921) (lf 1482921)) (lf 8929061900174174208146) (lf 66526963769431)) (node (node (lf 3154255887) (lf 16712007896) (lf 3154255887) (lf 3154255887)) (node (lf 15637815465) (lf 12214730806) (lf 15637815465) (lf 15637815465)) (lf 1630403) (lf 999920078253867162)) (node (node (lf 5838921751) (lf 794689) (lf 5838921751) (lf 5838921751)) (node (lf 1062946280693907596) (lf 917600) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15638012103) (lf 133606435250403)) (node (node (lf 990879889489084564) (lf 3473723) (lf 990879889489084564) (lf 990879889489084564)) (lf 106114751783081) (lf 14564368595) (lf 1908841))) (node (node (node (lf 11208417415) (lf 1666395090623021106) (lf 11208417415) (lf 11208417415)) (node (lf 1876149) (lf 10201333784) (lf 1876149) (lf 1876149)) (lf 100617327796375) (lf 136903762043093)) (node (node (lf 97317584773261) (lf 16980541660) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816082665643) (lf 12885819456) (lf 102816082665643) (lf 102816082665643)) (lf 1679555) (lf 53332555816989)) (node (node (lf 119307817394325) (lf 3408159) (lf 119307817394325) (lf 119307817394325)) (node (lf 1360113478899384334) (lf 1876080) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 981896882577490058) (lf 1876195)) (node (node (lf 19193348110) (lf 3391835) (lf 19193348110) (lf 19193348110)) (lf 106114751733905) (lf 16443449557) (lf 1049465172316979368)))) (node (node (node (node (lf 1204359) (lf 1062978719843958954) (lf 1204359) (lf 1204359)) (node (lf 88521156264080) (lf 3391859) (lf 88521156264080) (lf 88521156264080)) (lf 63225878470707) (lf 1540279456911474710)) (node (node (lf 11476787339) (lf 139104933028021) (lf 11476787339) (lf 11476787339)) (node (lf 127005875314855) (lf 1597603) (lf 127005875314855) (lf 127005875314855)) (lf 102816351084699) (lf 977398781112287384)) (node (node (lf 12013723795) (lf 1024121) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 14362214486) (lf 129205167055019) (lf 129205167055019)) (lf 1876181) (lf 139103053652125)) (node (node (lf 102814874558603) (lf 3408175) (lf 102814874558603) (lf 102814874558603)) (node (lf 1071953480082866342) (lf 16643981424) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 925793) (lf 1612345848116297766))) (node (node (node (lf 1335435) (lf 1067481769849749676) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 10939924496) (lf 1466531) (lf 1466531)) (lf 133603213631667) (lf 999917878962176198)) (node (node (lf 95118293082253) (lf 136905574121688) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486285992611741450374) (lf 11677859886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581232) (lf 121510733439131)) (node (node (lf 1237015) (lf 991329) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 1876064) (lf 11879686315) (lf 11879686315)) (lf 963880284776317062) (lf 14967062742)) (node (node (lf 1286173) (lf 3424567) (lf 1286173) (lf 1286173)) (lf 1450033) (lf 63228026216531) (lf 1044962122311188646))) (node (node (node (lf 10134560903) (lf 131407344877742) (lf 10134560903) (lf 10134560903)) (node (lf 1876137) (lf 9664593936) (lf 1876137) (lf 1876137)) (lf 12148170901) (lf 53332287348761)) (node (node (lf 139279) (lf 139104664527069) (lf 139279) (lf 139279)) (node (lf 1044931881915957384) (lf 12483035194) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1663171) (lf 999920078253801626)) (node (node (lf 100615582834823) (lf 3482023) (lf 100615582834823) (lf 100615582834823)) (node (lf 1433647) (lf 16241279072) (lf 1433647) (lf 1433647)) (lf 15638143177) (lf 8634112179769926238370)) (node (node (lf 990879889489084556) (lf 3506491) (lf 990879889489084556) (lf 990879889489084556)) (lf 97318524493969) (lf 14832804051) (lf 136904835915977))) (node (node (node (lf 13355901063) (lf 134156727894226) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631073954) (lf 10201464856) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 12282380454) (lf 136903762043081)) (node (node (lf 720655664502898824) (lf 16980476124) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 129204361732267) (lf 1597536) (lf 129204361732267) (lf 129204361732267)) (lf 1745091) (lf 139103053766869)) (node (node (lf 1269787) (lf 3440927) (lf 1269787) (lf 1269787)) (node (lf 1360112928808026126) (lf 16644874360) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1053954476615417994) (lf 1908965)) (node (node (lf 19193315342) (lf 3514795) (lf 19193315342) (lf 19193315342)) (lf 797232803100295312) (lf 14564368533) (lf 131407546245323)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 105563922071704) (lf 3506547) (lf 105563922071704) (lf 105563922071704)) (lf 102816619602099) (lf 1540279456911376406)) (node (node (lf 13624270987) (lf 9298262528114529304756) (lf 13624270987) (lf 13624270987)) (node (lf 100617059360903) (lf 1335392) (lf 100617059360903) (lf 100617059360903)) (lf 12550815914) (lf 1558296054712647706)) (node (node (lf 12013756563) (lf 1024113) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715851) (lf 136353804124246) (lf 129204361715851) (lf 129204361715851)) (lf 1026937276964864194) (lf 1135028616763703500)) (node (node (lf 120409073885339) (lf 3440943) (lf 120409073885339) (lf 120409073885339)) (node (lf 1071953480082866318) (lf 16912449648) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 794641) (lf 131407277777123))) (node (node (node (lf 1597579) (lf 16040943847) (lf 1597579) (lf 1597579)) (node (lf 1859747) (lf 13087408144) (lf 1859747) (lf 1859747)) (lf 8929061901273753084066) (lf 999917878962176150)) (node (node (lf 918820095555379338) (lf 16712106216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879653543) (lf 117659958689846) (lf 11879653543) (lf 11879653543)) (lf 1581216) (lf 121510733373595)) (node (node (lf 3691192343) (lf 925793) (lf 3691192343) (lf 3691192343)) (node (lf 11879686285) (lf 15435874400) (lf 11879686285) (lf 11879686285)) (lf 1035937878814244998) (lf 1859683)) (node (node (lf 121506840682651) (lf 3506487) (lf 121506840682651) (lf 121506840682651)) (lf 62125695688721) (lf 8929188018558074372242) (lf 1071984270166769830))) (node (node (node (lf 10134610055) (lf 1666395641519816754) (lf 10134610055) (lf 10134610055)) (node (lf 1482925) (lf 100065759117336) (lf 1482925) (lf 1482925)) (lf 16443154611) (lf 66526426882073)) (node (node (lf 385039) (lf 139104597410012) (lf 385039) (lf 385039)) (node (lf 1400875) (lf 12483166266) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 999919527894007962)) (node (node (lf 118209782145159) (lf 3514795) (lf 118209782145159) (lf 118209782145159)) (node (lf 1360113478899417126) (lf 16643981408) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 1663051) (lf 8929260084949279064226)) (node (node (lf 990878240020267148) (lf 3424599) (lf 990878240020267148) (lf 990878240020267148)) (lf 106114751783057) (lf 16443416787) (lf 136904835915945))) (node (node (node (lf 13356032135) (lf 2007157) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 12282380438) (lf 136903762043033)) (node (node (lf 792713258540826760) (lf 139104597410012) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102815948431499) (lf 1876163) (lf 102815948431499) (lf 102815948431499)) (lf 1679561) (lf 139103053766861)) (node (node (lf 3959660571) (lf 3473695) (lf 3959660571) (lf 3959660571)) (node (lf 97318524510375) (lf 15435956326) (lf 97318524510375) (lf 97318524510375)) (lf 14832738507) (lf 1941733)) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (lf 864788446912544912) (lf 16443482325) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 3449251) (lf 1368227) (lf 1368227)) (lf 133602945179827) (lf 122610110881943)) (node (node (lf 11476885643) (lf 2039929) (lf 11476885643) (lf 11476885643)) (node (lf 127005875364007) (lf 1335408) (lf 127005875364007) (lf 127005875364007)) (lf 12550815898) (lf 1558296054712582170)) (node (node (lf 14161240211) (lf 1024097) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022219) (lf 14630518874) (lf 129205167022219) (lf 129205167022219)) (lf 1630279) (lf 995415378645057692)) (node (node (lf 120409073868939) (lf 3457327) (lf 120409073868939) (lf 120409073868939)) (node (lf 1071953480082833550) (lf 138555109113976) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 925713) (lf 1071984270166999238))) (node (node (node (lf 1335443) (lf 16040943791) (lf 1335443) (lf 1335443)) (node (lf 1417385) (lf 9664462864) (lf 1417385) (lf 1417385)) (lf 8929043885775664726162) (lf 1777753)) (node (node (lf 918828892453707914) (lf 16712106200) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15637749927) (lf 12214599734) (lf 15637749927) (lf 15637749927)) (lf 12953452704) (lf 999920078253867210)) (node (node (lf 5838675991) (lf 925761) (lf 5838675991) (lf 5838675991)) (node (lf 15906250925) (lf 15704342624) (lf 15906250925) (lf 15906250925)) (lf 14564270279) (lf 63229100089443)) (node (node (lf 121506840682637) (lf 3391803) (lf 121506840682637) (lf 121506840682637)) (lf 106114751783085) (lf 8929206032956583854226) (lf 1071983720075411622))) (node (node (node (lf 11208351879) (lf 1666395641519685682) (lf 11208351879) (lf 11208351879)) (node (lf 1876141) (lf 117657945423896) (lf 1876141) (lf 1876141)) (lf 1396146124410372118) (lf 66526963769369)) (node (node (lf 88520417992845) (lf 16980541676) (lf 88520417992845) (lf 88520417992845)) (node (lf 58827831894059) (lf 12885688384) (lf 58827831894059) (lf 58827831894059)) (lf 1859779) (lf 1810525)) (node (node (lf 963853893275631750) (lf 3547567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1360113478899417102) (lf 16912449632) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 7181393995) (lf 8929278099347788546210)) (node (node (lf 19193348118) (lf 3490135) (lf 19193348118) (lf 19193348118)) (lf 106114751766673) (lf 14832836821) (lf 136904835670185))) (node (node (node (lf 11476770955) (lf 139104933028083) (lf 11476770955) (lf 11476770955)) (node (lf 56628540203047) (lf 10469769244) (lf 56628540203047) (lf 56628540203047)) (lf 12282282134) (lf 136903762026649)) (node (node (lf 792721505079378056) (lf 1958111) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 129205167038635) (lf 1597552) (lf 129205167038635) (lf 129205167038635)) (lf 1745097) (lf 139103053766813)) (node (node (lf 6107144219) (lf 3490079) (lf 6107144219) (lf 6107144219)) (node (lf 131403519221927) (lf 15704391786) (lf 131403519221927) (lf 131403519221927)) (lf 15906480331) (lf 2007269)) (node (node (lf 106113677893777) (lf 3539303) (lf 106113677893777) (lf 106113677893777)) (lf 864788446912512144) (lf 1761367) (lf 1071986469458690218)))))
set_option maxRecDepth 65536 in
private def p1639532 : Prog := (q (q (q (q (q (q (q (q (w 0x3b614780ed0551 0x992174c16305a9 0x9f613e8265850e 0x982175c06100ed) (w 0x30c074425784ae 0x98604f80d48187 0xa06133828104b9 0x802176c0b701ad)) (q (w 0x9ba012c0e5004a 0xaec008426f8512 0x94c13342a5854a 0x7740ef823685df) (w 0x9d6143827485e3 0x3bc097428784b6 0xbd60de814485e7 0x8ba12ac25504bd))) (q (q (w 0x87c117419d833a 0x49c013812484bf 0xbe6144827885ef 0xb52115c21f0455) (w 0xba2121c2470486 0x99413542498492 0x94c12e807a84cb 0x4dc0f7425384ce)) (q (w 0x94c06c42678262 0x2ae04380aa84a7 0x924168824b05c5 0x76c0ef822c8493) (w 0xb8e032808284d7 0xa0a06dc26501b5 0xa2413142658512 0x2340ec81d485d3)))) (q (q (q (w 0xbee10e823883ab 0xa0a0ddc1bb05e9 0x5d40b6428385d2 0xbd60bb814485d3) (w 0x3f607f808f01f9 0x74a07fc1f10459 0x53c0a541d383b2 0x6d40ae81b08297)) (q (w 0xa26144825885fb 0x9e203ec07d0259 0x17c0d342798512 0x17403b428982ae) (w 0xaac0b182a885ff 0x60c143807a8557 0x9de13d8276850f 0x6360c5801b0319))) (q (q (w 0x5360c6814d0315 0x46c08e80190155 0x9ee1068240831b 0x482180c21f0469) (w 0x2bc0fc430380c2 0xc1603081a6815f 0x46a183c21f046d 0x752184c11d0032)) (q (w 0x2340e941d5826e 0x446045811083a7 0x892054c0870151 0x2340eb41df83be) (w 0x43e045810e83af 0x3220b7c13502dd 0x4cc0ac40c98112 0x5b609a816c82b3))))) (q (q (q (q (w 0x82a086c08b0219 0x4cc0ad420b83ba 0x56e0ed81f88267 0x52a0fcc13505d1) (w 0x21c008414b8262 0x2360468010810f 0x42044c0890021 0xa9c008408b8116)) (q (w 0x461458010844b 0x26a002c0050135 0x3c04d400b8016 0x26e151809a801f) (w 0x75a0e9c13703a5 0x4dc04641d783b2 0x26e15e809a811b 0x42112c2bf0449))) (q (q (w 0x140454011851a 0x9c064428b8016 0xa3613c8078804f 0x512151c2210471) (w 0x9020e0c1c10386 0x18c09442a78392 0x11c0b642bd818e 0x32c01340478366)) (q (w 0x2fc09442e9824e 0xc3609981b28617 0x7a40f3801d0151 0x66c0cc8144803b) (w 0x6840cf81448153 0x11e02381ae8333 0x8b20cfc2070475 0x88c11c41a18446)))) (q (q (q (w 0x4a4022810e835f 0x8340ea41e7824a 0x1de0268076861f 0x8da188c0b102b5) (w 0xa8c0a24313840e 0xc56028807a8547 0xbaa18bc07f0259 0x9dc142431980a2)) (q (w 0xc6e10e8216850b 0x60a18ec1410415 0x5ac0c0418382d6 0x13c0b582868303) (w 0xc7e111822e850f 0xa2602f828d0511 0x77a146c0cf046d 0xaba190c22d02f2))) (q (q (w 0x4a2191c2b102c6 0x5c410d432580ca 0x114092417182f2 0x45408740458252) (w 0x22e021808a864f 0xb3a194c167051d 0x71a195c2b3016e 0xcb611c823702c2)) (q (w 0xb6a197c103042d 0x27c16642db84d6 0xcce10282368663 0x4d40a281530459) (w 0x5c410f821b0666 0x5c40ee830682e3 0xa4a0b8c21f045e 0xb5a0b2c2d102ca)))))) (q (q (q (q (q (w 0x58c1944245848a 0xb9412382d08667 0x9160b18244848f 0x58c15c42e5848e) (w 0xabe19882ae8573 0xb02198c16302c9 0xb7219ac2c302c6 0x3bc145433782c6)) (q (w 0x584105433981e2 0x7fa19dc239046e 0x58c16441ff840e 0x6d417e8132867b) (w 0x7b610681ec8267 0x30a106c0cb0251 0xca416840c3841e 0x39a19fc33105fb))) (q (q (w 0x22c11f80150032 0x2ba1a0c11f0236 0xd0e116822f02a6 0x5e409f80af0461) (w 0x69a057c34303be 0x92c173415782ae 0xa620bcc24305ae 0xb520c8c191032a)) (q (w 0x6460c8829d0326 0xb141608197052d 0x5440a641918322 0x58c14d414d8316) (w 0x65e077812a832b 0x442011c02301c5 0x38e08f811b0086 0x39a012c0c50049)))) (q (q (q (w 0xa1410c40238046 0x8c2062c16b0306 0x6420a8c18b02a2 0x75a0c8c18f0462) (w 0x3c14541a7826e 0x96107802483af 0xd0a0a8c19b02a1 0x26c0eb421984d6)) (q (w 0x90e0e781e283af 0xe08880030155 0x862055c015023d 0x92e08f8111814e) (w 0xb4c16381830581 0x10602081268307 0x232013c027024d 0x764002800b001e))) (q (q (w 0xa1608281d6811b 0x4aa145c0dd0255 0xa403440f181e2 0x80a014c0450252) (w 0xa12022c201061e 0x472101c0f701f2 0x6b4014429d850a 0x8840bb822e8053)) (q (w 0x5e00b80aa858b 0x2ae085810503bd 0x492074c0a501d1 0x29c08d41df8212) (w 0x47c0518284814f 0xc8411842d5823a 0x3c002808885af 0x85414180d48113))))) (q (q (q (q (w 0xa0e10f822c842b 0xa5e028804d052d 0x2c00780050549 0xa5402782ac85cf) (w 0x2c008404f852e 0xa5616582e68023 0x1ea05fc0bf03fd 0x5ac19741ff806a)) (q (w 0x1840188078852f 0xb2e0608124855b 0x5c2173c21f0471 0x6ec11c41d183a2) (w 0x7b40d381ea861f 0xa0614080d68643 0x2be10c8115015d 0xc42011c0230681))) (q (q (w 0x45612f828302a6 0x88c0ad8153045d 0x88c19d415b8342 0x7ec0234219812a) (w 0x29401143118442 0xa140934023800e 0xcbe0188252814b 0xb7a170c16305c1)) (q (w 0xc6c117434182c6 0x836106812a8637 0xa121a1c0810661 0xd4155434581e2) (w 0x5dc0a981a2868f 0x39a1a4c22f045a 0x222073c0f30142 0xa4a044c09b0016)))) (q (q (q (w 0x2b400e40f38062 0x9e01381248697 0xb42128c2510571 0x93e12882b7049e) (w 0x1400580870235 0x75c0448124810f 0x6e60dc828884a3 0x46002800f0021)) (q (w 0x45a043c1d7010d 0x3c11240db81b6 0x512005c00b000a 0x2dc181428983ee) (w 0x2260658088856f 0x90a15cc3430259 0xae41274243813e 0xc0e02e80788573))) (q (q (w 0xae4096808105f9 0xb7a1a1c24f0573 0x21a05bc2b5016e 0x3ea007c09b001e) (w 0xcfa043c091012a 0xa0c071409b81ee 0x2a051c0a303ea 0xa44008400b85b2)) (q (w 0x1e413c81568023 0x55e018828680f3 0x4aa148c0f70255 0xa3419d434d8406) (w 0x47c0568284851b 0xd3e178812b023a 0x52e00d81890295 0x38a0c4c0cf01f5))))))) (q (q (q (q (q (q (w 0xb0a001c18d0006 0x8a0c6c29b0326 0x10c0204023847e 0xa601481288083) (w 0x28a021c26b015d 0x50418640a38122 0x2be099816d02e6 0x322043c0870255)) (q (w 0x4d410d41338196 0xc3606982128327 0xd4615a81630565 0xa920b2c07f02c9) (w 0x4aa152c22502c6 0x954156435381ea 0x46c06e8124855b 0x2f405240dd850a))) (q (q (w 0x6fc0d840a58252 0xd560328074817b 0x4c609a81310315 0x11e0a0815f008d) (w 0x692017c0cd005d 0x186175827900c2 0xb3a0afc33d058d 0x1fc194418b8682)) (q (w 0x76c00e407f825a 0x92200ec1d90126 0xcb2049c2e504be 0x924172821f02ee) (w 0xbc40e041778126 0x9240cd82e502ee 0x4ec0e240938126 0x87c12441398272)))) (q (q (q (w 0x4dc09a821b0272 0x13412940938126 0x17e02f8076826b 0x1de094820d0191) (w 0x4e616e809f0561 0x64a00ac01501d1 0xac04240e9826e 0xa0403d402b807a)) (q (w 0xfa09bc031007b 0x164024402b8056 0x1d4039817b0226 0x240948127003e) (w 0xa4022403f80c6 0x42409180ae8053 0x1ce0ae815880b3 0x2be161816b0591))) (q (q (w 0x44e04f81030429 0x4aa0acc1e503a5 0x2640cb80f101ba 0x3761a181a28133) (w 0x93a0bbc12d049d 0xb640928285032e 0x2e414e417b8142 0x28605082d902f6)) (q (w 0x47a05cc28b03bd 0xce412740a18142 0xb6415f802101c2 0x46a010c129024a) (w 0xafc04582250172 0xd1408d408b8142 0xb640cb808b0032 0x8200cc24f0142))))) (q (q (q (q (w 0x41400c80c10012 0xb2c00c40218236 0x6601080a10232 0x2640cb80f10021) (w 0x61c06e4011849e 0x22e08482a48043 0x39c00881670031 0x41401180150112)) (q (w 0x9ac11f808b002e 0x6fc03280708023 0xd5200ac03b005e 0x540428039037e) (w 0x934149401581f2 0x93405782168033 0x9d4192818305c2 0x96412d80b504ca))) (q (q (w 0xaac01a807b007a 0x63c07e812d0106 0x72a011c0eb043a 0x5c0598023002a) (w 0x560a9822d027a 0x8ec01d806d0109 0x22406780cd0252 0x8e082834d0056)) (q (w 0x624041806d0475 0xae106812b025a 0x160028023049e 0x4040a982d7002a) (w 0x5c08c804b0216 0x44135801300aa 0x22c029813f0092 0x1200ac1050212)))) (q (q (q (w 0x8bc11880ab03ee 0x9ac0098017002a 0x22c029813f0022 0x80c1714005820a) (w 0x93c0958077025a 0x72c008826b00a6 0x75a009c08b00aa 0x2fc09581910162)) (q (w 0x96c13a82e5030a 0x4140a481ff049e 0x754029826b0096 0xb3200ac10b00aa) (w 0x5419a4023866e 0x8fc00980550046 0x4604580110556 0xc2c0dd81c100d1))) (q (q (w 0x3141634013833e 0xb9200ac2d30582 0x7d40d3808d0026 0x1400881ef0642) (w 0x424085823f04d6 0x6c0038119020a 0x7ec11a40058116 0x460d881b303f2)) (q (w 0x5b409481fd0369 0x112008c011058a 0x4e1a48233035a 0x4c11d83110471) (w 0x8ea008c0110246 0x7cc0dd82a3008e 0x4418681a703d6 0x42c135824105ca)))))) (q (q (q (q (q (w 0x14c00381190212 0x22c002801b00aa 0xce402c80e08023 0x414084810b0186) (w 0x1c08c826b0556 0x140458055002e 0x4aa002c24f0022 0x99418d40118672)) (q (w 0x1ec1438259031e 0xb1c147816b0062 0x4e16982c10532 0xb0c0c681570525) (w 0xb84126829b0592 0xaac09582030026 0x42c002804b0202 0x9ac008805300aa))) (q (q (w 0x4140458007049e 0x66402b40058212 0x4412740078152 0x9ac00681050212) (w 0x5d40b74011800a 0x4600882aa8027 0x70403a83430091 0x5e135823103ee)) (q (w 0x5c00381c3007d 0x23c00f833b0442 0xaf403180a50252 0x5e135800d0002) (w 0xc8410980c70089 0x5740b0832d0452 0x84a00dc141037a 0x8ec11482050642)))) (q (q (q (w 0x84120801b0472 0x1c0a5813d0282 0x93a000c00d0002 0x6e05880078256) (w 0x9ac082820903ae 0x33c003401f8462 0x5c000801f0416 0x9ac00880d3020a)) (q (w 0x42c0848119000a 0x81414481d6803f 0x3411d801f033e 0x411782210462) (w 0x440698105002e 0x42408c800504d6 0x31c014400d8216 0xb7c03c82c8803f))) (q (q (w 0xb3c03c82c68043 0x19c01a802102c6 0x7c0db812900b6 0x9ac000822f0466) (w 0x34c00b800d0232 0x1408481050022 0x6c052400d8216 0x4118800d0246)) (q (w 0x414084810b002e 0x34c13580050232 0x10a000c2e50022 0x4085811f05aa) (w 0x4ac101802a800b 0x65c1a18097011e 0x4124400d85ca 0x5e4008c00d069e))))) (q (q (q (q (w 0x89c16d8004802f 0x160068011002e 0xc2417b80410549 0x24a002c005023a) (w 0xbf2006c23f054e 0x4ac07a833106a6 0x5e135800e8023 0x6e056811501c5)) (q (w 0x3c172812b0146 0x3e11382db000a 0x7e007829105f9 0x8614780ed065d) (w 0x36416482ad04d1 0x38c01881bf013a 0xc1c11d82930106 0x4ac07580cf01ee))) (q (q (w 0x9341a182e5056a 0x44155801f02ee 0x4aa007c00f000a 0x3c124401f81f2) (w 0xb140e481c6801f 0x8e418b82050692 0x88c10c8087046e 0x441a1824905ca)) (q (w 0x87c146400f801e 0x46c000811e8053 0x4fc110830e8003 0x3e007824e8057) (w 0x532015c1430055 0x4ec015402f8262 0xe617882508057 0x364001809d0001)))) (q (q (q (w 0x4ac15580eb022a 0x23c04a8249032e 0x93414883288007 0x24400d82488077) (w 0x2b406f80fa8037 0x924000812b0482 0xfe0ad82948003 0x92401f801f0665)) (q (w 0xec12281e1049a 0x10e05182488083 0x10a00bc0170491 0x93400782cd0002) (w 0x600b801f002e 0x68c13d831d0479 0x924040800f0692 0xc3c0e68014803f))) (q (q (w 0x99c080810703de 0x844053804b0296 0x7c043824b0222 0xc7c0ad81f3031e) (w 0x404882230342 0x934124822705b6 0x10c00d400182fe 0x914000812c802b)) (q (w 0xfa000c03b0082 0x20a00dc2490036 0xbb40ce82a901ea 0x9ec00b82cf0446) (w 0xacc124801b0086 0xbb4167401b81d6 0x65c00182ab04f6 0xbbc09580eb0036)))))))) (q (q (q (q (q (q (w 0xacc160830304ba 0x14126800f05ca 0x60bb806b0002 0x4ac17e80f5068d) (w 0xaaa000c001049a 0xcc149803506a6 0x5c00a812a8007 0x541488330802b)) (q (w 0xb2200ac00105a2 0x9ec18782df0372 0x68418f815b02a6 0x3c00a80910446) (w 0x92411382db05a2 0x140008003057e 0xa7a000c001048e 0xe000824d00fe))) (q (q (w 0x5dc00181650541 0x26c09540018002 0xb9400682e68007 0x66411840058492) (w 0x99417d8296801b 0x560028240801f 0x86c0b981ab038d 0x45409540178472)) (q (w 0x7e17082d28037 0xce05880ad03d9 0xaac12682af0041 0xac409c80da8043) (w 0x86155802101e6 0x6a01dc1950531 0x87c19d801b83a2 0x404010403f8006)))) (q (q (q (w 0x53c0368033024e 0x13c11881a30106 0x2d4058817d0022 0xc01c812b01f2) (w 0xfc00081e7025a 0x2408740218446 0x79c01080270192 0xc00880010446)) (q (w 0xa3a010c349007e 0x4dc00c4027826e 0x6bc0f380b5004e 0x4402780010556) (w 0x3e4075803f0002 0x840d780390256 0x21c0f340118006 0x419140198002))) (q (q (w 0xae400882488043 0x2dc126832a8023 0x4bc01481e6804f 0x9c17282490432) (w 0xce05a824f0002 0x2a400b81590455 0xb9c074816100da 0x79c00a821f060e)) (q (w 0x44094821905e2 0x93c00082e50492 0x560138033016a 0x3fc130827d0485) (w 0xc9c0048132802f 0x4146821903ce 0x432013c029049e 0x92401480270432))))) (q (q (q (q (w 0xb94069824f0002 0x4d401d4027800e 0xe617481248067 0xfe150824d053d) (w 0xadc02e815f017a 0x48410b805b02d2 0xa400f83510206 0x40c582490646)) (q (w 0x9bc146821d047e 0x3ac06b826304ca 0x9c0038039002a 0x106172824f01a6) (w 0x2e005824d0529 0xc4147824d01e5 0x3dc07c800a8063 0xd40204043849e))) (q (q (w 0x44c10e80168083 0xd2c0f44017839e 0xec026803c808f 0x88c021807d0062) (w 0x1260758015049e 0xd4402e803f051a 0x12e06980270072 0x70411e83170311)) (q (w 0x126069824f0092 0xea027c0430061 0x60419a819d00be 0xc3c0af822f031e) (w 0x7cc024803f003e 0xa40d3804703ea 0x40698041003a 0x88c027401d849e)))) (q (q (q (w 0x7bc1338147003a 0x9dc06b80d5013a 0x9c413982ef04aa 0x5c011804b0242) (w 0x10400a83510206 0xa40d3801f01d6 0x4ac06980270072 0x93a00ac18b049e)) (q (w 0xaea00ac0150042 0x92200bc2bf049a 0x18200ac2e5002a 0xbd2007c00f036e) (w 0x8dc11c8153040a 0x7b200ec223045a 0xd40194021829e 0xa60498300804f))) (q (q (w 0xc7c11880b10015 0x81c10280a90067 0x5c172801503ba 0xce01982e48073) (w 0xcc00e8043067d 0x54172801704d6 0x51400981508083 0x114039815d0012)) (q (w 0xc4c065823b0442 0xe40148041012e 0x541728017000e 0x55418283508013) (w 0x964022801905f2 0xd401e807b016a 0x8ec11181b70086 0x5417280d3046e)))))) (q (q (q (q (w 0x93c0008323009a 0x57c01c80eb0076 0x4ac00480050686 0x340134005849e) (w 0x32c02281a9005e 0x6ec0de819b0066 0x3ac01c823b060e 0x8c04f82f1000e)) (q (w 0xc8c00281c904f6 0xb9400b824f0002 0xc1274005802a 0x1440b5800e8007) (w 0xcd4191831904b2 0x1400883510002 0x1e0af824f05ca 0x78c13f82570631))) (q (q (w 0x8c0e681f1013e 0x7c0e881710506 0x54191815f000e 0x441a88001066a) (w 0x1e12782e5000a 0x93c172801b0029 0xc418b803e8013 0x441a8831505fe)) (q (w 0xcd4191805105ca 0x9541278001000a 0xcd4028811704da 0xd44004801f0206) (w 0xc8c17280050022 0x27c004c24f0002 0x93c00083230046 0x3740f980208003)))) (q (q (w 0x93c095802b0066 0x2404e8003000a 0x1c17280150002 0x86400540018492) (w 0x415580ef01e2 0x93c095824f0492 0x92400e831e8007 0x2c00b800305e2)) (q (w 0x4155824f01e2 0xdc0ae802c800b 0x94100823b00de 0x2ec10380e501a2) (w 0x83c00282f301de 0x93c00082ab0006 0x5ca 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639532 : (runProg 5 (evenMask 217) (s1639532,get4 s1639532 0) p1639532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h92 h94 h95 h103 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u82 := Z884
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u66 := Z3894
  have good : Claims4 f s1639532 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z2750 u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,Z3830,Z820,Z820⟩,Z1235,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u65 Z231 65),Z3003,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z948,(R Z3957 u120 120),Z948,Z948⟩,(R (R Z1473 u31 31) u61 61),Z2269⟩,⟨⟨(R u65 Z443 65),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1063,(R Z4115 u112 112),Z1063,Z1063⟩,(R u98 Z1739 98),Z2374⟩,⟨⟨(R u15 Z634 15),Z3467,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1176 u95 95),(R Z4162 u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u98 Z1948 98),Z2594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3875,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1273,Z2205⟩,⟨⟨(R u65 Z238 65),Z3111,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z964,(R Z4025 u112 112),Z964,Z964⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2307⟩,⟨⟨(R Z509 u66 66),(R u64 (R u63 Z3269 63) 64),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1072,(R Z4129 u120 120),Z1072,Z1072⟩,(R u39 Z1763 39),(R u127 Z2420 127)⟩,⟨⟨(R Z666 u79 79),Z3542,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1181 u95 95),Z2064,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u127 Z2850 127),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z907 82),Z3911,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1286,Z2229⟩,⟨⟨(R u15 Z308 15),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1009 82),(R Z4046 u120 120),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 (R u65 Z1689 65) 98),(R Z2325 u125 125)⟩,⟨⟨(R u15 Z531 15),(R u64 (R u63 Z3274 63) 64),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1126 u94 94),(R (R Z4137 u112 112) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u98 Z1828 98),Z2525⟩,⟨⟨(R Z720 u94 94),Z3594,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1213,(R u98 Z2145 98),Z2647⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2938 u59 59) u61 61),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z914 82),(R Z3931 u112 112),(R u82 Z914 82),(R u82 Z914 82)⟩,Z1381,Z2252⟩,⟨⟨Z393,(R (R (R Z3226 u94 94) u125 125) u128 128),Z393,Z393⟩,⟨Z1051,(R Z4075 u120 120),Z1051,Z1051⟩,(R u98 Z1731 98),Z2333⟩,⟨⟨Z604,Z3462,Z604,Z604⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z4146 u120 120),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R Z1900 u103 103),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3735,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,Z1225,(R u98 Z2157 98),(R Z2696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2751 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z3835,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1248,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u65 Z232 65),Z3004,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z952,Z3992,Z952,Z952⟩,Z1490,(R Z2271 u112 112)⟩,⟨⟨(R u65 Z446 65),(R u64 (R u63 Z3265 63) 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1064,(R Z4120 u120 120),Z1064,Z1064⟩,(R u98 Z1742 98),Z2375⟩,⟨⟨Z652,Z3538,Z652,Z652⟩,⟨(R Z1177 u95 95),(R Z4163 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u40 (R u39 Z2019 39) 40),(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2802 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3899,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1274,(R Z2217 u123 123)⟩,⟨⟨Z287,(R (R Z3118 u123 123) u128 128),Z287,Z287⟩,⟨Z966,(R Z4030 u120 120),Z966,Z966⟩,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2309⟩,⟨⟨Z512,(R u64 (R u63 Z3270 63) 64),Z512,Z512⟩,⟨(R u82 Z1103 82),(R Z4134 u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z1794 u103 103),(R (R (R Z2430 u79 79) u103 103) u112 112)⟩,⟨⟨Z671,Z3575,Z671,Z671⟩,Z1182,Z2076,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2855 u103 103) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z909 82),(R Z3914 u120 120),(R u82 Z909 82),(R u82 Z909 82)⟩,(R u82 Z1322 82),Z2230⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3220,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1021 u92 92),(R Z4056 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u98 (R u65 Z1692 65) 98),(R Z2326 u125 125)⟩,⟨⟨Z546,Z3335,Z546,Z546⟩,⟨Z1129,(R Z4138 u112 112),Z1129,Z1129⟩,(R u98 Z1839 98),Z2537⟩,⟨⟨(R Z721 u94 94),Z3595,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1214,(R u98 Z2148 98),Z2681⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2959 u123 123) u125 125),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z3936 u120 120),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2257⟩,⟨⟨(R Z401 u104 104),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1053,(R Z4086 u112 112),Z1053,Z1053⟩,(R u98 Z1732 98),Z2361⟩,⟨⟨Z618,Z3463,Z618,Z618⟩,⟨(R (R Z1155 u31 31) u55 55),Z4150,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,(R Z1901 u103 103),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3763,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,(R Z1231 u120 120),(R u98 Z2158 98),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z3840,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,Z1262,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u65 Z233 65),Z3016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z960,(R Z4000 u112 112),Z960,Z960⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u65 Z449 65),(R u64 (R u63 Z3266 63) 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1065,Z4122,Z1065,Z1065⟩,(R u98 (R Z1745 u66 66) 98),(R Z2376 u112 112)⟩,⟨⟨Z654,Z3539,Z654,Z654⟩,⟨(R Z1179 u95 95),(R Z4164 u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u40 (R u39 Z2020 39) 40),Z2621⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z2843 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3905,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1283,(R Z2219 u123 123)⟩,⟨⟨(R Z295 u66 66),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z997 82),Z4039,(R u82 Z997 82),(R u82 Z997 82)⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2311⟩,⟨⟨(R u15 Z518 15),(R u64 (R u63 Z3272 63) 64),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1114 82),(R Z4135 u112 112),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R Z1795 u103 103),Z2488⟩,⟨⟨Z701,Z3578,Z701,Z701⟩,Z1192,Z2114,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2934 u59 59) u61 61),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z910 82),Z3923,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u82 Z1323 82),Z2233⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z3224 u125 125) u128 128),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1023,(R Z4061 u120 120),Z1023,Z1023⟩,(R u98 (R u65 Z1694 65) 98),(R Z2328 u125 125)⟩,⟨⟨Z558,Z3337,Z558,Z558⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z4139 u112 112),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,Z1852,Z2538⟩,⟨⟨(R Z722 u94 94),Z3719,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1216,(R u98 Z2151 98),Z2682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2965,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z917,Z3938,Z917,Z917⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2259⟩,⟨⟨(R Z402 u104 104),(R (R Z3229 u94 94) u128 128),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1057,Z4090,Z1057,Z1057⟩,(R u98 Z1735 98),Z2363⟩,⟨⟨(R u15 Z621 15),Z3464,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1156,(R Z4154 u120 120),Z1156,Z1156⟩,(R u98 Z1936 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z815,Z3787,Z815,Z815⟩,(R Z1232 u120 120),(R u98 Z2160 98),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z3861,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1265,Z2203⟩,⟨⟨(R u65 Z237 65),Z3071,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z961,(R Z4010 u120 120),Z961,Z961⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u65 Z450 65),(R u64 (R u63 Z3267 63) 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1069,(R Z4124 u112 112),Z1069,Z1069⟩,Z1746,(R Z2377 u112 112)⟩,⟨⟨Z664,Z3540,Z664,Z664⟩,⟨(R Z1180 u95 95),Z4167,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u40 (R u39 Z2021 39) 40),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z2847 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z906 82),(R Z3909 u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1285,Z2223⟩,⟨⟨(R Z298 u66 66),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1000 82),(R Z4041 u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2323 u125 125)⟩,⟨⟨(R u15 Z519 15),(R u64 (R u63 Z3273 63) 64),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1115 82),(R Z4136 u112 112),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 Z1827 98),Z2499⟩,⟨⟨Z712,Z3591,Z712,Z712⟩,Z1210,Z2115,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2935 u59 59) u61 61),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z912 82),Z3929,(R u82 Z912 82),(R u82 Z912 82)⟩,(R (R Z1367 u31 31) u59 59),Z2242⟩,⟨⟨Z381,(R (R (R Z3225 u94 94) u125 125) u128 128),Z381,Z381⟩,⟨Z1038,(R Z4070 u112 112),Z1038,Z1038⟩,(R u98 (R u65 Z1695 65) 98),Z2329⟩,⟨⟨(R Z560 u79 79),Z3339,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z4140 u112 112),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R u39 Z1866 39),Z2539⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3722,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,Z1222,(R u98 Z2154 98),Z2693⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2992,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z935,(R Z3952 u112 112),Z935,Z935⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2265⟩,⟨⟨(R Z404 u104 104),(R u127 Z3260 127),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1058,(R Z4096 u120 120),Z1058,Z1058⟩,(R u98 Z1736 98),Z2365⟩,⟨⟨(R u15 Z622 15),Z3465,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1162,(R Z4158 u120 120),Z1162,Z1162⟩,(R u98 Z1937 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z817,Z3792,Z817,Z817⟩,(R Z1233 u120 120),Z2170,(R Z2748 u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639532 ok1639532)
