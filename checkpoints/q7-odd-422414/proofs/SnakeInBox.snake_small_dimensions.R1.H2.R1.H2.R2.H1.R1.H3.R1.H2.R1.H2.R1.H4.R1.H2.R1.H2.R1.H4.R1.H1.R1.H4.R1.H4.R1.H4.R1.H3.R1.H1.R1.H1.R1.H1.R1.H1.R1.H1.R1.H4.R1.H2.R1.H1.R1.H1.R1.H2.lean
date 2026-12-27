import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688749) (lf 8929206034056095482002) (lf 139104597409980)) (node (lf 3154239495) (lf 100617260679318) (lf 51133398212635) (lf 3309923)) (node (lf 7969822186296669536392) (lf 1581121) (lf 128108608413863) (lf 131951865233436)) (node (lf 88858040197222780681601030) (lf 129207314768011) (lf 132507057856689) (lf 131954281152576))) (node (node (lf 4765048839) (lf 105564995960976) (lf 16443416725) (lf 3293463)) (node (lf 1812127763) (lf 12416639129) (lf 8389369947) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 1859779) (lf 108807751488355205353373736) (lf 16643981347)) (node (lf 3288670217) (lf 14832771277) (lf 133605898215603) (lf 16241942642))) (node (node (lf 1138699) (lf 16308920467) (lf 14430134423) (lf 3211569)) (node (lf 10537345173) (lf 32989308600346) (lf 1135028616763703452) (lf 133050571571216)) (node (lf 14832607389) (lf 6912794631) (lf 129207851638955) (lf 102266795671606)) (node (lf 129205167022219) (lf 663625) (lf 16980549875) (lf 131956025983066))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 118207768879251) (lf 68723570860061) (lf 128658297348290) (lf 131951596797976)) (node (lf 12886147216) (lf 14027399367) (lf 139104396091627) (lf 117660227125306)) (node (lf 25841409253391) (lf 63228026216531) (lf 136905641107641) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 7852433491) (lf 3162371)) (node (lf 79174434898054) (lf 66524816023607) (lf 50033282596890) (lf 3309929)) (node (lf 3959660571) (lf 4362534960) (lf 1044962122311188646) (lf 11677319203)) (node (lf 127005875364007) (lf 5436448843) (lf 132506990543024) (lf 14362001475))) (node (node (lf 10134610055) (lf 32439284424723) (lf 48934106587159) (lf 3195173)) (node (lf 5570256915) (lf 136901614297241) (lf 6241820701) (lf 95667175669776)) (node (lf 120407060603019) (lf 1646787) (lf 136905372803273) (lf 105564793733166)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 133605831098546) (lf 16913031292))) (node (node (lf 2885902347) (lf 133603213598867) (lf 5973401685) (lf 3309875)) (node (lf 30238247673875) (lf 102816351084699) (lf 1786070) (lf 10200834072)) (node (lf 213014) (lf 1035945575462789314) (lf 129207784521898) (lf 117659958689846)) (node (lf 1053944579064422538) (lf 7583965261) (lf 16712114389) (lf 15435874405))) (node (node (lf 112159850864778) (lf 30239992635415) (lf 119311441666201) (lf 3342663)) (node (lf 118209782145171) (lf 11658900734477227884572) (lf 860261) (lf 10469269532)) (node (lf 811043) (lf 14564335817) (lf 131957302051020) (lf 128655343566906)) (node (lf 26391433494542) (lf 102157552558725185994768402) (lf 136904768684216) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 7852499029) (lf 3260675)) (node (lf 360314359609671688) (lf 35737953443865) (lf 121510733439131) (lf 3309933)) (node (lf 50031738724379) (lf 106115490054320) (lf 66528037642343) (lf 1597475)) (node (lf 126456052433063) (lf 7315529805) (lf 64329148555347) (lf 1597541))) (node (node (lf 13355901063) (lf 11289668611578869858322) (lf 48384350765078) (lf 3326245)) (node (lf 10403111059) (lf 136902151184537) (lf 105181121517887267174711324) (lf 9664225296)) (node (lf 837755303000948874) (lf 1745097) (lf 1925227) (lf 119858445107246)) (node (lf 58827831894059) (lf 5033746447) (lf 68727329415253) (lf 128657222615126))) (node (node (lf 11476770955) (lf 2007219) (lf 5973401625) (lf 3309881)) (node (lf 47832447000599) (lf 846779546229620890) (lf 753744) (lf 105563317338136)) (node (lf 10537345169) (lf 5436416071) (lf 62129722712109) (lf 128655075131446)) (node (lf 4094042157) (lf 7583965201) (lf 66528306077753) (lf 16643981413))) (node (node (lf 3154255887) (lf 30790016876566) (lf 1117012018962530504) (lf 3162451)) (node (lf 963870385950048390) (lf 139101174472891) (lf 57731273482311) (lf 105563585773596)) (node (lf 1368103) (lf 1663051) (lf 62129722695729) (lf 138550948364346)) (node (lf 792729753094504590) (lf 133605361361107) (lf 68727329366077) (lf 138555109113976)))) (node (node (node (lf 2617368583) (lf 106114751783057) (lf 14295916693) (lf 3211529)) (node (lf 11879456905) (lf 11511056563710617518104) (lf 990912328639266970) (lf 3309941)) (node (lf 6107127819) (lf 811075) (lf 66527500754985) (lf 15435874339)) (node (lf 3825541159) (lf 14027432139) (lf 63779392602162) (lf 15705071722))) (node (node (lf 84122371432583) (lf 12282388627) (lf 119311441748167) (lf 3162411)) (node (lf 14161240211) (lf 33539064422427) (lf 139103053717661) (lf 9664503824)) (node (lf 414364153013288980) (lf 5839069255) (lf 59380809154602) (lf 131953073193006)) (node (lf 90068884478223274941366282) (lf 4966629390) (lf 139104933028083) (lf 138552827412566))) (node (node (lf 13624270987) (lf 1548437) (lf 5973385241) (lf 3178821)) (node (lf 5838659591) (lf 35738222026781) (lf 106993846205060452603936802) (lf 119856968712216)) (node (lf 105563586494608) (lf 7047094345) (lf 68727060930605) (lf 138550679928886)) (node (lf 1433647) (lf 1728595) (lf 66528238960696) (lf 133056342933606))) (node (node (lf 122891) (lf 100617327796375) (lf 1117012018828214424) (lf 3211609)) (node (lf 396347555212083220) (lf 12953559197) (lf 57181517430822) (lf 119857237147676)) (node (lf 30239724199943) (lf 6107521035) (lf 62129655578672) (lf 119859653066816)) (node (lf 96218677297294) (lf 133605361344659) (lf 68727262117948) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 35737416622121) (lf 1744981) (lf 139104597278908)) (node (lf 385039) (lf 1515577) (lf 50583642456138) (lf 3342691)) (node (lf 1269787) (lf 35738222010417) (lf 127008828350631) (lf 133051376877596)) (node (lf 88859811084653856798556166) (lf 981896882577490058) (lf 132507057660081) (lf 133053792796736))) (node (node (lf 9597689991) (lf 131953275027600) (lf 9003002018649834406036) (lf 3244315)) (node (lf 3422740499) (lf 16711622839) (lf 6241869853) (lf 83572547584016)) (node (lf 102814874558611) (lf 827465) (lf 136905372803303) (lf 16912449571)) (node (lf 7046832169) (lf 15906513101) (lf 134156727894226) (lf 16643981379))) (node (node (lf 1812062219) (lf 102816619585683) (lf 14430036119) (lf 3244337)) (node (lf 14295441557) (lf 32438948806682) (lf 1135028616763637916) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 98531217821732469624815622) (lf 129758144512202) (lf 105565330604086)) (node (lf 102266259726474) (lf 925777) (lf 16443662549) (lf 133055537627226))) (node (node (lf 1155085) (lf 31339772796967) (lf 136903762043093) (lf 3342661)) (node (lf 100615582834823) (lf 35738221912093) (lf 133056343859394) (lf 133051108442136)) (node (lf 319523) (lf 14564270279) (lf 132507057873101) (lf 119859250413626)) (node (lf 216198623455920142) (lf 50033618214931) (lf 136905574121688) (lf 136355146301546)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 6241853525) (lf 3187075)) (node (lf 1187857) (lf 31339772715033) (lf 14832853203) (lf 3342697)) (node (lf 6107144219) (lf 106115557171377) (lf 127558852591782) (lf 12214255651)) (node (lf 127005338427527) (lf 6241755211) (lf 132506722107568) (lf 14362894422))) (node (node (lf 11208351879) (lf 63225878470707) (lf 48934106488855) (lf 3227941)) (node (lf 5570453523) (lf 12953526425) (lf 8389369933) (lf 100065222246416)) (node (lf 120409073885339) (lf 1679555) (lf 131957033582792) (lf 11677491246)) (node (lf 58827026571307) (lf 5436432455) (lf 2007157) (lf 119861129461846))) (node (node (lf 5033385995) (lf 1515699) (lf 66526426882133) (lf 3326259)) (node (lf 1677910023) (lf 103366643826858) (lf 6241853521) (lf 95667712540696)) (node (lf 213006) (lf 963880284776317062) (lf 1941613) (lf 119858981978166)) (node (lf 3288703019) (lf 5436448785) (lf 16980549845) (lf 15704342629))) (node (node (lf 1171471) (lf 252231819058266134) (lf 136903762043033) (lf 3162443)) (node (lf 118209782145159) (lf 11658900736126696652828) (lf 893029) (lf 95667980976156)) (node (lf 827433) (lf 15638077641) (lf 138554371817676) (lf 131953878499386)) (node (lf 25841342136334) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 138554572243056)))) (node (node (node (lf 1006706695) (lf 62126769446953) (lf 14564368595) (lf 3293443)) (node (lf 9731956873) (lf 66524816023593) (lf 14698569931) (lf 3342701)) (node (lf 3959644179) (lf 581699) (lf 62129454243913) (lf 14362001443)) (node (lf 126455515504774) (lf 5436448781) (lf 64329148555315) (lf 15435874371))) (node (node (lf 13356032135) (lf 11289920813158002606098) (lf 48384350666774) (lf 3162407)) (node (lf 12013723795) (lf 1531963) (lf 139103053766869) (lf 13087408144)) (node (lf 981870491076804746) (lf 1745101) (lf 59930565173291) (lf 11677769774)) (node (lf 58827026554891) (lf 5369315398) (lf 13724918087124272316500) (lf 131955757547606))) (node (node (lf 13624254603) (lf 1548473) (lf 66526426882121) (lf 3326265)) (node (lf 3691175955) (lf 102816283967642) (lf 720976) (lf 10201096216)) (node (lf 12953297049) (lf 5973286983) (lf 68726792478797) (lf 131953610063926)) (node (lf 3288702989) (lf 132505178579089) (lf 66528305946681) (lf 16912449637))) (node (node (lf 139279) (lf 30239925518358) (lf 977398781112287384) (lf 3277139)) (node (lf 1253401) (lf 12685107357) (lf 57731273482279) (lf 10469531676)) (node (lf 30239724216359) (lf 6107537483) (lf 62129722499121) (lf 12885450816)) (node (lf 96768768688294) (lf 120410819158163) (lf 68727329235005) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 132504104607919) (lf 14832836821) (lf 3326217)) (node (lf 7674638247921714299016) (lf 11511308765289750265880) (lf 1810525) (lf 3342709)) (node (lf 6107389979) (lf 1630403) (lf 66528037642281) (lf 15704342563)) (node (lf 2751782921) (lf 14832738507) (lf 63228495937586) (lf 16107044931))) (node (node (lf 110511187435657) (lf 16308953267) (lf 119311441748119) (lf 3244331)) (node (lf 14161436819) (lf 32439015923739) (lf 139103053652125) (lf 126453501706256)) (node (lf 414364153013288972) (lf 6912811079) (lf 58830449360938) (lf 133052584837166)) (node (lf 102816082649227) (lf 1712209) (lf 136905641320661) (lf 14630559834))) (node (node (lf 11476885643) (lf 2007229) (lf 8120901705) (lf 3195205)) (node (lf 5838921751) (lf 68723839311931) (lf 106994141352965631956762658) (lf 10201374744)) (node (lf 10470228112) (lf 7047159881) (lf 110016382146554406048989228) (lf 105565599039546)) (node (lf 26941189349415) (lf 50033618231379) (lf 66528238829624) (lf 136354877866086))) (node (node (lf 3154239499) (lf 101167352135846) (lf 1794139) (lf 3244381)) (node (lf 396347555212083208) (lf 16980123837) (lf 56631426072614) (lf 10469810204)) (node (lf 56628540203047) (lf 7181262859) (lf 62129655382064) (lf 12885729344)) (node (lf 1450033) (lf 8043744303020015894674) (lf 68726725247036) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 62125695688745) (lf 5973385299) (lf 139104060407996)) (node (lf 96216999387275) (lf 35737953558569) (lf 50583642456090) (lf 3178857)) (node (lf 1946378259) (lf 4362567736) (lf 127558852821190) (lf 136349911810076)) (node (lf 88859811120682653817520134) (lf 1053954476615417994) (lf 132506990739664) (lf 136352327729216))) (node (node (lf 11208302727) (lf 131954281685136) (lf 1761367) (lf 3326235)) (node (lf 5570224147) (lf 106115288719513) (lf 68725718605853) (lf 85771570872336)) (node (lf 120407060603027) (lf 827469) (lf 132506789404873) (lf 100067235512366)) (node (lf 7046897705) (lf 15906611405) (lf 134156727894194) (lf 16644595832))) (node (node (lf 2885804043) (lf 133603213631667) (lf 972895731106496662) (lf 3162419)) (node (lf 1237015) (lf 103916399648939) (lf 1135028616360984732) (lf 138548129792016)) (node (lf 1812127759) (lf 127008023060679) (lf 129758144512170) (lf 12214362166)) (node (lf 128654538793098) (lf 663569) (lf 139104933028053) (lf 136354072559706))) (node (node (lf 86321394720907) (lf 31339772796951) (lf 119311441764505) (lf 3162439)) (node (lf 118207768879239) (lf 68723839311917) (lf 133056612294850) (lf 136349643374616)) (node (lf 352291) (lf 15638012103) (lf 139104127639757) (lf 12483076154)) (node (lf 26391433527334) (lf 63227757748243) (lf 136905574121656) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 7852466261) (lf 3195139)) (node (lf 360297316978098184) (lf 66524279136297) (lf 14832853195) (lf 3178861)) (node (lf 32437539397651) (lf 12953559217) (lf 127008761233574) (lf 12482723875)) (node (lf 127005875298439) (lf 7315497035) (lf 1085497268139327664) (lf 14630469699))) (node (node (lf 13355835527) (lf 63225610002451) (lf 47834326425623) (lf 3260709)) (node (lf 10134659219) (lf 16711688377) (lf 6241755165) (lf 102264245534736)) (node (lf 120409073868947) (lf 1745091) (lf 136355080093896) (lf 13087653934)) (node (lf 58827831877675) (lf 5436432399) (lf 68727597867123) (lf 14362124374))) (node (node (lf 5033517067) (lf 1548467) (lf 5973401673) (lf 3178809)) (node (lf 3691192343) (lf 103366643826842) (lf 6174736464) (lf 100065759117336)) (node (lf 180238) (lf 1035937878814244998) (lf 68727060930667) (lf 12214640694)) (node (lf 4094009387) (lf 7583965257) (lf 2039929) (lf 16107044965))) (node (node (lf 1140973575) (lf 30790016974886) (lf 136903762026649) (lf 3244363)) (node (lf 819738705199775878) (lf 12953559227) (lf 958565) (lf 100066027552796)) (node (lf 827437) (lf 15638143177) (lf 138554573168844) (lf 133053390143546)) (node (lf 97318524510375) (lf 102158438020455122562727954) (lf 2072701) (lf 136355683172466)))) (node (node (node (lf 4764803079) (lf 62126769446929) (lf 14832804051) (lf 3326211)) (node (lf 11879456911) (lf 66524816023577) (lf 14698569883) (lf 3285391)) (node (lf 6107127827) (lf 614467) (lf 62129454243881) (lf 14630469667)) (node (lf 126456052375686) (lf 7315628109) (lf 63779392733266) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 11289920815357025861650) (lf 47834259308566) (lf 3260711)) (node (lf 14161207443) (lf 33539064487979) (lf 139103053766861) (lf 117657408552976)) (node (lf 1286173) (lf 116561924391106) (lf 59380809351242) (lf 126455514972206)) (node (lf 58827831861259) (lf 5369315342) (lf 13724936101522781798484) (lf 133055269191766))) (node (node (lf 10403045515) (lf 1515669) (lf 66526426882073) (lf 3277117)) (node (lf 5838659603) (lf 1548349) (lf 1859683) (lf 13087473688)) (node (lf 12953297041) (lf 7047028807) (lf 68726792478765) (lf 133053121708086)) (node (lf 7315267629) (lf 132505178546321) (lf 66527500640313) (lf 128658296356966))) (node (node (lf 3154255887) (lf 101717107957911) (lf 1117012018962530456) (lf 3293523)) (node (lf 48932092846103) (lf 16980091067) (lf 57181517660230) (lf 13087506460)) (node (lf 56628003282983) (lf 7181279307) (lf 62129454063665) (lf 13087801408)) (node (lf 96768768688270) (lf 133605361377491) (lf 68727262249052) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 16443449557) (lf 3178773)) (node (lf 1204243) (lf 11511308769138242289688) (lf 6241869909) (lf 3252619)) (node (lf 50031738707987) (lf 1663171) (lf 108807456308923179341512744) (lf 16107044899)) (node (lf 7046766631) (lf 15906480331) (lf 134706483716307) (lf 16107724912))) (node (node (lf 109960827576454) (lf 12550824083) (lf 14564384919) (lf 3309867)) (node (lf 7748434236364146507923) (lf 32989308665898) (lf 1135028616763703500) (lf 128652524994576)) (node (lf 14832345243) (lf 6912925767) (lf 130307900334283) (lf 136351119769646)) (node (lf 129205167055019) (lf 663629) (lf 16712114419) (lf 126458467762266))) (node (node (lf 13624369291) (lf 2007189) (lf 5973286937) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 33539064438813) (lf 106994141370980030466244642) (lf 126454038577176)) (node (lf 12886179992) (lf 5973286921) (lf 110016824868412175078228012) (lf 12482797626)) (node (lf 26941189349391) (lf 63227757764691) (lf 66527433523256) (lf 138553901154406))) (node (node (lf 3154239495) (lf 101167352135830) (lf 51133398278219) (lf 3318163)) (node (lf 10268893333) (lf 139101174472861) (lf 128108608643271) (lf 126454307012636)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 62129386946608) (lf 126456722931776)) (node (lf 35737416622125) (lf 8929188018558074372242) (lf 139104664527069) (lf 35737416622125))))) (node (node (node (node (lf 1597575) (lf 35737416622097) (lf 6241820755) (lf 1139544861982818492)) (node (lf 96216999387271) (lf 35737953558553) (lf 50583642390554) (lf 3211625)) (node (lf 1946378251) (lf 4362567728) (lf 127558852821158) (lf 138548935098396)) (node (lf 100617059360903) (lf 1679437) (lf 132506990739632) (lf 138551351017536))) (node (node (lf 13355786375) (lf 1466419) (lf 48934106587207) (lf 3178789)) (node (lf 3422773267) (lf 136902151184567) (lf 8389369941) (lf 9663963152)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 136904835915977) (lf 102266258800686)) (node (lf 1400875) (lf 15906480269) (lf 134156727763122) (lf 16912449603))) (node (node (lf 5033287691) (lf 133602945163411) (lf 1777753) (lf 3277107)) (node (lf 1677910035) (lf 103916399583387) (lf 1794263) (lf 85772107743256)) (node (lf 1745010702) (lf 127008023044231) (lf 129758144315562) (lf 13087719478)) (node (lf 128655344099466) (lf 7583965201) (lf 16980582645) (lf 138553095848026))) (node (node (lf 112709673787531) (lf 31339772698647) (lf 136903762043081) (lf 3211591)) (node (lf 118209782161559) (lf 68723839311901) (lf 827491) (lf 138548666662936)) (node (lf 417827) (lf 13490512009) (lf 139104396091597) (lf 126456320278586)) (node (lf 26391433527310) (lf 63228026183699) (lf 136905573990584) (lf 133057014022256)))) (node (node (node (lf 106662426919046) (lf 62126769446957) (lf 5973385237) (lf 3227907)) (node (lf 360314359609671692) (lf 66524279136281) (lf 14832853147) (lf 3244397)) (node (lf 32437539397643) (lf 12953526449) (lf 1908841) (lf 12885426211)) (node (lf 100067236438150) (lf 6241787981) (lf 1990771) (lf 14631329882))) (node (node (lf 11208417415) (lf 63225878437907) (lf 48384350765126) (lf 3309861)) (node (lf 14161191059) (lf 16711622809) (lf 8389369885) (lf 105562780467216)) (node (lf 120409073868939) (lf 1679561) (lf 136355549880520) (lf 117659421818926)) (node (lf 32438747488267) (lf 5436399631) (lf 66528306159701) (lf 126458199326806))) (node (node (lf 9597722763) (lf 1466517) (lf 8120901719) (lf 3277113)) (node (lf 5838675991) (lf 103366643761306) (lf 753752) (lf 102264782405656)) (node (lf 1745010702) (lf 1646665) (lf 62129722712141) (lf 126456051843126)) (node (lf 7315234859) (lf 5436416017) (lf 66528306077785) (lf 16241279077))) (node (node (lf 1140973575) (lf 30790016974870) (lf 136903761928345) (lf 3342667)) (node (lf 963853893275631750) (lf 106115557187741) (lf 1892455) (lf 102265050841116)) (node (lf 1315106069726691362) (lf 15638012041) (lf 1974385) (lf 136351925076026)) (node (lf 97318524510351) (lf 133605092925651) (lf 68727329366109) (lf 138554706460786)))) (node (node (node (lf 1543626759) (lf 91882494582086001678942224) (lf 16443416787) (lf 3350935)) (node (lf 14026940559) (lf 66524279021593) (lf 14698504347) (lf 3277173)) (node (lf 3959644171) (lf 680003) (lf 66527500755017) (lf 827427)) (node (lf 3288670247) (lf 6241755149) (lf 63779392733234) (lf 15704342595))) (node (node (lf 9740205152083657170950) (lf 12550856883) (lf 14564384979) (lf 3309863)) (node (lf 12013756563) (lf 33539064487963) (lf 139103053766813) (lf 119856431841296)) (node (lf 51131384569883) (lf 1630279) (lf 59380809351210) (lf 128654538260526)) (node (lf 90067113590792198824411146) (lf 5369282574) (lf 13724936103172250566740) (lf 136353804124246))) (node (node (lf 11476787339) (lf 2007225) (lf 8120901717) (lf 3350935)) (node (lf 3691175943) (lf 35738222026797) (lf 63229100089443) (lf 117657945423896)) (node (lf 12953264273) (lf 5973352521) (lf 68727060930637) (lf 136351656640566)) (node (lf 7315365933) (lf 114912656949392) (lf 66528238960728) (lf 131956831289446))) (node (node (lf 3154239499) (lf 101717107859607) (lf 1117012018962432152) (lf 3342675)) (node (lf 252215324504653832) (lf 139100906021021) (lf 57181517660198) (lf 117658213859356)) (node (lf 56628540153895) (lf 7181393995) (lf 62129655578704) (lf 117660629778496)) (node (lf 96768768655502) (lf 133605092909203) (lf 68727262249020) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 16443482325) (lf 3211543)) (node (lf 1812111379) (lf 12953526455) (lf 6241869901) (lf 3187075)) (node (lf 50031738707979) (lf 1728707) (lf 108807751456828358694338600) (lf 16241279011)) (node (lf 3825606697) (lf 13758980237) (lf 134706483716275) (lf 16241279043))) (node (node (lf 109961364447366) (lf 16308986035) (lf 14430134471) (lf 3178801)) (node (lf 1243039678521843730) (lf 32989308665882) (lf 995415378645057692) (lf 131951059927056)) (node (lf 14832345237) (lf 5839052807) (lf 130307900334251) (lf 138550143057966)) (node (lf 129204361715851) (lf 7583965261) (lf 139104664576213) (lf 128657491050586))) (node (node (lf 13624500363) (lf 1098981675520901268) (lf 8120901657) (lf 3260741)) (node (lf 100615582834835) (lf 68723570860077) (lf 133606435250403) (lf 128653061865496)) (node (lf 12886179984) (lf 3837319128084159971336) (lf 110016824881924623227781164) (lf 13087752250)) (node (lf 26941189316623) (lf 63228026200147) (lf 136905641238745) (lf 131957099724906))) (node (node (lf 122887) (lf 101167352037526) (lf 51133398278171) (lf 3162467)) (node (lf 14563877015) (lf 16980091037) (lf 128108608643239) (lf 128653330300956)) (node (lf 56628540137479) (lf 129207314784459) (lf 132507057856721) (lf 128655746220096)) (node (lf 26941189365777) (lf 8929206032956583854226) (lf 139104597410012) (lf 26941189365777))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca23f9c4eb0ab9 0x1aba105c20b042a 0x82e10586a90412 0xcd23fac3c30765) (w 0x117c37047f786d2 0x46c0a447f98fd2 0x1ff605882cc8ff7 0xcd23ffc4df0a09)) (q (w 0x14442eb446988d2 0x1f5c1e886ba9003 0x198433e862e9007 0x150a402c32702de) (w 0x9f2403c31d0642 0x46c0a548098506 0x203634e868e9017 0x203e0b7855d0c56))) (q (q (w 0xc9c2ae880d0cb9 0x20360de81f88abb 0xb3a408c17b03c9 0x61c13f4813834e) (w 0x914165481581c6 0x20661048308902f 0x206e3e084a30e01 0x134a40ec337085d)) (q (w 0x6c40f3481f87a2 0x208e22784d29043 0x134c2eac5d50af9 0x92400748258612) (w 0x189c34f8644904f 0x9b2322c16f0466 0x1642a348298512 0x3340a6482b83ea)))) (q (q (q (w 0x20be16d8304905b 0x141a418c5610b09 0x11ac2f448338312 0x20de2dc85a6906b) (w 0x1dc241cc5610a85 0x1d6a41dc78705de 0x20ee41d82fd05ee 0x3a41ec5290bc5)) (q (w 0x4a4007483f8f16 0x1d7c3b18125824a 0x210e3c7800e9083 0x21040958123024e) (w 0x21163d4800e9083 0x3a423c775001d 0x119423448498ebe 0x212e0c481f288d3))) (q (q (w 0x3a426c227057d 0xa243db484f8e8e 0xa02428c7770e92 0x12d419a48538312) (w 0x1d242278756896b 0x215e23585e690ab 0x1d8242cc2a904f9 0x1964193485b85da)) (q (w 0x5bc30b863090bb 0x18c602a81f88c2f 0x179a42fc5b90bcd 0x16c16548618b7a) (w 0x7ca432c2cd10c7 0x6f42a34867837a 0x21ae10d831090d3 0x1512436c5b90b49))))) (q (q (q (q (w 0x148c3f5486f89be 0x148c3d748718fba 0x93413d48738f66 0x62428548758312) (w 0x21e60c481f890ef 0x21ee16d82d90e0d 0x1db243ec2e7060d 0x143243fc70305b2)) (q (w 0xb3a440c31b0642 0x3a318c1bb0c62 0x6ec0fa48838e5a 0x161c1b5852c910b) (w 0x8dc16548878b12 0x90c13e488985da 0xdb42c5488b81be 0x113c39e488d86d2))) (q (q (w 0x81c184488f8e5e 0x224e2c487e69123 0x225612582530599 0x182244bc2cd0ec1) (w 0x431388998d3e 0x6ac0d9889b82de 0x6ce28785d88357 0x7aa44ec5af0bb5)) (q (w 0x1824000489f8362 0x16ac2fb46098c16 0x22862d685988c17 0xc12262c1410989) (w 0xa2437248a385aa 0x16b42fc48a5850e 0x22a60bd84fa914f 0x22ae02d805d0a91)))) (q (q (q (w 0x22b602b80590a91 0x1512457c2890611 0x69c0fc48b18ac2 0x22d620f84be9167) (w 0x22de2d582d50c05 0x17fa45cc3d10af9 0xa243d248bb8ac2 0x8ac2cd48bd8eea)) (q (w 0x12d625984b4917f 0x5bc338869f0c4d 0x230e12886029183 0x126c462c5ab0c05) (w 0x181412d85fe918f 0x232e17d86029193 0x14ea466c22b057d 0x152c30248cf89ae))) (q (q (w 0x234e292858491a3 0x9b246ac1710a11 0x152c2c248d782f6 0x19c634f867091b3) (w 0x143c27a48db8cb2 0x237e34f866a91bb 0x180a470c2f10c05 0x81c35f48e38b8a)) (q (w 0x17ea472c20b0e72 0xa3c3c248e78a9a 0x23ae2a6857a91d3 0x1612476c2e10de1) (w 0x89c14048ef8a5a 0x178c12b85e891e3 0x23d622a85da91e7 0x7e247bc52b0bc5)))))) (q (q (q (q (q (w 0x64c14048f9837e 0x23f636a800e91f7 0xc9c00088990cb1 0x23fe114889a9133) (w 0x1632480c24505a5 0x10742ff490383f6 0x130419984c2920b 0x130e129827c8983)) (q (w 0x168a483c245059a 0x180c39f4909883e 0x3a4075800e9217 0x243e0818148921b) (w 0x16a2488c0cf0291 0x8e413e4913848a 0x245e16d82be922b 0x120a48cc5ad0bb5))) (q (q (w 0xde444c491b8942 0xd84285491d86e6 0x137c2d1491f86d6 0x248e12985e69243) (w 0x15aa492c2e70609 0xaec2cd4927874a 0x153429a49298a76 0x24b6291858a9257)) (q (w 0x2262497c11b090d 0x602498c3e307b6 0x24ce27d84f50a2a 0x7ec49ac50f0b15) (w 0x24de14a83090bba 0x24e61bb810b090d 0x14ea493c9270b09 0x96c165493b86ee)))) (q (q (q (w 0x1cc0a5493d84a2 0x25060848148927f 0x52a4a1c4a1090d 0x15942a149458106) (w 0x144c1e68576928f 0x168c12885a89293 0x253611d85a49297 0x17d24a7c3c30aed)) (q (w 0x16fc39f89518942 0x170c2d149538b56 0x1b2a4abc4df12ab 0x314066844508ca) (w 0x169c113826e92b3 0x256e0668445083a 0xcf44aec4550865 0x3b4066895b0e5e))) (q (q (w 0xa3c4ab87350012 0x522076c7250d96 0x544375895b8216 0x2586039814c92bf) (w 0x1c944ac895f0d52 0x255c1a6873101da 0x179a076c4c90e5a 0x344365495f8496)) (q (w 0x258e19e843308da 0x257c22384630e5e 0x1cd439285bb0b4e 0x259e06d843292cb) (w 0x131c397833d111e 0x1cd44b2873d01da 0x134a076c72512ae 0x257c2d34965888e))))) (q (q (q (q (w 0x25ae2dd846312d3 0x5224b6c4a3099d 0x194030496f81b6 0x128c354806b0dd6) (w 0x14fc267893f0296 0x107439385a30236 0x131c3988445120e 0x24060e0890080c3)) (q (w 0x314222844700c1 0x2404393811b0292 0x1cb41a684c70e62 0xf04269406181da) (w 0x127c331832701db 0x430a84cf0cae 0x119436580cb018e 0x1cac0628445088e))) (q (q (w 0x1cc420187330e12 0x117c2674465898e 0x40c23281489203 0x104396834d00c2) (w 0xf0c39c406192ae 0x1cfc2b0846589a6 0x1cc44b8c4cf0942 0x257c223841b0932)) (q (w 0x13224b9c5bb0b4e 0x126c267497588f6 0x25e6398849912ef 0x1844b9888f12ea) (w 0x11b448886ca92e7 0x40c2dd85a712be 0x19dc1f6842e92f7 0x35400086150cae)))) (q (q (q (w 0x524384872b01b2 0x40c02084c908f6 0x163c447872f067a 0x25ec4ab87350806) (w 0x186030872f12e6 0x11144b9c0c50ff5 0x25f60a186ea92f7 0x17d42fb84a505aa)) (q (w 0x16fc210841f0e7e 0x14f439885a30b56 0x1841c0805300ba 0xcf421940618a96) (w 0x1cd4223896292ff 0x169c39784df12be 0x258e2dd896b0b46 0x209c2d4853f05a5))) (q (q (w 0x1fec0a487270206 0x131c1a6873112b2 0x25e24acc72d00c2 0x2606447897992e2) (w 0x1bac4c1c4af099d 0x223c4ba8731024a 0x169c2df873f0e5a 0x3c4ac8981016e)) (q (w 0x4964b1872d00c2 0x16a42a488270385 0x24341a6844492b3 0x37c4ae86ca921b) (w 0x3c12380bd018a 0x2c447d40bd8e5a 0x2434397833d017a 0x10742dd84210e7a))))))) (q (q (q (q (q (q (w 0x49439282470b4e 0x3c4ac84df0e6a 0x2552030c72d00c2 0x18603080bd8a7a) (w 0x1cfc092c2f70dd5 0x242c210c4a10946 0x40c48848fb8942 0x1cbc4ba87310932)) (q (w 0x257c236841b0d96 0x242e2dd896b0b4e 0x23ea486c4a1099d 0x30c08048fb8936) (w 0x9c4a985a70496 0x117c36580e5088a 0x131c3988971088e 0x169a013c0610a96))) (q (q (w 0xc9a4a9c2450b86 0x25561de86638cc6 0x24fc36581510d51 0x25e408181311222) (w 0x1c944a980050006 0xcf444789670e5e 0x242c39e80270e5e 0x255c05e873500c2)) (q (w 0x18628884f4804f 0x134205ec0db0299 0xcf44b341318942 0x254e49b87289217) (w 0x70a4abc2a90bcd 0xf0c26849598592 0x258e22384ce92bb 0x17d24b5c3c30af5)))) (q (q (q (w 0x1cfc2d189718b56 0x260622384cc92f3 0x14442bb498591ee 0xf0c4c289878e7a) (w 0x1cd439c89790b3e 0x158c2a5873f0942 0x1cb401383350aca 0x25e44b885a692f3)) (q (w 0x159439f854b0942 0x25c63968027066a 0x9ec13e802f0325 0x262608d82c292f3) (w 0x16a42a4805b12b1 0x262e081896e92b3 0x1c9415488dd0bc9 0x167c47b84731316))) (q (q (w 0x263626a87350e5e 0x169a4c7c8dd0bd1 0x1cf44c689918b7a 0xcf44ac84d500c2) (w 0x1cc424c84c70e5e 0x1ce41d2839d12e2 0x9c19a85630e6a 0x137c4a540278e5a)) (q (w 0x1342013c02712b3 0xaa4365497187a2 0x26562a5894e9327 0x23da4cbc511129d) (w 0x23dc4c349998b7a 0x1cfc25085f50b56 0x1cc419a83c30aca 0x1cb426383ef086e))))) (q (q (q (q (w 0x1ce439a80270a96 0x111c4cc888e930f 0x9c1ec833d085e 0x261e4c3872f0e6a) (w 0x16944ccc4d509e9 0x266e2f1895f0a1e 0x24741dc81450911 0x114c21a80d901aa)) (q (w 0xcf44cd873d085e 0xf6439987090e56 0x1cc420b84130806 0xcd41f7872f07e2) (w 0x9c39689870ac6 0x2d413e49878e6a 0x26760e185489337 0x180a4cfc5bd1299))) (q (q (w 0x104c20a89239246 0x26862b285b9066a 0xc9a4c9c9930e49 0x16ac4a8465d8cba) (w 0x268e1b8848292a3 0x26844d2c90d0e7d 0x9ba4d3c72d004e 0x92c2d249a981b6)) (q (w 0x16f44d6c8611357 0x261c26f89a7088e 0x93c126897c934f 0x133c2de84af0b4a) (w 0x268439f898709be 0x1b2a4bec72d004e 0x111c2288861055e 0x1cbc19a83a712fa)))) (q (q (q (w 0x12541fa83f10916 0x9c39689a70e62 0x141c019834a87eb 0x14bc282497d8a0a) (w 0x1cbc447842e9343 0xcdc01383d9087e 0x261c26f83f51342 0x269e12d82cc87eb)) (q (w 0x26724d7c5230bc5 0x63c28649b18706 0x26c4001834b1367 0x169426f823b047e) (w 0xcd41f883ef082e 0x9c39683f50ac6 0x17fa013c98709be 0xf0c4c043f58b72))) (q (q (w 0x261e15387289303 0x258a4d8c3370889 0xfd447b89b58936 0xf0c098873f0b72) (w 0x1ce401384c70e62 0x26e624d895c936f 0x1374499801909f5 0x198433e86810c6e)) (q (w 0xedc2268449064e 0x1ccc384872b099a 0x1332499c3c3067a 0x8ec2d349bb8786) (w 0x126c4c049bd8b7a 0x1cfc2dc83f511ee 0x26fe06786ca9303 0xdf24bac9b712e9)))))) (q (q (q (q (q (w 0x1fd41db866b008e 0x112419386590d3e 0x1cac1e18967089a 0xcf439c85310e66) (w 0x9144c846598e6a 0x9ec16d89868cd7 0x40c4c681710582 0x24cc24d849909f6)) (q (w 0x1964392866b0e4e 0x151c26a81a7067a 0x25d4398837f0a86 0xcd41c385310b1e) (w 0x1ce44db872f0e5a 0x9c4c08735004e 0x198419346598e72 0x24ce26a85a28cd7))) (q (q (w 0x144440084f50b56 0x144419e84f492eb 0x261e1e189649303 0x15724c6c3c30261) (w 0x116c22b855d83aa 0x1cac26985770afa 0x1ce41e185110e66 0x26342988735070e)) (q (w 0x1ce439e84c70e62 0x1a0426e84f49323 0x112c19386610cfa 0x1cac19e897508a6) (w 0x14c42c787330e12 0x1ce439e8511070e 0x19644c8872f0e6a 0x1482225c72d066a)))) (q (q (q (w 0x114e27a84fb033a 0x169c32cc24d0c01 0x111c4af46618b72 0x9c33089a492eb) (w 0xf1403983b48cc3 0x111c2de89689323 0x49439346618cc2 0x18140a5811b0216)) (q (w 0x1aa403981310e7e 0x23bc1dd83a107a6 0x1cb419a80270cc2 0x23742c241258896) (w 0x1aa403983b68cc3 0xcf433083bb07a6 0x150c26a84c70e5e 0x236c193466186fe))) (q (q (w 0x494330873091b7 0x9c39683350896 0xeec09841258e6a 0x19864ba84ce8897) (w 0x4942dd84a10b4e 0x2696088848692eb 0x9c4ba86590e7d 0x25d609285bb0b4e)) (q (w 0x11b436580cf0865 0x23742f149b7888e 0x1cbc19e89b711bb 0x13544ba8731098e) (w 0x49439a85bb0b46 0x26de1dd84d292eb 0x12cc2ff49c191de 0x150c02f83828967))))) (q (q (q (q (w 0x17fc39f49c38a8a 0x150a4e2c49b0942 0x26043fa84d506e2 0x270439c4981867a) (w 0x1cbc44787351302 0x26064ba80270e7a 0x13424e0c98d0e71 0x1cfc2ff89c78936)) (q (w 0x1ce41e189c11393 0xeec09889c89397 0x23ba4e4c9cb11de 0x16fc39f89c10896) (w 0x260426387311392 0x496013812512ea 0xeca225c2ef0599 0xcf43fa4975867a))) (q (q (w 0x223c28785d69303 0x272639e872d12fa 0x4924e5c2db0579 0x148c2c2412592b2) (w 0x273e1438308939b 0x274613e802f04f5 0x179a4e9c2c10e4d 0xc8427149d5854e)) (q (w 0xfee18f83fa89c7 0xd2a1a4c31b0691 0xc7c1ff434b8636 0xe0e18e838287ff) (w 0x10021fec31f07f9 0xc6c1a64401863e 0xe1618e8384869b 0x6e2472c30111c9)))) (q (q (q (w 0x13a428e41b982ca 0x16d627685b48a3b 0xdf21a1c3130685 0x13a428f437d862a) (w 0x148627485208a3f 0x16ca2dbc4ed0b6d 0x59c11a45b389da 0x8ce0b38232846b)) (q (w 0x602118c1670461 0x13ac2af418182c6 0x156e275855a8abf 0xfa21f6c31707d9) (w 0xc5c1f543e9862e 0x6de0b281b687d7 0x60a0c2c1630309 0x5a426d418382c6))) (q (q (w 0x13660b484d889b7 0x191226ec16909b9 0xc2c43a464582ce 0x6ae0b281aa8617) (w 0x24c243ac3151239 0x184c000491d862e 0x185630a80008c27 0x2306c60d0001)) (q (w 0x1844000460f8c1e 0x1846313816e8003 0x5ba313c62902dd 0x18b40b746298c56) (w 0x5be317816e8c57 0xc9a316c65b064d 0x1a7c33f43278cbe 0x196e34f86648c5f)))))))) (q (q (q (q (q (q (q (w 0x18e2319c69f0c65 0x1a8430646398d3e 0x189e35086268c1b 0x183a316c6a10c59) (w 0x1a74314460f8d3a 0x197634e865c8c53 0x231ac6950c69 0x1a5431540018d2a)) (q (w 0xc9e34a83268c57 0x19d2310c67d0c41 0x19f4309465f8cfa 0x199633e866a8c27) (w 0x189230dc6570c35 0x195c32546258cae 0x194e32b86528c97 0x136a30ac6570c29))) (q (q (w 0xc6426c44db8632 0x137618c84dc89b3 0x136226dc4e709b5 0x139c26e44d989ce) (w 0x195e19084e089bb 0x3a335c321001d 0x1e4400746758e22 0x19fe3ca800e8cfb)) (q (w 0x3a34ac7a1001d 0x1bd4007469d8f3a 0x1a863d2800e8d3f 0x3a37ac799001d) (w 0x5141dc47118d66 0x25d23c8c489086a 0xddc241493186ee 0xfec05d85a492eb)))) (q (q (q (w 0x27661d2858893af 0x276e28b85191009 0x4ca4eec05b0389 0x19224efc2cd00b6) (w 0x42415f46498c26 0x278e19e842e93c3 0x16a2484c4151211 0x6da4f2c5a5082e)) (q (w 0x15ac2c249e7823a 0x1cdc495873893d3 0x18f44f3860893d7 0x73c1ca866510ba) (w 0x1224022833f0672 0xecc29a853b0906 0x1c243958733076a 0x35430a49e786ee))) (q (q (w 0x185a4f6c14d01b2 0x16ec4d749ef85ca 0xcfc19c889893e3 0x27d6252893893e7) (w 0x14d2499c3d91265 0x2d41fd49f789aa 0x136c30a868293f3 0x27f60d1861693f7)) (q (w 0xc1a40ec3d91039 0x7ec18449ff83f6 0x1fea501c5891403 0x185433b4a05819a) (w 0x28261ec85a6940f 0x9ea505c28f0bb5 0x249a506c5e509fe 0x89c40449278a46))))) (q (q (q (q (w 0x283e4ff858a9013 0x2f2508c2f10c09 0xf9c43a4a1380e6 0x285e2428487142b) (w 0x52250cc0cd0291 0xb541834a1b818a 0x287e17b8602943b 0x15da510c2830621)) (q (w 0x3a511c5ff0a96 0x19943444a258056 0x11540678430944f 0x28ae085814a9453) (w 0x28b62ad86650d21 0x1a1c28e4a2f83ae 0x40c49f4a318c4e 0x28d619e83b69467))) (q (q (w 0x17fa51bc54d0aed 0x264a51cc5c50ad2 0x17fa4c9c91112de 0x148c4be4a3b8b8a) (w 0x28fe2d585e6947b 0x1212520c2db060d 0x1812521c10b094a 0x11448e4a4584b6)) (q (w 0x14ec3fa83b5067e 0x1c24399837713ce 0x199c1a149e78786 0x29261cd8542948f) (w 0x27ca525c06b0771 0xf6415f842f023a 0x13544f285a3044e 0x14e429a8335036a)))) (q (q (q (w 0x152c2b3872705aa 0x10444e288fb0c06 0x1ccc396849b093e 0xddc2d587090e56) (w 0x14d40e7855e91f7 0x1354347853b149b 0xf041de85a30cba 0x120c26683d907b6)) (q (w 0x1cac399837711f6 0x23ee2d5856f0e7e 0x293e2b385c11389 0x27142d1854b13ed) (w 0x293c19a85bf07de 0x236c1f54a4f8e5a 0x126c210860494a3 0x120c1d584cc8843))) (q (q (w 0x6c1a14a53885e 0xf0c1da87f50687 0x295e03f889894ab 0x29662eb81a50a39) (w 0x135c29a4a5b8bb6 0x152c2b0873706ee 0x297e1f08a5294bb 0x19a2530c3050e51)) (q (w 0xf9c021801b0c2a 0x121c3fa83b514aa 0xcd2531c3c30906 0x1814532c4b90976) (w 0x268e4d1854294cf 0x29a609284df07b2 0x29543fa84f10aed 0x9c39b83770a6a)))))) (q (q (q (q (q (w 0x2956227845b0a96 0x2412535c6170d25 0x29a447749058836 0x24a6494848894db) (w 0xed41d986670685 0x29be22d84cb0c5a 0x17d2538c43f1341 0x82c4124a738a9a)) (q (w 0x1b2c0a981510e52 0x134c251845f0dd6 0x65c0b7420b89a2 0x82e1e1820a94eb) (w 0x75c2ad4a778e7a 0x285a53cc5f50bf2 0x52450bc14b002e 0x1aa40a886eb0216))) (q (q (w 0x1c2439984d1078a 0x156e347855a94f7 0x29f61a285250a09 0x1b2a53fc07f0c29) (w 0x116c22b845f14f6 0x143c46c4a818e7a 0x2a0654084ce9507 0x1fea542c2510599)) (q (w 0x29ba50bc11b142e 0x158452e873706ee 0x127424f872b0e66 0x297622784a10e7e) (w 0x1c9c35480731015 0x128439f842102a2 0x117c36584a30dd6 0x2a0439e8a5d0e7a)))) (q (q (q (w 0x1b2a52eca770e72 0x1aa40a8815512a6 0x1cf426983bb078a 0x1ce454084a30dd6) (w 0x1ce24a9ca5d14ee 0x1ce2105c73d0416 0xcbc4e14a5d92ba 0x45433983ea94ef)) (q (w 0x13441de8487064e 0x1cac399837712ea 0x2a1e26f8a7c9503 0x246c4a180a907d5) (w 0x1a0426e84f50756 0xef419386650ce6 0x1ccc2fa85cf09a2 0x158439f854b0e56))) (q (q (w 0x1cdc0138a870e6a 0x116c22784571502 0xd842c243eb8e76 0x17042ff4a8986ca) (w 0xcbc1988151097e 0xeec1e28a6d0d52 0x1cdc39d847b09a2 0x115c22f86cb1502)) (q (w 0x82c1f5845b089e 0x1cfc39e8953111e 0x16241b585869517 0x664172816e951b) (w 0x1ca427b8309060e 0x1a0410f873509ba 0x1aa454381fb0a1e 0x29b42c485850cca))))) (q (q (q (q (w 0x13441dd83bd078a 0x1cec384872b0e66 0x113c22b8a810e6e 0x223c10583eb08b6) (w 0xfae545873d12a6 0x1ca2536ca87004d 0x2a060fd821f0612 0xd0e1da83430765)) (q (w 0x1cb426f8a7714d1 0x87c2c54a6988f6 0x17d42b3873e94ef 0x1cb42018409066a) (w 0xfac2674a878a96 0x121c02183b887d7 0x13ec00e88750c12 0x217434084dd0866))) (q (q (w 0xf8c26683bd0cca 0x1cd419e8a5307b6 0x10cc00b83b89517 0x1ffc39b433f867e) (w 0x29bc1a28377151f 0x15dc28785110e6a 0x199c265844f14aa 0x1cac399845b0c5a)) (q (w 0x199e2a5849d093e 0x295623f80a50291 0x185452a81150911 0xecc1da8341008a) (w 0x1cdc1bb853914de 0x152c33387390ac2 0x113c250873f0e12 0x1ccc22d86630996)))) (q (q (q (w 0x199e24e849f0e56 0x181252ac4df0a85 0x126c3338a6f85fe 0x128439f84a30dd6) (w 0x1cf44a9873b111e 0xfbc2d1466787d6 0x135453e8a4e9523 0x29b439b83770a6a)) (q (w 0x29bc250873f0a96 0x1cfc25186eb0936 0x82c4a9873b0942 0x16fc5484a4f87d6) (w 0x2a462da85d694db 0x1b2a549c5b50bb5 0x554394829502a2 0xecc1e286a91526))) (q (q (w 0xc9c34b8a9109e2 0x14d45368335069e 0x159c39b84e106ee 0x1ccc396854b0ac2) (w 0x127424f873b0e56 0x128439f84a30dd6 0xeec48144f18e6a 0x175c28784d3060e)) (q (w 0xb5417e85ab0e52 0x293c2788605138a 0x1bac24d873d0416 0xfac250873f0946) (w 0x1fd2105c66712a6 0x2a3a278c42f08fa 0x1cec39a84db13ce 0x1cac39986650d02))))))) (q (q (q (q (q (q (w 0x1a5c548850f067a 0x13c419b8339064e 0x128424f872b0e66 0x23ec4e44697893a) (w 0x136c3408665069e 0x1cdc1bb853509aa 0x1cac399854b0ac2 0x128439f849d093e)) (q (w 0x1a5c39c87350e76 0xfac333820b0e5e 0x126c537873d12a6 0x128439f84a30dd6) (w 0x14e439b48fb87d6 0x274a481c54b0ac2 0x240c302842105aa 0xee41e0891d008a))) (q (q (w 0x11f423f833f0766 0x1ce447d833d085e 0x1ccc105872f0d2e 0x127c24d873d0e12) (w 0x254c1f584a10e7e 0x17042d2420b8cce 0xdec03c83b887d7 0xf041de86630c2a)) (q (w 0x158439b80d909a6 0x199e384872b0e66 0x66c00982670301 0xd7c1db84f90bba) (w 0x18d419383c10a2e 0x26fa0cdc72b0e66 0x5bc172872902a6 0x17dc0d285170cca)))) (q (q (q (w 0xfb42d689190bae 0x12ac375819b0ce6 0x152c333873f095e 0x101c384872b0e66) (w 0xcf42178433014a 0xe3c1c583b286bf 0x11c03786148c6b 0xf541db83b30d52)) (q (w 0x1c2439585850776 0x13bc1dd88ee80df 0x11c00b86148ccf 0x199a34bc3b70766) (w 0x10bc052869700de 0x1cbc19e888f0866 0x145c331872b0e12 0x1cfc2d685d70a1e))) (q (q (w 0x66c33983ed1192 0x101c052835f0c6a 0x1ccc19e842f0866 0x126c105873d0e56) (w 0x2a4a037c88f0e5e 0x1a64548851d034a 0x66e31686650d0e 0xcdc1d589f70a09)) (q (w 0x101c19a842f0a4a 0x1ccc396819b0806 0xd7e39a856f0e56 0xb8c28bc29302dd) (w 0x87c39483070612 0x1476384873303f6 0x72c15e85930a6d 0x1ca41838293042e))))) (q (q (q (q (w 0xb5417a82fb0e4e 0x175c2ee85ab0c06 0x12c428e858b0a1e 0x197433286410cf6) (w 0x126c39587330c5a 0x14762f686a90ade 0x10bc29283370a09 0x14742018407066a)) (q (w 0x1cdc1af858f09ca 0x1cb42f685610ace 0xd7e1dd854b0e6a 0x27a44ac881d0ffd) (w 0xfb228ec32f0a4a 0x199e2178433014a 0x9c39b85350756 0x1cd439d84db0a3a))) (q (q (w 0x246228ec3bb0a96 0x19c428e85ad14b2 0x199442e86870d02 0xd7c39f84a70c5a) (w 0x1ccc1e083bd078a 0x1cbc105873d0e56 0xd7e037856f111e 0x2941f686970ced)) (q (w 0x1ffa28ec42f0866 0x134a40ec0270a4a 0x1cda1afc88f06be 0xcdc1d5881d0a6a) (w 0x1a0433884db0cce 0x1ccc1e0866510ba 0x1cec2a587350e56 0xf0419c851c903b)))) (q (q (q (w 0x1ca42f9830691f7 0x143c0fd821f0bae 0xf1435485850b12 0x1ccc0cd84d30776) (w 0x1cac38488fb0ade 0x66c1c784d28337 0x18b43438a5a8337 0x1cfc25585ad01da)) (q (w 0x1cac399819b1192 0x1cbc24d820b0e7a 0xd7c037856f111e 0x1bac537873e80df) (w 0xd7c03784a9094e 0x236c333406f8936 0xcd41f881248337 0x19ec258435f8e5a))) (q (q (w 0xf642d144b18cba 0x1a1e1e184d28cf7 0x1be447806f08c9 0x165c2ca80ab07d1) (w 0x158c1bf85428e7b 0xecc023837c91b7 0x131c3984903876e 0x1be037820b123b)) (q (w 0x15724a9c3ad0295 0x15762bb857d072a 0xe2c29a49c98a22 0x185c34549d3872a) (w 0x27de1bf835e93cf 0x29e2037c06f099d 0x1342527c6650d22 0x131c4474a59877a)))))) (q (q (q (q (q (w 0x1be037820b0e62 0x2954013832f0ad9 0x14341b285068417 0x2a3e487849894f3) (w 0x2262548c2f1059d 0xe6c4e14a9380f2 0x180254ac4df14aa 0x9341674a978b3e)) (q (w 0xdb44184a9985a6 0x8fc2d24a9b86d2 0x49c1674a9d8b82 0x1cd2550c1c1153f) (w 0x2a8e19e850f0a0a 0x2a8a552c5710bb1 0x18d42bb84d5066e 0x10ba4e9c3bf13a6))) (q (q (w 0x174c2fc4aa387b2 0xefc2ab8576954f 0xcbc29289e8877f 0x2aa6062814c93d3) (w 0x9ea555c5671191 0x14944184aad848a 0x176c45b8304955f 0x2ace25784d09563)) (q (w 0x134255ac2830609 0x18ec0dc4ab78776 0x171c45d4ab98c52 0x240c46f885c9577) (w 0x113419e838b157b 0x2afe20583c31302 0xf0c39c85291061 0x289c28f4ac18776)))) (q (q (q (w 0xd6c25384ab144f 0x15ec26884d30346 0xf0c2a68ac38aee 0x17bc29a4ac58e72) (w 0x17e41418a3e958f 0x2b2e17085fa9593 0x17fa019c033031d 0xcc2824acd8ace)) (q (w 0x92c13f40338a0e 0x249c39c4acf8502 0x179a568c3bb0786 0x133c1418ad3888e) (w 0x2a042c64ad5860a 0x178c2f485fd0506 0x111c39c86a90a52 0x133c1dd83c3078a))) (q (q (w 0x12d4037849b09a2 0xf9406a84348b1b 0xf041de8a929503 0x10bc1d983b907ba) (w 0xcfe19e833f1502 0x119e23384630669 0x136448184270b29 0x17bc42e862f11be)) (q (w 0x134c2688449089a 0x109e1e18ac30aae 0x13322abc52311e5 0x1ce22f7c4a70892) (w 0x1cac3998557084e 0x13bc39f85310b9a 0x1cc4263872f00de 0xd8c4be44278e76))))) (q (q (q (q (w 0x26dc2c248df8a0a 0x14f6223853d1527 0x2b5e237846d0669 0x2b662f2825104f9) (w 0x36c36587250552 0x10c256dc0c5019e 0x1cbc56d8a8f07b2 0x14f42918447098e)) (q (w 0x1bc396852311be 0x109c2238465098e 0x1e452b44278e62 0x2a0419f83b90892) (w 0xcfe1de83c1067a 0x12c4f6866f06f9 0xef419f83ad0296 0x14c4384872b0e66))) (q (q (w 0x119639884c70e5e 0x19b448184ab09a1 0xedc03c807f0c1e 0x14c4384872b08ca) (w 0x131c397833d1502 0x109c232c7350e62 0x23ca213c73f0e76 0x1bc291849b12c6)) (q (w 0x106c1d087f68a7b 0x295e29488f28fef 0x2972547c1090581 0x109c232849b0a7a) (w 0x178a213c73b0e7e 0x157428784658b8e 0x1344269840b089a 0x1cbc2f6872b0e66)))) (q (q (q (w 0x1ce41e18531098e 0x148c549453d9576 0x1ce22aec4470ac2 0xac42f44a93930e) (w 0x1bc29e873095b7 0x1bc55d8739130e 0x1cb4213858d084e 0x131c4be44278e62)) (q (w 0x2b0a29ec52314ae 0x13bc2e6872b0e66 0x289e0d18a269587 0xf0c561c54d1585) (w 0x1cfc396853d0e72 0x131c46f4add80de 0x2b740378adf8a46 0x2b1439b872d09ca))) (q (q (w 0x1734395873309de 0x2b1639f873700de 0xcf456ec4c70e5d 0x1bc479850f09ea) (w 0x1cec562873509ae 0x1ccc30b4ae18e6e 0x16c42fa4ae38e12 0x2b8c33184a715cb)) (q (w 0x15dc2bd81cb0a2a 0x15341ba89490a6e 0x1ccc39c89eb0786 0x27ae39b84d70e56) (w 0xcf41d58ac70e79 0x2174344867108a6 0xf041de84a70cca 0x111c26b84d3099e))))))))) (q (q (q (q (q (q (q (q (w 0x1cd44f5856f15c2 0x1cac399873f158a 0x1cc439d806f0b9a 0x26ba562c4270e6e) (w 0xcfc1d94ac78b8e 0x40c4c9433f867a 0xf6419f83710932 0x17a42f185ab0b2a)) (q (w 0x1ccc19e84f50a1e 0x1bc56e87090e56 0x2b1c4c9c73509ae 0x171c2ff4ac780de) (w 0x289a571c54b15c3 0x2b8c2bb857b13a6 0x1cac399872f089a 0x102c03784ef0b9a))) (q (q (w 0x1ce41e184d309a2 0x1cec3988ac5158e 0x1cc426384270e6e 0x109c39b873b1326) (w 0x177c51149938e62 0xa8c2f249d38a1e 0x2b7c5494a238b8e 0x18da549c06f0e5a)) (q (w 0x67400e81810c26 0x2a044b3843306f6 0xcf419f84f509f6 0x135c384872b0e66) (w 0x2a4c39a8add033b 0x1cc439d8993088e 0x109c39b872d09ca 0x14f456187389327)))) (q (q (q (w 0x1cb4272806f15a2 0x114a29ec73f0e6e 0x113422486650d12 0xcf419f819d06ea) (w 0x135c384872b0e66 0x1cd44f5856f15ba 0x1cec03785cd0a7a 0x126c4b1873f0e6e)) (q (w 0x1cb421389930b1a 0xdfc4a3419d8e62 0x171c17a8602867f 0xdae1b588f2884f) (w 0x19ba29ec5730bf5 0x240c03c807f0c2a 0x15ce19e8a81076e 0x16363088639036d))) (q (q (w 0x1b2c224844d14f5 0x6742508a5f08a2 0x1ba31cc73f0e76 0x140422246cb8aae) (w 0x17a42f3827f082e 0x179a4a3c2a901ce 0xf6422249938546 0x297e11b82cc93d7)) (q (w 0x27040ce4a7b85e6 0x243a365c6cb0e7e 0x92c39282cd019a 0x179c23082d50546) (w 0x16ac33c87270bf6 0x293c3168a170a96 0x1cb419984031386 0x1734384872b0e66))))) (q (q (q (q (w 0x674298847b00de 0x28fc5274a178e76 0x246c18483df0506 0x7ec10f83710e52) (w 0xcd42b185890a86 0x1ccc396890d142e 0xeec25085310e56 0x1ce439d83bd0782)) (q (w 0x4c41e286a90786 0x1ce452b819d00de 0x1b2c27181310786 0x67439f806f0c72) (w 0x161424d8ab68c73 0x1bc2b08abb0a46 0x1b2e17f86028d53 0x126c25186eb0b8e))) (q (q (w 0x1aa439c895d142f 0x1aa6037819d0c72 0x67431c8a1700dd 0x270c1cd8aba942f) (w 0x297439685610a86 0x18e435484e3142e 0x18e60ce847b00de 0x1ce4354c3c3146d)) (q (w 0x154c44c49c38e6e 0x14d41a0833b0092 0x1cd426b84f50a76 0xf9c4a189c30a46) (w 0x1cac399897507be 0xddc39d806f0e12 0x143c0ce84a10e6e 0x270c479806e9387)))) (q (q (q (w 0x1baa50bc6390e7e 0x28fe24d84a314de 0x26ec1f0835314c5 0x15dc2a58a3f12ea) (w 0x148c39c83c30fea 0x1bc384872b09de 0x1cdc2878a1706ee 0x28fe39d819d0c72)) (q (w 0x24a40da83e70c29 0x127421086630e4e 0x1c243958733093e 0x108629a854b0a76) (w 0x184c31e811b036d 0x25d424383e70092 0xd0419d81cf0842 0x135c27a853b0a6a))) (q (q (w 0x1c243958a3f0e6a 0x18e439b83770e76 0x6de2878a17033a 0x6dc0378465142d) (w 0xf7e1ef8a14836f 0x6dc232c4471219 0xbfc3034639833a 0x126c251854b0dd6)) (q (w 0x1ce41e189bb0aee 0x67428785df0a46 0x18e439f81b7088e 0x261c0db463d80de) (w 0x24a42ae87389253 0x18e439f81b700de 0xf0c41887388abb 0x288c03748318776)))))) (q (q (q (q (q (w 0xcc31e86390e7e 0x18f4396855d09ca 0x15944e284ce8abb 0x674223872d08ce) (w 0x6dc31c873f0bbe 0xf844f1463d80de 0xcec21084ce9253 0x135c39f84f50682)) (q (w 0x18f439b89c306ee 0x1cd4494872f0a1e 0x1cec0ce84470aba 0x20c4269463d836e) (w 0x6dc22386390e7e 0x258c0db463d8c7a 0xd0419d8420836f 0x1082418c4d706ee))) (q (q (w 0xee427d83c10032 0x1cfc0db88310766 0x1cdc1bb84d70c72 0x6742ae87350c7a) (w 0x10e4092419d8e76 0x1ffc26f836311be 0x16f44c941b78e5a 0x149c4fb820a8843)) (q (w 0x9c54a83f48417 0xfd221cc72d0a4e 0x1cb4013855d896a 0x18f61b489e88c73) (w 0x128c30182ff0dd5 0xf0c4e948318936 0x134a4e1c5230e72 0x91416649c588a2)))) (q (q (q (w 0x6dc1a78a8a93a7 0x1cac3998531024a 0xf640ce858f0e12 0x24721a7c44714a6) (w 0x278c39a49e988ca 0xd7c1ec837f14aa 0x27de3988125004e 0x138419e8aa30b45)) (q (w 0x1ce42918a158e6a 0x177c4fb87370d52 0x1bc396850f06da 0x1cbc0ce8465088e) (w 0x129c28e49f793d2 0x285e1e1833d1376 0xf64092846f137d 0x26fe223842f0866))) (q (q (w 0x16f451fc23f0b4d 0x1cd419e89be949f 0x1cbc0ce806f036e 0x289a4dfc9f713d2) (w 0x17bc2bd84ab11f6 0x15343548a171376 0x2a1c21748fb8786 0x207429a84a70756)) (q (w 0xeec1de85850a96 0x18f446f84d512ca 0x111c2c7872d0e6a 0x207639b873f0e5e) (w 0x66a28ec5ef0a39 0xf041de84cf094e 0x1ce440e833d0a3a 0x27dc4df873711f6))))) (q (q (q (q (w 0x1cfc23289e90e5e 0x1734384872b0e66 0x111c037819d0b1e 0x15944bb83f488cb) (w 0x1bc223872d08ce 0x278a28ec19d08ca 0x10e4092873507b2 0x10e6397844706da)) (q (w 0xcf422384f1069d 0x11ec21c81b70e6a 0x1cbc0ce806f08ca 0x22ec39c41b78a3a) (w 0x10e41a781b70936 0x674232806f0b72 0x6de23d851d0e5e 0x126c1a7c2530c05))) (q (q (w 0x2b042f284cd0873 0x6dc398863906da 0x119403785b9088e 0x20c44b141b7833a) (w 0x674232806f0b72 0xa0c1568a6089e3 0x180c16a89c30bca 0x11942dc89630936)) (q (w 0x1cbc50a806f033a 0x6dc2788731098e 0x1cb422384650b72 0x23620dbc06f033a) (w 0x128426685f50776 0x1ce429189af0b56 0x12840db806f1376 0x1cdc2a58a6888cb)))) (q (q (q (w 0x1ce41e186a90aee 0x674037850f0a46 0x26bc52e44f18942 0xf041a983b28a3b) (w 0x250c20280a914a2 0xddc4ba85530c73 0x17d42a58a690e6e 0x1cac399851d0b56)) (q (w 0x6dc037819d0b1e 0x25d2232c4650942 0x1cdc270851d8cf6 0x20764e0873e8cf7) (w 0x135427a83ab09a1 0xf6424183710a86 0x14a433d8125004e 0x1bc0ce872d103a))) (q (q (w 0x1cfc23287350942 0x16744d140278a1e 0x25d2092c12507b2 0x49439b83770c72) (w 0x1ce42948335070e 0x16ec2fa854b12ba 0x1ccc39680270b56 0x1bc0ce858f0e56)) (q (w 0x9e39f890d0942 0xeae0ce85bd00dd 0x9c232c5bd0bc5 0x9e0db806f033a) (w 0x113422483730cc9 0x1a041ec842f0906 0x163c29884dd0b46 0x6444c437389aa))))))) (q (q (q (q (q (q (w 0xf8c1e083bd0086 0x24c44a183b907b6 0xcf4250837712ea 0x2974294812487b7) (w 0xdcc2d585f50a96 0x13d427c83db0e6e 0x143c2788735067a 0x674384872b0e66)) (q (w 0x1ba092c4a100de 0x4941d581b70bc6 0x2474013c73f004e 0xcf44cc88da824b) (w 0x148c294873506be 0x82c39a435f8a1e 0x19743368903067a 0x26ec1df85ef089a))) (q (q (w 0x14c41af87390786 0x1cfc037872b0e66 0x1cbc0ce80270e62 0x1ba092c50f024a) (w 0x16f40ce81b7135a 0x1ce4291837389c2 0x143c09287370d52 0x1cfc0ce806f0e5a)) (q (w 0x6dc037819d08ca 0x1cd455f8a16824b 0x15bc35487370416 0x163c384872b0e66) (w 0x494263872f0e7e 0x674013873100de 0xd7c1b941258a1e 0x1cc4263872f0a46)))) (q (q (q (w 0x49439c819d004e 0x6dc232872d00de 0x12fa013c19d00de 0x16e41fa860105ee) (w 0x148c396867a824b 0x16e42f1895d0e72 0x1bc013819d036e 0xd7e12986008417)) (q (w 0x159c1fa43738ac2 0xeae1f884b5066a 0x168c1d5820b0e61 0x148c294837309c2) (w 0x178c396895d0e72 0x6dc01385b90bce 0x179c21c806f033a 0x6740db80270b72))) (q (q (w 0x275c2d1402780de 0x676050861280df 0x2b5a0dbc5630669 0x40c0a5420b8ace) (w 0x85c313864086e7 0xfd62db859487b7 0xcd221cca390669 0x27b2232c4b51476)) (q (w 0x269a270c14b020e 0xcc425f44f184a2 0x83c10986168b3b 0x14640bb84f68bdf) (w 0x18e617882ca8c4f 0xc4428781fb0af1 0x199434c85b28c83 0x19b625b86028b67))))) (q (q (q (q (w 0x168a33dc40d0b65 0x19ec2fa47098b76 0x2a6c48283348cf7 0xccc238472d8ac2) (w 0x9042d34733865e 0x8c632382308483 0x1662323c41307fd 0x15d418447358b56)) (q (w 0x10c22bac4d30bba 0xf84217473787c2 0x1cfe41382cc8e73 0x179a40ec22704f5) (w 0x171c30148318b8e 0x23ee2e0860091b3 0x17fa2bfc57f0bfd 0x17fe2b385850bbe))) (q (q (w 0xc42481c0bb07f9 0xe7c034490583f6 0x24760888484873f 0x3a498c50f0af9) (w 0x1bb24ccc02f016a 0x1284251875905ee 0x26b60dd82ce9347 0x74c1c9840f1009)) (q (w 0x4e609d8139033e 0x134a09dc2d9060d 0xa543ab41d3878a 0x103e0de82d28727) (w 0x1bb24dfc45f1219 0x137c2a449c19306 0x275e0d381f49387 0xc124f4c45f0ead)))) (q (q (q (w 0x45c30a49f7852a 0x80c3084a158226 0x80c0b74a1783fa 0xf143554a2783fa) (w 0x28ee14986169473 0x294e20e84130b45 0x7da52ec2f70c09 0x6f41674a61810e)) (q (w 0x29a626f8a5294c7 0x7e2543c41307f5 0x33c0a64a8b838e 0x27e620989f89527) (w 0xe0a551c23f0595 0x2aee2a48545073a 0x11d623a833108ed 0xcd223bc2490599))) (q (q (w 0x29a446f8abf86da 0x16f42d24a6989be 0x24cc4954ac1847e 0xb3c05b82ca9267) (w 0x2b0e0b881e8816f 0xf5a562c22b0b2d 0xa1c18243998732 0x2b46059800e958f)) (q (w 0x2a6256ec1cd1135 0x62413f4adf8376 0xb5416d889695c7 0x2b9e0d881e4912f) (w 0x5f60be81751135 0x180c30083a5097d 0x16ac22385e295d3 0x2bb628784f695d7)))))) (q (q (q (q (q (w 0x1802577c22b04d9 0x139c44d4af184a2 0xb42864af38632 0x16b42ec402d8056) (w 0x2bde287857895eb 0x143257cc5b90b45 0x5c440e4afb8062 0x2bf60b881e4903b)) (q (w 0x6da49ac3bb1269 0x5c44784aff911a 0x2c062a685f691e3 0x1792581c4d70b2d) (w 0x196255fc24b157e 0x92c2f246598aca 0x196418f8abe960b 0x294c2dc85a50b46))) (q (q (w 0x19662dc85a512be 0xe762a2839d0a91 0x7aa583c3c30af9 0xdb42954b0982f6) (w 0x2c36041814c9617 0x5ec0f44b0f819a 0x2c4e1e183b49623 0x2c1258ac0db0861)) (q (w 0x1d4a582c5a51616 0x1a1c3eb4b178d0e 0x1dac08487009633 0x21ca58ec94f1637) (w 0x2c56287894f162a 0x143c58a894f0ea5 0x124c52a88df0a96 0xc7c277843700de)))) (q (q (q (w 0x294c22385a307b2 0x236c55f4a55960a 0x294c52a843700de 0x257c2d285a3063e) (w 0x2c34013495f8b4a 0x2afe19e83b894ab 0x2c161ce856d0a89 0x2c5636082190f05)) (q (w 0x2c7e2a5849b1421 0x7d40f980551449 0x2c8616780b7144b 0x15aa591c2570b49) (w 0x2c962c3858b0746 0x1342593c3770ef1 0x2cae2578b29878a 0x1dda1a5ca790695))) (q (q (w 0xb2a596c77d067a 0x2e42d34b2f84a6 0x2cce20a83fa9663 0x1c1a597c24b165d) (w 0x1b1a59ac4a10946 0x1b6259bc70508be 0x1bba59cc7c508be 0x15842c34b3b8946)) (q (w 0x2cfe34184da967b 0xed25a0c3770765 0xcdc1dc4b4386ee 0x2d1e0c38280968b) (w 0x2cd437c84af0f8d 0x2d262dc8600966b 0x15a25a5c4d70e9d 0x6f455d4b4d874a))))) (q (q (q (q (w 0x2d3e0de85489577 0x11da504c5ab1411 0x2d343014b319662 0x12445994b518c02) (w 0xb40c581f69667 0xa401781f696a7 0x9ec5abcad116ab 0x12d425f4b5984fe)) (q (w 0x107c53283a116b7 0x2c2e58585e696bb 0xccc1eb4b5f8bca 0x24f402d82cc96c3) (w 0x71a5b1c25104b6 0x15e25b2c1f700ae 0x167c2714b678a22 0x2dae178831096d3))) (q (q (w 0xedc1ae8015006d 0x561e2809109a6 0x2462b08a451175 0xd763008b5d0c09) (w 0x180245dc5230b0d 0x2252522c5c705ea 0x15843004b5d93ba 0x2dbe12985e496db)) (q (w 0x180a5b8c1b10a6d 0x4ca5b7c5c716de 0xb2c166805b1662 0x2dd61bb848696e7) (w 0xcd25bbc3d50669 0x13ea5bcc5630a4a 0xa9c2f44b7b89ae 0x113c22886e4854f)))) (q (q (q (w 0x2dfe22f86d696fb 0x1eda5c0c3d90b51 0x9ea5becb7d16fe 0x11443714b8384a2) (w 0x2e1e02b81f2970b 0x7da415c1bf1055 0xe9c0344b87970e 0x179420e8afe80d3)) (q (w 0x15ea1d3c5e9164a 0x8f41664aff842a 0x111c2f48b7c9713 0xb3c0dd8ad09717) (w 0x23442bd4b8d859a 0xf0c4dd8b8f8936 0x2e4e1e187529723 0x2e5633180770c29))) (q (q (w 0x13925cbc5cb0669 0xc7c4cc44e58642 0x10ee21d89f89333 0x2dfa1cfc053073d) (w 0x16fc25949f9889e 0x2d1e0758b468967 0x2942579c16915e5 0x13b42d94a51862e)) (q (w 0xeae18f83aa8b67 0x5f2231c463128d 0x13a44ed417d82c6 0x151402f8382928f) (w 0x92459849db8a86 0x1c9e4a287269663 0x17e25bfc187159d 0x75c4024b9985ce)))))))) (q (q (q (q (q (q (q (w 0x2e7628887529737 0x6025cfc4d709ed 0xbec18840218042 0x1b125d0c29f0303) (w 0xf143524ba3878a 0x2d965b281f2974b 0x15aa5d3c29f0621 0x5c40fb4ba9865e)) (q (w 0x1a0c26e4bab80d6 0x2ebe19e87dc975b 0x9fa5d8c189110d 0x2ea42964bb38052) (w 0x9fc0c48b5e9753 0x2ede02d8a24976b 0x2ee62838a790a5d 0x2eee287833710ed))) (q (q (w 0x2ef62a1805f0385 0x279c28f4bbf8a8a 0x2f0611c827a93cf 0x1f663ec85110fd9) (w 0x1ee21a5c34b0a19 0x1e1a5e1c7b50b5a 0x2c40994bc58942 0xfe1b7803e978f)) (q (w 0x22244eec9dd0599 0x39c13e4bc985da 0x1fac2d687e69797 0x2f3e0f68310979b) (w 0x1632444c2ed1112 0x1360b2804d039a 0x1d5a2c6c62b0ca9 0x6f45904bd18b5a)))) (q (q (q (w 0x41c082861497a7 0x2f5e065861497ab 0xb4a5ecc21d03e9 0x21c0fc4bdb846e) (w 0x2f7e05882d297bb 0x914556802f04f9 0xf1e1e388ea97c3 0x2f8e32b83470a15)) (q (w 0x2f962e2841b0bcd 0x2eca5f3c5490ad1 0x61c0fc4bb38056 0x2fae12182ca97d3) (w 0x9f25d4cba91649 0x62413d4bed81d2 0x121450485f897df 0x28960968a249413))) (q (q (w 0x9ba5f8c44f099d 0x95c4d74bf38456 0x2fd6291843d0bd2 0xb325fbc2ad0bc9) (w 0x159c1eb4bf985ea 0x16225fdc5870b16 0x16042f24bfd86ba 0x42437c4bff8c02)) (q (w 0x300e0a5880b1803 0xca5ffcbff0621 0x171c5ff4c058a46 0x301e0d882bc97ff) (w 0x17925ffc2fb17fd 0x135c3de4c098b72 0x30361e983349817 0x24ba600c11b1801))))) (q (q (q (q (w 0xbc43004c0f86ee 0x2ffe1568bfe9823 0x1b5a609c195170d 0x1b3a60ac0db019a) (w 0x24043714c179202 0xac0e381f49833 0x42c3774c1b8006 0x1b340678748983b)) (q (w 0x33436e4c15982a 0x89c4bc4c1f82f6 0x308e038880a9843 0x9c2612c0830771) (w 0x11456e4c2781b6 0x2862614c1e903ca 0x8241834c2b8212 0x2841148272985b))) (q (q (w 0xafc02481b8985f 0x39400741b9857a 0x1ff40074c3181c2 0x9f4017825b16c6) (w 0x30ce128825704f6 0x184a61ac22b1395 0x13cc5774c3780ee 0x19b437b44f38bb2)) (q (w 0x2b4a336c7b90f56 0x12bc2fc84cf0b56 0xc8418f894a95a7 0x30ee12285a69873) (w 0x199261ec0710295 0xf245cd4c3f894e 0x20fa5cdc57d0af2 0x27242684bb39766)))) (q (q (q (w 0x115c22d86630792 0x115c22d86649393 0x310e0d385389883 0x115c2da85ef0d35) (w 0x3102622c5dd0bb2 0x153e2bb84d30a9e 0x198a29ec53d09a1 0x16ca2bbc4ab094e)) (q (w 0x17d426783c9081a 0x25242f7857709a2 0xe042a449498a9a 0x3b622d80ec9883) (w 0x9fa61fc4ab187d 0xc120c6c18d01c6 0xd642eb4c4790a2 0x312e0a886b49893))) (q (q (w 0x612626c1891771 0x6160f281e70032 0x15e41e481cf0fe5 0xb5c51d47f38afa) (w 0x28ee10483071032 0x1762627c28d0c2d 0x18cc0c24c519786 0x10444004c538c22)) (q (w 0x115c31984cf030a 0x28ec16b86630c22 0x206414983070362 0x1ed45e18ac4830b) (w 0x18401084f6958b 0x18cc0c140218a22 0x6fc0fa40618c22 0x2216042888498ab)))))) (q (q (q (q (q (w 0x1bda62bc1550ded 0xb41a54c5982a6 0x230646083e898b7 0x239c62ec4af0ded) (w 0x133a62fc2d505de 0x185c2bb8aa7954e 0xc12630c30501da 0xfe42d34aa7954e)) (q (w 0x319608d82c098c7 0x1ddc63187ab05b6 0x98c5764c63834e 0x272c0fd83050b0e) (w 0x14fc26f87af1482 0x69c16d85a509aa 0x1ddc3d887490f66 0x319e08b860895db))) (q (q (w 0x8a41608c698c22 0x29044e5820f0426 0xb6c38987ad0f12 0x69c57687770e92) (w 0x7ec5204aed8022 0x2bb6576883e98d7 0x318e3d881bf18c6 0x1dda636c5230bc9)) (q (w 0x1aa44394c6f988e 0x13bc63785e50a1e 0x14c416d85a50cae 0x94c3b08c630eee) (w 0x272c3bb4c6384b6 0x318c3a487b50456 0x2bb2631c1a70ec2 0x20bc141825f015e)))) (q (q (q (w 0x1ec42d381bf0eee 0x1ddc16d8c4695db 0x45c03f889a988f 0x17dc160814d03aa) (w 0x272c520822904ca 0xb6c38987ad0f12 0x2bb42de8c4698df 0x156e314855a95db)) (q (w 0x1d245768c350f69 0x1bda576c1a70eee 0x153429b4c358212 0xa0c636885098e3) (w 0x1ddc638882f0f66 0x14c432b84d5034e 0x1d846318aed0b4a 0xc141428c6e95db))) (q (q (w 0x1ddc3a48c6385b6 0x2bb43b085ab034e 0x8ac0d389ca95db 0x1ddc3a48aed0f6a) (w 0xdfc3d54aed8ec2 0x2b5c2b1890d0a8e 0x1b5c430878b088e 0x31be4178283050e)) (q (w 0x6e2639c35309e9 0x135431d84f704c6 0x152c2ac85450c52 0x143c14282db0bee) (w 0x261c2f385e90b56 0x31bc3d9882f0506 0x76438987ad0f5e 0x182c4af45598f62))))) (q (q (q (q (w 0x182e43784df0a96 0xb6c3a48c470ab2 0x151a2acc7b10eee 0x1dda1bfc56306fe) (w 0x18ec0dc4c47905e 0x272c52081cb0c52 0xa1416d87130f5a 0x1ed41158777188e)) (q (w 0x6e60ec85590e92 0xf3c2878c7309a5 0x190c2bb8587042e 0x185c2a585330f66) (w 0x17e40fd89490c52 0x318c52081ad0bee 0x76438987ad0f12 0x16942d587af05b6))) (q (q (w 0x195c4178289050a 0x163c29887770e92 0x15664b289ae8a67 0x17dc35a85ab078a) (w 0x27342c5854b043a 0x16f44d746298a46 0xeec26984470c77 0x2bac26946298c52)) (q (w 0x1aa41e185f70a1e 0xb6c31487b30a9a 0x1ddc299882f10a2 0x19cc1f445338372) (w 0x165c2cd862b0b62 0xafc0d681130236 0x532314c2db1396 0x2bcc06b82730032)))) (q (q (q (w 0x18a40da81ad0226 0x1c4c3d689cb057e 0x311c142822b05b6 0x2bb40dc85330f6a) (w 0x6d63b087770e92 0x6e615f82650291 0x14ce3d5811b057d 0x3052321cb2b0ded)) (q (w 0x1ac4eb494982a6 0x7da4ebc14b0582 0x30540a64aeb80d6 0x86435a807302a6) (w 0x2cae0aa86b495db 0x54c60a814d00e6 0x6d43b081090dee 0x318e0ab86b4988f))) (q (q (w 0x31be0a4893f182a 0x179a0dac1b5188e 0x31ce2de8c47855a 0x4c263acb7d0bb5) (w 0xf445594c7787a2 0x31ee25287aa98f3 0x1b5a63eca150cc5 0x182263fc749158e)) (q (w 0x1b40a64c8181ae 0x834308860901ae 0x44c08b8a410422 0x1e240a886b5122e) (w 0x89c3a487130f5a 0x31fa106c761036a 0x278437b491785b6 0x89c48b820d18ff))))))) (q (q (q (q (q (q (w 0x1d843bb82db036a 0x245e17089e0841b 0x69c0b88aed03e1 0x53403582bd04e6) (w 0x1bdc0a98c150e92 0x6d4113820d122e 0x44c44d41f18ec2 0xa2c021806d15db)) (q (w 0xb7c137814d0292 0x1d240aa86b503e2 0x1bdc0a98c150dae 0x1d840da8227122e) (w 0x8343c487ad0e26 0x934125886a836b 0x2d2410587b283e3 0x214410a85b90bce))) (q (q (w 0x1e2c18283070506 0x22bc3db420b8eee 0xa2e17f87b8841b 0x2d2430183a515ad) (w 0xa0c42885b90bce 0x7ec1458c838612 0x1ddc0da87b90f16 0x321e2d581b2990b)) (q (w 0x24fa145c1b50515 0x2d940b88829056e 0x18142dc85610f6e 0x1ee43a487610c06) (w 0x12dc2644c89836a 0x6d43dc820b1912 0x1ad4642828b0eee 0x854641420b82a2)))) (q (q (q (w 0x1ad4145820b0f66 0x1ee43bb878b02a2 0x4ec3bb420b836a 0x7ec3b0820b0dee) (w 0x42416c89d68517 0xa2c3b087770dee 0x2a3425a420b8416 0x320e08489d68517)) (q (w 0x1dda642c02b0329 0x31d43db4c899146 0x1eaa645c5ab0b72 0x180c646c4b70ff6) (w 0x1ee43b08c891916 0x1b5c1438c15036a 0x9ba644c7490eee 0x323e0a48c8b856e))) (q (q (w 0x1bda644c20b1911 0x1b5c6448c919856 0x82e3a487610416 0x1dda644c1a30bb1) (w 0x16da649c1fb060e 0x18cc3084c958812 0x35c02286088c67 0x1fec40582c301a6)) (q (w 0x65c0304c978236 0x8ac4148bf3003a 0x171c428406185ae 0x1ee43658777060a) (w 0x13cc0304c99836a 0x1eb43db8851115e 0x8ac2cb87770e26 0x17a2030c7490f6a))))) (q (q (q (q (w 0x171c0304c9b95ae 0xb5430185ab03b2 0x32643b081b50f72 0x8ac4f040618416) (w 0x1ddc16c87490f6a 0x1d8410580610dee 0x278612688c280c3 0x1d84115820b0f69)) (q (w 0x12dc299420b8e92 0x325c3084c7f98fe 0x1c4c3d68789050a 0x312a64cc7770e92) (w 0x1e2464b86110422 0x326418487130f5a 0xb6437b84b70f56 0x1ddc3a48c7f05ae))) (q (q (w 0x30546468c909897 0x82c0308c4b0dae 0x6d43dc87490ec2 0x82e08f82c280c3) (w 0x207a625c5b90c05 0x86c3d9815316fa 0x134263fc2190d6a 0x231463a4c918946)) (q (w 0xbf40a983110506 0x1843db81b50f72 0x31d66418760918b 0x320e24d8b7d099d) (w 0x24fa5feca8d17f9 0x1ad463f86f70212 0x24fc35a4c7f8432 0x1d8464bc10902ae)))) (q (q (q (w 0x30ae61586d69933 0x1d2446286f71932 0x23163b0806118fe 0x86c3d983d1138d) (w 0x1ad263fc2190d6a 0xb5463a4c9992e2 0xc4263ac1530dee 0x31fc6418c750556)) (q (w 0x2362462c061118a 0x325c37b4c7585f6 0x1d24615876105fa 0x6d43dc82fd0dee) (w 0x2312615c76100c2 0x1840da87b918ea 0x126c10c8c9898eb 0x1bda63fcbff0f66))) (q (q (w 0xac460a8c8d1282 0x1d8463f8c2b0622 0x1ee463a8061118a 0x35c0a64061836a) (w 0x44c08b860900fa 0xc1418381b9142e 0x6e616d8ab4836b 0x1ecc43983a71175)) (q (w 0x2902462c7af0f16 0x1e240da4c2b8412 0x1d240dac7130f5a 0x1ee43bb82db0e5e) (w 0x2b5263ac0610ec2 0x148263fc5f90b56 0x148627b84fb06aa 0x30be1148c2f057d)))))) (q (q (q (q (w 0x184434084dd0c4d 0xcd2646c6090c26 0x325e2c4888d074a 0x2a3e0a98a8f0ded) (w 0x1ad264cc2670299 0xa3444d4c9d843e 0x53c06b8c8c993f 0x35c64f4c8d8576)) (q (w 0x30bc646827304da 0x32360d481af02f6 0x26cc0a580111429 0x17ec1a883370aee) (w 0xdc42a583b50772 0x1ebc26f89c310de 0x1b5c54781a7191a 0x1eb43c48083105a))) (q (q (w 0x1edc39787490e26 0x2a3e298858f0f72 0x7ac595c0711655 0x31d2646c7af02f6) (w 0x5cc1364c9f82a6 0x327c36b4ca1851a 0xb8437b8083105a 0x1843978749151e)) (q (w 0x2a3e3b087b918ea 0x184426d81d516e1 0x5cc50a86090d06 0x20c41081eb02f2) (w 0x45c37b8c8d09de 0x1e2416081130212 0x6c42c787130f5a 0x54c36b4c8d8f62)))) (q (q (q (w 0x327e17086f7105a 0x328e08982290585 0xb8437b8b2b193d 0x1cbc3a48a8f191a) (w 0x1d843dc8c7500c2 0x7ac0a28272951f 0x5e40b98af2991b 0xaf408b82df191a)) (q (w 0x2bca64fcca30586 0x9cc14680d301ae 0x13ce115817b09e6 0x313c30b817315dd) (w 0x14c427984d90d06 0x6a40d787130f5a 0x1ec2279c22b193e 0x8ac64f84f30362))) (w 0x2a3c3da8bc3158a 0x18439787490f6e 0x279c7b90ec2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(10,9740097065692600344590),(16,727945317275275029472891748392),(19,1425454),(22,127008760782983),(25,1044962122311057582),(31,128103306305670),(38,30225912776728251994562600),(48,963872587053916246),(52,130301792723082),(55,9003105606939157643476),(72,139104396075228),(91,103366643761299),(94,5838921742),(118,991305),(146,626472924476854018960980017339),(152,8389353552),(156,1115162498626862568999740453831568170053509146),(157,35738087718941),(183,1819509227992186914),(190,255045873673460613462607675402),(192,139101174431920),(193,10847144907794660253702),(194,11053866270076140232873250319093337630231622967330),(198,1040432681274515591),(205,18943527403751223005433429638244778050),(206,122406174359336165880971270),(213,264949393987743655112111964166),(217,128101225758776),(218,64680704482130303977447471),(219,8892398125846535667906),(220,101713214709819),(233,720913),(248,132504104624303),(261,409860005039521803),(262,9150548878163557408816),(280,1801471740409700370),(281,1378164161762451474),(282,1378164162030886930),(288,134156727763091),(325,76473450484239846096781488),(339,1121523865061171383),(389,8523265060698026549423),(403,14794739153262386675778),(415,1139539913509396685),(417,12027736550504988753992),(420,126458200129735),(421,1040455773099180166),(422,126457260597382),(423,139104597278905),(430,9335115465721481019580),(431,139104597409977),(437,136903694885065),(441,1269774),(446,12175328519691929477130),(447,1085496717511073962),(449,119860459298954),(450,128656552321162),(457,9150404751430072582169),(460,114912589840528),(462,129207784546474),(463,13624279181),(467,623997044324500793411344203952),(469,76473745663681217957617864),(479,68727060889677),(483,563012083009323025),(493,277328793753403656305107025936),(495,284756435538809090376894529542),(500,12470404365078758055954),(501,139104530219186),(502,12470512453668838203410),(506,112434676557185976996888658),(509,981902380739747986),(510,1089988771796639890),(511,1089990970819895442),(512,1089990970954113170),(519,1058448728716075162),(528,136905506881719),(531,139104932823227),(540,626472924366164548418442690754),(541,119861331779735),(549,869297544366366874),(553,891353100192596835057327996998),(561,9187518998433074962585),(562,76473745632143924931395778),(563,1121515618656944322),(564,977399330331181209),(570,136354006220952),(571,1094478076094660755),(600,2515266406971510306941989988876316),(601,1139544312226996437),(602,1139532216458084546),(608,138553297944732),(609,103916131205270),(610,1135028616360984765),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,15089828501748160110606),(625,16242229475),(626,16242262243),(632,16443203738),(633,9298276023517429809238),(651,122105972343539085047332898),(654,9003105606931707560027),(655,13282196222757367775272),(656,108807751488354105707266086),(665,8043744233740648800306),(670,563012082002788401),(679,1002768005996647468200628977730),(683,136905372786904),(684,1121530463808970832),(685,277331515939669825595971534882),(686,76473745663678469178458306),(687,13429788193594314162220),(697,2332739578841431260239334627360802),(698,544997683224911928),(699,15053106169082238533698),(703,9335151512112900833489),(710,1427696060410953762),(718,995415378108162204),(729,36272091640008665385730114),(730,1675407238955417684),(731,1675407239156768852),(746,4464621021529240969264),(759,15089945614032249954338),(767,76473745654662473696542925),(772,14351864145614343323654),(773,616567590478671111846506766396),(774,14499438098204019736582),(775,14647012050793696149510),(776,1747451633954258978),(777,14942159955973048975366),(778,15089733908562725388294),(779,1842027226129039394),(781,3350793),(784,3318039),(786,3350811),(787,544992186337779753),(788,170160293283374085117801820665218899181602),(789,1805998429110075426),(790,14499591248083033849922),(791,3187043),(792,846779546028261515),(793,1328616868608802850),(794,6241755206),(796,1139516821147631786),(797,1121529914053157080),(798,9298244509318174679241),(800,8597052036443175526508),(801,963856090553565201),(802,34458075451054093767082002),(803,1089990971155439762),(804,11326598117525976858630),(805,3350835),(809,3350841),(811,15705358563),(812,1139547611231772898),(813,3187015),(814,14647165200672710262850),(815,3318099),(816,136905573687388),(817,15052993570294320398402),(818,14942313105852063088706),(819,102158438020457321854566470),(821,124804368777350),(822,73752371049700833052246044),(824,3187027),(826,80273610948643),(829,20771621605574722358532351492748804162),(830,80273610948709),(831,1035908187906162790),(835,925784),(842,1089951383434608754),(843,123615616849935886723506194),(846,1080944184179867760),(847,702641815480746012),(848,1116972981198831736),(852,68727060914280),(869,139104597278877),(890,1053922586415644778),(900,1121529913046376658),(904,657604719695413264),(915,102266258800666),(918,9335137998014409965762),(921,136354006221005),(922,134697892593714),(923,517963990832963606),(924,517963990832963654),(926,102158511920029105136517204),(927,73449401725068866288173190),(968,409875400350056518),(1004,9150675058121249792105),(1017,110016824886426573855916075),(1018,7583907910),(1019,121510599205058),(1020,1117024659184681049),(1021,6107389974),(1022,846779546229465235),(1023,1094503917638443206),(1024,544999334170386520),(1025,1080990364070625361),(1026,247613398103517356856353030178),(1027,15839617219),(1028,100615380738099),(1029,6107389966),(1030,1058448728514674830),(1031,307042076882518952193550516258),(1032,463901001410535466),(1033,103366643630123),(1034,828762948495417479),(1035,1094478076094898346),(1036,62126769504303),(1037,1080983767806247005),(1038,101167351095335),(1039,7584022545),(1040,481917598943272974),(1041,8120885328),(1042,544997682688041008),(1043,8965991420966902775942),(1044,544971292731129894),(1045,1062978716488294539),(1046,3691192334),(1047,68723839295544),(1048,139104932790456),(1049,1044962122311065775),(1050,1121523864993988761),(1051,1139547611231568050),(1052,1139543212648317130),(1053,851266649557827642),(1054,1121530463808848073),(1055,963850593868234838),(1056,707150362641645626),(1057,981864992377716826),(1058,1134987379708313724),(1059,864771402066083904),(1060,837749804301860922),(1061,1040432131049119914),(1062,98410317701146),(1063,819735405792378934),(1064,9150548936445525671993),(1065,1040432131183337622),(1066,1117010367546597430),(1067,1121530462063755417),(1068,1121496924475826326),(1069,963876435813646394),(1070,14315123807345938333762),(1071,1139547611231617208),(1072,136905506881720),(1073,846779546229497995),(1074,103366643826827),(1075,1058448728581857446),(1076,1062978718233223343),(1077,1085473625686343855),(1078,1139547611231699122),(1079,1094504467595583658),(1080,9298280537558256320614),(1081,9187528005075795230806),(1082,247615514018863101733507317766),(1083,1044962120432017583),(1084,1040432130981970062),(1085,1134992872366907451),(1086,68723839205405),(1087,8929061886975671803965),(1088,15503745190),(1089,783706608773414958),(1090,842269899086766219),(1091,1117025214578606256),(1092,7121285486749557317799),(1093,842274297670213779),(1094,132505715417264),(1095,1117010367009726510),(1096,35737886384145),(1097,8929287095548503801968),(1098,12550873242),(1099,64684099083895969310842941),(1100,2028448957264014187361744988487686),(1101,247607956756593337525648572422),(1102,544998782736703544),(1103,481917598876090382),(1104,563016481592983602),(1105,12684107832),(1106,1116976274834137143),(1107,563016481593065532),(1108,463924642386993199),(1109,129207784136843),(1110,129207784038539),(1111,66524816007216),(1112,1139543212648317098),(1113,96218408665131),(1114,1103503419372044444),(1115,139102985822269),(1116,62129386684433),(1117,1121528814205984944),(1118,1116999922856960055),(1119,517967838720778295),(1120,2028463815567242959386078444011538),(1121,139102986404019),(1122,623997043328137891858948603990),(1123,139100838338653),(1124,16980476124),(1125,139104597278913),(1126,517946946456313882),(1127,517972787932512298),(1128,139102986403949),(1129,1085497268072218825),(1130,1044962122311188519),(1131,463901551636135983),(1132,139104932823228),(1133,1085496717980950733),(1134,9187577545770603921478),(1135,8560329705974532849858),(1136,1139544860908855483),(1137,1139547609688088764),(1138,1080959577744744497),(1139,563012083009683516),(1140,9150449786876590481433),(1141,563012083009585200),(1142,7084252354570109820987),(1143,9150670557827942711496),(1144,100615380688935),(1145,16712007896),(1146,544999332425170969),(1147,9187577558973267247304),(1148,1058442130840731787),(1149,139104530301116),(1150,684627416971264024),(1151,16616688732438838669006218255830958086),(1152,8120926233),(1153,1089988771796639923),(1154,106115490054193),(1155,1094477526070411414),(1156,133605831188693),(1157,56630755123255),(1158,8389353560),(1159,1269782),(1160,5838684185),(1161,1094498968359362743),(1162,101167351906451),(1163,68723436568605),(1164,563016481593032760),(1165,68725584314442),(1166,414381199000559645),(1167,127007620407462),(1168,1099011915513651410),(1169,1139547611298758872),(1170,68723839270941),(1171,76171514199766513923891408),(1172,517970588104065111),(1173,563012083009732682),(1174,1121528813870252208),(1175,50583642390587),(1176,128100688592944),(1177,73753440677124285508771914),(1178,132502963167313),(1179,8892267458776856535065),(1180,58830046847005),(1181,58830449500202),(1182,16443203754),(1183,213009),(1184,3959660566),(1185,68725584248858),(1186,385050),(1187,299613227610234533880162254882),(1188,963876435344465943),(1189,16309305554),(1190,134156727894199),(1191,7584186472),(1192,134698563895387),(1193,5436432410),(1194,15052993570294655942722),(1195,1121530462130856089),(1196,133606435250386),(1197,6107144214),(1198,925788),(1199,9187577560622870315190),(1200,180241),(1201,1777756),(1202,1777744),(1203,48384350666807),(1204,1121530463943065810),(1205,7584186416),(1206,6107627549),(1207,5838921754),(1208,7584055313),(1209,10134183995),(1210,58830046847058),(1211,1810520),(1212,1035929081647349934),(1213,7969961829224420171835),(1214,8560329705974331408578),(1215,56630755123222),(1216,62129319895114),(1217,8389328925),(1218,75264635363109004215287888),(1219,1777777),(1220,50031738896426),(1221,10402586679),(1222,8389533787),(1223,9187451427388851503174),(1224,606225),(1225,136905573990583),(1226,15905726568),(1227,66528037666919),(1228,116009685147786),(1229,950360688727310483),(1230,8670987639222433071242),(1231,136905506963639),(1232,9150666051479267770566),(1233,6973711533054328791094),(1234,414381198463688733),(1235,134702725218458),(1236,47832514355250),(1237,134156727894201),(1238,846779546028163211),(1239,1121530463808970968),(1240,972895731106103367),(1241,8523413684433464967302),(1242,1810649),(1243,1712216),(1244,1810545),(1245,7584055384),(1246,136905506832567),(1247,68727597654041),(1248,819740902477725750),(1249,1094503917571096746),(1250,5839126553),(1251,1810512),(1252,8275530163993799792220036462747714),(1253,562985691509047338),(1254,1121528814205984976),(1255,35737819283481),(1256,101167352135815),(1257,1094478076094898330),(1258,1121530462130938039),(1259,792729745711652890),(1260,1085489020191482032),(1261,1062978719844090060),(1262,8633923006042299809963),(1263,65893393987040003142942866),(1264,16980345011),(1265,56630755123282),(1266,133605831123122),(1267,297137347494842340576483147810),(1268,1116992769119141913),(1269,972895730300797011),(1270,15089828501748159987722),(1271,123617277192009961460531234),(1272,9187573055923462799573),(1273,2028456387322249135360833805762570),(1274,68726658129949),(1275,66524816048153),(1276,117657945710681),(1277,282281160218219458583758716934),(1278,15089909585234157207586),(1279,11878801468),(1280,11878801464),(1281,1085497266527543352),(1282,50031738937369),(1283,12507189738243388162054),(1284,73448811145479500027363354),(1285,544999332492271641),(1286,75264635322574957228515506),(1287,1085495067504287804),(1288,1139540462862344379),(1289,5838921745),(1290,15089733922307694616582),(1291,14315123796898765725730),(1292,3691200537),(1293,1237018),(1294,12684107824),(1295,1139544860908806301),(1296,106115489988665),(1297,139104932921527),(1298,66195846802871445708161179),(1299,14905419607257471377442),(1300,66526292623385),(1301,6107144206),(1302,2271899778577775247328590166507564),(1303,2271899778577775247328590166507581),(1304,277330306866276256178097160226),(1305,1269777),(1306,56630687957006),(1307,563012083009781840),(1308,100065222467638),(1309,1012671526310898963759201902626),(1310,75264524642109967228797122),(1311,134156727763131),(1312,68723839295536),(1313,68725584314397),(1314,139104932954299),(1315,14462706768234112671750),(1316,1062978719844114637),(1317,9597173830),(1318,901257829432717505183217172523),(1319,136905506832571),(1320,282280555275775397087943393298),(1321,133605831155925),(1322,1425430),(1323,136905372664009),(1324,753741),(1325,108807788399861599707005000),(1326,1139540462862295197),(1327,103366643867802),(1328,792729752825897095),(1329,1058449279075868826),(1330,1139532215182966941),(1331,9335115460773275992221),(1332,73450914551754191149826242),(1333,1643868842524737570),(1334,1139544311555875029),(1335,139104060407965),(1336,74962256293718162583216328),(1337,563013732679901276),(1338,14905419598461042745378),(1339,1085495067505336465),(1340,127008761258150),(1341,102816619405466),(1342,1085494518957662409),(1343,15089733908562725429258),(1344,63227757641747),(1345,132505110683753),(1346,134702792401050),(1347,981904030141407378),(1348,132506990485703),(1349,8633913992245169733770),(1350,132506990485680),(1352,1139516821147566234),(1353,5838675982),(1354,73450951463264434129682626),(1355,9335147005764091478195),(1356,12550750362),(1357,1139543212648243401),(1358,139104530219195),(1359,846779545692643467),(1360,1058449279075721355),(1361,133603280773290),(1362,4464634545524208762929),(1363,563016480049340476),(1364,1237006),(1365,139104395952333),(1366,1094477526137757862),(1367,9335137998015349522633),(1368,9335043359741414219832),(1369,8389263389),(1370,12415672380),(1371,1712220),(1372,262473513171289620815049670666),(1373,8670987648018593210506),(1374,2150183033198864495656684560629826),(1375,56630687907854),(1376,136905506963643),(1377,91812442529806),(1379,35738154885145),(1380,9187451394952519974969),(1381,563009333223710749),(1382,1139544862318362829),(1383,12282282134),(1384,873796744135131270),(1385,1121497470674108445),(1386,1121530453808390204),(1387,1121515617918664857),(1388,1121523862913605782),(1389,1121523865061171353),(1390,2028404386888058061867123749240838),(1391,102816082509963),(1392,139104932954332),(1393,1040432681274695830),(1394,563013182588420181),(1395,481917598943272998),(1396,9335151499467107565724),(1397,96768768655375),(1398,2028404386283632045547957184970758),(1399,517946396499173414),(1400,139104060145843),(1401,3652653506969536118790),(1402,563016481593163832),(1403,128100688822320),(1404,1139547611231699154),(1405,1040455769877831815),(1406,91812442529834),(1407,508966136890007569),(1408,563013732679901244),(1409,522480785875066930),(1410,1135039063265132714),(1411,7584153648),(1412,463901001343385614),(1413,9187577558973468688568),(1414,385046),(1415,3691372569),(1416,463901001410535438),(1417,7583907854),(1418,8929021365024385925136),(1419,131953609867318),(1420,131956831207512),(1421,1080966175620202523),(1422,8855274910680431263771),(1423,1139516821147066461),(1424,7158183480145401471146),(1425,133605830893746),(1426,1135039612953886896),(1427,981890279064297536),(1428,753681),(1429,7896075744593205125135),(1430,1035945574924869696),(1431,12550873258),(1432,1099011912359174291),(1433,995413179554291858),(1434,138553096110173),(1435,1116978479696125980),(1436,1117012564556595289),(1437,837755298839748666),(1438,1139543212648366256),(1439,224308023312483),(1440,58829979648070),(1441,58829979648014),(1442,13355270158),(1443,968374537145409671),(1444,1139547611231781052),(1445,8486321992267675230262),(1446,131957302051037),(1447,1058470170803527855),(1448,1139544862251368636),(1449,1040455770549117063),(1450,96768768532615),(1451,7158142941701373878410),(1452,58639691477384140665700490),(1453,76472712506381159533920412),(1454,1053945129558458539),(1455,1121530463741853880),(1456,117112015749264),(1457,16443203723),(1458,1053944579198673062),(1459,544997684567400496),(1460,134705611301043),(1461,1139516821147680944),(1462,1139544862318485692),(1463,139104932921564),(1464,486447590205251631),(1465,73753441096000287909757084),(1466,58830046847002),(1467,8892285521561663324305),(1468,72846525446946367144100034),(1469,517972787932479526),(1470,136353804386393),(1471,100617059221639),(1472,133605830836307),(1473,134702523932838),(1474,1089954680358510679),(1475,96768768655499),(1476,103366643630227),(1477,1044952773643403353),(1478,58639839069350577686372486),(1479,9334899240155627520048),(1480,1139514067401769008),(1481,131953609809974),(1482,16617053857906804222925970537476907014),(1483,1139545409590984898),(1484,563013731270271005),(1485,18777455058674114434406745160995373090),(1486,8855256877040266960950),(1487,517972787999858726),(1488,139101174423728),(1489,138548129792081),(1490,85771571306524),(1491,106115490046128),(1492,76171477306280015973630128),(1493,96768767614991),(1494,224308023345251),(1495,1135033558256771143),(1496,74962293209700666021634215),(1497,64684320575440791717101654),(1498,75264635363083714307678358),(1499,7158129430351393734795),(1500,1117024664487215270),(1501,1040432130981437511),(1502,8707921672960638042283),(1503,1062978719843827886),(1504,101167352037523),(1505,9298249001915302977622),(1506,1135012665455501376),(1507,981870491076845706),(1508,8633945524040772239534),(1509,968375087236792473),(1510,9298249016208954138736),(1511,7121289990348647784615),(1512,9150404784419448447030),(1513,8670843516337842946223),(1514,15089733908563463725062),(1515,123615100178949695544115210),(1516,1085463728873414798),(1517,102816619511962),(1518,788223404419457159),(1519,842270998262898835),(1520,1094477526137757831),(1521,8634121186418619629703),(1522,1139547609755197624),(1523,8855504632750777385130),(1524,824254950485901447),(1525,846779546565165203),(1526,968375087236792467),(1527,1040432681274720431),(1528,8120926295),(1529,517946396499173398),(1530,1121528813870309527),(1531,136905574121665),(1532,139100771729562),(1533,9335137996364001443984),(1534,9335137998562622144688),(1535,139104932995265),(1536,119857236893723),(1537,119857236893710),(1538,9187564043226314096814),(1539,481918149437308975),(1540,1139547611231748280),(1541,8486484121854260568154),(1542,8892285521561394888849),(1543,58830046847035),(1544,1139544861982597307),(1545,8486322025807343607942),(1546,117659959230487),(1547,837753101695549498),(1548,1089954680828477532),(1549,8633913992795529732231),(1550,837755298705260571),(1551,8486186851289478258711),(1552,1035929081647317043),(1553,50031738871825),(1554,4966629423),(1555,47832514355238),(1556,16616688737388483058371445666674262022),(1557,563012080190840879),(1558,62126769537071),(1559,270248416926547987),(1560,968380582781444234),(1561,134703195054263),(1562,963856087936098331),(1563,122406174417886808991981574),(1564,1990851),(1565,1099011913835569335),(1566,3154329617),(1567,14942425704639981224002),(1568,1058470171944239243),(1569,94015492808778),(1570,20605488388512722830974286035146907682),(1571,136905573990593),(1572,544999332492484681),(1573,1139547611231649980),(1574,9150666051479267631279),(1575,123617129618052973334986786),(1576,76171255823690161120264248),(1577,2069053383902597123219543992631330),(1578,1058442681200525451),(1579,963876432860856348),(1580,963876433397727260),(1581,1040455773099180175),(1582,963856090553622614),(1583,529896674458650665234094448726),(1584,2535600812171546618370355108315170),(1585,963876433397727248),(1586,50031806079018),(1587,117570471193471488425607174),(1588,2028404386283632045547957185036294),(1589,97315168198715),(1590,1121530463808970936),(1591,963876435343884314),(1592,563012083009732650),(1593,136905506881729),(1594,9298122889035471306838),(1595,68727060783121),(1596,68727060275217),(1597,8043744255183340355613),(1598,2028448957264014187375489957715974),(1599,1121465032866537532),(1600,117570471175457089647689738),(1601,136354274656408),(1602,126456052375695),(1603,134705811759160),(1604,544999330344738857),(1605,2250768520160596942870),(1606,2029367053930761338907),(1607,274752016621166614),(1608,6107562013),(1609,963875885252526140),(1610,1675407239156768851),(1611,72845935070059668730036400),(1612,31339772698638),(1613,9187523495984113320089),(1614,8892294519963012218896),(1616,544965794837422121),(1617,32439284350995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182430882011189 0x5ec0bc81730562 0x79c0f586d703f6 0x1e2408b8083105a) (w 0x53a547c7130f5a 0xb0c04181eb04d2 0x31d4030872f151e 0x2a3e3b087491946)) (q (w 0x52a562c11318cd 0x67c44d4c678576 0x319c139826d01ae 0x1c4c3d6878903d2) (w 0x5ec61781a9035e 0x1d2430587af0106 0x182e0d887b1034e 0x1ee430582b91289))) (q (q (w 0x1843978761151e 0x2a3e56286108c17 0x323416f817902e6 0x316216fc2c3057a) (w 0x20b436b88cd0212 0x2cac0a54c678106 0x319c17082b90dee 0x182c3da822b05be)) (q (w 0x1c4c3d6878909e6 0x1ee4030872f0e92 0x320216fcc750ec2 0x137427b44f381a6) (w 0x5e40b988fe8c17 0x1332595c1a9035e 0x12842fc44cd88b6 0x18545d6862698cf)))) (q (q (q (w 0x1dda313c22911fe 0x301a0dac749036a 0x21b45d6c7b1044e 0x143c27b84d50cb2) (w 0x1d240bd85b90bca 0x320659e87b298eb 0x18439781b50ec1 0x165c64a859a836b)) (q (w 0x325634d84d9191b 0x327e30886170c5e 0x137c32c4ca3850a 0x329e03b88fe994b) (w 0x7ac0f280170406 0x32a64148271056a 0x32a2655c2d702f6 0xb5c38987ad0f12))) (q (q (w 0x169464385069953 0x8244104c8789be 0x14dc1c680470abe 0x23fc64387b10a76) (w 0x1a4c3c48227056a 0x1c4c16b87ad0c2e 0x29e453288c2995b 0xb543c584df190e)) (q (w 0x1d840da82d90dee 0xb7c42887b70eee 0xb0c025819c995f 0x32bc3d881b10a76) (w 0x18bc26d8cad04de 0x5e40b9816f0c22 0xb5c2c78ca902e2 0x1edc4288cab0f5e))))) (q (q (q (q (w 0xb7c2f68777036a 0x1d843a480610e5e 0x6763c487ad0e26 0xfa430981af0415) (w 0x165c2cd85af014a 0x2b14161420b8cbe 0x18bc10584d90362 0x32840bc816f0c22)) (q (w 0x1ed4115826f15de 0x1eb43c48cab033a 0x18439787490e26 0x1ddc3b081b505ae) (w 0x1b5a0cec8510f6e 0x824654cad7139e 0x158428787b30bc6 0x1bc26a865709ee))) (q (q (w 0x312c25c84bb096e 0x13bc3c585b91692 0x10442424cab82f6 0x16642d585b70cda) (w 0xae400b8613014a 0x7940f4869b035e 0xa14181816f0c2e 0x1ed41158aef04e6)) (q (w 0x1eb43c4817b1956 0xb5c16a85ed0e26 0x16de2e682d90dee 0x135426f8b710f61) (w 0x152c25c84b700de 0x1ebc2dc8b491896 0xc0c5738ca29957 0x2b9e11582d704da)))) (q (q (q (w 0x1eac29c84b711a1 0x19b208fc11f0096 0x184c08e80a90e6a 0x13640d882c3023e) (w 0x185c317869b191a 0x5e40b9816f0c22 0x32ac3da822b15ce 0x1c4c3d687890b6e)) (q (w 0x1bdc16b82d50bda 0x6d40ce85cd05b2 0x1cbc3a487610eee 0x30d208ec2df00c2) (w 0xa0c0cec31105fa 0x7ac0fd814504e2 0x5ec0dac2c103ca 0x143c2888c808b6f))) (q (q (w 0x7c0f484f903f6 0x7ec59e466d802e 0x144400d87b303d2 0x137427b84fb0a1e) (w 0x19b41388c4f0d06 0x16dc0d781a90c4e 0x1c4c3d687890f62 0x6c40da45b782f6)) (q (w 0x6a4336889a836b 0xaf46508273035e 0x5ec38987ad0f12 0x189c11585b68c4f) (w 0x5ec61781b50f62 0x137c11383ea8b6f 0x16dc3d781b50f62 0x7a40fd819c836b)))))) (q (q (q (q (q (w 0x6761398283028a 0x6d60da82bf04da 0x1ecc532891f11a5 0x2dc42a585510c0a) (w 0x184c47f868109b6 0x1ec461a82fd023e 0x98c5958c870582 0x1eb43c482270452)) (q (w 0x1ebc2c7878b0e26 0x15460b9817902e2 0x152c28785790f65 0x137c43785071162) (w 0x1ec40d381db0c4f 0x5c42a88c07057a 0x6d62db87af036a 0x676115819d15dd))) (q (q (w 0x6a40ce817915d9 0x233415e8ca1035e 0x1e240da87b50456 0x1d243b087130f5a) (w 0x47416f80610e5e 0x12cc606419d8f6e 0x1ad42b08589151a 0x1e2c10081ff0f66)) (q (w 0x158447d41b583f6 0x14443d982fb03ff 0x1dc00b88fe8403 0x1c4c3d6878904e2) (w 0x329c040872e8aa3 0x1e240f581e5036a 0x1d243b087130f5a 0x6d616f80610e5e)))) (q (q (q (w 0x2c4a2dbc2ad18e9 0x69c2a4866d86e2 0xaf413981450f62 0x138c11588cd180e) (w 0x13bc0bd85b70f6a 0x16de5ff87b30e92 0xbec5a4854b16e1 0x1cd63d8886d09aa)) (q (w 0xcc419989090871 0xb7c6528bac8873 0x1cd4030872f0ec2 0x4742db87af194a) (w 0x1d84030872f05be 0x1024460486d833a 0x152426a85970b36 0x814299847b0cda))) (q (q (w 0x30bc139814503d2 0x1ec415f87130f5a 0xaf40d481a7180e 0x143c5fb42058456) (w 0x2a430986910fe6 0x13542cb859b0b56 0x1ecc2f687130f12 0x152c57b440997fe)) (q (w 0x76c20485450a0e 0x6bc102817102f2 0xafc3d882bd034e 0x21b43da822b180e) (w 0x1d243b085b70f5e 0x2ffc3d980610e5e 0x67608e82df033a 0x792102c07d186d))))) (q (q (q (q (w 0x16d2204c1d10352 0x17642ee869908ae 0x154403b81a30c26 0x7ec5108271002e) (w 0x8a415a81eb03ca 0xb542f687130f12 0x5ec20487b70b1e 0x14c4100860a8a67)) (q (w 0x5140f542018b1e 0x1ec40d885518586 0x9cc62786830402 0x1edc204853304da) (w 0x8060bd87130f5a 0x13dc28782ad1811 0xe942b4865909aa 0x8045ff8b491896))) (q (q (w 0xb5408e82df0ec2 0x1cbc3a4817b033a 0x6bc279420180c2 0x9cc65086110aa2) (w 0x1e243db84090a67 0x16d611587130f5a 0x30a432780c90539 0x5c58385150c56)) (q (w 0xa0c482817b03d2 0x1ecc2048aef04e6 0x8ac2da85cd17fe 0x1e240bd82010f6a) (w 0x1d243b087130f5a 0xc0416f80610e5e 0x3260ce82d5023a 0x1eac100c0470911)))) (q (q (q (w 0x17640d181b511fe 0x16942d485ab07b2 0x1c4c3d6878909be 0x9c400b81e5044e) (w 0x18439781eb0e92 0x16ac64441b58ec2 0x152c023860111fe 0x1a0228acb710a76)) (q (w 0x1ec428a84db040a 0x28841388017036a 0xad40f581e503f6 0x1eb43c48229056e) (w 0x1edc20482d50e26 0x3243d785b50f6a 0x184397811d033a 0x14cc16f87610e92))) (q (q (w 0x1c4c3d687890812 0x674030872f0e92 0x27ea0dac7610f6e 0x208429c8b71008e) (w 0x2a9228ac1d103ae 0x18042af88210b56 0x14ec2a5838d008e 0x18bc34984db16e2)) (q (w 0x145447f86110c2e 0xad41318c870f62 0x1eb43c482270452 0x1ebc16a85ed0e26) (w 0x163c0b9817902e2 0xcd42df86028453 0x46c3d5833f096a 0xcfe3c584df14f2))))))) (q (q (q (q (q (q (w 0x1a4c2ec85710abd 0x12c30086150b56 0x2dc429d854b071a 0x47c37b45338bda) (w 0x2cfc299410f821e 0x28441085150c2a 0x1c4c3c4826f028a 0x316208fc2d5021e)) (q (w 0x43417542dd85ba 0x18ac30485158caa 0xa3c36b82dd0c22 0x1ec4087811f0a67) (w 0x1eb43c482c3067e 0xb5418085ed0e26 0x1ec208fc58f0f5e 0x69c0d881db0c4e))) (q (q (w 0x5c43d78229023e 0x31a208fc17302f2 0x51405081e703a2 0xb0c38987ad0f12) (w 0x16bc1f441db8456 0x165c2cd8111021a 0x1a0c32a84d905d6 0x5bc627862b0cbe)) (q (w 0x322c14786d705ba 0x1c4c3d6853103b6 0x8ac16183010bda 0x18240e88610821b) (w 0x514050882103b7 0x1c4c3d6878917e6 0x4343d8810f0a66 0x1c4c3d687890586)))) (q (q (q (w 0x8ac16a83010bda 0x185c341410d8f6a 0x53c0b7820b09b2 0x6c40d482b903c2) (w 0x47c3da822b021a 0x1edc0da817902e6 0x1d8438987ad0f12 0xb7c030872f0e92)) (q (w 0x436064819d023a 0x8ac3da8ca50e69 0x312a08fc749044e 0xb546528b49169a) (w 0x47416f8bff033a 0x53e06487af021a 0x1a320dac6831929 0x67c0d287f309e6))) (q (q (w 0x6c40d781b50c2e 0x102413682730aa2 0x6be38987ad0f12 0x28520f0c1571829) (w 0x147a105c7130f12 0x75c2bd857906b2 0x1454579422983a2 0x323408782290c56)) (q (w 0x82c345869b036a 0x17b438987ad0586 0x1ecc2e682d50602 0x43e3d7811f17fe) (w 0x43c0d881a9193d 0x1ed40d7817902e6 0x1c4c3d6811f029e 0x6742f687490ec2))))) (q (q (q (q (w 0x1cbc06485cd0f5e 0x4345ff87b300c2 0x1622030c11d05be 0x106c64b40c98ac2) (w 0x128408d8a08821b 0x53403f8a14821f 0x20bc3dc411d8292 0x192c119411f8ec2)) (q (w 0x275c4e585770226 0x31840fd81cb01da 0x1e2416d8aa71482 0x1d8413087130f5a) (w 0x1842c787b70526 0x29040fe8c60829f 0x1c4c3d6878905b6 0x1edc0a7872f0526))) (q (q (w 0x53e3dc811f0ec2 0x15dc22d8c4909a5 0x29042fb81d50c2e 0x1eb43c482db114e) (w 0x1ed43db87610e26 0x47c149814f1786 0x43a0a7c7b90f6e 0x1622087c11b109a)) (q (w 0x54436b419d843a 0xcd41f889bc835f 0x16242c585630a52 0x2594210420b8f16) (w 0x82c119c3bb0453 0x1ee452081fb00c2 0x2532105c14f0ec2 0x1842c588610bbe)))) (q (q (q (w 0x231427786570466 0x29040fd820b0ade 0xa0c03087610f72 0x118208fc14f023e) (w 0x182105c62d0cf2 0x1ecc1e1814f0452 0x1ee208fc4c9023e 0x1ee2114c76118d6)) (q (w 0x1ee2119c7611482 0x2dda16ec7610372 0xf041d942df87a6 0x19bc331837d0676) (w 0x2854065829a85d7 0x129c1758653023a 0x45c08d8c7f0956 0xa0c0cf88c513ae))) (q (q (w 0x14c411483051482 0x98438987ad0f12 0x17343b087b905b6 0x15bc030872f029e) (w 0xd5461f8688823b 0x135c5bd84f70a42 0x2e1c5e08bb28537 0x31fc14d817103ee)) (q (w 0x2904141819f118a 0x4743d88229060a 0x1ee416d87ad0f12 0x1ed40a785cd0ec2) (w 0x15bc030872f023e 0xa6e4b987aa823b 0x12ac25385ef05d5 0x275c29e81170236)))))) (q (q (q (q (q (w 0xb6c38987ad0f12 0xcfe0fd85310e5e 0x2e1c5e08b55107d 0xcfc3d7818915c6) (w 0x1ee416e823303f6 0x1ecc030872f0ec2 0x6e43b0433f823a 0x9ec5c38b5686ab)) (q (w 0x18a21bec18915c6 0x135c63889d70576 0x1eb41aa837d0f5e 0x1d8416d878b0e26) (w 0x47c030872f0f6a 0x7ec3dc833f0f62 0x4743d982330426 0x47e1148776823b))) (q (q (w 0x52c08b861705d5 0x1c4c3d687890106 0x12ac25387610a62 0x67c0fe8c7f0942) (w 0xb7446283051482 0x1d843dc82db023e 0x47e3bb811d029e 0x47408f82090465)) (q (w 0x3084603411f8eee 0x29040fd88c509de 0x53c3dc82db05ba 0x1d843d881d900c2) (w 0x1d8408f8c2b023a 0x4763bb811d0f72 0x47e5d8882b16b1 0x24da0a7c25706bd)))) (q (q (q (w 0x1edc36b8b7d136e 0x8ce03082a10453 0xb5c33285170611 0xc1c1e583cf08ae) (w 0x24424d84d1099e 0x47c0fd821d0d6a 0x1c4c3d687890ac2 0x1edc03087610f16)) (q (w 0xfac5f78656823f 0x2e1c5ac42bb8476 0x12dc14d827c85bb 0x1d84300860504a2) (w 0x1b406e429b80c2 0x166c0a4814b014a 0x135c29b82b50572 0x152c2c088330f5e))) (q (q (w 0x1ad43b0806104c2 0x5bc310829b043a 0x1bdc16a82d70526 0x7ec09d83070612) (w 0xa6e3b087130f5a 0x5340a5801f1589 0x7d428c806b0c22 0x69c0d68b7b09ee)) (q (w 0x152c5b2853702e2 0xdf43d784d7110e 0x139411480f30536 0x47c3d882bb0f6a) (w 0x1c4c3d687890466 0x1edc03087610f16 0x47e08e87770f66 0x179a0d6c2a300c1))))) (q (q (q (q (w 0x171c0488233936a 0xad650d827c8537 0x181a14dc1ad0535 0x133c183849b05aa) (w 0x171c2c085e7088e 0x1843d981fb1446 0x13dc0b88b648577 0x267c28787b509ae)) (q (w 0xdf43d786571446 0xbae3d8878b00c2 0x91c44683ab07f5 0x169442f85a314a6) (w 0xaec175433f8b72 0x47c3d981ad0536 0x280208fc11d0eee 0x320c301429b8506))) (q (q (w 0x18412b82530542 0xbae62283088577 0x821aac0df107d 0x135c109820f0c66) (w 0x1ebc28882eb0612 0x18413087130f5a 0xaec08e40218f6e 0xf24149880e8577)) (q (w 0x209416b830916ce 0x1c4c3d682eb860e 0x1a1a1afc5310ec2 0x1eb43c485ef1392) (w 0x1ebc3db85310e26 0xd7e3db87af06be 0x7ec1d5c3c31049 0x1cbc3c5835f06fa)))) (q (q (q (w 0xd7e2f687b700c2 0x180422b85ab1001 0xb541e6854b1736 0x1444183882516ce) (w 0x5bc1e1854e8813 0x1c4c3d68789041e 0xa4c20482930a22 0x1eb43c487af0042)) (q (w 0x863db85ed0e26 0x180c30084bb0ad1 0x4ec18386f705aa 0x3134272859f03f6) (w 0x1d843c5837d04f6 0x8403081890ade 0x1ddc15d835f0f62 0x86397811f023a))) (q (q (w 0x3024625836d14c9 0x171c5af42bb90be 0x2d6a1afc1ad0ade 0x180c2b28be514ca) (w 0x171c12685270c02 0x6b41af8bef1446 0x2c2a1afc0610f16 0x184204ca230b8e)) (q (w 0x9345a844618ade 0x11840c4827b0b8e 0x15bc010835f035a 0x474030872f023e) (w 0x1eb417587ae8043 0x2874300411f8e26 0x2ef445841ad8b82 0x7ec0d682eb89c6)))))))) (q (q (q (q (q (q (q (w 0x15843bb81d9110e 0xfaa0d6c021023a 0x118626f835f8476 0x1e2c532813b0ded) (w 0x14541ea88d28a2b 0x15843bb81fb0442 0x145455b80c88a2b 0x7643b080910936)) (q (w 0x6b60d6811d0042 0x145616c81510ded 0x1d8228bc17109f1 0x14c43db85ed023e) (w 0x6b43d98209023a 0x18208fc0210eee 0x101c267446188c2 0x13642d784570b2a))) (q (q (w 0xf241e686830cc6 0x11843da88251476 0x1ecc104811f09de 0x1eb43c48531035a) (w 0x4743bb87610e26 0x1ad208fc7b70042 0xd7c03041ad80e2 0x1466535855e88c3)) (q (w 0xc1c18482d70526 0x100c19d865c8a3f 0xf4c19a868f09ea 0x2a3435a855f0a1e) (w 0x81c0fe85870b12 0x152c1c6851f03f6 0x1ed426b8b710a76 0x1eb43c4856f08c2)))) (q (q (q (w 0x1edc2f6878b0e26 0x11863b087af0362 0x20941e483cd0309 0x11840c2c7b30412) (w 0x1c4c3d687890cae 0x1d843db806104c2 0xe342af44618f62 0x314a28fcb710a76)) (q (w 0xc1c16b83090526 0x18413087130f5a 0x13bc3b081b10f6e 0x14941ea858a8a67) (w 0x14f661a876087ab 0x1d840d882c102a2 0x81c35a82290a2a 0x11843b087b10a66))) (q (q (w 0x1edc08f87b1030a 0x1d8438987ad0f12 0x4743bb806104c2 0x28745a4411f8042) (w 0x6162b082eb0ac2 0xbfc3d58c910ded 0xeec1e9835d08ca 0x81c0648a8d0d6a)) (q (w 0x1e2c2b0818503f6 0xa8c15d418583b2 0x5d428c42298f16 0x2dc429d81e5071a) (w 0x1bdc11487b509ae 0xc1c16a82d705b2 0x17b403087130f5a 0x5d63b081b10ade))))) (q (q (q (q (w 0xbae0308ab5067d 0x185c1c686930abd 0x1ed426b8b710a76 0x17b438987ad05d6) (w 0x7ec3b081b10ade 0xbae0ba81fd0406 0x1a4c3da84d70a3d 0xb6437b86170452)) (q (w 0x80c0fe82eb05aa 0x1ec432b81b102ea 0x1c4c3d687af030a 0x15bc2f680610ec2) (w 0x5d42918a2282eb 0x82450e417580c2 0x47c0ba87b3030b 0x8a608e80210eee))) (q (q (w 0x138c5df854b12d5 0xc1c16c86f70576 0x1843b0878b0546 0x5d43d9820903b2) (w 0xcfe2e3860085d7 0x149c19a8a6511c5 0x1bdc19f85651446 0x1d843c5830705b2)) (q (w 0x258c2f4433f80c2 0x8a419f82ea871b 0x47c0ba87b30412 0x8a60108777023a) (w 0x185c117869b1919 0x7940cc804702fa 0x135c184853b1042 0x1c4c3d687890f6a)))) (q (q (q (w 0x12dc037417d8362 0x5f42dc84391896 0xc1c16b82d90dee 0x17b43c587af0cae) (w 0x1ec43d982090b9a 0xbae2e38b5082fb 0x1ecc1048afd0a0d 0x149c533433f82ea)) (q (w 0x141a19fc78b067e 0x152c0f2817115ee 0x1bdc65584e5067e 0x5f42778c2d05b2) (w 0x8a43d881b1030a 0x47c0ba87b30412 0x4743bb87610042 0x934129827a8043))) (q (q (w 0x47e041880a823b 0x161a0bac0831041 0xa24182417d874e 0x8a63c38759030b) (w 0x1d2a19fc2890dd9 0x192411a43a7921a 0x1fc425087c4846b 0x118645182cc8873)) (q (w 0x50a232c4250991 0x81c457406980d2 0x146604180bc8a2b 0x10940e98a1310a9) (w 0x69c0b881e28a3f 0x314167827f03c7 0x52c0a682d50206 0x153e1038533860e)))))) (q (q (q (q (q (w 0xb76003818705b9 0x15460dd812717b5 0x153e01380710a9d 0x28742afc1bb153d) (w 0x9c0fd85328ae3 0x1a822cfc02700e2 0x113c2a782dd0aa2 0x20542b886a08a9f)) (q (w 0x1e142cf81fb1116 0x74c22787850a9e 0x147e0af851f1116 0x153e05e8bab184d) (w 0x9bc081822708c1 0x1aac14480db12de 0x243435b44618d5e 0x15c617982cc8aa3))) (q (q (w 0x15442cfc12b14f5 0x1b0c227846102be 0x309a28fc51f0d8a 0x223c14181f702e2) (w 0x2f4035829b00e2 0x154621281d310aa 0x15443c2844f03a5 0x118436145518a3e)) (q (w 0x147c15084618aa2 0x113c14489c08a3f 0x89c50e82cc8aa3 0x153c06d81fb04de) (w 0x1bb44c5844f1382 0x154622785511306 0x40c16682d50451 0x36c13782270292)))) (q (q (q (w 0x8a62a887590512 0x13422a8c9830fe1 0x25bc03f8bd512aa 0x1c843e887a3017a) (w 0x1fc43ab85b5895e 0x1c142a88449089a 0x16de28f81510452 0x1e14378844f1305)) (q (w 0x113c4e046078f0e 0x183c31181208c17 0x1dc053890d0c1f 0x52437986e902f2) (w 0x260c613826f029a 0x113c305828901b6 0x182c28c87588c17 0x14643ab46218566))) (q (q (w 0x16dc01386210c47 0x16de28f81510c0e 0xb4c486812f0df1 0x260c34f81bb046e) (w 0x133a313c8151116 0xb4c0978629966a 0x189c42281bb046e 0x189e40a888b089e)) (q (w 0x6ec04289ff03e9 0x1fc438286a105ce 0x189e44588150c4e 0xb4c0b881a703d5) (w 0x9c041823704f6 0x18b608189448c57 0x189e31380270c56 0x3b4315c4e10cc5))))) (q (q (q (q (w 0x133c25484ad0106 0x181c0a886268c67 0x147c0a885b70c4f 0x1bac14d854e8b6f) (w 0x260c159860b0dda 0xa6e1508283089e 0x113c14d89830de1 0x52408188948537)) (q (w 0x52a324c0db0a9f 0x1d62325c61500f2 0xa6e14d86490542 0x1e143f889250e09) (w 0x5442db82830536 0x189433b429b8a3e 0x48605483ed0242 0x147e18983170869))) (q (q (w 0x5c40ef81f7004d 0x8d20efc1fb00d6 0x12622dbc167014e 0x1264264462587fa) (w 0x179c1cf846d07fa 0x8fc128823d0286 0x15c421282f30182 0x2bfa1cfc29b02a2)) (q (w 0x134a1fec3d10a9a 0x192622385719472 0xc22327c2510bcd 0x1212108c2850422) (w 0x16f43aa865387c2 0x1d2c25086490bce 0xe7c081812b1316 0xa6c157829b02a2)))) (q (q (q (w 0xba62c682e8873f 0x1b122c6c98b0eb1 0x1d640a886559426 0x8dc15a439f873e) (w 0x29ec32ec2a90206 0x1bb21cfc39f0536 0x197e0a484af01b6 0x1bb4336c2e718fd)) (q (w 0xa6c081865f12de 0x179a2c6c58d073e 0x2cd42de865f92c6 0x166411389a68cdf) (w 0x1cdc22385e70b56 0x19e638186f907c2 0x197a347c1df04e5 0x19b433c465f84a2))) (q (q (w 0x19b659a866f01b6 0xb5416781bd14a9 0x1e403f860e8cdf 0x1a4612d8ad48cf3) (w 0x1a4e32f82cd05aa 0x1a4632f86910599 0x10c234cc1bd1531 0x293c2f383d9088e)) (q (w 0x1bf2375c0db0b7a 0xcf426a81710a1a 0x2a042cd8273066e 0x53433c80a9045a) (w 0xacc37587030292 0x1ba4379847b01b6 0x1cd60de8bdc8dd7 0x19b434984af0dd5))))))) (q (q (q (q (q (q (w 0x19b614d839f0b1a 0x1bae17384af18fd 0xa6c33687f38dda 0x19b614d82af073e) (w 0xa143f28af30a75 0x41c08283ad00fe 0x534268826f0cde 0xb3c0d382e30292)) (q (w 0x36c16a82cd044e 0x1342171c7070d22 0x11344b3466f9746 0x1fc30a86630672) (w 0x5240a68107020a 0xb8c25484ad01b6 0x1c1c39187d30f4e 0x113421942e3855e))) (q (q (w 0xb8c3ac43398672 0xa6c2c6866d05c7 0x3fc2f3439f873e 0xaa4166827d04b6) (w 0xad615482b48b1b 0xe7c32e82370b19 0x284c3a1439f8536 0x226232ec1510d5e)) (q (w 0x41403f83bd0892 0x53426884cf020e 0x1c3c3bd83390292 0x1e1c37884af0ee6) (w 0x1d0c32e866d81b6 0x2d8c423465d873e 0x9f407f80e30bce 0xa6c11b82a91116)))) (q (q (q (w 0x2f6214dc39f0cba 0x25e0de858b012e 0x111c30480a90861 0x94414e85e70c9a) (w 0x10c0b181990032 0x25bc139826f0a3e 0x89c18080db017a 0x12bc32f40198b9a)) (q (w 0x3cc00c86ed0eb2 0x1b0a00cc2b102a6 0xa7659484cf089e 0xe7e3828ba51045) (w 0x12bc3f88ba31045 0x54c14ec29d073e 0xb3200cc01902ae 0xe7e4b7810305da))) (q (q (w 0x19363a785230ea5 0xe7c32eca3909a1 0x284c352439f82ae 0x19543ac46918dda) (w 0x54c1cf8691095e 0xf200cc01902ae 0xf0c35f439f86de 0x10ac1db4655878a)) (q (w 0x1cc348c4d3029a 0x2c3444480269003 0x8dc13e827b018a 0xa6c00c82a5101f) (w 0x208622787e88537 0x197e14d849b0cbd 0x209606d828904dd 0x20ae3c387590fe2))))) (q (q (q (q (w 0x19b2230c65f08c1 0x1d0a32fc1510d26 0x126c0a8865f0fe6 0x11840a884c1091e) (w 0xb8c3c3465f8536 0x544260848f0cbe 0x2d52171c29b08c2 0x1a8401c810113fe)) (q (w 0x111c127823d15be 0x8a438282e70aa2 0x54430384c1091e 0x89c171882b08c2) (w 0x197e06d8a550536 0xacc3058229004d 0x197c3ab460b8c0e 0x544171882b0c16))) (q (q (w 0xb32171c22708c2 0x8ca230c141027a 0x130424782cd04b6 0x8ce14d82e308c2) (w 0xce42a884490b69 0x182c382875701b6 0x8a431080268aa3 0x8cc30385510fe2)) (q (w 0x8a614d82e308c2 0x21542674233855e 0xa6c24d84251352 0x8a411982270506) (w 0x130424788948467 0x8a411982e388c2 0x8ce11b82298536 0x57c247858d0c4d)))) (q (q (q (w 0x8cc23082e30982 0x62114c2290536 0x179a119c229046e 0xb3407f829d04b6) (w 0xa94247823304fa 0x54c0ab80190982 0x4c200cc29b0452 0xdb42394229878a)) (q (w 0x179c2f2841b0467 0xb8e60a8b0c8537 0x20c0f54551804e 0x22941c986cc8b1b) (w 0x229447486d08727 0x181e0678a548b6b 0x179a305c0cf1619 0x12c2310c5c7055e))) (q (q (w 0x10a42424627880e 0x1dc279885c8853 0x121c51584050712 0x13442678357090a) (w 0x1de08584a30292 0x10141c4807d1729 0x12142438a2b07ce 0x128c26884cf06ae)) (q (w 0x54437c407d8216 0x14cc14188908cbf 0x158435e466d840e 0x1c6c03e46938d7e) (w 0x1f8437f87cb0f2e 0x1fce03b870480fb 0x10a626784290291 0x20ae17a8c330c01)))))) (q (q (q (q (q (w 0x9f2419c10b0851 0x11fc218484d8542 0x2a9a436c4cf0292 0x143c4a7488985ce) (w 0x229617a82ea911f 0x19fc0bd833d16f5 0x1e644d98695109e 0x1c18d800b001a)) (q (w 0x22942b3862115ae 0x64013823f09ca 0x3428c884e8d2b 0x188456b80070016) (w 0x6401386950aca 0xb2a34ac019148a 0x14643a948a593ba 0x231617a88a49183))) (q (q (w 0x1324166848f084d 0x30b446048d1884a 0x23142b088d105aa 0x1a5634a8019004e) (w 0x2306302848f0599 0x1a5600c86951489 0x1a54462c5190e85 0x19542694695804e)) (q (w 0x238e32a84d091a3 0x109c310846f0969 0x1b0c14486aa91d3 0x23fe542860291f7) (w 0x253625b82f70256 0x176c26982891725 0x1d4a4aac623089e 0x25ce16a8185185a)))) (q (q (q (w 0x123c4aa85ab0c06 0x1d4c10483aa92ab 0x25cc1668227104a 0x9a1d5c62312aa) (w 0x231c26748258c46 0x25dc46149558bb6 0x18aa461c44f114a 0x134c26783bd0952)) (q (w 0x1d1431986ec8c57 0xb540c2874d0e16 0x1584412844f1186 0xeae4a680270756) (w 0x113c17a89770c09 0x231401383ab0c46 0x6434a8465004e 0x1196104896a8757))) (q (q (w 0xbd4013862d14bd 0x1de21d5c0190756 0x1ada316c7870262 0x28aa319c6c50942) (w 0x1f0438086958106 0x1bc2461c95d104b 0x2adc2c448c59456 0x25ce223898292d7)) (q (w 0x1ee44bbc9250ded 0xb9c3f5498b8eee 0x1dc3a149a78e02 0x1c3c3b987790de2) (w 0xbcc54240778ef6 0x52c4e4c1031383 0x79a4e5c0270106 0x272c2f349d7834e))))) (q (q (q (q (w 0x8a435749cb88d6 0x272a4eec7870ef2 0x7a24e5c4c9055e 0x27ee10388911932) (w 0x131c3bb87490d6a 0x9c04183ab1396 0xd3422249cb82be 0x1407080b91413)) (q (w 0x148c5b184f10266 0x20d42f388c30a52 0x132459a82af08d6 0x1ee41738ad29187) (w 0x131c3bb86f7055e 0xeac4e581511186 0x199451348c3804e 0x243445784571437))) (q (q (w 0x1a9c35c86c30d6e 0xf141e083bd0d62 0x8a43a54a2189a2 0x1b12510ca210d56) (w 0x28843f887590a2a 0x1f14457874a9443 0x1d62511c2070942 0x81c51187f1115e)) (q (w 0x27764ee8a210c66 0x1d2435a808313f5 0x27764ee84c70eee 0x1ddc3dc885112ed) (w 0x1be4144892492ef 0x1c843f94a218f8a 0x286a3f9c7a30fa2 0xef437986fb0dd2)))) (q (q (q (w 0x4c4173845708b6 0x1fcc4578aa7121a 0x22243ab47f39442 0x1c1a3f9c7f30dda) (w 0x20c3f987c71456 0x25dc2638b3500ee 0xeac46189dd02a2 0x73417447f3804e)) (q (w 0x230e59486ae9113 0xba24bbc46b0c41 0xc2418281fd0406 0x1a9c35c86c30512) (w 0x17b4159865d13f6 0x20c01388c3026a 0x1eec258465d804e 0x255426583b49187))) (q (q (w 0x206434989dd86ee 0x27ec36186b70512 0x222250dc49b0c0a 0x224418381e70526) (w 0x1aac3ab8889840e 0x17b450d874d0e16 0x52c24083b49123 0x22443bc86af078a)) (q (w 0x4d417b894d0cba 0x9c159815f0106 0x23a232ec7f31396 0x4dc0a548918f16) (w 0x824041830712ba 0x253644884c891d3 0x25324e5c4a31271 0xa2c302494d92ee))))))))) (q (q (q (q (q (q (q (q (w 0x1040e282ce8517 0x9bc30184f3091e 0x1584452822704a2 0x7ec101828b0c22) (w 0x23a43d9830903fa 0x1e2c38987ad0f12 0x198a145c0270e92 0xa2a50dc4ad0952)) (q (w 0x214426486f71146 0x23a4382428b8eee 0x1bb2474c8190512 0x23a4510c74b1456) (w 0x2d1422248e98106 0x25541ec80c5088e 0x89c1bb897504de 0x9c04188a50dfe))) (q (q (w 0x255614484c70df2 0x181430083d31169 0x255245ac5610192 0x7ec45a86ff13ba) (w 0x1c1437c82890612 0x25560138083098e 0x20c4eeca2b0f89 0xb3c05b81329447)) (q (w 0x13a42ec4a3b838a 0x25d43cb4a5389da 0x7aa52fc3170f1a 0x297a533c16502c6) (w 0x299c44d878d0946 0x35c51d804114a6 0x2294113826f01a6 0x7ec0fe8203116a)))) (q (q (q (w 0x255451182890612 0x288426380270106 0x131c04188e9104a 0x9c2638077004e) (w 0x20c4ee8704904b 0x226c0c28a209137 0x209416a80770106 0x25341458027098e)) (q (w 0xeac3f9865d02a2 0x1ad403a866c80ef 0x8dc5e5428b8eee 0xaa41d5828b0cbb) (w 0x1ee2336c02700ee 0x54437b87770dd6 0x19b41d584c91122 0x14041ff84448dd7))) (q (q (w 0x40401c819308c6 0x20d4122827f049e 0x131c5e5846b01ce 0xaa4445866d0dd6) (w 0x2b0c13f419380ee 0x9c145807688c7 0x12bc553428b8756 0x14063db87b905ce)) (q (w 0x20c18482830a65 0x116c1de86648a67 0x289c26784d108ae 0x9c38987ad0f12) (w 0x180a299c0270a66 0x126c17a878b1866 0x54437b85010a66 0x1dc3bb87b70516))))) (q (q (q (q (w 0x7aa0c9c1930756 0xa8432e428b82e2 0x2ad203bc19300ee 0x8dc426419385aa) (w 0x10a608d84288757 0x20c28c8a390d21 0x1dc01380210a03 0x197628c87408a67)) (q (w 0x20c336c1090295 0x197428c86ed0dd7 0x842998151004e 0x323c182453380ee) (w 0x53406284628cbb 0x81c03882a90fe7 0x1dc01385330d5a 0x18ac2248662904b))) (q (q (w 0x41c1e083bd13da 0x1d7438687270d22 0x18ae01380830eca 0x134c26783c11435) (w 0x18ac377472789c2 0x1dc010882502a2 0xb6c5d18690904b 0x52a448c083060e)) (q (w 0x12ac06c83c118fa 0x31fc0a68691094e 0x1ae4362889b85b6 0x224410386b10d4e) (w 0x226c38348b58106 0x42437986fb0dd2 0x22d40a880830296 0x20c3f9489b804e)))) (q (q (q (w 0x2fec2ef86ca916b 0x7ec472862108de 0xaa40af84b7116a 0x209444d80270992) (w 0x177e03b80210a66 0x52a472c2a91169 0x227c37f48e99636 0x9fc064810902e2)) (q (w 0x1a4406283bb0296 0xaa401388e9029a 0x23940fd82090106 0x9c44d85df02a2) (w 0x209429980770042 0x176c14187f28bbf 0x226e0e986ac904b 0x226c0a887270ddd))) (q (q (w 0x1d743b2844f0106 0x1c9e010876f0e1a 0x1b0c44dc3c50d21 0x227c2278824913f) (w 0x20c16a86030b56 0x209644884b7060e 0x3640a58ac5142d 0x1a9c35c8891961a)) (q (w 0x20c41282070d62 0x1c9c264802102be 0x1dc01385330bbe 0x52c15c81e68a67) (w 0x224215cc3070106 0x42437986fb0dd2 0x13a42eb48258296 0x20c412489189da)))))) (q (q (q (q (q (w 0x1c9c29981510572 0x177c03b8021004e 0x14ce44d86ae8573 0x14cc0a8866d0de1) (w 0x1d6c01080270106 0xe6215cc0770572 0x15842a380c9151a 0x39c15484628733)) (q (w 0x118e10389fb0e82 0x118c3b781311111 0x1d943b186ad078a 0x4d404184c70e1a) (w 0x29043e3446382be 0x47c3a54533840e 0x47c35b45df93f6 0x20c26385df0e4f))) (q (q (w 0xaa43278bca8bbf 0x177e013846b0bbe 0x134c1cb84571185 0xf1404780ed09a2) (w 0x1f1429985ed0f1a 0x177c393811f040e 0x9c04184c708c6 0xae40af813500ee)) (q (w 0x1d8c34a86ee88c7 0x177e0418c028a67 0x1dc01385338a66 0x118c0a882b9098e) (w 0x20c405877888c7 0xae426384630eb6 0x17a203bc077004e 0x36c3a542b98a46)))) (q (q (q (w 0xe4451744638f56 0x1412327c5f50bf2 0x179a393c3210636 0x8fc45248259382) (w 0x13441c484869113 0x14099489b893e 0x27bc2bb489f8006 0x29e053820491cb)) (q (w 0x2f2a102c61f01b9 0x3a474c2a10476 0x7aa4a6c86513a2 0x20760d88c07103a) (w 0x1212266c3c10999 0x21821efc48707be 0xcf427d4955855e 0x11602286129383))) (q (q (w 0x201219fc33f0e09 0x277638e87cd0f36 0x27ee3f284a10f7d 0xc84005831d1339) (w 0x152c54b82ca9443 0x139429d8535034e 0x20ec3784a2389aa 0x28ee2de85e4945f)) (q (w 0x2262529c3d90931 0x6c44c44a6787ba 0x29ae25186f09313 0x1bba4c4c22b1311) (w 0x47c3b48a799396 0x19543484a8582a6 0x1a4603081570106 0x28e254bc17b173d))))) (q (q (q (q (w 0x2a7e22784d3017a 0x1da2552c1530dfd 0x14640304ab7823e 0x1d4455b87bf098e) (w 0x272c4c486ee956f 0x2adc013807702a6 0x272c3764989804e 0x2adc4c481531587)) (q (w 0x5d24c4c077004e 0x301c16a831103f6 0x18ac03041758456 0x2b4e3778763098e) (w 0x54c56982ab02e9 0x9c4c48077156e 0x54c33686ec82eb 0x1dc0ba87410106))) (q (q (w 0x272c5d24175804e 0x1f44c4c377076a 0xaac482407d8106 0xbc454881a703ce) (w 0x9c03b808306e6 0x55c03e490582ea 0x1f603b802702a6 0x190e35a86430f71)) (q (w 0x2cd455bcb290d6d 0x55c00c8643098e 0x241403e807702a6 0x272c3f0407d82ea) (w 0x1ed20bac1530e06 0x5d43e184c70a32 0x1dc03e8755004e 0x1da461186bc80fb)))) (q (q (q (w 0x5d4041898882eb 0x1da437586fe82eb 0x177e2ef87628a33 0x131c0308a9f0c45) (w 0x55c311c0830bbe 0x188a482ca8502a6 0x2414013417582ea 0x217a482c07717fe)) (q (w 0x19540ba82b112ca 0x1dc482815302ae 0x2d42482c07d004e 0xbc4444496585f6) (w 0x2a161118b6a9313 0x1dc03e89891209 0x93412d85a4920b 0x2e8c4c18ba49313))) (q (q (w 0x179c2238a9f89a6 0xac40ab81530b7a 0x241603b890500fa 0x5d2569ca2b0bbd) (w 0x1dc0a98157120a 0x202c3b84175804e 0x22261768888920b 0x1f60ba807d00ee)) (q (w 0x1d820bac4470889 0x9c40e86ef0c56 0x1fce3f980268c57 0x2f2a315c2d50c55) (w 0x54c28c862b049a 0x1f415280830622 0x1fca28cc02700ee 0x14640fd80270106))))))) (q (q (q (q (q (q (w 0x146603b807d054a 0x1dc03e82371791 0x55c111407d8a32 0x18ae257895c8a33) (w 0x2a3425a8aab07ad 0xf5e2b08a210192 0x234c001818f123d 0x17042a384e30386)) (q (w 0x1814300848d096a 0x2efc51083d7061a 0x319431141c38ac2 0xf5c51586ee87af) (w 0x69c16a85df0106 0xe665ff83990622 0x12fc1cd89d70a8d 0xc3430286010b96))) (q (q (w 0x15840e1839903f6 0x14020e1c0270106 0x1dc030802702ae 0x13445698ba48733) (w 0xe642638b350106 0x54c0ab81c3004e 0x9a0e1c07700fa 0xe6603b81c30d22)) (q (w 0x13442ef8c031675 0x20c0a98399098e 0x55c0e18655004e 0x70e03b82ab00ee) (w 0xc421ccc4c70c85 0x140615583d785da 0x158430089d71279 0x140404181fb05e2)))) (q (q (q (w 0x1dc03e80270386 0xf1451586b68a03 0x2cd404184d1174a 0x54c28080190732) (w 0x1dc01381c302ae 0xbb428c83108033 0xaac00c81c300ee 0x31452a401980ee)) (q (w 0xa9412681c384fa 0x3a1ccc0770032 0x140613e89d101be 0x5c428cc08303d1) (w 0x9c26480e704fe 0xa941cc831103f6 0x9ea2efc0770032 0x1234128854703c6))) (q (q (w 0x9c2b086050c02 0x70a0f1c31103f6 0x70e03b8019054a 0x275456b84e311b5) (w 0x94411d82a518da 0x52c14e853c8c47 0x78c0e186230106 0x55c04181531442)) (q (w 0x1f400c82a50732 0x177c263802700ee 0xe6418881570446 0x1f603b8019054a) (w 0x21940628b0d1105 0x8dc0e1c27d13a2 0xa9403e888b05da 0x1eca00cc0770032))))) (q (q (q (q (w 0x17045a840779042 0xb34432813280fb 0x88e14d860283c7 0x33c43642a58b8e) (w 0x2f1c13e439988a2 0x177e11b82cd10ca 0x188e188821f02b5 0x182c36386eb0d9d)) (q (w 0x1a460ec80190c87 0xbc4348853d1289 0x9f43fe81c28d23 0x2e443d941c3846e) (w 0xc440fd81c30c86 0x645be86910c46 0x1a4415241c383b2 0xa7c0ec80190386))) (q (q (w 0x177c26385328387 0xa9614f81c3098e 0x131c15282f10a65 0x117c3b741c38386) (w 0x1b0c22f86a2854b 0x14ce26784d1078a 0xa7c18881fb1169 0x70e0e182fd0bbf)) (q (w 0x2402321c80b0eb5 0xa8c30187850936 0x70c368825304ae 0x1de2348c1d90032) (w 0x40c2638a7b0c86 0x190e305814b0eee 0x7ac3ad883b1025 0x9fc3bc81711016)))) (q (q (q (w 0x1ddc0628103098e 0x1a44305814d0296 0x70c04186d10bda 0x20c20f5c1d90032) (w 0x7ac0ae46918546 0x70e0ec80190386 0x7ae373845f0fe1 0x18a2375c1550a65)) (q (w 0xa9436747f388f6 0x6a451685fa854b 0xc541bb84ed081a 0x319c16083570786) (w 0xb8426889a51136 0x2cdc0f582a50236 0x11ec59a81d90032 0x55435b41a98fe6))) (q (q (w 0x204e30586e68fe7 0x20765be84c71671 0x2cd42638c5d0f71 0x250241dc4cf1043) (w 0x182c3634865819e 0x76400c8813095e 0x2e8a41dc83b099e 0x21b626984cf0942)) (q (w 0x21b40f584a10a65 0x1b9c22887b890db 0x22d661e86b49107 0x15b424c8bbf0709) (w 0xccc20980090162 0x11cc26480ef0536 0x13fc6368527087a 0x25e44e889d50bca)))))) (q (q (q (q (q (w 0x93412d811d04fa 0xa6e2ef81d90032 0x76400c881d1075 0xa6c2ef82f90352) (w 0x6a614f85df05da 0x133a14dc95d0f81 0xf0c3fc4385903a 0x1dda209c4cf09a2)) (q (w 0x6436884c70c16 0x190c46245df83b2 0x1b442ef87790106 0x76400c81c30352) (w 0x70e4ae87808353 0x18a22efc49b0825 0x2cd4209462982aa 0x18cc59c81d28c87))) (q (q (w 0x12123fcc53310da 0x24143e3483b8236 0x1dc408d87c690db 0x234e1d084bc918b) (w 0x19aa482c33308f1 0x52248fc0e901d6 0xf14360453d8a7a 0x14660fd851892f3)) (q (w 0x1dbc3f889170e09 0x275e2578c56934b 0xf241e684590cc5 0x28b634387e89443) (w 0x1d8a569c3010351 0x55c35e4ad59676 0x2bb6085876295cf 0x37c48a4aef8dde)))) (q (q (q (w 0x1afc2a68b66922b 0x2c0a57bc6c50d7a 0x2bf63f387df179a 0x1be257fc5ad1601) (w 0x23aa580c9410ff6 0x11443d948039006 0x239c3e04b038dc2 0x1b3c2288760960f)) (q (w 0x1b1c22886f69617 0x2c6e60b876e9627 0x1ff256cc2a315b1 0x13a44f340b38166) (w 0x156e275855a8ffb 0x288a461c78d1185 0xda41b549e78a62 0xdae1e283b486d3))) (q (q (w 0x2d82511c3c51469 0x2bf43eb4b2b8662 0x2f3447a4afd8fd2 0x2cee37087e90f66) (w 0x2cf63018aab172d 0xc7c2d14b3f896a 0x1c0c0388a2a968b 0x1e22038c6c10f86)) (q (w 0x2cd44714b4d8a3e 0x2d66121800e96af 0x8c23b0c44f0ec1 0x22041be40018002) (w 0x2ea444342318312 0x2d7e4c186f696b7 0x9a5b0c44f0f71 0x258435f4ad395a6))))) (q (q (q (q (w 0x2d9e1e8863296c7 0x1c1a5b8c0730d89 0x23425bbc7710cda 0x1d843b74b9196fa) (w 0x2e5606289609727 0x1b0a478c8f109f5 0x250437e4b9780e6 0x2e7e1218bec9737)) (q (w 0xb2a5c6c0b11719 0x22e457b4ba983da 0x200c3ea48b98a22 0x2fb2401c8b90fba) (w 0x21462a48b9848e 0x2eb65ac82cc95ef 0x1aea1aac0e706a9 0x6fc6204bb182a2))) (q (q (w 0x2ef61f785a69767 0x2efe0de824305a5 0x2aa2535ca6b0ef1 0x5c0224bc780d6) (w 0xa4c0e5814b02de 0x52409d83050582 0x314404404585b2 0x4ee0a48305057e)) (q (w 0x2145ec480985b2 0x152418e800e9793 0xc225dfcbbf037a 0x193c33285d3144e) (w 0x128448d84d10712 0x1b021c4c45b08ae 0x54435b491b97b2 0x26b64d68bac97b7)))) (q (q (q (w 0x266a5d6c1511745 0x264435640bb8176 0xd8c1b381009337 0x229e25788a686cf) (w 0x189a100c3e10401 0x135c49d4627862e 0x2f9648484bc97bb 0x2e021f2c3e514cd)) (q (w 0xb6c0874a67844e 0x2fee0148a8a9703 0xb4a603c2e70ddd 0x16fc5de4c098376) (w 0x5660a181588b7f 0x239a5dec3650699 0x148c46f48e785ce 0x1ecc47387b8981b))) (q (q (w 0x276a473c6f70f62 0x16d43a149db8ac2 0x1dfc0888b748b6b 0x4463ad87790de2) (w 0x1a92583cb070f7d 0x1cc35b4c2180e6 0x1b42611c7fb029a 0x234a614c785137e)) (q (w 0x303c3e04c2b9656 0x30be039882c981f 0x30d619783310979 0x2a5426f83a517c9) (w 0xef41e085b297cb 0x319c48684d1081a 0x30de0dc85e6881b 0x202c61ec3ad125d)))))))) (q (q (q (q (q (q (w 0x312624d81311883 0x2762564cac90609 0x2b243e249d98742 0x31243bc82db154e) (w 0x27c44694c4b8936 0xe9447748d3924e 0x21824f8c3a1124f 0x2ada627c9d9061e)) (q (w 0x130424d8ab782aa 0x21b2624cc4b1892 0x1f1c15984d1187a 0x1b1261ecc490936) (w 0x25a2624c11b127e 0x31224b4c415083e 0x173c51b4c4982aa 0x1efc1e189bb14e6))) (q (q (w 0x9c22e7c7c10f8a 0x30da146c28d02ee 0x30f261bc5f90b56 0xf0c3e04c3d936a) (w 0x303e60787de9897 0x25d43f189010dbd 0x315659c84ce98a7 0x134459c83c517b5)) (q (w 0x315e24d8b39899e 0x121c26883ad1805 0x7da62cc49b0236 0xd144bd4c5d843a) (w 0x30f441d83d914ca 0xf521a2c49b18b2 0x2a244bd4c61843a 0xf642d18a650bfa)))) (q (q (q (w 0x13441e1883b181e 0x30f424d83450cae 0x874546434598b2 0x52405182be92f7) (w 0x1be460082d9008a 0x1c543dd878d008b 0xd143bc8b390f8a 0x158454643458936)) (q (w 0xe9453684be9513 0x1672536ca9509be 0x1143bc459d865e 0x1e343dd87150f8a) (w 0x27ac41d404598b2 0x13424f5c7fb018a 0x2a22546c49b1882 0xf0c35b87c1043a))) (q (q (w 0x31542688019078a 0x12ec25c8335151a 0xd1461e849b008a 0x11041258836808b) (w 0x10541298ae8868b 0x178c4d584fd088a 0xd1642f83450b72 0xd1427ec6571355)) (q (w 0x13f21a2c5b910be 0x217c1a28a650a4e 0x30f402285b90bc6 0x23dc2b0814e868b) (w 0x16e442f859d14da 0xd944f5829a89fb 0xd1427e8a650a52 0x126c02285b90bc6))))) (q (q (q (q (w 0x55c36c4045987a 0x2ca40a486b7019a 0x126c62c874b1802 0x54c2994345808a) (w 0x1141a2849b02aa 0x149e0a985de868b 0x30f4569821b1741 0x126c47484128a67)) (q (w 0xd1602283450a66 0x311a0ffc2fd03fd 0x1141a285338b72 0x11624d8963187a) (w 0xd162ce8a6d13e1 0x12f22efc3930611 0x1e624d5c32b065a 0x26ac2fe854316ea))) (q (q (w 0xc743c785a30236 0x126c0228321063e 0x1dfc49c86f0808b 0x25d42d5893293d7) (w 0x2862499c37714e6 0x1c143ab8a8d8216 0x1d45844a958dca 0x2ce611f846095d3)) (q (w 0x1ab4607c3771321 0x311e59c8c3d8ed2 0x311c0a88b391635 0x157c39f4c598936) (w 0x13040228c588e7f 0x319611f82cc98b3 0x5040228c590ec6 0x50626088d3027a)))) (q (q (q (w 0x502469c1fb0bbd 0x2c3c3734141936a 0x294408a8b7498b3 0x25d422b845b077a) (w 0x1b0c35c890d09a2 0x8a621282290d7a 0x2982206caa70819 0x8a43374a618316)) (q (w 0xee41ec89b08453 0x2942337c37712ea 0x1f8c1c489b188ae 0x454337871b0f96) (w 0xd5c1de80c50296 0x13445868a5f088e 0x20c2c78425099e 0x2946091800e8713))) (q (q (w 0x274e40b89d300b6 0x12f41d08c35124d 0xe860a086571212 0x12f44ec821d1335) (w 0x2424022876906ee 0x195c56081410cae 0x285a493c3a10282 0x1d943868b1109e6)) (q (w 0x266e0a581190eba 0x2c344cd899f0e81 0x1d6c3b380270106 0xe840a08657008a) (w 0x195c1d08ac1124e 0x2b0462b43a18282 0x50432b83a10ec6 0x311a0a0c4c1008a)))))) (q (q (q (q (q (w 0x249e02283a182aa 0xf14062866f0d79 0x133c2688b0d088e 0x50449384c08cdf) (w 0x130424d8141156e 0x1dc4499876a8283 0x19aa493c49b0ed2 0x266e2af873f0246)) (q (w 0x266c0c5852f17c5 0x252a4cdc92705e6 0x1e024cdc99b14e2 0x285e3c3877f1266) (w 0x285c4ae83890fd5 0x30d44cd849b004e 0xe2602284c10282 0x136c34185ef11d5))) (q (q (w 0x1dac1bb83c31256 0x1da43b287710eb6 0x121226dc4ef0e1a 0x168417982cd0206) (w 0x24ae24d8a4f07b2 0x136a4cdc06b0295 0x1432495c58f1256 0x1cfa50bc3470316)) (q (w 0x2b0239fc55f14a2 0x1142c784db1256 0xe2626083890282 0x294226dc54d08c9) (w 0x223c285492b824e 0xd1e39f83470316 0x15341a382d5160d 0x1cc21a3c7c10f7e)))) (q (q (q (w 0x1f042a6834708ca 0x1f1c3b187790f7e 0x1304022849b0712 0x173c3e343478282) (w 0xbbc09e8c648713 0xd1c1d0829a88cb 0x50426080450936 0x314c0a88228868f)) (q (w 0x252c1ec849b0b1e 0xe241a386570982 0x3a114c1410936 0x26343ef43898376) (w 0xb540818c648743 0x24cc3c08ac91286 0x1faa1d0c3a106ee 0x258c1d045cf92ba))) (q (q (w 0x8a402289270b9e 0x249c232849b0282 0xe860a084c1008a 0x26ec51b85130cf5) (w 0xf0c2a687bb0f1a 0x163c24d84bd070e 0x1efc3e385cd1212 0xe843de81410f82)) (q (w 0x5061a386570452 0xc2426e819709ed 0x198c2e9862f13de 0x115c4a3864f10ba) (w 0x2a9c26783bd05ca 0x2f943b384d101da 0x14c42c7849b0eb6 0x1d743b2870d0282))))) (q (q (q (w 0x15bc02287710ede 0x107c0f885a68453 0x86c4ec84bd082a 0x26e43b542298452) (w 0x305a114c0450452 0x126c022876f0032 0x20b436742298452 0x7ec16a8b20868f)) (q (w 0xe6c43443a1860a 0x107c51f4465874a 0x50423284bd082a 0x7ec45744dd8452) (w 0x9bc60f826c8a27 0x1b344f484ce8b9f 0x235a2e7c3930b9e 0x173c3be87430b6a))) (q (w 0x107c2d382270b9f 0x644f884bd082a 0x30d426e849b004e 0x23ba317c14117ca) (w 0x5541678c2b0a7e 0x27c425e8909027a 0x8a4260862f05de 0x18be0a08be5186a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602532670644250820614),(10,9740097065692600344590),(12,1425561),(16,117660630597718),(19,1425454),(22,127008760782983),(25,1044962122311057582),(31,128103306305670),(34,1094496220117393467),(38,30225912776728251994562600),(48,117660227911766),(52,586850076478031976435410927754),(55,9003105606939157643476),(56,8929206002165761327151),(59,1117024663345430617),(62,1139544312495554748),(72,139104396075228),(75,72846451646433980965052561),(83,122406174435908355400884239),(89,103366643605651),(91,103366643761299),(93,116010826260627),(94,5838921742),(100,1139543212648169648),(118,991305),(134,8892326058356624605360),(135,1094443435035164731),(136,70730204092665337591070784),(142,12685074598),(143,6107389999),(144,282277532887434866873424109578),(146,626472924476854018960980017339),(152,8389353552),(156,1115162498626862568999740453831568170053509146),(157,824194469963718682),(160,76171292807305284319633602),(167,16980476089),(172,544751652661578232786224021644),(183,1819509227992186914),(186,968389381894357081),(190,76171514199765411928932528),(192,139101174431920),(193,10847144907794660253702),(194,66524816048183),(198,1040432681274515591),(201,12685090881),(205,18943527403751223005433429638244778050),(206,1085497266528444561),(212,12281446447),(213,264949393987743655112111964166),(214,963849490866233359),(215,963856641651556376),(217,128101225758776),(218,123315008933717640106262578),(219,8892398125846535667906),(220,101713214709819),(225,131954280988736),(233,720913),(237,2028404386888279422796008263860230),(239,3288653839),(240,963876435344367639),(241,8043627195683594010770),(245,1135043455740772441),(248,132504104624303),(255,9335147008513407459485),(256,4243161012349788348427),(258,118477903405421912725274630),(261,2434136767347830231678982132613144),(262,9150548878163557408816),(264,35737819226129),(273,76473745668169972097417368),(276,623996742166760800759678779578),(280,1040432681274704047),(281,1049458024551973016),(282,282270278373142358882592571398),(288,134156727763091),(325,91812375379982),(326,544992183451983894),(333,131956025819226),(334,1135043456009371735),(338,1116994972370542650),(339,1121523865061171383),(346,1121496924475826202),(348,1121528813870317752),(349,76473745663655377353769117),(366,828762948562706567),(367,1085484072456175761),(369,117659959230511),(372,307039355139028683867243692060),(373,1139547611030438076),(389,8523265060698026549423),(403,14794739153262386675778),(412,5839069206),(415,9150404801458388541468),(417,12027736550504988753992),(418,344406966321081349235832932194475222515868),(419,837753097467387918),(420,126458200129735),(421,1040455773099180166),(422,126457260597382),(423,139104597278905),(426,6752197464743073595478),(430,9335115465721481019580),(431,139104530219191),(435,7416487435122425118868),(436,16711819465),(437,4966195214),(441,1269774),(446,8523269561548874842287),(447,1085496717511073962),(449,119860459298954),(450,136349643145306),(452,7158178969948368552070),(454,136904768421980),(457,1116992773347090489),(460,6107619353),(462,129207784546474),(463,128102769434758),(464,58639802121816479986286641),(467,981884782714224694),(469,102816619372694),(479,68727060889677),(483,563012083009323025),(490,1085494517279621265),(491,106115422945456),(493,277328793753403656305107025936),(495,284756435575738605669514952710),(498,19109680895795185690677187267669344262),(500,12470404365078758055954),(501,139104530219186),(502,12470512453668838203410),(506,112434676557185976996888658),(509,981902380739747986),(510,563012083009462289),(511,1089990970819895442),(512,1089990970954113170),(516,9335174029561080250551),(518,37783138134987165414203452),(519,1058448728716075162),(521,136355549216860),(528,136905506881719),(531,139104932823227),(532,50583642497083),(540,1135043460169924701),(541,119861331779735),(549,869297544366366874),(553,891353100192596835057327996998),(560,121508585685149),(561,981902378725490711),(562,1058467422225785007),(563,1121515618656944322),(564,977399330331181209),(570,136354006220952),(571,1094478076094660755),(600,2515266406971510306941989988876316),(601,1139544312226996437),(602,1139532216458084546),(608,138553297944732),(609,103916131205270),(610,1135028616360984765),(614,8120926281),(620,194620672491619),(621,563012083009462319),(622,623996742166760800759678779567),(624,15089828501748160110606),(625,16242229475),(626,16242262243),(632,16443203738),(633,14351864157160289263626),(638,42041886288399165385558418271998853276),(640,7158165463548002771082),(649,97314899763255),(650,544971292731105297),(651,91816201084998),(652,11878653990),(654,9003105606931707560027),(655,5839020054),(656,108807751488354105707266086),(659,1117024663815856285),(665,1139547611231617217),(670,963872585308356630),(679,12550873110),(680,117659959410840),(683,136905372786904),(684,1121530463808970832),(685,33853944816841030470271010),(686,76473745663678469178458306),(687,846779546028187787),(696,100065222524982),(697,2332739578841431260239334627360802),(698,544997683224911928),(699,15053106169082238533698),(703,9335151512112900833489),(710,3154460710),(718,121510666248348),(719,120409074098333),(729,36272091640008665385730114),(730,9150449851754151936057),(731,34456821090471478885957638),(735,1139544310817661106),(743,614087779804545920533218607151),(746,4464621021529240969264),(751,1116992773347090480),(759,15089945614032249954338),(767,76473745654662473696542925),(771,11677655065),(772,14351864145614343323654),(773,5838856217),(774,14499438098204019736582),(775,1825580289944514897476308764278790),(776,1747451633954258978),(777,14942159955973048975366),(778,15089733908562725388294),(779,1842027226129039394),(781,3350793),(784,139104932790425),(785,8892199941622528704664),(786,599229478014840648822615654546),(787,307039356319764441215623823388),(788,1135026965817991256),(789,8389533725),(790,1135026965750349888),(791,5111781311830842363098686503272630),(792,846779546028261515),(793,1135026962529230864),(794,6241755206),(796,1139516821147631786),(797,1121529914053157080),(798,9298244509318174679241),(800,8597052036443175526508),(801,9298276037813228241048),(802,34458075451054093767082002),(803,1089990971155439762),(804,119309226606646),(805,15089733908563262324742),(806,9187527987483609186358),(809,517964540790104090),(810,16107307089),(811,15705358563),(812,1139547611231772898),(813,3187015),(814,292766415130648598),(815,981868841137815580),(816,136905573687388),(817,15052993570294320398402),(818,14942313105852063088706),(819,102158438020457321854566470),(821,124804368777350),(822,3959660558),(823,70730093195976431811026958),(824,3187027),(826,80273610948643),(828,222849156487367541195838472207),(829,20771621605574722358532351492748804162),(830,80273610948709),(831,1035908187906162790),(835,925784),(839,247725470584586255),(840,139104932790455),(841,9335119933581074186256),(842,6107291677),(843,123615616849935886723506194),(844,129205167055002),(846,1080944184179867760),(847,702641815480746012),(848,1116972981198831736),(852,68727060914280),(869,139104597278877),(885,1116998820997300316),(890,1053922586415644778),(900,1121529913046376658),(904,657604719695413264),(915,15571148995),(918,9335137998014409965762),(921,136354006221005),(922,8670811983992216232071),(923,517963990832963606),(924,517963990832963654),(926,102158511920029105136517204),(927,73449401725068867697614982),(944,963872582959571002),(968,409875400350056518),(1004,9150675058121249792105),(1017,981890832175677456),(1018,7583907910),(1019,121510599205058),(1020,1135043460170186896),(1021,6107389974),(1022,36271648864101101610532898),(1023,1094503917638443206),(1024,5839126545),(1025,623994323983120669882964647984),(1026,247613398103517356856353030178),(1027,15839617219),(1028,824194469896364058),(1029,6107389966),(1030,1058448728514674830),(1031,106115422945463),(1032,463901001410535466),(1033,1134990677303287855),(1034,828762948495417479),(1035,1094478076094898346),(1036,62126769504303),(1037,1080983767806247005),(1038,136349643128921),(1039,7584022545),(1040,138548934844502),(1041,8120885328),(1042,9187451429043555246234),(1043,8965991420966902775942),(1044,544971292731129894),(1045,1139540461117464759),(1046,3691192334),(1047,68723839295544),(1048,139104932790456),(1049,50583642497053),(1050,1121523864993988761),(1051,1139547611231568050),(1052,1139543212648317130),(1053,50583642456123),(1054,1121530463808848073),(1055,963850593868234838),(1056,707150362641645626),(1057,981864992377716826),(1058,1134987379708313724),(1059,864771402066083904),(1060,837749804301860922),(1061,1040432131049119914),(1062,100617260572822),(1063,819735405792378934),(1064,9150548936445525671993),(1065,1040432131183337622),(1066,1117010367546597430),(1067,1121530462063755417),(1068,1121496924475826326),(1069,963876435813646394),(1070,14315123807345938333762),(1071,1139547611231617208),(1072,136905506881720),(1073,846779546229497995),(1074,47832715468825),(1075,1058448728581857446),(1076,1062978718233223343),(1077,1085473625686343855),(1078,1135026965348057102),(1079,1094504467595583658),(1080,9298280537558256320614),(1081,9187528005075795230806),(1082,247615514018863101733507317766),(1083,1044962120432017583),(1084,1040432130981970062),(1085,1134992872366907451),(1086,68723839205405),(1087,8929061886975671803965),(1088,15503745190),(1089,1135024764043100249),(1090,842269899086766219),(1091,1117025214578606256),(1092,1094503365265023150),(1093,842274297670213779),(1094,132505715417264),(1096,8121000024),(1097,8929287095548503801968),(1098,12550873242),(1099,64684099083895969310842941),(1100,2028448957264014187361744988487686),(1101,6107537434),(1102,544998782736703544),(1103,119857237680263),(1104,563016481592983602),(1105,12684107832),(1106,1053945679448522926),(1107,563016481592803357),(1108,463924642386993199),(1109,129207784136843),(1110,129207784038539),(1111,66524816007216),(1112,1139543212648317098),(1113,96218408665131),(1114,963849490866233370),(1115,139102985822269),(1116,1094492919300546707),(1117,1121528814205984944),(1118,1116999922856960055),(1119,517967838720778295),(1120,9335115471218233794738),(1121,539779337260333621221463228444),(1122,1135026965348057115),(1123,139100838338653),(1124,16980476124),(1125,139104597278913),(1126,517946946456313882),(1127,517972787932512298),(1128,16107307096),(1129,1116992775025524801),(1130,1044962122311188519),(1132,139104932823228),(1133,1085496717980950733),(1134,9187577545770603921478),(1135,8560329705974532849858),(1136,1139544860908855483),(1137,16107307100),(1138,2535548816574497813508442351271970),(1139,623994323983048618884050108481),(1140,133605092679833),(1141,563012083009585200),(1142,7084252354570109820987),(1143,9150670557827942711496),(1144,6752183927553227538483),(1145,16712007896),(1146,544999332425170969),(1147,9187577558973267247304),(1148,1058442130840731787),(1149,9150404794861318774800),(1150,684627416971264024),(1151,1139531664621789338),(1152,8120926233),(1153,1089988771796639923),(1154,1117012018358452376),(1155,1094477526070411414),(1156,133605831188693),(1157,56630755123255),(1158,8389353560),(1159,1269782),(1160,5838684185),(1161,1094498968359362743),(1162,101167351931027),(1163,68723436568605),(1164,563016481593032760),(1165,73148904205551995882192912),(1166,414381199000559645),(1167,1022435325195247754),(1168,1099011915513651410),(1169,1139547611298758872),(1170,68723839270941),(1172,517970588104065111),(1173,873801142584434822),(1174,1121528813870252208),(1175,50583642390587),(1176,128100688592944),(1178,132502963167313),(1179,8892267458776856535065),(1180,58830046847005),(1181,58830449500202),(1182,16443203754),(1183,213009),(1184,3959660566),(1185,68725584248858),(1186,385050),(1187,299613227610234533880162254882),(1188,963876435344465943),(1190,58639839069355527435075730),(1191,7584186472),(1192,134698563895387),(1193,5436432410),(1194,136905506881689),(1195,1121530462130856089),(1196,133606435250386),(1197,6107144214),(1198,925788),(1199,9187577560622870315190),(1200,180241),(1201,1777756),(1202,1139544862251368641),(1203,48384350666807),(1204,1121529912710856917),(1205,132506990280796),(1206,6107627549),(1207,5838921754),(1208,7584055313),(1209,14563647517),(1210,58830046847058),(1211,139104932782233),(1212,133050571571281),(1213,1085497266058682513),(1214,8560329705974331408578),(1215,56630755123222),(1216,62129319895114),(1217,8389328925),(1218,75264635363109004215287888),(1219,1777777),(1220,16309305533),(1221,9298122889033457254456),(1223,9187451427388851503174),(1224,606225),(1225,136905573990583),(1226,15905726568),(1227,66528037666919),(1228,116009685147786),(1229,1171482),(1230,8670987639222433071242),(1231,136905506963639),(1232,9150666051479267770566),(1233,6973711533054328791094),(1234,9298276008122253246514),(1235,9298239962829606625341),(1236,47832514355250),(1237,138553297944771),(1238,58639839069354977142194310),(1239,1121530463808970968),(1240,2454453842597238586166346861051922),(1241,8523413684433464967302),(1242,1810649),(1243,1712216),(1246,136905506832567),(1247,68727597654041),(1248,56631426211878),(1249,1094503917571096746),(1250,5839126553),(1251,1810512),(1252,134702725046299),(1253,7181393949),(1254,1121528814205984976),(1255,35737819283481),(1256,101167352135815),(1257,73449401725068868234485894),(1258,1121530462130938039),(1259,7896075737998752981078),(1260,132505983885488),(1261,9335137998015014060236),(1262,72539681625894416395108392),(1263,65893393987040003142942866),(1264,16980345011),(1265,56630755123282),(1266,133605831123122),(1267,9335074921779089465418),(1269,8633941003392607019072),(1270,15089828501748159987722),(1271,123617277192009961460531234),(1273,2028456387322249135360833805762570),(1274,68726658129949),(1275,66524816048153),(1276,117657945710681),(1277,1135035763588415581),(1278,15089909585234157207586),(1279,11878801468),(1280,11878801464),(1281,1085497266527543352),(1282,50031738937369),(1283,12507189738243388162054),(1284,69521204589670402100478086),(1285,544999332492271641),(1286,75264635322574957228515506),(1287,1085495067504287804),(1288,1139540462862344379),(1289,5838921745),(1290,15089733922307694616582),(1291,1040455773166362759),(1292,3691200537),(1293,15052993575241854238749),(1294,12684107824),(1295,1139544860908806301),(1296,123314603015261730619539481),(1297,56630687440910),(1298,66195846802871445708161179),(1299,14905419607257471377442),(1300,66526292623385),(1301,6107144206),(1302,136355548954712),(1303,7084400972808057208860),(1304,277330306866276256178097160226),(1305,1269777),(1306,56630687957006),(1308,100065222467638),(1309,136905507012792),(1310,75264524642109967228797122),(1312,68723839295536),(1313,68725584314397),(1314,139104932954299),(1315,14462706768234112671750),(1316,1062978719844114637),(1317,9597173830),(1318,901257829432717505183217172523),(1319,136905506832571),(1321,990912328102002771),(1322,1425430),(1323,136905372664009),(1324,753741),(1325,108807788399861599707005000),(1326,1139540462862295197),(1327,128657490935875),(1328,1040428282691068039),(1329,1058449279075868826),(1330,1139532215182966941),(1331,133605830058035),(1332,73450914551754191149826242),(1333,981890282352779328),(1334,5132051339615880605609152222871708),(1335,139104060407965),(1337,563013732679901276),(1338,14905419598461042745378),(1339,1085495067505336465),(1340,837755299779272762),(1341,102816619405466),(1342,1085494518957662409),(1343,15089733908562725429258),(1344,63227757641747),(1345,132505110683753),(1346,76473413397078220654100624),(1347,981904030141407378),(1348,1139543212648112304),(1349,8633913992245169733770),(1350,50031470288921),(1351,247607957310013677435053367302),(1352,1139516821147566234),(1353,5838675982),(1354,9150404801464227528795),(1355,4243233079294842822703),(1356,12550750362),(1357,1139543212648243401),(1358,139104530219195),(1359,138548935262296),(1360,1058449279075721355),(1361,133603280773290),(1362,1053948425945301020),(1363,563016480049340476),(1364,1237006),(1365,139104395952333),(1366,1094477526137757862),(1367,9335137998015349522633),(1368,9335043359741414219832),(1369,8389263389),(1370,12415672380),(1372,262473513171289620815049670666),(1373,8670987648018593210506),(1374,2150183033198864495656684560629826),(1375,56630687907854),(1376,136905506963643),(1377,819740901269790774),(1378,14351864159359312551942),(1379,35738154885145),(1381,563009333223710749),(1382,1139544862318362829),(1383,12282282134),(1384,873796744135131270),(1385,12953510062),(1386,981886983817895994),(1387,1121515617918664857),(1388,136904768413846),(1389,1121523865061171353),(1390,2028404386888058061867123749240838),(1391,102816082509963),(1392,139104932954332),(1393,1040432681274695830),(1394,563013182588420181),(1395,1053948425945301008),(1396,463901001343385617),(1397,96768768655375),(1398,981886977240703003),(1399,981886983817609243),(1400,139104060145843),(1401,3652653506969536118790),(1402,563016481593163832),(1403,1058442681200550027),(1404,1139547611231699154),(1405,1040455769877831815),(1406,623996742129952889802278699058),(1407,4612231017211802509372),(1408,119857236893718),(1409,1080981568514555993),(1410,1135039063265132714),(1412,463901001343385614),(1413,963872585039945786),(1414,385046),(1415,3691372569),(1416,463901001410535438),(1417,963856092365529116),(1418,8929021365024385925136),(1419,131953609867318),(1420,131956831207512),(1421,1116994972370567226),(1422,8855274910680431263771),(1423,1139516821147066461),(1424,7158183480145401471146),(1425,133605830893746),(1426,1135039612953886896),(1427,981890279064297536),(1428,753681),(1429,14295900304),(1430,1035945574924869696),(1431,12550873258),(1432,1099011912359174291),(1433,995413179554291858),(1434,138553096110173),(1435,1116978479696125980),(1436,133605495365789),(1437,623996742129952878801927929912),(1438,9335137989766931824828),(1439,9335137989217176010940),(1440,58829979648070),(1441,58829979648014),(1442,134156727894211),(1443,968374537145409671),(1444,1139547611231781052),(1445,8486321992267675230262),(1446,14361845782),(1447,1058470170803527855),(1448,1139544862251368636),(1449,1040455770549117063),(1450,96768768532615),(1451,1135039062123708560),(1452,7158178974346951868550),(1453,9298276038364058402992),(1454,1053945129558458539),(1455,963856090553581654),(1456,1135024762164027481),(1457,131951059927062),(1458,1053944579198673062),(1459,9298140877040802046033),(1460,134705611301043),(1461,1139516821147680944),(1462,1139544862318485692),(1463,139104932921564),(1464,138548129792015),(1465,73753441096000287909757084),(1466,58830046847002),(1467,1135009371148746766),(1468,72846525446946367144100034),(1469,517972787932479526),(1470,136353804386393),(1471,100617059221639),(1472,1094443435035205691),(1473,134702523932838),(1474,1089954680358510679),(1475,96768768655499),(1476,103366643630227),(1477,1044952773643403353),(1478,58639839069350577485013126),(1479,9334899240155627520048),(1480,1117024663345758352),(1481,1117010367815032890),(1482,1237009),(1483,136349106503695),(1484,563013731270271005),(1485,1035913683047768086),(1486,8855256877040266960950),(1487,968376736571383955),(1488,139101174423728),(1489,138548129792081),(1490,85771571306524),(1491,106115490046128),(1492,6936818042713524265127),(1493,96768767614991),(1494,1134993428028817489),(1495,1135033558256771143),(1496,1035914236226486288),(1497,1058470171944280203),(1498,75264635363083714307678358),(1499,7158129430351393734795),(1500,1117024664487215270),(1501,1040432130981437511),(1502,128108541304966),(1503,581900129672843494267743715462),(1504,101167352037523),(1505,9298249001915302977622),(1506,1135012665455501376),(1507,1237135),(1508,1085463728873414795),(1509,968375087236792473),(1510,9298249016208954138736),(1511,7121289990348647784615),(1512,9150404784419448447030),(1513,8670843516337842946223),(1514,15089733908563463725062),(1515,123615100178949695544115210),(1516,1085463728873414798),(1517,981871040697942032),(1518,517972787932651562),(1519,842270998262898835),(1520,1094477526137757831),(1521,8634121186418619629703),(1522,76171292811814381706494146),(1523,8855504632750777385130),(1524,824254950485901447),(1525,846779546565165203),(1526,968375087236792467),(1527,1040432681274720431),(1528,8120926295),(1529,517946396499173398),(1530,1121528813870309527),(1531,136905574121665),(1532,139100771729562),(1533,70729023424472431063023751),(1534,9335137998562622144688),(1535,139104932995265),(1536,119857236893723),(1537,119857236893710),(1538,9187564043226314096814),(1539,6862891425685662310458),(1540,842270998598467723),(1541,8486484121854260568154),(1542,75264524642109967430238402),(1543,7181393937),(1544,1139544861982597307),(1545,8486322025807343607942),(1546,117659959230487),(1548,1089954680828477532),(1549,8633913992795529732231),(1550,837755298705260571),(1552,85771570872335),(1553,119856431587350),(1554,4966629423),(1555,47832514355238),(1556,9150449835259665801280),(1558,62126769537071),(1559,3691192337),(1560,968380582781444234),(1561,134703195054263),(1562,138553297944777),(1563,75263601827451043970515003),(1564,1990851),(1565,1099011913835569335),(1566,1053944577050501178),(1567,14942425704639981224002),(1568,50583642447931),(1569,94015492808778),(1570,20605488388512722830974286035146907682),(1572,9298028294197681545275),(1573,131956025802833),(1574,9150666051479267631279),(1575,75264598474119509695897793),(1576,76171255823690161120264248),(1578,1117012564556611674),(1580,1134990677303025711),(1581,1040455773099180175),(1582,1085463728604979342),(1583,529896674458650665234094448726),(1584,1085494517279613073),(1585,963876433397727248),(1586,133603280773274),(1590,1121530463808970936),(1591,963876435343884314),(1593,136905506881729),(1595,68727060783121),(1596,68727060275217),(1597,8043744255183340355613),(1602,126456052375695),(1607,274752016621166614),(1608,6107562013),(1609,963875885252526140),(1612,31339772698638),(1613,9187523495984113320089),(1614,8892294519963012218896),(1618,1139547611231772903),(1620,5050857321971374285312517206368304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d2327c95d0ea5 0x4418b80ab06f2 0x40c4958485090e 0x59c2c782d5059a) (w 0x70c1c98305044e 0x126c01380190b9e 0x137411484c1008a 0x2ae317814117ca)) (q (w 0x1304055862f0a4d 0x105420f8c3a8157 0x91423084c0846b 0x1daa055c2290156) (w 0xa14500422992ba 0x19ec2a5855b0b12 0xef41e082e50ed6 0x1344206895d0776))) (q (q (w 0x1dc43a0875b099e 0xde638687650eba 0xde4206cb390981 0x50429880ab0b9a) (w 0xde624d858f008a 0x12f4233841f11ed 0x119c4b444dd986a 0x9a293c0ab097a)) (q (w 0x55410d86ad15d2 0x151c0d3822913b2 0x1d0429383a50736 0x1304022849b0ece) (w 0x149e1bc814117ca 0x313c25e8415149d 0x12f421b8a4e897b 0x23dc5b48460897b)))) (q (q (q (w 0xe6c2a184cf088e 0x149c25e84dd074a 0x2ac260849b06f2 0x5060a08be5186a) (w 0x10841bcc4371379 0x1d8a055c1410156 0x2ae0558045081a 0x134426783bd1361)) (q (w 0x25d42668b750152 0x1d9424d84250ede 0x195c28e41418ed2 0x26bc114439b8ed2) (w 0xe6c2dc849b136a 0x163c24d81410b72 0x50602287630156 0xe6e3b48a790ec5))) (q (q (w 0x2ac24d83450451 0x265c3b5440d808a 0x934300854b0ac2 0x103425f841f0b7e) (w 0x5040558a6d0ece 0x2a22206c0450ede 0x103453282291402 0x2ac24d875b0512)) (q (w 0x1143b787410282 0x133634a8026897b 0x12f420681ff0451 0x50402280ab0936) (w 0x15844518b4883ff 0x26d442f88f70506 0x8a63ad85b90b3a 0x14a42a5894f0ed5))))) (q (q (q (q (w 0x217c2f1814f0a1e 0x8a425d8a6508ce 0x2612114cca50b72 0xf0c2dc849b0b3a) (w 0xaea206cbff0ed6 0x8a420682fd055a 0x1140a081ff194a 0x24e43f141ff8156)) (q (w 0x144c4ec42298e0a 0x12fc11f85be8577 0x8a415dc2bb05fb 0x2ac24d89eb0936) (w 0xaec3bc422983fe 0x7fc05582290f8a 0xf0c49c87008453 0x25743ef42bb89a2))) (q (q (w 0x126c114829b0576 0x1d44561874a8453 0x29b405542298452 0xaee58786d08537) (w 0x2cac1c1821d15ed 0x10362b088ef10d2 0x12fc206801902b9 0xd16055859d068a)) (q (w 0xbf21d0c3a10611 0x1b82206c0ab08ca 0x25743e08701151a 0x193c24d840d0032) (w 0xa6c0ff849b068a 0x149403e42298452 0x1cfc0c58a1717c6 0x19bc35b434585ee)))) (q (q (q (w 0x7ec10383d50106 0x6420983930612 0x2a721eac345004e 0x29941ea840d8cae) (w 0x126c0ff82290156 0x25d453385ce87ab 0xd161a2840c88cb 0x103617b81bd1545)) (q (w 0x6420988d31511 0x299424d83d5081a 0xf56055822903fe 0x642328a7d0825) (w 0xddc1a289e7004e 0x70a1a2c2f70efe 0xaea0e1c8690ac2 0xe0c0e180270032))) (q (q (w 0x1de43a183451542 0x12ec24d8a6507aa 0x2ac0ff822905ee 0xbc44ef86388387) (w 0xc3c4ec82fc8453 0x126c20982f10c46 0xaee05581ff0386 0xbc417ec2ab10d5)) (q (w 0xaec00c807d061f 0x2ac0ff81c305e2 0xaec24d86ea8577 0x70c15d81530386) (w 0x6f411f86388577 0xfdc0598a08868b 0xb341148479113e 0x167411f82f10b7e)))))) (q (q (q (q (q (w 0x70c14d83450032 0x2ce415d80ab03fe 0x25dc0ae40b383fe 0x20da0aec0ab0166) (w 0x119c29941c3886e 0x7fc0ae8c11074a 0x57605580b30b72 0x119c2f185290ad1)) (q (w 0x4f416842298b72 0x8a432c853f047e 0x49417b8a650976 0x2cc0ae84bb0972) (w 0x20aa059c0ab03fe 0x2cc11a84bf074a 0x23a458d41258156 0x57624d80450166))) (q (q (w 0x57412284610249 0x119c21041258166 0x1fdc27e415d8976 0x2ac092821d0192) (w 0x5743778763099a 0x11405580b3024a 0x7fc1bc88f683ff 0x16745368b290d5a)) (q (w 0x11424d814102ba 0x2ac09285b90166 0x217c21d827c8283 0x16e41228c3b0546) (w 0x2ac05981250282 0x176c06281748157 0x213c18d88bd04de 0x1c005800d1226)))) (q (q (q (w 0x168c2d585a9044e 0x2ce3d28321063e 0xddc4c881550e21 0x4942a18798824b) (w 0x17f42dc80b3097e 0x1e3c3af89ab0b46 0x2c006831d0656 0xc84003831f065a)) (q (w 0x3a022c0450156 0x2ae1408b4701d2 0x2ce11b8b2f04f9 0x1d52092c02917d1) (w 0x7d4013414184fa 0x5d61908b4482bb 0x7d20ffc07f0b6d 0x3072114c1f3190a))) (q (q (w 0x1b0211ac1490ff6 0x75c3fe429b92c2 0x1b0215dc57d0af6 0x117433142d182a2) (w 0xdf4013434588b2 0x30b4182828303f6 0x2e0c2f34379860e 0x8e45f643838546)) (q (w 0x13441ca857a87ab 0x127c268440d8792 0x2f2c0ad443b877a 0x1196063861488c3) (w 0x11e61518b8318d9 0x12e6001800901dd 0x12400e819915b9 0x52c0f481e70142))))) (q (q (q (q (w 0x185c2bb401d829a 0x12fe2578b98897b 0x76184801d060d 0x31c07c809f0291) (w 0x3e60048bb6813f 0x27ba266ca1d0c05 0x13761848305032e 0x2f7a27ec7370ef1)) (q (w 0x3ac423451d8486 0x9f40c38b588a4f 0x624286453384fe 0x156e09684c88a87) (w 0x15a608d810b145d 0x822e7c5c71245 0x8ac3b54623884e 0x18e629187268c5f))) (q (q (w 0x193e35788af0d85 0x73e0eb81cf0581 0x17aa1c9c3930b69 0xfcc211457f8afe) (w 0x1d8a1f9c259001e 0x29aa11acb01046a 0x201c1ae45b5860a 0xd8428246598ac2)) (q (w 0x1754184436192fa 0x96c12685a68cdf 0x51c1d884348dd7 0x111c4db41478912) (w 0x1cc61568a3a8763 0x11ca39fc495150d 0xf1c35a475f8032 0x2e424a83fa878f)))) (q (q (q (w 0x262416685a913ca 0x201e26f87fd847e 0x1342415c0830e5d 0x31e437b48379442) (w 0x1ad40a68c1502a6 0x1ee2434c72f035a 0x1842b78869150a 0x21a40ab82e290d3)) (q (w 0xa1c0d748698e5e 0x1d2443e83090dee 0x1c4c3d6801c835f 0x21a43bb82090f12) (w 0x21a639780830e5e 0x21a414188190e5d 0x3054415814c911f 0x223c3bb88690556))) (q (q (w 0x21a60de83a09057 0x20ac0de893d0bcd 0x223e428828300c2 0x15e40b78359187d) (w 0x17dc18182e50af6 0x15342f385ab14e6 0x1c4c3d6888f0f62 0xa1442882830f12)) (q (w 0x261c3dc87770e92 0x223e24d86228bef 0x17de4ae88510bee 0x228e0e8821305d1) (w 0x1c4c0a5807909e5 0x89c16681030f12 0x84c308826d04e2 0xc1418482d503a2))))))) (q (q (q (q (q (q (w 0x1ddc2fb87130f5a 0x318a2fbc0610e92 0x2c7c2bd48d398f2 0x86435a83d112e2) (w 0x1ee41558b6b03f6 0x252437b8c1511a6 0x20ac3a4806104e2 0x17543db48d38bee)) (q (w 0x1ad42e383d1103e 0x2dac5a881fb0432 0x1756141856f05e2 0xc440fd8219078d) (w 0x1ec42ea87b918be 0x18441588d30506 0x28cc53143c78bee 0x2c842eac2190d6a))) (q (q (w 0xf1c176878b037a 0xf1e2fb80611056 0x6f40f9885b0ba9 0x5c4030882b0566) (w 0x40c63745d5878e 0x207e0308c650bef 0x190242dc25116a1 0x135c3d78507112a)) (q (w 0x216c3dc854d0a6e 0x69c40f87b509ca 0x15bc2fb82cd059e 0x1ec41e3817100c2) (w 0x317c3dc45f78baa 0x17dc2ea87b105e2 0x12bc47345d580c2 0xbd42fbc6f70f72)))) (q (q (q (w 0x85436b86b502a2 0xb541828307050e 0x1ddc2b7874900c2 0xbaa320c5d50a62) (w 0x134240fc56f0a62 0x185c3328a1b0792 0x83c22b845b02de 0x214445785750426)) (q (w 0x1e2438987ad0f6e 0xf262ea87770e92 0x134a22dc837099d 0xf221e6c3cd08ba) (w 0xc121e4c641103e 0x1b5c14389cf1146 0x1eb41e486f702a2 0x18415987490e26))) (q (q (w 0xf262f685d50eee 0x8541e88b8f12e1 0x17543bb83c90d6a 0xf3425e42158c82) (w 0x1374109820f08b6 0x54436b8287139e 0x1ee42fb83fd0d6a 0x1e2438987ad042a)) (q (w 0x1ddc1e3856f0e92 0xc2210ac5310baa 0x6f40f981fb1932 0x1ec40b8880d00d6) (w 0xf1c2ea8777042a 0x8563a480611056 0x18021e3c8af0e91 0x22c21e4c2f5127a))))) (q (q (q (q (w 0x24d42ee43cd837a 0xc3c4fc83fd89a6 0xbc410d83110506 0x1ecc1e38777061f) (w 0x1eca1e3c061042a 0xc3e0308215061e 0x20a222dc1a31461 0xef42c9866514ea)) (q (w 0x126c2a584d10a6e 0x115c2d586030c02 0x3b422d85dd0bb2 0x13bc3c487130f5a) (w 0x69c18281d105aa 0x1ed43a4878b0742 0x8543d983cd0f62 0x21443bb83c700c2))) (q (q (w 0x2ff225ec5cd061e 0xb540d385370a96 0x1ebc26b83050742 0xc3c3bb8851097a) (w 0x1e2c2e683c703f6 0x1ecc1e687b10f6a 0x2912187c061042a 0xf1e0d385370a96)) (q (w 0x12f636b8ad70bd5 0xf1e03083c70451 0xa1c2b385810979 0x12f62e38a450506) (w 0x135c1e381fb0612 0x1d243c580610f5e 0x1ecc5ff87770f62 0x106c23943c7842a)))) (q (q (q (w 0x17944d782af06c6 0x148c28286230b8e 0xc3c3db8bff078e 0x1ecc03087b5079a) (w 0x237c4d7430f842a 0xd8e3db85230f16 0x1e2c2f08a571479 0x2ea40be43c78f6e)) (q (w 0xd8c1e3825b04a2 0x141c187878b00c2 0x8543d987b70a46 0x1ddc428830886c7) (w 0x7ec1e6c21b078f 0x8543d9858b0837 0x141642885d889bb 0x143c2c08b2105da))) (q (q (w 0x8543d9878b00c2 0xd8426e45078b9a 0x173420d44dd8f16 0x137220dc2150f66) (w 0x1840de85450a0e 0x173428244dd8b9a 0x21ac14185d88a0b 0x2c94287850505da)) (q (w 0xd8c5e184dd0836 0xc3c10a87b300c2 0x6f40d98b2486c7 0x86c11441b38436) (w 0xbbc45386f689bb 0x6cc141831105aa 0x1ecc030821b09ba 0x14120d9c7b9042a)))))) (q (q (q (q (q (w 0x1840de8b250a1e 0x144c11482150f66 0x1ed43a481b30eee 0x17aa0d9c363061e) (w 0x2cbc49e85811952 0x7ec3c5839d0a8a 0x1a2c131852089bb 0xc1c14289ef0b2e)) (q (w 0x1eb43d884d70612 0x1372131c7af0e26 0x1ecc0fd8263037a 0x9a40a645078f6e) (w 0x143c27b859703be 0x1ec4592826309ae 0x1ddc2838229037a 0x1ecc03087b50e92))) (q (q (w 0x1ebc18787b9042a 0xf5a131c1b306c6 0x141e10d83d7855a 0x1840d987b704c6) (w 0x1820d9c2150f66 0x98e10a87b30a0e 0x154c30b833b0cc5 0x13dc29b81770aaa)) (q (w 0x2c9426b850f09ea 0x8a40d381bd0f62 0x1e2438987ad00c2 0x1ebc10a87b30e92) (w 0x14da289c7b90b62 0x1ec426b83070be2 0x14863d781a7037a 0x17c429a804d0a6d)))) (q (q (q (w 0x135c1848307050a 0x7ec29084dd0f62 0x1edc13187770a26 0xd8c3d781b30b5a) (w 0x1d243d6830f0f72 0x8543d980610566 0x1eda026c1d90f6a 0x289463d41b38836)) (q (w 0x93437b840f0bf2 0x6cc59082d505e6 0x1edc3c587b91786 0x138c597893d18da) (w 0x13940de82150f66 0xf220d9c061009a 0x6f40d982638ac2 0x1ecc030804d09ca))) (q (q (w 0xb54649404d842a 0xb7c1108a888367 0x171c4288a0306ba 0x181420f87770f16) (w 0x8543d985610c02 0x134187c06105ea 0x640ad435d89ca 0x94410f8bf9027a)) (q (w 0x2844608814f16d6 0x134030856106ba 0xd7610a87b309ca 0xd8e36b8b7d1415) (w 0x27343db8bc30032 0x8543d9804d0e92 0x165a1e4c35d09c6 0x31b411387b71786))))) (q (q (q (q (w 0x14fc59782cb127a 0x13543da82150f66 0x1841ae84e509c6 0x1bdc0a983628837) (w 0x22d21b1c5cd095e 0xd8c268441f8206 0xd8e1dd87b91786 0x2fdc15c85c90ebd)) (q (w 0x1edc2918369055a 0x1d2420d83c906c6 0x138c10a87b3009a 0xae603082ed06ba) (w 0xd8e0a885150d69 0x13439785db13f2 0xae43bb87490512 0x12fc37b835d1786))) (q (q (w 0x2f0c15c87770f72 0x14fc597436986ba 0x1e2c29188bb02fa 0x139427182150f66) (w 0x134110835d00c2 0x14543db42218572 0x1cbc3a486b50442 0x88615c8777009a)) (q (w 0x1ee21b4c3690f6d 0xae43bb835d035e 0x95c2ac42218442 0x7ec2c5817d0776) (w 0xd741b485230442 0x8543d9878b09c6 0xd144f783048443 0x1bdc0a886d7050e)))) (q (q (q (w 0x1c4c3d684ab095e 0x15fa15cc7490f12 0x64e2e286030326 0x54437b86171435) (w 0x64c3db8b7d01da 0x80c0fe82b90f72 0x1cbc3c487130f5a 0x8543d9878b05be)) (q (w 0x1eda15cc4470936 0x6bc45787b90326 0x1e2c16f87490572 0x134c22384d10936) (w 0x1341dd82150f66 0x2ffc1558b7c8327 0x275c3dc42b996d6 0x64c3bb821f0572))) (q (q (w 0x1ecc03084d109a6 0x12620c9c3bb042a 0xbbc09582cd1206 0x128425787ab0dee) (w 0xeec59584d10936 0x1d41da83710f72 0x23221aec3bb0d6a 0xae426885830936)) (q (w 0xae61dd87b306ba 0x521aec8d50f5d 0x186c1038211139e 0xd4c15c86630eee) (w 0x1344269840b0716 0x1ad403a83b5076e 0x1e243d680610326 0x13439782150e92)))))))) (q (q (q (q (q (q (q (w 0x1d464e41938776 0x69c0fd81e7061e 0x8543d988b10192 0x846026872f0442) (w 0x87c0f3c1ad03cd 0x31443db42b983f6 0xbb41888283055a 0xda62c5830f8a1e)) (q (w 0x2f0c28243c98572 0x1b5c01c80348837 0x9b41398287018a 0x2bcc04e822d107e) (w 0x1d410181fd0d6a 0x13dc035807b0102 0x2c241a4819103ca 0x21cc291852902f6))) (q (q (w 0x1d24287841b0f6e 0x1cbc3da82150f66 0x79a01ac777009a 0x162c0fd807b835e) (w 0x7041e48777006a 0x8543d98061034e 0x13439782110f72 0x1ec39740818326)) (q (w 0x1304211407b809a 0x54456b80c30b92 0x26c294803f066a 0xe0402987b70802) (w 0x106c0018009115a 0x162c35a850f006a 0x1e2c03d81fb040e 0x13439782110f72)))) (q (q (q (w 0x152410a87b30326 0x1ddc1108081073a 0x164c181826c806b 0x19941c785f50bf6) (w 0xfe0ee8a27076a 0x1ee0d781ad1621 0x13dc201833b007e 0x14a40bd833509f2)) (q (w 0x143c20d87b710e6 0x1e243c587130f5a 0x1ed410a87b30e92 0x1ddc3dc804d0e5e) (w 0x1ad403a801c807f 0x26e2c581fb035e 0x1eb43bb8035007e 0x8443dc87890e26))) (q (q (w 0x1ecc0c9804d0e5e 0x15241b8839d042a 0x88404085450a96 0xfe2c0830e806b) (w 0xcdc0f48b1106b9 0x29dc0d640c38772 0xfc2c581fb0186 0x15242a28371006a)) (q (w 0x1d2403082110102 0x64c11082150f66 0x22d201ac04d0e5e 0x8b43db88a10152) (w 0x5e43d781ab180a 0x1d40f48b1102e6 0x7ec10f82b90d6a 0x1ecc3a487890f5a))))) (q (q (q (q (w 0x1cbc11087b5042a 0x1ecc3dc8369009a 0xd43d88193042a 0x2d74597403f80c2) (w 0x107c548407596d6 0x1d410f82b9034e 0x8543d98061007e 0xfe026872f006a)) (q (w 0x22bc18484bd0f6d 0x1d63d9878b03f6 0xddc4ba85910a69 0x2cfc30187ab0936) (w 0xcd428282f50b96 0x1ebc43985250f6e 0x143c2a58567152e 0x18403a858b0b12))) (q (q (w 0x8543d987490f16 0xd43d881930f6a 0xfc3bb804d0e5e 0x2a5c43987b680eb) (w 0x8543a4850f0836 0x26c026872f0f6a 0xfc3bb80750f72 0x1c4c3d680350f62)) (q (w 0x1cbc10a87b30f12 0x169a01ac193009a 0x2cc411f8c651666 0x1361bb8538807f) (w 0xd42e0803f0c05 0xfe03082f500c2 0x105424880b907f5 0x20649287b880eb)))) (q (q (q (w 0x179a04dc2f31315 0x26c141885112e6 0xfc3dc82f30dee 0x96c03082ed00c2) (w 0xaac60a854e8137 0x30e04d80610622 0x2063bb803f0101 0x1d2404083630ded)) (q (w 0x29c13740818eee 0x177c5138149029a 0x1e2438987ad182a 0x20442887770e92) (w 0x7da040c8510f6e 0x2d6c3fe84ff1336 0x2c8463281bd0206 0x1e2c0618081004e))) (q (q (w 0x8543d9803f006a 0x13da040c09b00c2 0x16f44af80a789aa 0x1d240bd850f006a) (w 0x30e10a808110e6 0x30c0b9c6571581 0x1ecc2918061006a 0x5ca061c2150102)) (q (w 0x148c061802717a6 0x8543d9878b0102 0x20604d8061006a 0x2b0416581bd0cad) (w 0x29c56040c3847e 0x21cc061872f02f6 0x18401a87490a46 0x8543d9809b0a1e)))))) (q (q (q (q (q (w 0x204440387ae814f 0x8fc16588a5034e 0x18401a874903b2 0x26e04081fb0136) (w 0x29c04d83cd004d 0x8543d9808103f6 0x293c598873e8103 0x31941e3863b0b7a)) (q (w 0x8543d9821b03f6 0x7ec50e8061006a 0x8543d9821b0eee 0x1ecc10d81b28137) (w 0x30c10640a7842a 0x86c3bb809b014e 0xd410a87b30e92 0x30fa04dc1fb00c2))) (q (q (w 0x111c26784d3079e 0xa1417285e902de 0xc1c35a87b70506 0x1eb40d788af0612) (w 0x2043a487890e26 0x29e01f87b903f6 0xd405388890eed 0xca053c09b00c2)) (q (w 0x2044019c7af09be 0xbb411f82cb034e 0x20403080350e92 0x29c04d872f03f6) (w 0x20401980348187 0x2042019c0a70136 0x28740fd82cb034e 0x30c030877703f6)))) (q (q (q (w 0x26c39787490066 0xce0308035047e 0x1d2401f807b0f71 0x111c0a88b5e80f7) (w 0xa0c14385e90dae 0x1ee4414826d0f6e 0x1d240bd8081007e 0x89c03d82070d6a)) (q (w 0x1d240f0827280f7 0xa0c17783108137 0x1344257826d0dee 0x1ddc2c5817b0776) (w 0xfc3dc822700f6 0x20403082150f66 0xb8a03dc7490066 0x6b40f440a782a2))) (q (q (w 0x5ec05386b5040e 0xe3442840a78e92 0x1bdc25789250506 0xfc3dc8777014e) (w 0x99458640a78102 0x30c0f082708187 0x26e3a4817b0136 0x12bc37b841f0895)) (q (w 0x26c2c583bb09a2 0x1ecc01f87b9014e 0xcc0408061042a 0x137c1b0407b80f6) (w 0x1ebc2c5878b164a 0xfc040803300f6 0x1ee10a87b3006a 0xfc04080971649))))) (q (q (q (q (w 0x1cbc10a87b30066 0x22204bc06100f6 0x126204dc1f501f2 0x168459584c9098a) (w 0x103c41388ad00b2 0x2f4c2c583a30136 0x7d401580970b0e 0x20459281bd03e6)) (q (w 0x1ecc3c58035007e 0x1ec3978033042a 0x11c44c402b80c2 0x247449780a5080a) (w 0x5240a580171136 0x134426783570212 0x112422686628067 0xfe0d382c0806b))) (q (q (w 0x27c0d0801303b5 0x11e0a680fb0612 0x17d2030c2db0bf5 0x16ac5a8407b8b5a) (w 0x15243ef84d70b2e 0x89c3f384e300ba 0x2dc16588170d3a 0x1e744d681890fae)) (q (w 0x23d43d9405d830e 0x1e043f48b9f052a 0xbac34e85ab04ae 0x6ec3708b511742) (w 0x1741d581bd03da 0x130a02ec2f5030e 0x1e744d64081846e 0x1a7204bc081030e)))) (q (q (q (w 0x2e6204dc123024e 0x1e0459887e9179a 0x1fac14f82570546 0x1f0425285330e02) (w 0x8dc431869d025a 0x20402e87eb0f3a 0x61c04b809b0e02 0x2065e78bea80bb)) (q (w 0x17602e82370501 0x10c023c0470609 0x1c743cd814d0292 0x89204bc7810f9a) (w 0x27e5c381f9010a 0x25a053c1bb165d 0x29c05587b308aa 0x3143ce87e9053e))) (q (q (w 0x17413a82770506 0x29e15182a10dc2 0x30e062890f05a5 0x2cea07cc23700ba) (w 0x1a7414a8b9f05ea 0x29c28089d10dc2 0x6ec3c082c50fd2 0x244a093c79d01f2)) (q (w 0x2ab40c489990cae 0x49a0b9c1bb037a 0x174053817305da 0xa5404b412781f2) (w 0x1b843d984550f02 0x5e611b827a812f 0x2e7c04b417b814e 0x61c34e80df0102))))))) (q (q (q (q (q (q (w 0x1fa4062812702f6 0x3e402e80a70376 0x25fc223898e8103 0x1a7204bc33d09ae) (w 0x1745f081730a3a 0x2bec1a540f9814e 0x31404b87d70312 0x109404080a700ba)) (q (w 0x1f7c07c87e709ca 0x3a4075869c8103 0x29c04087b2814f 0x49434e408180ba) (w 0x20402e81bd0a3a 0x2040dd80c28103 0x1760bd805d04f2 0x20639c84630865))) (q (q (w 0x29e3b782890eb5 0x30e3e0811b0ed5 0x792074c22b0585 0x14d43cb40f98412) (w 0xfb2093c3150632 0x5ce2198435080a 0xa1416b8a8f0295 0x534184830701ae)) (q (w 0x646279861082f7 0x6460c88a8f0291 0xb5c142807900fe 0x5ee183830902f6) (w 0x180a0c9c1090e05 0x38c1aa41ab927a 0x6be3ec857c835b 0x4320d9c0930201)))) (q (q (q (w 0x185401a410d8fee 0x1e0c27e87768383 0x78620b83fe83b7 0x79e1a584430a19) (w 0x81e3c089a7060d 0x78632381e10bcd 0x203a106c1bd0a89 0x8644714211853e)) (q (w 0x8865d0886b042b 0x53e302849b029e 0x1ba022c4c70089 0x1be48485a30916) (w 0x8820a7c2fb029d 0x9ec4f0849b05f6 0xcac5f34221853e 0x1a213ac321063a))) (q (q (w 0x2c4056825f0bfa 0x8e448a827d02b6 0x19542bd4069801e 0x21ac5d0821903f6) (w 0x53c17d854b053e 0x14c0a18460815b 0x2ecc2a488ab0992 0x180c2e0825d09c6)) (q (w 0x4fc07e815a80a7 0x9f402985fd04be 0x278424d88e280a7 0x2e5413e405380a6) (w 0x1afc029896504a2 0x7b413a8069015a 0x86411081870312 0xbec14f8ba110d6))))) (q (q (q (q (w 0x202c40e4053829e 0x1edc43286e480d3 0x1b0c0ab87c5098e 0x74a056c4af1652) (w 0x5540a986c3103a 0x1b0a056c0ad0e0a 0x2b425081551652 0x14c3f882110ede)) (q (w 0x1e8c3e8803281fb 0x3f438284a10e42 0x1dbc02987f1015a 0xcc37b40ad8422) (w 0x3f63c487130f5a 0x7c412682150621 0x3f209fc29f1796 0x8ec42640fd97e2))) (q (q (w 0x54c09f80fc829f 0xcc36340fd815a 0x1b6c59486a302aa 0x133c22f86d30d92) (w 0x3f601380fd015a 0x3f42508c491669 0x3f6013805308f6 0x14c07e890d0ee1)) (q (w 0x2e4a10ac211004e 0x128410a82a5027e 0x9c02980fd0ee2 0xf0c58140fd8422) (w 0x856035866c827f 0x23e411d84e51899 0xa7c0c48bef0706 0x2c144018afc8443)))) (q (q (q (w 0x2b40fd821903da 0x2ed45d384e300a6 0x7c4128824d0476 0x9fc13e8ae3044e) (w 0x19542be425f853e 0x1aea13acb630a22 0x2b413a827792c2 0x9d610c821b03f6)) (q (w 0x1cc41f880ff0465 0x8ce26389bd0842 0x9e658189311715 0x208404b857d0fbd) (w 0x143c32a84d10536 0x9e41538b0502a6 0x134c223838303da 0x131c32a823309c6))) (q (q (w 0x86c10c81fb053e 0x25e12f80c504ea 0x1dc43b18c770d59 0x54c13c42338ed6) (w 0x9e626884d3166a 0x2d9c35b84290d69 0x1f0213cc27907a2 0x7ec11982790ff6)) (q (w 0x86c062829f0422 0x1d8a119c25f0432 0x7b45828c23187a 0x10f44de838309c6) (w 0x84404b82330882 0x31413a82190436 0x3fc111409784be 0x88e34885c7087a)))))) (q (q (q (q (q (w 0x9d4111809704ed 0x31414f830d0432 0x2e6c3b3409784be 0x113c4bf42238422) (w 0x844056853d0467 0x25c18882f90446 0x2b614f825f018a 0x2754223897f0a79)) (q (w 0x3141088223015a 0xc4412d82f904be 0xe12056c29f012e 0x39c41089d501fa) (w 0x96c0568425087a 0x25c5d0831105f2 0x25e12f829f03b2 0x15b419983a50c49))) (q (q (w 0x16427284c90a8e 0x1540298c4d03de 0x3fc00783830442 0x2f0412f881501ce) (w 0x624440837d0436 0xa7c04b8bef0476 0x275422388d0815b 0x2fbc128821b1722)) (q (w 0x22041be8219015a 0x3f614f80970312 0x15461a804f0285 0x3c029852f0442) (w 0x10f407588770706 0x56c07e84c70886 0x86c10c824f015a 0xdf45f7830b1782)))) (q (q (q (w 0x97c04b81891102 0x31b2027cad3053e 0x1e72029c2a30b7a 0x11542ee40558c72) (w 0x2b610e858a812f 0x1fc1d783e5085d 0x3ae50d84e100f2 0x1ba07ecbef0031)) (q (w 0xa8448a406f808a 0x7be0b28ab881ff 0xfca108c4e908b5 0x1094040422184b6) (w 0x88e18b83e48103 0x303212fc2a30811 0xcb411042758c72 0x9de0ab86c48443))) (q (q (w 0x9e630780430179 0x30220bec52302f9 0x7ec575429f825e 0xa9e49f8bda854b) (w 0x5e215ccc0115d9 0x2acc58942c582e2 0x5f2165c4d31106 0x300c1cd417d8c72)) (q (w 0x278458242d3898e 0x3c0df886f16f2 0xfbc2d28a170ffe 0x248426f83f7087e) (w 0x2c12171c175008a 0x1ffc0df886f16f2 0x30e41fb843f001e 0x285c2e185c112b2))))) (q (q (q (q (w 0x3343a542e589be 0x3343ac42f98db2 0xcc38342fb8dce 0x1e9c39187d30ee2) (w 0x21ec603430b8f8e 0x444186c30b154e 0x9c04182d2861f 0x1f1c08f877085a7)) (q (w 0x1f04405876a865b 0x300c577814a8677 0xfdc12485a88693 0x1efc40587688493) (w 0x69c2c6802686ab 0x16dc139435d830e 0x29e053874086c3 0x2072019c4a30065))) (q (q (w 0xea21b1c4d30262 0xbe45864369936e 0x202c1a3874086e3 0xdf60c287c4868f) (w 0xf0c3ef89f50e01 0x20c1a383708703 0xe16041834686e3 0xcea1c6c45f1561)) (q (w 0xcee041835509b6 0xd562c4853f0451 0xd8e269836303d5 0xbee17c813105f5) (w 0x266a196c33b0659 0x43c367433b8206 0x95c22085a6821f 0xe6e11d8bef10a6)))) (q (q (q (w 0x1144f081c30b9d 0x53408c81fe8387 0x334502814904de 0xe7646587f083ff) (w 0xe962de85c10fe1 0x256c36281550e0d 0x1b9c46280cd127e 0x1d6421b846b149e)) (q (w 0x131c0e18c730f8e 0x163c14781fe8753 0x9da1e3c7a70f8e 0x9de0a98b351652) (w 0x232c3ac83c70dce 0x11426383a9073a 0x1b9c0f58a0a873b 0x17041d2875904ee))) (q (q (w 0x131c1ce85ab0b7a 0xe762f687f884ef 0xc440aa821f0c85 0x17b41ce825704b6) (w 0x21ac5ab439d8b7a 0xe7400c815302ae 0x96c13b85ed098e 0x2a34382439d84ae)) (q (w 0x1d5c37287f902aa 0x18a21d2c5ed0f8a 0x290a1d4c5ed08be 0x92c36385a707b2) (w 0x104c10f831102aa 0xbb408743c78942 0xea436c83c705aa 0x43e2f687f9074a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c59a81551845 0x293c48684cf05f2 0x43c6398447086e 0xe7413b85ed098e) (w 0x2ca40ab86b6821f 0x17b42638153166a 0x8fc1768b72874b 0x5141d689428753)) (q (w 0xf1e26882350692 0xea42f68b35074a 0x43c13b84c702a6 0x2cd41e3410f873a) (w 0x312a13bc4c70bda 0xe7618584d1078e 0x78c12982590201 0x169c21b844107ee))) (q (q (w 0x4021d2c4c7047e 0x312a1e4c4370882 0x2cd4268830b04ee 0x131c37582778c06) (w 0x2cd41ce43cd808a 0xf341e482590c06 0xf361d28045098e 0xe941e6825304ed)) (q (w 0x81a13bc045098e 0x170459a84d10786 0x131c10e809904ee 0x57c0fd8019021e) (w 0x43c0af4207821e 0x20ec49d876882bf 0xb0213bc4d11896 0x2b3413b8ad51802)))) (q (q (q (w 0xcd400781a7037e 0x6cc01d803903ea 0x10dc22083f70792 0x94c12c84d507b2) (w 0x16fc2d382d505ea 0x131c4f0860307d6 0x57c1038019008a 0xe04625403b82ea)) (q (w 0x2c940dd84d10616 0x2e1c04284ff03ea 0x2cd432b8a61001e 0x14fc443839c84b3) (w 0x641718229037a 0x131c01d8b35040e 0x9061fb824084ef 0x64263827704b1))) (q (q (w 0xec0ba815f040e 0x2bdc18742598482 0x26941e48039001e 0x89c11f824f0496) (w 0x43c12c85a50b46 0x5d40af82070032 0x904263803b166a 0xec15788568077)) (q (w 0xc341e387c48077 0x7da088c1110616 0x195c22281b30a06 0x78c1fb824901c2) (w 0x9440af82070222 0x111c12d825d04ae 0x642de8b35099e 0x43c01d85c1098e))))) (q (q (q (q (w 0x4460ca81f681c3 0x30c408081b30072 0x111c07082e515ee 0x170461c8b35099e) (w 0x57c01d825704ba 0xe62638019040e 0x249454a845f0da1 0xe4c26781eb166e)) (q (w 0x2cd401c810f18aa 0x15a4242403b898e 0xb541c98c55060a 0x169c16a83d90b6a) (w 0x17b42e089e10c06 0x11426383930076 0x179a01dc039021e 0x16f42d38437156a))) (q (q (w 0x2cd42de86610076 0x386263803b0386 0x21ec37782e70ee1 0x57c11f81e282bf) (w 0x70c26380e105aa 0xee01d85bd0482 0x1de43688a8d0de1 0x131c01c803b0e86)) (q (w 0x17043654039821e 0x76400c83708077 0x9aa070c4c7047e 0x1de436c82f9050e) (w 0x215c1be41c38e96 0x1f1c3b181c305b6 0x70e263874b0ef2 0x7ae3ac8b810e81)))) (q (q (q (w 0x128462042079052 0x9063c3875b0c5a 0x81c3f88b810edd 0x286437342078482) (w 0x111c4868759118a 0x70c10388570bce 0xe401d810f098e 0x8fc1288227008a)) (q (w 0x77c2ef41c38496 0x29043b74207868e 0x6cc3564249915e 0x2e1c0fb880b1862) (w 0x81c12481fb03be 0x24341e284470bce 0x5d4125824f0262 0x5c4070802704a2))) (q (q (w 0xec11f82410386 0x131c08780450072 0x21b40ef817a81c3 0x3843d387d30ee2) (w 0x8fc12081c302c6 0x131c02280390076 0x8fc12081eb021e 0x43c02280390076)) (q (w 0xdf43a540e1898e 0x215c56386d88367 0x1f1c3b182db0366 0x131c070874b0ef2) (w 0x11401c803b021e 0x386125823f04a2 0xeb44a182a705f1 0x121c3e341c38296)))))) (q (q (q (q (q (w 0x52426883ad0386 0x24dc3f541c38296 0x132c1e181eb8dce 0xbe41b184a10776) (w 0x52449f863302a2 0xb3408181c30872 0xe401d80e105e6 0x1de2103c4c7008a)) (q (w 0x43c0e18207178a 0x11401d8103098e 0xe407082f3059a 0xbec4a984888387) (w 0x179c157814905f2 0x16f452783d9086e 0xbcc16681030386 0xe4022803b01c2))) (q (q (w 0x54431941c3898e 0x281449f86e7040f 0x12843ac88c50ee2 0x11401c803b0386) (w 0x215c36c423f898e 0x6cc56382830b7a 0x1f1c3b182db105e 0x11401d874b0ef2)) (q (w 0x70c263810f0072 0x137c10e83548367 0xf143b480c30d5a 0x20ec242897512ba) (w 0xeec2d285a707b2 0x251c108424189a2 0x115c2ec81d504b3 0x10ec4ae85f50492)))) (q (q (q (w 0x1d743b880a70ede 0x31043ad870d0e82 0x13441ab85ab0b7a 0xe140134249899e) (w 0x8fc12482410032 0x11401d80e10366 0x70c263810f0072 0x2cc1ae89d28073)) (q (w 0x94c1408171063e 0xe411d844104fa 0x1a603484ce81c3 0x2d1c0078a0115ed) (w 0x2c6c0348083004e 0xa0c1fb831f11d2 0x9f412b85a50cae 0x10dc210823b0882))) (q (q (w 0x17cc0f540698072 0xeec26583c30bb6 0x1a421c830506c6 0x94c301828311d2) (w 0x8ec220827d04ae 0xe421b8421008a 0x30a43c34069898e 0x23a426380690ef2)) (q (w 0x180c21b8421009e 0x110413e825704a6 0x1a602280390476 0xcb416f85190b15) (w 0x137c27f80270352 0xc7c26380690736 0x180c140817107de 0x95c2d2804504a6))))) (q (q (q (q (w 0xe411d844104fa 0x23a4027816101c2 0x137c16940e18072 0x78c12b85a50736) (w 0x110413e825301c2 0x131c1fb80390476 0x43c03487f8821f 0x94c30180e103c6)) (q (w 0xfdc210827d04ae 0x11426384370882 0x1a601c88e90476 0x8d4032890f0285) (w 0x2534062891f02c2 0x97461c88b904fa 0x1bac2d385a904ae 0x13c11d88e900d2))) (q (q (w 0xe626380450072 0x17bc032c2910611 0x82c332866302de 0x166c113885280d3) (w 0x3862c784d509c6 0xa8407f8815001d 0x6ce06d874e821f 0x60610c82ad0301)) (q (w 0xaa0e1cad715b5 0x1b72010c021009e 0x278c218874f01a2 0x16f44cf895e83c7) (w 0x8fe287851683d7 0x9061c583151579 0x10c4217833d0365 0x27e0df809e8493)))) (q (q (q (w 0x133c26983c10aed 0x17ec0ea861084a7 0x7561838305033e 0xaf402481cb03dd) (w 0xd5c09c4049857e 0x72e6008aee8273 0x1f0c3cf81ff0dc5 0x20c0ae41ef8eaa)) (q (w 0x24fc355415d80d6 0x24da0ffc14901b6 0xa1c3bc426b88aa 0x2b1c3c142778db2) (w 0xa9e44f8a988503 0xb4e35e804d0d6d 0xd3a171c2a90319 0x4ec3c242e584ae))) (q (q (w 0x13c3c282d9009e 0xbee382876f0212 0x8426380330f89 0x1e8c17d875712de) (w 0x1dbc08487d10e42 0x113450d40338e0a 0x152217dc4d109a6 0xc2e0de8321063a)) (q (w 0xe8c496430d90d2 0x2c4429430f9176 0x135c3b34247848e 0x2d2c3a8432d8ed2) (w 0xd3e4f68034868f 0x5343a180c5120d 0x29244ed4355817a 0x2444371435d8ac2))))))) (q (q (q (q (q (q (w 0x113c21743638f6a 0x1ebc41187da86e3 0xe06250807a86fb 0x2dfa1c2c18b1771) (w 0x69c161439b81c6 0xe8e1dd8a82873b 0x5940b4893b0e35 0xe9610d8b2482cb)) (q (w 0x1c4217ec2ed05f9 0x7dc0c586f5181e 0x48c081814b00d6 0x7c4225855f16b6) (w 0xbf40ad85ed05de 0x2bd437141238a0e 0x95c1d48a95137e 0x554287804f055a))) (q (q (w 0x2c94141812302ae 0x21aa091c5ed08f6 0x48e09181f185da 0x2c12156c9cb0f85) (w 0x2e140e942ef837a 0x54c263807083a7 0x36c06687b50dc6 0x1cec0278755161a)) (q (w 0x334586873a80e3 0x13c3aa83a98dc6 0x962038c07102ae 0x7442088359077a) (w 0xc242ed85dd09a6 0x1e7c38f83051832 0x1b8c22f8783052a 0x131c30587b484b3)))) (q (q (q (w 0x3e21e3c6e30e76 0xb5c0e6876d058a 0x30b4141840d00d2 0x1e7c38f82091032) (w 0x1c43c1873b0f9e 0x1a622f845d08b2 0x7343b682c503c9 0x1c43c1873b05ae)) (q (w 0x12741e0866281f3 0x10ec1a284cf09a6 0x7f407c8306839b 0x3e603887830e76) (w 0x1f3c0e6871f0c2d 0x1f0c15180f90f3e 0x1d542b782590fda 0x1c437183c70752))) (q (q (w 0x196101806481f3 0x1f9c3438b8500d1 0xea43aa806501f2 0x1c43c186e30e76) (w 0x524052848880d3 0x640344071822a 0x2acc09c830480d3 0x16da052c4af1306)) (q (w 0x9bc0218013056e 0xa3c416814901f6 0x4e22f879f019a 0x1f3c38f83031889) (w 0x3ee0668c8e81f3 0x48a09ccad1081d 0x86c3c141238436 0x221414d41e5860e))))) (q (q (q (q (w 0xabc64d41fd80d2 0x1a401f81f48407 0x1fbc381810905c2 0x24fc58a403f8eda) (w 0x4240fd80691482 0x1db438187ef007e 0xfe3b68703042a 0x6720f2c1fb03c9)) (q (w 0xb6c160419d8a96 0x54c50c86e2842b 0xacc01f804f0eaa 0x8543c1403f8bda) (w 0x794034403f807e 0x856544865883cb 0x1a410e893f0d81 0x314132814084b3))) (q (q (w 0x2ff20a0c283044e 0x24fc16842658f42 0x1343e184c706c6 0x9942a585610fc2) (w 0xb5412c82b310fe 0x96601f87ef0582 0xaac07dc0fb0dc5 0x13c43587550506)) (q (w 0xb0416a82590f06 0x5040a4425980d2 0x5063c182c30612 0x146c0b7426583f6) (w 0x73c57086650fda 0x15f42bd835b0a96 0x1344206849b0816 0x1e7c38f83d109a6)))) (q (q (q (w 0x1f9c01f87ef0f9e 0xc0458a81fb04b2 0x3ea0e7c06904ca 0xb5418882830562) (w 0x1e40c840fb839e 0x5240a5821301ae 0x3ec3c182d702f6 0x1f9c3e7879f0e3e)) (q (w 0x84c32240fb84b2 0x1f3c0a48141018e 0x13c3c182590fce 0xb5c15a86e30eaa) (w 0x3ec3aa804f0f06 0x3ee16182c1044e 0xb0407c83c3035d 0x3ec3f387ed0fb2))) (q (q (w 0x3e63c1803f04b2 0xbea07dc35b1329 0x1ed406a842b0d2e 0x134425187c3098e) (w 0x1e7c38f83c30d0e 0x3540a341418f9e 0x62407c414787c6 0x1ac3aa81f7009e)) (q (w 0x73c034814b12de 0x3ec33140f98eda 0x1e424d86150c0a 0x202c268840b002e) (w 0x1a1c05182d51136 0xb0c16087c30786 0x3e43da84c70292 0xfc12c87ef0fce)))))) (q (q (q (q (q (w 0x1f3c3cf871f0eda 0x152c52e87ee802f 0x134381849b0942 0x131c3e182ad16ea) (w 0x1b8c1d58754807f 0xfc3da80cf01b6 0x6f43f08149018a 0x5e03481a7002e)) (q (w 0x31406d80b30ea9 0x1fba01fc0170292 0x4c424d8703143e 0xf0c4ae8141127a) (w 0x1ac3608bd90fce 0x5243e1814b127e 0x1a401f87b5098e 0x278413e403f802e))) (q (q (w 0x1fbc14187550936 0x2904184817b12ba 0x2f640fd8b150fce 0x24fc035815d0d82) (w 0x5243e180c51016 0x1f3c3cf871f098e 0xfc3b6801700d2 0x1a5c31a8034807f)) (q (w 0x25740a480d50856 0x1e7c38f83c30d0e 0x1ac48d40b38f9e 0x3e6034814b127e) (w 0x1ed407c80b30fcd 0x224a00bc017007e 0x5c41b0403f8a96 0x1ac03f80b383ee)))) (q (q (q (w 0x43c3aa80db029a 0x1db426388850f6a 0x42c08481070f86 0x1e7c36082d10e06) (w 0x3e600b80690f42 0x1ac021806d0165 0x2ce034879f029a 0x1f0c1b584811651)) (q (w 0x51406d87b5098e 0x7f2059c0170166 0xeac16e800f018a 0x2cc3aa82a11116) (w 0x3e403487a10566 0x25e440087b48167 0x1db408d87c3098e 0x3e404580170166))) (q (q (w 0xa0c18487828167 0x5207cc5e915b6 0x19bc28d8b1500e6 0x198c30d80f90fda) (w 0x10342be850f06b6 0x3cc03487cf0f3e 0x134c205844703f6 0x1cc047401589a2)) (q (w 0x1c0c060814300c6 0x79436082d5026e 0x126c00a87e7043a 0x5c081806909a2) (w 0x1f9a00ac0b303f6 0x1a44bc821d0786 0x58200ac0150166 0x30bc3aa40638602))))) (q (q (q (q (w 0x2ce3718783009e 0x2ca07cc97909a1 0x18e00a808b00c6 0xb9c3b68a7b0e05) (w 0x126c46c408b9482 0x1fb404587ef12ba 0x1f9c16a82950eaa 0x8741838309139e)) (q (w 0x7ec03186c1162a 0x1b8c00b810300d2 0x43412f4063802a 0x1fb4118869111b2) (w 0x273c14182950eaa 0x22e03487a10612 0x306422386910fd9 0xe343f640b3899e))) (q (q (w 0x131c0f740fb91b2 0x133c0598b850f6a 0x22c18180fb0936 0xb5403180150dc6) (w 0x1d5400987ec8117 0x22c3c1804f0302 0x4e00a86e300d2 0x3e4188849b05c9)) (q (w 0x18c04580130f06 0x74c3da401385aa 0x3e425087c3098e 0x10c090408b8d82) (w 0x2e140678431029a 0x131c3c187b505b6 0x129c38187c302aa 0x22c37181370942)))) (q (q (q (w 0xfc33d408b802e 0xeec1ab83bd12ba 0x22c26884cf1832 0x1f3c3cf80130fde) (w 0x16ca009c063002a 0x17ec1ab84590722 0x13442678c190bf2 0x10ca01fc6e30f3e)) (q (w 0x22e269814d075e 0x1ed45c280fb819e 0xfc25087c3098e 0x4c00a87ef0dc6) (w 0xbfc0c9876c807f 0x27dc3c1410785ea 0x236417287ed0622 0x1d540c08280821b))) (q (q (w 0x306407c80b30fda 0xfc083810d0936 0x1b8c00b80690026 0x2ac2009c063002a) (w 0x92c42940158936 0xfe2328344802f 0x7441ab84571009 0x322031c3050bba)) (q (w 0x62c39a4069842a 0x3e62c082288167 0x2fba083c5d10609 0x2584357410d965e) (w 0x6f411b810c8243 0x21dc22184b8821b 0x151c11285810542 0x6240f98853009e)))))))) (q (q (q (q (q (w 0x21e402c808517de 0x22209bc04f108e 0x7cc09b8009012a 0x2fc204ac18910f2) (w 0x15043c284990936 0x1ddc5f7834b0546 0x2c405a81890156 0x2543ba81bf108e)) (q (w 0x76a058c04f10a6 0x2c43bb86d108aa 0xa8c12b87851242 0x2ac42380b501be) (w 0x6243ba8095037e 0x2fbc42980c5009e 0xa8c04b8784812b 0x142c36887770a1e))) (q (q (w 0x25401880e3168e 0x13c4298bef0506 0x2e5435740958312 0x184204bc04f043a) (w 0x2b142bc82bd03ae 0xa5c04b87810586 0x142c0d3850f0bba 0x2d54018812503f6)) (q (w 0x1c3c56788470022 0x1d6c0c4877b0ee6 0x13c0868095044e 0x2c611c8094812f) (w 0x2c456784b9012d 0x165a04bc0f30312 0x6d42bc82bd0be2 0x143c26a82c3142a)))) (q (q (q (w 0x494285850d034e 0x7ec42380110062 0x11e41188781013e 0x1e140588acf0546) (w 0x13bc3b9870f012e 0x89c3ad85310312 0x13c0868013012a 0x11541c187848023)) (q (w 0x1ddc0c48011088e 0x2c43944011809e 0x16b42cb4097809e 0xd2c3c2878709aa) (w 0x93404f847916da 0x1dd404b8251001e 0x4c04a82270312 0x1ca400886d10736))) (q (q (w 0x8ec04a4011809e 0x6245548ace812f 0x2b3a04fc87900d6 0x27c0df82390a4e) (w 0x4404a8189009e 0x460278729012e 0xd2c1dc84c7164d 0xcdc008877f0312)) (q (w 0x1ac02787290a86 0xb600884e5005a 0x44272818903cd 0x256001804f0e52) (w 0x2b3a04bc21d0241 0x6240168a8b012a 0x8dc02787290022 0x3c08e8b8c805b))))) (q (q (q (q (w 0x25602787750376 0x2ee40e38097170d 0x214c0188095018a 0x442728543005a) (w 0xc602787290312 0x1ca401682a317dd 0x21e2016c031009e 0x13c394802d178e)) (q (w 0x5e00b8ae2805b 0xb60278729005a 0x12e2018cbbb0865 0xa404482a10072) (w 0xa411d88528053 0xa60278729005a 0xa404ac23b17dd 0xa6027802d0e52))) (q (q (w 0x624014822503ed 0x56204bc04f0e52 0x144077804f008a 0x474001800900b6) (w 0x214c04a82a104aa 0x62401488790476 0x1160278729005a 0x30ec3bb83d91451)) (q (w 0x1b440228a8b0156 0x14c12b82a10f0a 0xa404b80950476 0x4439481890eea) (w 0x1de2014c04f005a 0x21e40d384c71276 0x443bf891f010a 0x6245dc84d510a6)))) (q (q (q (w 0xb411d8bef0546 0xa40278729043a 0x115401885dc808b 0x1b443c280450eee) (w 0x31414182a10546 0x1ca411d885317de 0x71a018c02d009e 0x441238231112a)) (q (w 0x7cc5c3802d108e 0xa40188a610312 0x522008c04f0e52 0xb6c61b402984f2) (w 0x137c46d8a68805b 0x127424f885c8063 0x14603986aa808b 0xbc4531812f0991))) (q (q (w 0x3c24782a680a7 0x4f405b830b00a6 0x23845a88a63037a 0xaa029c21b05e2) (w 0x40c10c804f03fe 0x14c1788251059a 0xb9424784c880a7 0xbc40298311112a)) (w 0x14c027855080a7 0x29c0530032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425616602532670644250820614),(8,127005874454574),(9,1982578),(10,9334597487985141751864),(11,127005875363990),(12,1425561),(14,30225580753343826241011726),(16,14362820694),(19,1425454),(20,14955579685641437904844307138754002950),(21,14362787926),(22,9187451394952520015931),(24,601711705544336761577249882306),(25,136351925371000),(26,15052993573043837698114),(28,1990871),(29,139104530170013),(31,2028461336664185536115473922473990),(34,14315123812294747291714),(35,2028458857761755621914343507148810),(36,262473513687866012722222448680),(38,59380809293866),(39,1581239),(40,100065222246415),(41,139102583791803),(42,136904701403248),(46,1080966727188471920),(48,563009333223759931),(49,164713947582120949846178169148467619102754),(50,35737282355225),(52,1139543212648005808),(55,134156727894237),(56,6107512851),(58,121510397894811),(59,1117024663345430617),(61,563016481593196636),(62,1139544312495554748),(64,8043600134497370824774),(69,5906292758),(72,139104396075228),(74,1094501715393568943),(77,8855279414832968810608),(82,2535548808413990249662267819008026),(83,9150449853955188408377),(85,64986920965243517535568010),(86,1085495067505189009),(89,8671010148973494280327),(91,103366643761299),(93,116010826260627),(94,5838921742),(97,1080983769819512859),(100,1139543212648169648),(112,8375646064413279936594),(116,517946396431958042),(117,156546506020061001525208484833627522482205),(118,991305),(124,72846525437937515333279914),(125,5906292761),(126,1040432681274720409),(127,12282175635),(131,544999883389018172),(135,873798944769122442),(136,8486322025807343632518),(143,6107389999),(145,72846414577305448010981467),(147,15704358979),(152,8389353552),(156,581890458266250536892253683846),(157,824194469963718682),(159,1080981568514367569),(163,50033617747987),(167,133602944950422),(174,11812552719),(175,1135009371148263485),(178,15704219683),(183,1819509227992186914),(185,102158438020456770957393938),(186,16376553667),(188,102816686727334),(189,30225580753349874091950114),(190,9298280541963484070064),(193,10847144907794660253702),(194,66524816048183),(198,1040432681274515591),(200,2028404386284037891935276309233670),(205,18943527403751223005433429638244778050),(206,1085481871150817389),(212,12281446447),(213,1139531664621789354),(214,824242854582894678),(217,1035927976699158551),(219,8892398125846535667906),(220,101713214709819),(224,2028461339989100619057313886584838),(225,9187523495984113393817),(229,119859250954267),(230,1837523629655998489),(234,117270416639048001968898082),(239,3288653839),(240,9187568539678109270162),(241,8486322012607365177426),(245,136905507037410),(248,1085473625619234991),(255,100065222516762),(256,4243161012349788348427),(257,1121523864255873177),(258,118477903405421912725274630),(259,9298140884190311981072),(261,2434136767347830231678982132613144),(262,1062978719843836079),(264,33853797224871843596697634),(272,66499000725603519577538694),(273,2332724718724998253256490438705158),(276,1035927981665935530),(280,1040432681274704047),(281,66527366406166),(282,119859250954262),(287,128104312660038),(288,2150183034105780239313138690359366),(292,1035927975759634514),(297,1837537374155505730),(303,1139547611030405303),(305,1139543212647997610),(309,8892267458776789426201),(314,9187564043226314383574),(315,8043645190834743615543),(325,91812375379982),(326,544992183451983894),(334,1135043456009371735),(335,986391134678147211),(338,96218407903247),(348,981886983817371675),(349,2434168957717639150333346336538658),(357,1135024764311765072),(361,8634058090386922225680),(367,1085484072456175761),(369,1121523313090437255),(370,16980345017),(372,307039355139028683867243692060),(373,1139547611030438076),(375,9298240006267967332527),(380,981884784526180375),(382,1085473625619161241),(389,129205704024239),(390,1058448728513847352),(391,1121528813870227632),(403,14794739153262386675778),(406,8634112156672665083962),(412,5839069206),(413,1269903),(415,9150404801458388541468),(417,12027736550504988753992),(419,8634112154473641828406),(420,119859250954254),(421,1040455773099180166),(422,126457260597382),(423,247614909666638259162269728778),(426,73449327933570825383837710),(430,9335137998015014084826),(431,139104530219191),(435,7416487435122425118868),(436,8707854107422428856408),(440,66526292623430),(441,1269774),(444,8523269560994420498492),(446,1117019165787209808),(447,1085496717511073962),(448,563016481593196635),(449,136903694672038),(450,9150666051479267565703),(452,7158178969948368552070),(457,1116998272919207993),(460,6107619353),(461,100617059246215),(462,94012204007450),(463,128102769434758),(464,7158178969948300779576),(465,132498466873425),(466,9298244509318241591471),(467,981884782714224694),(469,102816619372694),(472,1777873),(479,68727060889677),(490,118209849516179),(491,136902151200944),(493,277328793753403656305107025936),(495,284756435575738605669514952710),(500,12470404365078758055954),(502,12470512453668838203410),(506,112434676557185976996888658),(510,1085464275340427320),(511,1089990970819895442),(528,136905506881719),(531,139104932823227),(532,50583642497083),(541,745549),(553,891353100192596835057327996998),(563,1121515618656944322),(564,977399330331181209),(570,136354006220952),(571,1094478076094660755),(600,2515266406971510306941989988876316),(601,1139544312226996437),(602,1139532216458084546),(614,1139544860907806768),(620,194620672491619),(624,15089828501748160110606),(625,16242229475),(626,16242262243),(632,16443203738),(633,14351864157160289263626),(655,5839020054),(673,1040455772025577647),(683,136905372786904),(685,117660294799507),(686,76473745663678469178458306),(696,100065222524982),(697,2332739578841431260239334627360802),(699,15053106169082238533698),(718,121510666248348),(719,120409074098333),(731,34456821090471478885957638),(743,139104932823256),(751,1116992773347090480),(759,15089945614032249954338),(767,76473745654662473696542925),(771,11677655065),(772,14351864145614343323654),(773,5838856217),(774,14499438098204019736582),(777,14942159955973048975366),(778,15089733908562725388294),(784,139104932790425),(787,307039356319764441215623823388),(789,8389533725),(791,8855274888140710928435),(792,846779546028261515),(793,1135026962529230864),(794,6241755206),(796,136905372786883),(797,1121529914053157080),(798,9298244509318174679241),(804,119309226606646),(805,15089733908563262324742),(806,9187527987483609186358),(807,9150449830856921317392),(809,517964540790104090),(810,16107307089),(811,15705358563),(813,3187015),(814,292766415130648598),(815,981868841137815580),(817,15052993570294320398402),(818,14942313105852063088706),(819,102158438020457321854566470),(821,124804368777350),(822,3959660558),(823,4464621021529241034800),(824,3187027),(826,80273610948643),(828,222849156487367541195838472207),(830,80273610948709),(831,1035908187906162790),(835,925784),(839,247725470584586255),(840,139104932790455),(841,9335119933581074186256),(842,6107291677),(843,123615616849935886723506194),(844,129205167055002),(847,702641815480746012),(848,1116972981198831736),(852,68727060914280),(890,1053922586415644778),(900,1121529913046376658),(915,15571148995),(918,9335137998014409965762),(920,136905507012801),(921,136354006221005),(922,8670811983992216232071),(923,517963990832963606),(926,102158511920029105136517204),(944,963872582959571002),(968,409875400350056518),(1017,981890832175677456),(1018,7583907910),(1020,1135043460170186896),(1021,6107389974),(1022,133605831131323),(1023,1094503917638443206),(1024,5839126545),(1028,824194469896364058),(1029,6107389966),(1030,1058448728514674830),(1033,1134990677303287855),(1034,828762948495417479),(1037,1080983767806247005),(1038,136349643128921),(1041,8120885328),(1042,9187451429043555246234),(1043,8965991420966902775942),(1046,3691192334),(1048,139104932790456),(1049,50583642497053),(1050,1121523864993988761),(1052,1139543212648317130),(1053,50583642456123),(1054,1121530463808848073),(1055,963850593868234838),(1056,707150362641645626),(1057,981864992377716826),(1058,1134987379708313724),(1059,864771402066083904),(1060,837749804301860922),(1061,1040432131049119914),(1062,100617260572822),(1063,819735405792378934),(1066,1117010367546597430),(1067,1121530462063755417),(1068,1121496924475826326),(1070,14315123807345938333762),(1071,1139547611231617208),(1072,136905506881720),(1075,1058448728581857446),(1080,9298280537558256320614),(1082,247615514018863101733507317766),(1084,1040432130981970062),(1086,68723839205405),(1088,15503745190),(1089,1135024764043100249),(1090,842269899086766219),(1093,842274297670213779),(1094,132505715417264),(1095,9335174015264878207062),(1096,8121000024),(1098,12550873242),(1099,64684099083895969310842941),(1102,544998782736703544),(1108,463924642386993199),(1109,129207784136843),(1111,66524816007216),(1113,96218408665131),(1115,139102985822269),(1118,1116999922856960055),(1119,517967838720778295),(1120,9335115471218233794738),(1121,539779337260333621221463228444),(1123,139100838338653),(1124,16980476124),(1126,517946946456313882),(1127,517972787932512298),(1128,16107307096),(1132,139104932823228),(1133,1085496717980950733),(1134,9187577545770603921478),(1138,2535548816574497813508442351271970),(1141,563012083009585200),(1142,7084252354570109820987),(1143,9150670557827942711496),(1144,6752183927553227538483),(1145,16712007896),(1149,9150404794861318774800),(1150,684627416971264024),(1151,1139531664621789338),(1152,8120926233),(1154,1117012018358452376),(1155,1094477526070411414),(1157,56630755123255),(1158,8389353560),(1160,5838684185),(1163,68723436568605),(1164,563016481593032760),(1168,1099011915513651410),(1172,517970588104065111),(1174,1121528813870252208),(1181,58830449500202),(1182,16443203754),(1183,213009),(1184,3959660566),(1186,385050),(1191,7584186472),(1192,134698563895387),(1194,136905506881689),(1195,1121530462130856089),(1196,133606435250386),(1198,925788),(1200,180241),(1201,1777756),(1203,48384350666807),(1205,132506990280796),(1206,6107627549),(1207,5838921754),(1210,58830046847058),(1213,1085497266058682513),(1215,56630755123222),(1216,62129319895114),(1217,8389328925),(1220,16309305533),(1225,136905573990583),(1229,1171482),(1230,8670987639222433071242),(1231,136905506963639),(1232,9150666051479267770566),(1233,6973711533054328791094),(1236,47832514355250),(1238,58639839069354977142194310),(1241,8523413684433464967302),(1248,56631426211878),(1249,1094503917571096746),(1250,5839126553),(1251,1810512),(1252,134702725046299),(1253,7181393949),(1254,1121528814205984976),(1262,72539681625894416395108392),(1264,16980345011),(1265,56630755123282),(1266,133605831123122),(1270,15089828501748159987722),(1273,2028456387322249135360833805762570),(1275,66524816048153),(1277,1135035763588415581),(1278,15089909585234157207586),(1279,11878801468),(1283,12507189738243388162054),(1286,75264635322574957228515506),(1287,1085495067504287804),(1289,5838921745),(1290,15089733922307694616582),(1293,15052993575241854238749),(1297,56630687440910),(1298,66195846802871445708161179),(1301,6107144206),(1302,136355548954712),(1306,56630687957006),(1308,100065222467638),(1315,14462706768234112671750),(1317,9597173830),(1318,901257829432717505183217172523),(1319,136905506832571),(1321,990912328102002771),(1322,1425430),(1324,753741),(1325,108807788399861599707005000),(1327,128657490935875),(1328,1040428282691068039),(1329,1058449279075868826),(1330,1139532215182966941),(1335,139104060407965),(1339,1085495067505336465),(1341,102816619405466),(1342,1085494518957662409),(1343,15089733908562725429258),(1344,63227757641747),(1349,8633913992245169733770),(1350,50031470288921),(1351,247607957310013677435053367302),(1353,5838675982),(1356,12550750362),(1357,1139543212648243401),(1359,138548935262296),(1362,1053948425945301020),(1365,139104395952333),(1367,9335137998015349522633),(1369,8389263389),(1373,8670987648018593210506),(1374,2150183033198864495656684560629826),(1375,56630687907854),(1376,136905506963643),(1378,14351864159359312551942),(1379,35738154885145),(1381,563009333223710749),(1383,12282282134),(1386,981886983817895994),(1387,1121515617918664857),(1388,136904768413846),(1391,102816082509963),(1393,1040432681274695830),(1394,563013182588420181),(1395,1053948425945301008),(1400,139104060145843),(1402,563016481593163832),(1403,1058442681200550027),(1404,1139547611231699154),(1407,4612231017211802509372),(1413,963872585039945786),(1414,385046),(1415,3691372569),(1417,963856092365529116),(1419,131953609867318),(1420,131956831207512),(1422,8855274910680431263771),(1425,133605830893746),(1426,1135039612953886896),(1428,753681),(1430,1035945574924869696),(1434,138553096110173),(1438,9335137989766931824828),(1440,58829979648070),(1441,58829979648014),(1443,968374537145409671),(1446,14361845782),(1447,1058470170803527855),(1449,1040455770549117063),(1452,7158178974346951868550),(1453,9298276038364058402992),(1456,1135024762164027481),(1458,1053944579198673062),(1463,139104932921564),(1464,138548129792015),(1467,1135009371148746766),(1469,517972787932479526),(1470,136353804386393),(1475,96768768655499),(1476,103366643630227),(1481,1117010367815032890),(1483,136349106503695),(1486,8855256877040266960950),(1489,138548129792081),(1490,85771571306524),(1493,96768767614991),(1494,1134993428028817489),(1495,1135033558256771143),(1496,1035914236226486288),(1497,1058470171944280203),(1500,1117024664487215270),(1502,128108541304966),(1503,581900129672843494267743715462),(1507,1237135),(1508,1085463728873414795),(1509,968375087236792473),(1512,9150404784419448447030),(1513,8670843516337842946223),(1514,15089733908563463725062),(1515,123615100178949695544115210),(1516,1085463728873414798),(1518,517972787932651562),(1527,1040432681274720431),(1528,8120926295),(1529,517946396499173398),(1530,1121528813870309527),(1532,139100771729562),(1533,70729023424472431063023751),(1535,139104932995265),(1536,119857236893723),(1538,9187564043226314096814),(1541,8486484121854260568154),(1544,1139544861982597307),(1545,8486322025807343607942),(1546,117659959230487),(1549,8633913992795529732231),(1552,85771570872335),(1554,4966629423),(1555,47832514355238),(1559,3691192337),(1560,968380582781444234),(1561,134703195054263),(1564,1990851),(1567,14942425704639981224002),(1569,94015492808778),(1573,131956025802833),(1580,1134990677303025711),(1581,1040455773099180175),(1582,1085463728604979342),(1584,1085494517279613073),(1590,1121530463808970936),(1608,6107562013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e18983151849 0x148c602873109c9 0x16a4009409f809e 0x2d639387948163) (w 0x20c2077c0390025 0x2d0c3e2410d88ce 0xcec34c411d8fc6 0x1b94121884c8243)) (q (w 0x31406d80cf0eae 0x1ac26387b7029a 0x21c04286a0824b 0x1d5c1d586e4810b) (w 0x258406280db019e 0x1edc09280850d86 0xf1408e4087898e 0x496043812100d6))) (q (q (w 0x21744ba8405099d 0x7c08c8609008a 0xf041de83b90296 0x1e8c035811d029a) (w 0x1f141bb87210fa2 0x27409087e3010e 0x7e09286c3010a 0x192a042c4a31065)) (q (w 0xef401a80d901aa 0x1c3c26884cf0292 0x2f52043c77b0ee6 0xef401a835500fe) (w 0x4243ad84d1099e 0x1dcc38780870206 0xce450d40878ef6 0x47603f814517aa)))) (q (q (q (w 0x19dc01a8b2d0ccd 0x3543a186150022 0x1fc08e814912de 0x1dcc387808300f2) (w 0x12b425487770ef6 0x1d6c48387428243 0x19b405e80c50206 0x163c090814d0296)) (q (w 0x1bc404280870eee 0x51a01cc0390eee 0x8ac0244085822a 0x137c0f54049833e) (w 0x48611d8012810f 0x4a092c5bd0025 0x168c00941378b82 0x5062d38012827b))) (q (q (w 0x4a0a1c4df0025 0x163c2724147904e 0x5862c783fe82b3 0x4a0c0c5b90025) (w 0xfe4009419387e2 0x6be1228012833f 0x4a0dac5bb0025 0x163c27141cf90c2)) (q (w 0x75e3ff801283a7 0x4a0edc9e50025 0x108400941e58966 0x7ae560801283cf) (w 0x4a0f7c4770025 0x30e400941fd9646 0x85652780128427 0x4a11cc55d0025))))) (q (q (q (q (w 0x217c009423b933e 0x9161af80128487 0x4a123c9c30025 0x1f4009424d9312) (w 0x956490801280fb 0x4a12cc63b0025 0x5d4009426595f2 0x9e63fe801282eb)) (q (w 0x782037c06f0025 0x1c2400941e18b1e 0xee01d80128503 0x4a04ac0950025) (w 0x255400940318062 0x53e0a78012852f 0x4a01cc0390025 0x21c009429b92b2))) (q (q (w 0x21e47d86ae8027 0x5f65ff821b02f9 0x14da153c8ff038d 0x302c29b42ad89ae) (w 0x193215bc04d056b 0x1343a842bd929e 0xb46343876a858b 0x111c37689830eb1)) (q (w 0x131c4b6874a85bb 0x1d2a170c6ed088e 0xcbc48242fb898e 0x1d3407680ea8603) (w 0x134c25687450e16 0x1bb4170802b0eae 0x17fc39640eb888e 0x1d3c60a897e8677)))) (q (q (q (w 0x17fc13a8ad7068b 0x1d4c075833b02b2 0x126c170802b0e8e 0x1a1c22384d30776) (w 0x3ae16e8963088e 0x111c3ab83931231 0x464100814a85bb 0x133c1a880450c12)) (q (w 0x1cdc06a80d909a6 0x27f418440818102 0x41c2e8866305ae 0xe7c08041078b5e) (w 0xb8624d896a8403 0x113426886351579 0x1d143a684d30892 0xf0c077802b08f6))) (q (q (w 0x2abc3ac433b8a62 0x66c20184a7066a 0x3b4269838f0776 0x1d1c3a2874d17e2) (w 0x236c077802b08f6 0x9643ab88550286 0xc607787470062 0x208c07683bd0335)) (q (w 0x1d143a6875710aa 0x66e077802b08f6 0xa040da84d511b9 0x100c0c9819b08da) (w 0xeda0dac0ef182a 0x16141dd83d300a2 0x158c26a84f50a1e 0x101c4f1425991b6)))))) (q (q (q (q (q (w 0x1d5c42a819b17e2 0x1d0a0cdc0ef0056 0x2b5c0e185e90372 0xcd40cd85290e8e) (w 0x1d1c3ac81b504b2 0x1d4c018874f182a 0x6d63a080ef0676 0x8e40c08a9b1079)) (q (w 0x1d3c0da819b0ac2 0x1d1c19d87530062 0xac2158b168063 0x9520cdc03101de) (w 0xcd40c981db04a2 0x75c0cd88db0a4a 0xcdc19e874f0286 0x3bc01587470062))) (q (q (w 0x66e3448a5a8063 0x6d622383450055 0x87c14183090e85 0x6d44968c6d03f6) (w 0x119c1d88335083a 0xf0c3a9874715ae 0x111c26983c50d56 0xc1c03288e4836b)) (q (w 0x29dc0fd87250e86 0x1c2c3a6892d18c2 0x6d41b683450e8a 0xf141e087530d56) (w 0x134c26783b10786 0x1b34233802b088e 0x12c2032c74715ae 0x1d3c0f1892907ba)))) (q (q (q (w 0x56413a87450e9a 0xf0c1e087530e5a 0xe3c0758135088e 0x1d1c233802b15ae) (w 0x133c26980650eb2 0x239414c4065888e 0x19443448a5b15fe 0x175c1ac81a50cca)) (q (w 0x1d342538bd11232 0xe3c22387450e16 0x2f440cd41a58eae 0x1d5c3a2874d187e) (w 0x6d60aa8a388337 0x6e622384d301d6 0x7441ac810705d1 0x27dc2ee85db0346))) (q (q (w 0x11a436683930bbe 0x6e43a180810056 0x194486849f0eae 0x111c3a584cf09a6) (w 0x1d1c3a2870b0e9a 0x12c2040c0eb026a 0xe4c44e85dd06b2 0x4d43a2874d05ba)) (q (w 0x133c269838f01d6 0x11a40da8757088e 0x20423d80eb0e8e 0x20622384d300ca) (w 0x20423a81511471 0x19422384d301d6 0x1d4c2b38a6e80cb 0x19407584bb0786))))) (q (q (q (q (w 0x20622384d30eb2 0xc0407984d70349 0xd6419386730e7a 0x1d3426987570bae) (w 0x133c2538745070e 0x1094223890d17a2 0x2e72083c0650e66 0x41c3a884d911b6)) (q (w 0x1a04339873d09aa 0x175c1ac8c3f064e 0x133c269874b094e 0x1ccc5e88425121a) (w 0x1d143a684470eae 0x2060408065070e 0x152c2b281a70589 0x12ec17b86050356))) (q (q (w 0x131c3a583a70eb2 0x41e03280eb088e 0x11ca0d1c21d061d 0x194199832f020e) (w 0x6960a88648820f 0x3aa083c0eb020e 0xccc1978473034a 0x1e4405406580ca)) (q (w 0x3ac30a81cc81d7 0x1d343fd80cb018e 0x41c3a087450e16 0xbec032846b0d9a) (w 0x2d2040c08100ca 0x1faa05ac3290a5e 0xeec5d18871015a 0xd2c0df8158815b)))) (q (q (q (w 0xcd2075c881001e 0x41e2388639061e 0x316a008c1a90021 0x7cc0fb81bd02b2) (w 0x6a61858bd2834b 0x6d60af88ed0f0d 0x1d6a0dccb610fe1 0x12120afc1b502be)) (q (w 0x23320dacb350396 0x22cc29d41c38236 0x2a450383ec83af 0xcf44bf8435080a) (w 0x5340a4804300fe 0x76e13383088153 0x1b4c06884550861 0x1e2404b872b05fa))) (q (q (w 0x1652068c31701de 0x34418b83190b5a 0x297c463859483c7 0x1e9c02982f1098e) (w 0x34418b831903c6 0xe9404f40d18a62 0x3443d18bff0a46 0x6c429d409f8a62)) (q (w 0x1d7418c8315004e 0x69c52581f481a3 0xc6418a83130a76 0x27c068821b0363) (w 0x22bc4e687a2813f 0x49c068c3bb0a96 0x14c418a83130766 0x6c40fd809f0ee6))))))) (q (q (q (q (q (q (w 0x49c0ee80d08363 0xc4c29d83b90766 0x1dcc2988319062a 0x27e04f81b1004e) (w 0x1b4c61781550d61 0xbcc0d440d182a6 0xb6c03487a6824f 0x49c3ae8ac705aa)) (q (w 0x1e5c61786b1043a 0x1a60688773013e 0x126c25b84830f19 0xc5c18a85610c0a) (w 0x1e34263878881a3 0x1ac2093c80b017a 0x1b4c093807302a2 0x12843c6406980d2))) (q (q (w 0x87409586b11652 0x1a43ae81a914c6 0x27c3cb80d10f4e 0xbcc0e1875c80d3) (w 0xb5423d84c901de 0x36c28f406980d2 0x131c068c789013f 0x1212034c0690f1a)) (q (w 0x131c3c684a30216 0x1a4379809f0f12 0x30943954069862e 0x1a618a831300d2) (w 0x27e18b8319117d 0x27c068c0ef01a1 0x86c1848772824f 0x83407c858b03f6)))) (q (q (q (w 0x984093875d037a 0x49e03480d103a6 0x6f410685830451 0x74c130809f0eba) (w 0x27e093806901a2 0x27c068c8a90e55 0x1a43c983190626 0x143c41a8b4c813f)) (q (w 0x1b4c27d84f504ce 0xc4c14482870f46 0xa0c03487930632 0x13ec5d583b8824f) (w 0x6a618c83150626 0x1e4c09387730436 0xc4c068809f00d2 0x27e03487930632))) (q (q (w 0x13d41d983a30a69 0x6c618c83150626 0x161c0fd81270611 0x152c18984f50a1e) (w 0x27c3cb83190a6a 0x49e18a80690f26 0x161c093821b0ee5 0x13d429a850f0a96)) (q (w 0x1e5c18c83150626 0x3440348793013e 0xc6418980690f26 0xc5418987f480d3) (w 0x34604b872a813f 0x49e18b831306e1 0x1a404fc09f0f35 0x6430586d280d3))))) (q (q (q (q (w 0x278c3c941c38e56 0xc5c0f38013088e 0x3bc3c480690e8a 0x1e4c151809483bb) (w 0x1a43a281c30362 0x1e5c0778789013e 0x49c3c4409f83ba 0x27c3d1412781de)) (q (w 0xc642cd409f824e 0x1ac204fc09f062e 0x5340d48073043a 0x1fd43cd41278f26) (w 0x49e18a8313024e 0x49c06288f1013d 0x1a43a283190626 0x53204fc0d10f26))) (q (q (w 0x1ac2068c309054a 0xf14035879b18ba 0xc4c1d983b90fea 0x1a43a28189062a) (w 0x1a604f80970e56 0xc2c5df812d001d 0x52a04bc1871766 0x2f5a04fc0790232)) (q (w 0x29fa093c069018e 0x49c0a4814d022a 0x1dec36881cd013e 0x2e22096c0690e1e) (w 0xb7c2c441a985e6 0x70e07784c88363 0xcd202ec05d0ed5 0x62c0e941dd8b92)))) (q (q (q (w 0xc2c406800f169e 0x9cc02185b683c7 0x7ce034896f017a 0x836062827f1829) (w 0x58c0ed874d0039 0x1a4586808303d2 0xb3c0d4838883d3 0x9561ae8090843f)) (q (w 0x58c0b489c10e31 0x99e223829684b3 0x131c01088230065 0x13c40486ae84eb) (w 0x1ab4084896f0d56 0x8413a8ba5078a 0x12bc6104275898e 0x2164028428196e2))) (q (q (w 0x19b4113896f018a 0x1ab448b81091282 0xa665d283c51746 0x52c08b834f09a5) (w 0x12ac37d86ef0dd2 0x13441408b77095e 0x9d426380210532 0x186401b428180d2)) (q (w 0x23c046860d0342 0xe5c050811701b2 0x12c4039893f12c2 0x1bec37786e90d4a) (w 0xa042f680f308f6 0x134c224844d09a2 0xde03484c70042 0x1e435386b90381)))))) (q (q (q (q (q (w 0x19b449f80d901aa 0x23603481091282 0x1c3401a807309c1 0x1a404687650d5a) (w 0x134c2688037095a 0x17fa01bc4c70042 0x1acc2378ad7096a 0xeec32a83c50c42)) (q (w 0xde13a8281006e 0x148c5b7408d82b6 0xb64084813a811f 0x69c0ae866c8143) (w 0x42418382c103f6 0x13cc022415b85b2 0x133c1e081c1813e 0x2b7a13ac06909a6))) (q (q (w 0x2d02140cabb1156 0x1a4265804506a6 0xf04202885c8533 0x13cc14c84d112ea) (w 0x1f5413a843b013e 0x643de81d30502 0x6cc01584c701de 0x1a43e487190e9e)) (q (w 0x18341e08a46854b 0x53406b83b50772 0x1a44f942c180d2 0x25bc0818698859f) (w 0x2cc04d8a9885b3 0x8643c0409b837a 0xb760ab808c8167 0x51c0f7825b0281)))) (q (q (q (w 0x16004800d000a 0x134a0a3c1510e01 0x13420f7c433075e 0x60c1de833d0c6a) (w 0x184c30a8637006a 0x53408b807f03de 0x60e0348b0d0292 0x30c0a441998332)) (q (w 0xddc526893a84b7 0x70603481c085d3 0x1852178c0690c25 0x1a44f642f780d2) (w 0xc0603484b085f7 0x198a187c06910b9 0x1a4304431380d2 0xc5e034860c862b))) (q (q (w 0x15ca18cc0690d2d 0x1a450a432780d2 0xcce0348bd4865f 0x13ca19bc0690aed) (w 0x1a4562433b80d2 0xd2e03484e0868b 0x721a7c0690cf1 0x1a40c8401d80d2)) (q (w 0x11e03480468323 0x82a0bdc06902f5 0x1a401a420b80d2 0x94e0348252806b) (w 0x2a3a0e6c0690399 0x1a4000435580d2 0x29603480a48003 0xa2031c06900c5))))) (q (q (q (q (w 0x1a4472402980d2 0x116034804486af 0x47201fc069007d 0x1a4054411d80d2) (w 0x2a616a81d480d3 0x9e21acc2b30041 0x4d415c40ef81de 0xae660d8b6484f3)) (q (w 0x13c3c3815b0e0d 0xef431389e286bb 0x4d426788230782 0x1f4c23d8b6106ba) (w 0x4d615984c70042 0x18d422684490601 0x25fa1aec4d109a6 0x1b9c441835f819e))) (q (q (w 0x56c383835d175a 0x13c3c387d308f6 0xd7615984c70042 0x9ae1dd826b0fe1) (w 0x9ac4bf80ad14a9 0x13c3c383c30fd6 0x8437380cf1106 0xd86159888309a6)) (q (w 0x3f406f80eb0241 0x21e40c482e315c6 0x3f600c84c70552 0x6407e8bc715c5) (w 0x2ebc1ae40fd8552 0x8dc14f42e38fba 0xaa440a888b001e 0xb8c3dc435d8032)))) (q (q (q (w 0xd743b880fd098e 0x18f408340fd8f52 0x73c3f5801308da 0x644139820f0456) (w 0xa0c14281fb03be 0x55c3c3865d02f6 0x1e43b887230fa6 0x1d6406d814d00fe)) (q (w 0x220c0f741078f72 0x36c0a68b71020e 0x41e26387b90eb2 0x9cc3c382850305) (w 0x8ac08981571352 0x1a40a488830d8a 0x41c3ee897f12c2 0x36c39187d308f6))) (q (q (w 0x1dc426387b90eb2 0x9c00c8812820f 0x2b44e241918f72 0x1f720e7c68709de) (w 0x220c0e781ef92fe 0x73e3dc80db0dce 0xbbc0de821d0451 0x5c41ba81d6841f)) (q (w 0x1ac03c807f0446 0x53421a84d716f6 0x99c0e9820f0fca 0x2ebc4b086c51216) (w 0xce439187d30fba 0x179a0ebc75901b6 0x40c157820f89e2 0x73c3dc80db0292)))))))) (q (q (q (q (q (q (q (w 0x134a171c7590322 0xb8c2238687015a 0x6440e781d709de 0x131c3dc8759020e) (w 0x5e414180d0815b 0x7bc02787870312 0x1dc430387b9019e 0x3f4373888306c2)) (q (w 0x2b626387b9015a 0x27141e1826b00b9 0x1e1c3dc86e706c2 0x6e4343405d809e) (w 0x1dc207ec4c7015a 0xa0c09a827d046e 0x41e05687dd0fe2 0x1dc406f8885001d))) (q (q (w 0xa0c09a8107102a 0x8742c5850f0bba 0x1ea426983bb1746 0x6e40c8805d0fe2) (w 0x1f7407e87eb015a 0x8745c34107898e 0x38c4b088450d8a 0x84209ac0c501be)) (q (w 0xc1418483c103a2 0xa0c0bcc8230bba 0x13bc0c4813515c6 0x17407e87eb020e) (w 0x1c8c02787870322 0x2b40dc87f10f72 0x1c8c0bc405d898e 0x1fc43ac82890f72)))) (q (q (q (w 0x131c02e80ad0372 0x2e8a07ec56f09de 0xff2083c4d302ae 0x86c08386e7051e) (w 0x6e43f880fd0f0e 0x1743ac84c7015a 0x9c00c8c5881fb 0x3f434387ea820f)) (q (w 0x131c05681b9020e 0x1f7207ec05d0eb2 0x1d6406d80fd0466 0x1ee405687f100ba) (w 0xc54187405d898e 0xc6431a8034815b 0x11403c831481fb 0x4d60a181fc820f))) (q (q (w 0x26ca059c21d0165 0x15340264191837a 0x73e109800e8373 0x84263811b1085) (w 0x69c074827301b6 0x14340b888490456 0x75e335800f0636 0x1d1c2a1899d0391)) (q (w 0xc7418d866b03ae 0x22020e4c1cf001e 0x9c0d380830516 0x19ac007831b0a86) (w 0x18e40c882ea839f 0x14220ebc2f50636 0x6f441c818f0a5e 0x7be33589a0831f))))) (q (q (q (q (w 0x23220fec54b0099 0x14340f681fd05c2 0x71437a81a703de 0xc740e781d7031e) (w 0x19ac00783290636 0x2fe415988410392 0x22f40bc41c58392 0x20fc029844f108e)) (q (w 0x19d44d0856f098e 0x13bc18d83290cd6 0x71409981ef8f4a 0x73c0eb884f17f2) (w 0x4ce0e4866b001e 0x210c0d381fd15e1 0x63c37a813303de 0xca433582f503ae))) (q (q (w 0x213c007831d0636 0x22f2099c1c9039e 0x1e7402a828303e2 0x143c0b886a9184e) (w 0x1c9c286883f0dea 0x19ac26381911366 0x213c0e4800f0636 0x63e0998845039e)) (q (w 0x2d609183d70169 0x48e3d288bd15e9 0x2d409181b900a9 0x1bd4277866b01de) (w 0x1c9c286850f03da 0x19ac0d381911366 0x213c0e4800f0636 0x21140c78843039e)))) (q (q (q (w 0x46409340558266 0x210c5868945039a 0x23f4549883f098e 0x9c33e86750032) (w 0x21d205ac0270106 0x2143c8844d0892 0x21619e892907c2 0x187c04281cd01b9)) (q (w 0xb0c117831705ee 0x212408d87fb01d2 0x69c5ee8799037a 0x2d4007867d0cea) (w 0x70c42180550cfe 0xc1a042c07f00f2 0xab2052c2e7014a 0xb2446080b10a96))) (q (q (w 0xc7c0d38499058e 0x67429c40dd863a 0x25741dd83ad0f3a 0x1ea406e849b138e) (w 0x19d434f81a7014a 0xc2c37a866b0cfa 0x21405a80730d66 0x29600780550cfe)) (q (w 0x112422683bd0159 0x20fc26784d101aa 0x210424c84c70936 0x19f433a8149014a) (w 0xacc23d831d063e 0x21403f8079108e 0xeb446740a5801e 0x126c41f84d100d2)))))) (q (q (q (q (q (w 0x40c0a28499098e 0xc7418f8675014a 0xc2c37a81a708f6 0x15433f80b5010a) (w 0x86408840a5801e 0x1acc03580a5009e 0x3c02a80b500e6 0x89c0a282c2814b)) (q (w 0x1b52056c0b100d2 0x1d1c0628227109a 0x25bc0a482c31222 0x2c6424800f034e) (w 0x25fc24d8a590069 0x2c408181450932 0x19d40568a8105ee 0xc7418f866b0cfa))) (q (q (w 0x21403c807f08f6 0x29442481a7001e 0x29602a867f067a 0x21405284c7107d) (w 0x1e7441c81c6810b 0x131c41f8a350786 0x15433f831d0cd6 0x1dd2052c00f010a)) (q (w 0x1262030c06102aa 0x1a7a056c49b06e6 0x152c0568acb00c2 0x1e74359821d0b12) (w 0x28d41dd83c3078a 0xc7418f84c7107e 0x21433f80a5108a 0x3c02a80b51092)))) (q (q (q (w 0x162410e86b280c3 0x20fc51a83bb078a 0x28d41e1879d098e 0xcac2b584c7107e) (w 0xd2052c30b0cfe 0x111c222883f0696 0x134426780c5077a 0x126c25b869f029a)) (q (w 0x19f433a80a501ba 0x21418d831f0cd6 0x2d4030830b0dea 0x18602a867f001e) (w 0x69c29d84d70385 0x1bd402a867f06ee 0x210c05a800f0616 0x214405405580c2))) (q (q (w 0x18442180551092 0x216317875280ab 0x2ac5a3800d00a9 0x236425d810c814b) (w 0x92c05240ab85fe 0xa0427f8866814b 0x2c60de8262815b 0x2d617f8a651679)) (q (w 0x37614a80151201 0x1d34086c2f70399 0x2c3c06580c70e16 0xbda063c09f161a) (w 0x5340a4807f022a 0x1c2c3a681cd024e 0x1a9c0864111813e 0x4540aa81198d72))))) (q (q (q (q (w 0xa1c0a4807f025a 0x4440668c2f105a 0x9da091c0f3013e 0xbe43a589610fe6) (w 0xf5a091c0f30246 0x9c35b87c50432 0x258411a828f04ee 0x3cc17c874b161a)) (q (w 0x1ba408a810c8267 0x2a340a4807f0df6 0x27c08880cd105a 0x4b2086c1230266) (w 0x7dc06881190432 0x1ac03f8171045a 0x30bc416827104de 0x31c0888027019a))) (q (q (w 0x1de2063c0f3013e 0x5c40fb80d10432 0x9c4013806b0d6e 0x1d2c586814d12c2) (w 0x3cc08680c705f2 0x68405f80f6818f 0x44c1a283550c3a 0x61c4d6876304f2)) (q (w 0x34422c82d503a2 0x1e3c0238309060a 0x13c3bc87150f76 0x117419b40bf8206) (w 0xb5c3e381d504a6 0x1e3c37c834f0156 0x1e417b83150f76 0x33603f84c70e2a)))) (q (q (q (w 0x3c0668adf04f1 0x1e3c178816f07aa 0xa0c08187150f76 0x2fc14a87c50522) (w 0x5240a6807900fe 0x9c0c3804f0ef2 0x131c0e180c7161a 0x1be453d8762819b)) (q (w 0x40c06681050226 0x131c0e180c70292 0x3de21e8382819b 0xa543e280cd04fe) (w 0x1e403f80bf0506 0x2c340a68149004e 0x70c063804f0ef2 0xef446140bf898e))) (q (q (w 0x240426980ed113a 0x20743b1827905b6 0xa8c44a83050f8a 0x13c3bc80f30506) (w 0xef418040cd8206 0x134c0768919113a 0x1f1440e82951202 0x1f1a086c7bb01e6)) (q (w 0x179c055844704a6 0x72c13c832f021a 0x9f411b82510ec6 0x1c543dd878f019a) (w 0x70c063804f0ef2 0x2fc06580c5098e 0xed41c584d08157 0xad43df40cd877a))))))) (q (q (q (q (q (q (w 0x6240d3854b021b 0x8745ec85890192 0x1f041dd87c718ba 0x1eec34384d304a6) (w 0x12ac34887c68223 0x207401f83bd09a2 0x9c0938111088e 0x251435b806b00f2)) (q (w 0x32c055893f0296 0x3cc3dd8715017e 0xfe26381c3018e 0x52403f81150629) (w 0x2ae04f8127029a 0x1c842cb85ab1325 0xc3c055816702d2 0x117c223843b039a))) (q (q (w 0x205fc45d08b2 0x27c0a687fb00fe 0x47c49f82168223 0x4184863f0236) (w 0x44406580f5062a 0x253c2cb859507ce 0x13ac0b6816b0e2e 0x2fc27684e909ce)) (q (w 0x13d2000c09f04c2 0x11fc3e4814b075e 0x1f342ca87d1011e 0x13a427388910fa6) (w 0x1c72047c49b09da 0x2ac0b287230122 0xf0404781cd061e 0x1a1c269849b093a)))) (q (q (q (w 0x4b4000890d099e 0x31c027803f0876 0x607984c70386 0x24405a815914f9) (w 0x2b6201fc4c70386 0xf7a047c52317ea 0x42c515809180fe 0x246048814a8157)) (q (w 0x7205fc21d0d85 0x3dc571401d8412 0x6415480c78312 0x1b2436d801c8197) (w 0x1b8200ec0830002 0x31c013801d011e 0xa8c00080cb0022 0x40c53d86ce803b))) (q (q (w 0x24401680838d8e 0x24341e084470156 0x13c36884a10262 0xee2047c6c90db6) (w 0x1a3418a807f0682 0xddc26b82e900e2 0x1b2437082550dbe 0x31e37386d9013e)) (q (w 0x1b9c063856f04bd 0x1b6436e843b011e 0x2ec0f0408f83a6 0x20d42358bbd088a) (w 0x6407382a9102a 0x131c0e1801d011e 0xe74196401d8002 0xeac0fa8af70396))))) (q (q (q (q (w 0xf4049809902a2 0x3c19884190202 0xf6405d859b02c2 0xd9a01ec815063e) (w 0xf4222834d049e 0x70c5e58815044e 0xa840738019098e 0x23e0a8815e807b)) (q (w 0xf400c80e7002d 0x27841038b34807b 0x133c1e2849b109a 0x39c01e844709a6) (w 0x2434063403d898e 0x1b740e986d90d0e 0xeec4bd88ee8127 0x1ec09887f90a96))) (q (q (w 0x1b8406385ed0942 0x74c36c86e50876 0x17bc337407b8dba 0x115c189807b0786) (w 0x10ec36486db0126 0x1ee37286d901da 0x3145dc847d01c1 0xc0c32d80d10686)) (q (w 0x1a1c1bc866f008a 0x3b42b783c312ba 0x1b1a04cc18909de 0x324424d86e7007e) (w 0x26437084d10262 0x1b6c36a86e500f6 0x7436c804f0da2 0x421284c70386)))) (q (q (q (w 0x2e1c052403f807a 0x1a8c10e82311096 0x264370803f078a 0x70c212807b0312) (w 0x13c36884c70db2 0xf437286d50db6 0x20a00ec001003a 0x9c34a8945023e)) (q (w 0x131c01e86d9003a 0x65c031401d8002 0x162c113850f04da 0x22bc16a81fb059a) (w 0xf61dd8289030a 0x31c10584cb15c9 0x74c36e80930a96 0x10ec36d892d0b12))) (q (q (w 0x1b841e083bb0db2 0x9a01fc6e50786 0xfc0fd821d03d2 0x1b1c0aa86d1007a) (w 0x40c08d810b0d9e 0x1b3421d86c90db6 0x1a8c1e186e10db2 0x704048403f878a)) (q (w 0xf0401f814900c7 0x1b6436686c90db6 0x3b42e786e4807f 0x1b6c0a4833b061e) (w 0x126c04f843b0d92 0x11203dc4470816 0xed400d8353062a 0x6e08a84810766)))))) (q (q (q (q (q (w 0x134426986e700f6 0x1b2404f803f0262 0xfe36686d90db6 0x197a00dc09f0035) (w 0x1ee205830f095a 0x1ec18a81050cbd 0x1cc03c807f0d6e 0x70c000801d007e)) (q (w 0xbda03dc4c7084a 0x35c06983130096 0x1ec0a680cd076a 0x1344269801b0816) (w 0x8ac347817a80f7 0xabc27888568107 0x55c3bc80830ec6 0xedc03981450d6e))) (q (q (w 0x1ec07683530f8a 0x7401f81030036 0x109426381c30002 0x2cd2039c4d309a2) (w 0x1ee263862102a2 0x69c3df82ad0685 0xe84186838b072a 0x1f1407682890626)) (q (w 0x7401f801900f6 0x102c21281c30002 0x19a4269844709a2 0x1de203dc4c70f1e) (w 0xfc03d809382ae 0x131c0e18001003a 0x180c3e3407b884a 0x166416a85f30b56)))) (q (q (q (w 0x1ec3b1822b119a 0x70c21286b707d2 0x1344205849b098e 0x524069893f09a6) (w 0x3044357407b8cee 0x3a431986930d5a 0x16640d380b30b56 0x7dc0fc857d03b6)) (q (w 0x13e40b881df04d2 0xecc23e83f509b2 0xa64076835306b6 0x1a6c03d8131008a) (w 0x1e417b83150d06 0x24fc06b80d300d6 0x6403981490296 0x70c000801d007e))) (q (q (w 0x13442058425098e 0x152c162404589a6 0x6ac30281a7037a 0x812039c49b1346) (w 0x22dc2cc407b862e 0x1ec05183e7057e 0x52c03f80730e82 0x27c00d87590292)) (q (w 0x64022874b0262 0x70c000801d007e 0x126c2698425098e 0x215c390401b89a2) (w 0x165c14185d30b56 0x58c0b4870b04da 0x11626381c302ce 0x14d43b280b10f95))))) (q (q (q (q (w 0x11f411589dd0fa6 0x16542cb894f0262 0x5ac191874d0f76 0x139c275832502da) (w 0x11400d84ed09d2 0x6426884d30816 0x70c000801d007e 0x1d6200dc425098e)) (q (w 0xabc310885712a2 0x131c0e180810e96 0x1163a985890a96 0x1bb407c8c610169) (w 0x1d4416289cb034e 0x1d5c1c087590192 0x162c3a58747008a 0x6410e85890a96))) (q (q (w 0x131c0e18001007e 0xeec1e286ab084a 0x7400d83c30ea6 0x2e42ce82a6808b) (w 0x111417a815102c2 0x22141408c3116b6 0x8a426381c303a6 0x87444683310652)) (q (w 0xb9408040738032 0x584057859d036a 0x70c222815107b2 0x30c203dc331098e) (w 0x1cc03d80e51826 0xca4446836506de 0x1ce00c821d0a5a 0x400e8151007d)))) (q (q (q (w 0x1ee21284c70386 0x121c0d380e915a9 0x72c1a483ad02ba 0x6410e807b0133) (w 0x401f80450036 0x7421284c70386 0x57403882c080f7 0x343cc805506ee)) (q (w 0x1bfa02ac165013e 0xb0408183770352 0x59404f8a2b0296 0x115c2674071813a) (w 0x1f2c083830f0147 0xc540d3804d0fc6 0x274038807f02ba 0x22140b28055001e))) (q (q (w 0x13bc530807b015a 0x6410e858b00e6 0x27c1de83c10776 0xfc00d80450a96) (w 0x70c00e84250002 0x29f435d404d898e 0x14d435284d7016a 0x1a4c0ac83771396)) (q (w 0x1b0c1c086c50ac2 0xf141e1804d0d66 0x131c0e1801b0a96 0x1f7c4e58146809b) (w 0x742128001007e 0xf0c26381c30caa 0x96a02ac04d0036 0x6404d80c300c6))))))))) (q (q (q (q (q (q (q (q (w 0x401f80450782 0x131c0e1801d084a 0x13438e87cd0caa 0x15602a801b0786) (w 0x1f34380881b0155 0x115c18740638e3a 0xa34038c33b04ea 0x61445781d107b6)) (q (w 0x54c02a87810fae 0x1fa43e6871d00c6 0xfc00c81d9009a 0xf0c2128001003a) (w 0x6c1e283bd0782 0x131c0e18045013e 0x15604f8070809b 0xbdc08380a30625))) (q (q (w 0x5340a4807f022a 0x1fa43e6871d00aa 0x27c1de83c10786 0x87410d864e80ab) (w 0x13402a858903f6 0x400e803f0032 0x6c1e283bb084a 0x13626381c3008a)) (q (w 0x215c35689c90d49 0xabc016887d0122 0x188435786330d8a 0x87410d86b90d4e) (w 0xf141e0801903f6 0xfc026846b0036 0x131c0e18001003a 0x6dc1694055884a)))) (q (q (q (w 0x262038c54b0d66 0x215c2e4807102a2 0x24b407c81a7055e 0x400e803f0032) (w 0x1342c58529084a 0x1141dd80550b12 0x131c00d83c50386 0x1f944fd85f480e3)) (q (w 0x215c2d580710502 0x69c15b82af0c42 0x24b42a581d301f2 0x6402a85890b16) (w 0x134235801b0776 0x70c000801d007e 0x18a026c425098e 0xfc026865502a2))) (q (q (w 0xf0c2128001003a 0x131c0e1801b0782 0xa040d3810c809b 0x1562a581d301f2) (w 0x1c543dd803d0125 0x1adc10e892d0f8a 0x310c0ae403d8776 0xf4081814b075a)) (q (w 0xef402a80ad0f7e 0x8742c4854b0b16 0x312c1dd83c50d6e 0x3a40d3815c807b) (w 0x54460040558296 0x87401e876300aa 0x1140268c4b0d6e 0xfc00c801b078a))))) (q (q (q (q (w 0x70c2128001003a 0xbcc10f4001898e 0x92c0a0401b8316 0x25bc3d8401d84ae) (w 0xf602787510002 0x1da401e81091549 0x10cc1a884d2807f 0x1162558337006a)) (q (w 0x2b9a026c3cb15cd 0x1bfc19980bd00da 0x13c3a8871b02a6 0xf601e80010f62) (w 0x133c01a804d09a1 0x43d887cb007a 0xf42578aa4807b 0x401f80530fca))) (q (q (w 0xfe03f832e807b 0x179a026c22b04e5 0x1e2c02ac2a31866 0x18e000802b0042) (w 0x1b606a842b0631 0x444185c716f9 0x1b5c1f0883a80e3 0x225458540738002)) (q (w 0x179c329810300e6 0x1b642238b7d00e2 0x1342039c0010dae 0x1cc25a8529027e) (w 0x173c24d85e30daa 0x45be888300e2 0x10a436b4073888e 0x111c44185cf0936)))) (q (q (q (w 0x1ee367800116fa 0x444a80750429 0x1d403d86d880eb 0x111c2f385cf00e6) (w 0x45be888300e2 0x1d4245801c80eb 0x1c42f385cf00e6 0x45be84471106)) (q (w 0x1ce00084c880e3 0xbea03ac8951049 0x4ec19b8117007e 0x13c36882db005a) (w 0x436b86c90db6 0x9cc0898198807f 0x3054115896f17e6 0x1b2436d803f0d9a))) (q (q (w 0x15201fc0010dae 0x1c401f8b0b0daa 0x111c5be86d7089a 0xef418940558002) (w 0x1d458982cb0666 0x25bc05e810300fe 0xfc58580550d9a 0x1b2436d8b7d088e)) (q (w 0x436b844d0892 0x5ca01fc0710bda 0xc3c167806d0ce2 0xb425583370996) (w 0xb6c09d81170226 0x1b6c223804f0da2 0x1b5c22684490d92 0xfc039847b00e2)))))) (q (q (q (q (q (w 0xb6367800116fa 0xcbc19b8a590625 0x30540a4814d00fe 0x1b2436d86cf005a) (w 0x1c436b844d0892 0x22542f3402d8002 0xb410a8125092a 0x45be8073007e)) (q (w 0x1144031402d888e 0xb40008b7d088e 0xfe44a820e805b 0x543dc40558206) (w 0x1ddc48684cf052a 0x18e00087b70f56 0x1ee400ac015099d 0x1edc3bb82951232))) (q (q (w 0x172038c04f0002 0x3ec0384075802a 0x30540454071805a 0xb4038802b00f7) (w 0xb403140718002 0xa540234063809e 0x1c543dd87c50ef2 0x5340a483990086)) (q (w 0x18c027802d019e 0x18e03487da808f 0x27145b283c5017d 0x33c4bf87db0312) (w 0x1a600087b7005a 0x24604a81210269 0x9c04880691459 0xb44bf87db0c16)))) (q (q (q (w 0x43db80cf00e2 0x225424a801c804f 0x1f6c30381af17de 0x1edc067802712fe) (w 0x11c038802d0002 0x4ac44b8304803b 0x37402e89830dee 0x840d78047005a)) (q (w 0x13c3bb829500e2 0xc12013c01d0002 0x1a626785db0be6 0xd7c3be4071852a) (w 0xa5403880748123 0x440484071805a 0xb400e802700e2 0x22a00ec047009e))) (q (q (w 0x30540158027805a 0x7600e8001008f 0x7400080270dad 0x133c24d89e0804f) (w 0x3054062827d005a 0xa0c00a40718002 0x1b44372802d00e2 0x283a00ac027003a)) (q (w 0xf042eb83570a1e 0xa4c26784d30776 0x16b434386e11232 0x1b9436486db005a) (w 0x48413e4071803a 0x305402e80710506 0x17403480c50002 0xb40398027002a))))) (q (q (q (q (w 0x5600e86d10dca 0x436b802d00f5 0x5600e8015009e 0x54016888f099d) (w 0xb4486401d8002 0x1bda013c0010f72 0x9c3d589830b3e 0xac010801d0f72)) (q (w 0xb407d802d0002 0x8ec0908a0c803b 0x9c2013c2a3024a 0x2b62034c0d102e2) (w 0x3141068071847e 0xa8c016800112fe 0x1d64bf8c15002a 0xf043338671061d))) (q (q (w 0x133c2698635094e 0x402780468123 0x64c0a0401d803a 0x31456c8c14808f) (w 0x148c04580150002 0x5401686870dc2 0x24e00e80010dae 0x1e40a5804b157d)) (q (w 0x18d41e089e30446 0x25fc26784d301b2 0x24c36e804b867a 0x1b5c36486db005a) (w 0x1ea049c01d0002 0x1b5c00a802d004e 0x1d200ac01d0002 0xb400a86dd067a)))) (q (q (q (w 0x24c00e80010dae 0x9ec3188b58802b 0xc1c14182d5031a 0x6240d281fb0612) (w 0xac010878b0eee 0x3aa00ec0150002 0x21e40c68ae301be 0x534068806b0506)) (q (w 0x9e0c480150002 0x4401380c5002d 0x1fc2008c0150032 0x2fe4166811d0152) (w 0x27411e8705062a 0x31740c5800f0036 0x1f443d2807f0086 0x40c0358b970e42))) (q (q (w 0x309c0d4833e802f 0x25740b8800f023a 0x5c03b8bb9070a 0x2e4c16c8adf02b2) (w 0x1f4439087850106 0x2f406d844f0f4a 0x4442a896f0206 0x5400c8001003a)) (q (w 0xc540208220802f 0xcd4201830f167a 0x8746308aab14c2 0xf140cd86ab00ba) (w 0x1d343a380ed0ade 0x1d5c58b80810e16 0x35406c849b071e 0x22c26984cf01b6))))))) (q (q (q (q (q (q (w 0x132427780150032 0x7400b80010022 0x5200bc0150032 0xefc187401b8c42) (w 0x1c2c3a08753068a 0x23c183401d8e9a 0xa2013c1fb044a 0x8ac11680850c56)) (q (w 0x7dc0b8827302ce 0x23cc287801d004e 0x1ac0a4847b002a 0x4015814d00fe) (w 0x762ab801b00ba 0x6c197804500b9 0x1dec3ad895d00fe 0x155c00e87810e1e))) (q (q (w 0x4015814d0292 0x6e0a48103007e 0x1d4c1e180fd12b9 0x3543a6870b0aae) (w 0x113400d842b01b6 0x111c000802b0892 0x400880190992 0xaa00dc015002e)) (q (w 0x6c00080110116 0x2042ab8b16803b 0xac00b801d01b6 0x4600d80010022) (w 0xeaa00bc3030091 0x540008021035a 0x5200dc0010056 0x125c34c401d821e)))) (q (q (q (w 0x1842a44027969e 0x74006c00d063a 0xa65d980150736 0xb642a874d0095) (w 0x9640a680bd0366 0x106227808a807f 0xfc0a28043972e 0x6c014804583fe)) (q (w 0x74c00084c91766 0x12600a80190022 0x1d843b2870d0095 0x1ee3b380758ede) (w 0x42648bb30036 0x20600a801903a6 0x6f41858a250d31 0x36c026408f843a))) (q (q (w 0x134016874e809b 0x1ac62e825902e2 0x400a8019007e 0x2ecc00d802d8022) (w 0x12404780290102 0x440e980010992 0x82014c0150032 0x1cd409c403f80f6)) (q (w 0x2d3c04b83ab092e 0xfc5d980150616 0x13240e980150032 0x9c03d403f8002) (w 0x13240e980150032 0x44024803f0056 0x18d419340278002 0xfe4ae83c3067a))))) (q (q (q (q (w 0x12622780770fb6 0x12a03bc2590d0e 0x1dc02487d70f9a 0xa4013835904b2) (w 0x132423d85310022 0x14a40ee40278002 0x2b5c15782030bce 0x1d3c50986ba8053)) (q (w 0x1aac0288a228093 0x5dc35c818280ef 0x1dc06d804d12c2 0x7fc08982590092) (w 0x6cc04180bc809b 0x9643be87c90e9e 0xa6014801480f7 0xa2003c0070019))) (q (q (w 0x2ecc003802711b6 0x426480150032 0x902006c01103a6 0x25741e18449089a) (w 0x1d941688981067a 0x5ea014c76b0ece 0x2143a989a9002e 0x96401f87810f9a)) (q (w 0x5400c81d900f6 0xa400080110042 0x74010847b0a62 0x13245d98007001a) (w 0x6400881d30002 0x12342134017802a 0x3400b8b4f05de 0x6400084c9004e)))) (q (q (q (w 0x3600881d3002a 0x2841e28bb10df9 0x43be876706fa 0x1d40104017802a) (w 0x2e5c51186c2803b 0x8400a803302a2 0x224402540278002 0x8412c8027089e)) (q (w 0x5e00880170002 0x54435d83c51001 0x1df43b380a10dfa 0x9e0008021002a) (w 0xaa42f4823f0705 0x1c45674029802a 0xa4223808b018a 0x8400b8027067a))) (q (q (w 0x132200bc0110002 0x400d8237053e 0x2a6200dc0150032 0x9e35081bb025e) (w 0x255c14f80611279 0x111c2278027046e 0x37c071808b0992 0x5400c83ab018a)) (q (w 0x5c00dc01b0002 0xac03d8766802f 0xb402640278002 0x9c000802b003a) (w 0x80200ec011002e 0x179c2f48c5d04ba 0x111c00e82af032a 0x3c400880150032)))))) (q (q (q (q (q (w 0x400180170012 0x126c529402980ae 0x17c01484cf0492 0x4400b802b00b6) (w 0x17a2014c0730002 0x7415780c10402 0x5c00480f1088e 0x2f2404680010006)) (q (w 0x1cc00a80190052 0x1640ca81f88013 0x92424d83d90932 0x2340948009099e) (w 0x6400180291792 0x4400b802b002a 0x2a2a001c0730002 0x2fea004c1950112))) (q (q (w 0x940fc4029805e 0xa4011c1010046 0x23400482af0182 0x111c00e8229043a) (w 0x5c00880150032 0x3400181c700e6 0x8a410e8008803b 0x96022802a8013)) (q (w 0x401580db00c9 0x30401282af0046 0x8a4004821d011a 0x71c00e808b018a) (w 0x5400c80730006 0x400880170056 0x20c0a64003801a 0x2dec0b88c5c8013)))) (q (q (q (w 0x7c3f1833d008a 0xac00a80190fb6 0x1544b7401d8002 0x4015874f003f) (w 0x9602a81488047 0xd1c27a850f11e5 0xac012842b01b6 0x7401184470002)) (q (w 0x40158447089e 0x36c385804a803b 0xa94011c0db0e9a 0x4400a801d0116) (w 0xc00b802b001a 0x8c04540038002 0x1d4c06d8008803b 0x1e0438e87cd0ed6))) (q (q (w 0xc3a004c0010056 0x1fc27a831509d2 0x2a041bd8a3509ae 0x26041e1803f0c6a) (w 0xa612c895d067a 0x74224844d0012 0xc013807308f6 0x400b802b0022)) (q (w 0xa9401287da8013 0xc54342401d802a 0x2f4229817f00f2 0x1f343a984d716f6) (w 0xcf40148a810fbe 0x113c224844d003a 0x1cc23d8009088e 0xac006800304b2))))) (q (q (q (q (w 0x260088001002e 0x2404580231631 0x5c01580110006 0x55c00a40038002) (w 0x3642a8b168013 0xc008c2dd0029 0x760a98014802f 0x125c097899b03c5)) (q (w 0xbb454c80b70206 0x1cc00e8017037a 0x7400840238006 0x5417e8003004b) (w 0x2acc38040278006 0x55c0fd865511d6 0x5417682ab0622 0x5c029805d0006))) (q (q (w 0x4039801d004e 0x8c0018015007a 0x9ea001c0150032 0x540c482a10242) (w 0x49463640178006 0x8e0018015055e 0x93409b806f0c05 0x8740d840278006)) (q (w 0xe1410e8b528053 0x124c0cf82470392 0xc0a1829b1766 0xb603980150032) (w 0x4dc16f89e1008d 0xc592858b096a 0x29c0ad833e805f 0xce0018039060a)))) (q (q (q (w 0x13fc013803d82be 0x318410e8b65005e 0xc00c80170426 0x1cc00a8037005a) (w 0xbe16a8032804f 0x9c017807d0079 0x1cc01b8003005a 0x9e00a8019002e)) (q (w 0x143c15e8b1d12dd 0x3c0338368805b 0x4f40378493033e 0x7ec5b282b909fe) (w 0x152c11c815f060e 0x11bc56b85e5005a 0x49401182af088e 0x84c0138013052e))) (q (q (w 0x40108019002e 0xe400a803709de 0xa2007c0730006 0x21542b8401383ca) (w 0x36c02180bc804f 0x5c0008021004e 0x3c0a880150032 0x5444684017802a)) (q (w 0x5c14b8023088e 0x3e0018015001e 0x2bdc24581fb0999 0x4dc40a866b0282) (w 0xa8407f8121048a 0x1cc00a80190006 0x5400180370072 0x12dc01d401780e6)))))))) (q (q (q (q (q (w 0x5e0398003002e 0x8e22789610d85 0x84c08789ff15ed 0x57c00a80190006) (w 0x1cc00a80370072 0x22a00bc003002e 0x31400080210046 0x5440018015029e)) (q (w 0xc200bc015002e 0x1584009402381b6 0x1cc00a80190006 0x10439080628027) (w 0xa623d8003004f 0xb603980010042 0x401080030046 0x5e0398017001e))) (q (q (w 0x11bc56b85650471 0x540c0824302ea 0xdfc295402f8006 0x11bc56b81bf0bca) (w 0xc0f3810f024a 0x5415480730032 0xc8400580068063 0x5c0078030800f)) (q (w 0xba003c073000e 0x2e0398015055e 0x54017c2670115 0x840038023002e) (w 0x1e00180730002 0xb40628003029d 0x189a00bc015001e 0x92404880ed077a)))) (q (q (q (w 0xcf40ad84d3099e 0x1d343a088550eae 0x9c06d81b30e86 0x1cc010847b0006) (w 0x5e00b800f0002 0x1c00186570475 0x242011c017001e 0x10b44b380278e9a)) (q (w 0xf64132805d0116 0xc00a82670492 0x8c32b802108f6 0x3c03980070002) (w 0xf0c15d4007802e 0x317418382850fd2 0x1e140b881df00d2 0x113c36181f30e42))) (q (q (w 0x2584035807f10aa 0xc0a6808b0672 0xac15980150032 0x3e003801b0002) (w 0x213c0cf855b0009 0x21c10e888514c2 0x134c3438179078a 0x1c2c42a8757001a)) (q (w 0xc00780db0e86 0x13bc03980150032 0x1c00d80010056 0x6c00f802a800b) (w 0xa5c00a400f8002 0x22c22380178006 0x1c000801b0056 0x1b401a4021800a))))) (q (q (w 0x1441e280cd09a6 0x36c385874d0d56 0x2b5c0d18b168047 0x1d1c0118017088e) (w 0x5400c802101b6 0x1c000801b0056 0x8cc0154005800a 0x17200bc0010036)) (q (w 0x3404880230026 0xac039847b0006 0x1d1c00088550e9a 0x1d5c3a7833d002e) (w 0x3600d80010056 0xc006865701dd 0x6c005000e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,215),(1,115),(2,1892544),(3,1573050),(4,1581201),(5,16980582635),(6,16644571190),(7,136903694704695),(8,120409476776092),(10,152),(12,1425561),(13,1532087),(14,1581213),(15,1121515067021123639),(18,14698422458),(19,450647957438004398381582565430),(20,1117019166122631190),(21,14362787926),(23,1121480427505901590),(36,1035927979517853783),(39,1581239),(41,139102583791803),(46,16913227900),(57,218),(59,819734303931555894),(70,120409006768272),(190,9187564043224099520687),(245,136904365793394),(307,136899466248281),(334,1135043456009371735),(810,16107307089),(811,15705358563),(1359,138548935262296),(1369,8389263389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082629 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x36c002802900e5 0x1c00d802b001a 0x9c02e400d8002 0x1cc23d80030016) (w 0x2e00d80010056 0x99c005865703d5 0xc00a874f067a 0x6c00080050056)) (q (w 0xba002c00d000e 0xc00a800501b6 0x1c00d80010056 0x440394003801a) (w 0x2400140058006 0x14029829d000f 0x13c000802b003a 0x3c37640058006))) (q (q (w 0x17454f8ab3088e 0x5f4046865500a6 0x7400282b102ae 0x13c03980150032) (w 0x1ca004c0010006 0x122005c003004a 0x2a7c223801f00ee 0x14c003800502a6)) (q (w 0xac00a80090016 0x8003009e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h59 h61 h64 h79 h80 h84 h86 h90 h95 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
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
  have u164 := (R Z3652 u206 206)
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
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1186,Z2116,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u39 Z319 39),(R (R Z1393 u95 95) u123 123),Z2285,Z3773⟩,⟨Z615,Z1606,Z2630,Z3957⟩,⟨Z938,Z1898,Z2898,Z4075⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1229 u84 84) u86 86),(R u98 Z2163 98),Z3428⟩,⟨(R u1 Z417 1),(R u90 Z1423 90),(R u48 Z2332 48),Z3868⟩,⟨Z643,(R u98 (R u65 Z1695 65) 98),Z2673,Z4013⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z2958,Z4098⟩⟩,⟨⟨Z194,(R u90 Z1271 90),(R u111 Z2209 111),Z3546⟩,⟨(R u90 Z497 90),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2378 u112 112),Z3915⟩,⟨(R u80 Z713 80),(R u39 Z1765 39),Z2745,Z4034⟩,⟨Z1069,(R u48 (R u39 Z2016 39) 48),(R u90 Z2998 90),Z4129⟩⟩,⟨⟨Z244,Z1341,Z2247,Z3639⟩,⟨Z542,Z1510,(R (R Z2537 u81 81) u114 114),Z3936⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u98 Z1826 98),Z2781,Z4054⟩,⟨Z1141,Z2076,Z3113,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,(R u34 Z2125 34),Z3317⟩,⟨(R (R Z348 u79 79) u103 103),Z1401,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3799⟩,⟨(R u15 Z621 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2643 u119 119),Z3981⟩,⟨Z961,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z125 65),Z1247,Z2174,Z3489⟩,⟨(R u1 Z424 1),Z1430,(R u48 Z2342 48),Z3900⟩,⟨Z653,(R u98 Z1730 98),Z2690,Z4019⟩,⟨Z1025,Z1955,(R (R Z2964 u123 123) u125 125),Z4102⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R u48 Z2224 48),Z3560⟩,⟨Z515,Z1490,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3920⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R Z1793 u103 103),(R (R Z2752 u119 119) u125 125),Z4039⟩,⟨(R Z1075 u81 81),(R u48 Z2025 48),(R u90 Z3007 90),Z4141⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1355,Z2258,Z3651⟩,⟨Z554,(R Z1525 u26 26),(R u34 (R u18 Z2557 18) 34),Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R Z2802 u86 86) u114 114),Z4060⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2086,(R (R Z3122 u123 123) u128 128),Z4163⟩⟩⟩,⟨⟨⟨Z88,Z1199,(R u34 Z2134 34),Z3323⟩,⟨(R (R Z378 u16 16) u136 136),Z1411,Z2309,Z3816⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),Z2652,Z3990⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z1917 34),Z2920,Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u26 26),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3496⟩,⟨(R u65 Z443 65),Z1439,Z2354,Z3904⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),Z2700,Z4024⟩,⟨Z1038,(R u39 Z1971 39),Z2971,Z4119⟩⟩,⟨⟨(R u65 Z226 65),(R u90 (R u82 Z1323 82) 90),(R u48 Z2230 48),Z3586⟩,⟨Z522,(R Z1498 u125 125),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3925⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),Z2757,Z4045⟩,⟨(R u18 Z1087 18),(R u48 Z2031 48),Z3086,Z4149⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2270 u112 112),Z3697⟩,⟨(R Z564 u79 79),Z1530,Z2597,Z3946⟩,⟨Z917,Z1852,Z2872,Z4064⟩,⟨(R Z1176 u95 95),Z2096,Z3195,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1216,(R u98 Z2152 98),Z3352⟩,⟨(R u80 Z396 80),(R Z1415 u26 26),(R Z2327 u125 125),Z3848⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1669 1) 34),Z2656,Z4005⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4094⟩⟩,⟨⟨Z172,(R u90 Z1264 90),Z2198,Z3517⟩,⟨(R u65 Z450 65),Z1455,Z2374,Z3910⟩,⟨(R (R Z694 u16 16) u142 142),(R u39 Z1751 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4030⟩,⟨Z1046,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2992,Z4123⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1331 82) 90),(R u48 Z2236 48),Z3632⟩,⟨(R u15 Z530 15),Z1503,Z2511,Z3930⟩,⟨(R u80 (R Z824 u79 79) 80),(R u34 Z1811 34),Z2768,Z4049⟩,⟨Z1129,Z2064,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4155⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1381,(R Z2275 u112 112),Z3726⟩,⟨(R (R Z588 u16 16) u140 140),(R u90 Z1538 90),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3951⟩,⟨Z934,(R u39 Z1867 39),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4069⟩,⟨(R (R Z1181 u95 95) u119 119),Z2109,(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1187,Z2117,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1394,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3774⟩,⟨Z618,Z1617,Z2636,Z3958⟩,⟨Z940,(R Z1900 u103 103),Z2901,Z4076⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1231 u84 84) u86 86),Z2166,Z3445⟩,⟨(R u1 Z420 1),(R u90 Z1424 90),(R u48 Z2333 48),Z3895⟩,⟨Z650,(R u34 Z1721 34),Z2678,Z4015⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z4099⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R u111 Z2214 111),Z3547⟩,⟨(R u90 Z501 90),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2379 u112 112),Z3916⟩,⟨Z722,Z1770,(R (R Z2747 u119 119) u125 125),Z4035⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 (R u39 Z2019 39) 48),(R u90 Z3001 90),Z4130⟩⟩,⟨⟨Z247,Z1343,Z2252,Z3641⟩,⟨Z546,Z1514,(R (R Z2538 u81 81) u114 114),Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2782,Z4055⟩,⟨(R (R Z1150 u31 31) u151 151),Z2077,(R (R Z3118 u123 123) u128 128),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,(R u34 Z2128 34),Z3318⟩,⟨Z353,Z1402,(R u111 Z2303 111),Z3800⟩,⟨(R u15 Z622 15),Z1643,(R (R Z2645 u119 119) u123 123),Z3983⟩,⟨Z962,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z4082⟩⟩,⟨⟨(R u65 Z126 65),Z1248,Z2179,Z3491⟩,⟨(R u1 Z426 1),(R u90 Z1432 90),(R u48 Z2343 48),Z3901⟩,⟨Z654,(R u98 Z1731 98),(R (R Z2696 u84 84) u114 114),Z4020⟩,⟨Z1027,(R u39 Z1959 39),Z2965,Z4114⟩⟩,⟨⟨(R u1 Z212 1),(R u90 (R u82 Z1316 82) 90),Z2226,Z3561⟩,⟨(R u15 Z517 15),(R (R Z1495 u95 95) u125 125),(R u48 Z2446 48),Z3922⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R Z1794 u103 103),Z2753,Z4040⟩,⟨(R u18 Z1077 18),(R u48 Z2026 48),(R u90 Z3010 90),Z4143⟩⟩,⟨⟨Z300,(R (R Z1362 u31 31) u155 155),Z2259,Z3661⟩,⟨Z558,(R Z1526 u26 26),(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨(R u18 Z893 18),(R u98 Z1837 98),(R (R Z2804 u86 86) u114 114),Z4061⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2088,(R Z3123 u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1200,(R u98 Z2145 98),Z3325⟩,⟨(R u80 Z384 80),Z1412,(R u111 Z2313 111),Z3817⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1663 1) 34),Z2653,Z3995⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z1918 34),Z2921,Z4091⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u26 26),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3498⟩,⟨(R u65 Z446 65),Z1447,Z2361,Z3905⟩,⟨(R Z666 u79 79),(R u98 Z1739 98),Z2707,Z4026⟩,⟨Z1039,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R Z2989 u26 26),Z4120⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u82 Z1325 82) 90),Z2231,Z3587⟩,⟨(R u15 Z524 15),(R (R Z1499 u95 95) u125 125),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3926⟩,⟨(R u80 Z815 80),(R u34 Z1801 34),Z2761,Z4046⟩,⟨(R u18 Z1088 18),Z2053,Z3087,Z4151⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2271 u112 112),Z3703⟩,⟨Z565,(R u90 Z1532 90),Z2598,Z3947⟩,⟨Z922,(R u39 Z1854 39),Z2875,Z4065⟩,⟨(R (R Z1177 u95 95) u119 119),Z2097,Z3196,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1217,(R u98 Z2154 98),Z3359⟩,⟨Z402,(R Z1418 u26 26),Z2329,Z3849⟩,⟨(R u15 Z634 15),(R u98 (R u65 Z1689 65) 98),Z2665,Z4007⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4095⟩⟩,⟨⟨Z185,(R u90 Z1265 90),Z2200,Z3521⟩,⟨(R u65 Z452 65),Z1464,Z2375,Z3912⟩,⟨(R (R Z695 u16 16) u142 142),(R u39 Z1752 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4031⟩,⟨Z1063,Z2011,Z2994,Z4125⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1332 82) 90),(R u48 Z2240 48),Z3633⟩,⟨(R u15 Z531 15),Z1504,Z2512,Z3932⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u34 Z1813 34),Z2776,Z4050⟩,⟨Z1130,Z2065,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1389 u95 95) u123 123),Z2276,Z3745⟩,⟨(R (R Z590 u16 16) u140 140),(R u90 Z1539 90),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3953⟩,⟨Z935,(R u39 Z1868 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4071⟩,⟨Z1182,Z2112,(R (R (R Z3201 u61 61) u64 64) u190 190),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1189,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z329,Z1399,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3793⟩,⟨(R u15 Z619 15),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨Z941,(R Z1901 u103 103),(R (R Z2906 u119 119) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1234 u84 84) u86 86),Z2170,Z3449⟩,⟨(R u1 Z421 1),Z1426,Z2339,Z3896⟩,⟨Z651,(R u34 Z1724 34),Z2679,Z4017⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4100⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R Z2220 u123 123),Z3553⟩,⟨Z512,Z1478,(R Z2381 u112 112),Z3917⟩,⟨(R u15 Z735 15),Z1780,(R (R Z2748 u119 119) u125 125),Z4036⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 (R u39 Z2020 39) 48),Z3003,Z4131⟩⟩,⟨⟨Z275,Z1344,Z2253,Z3642⟩,⟨Z547,Z1515,(R (R Z2539 u81 81) u114 114),Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2787,Z4057⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2080,(R (R Z3119 u123 123) u128 128),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R u34 Z2131 34),Z3319⟩,⟨(R (R Z375 u16 16) u136 136),Z1403,(R u111 Z2304 111),Z3810⟩,⟨Z624,(R u80 Z1646 80),(R (R Z2646 u119 119) u123 123),Z3985⟩,⟨Z963,(R u34 Z1911 34),(R Z2911 u128 128),Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1251,Z2185,Z3493⟩,⟨(R u65 Z434 65),(R u90 Z1433 90),(R u48 Z2344 48),Z3902⟩,⟨Z663,(R u98 Z1732 98),(R (R Z2697 u84 84) u114 114),Z4021⟩,⟨Z1032,(R u39 Z1962 39),Z2966,Z4116⟩⟩,⟨⟨(R u1 Z213 1),(R u90 (R u82 Z1319 82) 90),(R u48 Z2228 48),Z3581⟩,⟨(R u15 Z518 15),(R (R Z1496 u95 95) u125 125),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3923⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1795 u103 103),Z2755,Z4042⟩,⟨(R u18 Z1081 18),(R u48 Z2028 48),Z3071,Z4145⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2265,Z3665⟩,⟨(R Z559 u79 79),(R u90 Z1527 90),(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨(R u18 Z896 18),(R u98 Z1839 98),(R (R Z2805 u86 86) u114 114),Z4062⟩,⟨Z1156,Z2089,Z3177,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1202,(R u98 Z2148 98),Z3327⟩,⟨(R u80 Z387 80),Z1413,(R u111 Z2315 111),Z3823⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1666 1) 34),Z2654,Z3997⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z1922 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4092⟩⟩,⟨⟨Z139,(R Z1260 u26 26),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3503⟩,⟨(R u65 Z447 65),Z1452,Z2363,Z3907⟩,⟨Z671,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4028⟩,⟨Z1043,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R Z2990 u26 26),Z4121⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1328 82) 90),Z2233,Z3602⟩,⟨(R u15 Z525 15),Z1500,Z2488,Z3927⟩,⟨(R u80 Z817 80),(R u34 Z1802 34),Z2762,Z4047⟩,⟨(R u18 Z1089 18),Z2056,Z3091,Z4153⟩⟩,⟨⟨(R u39 Z310 39),Z1370,(R Z2272 u112 112),Z3704⟩,⟨Z575,(R u90 Z1533 90),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3948⟩,⟨Z924,(R u39 Z1855 39),Z2878,Z4066⟩,⟨(R (R Z1179 u95 95) u119 119),Z2102,(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,(R u98 Z2157 98),Z3412⟩,⟨Z406,(R Z1420 u26 26),(R u48 Z2330 48),Z3854⟩,⟨Z637,(R u98 (R u65 Z1692 65) 98),Z2670,Z4009⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),Z2946,Z4096⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1267 90),(R u111 Z2203 111),Z3524⟩,⟨Z455,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2376 u112 112),Z3913⟩,⟨(R u80 Z701 80),(R u39 Z1763 39),Z2732,Z4032⟩,⟨Z1064,(R u48 (R u39 Z2013 39) 48),(R u90 Z2995 90),Z4127⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1334 82) 90),(R u48 Z2241 48),Z3635⟩,⟨Z536,Z1508,Z2513,Z3934⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u34 Z1814 34),Z2778,Z4051⟩,⟨Z1132,Z2067,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4157⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1390 u95 95) u123 123),Z2281,Z3756⟩,⟨(R u80 Z592 80),Z1542,Z2623,Z3955⟩,⟨Z936,Z1877,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4073⟩,⟨Z1184,Z2114,Z3220,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1190,(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨Z332,Z1400,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3794⟩,⟨(R u15 Z620 15),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z3960⟩,⟨Z960,Z1905,(R (R Z2907 u119 119) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2172,Z3488⟩,⟨(R u1 Z423 1),Z1427,(R u48 Z2341 48),Z3898⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2681,Z4018⟩,⟨Z1023,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z4101⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2223,Z3559⟩,⟨(R u15 Z513 15),Z1481,(R u127 (R u111 Z2420 111) 127),Z3918⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1792,(R (R Z2750 u119 119) u125 125),Z4037⟩,⟨(R (R Z1074 u81 81) u86 86),(R u39 Z2021 39),(R u90 Z3004 90),Z4132⟩⟩,⟨⟨Z277,Z1349,Z2257,Z3644⟩,⟨Z548,Z1516,(R u34 (R u18 Z2551 18) 34),Z3939⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2793,Z4059⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2083,(R (R Z3120 u123 123) u128 128),Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1197,(R u34 Z2132 34),Z3321⟩,⟨(R (R Z377 u16 16) u136 136),Z1404,(R u111 Z2306 111),Z3813⟩,⟨Z626,(R u80 Z1649 80),Z2647,Z3987⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z1916 34),Z2912,Z4084⟩⟩,⟨⟨(R u65 Z128 65),Z1254,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3495⟩,⟨(R u65 Z441 65),(R u90 Z1436 90),(R u48 Z2345 48),Z3903⟩,⟨Z664,(R u98 Z1735 98),(R (R Z2699 u84 84) u114 114),Z4023⟩,⟨Z1037,(R u39 Z1965 39),Z2968,Z4118⟩⟩,⟨⟨(R u65 Z221 65),(R u90 (R u82 Z1322 82) 90),(R u48 Z2229 48),Z3585⟩,⟨(R u15 Z519 15),(R (R Z1497 u95 95) u125 125),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3924⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1799,Z2756,Z4044⟩,⟨(R u18 Z1083 18),(R u48 Z2029 48),Z3085,Z4147⟩⟩,⟨⟨(R u39 Z307 39),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2269,Z3670⟩,⟨(R Z560 u79 79),Z1529,Z2594,Z3945⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1841 98),Z2859,Z4063⟩,⟨Z1158,Z2093,Z3194,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1205,(R u98 Z2151 98),Z3328⟩,⟨(R u80 Z388 80),Z1414,(R u111 Z2317 111),Z3847⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1668 1) 34),Z2655,Z4001⟩,⟨(R u18 Z971 18),(R u34 Z1923 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4093⟩⟩,⟨⟨(R Z165 u2 2),(R u90 Z1262 90),(R u111 Z2197 111),Z3505⟩,⟨(R u65 Z449 65),Z1453,Z2365,Z3908⟩,⟨Z681,Z1746,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4029⟩,⟨Z1044,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R Z2991 u26 26),Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1329 82) 90),(R u48 Z2235 48),Z3613⟩,⟨(R u15 Z529 15),Z1502,Z2499,Z3929⟩,⟨(R u80 Z820 80),(R u34 Z1810 34),Z2767,Z4048⟩,⟨(R u18 Z1094 18),(R (R Z2059 u103 103) u112 112),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4154⟩⟩,⟨⟨(R u15 Z314 15),Z1375,(R Z2274 u112 112),Z3706⟩,⟨(R (R Z586 u16 16) u140 140),Z1536,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3950⟩,⟨Z926,(R u39 Z1866 39),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4068⟩,⟨(R (R Z1180 u95 95) u119 119),Z2106,(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,(R u98 Z2160 98),Z3424⟩,⟨(R u1 Z411 1),(R u90 Z1421 90),(R u48 Z2331 48),Z3866⟩,⟨Z638,(R u98 (R u65 Z1694 65) 98),Z2671,Z4011⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),Z2947,Z4097⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1268 90),(R u111 Z2207 111),Z3545⟩,⟨(R (R Z484 u2 2) u26 26),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2377 u112 112),Z3914⟩,⟨(R u80 Z710 80),(R u39 Z1764 39),Z2733,Z4033⟩,⟨Z1065,(R u39 Z2014 39),Z2997,Z4128⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1337 90),(R u48 Z2242 48),Z3637⟩,⟨Z541,Z1509,Z2525,Z3935⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R Z1824 u164 164),Z2779,Z4052⟩,⟨Z1135,Z2070,Z3111,Z4158⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1392 u95 95) u123 123),Z2283,Z3765⟩,⟨(R u80 Z598 80),(R u90 Z1545 90),Z2624,Z3956⟩,⟨Z937,Z1886,Z2897,Z4074⟩,⟨Z1185,Z2115,(R (R Z3224 u125 125) u128 128),Z1185⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
