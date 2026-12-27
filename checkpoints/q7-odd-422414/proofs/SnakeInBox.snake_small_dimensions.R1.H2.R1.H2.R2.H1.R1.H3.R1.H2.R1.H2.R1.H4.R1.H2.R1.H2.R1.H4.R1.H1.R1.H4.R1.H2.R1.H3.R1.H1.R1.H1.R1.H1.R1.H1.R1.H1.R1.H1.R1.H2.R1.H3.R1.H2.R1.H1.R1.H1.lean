import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1107986125593821334) (lf 1925227) (lf 128656685744206)) (node (lf 7674638256168252850316) (lf 14228750536) (lf 16712130743) (lf 7674638256168252850316)) (node (lf 121506572230797) (lf 62128917192781) (lf 3326245) (lf 121506572230797)) (node (lf 1342104577746755594) (lf 1008925627771322520) (lf 3359103) (lf 1342104577746755594))) (node (node (lf 11208351879) (lf 16711688377) (lf 1639371844329504812) (lf 131957099724906)) (node (lf 10268876947) (lf 14564335817) (lf 136905641238713) (lf 10268876947)) (node (lf 2214830097) (lf 132506252353737) (lf 3375425) (lf 2214830097)) (node (lf 11812552846) (lf 1843297) (lf 131951059927056) (lf 11812552846))) (node (node (lf 9597722763) (lf 103366643761306) (lf 132507057856689) (lf 9597722763)) (node (lf 83573018345606) (lf 7315529805) (lf 8658034801) (lf 83573018345606)) (node (lf 106113677893777) (lf 7852499029) (lf 3244381) (lf 106113677893777)) (node (lf 12550856883) (lf 63229100089443) (lf 113260167282716) (lf 12550856883))) (node (node (lf 1140973575) (lf 11806492703664571351072) (lf 1108019665060905138) (lf 1140973575)) (node (lf 1946378251) (lf 122609573945547) (lf 3383707) (lf 1946378251)) (node (lf 1324114368224616454) (lf 6510288981) (lf 3457393) (lf 1324114368224616454)) (node (lf 2007229) (lf 1108013067185963174) (lf 113262180548666) (lf 2007229)))) (node (node (node (lf 9799024774) (lf 66524816023607) (lf 1630361895557480490) (lf 1884262)) (node (lf 3422773267) (lf 127007486189767) (lf 1117028513516142774) (lf 3422773267)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 3162411) (lf 8117288054694580748428)) (node (lf 15771984011) (lf 53332555702301) (lf 3473791) (lf 15771984011))) (node (node (lf 13356032135) (lf 33539064487979) (lf 16175177933) (lf 13356032135)) (node (lf 1677910023) (lf 14564270217) (lf 1121530463204868280) (lf 1677910023)) (node (lf 4362346521) (lf 1728595) (lf 3547567) (lf 4362346521)) (node (lf 62126769446957) (lf 123710025212121) (lf 102264782405656) (lf 62126769446957))) (node (node (lf 11476787339) (lf 35738222026781) (lf 132506990739632) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 15906480331) (lf 8657969217) (lf 84628054252200188107210772)) (node (lf 123705863905425) (lf 14295916693) (lf 3490145) (lf 123705863905425)) (node (lf 16308986035) (lf 16242262243) (lf 128653330300956) (lf 16308986035))) (node (node (lf 9961593089371192508422) (lf 106115557105825) (lf 66528306159701) (lf 9961593089371192508422)) (node (lf 10404224881745549475850) (lf 122609439694991) (lf 3391773) (lf 10404224881745549475850)) (node (lf 127005875298439) (lf 6510288921) (lf 3424627) (lf 127005875298439)) (node (lf 31339772796967) (lf 1908841) (lf 131953878499386) (lf 31339772796967)))) (node (node (node (lf 2617368583) (lf 66524816023577) (lf 129207851638955) (lf 2031736)) (node (lf 10403111059) (lf 113263121064070) (lf 13872528070710125199416) (lf 10403111059)) (node (lf 2214813711) (lf 123709085573321) (lf 3359031) (lf 2214813711)) (node (lf 4094042157) (lf 15101305037) (lf 85771570872336) (lf 4094042157))) (node (node (lf 109961364447366) (lf 1414163272302936090) (lf 62129722499121) (lf 109961364447366)) (node (lf 3691175955) (lf 1486246156249423882) (lf 16376496316) (lf 3691175955)) (node (lf 6510092321) (lf 133604958691475) (lf 3342661) (lf 6510092321)) (node (lf 11216124826914660876304) (lf 123709890961617) (lf 123155503644696) (lf 11216124826914660876304))) (node (node (lf 13624500363) (lf 12685107357) (lf 64329148424243) (lf 13624500363)) (node (lf 119307817394327) (lf 15906611405) (lf 3227907) (lf 119307817394327)) (node (lf 1008894837687255184) (lf 14832803989) (lf 3457383) (lf 1008894837687255184)) (node (lf 1515699) (lf 1612345848116068390) (lf 105565330604086) (lf 1515699))) (node (node (lf 13892722831) (lf 106115490054304) (lf 16712114419) (lf 13892722831)) (node (lf 102265051635858) (lf 999913480378695822) (lf 3473695) (lf 102265051635858)) (node (lf 7046766631) (lf 66526963769417) (lf 3342709) (lf 7046766631)) (node (lf 1396146674501730326) (lf 66527500754985) (lf 123158187999296) (lf 1396146674501730326)))) (node (node (node (lf 9597689991) (lf 106115288719513) (lf 1941613) (lf 136354475212896)) (node (lf 14161240211) (lf 7047028807) (lf 136905775554777) (lf 14161240211)) (node (lf 157232310435854) (lf 123709085573265) (lf 3359035) (lf 157232310435854)) (node (lf 11879669903) (lf 14832738461) (lf 113259361976336) (lf 11879669903))) (node (node (lf 2885804043) (lf 102816351084699) (lf 13577312604388730732592) (lf 2885804043)) (node (lf 450583) (lf 128656552321162) (lf 134156258083004) (lf 450583)) (node (lf 53330676293657) (lf 5973385299) (lf 3342675) (lf 53330676293657)) (node (lf 131954281685136) (lf 1013431976714764448) (lf 136349643374616) (lf 131954281685136))) (node (node (lf 112159850864778) (lf 12953559197) (lf 135806129692899) (lf 112159850864778)) (node (lf 7969822186296669536392) (lf 1504246261309063238) (lf 3449251) (lf 7969822186296669536392)) (node (lf 1368103) (lf 188022394601494) (lf 3244397) (lf 1368103)) (node (lf 1548473) (lf 135805190037671) (lf 126456051843126) (lf 1548473))) (node (node (lf 114910844559497) (lf 178126521466952) (lf 2040053) (lf 114910844559497)) (node (lf 85837127537679366701088780) (lf 53331750412361) (lf 3195173) (lf 85837127537679366701088780)) (node (lf 7046897705) (lf 136904298930377) (lf 3449251) (lf 7046897705)) (node (lf 828762948696850582) (lf 136905372803273) (lf 136352327729216) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 1630362445917470794) (lf 131955220676686)) (node (lf 7674638256168252850312) (lf 1630279) (lf 16577880295) (lf 7674638256168252850312)) (node (lf 121506840682645) (lf 62127843418129) (lf 3162407) (lf 121506840682645)) (node (lf 1342130966025822218) (lf 1117012018828214424) (lf 3383707) (lf 1342130966025822218))) (node (node (lf 13355835527) (lf 16711622809) (lf 16175177963) (lf 136355146301546)) (node (lf 10537345173) (lf 15638077641) (lf 1121531563521933528) (lf 10537345173)) (node (lf 4362346525) (lf 123709085524113) (lf 3440961) (lf 4362346525)) (node (lf 11812520078) (lf 12987084341976316444704) (lf 136349106503696) (lf 11812520078))) (node (node (lf 10403029131) (lf 102816283967642) (lf 132507057660081) (lf 10403029131)) (node (lf 100065759912082) (lf 7315628109) (lf 8658034785) (lf 100065759912082)) (node (lf 123705863938193) (lf 14564368595) (lf 3342685) (lf 123705863938193)) (node (lf 12282388627) (lf 133606435250403) (lf 1277980) (lf 12282388627))) (node (node (lf 5301739535) (lf 11806492703664571285536) (lf 1099011914909499570) (lf 5301739535)) (node (lf 3959660571) (lf 114912858300559) (lf 3244303) (lf 3959660571)) (node (lf 12282290311) (lf 8120901717) (lf 3482023) (lf 12282290311)) (node (lf 2007189) (lf 1044962122311188646) (lf 1523770) (lf 2007189)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 130307900334283) (lf 1917034)) (node (lf 5570256915) (lf 113812943986823) (lf 2039929) (lf 5570256915)) (node (lf 8117414157133615939732) (lf 123709085573325) (lf 3244331) (lf 8117414157133615939732)) (node (lf 128655344099466) (lf 1567303803253391388) (lf 3506559) (lf 128655344099466))) (node (node (lf 84122371432583) (lf 33539064487963) (lf 131957302051020) (lf 84122371432583)) (node (lf 3691192343) (lf 1663051) (lf 16443613405) (lf 3691192343)) (node (lf 6509830169) (lf 7718215763) (lf 3178821) (lf 6509830169)) (node (lf 35737416572945) (lf 123710025212113) (lf 105563317338136) (lf 35737416572945))) (node (node (lf 13624270987) (lf 35738221912093) (lf 132506990543024) (lf 13624270987)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 8657838145) (lf 84628054252200188107210760)) (node (lf 123708011454617) (lf 14832836821) (lf 3514795) (lf 123708011454617)) (node (lf 102816619585683) (lf 1892455) (lf 131951865233436) (lf 102816619585683))) (node (node (lf 9731956875) (lf 106115288670369) (lf 204517015437396) (lf 9731956875)) (node (lf 102814874558611) (lf 999913480378728646) (lf 3359007) (lf 102814874558611)) (node (lf 126456052375686) (lf 8120901705) (lf 3178869) (lf 126456052375686)) (node (lf 31339772796951) (lf 66528037642343) (lf 136351925076026) (lf 31339772796951)))) (node (node (node (lf 4764852231) (lf 12953526455) (lf 129758144512202) (lf 126458870415456)) (node (lf 12013723795) (lf 126457260597382) (lf 13872528070710125068344) (lf 12013723795)) (node (lf 1812127759) (lf 132505178595529) (lf 3424567) (lf 1812127759)) (node (lf 7315267629) (lf 123709890863261) (lf 100065222246416) (lf 7315267629))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 62129454063665) (lf 1138699)) (node (lf 188435) (lf 129206509478091) (lf 16376365244) (lf 188435)) (node (lf 53328528777241) (lf 16242082003) (lf 3342667) (lf 53328528777241)) (node (lf 12953460881) (lf 123709890961569) (lf 126454038577176) (lf 12953460881))) (node (node (lf 7453250302387237781643) (lf 1548475) (lf 1666395641519816786) (lf 7453250302387237781643)) (node (lf 119309428007061) (lf 15906480269) (lf 3293443) (lf 119309428007061)) (node (lf 1008911880453062800) (lf 5973270551) (lf 3342697) (lf 1008911880453062800)) (node (lf 1548467) (lf 1612345298024710182) (lf 113261912113206) (lf 1548467))) (node (node (lf 13892706443) (lf 106115489988768) (lf 16443662549) (lf 13892706443)) (node (lf 102265051635850) (lf 999912930287337614) (lf 3490079) (lf 102265051635850)) (node (lf 3825606697) (lf 136904298930389) (lf 3252619) (lf 3825606697)) (node (lf 1396146124410372118) (lf 13282196226605859799080) (lf 126456722931776) (lf 1396146124410372118)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 62129722712141) (lf 128658296356966)) (node (lf 14161436819) (lf 14027399367) (lf 136905775456473) (lf 14161436819)) (node (lf 157231907782670) (lf 132505178595473) (lf 3391803) (lf 157231907782670)) (node (lf 11879637135) (lf 1008927826794610844) (lf 1179664) (lf 11879637135))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 13577380161132188794928) (lf 5033287691)) (node (lf 3691175943) (lf 6241755211) (lf 3129472) (lf 3691175943)) (node (lf 88521223381137) (lf 6241820755) (lf 3359063) (lf 88521223381137)) (node (lf 1466419) (lf 1013431976714698912) (lf 100066027552796) (lf 1466419))) (node (node (lf 112160656171146) (lf 1548445) (lf 135805995344051) (lf 112160656171146)) (node (lf 7969822190145161560200) (lf 1504246261309063182) (lf 3482023) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 188022394503190) (lf 3342701) (lf 56628540153895)) (node (lf 1515669) (lf 127008828350631) (lf 131953610063926) (lf 1515669))) (node (node (lf 114910844690577) (lf 1679561) (lf 2007253) (lf 114910844690577)) (node (lf 103914654638235) (lf 62128917192783) (lf 3227941) (lf 103914654638235)) (node (lf 1400875) (lf 123709622395033) (lf 3187075) (lf 1400875)) (node (lf 1107986675685277862) (lf 131957033582792) (lf 1687630) (lf 1107986675685277862))))) (node (node (node (node (lf 1204359) (lf 35737953558569) (lf 1630362445917470762) (lf 136353267253326)) (node (lf 7674638256168252833928) (lf 5302198343) (lf 16577880247) (lf 7674638256168252833928)) (node (lf 103914654638221) (lf 62128917192777) (lf 3211559) (lf 103914654638221)) (node (lf 12550758539) (lf 1810525) (lf 3408255) (lf 12550758539))) (node (node (lf 11208417415) (lf 136902151184537) (lf 132507057873101) (lf 136355548954736)) (node (lf 1237015) (lf 14027399305) (lf 1121531563521933496) (lf 1237015)) (node (lf 6509830173) (lf 132506252353681) (lf 3506497) (lf 6509830173)) (node (lf 11409866894) (lf 12987084341976316379168) (lf 85772107743256) (lf 11409866894))) (node (node (lf 11476770955) (lf 1548349) (lf 132506789224625) (lf 11476770955)) (node (lf 100065759912070) (lf 14027432139) (lf 8658034753) (lf 100065759912070)) (node (lf 123708011454621) (lf 14832804051) (lf 3318163) (lf 123708011454621)) (node (lf 16308953267) (lf 15705358563) (lf 123155772080156) (lf 16308953267))) (node (node (lf 5301723147) (lf 11806492703664302850080) (lf 1108019114164240562) (lf 5301723147)) (node (lf 3959644179) (lf 122609573945543) (lf 3490073) (lf 3959644179)) (node (lf 15503646887) (lf 6510288969) (lf 3506545) (lf 15503646887)) (node (lf 1098981675520901268) (lf 1108013067185733798) (lf 123157785346106) (lf 1098981675520901268)))) (node (node (node (lf 1006706695) (lf 66524279136281) (lf 130307900334251) (lf 1966192)) (node (lf 10134659219) (lf 127007083520135) (lf 66527500640313) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 132505178595533) (lf 3309867) (lf 8117414155484147122316)) (node (lf 3288703019) (lf 15101305045) (lf 3539327) (lf 3288703019))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 1974385) (lf 110511187435657)) (node (lf 204823) (lf 58829174317131) (lf 15906611389) (lf 204823)) (node (lf 4362346513) (lf 7718199315) (lf 3227973) (lf 4362346513)) (node (lf 62126769446953) (lf 123710025212065) (lf 113259898847256) (lf 62126769446953))) (node (node (lf 11476885643) (lf 12953559227) (lf 132506722107568) (lf 11476885643)) (node (lf 88520954929301) (lf 15906513101) (lf 3162371) (lf 88520954929301)) (node (lf 123708011454609) (lf 16443449557) (lf 3539297) (lf 123708011454609)) (node (lf 133603213631667) (lf 1612345848116297798) (lf 136349911810076) (lf 133603213631667))) (node (node (lf 9731956871) (lf 869298094524989600) (lf 204517216788564) (lf 9731956871)) (node (lf 102814874558603) (lf 936862535504150670) (lf 3408159) (lf 102814874558603)) (node (lf 3288670247) (lf 8120901657) (lf 3277173) (lf 3288670247)) (node (lf 1396146674501828646) (lf 62129454243913) (lf 113262583201856) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 12416639129) (lf 129758144512170) (lf 128657893703776)) (node (lf 14161207443) (lf 1646665) (lf 13872528070709319761976) (lf 14161207443)) (node (lf 157232310468630) (lf 114912858284177) (lf 3506487) (lf 157232310468630)) (node (lf 7315365933) (lf 15101304989) (lf 102264245534736) (lf 7315365933))) (node (node (lf 2885787659) (lf 103916399648939) (lf 13577380161132188991568) (lf 2885787659)) (node (lf 3691175943) (lf 129206509461643) (lf 15839494332) (lf 3691175943)) (node (lf 53330676293661) (lf 14228807826) (lf 3457359) (lf 53330676293661)) (node (lf 16174817457) (lf 123709890896033) (lf 128653061865496) (lf 16174817457))) (node (node (lf 86321394720907) (lf 12953559197) (lf 1666395641519816754) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 1695823) (lf 3326211) (lf 6789122479188201341064)) (node (lf 1008911880453030032) (lf 5570617367) (lf 3391851) (lf 1008911880453030032)) (node (lf 1466517) (lf 135805324288167) (lf 1490998) (lf 1466517))) (node (node (lf 13892706439) (lf 106115221553312) (lf 2007283) (lf 13892706439)) (node (lf 102264984453258) (lf 1712209) (lf 3522847) (lf 102264984453258)) (node (lf 3288670217) (lf 123709622493337) (lf 3375481) (lf 3288670217)) (node (lf 135802102669479) (lf 136905372803303) (lf 128655746220096) (lf 135802102669479)))) (node (node (node (lf 13355786375) (lf 136901614297241) (lf 62129722466349) (lf 131956831289446)) (node (lf 7748434236364146507923) (lf 14564270279) (lf 136905775456441) (lf 7748434236364146507923)) (node (lf 1318945) (lf 132506252353741) (lf 3522875) (lf 1318945)) (node (lf 11476983951) (lf 15101321423) (lf 123154966773776) (lf 11476983951))) (node (node (lf 2885902347) (lf 103366643826858) (lf 13577380161131920359472) (lf 2885902347)) (node (lf 100615582834835) (lf 7315497035) (lf 2023647) (lf 100615582834835)) (node (lf 106113677893785) (lf 7852433491) (lf 3424599) (lf 106113677893785)) (node (lf 63225878470707) (lf 1013431976446263456) (lf 102265050841116) (lf 63225878470707))) (node (node (lf 1171471) (lf 1581121) (lf 1108019665061036242) (lf 1171471)) (node (lf 1269787) (lf 1504246261309030414) (lf 3514795) (lf 1269787)) (node (lf 56628540137479) (lf 188021991850006) (lf 3285391) (lf 56628540137479)) (node (lf 2007225) (lf 135805189808295) (lf 136351656640566) (lf 2007225))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 16712130803) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 53331750412305) (lf 3260709) (lf 121506840682651)) (node (lf 58827831877675) (lf 136904298930329) (lf 3219847) (lf 58827831877675)) (node (lf 1107986675685277846) (lf 136355080093896) (lf 123159127523406) (lf 1107986675685277846))))) (node (node (node (node (lf 1204363) (lf 35737953558553) (lf 1630362445917274154) (lf 1835104)) (node (lf 1812111379) (lf 6912860231) (lf 16577781943) (lf 1812111379)) (node (lf 6936696433977169445004) (lf 53331750363153) (lf 3309863) (lf 6936696433977169445004)) (node (lf 15772115115) (lf 53332555767837) (lf 3441023) (lf 15772115115))) (node (node (lf 13355901063) (lf 1531963) (lf 15906726093) (lf 13355901063)) (node (lf 1677910035) (lf 15638143177) (lf 1121531563521802424) (lf 1677910035)) (node (lf 2214797329) (lf 8855446076609772716176) (lf 3522881) (lf 2214797329)) (node (lf 1450033) (lf 12987084341976047943712) (lf 100065759117336) (lf 1450033))) (node (node (lf 10403045515) (lf 35738222026797) (lf 132506990739664) (lf 10403045515)) (node (lf 100065692762246) (lf 14832738507) (lf 8657969249) (lf 100065692762246)) (node (lf 106113677861009) (lf 16443416787) (lf 3375457) (lf 106113677861009)) (node (lf 12550824083) (lf 16242229475) (lf 126454307012636) (lf 12550824083))) (node (node (lf 5301723143) (lf 106115557171377) (lf 2007157) (lf 5301723143)) (node (lf 3959644171) (lf 113813078204559) (lf 3244315) (lf 3959644171)) (node (lf 15503515783) (lf 8120967257) (lf 3391859) (lf 15503515783)) (node (lf 1499191) (lf 1108012517094375590) (lf 126456320278586) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 66524816023593) (lf 130307900137643) (lf 1982578)) (node (lf 10403094675) (lf 127007486173319) (lf 13872528070710125199448) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 114912858316945) (lf 3211569) (lf 8117414157133615890572)) (node (lf 4094009387) (lf 123709890928797) (lf 83572547584016) (lf 4094009387))) (node (node (lf 109960827576454) (lf 1414163272303001626) (lf 62129722695729) (lf 109960827576454)) (node (lf 3691192343) (lf 58829174300683) (lf 16376496348) (lf 3691192343)) (node (lf 6509830161) (lf 1522279351851835410) (lf 3293509) (lf 6509830161)) (node (lf 62126769446929) (lf 123710025179297) (lf 1245208) (lf 62126769446929))) (node (node (lf 13624369291) (lf 12953559227) (lf 1990771) (lf 13624369291)) (node (lf 101715631349911) (lf 14027432077) (lf 3187075) (lf 101715631349911)) (node (lf 864779649611399312) (lf 16443482325) (lf 3424615) (lf 864779649611399312)) (node (lf 133603213598867) (lf 1612345848116297766) (lf 102266795671606) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 106115490054320) (lf 16712114419) (lf 113809185431687)) (node (lf 85772310036618) (lf 999913480378728590) (lf 3440927) (lf 85772310036618)) (node (lf 3825541159) (lf 66526963769429) (lf 3309941) (lf 3825541159)) (node (lf 1396146674501828630) (lf 66527500755017) (lf 1572928) (lf 1396146674501828630)))) (node (node (node (lf 4765048839) (lf 16711622839) (lf 129207784521898) (lf 131956428636256)) (node (lf 12013756563) (lf 5436416071) (lf 136905775554793) (lf 12013756563)) (node (lf 157232310468622) (lf 132506252353743) (lf 3522871) (lf 157232310468622)) (node (lf 11879669927) (lf 14832803997) (lf 105562780467216) (lf 11879669927))) (node (node (lf 1812062219) (lf 103916399583387) (lf 13577380161132188991536) (lf 1812062219)) (node (lf 188423) (lf 113263389532298) (lf 134156258083004) (lf 188423)) (node (lf 53328528744465) (lf 16242073746) (lf 3490127) (lf 53328528744465)) (node (lf 16174686353) (lf 1013431976714764496) (lf 131951596797976) (lf 16174686353))) (node (node (lf 112710479126669) (lf 1581245) (lf 1666395090623021106) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 44535523106831) (lf 3350935) (lf 7969822190145161576596)) (node (lf 19596148776) (lf 188022394601542) (lf 3457387) (lf 19596148776)) (node (lf 2007219) (lf 128108608413863) (lf 123157516910646) (lf 2007219))) (node (node (lf 1187857) (lf 869298094524989600) (lf 16712114389) (lf 1187857)) (node (lf 1286173) (lf 53331750412365) (lf 3178789) (lf 1286173)) (node (lf 7046832169) (lf 136903762026649) (lf 3424633) (lf 7046832169)) (node (lf 100617327796375) (lf 132506789404873) (lf 131954281152576) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 12953526425) (lf 1639370194860736556) (lf 136354877866086)) (node (lf 46731190542357) (lf 15638012103) (lf 136905641238745) (lf 46731190542357)) (node (lf 2214830105) (lf 123709085556881) (lf 3350935) (lf 2214830105)) (node (lf 11812552870) (lf 15034212558) (lf 126453501706256) (lf 11812552870))) (node (node (lf 5033385995) (lf 103366643826842) (lf 132507057856721) (lf 5033385995)) (node (lf 100615582834823) (lf 6241787981) (lf 2015454) (lf 100615582834823)) (node (lf 123705863938201) (lf 6241853525) (lf 3490135) (lf 123705863938201)) (node (lf 63225878437907) (lf 1013430876934635680) (lf 105563585773596) (lf 63225878437907))) (node (node (lf 1140973579) (lf 35738222010417) (lf 1108019665061036210) (lf 1140973579)) (node (lf 1946378259) (lf 1504245711217672206) (lf 3547567) (lf 1946378259)) (node (lf 1324087979945549830) (lf 1777753) (lf 3375473) (lf 1324087979945549830)) (node (lf 1548437) (lf 1108013067185963206) (lf 105565599039546) (lf 1548437))) (node (node (lf 7674638247921714299016) (lf 1745101) (lf 16712130791) (lf 7674638247921714299016)) (node (lf 103914386186389) (lf 62127843434513) (lf 3309861) (lf 103914386186389)) (node (lf 58827831861259) (lf 136903761928345) (lf 3416479) (lf 58827831861259)) (node (lf 1107986675685179542) (lf 136355549880520) (lf 126457662455886) (lf 1107986675685179542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa02313c2fb05b1 0xa6c17746298542 0x160c275462b85e6 0x1862316c52109d7) (w 0x1482317c61307d6 0x137c29346318b06 0x15de2bc85768a4f 0x4c41d345238a46)) (q (w 0x18d61f5848e8c67 0x12ea31bc4eb0a8d 0x1602270c4e10b02 0x18ee2a386398b06) (w 0x18fe1d3863d8976 0x13fa28cc5830a31 0x9e40ab852f0a8a 0x154626d85508c83))) (q (q (w 0x18e42ba464387a6 0x191631a84bb0c73 0xa02323c20303f9 0x13d2187c30f062a) (w 0x15cc2ac431589be 0x55c20f84fb0ab3 0x107c2ac852c8c93 0x61c0d2441f84f2)) (q (w 0x2fc0b181fe8ab3 0x7360e6823c8c97 0x1632326c58b0975 0x13d4327c4bb09be) (w 0x194612485ca89eb 0x170a329c28305e1 0x167232ac2610492 0x18fa32bc131025a)))) (q (q (q (w 0x123421e465986ce 0x151c2af8265074e 0xc64178465b8a42 0x197e10481ec8cbb) (w 0x198614f83d707f9 0x198e09580ab0231 0x199609e813f0be1 0x104a333c423088d)) (q (w 0x152c2a446698846 0x14d2292c5250cd7 0xc841de466d8ac6 0x14de2a585368cdf) (w 0xe9226cc4d90a25 0x15fc28d45138c6e 0x17ba31bc4ed0a37 0xa02338c6070996))) (q (q (w 0xef41c8838d0622 0x161c25d46738772 0xe4418583ba8b0f 0x19cc1bd83750502) (w 0x193c28b4675873a 0xe441c682808c9f 0x19e633a85fa8cef 0x3c6079800701e1)) (q (w 0x1442079c30b0501 0x137428a45118b06 0x14f62bc853c8a2b 0x160c29d467b89de) (w 0x160e26c84ee8a77 0x6f4279851503e5 0x19fe0b282008cfb 0x1a062eb83670bb9))))) (q (q (q (q (w 0x13ca341c53b0a8d 0x14ac13c44dd89ba 0x55c26b850089e7 0x140624284be89af) (w 0x8fa342c46f094d 0x13411e4687849e 0x14941314689847e 0x1a2e0da826e8a4b)) (q (w 0x12fa346c46f08bd 0x11bc251468f873a 0x130426386188d23 0x5940e981fa8d27) (w 0x1a5e0b281a48d2b 0x12ec13186310b01 0x179c12485c68b03 0xf461f583d08c63))) (q (q (w 0x112c22482a307f9 0x162e2a5858a8d33 0x189234dc4f50231 0x1a4e34986170986) (w 0x1a7612681c10479 0x1a7e15082a70899 0xc9a26dc4db0ac1 0x15a2350c27d04fe)) (q (w 0xb1415c45698af2 0xbc2351c2f105e6 0x76411f46a585ea 0x15ec26646a783a2) (w 0x55c00084f70d53 0x159e2bf85668d57 0xba07fc0ff01a9 0x133400042a98552)))) (q (q (q (w 0xa6c14944cd899e 0x1ab601382f0899f 0x133e17984cf05dd 0x16e2357c18b0349) (w 0xa02358c2070412 0x137c28e46b38626 0x134027841689bf 0x1ad621184148a3b)) (q (w 0x6ec0de86870bc5 0x1ade0c381a08d0f 0x1ae623382450965 0xf1a35dc423095d) (w 0xf1a35ec47f08fa 0x155a35fc485090e 0x78425745578ac6 0x940b546c1896a))) (q (q (w 0x6f411746c3834a 0x15562bf85548d8b 0x10aa363c31305e1 0xc5c1db46c98886) (w 0x1b3612784b28d97 0x10ea367c4770965 0x8342fc46d1834e 0xa2614483de8da7)) (q (w 0xa022a7c5790a9d 0xff422345798696 0x1b561a6828087fb 0x124a36bc3790501) (w 0xf042fa46d986da 0x6240d246db8be6 0x3ce18880f28dbb 0xc4613a81d904e5)))))) (q (q (q (q (q (w 0x9e400086a90a55 0x1aa619082808a57 0xe0c1de82cb0771 0xee236fc27b04fe) (w 0x12ba370c3bb0542 0x14941d146e3869a 0x1b9618483a68a4b 0x11722b2c54b0ac9)) (q (w 0x11f434246e7869e 0x1bae05681148dd3 0x124a376c1c303f9 0xe8a377c4bb0c72) (w 0x18dc118463d8c7a 0xfa4233848e8c6f 0x1bce1fa844c8de3 0x1bd61ad8683074d))) (q (q (w 0x158c2c4c5890975 0x1bde23f84a48ac7 0x1be61bd83750501 0x12540d383e90899) (w 0x1b5a37dc21104ca 0xc7435446d786e6 0x75c0f0823c8d53 0x1bfe07181148dfb)) (q (w 0x1c062c781210b49 0x1c0e15984270825 0x10d22a4c5650a91 0x7ba1f6c3ed060a) (w 0x145429f45658c9e 0xb7c2b185348a2b 0x14d627a811485bf 0x160e08a858303dd)))) (q (q (q (w 0xe9a327c0630d35 0x161425d470585f2 0x1c1e02e869a8b0b 0xd6c25d858b0a7d) (w 0x9e2384c2870b17 0x2e42c545318a62 0x1c360a586748e17 0x128a387c47d097d)) (q (w 0x158c2b04711887e 0x14fe2a5853e8ac3 0x16322b1c1490779 0x12ec119871389be) (w 0x145e29485168e2b 0xbaa294c1390c79 0x9c2011c2ef0046 0x8c14947178296))) (q (q (w 0xa4c176402385d6 0x1c6e05c81148e33 0xd6238ec3eb0799 0x2540fe471f8a7a) (w 0x14b629682788e43 0xa42391c0b903dd 0xf7e1ef83e10052 0x128a392c28f07cd)) (q (w 0x714230472787ea 0x14bc13c472988e2 0x12ec31c849484f3 0x107e0c9841e8a5f) (w 0xf341e9817107e5 0x18e638984ba82e3 0x10542098051056d 0x18e631c822e8e27))))) (q (q (q (q (w 0x18ee25d863b0749 0x1b2a313c2870c4d 0x120c25f46cb873a 0x1cb603181168e57) (w 0x1cbe0fe802503f5 0x18d2393c47f0e4d 0x132c31946358982 0x19ce1ce86728c67)) (q (w 0x1a52372c4c70dc9 0x132c292426784ce 0x196e262865a8a4b 0x2269c4d30001) (w 0x134400044d589aa 0x134627b81568003 0x55a27bc4f902ad 0x13f40ab44f989f6))) (q (q (w 0x55e27f815689f7 0x13a225dc58d0975 0x152c27244e98afe 0x13f62bd850289cb) (w 0x13da27fc57b0a11 0x15cc00044f78afa 0x13e62b984f88003 0x13ea281c5730a59)) (q (w 0x151426944fb8aba 0x9e62a2827889a7 0x1b2226ac51f09a9 0x121c1334509859a) (w 0xdac1b1827884cf 0x14b612482608a3f 0x151619a809b08bd 0xfbe1f783f10c81)))) (q (q (q (w 0x10ea2a5c4e10a41 0xd14373455d8ac2 0x117c1a384648ac3 0x15ee0e884a68ae7) (w 0xbc4175804b0571 0x15fe056864e8afb 0xeea2c6c16903fd 0x193e1c9831f0286)) (q (w 0x98a34ac54b04c9 0x148c24a46c98a42 0x111c0d383e904ca 0x135429c45238896) (w 0x1b9e10686ee8a73 0x1c7a323c1bb0c8d 0x12d238fc4ef06da 0x13d43754731849e))) (q (q (w 0xfd421484468e67 0x1cde10182708e6b 0x98239cc47f097d 0xa4c178473b8a96) (w 0xae4025c04b0006 0x1b4239fc0230e7b 0x2b438f46d18832 0x1d0601080088e3f)) (q (w 0x1c4a3a1c53f06b1 0x121c25f47458846 0x1d2603181188e8f 0x194e1ad805d0ca5) (w 0x1d2e23b842b095d 0x104a3a6c1e10969 0xb2c1fe474f858e 0xe5c1cc82808ea3))))))) (q (q (q (q (q (q (w 0x1d4e26b855a8733 0x111a371c34b0dc5 0x112214dc29f0536 0x1602224c44b0546) (w 0x11ac2474755834e 0xafc15d82d888d7 0x1d5e0a08272891f 0x140e28185410715)) (q (w 0xb7416c803b0561 0x10f4161841e8563 0x100a16cc3eb086a 0x111a201c2c30576) (w 0xa7c1f0441f8956 0x93c120429f87ce 0x90c0e982408a83 0x144e28981148eb3))) (q (q (w 0x1d6e15082a70ccd 0xeea3aec0ed0481 0xa1c1ab475f8d52 0x9c40ef80da86af) (w 0x1d8e21486c08ec3 0x1ae637786b904c1 0x13e627c850b0305 0x7fa285c429095d)) (q (w 0xd723b2c20103a2 0x104a3b3c32d0166 0xb2c3144425884a 0x85c25246298696) (w 0x94c259476988f2 0x14ca3b6c4790ed7 0xac4032806709aa 0xac6143876705ba)))) (q (q (q (w 0x13fe26884ff0301 0x114e2c3856908a5 0x1342299c217094d 0x11c4299476f848e) (w 0x1064258453388fa 0x1dce05581148ee3 0x11722c6c0bf0b19 0x13dc28745458a8a)) (q (w 0x1d2c14041b18362 0x9c00e80d88a1f 0x152421d401d8526 0xa0421386c081b3) (w 0x1dd602482ee8e97 0xe6a159c2b30849 0x6b426b442584fa 0x56c1e747778352))) (q (q (w 0x93c11e477987e2 0x1df605c81188ef7 0x15e20a0c14104e1 0x2ec0b04579858e) (w 0x1aca05dc1ef03da 0x1b8c140430d861a 0x9da359c4230eb6 0xfdc1444277848a)) (q (w 0x15be13c856e8513 0xf920bfc17f0811 0x1c6a371c169051e 0xb34140477f89ea) (w 0x125421982648f03 0x19ac2bb8521074e 0x10ce326858709c2 0xc2437285490879))))) (q (q (q (q (w 0x15260568118892b 0x15f23a5c6770e95 0x1d6e13d829d0eb6 0x12ca3c1c479094d) (w 0x11d4259478588f2 0x1e2623a84b08f0f 0x111a3c5c4df0461 0x12ba3c6c28105a2)) (q (w 0x127e2148447093e 0x12fa3c7c30b0dad 0x25400447918902 0x8442ee4793804a) (w 0x1e5e0c382428f2b 0x6823ccc1b30345 0x39c26a479b82f6 0xe3c140479d81ca))) (q (q (w 0x924364479f8726 0xd0c22e46c989c2 0x1b40d147a1869a 0x14e0c480528f47) (w 0x9023d2c1b70341 0x11140d147a7830e 0x1cc17947a987aa 0x1eb61a183348f57)) (q (w 0x18ca3d7c16b0349 0x96c25946338d06 0x1ec60db81a28d07 0x1ece1e284630911) (w 0xada3dac1c90479 0x1ede20b84150592 0xeea235c56f08d5 0x87c138456f8632)))) (q (q (q (w 0x8fa3ddc2550f73 0xf740b547bd839e 0x90404b823c87bb 0x24e04980088f7f) (w 0x7fa3e0c1850eb1 0x6f40f647c382ca 0x1f160eb84b083db 0x3ca363c28b0d8d)) (q (w 0xa4a3e3c3bd071e 0xf0422a429d853a 0x1f2e1fc84468f93 0x1e843e6c46f0a89) (w 0x11bc22f857b08fa 0xb2420b457b88fa 0x4bc2cb47cf882a 0x38c2e547d18be2))) (q (q (w 0x195c3e847d38bd2 0x604269850c8caf 0x67c02387408303 0x61400447418342) (w 0x9043df87408fa3 0xa4614f82908fab 0xcd23ebc1d90479 0x7443eb47d9868a)) (q (w 0xbf418486028faf 0x1f760b181a48fb7 0x43a3efc6a90899 0xb3e1c983bb059e) (w 0x10aa3f0c24d04e1 0x12c40c382d185a2 0x7743eb87e38966 0x1ede0c387b68fcb)))))) (q (q (q (q (q (w 0x1eca3f3c187082d 0x120c1e247b38906 0x1efc2318461030e 0x12ca3dec7bd0132) (w 0x774168c4b105a2 0x1fae1af83b88fd3 0x1f9612687e504e1 0x68a3f6c7d908c5)) (q (w 0xc8c14047ef82ce 0x940d1431f863e 0x1fce04987f1803e 0xe6416586770735) (w 0xa9c1fd42cb869e 0x12943fbc4a70feb 0x1fee17d83a48ff3 0x9ba21bc3eb086d))) (q (q (w 0x1d3435d47fd849e 0xb2c25a474d8846 0x94c25842cb8962 0x132c29447ff88f2) (w 0x200635483b68a53 0xe7418c807105dd 0xf0432185889007 0x17ac1b685a88c87)) (q (w 0xd9c1b685b0900b 0x16e41b48618900f 0x1240cf4807900e 0xe3421584b88093) (w 0x59434c480984fe 0x12602481a29017 0x10c406c2d300b1 0x203e085810f096a)))) (q (q (q (w 0x204613d86f90cdd 0x204e13d82b90c55 0x1c5a3b9c11f0ee5 0x61c37e4225844a) (w 0x205e1f585d8902b 0x1da240cc47b0501 0x4f43dd47698902 0xf7601483dc9037)) (q (w 0x1ca2346c47d0d19 0xa843ad47298902 0x1d6e26387fa8543 0x148a322c4c10c89) (w 0x131437d4523898a 0x30c00280c48df7 0x31626383ec8187 0xb620e7c1cf0f79))) (q (q (w 0x51c06142d98982 0x4271806887db 0xf6422d83c68f7b 0x1fee02782b887b3) (w 0xf3a40ec1b70fbd 0xf5c0b5481f8782 0x95c13743d78052 0x62a411c2131043)) (q (w 0x62a412c40f00a2 0x9ba413c19f0092 0x1afc25f48298426 0x1740ac81a29057) (w 0x12040b287f8905b 0x20c64098292905f 0x7fa419c051099d 0xffa417c481105e))))) (q (q (q (q (w 0x151214fc3e1053e 0x14140af43e18ac2 0x1ab603a86ac8ac3 0xf9a3e1c4870f85) (w 0x61c3ea42918522 0xc6c18b815087cf 0xb4e169805a906b 0x104a03fc07100fd)) (q (w 0x105241bc44b05c6 0x65c1374839830e 0x13fa34ec24d0d3a 0x13c07744ff831e) (w 0x124241dc7bf0482 0x37c26a483d87d6 0x1b40d240df81c2 0x20fe3bb853081c3))) (q (q (w 0xbb2420c383076d 0x244121428b8516 0x7f2121c1cb03fa 0x72c11e48438122) (w 0x121c0b281fa908b 0x21261b3863c908f 0x8fa425c1bd03dd 0x70c0fd484d84a6)) (q (w 0x214607185c2909f 0x95c3454853822e 0x11f423784a490ab 0x21661e0860890af) (w 0x12c242ac22110a9 0x130c31d485b849e 0x42c021805890bb 0x130c31f485f821e)))) (q (q (q (w 0x840c581a090c3 0x16a2431c16b0006 0x2b42d34865815a 0x4ac2ce48678172) (w 0x95c1384869824e 0x21b605c85ce90d7 0x55a437c0b903e1 0xe4c37c487182de)) (q (w 0x21d609485b290e7 0x9ca43bc2090d29 0xd341c148798366 0xe0e14382dc869b) (w 0x7fa382c3710e09 0x59c392487b817e 0x21f60e3823e8e4b 0x101243fc1890341))) (q (q (w 0x1d435748818aae 0x220e07384cc8d5f 0x12ea37bc3f50ded 0x4c439d478b8f16) (w 0xe7418c83bc910b 0xee41c7831e910f 0xe3e32786f9077a 0x222623285730669)) (q (w 0x1e6a445c189082d 0x1740d1479b80ba 0x9c40ed810a911b 0x224605a84cc911f) (w 0x1d5a185c30b0df1 0x74434547578366 0xc0441f489383a6 0x21de2628876907f)))))))) (q (q (q (q (q (q (q (w 0x35c06a801b0551 0x5aa06bc1d903be 0x3cc1db40218042 0x77e19e846c81e7) (w 0x8ba154c4fd09a1 0x75c259433d81c6 0xdd418f446d83a6 0x12ca27ec3b90776)) (q (w 0x87c38b489588de 0x225e0ee84b28e2f 0xfca41ec4c11079 0xa661e783d30532) (w 0x13441f9c0e51105 0x224605888909107 0x1b5a44cc22104e1 0xe4e1dd83bd0726))) (q (q (w 0x115a44dc4770619 0x15ea0efc45503be 0x11cc25944558786 0x15ee211844a88e7) (w 0x1fb623180990fd9 0x221244ec6770771 0x1243f948858996 0x1fce0b287c303f6)) (q (w 0x227e0ee81d90961 0x1fd637487f510ad 0x12043b484790fed 0x11e40e982d08ed3) (w 0x1d4e3a984208fef 0x1022210c2bd0841 0x7ea42bc5850aaa 0x13f2450c1d303b2)))) (q (q (q (w 0x203408644fd8292 0x1d760c2875c821b 0x3a2325c4bd0c95 0x68a074c00109ce) (w 0x69c41644e780ea 0x1fbe03a87ee901b 0x3a2451c0b90b05 0x382074c06500ce)) (q (w 0xbe437a40e1830e 0x692142c28506ca 0xbec2d046f580ea 0x18923edc7db0b32) (w 0xe941d1830906ce 0xd2c1538380914b 0x169a153c4a7094a 0x16aa1c0c6b10f2a))) (q (q (w 0x1cba358c6b10da6 0x88c25346d3897a 0x1e5625e872f88f2 0x229e25e821503f9) (w 0xe261c483870a61 0x1752454c1c1114d 0x1407748ab8172 0x70442648ad8006)) (q (w 0xc00280f4915f 0x1a2436980089163 0x3b407580089167 0x22de0de8638916b) (w 0x12c4259840d07c1 0x88c34248b9897a 0x174c10486048d0b 0xd9417c863e9177))))) (q (q (q (q (w 0x132c09a86c8917b 0x1b260e8845e826b 0x16fa45fc32b0a55 0x38c08b48c1824a) (w 0x49409785909187 0x231e12b82d0918b 0x12f40e981e108bd 0x1ee612b87b888bf)) (q (w 0x1712464c1250dfd 0x2f400448cb8242 0x233625e81fd0da6 0x3ba467c47505a1) (w 0x12ca468c23f0d12 0x4ac2d548d3854e 0x4942d248d58262 0x85c3c148d78256))) (q (q (w 0x236e15c828a91b3 0x2376097812b0b1d 0x161c34d853d0ca5 0x194a46fc0ad0ca7) (w 0x502329c63f05ea 0xd04235414184b2 0x238617d863e88d7 0x11aa471c3eb0a5d)) (q (w 0x19142ba8301060a 0xfac27088610c7a 0x239640d88c488d7 0x170a376c0bd0dd9) (w 0xb1c3fd48e78dfe 0x79e0f388668ff7 0x10da3f4c1d90fd1 0x4ec1c744378982)))) (q (q (q (w 0x12562638494871f 0x23a61e1848308b9 0x1fca382c4c30e09 0x84c34e47f3890e) (w 0x23ae21b860c8d3b 0x18fc30683090b35 0xe6c13d875091db 0xd3e25a84b1069e)) (q (w 0x17121cdc21310d5 0x2b407185b10cca 0x137408e869b022e 0x2b437f46658c9a) (w 0x1f8610987e08ea3 0x21ae2cd81270b5d 0x1bfa477c1270b21 0x1be41de48f1823e))) (q (q (w 0x1c0408f88ee91e7 0xee41ba875e8e03 0xd6c14386088ebf 0x193426e885291df) (w 0x23de17f838291eb 0x179247cc1cb0011 0xdb42db48fb86ce 0x23fe1b685b291fb)) (q (w 0x24062db87d30dd5 0x173405680e30a69 0x1cca481c5b90bd6 0x1672399c5b70fa6) (w 0x1d423e9c8c51196 0x6d418848c5823e 0x16cc3a885c69197 0x1d442e649058bce)))))) (q (q (q (q (q (w 0x163a3a8c5b90bd6 0x47c2e248df91be 0x6840bd8230920f 0x242e0cc82ee9213) (w 0x23ae30488eb0c21 0x29406e811d0a69 0x2134135869d03f2 0x1f8412788290382)) (q (w 0x1a7633b84b484d7 0x69c1348771086d 0x9140bd822c8ee3 0xbd446f87da8fc3) (w 0x1934335863f0dca 0x2b432987da9053 0x237e30b85b70c7e 0x2cc1c4805f09a9))) (q (q (w 0x23244528117016e 0x17342d1836501c6 0x24121c4c3670bd6 0x2296480875111c6) (w 0x23260a881b31041 0x186432284670ee1 0x201c08e88290c26 0x47446f858909b6)) (q (w 0x50412c826f100e 0x20820a0c2131192 0x19143b8c4670ee2 0x86447686190c26) (w 0x5040a3858909b6 0x23b430b4219823a 0x4740a081470432 0x19ac26e83888433)))) (q (q (q (w 0xc0c21e43898c9a 0x13341e884f3101a 0x3c02f83530166 0xdac1b186ff06a7) (w 0x17142ce862f0cca 0xe242f286130c32 0x153c32684dd023a 0xe262c484db0b0e)) (q (w 0xe2431283670c2d 0x5040a3813d0432 0x1dc209ec26b04ba 0x1d4448286350406) (w 0x13742bb84db114a 0x47432685870b12 0x474399814b028a 0x4f4135814b028a))) (q (q (w 0x14d41a981168283 0x38c26e854f09b6 0x163c32685870b12 0x23fc1b683eb0b4a) (w 0x474481836b06c6 0x23f43124147900a 0x52c0a68141028e 0x4f6135813d028a)) (q (w 0xe6a0a0c8fb0bd5 0x6d4411413d827a 0x4f63a3813d028f 0x21fa10cc12f0dc9) (w 0x65421b426b80d6 0x14c43bb84d70b02 0x238c322820f0682 0xc1430484e10abe))))) (q (q (q (q (w 0xd9c430863d0602 0x41a1a0c13d0bde 0x4c446041078276 0xd4e09885ee8277) (w 0x17ca1b1c1310bd9 0x4f41a9436b8262 0x24221a0c3410713 0xc1c03443d189be)) (q (w 0x429884e3117a 0x600780b309aa 0x1a630883410c19 0x1e92059c0510ee9) (w 0x1bc4333406b80d6 0x15dc1c282f50d76 0xd062c3863d10c2 0xbac13d82c907f9))) (q (q (w 0x84436c44cd8afa 0x75c0e984b889c7 0xc1c13c88708b3b 0xfbc2cd852f079e) (w 0x10140bd817d00d6 0x167422b84190656 0x15a42a783670376 0x178c2c285550b0e)) (q (w 0x17ea035c60f0782 0x14fc05288ef0ca6 0x13342fd42798c9a 0x5643218283050e) (w 0x854035827903f2 0xd0437d860b0b5e 0x15d41c282bf05ea 0x138431e863f0a42)))) (q (q (q (w 0x183c304813d0bde 0x1ae034800906ce 0xae414380230bf5 0xccc3b1864304fa) (w 0x2840fc809d02b2 0x16bc05e81c3042a 0xbd41a086fb0c16 0x18fc2908575070a)) (q (w 0x18242f784e10c7a 0x1c09e83670c1e 0x276457806900d6 0x9e627085210d71) (w 0x68204ec5010139 0x26c39043078eaa 0x45c1c380008137 0x193426e85c30a6a))) (q (q (w 0x3b431e863f057e 0x27400480dd0066 0xa1c2be85fa8003 0x183c30586430506) (w 0x80c0fc81590c12 0xe1417a876304f2 0x4f42f7863d0c7e 0x1ad411b834e8667)) (q (w 0x3ac19983c70846 0xe8400080970122 0x61b3809d00d2 0xd54229406b80d6) (w 0x7940ac846707a6 0x16bc02e8215034a 0x14d408b83c104b6 0x1824307860b0df6))))))) (q (q (q (q (q (q (w 0x153c17a818b0bde 0x18fc290857509ba 0x374270864d0b0e 0x3c41b3808f000e) (w 0x1a404e806b012e 0x7e2000c001027a 0x24434c8197113e 0x1ad428e8009012e)) (q (w 0xf1c04e80010846 0x11c267400180d2 0x1404000404f809e 0x25c04c84648003) (w 0x61c4800080d3 0x1842035c32d117d 0x58c357409d8002 0xd0609485ac8667))) (q (q (w 0x129a1a7c83b082d 0x1eba1aac47d0d92 0x1ecc2304387830a 0xf4e35885d08713) (w 0xfbe09681230b21 0x17ec34d80630b35 0x237443485b088a7 0xd8e1b185fc88cb)) (q (w 0x133e2f881290b61 0x170a297c2551131 0x47c2d5459d8246 0x4a42d246178b7e) (w 0xd4e1a986068c5f 0x18ba1c9c1450725 0xbec306462f8246 0xc8c2b146538bf6)))) (q (q (q (w 0x17b409685988647 0x17c409185c48ac7 0x69c3cd413b8276 0x108c22445998462) (w 0x109613d84248b8b 0x199630884c10c19 0x19ae30884c30c0d 0x1a6608e887908c9)) (q (w 0x185a328c6510bed 0x72411f46178c5e 0x1ae60b387a28c5f 0x9840d382450fa9) (w 0x4c430c46c984ca 0x1b9609885d68db3 0x1bc621182cb07f9 0x1bee0e087d703f9))) (q (q (w 0x19ba390c01f0fb9 0x12a425e8223029e 0xfe4255881d0946 0xe541bc83210f96) (w 0x1cce42a8677071a 0x128a24fc49f0dad 0xedc25e84a388f2 0xde61bc83f90e66)) (q (w 0x129c399c1d90965 0x1b04214828108ee 0x127c33b83b7097a 0x12a21bcc3790cee) (w 0x12bc259843f03b2 0xc8433b8477093f 0xdce1bc86a906e6 0xde623e83f90d21))))) (q (q (q (q (w 0xde2348c1270b2d 0xde61c886770dae 0x129a010c0210341 0x67a1d7c4bd075e) (w 0x8843fe40218042 0xd3e0c3834e8ea3 0x1cd23aac47905a1 0x69c3f9431d863a)) (q (w 0x1cd613182610406 0x157c1d282c30875 0x302161c3010a8e 0x14aa180c003000e) (w 0x45219dc33b0116 0x21e05380c9010e 0x46a03ec10100f9 0x1be41df40c989ea))) (q (q (w 0x58c2ac41018292 0x14ee29d83588ee3 0x1dd637a80730011 0x23e2121c4bd0485) (w 0x1dde0ff81fd02c6 0xd3a3d1c1870f5d 0x171434e47b38eba 0x38c451469d8846)) (q (w 0x227c25347cb837a 0x18423eec4bd08f2 0x18423fec4b308f2 0x19c42f78373098a) (w 0xdce2f784c90c1a 0x1c6a15bc2c7056d 0xc543a4467189ba 0x2cc15c890a9043)))) (q (q (q (w 0xc03988328167 0x10fc16548298316 0xfe439f48338952 0x112c379844d0852) (w 0x128425846f38af6 0x82250c6f30882 0x11f422e473f9052 0x118435f838888bb)) (q (w 0xe041e9438988c6 0xf4e1c887628703 0xee2231c47d0f99 0x227235fc3950286) (w 0x107c400466f8cde 0x107e23b84970d52 0x12a4111881d029d 0xe341ca867707f2))) (q (q (w 0x1aa623c8726829f 0x1c1a393c8ad0d4d 0xdcc0d188670c2e 0xe64220872702d6) (w 0x128c1fc876d0ffe 0x11e425382170e5e 0x108c22088268e4f 0x129c10b816b0e4e)) (q (w 0x82397c4a308f2 0x62c23c84a7042e 0x76425047278e4e 0x12862518479094e) (w 0x110439780030e4d 0x128c25087dd0846 0x214431b88e68943 0x7443386170bc6)))))) (q (q (q (q (q (w 0x5ec3ff819905e2 0xae414086b506a2 0x12c1638399048a 0x110401184af0962) (w 0x12041fc8497093a 0x128425e86f30d7a 0x12e17381a4803b 0x133a173c3730d35)) (q (w 0xd4608e88d50ce6 0xb9c02e804b05dd 0x15f41ee886706a2 0x10a405984810446) (w 0x12f43798667088e 0x11e4250801d0952 0x80c34a401d8d52 0x129c388889e8097))) (q (q (w 0xb9e25e830d08ee 0xc4c18683990d9d 0xd46222873e861b 0x144c1eec8510bc5) (w 0x9406b88670c0e 0xd4441b81a302d6 0xf1c2408445087e 0x1ba425384a902a6)) (q (w 0xdcc0ec825b04a6 0xc6c18b865705ea 0x178a173c47905ce 0x374353835191ce) (w 0xe942a683150a26 0x85c433860705ea 0xb9c18688330446 0x195c189837308f2)))) (q (q (q (w 0x74354831b062e 0xc3627a835085cf 0xb9c1c2889b093d 0x108c165401d803a) (w 0x104c162871285cf 0xc4e24088d8858b 0x1b221fcc01d0bf5 0x22ec2f64413830e)) (q (w 0x11060d7843a887f 0x1baa223c39d0bf5 0x14fc1ae44778252 0x125e1b9864c86bb) (w 0x8f2034c0691111 0xc6c225449d830e 0x9741b98412893f 0x1b401580828827))) (q (q (w 0x20443cf875e8943 0x144e04c8334894f 0x72422f8069047d 0x117e18483a480d3) (w 0x19dc191c37b0645 0x1bd231bc4fd0afb 0x1bf4258466782ce 0x77436646a984a6)) (q (w 0x1984172844c8d93 0xe341fb87de85cb 0x4fc253438d8cee 0x7a60f48298894f) (w 0x73c0e487d90711 0xa661a28512839f 0xf121a2c4f5022d 0x1cf21c4c23d030e))))) (q (q (q (q (w 0x8e25e8023058e 0xb1e1b986550bdd 0x1aaa289c71d0be5 0x8c401c800f02fa) (w 0x193426e8535022e 0x14c2118c5850a36 0x1aaa298c36106ca 0x21c0ba800d0322)) (q (w 0x3608c80cb04ca 0x9c2043c1b30621 0x19fa065c4b303ba 0x48c2964175890e) (w 0x3600682608cab 0x1612330c1c103f5 0x1204330467f86e6 0x16762ce85ee8d57))) (q (q (w 0x177a367c8ab06b5 0xb1a379c5eb0412 0x212a163c5e30b3a 0x6f438a47118172) (w 0xa3614683e28e27 0x14f4249845106b1 0x228c3b984ef0aee 0x212a38ac36d0156)) (q (w 0xdb4057835b0a2a 0x216c206877a8a2b 0x120c22c845b078a 0x116e35983f888b3) (w 0x8141238883022d 0x1a542c08315016a 0x9741b984bb0d36 0x1ace44884d08907)))) (q (q (q (w 0xdcc35988830a69 0xad444546b384ba 0x19403386b28e4f 0x120c12382050e5f) (w 0x1384290826304ca 0x60a241c25d06e6 0x4fc37041838a1a 0xe5409f83ba8a1b)) (q (w 0xdd41bd874a8e7b 0x36606c83a486f7 0xbb203ec0fd00f9 0x4ac2d943a5881e) (w 0x2354267473f8c26 0x1d2e3e4860a899f 0x1204347475f8c1e 0xe6c08e88488ee7))) (q (q (w 0x1e7e25a83850986 0x1e7a1f0c4bd07c1 0x201c31e479f84ae 0x7fc08e84c3017e) (w 0x7ec23683850736 0x3623e4c213097a 0x1b7403980d98fb6 0x106426187c90012)) (q (w 0x208c0d981a7023a 0x75c463839b109e 0xe143cf82570d16 0x84c25e81fb08da) (w 0x84c12b868b0c1a 0x794255810c8f93 0x7f40a88091011a 0x12f400481c30dda))))))))) (q (q (q (q (q (q (q (q (w 0x1c643ed855c811b 0x130c13d82cd0592 0x5940b181b3034e 0x1a2c41187c90336) (w 0x1e7c12b84190426 0xf1c393839e821b 0x5420e1c4b308ea 0x12ac0f28103019a)) (q (w 0x33625e81fd0386 0xf1c1c2872701b1 0x10ac06681c508da 0x69c08e84c3021a) (w 0x58c345808d02ca 0x84c41181b30f92 0x1e7c12b84190736 0x1c9c3ed863a81b3))) (q (q (w 0x71423683c7070a 0x180a066c11d019a 0x1c6425d80a51042 0x75c13d82c903fa) (w 0x33446385090856 0x66c04680d90b42 0x6cc3e4816302ca 0x84c411811d0d16)) (q (w 0x95c26184bd0736 0x229a046c6110f3e 0x15242d740cd838a 0x75c417808c81b3) (w 0x181c25e81fd1126 0x23430341038426 0x11e406888d2811b 0x9a404684bd0626)))) (q (q (q (w 0x34641181030426 0x78413387f90119 0x344465827504e2 0x9d2046c4bd0426) (w 0x13a068c14d0366 0x1a5c02741038006 0x120409e404f809a 0x20ea086c4bf097a)) (q (w 0x1dec2a0846d01fa 0x142416541c3849e 0x10aa0f0c62b05de 0x7843fd87310592) (w 0xb440d181d7047e 0x12520f0c24f030e 0x1774340829f102e 0x233c3aa85930792))) (q (q (w 0x12f40d181a70366 0x199408641fd8bae 0xa8433b410d8f22 0x84e18b86730776) (w 0x432133c34d0965 0x111c046410d828e 0x1a7c4004269821a 0xd9c1d1429f8502)) (q (w 0xb2629d85208543 0x165a09ec08d0279 0xb361f785bf0242 0xfe21f7c46f08b9) (w 0x85437643f990aa 0x117e263845e88bb 0xb0a000c4c30001 0x12f403442c3898e))))) (q (q (q (q (w 0x84e1ce821280d3 0x1452237c4bd0df5 0x215422d4495841a 0x13e023804e88b7) (w 0x10ca261c4c90e69 0x12f420f44338996 0x9e62628278883f 0x20fec1fd0bb5)) (q (w 0x130447140018916 0x13e001804e8983 0x2382262c2170ed1 0x116423044c9898e) (w 0x8fc36687ed0532 0x69c4464299849e 0x51c349813c88b3 0x16bc2bf859a827b))) (q (q (w 0x51e0a386648997 0x5340a5811d0995 0x4f6134813d028e 0x13020a3c2570f0d) (w 0x23dc304426986da 0xe6a265c59b0c1a 0x1316262813d827a 0xe6c23c83af0e71)) (q (w 0x86e262813d0436 0x215410d808d0219 0x1d7c304408d827a 0x241c2d8410d8ace) (w 0x10c087413d91ae 0x17aa021c0f501e2 0x178a07ac5a90422 0xbf431d421b90a6)))) (q (q (q (w 0x1b642fc439b825e 0x131637985ce875f 0x176c2fb82090c49 0x12d4368826e8a13) (w 0x14ee101873a8a2b 0x86225840d0041 0x42a2a0c4750d05 0x1dd40d240438086)) (q (w 0x119440d87d28a93 0x117432580088abb 0x1e3222ec4bd042a 0x1a121a5c34b0c52) (w 0x19ec1a8447d88fa 0x1c242f6457f86b2 0x13e22cbc3730be6 0x8bc116803d031a))) (q (q (w 0x13f41918578807b 0x8be1ce8803110e 0xe5435f86e10da9 0x13f612b87168647) (w 0x8f22bcc7cb0ba9 0x94c0e488cf1172 0x29445488aa8b63 0xe54301c21b0232)) (q (w 0x75405088d08c53 0x13d431440a181b6 0xe742fd837300c6 0x178a314c3950b3a) (w 0x80c12282490142 0x170c1b9826504c6 0x16a050c59d0bde 0x69c04180850082)))))) (q (q (q (q (q (w 0x180c27585210142 0xea41d683ab0722 0x166c01683950b3a 0x282020c6770c52) (w 0x17404181a70a96 0x18a42cd802d0082 0xeb41d583950cee 0xb627e83730752)) (q (w 0xa64194871f06a1 0x6d4332404188c2 0x8fc06e871500b7 0x10430785790bc6) (w 0x175430885af023e 0x8840e881dd0b86 0xc4412b82710406 0xb40468867097a))) (q (q (w 0xc32020c395075a 0xb4020861706e6 0x14b42d24083872a 0x2b443285270b56) (w 0x185c1b985350976 0x28638d85d4810b 0x6ec1c081ef0ba9 0xeae3538782861b)) (q (w 0x14d406e884d061a 0xdcc25e84bb0a2e 0x16ba186c61710ce 0x37429a83ad815a) (w 0xea418681c1109a 0xb4020861706e6 0xeb40414041872a 0x14d2016c041005a)))) (q (q (q (w 0x185c1ee80ad06e6 0x29432388668083 0xdcc29a80850c72 0x16942d482490c2e) (w 0xf7425e80410b56 0x23d42cc82628083 0x137c29381230492 0x16741a840838976)) (q (w 0x20c2dd408589ba 0x21405280b9114e 0x17bc1b9864d07ba 0xb402085e308da) (w 0x1844143871c8083 0xc7c08040838c12 0x4061928100810b 0x13742e9872d0b25))) (q (q (w 0xc3629a864d0172 0x51a192c4670c89 0x1020a3c041005a 0x1743cc43a989fa) (w 0xf741a8811b0e02 0x91410687fc8a5b 0x16bc30786c51096 0x51c1ee802d0baa)) (q (w 0x13bc26c84ed0a36 0xea404688670a5a 0x23c2296c5e30082 0x170c2d7860f0cfa) (w 0x2341d48867028e 0x178c29681590082 0x106020808d0baa 0x13742ea808d092d))))) (q (q (q (q (w 0x9640a280ca828f 0x12cc0f1810a8197 0x1d242cd814304b6 0x175404685ef0252) (w 0xb41ce80dd0bf6 0x210c2e843a98082 0x78c13880430216 0x11b412d84b303ba)) (q (w 0xea423b8115023a 0x10401684bd028e 0x1502021c3ad0b5e 0x183a085c041005a) (w 0x51e1b98565037a 0x42c02181e70d62 0x78e020802d0196 0xea612c81451131))) (q (q (w 0x51c2d782070bdd 0x79c08581e30752 0x1e12021c0410086 0x104016810b84b6) (w 0x17ac07a8278828f 0x177c0948147100a 0x32c02185a9005a 0x212021c041005a)) (q (w 0xb4087880f00ae 0x15e0208043027e 0x2162e8812d0b25 0x32e2f7812d0b35) (w 0x28c259847b00ad 0x104021802d04b6 0x104016876c8083 0x15e45687588087)))) (q (q (q (w 0xb423682530939 0x216430540a38082 0x183430780838106 0x10ac13d83ff07be) (w 0x153c1e484bd096a 0xe7412983730b0e 0x10c05184470082 0x199429a40a3805a)) (q (w 0x9c406e811d01eb 0x13f40ee884d10ce 0x234366824f08da 0x10c020802d0146) (w 0x28c0ee868a8147 0x1c6a087c02d0966 0x40446685d50196 0x8fc34480dd03ba))) (q (q (w 0xb425987630082 0x43c1b9864d09ba 0x28e016846d0146 0x17bc30884e30b5d) (w 0x15d4051810186e6 0x119c087837309c2 0x94c021802d0966 0x94c02040438082)) (q (w 0x28e05c85dc8083 0x1e1a087c2ff0881 0xb601680430082 0x8442dd808d0b7d) (w 0x121c2c64041841a 0x51e1a085ec8087 0x1cca0f1c21d0085 0x1042d241e783ba))))))) (q (q (q (q (q (q (w 0x5e40b783ce8083 0x22540ec86e882f3 0xd061cb847285ff 0xe5e211874f0e89) (w 0x8021d4c24d0f69 0x87443d42018382 0xb341ca8656875b 0xf7e04685ee879f)) (q (w 0xa9e0fd82a708d9 0x7e2215c08d099d 0x1d43b84441842a 0x9ec15188da888f) (w 0x23432b42a38006 0x58c0dc81a288e7 0x161223bc08d00ea 0x18fc303410d821a))) (q (q (w 0x4741098472892f 0x80c0e081f88427 0x2341b9849d8d2a 0x58c0d181a707be) (w 0x1d400186a3004e 0x84e23b84470426 0xdcc02581c10da5 0x58c0d181a7011a)) (q (w 0xe7423983df00ea 0x4a42dc42138426 0xa8e15183fe888f 0x1982239c4870dc5) (w 0xf7c21586950406 0x2341b981a3034e 0x11de109806f02c6 0xc641ce86ad0401)))) (q (q (q (w 0x84c23b820182c6 0xdcc215849c88ef 0x68c0d383df011a 0x11dc25e86a3004e) (w 0x1bc0b180e10006 0x9fc420449d8426 0x127418c80b30046 0xc23b84bd1026)) (q (w 0xa8c23981a30dea 0x1bc0b180e10f62 0x70422040238426 0x8e0b18023017e) (w 0xc05f821d0eed 0x12a059c0230902 0x80435581a70856 0x120405981630346))) (q (q (w 0xdcc109806f0046 0xa9a011c3df011a 0x120410b81fb03ae 0x12040b183ad02c6) (w 0xc199404b8ee6 0xc039838680df 0x38601686368167 0xee2100c31b0d59)) (q (w 0x2222109c3bb0616 0x17435b42a3838a 0x45403083f2854f 0xc8c40440618232) (w 0xb41dd864f063e 0x91439b430b872a 0x1f9c0e187e4863f 0xb043244333830e))))) (q (q (q (q (w 0x9400f85588583 0x69c1538116870f 0xa9e25d8581062a 0x112a173c5c505cd) (w 0x229a165c4490596 0xe140f343ad88da 0x11061c282788857 0x11260d082e9082d)) (q (w 0x1a8a225c1d102e9 0x2239c2f300a2 0xbc223bc16302ca 0x15ea1ebc1a307ae) (w 0xf5c22642e785ce 0x1240b280c687af 0x159224ec7ef000e 0xdcc29a873b0456))) (q (q (w 0xe5428644e384ba 0x14360a588f289fb 0x9e2296c20d0981 0x1f0a2a5c21106da) (w 0x714423444b8896 0x163618b82c48af3 0x185c2ccc3950771 0xe3436445bf823a)) (q (w 0xc403f45c58912 0x9bc0ee82988063 0x18bc12787d50472 0x18c302407f849e) (w 0x11d43f142998b46 0x93c03f81b50752 0x1a3c212832680ff 0x66c1ec83db05da)))) (q (q (q (w 0x66e1e381870a92 0xc9e25f802d073d 0x1e9c02386dd07b2 0x11e1278187047a) (w 0x66c02380570011 0x8f43df83330816 0x109c3d3818701fa 0x93c42d86cd05a2)) (q (w 0x6d43f281b300fe 0x234349830c808f 0x11e43f2811d0366 0x93c0eb823f01ba) (w 0x184202bc047036a 0x219c07a419b86da 0x47404680570296 0x37423c81b50fca))) (q (q (w 0x93c02381d7047e 0x193433881fc80af 0x15c0f0802d0d26 0x8fc0cc819701ba) (w 0x75c40a86fd08f2 0x6d43f2811d008e 0xc2023c08d049e 0xb4c0a888ad106a)) (q (w 0x1a9c0f380fd084a 0x93c137821f04e6 0x61c3f48185113e 0x93c023826f0fae) (w 0xc42e2868e8063 0x1d443eb81870fd2 0x1fc023826f011a 0xe343664031849e)))))) (q (q (q (q (q (w 0x219c335853480af 0x77406e8057023a 0x1fa410f82730d4e 0x2343a887d7030e) (w 0x15e127804704de 0xc402b8489064d 0x1fc04680470ea2 0x183426386068063)) (q (w 0xd6c0cd85ae808f 0x1fe018837280af 0xbba07ac72b0c1d 0x95c3aa40fd862e) (w 0x54619487428297 0x209a0f0c4550fe9 0x7f61b9808d10c6 0xb4e1b9889704dd))) (q (q (w 0x1fc41383d503f9 0xb4173844d097e 0xb4c1b98273076a 0xdcc02d86650cd6) (w 0x16c42a814a80b7 0x88402d407f86e6 0x27c07c414b86e6 0xc0c27c8641006a)) (q (w 0x8cc3628439031e 0x82c274851b09b6 0x23143e584ed09e2 0x16bc2e1868710a2) (w 0x10042f1860d0b36 0x9c408e81b3034e 0x215413781e10c1e 0x3c41b9807f00b6)))) (q (q (q (w 0xfa41fd82950baa 0xecc39c80310952 0x9c40168225028a 0xdcc046805b10aa) (w 0x12cc1c284b10832 0x16c42a8046806b 0x16c23c803506e6 0xd61b982570296)) (q (w 0x183a023c5730c1d 0xd54307405b8e1e 0x27e01a84f480ff 0xd40d2805d0689) (w 0x23402e87ae81e3 0xa9c26e85f9022e 0x143df82450c9a 0x1a8a07cc0350796))) (q (q (w 0x137408b805d1062 0x1406e80f90c9a 0x3e601a83cb000e 0x16e430c822f0b45) (w 0x47408f81250242 0x3ac07c814b8b9a 0x90c29d85f881f3 0xd43df8245011a)) (q (w 0x141e580f102d6 0x27e04f871a800b 0x187c0ba80f18bba 0x25c04880dd000a) (w 0x1772002c0eb0296 0x187c0ba816b8efe 0x3ac0a5800501f2 0xd406e8091012e))))) (q (q (q (q (w 0x13c0a580f0800b 0x374333800901da 0x24011816a809f 0xd402780dd0206) (w 0x93413185f8809f 0x7cc0dd823d048a 0x13bc27584d90a42 0xd43834097806a)) (q (w 0x91412685f9060e 0x1f1445940ed806a 0x101415584190f56 0xa0c0bc84ff0812) (w 0x1ecc31186430782 0x155c42280090066 0x16042c482030aa2 0x58c30f83c70d2a))) (q (q (w 0x69434b81a702b2 0x2342fc82270342 0xd407681cd0c1e 0x140e5823a8067) (w 0xcc03980750012 0x3b4120403381da 0x56404b811481db 0x69c06e80330bba)) (q (w 0x152407680050e82 0x2e4019c0ed000a 0x160028758812f 0x13c052846f0145) (w 0x14128814b0066 0x17e40d985a28067 0x3542dc8447024e 0x1d7400480250036)))) (q (q (q (w 0x177404b811d0296 0x1d040e081d103aa 0x1d64019823d0a92 0x75c1684005800a) (w 0x13e0c387588067 0x17ca04bc071073d 0x193206ac59f025a 0xd434d40ed806a)) (q (w 0x4b4094858e81e3 0x13743be85d481f3 0x17da081c0350c9a 0x6f401e414b8a26) (w 0x1214307403d82e6 0x5ce0e2860e82d7 0x183a0bac1c90c1d 0x11d4307417988e2))) (q (q (w 0x726230860e838b 0xf220e5c3c30c1d 0xd413241cd889e 0x78601a83a683a3) (w 0x124a0fec0350745 0xd4248420b806a 0x8be198860e844b 0x10ea11dc44f066d)) (q (w 0xd421a4241806a 0x93622784888487 0x10f212bc03504c1 0x113c1e34261806a) (w 0x99601a863c84c7 0x1592137c5010c1d 0x1ca43074273806a 0xa9e01a870a852b)))))))) (q (q (q (q (q (q (q (w 0x1bba169c03509c1 0xd425d42ef806a 0xc1e01a85868607 0x1622193c0350b09) (w 0xd429a4331806a 0xcde2a2860e8667 0x183a1a2c5330c1d 0xd431f43558f42)) (q (w 0xdce3f6860e86db 0x183a1c6c0350c85 0xd431d43a38d1a 0xece01a8638874f) (w 0x160216fc03505bd 0x222430743b5806a 0xf1e01a878a8787 0x22da142c0350509))) (q (q (w 0x233c30743c9806a 0xf6601a846a87ab 0x2721edc8e90c1d 0x18bc307409d806a) (w 0x102601a845287d3 0x183a212c0350d29 0xfbc307442788c6 0xde61bc860e87df)) (q (w 0x183a21ac0350ca9 0xd4389406980d2 0x8c601a82308873 0x1c22006c0350019) (w 0xd442b443b806a 0x73e0e7860e887b 0x322150c0350541 0xd42c540c9806a)))) (q (q (q (w 0xf861f0860e888f 0xc32226c5b10c1d 0x1504307430d806a 0x115601a873a88a7) (w 0x1b9a087c035021d 0xd428a4461806a 0xd061a0860e88c7 0x183a1d4c3a90c1d)) (q (w 0xd41cd42a38546 0x113c01a810c8737 0xbfe17f860e821b 0x183a227c035092d) (w 0xd432c446b8af2 0x11be3c4860e806b 0x183a238c47d0c1d 0xb41dc40cd819a))) (q (q (w 0x11e632885e888eb 0x153223ec20708a9 0x14940fe81a707a2 0x12cc214881883fb) (w 0xf0444043d1896a 0x216420244858662 0x1842244c3310aae 0x207a248c60706ce)) (q (w 0x174352449387d6 0x12a6182883e892f 0x1d5a25dc0e10b25 0x164c2dd84c784b2) (w 0x4e409b81330ba2 0x4de08f85ba8267 0x169c09985d7072a 0x48425d85d68267))))) (q (q (q (q (w 0x12ee0998139824a 0xe5437287bb0ba1 0x47409984bb0b76 0x1b9426385d08267) (w 0x4e42dd44bb81c2 0x4dc2d341398976 0xc8c25941378272 0x1744016864f04b2)) (q (w 0x4dc09581290bae 0x4cc08e81390b4e 0x1be406982ce826f 0x175c23a8271005a) (w 0x49c09782590b4e 0x164c099811d010a 0x4842dd4085826e 0x21609b8593010a))) (q (q (w 0xf82069c1bb0391 0x1b841a6412f8396 0x4de3e384748267 0x4da09cc39508e9) (w 0xe740a283930f1e 0x84c4398136859f 0x7a40ef4213827e 0x13ec26b856d0aa6)) (q (w 0xe1423141e9840a 0xc8e19883a709b6 0x195a1a6c36b0c25 0x25c3d8436b8aba) (w 0x87c01580da8727 0x136e12c86988977 0x16ba270c3670981 0x133a08fc5c3023e)))) (q (q (q (w 0x47e08f839509b6 0x136e13981bd0bc5 0x474152821f0ec1 0x1f4c1d882cd023e) (w 0xe4416686770a1a 0xa9608f87d3005a 0xa94016857d023d 0x34e23380d2854b)) (q (w 0x128404080550011 0x6240e64055836e 0x95a040c0090522 0xd7407642578412) (w 0x90e17a82428523 0x10ca166c06f0001 0x9021aec20906ce 0x9ba120c309035e))) (q (q (w 0x4242bf43918476 0x1643478155100e 0x74440382c880b3 0x7ec20882031006) (w 0x69c02c81730546 0x22c40d1806f0e42 0x3040258023003e 0x1e4c0468329014a)) (q (w 0xd2413f87d907be 0x25411d816b066a 0x16605f80088097 0x1afa025c0950096) (w 0x185c07c839d0f5a 0x12c02c8095099e 0x12e046809507be 0x1e402cc21501b5)))))) (q (q (q (q (q (w 0x12741e282a280f3 0xc040b5807904d6 0x1e4017805880f3 0xd2413e87ad0006) (w 0xc0404a823b066a 0x3ec029402f8096 0xa8c0f283c5020a 0x2340a9846b02e6)) (q (w 0xf141e1405382d6 0x9ac3f9805983ee 0x33c029807b0092 0xd1c1a482ed005e) (w 0x25411d816b066a 0x12c1ce830100e6 0x1a5c02c81a4805f 0x1cc01782b500a2))) (q (q (w 0x25411d816b0096 0x1261ee8332805f 0xbe04a802f0721 0x12e18c8149077d) (w 0xa0c05283290521 0xd42fc402f805e 0xe7435040518be2 0x12ba029c2ed05e6)) (q (w 0xae437a8387104a 0x9c012800300a6 0x1f6401780c7003e 0x25419a834704fe) (w 0xcd41a386bb00a7 0x1a202cc0950fb2 0x11141f28073878a 0xbb425e87f10d5e)))) (q (q (q (w 0x9400182b905e6 0x14c02c801f004e 0x9fc11d802f018e 0x802029c095066a) (w 0xd6202cc0250726 0x12ea03cc3670c66 0x1e42f7407b87da 0xbfc03d86110c0e)) (q (w 0xbd419a8349014a 0x30c029804b0d5a 0x31c3d687d90476 0x1e6194802f012a) (w 0x1ce00180730d5d 0x11e25e846d008d 0x1cc023840d095d 0x1bd423883ff07ca))) (q (q (w 0x12c02c8079097a 0x8ec13e834700a6 0x9c3d687d9066a 0x25406380c3004a) (w 0x4ac2d74025805e 0x22c29c832e804f 0xa1c21d82910672 0x3c4199803700ce)) (q (w 0x10d431686fe805f 0xb9a023c1230172 0x74412b81a7048a 0x4b4212404b8412) (w 0x1662a7830680a7 0xcf2039c355066d 0x116408c40798492 0x1ee293831503a2))))) (q (q (q (q (w 0x41a045c283054d 0x21f2022c04d008a 0x1b6c21e404d84a2 0x6bc02940958802) (w 0xe84403852880a7 0x30e11782808183 0x16aa063c33b06b1 0x21d2067c0f90d22)) (q (w 0x12f403940db8876 0x3e61cb874c80e7 0x78207dc1c507b5 0x374027410586d2) (w 0xb5c1b641078e36 0x5742694109888e 0x2e439181f310e2 0x4b61e086208247))) (q (q (w 0x5260cf87e104d9 0x9ca0a9c39d0add 0x1afa069c2ef01a6 0xb439e4155805a) (w 0x67e01686e082d7 0x19ba07bc0f707b9 0xb427e41e1805a 0x3ce1ce80f283ef)) (q (w 0xf120fdc1c50899 0xb42df40218042 0x8be24082668403 0x1d920e8c20303a1) (w 0xf1a0b4c48702d2 0x2e4078423b81c6 0x85c04d87ac84cf 0x207a04dc345052a)))) (q (q (q (w 0x11443a1405980b2 0x2bc230827301da 0xafc19d4217841a 0xdc009826b852e) (w 0x198c38d810504ca 0x137416985470256 0x3b429f80af06b2 0x82c22881ee820b)) (q (w 0x42407841ef8412 0x82e03687b08213 0xb4001882b0f6d 0xa9410d400380ea) (w 0xc0c18a846d072a 0x33c1ca821a84db 0x7640ee82150966 0xc54046826d03f2))) (q (q (w 0x58c036805d0606 0x23aa001c003003e 0x12c420c82d30abe 0x7e424081d703a6) (w 0x5a40d181a703fe 0x17ba00fc1630006 0x80c0f3811f084a 0x69c046801f042a)) (q (w 0x7e0b180030346 0x1b618b84430589 0x3f4363840f07f9 0x68c0d2806d01f2) (w 0x1d94240816904c6 0xc016801f04de 0x1d9c074401f82c6 0x96c117406d850e))))))) (q (q (q (q (q (q (w 0x47c30b8201033e 0x402074c08d023a 0xed412284b308ce 0xe54169857507be) (w 0x12040748049011a 0x29405f802d097e 0x156400f81a3034e 0x5fa001c1630006)) (q (w 0x7ac199401f855e 0x15a40f440bf8766 0x10941e082470aa2 0x21dc1da8331060e) (w 0xe427c40e98c42 0xa1c1b382a681fb 0x47e14382de8203 0x6f410680ab0b05))) (q (q (w 0x96c1cc83d08157 0xb6c15d83a682d3 0x5fe076853705ee 0x197c123816d0361) (w 0x23920cfc25710ee 0x47418841d38366 0x4ac2dc41d383a6 0xf2418f827283d7)) (q (w 0x134c0c141ff837a 0x806033879c8307 0xe32082c105054d 0x7ca10ac0110026) (w 0xda42d7421b837a 0xeaa117c02d0c0e 0xbc304426d897a 0x231415f85028503)))) (q (q (q (w 0x178c19582970182 0xd6c2f7844f0c0e 0x14fc26e822f06b2 0x30604680ad01da) (w 0xa5630882170ba9 0x1842060c22f0182 0x133c0468085042e 0x32060c22f0182)) (q (w 0x36410886eb006e 0x2b411785ef0c22 0x3b426e84e5011a 0xa54006c2d30a42) (w 0xc426740d9845e 0x992060c0c101b2 0x7ac30c40d98882 0x234267800c83d7))) (q (q (w 0x8bc08285d4801b 0x5440694105801a 0x41a069c4bd01da 0x34a0a8c4130c5a) (w 0x18642eb820d015e 0x34060822f020a 0x36c2cb400d805a 0x342d740af828e)) (q (w 0x14f40f78358801b 0x31a060c57709b2 0xa5c0098037057e 0xccc07882650a7e) (w 0x113c30380ed088e 0x994135836c818f 0xccc07880370026 0x34e076853f06b2))))) (q (q (q (q (w 0x8bc056802d018d 0x26e25e809a815b 0x14fc2fe80d306b5 0x184a069c0ed0876) (w 0x34e06985ff0212 0x36e056802d099d 0x36c006852f0279 0x16bc01680ad023a)) (q (w 0x45c01f811e801b 0xbe41ab806b00ca 0xc5429e866d091e 0xcc4132836d016e) (w 0xa1c21d8303060e 0x1f0c05e8080807f 0x17410186970086 0x3425e811900f6))) (q (q (w 0x294225404382ca 0xc0c1ef80430103 0x22aa021c0ed09ba 0x124406380a50896) (w 0x7540228350815b 0x13742a486f70372 0x2f404981d71142 0x1aac0768043014a)) (q (w 0x78c3e188470fe6 0x3425e821d02ca 0x134c2834043815a 0x24e008804582c2) (w 0x2de1af87950019 0x22ac06340ad815a 0x10e02180ad017b 0x10a01ec25f0079)))) (q (q (q (w 0x304308404386a6 0x30625e8288815b 0x13206dc3990215 0xb941d2404d81d6) (w 0xc6c1c9849f0f4a 0x32075c071036e 0x2e410d410588ba 0xa1c24782b08213)) (q (w 0x412085c75b05f6 0x98c1cf81058e4e 0x824291411f8086 0x17bc24886110baa) (w 0x108c33482e108b6 0x98c1cf82b305aa 0x10ca08fc11f0086 0x184430685d50412))) (q (q (w 0x47c08285ef0922 0x4f60218263073e 0x31c101835f0f05 0x178c2ea88ab09c6) (w 0x41425e813d0bde 0x181c0218263073e 0xd3c015807c827b 0x94c0dc87a30ed6)) (q (w 0xba417087590dfa 0x4f40c387e70892 0x341cf811f020a 0xeb2015c04304c6) (w 0x9941c280c7014a 0x416006849100fb 0x41403e835f0625 0x124203ec607001a)))))) (q (q (q (q (q (w 0x2f41cf835f003a 0x374136410580fa 0x45607684dd022a 0xfe05c803f0ba5) (w 0xd7c24888ab0229 0x17fc264861c822b 0x119c0dd810c823f 0xe0c033852a821b)) (q (w 0x42c2478767055e 0x1d6c143862705f6 0x1ae161806a8217 0x57422b880d006e) (w 0x6f43be871b0212 0x182c1e085e30baa 0x145c07684dd05a6 0x182419385670606))) (q (q (w 0xac082807d0c1a 0xc141b6402b8086 0x183401583650087 0x47a015c607020a) (w 0xaa01fc0d3007e 0x1f405e807d022a 0x154003818a8057 0x1e00687a50636)) (q (w 0xae01683530055 0x15608e808706d5 0x22ac06380b70921 0x181c0e9802b011a) (w 0xae016802b001a 0xf7403ec8ab0665 0x88c0bc86f6810f 0x11a05bc02b001a)))) (q (q (q (w 0x17542e186110412 0x940e281c8808f 0x3425e80cd02e6 0xd9c1ec40cd8056) (w 0xe7c0668086820b 0x336066839e822b 0x184408fc20909c5 0x17bc2ea88ab0bc6)) (q (w 0x3040618008827b 0x3ec39382b30e4a 0x2601584bd0396 0x96c0e2812f07a9) (w 0x4f2060c02b08a6 0xf642ee40c3819a 0xdfc06d40fb8bb2 0x30c015800d08e2))) (q (q (w 0x2400340c3822a 0x167408e839f0182 0x260618657012e 0x1eba003c0eb000d) (w 0xc3c205828b081a 0xd04237839907c2 0xac229825b038a 0x1c015825b07aa)) (q (w 0x4741cf80cd0012 0x30c32b80970b3a 0xfec0db8020800f 0xddc03984a5061e) (w 0x11c40bc822306fe 0xac00684bd0136 0x30c32b80070012 0x206c0434007873e))))) (q (q (q (q (w 0x154003808d001a 0x73c3b54007800e 0x1a412981c50396 0x1a004c0070056) (w 0x2401580b703f6 0x3bc45480b28013 0x1e5c0e48099004a 0x1a40ba83c5102a)) (q (w 0xe7c015800d097a 0xe22006c009000e 0xac034817504a2 0x1e0038009001a) (w 0x261b181010699 0xd9c30f802f0c09 0xaa405d400d81a6 0x1e01680068043))) (q (q (w 0x1ec414c402584de 0x204199402b80ba 0x1560038746805b 0x175410488ab09c5) (w 0x17bc30885e30e8e 0x3d2034c00706a6 0x129c4334073800e 0x129c2d74081858e)) (q (w 0x1c2f7859d0252 0x82404084e2810f 0xc0c29380550baa 0x178c2f78611010e) (w 0x12fa034c00700d2 0xd742ea4081800e 0x18443068607012f 0x4ca04cc06900aa)))) (q (q (q (w 0x166c0a1815501c2 0x12d42598419021e 0xb412283dd072a 0xc0c293860d0986) (w 0xb600382d30abe 0x219c04dc0e10b35 0x1754104884b00a6 0x18341818517005a)) (q (w 0x2642fd85e30c22 0xc2432d402d80d2 0x14c30640b7835e 0x50c33c85ae8177) (w 0x19741418047092a 0x82405d859b00e2 0x2642f186110baa 0x1a401682d500aa))) (q (q (w 0x11e1a9802d800e 0x1674065838f0b5d 0x11c01680698252 0x19d4067402d800e) (w 0xb42f74047823a 0xe540a9402d80e6 0x6a40d6872e8133 0x138a05dc48301e2)) (q (w 0x3842c840c18172 0x32e05c811e8187 0x2242066c0b90175 0x13cc46186ff00ca) (w 0x5f411640db8a06 0x92405f843481d7 0x2fe169852101c6 0xcca080c0b50231)))))))))) (q (q (q (q (q (w 0x1352087c0f10402 0x43e08780b50162 0x22601b80890f79 0x272069c49101a5) (w 0x79c0fc409d800e 0xe1404e816308da 0x34c052849104ca 0x34e2ea8607005a)) (q (w 0x3e208ac2490475 0x47e016811984c6 0x18c1cd817f01b5 0x1d2c0cf870508d2) (w 0x151c29086110c12 0x136407684dd05a6 0x181c0de83070ad2 0x47c01685e30bf6))) (q (q (w 0x7f2031c42d01a6 0x5a4122838507ba 0x1d436386f10e9a 0x184430384910002) (w 0x1dba069c5d5000e 0x8b40ad815d07e6 0x144428c865f0466 0x1844304804b0a42)) (q (w 0x5ec2f180d3037a 0x18c01682630d6a 0x1c16685ea8097 0x13140a080d881a7) (w 0xb42f585e501a6 0x1842069c04b00c6 0x12c031802d059a 0x12e30385d5000e)))) (q (q (q (w 0x34c02580cb0c21 0x12a409a85028097 0x182431a830508d2 0xd9c15082bf0c1a) (w 0xb4c2ba8547006a 0x12c303802d0c22 0xdbc16c404b8bc6 0xbec264875b0e0a)) (q (w 0x1014210843c80c7 0x156c2b881df0452 0xc1c2b4824709ae 0x5f40c984048197) (w 0x1660b6805881a7 0x115421280cb02ee 0xec26940cb8782 0xccc08b843d001e))) (q (q (w 0x77c0df822b0452 0x91c26b81570ae2 0xc1c2b480ed09ba 0x171c25385b281b7) (w 0xbc415b411f800e 0x12d40cc83210536 0x624211869d0de2 0x16342bd4129800e)) (q (w 0x91421183b5034e 0x98c35a86690252 0x45a094c04b005a 0x29c44184d300be) (w 0x13440d880610152 0x5421d405f82ae 0xe341e6815f091a 0x133200ac3c1050e))))) (q (w 0xc5c03786cb053a 0xe5428280150b5a 0x16d42d285a709ee 0x1c08f83070a9e) (w 0x18625385c2802b 0x83c003802d002a 0x92402582090422 0x15848e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8486502173637977514081),(1,129207717257351),(2,1117006519592108152),(3,223),(4,569520125518096661711134580769),(6,614087780985245606751301271574),(10,2765620475703322614132167025336424699793973280),(14,1121528812863611072),(15,13355924648407215857675),(16,93695514408156616846573608),(17,113812004331655),(18,1499250),(19,10201341985),(21,9150670541330972606479),(22,136354945564858),(23,513466987670929430),(24,1581243),(25,131957100347571),(26,66526963695648),(30,777461105199535243267045515313),(31,4868347825001918953369756634906656),(32,702645112874147868),(33,508960090112991264),(34,3763315956463528132614),(35,1013423728497917985),(36,102265050628118),(37,74961665822245421465477152),(38,12550643859),(39,15772115098),(40,9150593972434954092576),(41,62126769504273),(42,1892535),(43,1540367422203674646),(44,4243233079294842773545),(45,16711925874),(47,708135554571123228130599501849),(48,1085491220153835548),(49,7464798280505647108667500210544672),(52,1013431974834479137),(53,68457574539831355788750216222407213062),(54,846785747288899124062220148751),(57,1892466),(60,1414166021082071069),(61,15975628001108501463062),(62,12214075418),(63,1121530462802215026),(64,246),(65,108208011494538635434139727),(66,12214255649),(67,132506252214305),(68,2877921773924166787078),(69,13355384887),(70,1581239),(73,3763315956463528173578),(74,69520318695538267999698986),(75,6715159840514105679904),(76,1013423726350540945),(77,15100747792),(78,1117019163707097185),(79,3691249690),(80,157242376847386),(81,136351656640535),(85,36574249060222102464053273),(86,127248592617462620597182486),(87,69520835551174243125567510),(89,1035941726299537547),(91,124523824041332731275378705),(93,34155069282443335357956118),(94,123157516845088),(95,292766415063351325),(96,292766415130648608),(97,1013395688333213712),(98,13577312604388663763017),(99,123151208153110),(100,1745010702),(101,60150000983179944356001954265081249824),(102,4169319980767008710688),(103,105563317993505),(104,123708011643025),(105,13355924648405873598509),(106,1035933477075992609),(107,6973621448971180490896),(108,4464548963384440586272),(109,2434173910989617617634189291880480),(111,224852074258438),(112,15100747921),(116,39881586242154793436902133908132724768),(117,11585037196439035723821),(118,428),(120,2147663886),(121,1013430876934668495),(122,15503966322),(123,12482486299),(124,132506923581646),(125,5030607089134016699139895255810080),(126,477405752643092495),(127,467996951341241270804879163528),(128,1288059732145324039),(129,12214075406),(130,4464625538324551704608),(131,1288158698594033696),(132,1396179110363324454),(133,479174403896110729694646514365172353138720),(134,1103510567002726515),(135,15089792469104259760138),(138,35738087669789),(140,1085496718249279603),(145,93695551297138415456370698),(148,614091105937014905791985492000),(150,8855491060922825105507),(155,8302034751047723122845),(156,123709554950301),(157,123158188490785),(164,777484682131209762424064794674),(165,886437612163876186140134916160),(167,616567892931459944234115137697),(168,8670811923511693991968),(170,123709554925713),(171,27112341544),(181,123709018054809),(184,891425031574052344718489616454),(186,12550824050),(188,16712114290),(191,436892599731879950),(192,2140020494574620327942),(193,3910907925650737283078),(205,16643727385),(225,914336839779041441),(230,15705333875),(232,1441253589946597408),(239,13726043988680449474610),(240,132506252411040),(244,503677388429974213412066372579163946541100),(245,1117015863091724321),(246,11437499272096421175334),(251,123708548292761),(255,58336574272455841167917078),(261,132502292406407),(265,1013431975841865881),(266,517972787932028935),(267,544998782736457753),(268,1585329197751664657),(274,1693419988130267192),(280,32340979549714545964695570),(288,13577312604388260847633),(289,1657439569421631592),(294,1117028512710443123),(299,11806461178467179749408),(304,1657386792259289136),(305,15436898419),(307,3691249678),(308,544997684231471129),(313,30790016974870),(315,869295894964731965),(316,8117112376369988698144),(320,1035890591759859734),(322,436892599463444502),(326,8560329705973458714759),(328,5503500310),(335,72846082666534654858330288),(336,1585333595798208544),(339,5906153527),(352,490950638935834664),(357,132506990379184),(359,1121520016166494365),(360,134156526633148),(361,413),(383,136903963377778),(385,432),(387,420),(389,72544183266517527542603921),(390,927841588460388378),(394,3547423),(398,1121528813870391501),(401,58337607600902032824336416),(402,1103448436743397464),(403,416),(408,424),(409,2147696662),(421,1085495068377948360),(424,1288131758478589974),(425,15033958433),(437,15033565217),(438,53332220182560),(441,9003029042994028437618),(444,1121528813467705458),(445,129207717535897),(448,1116998272919207993),(451,129205166858375),(455,1013431972486389905),(465,136904365719666),(467,53332488618016),(468,106115422830706),(471,1117015865776078881),(474,35738154827808),(483,32989308600346),(484,517946946456313882),(487,121508920950817),(488,132505916735676),(489,16175079629),(491,72845971923012668978757774),(494,12483526683),(499,129205234262192),(500,103366643630194),(503,136904365981810),(505,213858971246598),(508,136905372663886),(513,1630361895557636173),(516,113259361599510),(521,11806974655895244832800),(527,9187591072521666699480),(530,35737886392352),(531,136904365998194),(533,1515613),(537,36574175444400737622622240),(539,13577348635934797389872),(540,517946396431958042),(541,56630755057686),(542,58830449360938),(543,9150512907648506642489),(547,5906153494),(553,14765236338),(554,35738154893344),(557,1121528814138654798),(559,12987016787981905428497),(561,111229292841236410800152656),(562,123155504037921),(566,1802419),(569,8634076139426088837262),(570,123709823844512),(571,999899733798363233),(572,8855301948774091194429),(574,292766964819165209),(577,2914878330061172637728),(578,517973337956999210),(580,1035891143462445098),(584,16644833369),(585,108203325485551235583762470),(587,999912930017943567),(593,136905708339416),(608,544997684231733304),(611,12953297041),(613,12323506031602050916366),(616,26038599720),(620,3449143),(621,837732756368056342),(622,3514655),(623,3547451),(624,544997684231807032),(625,2398342472750273396758),(627,113811265994887),(633,213310893555784),(635,26374144040),(641,418880949934686236),(644,9150666030035837517881),(645,134156593627341),(647,9187559541275551695048),(651,3547447),(654,129207784136843),(655,222659225526348),(659,3547457),(662,4464621029226359218201),(664,224306882355276),(667,3514703),(671,3514711),(677,990858442837327897),(679,3449191),(680,3481959),(682,3416427),(683,3481963),(684,129205166981262),(688,1765440743427858438),(689,927847086018904097),(692,3449203),(716,1013431976445870237),(718,12886179873),(779,105563586494497),(792,8486340029205837258813),(807,1013431975707648145),(809,131955220553809),(811,123158188392481),(815,11437526296992653131814),(827,15101305032),(831,3408064),(833,16376365213),(839,16510623951),(849,8634076139426088599690),(852,15839223978),(857,160950038792278780001248165894),(859,129205167063182),(860,127005405356167),(862,16712130787),(864,1933532),(865,1035927981263085710),(871,188028702883910),(875,136904298930380),(877,8634112159971199967296),(879,9150598492535645274264),(895,1288061931168702486),(896,85772108693537),(897,129207784562893),(902,123708951240857),(904,1396179110363332663),(907,123708011675801),(909,157233854021658),(910,13208413754460270772294),(913,170428060852274),(914,1108012517094449287),(915,129207784562827),(924,16711999710),(927,1035951069798907937),(932,1288072926284922897),(937,504463086749843496),(939,106115489833105),(940,12550750362),(950,16711909563),(956,13208413748962376736809),(958,157233854021646),(960,130306356682952),(968,16711925943),(973,11811512335),(974,224854087524358),(977,8671005645374336647302),(980,9113777068031323283598),(987,1058470171071963274),(988,12953321625),(990,2877773149089082458118),(991,103366643761299),(992,12550619275),(999,129207784546474),(1000,102815814008966),(1010,131954348875936),(1012,16108044473),(1013,1013431976714305625),(1019,136905305702579),(1026,1116994972370542650),(1029,9150670557824788332711),(1033,8634076139426289926282),(1037,12953297049),(1043,128655344140454),(1046,11811479567),(1052,129758144512187),(1054,13872496542763753201720),(1061,11437499272096421175318),(1062,12550815898),(1070,544988887400448032),(1071,66498447197151379519078544),(1075,12215058455),(1077,10201727009),(1078,102266795671575),(1079,170428060852262),(1083,544971292731113504),(1084,106115489857681),(1089,265736569955246086),(1090,53330676514872),(1095,8117436690525116932250),(1096,213858702778378),(1097,16174817459),(1109,1490967),(1110,10470252679),(1114,102814874558598),(1121,1288061931168702478),(1125,16174817440),(1141,13577920662914649129008),(1148,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x169402f83f100b1 0xf4202cc5c90b8e 0x10a41ca829f04fa 0x209c037c80b000e) (w 0x10b438880590baa 0xc1c26c80ed09ba 0x1c0308425034e 0x9141248247002a)) (q (w 0xb409486110096 0x6fc11840158bc6 0x4543cd88c280b3 0x69c07684dd0b86) (w 0x96c0374061876a 0x12c2ea81a7104e 0x541da825700c2 0x184416985210bc6))) (q (q (w 0x65416040158252 0x83c12f843704c2 0x16dc2d9806187d6 0x4fc2cc406f8422) (w 0x1c2e380a786f6 0x29c03084788153 0x1c200806f0152 0x16cc1ca854a80c3)) (q (w 0x9a42d2406f8b8e 0xfc402f40a988f2 0x119c41e82250b6e 0x1bc05483950966) (w 0x3b426e82d30aea 0x10941238249048a 0x11e402980c280df 0x4fc3f582788153)))) (q (q (q (w 0x18403780a9072a 0x1c169855f0492 0x45407e88c280c3 0x90a037c0ed09ba) (w 0x1b041dd80fd8832 0x1bc02083950286 0xfac0d781a90b1e 0xb4c2af85b70b66)) (q (w 0x1be003820f0422 0x30e2e581af0185 0xe400781bf0305 0x1bfc4618079031a) (w 0x137c07684dd022a 0x29c06141158606 0x11541da806f022a 0x54308840100c2))) (q (q (w 0x1c2f1804b005a 0x12e428f832480c3 0x55c1ca84190836 0x16dc2d98041086e) (w 0x5c2b040418b6a 0x29e27b871d00df 0x18c42e483c10926 0x824183854f08f2)) (q (w 0xfac130411f841e 0x5ac17a86090c1a 0x83c12f8041023e 0x914169855f0422) (w 0xf32020c2470492 0x124c1e084f700de 0x18c42e483eb035a 0x50c185406f88f2))))) (q (q (q (q (w 0x16840d5805e823f 0x167a02fc5b7023e 0x3f425c411f823e 0x20f41af8467076e) (w 0x14c08f83eb0982 0x1c44037839500be 0x137416985750abe 0xc1c2a784d901da)) (q (w 0x10941238249048a 0x183202fc0070082 0xee4304835f0982 0x17c0548395027e) (w 0x10600382490082 0xf0424980d3014d 0x17e2da85b70b66 0x38c03c80590229))) (q (q (w 0x83c18184df0186 0x1b0202cc3b508aa 0x5ac1dc83750f02 0x1641ca813f03ee) (w 0x95c108820f00be 0x1840208455076a 0x54308804b0bc6 0xc1c2a782d30a42)) (q (w 0x1c016867f0aaa 0xbd402840158bde 0x12e1ca84528083 0x2d4441815b0cbd) (w 0x95c27181910456 0xb4c29088770412 0x1752028c30709b2 0x18443048051004a)))) (q (q (q (w 0x14600a802d0bc6 0x1940d681a90d65 0x9403e40598906 0x562f78051002a) (w 0x1a400a405186a6 0x562f7800700a2 0x167408e8099008d 0x1c39c8014808f)) (q (w 0x17e003873880a3 0x44c2a1817f0715 0xe9c05d810f067e 0x3dc2ea80e706da) (w 0x196033810080c3 0x54033c0070f21 0x164030811680d3 0x17ec2ea860d00ca))) (q (q (w 0x178c07684dd0ca6 0x16603480510232 0x52030c8ab0501 0x166003805900b6) (w 0x34c22b832d0245 0x120c0de83c1003e 0x18242fd85d50c16 0xc1c2b484d90bc6)) (q (w 0x1a4028867f0aaa 0x1842fd401f80b2 0x181c0348051003e 0x32c06981e8803f) (w 0x5bc04940518782 0x14602880e880b3 0x342030c00700b5 0x1364204884b0406)))))) (q (q (q (q (q (w 0x5bc0224069860e 0x39402c8108808b 0x3c419984d9006e 0x2e40de8273060e) (w 0xd44263859a80b3 0x3b426e840900ee 0x2342ea406f8172 0x7ca037c06f00ef)) (q (w 0x6f442580e5008a 0x4c10b85a9008b 0x84c09b805706be 0x1364076853f028a) (w 0x18441ee8037060e 0xd9c0634013800e 0xccc30880130c0e 0x2e403783cb01e2))) (q (q (w 0x3c424b836c8027 0x1ce40094057800e 0x1c07a8077000e 0x1be14186ce8027) (w 0x51412c8395111d 0x16bc05580dd07ba 0x1e630886070e1a 0x47413a81b306d5)) (q (w 0x178c42582030127 0x21405c830709b2 0x24a053c013011a 0x84c43540a98442) (w 0x7fc10183dd01a2 0x29c05c811d1096 0x4c042830709b2 0x2ae2f18007011a)))) (q (q (q (w 0xf7205dc0070425 0x9542e040c3859e 0xd7c1de82f505ba 0x1141388017088e) (w 0x38c07382030212 0x9cc29b84d90222 0x474076830703fe 0x23404281bd0172)) (q (w 0x4c05580a7000e 0x206c2de40178796 0x2ae09381210b52 0x1654068820309b5) (w 0x2e405380170156 0x4e009808d010a 0x4240ac81b50291 0x9cc26c84df0406))) (q (q (w 0x2e408e83070606 0x5e0468085037a 0x4e003801301e9 0xbfa053c20304ed) (w 0x140c30884030782 0x106410180c5107a 0x12cc25a846308ce 0x8641c2833f06be)) (q (w 0x1d5c2cd830908be 0x182430683dd04b2 0x15d42af854701c6 0x4c193855505a6) (w 0x34e40d85c6818b 0x3b426e80c50e35 0x316303860b00ee 0x7fa069c0d30e7d))))) (q (q (q (q (w 0x206c2e640e38172 0x80c27080a903d6 0x16da074c1250126 0x4ac0748093043e) (w 0x314303812501a6 0x10ac19140938026 0x1d5c2cd830908be 0x151c30683dd04b2)) (q (w 0x60a062c60705a6 0x10e40588039031e 0x1754069c00f0792 0x3b419984dd022e) (w 0x3140498401011a 0x3a6062809e8127 0x17642ed81050bb9 0x16c009808d01d2))) (q (q (w 0x175a049c0070126 0x23419980930172 0xdc40214093818a 0xf7440d80268087) (w 0x29c0f840278126 0x68c0bd8159078e 0x29e18384d90342 0x29c0d987b908c9)) (q (w 0x2e4064805d023a 0x24c013808d010a 0x1c41eb40278c0e 0x7ca038c0070636) (w 0xc1c26c80f1105a 0x9c0da81bd0172 0xbd4248836c8127 0x3c402e800d07ae)))) (q (q (q (w 0x23404980b900b6 0x1c0098027036a 0x24e0698116801b 0x36303800d00ed) (w 0x34013811d1195 0x234436400d8bc6 0x201429685a8804f 0xd4416782130bd6)) (q (w 0x173c2f3800d004e 0x4c04680ed09ba 0x76443c4077800e 0x16540a680a781a2) (w 0x1dc2f080270e92 0x17a400680ed09ba 0x1de04688aa804f 0x1e2024c0bb0091))) (q (q (w 0xcca03cc00d0742 0x9c00680790186 0x1e604685d500ee 0x34046870d10cd) (w 0x14b2024c00d0092 0x182430885af0336 0x16c02485d50c1a 0x1c03c8013011a)) (q (w 0x23403485d48093 0x9c0248077001a 0x182401785fa804f 0x12403b80270026) (w 0xf740a288ca804f 0x1754013809f001a 0x9343474027811a 0x38c061824c805f))))))) (q (q (q (q (q (q (w 0x21408e800d097e 0x1c009808d004e 0x132c2fd40498bc6 0x80c07180d10222) (w 0x14dc28b85e31096 0x3402480ed0606 0x21405c8013023a 0x178a024c08d004e)) (q (w 0x5e0138049002e 0x9c08e80a70019 0x16e05585948093 0x5ec36180d70349) (w 0x17438b8245078e 0x21ac02583dd0192 0x474006804900b6 0x23401380850172))) (q (q (w 0x219a006c013002e 0x1c1db401381c2 0x9e00382ea802f 0x1b7a024c00705e1) (w 0x1c327404b800e 0x1a6003881280b7 0x203bc007071d 0x1c3514001800e)) (q (w 0x27e003829e80f3 0x11da053c00708e5 0xd7c21d4007800e 0x47409c859c8157) (w 0x31600680148187 0x222068c00d0bdd 0x1c6c3be872302ba 0xc542f385e900a6)))) (q (q (q (w 0x21bc38883030a2e 0x14e16a83030a2e 0x1834298841d0481 0x1ef430380c71106) (w 0xdc07280110f3a 0x1c6c3be80b90212 0x14c10285e305aa 0xc54169855f01a2)) (q (w 0x31403083030a2e 0x344006801e80a7 0x4c4303405380a6 0x220a029c05301a2) (w 0x1df4084871b0022 0x30401e83b5048e 0xc0c26f8517062a 0x178c060803d840a))) (q (q (w 0x306200808981a2 0x1b5c067805b0c2d 0x30402dc0c306fa 0x18402980c5001a) (w 0xfcc0494053818a 0x138c0c880b509a2 0xc0c18a8885084a 0xb54381845a8127)) (q (w 0x2d613180c500a6 0x2d605a80610189 0x14a038c1b700e1 0x18413180b501f2) (w 0x340168053818a 0x91c0b68020816b 0x145c22a842503da 0x14a010c1bd0606))))) (q (q (q (q (w 0x77a029c0b500be 0x39c022856b0782 0xc5405c871b07e6 0x15a40de83030a2e) (w 0x443058045860e 0x145c18a877d0212 0x31424580530606 0x341a980118bc6)) (q (w 0x1804031861a816b 0x151c30a86210c46 0x1872060c2d30abe 0xc9c2aa854f00a2) (w 0x1802028c3070ad2 0x4b430e40cf819a 0x16cc05d85c681a7 0x2ee0108207017e))) (q (q (w 0xc543be82150089 0x50c04c40458606 0x31424580448133 0x2d406880bb0112) (w 0x33c31040458bc6 0x14406685fa8113 0x17bc04480c50916 0x3402985e3008a)) (q (w 0x3402d8014808b 0xb200ac045016a 0x5402f8015001a 0x14c3fb83a2802b) (w 0x1cc1e2402d802a 0x5402980c5005a 0xb61b380d8802b 0xd7c04580b900ad)))) (q (q (q (w 0x31400a801f003a 0x762f2800d0bbe 0x56c06580930c29 0xc0c28b81ed0042) (w 0xf400fc3270aaa 0x10b4062848b003a 0x7a2010c053002a 0x137c1e080db01d6)) (q (w 0x15a40de854f0606 0x7201ec205060e 0x7c010803d00b2 0x54245842d00a6) (w 0x184068801d018a 0x11b41d1401d818a 0x14c1e2801106f2 0x4600e80c5002a))) (q (q (w 0xfd418e86d70945 0x5400e801108fe 0x3402d4011818a 0x360628011016a) (w 0xfbc03f8343084d 0xf14006801182f2 0x142a00ac0c500a6 0x1ca00ec27b0696)) (q (w 0x362ea8015001a 0x3600680670189 0x5603c80690525 0x600080070415) (w 0x32003c2fd0069 0xc4006401f844e 0x176c28481508043 0x9a018c00d04ba)))))) (q (q (q (q (q (w 0x52c15582830082 0x17d42fc86db012a 0x1d4a013c3310aa2 0x95c125843d057a) (w 0x18840698779090a 0x176c30e86250b96 0xcc42a882d30a42 0xf61268080806b)) (q (w 0x32020c1c10019 0x5d40064045838e 0x14e129800c80a3 0x3202bc1870019) (w 0x8f400640598472 0x22611f800c80ff 0x32045c1850019 0x8d40064093849e))) (q (q (w 0x2d611b800c812b 0x3205dc76d0019 0x1f0400640bf8f7e 0x32e00f8180818b) (w 0x32066c7e50019 0x156400640cf8f6e 0x34e426800c81a3 0x3206bc8b50019)) (q (w 0x1aa400640d987d2 0x38641c800c81b7 0x32071c3e70019 0x1adc00640e58826) (w 0x3a63ac800c81cf 0x32075c1c30019 0x2cc00640f18752 0x8e011800c8167)))) (q (q (q (w 0x3207ac3870019 0x1f440064005800a 0x3e647c800c81ef 0x32026c04d0019) (w 0x13c00640fd8f46 0x36083800c809f 0x176a00fc01f00d9 0xe4065406d8e36)) (q (w 0x32e3f481f88073 0x1d4273802900f1 0x17bc12b85d48053 0x4061818527048a) (w 0x184401e802101b2 0x17da083c02106a6 0x69c01440318062 0x176c01a887701ae))) (q (q (w 0x15c0bd80b3012e 0x5ec01080270c22 0x1ba013c057020e 0x45c02e807906ce) (w 0x14fc18183150166 0x2e407d403581da 0x1b4051833306ce 0xc0c18a80dd0666)) (q (w 0x29a013c027020e 0xa9c08d828300ba 0xc541b380570172 0x21406e86110606) (w 0x332013c107004e 0x69c475406f81d6 0xb4c080855f01c6 0x1bc20a8419000a))))) (q (q (q (q (w 0x37401a8263082e 0xd60138005020e 0x14080805100fd 0x16013803501e2) (w 0x16002802106a5 0x21742338385096d 0x15d42178431044a 0x21dc104841905a6)) (q (w 0x17543068611004f 0x8406084890bde 0x41c0bd8057016a 0x14740674035800a) (w 0x404019807e80a3 0x98c02880350c22 0xd60108107000a 0x10fc10480630bb1))) (q (q (w 0x149c20085ef01ca 0xb4c2af85470606 0xc5400685dc80c7 0x18c018400d8606) (w 0x36002800d0042 0x22443de82ad09e5 0x101c219803b06de 0x155c01382090162)) (q (w 0xb4c05b80430662 0x6a401c4027801e 0x3c43b80b1004e 0x3c08285d8801f) (w 0xc0c18a8333022e 0x1b406081010bde 0x843088303062a 0x3740068035000a)))) (q (q (q (w 0x241d7400d820e 0x17ec041860c8013 0x2140108008801f 0x163038005001a) (w 0x13c004c0dd00f9 0xa44035860c801b 0x2c0148283034e 0xdc1b2801500f2)) (q (w 0x2e43be80c700ba 0x1754181831505a6 0x184006807d0166 0x14406280ce8017) (w 0x9e04086bd001b 0x17ec306810b0c11 0x14fc01f836506c2 0xb4c07685470a6e))) (q (q (w 0x9c1e280110016 0xd4a005c0050016 0x181c00580050152 0x15c21180da800b) (w 0x98c006400b800a 0x17bc104802c8023 0x14c06c40278c22 0x2e419980dd0053)) (q (w 0x2f2016c03d0baa 0xb416a83f906be 0x232c32b4031800a 0x140388031023a) (w 0x8401385d48063 0x37c2a940278c0e 0xf04142801f02e2 0x22ac3be8065050e)))))))) (q (q (q (q (q (w 0x17542fd86090c16 0x28419885510a7e 0x181c0768303062a 0x9c030848b085a) (w 0x2e0058031000a 0x2c08e88cb06a5 0x14c03f4005800a 0x8c39380f90017)) (q (w 0x341318057000a 0x36002802504c6 0x1430380230139 0x154404185fa803f) (w 0x166a013c60d0662 0x195c00085fb000e 0x23401386110002 0x181c00f800d000a))) (q (q (w 0x140338005004a 0x1601780108003 0x40a003c03d0051 0x2640dc400d80ba) (w 0x7e07e80e7115a 0x3bc0eb83950d05 0x3c2013c0bf00fe 0x6c068402980ae)) (q (w 0x4c19940198032 0x140004013861a 0x40108046800b 0x3fc03f401b805a) (w 0x21bc0dd82030702 0x174068815903e6 0x15c18180c90a2e 0x21408e80b901ba)))) (q (q (q (w 0x167406b801901ea 0xb4002804f0052 0x1dc1af80ae800b 0x2ac23a401982aa) (w 0x642b183cf01aa 0x1674042811d0172 0x12c1b9885e8033 0x1c5c0ee81db0e02)) (q (w 0x16405a887904e2 0xb400080f1023a 0x1c01e8005078a 0x4016801b0032) (w 0xb8c2568016800b 0x1b5c027801f004e 0x1f3c0708011056a 0x40028057082e))) (q (q (w 0x9fc079400784c6 0x19dc367850f06be 0x3403c80690506 0x3b429f8001000a) (w 0x360598021000e 0x46044810d05a1 0x18342d781af0135 0x44122847d076a)) (q (w 0x8400385d50bde 0x3400940078002 0x1e00380dd0002 0x1b5c24d84990039) (w 0x107c0a780ba801b 0x14040800d03c2 0x18400380210002 0x8402d4007800a))))) (q (q (q (q (w 0x160008005000e 0x1c9c07c80570015 0x4001802504c6 0x98c0124003800a) (w 0x13c001800500a2 0x1402080d28007 0x540ce80ca800f 0x1401180f70122)) (q (w 0x1c02c808b0006 0xc1988551001e 0x742001c005004a 0x360d181f9034e) (w 0x79423d84ab013d 0x7d407b82cb011e 0x2940068163032e 0x149c08b833300ba))) (q (q (w 0x17bc076830309ba 0x2d402c80dd07a6 0xc040808d010e 0x600280070002) (w 0x1400080410015 0xca000c00500ce 0x3a40698057012a 0x24c44980888007)) (q (w 0x1ea402440058006 0xa3c03a872507c6 0x114069400782ce 0xc000800701ee) (w 0xa32003c057039a 0xa84303400b87ee 0x17bc104807b0a9a 0xac133400d8172)))) (q (q (q (w 0x2c33b85d5001a 0x1141c280f702ce 0x734001800108da 0x34c003800500ae) (w 0x1ae402680f6800b 0x21c09d8657036e 0x4002811d1196 0x403980e90006)) (q (w 0x30c30340038012 0x2e409880ad06be 0x21418380210bde 0x15400080730006) (w 0x805f0002 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1393 u95 95),Z2700,Z4109⟩,⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z3051 127),Z403⟩,⟨Z706,Z2025,Z3496,Z706⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z2271 u107 107),Z3880,(R (R Z1044 u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1433 90),(R (R Z2779 u50 50) u62 62),Z4158⟩,⟨(R u90 Z488 90),(R u98 Z1836 98),Z3112,(R u90 Z488 90)⟩,⟨(R u15 Z779 15),Z2054,Z3614,(R u15 Z779 15)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2435,Z3914,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1497 u95 95) u125 125),Z2898,(R u65 Z221 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1917 34),(R u63 Z3269 63),(R (R Z560 u79 79) u107 107)⟩,⟨Z817,(R u34 Z2134 34),Z3745,Z817⟩,⟨(R u90 Z1262 90),Z2499,Z3949,(R u90 Z1262 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1629 u31 31),(R Z2961 u125 125),(R u15 Z305 15)⟩,⟨(R u15 Z620 15),Z1986,Z3341,(R u15 Z620 15)⟩,⟨(R (R Z940 u17 17) u23 23),(R u43 Z2224 43),Z3829,(R (R Z940 u17 17) u23 23)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2642 u119 119),Z4053,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1401,(R (R Z2726 u55 55) u61 61),(R (R Z4127 u45 45) u109 109)⟩,⟨(R u1 Z423 1),Z1778,(R Z3068 u107 107),(R u1 Z423 1)⟩,⟨Z719,Z2031,Z3517,Z719⟩,⟨(R u87 Z1065 87),Z2344,Z3884,(R u87 Z1065 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1452,(R u126 Z2793 126),(R u65 Z130 65)⟩,⟨(R u15 Z517 15),(R u98 Z1840 98),(R Z3123 u128 128),(R u15 Z517 15)⟩,⟨(R u15 Z783 15),Z2064,Z3620,(R u15 Z783 15)⟩,⟨Z1197,Z2462,Z3924,Z1197⟩⟩,⟨⟨(R u65 Z232 65),Z1503,(R (R Z2907 u119 119) u128 128),(R u65 Z232 65)⟩,⟨Z588,(R u98 Z1937 98),(R u63 Z3273 63),Z588⟩,⟨Z821,(R u98 Z2152 98),Z3762,Z821⟩,⟨(R u90 Z1268 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3956,(R u90 Z1268 90)⟩⟩,⟨⟨(R Z323 u23 23),Z1646,Z2968,(R Z323 u23 23)⟩,⟨(R Z643 u45 45),Z1999,Z3452,(R Z643 u45 45)⟩,⟨Z963,(R u43 Z2230 43),Z3837,Z963⟩,⟨Z1343,Z2647,Z4061,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1413,Z2745,(R (R Z4131 u45 45) u109 109)⟩,⟨(R u65 Z443 65),(R (R Z1794 u97 97) u107 107),(R Z3093 u59 59),(R u65 Z443 65)⟩,⟨(R u15 Z726 15),Z2042,Z3572,(R u15 Z726 15)⟩,⟨(R u18 Z1087 18),(R u126 Z2369 126),Z3896,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1471 u31 31) u61 61),Z2875,(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z524 15),(R (R Z1877 u33 33) u45 45),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u15 Z524 15)⟩,⟨(R u15 Z787 15),Z2100,Z3641,(R u15 Z787 15)⟩,⟨(R Z1205 u23 23),Z2472,Z3931,(R Z1205 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1532 90),Z2922,(R u65 Z239 65)⟩,⟨Z598,(R u98 Z1948 98),Z3321,Z598⟩,⟨(R Z825 u79 79),(R u98 Z2161 98),Z3789,(R Z825 u79 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2619 u55 55) u59 59),Z4035,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z1655 u95 95) u128 128),(R u90 Z2995 90),(R u87 Z336 87)⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2009 u119 119),Z3464,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z974 18),Z2240,Z3849,(R u18 Z974 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2656,Z4070,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1426,Z2753,Z4139⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z3100,(R u65 Z450 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2046,Z3589,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u87 Z1158 87),(R u126 Z2375 126),Z3906,(R u87 Z1158 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1490,(R Z2882 u55 55),(R u1 Z206 1)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1903 u97 97) u109 109),(R (R u126 Z3229 126) u128 128),(R u43 (R u15 Z531 15) 43)⟩,⟨Z796,(R u34 Z2119 34),Z3706,Z796⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z2484 u128 128),Z3938,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u126 Z1542 126),Z2940,(R (R Z296 u66 66) u86 86)⟩,⟨Z615,(R (R Z1979 u47 47) u55 55),Z3333,Z615⟩,⟨Z917,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3813,Z917⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2635,Z4044,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z398,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 (R u90 Z3004 90) 126),Z398⟩,⟨Z693,Z2016,Z3489,Z693⟩,⟨(R u18 Z985 18),Z2266,Z3861,(R u18 Z985 18)⟩,⟨(R Z1388 u95 95),Z2690,Z4077,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R (R Z2721 u55 55) u61 61),Z4110⟩,⟨Z404,Z1746,(R u127 Z3055 127),Z404⟩,⟨Z710,Z2027,Z3498,Z710⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2273 u107 107),Z3881,(R (R Z1046 u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1436 90),(R u126 Z2781 126),Z4160⟩,⟨(R u90 Z497 90),(R u98 Z1837 98),(R Z3118 u128 128),(R u90 Z497 90)⟩,⟨(R u15 Z780 15),Z2055,Z3616,(R u15 Z780 15)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2458 u47 47),Z3916,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),Z2901,(R u65 Z225 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 Z1922 34),(R u63 Z3270 63),(R (R Z561 u79 79) u107 107)⟩,⟨Z818,(R u98 Z2145 98),Z3749,Z818⟩,⟨(R u90 Z1264 90),Z2525,(R (R Z3951 u45 45) u109 109),(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1630 u31 31),(R Z2963 u125 125),(R u15 Z309 15)⟩,⟨(R u15 Z621 15),Z1988,Z3385,(R u15 Z621 15)⟩,⟨(R u87 Z960 87),(R u43 Z2226 43),Z3830,(R u87 Z960 87)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2643 u119 119),(R (R Z4055 u45 45) u109 109),(R u90 (R u82 Z1334 82) 90)⟩⟩⟩,⟨⟨⟨Z88,Z1402,Z2732,(R (R Z4128 u45 45) u109 109)⟩,⟨(R u1 Z424 1),Z1779,Z3071,(R u1 Z424 1)⟩,⟨Z720,Z2039,Z3521,Z720⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2354 u45 45) u62 62),Z3885,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z172,Z1453,(R (R Z2802 u86 86) u114 114),Z172⟩,⟨(R u15 Z518 15),Z1852,(R u126 Z3220 126),(R u15 Z518 15)⟩,⟨(R u15 Z784 15),(R u43 Z2067 43),Z3632,(R u15 Z784 15)⟩,⟨Z1199,Z2463,Z3925,Z1199⟩⟩,⟨⟨(R u65 Z233 65),Z1514,(R (R Z2909 u119 119) u128 128),(R u65 Z233 65)⟩,⟨Z590,(R u98 Z1942 98),(R u63 Z3274 63),Z590⟩,⟨Z822,(R u98 Z2154 98),Z3763,Z822⟩,⟨Z1273,Z2594,Z3957,Z1273⟩⟩,⟨⟨(R u87 Z329 87),Z1649,(R (R (R Z2990 u26 26) u50 50) u62 62),(R u87 Z329 87)⟩,⟨Z650,(R Z2005 u119 119),Z3460,Z650⟩,⟨(R (R Z967 u81 81) u84 84),(R u43 Z2231 43),Z3842,(R (R Z967 u81 81) u84 84)⟩,⟨Z1344,Z2652,Z4063,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u90 Z1421 90),(R (R Z2747 u119 119) u125 125),Z4135⟩,⟨(R u65 Z446 65),(R (R Z1796 u97 97) u107 107),(R Z3094 u59 59),(R u65 Z446 65)⟩,⟨(R u15 Z735 15),Z2043,Z3575,(R u15 Z735 15)⟩,⟨(R u18 Z1089 18),Z2370,Z3901,(R u18 Z1089 18)⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),Z2878,Z194⟩,⟨(R u43 (R u15 Z525 15) 43),Z1881,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u43 (R u15 Z525 15) 43)⟩,⟨Z790,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3670,Z790⟩,⟨(R u87 Z1216 87),Z2474,Z3934,(R u87 Z1216 87)⟩⟩,⟨⟨Z244,(R u126 (R u90 Z1533 90) 126),(R (R Z2933 u59 59) u61 61),Z244⟩,⟨Z607,(R u98 Z1950 98),Z3325,Z607⟩,⟨(R Z827 u79 79),(R u43 Z2179 43),Z3800,(R Z827 u79 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2620 u55 55) u59 59),Z4038,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z1656 u95 95) u128 128),(R u126 Z2997 126),(R u87 Z342 87)⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2010 u119 119),Z3465,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z981 18),Z2261,Z3854,(R u18 Z981 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2673 u50 50),Z4073,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,Z2756,Z4153⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z3105,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2047,Z3591,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u87 Z1161 87),(R Z2377 u109 109),(R (R Z3908 u45 45) u109 109),(R u87 Z1161 87)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1494 u95 95),(R Z2883 u55 55),(R u1 Z207 1)⟩,⟨(R u43 Z532 43),(R u34 Z1910 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u43 Z532 43)⟩,⟨Z814,(R u34 Z2122 34),Z3716,Z814⟩,⟨Z1235,(R Z2485 u128 128),Z3944,Z1235⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u126 (R u90 Z1545 90) 126),Z2953,(R (R Z298 u66 66) u86 86)⟩,⟨Z617,(R (R Z1982 u47 47) u55 55),Z3335,Z617⟩,⟨Z926,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3817,Z926⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2636,Z4046,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z399,(R u98 Z1735 98),(R u126 (R u90 Z3010 90) 126),Z399⟩,⟨Z700,Z2019,Z3491,Z700⟩,⟨Z1023,Z2267,Z3866,Z1023⟩,⟨(R Z1389 u95 95),(R (R Z2696 u84 84) u114 114),(R (R Z4104 u45 45) u109 109),(R Z1389 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1399,(R (R Z2722 u55 55) u61 61),Z4112⟩,⟨Z405,(R u43 Z1751 43),(R u127 Z3057 127),Z405⟩,⟨Z711,Z2028,Z3500,Z711⟩,⟨(R u87 Z1063 87),Z2329,Z3882,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1439,Z2782,Z4163⟩,⟨Z512,(R u98 Z1838 98),(R Z3119 u128 128),Z512⟩,⟨(R u15 Z781 15),Z2057,Z3618,(R u15 Z781 15)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2459 u47 47),Z3918,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1500,Z2904,(R u65 Z226 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1932 98),(R u63 Z3271 63),(R (R Z563 u79 79) u107 107)⟩,⟨Z819,(R u98 Z2148 98),Z3756,Z819⟩,⟨(R u90 Z1265 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3952,(R u90 Z1265 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z1631 u31 31),(R Z2964 u125 125),(R u15 Z315 15)⟩,⟨(R u15 Z630 15),Z1989,Z3437,(R u15 Z630 15)⟩,⟨(R u87 Z961 87),(R u43 Z2228 43),Z3831,(R u87 Z961 87)⟩,⟨(R u90 Z1337 90),(R Z2645 u119 119),Z4056,(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1404,Z2733,(R (R Z4129 u45 45) u109 109)⟩,⟨(R u65 Z434 65),Z1782,Z3091,(R u65 Z434 65)⟩,⟨Z722,Z2040,Z3524,Z722⟩,⟨(R u18 Z1077 18),(R u126 Z2367 126),Z3886,(R u18 Z1077 18)⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2859,Z185⟩,⟨(R u43 (R u15 Z519 15) 43),Z1855,(R u126 Z3223 126),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u15 Z785 15),(R u43 Z2080 43),Z3635,(R u15 Z785 15)⟩,⟨Z1200,Z2465,Z3928,Z1200⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1527 90),(R (R Z2910 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z592,(R u98 Z1943 98),Z3317,Z592⟩,⟨Z823,(R u98 Z2157 98),Z3764,Z823⟩,⟨Z1274,(R (R Z2615 u55 55) u59 59),Z3959,Z1274⟩⟩,⟨⟨(R u87 Z332 87),(R Z1653 u95 95),(R (R (R Z2991 u26 26) u50 50) u62 62),(R u87 Z332 87)⟩,⟨Z652,(R Z2007 u119 119),Z3462,Z652⟩,⟨(R u18 Z971 18),(R u43 Z2233 43),Z3847,(R u18 Z971 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2653,Z4067,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1423 90),(R (R Z2748 u119 119) u125 125),Z4136⟩,⟨(R u65 Z447 65),Z1799,(R Z3096 u59 59),(R u65 Z447 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2044,Z3578,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R u126 Z2371 126),Z3902,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1478,(R Z2880 u55 55),(R u1 Z200 1)⟩,⟨(R u15 Z529 15),Z1894,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u15 Z529 15)⟩,⟨Z793,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3684,Z793⟩,⟨(R u87 Z1217 87),Z2476,Z3935,(R u87 Z1217 87)⟩⟩,⟨⟨Z275,(R u90 Z1538 90),(R (R Z2934 u59 59) u61 61),Z275⟩,⟨Z612,Z1958,Z3327,Z612⟩,⟨(R Z828 u79 79),(R u43 Z2185 43),Z3803,(R Z828 u79 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2629,(R (R Z4040 u45 45) u109 109),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z1657 u95 95) u128 128),(R u126 (R u90 Z2998 90) 126),(R u87 Z345 87)⟩,⟨(R (R Z670 u79 79) u109 109),Z2011,Z3467,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z982 18),Z2262,Z3858,(R u18 Z982 18)⟩,⟨Z1376,Z2678,Z4074,Z1376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1430,Z2769,Z4154⟩,⟨Z455,(R u98 Z1827 98),Z3106,Z455⟩,⟨Z777,Z2051,Z3596,Z777⟩,⟨(R u87 Z1167 87),(R u127 Z2416 127),Z3909,(R u87 Z1167 87)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1495 u95 95) u125 125),(R Z2884 u55 55),(R u1 Z211 1)⟩,⟨Z541,(R u34 Z1911 34),(R u127 Z3258 127),Z541⟩,⟨Z815,(R u34 Z2125 34),Z3719,Z815⟩,⟨Z1248,(R Z2486 u128 128),Z3945,Z1248⟩⟩,⟨⟨Z300,Z1606,(R Z2959 u125 125),Z300⟩,⟨Z618,(R (R Z1983 u47 47) u55 55),Z3337,Z618⟩,⟨Z937,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3823,Z937⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2640,Z4048,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z401,(R u98 Z1736 98),(R u127 Z3045 127),Z401⟩,⟨Z701,Z2020,Z3493,Z701⟩,⟨Z1032,Z2268,Z3868,Z1032⟩,⟨(R Z1390 u95 95),(R (R Z2697 u84 84) u114 114),Z4105,(R Z1390 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1400,(R (R Z2724 u55 55) u61 61),(R (R Z4124 u45 45) u109 109)⟩,⟨(R u1 Z411 1),(R u43 Z1763 43),(R u127 Z3062 127),(R u1 Z411 1)⟩,⟨Z718,Z2029,Z3505,Z718⟩,⟨(R u87 Z1064 87),Z2342,Z3883,(R u87 Z1064 87)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R u126 Z2787 126),(R u65 Z129 65)⟩,⟨(R u15 Z513 15),(R u98 Z1839 98),(R Z3120 u128 128),(R u15 Z513 15)⟩,⟨(R u15 Z782 15),Z2063,Z3619,(R u15 Z782 15)⟩,⟨Z1182,(R Z2460 u47 47),Z3923,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1502,(R (R Z2906 u119 119) u128 128),(R u65 Z231 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1936 98),(R u63 Z3272 63),(R (R Z564 u79 79) u107 107)⟩,⟨Z820,(R u98 Z2151 98),Z3758,Z820⟩,⟨(R u90 Z1267 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3955,(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z318 15),Z1643,Z2965,(R u15 Z318 15)⟩,⟨(R u15 Z632 15),Z1997,Z3445,(R u15 Z632 15)⟩,⟨(R u87 Z962 87),(R u43 Z2229 43),Z3835,(R u87 Z962 87)⟩,⟨Z1341,(R Z2646 u119 119),Z4059,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1412,Z2736,(R (R Z4130 u45 45) u109 109)⟩,⟨(R u65 Z437 65),Z1791,(R Z3092 u59 59),(R u65 Z437 65)⟩,⟨Z723,Z2041,Z3546,Z723⟩,⟨(R u18 Z1081 18),Z2368,Z3895,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1470 u31 31) u61 61),Z2872,(R (R Z190 u66 66) u84 84)⟩,⟨(R u43 Z522 43),Z1868,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u43 Z522 43)⟩,⟨(R u15 Z786 15),(R (R Z2089 u33 33) u45 45),Z3639,(R u15 Z786 15)⟩,⟨Z1202,Z2468,(R (R Z3930 u45 45) u109 109),Z1202⟩⟩,⟨⟨(R u65 Z238 65),(R u126 Z1530 126),Z2912,(R u65 Z238 65)⟩,⟨Z597,(R u98 Z1944 98),Z3318,Z597⟩,⟨(R Z824 u79 79),(R u98 Z2160 98),Z3787,(R Z824 u79 79)⟩,⟨Z1280,(R (R Z2616 u55 55) u59 59),Z4034,Z1280⟩⟩,⟨⟨Z333,(R (R Z1654 u95 95) u128 128),(R u126 Z2992 126),Z333⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2008 u119 119),Z3463,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z972 18),Z2235,Z3848,(R u18 Z972 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2655,(R (R Z4069 u45 45) u109 109),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 Z1424 90),(R (R Z2752 u119 119) u125 125),Z4137⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),Z3099,(R u65 Z449 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2045,Z3579,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u87 Z1156 87),(R u126 Z2374 126),Z3903,(R u87 Z1156 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1481,(R Z2881 u55 55),(R u1 Z205 1)⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1900 u97 97) u109 109),(R u126 (R Z3228 u125 125) 126),(R u43 (R u15 Z530 15) 43)⟩,⟨Z795,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3686,Z795⟩,⟨(R u87 Z1218 87),(R Z2482 u128 128),Z3936,(R u87 Z1218 87)⟩⟩,⟨⟨Z288,(R u126 (R u90 Z1539 90) 126),(R (R Z2938 u59 59) u61 61),Z288⟩,⟨Z614,Z1965,Z3328,Z614⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3806,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2630,Z4041,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z353,(R Z1658 u128 128),(R u126 Z3003 126),Z353⟩,⟨Z671,Z2013,Z3488,Z671⟩,⟨(R u18 Z983 18),Z2265,Z3860,(R u18 Z983 18)⟩,⟨Z1381,Z2679,Z4075,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1432 90),(R (R Z2778 u50 50) u62 62),Z4156⟩,⟨Z472,(R u98 Z1828 98),Z3111,Z472⟩,⟨(R u15 Z778 15),Z2052,Z3613,(R u15 Z778 15)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3912,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1496 u95 95) u125 125),Z2897,(R u1 Z212 1)⟩,⟨Z546,(R u34 Z1916 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z546⟩,⟨Z816,(R u34 Z2128 34),Z3722,Z816⟩,⟨Z1254,(R Z2487 u128 128),Z3946,Z1254⟩⟩,⟨⟨(R u15 Z302 15),Z1617,(R Z2960 u125 125),(R u15 Z302 15)⟩,⟨(R u15 Z619 15),(R (R Z1984 u47 47) u55 55),Z3339,(R u15 Z619 15)⟩,⟨(R (R Z938 u17 17) u23 23),Z2223,Z3826,(R (R Z938 u17 17) u23 23)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2641 u119 119),Z4050,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z402,(R u98 Z1739 98),(R u127 Z3049 127),Z402⟩,⟨Z703,Z2021,Z3495,Z703⟩,⟨Z1043,Z2269,Z3875,Z1043⟩,⟨(R Z1392 u95 95),(R (R Z2699 u84 84) u114 114),Z4108,(R Z1392 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
