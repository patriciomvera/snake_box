import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2553309 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 6912925767) (lf 62129655578672)) (node (lf 918828892453707914) (lf 26391433527334) (lf 102158438020455122562727954) (lf 136905573990584)) (node (lf 3691175955) (lf 8929061901273685835922) (lf 16980353181) (lf 3244363)) (node (lf 8117414155484147122316) (lf 33539064487979) (lf 128108608430249) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 14564270217) (lf 134706483716307)) (node (lf 79174434898054) (lf 3288719401) (lf 16443449557) (lf 139104597409980)) (node (lf 101715094462613) (lf 16443187381) (lf 106994141352965631956762658) (lf 3260777)) (node (lf 417827) (lf 1548349) (lf 58830449360938) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 16107044954) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 7315497035) (lf 68727597867061)) (node (lf 3422740499) (lf 132503030800529) (lf 66526426882121) (lf 3227925)) (node (lf 3959660571) (lf 828762948696850582) (lf 57731273482311) (lf 9663963152)) (node (lf 1876149) (lf 139100906021045) (lf 68726792478765) (lf 16107462768))) (node (node (node (lf 10403029131) (lf 128658296356966) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 925773) (lf 9298262528114529304756)) (node (lf 10182981059645284720658) (lf 92487031301390908245950482) (lf 50583642456090) (lf 3309867)) (node (lf 102264984453258) (lf 3825541145) (lf 1908841) (lf 85772107743256)) (node (lf 100616656707719) (lf 614467) (lf 139104127393965) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 13423403142) (lf 1085498367919587504)) (node (lf 3154255887) (lf 97318524510375) (lf 5973385299) (lf 68727329366109)) (node (lf 5838659591) (lf 3557187605) (lf 14967087265) (lf 3293523)) (node (lf 1745010702) (lf 32989308665882) (lf 136904835670185) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 827478) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 6107537483) (lf 134156727894226)) (node (lf 1187857) (lf 3288702993) (lf 16443416725) (lf 1958111)) (node (lf 119307280490633) (lf 1499191) (lf 1089997568963535010) (lf 3244397)) (node (lf 1466531) (lf 8389107771) (lf 130307900137643) (lf 12215148598))) (node (node (node (lf 756688309946753158) (lf 15435874405) (lf 756688309946753158) (lf 756688309946753158)) (lf 8633859947400709554314) (lf 7315496973) (lf 139104933028083)) (node (lf 5570453523) (lf 1080961229026295952) (lf 66526426767385) (lf 3178789)) (node (lf 3959644179) (lf 101167352037526) (lf 57181517430822) (lf 102264245534736)) (node (lf 56628003282983) (lf 139100905971869) (lf 110016382146554406048989228) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 925713) (lf 66528305946681)) (node (lf 99516339658901) (lf 133602945179827) (lf 68725718605909) (lf 3162419)) (node (lf 88521223397525) (lf 94300641405253634983526424) (lf 66527500755017) (lf 100065759117336)) (node (lf 127005875364007) (lf 696397) (lf 16175194347) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 5973286983) (lf 1990771)) (node (lf 122891) (lf 792729753094504590) (lf 7852466261) (lf 68727262249020)) (node (lf 100615582834835) (lf 7852236853) (lf 122060556402848) (lf 3342685)) (node (lf 1745010702) (lf 103916399648923) (lf 9150634525732254580904) (lf 10469720092))) (node (node (node (lf 11208417415) (lf 16107044950) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 58829979607051) (lf 133605831098546)) (node (lf 792713258540826760) (lf 7583703057) (lf 47834326425623) (lf 3195139)) (node (lf 7969714099905612644488) (lf 30239992635415) (lf 860261) (lf 3277173)) (node (lf 1384611) (lf 68723570860061) (lf 1071986469458493610) (lf 1335382))) (node (node (node (lf 1006739467) (lf 16107044965) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 15906611405) (lf 139104664576181)) (node (lf 14161191059) (lf 63225610018867) (lf 16711885001) (lf 3309861)) (node (lf 6107389979) (lf 66524279136309) (lf 131407277777063) (lf 9664503824)) (node (lf 56628003266567) (lf 1135011022027194524) (lf 132507057873101) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 63228026200147) (lf 66528238829624)) (node (lf 954862087519248530) (lf 102816619585683) (lf 68725718556701) (lf 3178813)) (node (lf 121506572230797) (lf 136901614297257) (lf 108807456308923179341512744) (lf 10201284632)) (node (lf 8486322024707362447522) (lf 1876169) (lf 16040943791) (lf 12214640694)))) (node (node (node (node (lf 2617368583) (lf 737347) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 7047159881) (lf 63779392733266)) (node (lf 3154239495) (lf 1071952929991475342) (lf 14832804051) (lf 139104664527037)) (node (lf 1253401) (lf 12148170901) (lf 14765719712) (lf 3309923)) (node (lf 10805780625) (lf 103366643826858) (lf 58830516477995) (lf 128653330300956))) (node (node (node (lf 84122371432583) (lf 827482) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 15705137290) (lf 66528306159669)) (node (lf 1204243) (lf 97318524493969) (lf 47834259308566) (lf 3293443)) (node (lf 7969822190145161560200) (lf 30239925518358) (lf 1908965) (lf 3187075)) (node (lf 1482921) (lf 8389107757) (lf 68727060930667) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 16643981413) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 614415) (lf 139104664330421)) (node (lf 12013756563) (lf 63225878470707) (lf 1117012018828214424) (lf 3309863)) (node (lf 102814874558603) (lf 66524279136297) (lf 1071984270166999206) (lf 131951059927056)) (node (lf 88859811120682653817520134) (lf 491576) (lf 130307900154029) (lf 11677769774))) (node (node (node (lf 95118293082253) (lf 136355683172466) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 63227757748243) (lf 136905641107641)) (node (lf 3691192343) (lf 6863008549520194945170) (lf 16980353237) (lf 3227973)) (node (lf 6936696433977169445004) (lf 833265998702641304) (lf 132506789404873) (lf 128653061865496)) (node (lf 3288670247) (lf 125358554317000) (lf 7584194665) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 12482953274) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 5839052807) (lf 132507192107185)) (node (lf 1171471) (lf 26391433527310) (lf 14228807826) (lf 136904768684216)) (node (lf 5838659603) (lf 1482805) (lf 139103053652125) (lf 3342667)) (node (lf 8117414157133615890572) (lf 33539064487963) (lf 136905372803273) (lf 10469269532))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 15638012041) (lf 134706483716275)) (node (lf 95667176464522) (lf 3288719377) (lf 14564368533) (lf 139104597278908)) (node (lf 119307280507029) (lf 12685058197) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 811043) (lf 4094124085) (lf 131407546245347) (lf 11677319203))) (node (node (node (lf 110511187435657) (lf 16241279066) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 761933) (lf 112434528969722038816768052)) (node (lf 5570224147) (lf 797232803100295312) (lf 48934106505241) (lf 3277077)) (node (lf 6107144219) (lf 101167352135846) (lf 57731273482279) (lf 10939924496)) (node (lf 1026919682631073954) (lf 103916399599773) (lf 68727060930637) (lf 16241279011))) (node (node (node (lf 11476770955) (lf 131956831289446) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 630801) (lf 9298276040562678857908)) (node (lf 10182981059645553156114) (lf 92487031319405306755432466) (lf 50583642390554) (lf 3326251)) (node (lf 1286173) (lf 8120639529) (lf 66528037642343) (lf 10200834072)) (node (lf 127005875314855) (lf 680003) (lf 8855504637150434525356) (lf 133052584837166)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 15436669062) (lf 132507124990128)) (node (lf 139279) (lf 131403519221931) (lf 6241820755) (lf 68727329366077)) (node (lf 5838921751) (lf 4094107701) (lf 14967054497) (lf 3342675)) (node (lf 213014) (lf 32989308600346) (lf 9150666052579048063176) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 1876054) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 7181393995) (lf 134156727894194)) (node (lf 26939175854093) (lf 7583703085) (lf 9003002018649834406036) (lf 1949918)) (node (lf 119309428007061) (lf 31339772796967) (lf 1089999767986790562) (lf 3342701)) (node (lf 1859747) (lf 33539064504349) (lf 131407411962027) (lf 12482723875))) (node (node (node (lf 900812294115631238) (lf 15436914790) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 14832738507) (lf 136905641320661)) (node (lf 10134659219) (lf 1080961228892078224) (lf 16711885013) (lf 3195173)) (node (lf 6107127827) (lf 100617260679318) (lf 56631426072614) (lf 9664225296)) (node (lf 56628540153895) (lf 139100905906333) (lf 110016824868412175078228012) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 1728595) (lf 66527500640313)) (node (lf 117108525703317) (lf 102816485367955) (lf 51133398294557) (lf 3277107)) (node (lf 121506840682651) (lf 101717107974297) (lf 66527500754985) (lf 102264782405656)) (node (lf 127005338427527) (lf 11953940565911115726914) (lf 16175194343) (lf 12214362166)))) (node (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 7047028807) (lf 64329148555347)) (node (lf 3154239499) (lf 1071953480082866342) (lf 7852499029) (lf 68727262117948)) (node (lf 100615582834823) (lf 7852171285) (lf 122060556402848) (lf 3318163)) (node (lf 88521223381137) (lf 103916399583387) (lf 9150666052578913616040) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 16241279062) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 99740291233316286277107722) (lf 2007157)) (node (lf 792721505079378060) (lf 91882494582086001678942224) (lf 48384350765126) (lf 3227907)) (node (lf 7969822190145161576596) (lf 30790016974886) (lf 893029) (lf 3309941)) (node (lf 1417379) (lf 4094074909) (lf 1062978719843958954) (lf 737315))) (node (node (node (lf 1812062219) (lf 16108003440) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 15906480269) (lf 134706483601589)) (node (lf 10403111059) (lf 63225878454323) (lf 14564270233) (lf 3326245)) (node (lf 50031738707979) (lf 3825655849) (lf 128108608413863) (lf 15369109520)) (node (lf 56628540137479) (lf 4094107697) (lf 132507057873069) (lf 11677491246))) (node (node (node (lf 9887797121270329483274) (lf 133057014022256) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8707709976289488486540) (lf 63227623530515) (lf 66527433523256)) (node (lf 1237015) (lf 133603213631667) (lf 68725718491165) (lf 3277117)) (node (lf 121508719763613) (lf 136901614297241) (lf 108807751456828358694338600) (lf 10201374744)) (node (lf 8486285992611741450374) (lf 1745101) (lf 16040911023) (lf 15369420854)))) (node (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 14564270279) (lf 63779392733234)) (node (lf 385039) (lf 1450033) (lf 16443416787) (lf 139104664395965)) (node (lf 48932092846103) (lf 16443154611) (lf 1859683) (lf 3342691)) (node (lf 88521156264080) (lf 103366643826842) (lf 59380809351242) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 1876058) (lf 92918464454791) (lf 92918464454791)) (lf 129205167038635) (lf 1679437) (lf 68727329415253)) (node (lf 1812111379) (lf 132503030849705) (lf 1777753) (lf 3326211)) (node (lf 1269787) (lf 101717107957927) (lf 1941733) (lf 3219847)) (node (lf 1876137) (lf 8389107741) (lf 62129722712141) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 16644874360) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 581647) (lf 9298276040563618513108)) (node (lf 14161240211) (lf 63225610002451) (lf 51133398278171) (lf 3326247)) (node (lf 85772310036618) (lf 66524279136281) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 100617059377319) (lf 491568) (lf 139104396091597) (lf 15369355310))) (node (node (node (lf 112710479126669) (lf 138554706460786) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 63228026183699) (lf 136904835801273)) (node (lf 5838675991) (lf 8929061901273753084066) (lf 14832803997) (lf 3260741)) (node (lf 8117288054694580748428) (lf 1116994424628740264) (lf 132506789404841) (lf 131951596797976)) (node (lf 3825541159) (lf 1630279) (lf 62129722695729) (lf 133053121708086))))) (node (node (node (node (node (lf 1204359) (lf 12482986042) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 6912794631) (lf 132507057856689)) (node (lf 1140973579) (lf 26391433494542) (lf 16242073746) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 3825639475) (lf 1135028616360984732) (lf 3162451)) (node (lf 1812127759) (lf 33539064422427) (lf 136905372803241) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 1044953874296258696) (lf 134706483585203)) (node (lf 95667176464518) (lf 7583703087) (lf 16443482325) (lf 139104060407996)) (node (lf 101715094462601) (lf 16443220149) (lf 133606435250403) (lf 3342697)) (node (lf 1368227) (lf 4094124077) (lf 130307900334283) (lf 11678277678))) (node (node (node (lf 110512261177481) (lf 16643981402) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 893005) (lf 112434676543674628493180980)) (node (lf 3422773267) (lf 1080961229026328744) (lf 66526426882073) (lf 3211543)) (node (lf 50029725442059) (lf 101167352135830) (lf 57181517660230) (lf 95667175669776)) (node (lf 1368103) (lf 139100906021037) (lf 68727060930605) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 925769) (lf 2039929)) (node (lf 86321931657363) (lf 102816619602099) (lf 50033282596890) (lf 3211569)) (node (lf 414364153013288980) (lf 8120639513) (lf 62129454243913) (lf 10939990040)) (node (lf 127004935774343) (lf 811075) (lf 9298226494919463764140) (lf 136351119769646)))) (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 1646665) (lf 132507124957360)) (node (lf 3154255887) (lf 96218744414351) (lf 7852433491) (lf 68726792364093)) (node (lf 47832446984199) (lf 7852204085) (lf 14832836769) (lf 3178845)) (node (lf 213006) (lf 32438948806682) (lf 9150666052579048063144) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 15435874390) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 6107521035) (lf 134156727763122)) (node (lf 3288473615) (lf 3288670225) (lf 48934106587207) (lf 3162371)) (node (lf 119309428007049) (lf 31339772796951) (lf 1876069) (lf 3285391)) (node (lf 434221) (lf 68723570860085) (lf 1071986469458690250) (lf 12483584058))) (node (node (node (lf 900812294652502150) (lf 15704342629) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 15906480331) (lf 136905641320629)) (node (lf 10403094675) (lf 1466419) (lf 14564368537) (lf 3227941)) (node (lf 3959644171) (lf 1515577) (lf 131407277777123) (lf 9664380944)) (node (lf 30239724199943) (lf 851282596235411612) (lf 110016824881924623227781164) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 50033618231379) (lf 66528238960728)) (node (lf 810733705035423890) (lf 133603213615283) (lf 68725718605901) (lf 3309875)) (node (lf 86322065875085) (lf 136901614297269) (lf 66528037642313) (lf 10201096216)) (node (lf 127005875298439) (lf 1679561) (lf 16175194287) (lf 12214517814)))) (node (node (node (node (lf 4764803079) (lf 138550948364346) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 729161) (lf 64329148555315)) (node (lf 3154239495) (lf 1071953480082866318) (lf 7852433429) (lf 68726725247036)) (node (lf 83573018345606) (lf 12416622771) (lf 14899970208) (lf 3162467)) (node (lf 10805813401) (lf 102816351084699) (lf 1925227) (lf 15369207836))) (node (node (node (lf 13356032135) (lf 16643981398) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 129206375243915) (lf 68727597867123)) (node (lf 792721505079378056) (lf 97318524526737) (lf 48384350765078) (lf 3260675)) (node (lf 7969822186296669536392) (lf 30790016974870) (lf 958565) (lf 3342709)) (node (lf 1482915) (lf 8389107765) (lf 1071985919098699946) (lf 1335386))) (node (node (node (lf 2885804043) (lf 16241279077) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 1062970472097464460) (lf 139104933028053)) (node (lf 12013723795) (lf 63225475784723) (lf 16711884953) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 3825655833) (lf 131407143526567) (lf 126453501706256)) (node (lf 88858040197222780681601030) (lf 4026990640) (lf 139104127639757) (lf 11677646894))) (node (node (node (lf 95117487743115) (lf 136355548954736) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 63228026216531) (lf 136905641238745)) (node (lf 1677910035) (lf 133602945163411) (lf 12839352759550854397980) (lf 3350935)) (node (lf 121506572181645) (lf 136901614280857) (lf 108807751488355205353373736) (lf 15369175064)) (node (lf 8486322021408760414342) (lf 1876173) (lf 1080995317913796782) (lf 126456051843126)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 15638012103) (lf 63779392602162)) (node (lf 96216999387275) (lf 3288719405) (lf 14295916693) (lf 139104127525053)) (node (lf 396347555212083220) (lf 12685090997) (lf 63229100089443) (lf 3178857)) (node (lf 319523) (lf 103366643761306) (lf 59380809351210) (lf 133051376877596))) (node (node (node (lf 110510650499207) (lf 15435874394) (lf 110510650499207) (lf 110510650499207)) (lf 129204227498123) (lf 630859) (lf 68727329415221)) (node (lf 3422724115) (lf 132503030849681) (lf 66526426882133) (lf 3350935)) (node (lf 1946378259) (lf 101717107957911) (lf 2007269) (lf 83572547584016)) (node (lf 1482925) (lf 95509714816837451367415836) (lf 62129722712109) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 16912449637) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 5033746447) (lf 9298276040563618513076)) (node (lf 14161436819) (lf 63225878437907) (lf 50033349713947) (lf 3162411)) (node (lf 102265051635858) (lf 3825639449) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 96218610196615) (lf 458800) (lf 139104396091565) (lf 126455514972206))) (node (node (node (lf 112711552868493) (lf 138555109113976) (lf 112711552868493) (lf 112711552868493)) (lf 25841409253391) (lf 102157552558725185994768402) (lf 136905574121688)) (node (lf 47830433718279) (lf 8929043885775664726162) (lf 16980353229) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1116994424494424216) (lf 136904835915977) (lf 133051108442136)) (node (lf 7046766631) (lf 5839069255) (lf 7584194609) (lf 136351656640566))))) (node (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 15436677319) (lf 132507124990184)) (node (lf 1140973575) (lf 25841342136334) (lf 1744981) (lf 2072701)) (node (lf 3691175943) (lf 4094074931) (lf 14967087321) (lf 3277139)) (node (lf 1745010702) (lf 32989308665898) (lf 132506789159081) (lf 95667980976156))) (node (node (node (lf 11208302727) (lf 737366) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 1663051) (lf 133605898215603)) (node (lf 95667109314694) (lf 62125695688721) (lf 14832803989) (lf 1139544861982818492)) (node (lf 119307817394325) (lf 16443154581) (lf 1053968771944571042) (lf 3178861)) (node (lf 1400995) (lf 4094124061) (lf 130307900334251) (lf 12214255651))) (node (node (node (lf 110512261243017) (lf 16912449626) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 7315628109) (lf 112434676557187076642734132)) (node (lf 5570256915) (lf 1080961229026328720) (lf 66526426865689) (lf 3293467)) (node (lf 50031738724379) (lf 828762948696850582) (lf 57181517660198) (lf 100065222246416)) (node (lf 30239724216359) (lf 139100906021021) (lf 68726792233005) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 598033) (lf 66528306077785)) (node (lf 99516071190675) (lf 100617462112403) (lf 1810525) (lf 3309873)) (node (lf 414364153013288972) (lf 66524279021593) (lf 62129454243881) (lf 95667712540696)) (node (lf 100617059360903) (lf 630857) (lf 9298240007367613317292) (lf 138550143057966)))) (node (node (node (node (lf 89070240874630) (lf 131953878499386) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 598087) (lf 132506990739632)) (node (lf 3154239499) (lf 131403384971431) (lf 6241853525) (lf 68727262249052)) (node (lf 84023517546404981246148614) (lf 4094074901) (lf 14899970264) (lf 3244381)) (node (lf 180238) (lf 103916399648939) (lf 8855486620552901755048) (lf 10469687324))) (node (node (node (lf 13355835527) (lf 15704342614) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 7181262859) (lf 1099011914909499570)) (node (lf 720655664502898824) (lf 7583703081) (lf 48934106587159) (lf 3187075)) (node (lf 6789122479188201341064) (lf 31339772698647) (lf 827491) (lf 3178869)) (node (lf 10773348927599370633250) (lf 68723570860077) (lf 1071986469458690218) (lf 704547))) (node (node (node (lf 1138699) (lf 15705350250) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 13758980237) (lf 139104664576213)) (node (lf 12013707411) (lf 32439284441139) (lf 136903762026649) (lf 3260709)) (node (lf 6107127819) (lf 3825655861) (lf 128108608643239) (lf 9664413712)) (node (lf 56628540203047) (lf 1135011022429913260) (lf 139104396091627) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 63227757764691) (lf 66528238960696)) (node (lf 954862087250813074) (lf 133602810945683) (lf 68725718605853) (lf 3211577)) (node (lf 121506572230805) (lf 101717107875993) (lf 66528037642281) (lf 10201251864)) (node (lf 6715398561535624495238) (lf 1745097) (lf 16040943847) (lf 12214550582)))) (node (node (node (node (lf 1543626759) (lf 704579) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 860233) (lf 64329148424243)) (node (lf 122887) (lf 1071953480082833550) (lf 14564368595) (lf 139104664527069)) (node (lf 100065692762246) (lf 12685058227) (lf 14899937440) (lf 3260771)) (node (lf 10805813393) (lf 846779546229620890) (lf 59930565173291) (lf 126454307012636))) (node (node (node (lf 7305658333200028598407) (lf 16912449622) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361732267) (lf 13691871370) (lf 66528306159701)) (node (lf 792721505079361672) (lf 132503030849709) (lf 48384350666774) (lf 3285391)) (node (lf 7969822190145161576584) (lf 30790016876566) (lf 1876195) (lf 3252619)) (node (lf 1417385) (lf 4094009373) (lf 1941613) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 614471) (lf 139104933028021)) (node (lf 14161207443) (lf 32439284424723) (lf 136903761928345) (lf 3211559)) (node (lf 102814874558611) (lf 8120639543) (lf 1071984270166999238) (lf 128652524994576)) (node (lf 88859811084653856798556166) (lf 4026990640) (lf 139104127639725) (lf 11677679662))) (node (node (node (lf 112710479093899) (lf 138554572243056) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349415) (lf 50033618214931) (lf 136905641238713)) (node (lf 1677910023) (lf 133603213598867) (lf 12839492372788570325020) (lf 3178821)) (node (lf 121508719730829) (lf 136901614182553) (lf 136905372803303) (lf 126454038577176)) (node (lf 1384489) (lf 1876181) (lf 1974385) (lf 128655075131446)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 15638143177) (lf 63228495937586)) (node (lf 96216999387271) (lf 62125695688749) (lf 14832836821) (lf 139104597410012)) (node (lf 396347555212083208) (lf 12416622741) (lf 106993846205060452603936802) (lf 3228009)) (node (lf 352291) (lf 102816283967642) (lf 59380809154602) (lf 136349911810076))) (node (node (node (lf 110511187370119) (lf 15704342618) (lf 110511187370119) (lf 110511187370119)) (lf 102816082649227) (lf 6241755211) (lf 68727597867093)) (node (lf 1812127763) (lf 132503030833297) (lf 48934106603545) (lf 3244301)) (node (lf 1946378251) (lf 100617327796375) (lf 1892455) (lf 85771570872336)) (node (lf 1876141) (lf 103916399665309) (lf 68726792478797) (lf 16107044899))) (node (node (node (lf 9597722763) (lf 16913309820) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 4966629390) (lf 9150688575524852891828)) (node (lf 7748434236364146507923) (lf 92484965266054652776169490) (lf 50583642456138) (lf 3244331)) (node (lf 102265051635850) (lf 8120639541) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 127005338443943) (lf 581699) (lf 132507057627309) (lf 128654538260526))) (node (node (lf 918828891648401546) (lf 216198623455920142) (lf 102158438002440724053245970) (lf 136905574121656)) (node (lf 47832447000599) (lf 8929061900174174208146) (lf 14832738461) (lf 3342661)) (node (lf 8117414157133615939724) (lf 1531963) (lf 136904835915945) (lf 136349643374616)) (node (lf 3825606697) (lf 6912811079) (lf 7584161841) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fe15882a50e89 0x22060ce81a30a8d 0x62a441c2b10eb9 0x4ec1cd488582a2) (w 0x22262928556910f 0x1b42445c5630cd9 0xfac0d786fd0e26 0xd2c1048344911b)) (q (w 0x22461a68344911f 0x1ca2449c20d0b25 0x172e2e586cd0e6e 0xa0244ac2410531) (w 0x8741ce4897839e 0x79c1a448998276 0x4ec1ce489b8226 0x227e1798398913b))) (q (q (w 0x1e6a450c2a507b9 0xfec25948a3874e 0xf641d38790914b 0x22a60a8818c914f) (w 0x3a455c2270505 0x1ba2456c1a905ee 0xb8436486e98e72 0xd5c19948af835e)) (q (w 0x22ce1d483d69163 0x221a45ac3210cc5 0xc5417c48878742 0x98413286a0916f) (w 0x22ee2e786069173 0x1afe35f87370d81 0xfac38787370df1 0x7a42ac46c189ea)))) (q (q (q (w 0x22f6324862c8e1f 0xe6a45fc5cf0b59 0x1ec400748c1878e 0x55c0ac800e9187) (w 0x1ed63da800e918b 0xfe23d6c7ad001d 0xa4a463c4fd09f2 0x240ae48c983d2)) (q (w 0x14f434f415d82be 0x1ea4007415f8a76 0x232e11a82948f53 0x23363f683571069) (w 0x70a467c1e90695 0x1cec36548d1841a 0xd12377c1af0dde 0x1adc37548d386e6))) (q (q (w 0x70a35bc6cf05c6 0xfaa3d8c82b0f62 0x14f435048d58dee 0x1f340e148d78a76) (w 0x1af436947cd90be 0x19c14c46bd835e 0x36419d800f0da7 0x2366119839d0732)) (q (w 0x234246dc6490d01 0x1a04341853d0c9a 0x14f431548d1834a 0x237e036839891bb) (w 0x6a41a548e18736 0x90414948e3834a 0x239e12085b091cb 0x18aa2e5c5cb035d))))) (q (q (q (q (w 0x14942d748e98c92 0x23b6324867c91d7 0x23be41885771059 0x23c60f485f30ab9) (w 0x20f2479c1e90531 0x1e8247ac86508ea 0xf6a47bc3a9074e 0xe9c3cb48f98776)) (q (w 0xe9c40848fb9016 0x8fc14c48fd8f3a 0x1e1c1dd87e691ff 0x240e2b185489203) (w 0xda642c86ef06d1 0x1aa411f86d30739 0x1bbe3d2800e8da7 0x3c2471c8e3001d))) (q (q (w 0x241606684a702de 0x18a2483c31901e1 0xa52484c5370a7a 0x6940f9490b847e) (w 0x243e106860c921b 0x244629c853d0cfd 0x244e08882f10689 0x16c248ac41f0c19)) (q (w 0x183248bc26104de 0x89c1c549198ac2 0x247615183dc9237 0x183248fc5b70c15) (w 0x83c1614921842e 0x179629d85e49247 0x249618a831d0735 0x1ab2493c25f0385)))) (q (q (q (w 0x436489298e72 0x884114892b835e 0x24be1138286925b 0xd02498c35710dd) (w 0x1ab40004341859a 0x18cc34846ad8d5e 0x24ce31a861c8d5f 0xf6249ac25f0495)) (q (w 0xd5c3bf49378742 0x6940f8493986aa 0x204c11387e483e3 0x24f61ab87ce9277) (w 0x1a4a49fc1cf050d 0x14dc29449418c6a 0x1bc2da45298356 0x1ac2da494380da))) (q (q (w 0xd5c1ee494580d2 0x25262b18672928f 0x1a8a4a5c5cf0b5d 0x1a7a4a6c6330742) (w 0xe6c123494f8b9e 0x254e250865e92a3 0x1a7a4aac6330d45 0xa524abc6a5064a)) (q (w 0xe224acc26104ce 0x89c2cf495b85b2 0x257e2bc860692bb 0x1a924b0c29b0c19) (w 0x1ce43824963894a 0x25962b085448e0b 0x259e3f082a30eb1 0x259a4b4c275054a)))))) (q (q (q (q (q (w 0x16e434a496790fe 0x25b624b850e92d7 0x125c4b7c4990a1d 0xfe24b9c3f912e3) (w 0x84c2c84975893e 0xf324bbc6070c16 0x13441fc497984ce 0x25f60db837c92f7)) (q (w 0x19f434183210cc1 0x2606262867092ff 0xb1e16481b7058d 0x19f434082170b1d) (w 0xd14104890c8593 0x3a4c2c34b1307 0x24a437b47658eca 0x149a37bc3eb0002))) (q (q (w 0x24aa494c5f30be2 0x198a4c3c2cf05ae 0x3a4c4c69b064a 0x14f44bf41b18362) (w 0x11a4420498b8cfa 0xbcc1a5498d8e9e 0x2646179839e931f 0x1a7a4c9c29b0c1d)) (q (w 0x73c41649958942 0x209c0a3878e932f 0x149e29b85269333 0x266e0dd804507f1) (w 0x18a24cec41b0811 0x85c340499f894a 0x1adc0d749a18cfa 0x23ae2f788ea8d6f)))) (q (q (q (w 0x1254224825d1119 0x1a4c34a835f06c6 0x9761ec816502ce 0x18c2224c0fb0315) (w 0xb9c1a249a385e6 0x269631a867085cf 0x269e214842d0ded 0x26a61dd814304b9)) (q (w 0x1a7c18e826f0385 0xf624d5c6811342 0x16e42cd49ad8776 0x26c62bb860c935f) (w 0x14524d9c15109c5 0x11b437b49b58d52 0x12dc2598103136f 0x26de23b89b69373))) (q (q (w 0x26ee26984cd07f1 0x19cc4dec29b1231 0x25ea4dfc36507ba 0x50c271497b8996) (w 0xc941cc49c18856 0x5040c549c38636 0x2cc011804c938b 0x26c0c649c7816e)) (q (w 0x272e179862a9393 0xe7430686990bcd 0x7bc17c81b7040e 0x198a4e6c31b0d52) (w 0x70c34189cf8bae 0xc6c4e681e30676 0x120c2ac86290c62 0x10244ce83ef083a))))) (q (q (q (q (w 0x273629286a90b5e 0x70c4e8c5d30b25 0x27424e9c6530c96 0xba419d81c30d02) (w 0x274c314862b092e 0x70a4e8c20d07f2 0x18a4318831b139e 0x27441f7857d0906)) (q (w 0x155c2af820d03de 0x149435487db0f4a 0x16bc21a806f139a 0x1aa43ed87a50b6a) (w 0xbe24e6c0090a4a 0x18a431882450ca6 0x243d28525139a 0x4cc2538518939f))) (q (q (w 0x18b24e8c4cd0332 0x27561bd8321062a 0x10044ebc4c5096d 0x273c3ee80f90faa) (w 0x1f424ecc7cf0ece 0x50c0c549db8736 0x1044ea89d093bb 0x11a430687e093a3)) (q (w 0x86410889d58d52 0x27464e887450096 0x4c407589dd0f0d 0x2786045818e93bf) (w 0x27444ef81990e8a 0x2408b810b099a 0x1f5c4ec87cf0cca 0x174c0e149d18faa)))) (q (q (q (w 0x2684164831513b3 0x3fc3b349df8d02 0x278e20084b7099e 0x18b44ef84bb0faa) (w 0x1f3c3ed87a50c96 0x27443f249e58fba 0x138a4e7c9cf13ca 0x27464db89a70886)) (q (w 0x15624f2c2451321 0x27a60f189e78af6 0x194c32781c30bce 0x14944e68629047a) (w 0x1aa41f987db0f4a 0x18b44bd89de847b 0xfcc3ed87a50c96 0x27b64e7823d13d7))) (q (q (w 0x15142a5856b03a9 0x1c4c38c86d90a46 0x42408180010d72 0x1f4c3eb81510316) (w 0x165430887d90f46 0x1f5420087d1009e 0xca44f289ed0fca 0x27964e7823d0fba)) (q (w 0x194c327891707a1 0x2314179862d0732 0x1c4c36c48c58d52 0x40fe81d50d72) (w 0x424081854b0a8a 0x1f5c46287d1110a 0x13c3d287a30fa6 0x1b42da851b0652))))))) (q (q (q (q (q (q (w 0x1f743ea84010d52 0x12ec28c423d847a 0x273c11e89e4918b 0x273e0c08786847b) (w 0x1a3c34884ef0742 0x12a425287e713cb 0x1f5c31486330c9e 0x8f4032806f0b4a)) (q (w 0x100425b423d8b6e 0x278a4f6c0ff0b4b 0x14944ef87dd0976 0x192c314862d0faa) (w 0xe7a4f1c7a50fb6 0x27be45686310b4e 0x24404b84c113a1 0x5440c884b70972))) (q (q (w 0x1f4420087d70216 0x1f643d187d313de 0x1e9400780b9090e 0x27463ea87dd0fca) (w 0x130434784ed136d 0x12dc25c8091012e 0x10043eb810b0322 0x18b4319864f0fce)) (q (w 0x1f544e8813b01b2 0x1f643d187d30fba 0x1e9411e800f0b6e 0x91a4e8c9e30fca) (w 0x18c42da88ad04ca 0x275c3b349e38d52 0xbd406f80f30222 0x261206fc7a5001e)))) (q (q (q (w 0x1f5420080df01a6 0x18b432584a90fca 0x1f744e887cf05ea 0x8f400789e30a4a) (w 0x8f41f984370f4a 0x8f61e3878681bf 0x27460f0836f0691 0xe6432989170385)) (q (w 0x263c2d3862d03c2 0xfaa4ebc9a305e6 0x7840e146ff8dfe 0x1f8407983490ba6) (w 0x19c444584b7069a 0x1f6c3d286330ca6 0x27be08584b693c7 0x1d9c3f089d113b1))) (q (q (w 0x151407980fb0ac6 0x18b428d82e9096e 0x1f6c3d289e30c52 0x1a441d889ce93b3) (w 0x70c3f3891704e2 0x194c32784a9094a 0x16dc3ed87a50c66 0x158c2e987e0939f)) (q (w 0x146c17485450386 0x5844e786290c5a 0x44c4e889d70fa2 0x1e944ec84c50ece) (w 0x273e00280030fb6 0x146413884fb0101 0x1d140cc8039015e 0x269c22f80830116))))) (q (q (q (q (w 0x130426284770ece 0x42c25b84b90976 0x10043eb89cf0f9e 0x1f4c4f587e50faa) (w 0x121c1f987d90f46 0x37c00880030d52 0xfcc21b49cf8fba 0x273e06f8003139e)) (q (w 0x70c2f381e513cd 0x155c01a855883cb 0x193c0f281b713a6 0xfcc29286290ca6) (w 0x1e9435480df139e 0x158c2a240df8fb6 0x1aaa4e7c7e10ca7 0x274e31485a38b46))) (q (q (w 0x275e08480970321 0x143a4ecc2451159 0x145a4f1c4a1094a 0x2412349e78332) (w 0xd6c19a49eb85f2 0x50c3c349f181fe 0x27d6250850e93e7 0x18c24fbc0df13c5)) (q (w 0x27dc4e945a38b46 0xe643e840df81be 0x27e625d850e93ef 0x27ee3b380fb096d) (w 0x1f5425d84d50802 0x1f6c18d86630a1e 0x175422887dd13a6 0x274e06f87db07f2)))) (q (q (q (w 0xd144fec0311219 0x274c2d149ff8686 0x62c26d84b88b47 0xe324e9c10b0d1e) (w 0xbcc500c7d102a2 0x18cc10e89d30f9e 0x280e16686290b6a 0x281625d84d513f5)) (q (w 0x1f92503c7db0592 0x146c3118a070ca6 0x280e3ee87e11406 0xd0c503c1c50a95) (w 0x282632681c306e2 0xd0c1a281b913f9 0x282445a866313fb 0x18cc28d89d30f9e))) (q (q (w 0x1004501862d0c62 0x1e942d186a90faa 0x1f9c2ec844d0b6e 0xfe42e887dd0baa) (w 0x168e3eb87db01be 0x27aa501c9f913dd 0x156401a81e313b2 0x70c331857f0aae)) (q (w 0x18a431885b50636 0x17642d185250bde 0x37c1fc844d0baa 0x27da06fc7db0f4a) (w 0x62a2d1c3a10752 0x114428749d98216 0x11ac25987d493d7 0x143c25d84b293ef)))))) (q (q (q (q (q (w 0x28263ea846b08a2 0xfe44bd849b0591 0x1f542008a089417 0x1f743ed80df1416) (w 0xfe44bd896e9413 0x37c3ed8a090ba2 0x2826234874492df 0x145428784d90332)) (q (w 0x1d9a506c45107e6 0x21fc1b28a0f8332 0x12ca508c6010ce6 0x28343f04a138802) (w 0x1f6c4b9496f92de 0x25ca4b7c0df12de 0x37c3ed896f0ba2 0x1f9428d865292df))) (q (q (w 0x18cc25d82c90c56 0x37406889e50966 0x114c24187e701b6 0x1f6c1f985d508a2) (w 0x1f8406f846b0b6e 0x1f743ea84010fae 0x27960cc874492e7 0x180414d89d50a32)) (q (w 0x2836107834893ab 0x12cc26289d50ecd 0x12643f2858b0ac6 0x25cc1fc8a0b092e) (w 0x37c23585b70fb6 0x25bc3ea84010fc2 0x146c2a2496f8fba 0x277c2b0862b12e7)))) (q (q (q (w 0x61427249d58cfa 0x42408189a708be 0x12cc26089df8972 0x1f4c20089d50fca) (w 0x11ac3ec87a50f46 0x1f5c24d8497090e 0x25bc2e883f90faa 0x25be3ee80df0fb6)) (q (w 0xd2a4eac0d70689 0x1aaa505c55f0066 0x285e4b78a158bde 0x156450cc2090d05) (w 0x17640e14a1b8afe 0x176624d864d07f2 0x156250ec2470b69 0xba43154a1f83c6))) (q (q (w 0x26ac3514a218c9a 0x19241fc84970932 0x1be41f549ab8baa 0x288e08583348df3) (w 0x18ac2ab857f0bb1 0x149400280dd0812 0xc4e645d98bde 0x179c13285b5086e)) (q (w 0x14942ec848307e6 0x37c4d5896f0bde 0x176650b87a50fb6 0x26ae2ac80350811) (w 0x285e2b089cd8aae 0x224e2ab88930abd 0xbe2512c3250735 0x18ac2da86a3071e))))) (q (q (q (q (w 0x126c24c843703ca 0x6dc1a4848307e6 0xc00280330372 0x10242c9820d042e) (w 0x224c06f87a5139a 0x25bc29285ef0bb2 0x15dc33e41e58fb6 0x287621b8a1c8bb3)) (q (w 0xc20481ef0abd 0x70c17482ed143a 0x17bc29289cd0af6 0x17441fc849b0c56) (w 0x1f6c3d281e50ba6 0x37e4b7852501be 0xd220f2c6490d3d 0x2404349496f86e6))) (q (q (w 0x143c16484ff0c66 0x1f6c4f78a1d8976 0x289e3ee84010d0e 0x13bc4da81970f0d) (w 0x11a4513874509ce 0x26d63f087db07f2 0x289e3f384fd03c9 0x138a514c20d0b1d)) (q (w 0x4244dc89a7029e 0x12cc25b847708da 0x1e8c3e98465143a 0x1f8421d87db0fb2) (w 0x26e63ee84010d0e 0x145450ec1970e89 0x13bc3c38a2b88d2 0x26e63f089b909ce)))) (q (q (q (w 0x28b632682e90c59 0x1f543ed89b907f1 0x1f6c1fc8a270fae 0x17e44e949b981be) (w 0x1c4c38c85230a8a 0x11b423283eb0dfa 0x12ec16486330972 0x10042ca810b13de)) (q (w 0x109c4d987d093a7 0x28be35485ad1346 0x28bc28d85f90a89 0x28be3e784010d1e) (w 0x28762348a1d0a31 0x28c627384ef0f0e 0x28141648633145e 0x1e8c3e9840113a6))) (q (q (w 0xfe421d86110fb2 0x37c3f087d50fb6 0x289c3eb89b90fba 0x26e63ed83f901be) (w 0x1d9a4e9c6fd07d5 0x146c3144a0586ca 0x222c2a28633144f 0xc6c3314a2f8ac6)) (q (w 0x1512519c6290c62 0x28de2b18a358802 0x19b251cc36507b1 0x148c2a24a3b8976) (w 0xfac37e87130e32 0x100451784c1097a 0x18443ec87a30fa6 0x1f942b1843b0b2a)))))))) (q (q (q (q (q (q (q (w 0x26e43ea87dd0fc2 0x15d237ec7db07f2 0x7f62a2854b03fa 0x249a4dcc5e90d55) (w 0x146c31485af0c9a 0x10042b085850a8a 0x1e943ea86070c16 0x17a43ed87dd01be)) (q (w 0x8f43e849278dfa 0x25da11ec1510286 0x17a43ed80df124e 0x97c30546fd8dfa) (w 0x158451a49278b62 0xfcc3ed897b0cfa 0x1bf432586290a36 0x1f82517c7dd0faa))) (q (q (w 0x273c3ee4a359116 0x28d651a87dc947b 0x273a4f1c9e30df9 0x273e3ee87d50802) (w 0x17a4314851b0fca 0x278e35589e3145e 0x16b451fc071086d 0x13e434f4a418b5e)) (q (w 0x28f2522c64f1487 0x25dc523c7dd0802 0x1f943ed8a410a36 0x278c1f987d50d52) (w 0x1bf606f86fd145e 0x91a4f1c8c70d3d 0x28fa517c38f04c2 0x8ec5004a3f87e6)))) (q (q (q (w 0x28cc4e6857f0386 0xfe422587d70d4a 0xb3410e87db147e 0x1c451786290636) (w 0x149431885ef0b5a 0x1e9406f86fd11d6 0x28062b0866c8dfb 0x25c251fc5770c0d)) (q (w 0x273a4b8c6fd0d52 0x50c27049cf8bd2 0x273e28d89ce9493 0xb2425d8a130fa9) (w 0x1f6c31089cf0fca 0x17a43ee86fd08d6 0x143c25d89f6939f 0x1f6c4b883f90896))) (q (q (w 0x1f5420086a90dfa 0x273c3ee80df0b66 0x26240de895093ef 0x8240f949518cc6) (w 0x25420f9c3450696 0x17a435487a5136a 0x18ac3ed89710d0e 0x7cc3e78a03139e)) (q (w 0x2406b80db01ba 0x1e944b88483000a 0x10043eb86a90dfa 0x25464fb87dd0faa) (w 0x24f44b8c9f90ce5 0x158c00280d703e6 0x126c31287e50906 0x1f9c46389e303ca))))) (q (q (q (q (w 0x37c3ed87a512a2 0x1f8435487dd0dfa 0x139c52441f38bd2 0x1e1a3d2c4ff0f0e) (w 0x22c0c649519492 0xf724dac1431313 0xc41a149cf86aa 0x189c52049f7868a)) (q (w 0x27e637e81f301be 0x277c25984190a89 0x27e4315851b0802 0x1f4c1fc84870936) (w 0x11ac3ed87d90f46 0x1f5c3ee87d50dfa 0x241e067890693bf 0xbfa293c1ab0a4d))) (q (q (w 0x6940f742ff8352 0x196e29e865a83df 0x198232fc53d0cbd 0x6ac29546618a7a) (w 0xbf60d482fc8a57 0x92a123c1a7048d 0x69c124424b834e 0x7d60d281f48493)) (q (w 0x1972180c1a90601 0x6a417d465d8a7a 0xbe60d482f885f7 0x198a45ac53d1169) (w 0x14ec2f146638a7a 0x163629c858c8bc7 0x163a2c5c5390b15 0x14e42c9458f8a72)))) (q (q (q (w 0x179e29d85e68b27 0x22da2c8c5390b21 0x14f44a948b78352 0x24d60d3893492a7) (w 0x28ba494c1ab1251 0x67c11749f98352 0x15c62988570845f 0x10ca322c5350c89)) (q (w 0x67c118443387c2 0x15ce29885728463 0x191a2bac5310ae9 0x14d432146478a6a) (w 0xb8e0d082e28c87 0xb7a170c1a105c1 0x6740ea42df8342 0x173629985cc83ab))) (q (q (w 0x12022e4c5330b91 0xf8c23e448187c6 0x11fe1f1847e88fb 0x762116c19f0459) (w 0x6740eb41d9833a 0x14860d1852083af 0x148a28fc1a30a3d 0x44c4e845238346)) (q (w 0x22be0d088ae93a3 0x24b21b4c7c706d1 0xf844d3492d833e 0x26de1f189b6934f) (w 0x246cc1b311b1 0x1aec00046b98d72 0x1ac635880008d77 0x2359c6b30001)))))) (q (q (q (q (q (w 0x1b240d740018d6a 0x1b2636581ae8d6b 0x6ba365c6cd035d 0x1b440d746cd8d9e) (w 0xfae37d83ea835f 0x1b52367c7390e29 0x1ce436e46d18e72 0x1ac639d86b08dab)) (q (w 0x1c7a364c73b0d91 0x1cdc35946dd8e6e 0x1b2e39b86ca8d67 0x1c5a37cc7370df1) (w 0x1cb439046fb8e5a 0x639680008e2b 0xfaa366c72d0d99 0x1c4c36343eb8e5a))) (q (q (w 0x1c2638987088d8f 0x274a35cc7130d71 0x1bd436d47138e26 0x1b8e37a86e28db7) (w 0x3a35dc6f50d75 0x6d400741a5834a 0x6ae0d5800e836b 0x3a0d3c1a7001d)) (q (w 0x6cc00741a98352 0x1bd63dc800e8367 0x3a38bc7c5001d 0x1e14007471f8f82) (w 0x1cb63e4800e8e43 0x3a39bc7bd001d 0x1c0e1400f8e86 0x2e00581c2800f)))) (q (q (q (w 0x1482006c00d0385 0xf9428f41c387ca 0x14861f285228a3f 0x147a0e1c52f0385) (w 0x14bc290451f8a5e 0x148e29b852a8a43 0x28f2295c5371251 0x158433e87e512ee)) (q (w 0x146c25985450976 0x11ac06f87db0c56 0x1ce63ee86fd03e6 0x1cee26084bd0e25) (w 0x117a1a3c3470f9d 0x1d0e27284b9030a 0x1ce431085ad084e 0x1f5c0f9846b01be))) (q (q (w 0x277c1f9848301ba 0x1f743ea84010dfa 0x188606e848283e7 0xc8435282610019) (w 0x7bc1a28677116a 0x1024315855f041a 0x120c00280d701ba 0x273421b83f30896)) (q (w 0x23ac2f785ad00e2 0x37c37e81f30a4a 0x164430641f38fb6 0x179413581b70e73) (w 0xcf445b478592ee 0x1ef61e9866e8f73 0x18a23e0c6010d22 0x9c48647c593ea))))) (q (q (q (q (w 0x2c00381a8804f 0x24a60a884488f93 0xcd24e9c1950ece 0x10ac27249df81f2) (w 0xe9c1ec4a0382a2 0x1886310862a945f 0x28f63c383651359 0x139c525c42b09bd)) (q (w 0x293e228860a949b 0x2232528c4fd0a1d 0xd941ee4a53882a 0x295e14d83da94ab) (w 0x29662b4856b1119 0x1a4a52dc3bb0d25 0x1b41244a5d8762 0x1406b898494bf))) (q (q (w 0xe6c130824894c3 0x2406d8a63873e 0x1a4c44384e094cb 0x29a61c2859e94cf) (w 0x1bb2532ca650905 0x11243b34a6b8d72 0x29be0a0838894db 0x3ec25a4a71874e)) (q (w 0x29d60a189d894e7 0x267a53bc5db12ed 0x126c318499f8932 0x28f43b3449b8c56) (w 0x1f943a28199032e 0x192c04585190fce 0x18a422f84a10c9e 0x10ac4cf874308d6)))) (q (q (q (w 0x27043c34a3d8802 0x1f5c27384ff14f3 0x1f944b7876694f7 0x1f3c07980fb038a) (w 0x27bc25b85490cda 0x25c4db8415082e 0x18a422f86330122 0xfe421d874308d6)) (q (w 0x1e8c3ec87db147a 0x1f54200842b0a4e 0x7cc3ef87d70fba 0x28f62f586aa92df) (w 0x10ac53ec9af0fc2 0x1f7c3eb851b0fce 0x1f9a53fc4f9133e 0x166c2db8a4314fa))) (q (q (w 0x1f5c4fa842b0a36 0x1f6c1fc8a7f0fbe 0x17924fac1f312de 0x29f6303860d04d6) (w 0x2a063ef89af0fc1 0xfe453f89f50f89 0x1f160f9896f0fb6 0x27d6351826f0bc5)) (q (w 0x25b43e24a839486 0x25bc3ed83f914fe 0x40c35d47c583e6 0x1af24b6c18f0212) (w 0x24041ed4a7f8772 0xfec4494a8590fe 0x2a2632585d8950f 0x2a2e20183fd0ded))))))) (q (q (q (q (q (q (w 0x29e627384fb14f1 0x1e1c546c4ef1381 0xfe43f08a79143a 0x7cc3ef87d70fb6) (w 0x2a4626289be951f 0x2a343c381950ece 0x2a243f28a790a32 0x1f6c1fc896f151e)) (q (w 0x1f143eb87d50d52 0x289a3e2c1f30fbe 0x16dc272859b08d6 0x193c3518a43047a) (w 0xfe43e287e7118e 0x1f7c3eb842b0fb6 0x1a3427147c583e6 0x290c0a883890fce))) (q (q (w 0x166c17985b70fa2 0x146c16689f10f9e 0x18a431687670fca 0x125c266897b0942) (w 0x1f543eb842b0f8a 0x7cc3ef87db07f2 0x1e1c27389c08f8b 0x289e0cb8a0893e3)) (q (w 0x120a521c51b142d 0x29ec3ef4a7981ae 0x2a2607d89e094f7 0x6540cb87670e8a) (w 0x14645468787151f 0x1f7c3e287d514f6 0x13fc5154a7b83e6 0x1f7c3f08a8d0f0e)))) (q (q (q (w 0x2a4e35d871a9457 0x13fc54ac1970a29 0x2a660348248952f 0x28ae0f98a2b0f89) (w 0x1d0a452c46b1149 0x28cc449846b07f6 0x1a1c3ed8a810a36 0x2a6e3ef842b0faa)) (q (w 0x24404b8465136d 0x1c640a586b8953b 0x70c04880970892 0x1e8c3e98a81031e) (w 0x2a7e07d87df0856 0x1d9a550c1ff115d 0x1f5454d84d5153e 0x14fc3088a2b0d52))) (q (q (w 0x7cc3e283f312de 0xa6c1ee4a2b94f6 0x1c2a54fc60b1537 0x1c3774aa38d76) (w 0x18b2377c00b001a 0x7142ae4aa588d6 0x19cc19b83fb0ac2 0x1f3c49e810b13de)) (q (w 0x2441fe89b6927b 0x63c25a84b7012e 0x168410e89c2954f 0x28cc316851b0cc6) (w 0x22ba532c2f314ca 0x198c338830306c6 0x11ac23b862d0c66 0xe2c27282cd0446))))) (q (q (q (q (w 0x1f440a883a90712 0x1f9449e832914ca 0x1f7c30887d90fb6 0x166a532c7d50d0e) (w 0x181c4e685b70a36 0x17ac2158a650aee 0x25bc53d84bb1456 0x7cc3ef87c507e6)) (q (w 0xedc1b1892a9457 0x5c04281030766 0x6340c583db07ba 0x1d140a18a3d12ce) (w 0x14540ca81990f0e 0x1f643f28a5109b2 0xfcc4b787a30fa6 0x1f9c3ea87c509fa))) (q (q (w 0x8f40c54a519456 0x143c26a876701f6 0x1f5452886490d46 0x1f1451587e709fa) (w 0x29961ad867094a3 0x223253dc0830319 0x50c2244aa98446 0x6bc2de859a9557)) (q (w 0x122c4e687130a36 0xd8c1af85610ada 0x19c433684e309ca 0x278c3528633047a) (w 0x1e8c3e987d90fb6 0x1aa427e843b12de 0x28ac3f387e50856 0x7cc3ef8a510f8a)))) (q (q (q (w 0x26744e88592955b 0x166c28d8893139a 0x136449e8aad0b6e 0xfcc4b787db0976) (w 0x1f9421587d50d52 0x7cc3e28a510fbe 0x12bc0c5493d8fc2 0x1a94556823d09ca)) (q (w 0x1f9c27e87e10faa 0x7cc3ef842b1456 0x1cec5084aad8f8a 0x70c4e687190ac2) (w 0x2ab42db859b0a36 0x1f643f0893d0a32 0x25bc29f86110fa6 0x1f5435484fd0876))) (q (q (w 0x10ac51587e70fca 0x1f1452881f30fbe 0x99c10986ee83e7 0x1a9430586070ca2) (w 0x1f6c0f985db13c6 0x1f9c52886a909fa 0x29b20f9c7c51456 0x8f43ea851909aa)) (q (w 0x13f40f986490d46 0x8f651587e70f8a 0x1a0449ec34d126d 0x1924351823d0a16) (w 0x1f9c27e8a5103e6 0x1f820f9c7c51456 0x224211ec7df12d6 0x259c1ed47c5859a)))))) (q (q (q (q (q (w 0x28462f5860692df 0x1f5a515c4570b35 0x3ec55341f383e6 0x29b623d89a694a3) (w 0x2922556c5b70d1d 0x2abe3ea8a4988ea 0x1f5c27d878709ce 0x7cc3f187db07f2)) (q (w 0xa6c48f86949563 0x2ac42874ab391f2 0x2ade166861c956b 0x13042594ab994ce) (w 0x40c084845d134e 0x2aee272818b031a 0x1a4255ec7870286 0x16dc2f382650b46))) (q (q (w 0x1864166851b1482 0x179a2d1c7e70c3a 0x2b062da8abf84ca 0x1462561c8930fb9) (w 0xb40d24ac59562 0x2b2625d8a72958f 0x24dc3514acb8ece 0x2b3e2628a72959b)) (q (w 0x290e30c8a430cd9 0x1f8c3ea84751591 0x2b343f34ac983e6 0x13345648766959b) (w 0x2b263ed83f9158a 0x1d9c55ec1951579 0x2b463d187d9098a 0x2af63d187d91579)))) (q (q (q (w 0x1d9a569c3651349 0x2b4455e8a7394e6 0x2a4c28f4abd88ea 0x121c55e87d49527) (w 0x7cc3f187db07f2 0xd945698acc957b 0x2b22568c767159b 0x2b0a55ec7e5157a)) (q (w 0x2b0e3ed83fb0802 0x1d9a564c5b90d21 0x4ec2244acf959e 0x2af655e87d695ab) (w 0x223252ec4ef14b9 0x2b1256bc5c50b86 0x1f6c1fc8abd0996 0xfe42658ab4958b))) (q (q (w 0x1bba55acabd0fb6 0x1a7c35185d7063a 0x1f6c32a89a10d02 0x2b6e1a689ac95b3) (w 0x287431987870d02 0x11d43f387e10b46 0x24042778ab28b47 0x168c54787e70f0e)) (q (w 0x2b6455a86a90faa 0xfe455e84cb1562 0x1f8c3eb8ac50fb6 0x11843f045a383e6) (w 0x2734356857711aa 0x13943ee814f0296 0x1d0c201840107fa 0x2ad435487d508ea))))) (q (q (q (q (w 0x168c3ef85230856 0x121c3d187d30fb2 0x1f5c55e87db07f2 0x62a2d1c1f30fc6) (w 0x27d434f4ab18276 0x1822559c65513eb 0x18cc3404ab58ba6 0x1e942d14abd869a)) (q (w 0x1e960f987e308ea 0x2b160a184ef09c1 0x1e963ea87a50a31 0x1d12530c0dd14c1) (w 0x27043ef4ad9936a 0x21fc52a876695bb 0xc943524a55832a 0x2b3e0ca8ace95bf))) (q (q (w 0x2b863c384ef12a1 0x50c55d84eb09c1 0x2aee192865e89d7 0x2b8e56784eb0f0d) (w 0x1e8c3ec87d508ea 0x2b960f987e30fca 0x29523d2c7d70f4a 0xb341cd4a55832e)) (q (w 0x2ae43e84ae78276 0x1e1c273863514ba 0x2b4c3b34ae989fe 0x2ba423a87d495a7) (w 0x7cc3f185a30a2a 0x28d65218a3495d3 0x18d42e88a010c0d 0x100452187dc95d7)))) (q (q (q (w 0x2bac3ef842b0e86 0x1aa43ea8475146a 0x18d425d85a315d2 0x28d63f281f30fc6) (w 0x14543548ac30965 0x7cc2ea85db0a46 0x1a92521c5a309fa 0x290a55dc69f1576)) (q (w 0x7cc3f187d508ea 0x13f40f983f31576 0x1f5c51a87e70b46 0x16b251ac7a50976) (w 0x1f6c3774a438896 0x2b0e04b86f68ddf 0x19c433682050ae1 0x10ac28e859a95d3))) (q (q (w 0x2bbe23584de95db 0x2bc62d6842709bd 0x1bf429285ef08d6 0x2bd635e872a95e7) (w 0x276a4cac49f1329 0x2aea4edc13b028e 0x16e43474af7932a 0x172639485c895f3)) (q (w 0x290257dc51b0c35 0xee40d74afd87da 0x22262f7888895ff 0x17bc2928afd15e5) (w 0x2bf62928a3295e7 0x100c25b801708bd 0x2c0e29285ac9603 0x19b4339830d0c89))))))))) (q (q (q (q (q (q (q (q (w 0x2c1e328862a960b 0x2222584c1e30691 0x15e453e8afd114a 0x22962f583ed07de) (w 0x155c39785611609 0x146c3ee81c30d9e 0x2c1619682de8e5f 0x147a57dc2cd15f5)) (q (w 0x17a445d4b0b8e32 0x111c21f859a9177 0x1b7636e8728887f 0x1bf2586c6bd0e49) (w 0x1bf63ed8afd07de 0x179a587c0410435 0x16d406f826507da 0x37e2f785251606))) (q (q (w 0x2c462af841d0ab1 0x27f2589c45b096d 0x198a4fec663116a 0x112c5204b15864a) (w 0x2c662928b03162f 0xe7458dc31705f9 0x107c45d4b1d873e 0x2c860ac839c963f)) (q (w 0x134c5694b23848a 0x12ec5754ad38976 0x168c3f285e90f4a 0x144625d851095d7) (w 0x29ce25d84d314e5 0x269c20081090971 0x1874272851f05ba 0x13a438987190c32)))) (q (q (q (w 0x10340a884e109da 0x1e8c3e987d9146a 0x29743c38acf0b2a 0x1f5c23a87e70c6a) (w 0x29763f187e50faa 0x1f5c592c4751405 0x1f8c3ea8a5d0fbe 0x28141ec4a5d8fa2)) (q (w 0x1f9428784d30752 0x16dc52b860a940b 0xea41ed4b278d2a 0x18ac19083449653) (w 0x35c06e800d03de 0x183410380350ba6 0x2c444448a410906 0x1f6c29286fd0af2))) (q (q (w 0x2cae2f483ef07da 0x27ee25d84d313f5 0x274c3c384ef04b9 0x1f4c3ec83a90a32) (w 0x5443ea87e50f46 0x10b44eb89b684bb 0x275e27184e10852 0x10044fd825d09ce)) (q (w 0x1f640a88b2b0fba 0x1f443ea87e70f46 0x29740f987d7081a 0x22942938a3284bb) (w 0x274c23585170976 0x281427385051496 0xfb43e887d50fce 0x7cc1f787db0fae))))) (q (q (q (q (w 0x274e12e87df14ba 0x1394502c46b1465 0x29f42bc81510a4e 0x1f7c21589d30d52) (w 0xfb43e887db04ba 0x1f5c52e81f307de 0x1bf42138aee84bb 0x10a439d49d381be)) (q (w 0x28cc23584b309be 0x100428d85210e32 0x16544e987dd148e 0x1f943e987d90fb6) (w 0x7cc1f786110faa 0x2bbe12e87d714ba 0x10ac2dc8a6909c5 0x1f9c57787df047a))) (q (q (w 0x9743f087d70fa2 0x10dc0048482847b 0x148452380df0dfa 0x18443ea87e50b2a) (w 0x1c6412e83ef07da 0x1f4c3ec84e90e26 0x1f5c3f3823d09da 0x37e52e81f3081a)) (q (w 0x139411ec51b1409 0x1f7c0a8842b135e 0x1f5c12e87e101be 0x1f4452e81f307de) (w 0x1f8a06fc7e70fb6 0x16dc307425d95d6 0x23e41e9829b0d22 0x19c40ca85610f0e)))) (q (q (q (w 0x143c25d84d90cda 0xfcc3f286350a2a 0x11d452546fd8b46 0x1f7c37e84e70fae) (w 0x9763f187d504ba 0x143c25d84d315a1 0x139c55c46fd8fca 0x292c27386fc940b)) (q (w 0x26e43ef87d708ea 0x1f9c12e83ef0cb6 0x1e9212ec7e30faa 0x2b8232dca350a16) (w 0x1f5423a87e5159e 0x1e9608489a68dfb 0x29cc37e8a050a31 0x9743eb84750cb6))) (q (q (w 0x1f9c3f287e30c6a 0x12ca12ec0df0faa 0x149c2008a3308d6 0x1f6c25d88a50fba) (w 0x2b3a502c3ef0faa 0x149c4808a3308d6 0x22943b3836507b2 0x145428784bb09a6)) (q (w 0xfbc3ea87e50fb6 0x2a3c28b48a583e6 0x26e44528505140a 0x7cc1f783ed0faa) (w 0x13bc4d448a584ba 0x1d9c0ca87871353 0x1e8c3e987d91522 0xbcc4fe862c940b)))))) (q (q (q (q (q (w 0x27bc25987cf08d6 0x52c3d249fd8faa 0x28d627084b909be 0x15843338aad0c0d) (w 0x11ac519851b0a8a 0x139c4fe84bd146a 0x10044fd8a050a32 0x1e8c3ec87db0fba)) (q (w 0x37c3ea87e70fca 0x9740f9840d07de 0x199e45287d70d52 0x199c2bc8b2b14f9) (w 0x7cc1f688a50d52 0x139c533425d84ba 0x187416686fd0a2a 0x37c3ea87d708ea))) (q (q (w 0x1f943f387e30c6a 0x1e1c43f88f88ccf 0x1e1a37ec1950332 0x1f941b289ad144e) (w 0x145428784d30ece 0x7cc12e87e10fce 0x240451c487f8cce 0x70a452ca85141e)) (q (w 0x10ac35a8a810d9e 0x274c34a87df0772 0x190431f87dd15ae 0x19cc33885630ade) (w 0x12ec269876706ca 0x1f943d187d30fb2 0x103430887e10fce 0x97428b890183e6)))) (q (q (q (w 0x1f5c333887f09ce 0x1f9443f850514aa 0xfbc1f6825d0fc2 0xf5a333c66703e6) (w 0x18fc56b8363055e 0x18fe34a86930c82 0x10ac525823d135d 0x290411d85e6847b)) (q (w 0x10dc28d887f8b6a 0x1f7c4e98b23148e 0x2954452423d847a 0x1f9c5698518914b) (w 0x1d9c2768a5093a7 0x146425d84d31202 0x1e8c3ec89d30fc6 0x9743ea87e70fca))) (q (q (w 0x240633387d70cb6 0x274e31a84751571 0xe844e9823d0fc5 0x240427385050c7e) (w 0x1e8c3e987d90fb6 0x37c3ea87e70fca 0x1f5c354825d0fc2 0x196c20683ef07da)) (q (w 0x9743f088a50cce 0x8ec1ce40df8fca 0x17ac2bc8a7c847b 0x2c7c28b425d87da) (w 0x1e1c55787d68ccf 0x37c28a84e70a02 0x2b643c348a58fc6 0x2aea480c1950332))))) (q (q (q (q (w 0x2b943eb49d38bb6 0x18cc33849fd914a 0x134c3b38acd06ca 0x1f8c3f2850f0976) (w 0x15e429449fd93fa 0x173c2f488bb1482 0x1f5c28089f0940b 0x269a4f8c0df13fa)) (q (w 0x62c238847b01ee 0x1d9c0a184e109c6 0x28243d187d90332 0x27c43ef8a050fc2) (w 0x140420687870fae 0x27f427388c709fa 0x1f8c06f87db114a 0x139c2808950914b))) (q (q (w 0x37c32d8a730a32 0x22943eb87d508ea 0x1f5c23a8ae30fc6 0x1e8c3ec87e30faa) (w 0x199c56e465b8fca 0x1f5c280878709ce 0x37c32d81f30a2a 0x3f436d81d48ccf)) (q (w 0x12dc38d836706b6 0x100429086730a92 0x22243ee8a470ac6 0x196c30887e50b2a) (w 0x5144db40fd8fc2 0x292c58084e308c2 0x1d9c07e87df0856 0x134c20d841f0faa)))) (q (q (q (w 0x1e8c3ec85170976 0x14043c384e7081a 0x196c0f985150fae 0x51633387e101be) (w 0x25ca1b3c2f30685 0x16b42b087dd0806 0x173c45d8af3134e 0x1f7c2368477084e)) (q (w 0x50c4e084e109c6 0x1f6427385010f0e 0x1f54354840d0f46 0x166a333c1f30fae) (w 0x10042db842b0e5e 0x27ec30387df08da 0x106c20f8b1f14e6 0x1f9433385190976))) (q (q (w 0x1f5435486110d0e 0x196c0f981450fae 0x2440c8466781be 0x166c2dd89b7029e) (w 0x3f439789a70fbe 0x11dc25884010806 0x29cc4fd876708da 0x12ec269841b083e)) (q (w 0x1a1c3f287a30fb2 0x7cc206861101be 0x1f5c3ea86a90cb6 0x3f60a286670fc2) (w 0x14043c3814313ad 0x1f6407e851909ce 0x7cc20680df0f46 0x3f63eb87d50cb6))))))) (q (q (q (q (q (q (w 0x4dc09c80cb01e1 0x2a4448087668197 0x1f5435480fd0fca 0x25341ec41458fae) (w 0x1f941b286678ce2 0x134c3b384bb01be 0x196c0f981450a1e 0x26244f28766828b)) (q (w 0x1e1c3eb81430892 0x3f40a287e114aa 0x138a07ec7d50fca 0x11b423b818b0f4a) (w 0x1e8c3ec84eb0286 0x1e1c273840d0fca 0x7cc07e87d70a02 0x37e3ea80df0cb6))) (q (q (w 0xf6207ec6bd0e69 0x114455f4145869a 0x8ba275c5ad0b6a 0x7ba32dc6cb0dbe) (w 0x1b6e2ac8557006a 0xd2c1a4831505fd 0x1e962e886068e5f 0x11e623c81030971)) (q (w 0x27323f2c58307f1 0xfe2452c5570836 0x2b0a267c4d7099e 0x12944bf49018122) (w 0xfbc2c1897e929b 0x25ce2be897e92a3 0x275e2eb89170d49 0xd024f2c3a907b1)))) (q (q (q (w 0xdb433f4341869a 0xf1435249f18cae 0xf0435149fb8bae 0x36417e49fd8cae) (w 0x14a2504c399073a 0x17f434a4a0f8bde 0x8b2513c3bb11f2 0x1862523c6b50daa)) (q (w 0x83c3064a558a3a 0x181c2e986ef14bb 0x29a6178834a94cf 0xe6a539c36d0d01) (w 0x1982542c3bf05ca 0x286c3774a8f864a 0x175c1e586a49523 0x1bbc28d8a1a955b))) (q (q (w 0x2abe31986570c32 0x15fc55cc3710d05 0x18241078682957f 0x2b0e2e785e90b0a) (w 0x16bc566c25f0585 0x13bc28c8787032e 0x2bc42f4860b09ce 0x25fc2bb85850a52)) (q (w 0x25442d183f30ba2 0x1f9c06f87db0bd2 0x2b3e3eb87e308ea 0x2b461f783f30b45) (w 0x114450e8a270f0d 0x119422b8a34944f 0x11d426f87a30fb2 0x16b428d86190c76))))) (q (q (q (q (w 0x17bc23a84df084e 0x28c44b985a3144e 0x2b3c3f08ad10fb6 0x1f8c3eb80df0fce) (w 0x18ec23289a688af 0x12fc3b349738d1e 0x119428b86ff0dfa 0x16b435487d30fb2)) (q (w 0x7435d89730b6e 0x12cc25c8549017e 0x115c3ee85290802 0x138426f805b084e) (w 0x1f842b084611462 0x1f643ed8acf12fe 0x2b4406f87a30fa6 0x1f5c3f184750fce))) (q (q (w 0x1bf6273850e88af 0x16ba22bc4570fa9 0x2abc30c82610a36 0x1754352869f0c66) (w 0x17bc3ed85a3118e 0x175c28d8a408f47 0x19f43198aaf0c32 0x17bc3d183ed0afa)) (q (w 0x1f8c23a845701be 0x3fc3e747a38fae 0xdd41b687d38ece 0x1bba4b9c6570d02) (w 0x17542eb85a30b12 0xb3419883468b47 0x3cc31986770c3a 0x109c2d94347838a)))) (q (q (q (w 0x139c37784df1172 0x168c1a3869f1342 0x15842a4847512e6 0xdc41bb87d2868f) (w 0x51c21384e48b47 0x9843c387d10b66 0x175c3528aad13f6 0x13844ed87868fa7)) (q (w 0x1f4c27385010d36 0x187416685a30dde 0x25cc33e86830c66 0x100425c834708ea) (w 0x11d43d187dd0a52 0x115c06f87e30fae 0x17ac30643478faa 0x17ac2ee8a9088af))) (q (q (w 0x292c309868e8b47 0x10ac3f18a811462 0x1f7c3f085b90fae 0x1f6c4bf8577068e) (w 0x1e8e3f38ad101be 0x262a3e9c4010fa9 0x14743e985450ac2 0x1f7c3f187a30fba)) (q (w 0x1e8e56880df068e 0x13944b9ca1d13e5 0x1f7c21587e308ea 0x1e8c46387d7068e) (w 0x15f43f087d50fb6 0x28423edc0df0aee 0x168e33e86570b46 0x292c27284e712e5)))))) (q (q (q (q (q (w 0x1f8c2d187e108ea 0x1f5c21587a30fb6 0x37c1a385230fbe 0x1b742e645a38faa) (w 0x11142fc825503fa 0x15142cd85a1082e 0x168c3ee851d0fa6 0x1f7c21587a30d0e)) (q (w 0x37c33287d9068e 0x29b20fec7e30fae 0xcc4ce434788e2 0x17e623a8a128b47) (w 0x1f5423a84d51595 0x1f5c3f181fd01be 0x1b763268a7283fb 0x1e8e179823b0731))) (q (q (w 0x183a3e9c1450689 0x9bc35147d9857e 0x25ce07c818a8fb7 0xf624bfc2f30735) (w 0x17a453349db876a 0x28462ee86a093e7 0x146c310c6210c51 0x28763ea84010a8a)) (q (w 0x2872513c1970a09 0x15f43ee856115a2 0x37c0fe81f3143b 0x1e1e4d68786946b) (w 0x1aa428b8a270a1d 0x16e428d87df1482 0x100434785450b6e 0x2b4423487450faa)))) (q (q (q (w 0x15843f384d107da 0x7f40f9857d0fba 0x1d1651a863301be 0xf72513c2f313fd) (w 0x18cc3f3868f0bfa 0x1d14341834d0cfa 0x37c0fe81f309a2 0xbcc4ef87ce8e8b)) (q (w 0xea43e8839b059a 0x5ac0b987670d26 0x145c3c381fd032a 0x27cc53e86a90a1e) (w 0x1a0c319864d069a 0x1d143f085830cfa 0x7f40f984d107da 0x28c20b5c7e701be))) (q (q (w 0x7f40f980df09a2 0x1d160b587e70fae 0x1aa432689f314f9 0x160c287867d0d06) (w 0x1d9e0f984d107da 0x139c3b387450fc1 0x5ae06f81fd02d6 0x5ac3248a1d0cf9)) (q (w 0x37c0fe81f309a2 0x5ae319867e81bf 0x1b920fec265048d 0xb22372c2b30d92) (w 0x182a3a2c3ef0caa 0xfe23b3c5d3057e 0xc6c51247879566 0xfe42ea8aba8fa3))))) (q (q (q (q (w 0xaac15786bc8fcf 0x15ac0e5854693bf 0x2876085818e93e7 0x1cce38987330c85) (w 0xfe207ec0fd0c85 0x26562e78b1f132a 0xe7a512c10b1109 0x1bac16f4a3185ee)) (q (w 0x299e079818a946b 0x1a0a4e9c3f313a5 0x178a536c57f06ee 0x11d425a4a8187e6) (w 0x2abe23a84b29523 0x1f9a559c8ad0735 0x1a5c31047e7918e 0x2b3e32b86809597))) (q (q (w 0x231a568c6570d45 0x2b4e28b851509a2 0x1a8a56cc5d50d3d 0x19d434f4add8ca2) (w 0x1a82570c5db0c0e 0x12843304ae384d6 0x2bae192867e95cb 0x1fa577c21d0b39)) (q (w 0x14944494af1889e 0xc406b81a495e7 0x2cae11f839c963f 0xa0a596c4690ff1) (w 0x11a43a34b2f843a 0x2cce1b287fc9663 0x16d259ac241073d 0x87414a4b378a4a)))) (q (q (q (w 0x15b42b78ad69673 0x5240a686ba9677 0x2cfe1af89da967b 0xed41ec830d0d25) (w 0xa7415086b49683 0x52c0a786b89687 0x13fc27d83f8968b 0x17325a4c50f168f)) (q (w 0xd741ec4b4b888a 0xa840d74b4d8746 0xc5c1cf4b4f853a 0x2c3d44b51873a) (w 0x2d4e00387f3001a 0x2d5625084970c51 0xe725abc09f052d 0x14945aa4b598482))) (q (q (w 0x2d7615b829496b7 0x1a8a5afc4970905 0x3244574b61862e 0xa5c49a829896c7) (w 0x2d963d2897a926b 0x29e25b3c1df0ab1 0x113421b4497892e 0x2d4a53cc5b50b5e)) (q (w 0xbdc1cd4b538fe6 0x5fc066818296d3 0x86421189c696d7 0x9ac3524b6d816e) (w 0x8340fa4b6f84ce 0x2c0c2928ac096e3 0xbb4326862a9583 0x2dce0ef82929607)))))))) (q (q (q (q (q (q (q (w 0x2dd61ce80d90731 0x1fe25bbc2670c15 0x50c0c64b799662 0x25364a6867c96f7) (w 0x182a5bec31b05f9 0xd541ec4b7f856e 0x2e0e18b83d09703 0xbe25c2c0d50351)) (q (w 0x2e1e31886290636 0x2c725c4c2511255 0x7a41a44b8b847e 0x69c0d28298971b) (w 0x157c10681ee971f 0x7f42d641ef8aae 0x72449541fd8b6a 0xa9c3a441c983a2))) (q (q (w 0x2e4616c861c8aaf 0x2e4e34185610c01 0x1a825cac2d90665 0x14bc4954b978636) (w 0x1a6c5474b9987ca 0x2af655e8692951f 0x157a5cdc26f0bcd 0x157a5cec02d005e)) (q (w 0x15dc2ac4b9f8066 0xb3c1d683869743 0x17862f086a4875b 0x1a025d1c51d107d) (w 0x147430d4ba5894a 0x2ea62c18606974f 0x2d545d5c6490c41 0x175c1e286a0975b)))) (q (q (q (w 0x22dc18a85390f92 0x2eb434089a10cfa 0x1924315862901ba 0x16bc22685b4975b) (w 0x2ebe2348748889b 0x63a5d8c2a50505 0x73c1424bb38136 0x2ede08584b4976b)) (q (w 0x18825dcc07b016d 0x5043cd4bbb96aa 0x83c33f4bbd901e 0x17a42e985ae977f) (w 0xe7403784369783 0x11342d7826f0b6a 0x268418a87c90476 0x18ac06e8681116e))) (q (q (w 0x18a45dd867d0a72 0x2f161f786209787 0x218c5e3c40108bd 0x17bc5e282c89793) (w 0x1f2411d8bc11786 0x19f445b83150a72 0x3745dd86811342 0xe72164c62b0c52)) (q (w 0x22de22685af1736 0x1b825cdc3a9070d 0x1c5a5ddc22d0d72 0x2f0e42b800b000e) (w 0x202400580070f59 0xa442f981f48f5b 0x6941494bc5852a 0x2f2e0058007034e))))) (q (q (q (q (w 0xa541498067158d 0x1eb600687ac958f 0x2f2a5e6cb75158d 0x2f341ce4bcb801a) (w 0x197a5e7c233179b 0x1a945e8c6a1094a 0x17b415b8ac697a7 0x79c089834a97ab)) (q (w 0x2f662f68b7e97af 0x2f6e315849b1169 0x18325eec5ed0525 0x12ec0984bdf8bda) (w 0xe7c130839a97c3 0xc5419d837a97c7 0x2c442044be58412 0x2fa6292855e97cf))) (q (q (w 0xe625f5c5250ab1 0x8241494bed863a 0x2f444fd4bef841e 0x28225e8c3c50bae) (w 0x12642414bf1878a 0x258e4b1865e97e7 0x92422885ed0bc5 0x2fd645c86a30d42)) (q (w 0x24d23edc7db0d3d 0x2f625fbc299046e 0x175c2d74bf98bba 0xe725fdc5f1046e) (w 0x2fb25fec23312b2 0x8241484bed862a 0x258c32e4bff841e 0x258e295862a8cbb)))) (q (q (q (w 0x29e2600cbaf101d 0x17bc2ae4c038be2 0x301e31a8842980b 0x30262f485eb0a4d) (w 0x1fd2605c6490d41 0x10a44db4c0d8a3a 0x11442f14c0f885a 0x300e1208c029823)) (q (w 0x16d244ac5f11129 0x18cc5524c138482 0x3056234879a954b 0x305e5b480db0c59) (w 0x30463508c110d45 0x7ac14b4c198642 0x7745ab4c1b973a 0xac0188296983b))) (q (q (w 0x2e14610c6a9183f 0x2d72611c3490686 0x8dc5e04b5d8be2 0x1a0420f8a28984b) (w 0x28a43414c278cfe 0x309c33084a107de 0xc2c2218a528943 0x1a44347825703fe)) (q (w 0x1b41cd4a298c02 0x294e18d83251386 0x1aa4132826b0525 0xa5c034824a9853) (w 0x8240db8bef1857 0x158c3004c2d841e 0x30c63118528985f 0x2c1618280c11609)))))) (q (q (q (q (q (w 0x253e2e78adf129d 0x183a4afc5eb12bd 0x17ac3044adf8b06 0x17ac2c84c338aee) (w 0x1a8261ac60b0c1e 0x183261bc6570782 0xaec3064c398b0a 0x30f62e786a09877)) (q (w 0x138a61fc2270b39 0xf243514c418856 0x85c20f85929887 0x106c4444c458cf6) (w 0x15fc2ac4c47883e 0x156410982969893 0x102400284829897 0x29962628a64989b))) (q (q (w 0xfe2627c34905f1 0xfe2628c5d10af2 0x14742a54c538afa 0x315e0a384e298ab) (w 0x316640984c50ed5 0x316e3fe84c50ed1 0xc6c31280dd05fd 0x317e215887098bb)) (q (w 0x23ca630c31b0685 0x149c31848f38be6 0x1a6034829298c7 0xd241a180d505fd) (w 0x319e2f886aa98cb 0x1fa034c069052d 0x1a940308c6988a6 0x145a635c17d0306)))) (q (q (q (w 0x83414b4c6d9376 0x77c5e54c6f8426 0x2e12638c5370a4e 0x31ce1cd839d047e) (w 0x20263ac5f30d55 0x13fc6364c7780ca 0x31ee074813898f3 0x2bc2547c4a5151d)) (q (w 0x17c44734af180ca 0x28fe2f58a3e91cf 0x2dca3e4c00d0f91 0x8dc5ae4b738be6) (w 0x25461f8895096bb 0x2f425ccc1a31731 0x14ec6284bd1837a 0x24264848a3298a3))) (q (q (w 0x1cca3a2c3f70e89 0x17a45b247338a6a 0x2d960cf8bba9467 0x1e925ddc911184d) (w 0x14cc56b47a58bd2 0x2cee2988b3a95af 0x29620e4c19d0391 0x17b43554a598a62)) (q (w 0x28c00180a4984f 0x29617b8c168147 0x2e2a17bc5ef1581 0x17bc58c4ac18012) (w 0x28161f68a049633 0xf6a579c5ef15e5 0x20243d64b8b874e 0x126c331862a8f5b))))) (q (q (q (q (w 0x31f60f3872e982f 0x26ae44485251355 0x2dc263fc51d0a8d 0x7522a9c0350aa6) (w 0x9941254c818042 0x1792641c29300d2 0x10042a445e587da 0x321e18b8344990b)) (q (w 0x32261fa853b1481 0x144864c8b8a6e 0x14ec3044c8d85fe 0x10044344c8f8a72) (w 0x324e641860a9923 0xd2264ac5ed0c15 0x17942c84c978056 0x32660f48bba8bcb))) (q (q (w 0x326e2ac8b110b25 0x1d7264ec4690ea9 0x98c0594c9f88d2 0x158c43e4ca1852a) (w 0x1c41234ca390d2 0x752652c5af0b5a 0x2c342b94ca78dae 0x32a625480ee961b)) (q (w 0x1a8a655c5550c55 0xc6c1a24cad8a02 0xba41a14caf8cfe 0x16bc22685e69963) (w 0x21942b188789967 0x21842b1886e996b 0x32e60068b8e996f 0x1c005800d0e59)))) (q (q (q (w 0x2f9c2af4cbb90b6 0x32f631a883697cf 0x10ac2d04cbf9066 0x330e2ee860a9983) (w 0xd0a662c0d302b5 0x108c0264cc783b6 0x33262298080809b 0xe6a665c33b0731)) (q (w 0x297c1cd4ccd81a6 0x33462f4860a999f 0x149a669c2f317b5 0xbcc1b38c1703c6) (w 0x335e23a861899ab 0x284266cc5870c19 0xe6266dc5dd0cba 0x2dd43964cdd84ca))) (q (q (w 0x332e665829099bf 0x21cc670c4690eb5 0x2c00681aa99c7 0x1f22672c537000e) (w 0x340d24ce785ca 0x33ae234875e99d3 0x33b643b863510e5 0x33be3ce84ef1085)) (q (w 0x174678c251148d 0x1b343794cf3833e 0x33d64bd850e8de7 0x56a67bc6350ff9) (w 0x33e65ba839d00de 0x1fb267dc0fb1521 0x14743294c5b98b6 0x33fe2b1866e99fb))))))) (q (q (q (q (q (q (w 0x16dc2dc88e70fed 0x340606d863091cf 0x340e09f813d0d75 0x34162f682bd0529) (w 0xe7c1ce83c319cd 0x16c450785b29a0f 0x283e069839e8b67 0xd12684c0330691)) (q (w 0x342e17983670062 0x784686cce70689 0x6f460c4d0f8062 0x344623086fe9833) (w 0x56a689c4c51521 0x2a0432f4d158a02 0x325a540cc1117a6 0xb943304c97805a))) (q (q (w 0x19c4ac4d1785e6 0x79c14c4d19873e 0x346668c83989a37 0xd1268ec26700d1) (w 0x17c42da4d1f81a6 0x22542f889449a43 0x2a041358bd29a47 0x32cc13585ae9a4b)) (q (w 0x34a63648ca69a4f 0xd0a2f2c5e50c19 0x78c6734d2b83d2 0x2f9a696c3450692) (w 0x2a943494d2f83c6 0x15ec3064aa589c2 0x34ce31986929a63 0x34d633f8ae50d05)))) (q (q (q (w 0x2b5c59d84c10cd9 0x34e616c83349a6f 0x34ee5f68bef19c9 0x34f61b6837119c9) (w 0x1d9269fc3c10735 0x1c3ba800b001a 0x1c39b4d418eea 0x1cde427800d0016)) (q (w 0x350e1b781db0691 0x69a6a2c23316e9 0x8246a3c00d000e 0x35261a58345063a) (w 0x22a46a5c1410f21 0x14ec3034d4d831a 0x192433f4d4f8a72 0x354e28e883c9aa3))) (q (q (w 0x26ca6a5c1511a95 0x17ac36d49b38856 0x252e2f4894a9aab 0x355e08580f90edd) (w 0x200a6acc1430f15 0x1fb26adc76b01f6 0x35766ab876901f6 0x2c00680070de9)) (q (w 0x345e1484b9096 0x1ff40e788669787 0x35862f585589abf 0x143a6b1c4430ded) (w 0x26c22f4d658a02 0xcda6b4c4011acf 0x1545c44d6b8216 0xa626b6c2850502))))) (q (q (q (q (w 0xbb45834d6f840e 0x35ce15283da9ae3 0x8ba6bac2d70671 0x35de1c3838900b2) (w 0x6926bcc4530bcd 0xc41928a53199a 0xc6c1908343068a 0x35f604d82849af7)) (q (w 0x1ae26bfc0f31765 0x2240c74d81811e 0x2e4623a8b909b07 0x361629e85390cf9) (w 0xbe26c3c20f0589 0x8441624d898012 0x18b2108c0b3015e 0x16ac1244d8b85e6))) (q (q (w 0x6f44be45ab8a56 0x20dc656878e92fb 0x30a26c6c3a9074e 0x2240c64d8f83d2) (w 0x2f326c9c1511b23 0xed453f4d958482 0x365e4ef873494ff 0x1ec26ccca610905)) (q (w 0x190a6cdc2b50572 0xd226cbc30d1b2e 0xf626cec1ed0226 0x640ec4d9f919a) (w 0xe6a6d0c2810506 0x740eb4da385d6 0x15646378c9a9b4b 0x36a60ed87b09b4f)))) (q (q (q (w 0x230a68cc23f1a31 0x1a2c3004dab82ae 0x2c441fc4dad8cde 0x1ad43688da09b5f) (w 0x194c64085469b43 0x90c14a4c818ac6 0x242a6d9c9451b63 0x2e745f3490b813a)) (q (w 0x35561038d549b6b 0xe2a6dbc1e7052d 0x1ab26dcc82702a2 0xa6c5944dbb829a) (w 0x36fe2bb867e9b7b 0x1a026e0c5d10c15 0x77c6244dc389aa 0x37162f885251893))) (q (q (w 0x63a2e4c6cb0b91 0x31443054dc781e6 0x8741d48db89b93 0x372e1d48d9e9b73) (w 0x16726e6c5b90b39 0x36e4401491f923e 0x373e15b87b09b73 0x174c5bf4dd18576)) (q (w 0x19342c287b116ff 0x1dbc26a86810d06 0x17c44f2834d06aa 0x375626a85189ba7) (w 0x1b7c2a3832b1aed 0x17142d786cb0a36 0xd4c1d486910b6e 0x1a0c3198561069e)))))) (q (q (q (q (q (w 0xd543b784d50d02 0x374c41889e5069a 0x9d43d78829105a 0xb226e9c82f0be2) (w 0x23ac29285b70d5e 0xea43f68dcb1ba6 0x32fc34846af905e 0x374e27385189b97)) (q (w 0x93c36586df1aed 0x1ebc4148b9b1652 0x27941a9834f0752 0x1abc3f6883305b2) (w 0x16dc51f46af84ea 0x1b7e158874c8d97 0x182a54bca9718d9 0x20c42f685851b9e))) (q (q (w 0x1a0c34885b70b72 0x18ac319864d09aa 0xd3446683550ede 0xea43f6852713ca) (w 0x2b244774c6d8b2a 0x135434086830c66 0xd3446683550ede 0x1fb4636853f13ca)) (q (w 0x11f2636c6af0752 0x187c366863b0e0e 0x88c0a481510c36 0x1c1e1d48b9b0712) (w 0x41c19c8019031d 0x8ac11181491732 0x20a45cd83890e0e 0xd3c16c83a90f5e)))) (q (q (q (w 0x31b441989e506a6 0x200c3f68db90d5e 0xe24196818a8d5f 0x209c0a88388865b) (w 0x18c424d84828e0f 0x35de234874c98db 0x20c59c4db99062 0x373e0c6838b1673)) (q (w 0x2dca6ebc083052d 0x7141494dd99856 0x37760e282909bb7 0x209a6efc3390106) (w 0x15e43064de189de 0x37965c0876e9bc7 0xea41c44de78fda 0x37ae08386ac9bd3))) (q (q (w 0x1e3a6f6c1411bd1 0xb343834a6f94de 0x1abe40183a90d5e 0x1ec26f7c4150ded) (w 0x18326f8c3c90796 0xae46dc4df38846 0x32b26dccdf10576 0xadc15d87b10ca2)) (q (w 0x35da656c6af106e 0x9ac3d88df58572 0x140435186a50ca2 0x20dc6dc8cad1062) (w 0x7946cf4cad8d5e 0x320a6dcc6af106e 0x3544267820d0baa 0x258c6cf83771342))))) (q (q (q (q (w 0xe844158db90d32 0x32b435788371be2 0x32b635788370a02 0x14626dcc0e5022d) (w 0x23143384df79376 0x1a8c3198649106a 0x192446686af106e 0x140435788370d46)) (q (w 0x1abc41b8195195a 0x32b6115838a918b 0x200c4628b8b0f1d 0xe9c6e74df98536) (w 0x19246cf4dfb8282 0xe9c35788371bfb 0x37ea6ffc8030f1e 0x200c3c78dff12c6))) (q (q (w 0xf6a462c8c51bf2 0xb45b84df98562 0xf561d083d496e3 0x37fe0c583830669) (w 0x35743f683551bce 0x200c4628de78ede 0x336666c83f8918b 0x65428a4e018bb6)) (q (w 0x17542934e038a02 0x37c456e87b09c0b 0x1236246864695bb 0x1ab2703c6d10d69) (w 0xe34080810700aa 0x209c0a888851152 0x205c1ee83530d6a 0x20cc16c87af1052)))) (w 0xa6c3f683a50746 0xe0994ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(19,1035923583082487945),(38,1049431082355728518),(52,1071953480082833547),(81,11678122127),(82,1099011912359174291),(101,534854176828936409132123234440),(111,1425454),(126,2434178864865468816020628893401122),(162,1515580),(174,12483526811),(175,16980418780),(181,136904768422005),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(228,2089335797133173826439968242941962),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(242,1139547611231781084),(247,71939609680754869359984774),(248,1035927981531660455),(249,133604085973038),(250,1035927981128999046),(254,71939757254709658328088714),(264,72541969418522507976229004),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(286,1058449279075852442),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(302,1135039612953878729),(355,131953275027600),(356,9187577560622870315190),(367,11289668611578937106450),(368,11289920813158069854226),(369,11289920815357093109778),(371,828762948898046099),(379,76171292834334579537576138),(380,837769598330101906),(381,1089973376620331187),(382,1089971177462849682),(383,1089973376486105234),(384,1089973376620322962),(406,270248417060904986),(416,824250001340702771),(419,284756435538809090376894529542),(435,1094477526137757862),(436,614054529363309102598229131288),(470,562982392705753130),(490,12684034096),(501,14794739153262386675778),(537,12175328519691929477130),(543,58830449516621),(548,5838684185),(550,1071985919098724522),(555,132506722295984),(572,63227757641747),(574,12470404365078758055954),(575,12470512451469814947858),(576,12470512453668838203410),(582,13724936103172250427444),(587,14564352151),(589,133605831123122),(592,5111783787408652626005323712725159),(615,1121521666105114777),(629,76171182144862937690120394),(648,122060555944025),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,16040878255),(681,128106460790951),(683,6862837375892594237487),(696,13282160193960348811304),(697,13282196222757367775272),(698,13282196226605859799080),(709,1117024664621465800),(710,1117024664621465768),(711,1080992019110232232),(712,1117020816129196200),(713,1117024664621220008),(721,14564253847),(722,56630755123222),(725,1076485117055426698),(729,1090000867967975594),(740,2271899778577775211286597128749090),(741,2515288693821595256373964144181282),(742,13429788193594314162220),(748,1121530463808970968),(752,1139531665762648237),(753,1080994218401956012),(754,41875712501565594377366083961204605096),(755,1135039063399170220),(764,517970588104065111),(784,134156727894228),(799,2535600816101810032318700660949026),(801,13724918087124272185396),(802,13724936101522781667380),(803,13724936103172250435636),(809,544997684231815238),(813,2150183021712667094620374800023562),(814,9150688575525389566132),(815,1117027414004367540),(816,1135041812513849524),(817,1135043461982617780),(819,1139531660124684344),(854,14351864145614343323654),(855,837769597994115158),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,2269453),(864,247616118703174372530829410332),(867,3318043),(868,14499591230488700059682),(869,136905372786797),(870,14794739135668052885538),(871,3187043),(872,3186983),(873,8228094636420488282251),(874,3186987),(877,71939646596776408078729384),(878,1121529912375042229),(879,79172421206065),(881,3350827),(882,2271877479334687806636249575604240),(884,3186995),(887,810743601982406702),(889,11695686131284848214050),(890,1035908187906162790),(891,2028448957264014187361744988487686),(892,14647165200672710262850),(893,3285347),(894,14899937373),(895,15052993570294320398402),(898,3187027),(899,47283027009586),(900,3318099),(903,8781695141208057634991),(905,14942313105852063088706),(906,3285353),(907,1089951383434608754),(911,1080944184179867760),(912,702641815480746012),(918,1116972981198831736),(919,8929061901822569136274),(921,297140974714950986839901093940),(923,1053941280395296874),(924,74962293218733705410248872),(925,122408203798455938494070850),(929,409875400350056518),(930,9335174029561080512725),(946,684627416971264024),(947,1085498367851995281),(962,5111781311226268831380322756690120),(963,626472924366164552817562976456),(977,8966176069101918019757),(978,132506923630797),(980,819735405792378934),(982,837768498281513018),(984,98967590600790),(986,80273610948698),(988,837771247530205330),(990,544999333566062641),(992,4612231017761558331496),(994,100615380738099),(996,1026919683100868776),(998,1135006073687965820),(1000,134702725243034),(1001,100617260548156),(1004,1085497268139040913),(1005,139104597278893),(1010,9187564044325960188108),(1011,76473708765686172980248776),(1061,1035926881885814886),(1087,623994324130717185556325417147),(1088,6980165667),(1089,1116971880479072305),(1090,6107389974),(1091,102816283074587),(1092,1094503917638443206),(1093,544999334170386520),(1094,2028448957264014187371642338213922),(1095,100617260703894),(1096,100617260548153),(1097,614090803816416130059610947782),(1098,1058448728514674830),(1099,463901001410535466),(1100,103366642720795),(1101,828762948495417479),(1102,103366643761179),(1103,1094478076094898346),(1104,7583760431),(1105,1080949679992578107),(1106,1071984270166999257),(1107,85767947247672),(1108,6107389966),(1109,481917598943272974),(1110,1094477525801844870),(1111,282280554095039643588122443794),(1112,66524144877606),(1113,68723436617776),(1114,1135043461982617785),(1115,623994324130717185555184304282),(1116,139104596893867),(1117,139104396075240),(1118,1139547611231568050),(1119,9335137999664885547210),(1120,1139513522008596634),(1121,80273610948694),(1122,8965955389421037936726),(1123,139103523545288),(1124,8781690611216795689130),(1125,8781442908839042203787),(1126,136351656362041),(1127,1040432131183337622),(1128,9187573042176412975271),(1129,1121496924475826326),(1130,14315123807345938333762),(1131,16980418748),(1132,589316285113278448538689577094),(1133,1139547611231617208),(1134,133606032556210),(1135,846779546229497995),(1136,103366643826827),(1137,824241204979908742),(1138,8781708627814328426662),(1139,500184299868763656465291255862),(1140,1139547611231699122),(1141,1094504467595583658),(1142,1139547611231748312),(1143,1121524407836917846),(1144,1044962120432017583),(1145,1040432130981970062),(1146,1089997560506671187),(1147,138548934582331),(1148,8389001245),(1149,1035930179346415677),(1150,1089973374874959933),(1151,8781492448434473517195),(1152,247613398103517356855681761295),(1153,544997684231585830),(1154,121508115734677),(1155,116560246309013),(1156,9298276039463033012434),(1157,8781492448984833335435),(1158,1035923583082487942),(1159,1085498363892539559),(1160,16711983288),(1161,842274297670213779),(1162,1085498366644265136),(1163,1071985917487980717),(1164,132507124498537),(1165,481918149437284378),(1166,3758481425),(1167,8892402597003522752554),(1168,1085498364496576681),(1169,833263249520951440),(1170,102816753819802),(1171,8892402629997462372525),(1172,50033618018329),(1173,2028404384168011861222355525255174),(1174,2170465435547780508135207559380998),(1175,481917598876090382),(1176,1117021357562339383),(1177,563016481592983602),(1178,71939720181062681064751242),(1179,1548344),(1180,136349642858551),(1181,9150422825756194070571),(1182,1548473),(1183,463901001343385614),(1184,563016481593065532),(1185,1071985919098314891),(1186,1071985919098216587),(1187,8120623152),(1188,544997684231733304),(1189,1139543212648317098),(1190,76171514204269013838307544),(1191,1139543212648267957),(1192,9298280542513911234761),(1193,1117027414004408500),(1194,139102986403957),(1195,139104060407989),(1196,1071960626908471438),(1197,517946946456313882),(1198,486447588594638895),(1199,132506990731465),(1200,132507124957233),(1201,1099011915781652655),(1202,128100017651782),(1203,131953073455153),(1204,131951059410991),(1205,563012083009683516),(1206,15089828501748159987722),(1207,131953073455164),(1208,999920071676330040),(1209,3691200537),(1210,1026942225639637192),(1211,74962293218737005958824136),(1212,851282596235452572),(1213,136904500256972),(1214,136351858401432),(1215,1094478076094898330),(1216,544999332425170969),(1217,69519986937908557633470598),(1218,8486326530506415587462),(1219,16616688732438838669006218255830958086),(1220,213009),(1221,9298280542513307254996),(1222,16107307098),(1223,1094477526070509718),(1224,1094477526070542490),(1225,132506990739505),(1226,9335137998015148269772),(1227,1035875196986581031),(1228,85767678812187),(1229,954875282531164297),(1230,14564253830),(1231,133605831188693),(1232,136905573990569),(1233,1094498968359362743),(1234,563016481593032760),(1235,247615514018863101733507317766),(1236,309521583517147093152165019677),(1237,8966189605742343676104),(1238,8389066781),(1239,563012083009732682),(1240,1121528814340202672),(1241,58830046847035),(1242,6107144209),(1243,2028466291749516060052333485178886),(1244,16175161566),(1245,125358889861273),(1246,132507123916849),(1247,1085498360200888345),(1248,58830046847005),(1249,134702725243050),(1250,3959660566),(1251,60452784991338113027678348),(1252,385050),(1253,1099011914909311159),(1254,1071984270166999240),(1255,3691380761),(1256,100616656593031),(1257,9335169527061703000269),(1258,950360688727310483),(1259,9335124487215729164461),(1260,5838921754),(1261,8389066805),(1262,6107144214),(1263,15089945614031377539106),(1264,180241),(1265,1139544861982884040),(1266,8389091384),(1267,122060287451281),(1268,8892402627248079167657),(1269,130307027828941),(1270,463919145969704985),(1271,48384350666807),(1272,1139547610493149365),(1273,544992186337779753),(1274,9335151511563212128460),(1275,101167352135815),(1276,851278747542053002),(1277,1139539913106481325),(1278,1139547609687875765),(1279,8486331036855090659496),(1280,128101225758808),(1281,58829979664443),(1282,1139543762806857929),(1283,91816133935174),(1284,8929070911221921120426),(1285,71939609680746622754275463),(1286,824256049930616982),(1287,842270998262898835),(1288,1139544862318100653),(1289,56630755123282),(1290,15772475614),(1291,1071983720075427945),(1292,1121523865060974759),(1293,9187550532427432263849),(1294,5838921742),(1295,8781695141208057634985),(1296,1121529913046130869),(1297,47832514355250),(1298,50033618018359),(1299,73450729886136926427529384),(1300,170160459558587824708729868625326983553058),(1301,59380809351239),(1302,1121529911972389045),(1303,3959881757),(1304,1094477525197996179),(1305,9187564045425740382425),(1306,14757656497436332810258),(1307,544997684231815255),(1308,8120664089),(1309,119305132736616),(1310,16175128798),(1311,136905372827879),(1312,1071986469458690252),(1313,8781713157805590683853),(1314,139104530301141),(1315,2028384577127457100133599765872650),(1316,517964540790104093),(1317,58830046847058),(1318,121503216263250),(1319,1085498366912733360),(1320,30226503194151745571012633),(1321,134702725243019),(1322,522480785875066962),(1323,1450044),(1324,2454431560583041301546289728946210),(1325,68727262117917),(1326,1085498367650767017),(1327,1053937981860438171),(1328,1035943925054292115),(1329,8633918497494601515146),(1330,544999332425162777),(1331,1237018),(1332,842273746773524627),(1333,11326598117525976858630),(1334,1121523315305160857),(1335,702608824896806962),(1336,3959832605),(1337,1121530462130856117),(1338,50033617985565),(1339,626472622171621152806246392008),(1340,1071985919098437770),(1341,1171482),(1342,9298244511517399384268),(1343,15089999657227509891106),(1344,626472622208523650349258932396),(1345,76473561182725833756418252),(1346,842273747780214938),(1347,614090803816416130059610947655),(1348,5838675985),(1349,2028456387322249135360833805762570),(1350,68726658129949),(1351,134706416558269),(1352,517963990832963606),(1353,262474119589653374185372729350),(1354,122060555919505),(1355,8412715184700299354257),(1356,1053937981860438159),(1357,1450040),(1358,279804675381685588074122461199),(1359,132507124990008),(1360,2312442300053332916468614301057042),(1361,12507189738243388162054),(1362,73448811145479500027363354),(1363,30226503194151745571012630),(1364,145657470096019569166547312004427082432546),(1365,50033617772569),(1366,1139539913106366621),(1367,517963990832963654),(1368,1269782),(1369,8965964399367460831366),(1370,8892402629447505019053),(1371,98414076256338),(1372,1121523865061089449),(1373,9335169527061367455956),(1374,9187451394952519974969),(1375,1121523315305275561),(1376,8929066404873044705419),(1377,9335174030111171870889),(1378,68725584314397),(1379,8781442908838840983698),(1380,563013732679901244),(1381,9335147006313780453588),(1382,797232803033186448),(1383,1139547609419415733),(1384,1139547609687883957),(1385,1139547610225033376),(1386,10402586649),(1387,2535581007851665260734022372622370),(1388,1139544861915709645),(1389,12416163869),(1390,76473524199131605439324246),(1391,1121528814205739184),(1392,76473745654672369502593229),(1393,1139544858761240749),(1394,1135041812513890484),(1395,103366642786331),(1396,108807788399861599707005000),(1397,1121523863249158325),(1398,517973337956999259),(1399,94015492808802),(1400,111611974123661),(1401,614091710584585833374241325254),(1402,13466573562360965169186),(1403,9335169527061367455961),(1404,563013732679901276),(1405,124806583189619),(1406,623996742166823858302160109778),(1407,122106119917489475364913186),(1408,48384350699527),(1409,1121529913046163637),(1410,1378133375638200343),(1411,1139544311555596466),(1412,1040432681274646678),(1413,222108463186019),(1414,2434149150677748454006948261855266),(1415,70124486732194071539032209),(1416,1071983720075436198),(1417,48384350273551),(1418,1135043461982617789),(1419,8781713157805590683851),(1420,1094504467595583709),(1421,1089975025887764626),(1422,8929066404872709161106),(1423,116009685147786),(1424,846779545692643467),(1425,1058449279075721355),(1426,517972787127312443),(1427,1085498360469356604),(1428,8389091376),(1429,846779546028163211),(1430,131953609588753),(1431,94011465785358),(1432,100065222729782),(1433,1116992766971658265),(1434,1058448728716075162),(1435,8966189605742276329642),(1436,1071953480081825807),(1437,2535600816102142132265419658395682),(1438,15089733922307694616582),(1439,8389599285),(1440,8389361717),(1441,14315123789751940145186),(1442,14942272563556993163270),(1443,125359158263965),(1444,1026942775328309405),(1445,1639378441600868396),(1446,3959857177),(1447,14905419600110645796898),(1448,102816485294234),(1449,819754099772031030),(1450,133605831155925),(1451,8781442908838572466311),(1452,1058449279075868826),(1453,1094503917571219669),(1454,1085496714558021774),(1455,14564352146),(1456,1139544860908757171),(1457,282280555164959807612756787240),(1458,163425616307353245215308726278),(1459,8781695141208057569449),(1460,1094478076094660755),(1461,8117414157133615882380),(1462,8596975459854200217740),(1463,139102986313901),(1464,1049465169229701263),(1465,1040428282691272873),(1466,103366643761299),(1467,1085498367919235245),(1468,131953610326070),(1469,6107144206),(1470,1103514961828012178),(1471,1085498367852011693),(1472,4026982425),(1473,1135011021960085660),(1474,98416425255046),(1475,8966135548799832473746),(1476,16616688737389691836617105506075492358),(1477,3959816221),(1478,1040432681274695830),(1479,8781438389294415822982),(1480,4280162589091381600311),(1481,9187451427389522673712),(1482,517946396499173414),(1483,1139540460714762419),(1484,29922832695026112912244742),(1485,68723436568618),(1486,1071983720074961031),(1487,8781690634855624401031),(1488,9187564047074940698790),(1489,1053905541636317274),(1490,1121517817747382456),(1491,522480785875066930),(1492,1121528814340243657),(1493,1139547611231699156),(1494,9335174031210683580598),(1495,102264245985338),(1496,62125561430030),(1497,385046),(1498,463901001410535438),(1499,48384350765111),(1500,7563957791726800871560),(1501,9187577558973266985127),(1502,1080966175620202523),(1503,1121530463204548777),(1504,1085496717980573866),(1505,8929251051358054056050),(1506,55012618834602977764950150),(1507,56630687907854),(1508,8855473044873370222606),(1509,71939498793112749145948328),(1510,8781496958631842013354),(1511,8781496958631842013357),(1512,9335169527061300076717),(1513,9335169527061367193780),(1514,8892118868581959295122),(1515,824256600088977543),(1516,132506990272685),(1517,9298276039463032791218),(1518,1085464278964977830),(1519,132506721845423),(1520,5903647236803349512281),(1521,102816283992218),(1522,136351858450599),(1523,1071983720075149446),(1524,8966189605742276296870),(1525,8966189605742343676070),(1526,102816753819818),(1527,1071958427885191337),(1528,76473487157030168680571050),(1529,14832787602),(1530,76473561178222231981219978),(1531,71937949244090909535092874),(1532,139104395583661),(1533,1139539913509036205),(1534,8781492448434943377550),(1535,833262149740863630),(1536,131953878761530),(1537,1058470169796796554),(1538,1058473471284658342),(1539,1089939837421527130),(1540,16175194339),(1541,1139547611231781052),(1542,8486321992267675230262),(1543,247615514129579596624601300998),(1544,9335151511563211866284),(1545,8781708649256550097071),(1546,131951864545297),(1547,9298276039463032750258),(1548,9335133493863080468661),(1549,8781690634856295686279),(1550,8781442908838773792903),(1551,1071953480082710663),(1552,1004399485672153223),(1553,67404403669590202182320266),(1554,1085496717980590253),(1555,16175055023),(1556,1067475718978773158),(1557,589330187723269991831885406374),(1558,8781704123665549222057),(1559,544997684567400496),(1560,134705611301043),(1561,1121528814205984944),(1562,9150670557825929183400),(1563,1139547610761617589),(1564,1121528814339752105),(1565,1085498367650685097),(1566,1139544862318485692),(1567,486447590205251631),(1568,58830046847002),(1569,1139544860908757149),(1570,131957033476281),(1571,1094503917571219657),(1572,9187550532427431927977),(1573,71939609680742224103784590),(1574,116562394153159),(1575,56221839824645732097507474),(1576,8892398125847945208020),(1577,9187528014429429596364),(1578,517972787932479526),(1579,414381198463688733),(1580,9150422813659485626426),(1581,1116992773347287094),(1582,134704335896755),(1583,1135035757280059467),(1584,1103483076057931942),(1585,1094503367748239538),(1586,8929061902373466046630),(1587,15772401839),(1588,1067447679351627914),(1589,626464157735231702525732356240),(1590,133605830836370),(1591,1071984816164249742),(1592,589330189235921020824535269543),(1593,6936818041062713122950),(1594,15503966383),(1595,918845935957803149),(1596,8412715218235605360793),(1597,65288783476248604570755208),(1598,73146875099735434166681735),(1599,517972787999858726),(1600,727945317275275029472891748392),(1601,71939831077705953421156518),(1602,57181517570086),(1603,851281496925184150),(1604,130857656164578),(1605,15973834981),(1606,599232499111751435999570624679),(1607,132507124932784),(1608,1135033558256771143),(1609,72846562335905072721289382),(1610,132506990280879),(1611,101167351849095),(1612,75264635363083714307678375),(1613,74962256325246109491724454),(1614,126453501796454),(1615,136349106503793),(1616,71937580309209434941431950),(1617,9298276032309361516649),(1618,71939794188743396533059756),(1619,14462490573459618586630),(1620,1103480874954039442),(1621,9003105614086855344295),(1622,481918149437112331),(1623,9187523484988258820246),(1624,1094475876803190950),(1625,76171182144862937689718954),(1626,9150675058121249792105),(1627,9150639029324163661929),(1628,4827778040735130712100415426609286),(1629,1116991675178483832),(1630,1134973634403524694),(1631,1135040155125456982),(1632,58830449500202),(1633,1139543212849234093),(1634,85772310077578),(1635,828762948696924329),(1636,1067447680156934282),(1637,465521978879489530049099808910),(1638,846779546229465235),(1639,70729097265498520043225259),(1640,132506990764208),(1641,76171477315281164759933111),(1642,5111781311830583955540573393682601),(1643,522480785270988887),(1644,72846562308897770487283881),(1645,76473708765689468830515373),(1646,1067456478330634413),(1647,74960337634145321691955320),(1648,133050571571313),(1649,133057014268018),(1650,124806650757288),(1651,8412557571359201657000),(1652,68915413320611904489603206),(1653,138548129792113),(1654,9298249016208954138736),(1655,1089956880120168541),(1656,2028392006581302911773276692037642),(1657,247610677466957843638193053736),(1658,1121521666440790220),(1659,9150404784419448447030),(1660,914334090999971996),(1661,517963990832963609),(1662,4464630041924447559750),(1663,544999334170386488),(1664,1094498966211616915),(1665,15089733908563463725062),(1666,1085463728873414798),(1667,68915671624569631903293594),(1668,896317493198766215),(1669,1094477526137757831),(1670,68915671629080378624770198),(1671,68915671629080378624761991),(1672,15053052125886106107970),(1673,4464630029828476837910),(1674,1139532212162674826),(1675,9298262511619103187123),(1676,8781492450084345192587),(1677,8781474434036232470663),(1678,8781501455634198216843),(1679,828762948696760467),(1680,1058470170803429546),(1681,8670987630975357599883),(1682,626472622208523650349258932401),(1683,76171182144862937689759914),(1684,2028374673607142817089751238328326),(1685,1040432681274720431),(1686,69823878640316744065187990),(1687,8781690634856765399174),(1688,1085498367583584425),(1689,134698563764284),(1690,9298280542513306992820),(1691,170161290386944800003175935223805742743586),(1692,517946396499173398),(1693,71939461931154746920763562),(1694,1121521114201645228),(1695,1139513522210095258),(1696,810742502202212376),(1697,824254950418882710),(1698,846779546028318867),(1699,8412526040113959207050),(1700,564557786411420262863350186122),(1701,10469466139),(1702,10469466126),(1703,16175186149),(1704,1139547611231748280),(1705,1035891143395270746),(1706,596757225156504616630547234983),(1707,10200997911),(1708,837755298705260571),(1709,102264782405655),(1710,12215058455),(1711,9150620988537844391975),(1712,1085495069049110694),(1713,2028471242602572963435951522136070),(1714,139103120851101),(1715,4966629423),(1716,56630687907887),(1717,47832514355238),(1718,136123914136696357036982884273683326713862),(1719,8781447412438468468878),(1720,1139544311555645621),(1721,7583793199),(1722,265742617134940179),(1723,9664602198),(1724,1135039063398908045),(1725,134702725259445),(1726,3221610534),(1727,1237039),(1728,122406174417886808991981574),(1729,3154296849),(1730,16711983320),(1731,1080965627274182828),(1732,837769598330101899),(1733,1099011913835569335),(1734,1098981668943274043),(1735,8744797145060078903469),(1736,3154329617),(1737,50031738871825),(1738,8781708628364822446255),(1739,2434178864865948503441732438204450),(1740,1035944476689227950),(1741,810745251450986582),(1742,1040432681274515591),(1743,136351656362044),(1744,16949685320931284596141119062757670946),(1745,846779546430816403),(1746,10847144907794660253719),(1747,614090803816416128956676489358),(1748,6752319075129434103894),(1749,6899789433930282745942),(1750,37783396483986936012668976),(1751,71939609689777463791026342),(1752,8781708621766947094667),(1753,8781708649254805168267),(1754,1071983720075149455),(1755,8781474434586323828871),(1756,6715321992094548140166),(1757,117570471193471488425607174),(1758,11879292987),(1759,1121530463808970936),(1760,1085498367852257456),(1761,136905573728409),(1762,9187573052624927580329),(1763,1237006),(1764,72846562340434514563203248),(1765,76171255422869794552725564),(1766,563012083009732650),(1767,8781442908831458222106),(1768,1085466478122491990),(1769,14496825437),(1770,136903962919065),(1771,1071953480082833423),(1772,4827792911429812183138106617438374),(1773,1071953480082866215),(1774,792729753094307879),(1775,53199193189111658608508943),(1776,68725718564893),(1777,1085498367583789232),(1778,83568655564855),(1779,100065759379515),(1780,68723436568602),(1781,117570471175457089647689738),(1782,68723436568605),(1783,2028461339082406254346342005555206),(1784,1139514620849135702),(1785,1085498365570318473),(1786,797233352654331990),(1787,1026941675011047577),(1788,7583793169),(1789,1071953480081956893),(1790,9335156016808616181820),(1791,274752016621166614),(1792,626470506440751858062720368809),(1793,139103120367769),(1794,1139541013289525453),(1795,10884029392041627942946),(1796,1089971177260761147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2553309,get4 s2553309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2553309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb441982d90e0d 0x20c14a4e0b9006 0xe3410e88a91c1b 0x17cc4164e0f82a2) (w 0x209a708c51d0d56 0x20bc2f88e0f9c1e 0x1aa47074e139c22 0x1a8c319861b1c26)) (q (w 0xe843f6883305b2 0x382c40186af106e 0x382646288031c12 0x3812707c1990a31) (w 0x354426786290afe 0xbe41bb89a101ba 0x79435183c91be2 0x20ac7058d9f0c92))) (q (q (w 0x29bc3578e09106e 0x37c64018e09059a 0x31a2702c1950a31 0x5f40c086a70326) (w 0x36406781bd0636 0xbee18082fb0012 0x6040c9827118d1 0x2406c80cf02fa)) (q (w 0x1a943118c5d170e 0xe9c3c782fb0d46 0x200c7048df10742 0x20ca17dc6af106e) (w 0x200c16682d9118a 0xbec6f343018fda 0x160c30642fb9006 0x29be2808a6e918b)))) (q (q (q (w 0xe9c62ec5010f1d 0x200c18082fb14de 0xf3217dc6af106e 0x1924351430184c2) (w 0x29be6e788028d5f 0xa0a634c107031d 0xa945944de78136 0x38260a888269be3)) (q (w 0xea43f683d9065a 0x15d2705c803106e 0x384e2a3854b0826 0x182c48a845107f1) (w 0xa1c0c283389c2b 0x36ee0a48dba9c2f 0x7340e38e198d6a 0xe1c1d68e17075e))) (q (q (w 0x4046f543af871a 0x7340e389869bd7 0xe1a70bc21f044a 0x25ec28b4e1b844e) (w 0x334270ec51509fe 0x387e4188cd18b9e 0x386a710c29b054a 0x2eb4474882f059a)) (q (w 0xa9461988309c47 0x167414085b70536 0x146c292882f044e 0x187a711c82d1c46) (w 0x147c246c61b091a 0x1ad435e86cf0e6a 0x389e2928bac9c4b 0x261a714c4930c89))))) (q (q (q (q (w 0x54c4134e2b811e 0x147c31c861a82a7 0x387a716c719035e 0x261a14fc29b053e) (w 0x2643ea4e1f802e 0xa1c140829f1c56 0x200c3d78829102e 0x382c17d87d50fda)) (q (w 0xfcc4cf8786853f 0x2546c04e2b87de 0x38be10f82809b03 0xa7a718c0dd05f1) (w 0x18ac319866f0406 0x1f5414082cd0a4a 0x105c2b9429f85f6 0x20bc71083d68ae7))) (q (q (w 0x1ebc40b8d809c67 0x89c1eb8b4f127e 0x20a416782d71c66 0xb5e0e783330f5e) (w 0x387a719ce210501 0xa1c19b80570542 0x20bc70fc59f0502 0xe0435285b71c66)) (q (w 0x73c3d78829102e 0x1e3c28083a50742 0x73c45882d7074e 0x2c440e2829e85af) (w 0x17bc29285d507f2 0xb5c41683811056 0xbec3ea8835119a 0x1404351864f0d4a)))) (q (q (q (w 0x367c1d083a70f1e 0x200c3f682d91066 0x205c70f429f9c16 0x30fa70fc7af1052) (w 0x71c35a86cf0386 0x16dc14f882f1c3e 0x20a416c83810d4a 0x20d446682d70f5e)) (q (w 0xe843f682fb0faa 0x1e3c28083a3074a 0x382c4018d9f074e 0x14943278dae853f) (w 0x186c4194daf8bde 0x1ad4367851f1b5e 0x20a445881c5038e 0x20bc41687af1056))) (q (q (w 0x37ac35a4e1f8c66 0x1a8c2ea8e1e9c67 0x140416b882f0d4a 0x2fc0a986b885af) (w 0x1ebc40b8335071a 0x22c40e681c7035e 0x1e3c14f82d7044e 0xe841d283a70746)) (q (w 0x1ebc41488cd1b3e 0xbec3ea87ed1006 0xa1a0a9c8351c16 0x127c70a41cd8136) (w 0xb5e31c81ae853f 0x644112821f1c65 0x1ebc4148817071a 0x151c711421f8136)))))) (q (q (q (q (q (w 0x192426a867d0ac2 0x1aba24fc7ed1bca 0x31761d083a718ba 0x205c24f8e170715) (w 0x38243f687af1052 0xb34474851b18ba 0x127e7048c5d0712 0x2e540a881c7043d)) (q (w 0xf641d182d9104e 0xb6410f4de58fda 0xd3c70487ed1066 0x127c4198de506a6) (w 0xbec3ea87ed1006 0x61a0a9c1531c16 0x148c2ad41878136 0x14945f3421f980a))) (q (q (w 0xdb41b887b085f7 0x37962c287b0893f 0x382e12f826b0b61 0x182c30685df0fc9) (w 0xb0415f87b08fcb 0x385e03c80b29c2b 0xd0c0348c1f1709 0x373270fc1e9171a)) (q (w 0xc6c2504e238a3a 0xc743504e339776 0x1a46114e358642 0x38de28e861e9847) (w 0x16726d4cda918c9 0xf6a71cc3811696 0x4444614e3b8742 0x38fe319888a9c7b)))) (q (q (q (w 0x195c2c7841f0d01 0xc5c6084e4193e2 0x287a721c1bd0cae 0x84c45d4a1f842e) (w 0x391e1748b069c8b 0x1522724c57b1175 0x17546d74e4b838a 0x3936044874c9b5f)) (q (w 0x334257acaf50b99 0x1cac2e64e4f8536 0x30fc2d086bd0882 0x394e2ee8a3e9ca3) (w 0x1a0a72ac6571821 0x135e1b9857d09ae 0x22aa72bc51d0b41 0x384a72cc8030136))) (q (q (w 0x397635e8e5b8e4a 0x397e41381511b9d 0x398618b831d0685 0xea4594829b1cbd) (w 0x151272fc803106e 0x5444e44e6387fe 0x399e70489c89ccb 0x397e72f87d51006)) (q (w 0x364c3a681971c39 0xc145b14d939056 0x2d8e1c583890446 0xd943c78e030edd) (w 0x38841ed83dd074e 0x39a66c08b4e9c43 0x1cba735c58707f1 0x20c07989350012))))) (q (q (q (q (w 0x183a736c8a9110a 0x27c46e887b10bba 0x20b428e85470ac2 0x27c60e281e903b6) (w 0x373e1ed829b1b9d 0x123421583811cad 0x151c2b386bd0e6a 0x27c441688310a3a)) (q (w 0x20a473681c503d2 0x20cc33286870f5e 0x27c64018153105e 0x364e1d38d930f1d) (w 0x29bc733ce670fa9 0x200c70483db0536 0x1d3410e8d0494df 0x22a44c4859f0106))) (q (q (w 0x200c2e7882f0856 0x1ef46174d058b6e 0x37d464147bd8ac6 0x7a44158add1b5e) (w 0x3640be4add82a6 0xd2c3978197019e 0x62c4c480f30e9a 0x20b40f48d8f15ba)) (q (w 0x54c68288310f7a 0x18cc7048835104e 0x140435285b71b1a 0x397c40183a70f1e) (w 0x1ef63558a6f0742 0x399a4aec42b12b9 0x231a3dec8030f7a 0x38246e74a05940a)))) (q (q (q (w 0x38ac3104a6f9006 0x319256ec6491056 0x127c6d44d0583b6 0x175c4f84d8f82a6) (w 0x195c28086a51b1e 0xe8c62e8d8d0f1e 0x29bc1d083a5074e 0x1ef44138e5f1006)) (q (w 0x1ef44e487d48f7b 0x143a3dec8031c12 0x3cc3e949f192a6 0x54c383818b059a) (w 0x200c41381510752 0x3cc1a44707906e 0x1f5472c882e8fa7 0x1a92537c5ed0bd2))) (q (q (w 0x36362db8c5d8a02 0x2e2c30083a10f1e 0x17cc416856307b6 0x1aa47104d8f906a) (w 0x16dc4ae4da9906a 0xe9c3c785010d4a 0x36a44178d730742 0x29bc4188d8f0faa)) (q (w 0x200c41387070f7a 0x1e3c6c6859a94df 0x38441ed8b8b0742 0x2b7441788330856) (w 0x1aa42f6852b0be2 0x364c1ed4d8d904e 0x29bc6c687d50d52 0x209c38387bd1006))))))) (q (q (q (q (q (q (w 0x14745b184e494df 0x1b4454b8c811332 0xd7c3b786b50332 0x20ac41483d906ca) (w 0x1aa40a983290f5e 0xac43a682ab055e 0x200c41387bd14de 0x19bc28089549333)) (q (w 0xe841d383d30f1e 0x20bc2b1842b1332 0x17cc2f88831105a 0x1c1c3de82750bda) (w 0x20d45378803104e 0x266673287d492ab 0x2556401882712aa 0x10ac70885fd0b35))) (q (q (w 0x20c456e882f1066 0x1aa42f6852b0be2 0x29bc4aa8999104e 0x1c1c3de8803104e) (w 0x1c1e22c859e8bfb 0x4e23dec1990a29 0x18d43d0495586de 0xd5c3c449998f3a)) (q (w 0x2b7623a893294df 0x2872171ca6b05c5 0xf0c5a94a6b8116 0xa8c4a34b63877e) (w 0x36360f38c229903 0xd2a590c23f1641 0x34003800b034a 0x2b9c19a4d8f99ce)))) (q (q (q (w 0xe7c13083d09b27 0x26c50e4da98736 0x37d6132839c9b9f 0x38463058e0984de) (w 0x1b0a710c1e917cd 0x16143fc46c38002 0xf8c25c4e2b96a6 0xa5c06f4e5987be)) (q (w 0x20c0e2827b1cbf 0x3141714e678536 0x2ecc06f42e38342 0x1bce37983bc9cdb) (w 0x1132737c47509c1 0x10c0584e718a4a 0x39d64e480de9ce7 0x37a73bc34f0d69))) (q (q (w 0x2e0c1cf4e7997fa 0x2ff45c1c241073a 0x189431382c89cf7 0x9bc1338c328c4b) (w 0x39f60a1873e8c4f 0xd22529ca530015 0x11d45624e7f841a 0x3a0e2bf855c9d03)) (q (w 0x1a02742c09b01bd 0xad414a4a8f951e 0x1da2744c2331d0f 0x2f02599c9391666) (w 0xd3454d4e8b8476 0x3a3e07d8bb29d1b 0x3a4615c81db052d 0x3a4e0ed8a0d052d))))) (q (q (q (q (w 0x1a026a3c00b1a8d 0x56a74ac65706ea 0x1d6274bc00d0016 0xf140054e998112) (w 0xb043e44e9b91c2 0x2d145a74e9d857e 0xdac6c74e9f8212 0xf1466e4ea186de)) (q (w 0x3a86750834499bb 0x2f0a667cccf0731 0x351c2d74bc390ae 0x8f2751c6a919ca) (w 0xf146fa423d878a 0xa8c04682829beb 0x3a9e2c286069d4b 0x3aa63ae83570e8d))) (q (q (w 0x2c755c1a50685 0x37d45e94ead800e 0x235c1cd87c905e6 0x21da6fac1b7078a) (w 0x56a757c79b0776 0x50c4204eb180ce 0x351c1cf4eb38f36 0x11c09a4eb58f92)) (q (w 0x351c74b839e9d6f 0xe745ba815a9d73 0xb0448783489d77 0x3a82487c6a906de) (w 0xd343414ebd99ce 0x3b0616683889d7f 0x3192761c1410319 0x9e44544ec583c6)))) (q (q (q (w 0x5441d48b290716 0x7141a683489d8f 0xe161c282829d93 0x3b2e1428ec907b9) (w 0x1fba766c5770d05 0x1bda767c8270216 0x78c1b34ed18296 0x385e15f8e169da7)) (q (w 0x31b276ac43d09c5 0x3b5e1798d0b0356 0x36aa76cc2390739 0x1e40bf4dab82b2) (w 0xc002815a9db7 0xf644508eae9dbb 0x382411d85ae9dbf 0x339c69f4ee18d52))) (q (q (w 0x1f2475c4ee38016 0x3b661e18ed89d73 0x3b961cd8b231159 0x3ad61e083c51d69) (w 0x582773c31b0f91 0x1fa2774c003000a 0x1ec0bd4eeb82a2 0x3b6e1e58eda9ddb)) (q (w 0x1782777c5850d05 0x3ab2281c3cb0a06 0x6a47554ead8f92 0x3bc610583489d57) (w 0x360249dc93b10dd 0xdbc6964ef3818a 0x1b140874ef59d7a 0x1b161798ea0821f)))))) (q (q (q (q (q (w 0x3a860cf819d050d 0x1cca77bc3a70e7d 0xa944a34733882e 0x2c261b78b089df3) (w 0x31b23b3c6a90ecd 0x34ba77dc3450222 0x1a02697c6a90a4a 0x1aa46da4d179a2e)) (q (w 0x29e63548a789b6b 0x1b125cbcb9717a5 0xd1c27046c58f46 0x24642a447a389c6) (w 0xddc77749198802 0xdd432686809ddf 0x37063548dc09dfb 0x152a642c1cf1909))) (q (q (w 0x25943414eff8802 0x3c0602a86b892cb 0x1e7a781c3bf0f61 0xd5c65d4a6f94de) (w 0x343904f0596a6 0x202a390c00b000e 0xf243d64f078802 0x3438f4f098796)) (q (w 0x187a785c00b000e 0x207c4464f0d88ea 0x9a446c7bf10a2 0x9b40bd40278416) (w 0x99c6614f0f879e 0x16bc1308ca49987 0x38c43154f118d52 0x27446974f138c52)))) (q (q (q (w 0x3c562ed8a3e9a5f 0x4da78bc5851aa1 0x1b12778c36f1de2 0x16ba362cbd1078a) (w 0xfb45794f1984de 0x53c21884e49e37 0x3c7612f8d468863 0x73c63f4f1f8426)) (q (w 0x3c8e66d8d249e43 0x31b2792c09b16f5 0x204a793c7c9001a 0x3ca6405880f19fe) (w 0x18aa795c7c918d9 0x3cbe18b8f2d864a 0x3cc6407822710d5 0x3ab2799c8a91029))) (q (q (w 0x155c4074ead801a 0x33ae67588768aaf 0x1aa453c8c891a8d 0x4440d24c8999ca) (w 0x3cd61a2834313ee 0x3cde0de86511821 0x3ce61cd88e102b5 0x3cae0068ce51e55)) (q (w 0x3400580070f69 0x3c2e4298f0a9e77 0x3cea79ec40110c5 0xdb45674f3b9076) (w 0x3d0606780ee9e7f 0x1d327a1ce8f0ec1 0x3c943d04d919b22 0x5fc25380ee9e8b))))) (q (q (q (q (w 0x1f244744f4782f2 0x17a42e78ca49e93 0x3d36015898e9e97 0x211a7a7cf33108d) (w 0x1b0a7a8c81502a2 0x21ca361c7ab1002 0x21c27a9c877134a 0x3b127aac815044e)) (q (w 0x4ec4e44ec58372 0x3d4e7a988749eaf 0x33a27acc2450b69 0x3042674c00b000e) (w 0x19245dd4ae395c6 0x3d7618d82fe9eb7 0x1e2c7afc1431009 0xb9e08882e69ec3))) (q (q (w 0x3d8e48884a118c9 0x31964ff8c8d18c9 0x21cc4358ced174d 0x27144428790991b) (w 0x1d960ab87649ecb 0x1c827b3c2130ab1 0x86402647218f2a 0x33261388cc8809b)) (q (w 0x27a26bcc2711af1 0x17bc59b49e98bd6 0x3b660ac8ed8966f 0x1c3a784c3c71e11) (w 0xc7460c470f8be6 0x3da62f58de29833 0x3a4a529c53d14a5 0x1aa46c64e938d52)))) (q (q (q (w 0x32be1b68cae9b1b 0x33324d5c5ef1355 0x14ac69d4ccd81aa 0x387e2f98e1e9a77) (w 0x37d2611c6a91845 0x13e45414df5837a 0x321e18e8c869507 0x336a586c5311619)) (q (w 0x67c5234cdb837a 0x33c60cf8cf0948f 0x3522638c52b18e1 0x14cc2e44d4984c2) (w 0x36be29e8dae8b93 0x2bd254bc193152d 0x6844c34af58a66 0x1f960df87e4930f))) (q (q (w 0x1282362c1bf0d89 0x6e466a44a19222 0x38ce4888e3299ab 0xa7a541c64f1505) (w 0xafc3f2429f991e 0x21d46468862991f 0x20c467689809ed7 0x351a7b6c77b10ea)) (q (w 0x97c1244f6f84ca 0x3cc415387569ee3 0x10dc2d942a7844e 0x200e62c88029e63) (w 0x328e33989a51945 0x2dea7b9c4490ef9 0x1d7c42387a10112 0x205449488469eeb)))))))) (q (q (q (q (q (q (q (w 0x100441e4f778f02 0x30ba7bcc4b71522 0x9bc6594f7b8b72 0x340d28be69efb) (w 0x33947bfc0070016 0x20bc26287789f03 0x3e1613a85f49f07 0x3e1e3cb81471079)) (q (w 0x188264fcc9f10e9 0x23927c4c53d07ee 0x6a2472c1db0be2 0x17cc64d4f8b85e2) (w 0x17c46ca4f8d83d2 0x28d60008a349f1f 0x328e3398ca31969 0x3e4641684c50eed))) (q (q (w 0x182a7c9ce1f01bd 0x37cc02545e58bca 0x37ce61380de8097 0x1a5434884ef1331) (w 0x16ba4ccc691180e 0x328c7a94c078be2 0x3d4e04e82909947 0xe2a02ec05d148d)) (q (w 0x319c06f4f95843a 0x3e6611b82949f2f 0x28a2682c1b91a09 0x4ec4c44a2995ae) (w 0x3e6e0a8898895af 0x1e827cec63d05bd 0x35327cfc8151d86 0x30ac1494fa18136)))) (q (q (q (w 0x3e8e45c8c109857 0x3e9608a80d318e5 0x351a7d3c2890731 0x76c0344fa98466) (w 0x36c604e8db09f57 0x270a7d6c079016d 0x334c60b8367051e 0x3ebe179852b12c6)) (q (w 0x3ec61798983131d 0x3ece0d58cd31d55 0x260e178898314d1 0x3ed61ce83c51dc5) (w 0x3a5c0ed8bff06cd 0xe7c1e083c500ce 0x2ffe179823f113e 0x3b8e7da82391dc5))) (q (q (w 0x69a7dacb85073d 0x3ede1ce839b05e2 0x5e27dcc3650ef9 0xf1c7db4fbb8326) (w 0x3efe0418dc69f7b 0x3c027e0c043015d 0x36c2780c1af002e 0xe8c1704db18be2)) (q (w 0x3f162db859e9f87 0x359a71bc4751c6d 0x29dc1fc4fc78856 0x3eae15d8faa94ef) (w 0x3d2c4a5826119b5 0x3f261b289809e97 0x17b415d81db0525 0x3f362e98bd89f97))))) (q (q (q (q (w 0x2752595cb2b1f6d 0xc6c5b040dd81ba 0x2d8612788ae93ab 0x3302680c0d91a01) (w 0x334c6854fb78a3a 0x3f4648381309f9f 0xa5c14c820f1f51 0xfb42ea89e29f53)) (q (w 0x3f4e077818093c7 0x2c2024c0490849 0x14e43c24fd5858a 0x11a43a7478594fa) (w 0x3b1650f8ec494fb 0xcda7ebc29b0525 0x9a40404fd99aba 0x3f761dd896a9fb7))) (q (q (w 0x167a7efc5771149 0x3f7441b4fe18b72 0x3f8e3c7882f1062 0x129624c84a50c5d) (w 0x4c409b831f01e1 0x3f962e78a408c5f 0x211a1f2c3e51525 0x1d3a549c8711882)) (q (w 0x3f9e442818f0116 0x3f9a7f4c15109c1 0x3e44424feb81e6 0x3fbe32685d89fdb) (w 0x293e2258e0b149d 0xcda7f8c5851571 0x1ee20e5c3590396 0x65c28b40d581aa)))) (q (q (q (w 0x3fce73280de8f73 0x2ce27fac42b135d 0xa5a59cc38b0536 0x17a453b4ff7857a) (w 0x3fe61af86b494ef 0xf727fdc151030d 0x27043c54ffd9666 0x2ccc1ec4fff901a)) (q (w 0x1fbc1ab89aca003 0x1ff40a18972a007 0x1dc2802c77f0f3e 0x3e40c7500786aa) (w 0x2a3443550098136 0x403604d893ea017 0x403e17682330f91 0x2aca698c5eb1a61))) (q (q (w 0x403c1cd4ab39642 0x2acc60e900f873a 0x2d5e0f58b56a023 0x5640ab81a7158d) (w 0x298e4568a62a027 0x25fc0368157034d 0xed45a15015913e 0x40660ab81aaa02f)) (q (w 0x3a0e2f981df1d05 0x22b40ab81a70731 0x2ace5908ab32037 0x4062624c5f31891) (w 0x8242ae501982b2 0x406e0ac901aa03b 0x2a80fc3770271 0x8fc0d350219db2)))))) (q (q (q (q (q (w 0x40961d08bcca047 0x1a0a813c3d90536 0x73c3fc50299d1a 0x40343fc502b90c6) (w 0x17a4527502d90c6 0x40be0458748949f 0x1e6a818c29b128d 0x3c943cb50339e4a)) (q (w 0x409e81383dca06b 0x3d2281bc29b139d 0x1b444f4f4999ca 0x3cc736503992fe) (w 0x339c5f68344a077 0x2fbc1a44d8f9b1e 0x40f63548d8f03b6 0x294e5298a730015))) (q (q (w 0x76c55c821300d1 0xa62529c6a914a6 0xbc419f81a90056 0x346e0158d1a94e7) (w 0x34763548d1d0da5 0x37a570cae112f5 0xa5406f503f9f52 0x342601a8d08a083)) (q (w 0x3c9e310864d1e4d 0x1a0c326820f1e55 0x2ea42c1826b0cfa 0x249a821cd85118a) (w 0x25c17149278ba6 0x411e32589a0a08b 0x410a024c40b0091 0x14dc60488c712f6)))) (q (q (q (w 0x192427c84fd0c42 0x3ffe7ff8804a087 0x7d2824c4011095 0x142c34041f5805a) (w 0x41365198684a097 0x2dc65ee8b710529 0x3562547ca8f0a1d 0x1e5a6acc18b110a)) (q (w 0x11d46488401158a 0x414673e874ea09f 0x414e1208cf91a41 0xde282ac23304e5) (w 0x29741bc50578642 0xa6c7c943798642 0xf6c6b983d9069a 0x41665a385189f27))) (q (q (w 0x31861b68c610d01 0xa4c5f382370a45 0x416e2f982b516ae 0x13445c680330811) (w 0x417655f83711d06 0x83c50f88e50a45 0x2e341a5897d19ce 0x415250fc1e90be6)) (q (w 0x1e7282ac3c300f2 0x1d6a82fc87b0776 0x83c68250618562 0xc0048114a0c7) (w 0x122c06386f6a0cb 0x41a60fd8280a0cf 0x16400e81fb1711 0x6341428283017e))))) (q (q (q (q (w 0x26c25c4c30b031e 0xdc45e1506b8bd6 0x15ec1b78b0ea0db 0x9ac8354b0f83c6) (w 0x8145864a3f947e 0x36868348da0961b 0x41a61ee8b8907b5 0x3d408e80bb0315)) (q (w 0x64604181908177 0x1d6a63ccc790a29 0xea431f506f93ce 0x5ec09480b68c7f) (w 0x49c077412980f6 0x6040bf84a30632 0x241ce839b00c6 0x89c1c6412782b2))) (q (q (w 0x1a945bb83cc8947 0x41c60cc8df696ef 0x76c1a18a730691 0x16ca539c5f10482) (w 0x9b405b4cf999f2 0x283e1788a0ea0e7 0x1aa468e833b1a31 0x79c17881a49a33)) (q (w 0xd1283ac349068a 0x7a42af507786e2 0x41ee1b58344a0f3 0x414e6018b2120a5) (w 0x282a772d01b1dc9 0x40fa505c6a903da 0x406e35480830136 0x2efe2c28bbf0c19)))) (q (q (q (w 0x2974341503f8d52 0x19f41bc868294bb 0x2b821bcc5851572 0xde635483790a0e) (w 0xfcc3d2857b14ed 0x39ac45d47a587da 0x39ae724852894ef 0x139283ecd6901bd)) (q (w 0x99c839507f88ea 0xde426a8eeea0e7 0x3a9e3548ea686f3 0x420630382130c15) (w 0x1ec2841c51d10dd 0x1762842c5fd13fa 0x10da843c5771466 0x1c65c50898896))) (q (q (w 0x2d765ae8cb98016 0x1732845c2d9101d 0x35fc1a4508d8e4e 0x42464a3875ca11f) (w 0x144a849c4fd13a5 0xce284ac501032e 0x255c5bb509785b2 0x42662bb89cc96ef)) (q (w 0x36e27a1cf430f1d 0x86c09c81370062 0x3fc416083770082 0x2b0c2914db98b0a) (w 0x161447685eb1436 0x3fc61a683dc9587 0x201284dc4750971 0x2f3a84ecf651ab2))))))) (q (q (q (q (q (q (w 0x1a925e7c5ed056e 0x17744a58a4f04c2 0x427e4b083dc949f 0x4162850c1db1845) (w 0x1e405b8043025a 0x2c6427c8aca825b 0x10c0654acb8a4a 0x1bc84450a3918e)) (q (w 0x1aa470589fb047a 0x42960ab8c6c93f7 0x2a853c0850319 0x348c4ac8f2f03be) (w 0x2cdc53c905300d6 0x414e12086a90a4a 0x1aa464d8db51895 0x3a1e11b8e869897))) (q (q (w 0x1122738c6a91ce1 0x1782443c3d9110e 0x2b644bd45e1878a 0x3b5a56cc6810a0e) (w 0x73268fc2f31a3e 0xe847c94ed7838a 0x624258845ea153 0x42b610e8cc0a157)) (q (w 0x21dc43890a90732 0x9fa854c5270a36 0x263c04d82a5038a 0x3104662886b0fbe) (w 0x139c280821d0466 0x3a6c66e86a50732 0x4ec0df90a9078a 0x1f5a13fc2f317c6)))) (q (q (q (w 0x347c119834d1142 0x21041e28e9b0732 0xbcc5f181bf108e 0x42a66808c6c8fbf) (w 0xbcc5f187df04fe 0x1f7e4b4828084ff 0x98c05380b301be 0x3514284821d04be)) (q (w 0xf1466e86a516ea 0xd2c0e28009000a 0x41fa857cbe301a6 0x21c443d90b18856) (w 0x4ec85790b3906e 0x4ec85950af97c6 0x345435250b397c6 0xf1474d8cdd1a2b))) (q (q (w 0x9fc0df90af2166 0x27243eb4cdd97c6 0x211c1e283990466 0x33765f1813b19ba) (w 0x11243a78fc10ee1 0x1a9428488c71312 0xa948344e9b904e 0x26c41c87b31032)) (q (w 0x42be5e68fc18fae 0x19c0308e9b04d6 0x1aa409d839502b6 0x21041e282f1037e) (w 0xe741198fc09d37 0x3a6e42083c51d36 0x1a941358f6f215d 0x1aa44208e9b0a02))))) (q (q (q (q (w 0x3a6e1e28cdd037e 0xa0c4b4803d016d 0x97c13180df0136 0x56c1ce821d0466) (w 0x39bc4364fc18352 0x4ec857cc41105e 0x14044638fc11dc6 0xf140df84e70a12)) (q (w 0x3a6c13f8cdd05e2 0x9fe0db81bd0d0e 0x33763548bcd1ce9 0x3b4274dc4750c39) (w 0x13b427484e50862 0x1d0c525840307fa 0xc5c31644318856 0x8dc78c4ed1864a))) (q (q (w 0x14bc30c4f198d52 0x68c2d04fc18a6a 0xf7c21850b3833e 0x42cc23a87431f82) (w 0x117425c44318856 0x1a0a7e0c4e50312 0x1ec2859c3490b46 0xa4c5b9854f156a)) (q (w 0x2d255ac2411ba2 0x41c285ac09f0072 0x2d42298043168e 0x5c449250b78166) (w 0x1ec4dd907118f6 0x26ea85cc0af18f7 0x3bb285dc5071dda 0xac0574eed89fe)))) (q (q (q (w 0x2446f550bd8262 0x5b40158130a17f 0x5b601c80b7016a 0x14640158175015d) (w 0x43060c980e5022e 0x82480dd01b031d 0x3cc86081392187 0x430602081b90326)) (q (w 0x83c28c8175016d 0x54c8608131026e 0x4306020882b0326 0xb043ea8ef91061) (w 0x26ec41a81290572 0x20ac860850709aa 0x1ec2094c1930fda 0x42ec0bf80e90786))) (q (q (w 0x1ec54b85070326 0x2ba85dc82b1376 0x36ac01c90c194f6 0x26ec03d90bb0276) (w 0x42ee41581530326 0x42f2862c1930a31 0xe4862817102de 0x3c720b7c1931b56)) (q (w 0xe741cd81790632 0x5e61e18f0282e3 0x1ec20b8c171016d 0x10c0b8807918f6) (w 0x5e44158193168e 0x64c85d816f0a32 0x1ec860417182a6 0x4a409d816f1376)))))) (q (q (q (q (q (w 0x20ac54b81710082 0x3c2094c1530326 0xc74575416f894e 0x20dc1e28c0a82e3) (w 0x1a02575c5b70b72 0x4a43b74c7b9fe2 0x6e40de82c49e07 0x13f44bd8c7aa177)) (q (w 0x42f641586af0c92 0x1ec2860cdd120d5 0x16e45758837186e 0x13543b74aeb8b6e) (w 0xd341aa8683218b 0x43260178408a18f 0x415e33e90570d05 0xe62865c627179d))) (q (q (w 0x2bac28d82ed15de 0x6e45818525105e 0x2bbc14950cd82a6 0x35cc1ed80df0536) (w 0xe840b8854d0a9e 0x14944178aeb219a 0x54c0dc8b030a36 0xd3c27880fc82e3)) (q (w 0xabc4d68fe30d22 0xf143c7883707b6 0x1ec40bc8aeb049a 0x17dc30887af1052) (w 0x3f641783a10cca 0xa6c2ce821d16e5 0x3ea22a6c5b907b6 0x23b46a8841b2192)))) (q (q (q (w 0x3a0c28d854d106e 0x3f42bf8c4903be 0x17cc1d0882b105e 0x90478c8cb281fb) (w 0x31d407e85251c4e 0x17dc0a987ed0be6 0x2d5482340fd82e2 0x3f46b987d48837)) (q (w 0x192460840fd8742 0x431c1ee4aef906e 0x1672713c57f054a 0xed41dc89af00ba) (w 0x37c0fb85b90a9a 0x3124417851b15de 0x20a471380df1b8a 0x54c0db85f706fe))) (q (q (w 0x314a2a6c0fd0fda 0xb2436d8e710c96 0x149450a85ef0476 0x1804392857295df) (w 0xf741da83530d7a 0x20da2b9c2a51ae6 0x20bc5758573217a 0x54c3ea82a515de)) (q (w 0x20ac3f687af1052 0x93407e86650a7e 0x15ce0b8854d0f62 0x8cc56382b51aed) (w 0x15cc2f9900f1a8a 0x5c407e854d0f62 0x367a07ec1531056 0x153607e81718742))))) (q (q (q (q (w 0x1e3c2f98b571565 0xac44d680df0e9a 0x3f40a988cd054a 0x20d44a3854d0536) (w 0x153641b87ed01fa 0x2da406980cd17c1 0x18cc02081a70ce2 0x3cdc60887b116ae)) (q (w 0x17cc119823f0e9a 0x251c06f829b0562 0x15ce41a85f71df2 0x1f52575c5f3204d) (w 0x15cc5758aef9142 0x2bae73383368ae7 0x54c3f689370ae5 0x153607e88cd0a9a))) (q (q (w 0x2d5c0d38ab116d1 0x409c14d83a1047e 0x27843a68ffd07b2 0x54c2f980fd119a) (w 0x15cc77c87d48ae7 0x3f441a87ed1aba 0x66436f89468ae7 0x20d43f685730a9a)) (q (w 0x42a41cd454d81fa 0x1fb22b9c2ed1e5e 0x1f5407e88351df2 0x9bc1358f8e81fb) (w 0x77c7b38b728dbf 0x90447586df0f62 0x14942f7857301fa 0x409a07ec1530a9a)))) (q (q (q (w 0x32cc5d6854d919a 0x1aa42fb81530482 0x2f866cd8d76975b 0x167c348821d2049) (w 0x209c310842b0c66 0x16e435481530836 0x1e3c808874c8837 0x26b41ca82b1071e)) (q (w 0x233460b8947204e 0x20ac3f6841b106a 0x2f8441b86a902a6 0x15cc0db8bad105e) (w 0x3d6c149441b82a6 0x23a4608838f17de 0x30426cdc1b70c92 0xf6433783a10c66))) (q (q (w 0x366c41a88cd0ac6 0x6dc5d68be10836 0x1aa407e882d0bee 0xa4a20dc1530ae6) (w 0x2f840fac29503ea 0x15cc20d87b10466 0x106e35480fd02a6 0x9041768e3b0731)) (q (w 0x149c14d8be102a6 0x2a925d6c0fd0836 0x2cd409d882709de 0x9043548bcd0742) (w 0x2f846d5878e97c3 0x20d45dd8623166a 0x20b42fb85470ac6 0x90414981c50a36))))))))) (q (q (q (q (q (q (q (q (w 0x15325ddc6a90a4e 0x17dc5dd88371eb6 0x7d414981dd0412 0x106c2938241175a) (w 0x3f607e86a902a6 0x3c0a0eec3a11ae5 0x23e41ee878f06aa 0x20a4834441b8fda)) (q (w 0x1f5415288170f5e 0x279a2a6c7d50136 0x1ef446389e789a6 0x2eee6ae8bb2975b) (w 0xcca5f0ce4d1769 0x30435b4d9b859a 0xf641998337060e 0x389e1ee82af0556))) (q (q (w 0x389a35bc3070d6d 0x1fb43d78829069a 0x409a738c15306fe 0x389a781c2410be2) (w 0x3c661bf87af1052 0x18cc41b86fd15f1 0x20bc26a868111b6 0xd543b786ab0be2)) (q (w 0x3f47388f19119a 0x54c2a687ed1066 0x1a044e187b081fb 0x1bf6659852914da) (w 0x7d42d7854f0d05 0x2824133826f0526 0x17c437e81bd036e 0x54c2a685f70482)))) (q (q (q (w 0xd543b788cd069a 0xf4c5c946fd8fda 0x16e434086330d22 0x23341a686fd105e) (w 0x135407e8611106e 0x1fb41aa876f119a 0x19548518dd481fb 0x1bf60cc8e950d02)) (q (w 0x13541a6882b1aee 0x1fb41aa876f01fa 0x4a46bb40fd919a 0x1fb41aa876f01fa) (w 0x1bcc183833281fb 0xf641ee8257055e 0xdfc3d7882902c6 0x42fc0c64cb38d0e))) (q (q (w 0xe6c09d88170f5e 0x1ad41998337059a 0xe8412b83b3055e 0x1ebc41483d907ba) (w 0x1fb407e8cb30f1e 0x4a46ae4cb382a6 0xac43c7874d066e 0x32cc41b83dd135a)) (q (w 0x3f8a07ec7ed01fa 0x1bf441b8cb39bc2 0x4a43c7882b09aa 0xac43b7874d0dfb) (w 0xf6c1a688cd06aa 0x17dc3f683a107b2 0x6f472a4e718b2a 0x2d1402981549cab))))) (q (q (q (q (w 0xcd40c58019018a 0x6bc3638d5d031e 0xd541ec89ad076a 0x205c3d788290ede) (w 0x3f40a9837f0fda 0x1e3a0aac2ab055e 0x20dc2fb81291966 0x1dbc0aa89ce8d8f)) (q (w 0x20dc2ca87ed0d8e 0x1bf43b741559aee 0x1fb41a688cd06aa 0x2dec41346c78bee) (w 0x2eb43c786a91cce 0x1bf607e882b0252 0x1fb46ae8d9312e5 0xf7437e876f02a6))) (q (q (w 0x554234874d0d8e 0x63a0aac5951ce2 0xa4c14d83dd065e 0x225404185f10482) (w 0x3f40aa882f038a 0x3f63f681530a9a 0x5561e089c30d41 0x252a2a6c9470fd9)) (q (w 0x378c46346c78482 0x1a942158fc48dfb 0xe8410e86fd104e 0x17b441583d9204e) (w 0x3f441886c7105e 0x23342a6829b02a6 0x87448f46fd8cca 0x1bf4416851d204e)))) (q (q (q (w 0x19942a6829b119a 0x1b1c41785ed1066 0x15360a980fd1062 0x16dc61b8de50c11) (w 0x17b410e82330b3a 0x1a1626786848dfb 0x176c34c89cf8ede 0x409c5f7860906aa)) (q (w 0x1bf45e681f516e2 0x54c2f6882b0fda 0x273a37ec0fd1062 0xd341aa85db0c0a) (w 0x37441ee8657186e 0x20b428e86fd0536 0x20bc41587ed02a6 0x176237ec0fd1062))) (q (q (w 0x42143d886570a0e 0x1bf462490cb0d56 0x20cc363854d106a 0x3f441885ed02a6) (w 0x17b481b860c8a9b 0x1b1e86088348bb3 0x1b1c1ba85d90edd 0x176641a85770cfe)) (q (w 0x1832363c3210d8d 0x2b94192831b1f4e 0x54c2ec86c71d9a 0x17b42ac854d0fda) (w 0x3f441888350aee 0x1b1e81887ec8bb3 0x1bf633288cd1359 0x19ba4e7c19518f1)))))) (q (q (q (q (q (w 0x158463cc665119a 0x1b1c6bbc60d1967 0x20c42f685d9197e 0x35da2ecc54d01fa) (w 0x35de07e88310bda 0x41326c9c7ed2062 0x16bc5f689c30c0a 0x378e6e885ed1056)) (q (w 0x1c946f2c32b1c25 0xf6c1a98a7f0c36 0x20a4417851d07ba 0x378a738c82d0f5e) (w 0x20c414d8e710482 0x30e40fa4f19906a 0x3cde07e88310bda 0x186c7338331031d))) (q (q (w 0x39c428e85610a8e 0x3cdc120882f0c1a 0x54c41987ed1e32 0x20dc07e88310bda) (w 0x20d42ec882d0a9a 0x147448f4d939b26 0x3cdc10e8241105e 0x3f441885ed02a6)) (q (w 0x20dc31a8835105a 0xf6c345859c923f 0x874120882f0a3a 0x33cc2ce4e71905a) (w 0xf6c1a9868b0b36 0x378c417851d07ba 0x20d448f829b1ce2 0x20b46c986350c7a)))) (q (q (q (w 0x20a42a688370bb2 0x20c40a9837f0fda 0x153613a883301fa 0x1a4a2ecc6c71069) (w 0xe840bc878f1bc2 0x20dc65f85d9179a 0x270c6df88350372 0x17b42948ab517da)) (q (w 0x148c12080fd1062 0x552363c1530a9a 0x2ad412086c70b9e 0x17b42a685230a52) (w 0x153607e883102a6 0x5545f88e490f61 0x148c2e781530a52 0x182a363c0fd1062))) (q (q (w 0x1a843d886570bb2 0x176607e88310b9e 0x176248fce6b0a45 0x17660a987b10782) (w 0x3f44188c09123e 0x148c0a986c70476 0x247e6e588368d8f 0x20d43488633210d)) (q (w 0x148c41585b7123e 0x247e1d088370a52 0x2ad66df8ae51d99 0x30cc3138e151246) (w 0xd5c54f4627906a 0x14a4604891f0c4e 0x2a7c2d38a088c4f 0x189c2918c0906ae))))) (q (q (q (q (w 0x3f4418854d0d8e 0x54a48fc1530fda 0x248c6194ae59412 0x148c572823b0b4e) (w 0x54c3f6854d0c4e 0x1b1c48f8835156a 0x189e07e88310a52 0x14a43138e1520d5)) (q (w 0x247c41a80fd1062 0x20c460489b08c4f 0x6e4161852901fa 0xb0e2a68627037a) (w 0x1d341618c811069 0xb0e2a687d50fda 0x32cc306829b0835 0x20c46048835197e))) (q (q (w 0xb0c363883701fa 0x1b1c20d88368c4f 0x189c2bb89610586 0x3f44188c090a52) (w 0x8ec10985d88587 0x54c4a58cd11176 0x189e16180fd1062 0x31e2363ce4d0505)) (q (w 0xe401b491f997e 0xce41aa80f30ede 0x2e416d88c30666 0xa8414e874d1732) (w 0x20c0498099011a 0x7c418182810a8e 0x1ec40e7893f080e 0x161447785770b06)))) (q (q (q (w 0x1fb42b0891f106a 0x1f5441980fd1062 0x106c36341f18a9a 0x8ec0f8860d0536) (w 0x20c40a9821d048a 0x1f54313883701fa 0xf4c19941f18a9a 0x110c34786950c2a)) (q (w 0x2f82203cb4f0e26 0xffc20386c78836 0xc0c2a48547090e 0x160c3d881cf07f2) (w 0x247c41a858511de 0x205c3d788290ac2 0x3f4418882b0fda 0x20dc2a687d51066))) (q (q (w 0x101e046906887ff 0x183414d841b0e9a 0x1ebc41483ff0837 0x1f543138837102e) (w 0x3f44188bc10a9a 0x7c42d785b7089a 0x181434241f18586 0x27f432b8c3708a2)) (q (w 0x20b4477855887ff 0x2341428bb5038a 0x1dbc1ff8e150e9a 0xf7441a834d06aa) (w 0x20c4415829b128e 0x292c309859a87ff 0x1a8c41384e70856 0xfe463c83c10cb2))))))) (q (q (q (q (q (q (w 0x34c42bc88350f62 0x1774790882d11de 0x182c2b085b70bb6 0x1fb40a983ff0c1a) (w 0x20cc07e88311056 0x1f540f8882f0586 0x23bc41a42c38a9a 0x1fb42b0891f1e42)) (q (w 0x15343ea883301fa 0x20bc16188370836 0x205c3d7882903e2 0x15343ea80fd1062) (w 0x20cc790882e83e3 0x166c21588268587 0x20b4417851d0b6e 0x20c42f488330bd6))) (q (q (w 0x1b1a1ffc1f101fa 0x20dc1ff860f0536 0x17ac41682c30ac2 0x20c42f487ed0faa) (w 0xffe0f8854d01fa 0x8743a681551c29 0x180c5da8281011a 0x17ac41681cf0536)) (q (w 0x183c2db8a2a811b 0x14740a983ff011a 0x20cc0e7882f18aa 0x17ac41682c30ac2) (w 0x20c42f487ed0faa 0x2360f8854d01fa 0x2fb449285cf14bd 0x2fcc31641559c6a)))) (q (q (q (w 0x167a0f8c0a505da 0x87441382c38856 0x20bc0f88dd1179a 0x1a8c35085b70b9e) (w 0x20ac70043ff8bda 0x17b43288dd10c9e 0x19443d88dd10c16 0x17b40a9808d07fe)) (q (w 0x309a1ffc0fd1062 0x3f44188d9f207e 0xf043d88dfd0742 0x2340a983ff0742) (w 0xfe42c3909e87ff 0x233454f85db0837 0x20c441586490c9e 0x106a243c08d01fa))) (q (q (w 0x1a8435184511056 0xccc69889968837 0x18b416689470536 0x1f54351841b0932) (w 0x12665df88348837 0x24dc24c83570835 0x1fb407e8831011a 0xd3478b88cc8837)) (q (w 0x1ec4243841b0933 0xffc04680fd1062 0x34fc52f83988837 0x6e417683c10bb2) (w 0xffc0a9808d0836 0x3f424c88308837 0x366c6674487811a 0x121c49b81530fda))))) (q (q (q (q (w 0x20b46b881cf0f62 0x106c2f585e91812 0x20c43f683ff0faa 0xffe0a9808d01fa) (w 0xe6c3188d010905 0x20b40e78d9b0837 0x233454f85eb1812 0x2f3c605864f0faa)) (q (w 0xffc1e285dd1422 0x23407e88310fda 0x16146cf43ff82a6 0x20da243c0fd1062) (w 0x5e43c78499935a 0xd5486286808a9b 0x15341a685d9919a 0x54c1ff87ed090e))) (q (q (w 0x17643f6454d8742 0x40322ecc333069a 0x73c34885470b2e 0x17ac2f4882d105e) (w 0x5e437e878e8b2f 0x20b4477857b106a 0x20dc07e883102a6 0x99c3f2460387fe)) (q (w 0x5c42c2864b0f62 0xc9404680fd1062 0x20dc3f685970a9a 0x158407e883107fe) (w 0x5c62a686330742 0x1ec42938585182d 0x2dc41198241071e 0x5c406f85ed1ba2)))) (q (q (q (w 0x3f441883ff011a 0x14fc2a6832502a6 0xffc24c41718c06 0x4a4640874c8933) (w 0x12663f684990f1e 0x62c0c78ef30669 0x357459f8ffd169e 0x1fb440b87af1052)) (q (w 0x233441a83ff106e 0x4a44d6878e8a9b 0xffc41b891d0e9a 0x20d424c854c8253) (w 0x29ec14b4499919a 0x4ec2f285730a9e 0x2f3480782410f62 0x126406f85ed179e))) (q (q (w 0x20c41ff808d1056 0x12660b8815301fa 0x1d344f0842f1bd5 0x230c35a859f013e) (w 0x121c05283b90d16 0x35dc41786330c82 0x8fc1208c6f043a 0x1ebc41485ed179a)) (q (w 0x20dc04687ed102e 0x20d40b8815307fe 0x126407e883103ee 0x15360948fd8890f) (w 0x1f543f681cf06ae 0x15ec4168835090e 0x121e24c80fd1062 0x193432587e50f61)))))) (q (q (q (q (q (w 0x146c2a344998bd2 0x23424c82c90a9f 0x73c41885850ac2 0x3f424388ef0fda) (w 0x18ac16685d88933 0x323a2ecc08d0fda 0xf4c151874d0b2e 0x1ec43f685610d8e)) (q (w 0x20c41ff88370b0a 0x192c2a680fd11de 0x149c58185d90c66 0x2343f681cf0932) (w 0x23bc418857702a6 0x2c0a24cc0fd090e 0x2f3c6ca87b10a4e 0x15dc24c80df0bda))) (q (q (w 0x3f441884870b0a 0x121e0b88153011a 0x12661cc82410a4d 0x15366e882ed1606) (w 0x2f822a7c54f1605 0x1f540e7854f1c2a 0x1fb42bb88ef0a9a 0x5c42b08153011a)) (q (w 0x3f441884870536 0x5c446683dc82e3 0x20d20b8c4870536 0x251c1ee8487a18e) (w 0x153614d81710fda 0x5c445884870665 0x121e16687ed039e 0x305c86381291775)))) (q (q (q (w 0x1fb4243860d1812 0x2341ff81710a9a 0x333a094c0fd1062 0x6f42f48c091e5a) (w 0x20c4094860d05da 0x5c40a9808d01fa 0x20b2046c2750a9a 0x3f4418808d08ae)) (q (w 0x1f52046c54d02e2 0x5c42a6808d17be 0x2f2a046c0fd1062 0x62207ec3c3077e) (w 0x42c43fb41299d9e 0x155a0a9c7fb0fde 0x5c61428287054e 0x15400b82231255))) (q (q (w 0xa9e0c5818d0716 0xe2a1ffc4651a21 0x145222bc147074e 0x24aa243c517053e) (w 0x8040098257061e 0x47c1ee80bb023a 0xea434a40bb831e 0x153631a868e8403)) (q (w 0xf6415482ad1ff1 0x26dc259454f87b6 0x165e2928a788aaf 0xa422ecc46711a9) (w 0x44c19f8b8500ce 0x187c23a88308c07 0x3484420886b0a3a 0xb34439852900de))))) (q (q (q (q (w 0x2dd41cc889f0e3e 0x79c59581e910c6 0x1bc1198ebc80df 0x20c2309c1db10a6) (w 0x18cc43a83651302 0x351c3bd8c111caa 0x1bc30982410466 0x3c2a037c1db10a6)) (q (w 0x1bc309c3c1078a 0xc741a2406f83b6 0x76c4298ce71e16 0xe4456d83448c4f) (w 0xf0c3cd806f10ee 0x38cc7b546418c4e 0xf641a68345059a 0x26442948c070742))) (q (q (w 0x189c13782610c82 0x2caa313c06f03d2 0x20c2320c62703ce 0x21043cd84ef1cde) (w 0x21dc06c871f02b2 0x21cc0f386410276 0x195e0378627113e 0x19660ab81590e3d)) (q (w 0x8cc1cc82330cad 0x33b452d46578c4e 0xc841b680a510ea 0x13bc83a879b10ee) (w 0x3c2c46f871f1082 0x76c429865719ce 0x1e6c313806f10ee 0x1be0f386410cb2)))) (q (q (q (w 0x189e49e80a58692 0x2104215907f1061 0x17c4595886b0276 0x1bc001898f10e6) (w 0x2a6c14946278c4e 0x2941a686270c83 0x3daa313c06f047e 0xd3432046579a4a)) (q (w 0x2bd232cc0a500de 0x186c18886858882 0xf642ce85a10d0e 0x218c1548c8d0a3a) (w 0x339c5ce81f707ba 0x904119886b0a46 0x27c3ac8659043a 0x21cc42987bf1f52))) (q (q (w 0xbc438f82e5059a 0x21d4052834d0c4e 0x2a0232cc06f131e 0x2941a682e5126e) (w 0x19642f885f31ed6 0x1b1e166806f131e 0x195c09d8a7b0521 0x1b1c11983c5073a)) (q (w 0x19642f985f11ed6 0xb94166806f131e 0xe7456b87588caf 0xf6414883a1013e) (w 0x8cc1a683dd0536 0x29432b83711e16 0x189c178871f05ca 0xdbc78540a580de)))))))) (q (q (q (q (q (q (q (w 0x3064540462786d6 0x1bc052834a8caf 0x29605d83d880df 0x63c0c580bb80a6) (w 0x196642887bf103e 0x3cc32c84c51061 0x1dec43a806f069a 0x27416546278c4e)) (q (w 0xb2e11f80690532 0x189c1b683711e15 0x8cc49e83988c4f 0x189e037833d0c4e) (w 0x1bc0798ab1073d 0x1bf6759818a8d8f 0x1bc0798f6b078e 0xbcc16685f30be2))) (q (q (w 0x295c14947d58d8e 0xe84363833f0faa 0x2ac41ce47d580de 0x1bc07987d50fdb) (w 0x2c7c29389a28fab 0x8fc120836703d2 0x237e041818e919b 0x20c426283650cb1)) (q (w 0x2e1408986598ef6 0x8fc43a80f30686 0x23be3ea806f0c4e 0x79c38f81110cb1) (w 0x8fc43a80f311de 0x210232cc7d500de 0x12ec4b247d58862 0x23be200851d0b4a)))) (q (q (q (w 0xbcc1b38b1f0c61 0x14ac43188ef10e6 0x189c03780f30be6 0x283c38f491f8cb2) (w 0x189c0378d0b119a 0x7a45cf8be69247 0x1bc07988ef10c6 0x21cc29186590c4e)) (q (w 0x20c4435891f1246 0x283c68d871e923f 0x247c03785f10482 0x348c5d3886a923f) (w 0x21cc48f88630a52 0xd9c3198343059a 0x168c74149238c4e 0x237c14845a3957e))) (q (q (w 0x248c33f821311bf 0x8fc03780f30b46 0x168e3138659123e 0x168c673826711bd) (w 0x8fc03780f310a6 0x168e3138343123e 0x3cc2d1823f0fd9 0x1b1a2d1c91f00de)) (q (w 0x1bc19f891f047e 0x13bc3cc406f8b46 0x3b3c25b45a390e2 0xd5c4094627955e) (w 0x1b1e45388048cb3 0x2e22453c1c50509 0xa140ce878d0f26 0xeec5bd884691bf))))) (q (q (q (q (w 0x237e1ed83dd11be 0x203a48fca1d0ff5 0xa02491c84102a2 0xaec5b9492b854a) (w 0x1a46c6800e927b 0x38ec36949658d52 0xd0c17889650536 0x5ac3ae499783b6)) (q (w 0x14741ee83650c36 0x1cf447887570eaa 0x3c44d803314e6 0x259414d8213132e) (w 0xd2416682f10eb6 0x5ae0ed834306ce 0x10bc35c825b05ad 0x3d42ce861b07b2))) (q (q (w 0x1d5428e818f0b42 0x263c50f82cd0eb6 0x1d440088c1f0696 0x1cf43a9874b0e82) (w 0xb5e3ab80830eba 0x3c53489371f49 0x87411f824105ae 0x2fbc1b8820f1f52)) (q (w 0x1aa40b5834d06de 0x76c0fb81b90ea6 0x12e42448480801f 0x124c321416b896e) (w 0xea4100869105af 0x21b411382808c87 0xe8c0d748f19022 0x2444c386b90712)))) (q (q (q (w 0x62c0c68101020e 0xe9470c818c92cb 0xf6c083834f06a6 0x1ad24cbc18f07ba) (w 0x6146f583890746 0xcd46dd8e769363 0x261e4c389b10316 0xe941a98091012e)) (q (w 0x265e1ed83dd132e 0x25940d68257054d 0x6b60c58101132e 0x33424b2c49d0301) (w 0x22ec40749b19c8a 0x28460ad839c9177 0x17c414a82071129 0x270c5044a1f8482))) (q (q (w 0x26c47514a2b8d46 0x38f252dc5cf129e 0x14a46014a5f8226 0x90415c809d16e6) (w 0x3647584a69943e 0x4cc210897494e7 0x134c3f34421825e 0xdac79d4975899a)) (q (w 0x107c68b4a9f86de 0xbcc69a858f07de 0xadc3e4458f85ca 0xb947e58bdd155f) (w 0x2b5e2f88c12957f 0x3e007846900dd 0x346c78e8e910576 0x3e2c64b82e51b1a)))))) (q (q (q (q (q (w 0x40ec19e89110d52 0x2b964b48de695b7 0x1fb2581d00b1081 0x84c0038f1d04ce) (w 0x34d47c5891101e6 0x1fb6172833d05e6 0x6bc30e80c70d71 0xed4345836100a6)) (q (w 0xf6c1ee818b031e 0x21b43dd881d0ef2 0x180429985b90b8a 0x1e3c0a18826903b) (w 0x2c7e3a680b5032e 0x12e44368475107d 0x87422c845b0b3e 0x2b458f8e6d0522))) (q (q (w 0x426a056c18b031e 0x218441f84598802 0x20bc15280df0be6 0x207405685b910da) (w 0x116e2278c76815b 0x3cc0378bb30fc1 0x2c41318248903b 0xe843af839d163f)) (q (w 0x2e1606f8d730112 0x2e142f988ef10d1 0x21c40c5818f0276 0x2074056887b106e) (w 0x4419f80f3059a 0x3e2c0128113192e 0xcf41798d350ac2 0x2b6c35587ed05ca)))) (q (q (q (w 0x231c2f08786815b 0x87c2bf857d000e 0x178627e85e08f0f 0x86c0c5828b1139) (w 0x304435289eb0cea 0xa42145c5e109fa 0xa2c1d0838f14ae 0x2842145c5e10f92)) (q (w 0x2a3c00385010466 0x1d141fc85890a1e 0x17d4145897b0d06 0xbcc05686ab0f0e) (w 0xcfc07982e505e2 0x2b6c0198025192e 0x2b67c5833d1222 0x2b419f88951cd9))) (q (q (w 0xcf40798f8b192e 0x1aac2f68e6c815b 0x2b6c05680f30517 0x1d162ed860e815b) (w 0x2e823c3c23f157d 0x1e1c81d47ed8bd6 0xcf4056833f1222 0x210c5d3883e8f0f)) (q (w 0x22765d38798903b 0x23be40e81430f3a 0x23bc3cb81431079 0x23d425a48ef8316) (w 0x11d440e4a8f8b4a 0x35cc3f14abf8c3a 0x18cc4774adb90e6 0xc08a4ae395c6))))) (q (q (q (q (w 0x2b8a5c2c2f1015a 0x2cac35586030be6 0xc07982f3059a 0x1b4c633823f170a) (w 0x1e1c06f80ad067e 0xa44109858e8c07 0xbcc69a8fbf11e6 0x1e1c19f833d05ca)) (q (w 0x180a2c7c0ad047e 0x319c47746039642 0xf1c7718a5320ba 0x3cc1668391078a) (w 0x37c2c78911015a 0x13541798dc30c66 0x163c301833d170a 0x33e219ec0ad01be))) (q (q (w 0x8e4139458f848a 0x1e1e75783da8c07 0xcf2477c2a510ed 0x4ec533433d9afe) (w 0x10d621a85b294a7 0x22de1228943116d 0x243203ac0750165 0x1cfa55ac349156a)) (q (w 0x1d41ec8f750776 0x2b8e1ee891d0536 0x2c861b885851a69 0x1aa43e48e9d1c21) (w 0x28c17982e51642 0x2cae3548d4f00ce 0x2b8a5c2c6a91a9d 0x13413880b10336)))) (q (q (q (w 0xc354860d0c16 0x237a026c373069a 0x4084026829b0136 0x37c5958b850f92) (w 0x2c84001833d156a 0x3842026c2f305ca 0x2e1481e8bd5056e 0xcf4178804d047e)) (q (w 0x7a4250404d8d52 0xb2a0cdcd1d1a32 0x40f40dd89110676 0xb94179823f0336) (w 0x1bba0cdc6a9067a 0xd341b88f0b1142 0xb2e19e82e50692 0xcec4888d2d1c65))) (q (q (w 0xb2e19e82f30596 0x3b2c0c682a51d65 0x3b6419e80df0136 0x136026819b0596) (w 0x18820cdc241180d 0xc5c83d42cb933e 0x1bbe174907a862f 0xd1246fc0831d85)) (q (w 0x1e6a55ac0f31d82 0x37a571c8771606 0xad406f4b039dbe 0x2c3620b8b0c9643) (w 0x351a595c1970169 0x1a0a5c2c209124a 0x2fda5c4c37309aa 0x17cc5f38003173a))))))) (q (q (q (q (q (q (w 0x25ec3414b9983d2 0x2f2c0ed8c2a973f 0x2e9e09d817a9743 0xd2255acab50315) (w 0xcc4c74bbf867a 0xb47a64bcf806a 0x283c1308ccc97ab 0x2e1467288dc97bf)) (q (w 0x824179899104c2 0x33340d348dd863a 0x16ac4d14be1913e 0x2450780d717be) (w 0xd2c46e897e8b57 0x3ec246ec2f3068a 0x2374680852b0aaa 0xbcc00285ab0696))) (q (q (w 0x283e05889688b57 0x2f7e2f685851875 0x2fc2603c2bb1a61 0x24542874bf1837a) (w 0x2efc1a1491587f2 0x784604c371177f 0x306629d8f6e9827 0x18a2619c5ed1f55)) (q (w 0x17bc5f54c378c92 0x2a0e1f98a8297d7 0x2d5a173c36b05cd 0xb045874b578be6) (w 0x30ee0cb8eec961f 0x2d9a5f0d03917c1 0x14dc7c44b678be6 0x278e1fa89e298ef)))) (q (q (q (w 0x249a4c1c0051305 0x1b7c0cd49278bd2 0x25de6a789768dbf 0x2dc24a6cd851299) (w 0x6ec53b4b718bda 0x1e961fa87a494ef 0x5b232dc19f0cb5 0x6f40aa416d8326)) (q (w 0x25d626a897482ab 0x2d7263cc5ed1925 0x64c6dc4b5d8bd2 0x323e1f19066991b) (w 0x163a20dc4a50835 0x14ec85b44a59646 0x4b60df812c8b1f 0x2c8e12085f10529))) (q (q (w 0xde2649c5e91fc9 0xdb472043798376 0x32fe0cc8dd49967 0x163a650c2b51941) (w 0x64c096458f8326 0x64e3328ca2825b 0x328e1e283c119c9 0xfe435184511815)) (q (w 0x19242bf857d1946 0xde05180369947 0x3346029801905c5 0x151a676c29b1bad) (w 0x40746a84cf38a62 0x26c7cc80de99f3 0xa6c4534d118106 0x3224645800a914f))))) (q (q (q (q (w 0x50c499879e9a2f 0x1aa468b4d1988ea 0x346e6a58f5e9a2f 0x34763af8f511311) (w 0x29e2690c1db01bd 0x2afc47a4d258476 0x251450f4abf8c3a 0x35c64ea87c89a9f)) (q (w 0x2d9a6a7cd4f1805 0x2d9e6128d170af6 0x2fec2cb8d89182d 0x345c7c682370dbe) (w 0x290236fc52516ce 0x349c14a45e78bce 0x3c7c3034d77928a 0x362622685d10c16))) (q (q (w 0x36363b880f90fdd 0x1aa453c89430739 0x2a4e7a88a929b27 0x5840ae80610305) (w 0x3656787817c82bb 0x366e4238e651029 0x367e3b583651025 0xb1a6dcc3c71565)) (q (w 0x10e422a42c7815e 0x372e11b85969b7f 0x1aa468b823703e9 0x114c22785ac9ba3) (w 0x3d840c64dd78d52 0x250c0b04de19a9a 0x1aa46bb8a789bc7 0x37f604d8de09aef)))) (q (q (q (w 0x582506c2071419 0x8d414c416180ce 0x31e211ac6a9126a 0x240504e11856e) (w 0x50c3c44e15800a 0x317e62f88469c6b 0x1fa271ec30505c5 0xd5c43a46598cb2)) (q (w 0xd3409b4e418ff2 0x36266c48c929c8b 0x392604180f31d25 0x2b1a726ce9301bd) (w 0xe7c0ad80671ade 0x16c42278436958f 0x3782227c27100c2 0x9bc0f24e6b8106))) (q (q (w 0x39ac4ac4e718d5e 0x39de215859a9cd7 0x211474ec35713c9 0x37c15a875e9d63) (w 0x36c276cc09b0116 0x1aa460e4eed856a 0x83c1b34ef38572 0x4202472c1db11ca)) (q (w 0x42443a34f0f8d52 0x22c14b829b0572 0x20c50f4f178106 0x376278cc18f01be) (w 0x6dc354852718e2 0x63c0a7904498e3 0x3e47f6818b066a 0x1e2c1dd88149bb3)))))) (q (q (w 0x194462148f791ee 0x5760ae817c9887 0x1d3a557c2bb155d 0x30642da4f1f8546) (w 0x2c5c2d64f2d8b5a 0x2c5e28b86a90a32 0x14a430f82cd119d 0x3aaa79bc6110a36)) (w 0x3d361b582e71136 0x677ccef10f5 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,72543777267008372320051344),(19,126455515504777),(27,59848248285541806252294279),(36,574473699432943044467545473158),(37,72846562074686396581355654),(38,76171514118675878886400139),(46,247610677356250354299502420008),(52,1071953480082833547),(55,1080966727188471920),(58,6494033124651959435403),(70,1491030),(81,11678122127),(82,247614606660330014823837515786),(86,9187320822455002652810),(93,2028458857761423481437976642371599),(101,534854176828936409132123234440),(106,102266997989527),(110,116010826260627),(111,1425454),(126,589328374445270574476238848157),(135,118477903405421912725274630),(147,8117544776917985763467),(148,100061598138382),(150,6826088035925244453009),(162,1515580),(169,8929278074049624719386),(170,9335137971623983227054),(174,66497856892333821558685842),(175,16980418780),(176,102264984453263),(181,102158438020456770957393938),(182,65288488220254285113467015),(183,995394484165582994),(184,72544183090852945235066894),(188,851283145185796182),(195,3154329622),(200,9596780566),(201,76171255940843675956478008),(205,1062978719843836079),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,264949393987797704904710307866),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(228,2089335797133173826439968242941962),(229,544992183451983894),(230,3154460710),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(238,12684501039),(242,1139547611231781084),(247,71939609680754869359984774),(248,9003105604188365086901),(249,133604085973038),(250,71939572589096243238879400),(254,71939757254709658328088714),(256,68726725247035),(264,72541969418522507976229004),(271,1089998668676251814),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(282,70730388533078430749868174),(286,1139539910891774106),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(302,1135039612953878729),(319,626470204061659947570998730925),(325,16175054870),(335,1085498366912831664),(339,17780452848009836217045239751548026898),(353,59380809293866),(355,72542080107994149286936712),(356,9187577560622870315190),(357,134156727894237),(363,13724918087124272259124),(367,11289668611578937106450),(368,11289920813158069854226),(369,282270278373146871828672757766),(371,100617461899411),(379,76171292834334579537576138),(380,837769598330101906),(381,8966189605742276034694),(382,1089971177462849682),(383,1089973376486105234),(384,851282596235403420),(395,851280947034923158),(406,270248417060904986),(414,1121499123834839191),(416,824250001340702771),(419,284756435538809090376894529542),(435,1094477526137757862),(436,614054529363309102598229131288),(444,1139547611097456809),(450,2250768515762013560846),(470,562982392705753130),(471,2535548808413768866215935795871778),(490,12684034096),(498,32040297801453765893636102),(501,14794739153262386675778),(511,1837530777085706306),(515,3689646078708750237713),(525,8966135554847280685234),(528,564567458592767445992035500180),(536,563013182521303127),(537,12175328519691929477130),(538,8929287110393857392779),(543,58830449516621),(548,5838684185),(550,1071985919098724522),(551,8781708620117344215181),(555,50031738830877),(556,517970588104056854),(557,111611974221965),(572,63227757641747),(574,12470404365078758055954),(575,12470512451469814947858),(576,12470512453668838203410),(579,1085498366979604640),(582,112434676557185976996626482),(587,14564352151),(588,8486524694388450672815),(589,133605831123122),(591,1121498024323154006),(592,623997044361407791257462669479),(593,481917599077490714),(594,8929287110392716681355),(615,1121521666105114777),(619,1121523314298642585),(629,76171182144862937690120394),(641,139101979648157),(648,122060555944025),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,16040878255),(678,563016481593196636),(679,14315218391733132083217),(681,128106460790951),(683,16617195864489124568339110882378334214),(696,13282160193960348811304),(697,133605830910133),(698,13282196226605859799080),(709,1117024664621465800),(710,1117024664621465768),(711,8744549410794676297870),(712,1117020816129196200),(713,1117024664621220008),(715,8966176092743833829514),(721,9298212941231439978587),(722,56630755123222),(725,1094506113641406611),(729,1090000867967975594),(740,277331515939561726010775109666),(741,2515288693821595256373964144181282),(742,13429788193594314162220),(748,14315123807345938284561),(752,139101979762861),(753,1080994218401956012),(754,5111781311226268831380319266767016),(755,76171182144862937689981100),(764,517970588104065111),(766,1523798),(769,71333560175304735051579531),(777,9335133469124001595504),(784,134156727894228),(786,9187573052623585460403),(787,819718360006320198),(791,534854175943384603354314457224),(799,2535600816101810032318700660940834),(800,1071952929991475256),(801,112434713450673575331061812),(802,13724936101522781667380),(803,13724936103172250435636),(809,544997684231815238),(811,626472622208523650349258973356),(812,1116994974383554617),(813,262473513392659557448776220682),(814,9150688575525389566132),(815,1117027414004367540),(816,1135041812513849524),(817,1135043461982617780),(819,1139531660124684344),(834,307042983687451524422865059874),(854,14351864145614343323654),(855,1139547611231649980),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442301262406305528384630046738),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,2269453),(864,247616118703174372530829410332),(865,10220333918252827754502),(866,626472621950030514498521211030),(867,102265051103288),(868,14499591230488700059682),(869,136905372786797),(870,14794739135668052885538),(871,3187043),(872,3186983),(873,8228094636420488282251),(874,3186987),(877,71939646596776408078729384),(878,1121529912375042229),(879,614091710400100373837368385704),(881,3350827),(882,2271877479334687806636249575604240),(884,3186995),(887,1094475326912929942),(889,2515266397298923014271456770277404),(890,1035908187906162790),(891,2028448957264014187361744988487686),(892,14647165200672710262850),(893,3285347),(894,131951865233430),(895,15052993570294320398402),(898,3187027),(899,59380808892431),(900,3318099),(903,1044962122311065775),(905,14942313105852063088706),(906,3285353),(907,1089951383434608754),(911,1080944184179867760),(912,810742502202245148),(918,1116972981198831736),(919,8929061901822569136274),(921,297140974715045566830390820916),(923,1053941280395296874),(924,74962293218733705410248872),(925,122408203798455938494070850),(929,409875400350056518),(930,1139543212446818480),(946,56523075042764573104979992),(947,1085496717779247249),(962,623996742093050394455605608648),(963,1135039057962598448),(977,284756435575738605669514952710),(978,9335169526511544410281),(980,819735405792378934),(982,837768498281513018),(984,98967590600790),(986,80273610948698),(988,122060287484049),(990,122060555886737),(992,4612231017761558331496),(994,100615380738099),(996,1026919683100868776),(998,1135006073687965820),(1000,134702725243034),(1001,101167352037399),(1002,8855000168563441754199),(1004,1085497268139040913),(1005,139104597278893),(1007,1080943078560579622),(1010,9187564047073665220781),(1011,76473708765686172980248776),(1014,1121528813870399654),(1025,1116994972370542650),(1038,8929278037766815039538),(1061,1035926881885814886),(1087,623994324130717185556325417147),(1088,6980165667),(1089,1116971880479072305),(1090,6107389974),(1091,842270992692084761),(1092,1094503917638443206),(1093,544999334170386520),(1094,594245071879327059109264850984),(1095,100617260703894),(1096,100617260548153),(1097,614090803816416130059610947782),(1098,1058448728514674830),(1099,463901001410535466),(1100,103366642720795),(1101,828762948495417479),(1102,70727916354087589706612764),(1103,1094478076094898346),(1104,7583760431),(1105,1080949679992578107),(1106,1071984270166999257),(1107,97317986623502),(1108,6107389966),(1109,481917598943272974),(1110,1094477525801844870),(1111,282280554095039643588122443794),(1112,66524144877606),(1113,68723436617776),(1114,1135043461982617785),(1115,76171182144862937689841803),(1116,139104596893867),(1117,9335110974765297172538),(1118,1139547611231568050),(1119,9335137999664885547210),(1120,1139513522008596634),(1121,80273610948694),(1122,1121528814339956912),(1123,139103523545288),(1124,8781690611216795689130),(1125,8781442908839042203787),(1126,73449143452635238231269527),(1127,1040432131183337622),(1128,9187573042176412975271),(1129,1121496924475826326),(1130,14315123807345938333762),(1131,16980418748),(1132,589316285113278448538689577094),(1133,1139547611231617208),(1134,1094477526070411414),(1135,9597050909),(1136,103366643826827),(1137,824241204979908742),(1138,8966176068551893704873),(1139,500184299868763656465291255862),(1140,1139547611231699122),(1141,1094504467595583658),(1142,1139547611231748312),(1143,1135039055814598703),(1144,73148646000643767215185958),(1145,1040432130981970062),(1146,1089997560506671187),(1147,138550948626493),(1148,8389001245),(1149,1035930179346415677),(1150,1089973374874959933),(1151,8781492448434473517195),(1152,247613398103517356855681761295),(1153,544997684231585830),(1154,121508115734677),(1155,116560246309013),(1156,9298276039463033012434),(1157,8781492448984833335435),(1158,1035923583082487942),(1159,72846008703889933046300817),(1160,16711983288),(1161,842274297670213779),(1162,596759038434535580626612486320),(1163,1071985917487980717),(1164,8892402597003254226982),(1165,481918149437284378),(1166,3758481425),(1167,1089971173032910862),(1168,1085498364496576681),(1169,131953878499355),(1170,102816753819802),(1171,132506923385005),(1172,50033618018329),(1173,62125561430054),(1174,2170465435547780508135207559380998),(1175,481917598876090382),(1176,1117021357562339383),(1177,563016481592983602),(1178,71939720181062681064751242),(1179,1548344),(1180,136349642858551),(1181,9150639005139001606187),(1182,1085494515534741673),(1183,463901001343385614),(1184,563016481593065532),(1185,1071985919098314891),(1186,1071985919098216587),(1187,8120623152),(1188,544997684231733304),(1189,1139543212648317098),(1190,9298280542513307295960),(1191,1139543212648267957),(1192,9298280542513911234761),(1193,1117027414004408500),(1194,65288746528717261354729608),(1195,139104060407989),(1196,1071960626908471438),(1197,517946946456313882),(1198,486447589735489583),(1199,132506990731465),(1200,132507124957233),(1201,1099011915781652655),(1202,66498779342142890883367052),(1203,131953073455153),(1204,131951059410991),(1205,563012083009683516),(1206,15089828501748159987722),(1207,131953073455164),(1208,999920071676330040),(1209,3691200537),(1210,9335142501614775640217),(1211,9150670558927857172680),(1212,851282596235452572),(1213,136904500256972),(1214,136351858401432),(1215,1094478076094898330),(1216,544999332425170969),(1217,8486344547653704138899),(1218,8486326530506415587462),(1219,16616688732438838410733783525577801734),(1220,213009),(1221,9298280542513307254996),(1222,16107307098),(1223,1094477526070509718),(1224,1094477526070542490),(1225,132506990739505),(1226,9335137998015148269772),(1227,3689646084756601176098),(1228,76171255562483582897061948),(1229,954875282531164297),(1230,14564253830),(1231,133605831188693),(1232,136905573990569),(1233,1094498968359362743),(1234,563016481593032760),(1235,247615514018863101733507317766),(1236,309521583517147093152165019677),(1237,1094503917638443208),(1238,8389066781),(1239,563012083009732682),(1240,139104396075177),(1241,58830046847035),(1242,6107144209),(1243,2028466291749516060052333485178886),(1244,16175161566),(1245,125358889861273),(1246,132507123916849),(1247,1085498360200888345),(1248,58830046847005),(1249,134702725243050),(1250,3959660566),(1251,60452784991338113027678348),(1252,385050),(1253,1099011914909311159),(1254,1071984270166999240),(1255,125359225020569),(1256,100616656593031),(1257,9335169527061703000269),(1258,139102986346675),(1259,9335124487215729164461),(1260,5838921754),(1261,8389066805),(1262,6107144214),(1263,15089945614031377539106),(1264,180241),(1265,139104597401805),(1266,8389091384),(1267,122059280818321),(1268,1085494518957400233),(1269,130307027828941),(1270,463919145969704985),(1271,48384350666807),(1272,9150688575524450304180),(1273,544992186337779753),(1274,9335151511563212128460),(1275,101167352135815),(1276,851278747542053002),(1277,9335110969817562489005),(1278,1139547609687875765),(1279,8486331036855090659496),(1280,128101225758808),(1281,58829979664443),(1282,9335142504913780375773),(1283,91816133935174),(1284,8929070911221921120426),(1285,8523413698177427456135),(1286,100617193595030),(1287,72542043070379818272301103),(1288,6936818038314068230282),(1289,56630755123282),(1290,15772475614),(1291,1071983720075427945),(1292,1121523865060974759),(1293,9187550532427432263849),(1294,5838921742),(1295,1058448728514699406),(1296,1121529913046130869),(1297,47832514355250),(1298,50033618018359),(1299,73450729886136926427529384),(1300,11419275138694105665279225301307527153371190722594),(1301,76473487305652255388516522),(1302,1121529911972389045),(1303,3959881757),(1304,1094477525197996179),(1305,9187564045425740382425),(1306,1338782651207984607975840436797446),(1307,544997684231815255),(1308,8120664089),(1309,119305132736616),(1310,16175128798),(1311,136905372786861),(1312,1071986469458690252),(1313,8781713157805590683853),(1314,139104530301141),(1315,247605539200129040543652315146),(1316,517964540790104093),(1317,58830046847058),(1318,121503216263250),(1319,9335137998015013953709),(1320,30226503194151745571012633),(1321,1269911),(1322,522480785875066962),(1323,1450044),(1324,2454431560583041301546289728946210),(1325,76473450479740095028756652),(1326,9187564047075007725737),(1327,824242854582894678),(1328,1035943925054292115),(1329,73450877460084016599351430),(1330,544999332425162777),(1331,1237018),(1332,8929282580403937681553),(1333,5838921745),(1334,1121523315305160857),(1335,1116992773615460380),(1336,3959832605),(1337,98416760938639),(1338,50033617985565),(1339,9335137998014074421417),(1340,1058470172212674698),(1341,1171482),(1342,9664602202),(1343,15089999657227509891106),(1344,626472622208523650349258932396),(1345,1139544312495554773),(1346,842273747780214938),(1347,614090803816416130059610947655),(1348,5838675985),(1349,2028456387322249135360833805762570),(1350,68726658129949),(1351,1089997559567147030),(1352,517963990832963606),(1353,1135035761441079388),(1354,122060555919505),(1355,1026942771368501393),(1356,1053937981860438159),(1357,1450040),(1358,279804675381685588074122461199),(1359,833266547921461338),(1360,2312442300053332916468614301057042),(1361,12507189738243388162054),(1362,73448811145479500027363354),(1363,30226503194151745571012630),(1364,145657470096019569166547312004427082432546),(1365,50033617772569),(1366,1139539913106366621),(1367,8892357563211104788655),(1368,1269782),(1369,8965964399368870273158),(1370,828762940777127962),(1371,98414076256338),(1372,1121523865061089449),(1373,9335169527061367455956),(1374,9187451394952519974969),(1375,73148646198803254827737138),(1376,8929066404873044705419),(1377,9335174030110903435433),(1378,68725584314397),(1379,589315982549737108411121893522),(1380,563013732679901244),(1381,1139544312159985885),(1382,797232803033186448),(1383,1139547609419415733),(1384,1139547609687883957),(1385,1139547610225033376),(1386,10402586649),(1387,1058470170803527855),(1388,76473745668181519654183096),(1389,1090003062896869436),(1390,4612231017210325950514),(1391,1121528814205739184),(1392,76473745654672370039488729),(1393,1135039063197450352),(1394,131951059394602),(1395,103366642786331),(1396,108807788399861599707005000),(1397,8780902410904737595407),(1398,517973337956999259),(1399,95665095622712),(1400,111611974123661),(1401,614091710584585833374241325254),(1402,307042983687456028022492430370),(1403,9335169527061367455961),(1404,563013732679901276),(1405,124806583189619),(1406,623996742166823858302160109778),(1407,122106119917489475364913186),(1408,48384350699527),(1409,1135039059170918456),(1410,1378133375638200343),(1411,1139544311555596466),(1412,1040432130579177622),(1413,222108463186019),(1414,36271648864092855810228258),(1415,8892371075658583056529),(1416,1071983720075436198),(1417,48384350273551),(1418,1135043461982617789),(1419,1062978719844073632),(1420,1094504467595583709),(1421,1089975025887764626),(1422,8929066404872709161106),(1423,579409137541858145247805128840),(1424,97318390079534),(1425,1058448728581857422),(1426,517972787127312443),(1427,1085498360469356604),(1428,8389091376),(1429,792719855811936392),(1430,131953609588753),(1431,94011465785358),(1432,100065222729782),(1433,136351656902713),(1434,1058448728716075162),(1435,1094503917571096746),(1436,71937542897744650761879567),(1437,2535600816102142132265419658395682),(1438,15089733922307694616582),(1439,8389599285),(1440,8389361717),(1441,14315123789751940145186),(1442,14942272563556993163270),(1443,125359158263965),(1444,1026942775328309405),(1445,1639378441600868396),(1446,3959857177),(1447,14905419600110645796898),(1448,102816485294234),(1449,819754099772031030),(1450,133605831155925),(1451,1040428282691068039),(1452,1058449279075868826),(1453,1094503917571219669),(1454,72846451628415734097707150),(1455,14564352146),(1456,2312442299146564760276648040136722),(1457,6973711533059362496566),(1458,163425616307353245215308726278),(1459,72846451641951824968581295),(1460,1094478076094660755),(1461,8117414157133615882380),(1462,8596975459854200217740),(1463,139102986313901),(1464,72846377850447738093035690),(1465,1040428282691272873),(1466,103366643761299),(1467,76473450493255291755774108),(1468,131953610326070),(1469,6107144206),(1470,1103514961828012178),(1471,1085498367852011693),(1472,4026982425),(1473,76170997447705630625464474),(1474,68915671633577930871070874),(1475,8966135548799832473746),(1476,136904768413849),(1477,3959816221),(1478,1040432681274695830),(1479,8781438389294415822982),(1480,4280162589091381600311),(1481,9187451427389522673712),(1482,517946396499173414),(1483,9335169527061367193779),(1484,8523413677836462317741),(1485,68723436568618),(1486,1071983720074961031),(1487,1121523865866567864),(1488,4827792910523117849955081175556268),(1489,1053905541636317274),(1490,1121517817747382456),(1491,8117288054694178029595),(1492,1121528814340243657),(1493,1139547611231699156),(1494,1139536064949723281),(1495,102264245985338),(1496,62125561430030),(1497,385046),(1498,463901001410535438),(1499,48384350765111),(1500,7563957791726800871560),(1501,12215058479),(1502,1080966175620202523),(1503,1121499123901980838),(1504,1085496717980573866),(1505,1089970077414260850),(1506,55012618834602977764950150),(1507,56630687907854),(1508,8855473044873370222606),(1509,71939498793112749145948328),(1510,8781496958631842013354),(1511,1094484123408851079),(1512,9335169527061300076717),(1513,9335169527061367193780),(1514,1094477526070321287),(1515,824256600088977543),(1516,132506990272685),(1517,9298276039463032791218),(1518,1085464278964977830),(1519,136905372328105),(1520,8965964399369407094918),(1521,102816283992218),(1522,136351858450599),(1523,1071983720075149446),(1524,8966189605742276296870),(1525,1094503917638443174),(1526,102816753819818),(1527,1071958427885191337),(1528,9335142475223409205418),(1529,14832787602),(1530,76473561178222231981219978),(1531,71937949244090909535092874),(1532,139104395583661),(1533,1139539913509036205),(1534,8781492448434943377550),(1535,626471110534501579180253347979),(1536,131953878761530),(1537,1058470169796796554),(1538,1058473471284658342),(1539,132506654728361),(1540,1121499123834757286),(1541,1139547611231781052),(1542,8486321992267675230262),(1543,247615514129579596624601300998),(1544,9335151511563211866284),(1545,1121499123834757255),(1546,131951864545297),(1547,9298276039463032750258),(1548,130304208887976),(1549,8781690634856295686279),(1550,8781442908838773792903),(1551,1071953480082710663),(1552,1004399485672153223),(1553,8228076619823022727334),(1554,1085496717980590253),(1555,16175055023),(1556,1067475718978773158),(1557,71939720181063231424790694),(1558,8781704123665549222057),(1559,544997684567400496),(1560,134705611301043),(1561,1085468127255666827),(1562,9150670557825929183400),(1563,1139547611231699154),(1564,1121528814339752105),(1565,923324245609709713),(1566,1139544862318485692),(1567,486447590205251631),(1568,58830046847002),(1569,1139544311152943261),(1570,131957033476281),(1571,1094503917571219657),(1572,1121523315976298665),(1573,74962256293718163119792294),(1574,116562394153159),(1575,56221839824645732097507474),(1576,8892398125847945208020),(1577,9187528014429429596364),(1578,517972787932479526),(1579,414381198463688733),(1580,9150422813659485626426),(1581,1116992773347287094),(1582,139104060145821),(1583,138554169589835),(1584,1121515066753458342),(1585,1094503367748239538),(1586,599232499111769452597506064552),(1587,15772401839),(1588,3691102215),(1589,626464157735231702525732356240),(1590,133605830836370),(1591,1071984816164249742),(1592,579424553153906724231464738985),(1593,6936818041062713122950),(1594,15503966383),(1595,1990885),(1596,8892384588107202551974),(1597,136905573990448),(1598,73146875099735434166681735),(1599,517972787999858726),(1600,66524144853009),(1601,71939831077705953421156518),(1602,468430991934283823),(1603,103916131229846),(1604,8670974116327983480970),(1605,15973834981),(1606,75264524574524632911257745),(1607,2028471242300489109506482273075206),(1608,1135033558256771143),(1609,1139543212648317132),(1610,132506990280879),(1611,101167351849095),(1612,75264635363083714307678375),(1613,74962256325246109491724454),(1614,126453501796454),(1615,136355549151352),(1616,8781438404139030814862),(1617,5132066197314277501419498837278907),(1618,71939794188743396533059756),(1619,14462490573459618586630),(1620,1103480874954039442),(1621,9003105614086855344295),(1622,481918149437112331),(1623,1121523862846480534),(1624,1094475876803190950),(1625,76473745650164369345388712),(1626,9150675058121249792105),(1627,9150639029324163661929),(1628,71939498793112199188775054),(1629,1116991675178483832),(1630,1134973634403524694),(1631,136903962861713),(1632,58830449500202),(1633,1139543212849340589),(1634,85772310077578),(1635,828762948696924329),(1636,130302598029450),(1637,465521978879489530049099808910),(1638,103366643605651),(1639,8633923006042299809964),(1640,282270278373146871829478203407),(1641,76171477315281164759933111),(1642,623996742166819330510323900585),(1643,522480785270988887),(1644,72846562308897770487283881),(1645,9335169527061702738093),(1646,8228094636420555423770),(1647,74960337634145321691955320),(1648,133050571571313),(1649,133057014268018),(1650,124806650757288),(1651,8412557571359201657000),(1652,1026919682631073959),(1653,138554572406908),(1654,1071952929722081295),(1655,1135040157474242653),(1656,247606446115881703097323814922),(1657,56631627628582),(1658,1121521666440790220),(1659,9150404784419448447030),(1660,626472924476863033858091172009),(1661,517963990832963609),(1662,4464630041924447559750),(1663,544999334170386488),(1664,133605830647955),(1665,15089733908563463725062),(1666,8929061902373466005673),(1667,68915671624569631903293594),(1668,109413756493959),(1669,1094477526137757831),(1670,68915671629080378624770198),(1671,68915671629080378624761991),(1672,1071985915743019023),(1673,4464630029828476837910),(1674,9335115454173588635786),(1675,1058468520059568296),(1676,614065412204717569305932611611),(1677,102265050603547),(1678,138550948528252),(1679,8965959894120512315530),(1680,100616656707630),(1681,8670987630975357599883),(1682,8670987650767372263562),(1683,76171182144862937689759914),(1684,2028374673607142817089751238328326),(1685,1040432681274720431),(1686,69823878640316744065187990),(1687,73450914551757487604048025),(1688,132506654736553),(1689,134698563764284),(1690,9298280542513306992820),(1691,170161290386944800003175935223805742743586),(1692,517946396499173398),(1693,8375664084311025746090),(1694,1121521114201645228),(1695,1139513522210095258),(1696,810742502202212376),(1697,824254950418882710),(1698,846779546028318867),(1699,1026919682631098536),(1700,68915745411550324989280394),(1701,10469466139),(1702,10469466126),(1703,8781708649255543365801),(1704,1139547611231748280),(1705,1035891143395270746),(1706,596757225156504616630547234983),(1707,10200997911),(1708,102265051111446),(1709,102264782405655),(1710,12215058455),(1711,9150620988537844391975),(1712,1085495069049110694),(1713,2028471242602572963435951522136070),(1714,139103120851101),(1715,4966629423),(1716,56630687907887),(1717,47832514355238),(1718,136123914136696357036982884273683326713862),(1719,8781447412438468468878),(1720,9335079442970366541992),(1721,7583793199),(1722,265742617134940179),(1723,76171182131347190803980458),(1724,138554573168781),(1725,134702725259445),(1726,3221610534),(1727,1237039),(1728,14942159963120948363279),(1729,3154296849),(1730,16711983320),(1731,1080965627274182828),(1732,76473450493254742537158836),(1733,1099011913835569335),(1734,100065759412247),(1735,68915671624570731549229206),(1736,79170608947226),(1737,8670987650767439487146),(1738,623988277582909994478114914452),(1739,2434178864865948503441732438204450),(1740,1035944476689227950),(1741,138550948364335),(1742,1040432681274515591),(1743,1116994972370288697),(1744,16949685328359529442341665865445228578),(1745,846779546430816403),(1746,10847144907794660253719),(1747,614090803816416128956676489358),(1748,9298001285247925452954),(1749,842259452384034902),(1750,37783396483986936012668976),(1751,76473598089726430331855014),(1752,1058442681200550027),(1753,8781708649254805168267),(1754,1040455773703159951),(1755,8781474434586323828871),(1756,9335146978822566682758),(1757,14351864159359312551942),(1758,11879292987),(1759,8707917166063750578314),(1760,1085496717779509424),(1761,136905573728409),(1762,9187573052624927580329),(1763,1237006),(1764,72846562340434514563203248),(1765,73450914551757487067209866),(1766,563012083009732650),(1767,5838921775),(1768,581901339926824181354634535080),(1769,14496825437),(1770,136903962919065),(1771,1058470172212961421),(1772,34457743463706712040964121),(1773,1071953480082866215),(1774,792729753094307879),(1775,53199193189111658608508943),(1776,12483526670),(1777,8781708649255476093074),(1778,7301964596777753263759890567290920),(1779,3221610538),(1780,68723436568602),(1781,14351864157160289263626),(1782,68723436568605),(1783,2028461339082406254346342005555206),(1784,68727060521007),(1785,16175054894),(1786,9335169496821240537242),(1787,1026941675011047577),(1788,7583793169),(1789,1071953480081956893),(1790,12483526703),(1791,274752016621166614),(1792,626470506440751858062720368809),(1793,139103120367769),(1794,120960775856281),(1795,10884029392041627942946),(1796,130304678666394),(1797,1071985917487882413),(1798,1071953480082866191),(1799,120960775823505),(1800,8892384588107135426726),(1801,108807751488354105707266086),(1802,9866182799),(1803,8892109854235006476430),(1804,2028404386283927211470834052063238),(1805,481918149437308975),(1806,1121521666440298653),(1807,1040432681274704047),(1808,8781690634856765448326),(1809,4612203994514123972650),(1810,168799994745461830155495944966730982686754),(1811,282284484801080870261500461090),(1812,13724936101522781741108),(1813,75264229273503114548084790),(1814,67128468243458542767206983551720685602),(1815,265738769448411174),(1816,950361788171845811),(1817,623997044361407791257462661287),(1818,819740900195745819),(1819,4243233078744281964594),(1820,7383104138712821802452667733532716),(1821,1548336),(1822,282270278373169389826809610246),(1823,1103448436743397464),(1824,1117024661197946937),(1825,9335174029561348661427),(1826,7969714099905612546105),(1827,1139544311555612853),(1828,8228072111824877838351),(1829,91816201084998),(1830,8228072108525068861486),(1831,139104396075057),(1832,1382798666589732142444542366306068702817484834),(1833,1139547611097522349),(1834,9335174029561348718773),(1835,517972787932512298),(1836,5839020054),(1837,123314861323729655803740198),(1838,19940691821695221934719340174572306466),(1839,1071953479478657070),(1840,103916131229862),(1841,57181517660233),(1842,6107389999),(1843,130845172359183),(1844,247607957051781782249547120655),(1845,8781501461681646444700),(1846,1425430),(1847,517964540790104090),(1848,1139547611231649965),(1849,7416383835288028430476),(1850,1425434),(1851,59380809351259),(1852,8781492447334156582958),(1853,623993719556910712976598843534),(1854,702640712814125072),(1855,1049439880529387670),(1856,563013181447528477),(1857,1121523314097250473),(1858,1425423),(1859,8781708621217057087630),(1860,8781492448434943303822),(1861,1085496717980688557),(1862,1515697),(1863,5838856217),(1864,8781474434036165386382),(1865,8228072111824878878862),(1866,1139547609419391129),(1867,8412526040113757782171),(1868,1080943082922696719),(1869,522480784801194034),(1870,68727597391927),(1871,16617195862006896743668062555541299223),(1872,3154403342),(1873,71335294353921087464898728),(1874,3154460689),(1875,1121528814205919401),(1876,1116992772810154000),(1877,828762946549137542),(1878,8412544060560386654376),(1879,1135039057962598461),(1880,1116961433104900151),(1881,131951865233435),(1882,9335079425928473149594),(1883,65289410679062857111486612),(1884,8412557569709464420508),(1885,846779545692635274),(1886,68915671624570731414888598),(1887,136904768684089),(1888,98410317701146),(1889,3959660558),(1890,73148793777319922036564137),(1891,68725584125999),(1892,100615380738087),(1893,824241198402494478),(1894,1121528813870317752),(1895,12214550551),(1896,133604757184693),(1897,8966158054153451397289),(1898,50583642415130),(1899,11207565354),(1900,1135004424487272463),(1901,76472675437228434505547921),(1902,10470252679),(1903,1135039057962139695),(1904,8670987650767372263578),(1905,76472970648196653763477643),(1906,8966176069101917806726),(1907,1103507265045233832),(1908,12483518599),(1909,837769592356388891),(1910,1058442131310518411),(1911,1121528812863299737),(1912,7969817691493806317718),(1913,1004398935513636999),(1914,69823878640316193571020950),(1915,702640710801121296),(1916,66528037232687),(1917,8966135534505979953305),(1918,1121529912375025817),(1919,56631426211878),(1920,16616688715104353277841031299877453839),(1921,129205167054904),(1922,9150404814659709632569),(1923,1035930174715650106),(1924,1139514620849135674),(1925,1080962878159519856),(1926,517967839324987442),(1927,132506990665897),(1928,71335294344913888814252206),(1929,9003105606937009897652),(1930,1139547611097522381),(1931,74962182286037445369970703),(1932,1058448728111038486),(1933,614091710584585833374241366214),(1934,1026919682966642856),(1935,79170877399087),(1936,4243233079294842822703),(1937,626472622208496603462190375085),(1938,6107291677),(1939,75264598415575463050444968),(1940,74962256289192566078259256),(1941,1094500065857601704),(1942,8781708649256550039720),(1943,133605830926517),(1944,8929287110393790283914),(1945,1135009369000992782),(1946,828762948696744074),(1947,8375646064413279936594),(1948,846779546229506194),(1949,98967590600794),(1950,1080990361923018823),(1951,1139547609419407541),(1952,954862089062776981),(1953,85772107898908),(1954,1134992876326576175),(1955,465519862336850895076083253388),(1956,76473745663674068514472104),(1957,626472622208528154501192302766),(1958,824258249356419210),(1959,138550948364302),(1960,138550948364315),(1961,6494042137350181625995),(1962,9298212957725321977899),(1963,1269807),(1964,8781708649256550097035),(1966,1103514962096447634),(1968,102265050841115),(1969,5111783787408652625982233968566452),(1970,10469466134),(1972,132506654941360),(1974,76171477310785259364548664),(1976,1053939631262097546),(1977,1089954680358494234),(1979,1135009370880311383),(1980,1035891142120103958),(1981,4612231016111888195632),(1982,623994324130726197704858771626),(1983,71939609689777461643280552),(1984,8781690635956075724968),(1985,1053925883809448025),(1986,1080995317913796655),(1987,1035913683047768091),(1989,842273747645841542),(1990,74962256293718160435437736),(1991,1058449279075877039),(1992,1035911485299933273),(1993,127005874855996),(1994,94012271190042),(1995,15772401710),(1997,6107389969),(1998,757657087291571744494617780242),(1999,1135009371148746766),(2000,10469466159),(2001,9335151511563211866283),(2006,6494033124652764766344),(2007,76171477315288311585497263),(2008,73450729886136376067539078),(2009,623996742166607659126263726214),(2010,6899847980176555196550),(2011,517972787932651562),(2012,1089954680828477497),(2013,56825306493165181198278796),(2014,76471457997153916479946886),(2015,1237135),(2016,409875400349663254),(2017,92487031332919954129707026),(2019,58829979566127),(2020,66528238821401),(2021,1085468127255675049),(2022,132506923163821),(2023,76171477315281164759916679),(2024,534854176644378894203255701640),(2025,4462655056206179551408873255616652),(2026,594263813476572414138286964872),(2027,1071952929991475249),(2029,918831641232777354),(2030,563012083009683485),(2031,9187564047074940698841),(2032,563012083009536042),(2035,9664159766),(2036,50583642456123),(2037,10134618171),(2038,50031738937369),(2039,9187573055923462799541),(2040,1515568),(2041,11677687867),(2042,563012083009732699),(2043,8892402596457726746766),(2045,50031738871830),(2046,136351656902704),(2047,1053944577855815738),(2048,136351656902716),(2049,819723859779076125),(2050,9150404801464227528795),(2051,83568923975735),(2052,3691372569),(2054,56628540203050),(2055,73450656103665879947215002),(2057,71937986142083755489321094),(2058,8965964399369407144070),(2059,117270416639030958464819234),(2060,1022419930287661190),(2061,68916999808165584643080214),(2063,75263602025646816876462216),(2064,8412557569709195894923),(2065,842269349062525062),(2068,136904768684209),(2069,8855473083357954695207),(2070,8855473083357954695210),(2071,102264245534735),(2073,1080949679992823855),(2074,1035913683048030255),(2076,1094478076094898315),(2077,1425559),(2078,564568062428483459448483168406),(2079,1121530463808905385),(2080,1071953479747092526),(2081,1139547611231822045),(2084,8486313016408595423303),(2085,1121530462600626337),(2087,76170812840620314296246343),(2088,85771570864144),(2089,73450914551760239067619503),(2090,71333523232276441975726225),(2091,9187523502580377649304),(2092,1026939475719356573),(2093,8929264559408224190609),(2094,1121523313090617513),(2095,1135040157474242621),(2096,1089950282312196145),(2097,8929061901823307538601),(2098,10201784459),(2100,3689646078708750237710),(2101,136905372786864),(2102,75264561328408890006929522),(2103,8929224049550223622160),(2104,1026941675010990225),(2105,851275448067432584),(2106,6899911046515867697290),(2107,1121496924475957398),(2108,8781690634857772146863),(2109,824258249557745814),(2110,95664424542282),(2111,517963990765748250),(2113,9150638968851158327395),(2116,14832722058),(2117,8855274888140710928435),(2118,14315231909132372639788),(2119,101167352037423),(2121,1139547061408899277),(2122,1139532766012219537),(2123,517946396431925270),(2124,9187564047074940698824),(2125,517963990765715478),(2126,12483526678),(2128,8228076619823022727337),(2130,8966135536154911678619),(2131,1744969739),(2133,391858802280054798),(2134,94015425626203),(2135,1089999758858870810),(2136,517972787127312410),(2137,9187523493234663153830),(2138,6494042131851751071879),(2140,4624852433917070591697606646284424),(2141,131953543487662),(2145,68916999808165584643104790),(2148,13423403151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2553309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb227adc10b0fe9 0x392a510c64d1442 0x28847964e4b8ac2 0x12cc2008f5a9ebf) (w 0x96435a4f67896a 0xf640ff86951682 0x93c32d4f6b87b6 0xe241c380591edf)) (q (w 0x40e4124889e9eeb 0xf1c68590149f13 0x3e9615d90a09f33 0x5f41cd84a91e81) (w 0xe4c66486a49e83 0x4bc2838bef016e 0x55c06980cd0262 0x33600486a90082))) (q (q (w 0x2be2097c07b1b7d 0x13ec66c4cc98c66 0x2ee60208bb920e2 0x370a6dfc21d0585) (w 0x3c0c06f4fa786e6 0x3eae6ae909c9f53 0x256c454808b1ded 0x22a4045875a9def)) (q (w 0x378277bc1511dee 0x3bde5bc8ef7205e 0x3f163fb894710dd 0x13f427c81bf18a5) (w 0x40d406f4c5396de 0x11d45268b6e9fb3 0x51c1ce880c9fc7 0x3f8c3cc8e6f0276)))) (q (q (q (w 0x139c133850104be 0x2e2c3c84fe396de 0x282433b8bbe9717 0x7145c588050d42) (w 0x97c0de829b0a8e 0x99c1358c0b0ac2 0x314c41e851d0a02 0x2e2e5b78fe3107e)) (q (w 0x10ac67082b520f9 0x2194436884310e6 0x2e2c133826b1816 0x2dbc62988c70b06) (w 0x7142a34583837e 0x1a8428e8677177e 0x17f4416882f011a 0x314c2c188330ac2))) (q (q (w 0x160e133826b1816 0x1e243f78c570fd1 0x20f447a84de9717 0x17f406f8b8b190a) (w 0x2fec79884a518ca 0x19dc463857d0a52 0x160c2d986a1084e 0x6fc0db81bd0ac2)) (q (w 0x13f428084e704be 0x2dbc133826b1816 0xe722d9d0290b07 0x97c402877115aa) (w 0x29242c18b8904ce 0x2ada2c1cb6f09ce 0x1e2c3c8839908ea 0x18cc280825f0b06))))) (q (q (q (q (w 0x99c1358b6f0d42 0x23d62008cfc8b07 0x2ade3ed89a11e75 0x1f9256ace0f1319) (w 0x1aa41bc8f3b16de 0x3a5456a8ab70caa 0x336c2c187e486f3 0x237475a8ebd1086)) (q (w 0x3cc767813b1de2 0x37846a6818f031a 0x142427c85010d52 0x160e41d88270a0e) (w 0x4e448380e71e71 0x160c42046558196 0x20122c1c08b08d2 0xd341d083a70caa))) (q (q (w 0x2ade3c883dd07b6 0x3bc475e83731be9 0x3cc767813b026e 0x20ec6f0818f031a) (w 0x10c28085070a12 0x20ec46385830e9e 0x2d414d8ab695ab 0x1d3c0218ad50106)) (q (w 0x140441d88c70b06 0x160e283850909f2 0x2ade09b831f0261 0x1e2a56acccd1e71) (w 0x4ec0a18151073a 0x2048398263031a 0x142427e850100be 0x29cc1cc42638106)))) (q (q (q (w 0x3547e84a73873a 0x2dbe035908881ab 0x14241318a9b016d 0x45a131c34d0b06) (w 0x24005862f06d6 0x83c1348fdb0006 0x140413180af016a 0x141c28484fd09f2)) (q (w 0x34ac294426387e2 0x1aa42e785b52176 0xfec84d88f09717 0xaf430280df084a) (w 0xd0c0e28b8b0bc6 0xa6c0018063022e 0x2bc05a808108b6 0x116e2fe81bd01e6))) (q (q (w 0xd0c05b88a701bd 0x6d408b805f013a 0x18b422d80830056 0x39c32a86a10906) (w 0x32c1918327120e 0x14041318139026e 0x141c28484fd09f2 0x2924415405f8b06)) (q (w 0x231c3ca8c7710ae 0x160c28084e700be 0xf740798e4480bf 0xa6c28385090316) (w 0x1e62131c5830286 0xc9c3c58c3d1366 0xe8409c80cb0caa 0x30541ee83db069a)))))) (q (q (q (q (q (w 0x13e427382630e7e 0x14042c185070a12 0x1952131c05f0536 0x32e09c80cb0646) (w 0x2adc48389050735 0x3cc6ac43238262 0x141c284813708b7 0xdea32ac5010b06)) (q (w 0x1972453cef7117a 0x229c1b988cf18c6 0x99445c82370c16 0xa5c14a820919d2) (w 0x34409085830d52 0x13e418f850101e2 0x14046fe412191ae 0xa5418081208cbb))) (q (q (w 0x1aa418f865d01be 0x116c09841218a02 0x13e432a80d50242 0x17c2c185070a12) (w 0x3ae206ac2630a02 0x18342ee8155042e 0x24744b487530c16 0x37c1a686a907ba)) (q (w 0x33145c241218a02 0x24dc06588d70646 0xa5c14a8233047e 0x354065834d0242) (w 0x142427c86a904c6 0x32e280805f0a0e 0x32c70a8fbf0c5d 0x13e4284850700be)))) (q (q (q (w 0x11a445d405f8a02 0x231a065c7491ffe 0x231a06ac5010f2a 0x10c06541559012) (w 0x140427381550846 0x303c27040cb80be 0x1d04454809709c6 0x54427389890ea2)) (q (w 0x17c021840d0b06 0x215a0aac0cb0bfa 0x39bc463826398ee 0x5540a885fd09ce) (w 0x2f0a065c0cb0b06 0x6fc63b882b1cde 0x50c46381bb0382 0x5562c184e701aa))) (q (q (w 0xc060da81b31d71 0x1a0c5e9890514c5 0x48460c823b0842 0x33346a28b75159a) (w 0x142427e8eb9078a 0xc0402184230a0e 0x5541f88047007e 0xc7e280805f0196)) (q (w 0x12c0908f031f45 0xd3419083dd0536 0x39c6668b750266 0x1aa4180831f0782) (w 0x32c28385090a02 0xfc021804707e2 0x1082025c05f02aa 0x241c6738315022e))))) (q (q (q (q (w 0x39e0de83c11e72 0x227c66d8bd104fd 0x141c2108683022e 0x8e41e2816f0846) (w 0xfc00480e71d72 0x11c27c84fd0a12 0x32c0aa83f10a02 0x3c8c090413380be)) (q (w 0xdcc46c889f0d8a 0xf1401f80430d52 0xfc428080471d72 0x17c09280cb02aa) (w 0x2fc4476837a8243 0x3ae411c81330242 0x1404025800901ce 0x141c28484fd09f2))) (q (q (w 0x108c02383f10196 0xfe02f8155007e 0x4272025cd4b1ec1 0x27743ce405f8a02) (w 0x292c11e87988197 0x138409d81430e42 0x1e3a065c0cb08ea 0x139c02f80cb13ba)) (q (w 0x10343d140cb8a02 0x1dbc463814301ee 0x1e3c41487af1066 0x140401f84e71056) (w 0x29243b040e78196 0x32c07380fb0efa 0x32e01f850109ce 0x2ff41e2823314e5)))) (q (q (q (w 0x39e0c5813b0096 0x1dc407d8bb30fae 0x1aa406588271e76 0x2d2065c501007e) (w 0x22c3a7899b0572 0x2ecc3eb818f0106 0x13e4413877101f6 0x48601f850909fa)) (q (w 0x37c5258a1f0f31 0x1d843ce8e8f08ea 0x62c04181430f1e 0xfc273805f031e) (w 0x2a02092c1210a02 0xdc41c782410c1a 0xd2c1498de1042e 0x3a4c0ed80830692))) (q (q (w 0x4ce50681b70d52 0x55604d8b7b1e85 0x3574099816f81be 0x140401f812501e6) (w 0x9ca065c0cb0242 0x8f411d89fb089e 0x4861e286a90bae 0x35745d980e701bd)) (q (w 0x1aa420d82f301cf 0xfc06583c50a02 0x37d481c8d1e824b 0xf14354837d01ce) (w 0x39c2be88ec81cf 0x141c28081250a4e 0xfc7958121118e 0x37a073c0cb18ee))))))) (q (q (q (q (q (q (w 0x28bc3b041219bfa 0x62c092c0fb1ab6 0x15f446342398bfa 0x12c01f8238847b) (w 0x16c213fc50101ce 0x27fc83282372112 0x1a841be8623068a 0xc0629285d71816)) (q (w 0x163400180750091 0x25e4661908900d6 0x149418088c7122e 0x140435485d7162e) (w 0x39c63b8f2b0a12 0x141c1a688db1666 0x12613f803f0196 0x1dc43b089c10ef1))) (q (q (w 0x12403ac18b01f6 0x139c07385fd0096 0x17f2024c501007e 0xfc273804b00ea) (w 0x19244d040758a02 0x120c06b898e81cf 0x304213fcd8b03c6 0xfc59981b7126e)) (q (w 0x1d4310852704fe 0x32c02480e709f2 0x2eec06f43018a0e 0x9fc1808cd90576) (w 0x13e435486210a4e 0x1d463b803f09fa 0x4142180c0cb0092 0x37c11f81b11de6)))) (q (q (q (w 0x2da41ce89e11142 0x2ccc0c5813b1d66 0x76c1a5431f9aba 0xc7c1798f8915aa) (w 0xc0434b869b1e1e 0x6dc01f850100ea 0x141c065804901ce 0x3ce4292898280eb)) (q (w 0x1a5c34d8b1715aa 0x239428385090a02 0xc0603a80490196 0xc046c5827f1b31) (w 0x12406584f911ca 0x2fbc06e427f80ea 0x2b2c24185a714c2 0x1aa4310862d0d42))) (q (q (w 0xf3403a80cb09f2 0x1240db850104fe 0xc7e20584248603 0x85410782171842) (w 0x4840ed83430696 0x1a5c58b8525118e 0x1404284827f0602 0x1d428380cb18ee)) (q (w 0x39246f0427f8092 0x37f406f83018316 0x140413f82f30096 0x17a065c0490196) (w 0x32c01f827f9aba 0xdee7478f188647 0x90434e8b6f0b61 0x4ec06f8b59143e))))) (q (q (q (q (w 0x3574191818b1766 0x1aa402480750196 0x37643be4049807e 0x1d63fd88431042) (w 0x2ecc06f8ab116b1 0xfc6ae80490782 0x30f43288a048197 0x1f7a191c0490382)) (q (w 0x29c0e280df0422 0xd2c10e82410102 0x2b541cc88e11dba 0xc8c06582e51a7e) (w 0x6f428484fd0a02 0x1fda065c0490782 0x16dc3f783238586 0xb345998b97066a))) (q (q (w 0x106c4928ace8837 0x4ec69f839d043a 0x106e6ae83c10316 0x108607d8e6f0ee1) (w 0x20ba227c18b1ee6 0x113c3c788271382 0x106c1728d3f0276 0x140401f850709ce)) (q (w 0x7c2065c0cb0092 0x1241e080cb0ca2 0xd3402582388197 0xba4316848301ba) (w 0x13e42808fab0ca2 0x7c60658049007e 0xfc2838f3f04fd 0x17a024c0cb0092)))) (q (q (q (w 0x140401f81250196 0x17f2092c0cb0bfa 0x139c02f804b0842 0x17e065803f0a02) (w 0x49402f8fb910f1 0xfe01f81f10092 0x12602584490bf9 0xe2407987c51ab9)) (q (w 0x1dac1d3818b0472 0x12602580490ec2 0x37c749907b19d1 0x20c04d80f30696) (w 0x2dec166818b0fd2 0x1e2c23a861d14ea 0x17e02588051022 0xe9c6a68b3907b5))) (q (q (w 0x1e241b78d048197 0x1e443ce87211722 0x12c35481210196 0x124351863300be) (w 0x49601f815f0bfa 0x3b3c3c480cb1fe5 0x4274079810b20f6 0x7c62fe804b0d52)) (q (w 0x7c211cc9750a31 0x18cc02f812513aa 0x57c2fe80490d46 0x3e8406f405f807e) (w 0x2c943cc41258196 0x9fe09287910f3a 0x201440890b11019 0x1a9402f85d704fe)))))) (q (q (q (q (q (w 0x17f4025803f0d52 0xc047a68eac80bf 0x203406f8e871b62 0x1d243f4829b069a) (w 0xf6421580830136 0x37844c489d907b6 0x2014408847509ca 0xf32180c04b0d52)) (q (w 0x1394213891703e2 0x4943c8879d08ea 0xe2416686a904fe 0xfc0af80490602) (w 0x12c2fe805f0742 0x4961a68ab480bf 0x34444eb84272155 0x11ac76883cd12f2))) (q (q (w 0x21120f8c5fd0d52 0x1ff213fc83d146e 0x1fc43d389a70982 0x42c0848103068a) (w 0x12cc25c848f01e6 0xc0422e8de08603 0x210220dc4e509c2 0x146c292841b04fe)) (q (w 0x194418e8f2f1b86 0x12c2fe803f13aa 0x25e46888de08837 0x1aa40f8841b079a) (w 0x17c024804b007e 0xf34735812083e3 0x295c5e2441b8d52 0x92c06f8de10106)))) (q (q (q (w 0x1400482e71bfa 0x6e40de8ed10906 0x2a0c1d080490836 0x41020f8c1f100be) (w 0x106e35480830136 0x2ce0cc82b90165 0xe9c0d68ab516f1 0x1d2c3a887410eae)) (q (w 0x30b4059873f0e92 0x12c35485d508a6 0x20c04d80df0116 0xfc0f886a51bc2) (w 0x1d1a059c1f70092 0x62c079810b1a86 0x57c05990710bfa 0x26c06f808b0096))) (q (q (w 0x2ce024803f1bc2 0x3cac60c826b0835 0x19446f080b3035b 0x57c0f886a50d46) (w 0x3362059c05f007e 0x176c32781210576 0x6dc1e686a50d46 0xfc0af86a90372)) (q (w 0x1d1a090c0b300be 0x7c60c5810b1312 0x41c46fe80df1a56 0x2c1c3518527063a) (w 0x17747958d710ca2 0xfc0af85cf0bb6 0x17c024804b0bfa 0x2cc5bb81210166))))) (q (q (q (q (w 0x312a024c03f0d52 0x1494652805f83be 0x25ec07340b38d52 0x5f2090c03f02be) (w 0x3cec1e486a3064e 0x20c0cb8e911db6 0x27840c780df0e9e 0x4ec0a887ef1d1e)) (q (w 0x1242fe803f0d52 0x1dc21e6c18b064f 0xf361e68421910a 0x17e4227c51f0c31) (w 0x1c6427b8493091e 0x10b435686b90e1a 0x280c2728fe90852 0x1db43be815108ea))) (q (q (w 0x3ec08187710ec6 0x58c34383cd0212 0x11221e6c5fd0092 0xc9e2fe80fb064e) (w 0x280c21581ad2155 0x2ab41e587790d4a 0x544621815f1e56 0x20c72644298ee2)) (q (w 0x3cc21488a91cca 0xc9c3b887690842 0xfc02483cd0bfa 0x1de44c0886e864f) (w 0x1dc44c08844879b 0x30a406f83cd12ba 0x1a942db8337038a 0x2ab41e586331272)))) (q (q (q (w 0x355c01f87db1ce2 0x108602485fd064e 0x24404b8443136d 0x19c40c48c410832) (w 0x1dfc0a88a030cde 0x2112214c7710ee6 0xf3421489811bb2 0xcd416781a11cb2)) (q (w 0xfaa1e6cd571272 0x15ec39889f50876 0x1044248855d0c8a 0x11ac25c84b507f6) (w 0x18cc789862d0a4e 0xb3c0e283cd0a6a 0x24e419a8337059a 0x184419486a90d0e))) (q (q (w 0x33e21e6cd571cb2 0x149c25b857f07f6 0x19244d08f130976 0x355c19486a9079a) (w 0x7942ea8120879b 0x19c44334121807e 0x2e043bf41e58b4a 0x3e4467f877a87d7)) (q (w 0x24e40f283eb098a 0x18cc35280b30742 0x355c3d289e30baa 0x57c79581210bfa) (w 0x796024803f1886 0x26043bd8cff0eed 0x10a6442884487d7 0x29da1f5c5fd07d6)))))))) (q (q (q (q (q (q (q (w 0x199a22dc5cf148a 0x28dc3bb44f7898a 0x3c4c28d84f70ef6 0x116c49c83eb0c66) (w 0xf34090842903ca 0x57c2108f2b0652 0x355c024803f1886 0x39b21f5c5fd064e)) (q (w 0x2cc7898daf03be 0x79422d83eb0a4a 0x108479583cd0242 0x12401f815f1886) (w 0x17f41938d570652 0xb6416780748243 0x24e403ac329066a 0x79609083271aae))) (q (q (w 0xb3e6ab834d00e9 0x2e441e6c3550ef9 0x17f46ab8075200e 0xfae3198121064e) (w 0x1d48038a910799 0xfac16786810976 0xc9c6ab812103ca 0x2bac1ee40758bfa)) (q (w 0x1aa41aa818f0243 0x1eb47848ad083cb 0x1d240cb8edb1d22 0x37c09d80830116) (w 0x1aa45d9818b031e 0x7943f48049007e 0x79603a876b1ab6 0x31644098d9f0ccd)))) (q (q (q (w 0x1d42fe803f03ca 0x4c4020800c80eb 0x24069827100fe 0x3ac0ae817d0306) (w 0x3ae32f895307e6 0x60c635807b20e1 0x1d40ca803f02be 0x4ac28c417d8092)) (q (w 0x6540db817d0257 0x79601f804900ea 0x3cac138812b0305 0x65435280eb03ca) (w 0x1a8c0af804900ea 0x140c6fb412b807e 0x12403a819502be 0x28042ae4183807e))) (q (q (w 0xa1457281c51276 0x5fc25d8ee90812 0x25a41f684530a32 0x18cc0ca86a90bc6) (w 0x37da0f2c09b04ea 0x1a940af81e50bb6 0xfc03a81950d46 0x3ba40bf41e58092)) (q (w 0x178c269840908a6 0x84c15d85190aba 0x79406f81df1906 0x12403a81950d52) (w 0x2e1a0f2c03f0d4a 0x120c0f285251a5e 0x1d40ca8c6b01ca 0xfc351864f0092))))) (q (q (q (q (w 0x350c091851883cb 0xd240e28170859f 0x57c4dd81230bb6 0x146404d8075007e) (w 0x149c5c382cf01be 0x193c63580e50906 0x4ac0c18f2b03ca 0x65435286a301d6)) (q (w 0xfc0af804900ea 0x1fc03185b48247 0x18e6f1817f15e2 0x37c20d89690509) (w 0xd0c0e281db040e 0x3ba403f817e82e3 0x5c409b81170006 0x169c4dd83f9008e))) (q (q (w 0x173c2ea80630c46 0x39432786a90246 0x4ac0c18f2b18d6 0x65435286a301d6) (w 0xfc0af804900ea 0x5fc5b5816080c7 0x1048388453015e 0x3ac0c18f2b00c6)) (q (w 0xfc0af86a50d46 0x18e0248075032a 0x84c10390c90ab9 0x188405780b70a4e) (w 0x41c41f683f308a6 0xfc0af86a90d32 0x1d40208049032a 0x2bc035845480ff)))) (q (q (q (w 0x1fc838807b025e 0x1240ca803f02be 0x26da03fc0750082 0x202c42487b7044a) (w 0x3d9c14183fd04fe 0x274422f8bc91ad2 0x3294053851b0022 0xae425d808301be)) (q (w 0x2bc213806b0536 0x2cc22a80b70a32 0x10ec3d285d500f6 0x6542fe803f0d52) (w 0x41c403a80410092 0x1d401f815f00fe 0xf6a035c0490796 0x3854636407f92d2))) (q (q (w 0x194c0e2851b0532 0xe242a4821d059a 0x54420085630716 0x1d243aa875d0e9e) (w 0x1d62059c5fd08d2 0x203c42080eb9f36 0x1fc06f80b30247 0x42c58487468167)) (q (w 0x35bc06f412b81e6 0x624041809b0836 0x5441c5821d0256 0x48c6fc87490e9e) (w 0x1aa405985fd0d52 0x176c4dd40b380ea 0xfc0af85191e1e 0x4ae0248075032a)))))) (q (q (q (q (q (w 0x57c795806b0166 0x18c1e583a1007e 0x42c439b406b8092 0x345c7848bc302a2) (w 0x18c1e5812b1e76 0x2ce2fe806b0092 0x65401f815f0471 0x4ae035804900ea)) (q (w 0x3cc085888f02a5 0x364067817a825f 0x2a1c25b40cf85fe 0x3bac3f740d9951e) (w 0x223c085812f02c3 0x12ec06780d901e6 0x27d41f684530a32 0x57c354865f1576))) (q (q (w 0x12403a8195007e 0x4ac29185fd0166 0x133428c40cf80d6 0x1d40ca803f019e) (w 0x23d437a40cf8092 0x2f0c78587371936 0x2c006800719ca 0x33c65d8d1719d2)) (q (w 0x18c1e5806b0166 0x17f401f815f0d52 0x3a40be400d8092 0x12403a81bd0792) (w 0x18c6ea800c80c7 0x12403a8195007e 0x12663780de801b 0x3cf2031c0e71e91)))) (q (q (q (w 0x3d6a035c401193a 0x187425c83310a92 0x2de40358ce308ea 0x8345df808d197e) (w 0x268434186330ac2 0x341bb8a6d1dde 0xe62035c03f06f2 0x3ae46b88d471e12)) (q (w 0x12203ac37f02be 0x1aa40c78bb30106 0x8345df8d5d0093 0x430a059c00d042e) (w 0x1a0c55c80cf9aba 0x18c03a806b0166 0xfc0af800d13fa 0x57c1b880ce80c7))) (q (q (w 0x1354006803f13fa 0x2b64651852680d7 0x57c3248bab1aa2 0x2a3a059c00d007e) (w 0x8345df808d1aba 0x2ecc69040cf8afe 0x4ae547808d177e 0x209c461812702a9)) (q (w 0x1df42fc877682e3 0x37c0b880fb0ee2 0x304c5df82f103b6 0x4ac0798d5d20ee) (w 0x33c33f8699007e 0x12ec26a84cb0166 0x148a0b8c06b001a 0x5c44e6897b0baa))))) (q (q (q (q (w 0x134401f815f0d52 0x1ac26580b3019e 0x5c600684bb09aa 0x3a0c21a802f0141) (w 0x9040ef829914d2 0x3a3c0aa877082f7 0x2340f18bbe82fb 0x148c0bd80df02fa)) (q (w 0x33c26889cd12f6 0x2102067c4bb09aa 0x76c06f8d7302aa 0x33c0958d5d177e) (w 0x5c435283a1078e 0x3401f815f0d52 0x1ac05984d50976 0x5c4753406b8996))) (q (q (w 0x27f403a806300d6 0x2c72031c00d007e 0xbc0d58067001e 0x77c5b98213043e) (w 0x353c50f85291c2a 0x3e354824114d2 0x37c03381dd0739 0xbc10b8c0480d7)) (q (w 0x78c03580a7192e 0x117c21385b50a52 0x3400780830d52 0x85c10f85288167) (w 0xc64b81e114f2 0x33c03580a6819f 0x3400780b307f6 0x85c6bf8d2c80d7)))) (q (q (q (w 0x2ce006803f02be 0xfbc32f81dd0d45 0x3012067c03f0812 0x1802059c1e30166) (w 0x15841098219141e 0x2bc28584248257 0x142c2554171808a 0x1f9c838821101da)) (q (w 0x1a64095807f02e2 0x12141ce83a1078e 0x16dc004894300ca 0x16bc2268a790b6a) (w 0x1aa406780b30a52 0x18c00780df02be 0xfc006807500d6 0x2d40cb808080ff))) (q (q (w 0x3c343a740b38162 0xb340598ce10e9a 0xa4019888f141a 0x2cc4b440298006) (w 0x158410982190c02 0x16dc2348029180a 0x78435484370b62 0xc53c85290a36)) (q (w 0xfb41f987e68053 0x57c035807f0052 0xfc03a800f01be 0x28aa014c063001a) (w 0x3c06f802903ba 0xa6006803f00ea 0x214440f896920d1 0x25d4707806b8f7e))))))) (q (q (q (q (q (q (w 0x20c404d8e8f0ef6 0x3c06f815f0052 0xa6006803f00ea 0x39048168a170cdd) (w 0xa946f3407f90ea 0x1fe354807f0167 0x1dec020819912a9 0x1fc05988311d1e)) (q (w 0x197c4a984a907de 0x1a9435185a70c66 0x1d400780df15ca 0xa410e800d007e) (w 0x40cc420407f80c6 0x1fc1e380b3019f 0xfc03a800f01be 0x3e014821d001a))) (q (q (w 0x20c474790710ef5 0x90406f8ae50166 0xf042ea8399043a 0x57c007895713aa) (w 0x21aa007c00d007e 0x1392014c8410586 0x39bc23a84010602 0xb0c417886d10c2)) (q (w 0x9fc6a9883e80ff 0x1fc076c8271086 0x164c09d89cd0052 0x27541f6821d1a7e) (w 0x178c19089c30372 0x1a943518a810b6e 0x20f203fc5230d52 0x35cc47a80df00be)))) (q (q (q (w 0x209c4218845107e 0x4bc0c5405f8a46 0x20bc3cc81430257 0x29bc66380de825f) (w 0xd3475981431ae6 0x21020bdc3d90256 0x50c533405f80be 0x5f6046878f111e)) (q (w 0x17c0be83a102f5 0xe841e383c100ea 0x3c01f800d00fe 0x295c05b417b80c6) (w 0x37e43a641838082 0x25ba06cc0d91062 0x62604681338266 0x3cc085813316f1))) (q (q (w 0x364099c0f30312 0xfcc22984d90306 0x142c57b85e307da 0x148c0af86a90976) (w 0xe841e383c100ea 0x3c01f800d00fe 0x278473e40d980c6 0x4ce02f81330316)) (q (w 0x63c06f82b90835 0x40f40b7418382aa 0x6640c180f31aba 0xe3c06c81330a32) (w 0xf1c03a805f02f6 0x57c03f83a10782 0xfc031800f001a 0xa5c0858190801f))))) (q (q (q (q (w 0xdbc104808d02a6 0x1aa419080750576 0x2344ec815280bf 0x238409d805f1e6a) (w 0x1a8c006839b199e 0x21b202fc00f007e 0x1fe161882f1d36 0x278441e89e91d9d)) (q (w 0x148c03f874f103a 0x3f2c09d8e7480ff 0x874504839d01b3 0x35c44ea907100fe) (w 0x340af805f059a 0x18cc35285b713a6 0x18c007803f0d46 0xe7406c807480bf))) (q (q (w 0x1a8c00689c31412 0x1dc203fc00f007e 0x36641388451f92 0x21b47c18cfb0ef1) (w 0x1fa099c86f105e 0x4cc35285b71b7e 0xfc351863301b2 0x1cfa02fc06300be)) (q (w 0x2dec07982a3121e 0x26c5d983db02aa 0x2dea03fcfcb01be 0xf6c537829b0836) (w 0xe841c7807f07b2 0x395c4f48fd880ff 0x1e745378fa5043a 0x4ec0a1834d073e)))) (q (q (q (w 0x4bc215812b07b2 0x4ae1d0852300fe 0x1fe095807f02f9 0x3e948388f1f01bd) (w 0xd5c1b287ef0ee2 0x21141ec83db069a 0xf041e3807500fe 0x340af805f0742)) (q (w 0x18c01f800f13a6 0xfc0af800f14b6 0x28745bd87ee801f 0xe3c0468a6f0836) (w 0x3364327849b1396 0xe841ed829b07b2 0x3c1e080750d52 0x57c00683c700c6))) (q (q (w 0xa6c698405f807e 0x116c02f852707b6 0xf0403a83a1001e 0x3c3a02fc00d007e) (w 0xf0403a805f0bb6 0x1bf202fc03f001a 0xd0c0ed81f31ae6 0xbcc44780f3028a)) (q (w 0x3341cf407f87da 0x2d40d288ad051a 0x37c0cc890b1de6 0x2ccc1588d731d52) (w 0x1aa41ec83db1c82 0x17c1d0800f00c6 0xf0403a82070416 0x632066c03f001a)))))) (q (q (q (q (q (w 0x4ae0858ecf1c6a 0xf0403a807f0199 0x3c1d083c7007e 0x2eca097c05f001a) (w 0x4ce04d808d0256 0x54e1ec8d731c81 0x37c78b812b031d 0x234354812f02a6)) (q (w 0xf0403a805f00fe 0x3c1d083c7007e 0x1fda03fc00d00c6 0x4ae73b879914ea) (w 0x82c09c819912dd 0x127408a836f06ce 0x35c4c884831dba 0x223c6c585a7092e))) (q (q (w 0x4be17989cb11ca 0x5565bd8a1d0f11 0x9041ed80cd1fad 0x4bc354815301be) (w 0x17c34c807f0bc6 0xf1c01f83c100ea 0x34031800f0742 0x2ccc4dd8eb6825f)) (q (w 0xd3406b80d101ba 0x3cd4066821a82df 0xf6c14d83f9008e 0xf0403a83d9069a) (w 0x3c0978a450742 0xfc0af800d00fe 0x5ec7698b3282f7 0x5bc31885270b02)))) (q (q (q (w 0xd341fc88ad0362 0x18c1e0807507b2 0x3c0978a450742 0xfc0af800d00fe) (w 0x4194179888e82df 0x2ffc08b417b9666 0x41c4023896f026a 0x24078817b1376)) (q (w 0xf641a683f902de 0x17c03183c100ea 0x3c0978a450742 0x57c00683c700fe) (w 0x41c44c64047807e 0x2ccc06f8f1716f6 0x342c0a980cd14de 0x1fc1ec834d008e))) (q (q (w 0x1d402f86a902be 0x341e3803f0782 0x11e031800f0742 0x85c066c17112dd) (w 0x54c6858bcf17aa 0x3b740408b3501be 0x83406641178006 0x204053814506ce)) (q (w 0x4004472888f20ca 0x2b1a040c1170816 0x25bc1208a1f1c2a 0x1494311808120e2) (w 0x29141fc80471482 0x57c354812f0d3e 0xf1c1d0800f00c6 0x3401f83c100ea))))) (q (q (q (q (w 0x223a023c07f00be 0x4cc02fc2f315aa 0x2ec46e787f880ff 0x90406f808d0136) (w 0x11c35285cf043a 0x25fa040c03f001a 0x1fc04082f3214a 0x1d412085a701be)) (q (w 0x3400786a30ca2 0x1fe01f80470d4a 0x2061cc86231b25 0x11c351800d00fe) (w 0x139203fc00f007e 0x29e04d842b2156 0x336046809b0252 0x1fdc08bc3571445))) (q (q (w 0x33604680cd10de 0x2f3415c81f10119 0xb3435480cd01be 0x1d41ce813b0732) (w 0xfc02386a30ca2 0x34031800f00fe 0x1d5c161874e819b 0x4be01484690253)) (q (w 0x3804352416f8576 0x1a8c32880750c9e 0x1aa401f815f008e 0x4bc0b8c00d001e) (w 0x87435285b702de 0x1d403f8ccf019a 0x3c02386a30ca2 0x20fa0b7c03f001a)))) (q (q (q (w 0x340428d859d0256 0x5bc7798db9034e 0x16dc1ca806d199e 0x1a8c32880750d4a) (w 0x3c03f803f008e 0x33410e808d001a 0x8fc77981a880db 0x66459988a08257)) (q (w 0x178c01484530422 0x5c2014c0df0b6e 0x1a8c32880750582 0xfc006800f008e) (w 0x1a940958a990052 0xfc351865100ea 0x33410e806300fe 0x1b41cd800f16d2))) (q (q (w 0x4a2014c00d008e 0xaec0b840639d4a 0x11c351865100ea 0x4bc01f800d001e) (w 0x874014806301be 0x11c35285b7019a 0x307a014c07f007e 0x17c7cc9015041e)) (q (w 0xa4179888f1f12 0x1a8c328807500fe 0xfc354800f008e 0x4ec66e400f801a) (w 0x1a94704826b04ca 0xfc006800f078a 0x17840df8cf5001b 0x21ac71b8862801f))))))))) (q (q (q (q (q (q (q (q (w 0xa641888731082 0x6f4006800f13e1 0x6fc4bd400f8fb6 0x8ec2528f30807f) (w 0x11e1e285e10bae 0x1844bd85b30c05 0x56c1e285e1037e 0x17d46a28233073a)) (q (w 0x6f40068bd30d56 0x11c0078501078a 0x209c47a883c80bf 0x3b2030c845107e) (w 0xa446658c99215e 0x139c35585f500de 0x3aec1ce80670276 0x17c34b826b04ca))) (q (q (w 0xf140078501008e 0x2b9c30e405f801a 0xf14031c4751cde 0x19e007863309ce) (w 0xd340338aef1061 0x197c4bd857d0d06 0x17cc27c85e1037a 0x231c02f800d0d56)) (q (w 0x20ba033c00f037e 0xe7409d8e6f1882 0x139c1e280671172 0x3102033c00f008e) (w 0xecc1ee8da11132 0x1f8c4368adb054a 0x21543e188730f3a 0xf14194824d00ce)))) (q (q (q (w 0x17cc29f850109ce 0x11c02f800d0d56 0x3a3c3b84047801e 0x1f5c234874f175a) (w 0x6fc0238841104e 0x17c00686ab0be6 0x16cc56f88c6808f 0x11c66d85dd007e)) (q (w 0xf142f081bf001e 0x16ac1328d14801f 0x1aac44f903912fe 0x3e00683c5001e) (w 0x20c201fc269058d 0x21cc420886b0862 0x3672023c8ef054a 0xc5c65c405f86e6))) (q (q (w 0x32a033c6a912b2 0x1aa43cf88130282 0x1e7c4098ec31d0a 0x2f41848aa080db) (w 0x5941ec83db04a6 0x350c75e407582ce 0x2f61b2876080ff 0x1ad2065c61112a1)) (q (w 0xd3c1a98b431c5e 0x3b60828d74819b 0x41621e84450b35 0x4a610281fb0a8d) (w 0x39c6c2831d1e91 0x202a073c6af11b6 0x1fda095c80d0a3a 0x89c44b412f981a))))) (q (q (q (q (w 0x5c6392857482df 0x8c20bdc5ef17d1 0x3cc46e417d8dc2 0x39e73880e68307) (w 0x17a42e78a431925 0x16420286f68313 0x103c23d84711982 0x1474620845f020a)) (q (w 0x273a0c8c42b1496 0xfe20d2c73d0ea6 0x21a20d5cb5b188e 0x101c3ad41b18b72) (w 0xa8c20341e59042 0x82e1b2894883e7 0x84641784490ef1 0x1e5a10ccf71163d))) (q (q (w 0x20a210fc8690776 0x14bc41c885519ae 0x2b743af42258a6a 0x21b211cc74f0eba) (w 0x219443c887b1ef6 0xd2c10b8ce684a7 0xf7213fc5390692 0x33ec3bf428d92ce)) (q (w 0xb0641a8879108a 0xb1e49184490ef5 0x2372167c00518f9 0x268c63680db01ae) (w 0x345d640d785e6 0xbfe04f80de81b7 0xc065ce81eb1b4d 0x28a2184c8f707b1)))) (q (q (q (w 0xc5e1af83630cd6 0x15bc59d83071c59 0x171431a866f19fe 0x15342e18713062e) (w 0x1e343c187931282 0x1e3a193c63515f2 0x1c6c28f861908de 0xc2c2e28b3b0d7a)) (q (w 0x1e0c3c989410a9a 0x81431a8af90f1a 0x18d444586710cda 0x12f43c743798f3e) (w 0x1e7c1bc8415064e 0x664234873e864f 0x13a427686fe86f3 0x15b42b78a7f0f22))) (q (q (w 0x1e0c3c9868d0f82 0x224c82743c98f1a 0x109c1f6874307f6 0x186428d85ad1482) (w 0x1aa43c8878f08ea 0x2cea1e6c5f70f2a 0x19b41af879109d2 0xf3428984bb134a)) (q (w 0x2b2434887990b6e 0x1a1c3c687830792 0x18d4193837909ce 0x13143c743278f3e) (w 0xc9c05e89a50ec2 0x3df42d743278f3e 0xf26006851486f3 0x1fb21e6c2b10ead)))))) (q (q (q (q (q (w 0x29721f5cce919ca 0x18ec22744078b0a 0x10ac35c89a70e32 0x17cc83c4421885a) (w 0x113e1748c6c886b 0x67c0d18cc10f75 0x115639a864288a7 0x16745cd89df0c2a)) (q (w 0xea456485b9075a 0x11564ef845488b7 0x13d2242c34f13c9 0xb644ad8ded02a2) (w 0xea44ef84550e22 0x115624282010886 0x116c30a87330c01 0x124c1d6859d1736))) (q (q (w 0x80422183a91592 0x105c55443ad8b72 0x18041a98443075a 0xea456484931166) (w 0x1f1c22a85b90402 0x2b2424988591046 0x21bc2dc82010752 0x80640984851026)) (q (w 0x63c0c580871b75 0xe347e1838a875b 0x11561e3889e882f 0x38721e4c5010791) (w 0x13a4620445b90ae 0x70c38c8713168a 0x20843e184030802 0x11dc480448590aa)))) (q (q (q (w 0x12143a1845f08da 0x10ac7fa846108ca 0x215441087c31066 0x292a232c87b10e6) (w 0x4182242c4e908da 0x2d3470c4497832e 0x278407d8832893b 0x1692252c1970eb6)) (q (w 0x129467744a981f6 0x349c7c744a58efa 0x12ae12085f106f2 0x1336150836107b9) (w 0x1f8c3be8e8f1065 0x6340848b4489b3 0x2d3c419809b1766 0x36c43d83b51086))) (q (q (w 0x24741ee83d90eb6 0x215c42a88210f86 0x416227ac4d90fc6 0x632281c4d512a2) (w 0x26c5d990691d3e 0x20843e188431066 0xd7c2b6c7e310aa 0x417a2b7c4f510f2)) (q (w 0x136442b80db152e 0x21543e183db03ca 0xa8c83741e58fc6 0x15bc26a87e303ca) (w 0xfcc83841e589b2 0x7cc33084e70eb6 0x370c43d83031682 0x15bc0f2800d0ada))))) (q (q (q (q (w 0x20843e184f5069a 0x13643f1885710aa 0x13660ba813883cb 0x52c0c580c309c9) (w 0x4c1c182e289eb 0x47c19a8053061e 0x208448f89d9023a 0x4e26287fb0216)) (q (w 0x172a187cc6703c9 0x3e46ff456d888a 0x15d62f68ff68adf 0x1606018802b1129) (w 0xf6c14d8f5319c5 0xe7c1ce833f0742 0x79411f85ed1582 0x242c4f0875a8b07))) (q (q (w 0xce43fd458d83ca 0x71407982cd067e 0x169c71d83968b4f 0xa6c0c780830532) (w 0x79411f80f30b1a 0x3ed21cbca530b06 0x160e1cb871701a6 0x17041ed81f70565)) (q (w 0xefc43d8bc30b72 0x50c373879d078e 0x27840c58097168a 0x9d441087c3031e) (w 0x210c16183a103ca 0x874187886d01e6 0x79463985830466 0x34e1cb871701a6)))) (q (q (q (w 0x20840c78cd10315 0xc6c0568a808567 0xe741198bf516fa 0x21e21cbc5ed0736) (w 0x2f0c1b287fb1826 0xf041e283d91702 0x36c3be83970742 0x79442b89e10eb6)) (q (w 0x62c09d80050006 0xc3c06986ab01e6 0x1fec089877c872f 0x116a2c1c35706ca) (w 0xd543be858d832a 0x160c43c8bbf0ff6 0xf741dd834d0f3a 0x79460f829b07b6))) (q (q (w 0xe5c43d80d30062 0x21ec2dc87068b4f 0x2b41cf45af90da 0xc2d7821d163a) (w 0x62c09d818f000a 0xe5c18780d301e6 0x7942d385ed10e6 0x277c24883fe815b)) (q (w 0x2cfc2c181930f82 0x2b443c8253196a 0x17b42f988730b72 0x34c1cb887b0b4e) (w 0x20843e1830f10da 0x19fa056c1e510aa 0x34e1208bed1386 0xec40f28f950529))))))) (q (q (q (q (q (q (w 0x204443d879d0282 0x25c35d83fe852b 0x8ac4b58ec309e2 0x62c43688730182) (w 0x17c42f683890716 0x215441087c3052a 0x50443d83b103ca 0x21ec6de88110f3a)) (q (w 0x20443ce88df1022 0xa560e28c2a8457 0x2fc21cbc4970791 0x30221d8c233001e) (w 0x270c6738a8103b6 0x7922c1cc110732 0x41b454045a7a0ea 0x160c11f85a70642))) (q (q (w 0x17dc60881e510ae 0x3e415983348b07 0xec42c187fb1c4e 0x23f41d383b3015a) (w 0x36c1cb877d0f3a 0xc3c1ee82b10eb6 0x215c42a87c3001a 0x3b02159c3a103ca)) (q (w 0x2f0c408907b0752 0x3443d885700fe 0x3f021cbc1e51a86 0x247a23bc4770206) (w 0x3c743ad8a850116 0x16dc3058f0f057a 0x90443684650586 0x1aa40f28857043a)))) (q (q (q (w 0x1e7409d800d1066 0x210c0a888110286 0x28740ed87fa88cb 0x2f0c14d841b0526) (w 0xe841e183bf07b6 0x1e744088465073a 0x79409d814302a2 0x119641988430d52)) (q (w 0x204410e83a90715 0xe5c15a8e890836 0x1d6c041877d0ff6 0x63422489d901e6) (w 0x20cc232818b1312 0x1aa40f2800d10f6 0x119618a88ce872f 0x29fc564830d07b1))) (q (q (w 0xe5c187458393be 0xe5c61381e4861f 0x2b3c2c48bc28b4f 0xe5c35545af8d06) (w 0x8ac24b8b288b67 0x7941cb8c748457 0x231c5a3905e8b97 0x42c41945d590ae)) (q (w 0x21ea2f0c75b13c2 0x139c46385d5164e 0x17d60f285ed10ae 0xd5443c84d50ef9) (w 0x1782301c3dd128e 0x17861cb85f50f7a 0x17843be89ed1065 0xe5c2fa850f0976))))) (q (q (q (q (w 0x21ea2f0c5cb10ca 0x231c2fac79d1fba 0x215c2878b4909ce 0x1784439886d072e) (w 0x231c5a385f48c2b 0x21cc436885709ce 0xd5405d45f58bc2 0x1df407c8973031e)) (q (w 0x180c158875b0332 0x185425d85f50a2a 0xe5c42a88210f86 0x21e205dc5e110e6) (w 0x65c22d88330026 0xacc43d89ad0f3a 0x279c3be835507b2 0x4e05d8329072e))) (q (q (w 0xe5c1dd858d0f39 0x23f41d885ae88b7 0x1df422d887b1c06 0x180c1a6835510f2) (w 0xac41ed83dd128e 0xe5c0f280130eb6 0x169c43940138176 0x8ac40840138026)) (q (w 0x14a40f2887b0956 0x4a05dc8730b96 0x26fc3be4013861e 0x8ae42b84bb1376) (w 0x26ec43c820b0ef9 0x172c432885712f6 0x1d41c4420b8976 0x204447e814708ae)))) (q (q (q (w 0x1d63ce801310aa 0x13da159c2b307b1 0x36c3be430f86ca 0x17dc42b836519c6) (w 0xfb42ed897688af 0x6244e0886c88b7 0x1e7427385cb0a52 0x21e227bc8430a02)) (q (w 0xacc1a684570b5e 0x1d400784f710e6 0x139c46385011086 0x1fec1cb88570a1e) (w 0x12a441942b38026 0x215c67080db0efa 0xacc25d85cb10ca 0xacc42b8ae088af))) (q (q (w 0x79422b88730bda 0x21e422d822a89ef 0x21cc2f682b30b96 0x13da22bc1e508ae) (w 0xacc22b8ad30a1a 0x1df2159c39710ae 0xac41b2875b0f7a 0xe5c43c82530326)) (q (w 0x172c43984bb0566 0x25ac16b8ac888af 0x1f0c2c183d30e6a 0xb5e159887b10aa) (w 0x15840568caf1a69 0xb5c59486011022 0xe5c1a6835d06c2 0x21ec2dc80130ff6)))))) (q (q (q (q (q (w 0x1e7216bc6650566 0xb5c1ee89ad092e 0x21b422b84d50efa 0xacc43d88730176) (w 0x2b433d8d0c8177 0xa6c408860d0fca 0x215c1ec83dd0752 0x17b4159887b072e)) (q (w 0x7945ef80130ff6 0x129434a42d78996 0xa6c1e9860b0b6e 0xb5c26a82b310f6) (w 0x145405d81e50bda 0xb947e94457872e 0xd14004815900ee 0xeec05690750f3a))) (q (q (w 0x2ca41ed88110742 0x135416b834d08ae 0x79442b897b0996 0xacc43d80130ff6) (w 0x4e1cb85150176 0x16dc3ce83bb1331 0xfb43be8977032a 0x21ec2e5822b137e)) (q (w 0x2ec2f684bb0566 0x21e40f283970a2a 0xfb42ea40138026 0xa6c43c83db0456) (w 0x4c0f285ed053e 0x13442ea83da80ef 0x17b414f829b00ee 0x21b203bc01303ca)))) (q (q (q (w 0x210c4b580750336 0xfb427f84510baa 0x139c03b88730416 0x172c29481e50026) (w 0x2e4a009c2b310f6 0x12ac43682530b72 0x2ca41ee8811069a 0xacc43d852903ca)) (q (w 0x172c2d388730026 0x65c7ee879c80eb 0xe5c287851709ce 0x1d6c00982b310f6) (w 0x169c43980750562 0x7942d985f110da 0x6cc088897c8027 0xba455740758496))) (q (q (w 0xbea03bcd2b1c3e 0x11cc30f40ad8bde 0x1ca435686f905aa 0x17ec2e68af50e4e) (w 0x15c00d82590406 0x31fc14382810826 0x2ee28e85a10882 0x37a0f2c6351591)) (q (w 0xa8c39e420b8bda 0x39c11e88ec8457 0x92e2808512847b 0x2792129c2b11651) (w 0x3daa14fc3a9157a 0xace0c780970d5a 0x4a16ac51d1fe9 0x18343bd417b82f6))))) (q (q (q (q (w 0x2e5413b838685af 0x89c1d742fb85b2 0xebe0458746872f 0x211222bc08b0eb9) (w 0x12e423a8771098a 0x14f4773445b896e 0x125e5ed801288e7 0xe22252c6310025)) (q (w 0x12d21d5c3ab05a6 0x2c6400944f788d6 0x144e085808c8a1b 0x4a2c6c00d1429) (w 0x305c00945a7917a 0x16ce31580128b5f 0x2dcc49e82b9193d 0x17366ef818e8b97))) (q (q (w 0x2f7404f888310e9 0x20d22eac29b0522 0xa6c2e685e18216 0xb343fe83a107b6) (w 0x17364c8839d073e 0x2c6c0f385d51c75 0x17561ce80050b9a 0x2abc70645f599be)) (q (w 0xb5434488750322 0x216c3e388591046 0x10ac2cd82cd0c36 0x38dc41a46038a3a) (w 0xb342e6801310ce 0x20d230ac86f108a 0x287c041845f0802 0x66c213826f1976)))) (q (q (q (w 0x14a4433861515ae 0x175439682eb0b9a 0x17b443a45d58bea 0x12aa2fac60305aa) (w 0x17c44a28d4f16ba 0x216c43e85f510de 0x25c5bd45f5908a 0x166c12a847b16ca)) (q (w 0x14742158cc10c3e 0x1e7c0ed8d2310de 0x21142fa83c71dc6 0x9d41bf885b1046) (w 0xe745a8804f0a52 0x219c00982cd1582 0x11ee1cf85d50b9a 0x17c450f8bfd1975))) (q (q (w 0x20d22e6c24116a2 0xa4c0f487fd143a 0x11ec2f88cbb04ce 0x20c1208b51073a) (w 0x172c23d45cd8b9a 0x6322e5c2410b9a 0x172e04185cb0276 0x173604f809d0e59)) (q (w 0x292c433849314a9 0x4c2918471086a 0x23542f087fd11ba 0x7c09d814f0d5a) (w 0x3cc22f898907f6 0x278427a846708c6 0x10ac3e388591046 0x172c041886f108a)))))))) (q (q (q (q (w 0x119e5188012886b 0x117c52584b11069 0xf2443e44718856 0x11c422188d509d2) (w 0x53c3cf86ad032e 0x6345bd840f003e 0x2164411818f08be 0x21bc422842b0f8e)) (q (w 0x1d742e680b90eba 0x103e2e58083086a 0x10d640788a307b5 0x110e51f8fef07d5) (w 0x14642738cc90595 0x3af2238cff50a36 0x1a0a2e5c6a91d12 0x1ca2e6c37718de))) (q (q (w 0x14405580e10d7e 0x1a545a0846d04b2 0x2b141ed816702ca 0x2aac5bd83bb09de) (w 0x1460a1818b0206 0x1f476c821d04e5 0x6b40338815082e 0x3a4c2e586ed1e56)) (q (w 0x24406f875f0d72 0x1e047a286ef1312 0x1443e588250ffe 0x20c00b80f30206) (w 0x29d45bd8aab0316 0xfd400686110286 0x172c40240678876 0x1d3c55a80df1d22)))) (q (q (q (w 0x3cc76780830136 0x1aa40c5818d1312 0x1bfc1fe816a80e7 0xacc68184f10e16) (w 0x4fc1dd8185012e 0x2374767407d827a 0x346c03e818f01e6 0x206441c86110276)) (q (w 0x1cc3b8407d8f66 0xd3403e80738892 0x19c42383bb135a 0x19e21d83f5001a) (w 0x23dc3c581250611 0x37c39f8e910b96 0x3cc3c480830ec2 0x63422480a71312))) (q (q (w 0x2ae354818b13b2 0x3860c7818302a9 0x2a9a09ec4150dfd 0x3840c280971bde) (w 0x2ac09d804b029e 0x1e64215848509ea 0x1e343c987910f42 0x10ec1fa80670f06)) (w 0x67801a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,2072799),(7,139100771770541),(9,1982578),(19,126455515504777),(20,8929305124244288307250),(27,59848248285541806252294279),(31,72542080108001297320493192),(35,9298249016216536883247),(36,128108071297046),(37,12483526683),(38,76171514118675878886400139),(40,562999987039469597),(46,247610677356250354299502420008),(47,1121523313090437255),(48,9150639029324297936986),(49,56826413126651923451830359),(51,8966171584744951873623),(52,1071953480082833547),(53,1080943082922696718),(54,1117015315617906808),(55,1080966727188471920),(57,68916999794602552716656666),(58,5030616993865876554747850454548614),(59,73451135912689120964960431),(62,601686011811751174366495481883),(63,68915671624572380950765718),(64,74055672627484380389400746),(70,1491030),(81,11678122127),(82,247614606660330014823837515786),(83,481935193746563098),(85,5111731788181505389841828941103130),(86,1094503917570801798),(89,7583686698),(93,1382802750310584181911351040286974821047517218),(94,702645112874147868),(101,9298280541962477576307),(102,960671695807917995167299452962),(103,131951865233455),(105,9187537022175688433839),(106,139103053611036),(107,133605830910135),(108,136349643341914),(109,139103522988177),(110,116010826260627),(111,1425454),(112,73449143326518500108460046),(115,1139547611231650008),(117,1080943082923057211),(118,391845606865551379),(126,589328374445270574476238848157),(130,7181451341),(135,118477903405421912725274630),(139,66526292402226),(144,1071887501330923535),(145,131953878761584),(146,824191721117523994),(147,8117544776917985763467),(148,56631425966121),(149,8634112156672665083962),(150,6826088035925244453009),(151,8634112154473641828406),(153,12215091247),(158,15052993573043636371522),(162,1515580),(169,1117024661197520943),(174,66497856892333821558685842),(175,16980418780),(176,102266795638811),(181,102158438020456770957393938),(182,65288488220254285113467015),(183,3948067134974747607087),(184,15053083657681976754216),(188,851283145185796182),(189,1058472919313989746),(190,14905446625006609326090),(195,3154329622),(196,1139543212648317149),(200,2332742054721878788405403396096014),(201,76171255940843675956478008),(205,1062978719843836079),(210,999885438602903568),(211,94018043199622),(212,98416089710726),(213,8966176092744169758924),(215,14905419600110310195234),(216,9298194903193631940710),(217,95117554827398),(218,99515601338502),(225,194621209362531),(228,2089335797133173826439968242941962),(229,544992183451983894),(230,3154460710),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(238,12684501039),(242,4612231017211802509372),(247,71939609680754869359984774),(248,100065222516762),(249,450396249775161361),(250,71939572589096243238879400),(254,71939757254709658328088714),(256,74962034730071763123576887),(261,16175194158),(264,128653061865498),(268,70728580684588718048231560),(271,1135033560404377661),(274,1982565),(277,684626311486234648),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(282,70730388533078430749868174),(284,76171476869363772042919952),(286,9335174031210415161560),(291,837765199746654346),(292,1053937981860438154),(293,1139532766012244125),(297,68727060520977),(302,1135039612953878729),(305,1876082),(319,8597025012095827361942),(325,16175054870),(326,131953073455160),(330,71939720181063231424790567),(335,1121515062860415035),(339,17780452848009836217045239751548026898),(352,1117025758696374360),(353,59380809293866),(355,1080966175351767127),(356,9187577560622870315190),(357,134156727894237),(359,8929061901823173116039),(362,4612203994514123972699),(363,8781695110966521233432),(367,11289668611578937106450),(368,11289920813158069854226),(369,282270278373146871828672757766),(371,100617461899411),(379,76171292834334579537576138),(380,837769598330101906),(381,34758831188952601950822447),(382,1089971177462849682),(383,79724190687278),(384,74962256325246109491781767),(391,1139531660124676121),(395,170161290386944797283166628070484412407842),(399,8560325196876272959622),(401,8633895941007986835498),(403,9150287690829002579996),(406,270248417060904986),(414,1121499123834839191),(416,824250001340702771),(419,284756435538809090376894529542),(435,1094477526137757862),(436,614054529363309102598229131288),(444,76171182144862937689858218),(445,8670811980688378765334),(450,2250768515762013560846),(459,2535566149850446600698311792255010),(469,517946396297633818),(470,14351864159359312510993),(471,100065222246415),(472,1139543759182487725),(484,16979853469),(486,1053921485226065969),(490,12684034096),(498,32040297801453765893636102),(501,75264524642111064458494120),(511,1837530777085706306),(515,1121528814340079785),(519,1116995523670302840),(525,122607359049743),(528,1393953121746632990587090987503092396695109638),(532,136347495391254),(536,563013182521303127),(537,12175328519691929477130),(538,1080966175620202544),(543,58830449516621),(545,75264598474125008059433128),(548,5838684185),(550,1071985919098724522),(551,1094498966547374226),(553,15704219683),(554,9335146978823103660189),(555,136349106503695),(556,517970588104056854),(557,9150269670931055558678),(562,8523229028602338467990),(563,842266599142613106),(568,73450213255673232329891931),(569,134702188298408),(571,50033617747987),(572,63227757641747),(573,74961887160650264221007992),(574,12470404365078758055954),(575,12470512451469814947858),(576,12470512453668838203410),(578,563008783401017429),(579,1085498366979604640),(582,112434676557185976996626482),(587,9298276030114432434290),(588,8486524694388450672815),(589,133605831123122),(590,2028404386283632045547957185093638),(591,1121498024323154006),(592,623997044361407791257462669479),(593,481917599077490714),(594,124258908258418),(596,56630755123225),(597,9298240006267967332527),(614,3154452505),(615,1121521666105114777),(619,1121523314298642585),(620,547234786147519752868272906376),(629,76171182144862937690120394),(634,6107512851),(635,116004383023126),(641,623997044361412293755967611033),(646,1062978720179658866),(648,122060555944025),(649,12214263831),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,16040878255),(678,563016481593196636),(679,14315218391733132083217),(681,128106460790951),(683,16617195864489124568339110882378334214),(694,307042076882518938999410982946),(695,274752016621166617),(696,13282160193960348811304),(697,133605830910133),(698,1085463728604979342),(704,1058448728514551943),(705,1012672735236750122826550542370),(709,1117024664621465800),(710,16980467943),(711,8744549410794676297870),(712,1117020816129196200),(713,1117024664621220008),(715,8966176092743833829514),(721,9298212941231439978587),(722,56630755123222),(723,1139547609016713330),(725,1094506113641406611),(727,9298276030114096889970),(729,134155586650226),(740,277331515939561726010775109666),(742,75264413894063489994137742),(748,14315123807345938284561),(753,1080994218401956012),(754,5111781311226268831380319266767016),(755,76171182144862937689981100),(764,517970588104065111),(766,1523798),(777,9335133469124001595504),(784,134156727894228),(786,9187573052623585460403),(787,819718360006320198),(799,2535600816101810032318700660940834),(800,1071952929991475256),(803,13724936103172250435636),(809,544997684231815238),(811,626472622208523650349258973356),(812,1116994974383554617),(813,262473513392659557448776220682),(817,1135043461982617780),(819,1139531660124684344),(834,307042983687451524422865059874),(854,14351864145614343323654),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442301262406305528384630046738),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(864,247616118703174372530829410332),(865,10220333918252827754502),(867,102265051103288),(868,14499591230488700059682),(869,136905372786797),(870,14794739135668052885538),(871,3187043),(872,3186983),(873,8228094636420488282251),(874,3186987),(877,71939646596776408078729384),(878,1121529912375042229),(879,614091710400100373837368385704),(881,3350827),(882,2271877479334687806636249575604240),(884,3186995),(887,1094475326912929942),(889,2515266397298923014271456770277404),(893,3285347),(894,131951865233430),(895,15052993570294320398402),(898,3187027),(899,59380808892431),(900,3318099),(903,1044962122311065775),(906,3285353),(911,1080944184179867760),(918,1116972981198831736),(919,8929061901822569136274),(923,1053941280395296874),(924,74962293218733705410248872),(925,122408203798455938494070850),(929,409875400350056518),(930,1139543212446818480),(946,56523075042764573104979992),(947,1085496717779247249),(962,623996742093050394455605608648),(963,1135039057962598448),(980,819735405792378934),(984,98967590600790),(986,80273610948698),(988,122060287484049),(990,122060555886737),(992,4612231017761558331496),(996,1026919683100868776),(998,1135006073687965820),(1000,134702725243034),(1001,101167352037399),(1002,8855000168563441754199),(1004,1085497268139040913),(1025,1116994972370542650),(1061,1035926881885814886),(1087,623994324130717185556325417147),(1088,6980165667),(1090,6107389974),(1091,842270992692084761),(1092,1094503917638443206),(1093,544999334170386520),(1094,594245071879327059109264850984),(1095,100617260703894),(1096,100617260548153),(1097,614090803816416130059610947782),(1098,1058448728514674830),(1099,463901001410535466),(1101,828762948495417479),(1102,70727916354087589706612764),(1103,1094478076094898346),(1104,7583760431),(1105,1080949679992578107),(1106,1071984270166999257),(1108,6107389966),(1109,481917598943272974),(1110,1094477525801844870),(1111,282280554095039643588122443794),(1112,66524144877606),(1113,68723436617776),(1114,1135043461982617785),(1115,76171182144862937689841803),(1119,9335137999664885547210),(1120,1139513522008596634),(1122,1121528814339956912),(1123,139103523545288),(1124,8781690611216795689130),(1125,8781442908839042203787),(1126,73449143452635238231269527),(1127,1040432131183337622),(1128,9187573042176412975271),(1129,1121496924475826326),(1130,14315123807345938333762),(1134,1094477526070411414),(1137,824241204979908742),(1138,8966176068551893704873),(1139,500184299868763656465291255862),(1140,1139547611231699122),(1141,1094504467595583658),(1143,1135039055814598703),(1145,1040432130981970062),(1147,138550948626493),(1148,8389001245),(1149,1035930179346415677),(1151,8781492448434473517195),(1153,544997684231585830),(1156,9298276039463033012434),(1157,8781492448984833335435),(1158,1035923583082487942),(1159,72846008703889933046300817),(1160,16711983288),(1161,842274297670213779),(1162,596759038434535580626612486320),(1164,8892402597003254226982),(1165,481918149437284378),(1166,3758481425),(1168,1085498364496576681),(1169,131953878499355),(1170,102816753819802),(1171,132506923385005),(1172,50033618018329),(1173,62125561430054),(1174,2170465435547780508135207559380998),(1175,481917598876090382),(1176,1117021357562339383),(1177,563016481592983602),(1178,71939720181062681064751242),(1179,1548344),(1180,136349642858551),(1181,9150639005139001606187),(1183,463901001343385614),(1184,563016481593065532),(1185,1071985919098314891),(1186,1071985919098216587),(1187,8120623152),(1189,1139543212648317098),(1190,9298280542513307295960),(1191,1139543212648267957),(1197,517946946456313882),(1199,132506990731465),(1200,132507124957233),(1201,1099011915781652655),(1202,66498779342142890883367052),(1203,131953073455153),(1204,131951059410991),(1205,563012083009683516),(1206,15089828501748159987722),(1208,999920071676330040),(1210,9335142501614775640217),(1211,9150670558927857172680),(1213,136904500256972),(1214,136351858401432),(1215,1094478076094898330),(1218,8486326530506415587462),(1219,16616688732438838410733783525577801734),(1220,213009),(1221,9298280542513307254996),(1222,16107307098),(1223,1094477526070509718),(1224,1094477526070542490),(1225,132506990739505),(1226,9335137998015148269772),(1227,3689646084756601176098),(1230,14564253830),(1231,133605831188693),(1234,563016481593032760),(1235,247615514018863101733507317766),(1236,309521583517147093152165019677),(1237,1094503917638443208),(1238,8389066781),(1239,563012083009732682),(1240,139104396075177),(1242,6107144209),(1244,16175161566),(1245,125358889861273),(1246,132507123916849),(1248,58830046847005),(1250,3959660566),(1251,60452784991338113027678348),(1252,385050),(1253,1099011914909311159),(1254,1071984270166999240),(1255,125359225020569),(1256,100616656593031),(1258,139102986346675),(1260,5838921754),(1261,8389066805),(1263,15089945614031377539106),(1264,180241),(1266,8389091384),(1267,122059280818321),(1269,130307027828941),(1271,48384350666807),(1273,544992186337779753),(1275,101167352135815),(1276,851278747542053002),(1281,58829979664443),(1283,91816133935174),(1285,8523413698177427456135),(1286,100617193595030),(1288,6936818038314068230282),(1289,56630755123282),(1290,15772475614),(1292,1121523865060974759),(1293,9187550532427432263849),(1294,5838921742),(1295,1058448728514699406),(1296,1121529913650462901),(1297,47832514355250),(1298,50033618018359),(1299,73450729886136926427529384),(1302,1121529911972389045),(1303,3959881757),(1305,9187564045425740382425),(1306,1338782651207984607975840436797446),(1308,8120664089),(1309,119305132736616),(1310,16175128798),(1312,1071986469458690252),(1315,247605539200129040543652315146),(1317,58830046847058),(1318,121503216263250),(1319,9335137998015013953709),(1320,30226503194151745571012633),(1321,1269911),(1323,1450044),(1324,2454431560583041301546289728946210),(1327,824242854582894678),(1330,544999332425162777),(1331,1237018),(1333,5838921745),(1334,1121523315305160857),(1335,1116992773615460380),(1336,3959832605),(1338,50033617985565),(1340,1058470172212674698),(1341,1171482),(1342,9664602202),(1343,15089999657227509891106),(1344,626472622208523650349258932396),(1345,1139544312495554773),(1346,842273747780214938),(1348,5838675985),(1349,2028456387322249135360833805762570),(1350,68726658129949),(1352,517963990832963606),(1353,1135035761441079388),(1354,122060555919505),(1355,1026942771368501393),(1357,1450040),(1358,279804675381685588074122461199),(1359,833266547921461338),(1361,12507189738243388162054),(1362,73448811145479500027363354),(1363,30226503194151745571012630),(1367,8892357563211104788655),(1368,1269782),(1369,8965964399368870273158),(1372,1121523865061089449),(1375,73148646198803254827737138),(1376,8929066404873044705419),(1377,9335174030110903435433),(1378,68725584314397),(1380,563013732679901244),(1393,1135039063197450352),(1394,131951059394602),(1396,108807788399861599707005000),(1397,8780902410904737595407),(1398,517973337956999259),(1401,614091710584585833374241325254),(1402,307042983687456028022492430370),(1404,563013732679901276),(1405,124806583189619),(1406,623996742166823858302160109778),(1407,122106119917489475364913186),(1408,48384350699527),(1409,1135039059170918456),(1410,1378133375638200343),(1412,1040432130579177622),(1413,222108463186019),(1414,36271648864092855810228258),(1415,8892371075658583056529),(1416,1071983720075436198),(1417,48384350273551),(1418,1135043461982617789),(1421,1089975025887764626),(1422,8929066404872709161106),(1424,97318390079534),(1425,1058448728581857422),(1426,517972787127312443),(1428,8389091376),(1429,792719855811936392),(1430,131953609588753),(1431,94011465785358),(1432,100065222729782),(1433,136351656902713),(1434,1058448728716075162),(1435,1094503917571096746),(1438,15089733922307694616582),(1439,8389599285),(1440,8389361717),(1441,14315123789751940145186),(1442,14942272563556993163270),(1443,125359158263965),(1444,1026942775328309405),(1445,1639378441600868396),(1446,3959857177),(1447,14905419600110645796898),(1448,102816485294234),(1449,819754099772031030),(1450,133605831155925),(1451,1040428282691068039),(1454,72846451628415734097707150),(1455,14564352146),(1456,2312442299146564760276648040136722),(1457,6973711533059362496566),(1458,163425616307353245215308726278),(1459,72846451641951824968581295),(1460,1094478076094660755),(1462,8596975459854200217740),(1464,72846377850447738093035690),(1465,1040428282691272873),(1468,131953610326070),(1469,6107144206),(1470,1103514961828012178),(1471,1085498367852011693),(1472,4026982425),(1473,76170997447705630625464474),(1475,8966135548799832473746),(1476,136904768413849),(1478,1040432681274695830),(1479,8781438389294415822982),(1482,517946396499173414),(1484,8523413677836462317741),(1485,68723436568618),(1486,1071983720074961031),(1487,1121523865866567864),(1488,4827792910523117849955081175556268),(1489,1053905541636317274),(1490,1121517817747382456),(1491,8117288054694178029595),(1492,1121528814340243657),(1493,1139547611231699156),(1495,102264245985338),(1497,385046),(1498,463901001410535438),(1499,48384350765111),(1500,4888650042854018146326256756662417),(1501,12215058479),(1502,1080966175620202523),(1503,1121499123901980838),(1504,1085496717980573866),(1506,55012618834602977764950150),(1507,56630687907854),(1509,71939498793112749145948328),(1513,9335169527061367193780),(1514,1094477526070321287),(1515,824256600088977543),(1516,132506990272685),(1519,136905372328105),(1520,8965964399369407094918),(1521,102816283992218),(1522,136351858450599),(1523,1071983720075149446),(1525,1094503917638443174),(1529,14832787602),(1531,71937949244090909535092874),(1532,139104395583661),(1533,1139539913509036205),(1534,8781492448434943377550),(1536,131953878761530),(1537,1058470169796796554),(1539,132506654728361),(1541,1139547611231781052),(1544,9335151511563211866284),(1545,1121499123834757255),(1548,130304208887976),(1549,8781690634856295686279),(1550,8781442908838773792903),(1552,1004399485672153223),(1553,8228076619823022727334),(1554,1085496717980590253),(1555,16175055023),(1556,1067475718978773158),(1557,71939720181063231424790694),(1558,8781704123665549222057),(1559,544997684567400496),(1560,134705611301043),(1561,1085468127255666827),(1562,9150670557825929183400),(1563,1139547611231699154),(1564,1121528814339752105),(1565,923324245609709713),(1567,486447590205251631),(1568,58830046847002),(1570,131957033476281),(1572,1121523315976298665),(1573,74962256293718163119792294),(1574,116562394153159),(1575,56221839824645732097507474),(1576,8892398125847945208020),(1578,517972787932479526),(1580,9150422813659485626426),(1581,1116992773347287094),(1582,139104060145821),(1583,138554169589835),(1584,1121515066753458342),(1586,599232499111769452597506064552),(1587,15772401839),(1588,3691102215),(1590,133605830836370),(1591,1071984816164249742),(1592,579424553153906724231464738985),(1594,15503966383),(1596,8892384588107202551974),(1597,136905573990448),(1599,517972787999858726),(1600,66524144853009),(1602,468430991934283823),(1603,103916131229846),(1604,8670974116327983480970),(1605,15973834981),(1606,75264524574524632911257745),(1607,2028471242300489109506482273075206),(1608,1135033558256771143),(1609,1139543212648317132),(1610,132506990280879),(1611,101167351849095),(1613,74962256325246109491724454),(1616,8781438404139030814862),(1619,14462490573459618586630),(1620,1103480874954039442),(1621,9003105614086855344295),(1622,481918149437112331),(1624,1094475876803190950),(1625,76473745650164369345388712),(1627,9150639029324163661929),(1628,71939498793112199188775054),(1629,1116991675178483832),(1630,1134973634403524694),(1632,58830449500202),(1633,1139543212849340589),(1641,76171477315281164759933111),(1642,623996742166819330510323900585),(1645,9335169527061702738093),(1650,124806650757288),(1651,8412557571359201657000),(1652,1026919682631073959),(1653,138554572406908),(1654,1071952929722081295),(1656,247606446115881703097323814922),(1657,56631627628582),(1659,9150404784419448447030),(1663,544999334170386488),(1664,133605830647955),(1666,8929061902373466005673),(1667,68915671624569631903293594),(1668,109413756493959),(1669,1094477526137757831),(1671,68915671629080378624761991),(1672,1071985915743019023),(1673,4464630029828476837910),(1675,1058468520059568296),(1676,614065412204717569305932611611),(1677,102265050603547),(1678,138550948528252),(1680,100616656707630),(1682,8670987650767372263562),(1684,2028374673607142817089751238328326),(1685,1040432681274720431),(1686,69823878640316744065187990),(1689,134698563764284),(1690,9298280542513306992820),(1691,170161290386944800003175935223805742743586),(1692,517946396499173398),(1693,8375664084311025746090),(1694,1121521114201645228),(1695,1139513522210095258),(1696,810742502202212376),(1697,824254950418882710),(1699,1026919682631098536),(1700,68915745411550324989280394),(1701,10469466139),(1703,8781708649255543365801),(1705,1035891143395270746),(1706,596757225156504616630547234983),(1707,10200997911),(1709,102264782405655),(1710,12215058455),(1711,9150620988537844391975),(1712,1085495069049110694),(1713,2028471242602572963435951522136070),(1714,139103120851101),(1715,4966629423),(1716,56630687907887),(1717,47832514355238),(1718,136123914136696357036982884273683326713862),(1721,7583793199),(1723,76171182131347190803980458),(1724,138554573168781),(1725,134702725259445),(1726,3221610534),(1727,1237039),(1728,14942159963120948363279),(1729,3154296849),(1730,16711983320),(1731,1080965627274182828),(1732,76473450493254742537158836),(1733,1099011913835569335),(1734,100065759412247),(1735,68915671624570731549229206),(1736,79170608947226),(1738,623988277582909994478114914452),(1739,2434178864865948503441732438204450),(1741,138550948364335),(1742,1040432681274515591),(1743,1116994972370288697),(1745,846779546430816403),(1746,10847144907794660253719),(1748,9298001285247925452954),(1749,842259452384034902),(1750,37783396483986936012668976),(1752,1058442681200550027),(1753,8781708649254805168267),(1754,1040455773703159951),(1755,8781474434586323828871),(1757,14351864159359312551942),(1758,11879292987),(1760,1085496717779509424),(1761,136905573728409),(1762,9187573052624927580329),(1763,1237006),(1764,72846562340434514563203248),(1765,73450914551757487067209866),(1766,563012083009732650),(1767,5838921775),(1768,581901339926824181354634535080),(1769,14496825437),(1771,1058470172212961421),(1773,1071953480082866215),(1774,792729753094307879),(1776,12483526670),(1777,8781708649255476093074),(1778,7301964596777753263759890567290920),(1779,3221610538),(1780,68723436568602),(1781,14351864157160289263626),(1784,68727060521007),(1785,16175054894),(1787,1026941675011047577),(1788,7583793169),(1789,1071953480081956893),(1790,12483526703),(1793,139103120367769),(1794,120960775856281),(1795,10884029392041627942946),(1796,130304678666394),(1797,1071985917487882413),(1800,8892384588107135426726),(1801,108807751488354105707266086),(1802,9866182799),(1803,8892109854235006476430),(1805,481918149437308975),(1806,1121521666440298653),(1808,8781690634856765448326),(1809,4612203994514123972650),(1810,168799994745461830155495944966730982686754),(1812,13724936101522781741108),(1813,75264229273503114548084790),(1816,950361788171845811),(1817,623997044361407791257462661287),(1818,819740900195745819),(1819,4243233078744281964594),(1820,7383104138712821802452667733532716),(1821,1548336),(1822,282270278373169389826809610246),(1823,1103448436743397464),(1824,1117024661197946937),(1825,9335174029561348661427),(1827,1139544311555612853),(1829,128104312660038),(1831,139104396075057),(1832,1382798666589732142444542366306068702817484834),(1833,1139547611097522349),(1834,9335174029561348718773),(1837,123314861323729655803740198),(1838,19940691821695221934719340174572306466),(1839,1071953479478657070),(1840,103916131229862),(1841,57181517660233),(1842,6107389999),(1843,130845172359183),(1844,247607957051781782249547120655),(1846,1425430),(1847,517964540790104090),(1848,1139547611231649965),(1849,7416383835288028430476),(1852,8781492447334156582958),(1853,623993719556910712976598843534),(1855,1049439880529387670),(1856,563013181447528477),(1857,1121523314097250473),(1858,1425423),(1859,8781708621217057087630),(1860,8781492448434943303822),(1861,1085496717980688557),(1862,1515697),(1863,5838856217),(1864,8781474434036165386382),(1865,8228072111824878878862),(1867,8412526040113757782171),(1868,1080943082922696719),(1869,522480784801194034),(1870,68727597391927),(1872,3154403342),(1873,71335294353921087464898728),(1876,1116992772810154000),(1877,828762946549137542),(1879,1135039057962598461),(1880,1116961433104900151),(1881,131951865233435),(1886,68915671624570731414888598),(1887,136904768684089),(1889,3959660558),(1890,73148793777319922036564137),(1891,68725584125999),(1892,100615380738087),(1893,824241198402494478),(1894,1121528813870317752),(1895,12214550551),(1898,50583642415130),(1899,11207565354),(1902,10470252679),(1903,1135039057962139695),(1904,8670987650767372263578),(1906,8966176069101917806726),(1908,12483518599),(1910,1058442131310518411),(1911,1121528812863299737),(1913,1004398935513636999),(1914,69823878640316193571020950),(1916,66528037232687),(1917,8966135534505979953305),(1918,1121529912375025817),(1919,56631426211878),(1920,16616688715104353277841031299877453839),(1922,9150404814659709632569),(1923,1035930174715650106),(1925,1080962878159519856),(1927,132506990665897),(1928,71335294344913888814252206),(1930,1139547611097522381),(1933,614091710584585833374241366214),(1934,1026919682966642856),(1936,4243233079294842822703),(1938,6107291677),(1939,75264598415575463050444968),(1940,74962256289192566078259256),(1941,1094500065857601704),(1942,8781708649256550039720),(1944,8929287110393790283914),(1945,1135009369000992782),(1946,828762948696744074),(1947,8375646064413279936594),(1949,98967590600794),(1950,1080990361923018823),(1952,4969735103338358236095075157491864),(1955,465519862336850895076083253388),(1957,626472622208528154501192302766),(1958,824258249356419210),(1959,138550948364302),(1960,138550948364315),(1962,9298212957725321977899),(1963,1269807),(1964,8781708649256550097035),(1965,1035927976699158551),(1966,1103514962096447634),(1967,75264598460616408066244776),(1969,5111783787408652625982233968566452),(1970,10469466134),(1971,1035927975759634514),(1972,132506654941360),(1973,14315236406133789261858),(1974,76171477310785259364548664),(1975,262473513392673069347169959946),(1976,1053939631262097546),(1978,2150183024130998385228195511517224),(1979,1135009370880311383),(1980,1035891142120103958),(1983,71939609689777461643280552),(1984,8781690635956075724968),(1986,1080995317913796655),(1987,1035913683047768091),(1988,73450877464594764998754476),(1989,842273747645841542),(1990,74962256293718160435437736),(1992,1035911485299933273),(1993,127005874855996),(1994,94012271190042),(1995,15772401710),(1997,6107389969),(1998,757657087291571744494617780242),(1999,1135009371148746766),(2002,8892335047412259610793),(2003,136905573720217),(2004,129205166080046),(2006,6494033124652764766344),(2007,76171477315288311585497263),(2008,73450729886136376067539078),(2009,623996742166607659126263726214),(2011,517972787932651562),(2013,56825306493165181198278796),(2014,76471457997153916479946886),(2018,1117021362663014448),(2019,58829979566127),(2021,1085468127255675049),(2022,132506923163821),(2023,76171477315281164759916679),(2026,594263813476572414138286964872),(2031,9187564047074940698841),(2032,563012083009536042),(2035,9664159766),(2036,50583642456123),(2037,10134618171),(2038,50031738937369),(2040,1515568),(2042,563012083009732699),(2045,50031738871830),(2046,136351656902704),(2049,819723859779076125),(2050,9150404801464227528795),(2051,83568923975735),(2052,3691372569),(2054,56628540203050),(2055,73450656103665879947215002),(2057,71937986142083755489321094),(2058,8965964399369407144070),(2059,117270416639030958464819234),(2060,1022419930287661190),(2061,68916999808165584643080214),(2063,75263602025646816876462216),(2064,8412557569709195894923),(2065,842269349062525062),(2069,8855473083357954695207),(2071,102264245534735),(2077,1425559),(2079,1121530463808905385),(2081,1139547611231822045),(2084,8486313016408595423303),(2085,1121530462600626337),(2089,73450914551760239067619503),(2090,71333523232276441975726225),(2091,9187523502580377649304),(2093,8929264559408224190609),(2094,1121523313090617513),(2097,8929061901823307538601),(2100,3689646078708750237710),(2101,136905372786864),(2104,1026941675010990225),(2105,851275448067432584),(2106,6899911046515867697290),(2107,1121496924475957398),(2111,517963990765748250),(2113,9150638968851158327395),(2116,14832722058),(2117,8855274888140710928435),(2118,14315231909132372639788),(2119,101167352037423),(2121,1139547061408899277),(2122,1139532766012219537),(2123,517946396431925270),(2124,9187564047074940698824),(2126,12483526678),(2131,1744969739),(2134,94015425626203),(2137,9187523493234663153830),(2138,6494042131851751071879),(2140,4624852433917070591697606646284424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2553309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc41b8a8d104d 0x19e00680670f1e 0x13bc0a18ed500a1 0x20bc41f8871027f) (w 0x41c43af41558f32 0x11244c484e70f02 0x50c4e0885f106e 0x20ec0394165951a)) (q (w 0x16fc34a4073904e 0xd34039807d09e6 0x209c42383bb135a 0x2a9a03ec00d02ca) (w 0xee4116413d827a 0x13b42df8f6b0586 0x1aec35686e1027a 0x61404d8097168a))) (q (q (w 0x12c0a5814f01c2 0x2ac242813b02a2 0x1e543c787910f42 0x1f43c1878d0f26) (w 0x19e006806702aa 0xa5c78e836d1961 0x37c82e81e911e6 0x1f635480830136)) (q (w 0x17f404682f31549 0xeec0a184ef027e 0x4f650383668157 0x1ce1ec834d00e5) (w 0x36a40dc8925144d 0x5564c882f30482 0x1cc09d8d1b2006 0x19c1dd80ab108a)))) (q (q (q (w 0x29bc7d440ab801a 0x12c07081550136 0x1e3c00680670276 0x3a1c79540e18f22) (w 0x1cfc06f8d430dde 0x20c04d87890ec2 0x2764224898901e6 0x1e3c070818b031a)) (q (w 0x1aa40338c8b0156 0x3a1c74884728157 0x1cfc7d388d301be 0x26243b080830136) (w 0x62c07980fb031a 0xbcc2fe40e18f1e 0x13bc1dd813f154a 0x1aa407083bb00e6))) (q (q (w 0x62a039c0ab00ce 0x2e0c73640e19d9e 0x3bf46d48c311dc2 0xd3480384d51b86) (w 0x4ec68d83d9001a 0x4fc3f78ecf01c2 0x2ac04680670776 0x20c73d80de8157)) (q (w 0x63c5d9813b0096 0x2ac3c4810b0316 0x234033800d0d52 0x211c53a87fe8157) (w 0x23400680ab0f42 0x4ec0aa804a8157 0x3860558067001a 0x19c1208937113d))))) (q (q (q (q (w 0x2f8209fc34d0156 0xd3409f8fb1126e 0x35c76e851b027a 0x3244434806702aa) (w 0x2ac0708073106e 0x4941ec413d801a 0x4f447b8815024b 0x384055800d00e6)) (q (w 0x3cac1748a0a80e7 0x2e640568db518de 0x272406f81e90e1e 0x1aa464580d70096) (w 0x2ae03380730a4a 0xc041f986051481 0x2e1c5f586250906 0x1460d81eb18da))) (q (q (w 0x2f12070c5250d52 0x25144498a410c0a 0x6d41f783f30486 0x1b7c18d82ef0c42) (w 0x77c29286a91916 0x35da09ec0ad0aa6 0x15dc239813f846e 0x77c292813d0592)) (q (w 0x30646bb4155815a 0x2904310831b16ce 0x5544d583ed07de 0x2b40ef85250d52) (w 0x18341f685e682ab 0x1494354800d1356 0x322c78d85e682cb 0x30d20b3c5250d52)))) (q (q (q (w 0x154c0b3857918a2 0x372c1448f2702ca 0x126c63680090b2e 0x38405681df02aa) (w 0x3402589c901be 0x2b629286a91916 0x15cc745857b1e55 0x4cc06f40e18a4a)) (q (w 0x2b43548c8b20a6 0x1ce03380730156 0x3a8a055c6a911fd 0x1e40ba8d79203e) (w 0x345a38043016e 0x2b626a85191b0a 0x2b44938c8d1e55 0x2b626a8efd1b0a))) (q (q (w 0x1aa415c82b51971 0x59635488c882ab 0x8ec04083c300e5 0x1de454487568103) (w 0x6b63548f808307 0x1f3479d84310e6d 0x21da0dac00d1a2e 0x572116c86b0faa)) (q (w 0x172211bc3cf01de 0x6fc0da423b84b2 0x4a139c1c10376 0x12f44d342b388e2) (w 0xc2665b886a8603 0xf3e2fe80d70119 0x105e23a86350c31 0x1a3a236c1511bd1)))))) (q (q (q (q (q (w 0x1392238c4ed0b86 0x11da216c14f085a 0x194c40544778296 0xefc67244f1901e) (w 0xb641a78f748aa7 0xdbc7d2457b83fe 0x172e47580128b2f 0x4a2eac5251441)) (q (w 0xbb400942e985d2 0xbbe177801285db 0x4a2f0c64d0025 0x18b400945e78c52) (w 0x149629280128beb 0x148a301c8ad0025 0x188c00945238c22 0xbf630882fc8c2b))) (q (q (w 0x4a311c6490025 0x192c00942f385e6 0xbd617a80128c53 0x14a2315c8d10025) (w 0x18444c545298c22 0x18be48480128c5b 0x4a318c98f0025 0x2a0c0094643945a)) (q (w 0x192657e80128c8b 0x4a325c8890025 0x126c009464d933e 0x188631080128937) (w 0x4a327c6dd0025 0x2d54009465195e6 0x1976308872e8cab 0x4a164c2c90025)))) (q (q (q (w 0x184456042f785ee 0x1986308894c8cbf 0x4a250c6110941 0x23a4009468996d2) (w 0x1a3e4b180128d1b 0x4a34accd30025 0x184466d46999356 0x1a7668580128d37)) (q (w 0x4a34fc9cb0025 0xd9c00946af913e 0x1afe66a801286cf 0x2f4a362cc0b0025) (w 0x184454046dd8c22 0x1b9e6c580128dbf 0x4a37acb870025 0x31b400946f79c8e))) (q (q (w 0x1c363088e328df3 0x4a388cb370025 0x3bec00947139b8a 0x1c863088f6c8e2f) (w 0x3d8a0c9c6110325 0x184463247278c22 0x1cbe3088f308e53 0x3412399ccab0025)) (q (w 0x3ebc009474b8c22 0x1d6e3088f4a8ea7 0x4a3b6cfcf0025 0x1844762477d9f66) (w 0x1e4668080128f1b 0x4a3cacab30025 0x403c009479da02a 0x1e963088b1a8f47))))) (q (q (q (q (w 0x424a312c6250025 0x264400947ad8c22 0x1f1630890628f87 0x4a3eacf2b0025) (w 0x2eac00947db9dca 0x1f8e79380128fbf 0x4a3f2cc370025 0x184482d47e7a086)) (q (w 0x1fee3088b7c8fdb 0x4a2b9c5730025 0x23340094811a0a6 0x207e5f58012903b) (w 0x4a410c97f0025 0x184469a42cb8596 0x20ce46e8012904b 0x2c72421cbe10025))) (q (q (w 0x18444ba48558c22 0x16ae2d5801290af 0xa2432cbd50025 0x39c400940298c22) (w 0x21ce6e5801290db 0x4a43cca210025 0x1844023487b9f12 0x220e4728012808f)) (q (w 0x4a444cf5f0025 0x113c009445588aa 0x6ae0d58012889f 0x892449c611157d) (w 0x184416042258c22 0xb3e30882ce8583 0x4a281c6110a05 0x18447ae40e781ce)))) (q (q (q (w 0x35e06b80129133 0x4a1d8c6110761 0x8f4009407780ee 0x18463088656847b) (w 0x4a221c4430025 0x1bbc00946579dfa 0x1f603e80128ddf 0x4a033c0670025)) (q (w 0x59c009413d827a 0x386070801282cf 0x4a039c0730025 0x20400940ad815a) (w 0xf3e1e780128103 0xd0a009c5d50025 0x6f40dc832108e6 0x1756451880e8643))) (q (q (w 0x227e34490230739 0x19ba453c4ef1881 0xad400548ad8c6a 0x14742ce48b98572) (w 0xb0c6a9859c9177 0x230e2b18c7e917b 0x32ca464cb0d0c01 0xb6425148cd8372)) (q (w 0x1d1c3d68b2c8947 0x1fcc26a89bb01b6 0x23425d8a911aba 0x13546ae48d18fde) (w 0x236654887ee91af 0x235c46dc08d0976 0x16dc30787f891af 0x23e4348829b0bf6))))))) (q (q (q (q (q (q (w 0x19b43c485610776 0x1ffc46b87fd19ee 0x147a468c4bb11a2 0x1b3c3568dbb195a) (w 0x1ad42e28ae891af 0xea434888d70e3a 0x2ba41dc81e491af 0x1bec38a86cd0a3e)) (q (w 0x150446b82df0dd6 0x12c420989330c32 0x8143f587a70fe2 0x26941af86350cda) (w 0x12c608181090976 0x25022a0c6270119 0x11bc37f86c114fe 0x104c2588a91096a))) (q (q (w 0x26ec046843b0a82 0x1fcc3f587a70fe2 0x19b410288d102c6 0x2ccc25d89a50c6a) (w 0x81625d8665134a 0x13540468d5d11b1 0x81625d82050ffa 0x347018d5d11b5)) (q (w 0x81646882050ffe 0x1462237c34d1349 0x26ea258c9bb09b2 0x5d428c44d99876) (w 0x2d1c03d8df682eb 0x83c25840438086 0x10405780b500f6 0x26ec0ba8130815f)))) (q (q (q (w 0x135432b413180f6 0x12c616685f482eb 0x2922a0c46b0bcd 0x1314224814f1666) (w 0x1e9c3f8811901f6 0x1e52052c7fd0fd6 0xe8414d87e9216a 0x4661ec83dd13ca)) (q (w 0x39402084d90271 0x404c3ca87a916c6 0x65c3f9890b216a 0x27c85c40418d52) (w 0x2d4c5b187950072 0x1fcc02082b9056a 0x93c1c54041832e 0xea42368151115e))) (q (q (w 0xd8c02087e91652 0x1fc459f8119069a 0x2943b484770ffa 0x1fbc046800d0ffe) (w 0x2d3c8344041832e 0x53c08486b9167e 0x1f3c04d89c91766 0x1e9c3f884770082)) (q (w 0x1ffc3f7808d0fd6 0x2312020c7fd001a 0x4b45a94119857a 0x5dc3ca413994da) (w 0x11438980b7185a 0x1aa45ab813920ae 0x1fcc0cb8519168e 0x10433e85e10d06))))) (q (q (q (q (w 0x11460e831e89b3 0x136415987f71ba2 0x343ff867d0bc2 0x2d1c08c87f90fde) (w 0x1043f981970a32 0x1e543f440458d52 0x20c04f81771152 0x11421180b5016e)) (q (w 0x65c28c8b470fde 0x178463d40458fe6 0xa6c15c82b516a6 0x1fda022c041008a) (w 0x1fe4009851b1fea 0xad415e8b530fc6 0x4663f787f30572 0x271c5ab899d1d05))) (q (q (w 0x1ec2d287f50232 0x13444bd84cb1aba 0x1fcc02284bb09aa 0x343ff808d032e) (w 0x13545dd40458082 0x4e4747876880f7 0x15f433e86830bc2 0x1ec28c8b47011a)) (q (w 0x1fcc0cb80450f9e 0x109c05641198082 0x63c6b387f71aba 0x4643fa84010566) (w 0x14645a388c50ff2 0x1aa40cb87f300f6 0x343ff87ef011a 0x1143e7809b0082)))) (q (q (q (w 0x2b63f890688083 0x10414d87eb0f4e 0x10602287cf0136 0x32c2be852910fd) (w 0xe8403140458cc2 0x1143fe8cf71282 0x137c7f484270fd2 0x1fdc2738b4709fe)) (q (w 0x81421884750a32 0x1ffc3f7808d0082 0x65c3f986a9001a 0x11605287688083) (w 0x232052cd5d1109 0x2a5c70e87ef008a 0x1063f98041032e 0x1d1c0458d5d031d))) (q (q (w 0x1d1a08cc041008b 0x11209ccb2d0082 0x137a022c041032a 0x17e408487fd0602) (w 0x234065847708ea 0x2d1c0c7840d0fde 0x14641d784e70a02 0x1fd409c8041008a)) (q (w 0x8143f987a70fe2 0x1ff428f841682ef 0x25b40ca85030e36 0x1ffc0468d5d0862) (w 0x1fcc3f587a7001a 0x53c4f081770a7e 0x1fbc02087471312 0x5dc4e78d5c82ef)))))) (q (q (q (q (q (w 0x1043a383af13c2 0xeba09cc1390fe6 0x1fbc3f488a90082 0xace0068e0282ef) (w 0x1e8c1ce82690491 0x3845b1812702fe 0x25dc30586071e1e 0x146409c81770fe6)) (q (w 0x12142ec41278d52 0x1fe409385d10fee 0x53c35685151662 0x7c405f81090276) (w 0xebc15987ff031e 0x134c4dd808d0876 0x1e9c3f8851909aa 0x1fbc02087470fd6))) (q (q (w 0x11ac31741278fe6 0x1fdc12e8a4b0a4e 0x155c25e86fe84d3 0x2fc084814f0d76) (w 0x10040c781f108c6 0x18346aa881e8603 0x1fd42bc88110a4a 0x1fc43fe82690602)) (q (w 0x139c3a387eb0f4e 0x1aa43f987ef081a 0x2d4a134c08d075e 0x3bbc4628ba904d6) (w 0x273c35482690cae 0x140409c81770082 0x49c5a384d309f6 0x1043a38b2d0fe6)))) (q (q (q (w 0x12ac36d40418232 0x10602280408233 0x1160de83c50db9 0x1a9a093ccc30d35) (w 0x177462e40d581aa 0x321404642698796 0x9ae19487d90ac2 0x1232180c3a712b5)) (q (w 0x1af439887251bca 0xc7e1a783530d9a 0x37c66082790321 0x1a9430584e70bda) (w 0x2a6c1ee83d90742 0x1eac4068805063e 0x1a1c2fb88071002 0x39721e5c5dd049a))) (q (q (w 0x12160e784638542 0x6dc2f6823303e9 0x73c679848489a3 0xf7454d84d101be) (w 0x121612683290bee 0x121418f832b19e5 0x18cc30d81a105a2 0x17dc1e583c50d42)) (q (w 0x6862ee824d0d0e 0x232195ca4f1925 0x1a84273863300c6 0x4ac41f83c50d4a) (w 0x177419481a10a3a 0x18e294832b0cca 0x1a6c0228659126d 0x270441e40458bba))))) (q (q (q (q (w 0x1e5c1e286a509ce 0xcac031880b10c2 0x9a42ee8329008a 0xc043cb40458a52) (w 0x2e8c18f40639f0e 0x67c10e88391296 0x256c1c38357028e 0x1a1c2fb83a7145e)) (q (w 0x18c16c8529049a 0x1e620a3c269008a 0xcac44e41a18a3a 0xc062ee86a10c66) (w 0x252c1ab81a1063d 0xc041d0826107b2 0x18c0a387830f26 0x17dc294804505b2))) (q (q (w 0x116134824d0d0e 0x1142f58e53024d 0x18e1ab83d8808b 0x3aa2093c7e710d9) (w 0xca449c80db03e6 0x1f1c411885907b2 0x6fc5fc80df00c6 0x1d72093c045024e)) (q (w 0x51e433826b123a 0x19bc2b08a9b0c1d 0x2fe406f8633028e 0x1a9435088c712be) (w 0x49c1d086c5037e 0xa120a3c0450bba 0xca41ab83d31abe 0x24e406d8ea90112)))) (q (q (q (w 0x257c5fc80df028e 0x1b140df8329118e 0x49c1d086a5008a 0x369419940458bba) (w 0xafc7d64089866a 0x34606884a4824f 0x32e20a3c6330961 0x14e44e641a198de)) (q (w 0x18d4532426187e2 0x34e069852284d3 0x2e3c5f382430a45 0x98629b826084d7) (w 0xa5c12085231b69 0x3b2a180c6a90526 0x2b0c82b432b81e6 0xdb469e8f7e878b))) (q (q (w 0x32a130c26106e2 0x18b2065d0991fbe 0x39ba1e5c3ef0afa 0x1ffc3f7878909de) (w 0x12c6548883a890b 0x66c4278a4d02bd 0x217a268c53b0a6e 0xe841d483a701aa)) (q (w 0x35629d853d07e2 0x214c29d85391325 0x12c434f43f1854a 0x3ec1ec80d51012) (w 0x1dd425d834d0f62 0x14dc7d38d851222 0x7040df81bb0a7a 0x1f3428e84168963)))))))) (q (q (q (q (q (q (q (w 0x7040cd84d1109e 0x11d429d81bf0376 0x66e29b853d0d3e 0x14dc29e85f90d3d) (w 0x6ec0df884b0f62 0x2cbc39744d18382 0x14ec1fa804f011e 0x379c12a823087eb)) (q (w 0x111437f86e307ea 0x213c4dc8853185e 0x1a7c1bf881b0a5a 0x1a821fac5370a7a) (w 0x186442f866907aa 0x13041fa851d082e 0x37c1f884d1097a 0x1a7c13984750336))) (q (q (w 0x20ec29d853d0a6e 0x1ec442584b110b6 0x66e0dd81c1037e 0xfc41eb834d0e51) (w 0x6ec40480d504ea 0x17c42d842738382 0x105c0af885e87ab 0x37c1ea884f0a3a)) (q (w 0x139c83f842704e6 0x14ec1c58e6f043a 0x20240a880d51096 0x6ec0e081bf0f62) (w 0x216c41d819b04c6 0x3f1c42740d58962 0x15642ad85ef07f6 0x14dc04d8285038a)))) (q (q (q (w 0x1c3c06f83f10a72 0x20ec29c853701aa 0xd344888f0481ab 0x57e0df81bb0382) (w 0x1fcc0af8d6b1055 0x156c824415f81aa 0x70423a84b907f6 0x14e40df81bb0a6e)) (q (w 0x14f429b8621038a 0x1ec4085883b07ee 0x1fcc0dd81c1037e 0x27ba06ac15f01aa) (w 0x35406d415f8976 0x66e450880e81b7 0x2d220ddc34d0685 0x17442f241bf81aa))) (q (q (w 0x70630585df0c16 0x231a131c0d507f1 0x3544bd427381aa 0xfc606a89ba87ab) (w 0x2a1fac0d50c91 0x354003400b81aa 0xfde06a8994800f 0x28ca1fcc0d5099d)) (q (w 0x354328444581aa 0x133e06a87c88963 0x339a268c0d51795 0x35468344d981aa) (w 0x14b606a8d0e8a07 0x34b229bc0d51a91 0x35470e453981aa 0x14f606a8a968a77))))) (q (q (q (q (w 0x3a5a2abc0d51d79 0x3546a3455981aa 0x15e606a8ef48ab7 0x40822d8c0d50f45) (w 0x3545a345d181aa 0x177606a8b5c8bb3 0x32e22f0c0d51b1d 0x3543ea45eb81aa)) (q (w 0x181e06a90708beb 0x273a07ec0d501f9 0x354408462781aa 0x18be06a8f1c8c5b) (w 0x33a2324c0d51741 0x35442b465181aa 0x1fe06a807e8caf 0x406a330c0d51771))) (q (q (w 0x3545cf469b81aa 0x1a8606a8aae8d3f 0x6aa360c0d51b11 0x3541f541ab81aa) (w 0x8f606a823c87d7 0x382362c0d51229 0x3540d640e181aa 0x55606a8154835b)) (q (w 0x1da03ec0d500f9 0x354221407781aa 0x1b8e06a88b88887 0x2ba021c0d50085) (w 0x35409840af81aa 0x35606a81a08263 0x12020d0c9210bc9 0x12e424480c71546)))) (q (q (q (w 0x14c04b84010b4a 0x4152240c18f0316 0x124c6cb46fb856a 0x2b244b583d907b6) (w 0x12d423585a68e1f 0x169e07f8335059a 0x6f41b6852d177d 0x1c4e19783dc8a5b)) (q (w 0x2e0422483831445 0x15ec594471586aa 0x1d0a394c3a913ca 0xf7e1f183e107be) (w 0x205a1f0c2bb052d 0x34ec34a43df87be 0xf7e1ef881887c7 0x25c2397c3a11471))) (q (q (w 0x33b40c747318ac6 0xa94765477587ba 0x14b4609855a8f2b 0x11cc04082f88f47) (w 0x3840fe42f98636 0xfbc1f984b1086e 0x1aac37c82f90c42 0x192c10685250bde)) (q (w 0x140bd81eb03da 0xbe437c41eb8006 0x19d4131844b0a1e 0xb242be88890c52) (w 0x83429285ef03d6 0x5ec0f680050c96 0x149463a81ee83d7 0x4f2164c1eb0bde)))))) (q (q (q (q (q (w 0x149437a86f90c4a 0x126c6e48166827b 0x345c14482ef0026 0x4f4004887314f2) (w 0x7bc164800d0c5a 0x192c10685250bde 0x602009c1eb02f6 0x3c4417a879101a2)) (q (w 0x42242d481a71bae 0x35c0fe8a79086e 0x120c5f9896481a3 0x6040ca8ca8827b) (w 0x15f4331416782fe 0x179c0b3864d0bb2 0x1c45e08379027a 0x113c796865100ca))) (q (q (w 0x1cc06880091286 0x83429285ef001a 0x4c0f481eb0c96 0xfd2009ca1502f6) (w 0xcec239869f0bae 0x98c58885cb03c6 0x19629285ef089a 0x1c600686970a1d)) (q (w 0xfd450d84430231 0x120c03286f500e2 0x10dc31080090df2 0x1c442e58263083a) (w 0x14942f7844d0356 0xc20440658026 0x17bc2268711086e 0x149403283ef0026)))) (q (q (q (w 0xfd433a869880cb 0x4c2928c4d0bce 0x19dc62740718b1a 0x129400280350066) (w 0x313420486990102 0x286c28785f50c42 0x4c29285ef10f2 0x31341fa407180e2)) (q (w 0x14341f6807180e2 0x4c29285ef1482 0xfcc52040818b1a 0x20629285ef0102) (w 0x1814070829703f9 0x1a640018b9d006a 0xfbc00985ef0812 0x16a42c683f305ee))) (q (q (w 0xd629280650102 0x4c131845100e1 0x1c601a80810b1a 0x1be406b8009048d) (w 0x81c14484730db6 0x107417b860d0c42 0x14942f783ed1622 0x9942d4858d0026)) (q (w 0x1c401a80650102 0x2440a7818c8027 0x106c5a88154806b 0xefc6d140658106) (w 0x17cc0ef83e080e3 0x3462a985b08103 0x3864e382670589 0x3c40778169026d))))) (q (q (q (q (w 0x466609800681e3 0x37c31880f3030d 0x46400383e303c2 0x299c471413d8d3a) (w 0x4f40ac81570276 0x1abc22a83bf0786 0x3fc41a4413d8276 0x79c148829b02cf)) (q (w 0x634041809b01be 0x5ee15883dc82d3 0x17aa0c0c06f101d 0x90450f8bfd16a2) (w 0x28743f741ab8be2 0x84c6378c230106 0x6dc35486830c56 0x39fc5c441eb904e))) (q (q (w 0x3a3c0798ecf0ee2 0x20f20f7c8271766 0x12dc2d283fb1d06 0x12ec26a877101f6) (w 0x209c0f780df03d6 0x22843ba80de83d7 0xd341b882091d9e 0x38f20f5c6a903d6)) (q (w 0x287419c8d6b00a6 0x101a0fec3df13b2 0x91e2c286a9088a 0x40fc203867903dd) (w 0x1aa40f588410fae 0x7ae0f5884117be 0x1a0c28c85890bb1 0x7be1bb807309aa)))) (q (q (q (w 0x7ba162ca19052d 0x35720f7c073032a 0x124164c0f30692 0xbbe0db862b0d06) (w 0x100445087750fb9 0x129423584b91e7a 0x35740208335059a 0x1cc1a683710412)) (q (w 0x63a17bc6a90a4e 0x35c11b42f99626 0x3cc6ae888f05ea 0x1cc00681b70372) (w 0x142c28382f9046f 0xbdc17784bb0caa 0xbde0f78527079e 0x1de44268a51105d))) (q (q (w 0x20dc52887808637 0x3a3c3f0437790ba 0x26bc5b988310ef6 0x10ac660821d06ee) (w 0x157218dc4530636 0x1aa41b881e32166 0x146c18d43778afe 0x1a7c25d88a50876)) (q (w 0x1aa40068c3905de 0x30ac06f42ef8afe 0x8245d9869b0637 0xbdc1bb8d5d05de) (w 0x7bc0f581b70372 0x102177c6a91872 0x2341fd807313de 0x1aa417b83770aba))))))) (q (q (q (q (q (q (w 0x84c34184bb040e 0x39b217bc2ef041e 0x83c16482f70576 0xbbe0f782ef040e) (w 0xe8409d8f410ed5 0xf6c594818b06aa 0x10425b8c9107ba 0x378c6ca42f7801a)) (q (w 0xbd419e8c3101de 0x6e43548a0d0686 0xbbc009800d03de 0x142c33f820700e6) (w 0x84c34184cb0a0e 0xbdc04640ef841e 0x12ec285850701de 0x84c16486830cfe))) (q (q (w 0x6e414d8207041e 0x1cc177801303de 0xbc14b8e6c81df 0x82410a84250816) (w 0x14642ec85890d06 0x287c40542078d52 0x63c44285a50106 0x81c25d8bb301be)) (q (w 0x132c30a8236840f 0x834315867f0a0e 0x357483b83710592 0x7bc0db820701e6) (w 0xbbc00980ef00e6 0x18ac16440ef83d6 0x81e0db8d5d06e2 0x22144f0869b0e91)))) (q (q (q (w 0x81c02486830412 0x6e4077850b032e 0x3be0f5807303de 0x223c42181dd1061) (w 0xbcc08c824701be 0x3bc2fe808d1106 0x3be17781b70372 0xf720eec35513c9)) (q (w 0x1ffa0f5c2af06a6 0xa8457a4207928e 0x2b2104c259054a 0x26c142819d0e26) (w 0xa94056c3df1766 0x26404986ac8427 0x1646f5409387be 0x24c14383df1392))) (q (q (w 0x251c06083071686 0x21d472083370666 0x21443df87f92056 0x19b2049c1530426) (w 0x2662b485450822 0x4620a9c189129d 0x14c6b141198a5a 0x269c22f84df09ca)) (q (w 0xf7c23a84c1097a 0x68c77f87b68313 0xf0c2fa4213833a 0x2dfa11bc79d077e) (w 0x250c32f42ef8d52 0x21a217bc6a91806 0xde600683778862 0xf86430883d105a))))) (q (q (q (q (w 0xdc455c820d177d 0x3a24748855a87c7 0x20c04d80df00ca 0x54c36043f38d52) (w 0x123c27688d482a7 0x100c356842109be 0x11dc21684b907fa 0x20b423a8f671eb6)) (q (w 0x21a441e88490f6e 0xf7c29486a902a6 0xff61ef8a8a87eb 0x3ec25d8e050eed) (w 0x13b41fe84b90966 0x21243db84e709d2 0x2b143cb842d08ee 0x91c2a688668807))) (q (q (w 0x2a142d68c890b6e 0x202c2138ee11eb2 0x39bc7f484df0276 0x11d456287970806) (w 0x54c434883d105a 0x54e1fa85290d52 0x2764041813b0355 0x1347c54247943a)) (q (w 0xa6c5918e84809b 0xfd60c680830f0e 0x28bc0ff8b4d054d 0x21443df85d5086a) (w 0x100e1ef879b101e 0x3b0a203c5d507b1 0x10d41c5840984f2 0x102e2ea879b101e)))) (q (q (q (w 0x3b0a20dc2751309 0xb4c12781ff1e02 0xe241c58407086a 0x203c42887bf0316) (w 0x2ef41ef85d50f36 0x10966e780de8843 0x10d606f88ab10d5 0xf7c4978e690501)) (q (w 0x100e201886a8503 0x4c2222c51d10d5 0x134c2ec40438086 0x2e02098c5150a2e) (w 0x55c344844b8742 0x113e7f6880e889b 0x1dea226c841089a 0x1aaa226c44d0262))) (q (q (w 0x24a441844518b56 0x1fe44208451101e 0x4c6098877b089a 0x11444078f9b1081) (w 0x113609881970eb2 0x11560ab844b113d 0x1152241ca670689 0x1dec6c180df000a)) (q (w 0x1fe46ab81970eb2 0x113c0988195089a 0x6543bd844d0ff2 0x57a098c8410262) (w 0x13a4276851907fa 0x2894407415f89ce 0x18c43a444d9082 0x112c785877b03de)))))) (q (q (q (q (q (w 0x1a240388be30742 0x1fe422681570c06 0x4c44188009000a 0xea43ce880e80e3) (w 0x4920f7c0050742 0x20ca225c80f1246 0x112c0ab806f2076 0x3443b807103de)) (q (w 0xea409240718262 0x7be40789230263 0xe6c04d8dc70a6d 0xbc403780df073e) (w 0x7be00481ef02ae 0x2400281571f79 0x37c74c818c85e3 0xf7c0f980de8897))) (q (q (w 0xbc41638830889b 0x3470181ef10ee 0x2eda0f7c1ef10ee 0x11d40f787f90976) (w 0x21d2178c84100e2 0x146c29483cb082e 0x14642ec908909d6 0x1aa4418822d05e2)) (q (w 0x65403888410012 0x113e29e80db10ee 0x113c22ac9e10eb1 0x20c40f787f90216) (w 0x1fe46ab89e0889f 0x12c6227875903de 0x13ac43a83cb0a51 0x21dc2ec908904d2)))) (q (q (q (w 0x1aa4006822d0a32 0x1c400482f10f72 0x113c3bd81ef0ff2 0x62a004c8310962) (w 0x65c22a40719246 0x7bc3fc8d570012 0x7be37e8009889e 0x7be0f7810b1061)) (q (w 0x9a675983f515c5 0x9a4178c0b90841 0x2417842698012 0xbc4037844c85e3) (w 0x3ec3bd80db0eb2 0x7bc3fc88510f7e 0x24759818b04d2 0x26d442041ef9062))) (q (q (w 0x21da134c0090f36 0x9a43ac42f180a2 0x2403987bd04d3 0x13f417843cb83de) (w 0x1e6c42083f10876 0x9a606d826885e3 0x21dc02883e71351 0x21443df887504d2)) (q (w 0x24418879b1082 0x2e94282426987be 0x1441ec843b069a 0x1e6c42088771d5e) (w 0x319c225405185e2 0x13e411e87df0a4e 0x3acc134805101b6 0x7bc1e5883105e2))))) (q (q (q (q (w 0x7bc00480730012 0x1fe46ab818a80a3 0x37c633840284d3 0x1dec05c84510816) (w 0x7bc759805100e6 0x3acc02882690012 0xf7c49640098012 0x7be1ef89a880a3)) (q (w 0x1aca134c3df0e75 0xf7c00042f187be 0xf2e1ef86b88003 0x23521f3c3df0d75) (w 0xf7c37f43f587be 0x10ee1ef86ac8807 0x2d12225c3df0d61 0xf7c59e444d87be))) (q (q (w 0x11561ef8b64889f 0x29620e4c3df0391 0xf7c69b44b187be 0x134e1ef8d6c8967) (w 0x37aa274c3df1b01 0xf7c6dd44eb87be 0xb8e1ef82e289f3 0x18fa27ec3df20d1)) (q (w 0xf7c153450587be 0x142e1ef8986854f 0xffa286c3df132d 0xf7c0f943ff87be) (w 0x6461ef819083e7 0x127218bc3df062d 0xf7c51a449d87be 0xeb61ef83ac8a4b)))) (q (q (q (w 0xe5a05dc3df0175 0xf7c240439787be 0x37c815833687bf 0x4f43e144818ff2) (w 0x19c40a38334827b 0x14b66d585fc828f 0x17f229bc00d2129 0x6e4638417982f2)) (q (w 0x15a62f88d4e8aa7 0x19721bdc0fb06f5 0xe141ed457f83da 0x5041c54385831a) (w 0xf641588ea88b1b 0x3a7443745a987b6 0x16ae43887f7101a 0x21c22d6c2db0671))) (q (q (w 0x172e3e5885d054e 0x11522ebca910025 0x10ac660859b04aa 0x211c7a880a684ab) (w 0x37606e8b5e814f 0x1aaa22ac3710f99 0x155480c85e780e6 0x2054419863103da)) (q (w 0x17be49b887a8aab 0x155408989371085 0x149c1a6897d102a 0x1dd22aac8150d2a) (w 0x7a43a988cf01e6 0x15542f7852705e6 0x155640a8695069a 0xf641d08f571041))))))))) (q (q (q (q (q (q (q (q (w 0xe622f7c815069a 0x37c1208605926e 0xd3440a82f30bde 0x51424145558aaa) (w 0xf0c6d4813b028b 0x120e1d082f3037a 0xc941df87330bcd 0xbcc1b381e30f9a)) (q (w 0x155418e8454864b 0x73610e81cc863b 0x24340dc83d1027a 0xd9c34e8325038a) (w 0xdfc06f8483063a 0xc745298820863b 0xc9476b8630864b 0x37c18e86af043a))) (q (q (w 0x207455887c2863b 0xc74179834501e6 0x1f341198604864b 0xd342aa836d06e2) (w 0xc74179837f064a 0xcfc62a86f8863b 0xc7468e4325838a 0xcfe3ff80a98152)) (q (w 0x30621e8c31d1b35 0x1e042da8f4d0cc2 0x32442a284490a36 0x10dc2b08197106e) (w 0x3704305860d00e6 0x37c15e8c671b62 0xcfc7a8875f07a2 0x21a418e83290bd2)))) (q (q (q (w 0x15246488836867f 0x31e430681c50ac2 0x17b4054875f057a 0x2a619f8869063a) (w 0xc740548d9b01bd 0xc7621a880e8153 0xf5c1d48dad1025 0xcfc0538870867f)) (q (w 0x27c14d80df063a 0x29e041834d025a 0x1d443a485050eb9 0xc762348a930e82) (w 0xc7440788a91081 0x146420684e7014e 0x17f40068c450b26 0x1aa42ae85610106))) (q (q (w 0xc541be8195005e 0x1cc64b81b70696 0x14015802d0cba 0x49c70880a2814f) (w 0x8c1be8195014e 0x1cc64b834b062a 0x14015802d0cba 0x2a243a740a7836e)) (q (w 0x87432041278ee2 0x28c0c181271982 0x15f42ec8519032e 0x1574053867b06e6) (w 0x17f4354851b0a4e 0x1cc64b834d005e 0x14015802d0cba 0x1dd44548d5a805f))))) (q (q (q (q (w 0x20c2fe80a3024e 0x65c8398f46814f 0x1aa4053812780f2 0xea40bd8748814f) (w 0xc761ec8f4f0246 0x5fc25388b50595 0xb2e03c90731f76 0x28c6148bd90639)) (q (w 0x29c0ca83730596 0x20c774800d005e 0xd2c18a834d0046 0xb432e8073192e) (w 0x382a017c0050056 0x4b4839817f2112 0x654354800300f2 0x28c177831c814f))) (q (q (w 0x341be80a70147 0xd3401180831dd2 0x1cc64b834b062a 0xb432e802f036e) (w 0x28a053c0050056 0xbc0538373024e 0x8c0418ee9001a 0x325c1a58315069a)) (q (w 0xac016865d00e6 0x228406f4023800a 0x1834163831d1de6 0x17d4107821713a2) (w 0x19741a683150046 0xb40158c970696 0x3435480050106 0xa6c6db40238bfa)))) (q (q (q (w 0x22841ee802f81be 0x17f435480a3858e 0x1c15a803e814f 0x27441b58199016a) (w 0x2f5c4b340398072 0x1d3c23688b3059a 0x48c0bd8d1d0e92 0x1aa41a680a30072)) (q (w 0xe600680230bfa 0xa6c4b381990169 0x714013809b050a 0x226c08980df0692) (w 0x1e042368770807f 0x3ec1b284288147 0xfc0538d9f0146 0xb3400680230bfa))) (q (q (w 0x37a01cc03913ee 0x24d41c6846d1eaa 0x15fc1a58013059a 0x8c35480050006) (w 0xfe006815103da 0x37c1d48f950531 0x3cc08981870f02 0x343548449007e)) (q (w 0x5440f680230bfa 0x4a053c0390147 0x312c49a851b082e 0x13f205ac5fd0d52) (w 0x37c091c2a50136 0x203c40980b5025b 0x29c40387ab102a 0x7b4011800d0006)))))) (q (q (q (q (q (w 0xea47c940a78072 0x29c42388051082 0x49201cc039001a 0x12d2053c3a902a2) (w 0x3d3423a8d5b18b2 0x24d404085dd0026 0x8c2fe86a90006 0x20605181ed0072)) (q (w 0x6b470b891d0e91 0x27446ce834d06d6 0x3a3c3c5876b032a 0x28c04080df1e4a) (w 0x20601c80230bfa 0xb34051ce1b107d 0x44c2bf834b0026 0x17f40028e8f0ee2))) (q (q (w 0x3442383a903da 0x295c14b40b5900a 0x20141d480b501be 0x1aa40f68081108e) (w 0xa5a040c023001a 0x28a0bfc1e71b7a 0xd2c54f82cd124e 0x26f42a440a38692)) (q (w 0x44c05181c5050a 0x26c74784270ee2 0x10040bf80df1ad2 0x28e423883d0752) (w 0x17f401180391cca 0x20600680810d52 0x15d414d8b291a39 0x20406f81e7052e)))) (q (q (q (w 0xe4011800d0d52 0xee41b186b48073 0x20659f83db07ba 0x10ec0408b43005d) (w 0x1aa40088b3f006a 0x2054402881308ee 0x3401c88070f56 0x4da017c0230bfa)) (q (w 0x22640138073032a 0x13544fb83491136 0xdcc02f8fa70226 0x1d3a01cc02f000a) (w 0x4de15187491d8e 0x3b1c6f880a31081 0x1daa051c6a91eee 0x8c051417f9d1e))) (q (q (w 0x17f401c800d02fe 0xba42f540a381be 0x2fdc74982cf0696 0x61e354800303ce) (w 0x28c05a803f02fd 0x8c2fe818701be 0x3fec0bf403f8072 0xe42fe80df016a)) (q (w 0x201201cc03f01e6 0xc64548815d1eca 0x27dc82584bb0a0e 0x34f4730832118c2) (w 0x24d45fb80d50026 0xc2af855d0072 0x8c2fe86a9000a 0xc401980f3005e))))) (q (q (q (q (w 0x23dc1ed4033807e 0x27dc283831902ba 0xc841b68c612096 0xbc00680051cc2) (w 0x1c3e280ee8073 0x2fdc610829b0072 0xbc01186a90006 0xfc01980a30062)) (q (w 0xf40708f46800f 0x140cb812700f2 0x13b426f4023837a 0x10c41f2402f87fa) (w 0x11dc216861f0f8e 0xc623a8e9b0c6a 0x1bc45a183bd07ad 0x18e423b842d0876))) (q (q (w 0x1f2c43e8f251d36 0xd34166803110ba 0x15e46ce834b049a 0x34008805f0226) (w 0x7b429f800706fe 0x3a3c3c0403388ea 0x18647ce861e8073 0xf2c38d86ed0a3e)) (q (w 0x11dc216876307ce 0xf623a8e8f0862 0x1c1bf80110652 0x3401980390a7e) (w 0xd3480b83d88067 0x53c1a4843b1d96 0x2ecc4e480f3017e 0x20dc3d788290136)))) (q (q (q (w 0x7b400680110066 0x15846b08c9a8067 0xb3430d866f0a36 0x21141a5834d0c6a) (w 0x274402f81131b3a 0x211c4138e8f0ee2 0x7b400686a90066 0x1604291855e8067)) (q (w 0x3fc40f68b8d1a12 0xcc06f83010536 0xce0f680070d52 0xd343188a9b1841) (w 0xcc00381ed06ce 0x25f4835828c8073 0xe41248f710432 0x4f40128113069a))) (q (q (w 0xd9c43280730026 0xc0f680330c62 0x7140e64025800e 0x1c3188073027a) (w 0xb47ea40339afe 0x2c0a01cc02703c2 0x136410a80b7032e 0xd241a5834d1b0e)) (q (w 0x375c4bb8ae50072 0x343548a4107da 0x8746bf8275000e 0x94019852914f2) (w 0x65c7a340398006 0x18345818ae51af2 0x27e41ca8a0d13a2 0x9fc1a682e509b2))))))) (q (q (q (q (q (q (w 0x1400183490696 0x9d4003800d0d52 0xe476b821d1afe 0x14a40018a79043a) (w 0xf7201cc0250066 0xd241a681a1008e 0x9242f08a0d03c2 0x3435480030072)) (q (w 0x946bf8275000e 0x35fc0b340398066 0x108c0b68036807f 0x16441f8815b083a) (w 0x182c30681c11c12 0x3435480050006 0x11c01f4037836e 0x9d4003800d006e))) (q (q (w 0x35fc01c834912fa 0xd3454d80250066 0x35f201bcd7f0692 0x9b4508403f8536) (w 0x1400180b11656 0x3c409a405f800e 0xfbc20f8be50422 0x16441cc813b18fe)) (q (w 0x18341378e090ac2 0x87402f89690c16 0xfc6be809b050e 0xdc0e28027005a) (w 0x1c354800507c2 0x940198d7f04ea 0x349401c81b7037a 0x14a400380030072)))) (q (q (q (w 0x86201bc0250066 0xe60018027005a 0xdcc1ca80231605 0xe41a4834b069a) (w 0x3dc4132860b15ca 0x9d400686a9043a 0x4646928c131afe 0x940198529006e)) (q (w 0x56a011c003000e 0x38241388b6d032e 0xc15f860b0c1a 0x5a201cc6a9000a) (w 0x9d458185030276 0x1cf407d874c8147 0x2ecc0518039123a 0x341a4834d06e6))) (q (q (w 0xdc08c8c131afe 0x364201cc023000e 0x158409d85490802 0x25a4305860d1c12) (w 0xb401f8d7d00be 0x8c01c81c5004e 0xdc08c8d2507c2 0xc13a80330a52)) (q (w 0x8e01280070d52 0xa641498e8d192d 0x37c0f386a90466 0x60a013c0070046) (w 0xd2c03f82cd1c6e 0xb60f3845901e6 0xce41b82d5105d 0x27c74884d90695))))) (q (q (q (q (w 0xcc22c802d01e6 0xdfc354818100c2 0xf8401180df03ce 0x34012852701ae) (w 0xb600380270232 0xe6a019c09f0ae9 0x1364730834b14a6 0x1aa414b82bb0bd6)) (q (w 0xb94350403783ce 0xac64b834b0342 0x9c08c802d006e 0x94003800d0d52) (w 0x9e01180df03ce 0x300c44a852910c9 0x8c06f81e7004e 0xe0018007004a))) (q (q (w 0x1162003c5f10d56 0x2794402880b1ab6 0xe22011c5fd1eee 0x102a012c3d90682) (w 0x18cc2a04027977a 0x1ad2015c88b1426 0x1641c4402d89d6 0x3e40384037870e)) (q (w 0xfe02a865a8073 0x22ea02fcce51e59 0x422c3fc40718176 0x28e3548db2813f) (w 0x2c612f82670739 0x4fa05ac4651719 0x25c29240b797f6 0x2ee01a818f110a)))) (q (q (q (w 0x4ec0a88a851025 0x38618383d881ab 0xf62078c2df06ba 0x44e323835d0622) (w 0x49e04b840508bd 0xb642868e670671 0x43e225810e826b 0x19944a084ef064d)) (q (w 0x1e84193879a827f 0xa64107862e82b7 0xa4406f415d852e 0x5a615e80de82cf) (w 0xd545c0856f0335 0x60e15284fc82db 0x61e17887010865 0x16820d0c14b0315))) (q (q (w 0x2d3a0dbc05900b6 0x1d945f141c1889a 0x1a020e6cd410ba2 0x2efa0f0c36d1af6) (w 0x8cc06f41ed8942 0x17f40f0808c841f 0x4ec0418e78842b 0x1aa40c5818f1766)) (q (w 0x211406a806c842f 0x1b62fe84c50892 0x200c03680a70ee1 0x1b62fe800d1eee) (w 0x316c5998d5d1a71 0x2a12036c80300da 0x13240f7878f0a5a 0x20d43d78827106e)))))) (q (q (q (q (q (w 0x52c05d8d1883df 0x211443e87c701aa 0x7bc262844901f6 0x1b41128303001a) (w 0x149206ac0030652 0x7be74d80bb0212 0x1e0431a8477006a 0x1d8c3bf876f0ee2)) (q (w 0xc0c006832901aa 0x482036c06d06fe 0x63c6ae86a91666 0x1b60368c5b1aba) (w 0x35626280fb0851 0x22140a881311ab9 0x3ddc06a87710243 0x35600688030bfa))) (q (q (w 0x183420184710e41 0x95c10185610d7a 0xf741ec866f0536 0x131c65e8365167e) (w 0x1ebc41388370992 0x3435488350ede 0xfcc22b4131844a 0x3ec224818f0276)) (q (w 0x2cfc0f74219898a 0x1e0431a8477006a 0x8643b1877f0ee2 0x1b400683290262) (w 0x137a036c0d506fe 0x11740cb813182be 0x1f1c802845708ee 0x2c2a0f7c84510fa)))) (q (q (q (w 0x113420b84590862 0x13143b187710f02 0x14c256801b03de 0x35740c7818b08b6) (w 0x8940368c5b011a 0x46c1ec401b801a 0x14b43c783bb042e 0xf8c02687b117c6)) (q (w 0x17f43b78215106e 0xc00d800d0976 0x171c1dc869080db 0xd8421d83f50d6a) (w 0x37c0f480230426 0x63c5d98053012e 0x2e47bb82250892 0xd14079811503c2))) (q (q (w 0x3184340863308e6 0x6e40de830306da 0xc00d800d0976 0x8e03684bf0986) (w 0x3a440aa8d111a2d 0x22142188749101a 0x63c04580830d52 0x374a08acbb301be)) (q (w 0x20143a7829f032e 0x63c84e808b022a 0x3425d8f7701f6 0x456011806d0036) (w 0x3ec08dc2170369 0x12ec011811507c6 0x732011c06d0036 0x1dac1f181e1009a))))) (q (q (q (q (w 0x11d45628761014e 0x1b401187710f02 0x6c00684bb0006 0x1eac4d3802e8047) (w 0x11d47f684770972 0x63c04b844900a6 0xbc38a8804805f 0x234112909d02ee)) (q (w 0x130c6ae800d1eee 0xbe011808d097e 0x1b649287d10d01 0x37a08ac4490119) (w 0x3244804811b1d06 0xfec046800d0ffe 0xdec7418860839b 0x46c22c843101be))) (q (q (w 0x11d425c83fb1d1e 0x23423a84b9039a 0x55416241cd80da 0x46c06f874f0092) (w 0x7343f7900913c2 0x234354818f0106 0xbc08a813b00da 0x8c6ae801b0976)) (q (w 0x37c0d587788037 0x10c43b580830276 0x28940c7818b1766 0x6c3b887810ed2) (w 0x34011808d1aba 0x1cc397879c8037 0x23441a85fd0006 0x2a1410c40238036)))) (q (q (q (w 0xc06b80732032 0xfd42df82c2805f 0x19421d886f043a 0x37c22b8097048e) (w 0x2ecc0c7813b029e 0xbc62d818b0342 0x21643e380fb01aa 0x130c25f884510fa)) (q (w 0x6c0068023098a 0xc11b80728047 0x1d22017c08d0bfa 0x37c041808b1942) (w 0x14244428bb3031e 0x12ec32785f50d52 0x63a08ac01b01de 0x14640cb8885205e))) (q (q (w 0x6c03984bb022a 0x8c077802f01f6 0xf7c41e41158036 0x1f40c7411b8f66) (w 0xbc07d81150236 0x1f600d802301de 0x7142ba83ff101d 0x25c3a481fd07ce)) (q (w 0x53c06f80830116 0x63c3d588070fd2 0x22140c581a11766 0xffa08ac0ef005e) (w 0x110c04b8841089e 0x201408d818b031e 0x1f408a87b31072 0xbc25f84bb01f6)))))))) (q (q (q (q (q (q (w 0x1f6011801b01de 0x1cc2fa901917c5 0xc32782f301ae 0x4ec036411581de) (w 0x55610b818b0bea 0x552058c0b10c15 0x1f4077802f01f6 0x8e00d84bb0046)) (q (w 0xc5c14d804905ad 0xf641ed80f30cd2 0x406411b83a11066 0xc06b80730f3a) (w 0x1d8c3b9801b0d52 0x35425e84c10f02 0x34011876f0efe 0x7145998774805f))) (q (q (w 0x2ecc04b80df03fa 0xbc62d8d5d143a 0x6c35480d506fe 0x1daa017c0230ede) (w 0x343c087710242 0x35740aa40238046 0xbc0778023022a 0xbe200dc01b0976)) (q (w 0xbcc443402381f6 0x1272024c365005f 0x62c1018257012e 0x19cc1ee83d9031e) (w 0x13dc0a3407d86ca 0x16c208ac35b01ab 0x34606881218786 0x51e00689a5106d)))) (q (q (q (w 0x51c03989370f39 0x20d42fe800306ca 0x18d406c4155811a 0xb040068a91108e) (w 0x55407d801b02aa 0x12a443341ab8036 0x7862d287f4839b 0x3ddc25b89e51e0d)) (q (w 0x7be1b2800d0036 0xc0f789370fb5 0x784009836500e6 0x73407d80130036) (w 0x6c0aa81ab0026 0x4c08a81cc83c3 0x5540f080ff0356 0x146c85640ff8036))) (q (q (w 0x51c1e78067027a 0x17f4413882f06ca 0x21f208ac08d106a 0x51e422886f0862) (w 0x37c14d81e91845 0x5561d48e6507b6 0x55440986bf046d 0x5563fe887d108a)) (q (w 0xd344f2802f1025 0x21f43fe800302aa 0x204a017c067001a 0xcd40ee82cd110e) (w 0x21f40d5802f1272 0x45407d800d039a 0x1b0a017c01b01fe 0x125423580e30dce))))) (q (q (q (q (w 0x12dc25a80150626 0x14c319811f023a 0x63c33888850342 0x201200ac1630316) (w 0x1ecc41c807d0092 0x10200ac067002a 0xbc1b2801501aa 0x6ac033801b022a)) (q (w 0x1e746ad401581fe 0x35741ec89e50742 0x45407d8014805f 0x62a00ac0ff0036) (w 0x12602087ef1c6a 0xe9402a84d30cb5 0xe24454838d07a6 0xb34179876b02a2))) (q (q (w 0xd7c1648345038a 0x1d8c3b9834d06c6 0x40c6ae80f30efe 0x19e00a876f0212) (w 0x1dc42d285d70eed 0xd14166803080fb 0x1dfc00d85f908de 0xc600a87810ede)) (q (w 0xc40398067005d 0x3cc6ae81090006 0x1dc4006878100fa 0x542ca876f0036) (w 0x1dbc2188770805f 0x1e0400a802f0ef2 0x952018c015001a 0x13d42d288850386)))) (q (q (q (w 0x19e2158b01006a 0x29c3b590131065 0x19c0798d5d0006 0x1c6c14d8b4301be) (w 0x2cfc21d83e70102 0x10ac27a80351602 0x6c35480730ee2 0x1dbc3bf87630ee6)) (q (w 0x343c080310ef2 0x5e200ac02f002a 0x1d341cd878f1d22 0x4ec0a1808301be) (w 0x62c0c78bb313c2 0xbe2fe808d0d52 0x26b45f1852d0f1d 0x3cc1a2834d093e))) (q (q (w 0x54001804d005e 0x209c41b85fd011a 0x8e00d8023001a 0x98432780dd0c85) (w 0xbe07786a9035a 0xcda018c04100e5 0x32a033c775038a 0x1f6354857701a6)) (q (w 0x233a069c3550b4d 0xf43b580df009a 0x42c0848003014e 0x5454880f31aba) (w 0x17e43bb800d0f02 0x8c3b8801b0ede 0x166c365877a807b 0xf9c38d81c31fea)))))) (q (q (q (q (q (w 0x6c27a80351602 0x1e043b78763002a 0x1de4215853f001a 0x8c3b8803d0026) (w 0x8dc053876a809b 0x1ddc2d28d5d0006 0xf403980ef009a 0x1dc43b780150036)) (q (w 0x56011800d0f02 0xd3405589131d55 0x1aa40c787750106 0x1b4c7c5401b802a) (w 0xd341d08d9d0686 0xc0414d83dd07b6 0x5404685fd03d2 0x2e34088826a8047))) (q (q (w 0x20c1a688f31b3a 0x54354818f0eea 0xf2c36c403d83d2 0x17aa055c1d7009b) (w 0x1b6354806d17fa 0x35669c83d30af5 0x1fa06ece090df5 0x38e00a85fd14be)) (q (w 0x2ca207fc78d1f19 0x38c046411581aa 0x3d342cb84d081c7 0x425a08ec0150d52) (w 0x1f1465d411f8216 0x55600a8f4d023a 0x5e600a836f0e95 0xdcc3418e4b18c1)))) (q (q (q (w 0x1aa448c41a1802a 0x63a0e6c2b70357 0x7142ba4135826a 0x20c03641d798aa) (w 0x1b60c5818f0276 0x78631982cd1125 0x1c72014c09f0051 0x20c2e6409f8876)) (q (w 0x1aa40858a1d00da 0x3cc01e41ef802a 0xbbc0d680b5042b 0x3ac0c04219980e) (w 0x85479b40eb9082 0xc35481e917ce 0x92653e80ea842b 0x1fb40798a9f1719))) (q (q (w 0x85423a8249007a 0x540f482190046 0x3cc09b8eca8047 0x26c7a7803d9766) (w 0x15e42e980b0826f 0x27245d9813b01e6 0x4dc058c0150d52 0x4de01180df001a)) (q (w 0x3a40218c871f75 0x2c409d804b01e6 0x66406f89c91766 0x545878767035a) (w 0x13f2058c023026e 0x91428140e992d2 0x33c00489230e3e 0x3cc58487950276))))) (q (q (w 0x544e48bb30136 0x2c401180df0006 0x2c4a18b508047 0x17f407182410ad2) (w 0x90c0aa40b18d52 0x109c0d081890b6a 0x11643a184bb0212 0x309435484750bf2)) (w 0x67c40108f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14966775943),(3,129204898619527),(4,16107331696),(5,98967590600843),(6,2072799),(7,139100771770541),(9,15772475506),(10,1826968),(13,67404514350054094079574038),(17,1058472920991850611),(18,6752256010983238492186),(19,1080966175620202543),(20,72544183289034427643879536),(21,68308773433764872922529879),(22,247604632505755320172889169930),(23,9187519002829108117618),(24,122607761244214),(25,1085463728604979335),(26,745483),(27,32989308665867),(28,1080966172666945561),(30,6863013033324988194830),(31,262473513392659557448776220687),(32,12215099446),(33,5903665252851260727437),(34,139104395567159),(35,9298240005710761304111),(36,12214255638),(37,12483526683),(38,1328580582980009990),(40,264949393471234821048244518918),(46,247610677356250354299502420008),(47,8781708636060934045864),(48,9150639029324297936986),(49,8120664119),(50,67404514314022547476324367),(51,1071952922340155414),(52,1071953480082833547),(53,1080943082922696718),(54,75263860491747876180131862),(55,1080966727188471920),(56,20605366676720917908702815054700265506),(57,14966554738),(58,5030616993865876554747850454548614),(59,8892371076209278574706),(61,136903761772591),(62,5111783787106089098160602065789043),(63,6899906538517992513686),(64,14315236417679198126114),(68,88859811129698100147765288),(70,1491030),(73,1117024664419745839),(76,544999333499256905),(79,1625818158386462726),(81,8670987650766634082443),(82,100065759420475),(83,100613703295035),(84,9298244507115929436274),(85,252553672137058329290067755014),(86,12214206511),(87,6235720159176139350158),(88,8670987650766566948950),(89,7583686698),(90,1040432131384664214),(91,8855495625552797491373),(93,27505054878807994807795730),(94,702645112874147868),(101,76171514199768712947187827),(102,960671695807917995167299452962),(103,180359078359120840733117118746404879559288747157282850),(104,68613440133636077340803186),(105,76473745082632744527650841),(106,284758249259471808259711942678),(107,124257364795506),(108,136349643341914),(109,16979796113),(110,6899870508620455297169),(111,1425454),(112,3758530611),(115,1139547609688113266),(116,8855085728705661911054),(117,1080964527628091504),(118,391845606865551379),(119,136904164319346),(120,11289668611578869784594),(126,71938059978600197192482973),(127,5030631864864080928419142255894643),(130,7181451341),(135,212942008510136900825406062598),(137,13724936103172250435609),(138,309519770349819125342000234518),(139,66526292402226),(140,1121499123834781831),(141,1035890592498507798),(142,72846008703893782813573258),(143,517961789863288870),(144,56523739206624817309761650),(145,62129118240802),(146,100609340956698),(147,6912819207),(148,56631425966121),(149,8634112156672665083962),(150,95665095737378),(151,8634112154473641828406),(152,217801486045301047676553028289289498279946),(153,12215091247),(154,71935329468599791113224214),(156,100066095161398),(158,842273747042017394),(159,47152719195987749615919164),(162,100617259810842),(163,9298276034508116353111),(169,8892389115899239358566),(173,9298276037809067155484),(174,8781483443984602022030),(175,26587095464514892656960494541725646858),(176,102266795638811),(178,8523400165387843002538),(179,792727004046802990),(180,132503030603822),(181,102158438020456770957393938),(182,1080966168841674777),(183,3948067134974747607087),(184,15053083657681976754216),(186,136901345615986),(187,102266796482614),(188,8228085627022210310259),(189,7583760401),(190,14905446625006609326090),(191,837753099413569583),(192,1080964527627829306),(193,508961736628649998),(195,262470491963684835303855570950),(196,20106906160966786723153420287257755654),(200,284758551601791844287768707086),(201,76171182108771461058199608),(205,1080966169043075119),(208,75263860491745677558997062),(210,999885438602903568),(211,94018043199622),(212,98416089710726),(213,8892335043008843669542),(214,1040454121550086312),(215,14905419600110310195234),(216,9298194903193631940710),(217,95117554827398),(218,8228058599376661930071),(219,58830448975883),(221,100617260679225),(223,122060287836317),(224,247615512838154373681889107974),(225,194621209362531),(228,255045873156951779398740230154),(229,544992183451983894),(230,72846008667863331694632998),(234,10846928735012546469894),(235,596739994790356788279727939654),(236,10847144912192706764806),(238,68723436609561),(240,9039958564886335610967),(242,4612231017211802509372),(245,7583752233),(246,5111783786803820587637561634488435),(247,75263860491747876179468343),(248,100065222516762),(249,54978735783953),(250,71939572589096243238879400),(254,34457595853724774448676870),(256,74962034730071763123576887),(258,119309226369078),(259,1135007169977983024),(260,37480722140563735369343010),(261,16175194158),(263,102815948431406),(264,128653061865498),(265,15435751459),(267,122608097271830),(271,1135033560404377661),(274,942181),(277,684626311486234648),(278,9298240005710761820247),(279,10994736874783114616842),(280,10994736881380184383498),(282,70730388533078430749868174),(283,6899906534668695027826),(284,76171476869363772042919952),(285,277331515939561726011110653986),(286,1139547610426310770),(291,1058448728514027575),(293,1139532766012244125),(297,68727060520977),(298,264948790447220592726694248454),(302,1135039612953878729),(305,14228750536),(308,14942407690241203429452),(313,16980353224),(319,8597025012095827361942),(320,2170465433432160323809056613744658),(325,16175054870),(330,71939720181063231424790567),(335,1121515062860415035),(339,2170465433734650055646644197867538),(345,16979828889),(362,4612203994514123972699),(367,11289668611578937106450),(368,11289920813158069854226),(369,34456525915544701768908806),(371,100617461899411),(372,100617462112370),(374,102816485367922),(375,1085496717779263661),(377,102816619585650),(378,100617327632498),(379,71032730835086314187382899),(381,34758831188952601950822447),(382,819754100241612915),(383,79724190687278),(388,9150666053128802877545),(391,1139531660124676121),(397,71939720181063231223414830),(399,168799994745476685738199031603118953824290),(401,8633895941007986835498),(402,559604212275131897973400461382),(405,824185123242172430),(406,270248417060904986),(414,1121499123834839191),(419,284756435538809090376894529542),(436,614054529363309102598229131288),(443,76170812655968332265775191),(444,69521462393670839871168599),(450,32438814629902),(459,309517352276634317415055220770),(469,517946396297633818),(470,1751932692922023953),(471,100065222246415),(472,1139513521807401075),(482,626472924403049035414726164632),(484,16979853469),(485,1823976541990764550),(486,1053921485226065969),(487,15167537238),(490,16711885004),(495,4206321569051258929174),(496,1053968771608109158),(499,1841990940500246534),(501,9187564043223227007144),(507,1139543212648243404),(508,136903761952921),(511,224307956187220),(513,1837523629186318408),(515,1080966175620202552),(516,265739319204208669),(519,1116995523670302840),(523,4612231017210795745367),(525,8486326530504804843567),(528,8855274910680901091346),(530,11677655095),(532,136347495391254),(536,563013182521303127),(537,12175328519691929477130),(541,1751918947952836614),(543,58830449516621),(546,8855491060922825105507),(548,5838684185),(549,1769933346462318598),(550,1824007879146037254),(552,999901933895573618),(553,15704219683),(555,136349106503695),(556,517970588104056854),(557,9150269670931055558678),(561,163354147403327258089220857231943164805154),(563,842266599142613106),(566,68725584126002),(571,6107619347),(572,63227757641747),(573,74961887160650264221007992),(574,12470404365078758055954),(575,12470512451469814947858),(576,72544035498902454085812246),(578,76169041953189237910585370),(579,1085498366979604640),(582,112434676557185976996626482),(587,9298276030114432434290),(588,8486524694388450672815),(589,124259109585010),(590,247605841136409011925196939270),(593,4243233054552609906714),(594,124258908258418),(597,9298240006267967332527),(600,299613227610234533879222730786),(601,20771641892937597656637687404310102050),(614,3154452505),(615,98968060395688),(617,16616587303057544092882480982233595910),(619,1121523314298642585),(620,842273747646120104),(628,1823983689890152463),(632,72544035516887714597748794),(634,6107512851),(636,1751932692922064902),(638,450386354170511374),(641,6899906535768945041562),(645,2028387053914156230609478617219078),(646,450392402021449762),(648,122060555944025),(649,12214263831),(656,194621209395299),(657,15705333875),(658,143617366974359995321851920390),(659,15705358563),(660,15436898419),(661,16040878255),(662,86322065752150),(667,139102717714577),(668,8523238036351483216022),(669,136904097136797),(670,122056328028305),(678,563016481593196636),(679,14315218391733132083217),(681,70730536273670254154342569),(683,6899906536868456636566),(684,810742502202245275),(685,98967590625448),(692,1058470169796796585),(694,307042076882518938999410982946),(695,274752016621166617),(696,13282160193960348811304),(697,124257364779122),(700,8523238035800989048982),(705,1012672735236750122826550542370),(709,1117024664621465800),(710,32989308600349),(711,8744549410794676297870),(721,9298212941231439978587),(722,56630755123222),(724,1116992772810612796),(725,9298276034512546087018),(726,517944196267687955),(727,9298276030114096889970),(728,6936818041063652671602),(729,134155586650226),(740,277331515939561726010775109666),(741,5111746613537520787886677678047250),(746,1080966175620202557),(748,14832697501),(753,1080994218401956012),(754,5111781311226268831380319266767016),(757,8781460923237484789902),(762,98967590600818),(764,517970588104065111),(766,1523798),(769,842271545871089778),(771,120959970517137),(776,626472622134709627167687671923),(777,9335133469124001595504),(778,134705409581170),(784,134155586928754),(785,139104933027954),(787,14899454105),(792,842273746773524594),(802,1139542662825287794),(804,589330187723301519778324537516),(806,124259646742642),(808,98967590600871),(809,544997684231815238),(811,1139539912904876147),(812,1116994974383554617),(814,6863013045421294633075),(815,6899902034917157068915),(819,1139531660124684344),(834,307042983687451524422865059874),(838,1139547610090455154),(839,1099009712664731762),(847,136904768585912),(848,1085466478256726191),(858,14315123789751604543522),(859,2312442301262406305528384630046738),(862,15089887040847405711394),(863,623996741834566266351730892914),(866,72846562281880571306672304),(867,102265051103288),(868,14499591230488700059682),(870,14794739135668052885538),(871,3187043),(872,3186983),(874,3186987),(878,9335169523759611019379),(879,626472622134709627167352127603),(881,810745251450986635),(882,2271877479334687806636249575604240),(884,3186995),(887,824258247879999602),(889,2515266397298923014271456770277404),(891,1139534962821079154),(892,124256760512626),(898,3187027),(899,59380808892431),(900,3318099),(902,623997044287575753677247668339),(903,309521281802300121994276339746),(907,8338757084265414074482),(915,5111783786803820583133962007117939),(916,37783175091530654948974638),(918,1116972981198831736),(920,8191345227173100052536),(923,1053941280395296874),(924,74962293218733705410248872),(929,409875400350056518),(930,1139543212446818480),(941,626472622171607639805522198643),(950,76171477238698530349047922),(958,623996740100554288130782445682),(962,623996742093050394455605608648),(968,124255217016946),(970,824241202764570638),(977,9187320822454533054599),(978,851280397144834163),(982,1139547061341495411),(986,80273610948698),(988,122060287484049),(992,4612231017761558331496),(993,842273747041992818),(998,1135006073687965820),(1001,101167352037399),(1007,1139547610090733682),(1010,1139547610090717298),(1011,1139547611097440370),(1021,1103481976277581939),(1025,1116994972370542650),(1042,9298280537012527595635),(1049,842273745968218226),(1061,1035926881885814886),(1066,6899902032168378056819),(1088,6980165667),(1090,6107389974),(1093,544999334170386520),(1094,594245071879327059109264850984),(1096,100617260548153),(1099,463901001410535466),(1101,828762948495417479),(1103,6936818041062712983666),(1104,7583760431),(1105,1080949679992578107),(1107,563008783400542234),(1108,6107389966),(1110,563016481593163832),(1112,66524144877606),(1113,68723436617776),(1115,76171182144862937689841803),(1117,517973337956999210),(1118,1035891143462445098),(1119,9335137999664885547210),(1120,1139513522008596634),(1121,4464630041924447559718),(1124,2434168959531839468935591106019362),(1125,8781442908839042203787),(1126,9335174029561080242357),(1127,1040432131183337622),(1129,1121496924475826326),(1139,500184299868763656465291255862),(1143,1135039055814598703),(1147,138550948626493),(1148,8389001245),(1149,1035930179346415677),(1153,544997684231585830),(1158,1035923583082487942),(1159,72846008703889933046300817),(1165,481918149437284378),(1166,3758481425),(1169,131953878499355),(1173,62125561430054),(1176,1117021357562339383),(1177,563016481592983602),(1179,1548344),(1181,9150639005139001606187),(1183,463901001343385614),(1184,563016481593065532),(1185,1071985919098314891),(1187,8120623152),(1189,1139543212648317098),(1197,517946946456313882),(1200,132507124957233),(1204,131951059410991),(1205,563012083009683516),(1218,8486326530506415587462),(1220,213009),(1222,16107307098),(1234,563016481593032760),(1235,247615514018863101733507317766),(1239,563012083009732682),(1240,139104396075177),(1244,16175161566),(1246,132507123916849),(1250,3959660566),(1252,385050),(1254,1071984270166999240),(1256,100616656593031),(1258,139102986346675),(1260,5838921754),(1261,8389066805),(1263,15089945614031377539106),(1264,180241),(1266,8389091384),(1267,122059280818321),(1269,130307027828941),(1273,544992186337779753),(1281,58829979664443),(1290,15772475614),(1294,5838921742),(1297,47832514355250),(1298,50033618018359),(1303,3959881757),(1309,119305132736616),(1310,16175128798),(1315,247605539200129040543652315146),(1323,1450044),(1331,1237018),(1333,5838921745),(1334,1121523315305160857),(1335,1116992773615460380),(1336,3959832605),(1338,50033617985565),(1341,1171482),(1342,9664602202),(1343,15089999657227509891106),(1350,68726658129949),(1353,1135035761441079388),(1354,122060555919505),(1357,1450040),(1358,279804675381685588074122461199),(1378,68725584314397),(1380,563013732679901244),(1397,8780902410904737595407),(1398,517973337956999259),(1402,307042983687456028022492430370),(1404,563013732679901276),(1405,124806583189619),(1407,122106119917489475364913186),(1410,1378133375638200343),(1412,1040432130579177622),(1418,1135043461982617789),(1424,97318390079534),(1426,517972787127312443),(1428,8389091376),(1433,136351656902713),(1434,1058448728716075162),(1439,8389599285),(1440,8389361717),(1441,14315123789751940145186),(1445,1639378441600868396),(1446,3959857177),(1447,14905419600110645796898),(1448,102816485294234),(1451,1040428282691068039),(1456,2312442299146564760276648040136722),(1464,72846377850447738093035690),(1468,131953610326070),(1469,6107144206),(1472,4026982425),(1478,1040432681274695830),(1482,517946396499173414),(1485,68723436568618),(1491,8117288054694178029595),(1495,102264245985338),(1497,385046),(1498,463901001410535438),(1503,1121499123901980838),(1507,56630687907854),(1521,102816283992218),(1523,1071983720075149446),(1529,14832787602),(1532,139104395583661),(1534,8781492448434943377550),(1536,131953878761530),(1537,1058470169796796554),(1539,132506654728361),(1544,9335151511563211866284),(1553,8228076619823022727334),(1554,1085496717980590253),(1555,16175055023),(1557,71939720181063231424790694),(1559,544997684567400496),(1561,1085468127255666827),(1564,1121528814339752105),(1567,486447590205251631),(1568,58830046847002),(1572,1121523315976298665),(1578,517972787932479526),(1580,9150422813659485626426),(1583,138554169589835),(1587,15772401839),(1588,3691102215),(1594,15503966383),(1599,517972787999858726),(1600,66524144853009),(1607,2028471242300489109506482273075206),(1608,1135033558256771143),(1610,132506990280879),(1619,14462490573459618586630),(1650,124806650757288),(1653,138554572406908),(1656,247606446115881703097323814922),(1659,9150404784419448447030),(1663,544999334170386488),(1673,4464630029828476837910),(1678,138550948528252),(1680,100616656707630),(1684,2028374673607142817089751238328326),(1685,1040432681274720431),(1689,134698563764284),(1692,517946396499173398),(1695,1139513522210095258),(1697,824254950418882710),(1701,10469466139),(1707,10200997911),(1709,102264782405655),(1710,12215058455),(1711,9150620988537844391975),(1714,139103120851101),(1715,4966629423),(1716,56630687907887),(1717,47832514355238),(1721,7583793199),(1723,76171182131347190803980458),(1734,100065759412247),(1741,138550948364335),(1743,1116994972370288697),(1748,9298001285247925452954),(1752,1058442681200550027),(1761,136905573728409),(1766,563012083009732650),(1767,5838921775),(1773,1071953480082866215),(1774,792729753094307879),(1776,12483526670),(1784,68727060521007),(1785,16175054894),(1788,7583793169),(1789,1071953480081956893),(1790,12483526703),(1795,10884029392041627942946),(1796,130304678666394),(1801,108807751488354105707266086),(1802,9866182799),(1805,481918149437308975),(1808,8781690634856765448326),(1809,4612203994514123972650),(1810,168799994745461830155495944966730982686754),(1812,13724936101522781741108),(1813,75264229273503114548084790),(1816,950361788171845811),(1820,7383104138712821802452667733532716),(1821,1548336),(1823,1103448436743397464),(1824,1117024661197946937),(1825,9335174029561348661427),(1831,139104396075057),(1832,1382798666589732142444542366306068702817484834),(1834,9335174029561348718773),(1837,123314861323729655803740198),(1838,19940691821695221934719340174572306466),(1839,1071953479478657070),(1841,57181517660233),(1842,6107389999),(1846,1425430),(1847,517964540790104090),(1849,7416383835288028430476),(1856,563013181447528477),(1861,1085496717980688557),(1863,5838856217),(1864,8781474434036165386382),(1869,522480784801194034),(1870,68727597391927),(1872,3154403342),(1876,1116992772810154000),(1880,1116961433104900151),(1881,131951865233435),(1887,136904768684089),(1889,3959660558),(1891,68725584125999),(1892,100615380738087),(1893,824241198402494478),(1894,1121528813870317752),(1895,12214550551),(1903,1135039057962139695),(1910,1058442131310518411),(1916,66528037232687),(1925,1080962878159519856),(1930,1139547611097522381),(1936,4243233079294842822703),(1938,6107291677),(1940,74962256289192566078259256),(1945,1135009369000992782),(1946,828762948696744074),(1949,98967590600794),(1950,1080990361923018823),(1958,824258249356419210),(1960,138550948364315),(1962,9298212957725321977899),(1963,1269807),(1971,1035927975759634514),(1972,132506654941360),(1975,262473513392673069347169959946),(1978,2150183024130998385228195511517224),(1980,1035891142120103958),(1986,1080995317913796655),(1989,842273747645841542),(1990,74962256293718160435437736),(1992,1035911485299933273),(1993,127005874855996),(1995,15772401710),(1999,1135009371148746766),(2003,136905573720217),(2011,517972787932651562),(2018,1117021362663014448),(2021,1085468127255675049),(2022,132506923163821),(2032,563012083009536042),(2035,9664159766),(2036,50583642456123),(2037,10134618171),(2042,563012083009732699),(2046,136351656902704),(2054,56628540203050),(2057,71937986142083755489321094),(2060,1022419930287661190),(2065,842269349062525062),(2069,8855473083357954695207),(2071,102264245534735),(2106,6899911046515867697290),(2111,517963990765748250),(2113,9150638968851158327395),(2116,14832722058),(2118,14315231909132372639788),(2119,101167352037423),(2126,12483526678),(2131,1744969739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2553309 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed4594829b0145 0xb9c0678847100a 0x3400a8179036a 0x309405882250006) (w 0x13644a18b348147 0x33e3548c030ad2 0x2c40a982130145 0x8c2948c25019e)) (q (w 0x155c487874c8147 0x17f43d78e8b03e6 0x12444d340b1802a 0x10cc2fc8e9b082a) (w 0x16c1f3843d0e06 0x2c41098d690212 0x3cc05f8985059a 0xc0a989c91766))) (q (q (w 0x8c11285290b2a 0x6d2051c0a301be 0x90c2fe81791e9a 0x546bb84ab016e) (w 0x1e5449140b1801a 0x33c45b8f8a819f 0x26c5d980f3130a 0x2c406f86a91392)) (q (w 0x3401185290146 0x38242bc40238006 0xf2c5a740a3802a 0x3d440848b3f0163) (w 0x182c05185fd1276 0x3cc14d819f00b2 0x4ec05f8285050e 0x1aa44e4809b1766)))) (q (q (q (w 0x7140f4822501be 0x343548be70196 0x28e01185230006 0x1e3c7e5852d0a05) (w 0x20dc7db8a8d043a 0x342fe882f104e 0x75c3a740e38006 0x63c4f0883f0106)) (q (w 0x1d0a09bc40108b2 0x54e4238c5f08ea 0x29e21880a71019 0x201462a8ec913c9) (w 0x54c20080a7107e 0x3401183e10802 0xadc6ed81cc814f 0x3cc053807f0466))) (q (q (w 0x5435480e3026e 0x38e051802307c2 0xb94704890f0015 0x542fe874d1f16) (w 0x38240e2827e8017 0x183400580a70356 0x3b2c14d82a30c16 0x2ecc09d80f3130a)) (q (w 0x38c06f89c90136 0xc35480a307c2 0x11c142400b8046 0x7140f480df0136) (w 0xc00686a917ce 0x11e00580230a46 0x209c41b82d51061 0x68439340a3905e))))) (q (q (q (q (w 0x169403084bb06e6 0x5405380f308b2 0xf84051822d0802 0x2c011800d008e) (w 0x444192801a814f 0x85c22c807f107e 0x6e2008523002a 0x1e6406e82b52025)) (q (w 0x11d416a8ac50eae 0xdcc0f640dd8d52 0x540de80dd00c2 0x34051822d0006) (w 0x1fc079801a81bb 0x11a4001801501ba 0x28c2008153045a 0x8c023800b07c2))) (q (q (w 0x8b409680a7001a 0xf8411280a30426 0x34011800b008e 0xaf42c7860a8017) (w 0x3d4404181150e92 0x63c84e89e102c2 0x3400a86a90316 0x6e13a800b044a)) (q (w 0x42c02081610909 0x2c046800d0036 0x1ffc20b87fc8037 0x91c03e851b0fde) (w 0x3f340d6801b05ee 0x2c046800d180e 0x287402040238b2a 0x37c023c1330136)))) (q (q (q (w 0x8e005808d0046 0x211c3ff8a251029 0x251c1ab8aea80fb 0x1aa43ff810b143a) (w 0x10c43f7407f811a 0x19bc1ab80a38fee 0x2340a3807f0c6a 0x27342b0800d0016)) (q (w 0x8c291825d0196 0x1162011c00d0d52 0x29e42387ff0216 0x14a400582f70035) (w 0x23200dc5950046 0x42c0514047808e 0x6c1f08137014e 0x234006804701be))) (q (q (w 0x1f200dc0230016 0x1e22011c7ff048e 0x32e02087ef1d02 0x12e40af845d09bd) (w 0x20143d5847508ee 0x2440258729032a 0x42c50e89d9048e 0x542ca80230196)) (q (w 0x11c06f8225001a 0x1b2011c00b011a 0x42c0a384d51892 0x543ff807d00fe) (w 0x23402380df001a 0x1b601185230016 0x1fe2188a251019 0x1fc3d981351009)))))) (q (q (q (q (q (w 0x28c08582250d52 0x1fe005808d0046 0x1e6422e81950261 0x114c21884770972) (w 0x89400a847514ea 0x32e50e80910216 0x16e4032821d0e0d 0x1fc065883f0e9e)) (q (w 0x28744ec89e10276 0x11c06f80a30216 0x6c0068023045a 0xde200dc00b011a) (w 0x211c43880a700da 0x23400680230036 0xc710400b8016 0x1043c4401b8d52))) (q (q (w 0xdac17483428047 0x196005801503d2 0x30cc7e58111034d 0x1b600a8d4313a2) (w 0x19a03fc15d1719 0xea438740678d52 0x6e406885728147 0xefc24c40a78016)) (q (w 0x32e005857305da 0x34600581210be9 0x6cc03a82f5119d 0x1924034816500eb) (w 0x2c03b82bd0066 0x1d2019c6a903d2 0x1a4611816516ae 0xcc7c68ce5056a)))) (q (q (q (w 0xce00586a903d2 0x47203acac90799 0x1de7e682bd1b62 0x3bb40d982f51e69) (w 0x37600a889b0016 0x1b8c74888cb0bd5 0x222071c6a9013a 0x2ca481741159c0e)) (q (w 0x2c2414d80f3031e 0x5435481ad0c92 0x476032800b0026 0xadc0758b29175d) (w 0x8d405080690536 0x4c3548d1d023a 0x7a4001800b001a 0xcc15c855280d3))) (q (q (w 0x4c00d806500d2 0xd5c214401b8016 0x17f408580670cb2 0x6c019c00b0062) (w 0xf604d803c8037 0x182c2ec85df0c0d 0x3b2c067829b1ed2 0x1cc35489c9030a)) (q (w 0x1bbc0d68d9b007a 0x2c5d980f31612 0x5400d80df001a 0xf46e78030807b) (w 0x2c2fe801b01be 0xc1c1c182e28037 0x27645118091012e 0x18cc5498693143a))))) (q (q (q (q (w 0xc434f867d069a 0x13fc13184d70afa 0x135428c84e709f6 0x342fe80130036) (w 0x540058073032a 0x3f34377805e8037 0x203c079842700da 0x22c23489e108be)) (q (w 0x1aa440587490802 0xf62fe800b002a 0x1d3c084843b0a9d 0x5343d98839108a) (w 0x4940a88fe70292 0x17f468e803d0752 0x1c6202fc00d0036 0x146c290802b04d2))) (q (q (w 0x1004329806588c2 0x201c409880b0302 0x1c6a033c5fd0016 0x194c00b852107ce) (w 0x3ccc442803508ee 0x324443e886910ee 0x34109800b108e 0x76c32840698bfa)) (q (w 0x36c461180dd1e9a 0x2ca44f2829b069a 0x1dc0338069002a 0x17e2ca801b00be) (w 0x2c05480691029 0x2cfc5a14067801a 0x204c04d843b1d96 0x2c2034c8070f56)))) (q (q (q (w 0x1ecc41c884506be 0x1a423689e51652 0x6a4027806700d3 0x4244c282cd05ea) (w 0x37c5d980f30206 0x2c00d85fd00be 0xffa02fc5950006 0xac00b848f07ce)) (q (w 0x2a4c442803508ee 0x217443488771e66 0x2a440a887d0f96 0x149c2fe800b108e) (w 0x38c0d4402b801a 0x1294033c2e905ea 0x1d0c045846b0e92 0x2034200842b178e))) (q (q (w 0x17f400588051016 0x2632036c5270006 0x5440e2883d0356 0x49414d834d0692) (w 0xea459489e501e6 0x1de00d85fd1fce 0x19e001800b00cd 0x2c00a84970e2d)) (q (w 0x19c03b40a1801a 0x1a2033c01b00da 0x2ecc07981030212 0x17f4015806701be) (w 0xc0d4804f059a 0x17c29380a105ea 0x39b2015c00b0036 0xc42fe810b0066))))))) (q (q (q (q (q (q (w 0xf2015c00b0056 0x185406e83451fd6 0x17d400d82ef016e 0x3e9c00580ef02ea) (w 0xce015801506e6 0x6c06f890d211d 0xdcc001800b01de 0x1c5a01ec02b002a)) (q (w 0xcc2938a9300ce 0x139c006801b007a 0x1cc0ca84d50a32 0xac00a83730016) (w 0x1e415a8e728037 0x3d4414f80df0e92 0x62c041809b0116 0x5d42fa800d031e))) (q (q (w 0x14642ec84e701de 0x540ca802b09aa 0xc42fe810b00e6 0x8da00dc00b0036) (w 0xc1798d2b06de 0x115a015c00b002a 0xa5c057829b128e 0x29c2fa80ef03be)) (q (w 0x62c041813b17fa 0x234018810b031e 0x65400d86a90056 0xae005801500e6) (w 0x8dc017836f0d7d 0x35c179901917c6 0x4c00680150006 0x1094018402f8016)))) (q (q (q (w 0xac0178033811a 0xae00580730036 0x91411b836f1e69 0x35c179813d0a4e) (w 0xe00580150006 0xb3419a89e11d51 0x34429380af0b5e 0x62c041813b048e)) (q (w 0x42c00a8195031e 0x32c001808d0062 0x34015801b00e6 0x13540f7400d8016) (w 0xc40468015001a 0x6c00580730006 0xc019400d8056 0x6c00580730056))) (q (q (w 0x12ec3394003801a 0x7a405a807e8017 0x560018a3c801b 0x63407980830019) (w 0xc633400d8316 0xae0018c268037 0x115c017c0db1aad 0x2ccc51740318ffa)) (q (w 0xce1d7878901b6 0x37a01ec197090d 0xea44ad402b8056 0x17e0018a14809f) (w 0x3162033c0db0e91 0xc1c17140698c4e 0x62c19a8085010e 0x32036c3d9031e))))) (q (q (q (q (w 0x364e480df0be6 0xabc016407382a2 0x22141d283a300aa 0xe241c6850d1152) (w 0x1f1c3fe887505b2 0x142a03bc15110b2 0x65c1e44079855e 0x12c234874900ff)) (q (w 0x146c07f4085901e 0x2ec06f861b0be6 0x340a583291766 0x3fc57d88ce810f) (w 0x6140c180df0be6 0x18d459f808701e6 0x203c0068085102a 0x5440387ab1026))) (q (q (w 0x344c2fe408780e6 0x28606d876b1aae 0x205431a85ff0cdd 0x251c0bd87490142) (w 0x204c3f48659101e 0x228c1598876814f 0xe44ad804f0ef6 0x21c05381510ff2)) (q (w 0xe9403c4039802a 0x16a43a08751128e 0x4e4019404f875e 0x251a057c0db1aae) (w 0x1ffc3e5885d00f2 0x1ffa03cc3a50752 0x1e44ad8139027e 0x24404b804f015e)))) (q (q (q (w 0xe44c488a9110a 0x21c053815100ee 0x2a543a74039802a 0x12c423850108d2) (w 0x20147c9800d0752 0x1d3a03bc0031082 0x211c6c6807981b6 0xd5c74e8d3902f6)) (q (w 0x211442080770fde 0xe600a8039100a 0x21e3ae807f0f3d 0x17f2053c0db0ffd) (w 0x3444287f90216 0x5440789231082 0x2c60018c74815f 0x2d617083cb0dd9))) (q (q (w 0x202039c0731025 0x70c38d86cf13be 0x21440a89af167e 0x544403880d0856) (w 0x4c29f800d08a6 0xe400a80af00e6 0x21603f874e80e7 0x1ce00a807300ed)) (q (w 0xcd404481070099 0xaac15784f50d6e 0x251c0318ef90856 0x204c3f48659101a) (w 0x1362298035100e 0x1ff4100803110f9 0x1fdc01785aa8063 0x5dc01987fe805f)))))) (q (q (q (q (q (w 0x70c23f8ff50216 0x122c1f3871b0e16 0x10ac5018c4109ea 0x25c018804f005e) (w 0x54445488851312 0xbe01a8453009a 0x5ec3638085108d 0x21143f783571d3a)) (q (w 0xbc0578073100a 0x14fc057801300e6 0x14cc30040138072 0x2ca4103402f8a62) (w 0x8bc1e586e08063 0x1364e48f968073 0x142a027c0030d55 0xaac1578091012e))) (q (q (w 0x2d0a039c50d031e 0xf6408484f906be 0x26c5d989c9070a 0x6e00d80de80ef) (w 0xe1a042c09b0709 0xcb451740898446 0x37a057c141074e 0x24ac3df40b18162)) (q (w 0xc28740b7833a 0x1eac091880e8177 0x7943ff40cb900e 0x30415340cf80c6) (w 0x27143f887a7060a 0x7fc0a080af14e2 0x23dc1ec83db14de 0x3761d3858c81a3)))) (q (q (q (w 0xffa071cddd01bd 0x3be31c863713be 0xa0207fc4f90d69 0x5340a482d30392) (w 0x37c49d891b1c36 0x47643787c710b2 0xc06e8d650f3d 0x252c3d6821d07ee)) (q (w 0x38e424641218a52 0xe9435e872b0e6a 0x544422412d8746 0x186c16e82d3054e) (w 0x1672098c7c710b2 0x384a099c22304b2 0x1c942f68bf9052a 0xc3409986bd023a))) (q (q (w 0x4b41ed829b0262 0x17dc3e388590252 0x484433886f0a3a 0x31fa09ac81310fa) (w 0x4b4101813783f2 0x4e628e83d907ba 0x17dc090886f026a 0x4c43387c710b2)) (q (w 0xeb2090c87d1026 0x1dfc3ae85fd01f6 0x145415986b5032e 0x1a942db86010ace) (w 0xe941e9879f0a02 0x21641d083a70746 0x4d600188130f8e 0xc09a8d731f2d))))) (q (q (q (q (w 0x5ec5178086826b 0xf2a043c813026a 0x6342d0801700ae 0xb741c183810316) (w 0x1af40d78735091a 0x211202bc3a3074a 0x44c30b84931fd2 0x36c39a877f091a)) (q (w 0xac4186875d13be 0x4a402b83db0262 0x147443e87c710b2 0xf7415780568227) (w 0x21bc28e811307b2 0x21f40908875010e 0x21643e388671026 0x189c3bb40578026))) (q (q (w 0x1a92043c0030f2e 0x44e12185cf2112 0x44c1d08e4f07b5 0x14a43ad894b117e) (w 0xf2a089c5e90026 0x3dc07a849d214e 0x6bc35a86e5075a 0x1d7c25d87b881eb)) (q (w 0x15ac156867301ef 0xf43af41218006 0xa6c09080f503e6 0x189c3c0836507ba) (w 0x17dc47b83a3074a 0xc3e5885d102a 0x9e402a8f6e807b 0x189c3d08f9f01ba)))) (q (q (q (w 0xd7c1b283630f02 0x205401e83d907b6 0x34e2090c00310ba 0x48443441319aae) (w 0x4c2ca85e90226 0x22c6f0411380ae 0x1d24045c0030c4e 0x1742cd412181b6)) (q (w 0x31fc2db856b1176 0x201c61581c5192a 0x1762f68275101a 0x95c14d878b0766) (w 0x17209acd9f07ba 0x1762f686490606 0x355c37983070669 0x58c02e87e913e6))) (q (q (w 0x1eac4038bf9026a 0x95c14d812b1016 0x4d60908d9f07ba 0x4d406f817f0bf9) (w 0x2fe402e41218242 0x1d240f982a901be 0x19646cf829b01b6 0x4ac09083d907b6)) (q (w 0x15c40387ab1016 0x169202ec0130226 0x15140ea866b003a 0x1b5c28e840118aa) (w 0x1dcc3b186c90bfa 0x48613a80870ef2 0x22e06d808b0e7d 0x4c09081358566)))))))) (q (q (q (q (q (q (q (w 0x4f606d873e8243 0xf4c090808501bd 0xe9c1ab836506c6 0x4da042c3a50746) (w 0x1e4c3b080f50ad6 0x4863cc87970f06 0x4de36283ef0e71 0x51e00185ed0536)) (q (w 0x6e428085ed026d 0x51a09bc0030bb6 0x19240dc8c950bb6 0x4c409085010082) (w 0x9d41ee829b0bee 0x48609a8bf90bda 0x4d628e82271ca1 0x1e643cb87830f26))) (q (q (w 0x52e0018a94828f 0x1d543a087510269 0x51c280814b0eae 0x48406f82a30542) (w 0xe8c1d2808507ba 0x44c2fb8057074e 0xa9a042c05d0026 0x1d8c0a08a7105ba)) (q (w 0xd7c05e87790ee6 0x4861ec836306ca 0xa6c2f68dfb0115 0x51c20480dc8117) (w 0x48404580df053a 0xd8c1af83db0bee 0x4dc64a408b87b2 0x4c2f68bf90c92)))) (q (q (q (w 0x692090c0410536 0x52c09080df0546 0x18c1b2808b0a02 0x17404283d907b6) (w 0xc08980570026 0x30fc34285a080bb 0x1e0406f8f55099a 0xe9401e86270bda)) (q (w 0x20542fb88f70746 0xf600188710f96 0x50453882dd0b95 0xd8c3c086270f42) (w 0xf41ec835f06ca 0x205443488710a3a 0x15c009811300ba 0x96c2b6403d8006))) (q (q (w 0xd7c1b183d3185e 0xf740778f2880bb 0x203c3d5880700ba 0x4c4058057007a) (w 0xac403340858b2a 0x22e1ec83db1b3e 0x1d242de81f31a51 0xd8c1e980db185e)) (q (w 0x201c6cf835706be 0x752077c08b0f56 0x1b2436b88050142 0xaac15786390e92) (w 0x66c1ee8f2902f6 0x230c278802101de 0x22c042880d0256 0x201c3d5880b101e))))) (q (q (q (q (w 0x216009803d00ae 0x1dcc3b1805d0eed 0x92a045c3650ef6 0x1e5c050c657032a) (w 0x1e4c02e40ef8006 0x3bc05085d50f06 0x22e00185950116 0x1ddc280830f0bf9)) (q (w 0x22847cb40ef8f2e 0x3d2089c0030baa 0x21443bd856b12d2 0x33fc33785370f7e) (w 0x1a8c33386330976 0xe8407781130a02 0xf741d283a3074e 0x17540bd813c81df))) (q (q (w 0x65428886668227 0x22c07781130a02 0x3b0a045c003074e 0x2a5201fc0dd007e) (w 0x1cf401f80bd0a02 0x1dcc15882a50556 0xd8c1b2835f0ef6 0xac409e40ef8006)) (q (w 0xb7401c41218f36 0x9e41278055002e 0x27147618a71033e 0x284090403981ba) (w 0xf641ed80ef0072 0xf402b85950116 0x15600180850026 0x16ec35382691c7d)))) (q (q (q (w 0x17f40d785010b6e 0x1d8c3bb80bd185e 0x22e3bc877b0ee6 0x1cfc36b81f303a9) (w 0x36c36486530042 0x1e0c3c9851d1186 0xd5c2ea88fb0f32 0xd941b183d30116)) (q (w 0xf4c04582b30742 0xe9c1d0836506c6 0x329a045c3a50746 0x1b242a280a18042) (w 0x228415788c30a3a 0x1e643c187930ac6 0x3d205ec5d511f6 0x1fc4b48759055a))) (q (q (w 0x3be3df88510ef6 0x5ec398807f0ea9 0x4c405e850101de 0xf741d283a3074e) (w 0x44a05ec0030116 0xe9c04580bd0566 0x1b2405086528117 0x14744618133054a)) (q (w 0x1dec3b987630eee 0x230c42440a18ef2 0xa4421082a7038a 0x87404182dd01be) (w 0x29c401c891b033e 0x4840a080dd1d86 0xa6c1ec836306be 0xd8c05082b307b6)))))) (q (q (q (q (q (w 0xf6c031835f06ca 0x21402a808b07b2 0x156009803d00ae 0x1740c9817b01ed) (w 0x1f2c42e886911ee 0x176001859510ee 0x1e043af853d02b5 0xf6c1b282b10072)) (q (w 0x15c2ca805d07b2 0x15443b88150026 0x75202ec003007a 0x1ad436b84f91392) (w 0x21741ab83630d92 0xe941d180210f96 0x10442014085902a 0x64c67f89df0922))) (q (q (w 0x20541d1808507ba 0x194c46187cb10ba 0x21dc43488710a3a 0xd8c1558d28810b) (w 0xf6c0318d7306be 0x84082808507b2 0x21c428e88c30ca6 0x21743e5887700ba)) (q (w 0x15c009805510d2 0x93c07a4021807a 0xea40a88ec70716 0x2d344f28b2903fe) (w 0x1e7c313877f108a 0x1f1c4098b290072 0xf600185f710b2 0x367c1ee89bd0cdd)))) (q (q (q (w 0x8ea02ac0210c6a 0x2504348836309e6 0x23dc3c583d907b6 0x1a1c3d580550c4e) (w 0x2cfc31a85e90bee 0xc0108595007a 0x17242b0888080ab 0x96422380870c12)) (q (w 0x7fc01c83650b6e 0x27944a086910536 0x2cfc02a83a91652 0x84009803d0c6a) (w 0xf62f485950bee 0x1560ff835d01e9 0xca40a083ab06d1 0x1dfc31380d10f3e))) (q (q (w 0x4cc08e827500aa 0x2ca428e83d903fe 0x219c409886f0752 0x1a1c00988590f8e) (w 0xc01e85f70042 0x1a442e086cc80ab 0x189c16f88f70dd6 0x1a1c6cf835706c6)) (q (w 0x15e00187ab100e 0x12c42df843f0a99 0x269433783b90912 0x186c064805707b2) (w 0x20340958619167e 0x15e31a87ab1016 0x183c28785611475 0x139c34885b70006))))) (q (q (q (q (w 0x18d459489410536 0xf402a80570752 0x63a01ec0210026 0x112407d849d012e) (w 0x204c3e388590bfa 0x2e9a02ac3d903fe 0x2d04021838909ce 0xda408880e505a6)) (q (w 0x36c439680550efe 0x56c3fe8197000e 0x1a1c2ca80390e52 0x1d746f880df10b2) (w 0xf640ff829b04a6 0x204c59482ab0752 0x1594731400790ea 0x160c21f863b0806))) (q (q (w 0x21bc28e896b1592 0x2ca41ec81ff000e 0x219c40988750752 0x17f2003c8590f8e) (w 0x17140d7803984d2 0x1f0459f83630b86 0x203c44585630cde 0x18d440387ab1016)) (q (w 0x6bc01c866c8087 0x14cc43187b70bf6 0x1efc2e4403984b2 0x123c25985fc80ab) (w 0x1542b1888b1102 0xf641af81ff0072 0x1a4412c8941088e 0x2ca400386350752)))) (q (q (q (w 0x264245888c8073 0x16e4431851d0c32 0x1a4422382590072 0xf644a081ff06be) (w 0x10c1d486351652 0x84009803d000e 0x8600189b8800f 0xe2406082d3054d)) (q (w 0x200c33340398316 0x140440986271b3e 0xf67a8804b0006 0x52c06f81f30e9d) (w 0xc41c87b3184e 0x210403f8a7c8087 0xf40a885010086 0x37ca01ecf510096))) (q (q (w 0x19a021c0031392 0x62c6ad88151312 0x36c22b4055807a 0x62c45480fb0efe) (w 0xf443e88450bfa 0x36c3aa405780aa 0xd94203405d8eee 0x3ac06d807f0ef6)) (q (w 0x136001804c80cf 0x10041b181d51205 0x19c02e808599fe 0x2624048844b0dae) (w 0x3ec19480130426 0x6340c581030212 0x1914310863301be 0x17f402685271392))))))) (q (q (q (q (q (q (w 0x15c02180070026 0x1040194043807a 0x10c0c685fd13b2 0x2cca019c03d00aa) (w 0x38a4620404381b6 0x9429080850746 0x71438d87350dae 0x240c32983e70896)) (q (w 0x1f2c4e48c910122 0x40c1948869108e 0x1c05488770bfa 0x15442388a9002e) (w 0x4c019818b01e6 0x17f2012c03d00ae 0x96019802500fa 0x204c4228e651f2d))) (q (q (w 0xc14540338006 0xf43138d5a807b 0x13c201ec0030096 0x100401e892300ca) (w 0xf62fe88071016 0x1dc08480b51ee9 0x20f441c83df06c6 0x5340a48b2913ca)) (q (w 0x84c01e83a902a2 0x2cfc2fe80070b2a 0xca401280330026 0x74c171403d809a) (w 0x27646b58a23029e 0x202c40287e90cb2 0x2d82026c0070026 0x62c1c4838b0206)))) (q (q (q (w 0x3a741b181610fe2 0x1341d4803113ca 0xcc2fe8b3f007a 0x1e0128687000e) (w 0x1dc400186270095 0x54442283d906ca 0xc61d481250752 0x2f1c0c280690b49)) (q (w 0x201402580030856 0x229c313878a8067 0xcc00184490ed6 0x17f44058805101a) (w 0x1c01280130062 0x5840a88eb08063 0x204c59f804c8067 0xcc4ec8040807b))) (q (q (w 0x16ac2fe803d01a2 0x9434380070062 0x10ec5a78080800f 0x9659f808f09d2) (w 0x117c21e805b030d 0x21a019c1090063 0x14cc348403d87be 0x72c35b404d8a6a)) (q (w 0xf6419a83b9018a 0x15e2738d3280ab 0x11dc22c81090311 0x2112032c5f90802) (w 0x2f1a033c86708b2 0x2052034c4e5153a 0x1de3a4876b01b6 0x31a203ecea109f9))))) (q (q (q (q (w 0x1ca44384081812e 0x2e6c4344085909a 0x2541d2850a8117 0x128c0c18d73029a) (w 0x37343e5408f83d6 0x2460cf81a30f76 0xce40fd819d0155 0x28616c8d390292)) (q (w 0xce419b830505c5 0x2a602981cf012a 0x16412783cb02f9 0x41c0c2893f176a) (w 0x2a40c740ab8202 0x116440240a98316 0x38c43f240b59016 0xc28b40bd8d1a))) (q (q (w 0x39600189ea81a3 0x14ea077c003037d 0xc4f340f58006 0x40e001862681ef) (w 0x1142082c003090d 0x17c406f40038006 0x44e12080de8223 0x37a08ec1e701bd)) (q (w 0x27406f412b847e 0x4c615c80de813b 0x37a099c28f01bd 0x14ac06f41358512) (w 0x4f632f80de826f 0x37a0a3cc0301bd 0x239c06f41498d1e 0x54e2d880de8297)))) (q (q (q (w 0x37a0aacb7101bd 0x3f406f415da0ea 0x1be03780de81fb 0x37a0afc1f501bd) (w 0xec406f41638d42 0x5d623d80de82cb 0x37a0bbc40f01bd 0x227c06f4179a046)) (q (w 0x5f613a848082f7 0x134a06fc0eb01bd 0xce4076819f021a 0x3ae1c081cf112e) (w 0x60629a852f0c35 0x3fa0c3c10b0169 0x47c4ec8019033a 0x7cc03b40ff943a))) (q (q (w 0x1de3d5880702da 0x2320b6c19701e9 0x144a0c3c329030e 0x6c5d981898652) (w 0xc2c1a980ea8327 0x3ae1ed83dd112e 0x1e041aa856f1701 0x84c057803c832b)) (q (w 0x7e40ce8114807b 0xf745ca83a50746 0x45616c818107b2 0x66e1d482fb1165) (w 0x3b34536837507d5 0xed467841a187f2 0x69622288628347 0x234085821300e5)))))) (q (q (q (q (q (w 0x61c16c81810652 0xa60c983290052 0x73c0b783d31729 0x22c039c2d91c36) (w 0x282045c2d9044e 0x28744ec814d0032 0xa200cc11f0216 0x23c43840a18162)) (q (w 0xb640c080911be2 0x21dc1cb886a829b 0x1de03b80a082df 0x389205bc19f016d) (w 0x35cc1a783a5011e 0x1a1c33281eb1142 0x128a047c2d90302 0x1dc047886b1246))) (q (q (w 0xa4009853f0d0e 0x4e0508193016e 0x5ba014c0cb0141 0xa416c8181029a) (w 0x64c05080b70026 0x1a3472180bc8027 0xa600981930652 0x1c0148137009d)) (q (w 0x234069876a80ef 0x149c11e84bb09aa 0x10ac1ef408f8052 0x27640298a470b3e) (w 0x202c046810b143a 0xed419481eb0b72 0x1c332870f0772 0x4c40788070f56)))) (q (q (q (w 0x1dc40a8193101a 0x276402d81a28143 0x70c04689af0b3a 0xca42dc80a10a7e) (w 0x19943878a7f0e36 0x201c4068013000e 0x203c0c981eb0f56 0x134a02dc077102a)) (q (w 0xd3c1a980950202 0x35cc0c181cf0152 0x201c3d5880b1142 0xee446440a1854a) (w 0xa944508d73069e 0x204a054c53f1df2 0x4c1948ef9011e 0x23e02d880f0326))) (q (q (w 0x20542dc80a90141 0x1eac009805b011e 0x16e4078193101a 0x1e6c3c987830145) (w 0x2bc08187a10f32 0x1c332805b0026 0x28a047c19300ee 0x1343bc877b0ec6)) (q (w 0x1360ca83a903ba 0x1dc0038665011e 0x1de0c9801300b6 0xa4293807b0479) (w 0x1dc0c980130652 0x28c3d04029800e 0x1ee3cc879b0f26 0x2bc03d81030099))))) (q (q (q (q (w 0x16c0098029016e 0x1c332819300ee 0x71414d831a8027 0xa8416886f28053) (w 0xf641ee833304ae 0x88414e8896809b 0x1de044831e80b7 0x64c5ca802907b9)) (q (w 0xa6009820b008a 0x60428e812d00ed 0xda03bc35305b2 0x3b4075843b07a6) (w 0x1eec066808d021a 0xca40e780730672 0x61a01bc2d90302 0x1fc47d40298052))) (q (q (w 0x24740e783d90eaa 0xa60c38b950052 0x1dc1d280d507b5 0x42c00c80ff033a) (w 0xd3c16c8181023e 0x17dc194808d06a6 0x19940c380290026 0x386a00cc687000e)) (q (w 0xdc4308087074e 0xb6401483550032 0x2f200cc193030e 0x643f3868d13aa) (w 0x4c0c983290a4e 0x6841e24019800e 0x642bb8f1507aa 0x1c00980450652)))) (q (q (q (w 0x1f2c03b88688033 0x87461c815e8053 0xa45948b9b0536 0x4543e581388053) (w 0xa416c818113ca 0xf741da84628053 0xd4c72e407387b2 0x218401b819a80ef)) (q (w 0x1c3328028806f 0x4c10585f70652 0x640c382d9010a 0xdc43840298326) (w 0x64c00c81870116 0x1b43a440298052 0x3d408181971aae 0x6401483d911ee))) (q (q (w 0x15c05d4037800e 0x40c26a8dc311ee 0xdc1a683550ed6 0xde00c8815000e) (w 0x15e0ca81030f41 0xca40c4803d0119 0xcb40a881dd0052 0x15c01b89e50752)) (q (w 0x6601b8019015e 0xa610581690209 0x4e00c80150025 0x2ca200cc1290071) (w 0xfa01bc871079a 0xf6412782af060a 0xe9c06e83db0712 0x3b0c3b040398282))))))))) (q (q (q (q (q (q (q (q (w 0x19c7c88f78807b 0x6201fc45b0802 0x50451783a70a3a 0x1043fa87890072) (w 0x4c3f487a70fe2 0x234c38683488033 0x356c3a4837301b6 0x17f405a846901e6)) (q (w 0xe9c06d876080af 0x352c07d812511ee 0x64033c16d213a 0x1d5a036c0070bfa) (w 0x6c234874f164a 0x17f400c805700da 0x3cc4f04019800e 0x7140b6865d0eb2))) (q (q (w 0x3cf423c8c550842 0x2400d886b0bfa 0x6400987f910c6 0x229c0534019800e) (w 0x37e43a380a50072 0x1fbc0b08789074e 0x1fa43f887f90082 0x118403440138026)) (q (w 0x20340b6842b0096 0xe63d58807100a 0x1f7a025c0670025 0x12c01c40578c8a) (w 0xe6003801b0bfa 0x33ac12987510145 0xe460080370122 0x6c293866500ae)))) (q (q (q (w 0x37a01bc019000e 0xdc40785fd0096 0x21a2009c013000e 0x149c43080570146) (w 0x212400386650036 0x4c431880b0f6e 0xe1406540138032 0x4c0b689690136)) (q (w 0xbc0914019800e 0xe605b8037854a 0x2c40098019004e 0x1aa00cc0390027) (w 0x6404d802702da 0xf2009c013000e 0x4a00cce8f0136 0x40c6fe40138056))) (q (q (w 0x5b411540278026 0x26c00c8e8f070a 0x4c2fe800702fe 0xd7c1044007804e) (w 0x1dc422c87768027 0x21c46488c548033 0xdfc003402790d2 0xf63fd8c108073)) (q (w 0x168422083b315e9 0x27cc45d8063076e 0x21d43cd886b034a 0x12e3fc87bf10c6) (w 0x19e4338e2310f9 0x21c418489311159 0x1a034c7f710de 0xbac003406d85ca))))) (q (q (q (q (w 0x216176800680f7 0x1a043c3c1000d 0x180c00340898226 0x23e1ca80068117) (w 0x1a048c391000d 0x55c00340a182b2 0x2961cc80068147 0x1a053c39d000d)) (q (w 0xf1c00340a98736 0x2d61cf8006815f 0xb7a05ec0390461 0xbcc00340cb8072) (w 0x34e1078006819b 0x1a06ac12b000d 0xe4c00340dd871e 0x3ae318800681bf))) (q (q (w 0x1a076c467000d 0x51c00340f5827a 0x3fe01c8b0481f7 0x1a082c4d9000d) (w 0x52c003410d8a06 0x45629c80068227 0x1a08fcd3f000d 0x1df400341258eda)) (q (w 0x4ae0a980068253 0x1a096cda9000d 0x57400341398f86 0x3f607e8006827b) (w 0x1a037c06f000d 0xcf40034141977e 0x52e4198006828f 0x1a0a6c855000d)))) (q (q (q (w 0x3c00341519d16 0x54e01c8524801f 0x1a06bc0d7000d 0x5d4003415782ca) (w 0x5765a8800682b3 0x1a0afc177000d 0x5ec003416182f2 0x5be7c5800682cb)) (q (w 0x1a0bac7a3000d 0xe40fe41198232 0x5e6309800682ef 0x952001c003000d) (w 0x2304003417b8072 0x3c601c80f0800f 0x2aa02ac03900a9 0xe402640ab8072))) (q (q (w 0x30c097861e8073 0x21f2026c1010182 0x1520bfc86f1fc2 0x21dc72089d90216) (w 0x1efc428886310ea 0x115c50e40558ff2 0x1a3406e8c10830f 0x20c07141898c46)) (q (w 0x38e0858a1d0672 0x64e53d8a9b02cd 0x6561b88d210281 0x18620cbc70d0281) (w 0x66e09787ff19ee 0x2920d0d08310cd 0x1ec36f41a38742 0x18c3fc407b81ba)))))) (q (q (q (q (q (w 0x2c540a440cf819e 0x27641e7414981ba 0x3edc3f741a78ff2 0x3edc42041a98fea) (w 0x250c07d41ab90c6 0x18442041ad8222 0x6b407a80fa80c3 0x3ee27a817a81eb)) (q (w 0x3d20aac1550c19 0x82c0aa40f58a52 0x317c28e80fa82ab 0x3ee01a886910e2) (w 0x5d6069817502c1 0x51c0c5813b0169 0x49c0bd414781e6 0x49e01a842b0a3a))) (q (q (w 0x5ee01580d30311 0xeba0c4ca1d16f1 0x45e0468189022e 0x23408b81870ff9) (w 0x37606e86de822f 0x10e2d4804307b1 0x62605481878742 0x584015800900f6)) (q (w 0x12a03dc0d301ea 0x1e34380070312 0xac00387a50079 0x87407a807b000a) (w 0x388c41f400781a6 0x6c201ec83d108e 0x1a445e804b9f6e 0x1c10e8009007a)))) (q (q (q (w 0x397a03dc16101ea 0x82c30685e5041a 0x2ccc00580e48313 0x182c01481990f0a) (w 0x15842c3815f1c2a 0x82c30685e50312 0x3aa453581a88017 0x5a41ee8fc5011a)) (q (w 0x58403d800b0536 0x3d400380d3043a 0xa601e88408017 0x1a445e804b0355) (w 0xf607a821d0052 0x87c47c8fb7108d 0xf6c7e2810314de 0x102025cffd07ba))) (q (q (w 0x2a409683a100c6 0x6240dc815f05fa 0x82c025829b0bca 0x1c0058005007a) (w 0x1e07a821d01a6 0x29c005c1870011 0x29a01ec007029a 0x1a4067804b8742)) (q (w 0x1c0ac80f5007a 0x44c19140078056 0x5940058160807b 0x357451180488017) (w 0xb3408b80db1666 0x2c002808d0df2 0x2e00380890a4e 0x5ac26e894702fd))))) (q (q (q (q (w 0x67406383e70e16 0x28740bb84b900a6 0x1ffa029c10b13b2 0x1a6020878911f2) (w 0x5da029c05300a9 0x52203dc10b0102 0x71472f40818936 0x33e50e807b0106)) (q (w 0xf63f7803d0ffd 0x240468081019e 0x8740b2808b02c2 0x20606a80890872) (w 0x162a045cb150b65 0xd34599821b01ee 0x45c511855b0076 0x71437c82cd010a))) (q (q (w 0x22429380d300f6 0x15401e808d000a 0x8740038081011a 0x22421c800b0a4e) (w 0x38ec0b2400581aa 0xf741a78afe8077 0x324422681eb07b6 0x14c017811b033a)) (q (w 0x15408589d900f6 0x1a401d8011011a 0x1c00580050536 0x8a002c089043a) (w 0x63450e8ecf0286 0x12005c08d031e 0x3acc0d340058056 0x149c1d080af0086)))) (q (q (q (w 0x1e2454687fe8047 0xbe3f780410fee 0x8c05383a100c6 0x1405381590036) (w 0x58c0aa4007800e 0x140ae80b5000e 0x1e0d487f6800b 0x27646ae80db005d)) (q (w 0x8e04681f10316 0x8a01dc08b0149 0x1401ec13b0036 0x10609d8022800b) (w 0x10e25d8f670119 0x14e05481e11821 0xac406d8a750e9d 0xf6c75980190242))) (q (q (w 0x14c1d080af1702 0x1c04680230216 0x1e0ab801b043a 0xa6c0c280e30091) (w 0x2341ed80230016 0x2d405382cd0742 0x2182003c01b000e 0x66014845906ee)) (q (w 0xb341d08a5701c5 0x6410e80b5014e 0x1c046802f0216 0x1e015803d0036) (w 0x1f9407380ed17e5 0x13c09b811102f6 0x324403a83da805f 0x11ac1d080090972))))))) (q (q (q (q (q (q (w 0x2625280a90df2 0x3acc3d08af90f31 0x162475f8334807b 0x5cc004812b059a) (w 0x34401e816d01de 0x139c32686210c66 0x12408d8a750176 0x2340058023030a)) (q (w 0x13c08881370056 0x260028007005e 0x1de2005c21d014d 0x136c19a8af906aa) (w 0x8c024811b059a 0x11ac79e8c91094a 0x35743198043096e 0x135404680570c42))) (q (q (w 0x22011c4bb0996 0x44409b80230082 0x14003802b009e 0x3c2c16a87cc800b) (w 0x1e79d884b0e6e 0x39bc83f842b0b45 0x8e08280b48013 0xbe03680dd0199)) (q (w 0x348401ec1bb07b1 0x47c1d0855b0083 0x6c002802f0152 0x25c1e5402f81a6) (w 0xc0c0ad81af16f6 0x7fc155800701fa 0xf641ed8d21026a 0x34c0378035007a)))) (q (q (q (w 0xe8410e802908a6 0x35c112803d0266 0xf2003c3a10a4e 0x1c05c8161023a) (w 0x1e00280a90742 0x20d201ac2390e99 0x3cc01f882f03ca 0x35c1ec834d027a)) (q (w 0x22f201ec0050a4e 0x6bc22682110b72 0x3ec01e83b50772 0x1406b822508a6) (w 0x1a01ec01b0a4e 0xf2003c01b005e 0x5bc0fb801113a2 0x35c0148007020a))) (q (q (w 0x87406980d5005e 0x14037801b0a4e 0x20c52b8166800f 0xd2407983a1031e) (w 0x34841d083d9069a 0x3c05380b5020a 0xf62008c005000e 0x9c41b402f8096)) (q (w 0x714690810d027e 0xf605383a10272 0xfe0988b210209 0x59c17f809d02dd) (w 0x11a401a803f007a 0x4403080b5059a 0x6c003813902b2 0x20b2003c00500de))))) (q (q (q (q (w 0x64014882f024e 0xdb4466834501e6 0x156c08280b90006 0x6c10e80d302ea) (w 0x8a001c005032a 0xd340174011801e 0x4e400880b5032e 0x1400381950006)) (q (w 0x1ebc1a340078056 0x39bc27184e1081a 0x222a008c4e704e6 0x39443788610976) (w 0x662db85e3117a 0x5e0c680170315 0x89400c86a50022 0x1bc10e813b00c2))) (q (q (w 0x6c6088633000a 0x35c00380df01a6 0x4600d8527000a 0x4fa00cc06710dd) (w 0xd2a011c15b0776 0x8c0518161023a 0x62c00b80f301f6 0x87409d80290032)) (q (w 0x140378007011e 0x4a200cc0110036 0x4400c81250f22 0x35400d8527000a) (w 0x1b7a008c02b000e 0x156200cc06d0122 0xe8404380af0082 0x440038019014a)))) (q (q (q (w 0x66002800f0036 0x1942011ca6701d5 0x6437b80231a42 0x1c09d8527001e) (w 0x51200cc01b000a 0x44003813b0346 0x1f4c0c54023800a 0x474014c193069a)) (q (w 0x24453882e805f 0x2840ad806101f6 0x4ec00b802f02de 0x6401180070022) (w 0xea004c0050036 0x6400480cd0936 0x4400d8527000a 0xe00180098056))) (q (q (w 0xe841ec81471121 0x29400280090006 0x4ec01440118006 0x65c19d80070006) (w 0x3340ca8105001e 0xac00880050012 0x10bc1e540038162 0x1e0498002800b)) (q (w 0x260c780ab0319 0x5e2ca80118136 0xe8400580b30005 0x66001800b9ae6) (w 0x218c3fc87bf0021 0x462ca80190006 0x13408383b300a1 0xf740be83d90542)))))) (q (q (q (q (q (w 0x1c402d831f0072 0x440d2886b18aa 0x21443fc88632056 0xc34380190f7e) (w 0xcca008c0070cca 0x5a00cc2d1069e 0x1dc03940178f7e 0x5c0d2886b00b6)) (q (w 0x218c43b902b0032 0x2c3df88510ff2 0x1c33280030022 0x252c4d8855a800f) (w 0x2e003852902a2 0x9ec0c780f900b9 0x357c0e78c81128e 0x14c402840118006))) (q (q (w 0x13408382a118fe 0x640c78bb50012 0x68418f4017833e 0xf6c4a3825110b2) (w 0x67c00b827907ba 0xa1a00bc5f7201a 0x2d3c083805109d2 0x251c0fb833705b6)) (q (w 0x218442583571162 0x5c3db884910ce 0x1a1c02280110032 0x4c1ec40118006) (w 0x110436e83a107b6 0x1a1c45d85a10b6e 0x9f413b807c8027 0x1bac078861a8033)))) (q (q (q (w 0x144000810f0c72 0x13400f84010037 0x8a43d38279031e 0x151c2b5854b0fee) (w 0x1fd409787f10032 0x1ff43fb8013015a 0x443d387f5025e 0x2e003800b0006)) (q (w 0x460018e4f0159 0x4232009c5131765 0x16840e884410876 0x27a00cc2871176) (w 0x9dc62a8e13080a 0x6dc150829d0032 0x2ecc04d80ad017e 0x1fd409787f71392))) (q (q (w 0x1a1c2fb80130f4e 0xc00580110cca 0x84003400b800e 0x2675080088023) (w 0x8e16883510665 0xf2c4f98531035d 0x8a4110851d1e42 0x24fc004804d020e)) (q (w 0x73c011818f1d42 0x396a014c0030136 0x41c101822907ce 0x63c5da893f009a) (w 0x26c015c1cf0a8e 0xa43e381a110de 0x11f2014c0030bee 0x1c743918705089a))))) (q (q (q (q (w 0x187424484190ae2 0xcbc19889a50cde 0xbe0838635038e 0x1441ac82030cdd) (w 0xbc0118285050e 0x28740c6804d020e 0x218442487b7031e 0x219c434809b0c6a)) (q (w 0x8e2fb80030052 0x25043488447191d 0xa60648153060e 0xa40e8801f18a9) (w 0x186c0c7818d036e 0x1fdc04d80298132 0x1ffc09787fd19ee 0x1e9c3f887f50336))) (q (q (w 0x1c00180110046 0x2874046402f8016 0x4e0098002806b 0x3a84004851d0055) (w 0x2633285f70136 0x258403e402b8006 0x17a4715809b0fe2 0x38201cc5f702a2)) (q (w 0x72431e861b01fe 0x437587f1049a 0x5c2000c7a703a2 0x7c209820307ce) (w 0xee62a8c7f050a 0xd3403e89db169d 0x41e58e2b0d06 0x1340db803b03a2)))) (q (q (q (w 0x19942fb818f031a 0x8143ff87f10f4e 0x26c3fb812f0fea 0x2c01780130072) (w 0x600385290006 0xb2005c1010b59 0x63c1108229038e 0xc04d8283050a)) (q (w 0xb642487b70606 0xd413d800b09d1 0x4181802d169e 0x218442487b70006) (w 0x24011400b8022 0xc0058011000e 0x1a1c01580168013 0x1c00581cf0012))) (q (q (w 0x722004c0030022 0x63c1148221009a 0x722005c283050a 0xc0c332803b053a) (w 0x5e3f887a70bee 0x1ff40cd8cf70051 0x2c02681b7002e 0x1ffc04d818f031a)) (q (w 0x1fd43f887a70606 0x2a00bc7f7025e 0x1fd43f883030136 0x7c2a5400b8fee) (w 0x1340db83cb0392 0x152a011c18f031a 0x8c13d827900e2 0x1a1c005829d169e)))))))) (q (q (q (q (q (w 0x1fd409787f7002e 0x4400487a70fe2 0x41818003000e 0x60a000c0031eae) (w 0x1fe400187f10f4e 0x260288286800f 0xc04d8015000d 0x502000c0130002)) (q (w 0x2eca003c37103c6 0x702005c09b0656 0x42443a8841167e 0x2ecc006812311de) (w 0x2a006c0b70016 0x5b47594011854a 0x4404d806b031a 0xca009c0030002))) (q (q (w 0x20c443180651e7a 0x2fc01b885110ea 0x2dc04d8bb31392 0x17c2ca80030026) (w 0x5e7c2804e8027 0x4600180110001 0x3c0bc8e551e15 0x154403688248047)) (q (w 0xd340278141068a 0x3a4079816d1dbe 0x1efc4288003031e 0x1842003c0070046) (w 0x3c08a834d126e 0x8c00688308047 0xc003818f01e6 0xa430c400790a2)))) (q (q (q (w 0x26c0038016801b 0x4c00180010022 0xea008c015000f 0x14740db801904ee) (w 0x1a7a009cea1017e 0x133c1b885850e8a 0xa6c079841b00da 0x464001800b1766)) (q (w 0x440038001001e 0x1b440ec8008801f 0x20f2004c2a11686 0x1d540b68797151a) (w 0x56010886910c2 0x5b40188b7b0f31 0x20bc3ab84010212 0x3a845d989c9017e))) (q (q (w 0x22ea00bc0030136 0x186c13b83d90d16 0x5041a5834d059a 0x4c0db803b038a) (w 0x3a8400a80170a3a 0x3cc05f829d0546 0x19945d989c90016 0xc2fb80210136)) (q (w 0x1c0008011001e 0xa1c2cc861a8017 0x7c00e80cb1ace 0x265a180090dd2) (w 0x22007c0bd050d 0x24ca004c09b1d42 0x25401280c7018a 0x187200ac18b031e))))) (q (q (q (q (w 0x1a00bc0c10186 0xa74009401d8042 0x2164437886709fa 0x26c75089c91766) (w 0x1d5403f87968027 0x212441e81f31e4a 0x186200fc09b1d42 0x209c28e819109b6)) (q (w 0x1e406c4023905e 0x26c750802300ca 0x2bb441340238006 0x1441f4025905e) (w 0x940328d690212 0x2d3c35e872b1696 0xa7415080230c72 0x26c75081f309fa))) (q (q (w 0xc5d989c9017e 0x17dc009801f044a 0x101400d40058006 0x6413b8c55004e) (w 0x147414e82a1036e 0x21a442e887109fa 0x3a8405f8013000a 0xca404d8bb31392)) (q (w 0x400e80030bee 0x160058011000e 0xfa424585c90a99 0x1ba4065893308fa) (w 0xa845a78b430e12 0x2cfc75084fd053a 0x72436a800e8027 0x3a8427e829d1686)))) (q (q (q (w 0x12bc2a1866c801f 0xa1c06589330c36 0x53c02c86e90026 0x63427e800f1686) (w 0x3e00a8017167e 0x1bb430d80ff07b1 0x7241e5863d076a 0x6dc14e803b03a2)) (q (w 0x21bc43381a109fa 0x2fc04d8ea110b2 0x13f2009cbb31392 0x3a8442488610012) (w 0x2ecc4e480bf0136 0x3c28e800c8013 0x54a006c6351d42 0x60463f81b703a2))) (q (w 0x34298852f109a 0x4c31a8b3f0012 0x2ecc4e48ea1017e 0x4400280210136) (w 0x419480030016 0xc0070bee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,46),(35,1490991),(165,100615649935474),(1497,385046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2553309 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x634079813b0295 0x26c00080031766 0x11c00140018006 0x2) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h64 h79 h95 h96 h97 h103 h107 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2553309 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),(R u39 Z1763 39),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R Z298 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z524 15),Z1287,(R u112 Z2371 112),Z3665⟩,⟨Z722,Z1452,Z2683,Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u98 Z1840 98),Z2946⟩,⟨(R (R Z348 u79 79) u103 103),(R u32 Z1187 32),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z594,(R u82 Z1329 82),Z2512,Z3797⟩,⟨(R u18 (R u1 Z838 1) 18),Z1500,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3960⟩⟩,⟨⟨⟨Z184,(R Z4129 u109 109),Z184,Z184⟩,Z1064,(R u34 Z1911 34),Z2978⟩,⟨(R u1 Z420 1),Z1227,Z2231,Z3415⟩,⟨(R u15 Z621 15),(R Z1388 u95 95),Z2597,Z3898⟩,⟨(R u82 Z914 82),Z1533,Z2762,Z4010⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4153,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R u40 (R u39 Z2014 39) 40),Z3016⟩,⟨(R Z483 u2 2),Z1259,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3524⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1411 32),Z2647,Z3918⟩,⟨Z951,(R u34 (R u1 Z1666 1) 34),Z2799,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z2907 u128 128)⟩,⟨(R u15 Z308 15),Z1156,(R u34 Z2119 34),Z3194⟩,⟨(R u15 Z530 15),(R u18 Z1296 18),(R u112 Z2465 112),Z3704⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2693,Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u39 Z1854 39),(R (R Z2959 u123 123) u125 125)⟩,⟨Z353,(R u32 Z1196 32),(R u98 Z2163 98),(R u127 Z3260 127)⟩,⟨Z606,Z1341,(R Z2538 u97 97),Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1504 32),Z2736,Z3984⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4141,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1072,(R u34 Z1924 34),Z2992⟩,⟨(R u1 Z426 1),(R Z1233 u96 96),Z2243,Z3488⟩,⟨(R u15 Z630 15),(R (R Z1392 u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3902⟩,⟨Z924,Z1545,Z2776,Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R u40 (R u39 Z2021 39) 40),Z3087⟩,⟨Z497,Z1265,Z2335,Z3553⟩,⟨Z698,Z1418,Z2655,Z3923⟩,⟨Z961,(R u34 Z1723 34),(R u127 Z2834 127),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u82 Z1008 82),(R u34 Z1801 34),Z2912⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1176 u95 95),(R u34 Z2131 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z541,(R u18 Z1306 18),(R u112 (R Z2483 u104 104) 112),Z3749⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1479,Z2697,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4120 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z1872,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z402 u104 104),(R u32 Z1202 32),Z2185,Z3319⟩,⟨Z613,Z1355,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R u82 Z901 82),Z1510,(R Z2750 u125 125),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4145,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2998⟩,⟨(R u65 Z441 65),Z1239,(R u112 Z2266 112),Z3495⟩,⟨(R u15 Z634 15),Z1398,Z2627,Z3910⟩,⟨Z936,(R Z1552 u96 96),Z2782,Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2070,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z510 u66 66),Z1273,Z2348,Z3598⟩,⟨Z706,Z1429,Z2670,(R Z3930 u109 109)⟩,⟨Z965,(R u98 Z1737 98),(R u127 Z2847 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4083 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u34 Z1813 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u39 Z319 39),(R Z1181 u95 95),(R u98 Z2148 98),Z3221⟩,⟨Z565,(R u82 Z1322 82),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3773⟩,⟨(R u112 Z821 112),(R (R Z1495 u95 95) u125 125),Z2719,Z3956⟩⟩,⟨⟨⟨Z172,(R Z4125 u109 109),Z172,Z172⟩,Z1057,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2969⟩,⟨Z406,Z1214,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3325⟩,⟨Z617,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 Z907 82),(R u32 Z1515 32),Z2755,Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4149,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u40 (R u39 Z1962 39) 40),Z3010⟩,⟨(R u65 Z449 65),Z1248,(R Z2273 u107 107),Z3505⟩,⟨Z652,Z1403,(R Z2642 u123 123),Z3914⟩,⟨Z941,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2789,Z4026⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,Z1132,Z2080,Z3113⟩,⟨(R u15 Z518 15),Z1282,(R u112 Z2367 112),Z3635⟩,⟨Z718,(R Z1441 u96 96),Z2679,Z3935⟩,⟨(R u18 Z971 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u40 Z2871 40),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R u39 Z1764 39),Z2889⟩,⟨Z300,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z525 15),Z1288,Z2375,Z3670⟩,⟨Z723,Z1453,Z2690,Z3941⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u98 Z1841 98),Z2947⟩,⟨(R (R Z350 u79 79) u103 103),(R u32 Z1190 32),(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z595,(R u82 Z1331 82),Z2513,Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R u32 Z1501 32),Z2727,Z3981⟩⟩,⟨⟨⟨Z185,(R Z4130 u109 109),Z185,Z185⟩,Z1065,(R u40 (R u34 Z1916 34) 40),Z2989⟩,⟨(R u1 Z421 1),(R Z1229 u96 96),Z2232,Z3417⟩,⟨(R u15 Z622 15),(R (R Z1389 u95 95) u123 123),Z2598,Z3899⟩,⟨(R u82 (R Z916 u66 66) 82),Z1534,Z2767,Z4011⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u40 (R u39 Z2015 39) 40),Z3017⟩,⟨(R Z484 u2 2),Z1260,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3525⟩,⟨Z671,(R u32 Z1412 32),Z2652,Z3920⟩,⟨Z952,(R u34 (R u1 Z1668 1) 34),Z2802,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z2909 u104 104) u128 128)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1159,(R u34 Z2122 34),Z3195⟩,⟨(R u15 Z531 15),(R u18 Z1299 18),(R u112 Z2468 112),Z3706⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2694,Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4117 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u39 Z1866 39),(R (R Z2960 u123 123) u125 125)⟩,⟨Z356,(R u32 Z1197 32),Z2166,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z607,Z1343,(R Z2539 u97 97),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1506,Z2739,Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4142,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,(R u98 Z1936 98),Z2994⟩,⟨(R u65 Z434 65),(R Z1234 u96 96),(R u112 Z2261 112),Z3489⟩,⟨(R u15 Z631 15),(R (R Z1393 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3904⟩,⟨Z926,Z1546,Z2778,Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2064,Z3091⟩,⟨Z498,Z1267,Z2336,Z3559⟩,⟨Z701,Z1423,Z2656,Z3924⟩,⟨Z962,(R u34 (R Z1729 u2 2) 34),(R u127 Z2837 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4063,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u34 Z1802 34),Z2920⟩,⟨(R u39 Z316 39),(R Z1177 u95 95),(R u34 Z2134 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z546,(R u18 Z1308 18),(R (R u112 Z2484 112) u128 128),Z3756⟩,⟨Z814,Z1481,Z2699,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4121 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z1877,Z2965⟩,⟨(R Z403 u104 104),Z1205,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3321⟩,⟨Z614,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u82 Z902 82),(R u32 Z1512 32),(R Z2751 u125 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4146,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),(R u98 Z1950 98),Z3001⟩,⟨(R u65 Z443 65),Z1242,(R u112 Z2267 112),Z3496⟩,⟨Z638,(R u32 Z1399 32),Z2630,Z3911⟩,⟨Z937,(R u32 Z1617 32),Z2783,Z4020⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4162,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1126,Z2074,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z512,Z1274,Z2349,Z3602⟩,⟨Z713,Z1430,Z2671,Z3932⟩,⟨Z966,(R u98 Z1739 98),(R u127 Z2850 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u98 Z1827 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1182,(R u98 Z2151 98),Z3222⟩,⟨Z575,(R u82 Z1323 82),Z2488,Z3774⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z1496 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3957⟩⟩,⟨⟨⟨Z173,(R Z4126 u109 109),Z173,Z173⟩,Z1058,Z1905,Z2971⟩,⟨(R u1 Z411 1),Z1215,Z2223,Z3327⟩,⟨Z618,Z1369,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u82 Z909 82),(R u32 Z1516 32),Z2756,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4150,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u40 (R u39 Z1965 39) 40),Z3012⟩,⟨(R u65 Z450 65),Z1251,Z2283,Z3506⟩,⟨(R (R Z666 u79 79) u109 109),Z1404,(R Z2644 u123 123),Z3915⟩,⟨Z948,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2793,Z4027⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,Z1135,Z2083,Z3117⟩,⟨(R u15 Z519 15),Z1283,(R u112 Z2368 112),Z3637⟩,⟨Z719,(R Z1442 u96 96),Z2680,Z3936⟩,⟨(R u18 Z972 18),Z1746,Z2872,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u39 Z1765 39),Z2898⟩,⟨(R u15 Z302 15),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3123 u128 128)⟩,⟨Z528,(R u18 Z1290 18),(R Z2380 u109 109),Z3697⟩,⟨(R u15 Z735 15),Z1455,Z2691,Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R Z1850 u104 104),Z2948⟩,⟨(R (R Z351 u79 79) u103 103),(R u32 Z1191 32),(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z599,(R u82 Z1332 82),Z2525,Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1502 32),Z2732,Z3982⟩⟩,⟨⟨⟨Z186,(R Z4131 u109 109),Z186,Z186⟩,Z1069,(R u40 (R u34 Z1917 34) 40),Z2990⟩,⟨(R u1 Z423 1),(R Z1230 u96 96),Z2233,Z3424⟩,⟨Z627,(R (R Z1390 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3900⟩,⟨Z917,Z1535,Z2768,Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u40 (R u39 Z2017 39) 40),Z3071⟩,⟨Z486,Z1262,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3546⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1413 32),Z2653,Z3921⟩,⟨Z953,(R u34 (R u1 Z1669 1) 34),Z2804,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z1799,(R (R Z2910 u104 104) u128 128)⟩,⟨(R u39 Z310 39),Z1167,(R u34 Z2125 34),Z3197⟩,⟨Z532,(R u18 Z1303 18),(R u112 Z2474 112),Z3742⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2695,Z3947⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R u39 Z1867 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u40 Z363 40),(R u32 Z1199 32),Z2172,Z3317⟩,⟨Z611,Z1344,Z2541,Z3823⟩,⟨(R u18 Z894 18),Z1507,(R Z2747 u125 125),Z3986⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4143,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u98 Z1937 98),Z2995⟩,⟨(R u65 Z437 65),Z1235,(R u112 Z2262 112),Z3491⟩,⟨(R u15 Z632 15),Z1394,Z2621,(R Z3907 u107 107)⟩,⟨Z934,(R Z1547 u96 96),Z2779,Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2065,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z506 u66 66),Z1268,Z2337,Z3560⟩,⟨Z702,Z1424,Z2664,Z3926⟩,⟨Z963,(R u98 Z1735 98),(R u127 Z2841 127),(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1010 82),(R u40 (R u34 Z1810 34) 40),Z2921⟩,⟨(R u15 Z317 15),(R Z1179 u95 95),(R u34 Z2137 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R (R Z560 u79 79) u107 107),(R u82 Z1316 82),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3765⟩,⟨(R u112 Z816 112),Z1490,Z2700,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4122 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1052,Z1888,Z2966⟩,⟨(R Z404 u104 104),Z1211,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3323⟩,⟨Z615,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u82 Z903 82),(R u32 Z1513 32),(R Z2752 u125 125),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4147,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R Z1955 u104 104),Z3003⟩,⟨(R u65 Z446 65),Z1245,(R u112 Z2268 112),Z3498⟩,⟨Z643,(R u32 Z1400 32),Z2633,Z3912⟩,⟨Z938,(R (R u32 (R (R Z1627 u16 16) u31 31) 32) u160 160),Z2787,(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z276,Z4163,Z276,Z276⟩,Z1129,Z2076,Z3111⟩,⟨(R u15 Z513 15),Z1277,(R Z2351 u48 48),Z3613⟩,⟨Z715,Z1436,Z2673,Z3933⟩,⟨Z967,(R u98 Z1740 98),(R Z2855 u103 103),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1828 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z329,(R u32 Z1184 32),(R u98 Z2152 98),Z3223⟩,⟨(R (R Z588 u16 16) u140 140),(R u82 Z1325 82),Z2499,Z3793⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1497 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3958⟩⟩,⟨⟨⟨Z174,(R Z4127 u109 109),Z174,Z174⟩,Z1059,(R u40 (R u34 Z1906 34) 40),Z2972⟩,⟨(R u1 Z414 1),Z1218,Z2226,Z3328⟩,⟨(R u15 Z619 15),Z1370,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u82 Z910 82),Z1525,Z2757,Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4151,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),(R u39 Z1971 39),Z3013⟩,⟨(R u65 Z452 65),Z1254,Z2294,Z3517⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1406 32),(R Z2645 u123 123),Z3916⟩,⟨Z949,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2794,Z4028⟩⟩,⟨⟨⟨Z289,Z4167,Z289,Z289⟩,Z1141,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨Z521,Z1285,(R u112 Z2369 112),Z3639⟩,⟨Z720,(R Z1446 u96 96),Z2681,Z3937⟩,⟨(R u18 Z974 18),(R u39 Z1751 39),(R u40 Z2875 40),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2906 u104 104) u128 128)⟩,⟨(R u15 Z305 15),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2117,Z3177⟩,⟨(R u15 Z529 15),(R u18 Z1293 18),(R u112 Z2462 112),Z3703⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2692,Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4114 u107 107) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z1852,Z2958⟩,⟨(R (R Z352 u79 79) u103 103),Z1192,(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨Z604,(R u82 Z1334 82),(R Z2537 u97 97),Z3810⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1503 32),Z2733,Z3983⟩⟩,⟨⟨⟨Z187,(R Z4132 u109 109),Z187,Z187⟩,Z1070,(R u34 Z1922 34),Z2991⟩,⟨(R u1 Z424 1),(R Z1232 u96 96),Z2239,Z3447⟩,⟨Z628,(R Z1391 u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3901⟩,⟨Z922,Z1536,Z2773,Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R u40 (R u39 Z2018 39) 40),Z3085⟩,⟨Z488,Z1264,Z2329,Z3550⟩,⟨(R (R Z695 u16 16) u142 142),Z1414,Z2654,Z3922⟩,⟨Z960,(R u34 Z1719 34),Z2805,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4061,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2911 u104 104) u128 128)⟩,⟨(R u15 Z314 15),Z1168,(R u34 Z2128 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z536,(R u18 Z1305 18),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3745⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1478,Z2696,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4119 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R u39 Z1868 39),(R Z2962 u123 123)⟩,⟨(R Z401 u104 104),(R u32 Z1200 32),Z2174,Z3318⟩,⟨Z612,Z1349,(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨(R u18 (R Z900 u2 2) 18),Z1509,(R Z2748 u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z194,Z4144,Z194,Z194⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2997⟩,⟨(R u65 Z440 65),Z1236,Z2265,Z3493⟩,⟨(R u15 Z633 15),(R u32 Z1395 32),Z2624,(R Z3908 u109 109)⟩,⟨Z935,(R Z1548 u96 96),Z2781,Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2067,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z509 u66 66),Z1271,Z2339,Z3582⟩,⟨Z704,Z1428,Z2665,(R Z3929 u107 107)⟩,⟨Z964,(R u98 Z1736 98),(R u127 Z2843 127),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4081 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u40 (R u34 Z1811 34) 40),Z2922⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1180 u95 95),(R u98 Z2145 98),Z3220⟩,⟨(R (R Z564 u79 79) u107 107),(R u82 Z1319 82),(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3771⟩,⟨(R u112 Z818 112),(R Z1494 u95 95),Z2707,Z3955⟩⟩,⟨⟨⟨Z139,(R Z4123 u107 107),Z139,Z139⟩,Z1053,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2968⟩,⟨(R Z405 u104 104),Z1212,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3324⟩,⟨Z616,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u82 Z906 82),(R u32 Z1514 32),Z2753,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u40 (R u39 Z1959 39) 40),Z3004⟩,⟨(R u65 Z447 65),Z1247,Z2269,Z3500⟩,⟨Z650,(R u32 Z1401 32),(R Z2641 u123 123),Z3913⟩,⟨Z940,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2788,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z282,Z4164,Z282,Z282⟩,Z1130,Z2077,Z3112⟩,⟨(R u15 Z517 15),Z1280,(R Z2355 u48 48),Z3632⟩,⟨Z717,Z1440,Z2678,Z3934⟩,⟨Z970,(R u98 Z1742 98),Z2859,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u98 Z1839 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z332,Z1186,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z590 u16 16) u140 140),(R u82 Z1328 82),Z2511,Z3795⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1499 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3959⟩⟩,⟨⟨⟨Z176,(R Z4128 u109 109),Z176,Z176⟩,Z1063,(R u34 Z1910 34),Z2977⟩,⟨(R u1 Z417 1),Z1224,Z2227,Z3375⟩,⟨(R u15 Z620 15),Z1381,Z2594,Z3896⟩,⟨(R u82 Z912 82),Z1532,Z2761,Z4009⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3015⟩,⟨Z455,Z1256,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3521⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1407 32),(R Z2646 u123 123),Z3917⟩,⟨Z950,(R u34 (R u1 Z1663 1) 34),Z2795,Z4029⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1150 u31 31) u151 151),Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨Z522,Z1286,(R u112 Z2370 112),Z3641⟩,⟨Z721,Z1447,Z2682,Z3938⟩,⟨(R u18 Z981 18),(R u39 Z1752 39),(R u40 Z2878 40),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
