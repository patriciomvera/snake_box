import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2084175 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138554706460786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 102158438002440724053245970) (lf 138555110105330)) (node (lf 3154239499) (lf 3825639445) (lf 119311441764505) (lf 3211569)) (node (lf 118207768879239) (lf 68723839311901) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 13691871370) (lf 1941613) (lf 138550679928886))) (node (node (lf 11208351879) (lf 26391433527334) (lf 16443416787) (lf 136905574121688)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 9150593986187708924056) (lf 3211591)) (node (lf 101715631349911) (lf 827469) (lf 57731273482279) (lf 10469507100)) (node (lf 352291) (lf 15906513101) (lf 131957302051020) (lf 15435874368))) (node (node (lf 1006739467) (lf 35737416605713) (lf 48384350666774) (lf 139104127525053)) (node (lf 12013707411) (lf 12416639129) (lf 8389369933) (lf 3244397)) (node (lf 3959644171) (lf 127008023044231) (lf 66527500755017) (lf 15033172003)) (node (lf 15503581351) (lf 7583965261) (lf 132506990543024) (lf 126458199326806))) (node (node (lf 13624500363) (lf 63225878437907) (lf 53332287348809) (lf 3227925)) (node (lf 1237015) (lf 102816351084699) (lf 1135030266232471708) (lf 102264245534736)) (node (lf 103914654638235) (lf 13490512009) (lf 59930565173323) (lf 128654538260526)) (node (lf 1908921) (lf 123709085524113) (lf 133605831098546) (lf 16241279077)))) (node (node (node (lf 9799024774) (lf 3288703019) (lf 133055135768722) (lf 2039929)) (node (lf 385039) (lf 7852171285) (lf 136903762043081) (lf 3277107)) (node (lf 819738705199775878) (lf 16912982202) (lf 106994141352965631956762658) (lf 123155503644696)) (node (lf 213006) (lf 6241755211) (lf 68726792478797) (lf 123157785346106))) (node (node (lf 13356032135) (lf 97318524510351) (lf 14564368533) (lf 1121530463204868280)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 5570650139) (lf 3211609)) (node (lf 6789122479188201341064) (lf 1745101) (lf 56631426072614) (lf 10469810204)) (node (lf 827437) (lf 15906480269) (lf 62129722695761) (lf 16643981376))) (node (node (lf 2885902347) (lf 11216124835161333661712) (lf 119311441748119) (lf 139104060407996)) (node (lf 14161207443) (lf 136351858475160) (lf 68725987057741) (lf 3178869)) (node (lf 3959644171) (lf 126458200121478) (lf 136905372803303) (lf 16107044899)) (node (lf 100617059360903) (lf 5436416017) (lf 64329148555347) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 48934106505241) (lf 3195173)) (node (lf 5838675991) (lf 102816283967642) (lf 1843297) (lf 123154966773776)) (node (lf 121506572230797) (lf 15638143177) (lf 59380809351210) (lf 138550143057966)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 66528306159669) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 6241820755) (lf 66527500640313)) (node (lf 95667176464522) (lf 31339772698647) (lf 123709622493337) (lf 3350935)) (node (lf 963870385950048390) (lf 4362567736) (lf 16242229475) (lf 131951596797976)) (node (lf 123705863938201) (lf 7315628109) (lf 110016382146554406048989228) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 96768768688270) (lf 9003002018649834406036) (lf 68726792364093)) (node (lf 1812127763) (lf 35737953558581) (lf 5503533082) (lf 3309923)) (node (lf 7969822190145161576584) (lf 6912811079) (lf 127558852821190) (lf 133051376877596)) (node (lf 30239724199943) (lf 5436399631) (lf 62129655578672) (lf 15435874371))) (node (node (lf 10403029131) (lf 16174686353) (lf 14430134471) (lf 3227907)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 123709890928797) (lf 3252619)) (node (lf 102265051635858) (lf 7047028807) (lf 16712016103) (lf 100067235512366)) (node (lf 1450151) (lf 62128917192781) (lf 63228495937586) (lf 128657893703776))) (node (node (lf 112160656171146) (lf 102266796662930) (lf 66526426865689) (lf 3326245)) (node (lf 5838659603) (lf 35738222026781) (lf 6510313552) (lf 131951059927056)) (node (lf 121508719763613) (lf 1663051) (lf 130307900334251) (lf 117659958689846)) (node (lf 58827026554891) (lf 1728595) (lf 68727597867061) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 26941189349415) (lf 7852499029) (lf 66527433523256)) (node (lf 26939175854093) (lf 30790016876566) (lf 136904298930329) (lf 3260741)) (node (lf 396347555212083208) (lf 614467) (lf 893029) (lf 10469269532)) (node (lf 123156108116120) (lf 14832738507) (lf 132507057873101) (lf 548928))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 48934106488855) (lf 68726725247036)) (node (lf 5570256915) (lf 35737953542169) (lf 8389402717) (lf 3228009)) (node (lf 237595) (lf 6912794631) (lf 127008761233574) (lf 12214255651)) (node (lf 10847144907794593103878) (lf 5369282574) (lf 132507057856689) (lf 16643981379))) (node (node (lf 11476787339) (lf 63225610018867) (lf 1777753) (lf 3326211)) (node (lf 117108525703317) (lf 32989308600346) (lf 139103053717661) (lf 85771570872336)) (node (lf 51131384569883) (lf 5973286921) (lf 16175145161) (lf 117659421818926)) (node (lf 1515697) (lf 132506252353741) (lf 133605898215603) (lf 138553498501216))) (node (node (lf 1140973575) (lf 3825639475) (lf 66526426767385) (lf 3162411)) (node (lf 84023517546404981246148614) (lf 35738221977629) (lf 15101304993) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 614411) (lf 129758144512170) (lf 128655075131446)) (node (lf 90068884532266470469812234) (lf 7718232147) (lf 139104933028083) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 102266259726474) (lf 133605092925651) (lf 136355885498580)) (node (lf 122891) (lf 7852204085) (lf 123709622509769) (lf 3244337)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 1859683) (lf 10201071640)) (node (lf 8117414157133615890572) (lf 15705137290) (lf 68727060930667) (lf 12482773050))) (node (node (lf 13355835527) (lf 26391433527310) (lf 14295916693) (lf 136905574121656)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 6241804363) (lf 3342663)) (node (lf 119307817394325) (lf 11953940565911115726914) (lf 57181517660230) (lf 10469531676)) (node (lf 417827) (lf 14027432077) (lf 138554371817676) (lf 15704342592))) (node (node (lf 1812062219) (lf 62126769446957) (lf 47834259308566) (lf 139104597410012)) (node (lf 14161191059) (lf 16711622839) (lf 8389369885) (lf 3309933)) (node (lf 221195) (lf 126458200129735) (lf 66528037642313) (lf 827427)) (node (lf 12282290311) (lf 5436448785) (lf 132506722107568) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3277077)) (node (lf 1677910035) (lf 103366643826858) (lf 1135030266232406172) (lf 9664200720)) (node (lf 121506840682651) (lf 14564335817) (lf 59930565173291) (lf 131953073193006)) (node (lf 1908873) (lf 132505178546321) (lf 2007157) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 133055269986450) (lf 66528306077785)) (node (lf 96216999387275) (lf 1499191) (lf 119311441666201) (lf 3309875)) (node (lf 963853893275631750) (lf 16912982172) (lf 106994141370980030466244642) (lf 10201374744)) (node (lf 180238) (lf 7315497035) (lf 68726792478765) (lf 12483076154))) (node (node (lf 7305658333200028598407) (lf 96218744414351) (lf 16443482325) (lf 2072701)) (node (lf 7674638256168252833928) (lf 101167352037526) (lf 6174687306) (lf 3318163)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 128108608643271) (lf 126454307012636)) (node (lf 827445) (lf 8707854109071898132620) (lf 62129722499121) (lf 16912449600))) (node (node (lf 5033385995) (lf 11879702673) (lf 14564384967) (lf 3162371)) (node (lf 12013756563) (lf 1531963) (lf 53332555702301) (lf 3277173)) (node (lf 102814874558611) (lf 1646665) (lf 132506789404873) (lf 16241279011)) (node (lf 127005875364007) (lf 7584096337) (lf 63779392733266) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 66526426882073) (lf 3227941)) (node (lf 47830433718279) (lf 1548349) (lf 53332555800657) (lf 9664503824)) (node (lf 121508719730843) (lf 14564270217) (lf 59380809154602) (lf 102266795671606)) (node (lf 58827831877675) (lf 1080978823225868432) (lf 68727329415253) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 7315365933) (lf 7852433491) (lf 66528238960728)) (node (lf 95667176464518) (lf 30239992635415) (lf 136903762026649) (lf 3178821)) (node (lf 1253401) (lf 4362567728) (lf 16242262243) (lf 133051108442136)) (node (lf 123705863938193) (lf 7315496973) (lf 110016824868412175078228012) (lf 133053390143546))) (node (node (lf 10268778631) (lf 96768768655502) (lf 1761367) (lf 68727262249052)) (node (lf 3422740499) (lf 35737953558553) (lf 1810525) (lf 3342691)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 127558852821158) (lf 136349911810076)) (node (lf 56628540203047) (lf 5033746447) (lf 62129655382064) (lf 15704342595))) (node (node (lf 11476770955) (lf 131953275027600) (lf 14430134423) (lf 3260675)) (node (lf 10182981059645284720658) (lf 32439015923739) (lf 139103322218701) (lf 3187075)) (node (lf 102265051635850) (lf 5973352521) (lf 15638257865) (lf 102266258800686)) (node (lf 1515687) (lf 62128917192777) (lf 134706483716307) (lf 131956428636256))) (node (node (lf 1171471) (lf 133053390700723) (lf 66526963769417) (lf 3162407)) (node (lf 3691175943) (lf 68723839311931) (lf 6510280784) (lf 133050571571216)) (node (lf 121506572181645) (lf 630859) (lf 130307900137643) (lf 123157516910646)) (node (lf 58827831861259) (lf 5839167571) (lf 112434528969722038816768052) (lf 133056611369066)))) (node (node (node (lf 10134560903) (lf 26941189349391) (lf 7852433429) (lf 136905641238745)) (node (lf 360314359609671688) (lf 30239925518358) (lf 136903761928345) (lf 3293509)) (node (lf 84122774184073) (lf 680003) (lf 958565) (lf 95667980976156)) (node (lf 123156108116112) (lf 15906480331) (lf 139104127639757) (lf 14362001472))) (node (node (lf 13490069641) (lf 35737416622097) (lf 47834326425623) (lf 139104664527069)) (node (lf 5570453523) (lf 66524816023605) (lf 6510321693) (lf 3260777)) (node (lf 3959660571) (lf 98531217821732469624815622) (lf 1908841) (lf 12482723875)) (node (lf 10847144912192639614982) (lf 4966629390) (lf 132507057660081) (lf 16912449603))) (node (node (lf 13624270987) (lf 63225878454323) (lf 53332287348821) (lf 3350935)) (node (lf 85772108734610) (lf 32438948806682) (lf 139103053652125) (lf 9663963152)) (node (lf 414364153013288980) (lf 14027399367) (lf 16712016073) (lf 123156980039726)) (node (lf 1450121) (lf 123709085556881) (lf 134156727894226) (lf 15435874405))) (node (node (lf 3154255887) (lf 4094074931) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 100615582834835) (lf 68723839311925) (lf 15101272273) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 7181262859) (lf 129758144315562) (lf 131953610063926)) (node (lf 102816082649227) (lf 5839151123) (lf 136905641320661) (lf 136355548954736))))) (node (node (node (node (lf 1204359) (lf 128654538793098) (lf 133605092909203) (lf 138554908754132)) (node (lf 3154239495) (lf 4094074901) (lf 136904298930391) (lf 3309873)) (node (lf 118209782145171) (lf 139100906021021) (lf 63229100089443) (lf 10201096216)) (node (lf 1812127759) (lf 1679437) (lf 62129722712141) (lf 12482797626))) (node (node (lf 11208417415) (lf 26391433494542) (lf 14832836821) (lf 136905573990584)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 6241804315) (lf 3162451)) (node (lf 119307280490633) (lf 1679561) (lf 57181517660198) (lf 117658213859356)) (node (lf 811043) (lf 15906611405) (lf 138554573168844) (lf 16107044928))) (node (node (lf 2885804043) (lf 62126769446929) (lf 14564384979) (lf 139104597409980)) (node (lf 10403111059) (lf 136901614297241) (lf 68725987057749) (lf 3342701)) (node (lf 483355) (lf 117661167575174) (lf 13282160193960349040712) (lf 15435874339)) (node (lf 15503646887) (lf 6510223433) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 9887652997286160605194) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3211543)) (node (lf 1677910023) (lf 103366643826842) (lf 1843415) (lf 9664225296)) (node (lf 103914386186389) (lf 15638077641) (lf 58830516477995) (lf 133052584837166)) (node (lf 1044936280432230536) (lf 132506252353681) (lf 68727597867123) (lf 16912449637)))) (node (node (node (lf 1006706695) (lf 7315234859) (lf 1744981) (lf 66528306077753)) (node (lf 96216999387271) (lf 31339772796967) (lf 136903762043033) (lf 3211577)) (node (lf 963870386017198226) (lf 35738222010417) (lf 133606435250403) (lf 126454038577176)) (node (lf 1745010702) (lf 6241787981) (lf 68727060930637) (lf 126456320278586))) (node (node (lf 1122313) (lf 792729753094504590) (lf 14832803989) (lf 68727329366109)) (node (lf 1204243) (lf 100617260679318) (lf 6174687258) (lf 3162467)) (node (lf 7969822190145161576596) (lf 1630279) (lf 128108608643239) (lf 128653330300956)) (node (lf 1315106070263595042) (lf 5436432455) (lf 62129454063665) (lf 14362001475))) (node (node (lf 5033517067) (lf 16174686383) (lf 14564384919) (lf 3187075)) (node (lf 14161240211) (lf 33539064487979) (lf 68725987057693) (lf 3309941)) (node (lf 102814874558603) (lf 5436416071) (lf 16175145191) (lf 16643981347)) (node (lf 127005338427527) (lf 6510223377) (lf 63779392733234) (lf 15033213024))) (node (node (lf 85771571798154) (lf 133602945163411) (lf 66526963769429) (lf 3260709)) (node (lf 47832447000599) (lf 35738222026805) (lf 53332488683600) (lf 126453501706256)) (node (lf 88521223348365) (lf 15638012041) (lf 58830449360938) (lf 12214337590)) (node (lf 32438747488267) (lf 1080987069898653840) (lf 68727329415221) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 7315234829) (lf 6241853525) (lf 66528238960696)) (node (lf 95667109314694) (lf 30790016974886) (lf 136904298930377) (lf 3195205)) (node (lf 48932092846103) (lf 4362534960) (lf 827491) (lf 136349643374616)) (node (lf 123705863905425) (lf 3984911095072614334476) (lf 110016824881924623227781164) (lf 136351925076026))) (node (node (lf 13490004103) (lf 96218677297294) (lf 48934106587207) (lf 68727262249020)) (node (lf 5570224147) (lf 66524816023607) (lf 6510321749) (lf 3178857)) (node (lf 1269787) (lf 6912925767) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 56628003266567) (lf 5369315398) (lf 62129386946608) (lf 16107044931))) (node (node (lf 13624254603) (lf 1466419) (lf 14430036119) (lf 3285391)) (node (lf 10182981059645553156114) (lf 32989308665898) (lf 123709890863261) (lf 3219847)) (node (lf 102264984453258) (lf 7047094345) (lf 136905372803273) (lf 11677466670)) (node (lf 1368201) (lf 53331750363153) (lf 134706483716275) (lf 133055940280416))) (node (node (lf 1140973579) (lf 133053122240658) (lf 53332287234073) (lf 3309863)) (node (lf 5838659591) (lf 68723570860085) (lf 15101305049) (lf 136349106503696)) (node (lf 121508719730837) (lf 7181279307) (lf 129207851638955) (lf 12214640694)) (node (lf 90067113590792198824411146) (lf 63227757764691) (lf 112434676543674628493180980) (lf 136355146301546)))) (node (node (node (lf 13355786375) (lf 26941189316623) (lf 14564368595) (lf 136905641238713)) (node (lf 79724190736521) (lf 101717107957927) (lf 9150593986187843240136) (lf 3342661)) (node (lf 101715094462613) (lf 811075) (lf 1892455) (lf 100066027552796)) (node (lf 123156108083344) (lf 13758980237) (lf 139104396091597) (lf 15033172032))) (node (node (lf 13490135177) (lf 62126769446959) (lf 48384350765126) (lf 139104664527037)) (node (lf 10134659219) (lf 66524816023577) (lf 8389369941) (lf 3342697)) (node (lf 3959644179) (lf 127008023060679) (lf 66528037642343) (lf 524323)) (node (lf 12282355879) (lf 1712209) (lf 132506990739664) (lf 123159664394326))) (node (node (lf 11476885643) (lf 32439284424723) (lf 66526426882133) (lf 3326217)) (node (lf 116558434312338) (lf 103916399648939) (lf 1135030266232471756) (lf 95667175669776)) (node (lf 414364153013288972) (lf 14564270279) (lf 1117024664621465800) (lf 11677769774)) (node (lf 1908913) (lf 132505178579089) (lf 134156727894194) (lf 15704342629))) (node (node (lf 139279) (lf 7852171315) (lf 123709622509781) (lf 3309867)) (node (lf 118207768879251) (lf 35738221912093) (lf 15101272225) (lf 95667712540696)) (node (lf 8117414157133615939732) (lf 7181262859) (lf 1062978719843958954) (lf 133053121708086)) (node (lf 129205167055019) (lf 63227757748243) (lf 139104664576213) (lf 138554572243056))))) (node (node (node (node (lf 1204363) (lf 128655344099466) (lf 117661972979858) (lf 138555110105300)) (node (lf 122887) (lf 7852236853) (lf 123709622509721) (lf 3162419)) (node (lf 118209782145159) (lf 12685099164) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 213014) (lf 5436448843) (lf 62129722712109) (lf 117660227125306))) (node (node (lf 13355901063) (lf 25841342136334) (lf 16443449557) (lf 136904768684216)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 6241738779) (lf 3277139)) (node (lf 119309428007061) (lf 1745097) (lf 57181517430822) (lf 123155772080156)) (node (lf 434221) (lf 14832738445) (lf 1974385) (lf 16241279040))) (node (node (lf 5033287691) (lf 11216124826914795126800) (lf 119311441748167) (lf 139104597278908)) (node (lf 12013723795) (lf 16711622809) (lf 53332555767837) (lf 3285391)) (node (lf 3959644179) (lf 126457260597382) (lf 13282196226605860028488) (lf 15704342563)) (node (lf 15503515783) (lf 7583965257) (lf 1990771) (lf 133055269191766))) (node (node (lf 9887797121270329483274) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3178789)) (node (lf 3691192343) (lf 103366643761306) (lf 1835222) (lf 117657408552976)) (node (lf 121506572230805) (lf 14027399305) (lf 59380809351242) (lf 136351119769646)) (node (lf 1400875) (lf 1080987069898653896) (lf 66528306159701) (lf 128658296356966)))) (node (node (node (lf 4764803079) (lf 4094042157) (lf 5973385299) (lf 66528305946681)) (node (lf 79174434898054) (lf 31339772796951) (lf 136904298930389) (lf 3277117)) (node (lf 963870386017198214) (lf 35738154893360) (lf 15705358563) (lf 128653061865496)) (node (lf 88521223381137) (lf 7315529805) (lf 68727060930605) (lf 128655343566906))) (node (node (lf 1188989885655097350) (lf 96768768688294) (lf 16443416725) (lf 68727329366077)) (node (lf 1812111379) (lf 1515577) (lf 6174621722) (lf 3260771)) (node (lf 7969822186296669536392) (lf 5839069255) (lf 127008828350631) (lf 131951865233436)) (node (lf 1368103) (lf 5436432399) (lf 62129655578704) (lf 15033172035))) (node (node (lf 9597722763) (lf 132503030849681) (lf 119311441649815) (lf 3195139)) (node (lf 14161436819) (lf 33539064487963) (lf 139103322218709) (lf 3342709)) (node (lf 85772310036618) (lf 5973286983) (lf 136904835915977) (lf 16912449571)) (node (lf 127005875298439) (lf 7583965201) (lf 63779392602162) (lf 126458870415456))) (node (node (lf 112159850864778) (lf 133603213598867) (lf 53332287332377) (lf 3309861)) (node (lf 3691175955) (lf 35738222026797) (lf 6510313560) (lf 128652524994576)) (node (lf 103914654638229) (lf 8560262142083443769480) (lf 130307900334283) (lf 12214362166)) (node (lf 58827831894059) (lf 1080987069898621072) (lf 68727597867093) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 7852466261) (lf 66528238829624)) (node (lf 1187857) (lf 30790016974870) (lf 123709622395033) (lf 3227973)) (node (lf 396347555212083220) (lf 581699) (lf 860261) (lf 138548666662936)) (node (lf 88521156264080) (lf 14027432139) (lf 139104396091627) (lf 138550948364346))) (node (node (lf 10268844169) (lf 1450033) (lf 48934106587159) (lf 68727262117948)) (node (lf 3422773267) (lf 66524279136281) (lf 6510321741) (lf 3211625)) (node (lf 3959660571) (lf 5839052807) (lf 127558852591782) (lf 11677319203)) (node (lf 10846928735012479320070) (lf 5369315342) (lf 132507057856721) (lf 16241279043))) (node (node (lf 10403045515) (lf 32439284441139) (lf 972895731106496662) (lf 3293443)) (node (lf 86321931657363) (lf 32989308665882) (lf 139103322218653) (lf 83572547584016)) (node (lf 1286173) (lf 7047159881) (lf 16712081641) (lf 11677491246)) (node (lf 1908903) (lf 62128917192721) (lf 134706483585203) (lf 136354475212896))) (node (node (lf 1140973575) (lf 133053390676114) (lf 66526963769369) (lf 3326247)) (node (lf 5838921751) (lf 68723570860061) (lf 15101305041) (lf 138548129792016)) (node (lf 121508719730829) (lf 876619) (lf 129758144512202) (lf 126456051843126)) (node (lf 90068884478223274941366282) (lf 7718215763) (lf 112434676557187076642734132) (lf 138554169589866)))) (node (node (node (lf 10134610055) (lf 216198623455920142) (lf 14832804051) (lf 136905641107641)) (node (lf 88520417992841) (lf 101717107957911) (lf 9150562459341049888920) (lf 3162439)) (node (lf 119307280507029) (lf 827465) (lf 57731273482311) (lf 102265050841116)) (node (lf 319523) (lf 14832771277) (lf 138554573168874) (lf 827456))) (node (node (lf 1138699) (lf 62125695688721) (lf 48384350765078) (lf 139104664395965)) (node (lf 10403094675) (lf 11511308765289750364184) (lf 6241820701) (lf 3178861)) (node (lf 221203) (lf 118210990497927) (lf 62129454243913) (lf 14362001443)) (node (lf 11745419399) (lf 6510223437) (lf 132506990739632) (lf 14362124374))) (node (node (lf 13624369291) (lf 63225878470707) (lf 48934106603545) (lf 3244301)) (node (lf 116558702747794) (lf 103916399583387) (lf 1008927826794610844) (lf 100065222246416)) (node (lf 88521223397525) (lf 15638012103) (lf 1925227) (lf 126455514972206)) (node (lf 1515657) (lf 132506252353737) (lf 134156727763122) (lf 16107044965))) (node (node (lf 3154255887) (lf 4094107701) (lf 136903762043093) (lf 3178801)) (node (lf 100615582834823) (lf 68723839311917) (lf 15101206689) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 129207784521898) (lf 136351656640566)) (node (lf 129204361715851) (lf 7718199315) (lf 139104933028053) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d52402c5190b25 0x1b8a403c23f048a 0x201e40386dd047a 0x148a404c3cb0769) (w 0xcaa405c317063a 0xcb4291480d86c6 0x204640385b4901f 0x1f5a409c07b0445)) (q (w 0x1c3240ac7cf0a7a 0x206629e881788ee 0x1fec3e984770e21 0x20760a281869037) (w 0x314172481f8f2a 0x1fb440b87ce9043 0x208e09a82e4902f 0x1282412c2450629))) (q (q (w 0x1434298482786c6 0x20ae245832a9053 0x185a416c53d0c25 0x1aac337482f857a) (w 0x20c619181ad0d36 0xab4419c1d3054d 0x20de15782a6906b 0x16d241cc3971019)) (q (w 0xeac195483b8a7a 0x20fe0a28188907b 0x164c34b86d10d81 0x7f411a45938646) (w 0x210e0f382e69083 0x211607f81c90555 0xb8a423c5d30aed 0x8f418a484984d6)))) (q (q (q (w 0x213625d872e9097 0x2042427c0e1054d 0x7bc11148518a7a 0x215630885b490a7) (w 0x2242bc31509e6 0x1b4c343485984de 0x1a1e0d682650cce 0x18d242dc2b50529)) (q (w 0xd1a17ac5f105ea 0xbac411485d86b6 0x217e073818a9047 0x1e72430c2f30621) (w 0x165c2de48638322 0x197c368866090cb 0x219e0e585328cc3 0x189a434c48d0c4d))) (q (q (w 0x17e42ef486b8932 0x1eac182878290db 0x21c62aa862090df 0x22439c2c10251) (w 0x1f6243ac14b029a 0xcaa43bc789060a 0x20aa43cc4d3099e 0x1c0a8482b8902)) (q (w 0x95416b415182a6 0x180c1d0864282a7 0x314088487b8656 0x1dc415a87c890fb) (w 0x72c156487f8f36 0x220e24686249103 0x1dcc3ce82b50fad 0x1a3436a8668910b))))) (q (q (q (q (w 0x1954344468d835a 0xc8a32ac66d04ce 0x196c33848878d26 0x15c11a465b835a) (w 0x22262fc86248ce3 0xb8a445c1d70c4d 0x22446c2e500ba 0x8ba447c75b03f6)) (q (w 0x7f42bd489183fa 0x22562fc85dc9127 0x178244bc50d0af1 0x17e431048998a1a) (w 0x1f142a487c09137 0x227e2ce85c0913b 0x22860e0854d0a6d 0x8d2451c1cb0a6d))) (q (q (w 0xfe43f548a58396 0xbcc1788734914f 0x22ae18083129153 0x22b63d4853d0f49) (w 0x1da2457c3f90f4d 0x149a458c71b0602 0x1a3415f48b38a7a 0x19c417342bf8fc6)) (q (w 0x14143e8467183f6 0x22d609c87268d1b 0x170a45bc1fb0461 0x75c2e1485d90ba) (w 0x3ec13482a69173 0xd8c1b485c29177 0x17c2bd8512917b 0x1d642318766917f)))) (q (q (q (w 0x1c9c26187d89183 0x23161d085a49187 0x282463c23b0629 0x168a464c05300b2) (w 0x232e2e185bf0742 0x17043fc48cd83c2 0x2346369864a919f 0x234e0d680010cce)) (q (w 0x185a46ac53b0c29 0x10a406f48d788ee 0x236e15a87a291b3 0x192e326864b0001) (w 0x173a326c5e30c69 0xbac18848dd8bca 0xacc15a871491bf 0x1e540f7876691c3))) (q (q (w 0x1d4415a875491c7 0x239e179879c91cb 0x89a474c2eb1085 0x179431b48eb8366) (w 0x23be281857691db 0x14a2478c2b711ad 0x17c2bf48f38366 0x148414a48f580ba)) (q (w 0x16402d857e91ef 0x23ee15a831491f3 0x15e247ec53d0c31 0x10ac26f48ff8b2e) (w 0x178c17586469203 0x24162cb86429207 0x180a483c25f0ba1 0x178c3234909884e)))))) (q (q (q (q (q (w 0x97c16b490b8966 0x243e0f7856a921b 0x8ca488c5bb0b41 0x14142b649138496) (w 0x245e2c08648922b 0xdac0f2491985d6 0x246e2a585bc86d7 0xa5229ac1af0a69)) (q (w 0x16042de491d8366 0x1a4c36986a4923f 0x248629d85228d4b 0x248e1b0835f03c9) (w 0x1bc2492c5c30f49 0x8f4493c7630476 0x201c4934929842e 0x24ae2c18638924f))) (q (q (w 0x16ca496c2b70f51 0x7742e0492f8b06 0x125419549318b7a 0x24d612a82ac9267) (w 0x185a49bc6050c41 0x784312493988d6 0x178c30a493b8c42 0x44688692927b)) (q (w 0x97446946938646 0x18fc30348d184ae 0x25061ef832a927f 0xab24a1c5030bb9) (w 0x9ac174494584d6 0x252611b85c4928f 0x1f024a5c4270c85 0xec195494d8366)))) (q (q (q (w 0x25461ae8344929f 0x1386270832909c5 0x176a271c26b1069 0x122431049538856) (w 0x191c3b449558ab6 0x195632a81ac92af 0x256608281070011 0x106c1c982151061)) (q (w 0x57431b86390576 0x61a10ac31102b6 0x9ac2f0439381d2 0x25762f2861692b7) (w 0x1a4a4afc4b90955 0x8524b0c37306f2 0x14da4b1c3010272 0x176a4b2c36506b6))) (q (q (w 0xc0418849678a1a 0x25ae2eb860292d3 0x17424b6c3a50b45 0x184a4b7c56d05a6) (w 0x160c2b349718bc6 0x25d62a485c292e7 0x1a4a4bbc145095d 0x14a24bcc3fb07e6)) (q (w 0x1aac33a897b836e 0x3d44bec0010cae 0x110c0788379066a 0xee4009853f12f2) (w 0xde419a85290a46 0x1244195497f86e6 0x14ec2e14981892e 0xaf418a8619046e))))) (q (q (q (q (w 0x24ce24789329307 0x12ba4a0c3d91281 0x16f24c2c3770272 0xddc2b6498792da) (w 0x262e03e81889313 0x263629e84770c31 0x185a4c7c4b9095d 0x2240c44991855e)) (q (w 0x19be33781ac9327 0x105c14382ff1061 0x17724cac6330c72 0xf4c2d7499784d6) (w 0x18f42d2453f8a7e 0x9c40e882e70b86 0x14cc2ed85e1038a 0xc9c1af835b080e))) (q (q (w 0x26662868579068a 0x14e24cdc3cb0b5d 0x267e298899d83ae 0x12e431949a18a1a) (w 0x178c2fe87691347 0x176c3ad832b134b 0x266422884e5067a 0xdfc02f85811342)) (q (w 0x1c286857f0af2 0x178410082709333 0x2666003850d1332 0x39c22b84810df9) (w 0xadc08c49a781c2 0x1d444d386fd08ee 0x26ae12a82969353 0x62c03e80370db9)))) (q (q (q (w 0x269c01689a9135b 0x139c3a88999068e 0x26ac2ef402d8eb6 0x39c22b84271353) (w 0x26be23584409357 0x39c4d58759066a 0x26643af80070212 0x26ae3a886fd056e)) (q (w 0x1c6c4d8c139030d 0x26ca4dac0d91367 0x26de4da8133031e 0x1a40bd842b1351) (w 0xabc08e81211366 0xb208ec751136e 0x1f40c5402d89ca 0x4744d4c6dd0243))) (q (q (w 0x120422b89a7005a 0x26641a389ab0ea2 0xf3c2e18762805b 0x26d4095411d877a) (w 0x26cc0ca89a89367 0x44407b8491135a 0x26ac3a8800709ce 0x26640168759068e)) (q (w 0x124c07686fc805b 0x1d644d4c3350882 0x17ec49d845908fe 0x11024d5c75f0ea2) (w 0xb43b349ad81ee 0x24ea016c9991356 0x61a4d5c5fb08fe 0x3dc0c349b3934e))))))) (q (q (q (q (q (q (w 0x26de3ac8135136b 0x25841da838d095d 0x26cc4db49b992f2 0xd1c01681350ea2) (w 0x1a4031402d9332 0x12ec36e80730e36 0x15c4277898b0312 0x109c3a985db028a)) (q (w 0x13943ad845709c6 0x2666100894680c7 0x38422b845900c5 0x26643a98145030e) (w 0x14ca031c02d068e 0x26de0e289b38a9a 0x14342ed85fd0b4a 0xf1427949bb8652))) (q (q (w 0x12dc34e8323137b 0x432c84ef0d22 0x120437e80e501c6 0x1d5c070845708b2) (w 0x1d6c206875d0e6e 0x11dc27749bf89ca 0x4d44df81869383 0x26ec01f834700c6)) (q (w 0xf2c3b14063805a 0x1da42cb89bf89e6 0x13ba4e1c4ef0972 0x142c4bd49c58966) (w 0x195c35586b10cea 0x61c07a80f10002 0x1d7439b8757028a 0x1d4c01f855f0b8e)))) (q (q (q (w 0x139a4bdc759066a 0x26644bd49c789d2 0x26ec3af80630516 0xe4c37e497b805a) (w 0xb8c2fe830a9393 0x272e43a826b0bbe 0x6dc32b86ab0ce9 0x3c44be49cd8002)) (q (w 0x272c3a9881d01ea 0xa2c01f87370eae 0xcd402e857f0a06 0x25ec4dd875f0eb2) (w 0x1c6a016c02d00c6 0x18d426182eb0302 0x10ac3b480638c66 0x176c2f185fd085e))) (q (q (w 0xb402a805f0ade 0x1cc0c5402d8b02 0x25ee19a844080bf 0x24ec3af84591351) (w 0x26ac2ed87590a1a 0x15c4174497d8bf6 0x4d44d4c8590bc2 0x269c40e81870ea6)) (q (w 0x26e24d3c02d068e 0x110c041808708ce 0x3dc0a2818d0882 0x1d5c4d48753066a) (w 0x2b4206875d0e6e 0x1d643af87670012 0x18cc26089789353 0x110c041808708ce))))) (q (q (q (q (w 0xcd407b818d0882 0x177c2f185fd0ed2 0x1d644d481350196 0x1cdc3ab875f134e) (w 0xb400485810eba 0x80a4bec97d0ece 0x269e2f0857f10b2 0x25644d4c34708ad)) (q (w 0x3ec4d786fc9373 0x2413680d101c2 0x26bc0628834935f 0x1d9c4dc8759066a) (w 0x177c21385fb085e 0x1d7c4be875104da 0xb400489a70a1a 0xb6194802d0702))) (q (q (w 0x1da44bec3050e35 0x255c4d3c4b90976 0x270c3ad49578972 0x17ec49d84591266) (w 0x38409649af8652 0xb0415549b98dfa 0x13ba4e5c1c31377 0x12cc4ab49cf8972)) (q (w 0x27464e586fc92af 0xc4ac89c308ee 0x274e272875b005a 0x294054818f00e1) (w 0xf343b186dd04a2 0x255c27883bd0796 0x8c4d285df04e2 0x1bf40808457003a)))) (q (q (q (w 0x274c4e1845908ee 0xca42c084e50eb6 0x269601680050006 0x1bf234ec69d0645) (w 0x4d40c349c3825a 0x38407489d093a7 0x3fc4e549d18882 0x274423586fd1397)) (q (w 0x1404268807093a3 0x1b740ca80310146 0xeec1de807300fa 0xfec37e8961076a) (w 0x110c22c846708d6 0x27443a880f70882 0x1d6419a89c70eb6 0x1d5c4d78767134a))) (q (q (w 0x1034194875d0e6e 0x1d7c016800b0006 0x16940e389b2934b 0x14342ed85fd135f) (w 0xb601689a50652 0x148a4d2c5030afd 0x27463b189c78a7a 0x1d7a4eac1030df9)) (q (w 0x39c14b49d193a2 0x2766179875493af 0x6324edc53d0b5d 0x21624eec0f5010e) (w 0x140c29149df8402 0x26564ca875493c3 0x278e13880070405 0x62a4f2c3bd0769)))))) (q (q (q (q (q (w 0x20b43b149e781ee 0x27ae15b829693d3 0x260c3aa49ed81da 0x27c61de85ae93df) (w 0x275a4f9c9cf0eb5 0xcd44e849f5856e 0x27e607b829693ef 0x1d5c276853f1329)) (q (w 0x1d7c3b1875d0e6e 0x160425c87630796 0x166c3b48599070a 0x16ca4cac02d0656) (w 0x276c3b349fb8796 0x1bf4074844093b7 0x61c252844293fb 0xb6a4ffc0f70c66))) (q (q (w 0x1d441358753028a 0x15fc2f181e713fe 0x27f2500c2550bb6 0x24ec501c4590932) (w 0x28144e38766940b 0x1d8c50085030baa 0x6bc2944a018ebe 0x1d4430382c3054a)) (q (w 0x17842f1850313fe 0x1d6419a8a010bbe 0x16044ca875b09ca 0x1d7c2cd87690736) (w 0x2656016832b0b32 0x278a500c9210c4d 0x14cc01481c513be 0x15fc30385510a62)))) (q (q (q (w 0x265428685db0bc2 0xb4195839b0b36 0x26560a284ac805b 0x266a502c4211275) (w 0x142c4904a078b02 0x1aac16386b10c4e 0x116c37e83230d36 0x2812490c46108ca)) (q (w 0x1bf2502c32b1266 0x201c15e8a09832a 0x282e3aa85b10c32 0x148a506c3350879) (w 0x1a6c35586b10a16 0x283e233845d0646 0x18cc2f1893b13b5 0xf2c2cd87690972))) (q (q (w 0x160420184450656 0x276e3b1875f005a 0x10f422c89211181 0x1cdc3ab8385066a) (w 0xfc42af85c70eba 0x276c3ac875f005a 0x1a6c35586cc9243 0xf4414183230bea)) (q (w 0x14fc2d786130c32 0x23044e78a118a7a 0x1074210893b0ece 0x276c490832b081a) (w 0x16042e3875d0eae 0x24863b1875f005a 0x17743b38503138d 0x10f42f184591276))))) (q (q (q (q (w 0x33406780c300c6 0xe941d484070ed2 0xfc42c083290b36 0x1d6419a8763005a) (w 0x1d7c490875b09ca 0x276e0ca86dc80c7 0x8dc1de811d0a02 0xaaa08ec5af0b62)) (q (w 0x47437e4a1383b2 0x157429e843d08d6 0x281420e841f0ece 0xfc42c080630656) (w 0x1d6419a8763005a 0x1d7c490875b09ca 0xeec0c284b080c7 0x110c07a80f112c2))) (q (q (w 0x1d9c21e8467023b 0x1cdc3ab83351276 0x107420683f10eba 0xcac20187590842) (w 0x1d7c01680630b32 0x248606482a680c7 0x14cc502c1d30c4d 0x7142994a158aa2)) (q (w 0x1a5e34b8322942f 0xd1250cc3710955 0x14c450dc5330052 0xb6250fc53b143b) (w 0x288e1798a21828a 0x79c10087530eaa 0xe6c2cd857f0ed2 0x10141a0832b0012)))) (q (q (q (w 0x2896286802d0806 0x191c513c2dd04e1 0xe044d785dd0afe 0x101c1948421083e) (w 0xc00280270556 0x28741a281d703c2 0x14344cf802d144a 0x1524310402d80c6)) (q (w 0x28962fc864280c7 0x115a514c2c50555 0x12e42784a2b865a 0x28be22c84ee945b) (w 0x289449d8a318966 0xf2c51687690bf2 0x1d8c01684e50eb6 0x28d601880a29467))) (q (q (w 0x13b251bc3cb09e1 0x64c36e4a398796 0x28f603e86dc9477 0x1d6a51fc0dd02f5) (w 0x134c520c4591472 0x17e4512893b0966 0xd5c4f04a438ed2 0x21c1b889610aee)) (q (w 0x27fa522c3b9076a 0x1ac428585230b52 0xf1c191869b0d56 0x110c1fd83f3148a) (w 0x26b422c893b0bc6 0x27fe19a855f01ee 0x256c1b889770ea5 0x25fc1da4a458aee)))))))) (q (q (q (q (q (q (q (w 0x291428185230b52 0x1d7439b87570c66 0x1402522c751066a 0x28ee1de83cf1476) (w 0xed41b888ef12fd 0x12cc261871b1476 0x280c49d85e3148a 0x1d5c19a84e713fe)) (q (w 0xe142e3875d0e6e 0x1d8c51987590656 0xb4521875f005a 0xc8a477c7630656) (w 0xaf437e469b8d36 0x27fe28185da92ff 0x14f441685230bc6 0x28ce30385da9407))) (q (q (w 0x14f4521c3350a45 0x291e22c84f2948b 0xaf41884a498796 0x29361e58a2c9497) (w 0x11b4527c2110b25 0x13cc2d785b508e6 0xf2c29e875d0eae 0x157c3af83850ec6)) (q (w 0x1d9c272875b149a 0x283c5014a518ec6 0x1d7439b8757066a 0x14f41c2855f0b8e) (w 0x1d643af87630ece 0x23be19588ef14a2 0x148a501c3dd0b81 0xf644984a0f8a8e)))) (q (q (q (w 0x294e03e83b694a3 0x25f43a94a55879a 0x6244bec1450272 0x1f451687690c92) (w 0xe7c1ee875b0dba 0xb449883bd1282 0xee2477c8ef0656 0xc8a52bc6dd00fa)) (q (w 0xef451646a58d4a 0x296e4d588ee94b3 0x12e42fd8a2f1275 0x14ec5214a5d91de) (w 0x29743ad89330c42 0x17ec2ed85030652 0x1d7c52d875911de 0x296e09d84ae9487))) (q (q (w 0x289452ec4251275 0x17ec0168a430ed2 0x27a43af4a4391de 0x297e1de84f293d3) (w 0x22c41884a619262 0x16342d74a63857a 0x299e06c843094cb 0x15dc534c0610701)) (q (w 0xaf44ea4a6b8af2 0x190a4eac75511ca 0x29be2fe8a6d899e 0x295e1f283bd14ad) (w 0x190c3b44a719262 0x29d625984b914e7 0x27dc3af4a7789da 0xcd42818a7113ef))))) (q (q (q (q (w 0x29c63af876714d6 0x202428183710aed 0x1d8a522c335148a 0x23043af8a4514c2) (w 0x1d9c3ac8a710eb6 0x290c01688ef0652 0x291652687629487 0x298619680e108ad)) (q (w 0x1da432184b309e1 0x1d8c1e58a4514e3 0xef45168a7094f3 0x24c2538ca791262) (w 0x17f43b48a4514b2 0x290c272875b14e2 0xb52477c02d11de 0x21e43214a4384aa))) (q (q (w 0x29c619a83b494b3 0x29a253cc2dd0405 0x14ec3094a698652 0x1d9c50e88c114f7) (w 0x15dc534889694fb 0x29a6477802d0a1a 0x285253fc2f305a9 0x15442988a1d0896)) (q (w 0x18453c86491466 0xcac1cc88970bc2 0xb4286857714d2 0x15242de48ef91de) (w 0x2a0609c84ac94d3 0x2a02541c4591359 0x2a1626a871b0966 0x262a543ca810e35)))) (q (q (q (w 0xcb41dc4a898272 0x2a3615983149517 0x2a3e15380250549 0x29aa548c2d90ea5) (w 0x2a4e477802d0bb2 0x47421e83570a45 0x2a4c2ee8503066a 0x1d5c195840d0842)) (q (w 0x23bc1f8875d0e6e 0x37a08ec75f0eb2 0x10ac49f4a938182 0x7de0d081f6927f) (w 0x17d22a2c5170a89 0xc5c19d45f58a36 0x7e60d081f88677 0x17da2a3c5170a8d))) (q (q (w 0x146c2f945f78a36 0x99e0d182668be7 0x98a132c1a304c9 0x67c0db42638346) (w 0x165628c8594836f 0x10022c8c5190b21 0x6840fa44018636 0x6ee0cf81ba83eb)) (q (w 0x14220dcc19f0371 0x6942834509834a 0x142e0d2850a8a0f 0xafa343c1a30d0d) (w 0xc644b042bf8e9a 0x25e618d897892c3 0x232bc6570001 0x193c00046598cb2)))))) (q (q (q (q (q (w 0x194632880008c9f 0x6b2000c6530001 0x19a40d646538cce 0x19a633581ac8ccf) (w 0xc8a0d6c66d0359 0x1a64191466b8d2a 0x19b636986ac8647 0x19ca34ac6d30d3d)) (q (w 0x1b4c33c46738da6 0x193e36a864e8cf3 0x19aa333c6d50ccd 0x1b4435c466b8daa) (w 0x194636886508d33 0x1a5a334c6d10cd1 0x1b1c35746978da2 0x1ab636386ba8d3f))) (q (q (w 0x6b2000c6c70001 0x1b1c19141ad8d8e 0x195e35586568647 0x197234dc6ab0d35) (w 0x1a4433b465d8d22 0x196634886588cef 0x141a284c31d0a11 0xc742854507863a)) (q (w 0x142628a85088a17 0x142a283c5150a0d 0x10844b5450b8a2a 0x1aae1d089108d23) (w 0x472357c05d117d 0x476477832b0806 0x18843b38a5113a1 0x10f429184590a76)))) (q (q (q (w 0xfc401685dd0a06 0x1ae63af88ef023a 0x1aee233845d0d35 0xaa43a846c7887a) (w 0x110c0c283ba8553 0x15dc1b886d18962 0xfc401686b90ba6 0x4741948407019e)) (q (w 0x13943ac833511de 0xd04203411d8ebe 0x267235cc0cf0012 0xca42038005068a) (w 0x1842728a1d0702 0x47428688970aee 0x29c208ec02d11de 0x168c49846d386ee))) (q (q (w 0x22fe28785da8dab 0xe4a488c30d0c29 0x64437e896b828a 0x27461bb84b0933b) (w 0xbc41884a51828a 0x1c6c15e896894e3 0x2a5e1bb84aa952b 0x177254cc3a50b81)) (q (w 0x20c254dc407019e 0xaf418a4a9d86a6 0x2a862a08830953f 0x53a551c0c91069) (w 0x8141744aa580ba 0x2aa600380cd154f 0x2aae31b88230959 0x15aa556c8070b65))))) (q (q (q (q (w 0xa9c4724aaf85a2 0x2ace32b868a9563 0x1bf455ac0e9087d 0x2ae622c8499156f) (w 0x24c255dc1391369 0x107c4a94abd8b3a 0x177421085e092a7 0x1d5454a86fc957f)) (q (w 0x1d9c36e81950326 0xef403e85010ed2 0xeec21385fd0bf6 0x1b441f885db0da6) (w 0x2a5619a837712a6 0x1354560c9850e35 0x2aa42034ac38966 0x1d9c51486fc9553))) (q (q (w 0x1d4407080e9035e 0x26b422085270c26 0x21c4bc835306aa 0x1b4c1dd85e30106) (w 0xe1436883f10bb6 0x1cdc3ae8a950656 0x1d6419a83770a1e 0x4743b0875f09ca)) (q (w 0x2a560a381f49453 0x1d8a2d1c5a30b79 0x192a562c76112e6 0x1a6c443867d152a) (w 0xcdc197820d0722 0x15b425584b1008a 0x1d741db83b50ace 0x2a561bb87370eae)))) (q (q (q (w 0x5ea563c13f0cad 0x3c432c4ac980a6 0x196a565c18b01ea 0x22c41894acd85fe) (w 0xcb44cf4acf900e 0x2b1428183b515a3 0x2b562fd806295a7 0x2b5e19b832f0d25)) (q (w 0x2b0625984d11581 0x1c6c56cc4c31309 0x1d8c5608ad31476 0x1d841bb832b1452) (w 0x28f41db4ad3823a 0x2b6e1de83e5147b 0x1bf44c1c46b1305 0x2b6438d81910eaa))) (q (q (w 0x1d9c5608adb0a02 0xcac5148ad315aa 0x1d841bb84e50eb2 0xfc44ff4ac1823a) (w 0x1604258856713ff 0x17f43238a6d12fa 0xcac560876910f2 0x2b0608e876106ee)) (q (w 0xb5c3b48631095d 0x16043a98a6d028a 0x27b43a8856704d6 0x1bf43b3850304aa) (w 0x24cc21385db0bbe 0xddc560841d0922 0x1d8419584e50eb2 0xf6c51e4631823a))))))) (q (q (q (q (q (q (w 0x140c2b349ed877a 0x29b651d871a947b 0x1402560c503143d 0x1f436e83db0326) (w 0x2b6438d8a3b076e 0x1d841bb86311586 0x3242034ad3823a 0x2b0e561876095bb)) (q (w 0x1b7456fc0e90241 0x2b860c881930dfa 0x2b0c2808ad90e36 0x1d64569876307b2) (w 0x4743b0863109ca 0x2b4e30385de9587 0x1aca571c88d0409 0x1641024ae58cb2))) (q (q (w 0xfc419686d095cf 0x2b142818a33133e 0x1d841bb87590c56 0xe4c56386b095d3) (w 0x62c2848083010e 0xddc39b8757158a 0x126437e80e90ec2 0x171c272875915d2)) (q (w 0x18c41948a290a3a 0xc52563cac3023a 0x2bae2e08ae9846e 0x14da576c3f10bbd) (w 0xa64196853b035e 0x239407b89ad0c32 0xcbc4bc4aef8ea2 0x10fc22080870106)))) (q (q (q (w 0x2aa45694af18316 0xfc45694aa984d6 0xbcc16b84b104aa 0x2bbc5548753028a) (w 0x1d543ac862b0ece 0x2bce2c08a3c9553 0x2aa42a485bd143a 0x2b1c1ec84e506ee)) (q (w 0xca45148ac308b2 0x2aa608e87610c62 0x185a561c1c51289 0xf3c1db4ac7856e) (w 0x237c3244af580fa 0x2be609c839295ef 0x140c33785870acd 0x150c2088a1d0d36))) (q (q (w 0x12bc25882bb0a76 0x178c4be86170c26 0x1d5c3ae8a590c92 0x134c1c28a290e6e) (w 0x1da4272876706ee 0x4743b086311552 0x272c4a844118eaa 0x16042b38503133e)) (q (w 0x116424f8aef0822 0xddc3ac83291452 0x18c43b084e50ece 0x61a52cc763023a) (w 0x10444be84b1086e 0x134c3b187590c92 0xddc554876909ca 0x1046318811d0ec2))))) (q (q (q (q (w 0x1ac429d86bb1415 0x159c2818509143a 0x296428084110b02 0x171c3ab875d0ec6) (w 0x134c1c28a290a3a 0x13944f687670eb2 0x1d841bb8aa90ed2 0x27b455e8631023a)) (q (w 0x2aa43b4876106ee 0x250a08ec11d0c62 0x12644e4441184aa 0xe8427287590a02) (w 0x28942fc864712fa 0x1da431884d3023a 0x237c3aa49439552 0x13f431282af1393))) (q (q (w 0x4742fc86471286 0x18c4554876909a6 0x1d844958762823b 0x14b629682a48c63) (w 0x20da4a1c549130d 0x8dc189483784aa 0x282e493831293db 0xa92514c3410011)) (q (w 0xffc4b04a5983a2 0x2bbe25684af1553 0x1d8257dc5810c65 0xfe45404afd94d6) (w 0x1c6c25984e50eb2 0x4743b2832b09a2 0x2bfe27287589503 0x8dc31c85810b81)))) (q (q (q (w 0x9542e74b019156 0x1d4c555caab1607 0x17941fc84ad028a 0x2ad2582c11d0eca) (w 0x64437e8b0788d6 0x2c2e2c085ae9613 0x1d7c288853d14d6 0xcb43634b0d8ec6)) (q (w 0x140c283899f0d62 0xef4586851d0b96 0x130438d8b090a02 0x1da42f28b050986) (w 0x1d9c54087570eba 0x4743b283f90abe 0x2c161fc84ac8d8f 0x191c38d842f02f9))) (q (q (w 0x25f609a897d0272 0xecc4b084670879 0x61c0c480f101ea 0x1d744be8b0d8962) (w 0xfe4587c40d0e6e 0x1c6c09c8b0c9623 0x2c4458acb091627 0x103439b875d0d8e)) (q (w 0xfe43b38a810656 0x15da363c11d0eca 0xc0431b4b118b02 0x2c660708186962f) (w 0x191a58dc2eb0625 0x1b1c57f4b1d860a 0x2c7e2d28a6a8d8f 0x2c8e2e58b218a06)))))) (q (q (q (q (q (w 0xabc4ea82bd1385 0x267c3af49c38eaa 0x1b44282832d164b 0x1d641fc8377152a) (w 0x103428084e5077a 0x1d843b28a810656 0x1b1e363811d0a26 0x13943ac83f91629)) (q (w 0x103439b875d0d8e 0x4743b287670656 0x2c5601080088d8f 0x12c2427c255109d) (w 0x2ad2593c3b70086 0x124437e8ab588b2 0xcac23e875907f2 0x1b1e363811d0eca))) (q (q (w 0x2582594c8df0c8d 0x2cb619b8b2b865e 0x158457e4b2f827e 0x172c56d85810a06) (w 0x1d941fc85e50c6a 0x1ba2b0c759023a 0x1d4c0be8183029a 0xbac45882f301b2)) (q (w 0x2c1c37e862b0ac2 0x14041f283f90656 0x1d9454084e50eb2 0x1d9c3638755023a) (w 0xfe4587832a8ac3 0x196435e46c78eb2 0x1b1c2b08768961f 0x1d943b38a8109ca)))) (q (q (q (w 0x2b043094561823a 0xfe455a46c78b96 0x1bf408e87650eb2 0xcac2b0847d0922) (w 0x15862cb8a6a88fb 0x1bf455ac1911625 0x2b0639b875d08d6 0x2adc39b875d1569)) (q (w 0x172a55ac3f91582 0x4e40c44ac18bca 0x164434d86c29627 0x1adc2a24b318426) (w 0x2b942834b338cce 0x103455a8afe95cb 0x11f408e87650656 0xfc421f447d8ece))) (q (q (w 0x2cd658c82a6956b 0x2c9619683351649 0x262a59bc5830c69 0x140c5924b39826a) (w 0x163c2c688309677 0x258409f818c967b 0x295c19b832f0872 0x1f439b875d15b6)) (q (w 0xc4221cc3e50dba 0xabc29d85af0c5e 0x2c8c2f186250c42 0x295e31583f90ec6) (w 0x2cfe00c80f11655 0x2b6c21c818b087a 0x1b7403e87370eba 0x10343aa8a5707ca))))) (q (q (q (q (w 0x1d641fc8501077a 0x2a0408e876509ca 0x10e6195847d091e 0x190c3b1853b1615) (w 0x1da42ff89050c42 0x2a0428083bd0872 0x10e6195847d091e 0x1da4585c5830b5d)) (q (w 0x12c4298897d0a76 0x14143b1832d0ebe 0xddc54a8adb0da2 0xfe421c87610a26) (w 0x140427283bd0eb2 0x2a04206811d0eca 0x10e6195847d091e 0x25a256dc5ff1275))) (q (q (w 0x178c38d8625055e 0x1d5452b8b231476 0x295e1fc87690ec6 0x1c6c45884c31601) (w 0x295c3aa8ae10ed2 0x2b6c27284ff0eb2 0xcac23e848f1502 0x22c608e87650872)) (q (w 0x64c3b183c11021 0x1c6c29d8549110e 0x4fc09c8a1d0c96 0xcbc258875f0286) (w 0xfe43688337066a 0x144c1bb84e50eb2 0x1d5c3ae88b10ec2 0x11f4195840d0e6e)))) (q (q (q (w 0x10e608e87650872 0x287223ec5a10c85 0x178c31248118a92 0x295e31b82af1163) (w 0x10e2540c2f30625 0x4743b283f9150a 0x4e426184ac950b 0x178c2f28a729603)) (q (w 0x172c59d83b894e7 0xe8436e807d14e6 0x2a1428083bd07b6 0x10e4272875907f2) (w 0x2a1608e87650ece 0x1b72551c0cf1545 0x2a7c37e4b3b9512 0x2d060c88755100e))) (q (q (w 0x2d0e38d84c3150d 0x4e458684bf0959 0xfe425fcb090e36 0x1cdc3ae84e50eb2) (w 0x2a1408e87650ece 0x2c360c98b40950b 0x2d0609a825505c9 0x60c0bf80bf01b9)) (q (w 0x2d1e36389e8968b 0x17942cc8a7b0b79 0xcd4363875e9693 0x2d243b083770da2) (w 0x13ec3ac83f9168e 0x179422c843909ca 0x1b1e3b3811d0eca 0x166c2898b250879))))))))) (q (q (q (q (q (q (q (q (w 0x190a592c439023a 0xfe45924b478c06 0x4743b284e50eb2 0x134c08e8329168e) (w 0x116436387690872 0xb42d046c7950a 0x2a1619585fd14ea 0x1d8c1e5876509da)) (q (w 0xcdc0228978964b 0x2a542b68809076e 0xf2c39b875d06ee 0x1d842868a7c952b) (w 0x1a6c3588509152a 0x184c2768543096a 0x1d9c3ab875d0eb2 0x2d2628e83cb0eca))) (q (q (w 0x5433586a10675 0x184c40483b70a86 0x1d7425a8b4b8796 0x14741c287630eae) (w 0xddc219876713d2 0x2c943b183cb09da 0x267c1bf8a28969b 0x23bc28684050aee)) (q (w 0x2d245a68761005a 0x1d8c3b2876713d2 0xeda514cb25070a 0x249c1bb80a700e6) (w 0x16cc3b08755046e 0x16041d4859b0742 0x1d8c1e584ed14ea 0x2d361cc85769693)))) (q (q (q (w 0x2c9451485e31691 0x27b64f685be9453 0x12cc32482eb0eaa 0x2d3e2778b258b3a) (w 0x1a6c28483330879 0x176c337866d07e2 0x7ac28182bb0ca6 0x1d4c2b585670eaa)) (q (w 0x12dc53a89570b02 0x1d9439b87570eba 0x143c28e85448667 0xfc433585db0d6e) (w 0x13b42558355077e 0xcac20685fd0666 0x185c309853b169e 0x1d5c3ae876106ee))) (q (q (w 0x15e2199c5a70eca 0x19242e989a70406 0x29da5a7c4b314ea 0xb42e98931077a) (w 0x2d3c50c4a7791de 0x29dc535857706fe 0xccc01688ef07e2 0xcce3ac87650ece)) (q (w 0xb5c21e814715ad 0x2afc2ed825507e2 0x159c19581f30a06 0x16743a982eb0ad6) (w 0x29d44ab86470b02 0x1d7425984b70832 0xddc2f187370eae 0x159c106859496a3))))) (q (q (q (q (w 0x140c3608b538ada 0xf141df85db0d2e 0x12ac27683f107e6 0x1d5c3ae837716a2) (w 0x2d462f185a70ed2 0x24145a6cb4d14d5 0x2d443b0802d14ee 0x1da43ac83330bc6)) (q (w 0x2bcc2ed43338eca 0xcac2fe840314ea 0x176a579cb2514ef 0x159c19585030bfa) (w 0xef42de85810b3a 0x2bcc25584ed07e2 0x2bce1bb86130a76 0xbac3aa854d13d9))) (q (q (w 0x27b6259859d0c92 0x1a942004a7794ee 0x2bce57987648d4b 0x2d3c2e9837f0aed) (w 0xe7c4824b4f94ea 0x15da5aac5d31262 0x2d3c5aa8a199432 0x23bc1f884030656)) (q (w 0x1d9c5798761005a 0x29dc45f4af38eca 0x1d8419583770806 0x12cc53a89050b3a) (w 0x2d561f88a96917f 0x2bcc2f188bf09dd 0x1d943b48a290666 0x12cc4d386488667)))) (q (q (q (w 0xabc12a8ab0917f 0x38453986170b9e 0x19624d3c759087e 0x15ac25880490162) (w 0x2c9c32c4a2986ee 0x141c2e880b312c2 0x1ac44d385811452 0x12dc25a869b0d3a)) (q (w 0xcd419783370966 0xf2c21e843f09da 0x1cdc3ab875d0ec6 0x1a724d3c75907f2) (w 0xcbc19b84b71452 0xddc21e843f0956 0x165c1958761081a 0x1d5c3ae85810b3a))) (q (q (w 0x26e421f4ab18e6e 0x1d5430b82af057a 0x29d45a38a73085e 0xfe455885c70966) (w 0x13b24dcc75b0ece 0x2ac621e84ab075a 0x1d641fc89a71372 0xcea4dcc7670eb6)) (q (w 0xedc4048af3802a 0x82416c4b278796 0x19bc3a982eb16af 0x178c2f489570c8e) (w 0x255e25987370eba 0x141c4ab84a30b95 0x1ac45938377094e 0x150c335869b0d42)))))) (q (q (q (q (q (w 0x1d742d785b30a7a 0xf2c25a84b70eae 0x10bc4e1861692af 0x29ce53a8b4714e6) (w 0x1d9c2e389570b02 0x1a4a5acc4b30866 0xf140228b5b810e 0x14c419683b50776)) (q (w 0xffc2e486130a76 0x14143af897d0962 0x16742b3856b0656 0x1cdc3ab875d0b02) (w 0x171c2af851306ee 0x1d9c2e38a7296bb 0x2d743b04a738966 0x1d9c5398b5d8b2e))) (q (q (w 0x1d8c25a84b70966 0x26e64dc875b16b2 0x13ba539c5450c25 0x26e63b4875b1372) (w 0x1d841bb85050acd 0xcca5acc5810b2e 0x1d52199c75b1372 0xbac4e189b98622)) (q (w 0x29d45a38649085e 0x2bca4e1c4b30ece 0x159c1db83b50a0a 0x1d8c2cb876106ee) (w 0x171c4e1858112ae 0x13ac33586a10ece 0x23043ab875d096e 0x1d9c236846308e6)))) (q (q (q (w 0x136426d832a96bf 0x1c6a5b1c64916c3 0x12bc4c2897d09b2 0x165c195876106ee) (w 0x94436e497d8b3a 0x13c41de83cd0b82 0x28dc3b1897d16cb 0xfc4255497d96be)) (q (w 0x14341f88a1896cf 0x28f42ed4b6991de 0xddc2fe8403147b 0xb42ce87610656) (w 0x28dc3b18b650b02 0x1da44be87651182 0x202428f85ae96d7 0xddc593c567164e))) (q (q (w 0x11cc2c0802d0ec2 0x2d3c4774b6d88c6 0x2dbe3b28a85169f 0x161c18882bb0cdd) (w 0x2dbc3b08377164e 0x2db432482eb0eaa 0x1d9423187370ec6 0x19ac35084eb0966)) (q (w 0x1d5c3ae84b70d36 0x299a2c3c47308da 0x2d3a533c5fd0806 0x78c0984b278b3a) (w 0xabc59289d5169f 0x19243aa82eb0622 0x299c19584b30b3a 0x12cc25d871b0b0e))))) (q (q (q (q (w 0x1bf44be876516d6 0x1d6c19988c108ee 0x1d8a199c7690ece 0x196c36245879482) (w 0x255c21989a692fb 0x1d8c3b3875b08b2 0x29d42138b4692af 0x1d6c2e389570b02)) (q (w 0x178c5a549578966 0x1d5c3ae8b491422 0x1d841bb87630ed2 0x10cc3b38581005a) (w 0x79c44b49a78eca 0xddc253876105b2 0x12dc3ab875d1696 0xbac4f4851d096a))) (q (q (w 0x29d432487530bc6 0x127421989a7117e 0x255c3b28a850652 0x161c25984b7096a) (w 0x1da43b3875b0ec6 0x10944a5458788b2 0x255e517875a9297 0x252c5a349a78666)) (q (w 0x1d9c2e38b5d13d3 0x107451e4a1188b2 0x1d8419583770bfa 0x1d942c0802d0b3a) (w 0x7ac5214a3d8ed2 0x150434d866f054e 0x239415d89d50c26 0x1d7c3b08617055e)))) (q (q (q (w 0xbac4f68b270eaa 0x1d4c2f1832b093a 0x22fc53a894b0c92 0x12d45088765147a) (w 0x161c4d384b3096e 0x1d5c3ae833308b2 0x1da43b3875b0e6e 0x15064b784b08667)) (q (w 0xedc1da86a115e5 0x161e23984eb0cd6 0x173430a853d0a0d 0x1ac4337827b04fe) (w 0x18dc2c7858d0d36 0x28e4239846d0c66 0x11444cf496f8bca 0x28462c18632934f))) (q (q (w 0x25be25c85e512de 0x63c3aa880710ad 0x12ec23b871b0dfa 0x1da242bc4f109e6) (w 0x1d5c39b896f16be 0x1d9c1e588570eba 0xf2c2798459146e 0x25be2cb8b6490af)) (q (w 0x18cc31b82130b21 0x25bc3b485e5147b 0x13c41df86970d82 0x11cc3b187570eba) (w 0x25be3b0876708da 0x61c0c4801115dd 0x1b740c7871b0272 0x1cdc3ae84f1079a))))))) (q (q (q (q (q (q (w 0x290e36085909483 0x299e19e854b0a61 0x299c3af850516a5 0x157c28987630666) (w 0x21c32c4a858b8e 0x160412885c095df 0x1d8c54285e50c66 0x1b74360876706ee)) (q (w 0xef41df83cd0d2e 0x1bf4520896f09e2 0x2304239846d08ee 0x215c27487570eba) (w 0x14ec48f46978ece 0x1a5e34b84ee92df 0x2d643b083770b0d 0x12dc3ab875d0b2e))) (q (q (w 0x118c25c8769096a 0x2a1603e883e9483 0x22fc0c787530dba 0x1c6c25c87691386) (w 0x1bf446084590976 0x171c520876708ee 0x215c3b186970ece 0x63c4f786fc9387)) (q (w 0x13cc1de83cd0dba 0x1d7c5338a418666 0x13a42cb8b590a26 0x2c963b387690b8e) (w 0xccc593c327168d 0x13cc1e686dd031e 0x27ba199c76909d2 0xccc37e84f3077a)))) (q (q (q (w 0xcce3b385c7164a 0x16042cb8a290ec1 0x29024f7c7370eae 0xcbc34e89ef164e) (w 0xfe421f843d066e 0x1d5c3ae83330eb2 0x12cc3b385c709d2 0x12ec38d84b5096e)) (q (w 0x1d8c34b84b90ed2 0x1d8a199c9c310ae 0xc945354697946e 0x4fc353840090af) (w 0x13c41df84af0646 0x1d5c3ae8377152e 0x27be2868a669387 0x257c4c780b90801))) (q (q (w 0x1ac42858523075a 0xefc191869b0d4e 0x1d74319860b09e2 0x165c3b485810eae) (w 0x1d8401689ef0ebe 0x11cc231846d1386 0xd6c2de44018eca 0xef449846a786be)) (q (w 0x1a5c2008b649387 0x10063b383331182 0x28a62e083650b7d 0x1d524f7c9ef0059) (w 0x2c9611b8a41862a 0x2bce1db8af30769 0x215e286885716d1 0x28ca200c40109dd))))) (q (q (q (q (w 0x10c1dd4b278a1a 0x5c4b0864b095e 0x1ac428584410a52 0x13b41df869b110e) (w 0xcd455883f307f6 0x441dd4b498ebe 0x1d825a5c3370882 0xcf41bb8b599052)) (q (w 0x14ec29e875f0b0e 0x13ac2318b6d0b5e 0x1d74239866b0d42 0x160425a84b70eae) (w 0x129405a81868d43 0x2d7409f84b096bb 0xedc19c80450cb2 0xddc2b58587076a))) (q (q (w 0x1a843b185970ec2 0x12e43b487370b02 0x11cc34e84eb08c6 0x12d425b87570eba) (w 0x1a8628685768b0f 0xb6416a814704c9 0xaec15a866f0412 0x1d4c3aa83110626)) (q (w 0x161c32488bf05d6 0x12e43b484b30e6e 0x1a6c19987651182 0x1d9c23983230d12) (w 0x12d425b87570eba 0xa0c2fa42658802 0xf2c27945878c32 0x26fe13289be9183)))) (q (q (q (w 0x29da5aec4030bb5 0xddc2b3850314ce 0x1da42c089ef0ec2 0x71429b49ef8972) (w 0x1534472833d14ef 0x178c2fe86170656 0x1da44f689ef14ea 0xccc3b287670972)) (q (w 0x27be20089bf04ca 0x184a5aec5fd16b9 0xa1c4dc45878b0e 0x4c25afc6170bea) (w 0x1bf4245818f0072 0xabc3aa89d5057a 0xed41e686dd16be 0xc8c36585870a3e))) (q (q (w 0x159c5ae832b0696 0x16743b0850f06ee 0x1d5c3ae85810b2e 0x1c6c25a84b70eca) (w 0x1d7c25c87690976 0xc4c1de894893ab 0x1d54309853b09e6 0x192453a82eb0bc6)) (q (w 0x1d9c4df89ef13aa 0x100425c87690966 0x20224a4c2650666 0x2d624dfc43d0946) (w 0x1d943af8509152a 0x1d5c3ae869b0d62 0x1b2c2c3853b066a 0x26fc196832f0646)))))) (q (q (q (q (q (w 0x12e425b87570eba 0x2d4453e4323896a 0x1424358869b0696 0x1d841bb85670a06) (w 0x1d5c3ae85810b2e 0x12e43b484b5096e 0xc8c3b1875f0eca 0x100413289490eb2)) (q (w 0x29da365c7670666 0xcac2a688e50d4e 0x29d42f185fd0c2e 0x1da43b289ed0d96) (w 0xc8c3b1875f0972 0x100413289490eb2 0x1d82365c7670666 0x23962c085970ad6))) (q (q (w 0x192445f82eb1521 0xf144bc804511ca 0x12945a583b50776 0x1b2c19a843d0946) (w 0x25243ac83230ec6 0x12cc3b387370eba 0x100425c8769096e 0x14da132c2650666)) (q (w 0x7141554323867a 0xe341c483b48667 0x11c00886588803 0x161a365c3b9076a) (w 0x19b429886c90a76 0x161e281875f0a12 0x176a364c3c50d35 0x1ac428348e587e2)))) (q (q (q (w 0x16d41c88a4e9293 0x27b629e89d58b5e 0x1b024e4c9c90c8d 0xc9c47746998d32) (w 0x1b0c51e46c1964e 0xc942d246c38d36 0x14ca4f7c6a1005a 0x241251ec53906be)) (q (w 0x1a4a423c597108e 0xe645354a4f8106 0x191253bc50d0d42 0x9d41744a7d8baa) (w 0xd8c1b488649523 0x2d460a682e6952b 0x125c55b4b598402 0x3d42214ab788b2))) (q (q (w 0x141c1308961066a 0x1ac42e585cf0962 0x12b426084bd0d36 0x1d74363834b028a) (w 0x17942af87370eae 0x1d6c3ac83f90ed2 0x2d7e3b2876704ca 0x2d7c3b083f914a1)) (q (w 0x2d7e3a987650eb2 0x152c51e81d10b85 0x125c4fe4b658a1a 0x130c10a49fd88b2) (w 0x14044ce871b0eaa 0x1cdc3ab875d13b2 0x9943ad87590ece 0x27744bc4215828a))))) (q (q (q (q (w 0x12bc256837306f2 0x27f410a84b3133b 0x5145b2875f066a 0x1d643b487370eba) (w 0xc9c4a0834b0ea6 0x9943ad8b5f023a 0x27661f88a32842b 0x152c0a2850f0962)) (q (w 0x8543b083770b46 0xc9c19287531282 0x9943ad8b5f023a 0x1b041b88b66842b) (w 0xdcc35d49dd93de 0x28cc1f8843d0956 0xcd4281850b0d62 0x157c4ee875f13ee))) (q (q (w 0x1d643b387570eba 0x2d7c08e83270b8e 0x2d9e10a82650eb6 0xddc2c18aaf095d) (w 0x1da45b387610c62 0x18c610a87630ea6 0x1b041c08007080d 0x157c28589f713de)) (q (w 0xc942e387590ece 0x1a6c3588215064e 0x13043ab875d097a 0x4741a587690c62) (w 0x1b06132875b16be 0xbd42b581eb0cdd 0x1b043b083770b06 0x1d8c3a987670e6e)))) (q (q (q (w 0x1d7425e869b042a 0x1da431884c10eae 0x1d6c5af811d0696 0x140c4ec421584ca) (w 0x18c62598aaa85eb 0x1d6c3b38b091685 0x1b063ac83f904ca 0x14024ecc0f512c1)) (q (w 0xf7c55b86c10c62 0x1d942f283f90d8e 0x8543ac87690ece 0x1d7a318c2650eb6) (w 0x10f2360c3f1141a 0x183c31b49ef87e2 0x1c6c2618962955f 0x1d544c186fd0322))) (q (q (w 0x258e39b87570eba 0x1d441f8826b15a5 0x2c263ac89ad087a 0x110c255813f13b1) (w 0x2bec2de49d9895a 0x140c291853b0c16 0x11744ec83f11466 0x258c28084b31612)) (q (w 0x1d743af833513fa 0x1d643b487670e6e 0xf7c1a58327042a 0x9943ad8631023a) (w 0x152c5b285a292c7 0x47419283df12c6 0x18c6132875b0c62 0x116424b897f12b9)))))))) (q (q (q (q (q (q (q (w 0x25fe1f08aac92c7 0x2b3c3aa4aad8b06 0x2b3c5318a08959f 0x19b42844a098eaa) (w 0xbfc1bb8653158a 0x2cf44ee86390ec2 0x14f42f885ef0ebe 0x1bf415e86190c2e)) (q (w 0x1d5c3ae8459092e 0x1d8c3b487670e6e 0x1d6c08e834b0b8e 0x160c3b04a6384ca) (w 0x2c26414875e959f 0x1d7c2d98829159d 0xd941ad8851100e 0x214608e83bd07c2))) (q (q (w 0x2b3e2f885ef1679 0x25ca5a1c6390c6e 0xbd61bb8a9705ea 0x1d844ee8b2113ed) (w 0x2c3450442f585ea 0x1d841de8aac93bb 0xfe44b18b230a02 0xc943b187690bca)) (q (w 0x3a457849638eaa 0x298c37e84c11413 0x21442808459092e 0x1cdc3ae89630eca) (w 0x1d8c3ac87690ece 0x9943ad86c70c62 0xfe455548518eaa 0xbd43b249638bca)))) (q (q (q (w 0x1d9c42884b312c6 0x1d8c10a87590ed2 0x1b1c19383250c62 0x1d8210ac2650eb6) (w 0xee41bb83351612 0xd6c36e807d076e 0xbd61de83e106ca 0x18c43b189dd0429)) (q (w 0x856132875b0ece 0x852318c3c114c9 0x856132875b09ca 0x168e192854b0b45) (w 0x6440ca8b3b0e35 0x21461de897e8dbb 0x14424b1c5e30c2d 0x165c4328a6b0a96))) (q (q (w 0x1d7c1b4853092ff 0x12cc19683350a02 0x144c1bb8a970da2 0xc941ef897f0ec2) (w 0x1d641fc82150d8e 0x1d94132875b09ca 0x14042c0885092ff 0x2a1a428c327168e)) (q (w 0x2adc42884b309ae 0x854363897f0ec6 0x1d6c272875907f2 0xfe425f876504ca) (w 0x1d743b284e50eb2 0x9943ad87670e6e 0x3ac33b81b6897f 0x149c22086b3056e))))) (q (q (q (q (w 0x14f419a850b0c32 0x157c414875f13ee 0x1d8c25f85c70ece 0x6de13582a481d7) (w 0x14ec3af833713c1 0x219442b89610aee 0xfcc1fd83710b2e 0x261425684af0ec2)) (q (w 0x12cc26b871b0272 0x1d641a587370eba 0x19de08e83df09ca 0x16041bb85870acd) (w 0x16f43b083f3066a 0xda454a8ab713fa 0x19dc280845906ba 0x1d642e3862b0ece))) (q (q (w 0x12fc08e83df09ca 0x19de10a82650eb6 0x63217ac2f50239 0x16144bc81430106) (w 0x161c4b087610ace 0x10ec19a833701d6 0x27f437e83f307f6 0x125c1ae8369156e)) (q (w 0x1d9c39b875d08b2 0xd2c2e382150c56 0x1d8c3ac84bf023a 0x9943ad84e50cee) (w 0x1c6c09c899c81d7 0x3ac28084b309ae 0x85439b875d05ea 0x1d6425f811d0696)))) (q (q (q (w 0x3ae132875b09ca 0x4c409980bd01bd 0x260c36e86fc817b 0xf7c07587670eaa) (w 0x13943ac84bf023a 0xc4210ac2650eb6 0x161e30b84bf9206 0x276c37e4677857a)) (q (w 0x1c6c09c83931316 0x3ac10a8763161a 0x2bfc132875b0ece 0xc42075c2650eb6) (w 0x178c3114215855e 0x1b1e1de84f084cb 0x1b76334867b03ed 0xc523b3c2770559))) (q (q (w 0x7642df4851855e 0xff4078844292ff 0x122423f832a9307 0x131422d84ec933b) (w 0x14c41ae8a1c93b7 0x278652f85bc93bb 0x124e24d84930655 0x24da4fbc08316b5)) (q (w 0xe7c40649fd8856 0x155449b480d884a 0x16642de4a63864e 0x2a1e2a7893694cb) (w 0x2aae2df81d90c4d 0x189a556c5970a92 0x275429d8ab7858e 0x105423284610dfa)))))) (q (q (q (q (q (w 0x1d5c3ae84f109e6 0x166c1954b0d8c56 0x165c2a489e09643 0x2c9451449e188b2) (w 0x17ac3194b23855e 0xb9c0658274964b 0xd9449b4b3b85c6 0x16ac31c4b5b864e)) (q (w 0x2d7e3aa83011156 0x2d96329867903e9 0x189c2f18afb12fd 0x2d9e3b4854900c6) (w 0xab25b4c3711621 0x12e45b34b6b84d2 0x2d9e075875b0ed2 0x1d6c5b38a450ed1))) (q (q (w 0x2db62f1893a96cf 0x1d5c3ae840d0d86 0x1b0a5b7c55f01d6 0xc541fb82af1162) (w 0x8dc1b8875512be 0xcac2cc85c10aee 0x157c3ab875d16de 0xefc1e283bd0972)) (q (w 0x28b41e587630eca 0xf2c3b18a6301d6 0x3ac5b38511145a 0x2c32361c75b0ed2) (w 0x2ab43b183cb0abe 0x22c6361875b01d6 0x2852556caad01d5 0x2c362f185cb0a06)))) (q (q (q (w 0xcf4195859b15ed 0xabc0e987550a6e 0x12cc56d85510c4e 0x3ac458875909e2) (w 0x1b0c55687630796 0xb0c31348b18eb6 0x16042d7853b155b 0x2d9e2a88aac95ef)) (q (w 0x2aae2cb85571555 0x19bc13d88f70b99 0xabc3aa82430622 0x1d4434d853b0c4e) (w 0x2bdc29f85b30b5e 0x1cdc3ab875d0b02 0xb6247bcaab0ec6 0xde4253867903ee))) (q (q (w 0xcc440288090d7e 0x189c29d89d50b5e 0xc4418982af0486 0x12d425b87570eba) (w 0xdc09849d58796 0xbac4ea875495ef 0x23dc45f86490ea6 0x178c55587630796)) (q (w 0x12cc25b84b51276 0x3ac315875b0abe 0x22c43af87650d86 0x22c455586969163) (w 0x1b0e075875b0d86 0x10e41948557126d 0x22c607586c314c6 0x23de19383290871))))) (q (q (q (q (w 0xcbc22180b30d95 0x1b2e35886b30d36 0x5c14983791399 0x110c29383b50166) (w 0x173c3658507066a 0x28ec2d7862d0b96 0x12cc25e84c30e36 0xfe439b87570eba)) (q (w 0x2d7c38d46cb8c62 0x16041d285af1476 0xf1c1d689d8939b 0xfe425587370eba) (w 0x110c00883b893ab 0x194c59e864b065e 0x27542da85af0486 0x17ac2f680b70eaa))) (q (q (w 0x15dc28185cb0ba2 0x12c39b87570eba 0xfe42558371095a 0x1b2c5438439139a) (w 0x1d8c47b89370a76 0x1b0c07587691162 0x25824e6c7650abe 0x16bc2f589d5878e)) (q (w 0x2c400b8b110c66 0x144419a84430a4e 0x12ac1b889cd0ebe 0x1d8c29d86cb095a) (w 0x1cdc3ae88b1126e 0x1b0c47b80eb0abe 0x2bfc3b283f90ed2 0x2c3432146cb8d86)))) (q (q (q (w 0x10e621c88790b36 0x10e42a78b0d0c41 0xfe436580eb0d86 0x3b43a844398eca) (w 0xa4c15446cb8dfa 0x178c30e85cf04aa 0xfe449d81af01c2 0x1b2a154c53b0a4e)) (q (w 0xaa431382c3058e 0x10e43af83350886 0xaa6075876507f2 0xaa43ac84e50d85) (w 0x10e64a088648553 0x1d8c361c3cb1615 0x162434946cb8ec2 0x159c19c83310092))) (q (q (w 0x1d7c28285230ada 0xffc4c786cb0a92 0x1d5c3ae8a9707ee 0xddc3b280eb0e6e) (w 0x1b2e29d84b90ec2 0x16042c1897f0ec5 0x188431385e30c66 0x1b2c25c876101d6)) (q (w 0x1bf6154875b0ed2 0x1962458c55101d5 0x1d4c2a081f307fe 0x12dc25a88bf0d3a) (w 0x15b439b87570eba 0x7d22a0c5670b02 0x12432b867d028a 0x150454b84af07fe))))))) (q (q (w 0x159c19c8331041a 0x1d7c28285230ada 0x1d9439b87571162 0x1d6c154876106ee) (w 0x26e24bfc53b0dfa 0x178c15785cd059a 0x22fc3a986210c4e 0x14142b3856d0b02)) (w 0x144c3b28a150ebe 0x1d6c154876106ee 0x1bf64bf80eb0dfa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(22,8966185102140568354862),(47,1171478),(49,1121530463808970968),(94,65289816507427531120648328),(117,16644423726),(142,1094498417932353582),(144,180241),(168,12483526811),(169,98410317701146),(214,1805998429646979106),(219,1094477526137757862),(220,1324114368627269638),(221,1324114369164140550),(250,10994520702001000833034),(251,10994736874783114616842),(252,10994736881380184383498),(266,12415672380),(305,11289668611578937106450),(306,136904768422005),(307,11289920815357093109778),(340,1090000316936863790),(351,74957828291419568188260376),(378,8966131044649643204654),(401,1044962121573015718),(409,127005942538390),(413,12027736550504451858438),(437,8560266641833639411878),(457,5838684185),(512,6241755206),(520,134156726853683),(540,9335137998015416770772),(574,9335151511563212128460),(585,136903761952921),(607,1139531659856060472),(624,138553499295900),(625,133603213631638),(643,194620672491619),(644,194621209362531),(645,194621209395299),(662,8597223194669492920498),(666,1044962122311188519),(671,508966138433773641),(672,344394668365640100155781598441439379177478),(674,1621357445551800392),(675,1621361844068098120),(688,1139543212648317132),(707,9335043359741414219832),(712,13429734148749316948012),(713,2515288693821595292415957181939756),(714,13429788193594314162220),(721,9298244509318174605513),(761,13724918087124272185396),(762,13724936101522781667380),(763,13724936103172250435636),(792,68727060889677),(805,14351864145614343323654),(806,134698563895356),(807,14499438098204019736582),(808,14647012050793696149510),(809,1747451634491162658),(810,282280554242613596177798807570),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226665943074),(814,3350793),(816,2269453),(819,1769969632628015138),(820,1787984031137497122),(821,14499591248083033849922),(822,3187043),(823,1819509228529090594),(824,846779546028261515),(825,3186983),(827,9335043359741414219801),(828,3186987),(835,34458075451054643992690706),(838,8634085096041432768608),(840,136355885244595),(841,2028448957264014187361744988487686),(842,3187015),(843,1080959574590849070),(844,2990441),(845,14942313105852063088706),(846,15052993570294320398402),(847,3285347),(848,1094504467595583690),(850,2312442308819152052944432278290450),(851,132506990485703),(853,130307833077937),(854,3285353),(855,1090000867430719627),(860,8523350641186648252554),(861,122408203798455938494070850),(864,8486452629091186827310),(865,563012083009781857),(867,14026547292),(868,122407429021691294629068866),(869,73148646212345940218224686),(872,47834259341382),(873,58830785011792),(874,1135039612953690316),(878,262473513392659557448776171530),(894,8929233056750887477294),(947,8929061901822569136274),(1026,13429788191944845393964),(1027,95667176218673),(1028,62128917135430),(1029,6980165699),(1030,14832836817),(1031,109408387129442),(1032,9187564043226314358984),(1033,26391433527313),(1034,9150621011627119288416),(1035,9150621011629736509529),(1036,69518842983037269615321177),(1037,9150666047626010296409),(1038,483350),(1039,136351925075990),(1040,846779546229465235),(1041,102816283074587),(1042,62126769504273),(1043,9150593986187708997784),(1044,1094503917638443206),(1045,119311441690777),(1046,544999334170386520),(1047,544999332492353561),(1048,247613398103517356856889933858),(1049,100617260687510),(1050,12282380438),(1051,100615380738099),(1052,119311240405195),(1053,544997684231667760),(1054,71334740879533037279838348),(1055,483342),(1056,1058448728514674830),(1057,103366643630123),(1058,828762948495417479),(1059,76473524293741835720483018),(1060,1094478076094898346),(1061,62126769504303),(1062,1080949679992873053),(1063,101167351095319),(1064,12415672368),(1065,481917598943272974),(1066,4464621021529240969264),(1067,73450951463264430974533678),(1068,1094477525801844870),(1069,544971292731129894),(1070,8892375605098747134086),(1071,3691192334),(1072,68723839295544),(1073,725165861937872960),(1074,1139543212648366288),(1075,1044962122311065775),(1076,1121523864993988761),(1077,1121523865665077401),(1078,1139547611231568050),(1079,851266649557827642),(1080,1121530463808848073),(1081,6752228991040782237832),(1082,102814874558598),(1083,8264992611671437213754),(1084,139103322218696),(1085,76473708765677925569274056),(1086,963870386218524806),(1087,1117010367546572857),(1088,1040432131183337622),(1089,1121530462063755417),(1090,1117015865104793657),(1091,14315123807345938333762),(1092,1139547611231617208),(1093,136903694680231),(1094,103366643826827),(1095,67706745750898610778406958),(1096,1058448728581857446),(1097,1062978718233223343),(1098,1139547611231699122),(1099,1094504467595583658),(1100,1094503917571162290),(1101,1139547611231748312),(1102,9187528005075795230806),(1103,1139543210836205744),(1104,132506654916783),(1105,1044962120432017583),(1106,1040432130981970062),(1107,1089997560506671187),(1108,1134992872366907451),(1109,68723839205405),(1110,1117024656030490688),(1111,133046746112064),(1112,128108608208942),(1113,544997684231585830),(1114,123155772080155),(1115,842269899086741643),(1116,132505111232679),(1117,842274297670213779),(1118,132505715417264),(1120,7584096344),(1121,1135030261869445213),(1122,138554573168849),(1123,35737886384145),(1124,6494024117452704669832),(1125,1135039612953886896),(1126,1135039612953501872),(1127,8929287095548503801968),(1128,2028404386284037923462672724082694),(1129,247607957051759257103510880262),(1130,128101225758776),(1131,544999333096259609),(1132,119307481817234),(1133,1053908840372183095),(1134,563016481592983602),(1135,12684107832),(1136,1116976274834137143),(1137,9150422825756194070571),(1138,134156727894099),(1139,1008875042450677819),(1140,102814672461867),(1141,463901001343385614),(1142,563016481593065532),(1143,8966176081197418266670),(1144,544999333096251417),(1145,463924642386993199),(1146,129207784136843),(1147,123709353738286),(1148,129207784038539),(1149,66524816007216),(1150,544997684231733304),(1151,1139543212648317098),(1152,1103505068840812700),(1153,139102985822269),(1154,1139544862318485724),(1155,517967838720778295),(1156,136355885498585),(1157,139100838338653),(1158,517946946456313882),(1159,486447588594638895),(1160,4464634540573453688881),(1161,96218408689806),(1162,517972787932512298),(1163,139102986403949),(1164,139102985756733),(1165,1085497268072218825),(1166,463901551636135983),(1167,132506722107501),(1168,950360688727310483),(1169,905332938857906342),(1170,1044949474571321408),(1171,1080959577744744497),(1172,1080943079768596527),(1173,563012083009683516),(1174,1116927895785627673),(1175,563012083009585200),(1176,16175169744),(1177,136904298930380),(1178,100616455241779),(1179,9298280542513307254996),(1180,544999332425170969),(1181,16712106200),(1182,134698295427128),(1183,136355885326525),(1184,132506252378321),(1185,76171514199766513923891408),(1186,1094477526070509718),(1187,1094477526070542490),(1188,222108463186019),(1189,139104060383445),(1190,8486466091509342396455),(1191,116561923940489),(1192,119311374540934),(1193,133605831188693),(1194,136905573982409),(1195,1008925625220300846),(1196,118209782145162),(1197,1094498968359362743),(1198,563016481593032760),(1199,68725986967626),(1200,30226244881179669325561862),(1201,134698295296056),(1202,127007620407462),(1203,1099011915513651410),(1204,68723839270941),(1205,5838954521),(1206,138554371817693),(1207,132505110683753),(1208,134698295427160),(1209,563012083009732682),(1210,1121528813870252208),(1211,6174621755),(1212,247614305056154502556540813318),(1213,56630755123222),(1214,1643868843061641250),(1215,8929273593548399558702),(1216,123709622419609),(1217,63227757641747),(1218,7181402141),(1219,9298244509318241820880),(1220,7181451306),(1221,213009),(1222,4464621029226963206169),(1223,68725986902042),(1224,101712946692184),(1225,385050),(1226,6174687291),(1227,1099011914909311159),(1228,8966176068551893532811),(1229,62129655578721),(1230,136903762043084),(1231,15503999174),(1232,133606435250374),(1233,68727262249057),(1234,129206173646947),(1235,127008761372883),(1236,69521204589670402100478086),(1237,136905506873557),(1238,48384350666807),(1239,9298226493270062104711),(1240,237590),(1241,132506655146150),(1242,5838921754),(1243,132506655146167),(1245,100616455266454),(1246,6510280777),(1247,4169401060955410587718),(1248,66526963793945),(1249,16175169617),(1250,14831853656),(1251,544997684231815238),(1252,9335151500564067975214),(1253,12282175623),(1255,8389402712),(1256,7181320218),(1257,1269782),(1258,279804675123404145043559301126),(1259,30790016974873),(1261,563003285574426704),(1262,1044962122311344342),(1263,8966176068551625236614),(1264,76473745654670720973348961),(1265,837769598262952107),(1266,14026358854),(1267,5838921742),(1268,9335169527061367455961),(1269,544965794837241878),(1270,168800160858396484364908356664655144878146),(1271,116004383023174),(1272,114906549289064),(1273,1008901982431936558),(1274,66524144877593),(1275,247613398103517356855681761295),(1276,47832514355250),(1277,62129655521328),(1278,76171514217785310546993368),(1279,134156726853715),(1280,9187451427388851503174),(1281,1085497266327126161),(1282,136904768684199),(1283,130299712045153),(1284,3689745179342975287321),(1285,1080959577744744508),(1286,56630755123282),(1287,891353100192596835057327996998),(1288,563013732679901276),(1289,100617193570454),(1290,136904701657304),(1291,127558852821175),(1292,1062978719843057746),(1293,8560329705974331408583),(1294,1044962122311319752),(1295,1040455773099458665),(1296,4027015210),(1297,68723839295530),(1298,1139547611231781084),(1299,851280397145038994),(1300,132506990485680),(1301,972895731106103367),(1302,8389402704),(1303,14563418204),(1304,14832836705),(1305,9298276039463033012434),(1306,62870046267194771252543623),(1307,7584096348),(1308,62128917282904),(1310,127008761258150),(1311,544757696257672149703024853132),(1312,95661270106158),(1313,14610325769466728251436),(1314,1080959576469938222),(1315,14563418192),(1316,14563549281),(1317,66524816048153),(1318,8389533793),(1319,2028448957264014187361744988528646),(1320,7181320251),(1321,5369315345),(1322,6510166033),(1323,9187451394952519974969),(1324,101167352135857),(1325,50582501416989),(1326,136905574031573),(1327,14026547288),(1328,972895731105456151),(1329,9298280542513911234761),(1330,1085496718383513805),(1331,1085494518957662409),(1332,1121528814205984976),(1333,129758144512204),(1334,557139516568277056614746669084),(1335,1139544312227045589),(1336,35738087784477),(1337,108807788399861599707005000),(1338,9003074053146342563886),(1339,1094504467595583709),(1340,851278747542053002),(1341,128101225758808),(1342,9335147005764091478195),(1343,562985691509047338),(1344,68723839295536),(1345,119302850658359),(1346,483345),(1348,237585),(1349,13355319310),(1350,35737819283481),(1351,101167352135815),(1352,8929066404872709161106),(1353,116560246309013),(1354,1139543212648243401),(1355,7181402194),(1356,1085489020191482032),(1357,9003105606938889191635),(1358,2028461339082590766840669842800674),(1359,66524815949849),(1360,20106703344301110340738612848971055138),(1361,14161469587),(1362,94018714427538),(1363,8633918497494601515146),(1364,284756435280554673344960806918),(1365,1139547611097555160),(1366,136904768684215),(1367,4612231004565807792185),(1368,436899747296108626),(1369,11326598117525976858630),(1370,116004383023126),(1371,136904768684185),(1372,75263934283220617913843758),(1373,5838921757),(1374,139104395854029),(1375,133605831123122),(1376,563016481593114706),(1377,1094501715594895510),(1378,72544183036799307769004078),(1379,544999332492271641),(1380,66497229585940075653529739),(1381,15089828501748159987722),(1382,123617277192009961460629538),(1383,2535600817311215543855833514786850),(1384,15503999047),(1385,9298276039462093471922),(1386,9187573055923462799573),(1387,2028456387322249135360833805762570),(1388,8389484573),(1389,139104932790485),(1390,117661972979863),(1391,5838675985),(1392,8301818548025683533870),(1393,8633923006042299809963),(1394,262474119589653374185372729350),(1395,128654538793103),(1396,11878801464),(1397,1085497266527543352),(1398,134156727500883),(1399,15089733908562725429258),(1400,3689745179342975287318),(1401,12027736550504988753992),(1402,7583907857),(1403,7969822190145161576593),(1404,5838708761),(1405,130300517449820),(1406,8707881128468557938734),(1407,123706735771694),(1408,8389279773),(1409,98414076256338),(1410,63228093325338),(1411,66526292623385),(1412,73450914556247342731542574),(1413,563012083009781840),(1415,13318846477486608433158),(1417,237582),(1418,91819019985034),(1419,563013731270271005),(1420,1237018),(1421,12684107824),(1422,1139544860908806301),(1423,1135039063265132748),(1424,1139541013624946888),(1425,8892393603553398472750),(1426,563013182588420181),(1427,76171477315286115515269330),(1428,1139544860907806776),(1429,247614305093043486554576797702),(1430,30226355602178159979806738),(1431,30226355602178159979806747),(1432,2271899778577775247328590166507581),(1433,277330306866276256178634063906),(1434,101167352135706),(1435,563013732679901244),(1436,1269777),(1437,1089974476467519658),(1438,2535581007852255610590876081225762),(1439,30226355602178159979806743),(1440,103366642786331),(1441,2535600816101810032318700660949026),(1442,66498742345056558871937164),(1443,9335169527061367455956),(1444,21011026356650375228764521093730361361693957013538),(1445,48384350699527),(1446,129758144512221),(1447,8597155617033971507350),(1448,846779545692643467),(1449,110016824881923523581935690),(1450,14160846940),(1451,270248416523952154),(1452,1058449279075721355),(1453,9298280542512233455817),(1454,1139544311555875029),(1456,139103053611165),(1457,1139540461520126109),(1458,247605539200129040543652265994),(1459,136904701575351),(1460,129207783759947),(1461,842273746773524627),(1462,16711876725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084175,get4 s2084175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac15485131429 0xb4c1748752917f 0x18842f185cd04aa 0x12bc2b6813503ce) (w 0x1bf445f875f0a0a 0xddc3b280eb12fe 0x29b2169c2a90ec2 0x18ca37ec4b30986)) (q (w 0x16bc37e8a970b92 0xb4c1bb8765158a 0xaa43b087630b06 0x3ac49b853b0a92) (w 0x17263b482d311ee 0x24da37ec33515fd 0x141437e85230a76 0x1d843b285c90ebe))) (q (q (w 0xb4c47b80eb0552 0x283c34c85948b93 0xd541c785a9041a 0xed429185670ada) (w 0x22fc3af85050dfa 0xddc16985c90c56 0x18243ae82a90ec2 0x2aa2154c76501d6)) (q (w 0x11644e742d387ee 0x292415443f78552 0x16a44f087628b53 0xfdc3b482a901d6) (w 0xf2c43287628b53 0xef42e145c9877a 0x1bf601389508d33 0x277445fc44b0a61)))) (q (q (q (w 0xaa445885a90a26 0xfdc3ad45a98eb6 0x166c53a84ee87ef 0x186c3ad8459133a) (w 0x3ac15483f70ed2 0x26e61fc8a0c92ff 0xce4198854109dd 0xddc28287690a46)) (q (w 0x14ec4bf87610d96 0x1d7c4dc87590eb6 0xaa43b284590b52 0x1da42e484f28d97) (w 0xaa422c875b07ee 0x255c15445c98d96 0xce419885408d97 0x15024bfc50506ee))) (q (q (w 0xeec29483c50026 0x1da4365897f076a 0x1d841bb850507ee 0x1d6c2d4875f0b92) (w 0x250453243f78eca 0x1d641fc8ab88a83 0xaa407583f7090a 0x111c47742a98eca)) (q (w 0x20a4286835d13ba 0x16a61de85c087ef 0x153c0168a771449 0x1b2e07381868b93) (w 0x27ca4bfc26b05c9 0xd2c5a449cd88b2 0x1d742af88ef07ee 0xaa42e387370eae))))) (q (q (q (q (w 0x11643ad8ab107e2 0xcd44f785da93b3 0x1da24f0c75f0a1e 0x271451249cd939a) (w 0x11643ad899d0b36 0x27be15489cd01d6 0xda42e486c111dd 0x27622e4c75908b2)) (q (w 0xcd422c875b137e 0x27342e483f70ebe 0x27bc3ac82a901d6 0x12cc482876287ef) (w 0x17e42e489d907ee 0x1d6415489cd01d6 0x12cc4e443f793de 0x22c431182af12ae))) (q (q (w 0xaa44e680eb0bf2 0x143c22285da8b93 0x273407585f90b92 0x2782360c3f70552) (w 0x116436087590b92 0xaa44e680eb0bf2 0xef448f43f787ee 0x172625c84ed0c66)) (q (w 0x1d8c2a480630bc6 0x12e41fb80eb1472 0x160442b46c18eb6 0xf2c36185af0ec2) (w 0x3ac29d85490ec6 0x22c63ad84b90552 0xed248fc0630d2d 0x2e435283c5069e)))) (q (q (q (w 0x16244abc98f081e 0x215c3b08377152e 0x247c2f186330b02 0xaa42e387570eba) (w 0x1d6c25c83f701d6 0x239454b46c18d82 0x23963b088578a1e 0x247e3b48a450eb5)) (q (w 0x140c29183ad09e1 0xfc425583710aee 0x155447288ef005a 0x12e407582a9123e) (w 0x1da4360875f0eb6 0x174c50c402d8a76 0x2a5a360c8ef07e2 0x1b043b0837712ae))) (q (q (w 0x1d8c2aa832b070a 0x17ec3198581146e 0x1d5c3ae802d0bc6 0x12e407582a90b8e) (w 0xb63b489f30eb6 0x23963b48a4d0eb5 0xaa425c8b230d81 0x103c1a786a491df)) (q (w 0x171248fc4ed076a 0x247c1de895783b2 0x2a5c2c4898f0172 0x1d8c477876106ee) (w 0x178c319858111ca 0x1d7401686210c4e 0x3ac15485c70eae 0x1d6c3b484b907ee)))))) (q (q (q (q (q (w 0x116c1b9869a805b 0xfc421e84ab08c2 0x157c28585db0d62 0x1a4a22dc5030b8e) (w 0xf141df80430026 0x263c1dd83f307f6 0x12e41bb8a970da6 0x15543604013866a)) (q (w 0x178c31985810d2e 0x149c009876108b6 0x22c43af83350a46 0x1cdc3ab875d0a76) (w 0x1d6c25c80eb0552 0xfdc31080ea8027 0x1d5417d8b3c88b7 0xf2c51c89db08c2))) (q (q (w 0x1d7431388ef0ec6 0xfdc07587370eae 0x178c31985810c6e 0x1d6c25c801308b6) (w 0x16f421a89e488c3 0x12e431985810b92 0xddc54b85830ec6 0x178c31984610ec2)) (q (w 0x4c3ad84b908b6 0xc42009c769005a 0xcd4584402d85f6 0x7642e1445b865a) (w 0xcac2ce8a2488c3 0x1a5e2fc893a8b93 0x3ac15483f70026 0xfde54d85da8027)))) (q (q (q (w 0x1d6419a85230a06 0x1d7c29d88f709ca 0x4c08e86c18a9e 0x4a3adc0eb0552) (w 0x2c432b48b189ca 0x160c2818afc91cb 0xcd431985230b02 0x1da419284e50eb2)) (q (w 0x4742a7875f0a76 0x178c07582a90026 0x614256475b8eb6 0xde404389790886) (w 0x1d6422d83b50772 0x16342c187611162 0xd2c39b875d0c66 0x1d6c31085e30ed2))) (q (q (w 0xaa4009811d092a 0x16ac520445b81d6 0x18842f187690c66 0x12543ad8627055e) (w 0x3ac1548013023a 0x1184313445b88b6 0x1d8c4a085550e6f 0x47424a88f708b6)) (q (w 0x116e07580130552 0x1d6457082f50a01 0x12cc075849509ca 0x4c08e84c30e36) (w 0xbd622d87690552 0xbd42fc86c10c41 0xaa4009811d092a 0x1664195401381d6))))) (q (q (q (q (w 0x91c333868081d7 0x174413e85f68553 0x5140c642f58b96 0xcac2cd8b4688b7) (w 0x199e070818a8aab 0x196a340c32709bd 0x4d40c446c18486 0x1a6c36685f28e37)) (q (w 0x1b3629d85368be7 0x1d6e14384170be5 0x1d7620185fb0bb5 0x1d6e31c875b0c65) (w 0x165c54a894b0655 0x118623086228ec3 0x1da619283290939 0x1272458c0f71039))) (q (q (w 0x9bc174449d86d2 0x23de344826291df 0x2d1a48fc41d0811 0x2ada4a5c3290b3a) (w 0xca42d049bf8aa2 0x18642d683149393 0xfe421f45ad89e6 0x27661fc843c939b)) (q (w 0x15524edc85905c9 0x954152455590f2 0x27962cd864293c3 0x16742de861b0c85) (w 0x27ce213860493df 0xe740374a0f8c46 0x28e644286149433 0x28ee01280c90011)))) (q (q (q (w 0x12ec3c083050e39 0x7ec1734a418972 0x29960f38222948b 0x1dfa536c2f10625) (w 0x7f41744a75857a 0x2a5623b89ce950f 0x8c254dc50d0afd 0x11dc3bf4aa983ce)) (q (w 0x150e2a18b3c9563 0x18da55cc2bb0059 0x2b1617d83110506 0x195a570c2390ca5) (w 0xcaa57ec13f0286 0xc4257fc4d509a2 0x227a584c2ed0572 0x8e4337489f87ba))) (q (q (w 0x2c460cd8128961b 0x2c8e213841d0bb5 0x8ca5a4c3050c91 0x140c2984b5f811a) (w 0x2dc60fe82e696df 0x8d25b9c50d1645 0x15044994b75840e 0x7042994541891e)) (q (w 0x16a62c085a896ef 0xe0220ec41d15b9 0x2b762bf85790736 0x60a5bcc26f05c9) (w 0x1a825bdc17f017e 0x182c3194b7d8b4a 0x27fe4ff89728c17 0xb8a5bfc1c1045d))))))) (q (q (q (q (q (q (w 0x5ea5c0c2e70196 0x12343844b8380de 0x8925c2c2b3110a 0x27f43104b87835e) (w 0x2e26302893a93fb 0x225c5c39707d1 0x9c42f04b8d818e 0x2e4610588d2971f)) (q (w 0x2a025c9c1fb1521 0x72c1554b95848a 0x2e660f78220972f 0x267a5c2cb850ee5) (w 0x80c2bf4b9b867a 0x19141d284de973b 0x8fc3704b9f8c8e 0x2e8e12f85ce9743))) (q (q (w 0x2e96313853b0b61 0x2e9e2f184590c41 0x14e25d4c25f0529 0x88a5d5c0210046) (w 0x9c29c4bad847a 0x27860d789e0975f 0x3aa5d8c1b30f9d 0x6bc49a40eb917a)) (q (w 0x2ece28285cc926b 0x15f25dac5f9132d 0x190c3228399144e 0x26741fb457d8b36) (w 0x17742ed80cf0afa 0x17e449d8b230bf2 0x15e41cd857e8afb 0x289e22283f68737)))) (q (q (q (w 0x2ede3b9885f0e11 0xaa5dcc3350771 0xf3c2da4bbb8686 0x2efe044818a977b) (w 0x1dcc3848bc181ce 0x2ec65d887729787 0x1ba25e2c23d0625 0x1cc0c44bc7879e)) (q (w 0x2f2e04489e69793 0x24ec5918a270bb5 0x2f364c98012944f 0x2efc0094bcf826a) (w 0x2f4e0708bbe97a3 0xeea5eac3cb076d 0x16942bc4bd7866a 0x195c33e4bd98736))) (q (q (w 0x15c58a4bdb83ea 0x2e0458ac231045e 0x10ac3014b8185ce 0xab25eec6490c8a) (w 0x181a5efc1c901fe 0x4aa5f0c5dd157e 0xf342784be388b2 0x2f9e51e834497cb)) (q (w 0x2fa63d083350f35 0x177a5f5c50d0a65 0x74c1174bed819a 0x74c1164bef83b2) (w 0x12ec39a4bf183b2 0x11dc37c4bf38972 0x25042e14bf58e66 0x2fe62cb85be97ef))))) (q (q (q (q (w 0xeda5fdc3770769 0xcb41dd4bfd86ee 0x30060e482ac97ff 0x300e37b85e50de5) (w 0x1c2602c5f90c89 0x301e05080a90746 0x236609888d90251 0x30261bc837312f1)) (q (w 0x2b72605c3a50b41 0x178c5764c0d83fa 0xdae1b4836a95db 0x2de2461cbf31185) (w 0x302c3234bed97da 0x7f44654bf38c8a 0x13942034c0b845e 0x30460df8b5e981f))) (q (q (w 0x304e1ed83e10655 0x305600f80250465 0xaac1528c17971a 0xe7c43c84de9833) (w 0x188a60dc42b16c2 0x109c4454c1d83ae 0x2a7260fcc1d0c0a 0x16bc107827f071a)) (q (w 0xe362d886350c66 0xfb61f6832507dd 0x2dba1f7c32907d1 0x1641034a9d865a) (w 0x74c5f78b6f8466 0x14f42d84c2183b2 0x30962ea85109847 0x168a613c0390255)))) (q (q (q (w 0xba614c3271282 0x13cc1dc8359001e 0x1922017c3cd0136 0x16fa04dc6451836) (w 0x1cc11843598a92 0x30ae22682aa9837 0xcaa616c377095d 0x7bc2b44c2f87c6)) (q (w 0xda41ae88289863 0x30d62a885329867 0x30de29981dd0465 0x30e61a28005080d) (w 0x14a261dc46b158d 0x11ac3804c3d8a0a 0x11ac37f4c3f8f2a 0x11ac3844c418efe))) (q (q (w 0x11943eb4c4388c6 0x1c1a622cc430e2a 0x9da623c7bd08ee 0xfaa624c5d7019e) (w 0x1782625c3270652 0x311c3e44c4d87e2 0xddc3fb4c45988a 0x314602c822e989f)) (q (w 0xaac15280c704ed 0xcc080813098a7 0x3146628823298ab 0x14462bc3a900dd) (w 0x31660be81830c92 0x232c311842701d5 0x75c11940eb8c4e 0x155c4654c5b83ba)))))) (q (q (q (q (q (w 0x317e12285b298bb 0x2e32630c1c10a1d 0x318e17282e703f6 0x245e25989170b65) (w 0x319634e80810cb1 0x286220ec4490839 0x310c623444980aa 0x30060838c009433)) (q (w 0x17ca352c31b0d49 0x6845ed45f38a36 0x2cf628c8b3c97b7 0x2b3a2a1c5170a85) (w 0x145c5504acf8a32 0x24400180929543 0x434002810e8123 0x4361378bec8127))) (q (q (w 0xee2087c0071725 0x2e4e19a83cd00fe 0x286a3a9c9930ea5 0x149250dc8290a1a) (w 0xf3437b4bed8a0a 0x311e5b7822e9887 0x8ca633c3350a4d 0xe02634c073035e)) (q (w 0xcd43f74c6b872e 0x33606685e098db 0xee2637c05d1629 0x14f44014c718796) (w 0x1841014c738fde 0x191a63ac5790aee 0x14f43fa4c7789ae 0x2f9c29c4c798fce)))) (q (q (q (w 0x31ee2f287ca97cf 0x7f45c04c7d8f8e 0x3206062814e98ff 0xa9a641c3a900e1) (w 0x15c42df4c858206 0x32261358be0990f 0x6dc5f081c50a1d 0xfe42e54c8b84d6)) (q (w 0x323e0e881b6991b 0x1bca648c4210c09 0x17943fc4c93879e 0x16143494c958ffa) (w 0x325e1058b648b0b 0x1dfa347c1ad0d1d 0x326e3be8c998bca 0x1dc264ec0e91399))) (q (q (w 0x14f430a4c419882 0x32860728658993f 0xaaa651c24f0461 0x941534ca5804e) (w 0x1a72653c26b036e 0xf3c4974ca98d82 0x32b623589cc9957 0x2fcc5ee89c90c05)) (q (w 0x143c1a085369393 0x8400f82aa995f 0xd941b186269963 0x32d60e482349967) (w 0x210265bc0c505d1 0x4141534cb991f2 0x32f60e582a49977 0x18da65fc1c517cd))))) (q (q (q (q (w 0x184a576c4ad15da 0x150e59e854308ce 0x189c660c1d30a6d 0x330e2a4844d08aa) (w 0xb04662c1bd0555 0x170c2ce83e8998f 0x17e43114cc98b7e 0x33361bb89769997)) (q (w 0x333e07b80e70e0d 0x33463c489c10e01 0x334e3ea89c10e25 0x60c0be805100dd) (w 0x84103823099ab 0x4e438f4cd78006 0x1c04074878699b3 0x1bfc074877099b7))) (q (q (w 0x39c3864ccf999e 0x2ff43bc4cdd8366 0x33860d9822499bf 0x6cc3f64ce380f6) (w 0x8ec1894ce58efe 0x33a604483ba99cf 0x3dc14c4ceb866a 0x8840228b9099db)) (q (w 0x74411a4cef844a 0x14942f1841099e3 0xc42208c61510b6 0x1240fb4cf38566) (w 0x16920fbc2d505ae 0x4040044cf58752 0x22422d4cf781fa 0x1dcc442829688b7)))) (q (q (q (w 0x5e403584dc99f3 0x20432b4cfb82fa 0x33fe41f878899fb 0x1f9a5d1c3f91745) (w 0xee41db833506ee 0x24a440387a49a03 0x1de40d987e6900f 0x28a681c22510a6)) (q (w 0x177a682c0a703b6 0x31dc3924d0784d6 0x31de17982f10f96 0x622684c1bf0465) (w 0x1b9a685c14500f6 0x131434d4d0d80f6 0x2b3617d8acc9a1f 0x21624f6c9ed09e1))) (q (q (w 0x34466288233011a 0x17d4689c6c10d9d 0x186430a846d050e 0x2a8c2034d158622) (w 0x131414185f29547 0x24ac31a83110992 0x131434e4d178b06 0x105c2f944c58992)) (q (w 0x13c431984ef07a2 0x345c17d86c1098a 0x26f229fc5830a7e 0x132468749bd88e6) (w 0x345e2f7869a9a1f 0x34660e780ff0555 0xc4268dc5c718a5 0x5c0dc4d1d90fe)))))))) (q (q (q (q (q (q (q (w 0x182e30584ec8373 0xcaa68fc14b0011 0xe442c94d21947a 0x348e0ff82308b27) (w 0x2f9a45bc08b116d 0x2da45ea4d259756 0x7241194d279336 0xc4455784ee9a53)) (q (w 0x79c511879a955f 0x34ae0a0864a9447 0x1e6a696c5490c45 0x288c3c34d2f9a3a) (w 0x34c624c86249447 0x34ce3cd82f31a39 0x143461ac1c11869 0x50404388d29a6b))) (q (q (w 0x18d416c818b0422 0x29fc540825d051e 0xbcc39f87bf0f5a 0x19a45214d378562) (w 0xbcc69b83109487 0x12644e787bc9a6f 0x155c3134d3988b2 0xacc3838d391a77)) (q (w 0x1ef269cc861055e 0x34f622c84991182 0x7da69fc34f0a45 0x140c33d8525051a) (w 0x16042c785790cd2 0x14ec15882f30c6a 0x34f431286270bc6 0x218415782b30e0e)))) (q (q (q (w 0x1efc3e08d390f8a 0x34e63e182170e7e 0x14342c0864d144d 0x1dc46998d39112e) (w 0x19363e1879b05e6 0x1e6a699cc7d0c69 0x19ec0fb4d3990c2 0x29fc54082090cd2)) (q (w 0xac4179873f0f7e 0x1f1c12f879b1a72 0x7de10b864d0ee2 0x13ca326c2450dcd) (w 0x91c1ea853b1a7e 0x1f1434184c50b7e 0x19a432d85810ac6 0x18d431b82370a7e))) (q (q (w 0x1ef469b8a8103d6 0x85c39f87bf0f5a 0x1f1229fc7c105e6 0x189c31a85830aae) (w 0x17742f1853f0932 0xad415882b30e0e 0x143c43082af10fe 0x157c3cd82f30ee2)) (q (w 0x291c031453f8b8e 0x18d437385e3079a 0x29a42e18581049e 0x9341ac467b8a92) (w 0x18c2f186350b02 0x19ec1de84f308b2 0x14ec5d384f28cf7 0x160c36183cb0c6a))))) (q (q (q (q (w 0x1ef4179867b0f8a 0x178c59b889c8cf7 0x19ec24c86250c4e 0xabc43f82b30e0e) (w 0x1dc429f851d10c2 0x7de0fb879b05e6 0x14fe179814505ad 0x288c0fb87c704be)) (q (w 0x7de3c3879b0ee2 0xa3e16b828f030d 0x101a33dc2451779 0x2aa2361c5e1157e) (w 0x288e0c482d900e6 0x2dfa523c0730465 0x33cc3834a7f96de 0x192a5b7c7711553))) (q (q (w 0x95429f4ba781e6 0x7de3c3879b03ee 0x2fe269bc6a50959 0x23ec3e44d398a9a) (w 0x1f2c0ee81d91996 0x1e6c0fb8771046e 0x23562f188d49a7f 0xc526a0c19109cd)) (q (w 0x166c6234d4390fe 0x24ec665849303ae 0x5145114d45858e 0x34fc3c382eb1a8f) (w 0x4cc06b81109a93 0xf466b8d4b8262 0xcac6238c21117a 0x19242fe859d0b2e)))) (q (q (q (w 0x35360fb87cb0c8e 0x139a363c6c70b85 0x7dc3e58d4d09ae 0x7042868a3c9a9b) (w 0xcac64f8d4f8f82 0x21f40984d518b36 0x1da466b81d502fe 0x16846108c470752)) (q (w 0x17e43e485fd1aa2 0x191c3e286490bc6 0x14023b4c1f70f96 0x16841d0861708b2) (w 0x1f242fe87691aa2 0x1f1432485e30bf2 0x21fc0fb87cb0c8e 0x7dc3e586470bf2))) (q (q (w 0xbb41e88ca88ed3 0x23ec18884f108da 0x1f2443f85e30c2e 0x1efc3d68c050c8a) (w 0x21f63cd87710e7e 0x32a61188073107d 0x353c47d853d1a29 0x35142d087c910fe)) (q (w 0xd2c3de887d0c76 0x12cc5b084db09ae 0x35246a687c50ed2 0x1cfc3df8d411a7e) (w 0x7dc3e587710f0e 0xb620fbc5c70f36 0x29b43cd41f383e6 0x8dc3c381f70e4a)))))) (q (q (q (q (q (w 0x4dc1788a228ed3 0x1da43c3879b0e4a 0x914189413783ee 0x61c167829683ef) (w 0x333c3b882b316de 0x1e1c3cd81370e0e 0x1da6189879a826f 0x104c2fb487d846e)) (q (w 0x3cc022864a94db 0x207441f82db01de 0x1efc3d68653028a 0x1dc43e3825f0e7e) (w 0x21f43cd82ed05de 0xb6c0f38ca896df 0x1dc43e3825f028a 0x4dc3c38b6f0f0e))) (q (q (w 0x6040c78c56826f 0x1c06580c102fa 0x19242ea8c49171e 0xb625b7c2730c8e) (w 0x304c2804c4983ce 0xb6a62bc4990bfe 0x17e43234ca98292 0x7845fc8c2099af)) (q (w 0x34fe57a86e69a2b 0x192c04280f30315 0xa3c570813d0282 0xc420a0c3110626) (w 0x88a0a0c1410562 0x1eb40a0428f8112 0x1dc40a0c73f0f7e 0x1f2c3cd82f30eb2)))) (q (q (q (w 0x151a6a0c1370f0e 0x3516292852906a2 0x34aa6a4c2910315 0x34ae329813d827a) (w 0x23425d3c0ef174d 0x35360f481ed0362 0xb526a7c47309d9 0x5043cd4d5183de)) (q (w 0x9546a841418ee2 0x354e2be88950f86 0x4dc3ac81410f0d 0x8f41ac87c48283) (w 0x15a41108581046e 0x140c28687c303de 0x16741954d539aa6 0x354e6a987c09aab))) (q (q (w 0x29b62e68a6d0ba1 0x196c33686cf0a0e 0x15f26abc2b10ca6 0x2044684d598a1a) (w 0xa6416682270022 0xbbc0d98d5b90b6 0x1efc3d68d5a9abb 0x14ca6adc2ef0e7e)) (q (w 0x235628685dd11aa 0x11c2ca823d10a5 0x1f0c2b685690716 0x95416688d111aa) (w 0x1efc32d86c50f5a 0x357e176873f05de 0x2d8430c8b6f1889 0x23542998a3d0a76))))) (q (q (q (q (w 0xbc439282eb0a1a 0x1f243cd87870282 0x23925b7cd4110fe 0x7bc2b682db0096) (w 0x357c14b8b6f0f86 0x19bc329866d0a12 0x171c6ad81af0362 0x35743e082ed05de)) (q (w 0x1e6c0a087c910fe 0x4dc3ac8d410c56 0x1efc39f87870ee2 0x7b465448e58f5a) (w 0x2dbe2e880b50cae 0x141c0f7813d05b5 0x19bc329866d16de 0x97c14b8ba90362))) (q (q (w 0x1eb46ae88e50f8e 0x1d643b8873f0f7e 0x50417682ef026e 0x21fc3e4879b0f0e) (w 0x124c546870691cb 0x14ec3e28621047a 0x140c28785250b2e 0x335c26c84db07ee)) (q (w 0x6cc28e85f9180a 0x17dc20c84ac96df 0x4432b80b50b9e 0x89436781ed05a2) (w 0xc34337865b0442 0x1f1c12f8ba90536 0x1efc3d681b316de 0xbbc175862b0e7e)))) (q (q (q (w 0x1824178872505da 0x143461887c28bef 0x160426c83f70a06 0x1f042fc8c0519ae) (w 0xc345cc8d5689b3 0x2dbe12f82ef052a 0xb6c0a481470cad 0x1b3c536850703de)) (q (w 0x19bc329865b0cda 0x1f1c12f8b6f0362 0x1efc3d685f709b2 0xbbc175862b0e7e) (w 0x1824178872505da 0x1e1c3cd814111ca 0x350409b87590ee2 0x51e00888d08283))) (q (q (w 0x9c226cc08519f9 0x11c25845f7819e 0x14342f083f111a2 0x95439f87bf0f5a) (w 0x89c3b882990022 0x23963c381370eb2 0xf945b7c5970b81 0x8f411d87c50dce)) (q (w 0x2ea61878b99846e 0x1eb426c4c058f86 0xc3c58688eb0e7e 0x95c12e8c0503de) (w 0x6cc14a873f0f7e 0x13665cc822084bb 0x89c14c8047028d 0x13643e180478ad6))))))) (q (q (q (q (q (q (w 0x1eb416686490b02 0xbac0d9873f0f7e 0xbc439284d705de 0x51e0d9885b04ba) (w 0xf942e08581008d 0x8ec11c87c50dce 0x7bc1878237047a 0x1efc3d68ba90f86)) (q (w 0x5043cd887f0e7e 0x1dc409b87591a82 0x160461840478f0e 0x19b41f285090b82) (w 0x8ec57087c50dce 0x1f0c1878237047a 0x1f1c02381af11aa 0x1efc12a825f04ae))) (q (q (w 0x21fc0a387c10e7e 0x35040a087c90f36 0x1e1c3b881370eb2 0x11c6a88c04808f) (w 0x35040a0879b10fe 0x11e3c381370eb2 0xcac51e81af11c9 0xb3c177850d0b36)) (q (w 0x21fc0a387c1059a 0x192409b87590f92 0x1c9426b86470bfa 0xbac0a0879b05e2) (w 0x1dc412f87c7008e 0x30c212bcd410f0e 0x1f0c329866d0a12 0x97c324858104ae)))) (q (q (q (w 0x21fc0a3873f0f7e 0x1dc409b87590f92 0x135c17682ef05d6 0x1e1c02382f10e4a) (w 0x95e0a08d410f36 0x97628685fd1a41 0x141c12e85cd0f8d 0x216c0d786530cda)) (q (w 0x1f0c3e0873f0f7e 0x2e9c32942cd8bc6 0x191c2cd82cc89b3 0x135c0a387c30c92) (w 0x2c40a48656828f 0x1cfc3d6829705b6 0x7bc42d81b10cde 0xbb43928257028e))) (q (q (w 0x11c17582ef05e2 0x1cfc3df879b10fe 0x4dc3ac87710f0e 0x11e3e481411a82) (w 0x13620a3c5e90cdd 0x6340f6814983d2 0x1cfc3df87ad05b6 0x14946a941b18112)) (q (w 0x17e424c86210a76 0x1c920f4c7711552 0xbac1788cd709ae 0x7a46a682d884af) (w 0x1dc439f87bf0f5a 0x22542818257028a 0x51412b82d704aa 0x5140d841e98f36))))) (q (q (q (q (w 0x333c14b42cd84be 0xc4417682cc89b3 0x97c0d842cd8ee2 0xac40a287710f8e) (w 0x1e1c0f487c7059a 0x350409b87590ee2 0x11e3cd80470282 0x54c25c814515d9)) (q (w 0x1aa423d4137828a 0xf7461741418cd6 0x7a6044883e8363 0x38440e42cd8eb2) (w 0xa946288c1688f7 0x3452354c1cb172e 0x314460c48d5849a 0x1742554c1bd11cb))) (q (q (w 0x6f46294b998a0a 0x1704514809a9753 0x305e183809a980b 0x332a60ccae9045d) (w 0x78450b4c2f83ba 0x246e1f1891a942f 0x17d212ec59b04b9 0x17d630a8619082e)) (q (w 0x170a2cac97d0b29 0x189a4bec54b07c6 0x246c5b14c31945e 0x153c24d86269237) (w 0x8dc6a3449b858a 0x1e1c3e582f31502 0x7842df4b638f36 0x1d640f487869953)))) (q (q (q (w 0x15641954b6396c6 0xc4c11b8a2299fb 0xb3451187869a2b 0x5143cd8313046e) (w 0x79c6514a238f0e 0x15ac03986e71947 0x1f0c1bb883f1316 0x34862c087870b2e)) (q (w 0x244629e89111845 0x311c1bb824b1a7d 0x11c0e5825d0f86 0x304065817c9a7f) (w 0x1b9c15687670326 0x34fc0c3898b01c2 0x1f1448887c10396 0x5143e480471a42))) (q (q (w 0x19242c08c770bc6 0x1e1c178872509ae 0xbac5b184e70f36 0xddc48749119446) (w 0x1e1c48882cc921f 0x51468a879a859b 0xb0c5d449118f0e 0x1e1c4888257008e)) (q (w 0xb342738b630f36 0x95c4c9875884af 0x4ca12bc787028a 0x3ac2df42cd8582) (w 0x204e11d881281d7 0x1eaa488c2b50621 0xad438e4a23939e 0x99e559826696c7)))))) (q (q (q (q (q (w 0x13ca559c4b91005 0x8ec47d4c77879a 0xc4c47482229a43 0x34fe57e866e91d3) (w 0xaac0f381af043d 0xbac09a80e105ce 0x87e18981890316 0x2d426a0c1c911c9)) (q (w 0x2d0414b4b5183f6 0x353618582e49a8f 0x13ba6a9c05f0465 0x79c1134d579186) (w 0x264a6aec1af1ab7 0x195c5864d5f826a 0x358e0e58be69ac3 0x25a26b2c3f90b9d))) (q (q (w 0x1f643ce8727110a 0x198e00086629acf 0x110a6b4c5570ef5 0x4a6b5c3170636) (w 0x6bc10e8d6d8466 0x99a6b7c23700e6 0x317a6b8c1a3016e 0xc0a6b9c3d70b06)) (q (w 0x12e431b43038d1e 0x35d619a88f28d1f 0x35de128855701d5 0x34226bcc2b10ca5) (w 0xc2c1734d7b8496 0x310c2784d7d83fa 0x360607089d29aff 0x1bc26c1c1390db1)))) (q (q (q (w 0xaaa6c2c3cd0796 0xfe45804d8783ae 0xdc40f389a49b13 0xcd467582270a52) (w 0x154429b49a58366 0x363604480129b17 0xa5a507ca0f0c4d 0x364607b8d8f856a)) (q (w 0xcaa6c9c3cd1459 0x333c5df4d958ab6 0x89a6ccc0131b2f 0x29d437f4d9b8112) (w 0x24b43814a7591c2 0x10cc66748e191c2 0x36760748bd0925b 0x8ca6cfc0e9177d))) (q (q (w 0x8ca6d0c24b037a 0x9d26d1c1bd1426 0xc140a5816319ae 0x6042cd806e82c7) (w 0x9d400380d7040a 0x4ba66bccd70c92 0x17fc13a8a93018e 0xdc163893b1112)) (q (w 0x369e2fc83f69b4b 0x36a601b82c7025d 0x192221bc4370959 0x2e9c4434dab8b3a) (w 0x103c1c380811b5b 0xd4c25684af1626 0x12ec0c384f109de 0x21463240818272))))) (q (q (q (q (w 0x2c4c1ff840f070e 0x13bc1a984ad095e 0x21609c84bb09e2 0x319607c864f0cc9) (w 0x87c6d7c2af118d 0x36ce03d8db18476 0x36d637885970ddd 0x36de07a8afd1619)) (q (w 0x1cca6dcc0850f4d 0x10dc0c34dbb8102 0xb04153443789de 0x61c252843e9b7b) (w 0x36cc3744dbf89de 0x2aba6d9c013031e 0x335c1724dc18602 0x2b8e57182e299af))) (q (q (w 0x1b7a6e1cbcb0ef5 0x8ec6e2c6f5056a 0x13ba6e3c3130622 0x170a485c6171216) (w 0x14ec34c4dc98ab2 0x27ee11e89fa8d33 0xee26e5ca2d0f55 0xddc4c74dcd8112)) (q (w 0x374625c86f69b9f 0x2c4a545ca8b08ad 0x37563978dd38112 0x10bc5494dd7946e) (w 0x376e58987209bb3 0x374c3934ddd8112 0x37866c284f09bbf 0x378e39783010ff9)))) (q (q (q (w 0x1e6439080810ed9 0x1cba6f2c79f0e7a 0x28b43fe4de78272 0x2bec2e04de99b0a) (w 0x37a257dc4f1077a 0x339a6f4ca370aae 0x299438d82e705d6 0x2246f48dd10476)) (q (w 0x1b8a6f4c01310d2 0x37a46f5c7ab1b26 0x8926f4c4e7058e 0x37b611d88c71a92) (w 0x37be3ce87730dd2 0x37a600980891bd2 0xb1c43485571bad 0x63c6ef84e71186))) (q (q (w 0x2c326ebc0131bd2 0x11b417d8de98d36 0xad44e7831111f6 0x1b9436d86eb0dea) (w 0x13c41e683c5077e 0x37ce6c986de9be3 0x348437b4df19be2 0x37c66f888030f02)) (q (w 0x12e440188fb0f01 0x37ac6f88dd10476 0x37b26f5c0891bde 0x1d346dd4def8112) (w 0x37a26ddc7b90fc6 0xefc39187290e32 0xc0417d846d08e6 0x23ec55789cf145a))))))))) (q (q (q (q (q (q (q (q (w 0x37043bf4dbb9b76 0x1cd26ddcdbb0e3a 0x37940448dbb1626 0x37ac0c78d671186) (w 0x1bb26b3c0131bae 0x89c11b81b312ea 0x4d417381e70446 0x37b427883bd0312)) (q (w 0x37065f286de9b77 0x36ee0098dbb1bc1 0x37026ebc20b0605 0x36ee00980891b76) (w 0x36ec6f4cbe50dc5 0xc1466b82e69b77 0xb1c6ca886899af 0x335c0b18ae30b36))) (q (q (w 0x12cc32386490bfe 0x139c0cd83051b76 0xc8c66441639ace 0x6bc0d986ed0a9a) (w 0x8e4181827b10b6 0xad418a8311046e 0x37b436d86eb0dea 0x55c31582cb1b82)) (q (w 0x2240098de11bd2 0xeda191c01309ce 0x33261bb890b09d6 0x1bd415a884b1b6a) (w 0x335e25986491bda 0xc4c11182bb1bad 0x1dfc6cac23b118e 0x335c3ba87390dbe)))) (q (q (q (w 0x129c1db4cd78c56 0x1b8c1e681891b77 0x55c182832319ae 0x4c165819b0112) (w 0x4ba0b1cd6702c6 0x37bc3744323807a 0x58c3b9879d0026 0x28dc0ac818882c7)) (q (w 0x56611e80890626 0x53c07e80bf1b51 0x12346d2888d05ca 0x1f7c04287f899af) (w 0x21639787b50e92 0x1cf43cc8db90e41 0x155c0428bc50f3e 0xbac34b82c710d2))) (q (q (w 0x63c273848d19ae 0x22d645a8188810b 0x2160c780851bbd 0x335e26584c70d39) (w 0x212c15a81590e65 0x3696589871c82b3 0x115a0acc08902b2 0x38422c8db997fe)) (q (w 0x2a5c14b890b07e2 0x2b8c396825506ee 0x242e15a80130112 0x192432283dd1201) (w 0x242a480c59716de 0x8dc480872d1992 0x22439982b5062a 0x2a5c3d949018026))))) (q (q (q (q (w 0x67c113490b8636 0x374c4804cc98342 0x5646ea8da50026 0x196a0acc0130112) (w 0x5646f2490185f2 0x2c4c39941598026 0x24446d24dc18112 0xbac6f280891b82)) (q (w 0x377c0acc01302b2 0x58c0c7808509ce 0x361a042c0131ace 0xb140b1c8690206) (w 0xb140b184e69acf 0x2e1c1554163810a 0xc54157821e9baf 0xaaa6efc089043f))) (q (q (w 0x36c437a4de597a6 0x21246ae89449bd7 0x35746018afa9abb 0x8ec37b8aaf05d6) (w 0x40c6ef8237124e 0x374257dc0130112 0x4c0448afb1b62 0x2bee00980891bd6)) (q (w 0x22457d8db10dd1 0x40c6ae4afb8026 0xaec2f486149807 0x1a742e1865b0a76) (w 0x11b423983bd077e 0x1bac37984ef09e2 0x8e411d86e50db6 0x300c6f0821f046e)))) (q (q (q (w 0xd1a10fc0130112 0x115c1938029038a 0xaac34889090c06 0x191c1608103190a) (w 0x224601821f0966 0x37ac6d98013060a 0x66c0b1808515f6 0x87e00984e70112)) (q (w 0x191c6de86911515 0x13c427984b308b2 0xf3451687ab10de 0x22410f879d0dc6) (w 0x58c00982cb0336 0x87e04284e70206 0x1a72348c2eb0429 0x37040094a8b959a))) (q (q (w 0x300e1358dbc95f7 0x19640f38017044d 0x4d4058814305ce 0x11cc1df81890d3a) (w 0x13bc278818b08da 0x22439187290e32 0x1cba6aec0891626 0x75c0e88b130d8e)) (q (w 0xbac5e282c10556 0xeea363c0891aba 0x129c34e86590032 0x6244de80b10286) (w 0x1c8c39487190316 0x1b1c25d84b7096a 0x22d4363c0890206 0x22d6009808915f6)))))) (q (q (q (q (q (w 0xb0412888b90555 0x139c0b188b495f7 0x377410f818f010a 0x216009821f031e) (w 0x58e0c580e11bad 0x86c41f421f855e 0x5141798a8105b2 0x62409e8ae08437)) (q (w 0x6241688222916b 0x146c28b861285a3 0x58e6d781629abb 0x2e2a6d7c1d10b7d) (w 0x165c2bd8b6f1452 0x40c1628dd69717 0x36c611d8ded0ed6 0x36c43ca8a2d1b29))) (q (q (w 0x1cec3c586e1079a 0x36560cd81570112 0xc540d782af0555 0x7a46ca4db1844a) (w 0x365627380850026 0x36546d9c1e90f11 0x1c7a6cac0850026 0x37060f48dbd9ba6)) (q (w 0x63c0428dd78026 0xef41db4d959b2a 0x32126f6c3711bbf 0x1e0a6f7c2af02a6) (w 0x2140098d9503d2 0x36562a48626810b 0x2cc26f8c13f0d25 0x2cc63198637071e)))) (q (q (q (w 0x12dc2788387095d 0x37de57e81889beb 0x2abc47d82fb161a 0x140a74df98972) (w 0x212c6f14dfb8006 0x155c3f44dfd8622 0x6bc0d981e50aa2 0xb945ac88589bff)) (q (w 0xc00281549c03 0x38160a2876a9c07 0x58a703c06b02f5 0x75c629416380f6) (w 0xaaa704c6271112 0x238c3fa4e0b83aa 0x22410f831491c7 0x38360788186843f))) (q (q (w 0x2240c4813511d1 0x21a2707c01311d3 0x1fa2708c2c70aae 0x155c2e14e13937e) (w 0x36ee6dd84f09c2b 0x384e11b8e151c25 0x384c0d9876f18c9 0x79c113819f002e)) (q (w 0x1234219811305ce 0x2d3c4344e13826a 0x384c1758311055e 0x50c09f8dbb077a) (w 0x12340c580e10312 0x383c009823d0112 0x139c6b3808509ce 0x2efc0798df6969f))))) (q (q (q (q (w 0x384e2a685c29bef 0x36ec14a83bd19ca 0x9ec3bf80890312 0x37dc58682b10622) (w 0x23a411b823d0ff6 0x2243a687e30f72 0x33965a7877f0026 0x6246dd83bd15f5)) (q (w 0x386616083329c2f 0x8f43fd81031c2d 0x33940448deb11d2 0x2d3e5a7801309ce) (w 0x246a57bc2c115ed 0x37e248dc97d1aaa 0x2584181895f0636 0x1854236851b050e))) (q (q (w 0x2e9a672c0890c32 0x15142e186b50f6a 0x33240d98ce50a76 0xb9c1de81e7044e) (w 0x26f409a81431b76 0x3bc0798b130312 0xbac04482cb177e 0x332634c86148a8b)) (q (w 0x8f411c830d0a89 0x2d3c0098e0f046e 0x5c6ad82e68a8b 0x6240c5813515fa) (w 0x22417d8ce5961a 0x33246dd4d5585d6 0x356e1438cc98312 0x1e040ac81570606)))) (q (q (q (w 0x22430482cb1aaa 0x1dd41868239046e 0x8f43bd876f0e72 0x383c11d85450dbe) (w 0x15160098b4f09ce 0x1a8c0fc88eb0675 0x50c57e86590cfa 0x3e26aac317027e)) (q (w 0x12e455740f98cca 0x22415d8ce48ccb 0x1e040ac83050622 0x1b7c3ba86090cca) (w 0x1ce43b783130476 0x139c5a785451222 0x6bc4dd41598026 0xb9c2a2c1e7044e))) (q (q (w 0x26ee0448189026a 0x3396009810305d6 0x26ee00981031375 0x40c3fe8afb0ded) (w 0x37ac18286c69bd7 0x339c0c48dbb077a 0x26ec3328bc50112 0x2d3c009815919ca)) (q (w 0x3cc45a415989ce 0xbb40448bbf05a2 0xbfc2c8863285a3 0x164455587968b23) (w 0x105c2078a970f1e 0x221c35f84b509de 0xefc1e28ba70f22 0x1e2c3b581430796))))))) (q (q (q (q (q (q (w 0x6246dd873b0f0a 0x12340448bbf03d2 0x164600984e702b2 0x1f8c3a682d10efd) (w 0x5642c887950f72 0x2e9c57042d18026 0x1e2c3b581430562 0x7a40c4873b0f0a)) (q (w 0x2245df83130622 0x4c0ac82d10b23 0x359c0f4879485a3 0x564273801305a2) (w 0x2c346ad879085a3 0x23ec6fb8237047a 0x1e143c5876b056a 0x16440f480890e76))) (q (q (w 0xefc68b45918026 0x36ec4de8b0d0606 0x1cec3a98cc9050e 0x8dc044878b0f0a) (w 0x8f43c8830d0472 0x36f40ab821f0026 0xb440f480130b22 0x7e2332c01302b2)) (q (w 0x6411383bb06ee 0x2b8432581af0cf2 0xaec0a1813f0556 0xc445df8753055e) (w 0x2243c587850e76 0x40c18980130472 0x37bc18841f98b22 0x164433281f9028a)))) (q (q (q (w 0x566273815905a2 0x58a0fcc23d11f5 0x2bf470641638476 0xa0e141863485a3) (w 0x7bc6a889e1044d 0x19962868cbe8b23 0x2bf433782b10059 0x2245df80f30312)) (q (w 0x19e61ee882a805b 0x1f6470782390059 0x4c3d787410f9a 0x1e22016c1590ee6) (w 0x36448d46c791d2 0xdc0d9812b0f9e 0x21dc17381e7044e 0x2c4c0c48727026a))) (q (q (w 0x1e240448bbf01c2 0x8f43e982370c56 0x227c415823b0dd2 0x8f411d87d30dd2) (w 0x1dcc01686c7046e 0x1e2400984e7010a 0x87c009402d82b2 0x19e457d421f805a)) (q (w 0x1ba433cc10315ee 0x87c11e823b0fa6 0x139c0098085005a 0x74c299402d82b2) (w 0x7a4016415983c2 0xf146a7402d8026 0x12bc16984ac843f 0x1b1e1638d3a85a7))))) (q (q (q (q (w 0x14a23a9c5991405 0x2d8c3994877866a 0x23a619a878c916b 0x97c48dc3f90ba1) (w 0x1f7c3da88309377 0x12e43fb49e18e92 0x176c2fb85dc9407 0x19964e586648bef)) (q (w 0x79c2c08a7d05c5 0x140c289856d0ace 0x2aae705813094fb 0x21bc3904af78582) (w 0x12cc25d8647169f 0x7bc6cd4b638c56 0x89a664c1b3197f 0x2246758d750aca))) (q (q (w 0x2d7467e45658366 0x16742b385050f4e 0xef42e085c30b02 0x2f541db82370f4a) (w 0x1e6c044837719c2 0x104c34745658aca 0x192c173888705d6 0x7c405c8135077e)) (q (w 0xedc1a6833903ce 0xeec113895f131e 0x15943d5808906ee 0x1cf43cf8cc90f06) (w 0x1e8c3aa81b30f32 0x26920f8c7a10a1e 0xd363d0876d0112 0x23fc1b88bd50f49)))) (q (q (q (w 0x123444d44138afe 0x15945fc88ac8acb 0x140c28885250a76 0x35522b2c7a10826) (w 0xeec4bb83c50672 0x22b625c898f076e 0xeb4276860b0eb5 0x149429485c706a2)) (q (w 0x15ec28185110b02 0x22b41b883730afe 0x8242b287ab0972 0x3384113823703ce) (w 0x1e7c1a6879b0112 0x6cc3ce87990e7a 0x7c42af876d0f42 0xb43b687550f3a))) (q (q (w 0xd3656883ba83e3 0x1d5404481f106ee 0x15342de43ad805a 0x159c3d283bd0b02) (w 0x1e741bb8bd5076e 0x7c41d685030112 0xeb601687550f46 0x13b61a68b691335)) (q (w 0x7c4273848d137d 0x13b42a687a48c17 0x89c0d785330a76 0xd341b8857f03ce) (w 0xbac322434d8eaa 0x5142e6890d0bc6 0x20439044ed84be 0x1e7c2768bdd10de)))))) (q (q (q (q (q (w 0x1e9c3ce87990e7a 0x522040c5970c56 0x173416d818d0bd2 0x2d8a0a4c25f028a) (w 0x11cc10f835112e2 0x3cc32c86a30676 0x10cc0a48bd101de 0x1cf43cf837909ce)) (q (w 0x1d54044879d0f32 0x1e941e58bd50772 0x22428e879d0102 0x2063d387a90eaa) (w 0x4d40c680f305a5 0x1a3c10f82eb05ca 0x97c3c185e50972 0x1eac2f285cd04aa))) (q (q (w 0x140c28687a70102 0x1e7439e879f069a 0x1ea43aa80890eda 0x5264ef839a8103) (w 0x7c4016860b0101 0x2c3c2a34081875a 0x148c1bd83c5036a 0x33ac5dc8983187a)) (q (w 0x1e6a0f8c505066a 0x169c0f8833b9ace 0x18243ce87990e7a 0xb43aa80810112) (w 0xd361bb8bd483e3 0x1e7404481f10f4a 0x1d520f8c02d0eaa 0x4f40c643ad8112)))) (q (q (q (w 0x924155867f01c2 0x89c10781af036a 0x9260f7859110a6 0x1e0c6478bb518b9) (w 0x2e4c1e587a50492 0x1e8c3cc873d1772 0x1e6c3aa87a10a1e 0x7c43d383ad1ace)) (q (w 0x1e84040879d058a 0x1a4a0f8c02d0f46 0xf140da83f587ea 0x30f421e837b06ea) (w 0x118c6758bb91306 0x19e43714375866a 0x2ff45ea83cd0f4a 0xdd4276c79b06ee))) (q (q (w 0x1e6439e879f0112 0x264412443758eaa 0x256c2ed87830bc6 0x2e4c21e83cb07e2) (w 0xcd43cc873d0772 0xdd43d383ad08c6 0x214040850f0f3a 0x1d543d181f10f52)) (q (w 0xeb4276802d0f42 0xb404087a30f3a 0x165c6bb4085810a 0x1b8c1e585770f4a) (w 0x33ac5c983b906e2 0xb143ce81f1866a 0xcec01680810eaa 0x2143d08081075a))))) (q (q (q (q (w 0x1e92124c511005a 0xef41e580e115f6 0x2e4c1dc84410dc6 0x2241bac3350eaa) (w 0x1ea43d0875508c6 0x13b62f289a2875b 0x104c2bc87ab0b02 0x1e6c08180890a8a)) (q (w 0x144412487a9075a 0x1d54040879d0f4e 0x188a124c02d010a 0x14ec15283ad8baa) (w 0x140c2948523035e 0x1e7419a82c503e2 0xb43aa80890676 0xdd43d041f18102))) (q (q (w 0x2243d4879d08c6 0x1e84042824903e2 0xcee01687550102 0x1a942c085ef0c65) (w 0xdc41b980b50af6 0x12e44c7821f095a 0x79c0c685650f56 0x8941138145046e)) (q (w 0xaac13581af0f06 0x40c2e3879f190a 0xcec3aa82c10f36 0x9240f887a90112) (w 0x1e8404087550f3a 0x1c82016c085005a 0x3845e840858976 0x40c199802c83e3)))) (q (q (q (w 0x12ec4c2402d8102 0x139c160802c8493 0xdf4258402d8102 0x40c70c40818286) (w 0xdd60d98bec8677 0x2bd21bec4a90ba1 0x342c377441386ee 0x327c3fa44638f1e)) (q (w 0x1e522a2c7e70fe2 0x15963c68791193e 0x16463c881ef0fe1 0x1e5a2f7c2710bbd) (w 0x2e843c8460b907e 0x2f642ea82e88cf3 0x2a3c07d80088d27 0x22340a746a3854e))) (q (q (w 0x22fc50a485385ca 0x11940748dbe915b 0x15446658c5288cb 0xcd43f448bf838a) (w 0x26460f4879092e3 0x1b5a4d1c4770f29 0x13c41e686f508ee 0xf2c49249a589de)) (q (w 0x1ea423b84f3077a 0x1c0c16181d903c2 0x24962748217005a 0x89c3c1886f1085) (w 0x4d415581af107e 0x24940c5818901c2 0x2246ed80890c56 0x249606080dc9087)))))))) (q (q (q (q (q (q (q (w 0x277e38b84771005 0x1c5a4d1c9a30e01 0x12e46214af59b3e 0x277a587c4f309de) (w 0x269658789a50972 0x206a587cdd30e69 0x13a427784f10796 0x5fc21680dc96c7)) (q (w 0x367c381417982f2 0x2da651b87a4885b 0x11dc3d48aad0aae 0x1eac25c8a2308b2) (w 0x85c01688430e06 0x7c4a2484389d2 0x2e4e0a287969447 0x198a5d0c39f09b9))) (q (q (w 0x1bca331c73b0f0a 0x7bc3fb4bb5879a 0x11bc34e4bdd8f2e 0x30725f6c3d107a6) (w 0x15344654c438bf2 0x9c227895098a7 0x1fc464a8bb2889f 0x7742994cc98ff2)) (q (w 0x22673c1c519cb 0x85c4034d0b8402 0x24b6145892c900f 0x2082456c5511159) (w 0x6845b24821818e 0x325e0d08c9696cb 0x164a521c5191485 0xb0c70445938a32)))) (q (q (q (w 0x22fe16188be9a2f 0x23422cac5190b29 0x157c53e48d18346 0x2d6e1b18b5a94fb) (w 0xfba6a7c3cd076d 0x325449c43ef864e 0x24e638887fb0f8a 0x1bba64ac5830fa1)) (q (w 0x7be0f78591047e 0x2c4a11fcc3f0f0d 0x1bcc398878780f6 0x35561e78bb8987f) (w 0x1c3a6adcd6b0f59 0x22426b3c7c308d6 0x9a40044d6b837a 0x600088f69aeb))) (q (q (w 0x1c9a5b2c04d16c9 0x2cf41c64bf597ea 0x35de2f68262871b 0x1e1e38f87870dc1) (w 0xa926dec9531465 0x24d42944deb837a 0x32ee1348cba926b 0x37be08580c518c5)) (q (w 0x348a6fbc1bd18a1 0x20cc4a24d238116 0x382625c892a9bf3 0x2daa705c3cb17f5) (w 0x6da419c2691066 0xba402b81bd17e2 0x23025f8c26b03f6 0x29941744e0f88ee))))) (q (q (q (q (w 0x386e6ba82e49c2f 0x4a24d8c0e11361 0x8b270ec0d7031e 0x344c2fa4e1f80be) (w 0x344e20185de8beb 0x1e8a710c10516d5 0x1cc3334e2393a2 0xa0e14183109c4b)) (q (w 0xc4416b80e1106d 0x16042b54e27830e 0x2e661fc8b989c53 0xcaa715c81d0f05) (w 0x2c3418a4abd957a 0xe1c598869b0c1e 0x12e455c895f09e2 0x37da1c3c47308da))) (q (q (w 0x6f41174b31849a 0x291470d4df7849a 0x24860678920948b 0xd861ae8361025d) (w 0x253e2ac894f06dd 0x33270dc19d19a9 0x14144c440cd8196 0x38be4a984dc9c5b)) (q (w 0x31321fac3fd07e9 0xbcc09b43fd84aa 0x38c60ec8232989b 0x1782689c5fd1a25) (w 0x38d61368e33880a 0x89271bc35f068d 0x8dc1174e39847a 0x170c0ed836e9c77)))) (q (q (q (w 0x38fe180892a9c7b 0x390636f867b0ef5 0x1f0c3e28e3f0f95 0x37c0954e3f8e4a) (w 0x2b9618e8ae49c87 0x1fda722c8e10ed9 0x33843b64e47985a 0x482724c0890f42)) (q (w 0x2a543ce4e4b81ce 0x2e8254ac7a90e06 0x2246704e4d87de 0x1f42727c7790fce) (w 0x54c5764ccd999a 0x54a728c13b02a7 0x54e25982f3028a 0x394e192832709b9))) (q (q (w 0x1e7272ac3f11329 0x9b40044de99bd2 0xe947174e57811a 0x17ca717ca770a1a) (w 0x105c1df83c5158a 0x396634789cf09e2 0x20fc72dc3af12ed 0x13943ce84b3145a)) (q (w 0x295c188415382a6 0x2a661cf8a9894af 0x2e826dec5031b79 0x24c256ac94315aa) (w 0x39761cf8ba1874a 0x26a600280c71351 0xb2c2788e5b0c15 0x397e2ab8aac9cb7)))))) (q (q (q (q (q (w 0x13943ec84b31cb5 0xbdc728415382a6 0x188429585da85ef 0x396e51b87d89ca3) (w 0x25ca64acc950fa5 0x2d545194e6186ee 0x398e3fb850f16ab 0x399672282970ed9)) (q (w 0x1f443fa89c10e1d 0xddc52d49c1952e 0x20fa52dc7d10e4e 0xebe25784f1075e) (w 0x33362598145199a 0x3332733c24f0465 0x40c6634ccd89ca 0x39ae272802d1cd3))) (q (q (w 0x39b606b80fd0255 0x28a2737c2b50d0d 0x20542fa4a298b2e 0xbb411b8a290fa6) (w 0x1f343158311062a 0x137a2fac7d70e82 0x29dc28683a516ba 0xc441408e6e9ce3)) (q (w 0xc4c059820902b6 0xbc40c382d705b2 0x1f342e384b30e4e 0x18ec72a89668503) (w 0x259e0a984b314ee 0x21c15a82bd18c9 0x20fc2fa80b506f2 0x259c0c3899512ee)))) (q (q (q (w 0x1e740a2828116c2 0x13943d787410fae 0x54c2e384b30866 0xc943404281999a) (w 0x12cc0a283ae8beb 0x165c60b8930875f 0xa061d782808d03 0xa021d7ce5108ad)) (q (w 0x21e24b3c1530d2e 0x28bc52d44838906 0x12cc0a989670906 0x25de53a83148907) (w 0x28be38180e71c55 0x120a3b0ce5d0ec1 0xa04244815316c2 0x31242bd448392ce))) (q (q (w 0x1214393813b05d6 0xe941cc845909de 0x17e42128b9f09be 0x121425981530906) (w 0x12245b089670502 0x4ee0a989670502 0x1c820a9c607132d 0xc42140c7a3130a)) (q (w 0x24ac3d1448394ea 0x1fda244c7ab0f4a 0x178c4ff4967930a 0x27fe1bb8a11152e) (w 0x1e3c3cb8e610f21 0x138627284e094b7 0x1b2a4b3c9670e69 0x1ccc3bf8a778272))))) (q (q (q (q (w 0x2a5c3c74c178e2a 0x333604488ea98cb 0x2243d088eb0ed9 0x1dec6ff82269ca3) (w 0x1354614832a9bff 0x2f943c44c2989a2 0x250c2504e558dc2 0x261a729ce53084a)) (q (w 0x314a4c3ce4d0a9a 0x261e6148987049e 0x13824edcb5113b5 0xb40ce4987930e) (w 0x25da737c4e11852 0x9446294e73846e 0x1c5a4c3c9871cde 0x4fc6164e6f9782))) (q (q (w 0x11b423983bf0d4a 0x39d64e784f1152e 0x1e5456a8a991339 0x2954370824f1cea) (w 0x1e2c2e384b30866 0xddc27287890f2e 0x36e273bc13b0f1e 0x2a5c09083f101c2)) (q (w 0x1f44374837700fa 0x1bd43758e749b73 0x30b26c9cd930dde 0x90407985f11a7e) (w 0x23ec09084590c2e 0x1ba43b988851b72 0x1f343d787410fa2 0x10cc6f48d930fae)))) (q (q (q (w 0x13942e384b31a7f 0x240fd8bee9b27 0x300415681b7020a 0x1f626dcc26b0396) (w 0x12cc6dc8d931afe 0x39344a18e7709ca 0x30444ed4d9389ca 0x39665578e589bd3)) (q (w 0x177a5afc1cd16bd 0x314416e8009080a 0x24fc73cc1c116fe 0x25b41ac887513b6) (w 0x39dc6c9824f16be 0x30a472a496d89c2 0x2ce470b4d938966 0x1ba469f823b04d6))) (q (q (w 0x2242e387d90f3a 0x35fe69f8d7e9673 0x4c59c802d1349 0x364c2728e4d1286) (w 0x25b4270813b0966 0x10cc73a87949673 0x1e3c3c585c70966 0x138461487890f2e)) (q (w 0x203456a4d938276 0x13846148d931286 0x30a642c8aa69287 0x3cc0a18ac51ac1) (w 0x2a5c5df81890172 0x1f5c3b9808911f6 0x1ebc3a087d10f3a 0xfc45154d618f9a))))))) (q (q (q (q (q (w 0x28ae1bb8a970776 0xe1c6c9c46d0d49 0x28ac3a387dd0fea 0xefc0708189027e) (w 0x2efc485845906a6 0x171c21984ef09e2 0x1a410243878112 0x35842d383869cab)) (q (w 0x12cc4b684e50026 0x35840168a949ac3 0x1a9254ac96d09ca 0x103c05a8473077e) (w 0x2a5c27784f1177e 0x1f943fb87d91006 0x171c2598433152a 0x2a564b6801309ca))) (q (q (w 0x35860e781071289 0x21244bf805d1a3d 0x9440ef80a09ceb 0x5dc1748ae71916) (w 0x9ac6b08e7502d6 0x25b44c384e1152a 0x394a4a1c9431672 0x109424684dd073e)) (q (w 0x250e272894315aa 0x1f424b6c4b318c9 0x397426e4987952e 0x250c287895309ca) (w 0x2a5617d8ae09287 0x1dcc3848e4b0dd1 0x38451586ee95ab 0x13c45df8459079a)))) (q (q (q (w 0x398256acad509de 0x1e4454b83f11b7a 0x2ce6259878f0f2e 0x276a187ca75061d) (w 0x1f62632cb511a3e 0x2d7a68fcd3f1afe 0x34fe0e68caf03ba 0x319449f824b1cf1)) (q (w 0x2ce46dc8d1f1a7e 0x28ca59cc4b30b8e 0x2ce44a98d3f934e 0x1f444ff87d29673) (w 0x27fc3d24d7f8fb2 0xa3a6dec7ab0f46 0x39de0098e53900e 0x36f451b83870ff9))) (q (q (w 0x25121c3c0131afe 0x35fe68381c508a6 0x139459c84b3070d 0x2ce609d84e11286) (w 0x13c454b83cb0fe1 0x1acc360892e9cf3 0xf2c17d89730a12 0x1e443c483771256)) (q (w 0x1e3c3c587970f06 0x1f4a495c51d0e76 0x39ee3ec87d11cc2 0x39f61a081cd1b15) (w 0x11540fd80d10011 0x189c29b85d517de 0x5d40e085511276 0x5d673e8c6502d6))))) (q (q (q (q (w 0x5d60ba85d31275 0x112c73ec1c11b15 0x171c272892b02ea 0x73429c41758966) (w 0x5d461a492b8682 0x138459c89430276 0x39ee2778e7a82eb 0x1f6273fc4590a06)) (q (w 0x39fc1d74c95992a 0xb9408485d90baa 0xebe73a887516f2 0xd0422b80251b15) (w 0x362c2ec8ae29b17 0x362e09d850314b6 0x362c73dc4591cf5 0x140c52d802d075e))) (q (q (w 0x138459c84e502ea 0xebe259813b1286 0x232440380891c2d 0x7640ef8aa705d2) (w 0x154449d86270baa 0x4ec2818a5b0026 0xebc0b8816b1cf6 0x250c27084e50a06)) (q (w 0x5ae0ba8b390966 0x4ca0b8c58313f5 0x2f043884175858e 0x5ac45643af8ef6) (w 0xbec337416b9672 0x12b45a18afd05fe 0x1fd43f88aff0696 0x398c48587470fba)))) (q (q (q (w 0x31940058a971b7a 0x28cc1f8896d0966 0x250c0b5850f12a6 0x1fc24fdc13b09c2) (w 0x18dc3a387f5159e 0x2bfc54b834b0c72 0x12cc1758e631216 0x143c4a98a3307e2)) (q (w 0x393c11e87f094b7 0x4c54b8dbd1673 0x296c25989fb02a6 0x254c51983f112da) (w 0x4ec4a1816b0a1e 0x23451a415389c2 0x32244e08d1f031e 0x261a4e0c50f0b8e))) (q (w 0x1224731890b1cb2 0x12cc4e08c6505d6 0x28cc1f8896d0b8e 0xe7c09d84e11286) (w 0x254c0a984dd074e 0x12cc1c3816b0a1e 0xa9c1531286 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(9,1425454),(22,15033811097),(23,9740317746472388009998),(35,117660227911766),(47,1171478),(49,1121530463808970968),(64,7181320203),(66,85768417288256),(72,11678122127),(73,117659959230615),(77,1139540462124204220),(94,65289816507427531120648328),(102,133605830647955),(117,9298280541963551178928),(124,118477903405421912725274630),(134,1099011912359174291),(135,8929066404873044705419),(142,1094498417932353582),(144,180241),(155,1094443435437817915),(157,133605495595067),(158,14351864159359312551942),(160,2434136767347830231678982132613144),(163,122105972420127769389006882),(164,73450914529229594131062918),(168,12483526811),(169,9298276039463569957079),(172,15503999161),(177,100609676402705),(181,9298253516517429453015),(184,4612194984015662948399),(186,9187451414198067822728),(188,56825417187140972361957516),(214,1805998429646979106),(216,132505379938449),(219,1094477526137757862),(220,1324114368627269655),(221,1324114369164140550),(244,483375),(247,594281947880267333963476230187),(248,1425559),(249,481918149437112331),(250,10994520702001000833034),(251,62126769537041),(252,544997681681326127),(266,12415672380),(269,68723839295535),(271,66526963793993),(287,9150548933144977547322),(292,7181443101),(299,14362820694),(302,76473598089726430331855014),(305,11289668611578937106450),(306,136904768422005),(307,2312358120432819174024336059219974),(320,128653330186304),(321,563009331411779637),(327,3221610538),(340,277328793864097632646026510352),(351,74957828291419568188260376),(358,7969817686545534189704),(360,14942254549158483615750),(361,34760307077106081101725702),(378,112434676557185976996888658),(379,1094443435102265373),(385,307039355139028688265558638620),(391,9150404799259365310512),(401,7969898764532966408340),(409,127005942538390),(413,127008022913177),(422,62129588412430),(428,1121528814205984944),(432,7416487435122425118868),(437,977391632407462054),(442,4243233079294842822703),(446,517967838250942491),(454,1393954484703870320468655432288516498214256674),(457,5838684185),(461,129207784546474),(470,9187573050975391776947),(471,1080963976328511535),(502,131956429430928),(503,123159598211216),(506,19109680895795185690677187267669344262),(507,1099011914909532372),(510,133605830058035),(512,6241755206),(520,601675432936124829964601581606),(521,7584178193),(526,14564352151),(534,83568722706479),(539,53332488675354),(540,9335137998015416770772),(548,13624279181),(551,14564253847),(557,3959808022),(560,1121530463808979152),(561,1053944577050624047),(562,6510272537),(573,1237051),(574,9335151511563212128460),(577,1116992773347090492),(585,136903761952921),(589,1121523314298642585),(590,9150634522432981614804),(607,1139531659856060472),(610,123315045737123898500644930),(620,7896026202246511779890),(624,138553297920156),(625,133603213631638),(630,563016481593196641),(643,194620672491619),(644,194621209362531),(645,194621209395299),(662,8597223194669492920498),(666,1044962122311188519),(671,68723839295538),(672,9187564045425740357849),(673,20771641892937597656637687405249724450),(674,74962256307231153843945528),(675,1621361844068098120),(682,76473708765686172778922184),(688,1139543212648317132),(690,74962256289192566078259256),(702,9335174031210683580598),(706,153825742750172195952898288657786420150278),(707,9335043359741414219832),(712,8855491099955487432747),(713,307042076882487431396084695084),(714,37480832969660159670714402),(721,9298244509318174605513),(724,132502963200081),(726,4464621025927824416824),(740,76473745663681218024734920),(759,9003105598140916875410),(761,297140974714950986839901093940),(762,123160135016604),(763,1099011914909302966),(773,138550948364302),(792,68727060889677),(805,14351864145614343323654),(806,7895855044022208307249),(807,14499438098204019736582),(808,14647012050793696149510),(809,1747451634491162658),(810,282280554242613596177798807570),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226665943074),(814,3350793),(816,2269453),(817,10220333918252827754502),(818,8966176092743229956249),(819,1237006),(820,1787984031137497122),(821,14499591248083033849922),(822,3187043),(823,1819509228529090594),(824,846779546028261515),(825,3186983),(827,9335043359741414219801),(828,8855274904080005603375),(829,62129386823697),(832,9335137998013268967580),(835,34458075451054643992690706),(838,8634085096041432768608),(839,68727262158908),(840,12685090881),(841,623995835472481667524687380634),(842,3187015),(843,139104933011672),(844,132502963167313),(845,14942313105852063088706),(846,15052993570294320398402),(847,3285347),(848,1094504467595583690),(849,828762948696744074),(850,282280555275775397087943393298),(851,132506990485703),(852,1040432681274704047),(853,130307833077937),(854,3285353),(855,1090000867430719627),(860,8523350641186648252554),(861,122408203798455938494070850),(864,123616834470152191827386402),(865,1094498968627724434),(867,136905372663961),(868,122407429021691294629068866),(869,3691200537),(870,127006881923177),(872,47834259341382),(873,58830785011792),(874,1135039612953690316),(878,262473513392659557448776171530),(894,119311374540951),(909,1269774),(923,1121528813937426640),(937,1085496716571312273),(941,20771621605574722358532351492748804162),(942,1121529913046393045),(944,1139543212648276185),(947,8929061901822569136274),(948,117653516025904),(963,837755302262030383),(1026,13429788191944845393964),(1027,131951059410991),(1028,62128917135430),(1029,6980165699),(1030,14832836817),(1031,109408387129442),(1032,9187564043226314358984),(1033,35737282363409),(1034,9150621011627119288416),(1035,9150621011629736509529),(1036,69518842983037269615321177),(1037,9150666047626010296409),(1038,483350),(1039,136351925075990),(1040,103366643605651),(1041,102816283074587),(1042,62126769504273),(1043,9150593986187708997784),(1044,1094503917638443206),(1045,119311441690777),(1046,544999334170386520),(1047,544999332492353561),(1048,247613398103517356856889933858),(1049,102816619348115),(1050,12282380438),(1051,100615380738099),(1052,119311240405195),(1053,544997684231667760),(1054,71334740879533037279838348),(1055,483342),(1056,1058448728514674830),(1057,100611824025647),(1058,828762948495417479),(1059,76473524293741835720483018),(1060,1094478076094898346),(1061,62126769504303),(1062,1080949679992873053),(1063,101167351095319),(1064,12415672368),(1065,846779546229506194),(1066,4464621021529240969264),(1067,9003105611338008584284),(1068,1094477525801844870),(1069,544971292731129894),(1070,8892375605098747134086),(1071,3691192334),(1072,68723839295544),(1073,725165861937872960),(1074,1139543212648366288),(1075,1044962122311065775),(1076,1121523864993988761),(1077,1121523865665077401),(1078,1139547611231568050),(1079,851266649557827642),(1080,1121530463808848073),(1081,6752228991040782237832),(1082,102814874558598),(1083,56631426211878),(1084,139103322218696),(1085,76473708765677925569274056),(1086,117659623145532),(1087,1117010367546572857),(1088,1040432131183337622),(1089,1121530462063755417),(1090,1117015865104793657),(1091,14315123807345938333762),(1092,1139547611231617208),(1093,136903694680231),(1094,103366643826827),(1095,67706745750898610778406958),(1096,1058448728581857446),(1097,1062978718233223343),(1098,1139547611231699122),(1099,1094504467595583658),(1100,1094503917571162290),(1101,1139547611231748312),(1102,9187528005075795230806),(1103,1139543210634641553),(1104,132506654916783),(1105,1044962120432017583),(1106,1040432130981970062),(1107,1089997560506671187),(1108,1134992872366907451),(1109,68723839205405),(1110,136904701657303),(1111,133046746112064),(1112,5838954551),(1113,544997684231585830),(1114,9150404801458388541468),(1115,842269899086766219),(1116,132505111232679),(1117,842274297670213779),(1118,132505715417264),(1119,1139547610426065079),(1120,7584096344),(1121,138553498763357),(1122,138554573168849),(1123,35737886384145),(1124,6494024117452704669832),(1125,1135039612953886896),(1126,1135039612953501872),(1127,8929287095548503801968),(1128,247607957310063223078939344902),(1129,247607957051759257103510880262),(1130,1139543209359646895),(1131,544999333096259609),(1132,55616491363022193669849224),(1133,1053908840372183095),(1134,563016481592983602),(1135,12684107832),(1136,136349642858551),(1137,9150639005139001606187),(1138,828762948562706598),(1139,1008875042450677819),(1140,1035930174715650106),(1141,463901001343385614),(1142,563016481593065532),(1143,1094477525197996179),(1144,544999333096251417),(1145,463924642386993199),(1146,129207784136843),(1147,14757656497436332810258),(1148,129207784038539),(1149,66524816007216),(1150,544997684231733304),(1151,1139543212648317098),(1152,123616354697178088860827677),(1153,139102985822269),(1154,1139544862318485724),(1155,517967838720778295),(1156,136355885498585),(1157,15704227907),(1158,517946946456313882),(1159,59380809031727),(1160,66524816048183),(1161,96218408689806),(1162,517972787932512298),(1163,9334899240155627520048),(1164,139102985756733),(1165,63228495978546),(1166,463901551636135983),(1167,133055471313042),(1168,116010826260627),(1169,905332938857906342),(1170,116560246276245),(1171,1080959577744744497),(1172,1080943079768596527),(1173,1040455773166362759),(1174,83568722632727),(1175,563012083009585200),(1176,16175169744),(1177,136904298930380),(1178,6752183927553227538483),(1179,9298280542513307254996),(1180,623996742129952878801927929912),(1181,16712106200),(1182,134698295427128),(1183,136355885326525),(1184,132506252378321),(1185,9298253520365921476823),(1186,1094477526070509718),(1187,1094477526070542490),(1188,222108463186019),(1189,9335169527061703000269),(1190,8486466091509342396455),(1191,596752388752168830615831494801),(1192,119311374540934),(1193,133605831188693),(1194,136905573982409),(1195,1085497268139327673),(1196,118209782145162),(1197,1094498968359362743),(1198,563016481593032760),(1199,68725986967626),(1200,30226244881179669325561862),(1201,134698295296056),(1202,127007620407462),(1203,1135035759427813468),(1204,68723839270941),(1205,5838954521),(1207,132505110683753),(1208,1080990361923018823),(1209,563012083009732682),(1210,1121528813870252208),(1211,1116992773347090480),(1212,247614305056154502556540813318),(1213,56630755123222),(1214,1085494517279621265),(1215,1094478076094898330),(1216,123709622419609),(1217,63227757641747),(1218,7181402141),(1219,1053965464550211666),(1220,7181451306),(1221,213009),(1222,4464621029226963206169),(1223,68725986902042),(1224,131953878499375),(1225,385050),(1226,6174687291),(1227,1099011914909311159),(1228,8966176068551893532811),(1229,62129655578721),(1230,136903762043084),(1231,15503999174),(1232,133606435250374),(1233,9150422813660022513722),(1234,1135043455740936289),(1235,127008761372883),(1236,69521204589670402100715667),(1237,136905506873557),(1238,48384350666807),(1239,9298226493270062104711),(1240,1237021),(1241,132506655146150),(1242,5838921754),(1243,132506655146167),(1244,63228831531095),(1245,517967839056322615),(1246,8120967241),(1247,136904701575321),(1249,16175169617),(1250,14831853656),(1251,544997684231815238),(1252,9335169527061636006076),(1253,12282175623),(1254,63227824889878),(1255,8389402712),(1256,7181320218),(1257,1269782),(1258,279804675123404145043559301126),(1259,30790016974873),(1260,63227824889926),(1261,73449180359629785277874310),(1262,1044962122311344342),(1263,9298275989428407902297),(1264,72539681625894416395173932),(1265,837769598262952107),(1266,1139544861915709645),(1267,5838921742),(1268,9335169527061367455961),(1269,544965794837241878),(1270,168800160858396484364908374679053654360130),(1271,76473745654662473696542925),(1272,114906549289064),(1273,138554908754137),(1274,66524144877593),(1275,247613398103517356855681761295),(1276,47832514355250),(1278,9298280542513307295960),(1279,1094443436511944796),(1280,9187451427388851503174),(1281,1135035756072149085),(1282,136904768684199),(1283,130299712045153),(1284,3689745179342975287321),(1285,1080959577744744508),(1286,56630755123282),(1287,1135044011537268920),(1288,563013732679901276),(1289,100617193570454),(1290,136904701657304),(1291,127008761127095),(1292,1008923974476701785),(1293,8966176093294126874824),(1294,1044962122311319752),(1295,1040455773099458665),(1296,4027015210),(1297,8965959893569615552647),(1298,1139547611231781084),(1299,136905574211810),(1300,1139543212648112304),(1301,7969961796232964440078),(1302,8389402704),(1303,102264782454839),(1304,14832836705),(1305,9298276039463033012434),(1307,7584096348),(1308,74961665777173691131297888),(1309,116009685147786),(1310,127008761258150),(1311,544757696257672149703024853132),(1312,6973711533054597242934),(1313,33853944816841031007174690),(1314,6936818045462168944774),(1315,96768768655375),(1316,14563549281),(1317,66524816048153),(1318,8389533793),(1319,2028448957264014187361744988528646),(1320,7181320251),(1321,5369315345),(1322,6510166033),(1323,9187451394952520015932),(1324,101167352135857),(1326,136905574031573),(1327,14026547288),(1328,972895731105456151),(1329,9298280542513911234761),(1330,94011465785358),(1331,1085494518957662409),(1332,1121528814205984976),(1333,129758144512204),(1334,112434676557185976996626482),(1335,1139544312227045589),(1336,35738087784477),(1337,108807788399861599707005000),(1338,1116992773347090489),(1339,3691225113),(1340,851278747542053002),(1341,128101225758808),(1342,9335074921779089465418),(1343,8634116660276386717862),(1344,68723839295536),(1345,119302850658359),(1346,483345),(1347,1058448728716075162),(1348,237585),(1349,2535548813854562320350264173240354),(1350,35737819283481),(1351,101167352135815),(1352,8929066404872709161106),(1353,116560246309013),(1354,960679253106959632739512737826),(1355,7181402194),(1356,132505983885488),(1357,1094503917571096746),(1358,127558851780679),(1359,66524815949849),(1360,2454431560583041301546289728946210),(1361,117661972979895),(1362,94018714427538),(1363,8633918497494601515146),(1364,101167352119471),(1365,7969822202790015082646),(1366,136904768684215),(1367,4612231007314788229180),(1368,9150404769024406110233),(1369,1135043453593067613),(1370,116004383023126),(1371,136904768684185),(1372,68727597441077),(1373,5838921757),(1374,1139543211104665800),(1375,133605831123122),(1376,563016481593114706),(1377,1094501715594895510),(1378,68725651284021),(1379,544999332492271641),(1380,66497229585940075653529739),(1381,15089828501748159987722),(1382,15089999657227778498594),(1383,309521584144435491191459954722),(1384,15503999047),(1385,9298276039462093471922),(1386,4746638509378568833322274397741070),(1387,2028456387322249135360833805762570),(1388,8389484573),(1389,139104932790485),(1390,129207784259722),(1391,5838675985),(1392,117269494144196338226946082),(1393,1053945679448522926),(1394,32040297801453765893636102),(1395,128654538793103),(1396,11878801464),(1397,1085497266527543352),(1398,8965919329282165276698),(1399,15089733908562725429258),(1400,3689745179342975287318),(1401,12027736550504988753992),(1402,1134990677303287855),(1403,972878135564640406),(1404,5838708761),(1405,8892267492866079768721),(1406,1823994135250690054),(1407,123709890822301),(1408,8389279773),(1409,98414076256338),(1410,63228093325338),(1411,66526292623385),(1412,35738087759897),(1413,563012083009781840),(1414,122105197422654854925770786),(1415,138548935098415),(1416,554652753943625920310517301384),(1417,237582),(1418,792729753094414482),(1419,563013731270271005),(1420,1237018),(1421,12684107824),(1422,1139544860908806301),(1423,1135039063265132748),(1424,1139541013624946888),(1425,133605831155925),(1426,563013182588420181),(1427,76171477315286115515269330),(1428,1139544860907806776),(1429,247614305093043486554576797702),(1430,30226355602178159979806738),(1431,30226355602178159979806747),(1432,132503433502859),(1433,277330306866276256178634063906),(1434,101167352135706),(1435,563013732679901244),(1436,72544183289032223519940655),(1437,1089974476467519658),(1438,309519165997517732023196090402),(1439,30226355602178159979806743),(1440,103366642786331),(1442,66498742345056558871937164),(1443,9335169527061367455956),(1444,1139540462862295197),(1445,48384350699527),(1446,129758144512221),(1447,851248503589388316),(1448,846779546028187787),(1449,110016824881923523581935690),(1450,76171477315281166437015644),(1451,270248416523952154),(1452,1058449279075721355),(1453,1135044011537080521),(1454,1139544311555875029),(1455,1040428282691068039),(1456,139103053611165),(1457,1117024659184558172),(1458,30225912763214154577575979),(1459,136904701575351),(1460,131947905646656),(1461,842273746773524627),(1462,16711876725),(1463,1139543212648169648),(1464,1058449279075868826),(1465,1094503917571219669),(1466,8633913992245169733770),(1467,127558852821167),(1468,1094478076094660755),(1469,8117414157133615882380),(1470,76171292834334579537576138),(1471,127005405601962),(1472,846779546095444138),(1473,544755278406032920444406988938),(1474,67707852753721205614714937),(1475,91812442529806),(1476,1135044011537137876),(1477,76473450479737892850974864),(1478,98416425255046),(1479,8966135548799832473746),(1480,2028404386888390116771249403281414),(1481,138550948364315),(1482,563012080190840849),(1483,1040432681274695830),(1484,517972787932618802),(1485,127008761372873),(1486,8670987639222433071242),(1487,9335151502765642449052),(1488,132505983910093),(1489,522480784532529207),(1490,9187451427389522673712),(1491,14351864157160289263626),(1492,1089973376754573487),(1493,127008760782983),(1494,508942495175229454),(1495,1040455769877831815),(1496,8486511180284925698087),(1497,522480785875066930),(1498,1089950282312065105),(1499,1008906382290452494),(1500,56630687957006),(1501,569517102982069618609310728327),(1502,62129386684433),(1503,385046),(1504,3691372569),(1505,1008906382290452527),(1506,62126769537071),(1507,1008885488952279121),(1508,1171482),(1509,5838921775),(1510,1425434),(1511,1425563),(1512,1425430),(1513,1237039),(1514,62128917135374),(1515,56630687907854),(1516,1135039063265132714),(1517,163425616307353245215308726278),(1518,9298212957725321977899),(1519,824256600088977543),(1520,1135043461848514738),(1521,5903647236803349512281),(1522,6510313489),(1523,1040455773099180166),(1524,126458199072832),(1525,1094503917638443174),(1526,1010193227901060130431339872281),(1527,12416573610),(1528,1094477526070583435),(1529,1139544862251368636),(1530,9150593952648576835612),(1531,1085495068646342832),(1532,1139543212648366256),(1533,7181303878),(1534,7181303822),(1535,13355270158),(1536,968374537145409671),(1537,1094477526070403222),(1538,1139543212715114672),(1539,53198639723788536736989320),(1540,30226355597674560419545094),(1541,76171219011303095710113958),(1542,1058470169796796554),(1543,123709286932626),(1544,96768768483463),(1545,123709286916241),(1546,96768768532615),(1547,1116992773616238712),(1548,788223404418801720),(1549,96768768688143),(1550,136905573728423),(1551,1135044011536875687),(1552,128655344214191),(1553,544997684567400496),(1554,134705611301043),(1555,65289410570967669760229521),(1556,73450877460084016599351430),(1557,977399328988913830),(1558,7181402138),(1559,1139547611231355057),(1560,1121523862912901212),(1561,1094503917571219657),(1562,136904701657263),(1563,1040455770481934478),(1564,963886882651439303),(1565,544999332425162777),(1566,517972787932479526),(1567,1089956881395236911),(1568,9150548930945954291766),(1569,1139547611231355047),(1570,1117015867252736089),(1571,1053944579198673062),(1572,94012271190042),(1573,131955691233424),(1574,1094443435437858875),(1575,138554169589835),(1576,96768768655499),(1577,1135039612953878704),(1578,7969961814928219381895),(1579,626472924550591456755938697361),(1580,76472675504782428916056208),(1581,15637799054),(1582,1135044011470176432),(1583,508966136890007569),(1584,128658095595687),(1585,6936818041062713122950),(1586,8965964399368870273158),(1587,57181517570086),(1588,96768767614991),(1589,14027415690),(1590,1135033558256771143),(1591,792729752087707787),(1592,62128917102606),(1593,9298276032309361516649),(1594,1062978719843827886),(1595,6510280721),(1596,9150639029324163661929),(1597,9298122849998177460310),(1598,9298249001915302977622),(1599,1058449279075877039),(1600,85772310077578),(1601,130302598029450),(1602,968375087236792473),(1603,8892389116999019921579),(1604,9298276039463032807607),(1605,76171477315285562806436023),(1606,63779392733271),(1607,1094477526137757873),(1608,138554908754131),(1609,1089950282312196177),(1610,9298240005718076661856),(1611,30225396254380090710122506),(1612,9150404784419448447030),(1613,9150675031733708955702),(1614,63227824889881),(1615,544999334170386488),(1616,123615100178949695544115210),(1617,1085463727195668523),(1618,896317493198766215),(1619,1094477526137757831),(1620,132506990354608),(1621,563012083009323025),(1622,544998782669103126),(1623,8634121186418619629703),(1624,101167351849095),(1625,136903225057464),(1626,824254950485901447),(1627,842270998262898835),(1628,8670987630975357599883),(1629,968376736571383955),(1630,1040432681274720431),(1631,58827831894054),(1632,127558852591801),(1633,1121528813870309527),(1634,101167352111254),(1635,100617059246230),(1636,623994928667409407835588321330),(1637,1139547611231748280),(1638,56628540203050),(1639,117659959230487),(1640,8264979098123574673466),(1641,8929233021562958790748),(1642,66498447197151379519078544),(1643,123314123386407213708361757),(1644,102265050841115),(1645,963872585039691799),(1646,8486186851289478258711),(1647,1053942373731975182),(1648,463901001410535438),(1649,463901001410535441),(1650,127008761061542),(1651,127008761110705),(1652,4966629423),(1653,56630687907887),(1654,47832514355238),(1655,16616688737389692021116073640659664902),(1656,97318524502158),(1657,35738154885145),(1658,138554573168781),(1659,118207768879242),(1660,9150593966938469580822),(1661,5111721881337825933207185560600721),(1662,132506789249228),(1663,123157785346062),(1664,1053968762481016846),(1665,70730646769417284110114830),(1666,936836693155233932),(1667,1099011913835569335),(1668,96768768458887),(1669,1058448728246075526),(1670,963849490866233359),(1671,122408351372412926619615298),(1672,73449143430113391803678865),(1673,1139544310817661106),(1674,788165672944754714),(1675,1139547609419432119),(1676,1040432681274515591),(1677,837770698042949747),(1678,9150548930941524910140),(1680,544971292731105297),(1681,1058442681200550027),(1682,1040455773099180175),(1683,8670987590288662077454),(1684,824255500577259655),(1685,247607957310049708431095586822),(1686,1121530463808970936),(1687,1117010367546572860),(1688,1121530462734844057),(1689,623994927707687823643039678524),(1690,1121529913650503855),(1691,2312442310632614573846270505598994),(1692,1139543212648358064),(1693,136905372663992),(1694,9187455947484508856406),(1695,76171477315283916156494036),(1696,828762948562706567),(1697,9150548930941524910128),(1698,13282196226605725794342),(1699,6936817975635126476822),(1700,31339772698638),(1701,4381530368342877992108297727049862),(1702,1135009922381217946),(1703,53331280142350),(1704,481918149437308975),(1705,96768768655382),(1706,508963388580306958),(1707,1135030261869453400),(1708,9335174031210683621558),(1709,14361845782),(1710,8121000024),(1711,1269807),(1712,8966158069546815512711),(1713,8523413693229625106566),(1714,63779392643122),(1715,8634040080387332194393),(1716,1121524412534620214),(1717,1058448729051627695),(1718,96768164479022),(1719,3288653839),(1720,282270278373146871828672757766),(1721,4612194984015662948369),(1722,842273747645841542),(1723,757657087291571744494617780242),(1724,117269494144199087408644130),(1725,96216999379079),(1726,9298217461878128607386),(1727,9003105609687735165111),(1728,1269911),(1729,85771570864144),(1730,131951059804241),(1731,128105454166166),(1732,68727194968093),(1734,1425423),(1735,544971292731129878),(1736,544983388030165042),(1737,20106885878558996460207921833785753618),(1738,1121528813870317752),(1739,117659959230511),(1740,117659959410840),(1741,3154460710),(1742,11677655065),(1743,5838856217),(1744,100617059180686),(1745,100617059221646),(1746,100066027552782),(1747,9335174031210079502548),(1748,9187451410349575798929),(1749,1139543211641512124),(1750,2028448957264014187373290934427658),(1751,132506990739623),(1752,6752183906659150979086),(1753,123157785346095),(1754,9335119933581074186256),(1755,16617114680374698255545491563479261207),(1756,8966158069546815512751),(1757,53331682877454),(1759,53332220239894),(1760,12483526703),(1761,1080963973643952175),(1762,9150404794861318774800),(1763,9150404794861318799407),(1764,132505111437488),(1765,138544975315008),(1766,5369282607),(1767,68726658179098),(1768,1134986277444886544),(1769,385053),(1770,131951865233455),(1771,12483674268),(1772,134702188167317),(1773,10469507086),(1774,10469507119),(1775,14026358798),(1776,131951059804252),(1777,9298239962829606625341),(1778,101167352037423),(1779,131951865233435),(1780,601695685506091714491779858577),(1781,101167352135855),(1782,14027415566),(1783,64684468167423723425685638),(1784,2028448957264014187361745592467462),(1785,819734305408032822),(1786,6510190618),(1787,132503433502890),(1788,1094477526070608022),(1789,10470252679),(1790,9298239962826452434991),(1791,41377089602727330020711613952751386638),(1792,73450914358082910672863366),(1793,12483518599),(1794,102266795638811),(1795,66498483964537087903039633),(1796,563012083009724476),(1797,62129588412486),(1798,5838684179),(1799,66528037576729),(1800,136905372655769),(1801,132506654998704),(1802,136905372598448),(1804,127005875183766),(1805,554663636047047512884723744912),(1806,55616380669045303061651592),(1807,792729753094504470),(1808,968376736504135827),(1809,128648363900954),(1810,1237135),(1811,824194469963718682),(1812,130299309146154),(1813,12482773014),(1814,63229100089386),(1815,9298253517067185291485),(1816,101716570980494),(1817,1094498968694833299),(1818,1094498968694874259),(1819,128108541304966),(1820,508942495175196686),(1821,96218677297201),(1822,8892375597402769924294),(1823,623994323983048618884050108481),(1824,8855256889684583260214),(1825,534854175943384603354314457224),(1826,1116992773347082297),(1827,1135035757280067610),(1828,1035927974148702255),(1829,3691192337),(1830,1135030266232447120),(1832,1035927974148694058),(1833,131951059394602),(1834,8633859946850014077069),(1835,73448995856160250357997706),(1836,37783138157505713306869820),(1837,1135030259722100828),(1838,16175046861),(1839,136905372663991),(1840,68727060914274),(1842,9150404799259298119702),(1843,1085463728604979342),(1844,118209782341785),(1845,14429905049),(1846,65289927079803932852248712),(1847,1134990677303025711),(1848,626471110792954177138867232924),(1849,1116992775025524801),(1850,8965964399369407144070),(1851,131953073455146),(1852,1080992559939682386),(1854,136904701427887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e443c784b313fd 0x2ce43d143878f2e 0x27fc27787d28913 0x270627787d092db) (w 0x37a24fdca4d0fe1 0xbac09a86f10496 0x1e9452b898f14aa 0x28d61bb89ff0fa6)) (q (w 0x27ee51a89fb0fa1 0x270251ace5b0ff9 0x28d44fd845912da 0x54c09d838709ca) (w 0x54e25984e11286 0x28d424489ff075d 0x12cc0a98013005a 0x54e4a1816b09ca))) (q (q (w 0x256c244c45309c5 0x250c1c3815312db 0x54e0b5850f0276 0x13bc1df846d1515) (w 0x1e2427889bd155e 0x1cec259878309ca 0x1e5c3ca87850f16 0x217c380416b8276)) (q (w 0x250e1758b80870f 0x23ec4e0c311046e 0xe6444949fb856a 0x39342e149ff874a) (w 0x6fc00481d70116 0x295e126822f0462 0x1fec3d289fb0ef5 0x271c530829694b7)))) (q (q (q (w 0x28dc3e78773110a 0x2a2e51b87d694c3 0x9bc52b8a5b14c2 0x341c2ef850304aa) (w 0x107c2158953084a 0x139471789ff09ba 0x5ac0a984b303fa 0x104615a841094af)) (q (w 0xa5252dc23711f5 0x13ba530c29719ba 0x2abe3b986ff1562 0x2472530ca7514c2) (w 0x29843d0876d1c8a 0x10ac2ef825514c3 0xb472e84dd083e 0x38bc52b84b30026))) (q (q (w 0x1dca558c15309ca 0x99a59cc77b146e 0x2c18d80bb06f2 0x4d443a84ad095e) (w 0x171c17582fb05ca 0x29d418882550346 0x1e9451b879c8177 0xb45308a350176)) (q (w 0x138409d84b30026 0x13947178a5702d6 0x341a05dcab102a6 0x394a133c41f0856) (w 0x122468344ad9a0a 0x5ac05d82670c0e 0x5ae51b87908177 0x12263f48ccd0ef5))))) (q (q (q (q (w 0xbec17f8a430eb5 0x396451b83bf078a 0x1e0c3c484ef09e2 0x1cec3c587850f2e) (w 0x10ae215893a89c3 0x27fc3adc4dd133a 0x2a6411b828e946b 0xe941cc857b03ce)) (q (w 0x2e82521c42b09ba 0x4c521899d101a 0x182427284e1146a 0x4ec0a9855f0176) (w 0x2f0a51ac4b30b8e 0x4c0f38489146e 0xe644ff857b005a 0x138451a875b074a))) (q (q (w 0x157c09d85c70966 0x54c71780bb0c12 0x8f414744e189ca 0x1e2451a816a851f) (w 0x1d6e272813b0966 0xb0c6538cbb1a15 0x13741d283990af6 0x139405d875b04ce)) (q (w 0x1b8205dc4e102a6 0x14f4208415380fa 0x13bc1df8d9289bb 0x87c61680b909e2) (w 0x12cc2198795152e 0x87e3c787890f16 0x1e22270c8570f1d 0x18c0b5475b9462)))) (q (q (q (w 0x17e43c484b30eb6 0x12cc10f85f909c2 0x4ec27280bb0b8e 0x12cc72e816a843f) (w 0x9c2270c13b0f12 0x107c68984251352 0x17d473884e109be 0x138610f84e50176)) (q (w 0x5ac42bcae91451 0x1e0c15a84e116c2 0x1dac10f80bb0966 0x4ec27287890f2a) (w 0x17e43ad893a843f 0x2ec09d84e5043e 0x1ccc4c287f4843f 0x11b40778d3689c3))) (q (q (w 0x13bc0c38df506a6 0x3bc32c475b89e2 0x27fe34e8083010e 0x2f6a518ca5b1531) (w 0xbf410e80170086 0x216c5158989185a 0xa5c07080b50622 0x87615a8a9711f6)) (q (w 0x19a43418dd3048d 0xc5418882fd05f2 0x1d1c3ee81391316 0x10942818255043a) (w 0x28c426f89531a26 0xad4259890b0b4e 0xefc1e28d92843b 0x1d6c27884ef027e)))))) (q (q (q (q (q (w 0x1ca43968727152e 0x171c2598433043a 0x4ec14084b309c2 0x87627280bb0966) (w 0x2622140cc5110b1 0x140c4fd82fd83ce 0x138654b83f10bb6 0x19a639389850fa1)) (q (w 0x13c41e589850e5d 0x1a0c51b87f08d07 0x12cc10e86698cd2 0x2164689421d89ca) (w 0x8c45af84df03f6 0x1b7c3a8824f1532 0x2c4c52a80730112 0x1a0e1bb87730e3a))) (q (q (w 0x1de43418a370ef5 0x2ec259821d0ee6 0x2af210ec4e5043e 0x2d7426f839f0bea) (w 0x139405d821d0a1e 0x87625984e50cd2 0x1caa26ec1b309b9 0x2f0438146699ba6)) (q (w 0xe041278d228d07 0x165c498889307de 0x15402d80a08eb7 0x15ec0cc81e30702) (w 0x94416e802d17f2 0x137c1f78d130eb6 0x165c72e89310136 0xc523adc0bb0bea)))) (q (q (q (w 0x7f44fd485b9382 0x1bd412582309217 0x4e4589898b00e6 0x242e0fe890b0e66) (w 0x27063978a770e21 0xb44e081f91515 0x2ce4259890b0026 0x87410f84b30eb6)) (q (w 0x1d6c5b4490b89ca 0x87c485879d0966 0x1f4a10ec4e5043a 0x1fea3adc7d703f2) (w 0x13743e9490b9516 0x154c65744dd8f9e 0xc1463281cd1256 0x25f40448ad4839b))) (q (q (w 0x270653a8315046e 0x2abc4e08b630eb5 0x7360e68013005a 0x115c1f884f1130d) (w 0x170c45e8c15077a 0xcfc2598559049a 0x205449e84e08eb7 0x1f443eb88850fa6)) (q (w 0x115c1f88e7889c3 0xcfc5b1848b0202 0x734632875b09c2 0x2ec26b830516c2) (w 0x1386259821f043a 0x11dc22b81010dfd 0x2a5c27783f108b2 0x13843bf87730ef2))))) (q (q (q (q (w 0xc145b08c65067e 0x2ec10f821d09ae 0x2f0438744e18966 0x2a5c1fe8a608eb7) (w 0x1d6e287875b07fb 0xb43ad83fd0ef1 0x73428784e10026 0x87c5b084d70966)) (q (w 0x35ea0e6c0bb043a 0xc1463284e1811a 0xdbc24589768eb7 0x92c0ee81db07da) (w 0x2e0419f8597046e 0xc140fe8c651126 0x261e2a98828927b 0x39cc51449c1867a))) (q (q (w 0x242c5b184dc93f7 0xb44e089fb1672 0x2d641c0893d0026 0x135c26d84b3039a) (w 0x87410f830516c2 0x299c5b141cd8176 0x29f4009802d07fa 0xddc52a86e30eb6)) (q (w 0xff63ce83050f46 0x1376449859716d1 0x1374009802d0d05 0x1e741fe8b590702) (w 0x12cc5b081cd0eda 0x87418284d709b6 0x24c20e6c0bb043e 0x1ba204dc5970136)))) (q (q (q (w 0x8763e887d30826 0x332a1fec4250855 0x872215c55712ae 0x7640ef80ab1bc2) (w 0x143c0cc85511996 0x10ac49d84450bb6 0x137c320839f074e 0x17e425983fd173e)) (q (w 0x123449d439f89ca 0x2ec0e685f9073e 0x24ec222886c873f 0x19041cc857b05ba) (w 0x13942fc8b9f09be 0x17e410f839f14ba 0x255210fc0bb039a 0x87c1cfcb610bf2))) (q (q (w 0x1e3a0e6c0bb039a 0x4ec259871f130a 0x33440818afa843f 0x1e5452a86e107c6) (w 0x1e3c1bb816b0f12 0x87c26b8b610f12 0x73405d813b0966 0x25fc5528848843f)) (q (w 0xe9e71a8997127e 0xff64bf805d1091 0x9ac446863f1afd 0x2b0c082814e8857) (w 0x35846dc842b1852 0x10ac28783a68857 0xe9e0e6821f0176 0x21241fe8c010409))))))) (q (q (q (q (q (q (w 0x9ac1d383051cea 0x87e0e680bb043e 0x12cc2fa868102d5 0x13943c4821f0176) (w 0x176422b43a78276 0xaf43808103190a 0x1d843538a6b055e 0x73405d859710ae)) (q (w 0x2d840b5813b0f2a 0x13943c483a709b6 0x2ec09d84b30f06 0x2564271413b843e) (w 0xe941cc857b0402 0x13940e6826709be 0x41c0e1894482d7 0x5ac1828e7504cf))) (q (q (w 0x73405d821f0276 0x10941838b9e8277 0x17e41cf84e51276 0xa9a0b5c0bb0276) (w 0x341c1618889083a 0x4ec0b585f904d6 0x2205dc0bb039a 0x4161568c01020a)) (q (w 0x4ee0de8bef0555 0xa8c004801f0469 0x7c65a416b84d2 0x87e4f78932839b) (w 0x4a1cfce310025 0xa465243a78462 0x17e443885c8884b 0x136e2fd893a8857)))) (q (q (q (w 0x29aa26ecb130e3d 0x8ba26fc3d90b6e 0x34043e145f583ae 0x207466c468186ee) (w 0x11d434e4683830e 0x12d42c946a788de 0x17fc0ec8bf68eb7 0x8dc35480128ec3)) (q (w 0x2f1418882af10af 0x9c1a2486d8626 0x285c6b5851290e3 0x16ca485cb9703b2) (w 0x24f61e884f10722 0x24fe1df84b709e1 0x26724abc1d91751 0x397c2df80eb0b3a))) (q (q (w 0x42a4e0c5570586 0x2e424f7c003000e 0x88c0588049002e 0x9fc0c58189044a) (w 0x196c5668282802f 0x133458b4283898a 0xc5400b8312898b 0x45c0578186802f)) (q (w 0xe842bd40af81c6 0x28a617982d893f7 0x2aa515c00718dd 0x1ac518c17b024a) (w 0x10a409180dc946b 0xb9c029818102fe 0x1402091c14d000e 0x290e0ca84299302))))) (q (q (q (q (w 0xaaa52bcacd0621 0x7f40de82a502d6 0x29761348cb682d7 0x2986371824f0f49) (w 0x14e253bc2c3054d 0x210c3ce4a7d8396 0x2a2e43a8e009087 0xe7e0398089073d)) (q (w 0x2a6603980891ad9 0x2fa2230c55708c1 0x1b1a552c32d0a62 0x1d843134aaf8926) (w 0x87a3b0c5570c42 0x87e3b084f509f6 0xc9419483d91579 0x10e667e84388ec3))) (q (q (w 0x2d3a558c32d1b99 0x12c2561c1450272 0x13ec49d4ad587f2 0x15242a08062962f) (w 0xe661cc83809673 0x1bd25a1c2350025 0x2d663718b4f91f6 0xee25b4ca751c89)) (q (w 0x367c37c4b9197d2 0x33843b54b9f8e4a 0x110a5d0cd030f1a 0x33cc3844c6f87f2) (w 0x29aa642c79d0ee6 0x2aa2652c577072e 0xd6c2984cb58586 0x8c4204cb7943a)))) (q (q (q (w 0x14be297835b068a 0x1402668c0fb1c31 0x2a744ec4cdd95fe 0x14ec30686110b96) (w 0x2f254ec3f90b6a 0x1b0a680c8790072 0x215418a4d038296 0xbde26182f690ab)) (q (w 0xe4a61bcd25186d 0x24ca411c3111046 0x279631284f513ca 0xeea685c1af1b35) (w 0x2b5268fc18d0876 0x1a041db4d3786ee 0x12c40408df08d03 0xcdc19784c1097a))) (q (q (w 0x35861bb86d1152e 0x35b628d85150b95 0x35ee0d081a50ad9 0x1b446b683171ac1) (w 0x35861bb8d7b07f2 0x110a6b6c0890319 0x189a6bfc18d0766 0x2dfa37ec2ab0dfa)) (q (w 0x364e0fe8d8b849a 0x36e604680310151 0x28a6dec4d51c0d 0x21ca6e9c12b003e) (w 0x4a2439c03301fe 0x1e6c0198b19042a 0x21d409a82eb02ca 0x378643f882482cb)))))) (q (q (q (q (q (w 0x4c26f8c083174d 0x4aa700cb1910a2 0x5840b24e079632 0x7c0b980a282c3) (w 0x35c60981110a02 0x62a0b2c18f01b2 0x38be0e98e17873e 0x63c07081650266)) (q (w 0x5cc0554165806e 0x3640ec8c130a02 0x63c0b2812b0262 0x7e43e24165806e) (w 0x28d412582510eb2 0x13ec24c89810f92 0x1dc43cd816509ea 0x2f240514165831e))) (q (q (w 0x304c06c8e069c8b 0x381e018818f0a02 0x5a40b384f71ba5 0x4d443a80311c0e) (w 0x1ac7224167831e 0x4d40b384fb1302 0x11c0c7803702ca 0x1efc00b416589ce)) (q (w 0x2aa0b3c7ad0e7e 0x5a0b4c06b07ba 0x59438343dd8112 0x118422c8a5e9ba7) (w 0x1c1a52fc5f91136 0xabc15986270932 0x391601183449c0f 0x39362a889dd1429)))) (q (q (q (w 0x8dc2b481e716fd 0x38c2727c5830626 0x226c665835d1c8a 0x39f42818e4f0f96) (w 0x1f0c2a88c350382 0x2f621aec79b05d6 0x14346ac8e5983fa 0xd762d3804706ba)) (q (w 0x1e6a6accb2309b5 0xd743ac8e5b978a 0x17e45f9435d85d6 0x14347264e5d8f96) (w 0x160c17f82829c9b 0x116427984ef07a6 0x332c31387bd0f96 0x2f1418a82af1c0e))) (q (q (w 0x1efc11e8e4d0f86 0x39362a887ad0e7e 0xbfc4b98b650ad1 0x4c2c18e4f05f6) (w 0x30d43e185031cba 0x1efc72680131a6a 0x11c3cd85a70596 0x1f2a1aec35d0ee2)) (q (w 0x23ec3cd4b659956 0xd741758d2e9957 0x1c945af8c649a5f 0x9144b480130dce) (w 0x11c3cd887f047a 0x32ac697823706ba 0x1f2c3b8835d0f92 0x31405f8be29957))))) (q (q (q (q (w 0xdc004861716f2 0x1b9c5f98b5f0bc6 0x4c11b824503f6 0x1f242d381f911f6) (w 0x216c425875897c7 0x35bc14c4be397c6 0x1dc446f8be29a5f 0x21fc3cd8cab008e)) (q (w 0x274c5bc4be386ba 0xbac0fd8b5f0012 0x25dc188885b046e 0x21fc3cd81210dce) (w 0x1d62655c04706ba 0x1dc46678cab03f2 0x32ae1ae879b0f92 0x139c0ca864d11f5))) (q (q (w 0x1f243b88cab17c6 0x1e6a326c35d0f36 0xd743e4877103f2 0x33945bf41f98eb2) (w 0x7e40fe835d8382 0x7e6023864d0a1a 0x19363cd887f10b5 0x11c0fe8bd90afa)) (q (w 0x350c3cd4be38b4e 0x32ac6178b649957 0x8dc12581d90dce 0x18d40f3894296cb) (w 0xfdc1bb85e30ad6 0x250e2c180471ab2 0xb743928de90dcd 0x216c4b482e1048a)))) (q (q (q (w 0x1f2443f8be111f6 0x11c3b8879b1286 0x2f8c3e18b650f96 0x2fbc621822e9287) (w 0x17e444a8bf305ba 0x30be6f0879a912b 0x185417585e317e5 0x1f2443f853d0622)) (q (w 0x2d944a1879b112a 0x1f042d38be30f86 0x1c1a44ac04703f2 0xbac1858cf302c2) (w 0x188c2ea8a8705c6 0x7743cd8c2f1996 0x1dc412586e717de 0x7e444a850f03fa))) (q (q (w 0x130c5764161808e 0x2e041758a87026a 0x21d4392494383fa 0x30742ea8a871286) (w 0x1f04292853d0f92 0x7f411781af0a06 0x310c32649438a1e 0x6fc0e989430f96)) (q (w 0x143c0fe8161045e 0x5860fc8047112a 0x396a326cbed09e1 0xacc6e9489585d6) (w 0x1dc445583150e4a 0x1e6c11e81669157 0x59e3ac80890eb2 0x62a4a1c3d709e1)))))))) (q (q (q (q (q (q (q (w 0x2cc32a4b65999e 0xa5414c82fb0cab 0x2f8e18a82430622 0xa5414c827b0ca9) (w 0x195618a82430622 0x1f1a5f6c1fd10b5 0x14420b0c16702c2 0x7f45ec8c2f937e)) (q (w 0x21fc02381670b4e 0x1e6c3b882b30e0e 0x18d41868ba49887 0x1f0c2c186250bc6) (w 0x1e6c43f82af1886 0x34f40b085c70f96 0x1dc4159870710fe 0x26fc3e04ba58f36))) (q (q (w 0x1b043628805187a 0xd3c4cd85b50422 0xf2c279814106ae 0x1cfc3df84c70996) (w 0x18ac15882b50f5a 0x1c1c0b08ba51a7a 0x21fc3cd87710566 0x58639287bd146e)) (q (w 0x18942ff8d0118ad 0x14ec33d44c7832a 0x1b1637384cb8c4e 0x34f41578161098e) (w 0x1dc41598707174a 0x1b120b0c87f0f36 0x1c1c69e816102ca 0x1dc4157887f0566)))) (q (q (q (w 0x9ec14a41618f36 0xc5410783030d8b 0x1cfc3df81570622 0x622402c62b0596) (w 0x4d43d6873f1be2 0xa5414c825505ca 0xbac10782f90ca6 0x1cfc3df8311062a)) (q (w 0x1e6c0b088050e4a 0x333a402c0470ee2 0x1c94373829902ca 0x1f2c18a8969048a) (w 0x1dc43cd8161100a 0x1f2c2618e3e82c3 0x131e3928499098e 0x1c943e584cd1c7d))) (q (q (w 0x1f042828a6c900b 0x34f444489bf0f8e 0x131c3de88050c56 0x1c1c37386cf02ca) (w 0xac414682450d82 0xabc43f82b3056a 0x1efc17583110626 0x5842d387710e7e)) (q (w 0x2eca444c55f0f36 0x26fc5f987c10bc6 0x39141194a6d8abe 0x1f0451e85390496) (w 0x157c28987c70a0a 0xc542d584f0974b 0x29b4324828d0966 0x2cec0f385690b02))))) (q (q (q (q (w 0x1e6c0b085a70ee2 0x2e943e38d3d008e 0x16ae0b081af02ce 0x176c56d810d080d) (w 0x16ac0fc85f90a1e 0x7e6023855f1a7a 0x1a6c66b83d109e1 0x11cc17c866f0cb6)) (q (w 0x16b4188824308da 0x1efc3e4887f11f6 0x1e6c3b887ad0e7e 0x16ae32684ee87a3) (w 0xf4e1e9847509e5 0xbe432d85ab19ae 0xacc54683110486 0x1efc1e881f90e0e))) (q (q (w 0x1e6c3b887ad0e7e 0x9ec26c41f99112 0x2a3418882430606 0x1c940b287070566) (w 0x1dc439f87bf03f2 0x18ac3cd80470596 0xf5c48b894283f3 0x1e6c0fc86e7048a)) (q (w 0xf4c14141f99112 0x2a3452b82430b56 0x1b9c0b287070566 0x1f2c40285831ae6) (w 0x1eb439f87bf03f2 0x157c3cd85a70ee2 0x1c1c69e84ca83f3 0xc54157887f0566)))) (q (q (q (w 0xa0e3cd8771048a 0xacc3838165098d 0x169c3b882af10fe 0x35bc58942f98f36) (w 0xf460b081650e4a 0x1dc46678d470d95 0xc541e88707008e 0x1ef414186e705f2)) (q (w 0x157c3cd888903f2 0x8dc6a4831483f3 0x210403981fd045e 0x1e6c0fc87c3035e) (w 0x1dc4023816702c2 0x59e47d877082c3 0x1e6a0fcc1fd11fd 0x152c5fb416782ce))) (q (q (w 0x38a2141c879099e 0xa0c32482f986ee 0x216c17581e709ce 0x1f140fc87c30622) (w 0x59c11b804702c2 0xa0e304887f0f36 0x79c2b485811809 0x1414188885b05d6)) (q (w 0x1e6c43f82830f82 0x1f1c3048167046e 0x5843e281f90f86 0x155c2df4167808e) (w 0xa0e0f385690b02 0x18f438384930c51 0x2fbc2df82b30b3a 0xa0c5c085f510b6)))))) (q (q (q (q (q (w 0x1f143cd80470ee2 0x1f04282824d02c2 0x30d40b087c50f86 0x1f1c0fc81670f92) (w 0x59e0b087c5008e 0x1f242a489dd00c5 0x187c531881080c7 0x27cc6ca41f98f92)) (q (w 0x59c03181f90507 0x18e0b087c50f92 0x1f142e182371955 0x21fc30a41f982c2) (w 0xf4e304853b07a3 0x18241e98cb703f1 0xf4630483d083f3 0x7e21e9c3d31195))) (q (q (w 0x18e0b3806318fa 0x1f1402381fd07a5 0x2fb446541f982c2 0x1f1402381f90bea) (w 0x182443f879b02c2 0x59c3b8879b14b6 0x1af41468d4487a7 0xc541898acd0b9a)) (q (w 0x1cfc3df87c30a0a 0x9343e2428d8f82 0x1cc6f6857e87af 0x17d41188c5d0b86) (w 0x62a263c1610f8a 0x14942e68d6f0526 0x232c14685050a76 0xf5c26381fd0f86)))) (q (q (q (w 0x11c3e387710f36 0x59c3e581610f8a 0xf4c3e480630f82 0x196c198869c851b) (w 0x148c2b4858b0b12 0x1f0c46585050a76 0x11c26381e703fa 0x1f143d6873f0f7e)) (q (w 0x17ac2f687c102c2 0x9343e585e50f92 0x1f140b38063051a 0x1442031c7c702c2) (w 0x11c03185131b26 0x21f2031c1610f8a 0x144459d8d3905d6 0x5843e28513008e))) (q (q (w 0x94440986e682cf 0x18c3ac8d390f36 0x79c28881610f8a 0x1f2a0b3c51302ce) (w 0x12e43de428d9a66 0x18e431a85e31672 0x144c2c0828d0f92 0xa3617587cb0a22)) (q (w 0x764141c2831a59 0xa3448887c906b2 0xa363cd851105d6 0x5941e9cd210dcd) (w 0x18c3ac86171432 0x31f43cd8771056a 0x1b9a1ebc72502ce 0xf5a263c3e5118e))))) (q (q (q (q (w 0x1f1426387bd098a 0x1f2c031875902c2 0x31f43cd8771056a 0x296c70943d782ce) (w 0x1f143cd851107ae 0x11a1ebc77102c2 0x7641ac44c59676 0xa3428984c50ae2)) (q (w 0xf5c3e482830ee2 0x5843e2851102ce 0xacc52b86a682cf 0x133439281650e0e) (w 0x1eb439f87bf0992 0x1a4431242838ee2 0x335a146c5ff0c8e 0xc440b287251202))) (q (q (w 0x1f2443f8c45137a 0x8e414187cb051a 0x1d643d6873f0f7e 0x1f141f287bd0362) (w 0xa0e22c84b302c2 0x23ec3e5828d0f91 0x6c43b882831156 0x13cc22c84f10966)) (q (w 0x5843e283e50f7a 0xa0e3cd8063077a 0x23ac11385350f81 0x1f0c2bf84df03ce) (w 0xdc4373807f06ee 0x8ec546802e851b 0xd3c34e879b0cba 0x13c427984150712)))) (q (q (q (w 0xee4196828d0f7a 0xa0c373807f076e 0x1f143b887ad0f7e 0x59c031875902c2) (w 0x774432402f877a 0x5843e2828396de 0xd666868222851b 0x1f221c4cc7d07a1)) (q (w 0x1f1429d83890aae 0x22ac1ac438982c2 0x1e6c1c485c3046e 0x1f2c0b087c503ce) (w 0xbc0318759051a 0xf466868ce086b3 0x8dc18982eb1675 0xa343cd83890b86))) (q (q (w 0xd640b087c5005e 0x2274299428d808e 0x89467081af0f82 0x1f2412886e700fe) (w 0x1fe3e2823711f6 0x14ec1ba8e130f81 0x1f143b8807f0b86 0xbc0b387c702c2)) (q (w 0x18c3ac828d0f86 0xddc2b5402f8f36 0x1f0c0f382f880c7 0x30141268b8103fa) (w 0x5843e28047049a 0x24ec406846080ff 0x87c52f87bc82cf 0x1f140178d1d0aae))))))) (q (q (q (q (q (q (w 0x1fc3cd82eb02c2 0x2bac0d883d280ff 0xa360d885c2843f 0x348418a86e7046e) (w 0x16741acc32b0ab2 0x17f43e4887f043e 0x5843e287710bf2 0x1fc3ac879b005e)) (q (w 0x191c1d28358843f 0x25321acc7590c8a 0xef411b82951c26 0x177c12a84f111f6) (w 0xd64267841f0f7a 0xd663ac86470966 0xd620b3c1670f91 0x237c3238167056a))) (q (q (w 0x1dc40b087c5005e 0x155c66541678f36 0x87c0b382af10fe 0x1fc01781610f8a) (w 0x1f142ab8d1c80ff 0xbac0b3c79b02c2 0x4841bd8ba6843f 0x194c2b5808d0dce)) (q (w 0x43417f862f0012 0x1f0c2f185f102ce 0x316c0f381f90f36 0x1efc5c081fb03fa) (w 0xbc3b887ad0e7e 0x87c023807f0f96 0x1044017410d8f92 0x1d643b881b30a76)))) (q (q (q (w 0x15343e087c9021a 0x155c3cd81610f8a 0xf42086c1610f8a 0x2274126875904a2) (w 0x1f1408682370ee2 0x43411b8cab02c2 0x13cc1ea8d0e821b 0x1ef4337845909de)) (q (w 0x381c15882ff0c4e 0xc4c37387c9055e 0x1efc45588fb062a 0x4343b887ad0e7e) (w 0x1e6c03f87cb046e 0x5960b28d9682cf 0x1b9c11d8d0d0449 0x5963b881b302ca))) (q (q (w 0x25a41578c3110fd 0x1e6c0b28725099a 0x596086807f0f96 0x5943de83e50b85) (w 0x5843e2810d02ce 0x1b9c11d8ce282cb 0x5963b8879b02ca 0x170c465850d196d)) (q (w 0x4340b381650f82 0x5843e2802f00fe 0xba40a5830a82cb 0x348c0df88590012) (w 0x232c0fe822f18fe 0x59c017807f021a 0x5943ac81610f8a 0x28ac04741f9808e))))) (q (q (q (q (w 0x4c45b2421f8462 0x1cc2e184fb09fe 0x8bc0ea8bef0462 0x1f1408688cb03fa) (w 0x5943ac816702c2 0x444273807f008e 0x840fc821f11de 0x232c0fe822f0462)) (q (w 0x1f14017807f021a 0x5943ac816702c2 0x2594722402f808e 0x11e63088a10466) (w 0x388a03fce410ed9 0x34dc3bc410d915e 0x7bc33c41618efa 0x1e820b2c225044e))) (q (q (w 0x7ac4694167938e 0x62416c80450022 0xf0434e41eb830e 0xa1446941ef878e) (w 0x2bc08b800d041e 0x360c58119062a 0x10f2057c5e50c65 0x143456e41f992f2)) (q (w 0x8dc18a87a4843f 0x7ec66282af045e 0xabc60c4285837a 0xd663d28cc5037a) (w 0x1734143838b0b29 0xc442b4856d0c56 0x1fa41208cc90a0a 0x1fc42898bab062a)))) (q (q (q (w 0x1bc41ac81e703fa 0x1fe43a48e31011a 0xa14134800904aa 0x1fec66282af0f4a) (w 0x331416181bd128a 0xc42120c1bd055a 0x61c021800d801a 0x1f7c3a487b50316)) (q (w 0x7ec08242858f4a 0x11ac03987c5045a 0xabc07082850316 0x764120829f0542) (w 0xb0c16087110ff6 0x3844e982e8845b 0x379c0c342a18482 0x8dc18987a486b3))) (q (q (w 0xbac15082a3045e 0x274c17343758482 0xdd612080e106ea 0x72c51d850f12b5) (w 0xe260fd81fd036e 0xa163d282bd0509 0xe2e38887c508d6 0xa945c680ff020e)) (q (w 0x8b40fd87fb01c2 0xe2a083c3750482 0x72400480fb1976 0x7ec3fd80e1020e) (w 0x41e1ba8241045a 0x14144bd84591401 0x29740044375866a 0x8b41208ca70712)))))) (q (q (q (q (q (w 0x72c5d78be68717 0x90407083750fd2 0x144c2198107045a 0x1f143f8838b0ff2) (w 0x221bac24112b2 0x9040fe8a5d039a 0x2ecc3f841cd86ea 0x7343f485111972)) (q (w 0x178c15282550ff2 0x39f21bac22d036e 0x387a1c5cb67089e 0xe2c1ba862303ba) (w 0x7340fd824101c2 0xa82083c22d020e 0x90415181cd03f6 0xad43c14107820e))) (q (q (w 0x279c3be41cd8f2a 0x9060a28790845b 0x882150c25f05b5 0x35040044375847a) (w 0x2c6c338438b98a2 0x9a41c582370dc6 0x1bd21d2c1bd054a 0xc5415e85cd04ca)) (q (w 0x228c37786ed0a0a 0x2114013816b0dae 0x8dc0ee83a50012 0x95413486f30716) (w 0x1b8c15281b70556 0x84c0a3416b837a 0x1734188837b0cae 0x62c2b680e30ad2)))) (q (q (q (w 0x95437986ed0a0a 0x305415689451216 0x1b9436d86eb0016 0x1cc37a86d70dc6) (w 0x237c6f741478dde 0x51c0048e2116d6 0x38c40f381fb03fa 0xb045f782c303b2)) (q (w 0x6f40b586e3055e 0xc742b387b2828f 0xbb4337416b8632 0x20c468865705ae) (w 0x61c0c480ef01e6 0xbbc695818884cb 0xc5418980f30562 0xbb4329437b8316))) (q (q (w 0xe2e0c28ba705ae 0x61c14b813d1af1 0x21c1c5c8d10716 0xc4c1bd82ef0106) (w 0x69c10781ea86f7 0x61c077837b04ca 0x7ae073881c834f 0x2302132c18f184d)) (q (w 0x74442043a59346 0x30321e8c1fd0462 0x92c0458b7f0a22 0x275a1e9c3d103fa) (w 0x27c09643d58566 0x125c2aa409f825e 0x4840a343d78922 0x35d465880e11b42))))) (q (q (q (q (w 0x3292208c1f1053e 0x1a343e7441f918a 0x118611e892e889f 0x1e6a262c33518dd) (w 0x13263d384c7939a 0x10fa265c39713f5 0x1da4266c97b114e 0x7ec151823489b3)) (q (w 0x1046070805f0822 0x4a204c4210811 0x14e2208cbd30822 0x8f43d5442188aa) (w 0x102431245358ffa 0xdfc2bd4409923e 0x36145e387d286ff 0x162e1008bd88ad3))) (q (q (w 0x165620882c30555 0x9ac2ca829d183d 0x165611e8db0853b 0x268a2d5c95307ed) (w 0x1c022d6c4f3107e 0x2be43cd45eb931a 0x4c6fe87030e42 0x17c60e281b68bdb)) (q (w 0x21aa314c3cf0771 0x6f4623462f858a 0x61c42782d68c8b 0x197620882aa8c9b) (w 0x19be01480271289 0x186233cc0211445 0x2e643d3468d88d6 0x1af63d187a10f36)))) (q (q (q (w 0xa923acccfd17ed 0xf2c4f6465d8cba 0x70c161865c8ed3 0x201603e86f48ee3) (w 0x176a406c84b0025 0x2ec2d548118bf2 0x213e0c98dbc8b57 0x26a236ec1a10db9)) (q (w 0x145c599485b819e 0xf5e24c83d690cb 0x28d2435c327129d 0xc6c1fa487d831e) (w 0x21fe0fe823087eb 0x315a1f1c3e310d5 0xc942ae486b832a 0x227603989129113))) (q (q (w 0x332a453c237148d 0xa92455c5511982 0x6bc32e48af970e 0x23460de8012918f) (w 0x1f12469c37714a5 0x1a02475c7e91772 0x234c37449018112 0x137641f84dc91a7)) (q (w 0x242e60688f907a1 0x2fba489c54d16ed 0xcaa48bc5bf0ae2 0x31442ce88591a26) (w 0x314c19e8341188e 0x93445081c10b7e 0x329449848a18a9a 0xef46e6491f8b32))))))))) (q (q (q (q (q (q (q (q (w 0x20a40e8832d1c26 0x244c009854d17d6 0x244e0448db09053 0x29ac5ae88290b49) (w 0x2d742d248298652 0x115a2d2c32914d6 0x250e001834717a6 0x250c101494d95ba)) (q (w 0x115a4a1c217129a 0x2394004829f0046 0x9340de8b310466 0x100c13589430026) (w 0xc9c55f882910b6 0x89a2d2c5a51646 0x250e31984b91762 0x253638b80e70f01))) (q (q (w 0x79c0448bbf1286 0x2b7447a82e69287 0xb42c08943129f 0x250e535890b0026) (w 0xd1c4a9c10908ad 0x250c16e8add0006 0x16945c7890b005a 0xc9c272882910b6)) (q (w 0x2afc5ae8b230652 0x169620185db0bc6 0x200c38b88f10f01 0x27d43eb48298fb2) (w 0x25a63b989438e12 0x20a431989a98972 0xa4718812e93db 0x40422b801d0046)))) (q (q (q (w 0x19c40e88b8093e7 0x363c43749f583f6 0x23ea4fdc8030f02 0x1a3c4fd4a019ade) (w 0x27ee17582cb19f2 0x27ec461863712cd 0x115c4fa80e105d6 0xb44f983470012)) (q (w 0x259e272885b04aa 0x1b52414c9a91051 0x1b562788b63077a 0x2e3c4b3882912d2) (w 0x13943ae82550652 0x100c2ed842f0bc6 0x2afc42d8b5d0b4a 0x1e724b3cb23064e))) (q (q (w 0x26a63ec87890a7e 0x1c5c4ef882f0f55 0x1b5636a8ab30972 0x8c014800316e9) (w 0xb40818457068e 0x259c13589a90daa 0x2c8c194832709ca 0x178c55f82550eba)) (q (w 0x2d742d284030bb6 0x27a19dc33b0dab 0x14cc5ba808f03c2 0x2e3c00380c70382) (w 0x2c8c016892b0676 0x176c21784e5157e 0xcee36a85a50806 0x9444f685a909e1))))) (q (q (q (q (w 0x2d8c4d282551052 0x1d7455f82551052 0x100c2ed85e309ca 0x391a2d4c33b16ba) (w 0x1440c1482f9726 0x2692028c15502a2 0x259e19d8b5d0eba 0x24433808b18b5)) (q (w 0xc240be49ed9256 0x28660f4879693f7 0x288e38082bd0f29 0x4c27781e91345) (w 0x1b543ae896713da 0xcee2d48e350676 0x31424b3c4b91431 0x219c0e5800903ba))) (q (q (w 0xcec4b380131256 0x1b545ae85a91c6a 0x139455f82551352 0x2cdc3e9433b96ba) (w 0x1c9c63282eb1142 0x250c016892b15b2 0x9543ec87d10ee6 0x176c2f184e50eba)) (q (w 0x9ac36a85a50806 0x16a65ae8abf0676 0x1a3c17581c10ce1 0x2444437468f90b2) (w 0x92439a8c6505d6 0x1a3c3fb88030f02 0x1d74495826b0596 0x169420185db0bc6)))) (q (q (q (w 0x2d7455f833b0daa 0x744629468f8b52 0xb44148b631366 0xcec13585a90d1e) (w 0x9542f185a50daa 0x2d7455f875d0bb6 0x34fc19dc4e50806 0x2ddc0ee82808b4b)) (q (w 0x36bc29942818382 0x2d8c2d4c59d0a9a 0xcec4cf833d0656 0x2e6c195468f8b4a) (w 0x1dea0a4c33b0292 0x1b5623b8ac71182 0x1c9e36a8bc10efd 0x1d763878e0b0e21))) (q (q (w 0x1ccc414c30518c9 0x1c9c00986d50976 0x11442ed85e30eba 0x1b56135899f065a) (w 0x1b5453385a90655 0x1a3c2d2833b0292 0xa040164149915a 0xd720a4c4e50292)) (q (w 0x1394004802d03f6 0x27ac3eb428184de 0xa0438480e7115a 0x95427281490ee6) (w 0x1c6c173414984d6 0xd040e385388503 0xe0c1d541498292 0x16a64d385e08b4b)))))) (q (q (q (q (q (w 0x1d6c4cd41498292 0x29443d987f1132a 0x1b560f487868d1f 0x101413881c50a71) (w 0x1d6e0a485a908a2 0x5640e284210555 0x25a4393875c8843 0x1c9e103835d0026)) (q (w 0xb543c483a50f21 0x1924175889703ce 0x4bc393825d0a9a 0x178c12a854d03c6) (w 0x14e419685330bf2 0x14cc29c844b03c2 0x30400380bb09ca 0x5242108b8f018e))) (q (q (w 0x9763ad85db0b52 0xcac2ce854d1b5d 0x87c39343a594ce 0x14c40168203065a) (w 0x9741d281d70382 0x95419d84e50bf2 0x2e3c00385db0bc6 0x16a40a4875b0842)) (q (w 0x5244568a328293 0x1dca0a4c33b0eb6 0x37fa10fc7cf199a 0x976272821f146e) (w 0xe960358cf514d5 0x97411184b90a69 0x78c0ee821f0112 0x5240098bd903ce)))) (q (q (q (w 0x976513861d09ca 0x1dec3c881eb0e21 0x14c60f587888843 0x349c2d4c7730e12) (w 0x1c9e72c84e50842 0x1d6e6ec8e3301bd 0x218c3c48b950dd1 0x1d760c787d90fa6)) (q (w 0x12e43c3ca850f2d 0x1e42431ca371ba2 0x1d7443188ad907e 0x4bc098875b031e) (w 0x139419d872719ee 0x31440398e59144e 0x7740eb81e318b6 0x14ec30d861d04ba))) (q (q (w 0xe742bb425d944e 0xf2c210439d8752 0x11642d484f30e4f 0x3964272862710d2) (w 0x101442d85e08ebb 0x24ae46184f090c7 0x218c06e81550302 0x1c9c58f8325073a)) (q (w 0x187c16383090b52 0x39645ec81ff0eba 0x13940a4833b0176 0x212c244461f944e) (w 0x2f640f382af1ca2 0x3740c08d568e4f 0x278c13782dd05c2 0x189c22c84450bc2))))) (q (q (q (q (w 0x79c1ce821f0e4e 0xcec05d8bd9163e 0x4c272802d0292 0x2d8a12ec25d0c3e) (w 0x2c7c1ce81811186 0x79c17080dd043e 0x2b7453c802d0026 0x17dc202858b1cb2)) (q (w 0x9745f086071466 0x13940a4833b0176 0x243b8860684bb 0x1c9e2c5861f932e) (w 0x23e40c081990959 0x80c184839d11ea 0x4c05d841f163e 0x1c9c272802d01ba))) (q (q (w 0x79c19d825d1c6a 0x1cc6d144ad97b2 0x1d7626e872781c2 0x12b472c825d0d06) (w 0x250e47a815490c7 0x27ec0ce83a50301 0x2ec27280dd10c6 0xc2471a89430676)) (q (w 0x39a412e84ad1cb2 0x187a12ec25d095a 0x335449543a59c6a 0xac22985e114f2) (w 0x74c048819d077a 0x189c10f83e306de 0xcac4ce8035067e 0x52405d800501ba)))) (q (q (q (w 0x79c00984e5005a 0xcec56e8203074a 0xd612e891f0aae 0x12b6202826f0bc1) (w 0x111410f83e31349 0xd41958a33067e 0x79c1d284ad0012 0x52419d8add0406)) (q (w 0x4c272802d123e 0x386c36a403584ba 0x11441f18309043f 0x4c05d8b8f088a) (w 0x37412e891f0656 0x1394016833b000e 0x1b5219fc0350402 0xe96222845107c6))) (q (q (w 0x28cc30fc99d1559 0xe961848181074a 0x2ec1008053067e 0x1c06e88f50026) (w 0xcac2ac84e5005a 0x97448f833b006a 0x2ec4cc83a4867f 0x1c06e88f50026)) (q (w 0xcac2ac84e5005a 0x15412e891f0676 0xe9601a833f0afe 0x11440448ddf1c79) (w 0xcac2ac8013088a 0xdc412e891f0676 0x217219fc33f0afe 0x2674313845703b2))))))) (q (q (q (q (q (q (w 0xe94084833f1466 0xc003832b0ab2 0xcec272802d006a 0xd612e891f0292) (w 0x1470181791255 0x8cc047806f033a 0xef40d885a903fe 0x38541848bef03a6)) (q (w 0x156445e8aaf0c4e 0x13942fb832b0c0e 0xd4485824d0676 0x26a219fc25d123e) (w 0xb040468255134a 0x27044728009020a 0x242c5988e3509ca 0x93419f81bd0466))) (q (q (w 0x30aa01ac25d006a 0x31741618e5f03a2 0xcfe0e88a1284bb 0x232c1d2c1e11b0d) (w 0x9745198453067e 0xaac32281f084bb 0x22b236ac035036e 0x4c42180891096)) (q (w 0xabc1618c890c8a 0x22471c88ac90c7 0x25b427280131086 0xd412e81af037a) (w 0x77436a492b8676 0x1784519829f0c4e 0x24ac19d844d08a6 0xcfc43182aa853f)))) (q (q (q (w 0x139412e892b053e 0x22b212ec0350676 0xa7e04482eb178a 0x55236ac36f1079) (w 0x20fc3c7483d80ae 0xd3c28a814090c7 0x149640585270a4a 0x16a2405c8d30fa1)) (q (w 0x1c04748d389e6 0x259e06e892b800a 0x25b606e80c11c65 0x26663b986cb0e11) (w 0x1b2e38886cb0ef5 0x3154097816d00d9 0x1b60018bef0daa 0xe0c03682290055))) (q (q (w 0x276a036c1db0006 0x2a4c0b6c16f02be 0x76c097806d0262 0x1114229845103b2) (w 0x2ec5f08a3303ba 0xd42cf802d0676 0x21a2036c4e507da 0x1b603681dd03b2)) (q (w 0xe0e3e88c9500c5 0xfb65018be50ddd 0x79c1c18d8517fa 0x1b4119822f00e6) (w 0x1b6272802d006a 0x167e6278a550ded 0x37441268e1516a9 0x167c51683bd079a))))) (q (q (q (q (w 0x18b430a43ed87da 0x18c1f88885152e 0x14ec0f38a330fae 0x934465822f18ba) (w 0x1b41f687d90fa2 0xb412e80350676 0x234447406d89ca 0x85c1258233045e)) (q (w 0x314404680088b3f 0xb4316c24b0466 0x1b6256806d09ca 0xfc43888c5d1465) (w 0x1c3c1bb895f17aa 0x1b56670823710be 0xa6413cc2791ae1 0x22436a488f8536))) (q (q (w 0x1b545e0870c8dab 0x94462e46d59cde 0x2f541f8877b1466 0x1e04044837712be) (w 0x18b400986d50ef2 0x97403684ad0676 0x1e02316c149006a 0x392c38b49a79be6)) (q (w 0x13c46e889a7145a 0x1b5400983ed1b0a 0x52419d862d134e 0xfb6036825d006a) (w 0x2efc374859f0025 0x1dcc38480e70242 0x974272806d07da 0x2e14445406d895a)))) (q (q (q (w 0x171c3ce8be3110a 0x1dcc3a087cd035e 0x74c46587d309ca 0x13943ec81d703a2) (w 0xacc0a043ed8596 0x12d432a8331056a 0x23041e5893f17f6 0x1d3c3f287810f56)) (q (w 0x280c25c87ef0f76 0x103c352459f946e 0x257c25783530172 0x24fc25c89cf145a) (w 0x1fc43fe87df06ee 0x75c0e888cb0b3e 0xfb40d782cb0b8e 0xd40a4843300da))) (q (q (w 0x69c3d5406d84ba 0x1e5c3c087f71726 0x29343dd874f0fca 0x1ff40a28dce8173) (w 0x2e605c87910fe2 0x1e243e988e7166d 0x139405c87d90fa2 0x4c0448ba08173)) (q (w 0x2e462e8237049a 0x1b42fb85e30c0e 0x52419d803504ba 0x192c04383b6806b) (w 0x26f42c3888709d6 0x20409f8783056a 0x1e143c5876b0f2a 0x12dc2588d7b028a)))))) (q (q (q (q (q (w 0x1b61bb8a97096a 0x8c42fa828d1255 0x24644874081849a 0x23c43ca40b99aa2) (w 0x4c05c87010ed6 0x1c1038081005a 0xfc42f08b8f04aa 0x26f46d6406d80da)) (q (w 0x12d425b8379103a 0x1f743d989950962 0x20205cc1450e8e 0x2e3c103c007040e) (w 0x1c3c01680b907e2 0x1de43c787f511e2 0x1b605d84e500da 0x81c5c783f10961))) (q (q (w 0x4c5d88cbe8173 0x1e240a283770172 0xcec272806d0fa2 0x52401a85f70bf2) (w 0x202c04485ac80db 0xef4009802d0362 0x16b440540b98b82 0xf8c2e18089077a)) (q (w 0xcac22284510ab2 0x4c016863d0bb6 0xcec32280b90b3a 0x3722103c03509ca) (w 0x87a12ec32b0362 0x974272802d0176 0x25b405c859d040e 0xcec322802d0026)))) (q (q (q (w 0x2e603684e5006a 0x210c26e8b1b18b1 0x4c0ce808912da 0xcfc12682510206) (w 0x139401a833b0176 0x1b603680b9046e 0x1b42fc89550b91 0x1b601a833b0176)) (q (w 0x114c215833f040d 0x176c2fb8647088a 0xcec05d806d0bc6 0x164416a406d806a) (w 0x210c1888bc51446 0xcfc322802d0026 0x191c12a845305d6 0xd405d85dd0bb6))) (q (q (w 0x1c4205cc4e500da 0x210c5e287fb1496 0x87e1898e2a840f 0x191411b833f01c2) (w 0x1592103c2070026 0x210c489830d03d2 0xa3619f86450026 0x92c0ce8c590d05)) (q (w 0x3845df80130c8a 0x178c10382eb051a 0xd40a480bb0172 0x39ac4b684e500da) (w 0x111468b40b98676 0xd405c8811033b 0x1e3c1a687908173 0x206430a42078f12))))) (q (q (q (q (w 0x7ac38a428d8c2e 0x16a4210828d0efe 0x178c1a6cb690aca 0xd42fb85f90292) (w 0xfb605c806d09ca 0x1f4c3eb88151471 0x1a940568b8e881f 0xe442c98a5107e2)) (q (w 0x266c2da85190422 0x2b62e38a370796 0x844056831b0d1d 0x10ae1e585b51336) (w 0xee43f68d6f0a49 0xe44215834f137a 0x10541e5899b0b6a 0x5021c8ca371182))) (q (q (w 0xd5c215c7b9127e 0x1daa292c5170c22 0x105429241cd839a 0x149651b88c10722) (w 0x1dec3d282b50ff5 0x14960e685250b23 0x1ed43d28241034d 0x15943bd87df0e92)) (q (w 0x167e0a281a68b27 0x1ec43a287770f42 0xd5c2158517193e 0x15942a283910a2e) (w 0x164c51b88c1082a 0x44c20785250a8a 0x178c315843307da 0x2e42fb85f90292)))) (q (q (q (w 0x1b603684e5006a 0x24fc41f89ff1039 0x1f6c3d887450eee 0xe2a05ccc9f137a) (w 0x1ea418a82438486 0x1dfc3a687b90fc6 0x20fc04380830172 0x159446084f1082a)) (q (w 0x37d44ff40b98796 0x207430b847308da 0x1ed43fd8241107e 0x1e443bd87df0e92) (w 0x11b405640b98172 0x1e84460853d08e6 0x11b43b440ad8f32 0x1dbc3ba88c108e6))) (q (q (w 0x73405682b50eee 0x90c1bd40ad8b22 0x1ea441f80870106 0x1dfc3a687b90fc6) (w 0x2e40e68591015a 0x17dc2f1855f0c56 0x52403680350866 0x178c0a484e5081e)) (q (w 0x247c2b040ad8bee 0x207439380128173 0x1e24121c1e9107e 0x288c4d188fc8717) (w 0xe4612187910f06 0xfb63f488171181 0xfb2215c2bd1319 0x4a1c8c38b0722)))))))) (q (q (q (q (q (q (w 0x1c9c41f43ed9b46 0x1e540f48013103e 0x139405c8e6b0722 0x1b405c8149015a) (w 0x6742be40ad806a 0xd403680ad1022 0x2044222893a80db 0x1c0a056c0350bf2)) (q (w 0x676188876d13ae 0x954485802d16d2 0xbac05689970bba 0xd403680bb0c8e) (w 0x21454b439189ca 0x2da464283110f46 0xdc0cd447389ca 0xb45f7812f025a))) (q (q (w 0xb7406f839108e6 0x265c32382eb060a 0xcec05d84e50bba 0x2b403684ad006a) (w 0x2c521c8c45307e2 0xba40a7805719e2 0x4ac046819a88e7 0x240df80330056)) (q (w 0xcec3ad847303f6 0x1144229806d095a 0x139401683910bae 0x4d45e4802a8a4b) (w 0x319417281bf0066 0x114c01a8525060a 0x1b4272802d08a2 0x1c0a292c3910bae)))) (q (q (q (w 0x32143b687a911e2 0xb9417585458622 0x2da423981fb029e 0x15f61888e508acb) (w 0x388a2c9cb6905d6 0x15e417481350622 0xbac31e859303ce 0x2da42b2801310a6)) (q (w 0x1b4256803509ca 0x15960a480ad0bc6 0x1ea4381898d0f49 0x1b2a2c9c79d0f42) (w 0x16b65b485931096 0x1b2c14689d10fe9 0x16b4009890b1332 0xf8c70d428d96d2))) (q (q (w 0xa342d6c59d0656 0xc1417281350c92 0x1394292896d0aca 0xd40a4833b0176) (w 0x11441f880ad00da 0x37e41c885d70bc6 0x1b422983910bae 0x6c41ad83e8851b)) (q (w 0xe462df85c30b3a 0x1146718802d0591 0xb741648bef0059 0x8044a745258c92) (w 0xc1a383250b42 0x216401184508acb 0xcec27283910aca 0x256c2f080ad0292))))) (q (q (q (q (w 0x176c01a863d00da 0x256c08082c888a3 0x114422b80ad00da 0x172603684ad0012) (w 0xc338802d0211 0x18f422884570b92 0x7640e981e10a4a 0x12b401a80bb09ca)) (q (w 0x256c2ed85e1015a 0x2f2228c06d051a 0xc1412581db0336 0x1726016867118a2) (w 0x175e2f0885900d9 0x8c405e808b0335 0x27d40e881d5060a 0x4042eb81fb0b92))) (q (q (w 0xd419d84e5005a 0x406228806d051a 0x9540cec2eb0339 0x16b444485a08b93) (w 0x16b610282e71902 0x212c3bd89d70e21 0x19242d680b90b26 0x7945b480130b92)) (q (w 0xd405d84e50466 0x52405685e104aa 0xcec4b6845508a2 0x6c00f80250006) (w 0xa344ad81010212 0x164a2d6c06d095a 0x139405c85dd862a 0x2da401a82370292)))) (q (q (q (w 0x2af42ee45f7815a 0x2da42fb86ab06de 0x524056833b09ca 0x2ec01a8649046e) (w 0x404084801b08aa 0x77403684ad12b6 0x172200dc28d0b5a 0x256c2f0801b16d2)) (q (w 0x404056806d051a 0x342411b85dc8037 0x19242b288590046 0x15641c8410196d2) (w 0x4262ce824d0656 0x1512080c6490202 0x139408082eb16d2 0x178c2f080350176))) (q (q (w 0x2b4036895b0bb6 0xa3400d84570292 0x247437f41018676 0x235c3bf45458e1a) (w 0x25a45b4854513ae 0x139408085458026 0x176c2f185e104aa 0x524056806d12b6)) (q (w 0x23ec3fd4101851a 0x36142d9877b0f4a 0x8cc11b824b081e 0x159442c80290046) (w 0x2ec32485810212 0xb40a4895b0bc6 0x6c22b84e50202 0x2b414685e10bb6)))))) (q (w 0xa619d803500da 0x1d6c1b089f3068d 0x4040168029060a 0x176c228801b08ae) (w 0x52419d84e5051a 0xdc06d006a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(6,2028458857761755621914343507148810),(9,1425454),(11,30225580753343826241011726),(13,133605831147735),(22,15033811097),(23,14362787926),(26,138554774405335),(35,596757829619418945139095503023),(40,66497856892333821424468114),(47,1171478),(49,7248633898),(54,133605831139514),(63,1080963975791575094),(64,1085484070174277779),(66,85768417288256),(72,11678122127),(73,117659959230615),(77,1139543212648104124),(79,65288783350142316842197135),(86,136905506963671),(87,563016481593196636),(92,139104396075234),(93,16309264599),(94,65289816507427531120648328),(102,133605830647955),(117,9298280541963551178928),(124,118477903405421912725274630),(130,7932924208295196278922),(131,1080966727188471920),(134,1089999758523105306),(135,8929066404873044705419),(142,1094498417932353582),(144,180241),(145,8117544776917985763467),(155,1094443435437817915),(157,100617059385494),(158,14351864159359312551942),(160,2434136767347830231678982132613144),(163,842273747377455120),(164,133606166773975),(168,12483526811),(169,102264245534735),(172,15503999161),(176,8929278074049624719386),(177,100609676402705),(178,72544183090852945235066894),(179,8486047271590289784896),(180,72845344589573134576918664),(181,15704358979),(182,73449143412090745748889734),(184,4612194984015662948399),(186,9187451414198067822728),(188,56825417187140972361957516),(206,851280395332157490),(211,264949393987824728702504419354),(214,1805998429646979106),(216,132505379938449),(219,1094477526137757862),(220,1324114368627269655),(221,1324114369164140550),(230,1116994974383554617),(244,483375),(245,3959873561),(247,15053052125886106181698),(248,1425559),(249,481918149437112331),(250,10994520702001000833034),(251,62126769537041),(252,2028458864109022075338154135601158),(259,8855491120851174506510),(266,12415672380),(269,68723839295535),(270,1080992568462934112),(271,102258608308246),(278,1089971173032910862),(287,9150548933144977547322),(288,131953878499355),(289,1499195),(292,7181443101),(299,14362820694),(302,1085484072120483985),(305,11289668611578937106450),(306,65289410557456870878118033),(307,1094492919501873287),(316,282270278373169389826809610246),(320,103366643761166),(321,139104396075216),(322,8854982152514053546006),(327,62126769430570),(334,1135044007845879987),(335,1080967826900525103),(336,517946396431958042),(340,277328793864097632646026510352),(351,74957828291419568188260376),(358,7969817686545534189704),(360,14942254549158483615750),(361,34760307077106081101725702),(378,112434676557185976996888658),(379,133599051866141),(380,15905677354),(382,11476492386),(385,307039355139028688265558638620),(391,9150404799259365310512),(401,7969898764532966408340),(409,127005942538390),(413,133605831139541),(415,12282372246),(422,614090803521236676590169161844),(428,131951865233430),(430,127008761045162),(437,977391632407462054),(442,508942495175229478),(445,30225580753349874091950114),(446,517967838250942491),(447,1062978718434410635),(449,9298240005718076555306),(451,837753097467387918),(452,73449143452635238231269527),(453,123157786058848),(454,1393954484703870320468655432288516498214256674),(456,76473450466227096385020080),(457,5838684185),(460,14832722058),(461,129207784546474),(462,129207784546445),(463,12416499727),(466,15637864598),(467,96768432914478),(470,9187573050975391776947),(471,1080963976328511535),(488,129205167054990),(489,1090000314990715025),(490,35737819299865),(491,9335142501614574313625),(494,3689646088054666289186),(497,8892303533211192443025),(502,100615381434414),(503,123159598211216),(506,2332724718724998253256490438705158),(507,1099011914909532372),(510,1094478076094898315),(512,6241755206),(516,1121529362283692178),(520,102816619585687),(521,7584178193),(526,14564352151),(527,1135039063265132753),(528,1080966177365360752),(530,109413756493959),(532,8302025739450220544153),(533,4464621029226963279897),(534,83568722706479),(539,53332488675354),(540,9335137998014946902220),(548,13624279181),(551,8634112177563386011744),(557,3959808022),(560,4612194984014522097711),(561,1053944577050624047),(562,6510272537),(569,6899884020519721468050),(573,1237051),(574,9335151511563212128460),(577,1116992773347090492),(580,8855473083357954695210),(585,136903761952921),(589,1121523314298642585),(590,9150634522432981614804),(598,1094498968694907027),(607,1139531659856060472),(610,63228831522838),(611,963833548081987606),(612,1089988763473936406),(613,129206643695786),(614,1089997559567147030),(620,73148498552777674259300374),(621,136905506881749),(622,12483526670),(623,8892389117548709028049),(624,11745239175),(625,133603213631638),(630,563016481593196641),(643,194620672491619),(644,194621209362531),(645,194621209395299),(658,5132063719318246655377882503102643),(662,8597223194669492920498),(663,581901642305997168734142685359),(664,1008908577555275801),(666,1135039055814598703),(671,68723839295538),(672,9187564045425740357849),(673,20771641892937597656637687405249724450),(674,614087780985137553349284888626),(675,1621361844068098120),(682,76473708765686172778922184),(688,1139543212648317132),(692,131956428898385),(702,8486321962027682488362),(706,153825742750172195952898288657786420150278),(707,9335043359741414219832),(709,9298240006267967332491),(712,1117024661197946937),(713,74962256289213459215155256),(714,6752183933048570896398),(719,32342455320779385827942434),(721,9298244509318174605513),(722,71335257424395898367082634),(724,1008908583327432800),(725,134156727894237),(747,8966135551550221795462),(757,460559638259927847398076268600),(758,76171182036743006830395448),(759,9003105598140916875410),(760,1094501715594903735),(761,297140974714950986839901093940),(762,128104917229738),(773,138550948364302),(783,1121523864994152631),(788,62127104729102),(791,1121523865665069209),(792,68727060889677),(802,1053944579668443311),(805,14351864145614343323654),(806,828762940777127962),(807,14499438098204019736582),(808,14647012050793696149510),(809,1747451634491162658),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226665943074),(814,102816686727334),(816,2269453),(817,10220333918252827754502),(818,8966176092743229956249),(819,1237006),(820,126454307012655),(821,14499591248083033849922),(822,3187043),(823,1094484123408851079),(825,3186983),(827,9335043359741414219801),(828,1094477526070321287),(829,62129386823697),(832,1053968771003842574),(833,12483526678),(835,34458075451054643992690706),(838,544992735355404313),(840,12685090881),(841,623995835472481667524687380634),(842,3187015),(843,139104933011672),(844,132502963167313),(845,14942313105852063088706),(846,15052993570294320398402),(847,3285347),(848,1094504467595583690),(849,828762948696744074),(851,123314123386405014953541657),(852,1040432681274704047),(853,130307833077937),(854,3285353),(855,1090000867430719627),(860,8523350641186648252554),(861,122408203798455938494070850),(862,8929278100446426693682),(864,123616834470152191827386402),(865,1094498968627724434),(866,274750367286599718),(867,136905372663961),(868,122407429021691294629068866),(870,127006881923177),(872,47834259341382),(873,58830785011792),(878,32040223802814887383883786),(894,75264192524140601371189414),(909,1269774),(923,1121528813937426640),(937,1085496716571312273),(940,1085491219483164848),(941,74055672586947587306913941),(942,837770147750182935),(944,139104395993293),(947,8929061901822569136274),(952,136901748514951),(963,138550948364305),(1026,136349106503695),(1027,131951059410991),(1028,62128917135430),(1030,95665095450680),(1031,109408387129442),(1033,35737282363409),(1035,9150621011629736509529),(1037,9150666047626010296409),(1038,483350),(1040,103366643605651),(1041,6899883972134162595865),(1042,62126769504273),(1043,9150593986187708997784),(1044,9335146978822566682758),(1045,119311441690777),(1046,544999334170386520),(1047,1135035761441079388),(1048,247613398103517356856889933858),(1049,102816619348115),(1050,12282380438),(1051,100615380738099),(1052,119311240405195),(1053,544997684231667760),(1054,102264984453263),(1055,483342),(1056,1058448728514674830),(1057,123157583757359),(1058,828762948495417479),(1059,76473524293741835720483018),(1060,1094478076094898346),(1061,62126769504303),(1062,1080949679992873053),(1063,8301958157414907936913),(1064,12415672368),(1065,846779546229506194),(1066,4464621021529241034800),(1067,1040432681273663534),(1068,1094477525801844870),(1069,8486475169636828995731),(1070,8892375605098747134086),(1071,3691192334),(1072,68723839295544),(1073,128655343566862),(1074,33853797224871843798024226),(1075,1044962122311065775),(1076,1121523864993988761),(1077,76473745672679621185970321),(1078,1040432126820360252),(1079,851266649557827642),(1080,117661167575191),(1081,824246703007891591),(1082,102814874558598),(1083,56631426211878),(1084,139103322218696),(1085,76473708765677925569274056),(1086,4462667441652123926058495919726737),(1087,1058448728581857422),(1088,1040432131183337622),(1089,1121530462063755417),(1090,1117015865104793657),(1091,14315123807345938333762),(1093,136903694680231),(1094,103366643826827),(1095,2312358120432929795938135138451462),(1096,1058448728581857446),(1097,1062978718233223343),(1098,963874231690117167),(1099,1094504467595583658),(1100,1094503917571162290),(1101,1139547611231748312),(1102,96218408689679),(1103,1139543210634641553),(1104,8966203115991402733743),(1105,1044962120432017583),(1106,1040432130981970062),(1107,96218407903247),(1108,1134992872366907451),(1109,1139547611231740102),(1110,131953878499342),(1111,6789226075716680278030),(1112,5838954551),(1113,544997684231585830),(1114,9150404801458388541468),(1115,842269899086766219),(1116,132505111232679),(1117,842274297670213779),(1118,132505715417264),(1119,1139547610426065079),(1120,7584096344),(1121,138553498763357),(1122,138554573168849),(1123,102816686727207),(1124,6494024117452704669832),(1125,1135039612953886896),(1126,1135039612953501872),(1127,8929287095548503801968),(1128,12282290222),(1129,8264979114618329432144),(1130,1139543209359646895),(1132,55616491363022193669849224),(1133,1053908840372183095),(1134,563016481592983602),(1135,12684107832),(1136,136349642858551),(1137,9150639005139001606187),(1138,828762948562706598),(1140,1035930174715650106),(1141,8855473100950141009934),(1142,563016481593065532),(1143,1094477525197996179),(1145,463924642386993199),(1146,129207784136843),(1147,14757656497436332810258),(1148,129207784038539),(1149,66524816007216),(1150,544997684231733304),(1151,1139543212648317098),(1152,1053968771003842607),(1153,139102985822269),(1154,1139544862318485724),(1155,517967838720778295),(1156,136355885498585),(1157,129207784399023),(1158,517946946456313882),(1160,66524816048183),(1162,517972787932512298),(1163,72846451646455971801596079),(1165,63228495978546),(1168,116010826260627),(1169,905332938857906342),(1170,116560246276245),(1171,1080959577744744497),(1172,1080943079768596527),(1173,9866182799),(1174,83568722632727),(1175,563012083009585200),(1176,16175169744),(1177,136904298930380),(1178,6752183927553227538483),(1179,9298280542513307254996),(1180,623996742129952878801927929912),(1181,16712106200),(1182,62128917159984),(1183,794701),(1184,132506252378321),(1185,1058470169729523858),(1186,1094477526070509718),(1187,1094477526070542490),(1188,222108463186019),(1189,9335169527061703000269),(1190,1135007171857055767),(1191,1058470169864003754),(1192,119311374540934),(1193,534855084482612888824553029766),(1194,136905573982409),(1195,1089973376687415471),(1196,118209782145162),(1197,1094498968359362743),(1198,563016481593032760),(1200,30226244881179669325561862),(1201,134698295296056),(1202,127007620407462),(1203,954846693886656655),(1205,5838954521),(1207,132505110683753),(1208,1080990361923018823),(1209,563012083009732682),(1210,1121528813870252208),(1211,1116992773347090480),(1212,247614305056154502556540813318),(1213,56630755123222),(1214,1085494517279621265),(1215,1094478076094898330),(1216,123709622419609),(1217,63227757641747),(1218,7181402141),(1219,1094503917571088582),(1220,7181451306),(1221,213009),(1223,68725986902042),(1224,131953878499375),(1225,385050),(1226,6174687291),(1227,1099011914909311159),(1229,62129655578721),(1230,136903762043084),(1231,15503999174),(1232,133606435250374),(1233,9150422813660022513722),(1234,1135043455740936289),(1235,1135007171319963702),(1236,1135030263882711090),(1237,136905506873557),(1238,48384350666807),(1239,9298226493270062104711),(1240,1237021),(1242,5838921754),(1243,132506655146167),(1244,63228831531095),(1245,517967839056322615),(1246,8120967241),(1247,136904701575321),(1249,16175169617),(1250,14831853656),(1251,544997684231815238),(1252,9335169527061636006076),(1253,12282175623),(1254,63227824889878),(1255,8389402712),(1257,1269782),(1258,279804675123404145043559301126),(1260,63227824889926),(1262,1044962122311344342),(1263,9298275989428407902297),(1264,72539681625894416395173932),(1266,9335174031760439386296),(1267,5838921742),(1268,9335169527061367455961),(1271,117657945956491),(1272,114906549289064),(1274,103366643802251),(1275,247613398103517356855681761295),(1276,47832514355250),(1277,76170444040871572367687828),(1278,9298280542513307295960),(1280,544971292731039759),(1282,136904768684199),(1283,130299712045153),(1284,3689745179342975287321),(1285,1080959577744744508),(1286,56630755123282),(1287,1135044011537268920),(1288,563013732679901276),(1290,136904701657304),(1291,127008761127095),(1292,138550948364335),(1293,8966176093294126874824),(1294,1044962122311319752),(1295,1040455773099458665),(1296,4027015210),(1297,9150422813657874776121),(1298,1139547611231781084),(1300,562985691508981786),(1302,8389402704),(1303,102264782454839),(1304,36558171682005433899783182154179158156),(1305,9298276039463033012434),(1307,7584096348),(1310,127008761258150),(1311,544757696257672149703024853132),(1312,6973711533054597242934),(1313,8302025739450220486801),(1314,6936818045462168944774),(1316,14563549281),(1317,66524816048153),(1319,2028448957264014187361744988528646),(1320,7181320251),(1324,101167352135857),(1328,797233348828725264),(1329,9298280542513911234761),(1330,94011465785358),(1332,1121528814205984976),(1333,129758144512204),(1335,1139544312227045589),(1336,35738087784477),(1337,108807788399861599707005000),(1338,1116992773347090489),(1339,136901480038550),(1340,851278747542053002),(1341,128101225758808),(1342,1040455772025577647),(1343,8634116660276386717862),(1344,68723839295536),(1345,119302850658359),(1346,483345),(1347,1058448728716075162),(1348,237585),(1349,8966176069101917806726),(1350,35737819283481),(1351,101167352135815),(1352,8929066404872709161106),(1353,116560246309013),(1354,960679253106959632739512737826),(1355,7181402194),(1356,11812519951),(1357,1094503917571096746),(1358,571964872399149121081144975408),(1359,66524815949849),(1360,2454431560583041301546289728946210),(1361,117661972979895),(1362,1044959372725772352),(1363,8633918497494601515146),(1364,101167352119471),(1365,7969822202790015082646),(1366,136904768684215),(1368,13355319343),(1370,116004383023126),(1371,136904768684185),(1372,68727597441077),(1373,5838921757),(1375,133605831123122),(1376,563016481593114706),(1377,103912170848283),(1378,68725651284021),(1380,66497229585940075653529739),(1381,15089828501748159987722),(1382,15089999657227778498594),(1383,309521584144435491191459954722),(1384,15503999047),(1385,9298276039462093471922),(1386,63227757674522),(1387,2028456387322249135360833805762570),(1388,8389484573),(1390,129207784259722),(1391,5838675985),(1392,117269494144196338226946082),(1393,1053945679448522926),(1394,32040297801453765893636102),(1395,128654538793103),(1396,11878801464),(1398,8965919329282165276698),(1399,15089733908562725429258),(1400,3689745179342975287318),(1401,12027736550504988753992),(1402,1134990677303287855),(1403,972878135564640406),(1404,5838708761),(1405,8892267492866079768721),(1406,1823994135250690054),(1407,123709890822301),(1408,8389279773),(1409,98414076256338),(1410,63228093325338),(1411,66526292623385),(1412,35738087759897),(1413,563012083009781840),(1414,122105197422654854925770786),(1415,138548935098415),(1416,554652753943625920310517301384),(1417,237582),(1418,792729753094414482),(1419,136905574064337),(1420,1237018),(1421,12684107824),(1422,1139544860908806301),(1423,1135039063265132748),(1424,1139541013624946888),(1425,133605831155925),(1426,563013182588420181),(1427,76171477315286115515269330),(1428,1139544860907806776),(1429,247614305093043486554576797702),(1430,30226355602178159979806738),(1431,30226355602178159979806747),(1432,132503433502859),(1434,101167352135706),(1435,563013732679901244),(1437,1089974476467519658),(1438,309519165997517732023196090402),(1439,30226355602178159979806743),(1440,103366642786331),(1441,93469629595694),(1442,66498742345056558871937164),(1443,9335169527061367455956),(1444,1139540462862295197),(1445,48384350699527),(1446,129758144512221),(1447,9150233614644098236432),(1448,846779546028187787),(1449,110016824881923523581935690),(1451,270248416523952154),(1452,1116971876116463632),(1453,1135044011537080521),(1455,1040428282691068039),(1456,139103053611165),(1457,1117024659184558172),(1458,117659959230478),(1460,136351656902713),(1462,16711876725),(1463,1139543212648169648),(1464,1058449279075868826),(1465,1094503917571219669),(1466,8633913992245169733770),(1467,127558852821167),(1468,1094478076094660755),(1469,8117414157133615882380),(1470,76171292834334579537576138),(1471,127005405601962),(1472,846779546095444138),(1473,544755278406032920444406988938),(1476,1135044011537137876),(1477,76473450479737892850974864),(1479,8966135548799832473746),(1480,1035945567408619534),(1481,138550948364315),(1483,1040432681274695830),(1484,517972787932618802),(1486,8670987639222433071242),(1487,963856092365185052),(1489,522480784532529207),(1491,14351864157160289263626),(1492,1089973376754573487),(1494,508942495175229454),(1498,1089950282312065105),(1499,1008906382290452494),(1500,56630687957006),(1501,569517102982069618609310728327),(1502,62129386684433),(1503,385046),(1504,3691372569),(1505,1008906382290452527),(1506,62126769537071),(1509,5838921775),(1510,1425434),(1511,1425563),(1512,1425430),(1513,1237039),(1515,56630687907854),(1517,163425616307353245215308726278),(1518,9298212957725321977899),(1519,824256600088977543),(1520,1135043461848514738),(1522,6510313489),(1523,1040455773099180166),(1524,126458199072832),(1525,1094503917638443174),(1526,1058448728513847352),(1527,12416573610),(1528,1094477526070583435),(1529,1139544862251368636),(1530,9150593952648576835612),(1531,1085495068646342832),(1532,1139543212648366256),(1533,7181303878),(1534,7181303822),(1535,13355270158),(1536,968374537145409671),(1537,1094477526070403222),(1538,1139543212715114672),(1539,53198639723788536736989320),(1540,30226355597674560419545094),(1541,76171219011303095710113958),(1542,1058470169796796554),(1543,123709286932626),(1544,96768768483463),(1545,123709286916241),(1546,96768768532615),(1547,1116992773616238712),(1549,96768768688143),(1550,136905573728423),(1551,1135044011536875687),(1552,128655344214191),(1553,544997684567400496),(1554,134705611301043),(1556,73450877460084016599351430),(1557,977399328988913830),(1558,7181402138),(1559,1121529363357696153),(1561,1094503917571219657),(1562,136904701657263),(1563,1040455773099253926),(1564,963886882651439303),(1565,544999332425162777),(1567,1089956881395236911),(1568,9150548930945954291766),(1571,1053944579198673062),(1572,94012271190042),(1573,131955691233424),(1574,1094443435437858875),(1575,138554169589835),(1576,96768768655499),(1577,1135039612953878704),(1578,7969961814928219381895),(1580,76472675504782428916056208),(1581,15637799054),(1582,1135044011470176432),(1583,508966136890007569),(1584,128658095595687),(1585,6936818041062713122950),(1586,8965964399368870273158),(1587,57181517570086),(1588,96768767614991),(1589,14027415690),(1590,1135033558256771143),(1591,63227757641750),(1592,62128917102606),(1593,9298276032309361516649),(1594,1062978719843827886),(1595,6510280721),(1596,9150639029324163661929),(1597,9298122849998177460310),(1598,9298249001915302977622),(1599,1058449279075877039),(1601,130302598029450),(1603,8892389116999019921579),(1604,9298276039463032807607),(1605,76171477315285562806436023),(1606,63779392733271),(1607,1094477526137757873),(1608,138554908754131),(1609,1089950282312196177),(1611,30225396254380090710122506),(1612,9150404784419448447030),(1613,9150675031733708955702),(1614,63227824889881),(1615,544999334170386488),(1616,123615100178949695544115210),(1617,1085463727195668523),(1618,129758144512209),(1619,1094477526137757831),(1620,132506990354608),(1622,544998782669103126),(1623,8634121186418619629703),(1624,101167351849095),(1625,136903225057464),(1626,136901480022191),(1627,1044962122311319761),(1630,1040432681274720431),(1633,1121528813870309527),(1635,100617059246230),(1637,1139547611231748280),(1639,117659959230487),(1640,127005875183763),(1641,8929233021562958790748),(1642,66498447197151379519078544),(1644,102265050841115),(1645,963872585039691799),(1646,8302007725051442626717),(1647,1053942373731975182),(1651,127008761110705),(1652,4966629423),(1653,56630687907887),(1654,47832514355238),(1655,16616688737389692021116073640659664902),(1656,97318524502158),(1657,35738154885145),(1658,138554573168781),(1659,118207768879242),(1661,5111721881337825933207185560600721),(1663,123157785346062),(1665,73450582433783175621877915),(1666,936836693155233932),(1667,1099011913835569335),(1669,11207565354),(1672,73449143430113391803678865),(1673,1139544310817661106),(1674,788165672944754714),(1675,1139547609419432119),(1676,1040432681274515591),(1677,837770698042949747),(1679,391858802280054798),(1681,1058442681200550027),(1682,1040455773099180175),(1684,824255500577259655),(1685,247607957310049708431095586822),(1687,252231818991026191),(1688,1121530462734844057),(1690,1121529913650503855),(1692,1139543212648358064),(1693,136905372663992),(1696,828762948562706567),(1701,4381530368342877992108297727049862),(1702,1135009922381217946),(1703,53331280142350),(1705,96768768655382),(1706,508963388580306958),(1709,14361845782),(1710,8121000024),(1711,1269807),(1712,68727195131991),(1713,8523413693229625106566),(1714,63779392643122),(1715,8634040080387332194393),(1716,1121524412534620214),(1717,1058448729051627695),(1718,3154329622),(1719,3288653839),(1720,282270278373146871828672757766),(1722,842273747645841542),(1723,757657087291571744494617780242),(1726,9298217461878128607386),(1727,391858252591349782),(1728,1269911),(1729,85771570864144),(1732,68727194968093),(1733,132506654728362),(1734,1425423),(1736,544983388030165042),(1737,1085496718316232879),(1738,1121528813870317752),(1740,117659959410840),(1741,3154460710),(1742,11677655065),(1743,5838856217),(1744,100617059180686),(1745,100617059221646),(1746,100066027552782),(1747,9335174031210079502548),(1748,9187451410349575798929),(1749,1139543211641512124),(1752,6752183906659150979086),(1753,123157785346095),(1754,9335119933581074186256),(1755,16617114680374698255545491563479261207),(1756,62870636662092568835793031),(1757,53331682877454),(1759,53332220239894),(1760,12483526703),(1761,1080963973643952175),(1762,9150404794861318774800),(1763,9150404794861318799407),(1765,138544975315008),(1766,5369282607),(1770,131951865233455),(1771,12483674268),(1773,10469507086),(1774,10469507119),(1777,9298239962829606625341),(1778,101167352037423),(1779,131951865233435),(1781,101167352135855),(1786,6510190618),(1787,132503433502890),(1789,10470252679),(1792,65287897906419076631494682),(1793,12483518599),(1794,102266795638811),(1796,563012083009724476),(1798,5838684179),(1799,66528037576729),(1800,136905372655769),(1801,132506654998704),(1803,12416499734),(1804,127005875183766),(1806,55616380669045303061651592),(1810,1237135),(1811,824194469963718682),(1814,63229100089386),(1815,1515542),(1816,101716570980494),(1819,128108541304966),(1821,96218677297201),(1825,534854175943384603354314457224),(1826,117661167575183),(1828,1035927974148702255),(1832,1035927974148694058),(1833,131951059394602),(1834,8633859946850014077069),(1835,73448995856160250357997706),(1836,9298240006267967332527),(1839,136905372663991),(1840,68727060914274),(1842,9150404799259298119702),(1843,1085463728604979342),(1845,14429905049),(1846,65289927079803932852248712),(1850,8965964399369407144070),(1851,131953073455146),(1854,136904701427887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c40ea808b1621 0x92c5884029845e 0x6fc2eb410183b6 0x1134080822f0052) (w 0xb7419d83050eb6 0x256c2ed863d0a4a 0x2b400d84450bc2 0x139405d803500da)) (q (w 0x16f418885928053 0x12844138b6906d2 0xa4016410189ca 0x1394175863d0202) (w 0x2b401a81490676 0x1114036895b0bb6 0x27d40a740298036 0x42622285d68203))) (q (q (w 0x185c3eb88c10ff5 0x16740cd8129055e 0x6fc015882b011a 0x116427281090066) (w 0x2b42f1844b089a 0x1d6c05d80350c92 0xb9c0fd833b0bb6 0x12b400d84450202)) (q (w 0xa02080c06d0052 0x6020a7c0730452 0x2e040f282e1024e 0x16741d4855d029e) (w 0xcc0df802b1056 0x122c0808b510212 0x112c22680ad0292 0x192400d84450bc2)))) (q (q (q (w 0x1b405d80350052 0x168412688bc8203 0x242c08084a1064a 0x2b4036833b09ca) (w 0xd401486490036 0xb42a240298176 0x256c12a85e30052 0x6c22285e10bb6)) (q (w 0x2b4036814909ca 0xa658c84568037 0xd6222848115a5 0x1b641f83870ed5) (w 0x1b2056c3770acd 0xbcc67941018112 0x40608080128213 0x22443181711159))) (q (q (w 0x256472b82ac8293 0xd1a0a7c1bd1b42 0xdac25041719246 0x1394164817108ae) (w 0x35c38d80d082e3 0x8cc03984e102e2 0x17542fe86670496 0x19245128643060e)) (q (w 0x8cc0fe857100e6 0x53c28680bb045e 0x6c2708009080a 0x38720b8c24b1a46) (w 0x8a626e818181fa 0x2da41a684bf0b25 0x19242b882308503 0x604114830700e6))))) (q (q (q (q (w 0x2405d84e50502 0x332c5fc81d509c2 0x14340b881d703a6 0x92c691814f0036) (w 0x1cc38d88ee82e3 0x240b8887f03fa 0x5c61258d2309c2 0x8a61858c7f09b9)) (q (w 0xa060fe887511dd 0x2dec736806b1055 0xc240368037031e 0x53c05d82290502) (w 0x92c69184e10012 0x31344d1406d82e2 0x2da4460859313be 0x6042d48a491116))) (q (q (w 0x8a60ea81d309ca 0x116412a84ef1351 0xd1c30384570bbe 0x139446183250652) (w 0x115c1ad83e6851b 0xa34038882b014a 0x301c0cc80fd10d2 0x8cc0e981d50452)) (q (w 0x1b40398c5b10fe 0x10140a7850d09ca 0x348c00d84e10012 0x1e42036c1710496) (w 0xc2c6f18c7f026e 0x39b209bc7a50ffa 0x108401b8199831e 0x13bc22c81370502)))) (q (q (q (w 0x1b43e987fd0972 0x1384004814f09ca 0x1b60b8824b1a46 0x17042e185710be9) (w 0x11645c98028826f 0xa620284f3145a 0xbcc0398ca305b1 0x1e743c48cff028a)) (q (w 0xd1c27280290fb2 0x1384125825d064e 0x216c22b80c5150e 0xd1c0b88009080a) (w 0x4dc1de84e1064e 0x1434036875304ba 0xa61258d230036 0x109c2ef826f11a5))) (q (q (w 0xef401484590902 0x1b43a9825d026e 0x24202814f09ca 0x92c691801b09c2) (w 0x26ac4aa8b208053 0x1b605d85f9144a 0x9140a7cdc50621 0x164418841718626)) (q (w 0x2b0c4c5417182e2 0x191c17581710dc6 0x2a143c141718c56 0x73441242298dc6) (w 0x9761148a850f22 0x1bb43788dc5193d 0xb8c114825d0dea 0x178c28685710c7a)))))) (q (q (q (q (q (w 0xc143c8425d8baa 0x1f45f2883f109a 0xbac0a781f70fa6 0x2f941828084829f) (w 0x53c3ce86e30452 0x1b40b8825d0c92 0xa4272801b0176 0x5c66e5879c829f)) (q (w 0x1e2409a82eb16e1 0x91441f898b0626 0x97637487d300fa 0x1e5c58d871b16e1) (w 0x1bdc03e8245107e 0xa412e8a2d0ffa 0x13940a7817109ca 0x35ac0ec81b6829f))) (q (q (w 0x2a143c4425d837a 0x7741d642818dd2 0x6f41618cb5054a 0x1bb421586d6851b) (w 0x6c2868a850dea 0xcec40d84f28677 0x1e4219dc4e50ad2 0x1e54511878d0bd6)) (q (w 0xa0414682290676 0x15a40a78e6b04ba 0x1394014801b0a1a 0x23942b88ca8829f) (w 0xa0612681bd1bee 0x115c4238a2d0c15 0xa3605d84f308b2 0x30540118cff03fa)))) (q (q (q (w 0x7f42ba808f00e6 0x13941178c510466 0x20fc5f687888677 0x38414d4347910a) (w 0xd3612a85d908ae 0x2a1c2ef84530519 0xd8c1a389a7069a 0x8c41f48b1500e6)) (q (w 0x15c42b785990102 0x16fc42e81710c0e 0x6bc0eb81bf17f2 0xa0409b83ef0676) (w 0x6c286814f049a 0x3aa014c4e50052 0x6c2ab806d122e 0xef40144081849a))) (q (q (w 0x53c12681370102 0x28b44ef40298036 0x1394016808189e6 0x4c5fc80eb9786) (w 0x253209bc4e5005a 0x3ac009414f945a 0x15f2075c4e5005a 0x5c65c581e716d2)) (q (w 0x17f40b881b10505 0x3ac04d890505d6 0x143405d81370ab2 0x4c272802d0036) (w 0x175448240eb8052 0x7840db82a50612 0x99c43a413783ae 0xc2c1848571128e))))) (q (q (q (q (w 0x2ec09b8bf90b7e 0x2041c541378036 0x16fc2b8884902e3 0x26c0b841bf97f2) (w 0x75c0f08559036e 0x6c0758137037e 0x26e2728029005a 0xe2c2ea89050101)) (q (w 0x7640168c8f14b2 0x2f0c0a7818a81d7 0xbac1878e48826f 0x3ac09b85970c92) (w 0x2ec04d82370112 0x1394016801b0a1a 0x15ea04dc0290026 0x16642de883914ca))) (q (q (w 0x7643138089133a 0x3ae4d58557046e 0xd6c2e9866708ad 0x2244ce832b1276) (w 0x3ac2e185bf0b32 0x155c01480130036 0xcfa04dc09b1356 0x7846f240eb97a6)) (q (w 0x4c07585c303ae 0x3ae04d83bd0052 0x116440b880f08ad 0x2efc070894d139e) (w 0x15641958bc30806 0x1434281853b0aae 0x1394014802d0026 0x3ac2cc801b0506)))) (q (q (q (w 0x4de04d83bd1262 0x189a0a7c9a51785 0x764128814f133a 0x166407581370b86) (w 0x26c1de82831262 0x1394014802d0026 0x1e0442f87168137 0x3ac5168bb681d7)) (q (w 0x1c4442f877a81d7 0x13940758bb70796 0x39c14240eb8112 0x1c443bd87fb1036) (w 0x1b45b485931096 0x4c00d850d01d6 0x26c2728029005a 0x1fec40d867681d7))) (q (q (w 0x7a451141378e22 0x212c15788af04d6 0x2ec0448137047a 0x26c01684e51086) (w 0xa400984e501d6 0x3074615406d80da 0x113444541379276 0x4dc2ea8a77054a)) (q (w 0x7c209bc01b0586 0x53e07588350052 0x22445683cb0101 0x4dc0a7826b0716) (w 0x4c04d80eb00da 0xa62728029005a 0x1b66d981491431 0x2ca4629409b9652))))))) (q (q (q (q (q (q (w 0x4c15788430136 0x251415585d50c8a 0x71405d833f055a 0x139400d80290a1e) (w 0x1b414f86468137 0x6dc00985d51086 0x7740f08c51054a 0x11544ac85370a9a)) (q (w 0x2ec27281c50136 0x1b600d80290a1e 0x1db204dc2170202 0x112c31340eb945e) (w 0x268a09bc5511cfa 0xc440c38297059e 0x52615980e709e6 0x1bec382859f0e1d))) (q (q (w 0x5220a7c7010e16 0x5260a785310796 0x53c0a481eb0f21 0x1bfc707877a8293) (w 0x3ac0a4877f0ee6 0x26c0098c21026e 0x6c014850f09ca 0x2d3c36f409b80da)) (q (w 0x1f411982370496 0x20fc10340eb80e6 0x2274114414981d6 0x4dc0a48783107e) (w 0x26c0168c210382 0x6c014850f09ca 0x2304426409b80da 0x161c3eb414989de)))) (q (q (q (w 0xd46ed8149110a 0x604295845708b2 0x344400481e5080a 0x2ec2728b5f006e) (w 0x314467b809b00da 0x143c0e0823300e6 0x236201ac01b0052 0x19ec37441498336)) (q (w 0x15a4279879d0fa6 0x17640b782e4829f 0x315422b812f02be 0x14ec0a4814f08b2) (w 0x24ac1a08caf0066 0x8cc67b8035011e 0x70404d84e518a2 0xce00d80290a1e))) (q (q (w 0x4c4097816d0335 0x14dc65784550896 0xcc0ee81db0496 0x143c0e0809b09ca) (w 0x1e72019c01b0052 0xd65b483150102 0x2da45b183150109 0x32bc01a8829043a)) (q (w 0x26c036823703ba 0x6c014850f0382 0xd627285690066 0x2162728b1317e9) (w 0x21458e80810705 0x115c29d85d3029e 0x23c1a08c15195e 0x2dfc11981e700e6))))) (q (q (q (q (w 0x13942b4803518a2 0x143c0e0809b0176 0xd6019801b0052 0x62c3b680e70e05) (w 0x319417583110103 0x1c6c172408596d2 0x1f420a4c31105d6 0x5246ed415f9312)) (q (w 0x8cc039808502db 0x26c1258b5f1a22 0x6c014850f0382 0xce036803316d2) (w 0x116422586cd029d 0x7042728033006a 0xce00d80290a1e 0x24047819902d9))) (q (q (w 0x32bc039844b10b2 0xb247188c510a6e 0xabc0ec81e103be 0x70404d806d0066) (w 0xce00d80290a1e 0x154444d871b1a99 0x70409b8e3100e6 0x112c49d85d50136)) (q (w 0xcc014850f1cfa 0x382443740358036 0xbac18887a30f4a 0xabc165803518ca) (w 0x1544657809b026e 0xa428781c10066 0x2fbc0f3815f0036 0x140c2728033026e)))) (q (q (q (w 0xce00d80290a1e 0x5a01acc71075d 0x8f442f870b0df6 0x2edc04083cb19be) (w 0xd418b83af09ca 0xb40098bb70052 0x224272806d0066 0x3632019c0330026)) (q (w 0x6c28780331142 0x175457140358052 0x2eda040c305163a 0x14dc2258d95134a) (w 0x314c0ec81d104a2 0x25da042c4e50a9a 0x153411b81d91996 0x1b4272802d010a))) (q (q (w 0x6c28780331142 0x9bc4a9409b8052 0x2da40e381490bb2 0xcac4558537117a) (w 0x16fc1f7859d0722 0x2142a6809b0b86 0x228403684e5005a 0x6c014850f0066)) (q (w 0x9540ce86468137 0x26ac68985fd16d2 0x9444be889f0656 0x2140408ddb0136) (w 0xb403680bb006a 0x6c28780331142 0xb408084e50052 0x1b401988a109ca)))))) (q (q (q (q (q (w 0x6e014801b0a1e 0x4c014c07307a1 0x318453f40338316 0xc043cb40358a1e) (w 0x5f2036c8a90e3e 0x2a84432405180a2 0x1c8454486e28103 0x26e5a68500810b)) (q (w 0x14442e882551101 0x1dda080c5c70a06 0x24cc313413781ee 0x10f419a81368293) (w 0x308c3d2414f887e 0x1e820afc7a90f42 0x844329416d92f6 0x5be1898639158a))) (q (q (w 0xb5402482090db9 0x814424404985ae 0x329c73a417187fa 0x9345544181860a) (w 0xb9421789248333 0x320c324419b82fa 0x13ec5f780ab05be 0x2fc095812909ea)) (q (w 0x1c01b814b018a 0x6760f38062817f 0x6fe1ed806b0b49 0x1d620f8c5e31421) (w 0xf940b48a4309a2 0xb146984207806e 0x8760448bb88413 0x99e24a8cb30a01)))) (q (q (q (w 0x1dec36f84130ef1 0x1e8441d87a884df 0x13943e342818f4a 0xabc18a87a6850b) (w 0xfe4581428d8c4e 0x1b8c1e78280853f 0xabc05e42818f4a 0x208442942c9862a)) (q (w 0x135c027807085ab 0x16c1cc404f89a6 0x13c0ec80aa861f 0x2a2027c4f909ee) (w 0x13e427b804f03b2 0x13e426784d7017a 0x13e4700404f89ea 0x21409c823709ea))) (q (q (w 0x1c82042c04f09ae 0x13e426780850592 0x21611b84d709ea 0x376a164c1d30465) (w 0xcee009808909ae 0xc5449481e10b85 0x13dc19d8013055e 0x133c04280bd0592)) (q (w 0x135c02784f509f2 0x24ac7128e42810b 0x13e427a804f010a 0x21e2027c4d7099e) (w 0x3362027c04f007a 0x135c3414085828a 0x2a5c1e8872c817b 0x1cc46cf83f90026))))) (q (q (q (q (w 0x1cc09c87250df2 0x139405e818b030e 0xb2626b804f0966 0xb740fe85c31391) (w 0x8bc26e81e10586 0x6f403982ab055a 0x2e7a19dc33f1b46 0x4c1a0c0891626)) (q (w 0x384667833b068f 0x13c27b84e50592 0x29c437c42c989ae 0x61c0748cdb0e06) (w 0x2614387434d84ae 0x95c0c380e90df2 0x13c259808509ca 0x3244a2435b89ae))) (q (q (w 0xd8668381c5080e 0xbac0c383111585 0x2da4667862b17e6 0xfdc2878361009e) (w 0x1a5c27284cf06b6 0x36621b1c4f50592 0xd841b18759049a 0x134c26783f70a1e)) (q (w 0xb241ad84e5009e 0x242708d8286c3 0x484425801303f6 0xb9417382551cca) (w 0x61c09a8de716f2 0xab21b1cccf16d2 0x9ac0b882d5037a 0x18ec31f893106c6)))) (q (q (q (w 0x135c272835b06c2 0xb2434b804f09ee 0x20cc429435b89ea 0x135c31f82d585aa) (w 0xd845518d0686c3 0xd8616484cf09ca 0x133c2728aa30bbd 0xd241b743638592)) (q (w 0x7640f08c1506d3 0x6f415282ad03be 0x26c28688791bae 0x13e41b083630c76) (w 0x13d416484e509ae 0x61a04dc4f706b6 0x2146e080130eba 0xb2426b809b04d6))) (q (q (w 0x13c66780bc8137 0x203205ec4e50136 0xb26381871117da 0x15ea019cd9f0065) (w 0xf440fe8641061e 0x2efc09a801316e2 0x26c66780bd030e 0x13e02784e506b6)) (q (w 0x95a04dc0630ef1 0x2f604284e50726 0xb5c0708837199d 0x1c041788187069a) (w 0x139405e87030df2 0x3841f640bd810a 0x61c3b580730112 0x21438f8abb1626)))))))) (q (q (q (q (q (q (q (w 0xd361788d14861f 0x1c741adc2c11751 0x1db21b0c7311746 0xd343d38ba306b6) (w 0xc3c0428dd706c2 0x95c05e86470bc6 0xc3e183804f09ca 0xd360398089074d)) (q (w 0x29a1adcc131485 0x9ba053c1950496 0x1bbc17881a70c9a 0x1b8437286eb0db6) (w 0x308405386d90dc6 0x2142cd83a10752 0x1cc044801300fa 0x13c183864909ba))) (q (q (w 0x331c36f40a7817a 0x95c0c380e101ee 0x21427280a706b6 0x1374044801300fa) (w 0x13c18386470bfa 0x1d62053c0bd061e 0x16742fe8dd7049a 0x13c18386490c8e)) (q (w 0x290a053c0a7061e 0x262c36f40bd87ca 0x1d620d3c18701ee 0x20b437642f18b3a) (w 0x30da183c6f10dea 0xc3e2868c750382 0x1b8c1b0cda10025 0xd8e039876d0112)))) (q (q (q (w 0xdae272896b04ad 0x20fc0f4807307d9 0xdac12186fe8707 0x165c53784388487) (w 0x90c496881c86d7 0x1402121c4e504ae 0x34bc18a43878d56 0x1b821c5c2b30316)) (q (w 0x1cc03e83919b42 0x1dac5df818b0026 0x1c0466d87830716 0x4aa121c24309ca) (w 0x3140378399806e 0x1440be8183000e 0x180c484832901b2 0x3164035835a818b))) (q (q (w 0x90c0c8804f0306 0xc540af4183814e 0x15c45f78013100e 0x304c19585a112ca) (w 0x303c28085e10742 0x60c06b812704e2 0x7640f081d317ee 0x29c12181910582)) (q (w 0x191c2fe86490b02 0x64406282af009e 0x13c32380a70486 0x238c53d8536824f) (w 0xd141128e53035e 0x14040bf84591c06 0x201c19283a10752 0x178c0c884e50b42))))) (q (q (q (q (w 0x10a20afc089042e 0x19240af859d1282 0x90c0c886470bfa 0x5fa0afc0a7009e) (w 0x125c1a283a91c06 0x93428085370b42 0x70462386ab03ba 0x644272815f0026)) (q (w 0x13c32480a70486 0x14343328b8e82bf 0x35c60784e502be 0x29c121819118b2) (w 0x57e02786470bfa 0x331c322811f070d 0xaac0d781648307 0x90c4c0811f0b3a))) (q (q (w 0xef4340411f8112 0x4c044811f0a02 0x303c2878b8f0306 0x57c2fe8c5901ae) (w 0x191c06284e5024e 0x29c12181910c92 0x14c2bf411f809e 0x250c0bf844900de)) (q (w 0xd34403822480a7 0x6bc0de81d10026 0x1bc0bf415f854a 0x4c408880031c06) (w 0x2604195803d02be 0x166c02985d50ae2 0x35c2fe811f0b2e 0x191c062812718b2)))) (q (q (q (w 0x29c12181910c92 0x20f2029c4e5009e 0xea4051817f16f6 0x14c01b835b0742) (w 0x192432380c50bfa 0x29c1218191009e 0x744722853680a7 0x28c055850f03ba)) (q (w 0xca41d083a907ee 0x2f42d040c5864a 0x13c272863d018a 0x90c01b80a70322) (w 0x28c02d83aa818b 0xd6c609806b037e 0x64402780c514de 0x3161218037014e))) (q (q (w 0x1f6c3a281ed12f1 0x53c111832f0f1a 0x2c4e583bb19d6 0x11640398013012a) (w 0xdc402d82370496 0xeac05585010146 0x166c03583db061e 0x139412b804f070a)) (q (w 0x90c01b80a70322 0x63411e8ac2823f 0x160407088eb0b66 0x29bc06c83bd0256) (w 0x18ac1ad8a431302 0x90c0c884e5009e 0x4c1b58089014e 0x7840888c151436)))))) (q (q (q (q (q (w 0x4cc06482c103b2 0x17f406c812b0862 0x47c1ad8981064e 0x6440278037018a) (w 0x31627280a70486 0x47e40383130501 0x1f46aa883f0f19 0x8d449586c2824f)) (q (w 0x9544e381af0a06 0xb6416b852703ce 0x1bd40a283350a7a 0x95c09386e10dda) (w 0x1e4454286f0829f 0x47c009814f02bf 0x20fc0fb8782829f 0x386436f416580fa))) (q (q (w 0x4a0c1c0e101ee 0x1cc044834d19e2 0xb640f38183031a 0x57c0b286e1028a) (w 0x90c272814f04ae 0x24c42ce8980829f 0x90c0c8804f0a02 0x2ff42314165814e)) (q (w 0x32dc023801300fa 0x16ec1de807d0d02 0x29446da41838b6e 0xfc42d381830dc2) (w 0x29bc06c836b0862 0x13ec4a083d90bfa 0x13c062814f02ca 0x14c175824309ca)))) (q (q (q (w 0x2a146e240c5814e 0x207418880e10706 0x2cba0a7c2eb0452 0x6241dc83b7081a) (w 0x1b840b2807d1282 0x14c0a7873b0f16 0x90c05e84e504ae 0x53e062804f1296)) (q (w 0x53e0a783bd02c9 0x7840e988710a6d 0xc9c06c81330256 0x7140e38d4a82cb) (w 0x5942aa896503a6 0x13c1eb850109ca 0x60e05382430322 0xd9c01b8c4b0aa9))) (q (q (w 0x10c4064840a837f 0x1bb20e3c0d90256 0x16bc09386f50a7a 0x18f40e38c1302be) (w 0x60c2888ca50b02 0xf5c28083bd037e 0x29c1218191009e 0x95c062814f00a6)) (q (w 0x20d40b0405389ca 0x5ea0c1c0e101ee 0x32e13b80cb0182 0x6fe2668ad10881) (w 0x20d407b8e050305 0x116406581bf01c2 0x11f41d083a90a02 0x6440278603168e))))) (q (q (q (q (w 0x95c0a780a70486 0x314029851309ca 0x56448080128197 0xfac01b81331842) (w 0x124406c8501077a 0x144c06583270652 0x64402784e500a6 0x53c06280a70486)) (q (w 0xcac163826680a7 0x126428086490742 0x17fc05382430322 0x316029804f0c8e) (w 0x3292065c63d1275 0x316c009414f985e 0x1a040398089038f 0xef416389bf0c4e))) (q (q (w 0x32c0a784990a02 0x13c02984990a02 0x29c06282430322 0x14c24c869709ca) (w 0x19ec37640538486 0x29e19a8be912e2 0x1e9c3fc867b0de5 0xa4c2938136818b)) (q (w 0x3141fc85cf0886 0xbc435807f014e 0x178c29d81d70cba 0x26fc363893b0c4e) (w 0x13c02984e5058e 0x31603981c680ff 0x333c065c18b177e 0x13940f081d70cba)))) (q (q (q (w 0x38bc313413780a6 0x4dc5568ccf029f 0x1fe34b807f09ca 0x4de011823317a1) (w 0xb0c0e98ccf1c2d 0x143a0e3c49909ca 0x369c66589e50aa2 0x13320f6c4e50bf2)) (q (w 0x75c32e802f199e 0x2efc46842238aa2 0x90e266802f0cba 0x4c00481230681) (w 0x1dc432e8269037a 0x90c0708ccf14ee 0x88c311863d009e 0x116424c848f03da))) (q (q (w 0x48e0e384e500a6 0x2874499859b0a25 0x7b411184950246 0x116424c81c7091e) (w 0x23a091c4e500a6 0xf4c73e837f0046 0x99e0fe81c1046a 0xd1a140c1c50cb9)) (q (w 0x2874499851304ce 0x116424c8223092a 0x19740de83468447 0xc141118243199e) (w 0x13c27281230c92 0x7b424c845900a6 0x1fe03f848f038e 0x2a440838629028d))))))) (q (q (q (q (q (q (w 0xcb4011800900ae 0x7045bf81dd0a6e 0xf4428880731256 0x48e0fe83d31216) (w 0x22541578d9d0591 0x15c4f782e70666 0x78429b40578026 0x2546588023028f)) (q (w 0x144452181c500ae 0xdc42bd857f0b36 0x13c1dc83bb077a 0x1394091809100e6) (w 0x14dc28841c780a6 0x32c40e18add03c2 0x27c452141ed8006 0x71429b80570a76))) (q (q (w 0x15ec28885810b36 0x7b404a805b11f2 0x13c04881c7065a 0x15e27280530246) (w 0x16e0f08bd30665 0x2c741758bc51bb9 0xd1419386030c8e 0x71e2728053009e)) (q (w 0x16e0e2805b0a6d 0x16c41b280a5100d 0x14ec0ee81e30aba 0x28c27e836e83db) (w 0x10c2111c3e10076 0x290c68280db09fa 0xed411e8be881b7 0x155406d83bd0b66)))) (q (q (q (w 0x18f40f6811f0446 0x102c17382eb060a 0x1c47a837100aa 0xe6c56e857f0b02) (w 0x71c02d85110af2 0x139403f81230026 0x156027805300ae 0x16bc29d8ab10a6d)) (q (w 0x2a40c9807080b7 0x246c37340a5814a 0xcfc12a80a51926 0x139400e8027106a) (w 0x201a06dc3bd0006 0x7740f185b1014a 0xf3c06d85370a76 0x15ec2c0805b077a))) (q (q (w 0x144428181c30702 0x155206dc00315ba 0x15406d83250652 0x14c091801300ae) (w 0x37ec548405580fe 0x357c5484057800a 0x14c091801300aa 0x13ec27e8d0481b7)) (q (w 0x1c42bd863d0862 0xc1402783290702 0x154c11141ed80a6 0x7b45a385551906) (w 0x14c0918bce83db 0x1fc02781ec8487 0x2b742888053060a 0x7b448d8c3e83db))))) (q (q (q (q (w 0xba412a80cf0182 0x2b7404a85030486 0x15c0e380db000e 0x1540178b3b060a) (w 0x1fc02981230026 0x201c00b405589ca 0x1e943a487df0f6a 0x594589872e80af)) (q (w 0x14041de8c1311d6 0xf5c02b8037032a 0x1f140448d9f0e22 0x13c091801300aa) (w 0x185202ac05309ca 0x1fec2c88489143e 0x7741de80a480af 0x34945f3805b003a))) (q (q (w 0x76272899f143a 0x6bc00e828f1ca1 0x139472980571b36 0xee40da89d480af) (w 0x2a943d0898319d2 0x1e6c3d3879f0112 0x742ae828f033e 0x13947298d9b035e)) (q (w 0xdc0ca82cc803b 0x743e28d9f0e22 0x10bc193840d00ae 0x15c42f186031212) (w 0x192432385810b36 0x48c0098e530402 0x1540f38053009e 0x62200ec4e500fe)))) (q (q (q (w 0x375414780891586 0x18ac009801d060a 0x1540f380530246 0x15603187f0803b) (w 0x4e402bc183030d 0x4a02dc7c30e5a 0x4e45e288b51bd6 0xc4402b82af1bce)) (q (w 0x20d2052c0571586 0x30601787251362 0x18ac06082eb0149 0x7402989c9060a) (w 0x1362052c4e500fe 0x7740948a1d01c2 0xdc055823703b2 0x7dc37340cf8a26))) (q (q (w 0x36e0df84c90f8a 0xbc3cd833b1415 0x386408f80128247 0x38407b826f0676) (w 0x36c08fc0e10246 0xea424f8a93019e 0x27a42d083250652 0x144c22c84fb09fa)) (q (w 0x14c4e482eb060a 0x139403f801d009e 0xc9423e40cf814a 0x36e625887b0c06) (w 0x47c0c381211b05 0x13c06d8501032e 0x92c1a640db89ca 0x62c091c013023f)))))) (q (q (q (q (q (w 0x4ec1a341658682 0x5940708183999e 0x60a0cbc4e5032a 0x3841cc80e1060a) (w 0x31c16082748307 0x59401b812b0266 0xf6c23e842f0306 0x36c0cb85011826)) (q (w 0xc1405282dd019e 0x139402989c905d6 0x76027807f003a 0x8cc07b80730319) (w 0xb040e9802f02c2 0x26d40b040a5849a 0x4d405286a3005e 0x14c1728ae3111a))) (q (q (w 0x1fca052c4e5003a 0x31e03187c31aca 0x2cec1738df7179d 0x95406381e7019f) (w 0x19242c08053014a 0x7402786470bc6 0x33c02940a589ca 0x327438740c7803a)) (q (w 0x1fd43e187f31ace 0x16040ce80c6819f 0x29402780cf0c92 0x1b62052c4e500fe) (w 0x2c4c070823b15f6 0x2245df83130682 0x4c0448681077a 0x31e2728df7136e)))) (q (q (q (w 0x8dc067c34d1625 0x31c1888313116a 0x31e175851305ba 0x4a06dcac30219) (w 0x79c48a89b70cd2 0xba439888b50332 0xc4409a8139055e 0x31c02d837700ae)) (q (w 0x1394175851301b6 0x1e6c06380c080af 0x29418284e500ae 0x1fc00e80530c56) (w 0x4cc216879a80af 0x9340ed83130026 0x13fc69c823703b2 0x24c4217851105d6))) (q (q (w 0x15843248b4713d2 0x252c02b8597120a 0x1fc02784e5003a 0xb7406788b4803b) (w 0x1d642fe8abf132e 0xbac18982370622 0x14c182807f003a 0x2c4c4c5836280af)) (q (w 0x1c8402dc18701ee 0x15c052c79b1586 0x14c18284e50c56 0x29631580a480af) (w 0x11c08e85f11b8d 0x384c157832707ca 0xc4c11b83110eb2 0xdac02b80a50a1e))))) (q (q (q (q (w 0xbac00e807f09ca 0x11e3b08053060a 0x6da02bc66f0689 0xd62060c1c5028e) (w 0xa940de811d178a 0x9ac41a80e1042a 0x2fc17440c7864a 0x301c00488590456)) (q (w 0x4c0ca88b709c2 0x2da41228bc51b8a 0x1fc18883130b22 0x11c18282eb003a) (w 0x2fe02981d103aa 0x2fa067c0f71b49 0x741758305018e 0x2efa06dc04700a6))) (q (q (w 0x436044802f019e 0x4761888bc50b21 0x3ac067c0cf0315 0xbc06d811d0026) (w 0xbac1828047018e 0x1394029807f003a 0x2241e88012818f 0x31c05240db80e6)) (q (w 0x31e029830509ca 0x2b43968abb0ef1 0x4cc0ca8a0a815b 0x42c16081b703aa) (w 0x251c6078dfb0846 0x341c2b8841d0192 0x9ac4cb825d106a 0x2fc71d410b89ca)))) (q (q (q (w 0x47400981fd0626 0x18f406385a10216 0x741758305008e 0xc8a085c05300fe) (w 0x30c4908b691302 0x792061c2af0192 0xcac01e86a3017e 0xc441578313046e)) (q (w 0x740858a6f05d6 0x17c453a412b818e 0x178428785530256 0xcac42c80090186) (w 0xbac03f8311055e 0x31c00e810b14de 0x27bc27140c380a6 0x2fc4088412b94ea))) (q (q (w 0xd6c01e8a0b025e 0x1c06f812b1302 0xc44157832b0186 0xbac02384e500fe) (w 0x31c00e810b14de 0x30e0278053060a 0x22d400980eb1625 0x30c653811d017e)) (q (w 0xc140238311055e 0x1fc00e82eb00a6 0x30e1118a0a817f 0x329c337867903c2) (w 0x1c45438013023a 0x30a06fc0031bf6 0x25410a81b703ae 0x97441a89ef00e2))))))))) (q (q (q (q (q (q (q (q (w 0x37c1a4848309ca 0x24ac239407189ca 0xd6c50581fd07a2 0x29ac28685d500e2) (w 0x190c537832b017e 0xbac00e807f0216 0x11c029804f060a 0x261c5f44047818e)) (q (w 0x13940524071865a 0x11e0238053060a 0x256424857112b5 0x1b8c61d8a430e05) (w 0x1db41dc8629077a 0x1e6c0028c0f012a 0x4e402d409589ca 0x1c404a8a8b0e42))) (q (q (w 0x166c06d87a50656 0x17f42f186490b2e 0x7402980470c8e 0x1ea4272804f0f36) (w 0x2245a1405b80fe 0xa6c0c681af00e6 0x1db412a813501ee 0x79c42482e305ce)) (q (w 0x1e6c02d87a300c6 0x160400e805309ca 0x16e02780470c92 0x434038c26b05a9) (w 0x2eb46e1409589ca 0x4c272802f0112 0x16c2cb81e703fa 0x13c02980470c92)))) (q (q (q (w 0x9ac681897e814b 0x15c40098095014a 0x14c00e84e503fa 0x25602780470c92) (w 0x25417185d5129d 0x13c023864700a6 0x347c2584095803a 0xbc052c08906ee)) (q (w 0x30e6c88778817f 0x2fe01780bf0fea 0x2e0412581a7005d 0x95427280bf0026) (w 0x16c173813505c6 0x14c03f8095008e 0x31e03186ee817f 0x93402a85b3079e))) (q (q (w 0xf3c62f40db846e 0x17f4178864881bf 0x7402780470c8e 0x15406f80c681d7) (w 0x160406dc0db01d6 0x2fc0f3805b0c92 0x14c023809515c6 0x140c05640df809e)) (q (w 0x13844148009019a 0xb8402e8ae301be 0x13c02386490b02 0xbc029801d012a) (w 0x22056c0bf09ca 0x212a066c1fb09c2 0xea4682819516d2 0x4c2c085a100aa))))) (q (q (q (q (w 0x15412880ea80ab 0x192460980cd15ce 0x13c323805b0bfa 0x2fc0f3807f012a) (w 0x11c056801d16f2 0x204c063405580a6 0x1fc06d801280ff 0x160405f81e700aa)) (q (w 0x13c023805b0c92 0x76460a404f812a 0x5c403881811cea 0x254027826b106a) (w 0x76029801d008e 0xfe45828b410b9d 0x1fc46b087c4808f 0x13e29a823d0ff2))) (q (q (w 0x1a72029c2c51a31 0x171c5314055869e 0x1c65f483ba80b7 0xeec1e48c090885) (w 0x2343718be90772 0x2c39e879f00e6 0x384271407f8f36 0x1e8c1bb8070812b)) (q (w 0x2b61e284f080e3 0x1e943d083cf0439 0x30cc19540bf8dc6 0x160c3f740cd96e6) (w 0x5a06dc56b122a 0x1edc379807b80f6 0x1ee11d807a81bf 0x3ae3e183930e1d)))) (q (q (q (w 0x1ec43a287db00f5 0x32343df410b8dda 0x47628d85150fc2 0x1c42095c1e10555) (w 0xe4a097c2410726 0x138a0a3c7171726 0x9ac4ad86c30192 0x5962a1863482c3)) (q (w 0x14ca0c0c06d0621 0x18441c6418383c2 0x130434e41978576 0x6d62ab8736833b) (w 0x1d1a0dfc3bd12dd 0x6860d081a51312 0x24bc5fe82370699 0x2bf425e8c2c838f))) (q (q (w 0xcd428486b10d36 0x1f843db874b066e 0xfcc1fd89f683b7 0xf1c0ed86d10776) (w 0x39840f381c70782 0x13943e3837700c6 0x160c3f087b70e96 0x2a5a0edc8010ff2)) (q (w 0x34aa0f6c4bd07e6 0x3a44bd41f79612 0xd541df808083f7 0x13cc143820f0832) (w 0x334c18a86170c32 0x13a43db874b0622 0x1c4c23b87a7057a 0xa5410c80628103)))))) (q (q (q (q (q (w 0xc4411c830304f6 0x16042cb87f3151a 0x1d2c16583050c92 0x12ec39884b30fc2) (w 0x212c3fc84b91002 0x8763d387650566 0x87610e81eb0f25 0x1fac32d81b30d89)) (q (w 0x8dc11c89750d3a 0x11bc23a83bd077e 0x13c454683110ffe 0x1edc3a5808109de) (w 0xacc42587f90fc2 0x8743d387130eca 0x231c1ba41b38e26 0x20c4177820b0f26))) (q (q (w 0x2f1415782b9127a 0x1edc3a5823d1096 0x11bc3d387650fc2 0x864633421d88ea) (w 0x1adc03187c70a8e 0x36ac33585810c3e 0x12d41e287eb0b8a 0x13cc4db81b10966)) (q (w 0x144c3f985ff09de 0x397c5fc862308b2 0x24fc3f087b70aae 0x1d9411b87ff0b4e) (w 0x2043ff82c305d6 0x20040d9877d0b4e 0x13cc25a86c88433 0x2c3432d86a709de)))) (q (q (q (w 0x8e410c83110572 0x24fc3f087b70e96 0x8663d387130eca 0x82c3c988c70441) (w 0x82e3d3876505de 0x13cc25a83c50d39 0x88649f86a709de 0x1d9411c820b0625)) (q (w 0x2b3410c420b8f4e 0x196c15c83150622 0x1edc3f082210e96 0x2043ff82c30416) (w 0x1c4c0d9877d0b4e 0x87446040818f4e 0x6cc3be80810ff2 0x1d2c06f40818e26))) (q (q (w 0x1e9c379823b0fc2 0x206040876501bf 0x2043ea8d9f0509 0x2bf2040c7650e26) (w 0x2245df818901ea 0xbec58684e50f8e 0xc54188801d1002 0x1d943f087b70e96)) (q (w 0x298c66e41b38f4e 0x36dc0c4420b8932 0x1f1c0448bbf002e 0x1f843db874b09ca) (w 0xaec10cc7a70eca 0x8760d987a70ffe 0x1bcc19480bd0ff1 0x1ec3028bc50966))))) (q (q (q (q (w 0x34c4400827f158a 0xabc10e801d0432 0x1f843db874b0366 0x2f604087a70eca) (w 0x12c20d9c1730265 0xf7205ac187016a 0x1f843db874b047a 0x2d210cc7a70eca)) (q (w 0x36424e40b5827e 0x8443982c103ca 0x2040c780bd0062 0x88e0c78a30843b) (w 0x494004821d0151 0x496040818f01ae 0xe434d840d0655 0xabc15d8129161a))) (q (q (w 0x4940be82eb0622 0x1ffc116822300d2 0x21f441584930f8e 0x5c11b8bbf01c2) (w 0x4d43f0874b0f6e 0x63c3b280890312 0xf141df83bd0102 0x1f5427784b309e6)) (q (w 0x5f2092c7a7017a 0xf8a094c12d0d22 0x5a4054832b0046 0x2aa0b4c18f0062) (w 0x5a40048069006e 0x4a406b80d900d3 0x13bc1de84b3024a 0x8643fc87d509e6)))) (q (q (q (w 0x5c11b8bbf01c2 0x4d43f0874b0f6e 0x2f43b280890312 0x496040818f0f4e) (w 0x35c06c81b100d1 0x103434e4069831e 0xbac1df8acd19f6 0xc4427880ad1002)) (q (w 0x4a415784b316c2 0x11640348265025a 0x1f54040818f024a 0x2efc07082190ff2) (w 0x1d2c3db8017046e 0x2240c481350fc2 0x1a63d380bd0eca 0x1a4040c1390e61))) (q (q (w 0x37c3b280890312 0x7c42040698eca 0x4843794025804a 0x1422056c069116e) (w 0x195c44386b10662 0x103403a80790c96 0x25045fe8bfb0de6 0x1edc3a583bd07ca)) (q (w 0x28a43d340758fc2 0x93c4c586f280f3 0xbe43f940bd80d2 0xbac05e8c050b2e) (w 0x2f603c880105b2 0x1a206fc357140d 0x1d44984125998e 0x18c4c485810b12))))))) (q (q (q (q (q (q (w 0x79c0fe87f303b6 0x4fc00e880100d2 0x1df203ac1450f26 0xd3411789e7037a) (w 0x1e9c1758313046e 0x5143c9807505ce 0x13943e38069026a 0x1c4c092877c80eb)) (q (w 0x61c1c989b501c2 0x1d627287c700ea 0x196432480df0d39 0x105400880830966) (w 0xbac6fa883f09e2 0xb641e588c10166 0x20043fc818705b6 0x1d2c3c98079017a))) (q (q (w 0x1d43ea87e10f6e 0x16045a4880080f3 0x18c39884b30972 0x7f43f98249185a) (w 0x1f5403481e700f2 0x92c379407980ea 0x1a40c4898b069a 0x27140bd407980f2)) (q (w 0x387404f809d08b2 0x1f5403c813501c2 0x2406b818f00ea 0x62c034808d0116) (w 0x276034823100e6 0x1e404fc1450f25 0xb941828c1e817b 0xad412a87ff017a)))) (q (q (q (w 0x6bc09a82990536 0x1e9c02f80690466 0x36843be40bd80f2 0x17e034805f017a) (w 0xef41e58581119d 0x7f43f98bfd00c6 0x17c0c2883f0f26 0x1e4034809d03ce)) (q (w 0x91a02fc0750faa 0x31fc3f98bfd0796 0x20fc57e87930d0a 0x85c3db874b01e6) (w 0x1f5403c818500d2 0x331c3be409d80ea 0xc54175820f013a 0x1e9c03480e10622))) (q (q (w 0x276379805f055e 0x17c04e81d31aa5 0x1e404086f300d2 0x8cc0d7888e80bf) (w 0x62c039804300ee 0x2f9203bc0690f6e 0x1dc0c28d4f094e 0x1de03a87d500f2)) (q (w 0x350400480e10159 0x1df416088bb198e 0x17c03482cb00ee 0x1e9a02fc079013e) (w 0x14ec14687ff10aa 0x13cc22c82370b6a 0x1fe203bc0750faa 0x17c0348077049a))))) (q (q (q (q (w 0x1d45da87d480ef 0x93c1e587f88103 0x1f5402f80690102 0x13c202fc07700ea) (w 0x1de03a87d50102 0x1df40e8865d12ad 0x1e9c18a8a8d055e 0x8dc02f871300d2)) (q (w 0x1f5425c80768103 0xe3c2f9407780ea 0x18dc31c835308de 0x1edc27884ef19a6) (w 0x1f5425c87d50e26 0x12cc2c3409d80ea 0x334c15e8477013f 0xe2a056c7130faa))) (q (q (w 0x1ffc65a877d01ce 0x1d403487a7015a 0x1d6040805f0e26 0x1a465a8cf30ef9) (w 0x206040805f0e26 0x291412a83d50ef9 0x272056c06905ca 0x2b43c982f31612)) (q (w 0x4d4034807709c2 0x200402f871300f2 0x1ffa034c7a700ea 0x1a417580811496) (w 0x17e02f87130f4e 0x20c04380b50cb1 0x2fec02a837717fa 0x11b4143883080ab)))) (q (q (q (w 0x186430a820f06a6 0x34bc47d40698622 0x16e42fa4075856a 0x1e62fd8c1280ef) (w 0x8ba040cbef1979 0x2760fe81cb03b2 0x2404581210dc5 0x2745cb8cb101c2)) (q (w 0x2040e5884104d2 0xb0c3d4409d83fa 0x1322056c79b08d6 0x38465e80ad1132) (w 0x1c0c06481cb020a 0x2040ff800901f6 0x1a343d440819102 0x1c0c3cd853b0586))) (q (q (w 0x9c07f8c010a6e 0x220465e82af0102 0x2744ab40278396 0x7740f086a88103) (w 0x204056c1cb17d6 0xb6c1be83ba8103 0x78428188a3065a 0x8cc0f38073142e)) (q (w 0x17c04086a9045e 0x1e0c0138255015a 0x9e3aa81cb013a 0x9c3d183770775) (w 0x1cc3aa8a7d065a 0x1d9a040c0270a26 0x2045ba800708f6 0x1d5401381cb0f06)))))) (q (q (q (q (q (w 0x318c6738c148103 0x20416e82e10256 0x9c28988670396 0x285c65e40818eaa) (w 0x1d5401385130102 0x9c3aa851306ba 0x8c598808e8103 0x23e3aa81e11146)) (q (w 0x1d54047824d0d51 0x2433c8644811f 0x9c3aa81cb18a2 0x14ec5de409d8102) (w 0x18a2056c6e30f4a 0x2b405ec8a3065a 0x23c3d28755046e 0x23e495809d0dc6))) (q (q (w 0x1b8c3d281dd0179 0x1d540e5808f0466 0x72c0478233049a 0x1f4371408f8eaa) (w 0x92c3aa408f811e 0x11ac4b1409d811e 0xb0c61087a91a0e 0x32407d879b0e06)) (q (w 0x241368881020a 0x1aa46288b5f055e 0x9c040808f013a 0x2cda013c7550396) (w 0x2ec02f408f8bca 0x2b62828e60813b 0x2ee0c3801105a5 0x12dc44340bd9626)))) (q (q (q (w 0x1f436f40c9896a 0x4162f0805e81bf 0x1fd2092c07d1aa9 0x6c02f412997fa) (w 0x12cc0f885aa82d3 0x79c0e383bd0a02 0x160c73080630a06 0x71e6b6801282fb)) (q (w 0x76e0f181e10265 0x3a43b68c030e05 0x61c3c180e101ee 0x4e400d879b05ee) (w 0x10da0f8c01d0f56 0x1e6c39084bb0272 0x1c840f8879d0036 0xb1c62d862683e3))) (q (q (w 0x34c33080668433 0xfcc10880410132 0x5740ad8639158a 0xc042618b010626) (w 0x61c0788af91626 0x2c3c1f640418272 0x1cc07080410f02 0x4e455d8b13030e)) (q (w 0x1b62033c385003a 0x1cc04cc0131b42 0x624052898b0e3a 0x25406740d3936a) (w 0xd4c34e40958316 0x2bc432c805580aa 0x50c04a8185010e 0x7b405a80d3010a))))) (q (q (q (q (w 0x1ca439a872d06ee 0x7c403387190e46 0x1f2a033c01d070a 0x19c39287c315b2) (w 0x12ba033c01d0036 0x130c09c804106e6 0x1cb43e187f70083 0x2fec1de8a42819f)) (q (w 0x12cc21d87170dee 0x12c40c383931316 0xddc09c89850f96 0x56e00e801b15b2) (w 0x7d202ac05515e1 0x16240b7806305fe 0x192c33e80550982 0x2240438afd0cb2))) (q (q (w 0x4fc0a18095030a 0x34c0f68145010a 0x1c8c39487250e6a 0x19c067815b0e32) (w 0x15600e801b03e2 0x3532033c26b1669 0x22404c409584d6 0x2660c4898b00e6)) (q (w 0x104576826b04ad 0x26400d84c30602 0x1040f8409983e2 0x4a020c01b005e) (w 0x2efc09a80851afa 0x10438e80f7030e 0x6c0178055003a 0x1cd455d87808083)))) (q (q (q (w 0x6c017801d0082 0x4d404a80848037 0x2fba020c01b003a 0x2f3402a809583fa) (w 0x19e00d804100ce 0x19c0368e270f2d 0x6c00e81f10132 0x1464319401b8082)) (q (w 0x5cc0ba40418a36 0x140457f80390156 0x42c3d040398932 0x2402033c02f1772) (w 0x1b1c625406d994a 0x33b406f409989f6 0x77427d8ab6819f 0x42e2ea852c81a7))) (q (q (w 0x42c2f082a30a71 0xd1455580fb181e 0x13fc27d84e51a32 0x1754036410b86ca) (w 0x75c65a82a50026 0x7427286050216 0x8240698099077a 0xd941f583a1058a)) (q (w 0x1b604c89410c5e 0x3054009808900cd 0x4cc09880d70222 0x745c4801b03c6) (w 0x189c27f80d3077a 0x264272806d09f6 0x4a033c4fb137e 0x8c119806d9b9a)))))))) (q (q (q (q (w 0x19a04cc537065a 0xdc0994067858e 0x2e2449d842f058e 0x19c27f84fb003a) (w 0x42e646805e81a7 0x34c03380791a61 0x13ec26d4067858e 0x1c06e40d39826)) (q (w 0x2d141d18cd500de 0x4c10a80be80df 0x7644958bf71082 0x139401781d317d6) (w 0x15ec4a088c4817f 0x746358b8305be 0x1a4a088c4ff09ee 0x74100814d17ee))) (q (q (w 0x2fc06e811082b7 0xc240ad82eb155a 0x7427b806700de 0x34c0ec84ff0036) (w 0x13ec58b85fb0c3a 0x224c0f38e76817f 0xf641d081118af6 0xc240ad8c6b017e)) (q (w 0x18740ec801b00de 0x13dc00e8b170bf6 0x2fe069806709fe 0xb7c119896702f5) (w 0x13dc27f806f040a 0x139404c8bba82b7 0x240a58c288133 0x56c5f780910132)))) (q (q (q (w 0x6c0ef81d3077a 0x139404981d903c2 0x28fa048c3a3064a 0xe8c0488007029a) (w 0x24600d84ff09ee 0xfac4b2839f0d01 0x2ab446585fb0122 0x7840e981d91276)) (q (w 0x19c27d83bd09ca 0x24600e80bf01a6 0x2663878adf0ddd 0x6c18485fb00dd) (w 0x7406980911276 0x19c27d84ff09ee 0x13ec0f089368123 0x2f4205fc091003a))) (q (q (w 0x1fa069c00918a2 0xd0c5ce802b0302 0xc272801d0a22 0x564281810a8057) (w 0x34c0018c6b0056 0x9cc66a815101a2 0x32442178093199e 0x24ec5568c5d0bc6)) (q (w 0x7840e981d903be 0x2fc1948c4b0612 0x13fc27b84e504ae 0x2d6c157806709f6) (w 0x15c01d0122 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(6,2028458857761755621914343507148810),(9,1425454),(11,30225580753343826241011726),(13,16309297308),(14,2072801),(18,1058448728514551943),(19,127005874454574),(20,129205167054863),(21,9187491973534963933328),(22,15033811097),(23,14362787926),(25,1058448722607939606),(26,1053967119858139311),(28,616562149316110955959899332753),(32,8389435484),(35,6936818008624502374487),(36,262473513687866013821801209902),(39,623994928667409458959724453935),(40,66497856892333821558685842),(41,1121523313090437255),(42,133606368092316),(43,8966081500107618345143),(45,9298280541962477576307),(47,1982578),(49,7248633898),(51,136904298864793),(52,164713947582160565438961515225572950024226),(54,11677597766),(55,544757698065592683813879873680),(56,1053968771003711502),(58,544971292730900495),(59,1085497817961980074),(60,9187582064221826457745),(61,3689646088054599073809),(64,1089998115698114606),(66,12483526683),(71,4612231017211802509372),(72,1121529912979235001),(74,129205167136943),(76,1053925885352951895),(77,1053942375611023402),(78,14832820338),(79,9334597487985141751864),(82,58829710942234),(83,72544035643001148950634567),(86,563013182924087399),(87,563016481593196636),(90,606227),(92,139104396075234),(93,34760307077106081101725711),(94,34760307077106081101750298),(96,1094501716333125815),(97,70728875607292471864205362),(98,15636742159),(99,1053921484889997328),(100,14315123814493904764994),(101,1908758),(102,1094503917571219660),(103,6715263409009132355599),(109,76170812655971631136063530),(111,100065222246415),(117,1053959970750283802),(124,118477903405421912725274630),(128,8375646064413279936594),(130,124258908258418),(131,1080966727188471920),(132,562985691509088281),(134,117659959263279),(135,8929066404873044705419),(136,8855500134098817998992),(142,16242098277),(143,96218677125135),(144,180241),(145,93468219523087),(146,62129319895057),(147,1035930176460611601),(148,1117021358502051854),(149,128105386918038),(151,1080966175351767127),(155,896313094011150358),(157,100617059385494),(158,14351864159359312551942),(160,2434136767347830231678982132613144),(163,1135009370880311383),(164,1121523865665241272),(167,136904768684054),(169,102264245534735),(172,15503999161),(175,131953878761584),(176,1094498968627798199),(177,100609676402705),(178,20771641892937596844967427467140038690),(179,8486047271590289784896),(180,1761394),(181,15704358979),(182,1035876298645831702),(184,8966171565502290649262),(188,56825417187140972361957516),(190,73450545549287380493410411),(193,127008761127078),(203,1393961290849851779343701017153408306982101026),(204,132503500677295),(205,606657117106733172121756975256),(206,123315045737121698873409602),(208,1916963),(211,100065222516762),(214,1805998429646979106),(216,132505379938449),(217,547234786147519752868272906376),(218,136905372664016),(219,1094477526137757862),(220,1324114368627269655),(221,1324114369164140550),(223,132498466873425),(227,11677155350),(230,1116994974383554617),(237,1049457471171797140),(244,483375),(245,3959873561),(246,68726658097237),(247,15053052125886106181698),(249,481918149437112331),(251,2028404388097574195306510743183366),(252,2028458864109022075338154135601158),(253,56630755123225),(259,72846082459336082959048849),(261,5111783787408689496964476267896985),(268,1121515066216358030),(269,68723839295535),(271,102258608308246),(272,1837523630058651673),(276,12483428416),(287,9150548933144977547322),(288,131953878499355),(299,14362820694),(302,1094503914618151087),(305,11289668611578937106450),(316,282270278373169389826809610246),(320,127006143873207),(321,139104396075216),(334,1135044007845879987),(335,98414076256343),(336,517946396431958042),(340,277328793864097632646026510352),(351,74957828291419568188260376),(360,14942254549158483615750),(378,112434676557185976996888658),(382,11476492386),(387,74962256289169476334321680),(415,12282372246),(422,11812552719),(432,100615045890094),(433,35187996098575),(436,574473699433001613256222113926),(445,30225580753349874091950114),(452,73449143452635238231269527),(456,6863013050368559366160),(457,5838684185),(461,129207784546474),(462,129207784546445),(466,15637864598),(488,129205167054990),(489,1090000314990715025),(506,2332724718724998253256490438705158),(507,1099011914909532372),(512,6241755206),(516,1121529362283692178),(520,102816619585687),(527,1135039063265132753),(530,109413756493959),(551,8634112177563386011744),(557,3959808022),(560,4612194984014522097711),(562,6510272537),(589,1121523314298642585),(610,63228831522838),(611,963833548081987606),(613,129206643695786),(623,8892389117548709028049),(624,11745239175),(625,133603213631638),(630,563016481593196641),(643,194620672491619),(644,194621209362531),(645,194621209395299),(663,581901642305997168734142685359),(671,68723839295538),(672,9187564045425740357849),(692,131956428898385),(706,153825742750172195952898288657786420150278),(709,9298240006267967332491),(712,1117024661197946937),(714,6752183933048570896398),(721,9298244509318174605513),(758,76171182036743006830395448),(759,9003105598140916875410),(762,128104917229738),(773,138550948364302),(788,62127104729102),(792,68727060889677),(802,1053944579668443311),(805,14351864145614343323654),(807,14499438098204019736582),(808,14647012050793696149510),(809,1747451634491162658),(811,14942159955973048975366),(812,15089733908562725388294),(813,1842027226665943074),(814,102816686727334),(817,10220333918252827754502),(819,1237006),(822,3187043),(825,3186983),(828,1094477526070321287),(832,1053968771003842574),(833,12483526678),(835,34458075451054643992690706),(842,3187015),(844,132502963167313),(846,15052993570294320398402),(847,3285347),(848,1094504467595583690),(849,828762948696744074),(852,1040432681274704047),(854,3285353),(855,1090000867430719627),(860,8523350641186648252554),(861,122408203798455938494070850),(862,8929278100446426693682),(864,123616834470152191827386402),(867,136905372663961),(872,47834259341382),(873,58830785011792),(878,32040223802814887383883786),(894,75264192524140601371189414),(947,8929061901822569136274),(963,138550948364305),(1026,136349106503695),(1027,131951059410991),(1028,62128917135430),(1038,483350),(1041,6899883972134162595865),(1042,62126769504273),(1046,544999334170386520),(1047,1135035761441079388),(1050,12282380438),(1054,102264984453263),(1055,483342),(1056,1058448728514674830),(1057,123157583757359),(1058,828762948495417479),(1060,1094478076094898346),(1061,62126769504303),(1062,1080949679992873053),(1063,8301958157414907936913),(1064,12415672368),(1066,4464621021529241034800),(1067,1040432681273663534),(1072,68723839295544),(1075,1044962122311065775),(1076,1121523864993988761),(1078,1040432126820360252),(1082,102814874558598),(1083,56631426211878),(1087,1058448728581857422),(1088,1040432131183337622),(1089,1121530462063755417),(1091,14315123807345938333762),(1093,136903694680231),(1096,1058448728581857446),(1097,1062978718233223343),(1099,1094504467595583658),(1105,1044962120432017583),(1106,1040432130981970062),(1107,96218407903247),(1112,5838954551),(1113,544997684231585830),(1115,842269899086766219),(1116,132505111232679),(1119,1139547610426065079),(1120,7584096344),(1122,138554573168849),(1124,6494024117452704669832),(1126,1135039612953501872),(1130,1139543209359646895),(1133,1053908840372183095),(1134,563016481592983602),(1135,12684107832),(1136,136349642858551),(1138,828762948562706598),(1140,1035930174715650106),(1142,563016481593065532),(1145,463924642386993199),(1146,129207784136843),(1147,14757656497436332810258),(1149,66524816007216),(1150,544997684231733304),(1151,1139543212648317098),(1153,139102985822269),(1155,517967838720778295),(1157,129207784399023),(1158,517946946456313882),(1160,66524816048183),(1168,116010826260627),(1171,1080959577744744497),(1176,16175169744),(1178,6752183927553227538483),(1179,9298280542513307254996),(1180,623996742129952878801927929912),(1183,794701),(1184,132506252378321),(1185,1058470169729523858),(1186,1094477526070509718),(1187,1094477526070542490),(1188,222108463186019),(1192,119311374540934),(1195,1089973376687415471),(1198,563016481593032760),(1200,30226244881179669325561862),(1202,127007620407462),(1205,5838954521),(1208,1080990361923018823),(1209,563012083009732682),(1210,1121528813870252208),(1212,247614305056154502556540813318),(1213,56630755123222),(1215,1094478076094898330),(1216,123709622419609),(1220,7181451306),(1221,213009),(1223,68725986902042),(1224,131953878499375),(1225,385050),(1226,6174687291),(1229,62129655578721),(1231,15503999174),(1232,133606435250374),(1238,48384350666807),(1239,9298226493270062104711),(1242,5838921754),(1244,63228831531095),(1245,517967839056322615),(1246,8120967241),(1249,16175169617),(1251,544997684231815238),(1253,12282175623),(1254,63227824889878),(1255,8389402712),(1257,1269782),(1260,63227824889926),(1262,1044962122311344342),(1264,72539681625894416395173932),(1267,5838921742),(1276,47832514355250),(1277,76170444040871572367687828),(1278,9298280542513307295960),(1280,544971292731039759),(1282,136904768684199),(1284,3689745179342975287321),(1286,56630755123282),(1287,1135044011537268920),(1290,136904701657304),(1292,138550948364335),(1293,8966176093294126874824),(1296,4027015210),(1297,9150422813657874776121),(1302,8389402704),(1305,9298276039463033012434),(1307,7584096348),(1310,127008761258150),(1312,6973711533054597242934),(1317,66524816048153),(1319,2028448957264014187361744988528646),(1328,797233348828725264),(1332,1121528814205984976),(1333,129758144512204),(1337,108807788399861599707005000),(1339,136901480038550),(1340,851278747542053002),(1344,68723839295536),(1345,119302850658359),(1346,483345),(1349,8966176069101917806726),(1350,35737819283481),(1351,101167352135815),(1354,960679253106959632739512737826),(1355,7181402194),(1356,11812519951),(1357,1094503917571096746),(1358,571964872399149121081144975408),(1359,66524815949849),(1362,1044959372725772352),(1363,8633918497494601515146),(1364,101167352119471),(1366,136904768684215),(1370,116004383023126),(1372,68727597441077),(1373,5838921757),(1375,133605831123122),(1376,563016481593114706),(1380,66497229585940075653529739),(1381,15089828501748159987722),(1383,309521584144435491191459954722),(1386,63227757674522),(1387,2028456387322249135360833805762570),(1390,129207784259722),(1392,117269494144196338226946082),(1394,32040297801453765893636102),(1396,11878801464),(1399,15089733908562725429258),(1401,12027736550504988753992),(1402,1134990677303287855),(1403,972878135564640406),(1405,8892267492866079768721),(1406,1823994135250690054),(1407,123709890822301),(1408,8389279773),(1410,63228093325338),(1411,66526292623385),(1413,563012083009781840),(1414,122105197422654854925770786),(1417,237582),(1423,1135039063265132748),(1425,133605831155925),(1426,563013182588420181),(1427,76171477315286115515269330),(1429,247614305093043486554576797702),(1430,30226355602178159979806738),(1432,132503433502859),(1437,1089974476467519658),(1438,309519165997517732023196090402),(1439,30226355602178159979806743),(1445,48384350699527),(1449,110016824881923523581935690),(1451,270248416523952154),(1452,1116971876116463632),(1453,1135044011537080521),(1455,1040428282691068039),(1458,117659959230478),(1460,136351656902713),(1462,16711876725),(1463,1139543212648169648),(1464,1058449279075868826),(1466,8633913992245169733770),(1467,127558852821167),(1469,8117414157133615882380),(1470,76171292834334579537576138),(1471,127005405601962),(1480,1035945567408619534),(1481,138550948364315),(1483,1040432681274695830),(1484,517972787932618802),(1491,14351864157160289263626),(1492,1089973376754573487),(1500,56630687957006),(1503,385046),(1504,3691372569),(1509,5838921775),(1510,1425434),(1512,1425430),(1513,1237039),(1515,56630687907854),(1517,163425616307353245215308726278),(1518,9298212957725321977899),(1519,824256600088977543),(1520,1135043461848514738),(1523,1040455773099180166),(1524,126458199072832),(1525,1094503917638443174),(1526,1058448728513847352),(1527,12416573610),(1531,1085495068646342832),(1533,7181303878),(1534,7181303822),(1535,13355270158),(1539,53198639723788536736989320),(1540,30226355597674560419545094),(1541,76171219011303095710113958),(1542,1058470169796796554),(1543,123709286932626),(1544,96768768483463),(1545,123709286916241),(1546,96768768532615),(1547,1116992773616238712),(1549,96768768688143),(1552,128655344214191),(1554,134705611301043),(1562,136904701657263),(1563,1040455773099253926),(1564,963886882651439303),(1568,9150548930945954291766),(1572,94012271190042),(1573,131955691233424),(1575,138554169589835),(1581,15637799054),(1582,1135044011470176432),(1586,8965964399368870273158),(1587,57181517570086),(1588,96768767614991),(1590,1135033558256771143),(1591,63227757641750),(1593,9298276032309361516649),(1595,6510280721),(1596,9150639029324163661929),(1597,9298122849998177460310),(1598,9298249001915302977622),(1599,1058449279075877039),(1603,8892389116999019921579),(1604,9298276039463032807607),(1605,76171477315285562806436023),(1611,30225396254380090710122506),(1612,9150404784419448447030),(1613,9150675031733708955702),(1614,63227824889881),(1615,544999334170386488),(1616,123615100178949695544115210),(1618,129758144512209),(1619,1094477526137757831),(1622,544998782669103126),(1624,101167351849095),(1626,136901480022191),(1627,1044962122311319761),(1630,1040432681274720431),(1633,1121528813870309527),(1635,100617059246230),(1639,117659959230487),(1640,127005875183763),(1642,66498447197151379519078544),(1645,963872585039691799),(1647,1053942373731975182),(1652,4966629423),(1653,56630687907887),(1654,47832514355238),(1655,16616688737389692021116073640659664902),(1658,138554573168781),(1667,1099011913835569335),(1669,11207565354),(1675,1139547609419432119),(1676,1040432681274515591),(1677,837770698042949747),(1682,1040455773099180175),(1684,824255500577259655),(1690,1121529913650503855),(1693,136905372663992),(1706,508963388580306958),(1709,14361845782),(1710,8121000024),(1711,1269807),(1712,68727195131991),(1713,8523413693229625106566),(1714,63779392643122),(1716,1121524412534620214),(1717,1058448729051627695),(1718,3154329622),(1719,3288653839),(1720,282270278373146871828672757766),(1722,842273747645841542),(1723,757657087291571744494617780242),(1726,9298217461878128607386),(1727,391858252591349782),(1728,1269911),(1732,68727194968093),(1733,132506654728362),(1737,1085496718316232879),(1741,3154460710),(1743,5838856217),(1744,100617059180686),(1745,100617059221646),(1748,9187451410349575798929),(1752,6752183906659150979086),(1756,62870636662092568835793031),(1757,53331682877454),(1759,53332220239894),(1762,9150404794861318774800),(1766,5369282607),(1787,132503433502890),(1793,12483518599),(1794,102266795638811),(1798,5838684179),(1800,136905372655769),(1801,132506654998704),(1804,127005875183766),(1806,55616380669045303061651592),(1811,824194469963718682),(1814,63229100089386),(1815,1515542),(1819,128108541304966),(1833,131951059394602),(1834,8633859946850014077069),(1836,9298240006267967332527),(1839,136905372663991),(1840,68727060914274),(1843,1085463728604979342),(1845,14429905049),(1850,8965964399369407144070),(1854,136904701427887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084175 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333c6258c0b17a1 0x74c0ec8aad126e 0x19c27d84e503c2 0xae015801d0122) (w 0xcb41a28b5f00d9 0x1fe27285110a6e 0x2c7c50a8a990d01 0x7840e981d900fe)) (q (w 0x2d6c01583e507b6 0xef400e84e50122 0x35843fe402b89f6 0x13ec69d407f8fe2) (w 0x37402840918056 0x75c32e40938612 0x13ec01580bf8c4e 0x1e8c281841e81a3))) (q (q (w 0x1eac1fc8d610b96 0xac31285e3003a 0xbc02f809109f6 0x1a02069c4e501a2) (w 0x139411980731a4a 0x16040098ca503ae 0x16d42d78237047a 0xac313853b077a)) (q (w 0x1fa069c0d309f6 0x24400e80d3083e 0x1394068802f00be 0x3442a8851081a3) (w 0x34627d802b0c4e 0x1c0c3c180e908b5 0x4c09785b5047a 0x35fc56a40d38a76)))) (q (q (q (w 0x1e0c074814507f2 0x32a085c05f0e06 0x189c272825701d2 0x1b720a5c4fb0056) (w 0xb5c56a804d04b6 0xbcc585814505b2 0x17c0a587010e2e 0x84408e80d3042e)) (q (w 0x14ec2da810b0b5e 0xef427d802b0c4e 0x34412b801d025e 0x136033809109ca) (w 0x29c1dc8dcd0189 0x154429d83bd09ca 0x24427d802b0c4e 0x189c0eb81b7005e))) (q (q (w 0x139402684fb0056 0x189403c804c8123 0xc2203cc4fb0056 0x6c03c806f0122) (w 0xac312804d0bf6 0x13ec27b801d00ce 0x16d44c8402b89fe 0x143c4528013100e)) (q (w 0x177c02e82710af6 0x5fc607883d02aa 0xcac1cb83a316f6 0x6c27f84f7077a) (w 0x7430383f71282 0x1e42026c4e50056 0x16d43fe87a51502 0x9c415181e5046e))))) (q (q (q (q (w 0x4c406b8c0f0bbe 0xc941b2803d19aa 0x1bc27d83bd009a 0x13dc27f801b0612) (w 0xac3038941118a 0x49c183403d803a 0x1834220832d1146 0xc5413f82bf10aa)) (q (w 0x87c2d982130452 0x8dc129828b0a76 0x46c2ef82a303ca 0x38407d8051181e) (w 0x13ec27b83bd15ee 0x44c00d825709fe 0x2504015815f0a76 0x303c2f7404d89ca))) (q (q (w 0x69c09a89fb01ae 0x1bc12b803d009a 0x13dc27f801b0612 0x1394015801d0c0e) (w 0x2e4c43086e0807b 0x8a418a81a7048a 0x57c272801d04ae 0x250401e82af0582)) (q (w 0x13dc00e830900de 0x59201ec01b09fe 0x173c582825b097a 0x1b942f282f3028a) (w 0x1bc436d86f70dc2 0x1361fc86f50dc6 0x20fc18a8a9d0f29 0xac1de8245024e)))) (q (q (q (w 0x57c03e84e504ae 0xac2728257009a 0x250402f8229003a 0x37c66f403d807a) (w 0x137c50d404d81ee 0x1e1c37b40518a1a 0x24598801280bb 0x38407f80fb08b6)) (q (w 0x312c27f84fb15ee 0x95c0a283930dae 0x19e272803d150a 0xee41db8b3f0315) (w 0x1e2c39d86e100fa 0x139412b83bd00ce 0x381201ec03d081a 0x1f4033c1a713ce))) (q (q (w 0x1be01e84e504ae 0x1bc37088b10dbd 0xf62728257007a 0xbc15a8a01019d) (w 0x17a037c6df09ca 0x13fc27d8d6102fa 0x1b8a03cc4e5005e 0x1be01586f500de)) (q (w 0x4fc4b0845d087d 0xcbc19b84a90123 0x1bc1dc83b7031a 0x1bac01586f5077a) (w 0xbc36f80f70db6 0x2cac1db406f89ca 0x1dd44a0840d0772 0x3c407b80f50e72)))))) (q (q (q (q (q (w 0x2dc0c640a7877a 0x17c64d89610b9e 0x25e44a08051081a 0x1ce43ba87810eee) (w 0x29c1ef83bd1772 0xde40178337065e 0x67c14d405186e6 0x10344a040b78346)) (q (w 0x258402087e4818b 0x63409f84a7018a 0x14405b8337065e 0xef401783b7014e) (w 0x6341db84a90886 0xac037807d014e 0x741de84e5005e 0x7446281108083))) (q (q (w 0x11744b04051807a 0x1041b88050814f 0xef4037807d076e 0x1464d0805e8083) (w 0x6343ee89790121 0xcbc19b837906e6 0xedc0268bfd0342 0xef402081290772)) (q (w 0x1f401584e5005e 0x9ac411404180de 0xaf4656806f80be 0x1ec009409181d2) (w 0x1c8c4c581351afa 0x1b6439687190e52 0x35841fc803d1602 0x102a05bc01d00be)))) (q (q (q (w 0x18042188af701f6 0x13dc272801d01b2 0x10401584ff09f6 0x2de05b8941018b) (w 0x1a04067c0e11c31 0x1394377807d0316 0x2592068c041077a 0xfac35782e90546)) (q (w 0x3fc00482010996 0x107c2888cd11c32 0x358405b88c501a2 0x17c020803d003a) (w 0x1fbc54e8314816f 0x34600e8d55048a 0x262c09c80c50e69 0x1f406887fd1282))) (q (q (w 0x17c05b88030dee 0x2de01583bd003a 0x2443a8ac9128d 0x36457b80ff01f6) (w 0x13fc27d84f71282 0x316020803d0036 0x3ec3038c0f1a0d 0x314625801d09c6)) (q (w 0x316020803d0056 0x38457b40b7816e 0x2dc373807d0316 0x139402084ff09f6) (w 0xd942db83ea816f 0xee46528aa50742 0xfe41de85cb0a06 0x1ea42f284e50f36))))) (q (q (q (q (w 0x1e8c00e87ab0056 0x1b8c3d5807d1ac2 0x31402f80b70f36 0x9a05bc01d09ca) (w 0x1f40748b91177e 0x3163cd86e30e06 0x219c29b852f0a25 0xf427289450256)) (q (w 0x1f433380410396 0x3a45dc870c81a3 0x2dc1de80d10316 0x2fb434040d380fa) (w 0x1f2438382bd01a2 0x1f40b1801301a6 0xac02080c5007a 0x34605b84e5077a))) (q (q (w 0x1b9c37a80910dad 0x31401e80d109ca 0x13941de802b0082 0xb4432b403d816e) (w 0x79c031850b0d62 0x6940418087069a 0x107c3404091863a 0xf941de801d09ca)) (q (w 0x1b4c3f840b7807a 0x8dc2d9841f0fd2 0xf9405b83bd0122 0x1fa2048c01d007a) (w 0x7436987ef02fa 0xf9427f84fb077a 0x31e43f840c5807a 0x32942c0809081a3)))) (q (q (q (w 0x32dc06280d10123 0xf9401584e50a76 0x242069c5c7007a 0x35bc29340918b8e) (w 0x1fc43f385b5066a 0x139406280910d02 0x34c01e83e5077a 0xcb461b806c8123)) (q (w 0x24465b899f03ae 0xba036c3bd09ca 0x107a048c25702c2 0x31601e83e5003a) (w 0x34e0688c670fcd 0x16d206dc37701b5 0x36c06880d31ade 0x1fc01583bd016e))) (q (q (w 0xf41f2805f018a 0x30dc72a40d1803a 0x77405088c9180e 0x78c0eb83450046) (w 0x79c0688cb7133e 0xf41f084ff09ca 0xd341dc40a1818a 0x32dc4cf832d03ba)) (q (w 0x31e2069c3bd09ca 0x8dc2d985b50ac6 0x34c05b80d1069a 0x17c062807f0142) (w 0xac1de801d00da 0x15aa036c03d07ca 0x11842c18083192e 0x1f0c1bb8bfd011e))))))) (q (q (q (q (q (q (w 0x17c3cd8ab9018a 0x1f243e280910596 0x145403682570f96 0xac1de801d09ca) (w 0x1f0a036c03d07ca 0x1f2c3e28e61018a 0xf41f2801d09ca 0xfe456040a180da)) (q (w 0x1e3c0b080c2816f 0x2afc12a87a30a7e 0x1fdc60980b700be 0xf401584e50fea) (w 0x28600e80a100da 0x262404481e70245 0x1b401e83bd17fa 0x18ca036c0c50142))) (q (q (w 0xeda050c4c10b1a 0xcbc60489790106 0xde425840c3866e 0x4fc70640c58286) (w 0x4e4107806481a3 0x12bc31c83950b66 0x1a7432f84c10b1a 0xedc04186590ca2)) (q (w 0x1d143ed80d112c2 0x2dc02f850d0fd2 0xcbc19a83170a06 0x6742554065866e) (w 0x34406289610cb2 0x1fb4286805f07f2 0xcdc03287e30e9a 0x19618b8335065e)))) (q (q (q (w 0x51416c82f30f51 0x1e92069c02b0f2a 0x271c3c640db82ce 0xbcc06d410b8f22) (w 0x1b4281803d07ca 0x17c286810b1442 0x224c28180d3016e 0x4c462857b03ce)) (q (w 0x1941da83711b9a 0xf940368c13081a 0xef4015803d012e 0xb0465e4065803a) (w 0x140c2e8825501a7 0x36e036850d00be 0x36c0098b2d1b99 0x2e4c4dd8ad50f02))) (q (q (w 0x304c20685030f2e 0x1d3c3f283bd007a 0x143402f83f9003a 0x2cb41db40db80da) (w 0x36a085c0891b9a 0xfe4583871707a6 0x4c401850d00be 0x1943f2874f0216)) (q (w 0x304c206802b01a2 0x741de803d00da 0x1fbc636852281b7 0x1943fe80db18e6) (w 0xf41f2806d0a06 0x2cf2032c01d0056 0x14f44e385af0662 0x6b41ff88f681b7))))) (q (q (q (q (w 0x31f417f85cb0b9a 0x1f04286886d00be 0xa2c3cd8ab901b6 0x1cfc3e487c50596) (w 0xbc3e587bf0f5a 0x1034281806504ae 0xf41f2806d1826 0x7427283bd0056)) (q (w 0x1f1473087c280cb 0x139401e83e50a06 0x30206dc06d00ca 0xf41f084e500ae) (w 0x15e036850f0a26 0x26b4005846712c1 0x3061968345076a 0x185430c8467159d))) (q (q (w 0x30429b853b0b5e 0x34446d8ced035e 0x1fd43a387dd0f66 0x10341f080790ef2) (w 0xef4015803d1826 0x1b4032850f09ca 0x2f7c1a2402b81b6 0x42c0ed80131146)) (q (w 0x95407580d101b2 0x1e3c179814505ae 0x10343a387dd0f46 0xac02b801b02fa) (w 0x304c1f084ff09f6 0x144c27283bd007a 0x36c03680650a1e 0x3442c48a4e8057)))) (q (q (q (w 0xcbc19b8567076e 0x1f7c3f88bfb06ee 0x36c01587b50e92 0x1b4609840d0a06) (w 0x1941de803d07ca 0x159c04185848057 0xcbc19b8bfd01a2 0x1ff43fb8c4f17f6)) (q (w 0x1f2c3f2874f0f76 0x103428180650056 0xf41f2806d1826 0xae00e84e5077a) (w 0xf612f82b10091 0x17a024c2c10331 0x176c02f4057912e 0x1b62ef805e80cb))) (q (q (w 0x144a03cc50d00bd 0x175402f40c18b8e 0x36e135805e81b3 0x1442075c26d00bd) (w 0x28cc02f410b8b8e 0x46e4a2805e8223 0x17a091cb2700bd 0xfdc02f41278d42)) (q (w 0x52e591805e8253 0x17a0a6c5c70ecd 0x171c087415196fa 0x5562e389fc821f) (w 0x17a0adcbe100bd 0x286c02f415d9912 0x596653805e82c7 0x17a0b3c84900bd)))))) (q (q (q (q (q (w 0x322c02f416f836e 0x5d6683805e82e7 0x17a0bdca9b00bd 0x171c49c417d9a6a) (w 0x6062e38ba882ff 0x17a0c2cc6500bd 0x251c02f418d9cea 0x6de2e38956833b)) (q (w 0x17a0edca8b00bd 0x171c59d41e58712 0x7d65f5805e83e3 0x1af2104c97f00bd) (w 0x171c50742118b8e 0x8562e384088427 0x17a10ec4e300bd 0x5c402f421f8cf2))) (q (q (w 0x13e2e3804e82e3 0x17a111c25d00bd 0x171c08e40cd819a 0x82e2e3820a823b) (w 0x17a115c5c704ed 0x171c040416182c2 0x15602a805e8103 0x17a00dc01b00bd)) (q (w 0x3714371405f8122 0x10602085008123 0x192c09e81f30a0d 0x163c539413d8cda) (w 0x18d409e86b50ca6 0xbfc047413d85e6 0x1ab40d6850714e6 0x4f413186890d3e)))) (q (q (q (w 0xd4446e85cb0a3e 0x1dbc39c87750876 0x257415d85e50c26 0x23e07880f508b2) (w 0x273209ec9d9005d 0xbc3b6813d011e 0x25745b48459090e 0x2732047c4590c12)) (q (w 0x121424c802f199e 0x23e22c808f0efe 0x23e047801d0f01 0x140209ec2af12b9) (w 0x26020d6c9810366 0x7640d641b3909e 0xdc05180a900d6 0x1b612a806c8147))) (q (q (w 0x320d6c3f100c9 0xe4c0a1876d16d2 0x1dd408980e908d6 0x363bf876f0e72) (w 0x8dc3b58db90309 0xc4418a886105d6 0xdc0d9813283e7 0x36e443a800901ae)) (q (w 0x92c0158193116e 0x5145ab8686806f 0x1dac54082f30a7e 0x2ae40f982af006e) (w 0x3443bf802b0eea 0x743c0800d0dfe 0x1db40c984e5005e 0x2ae45868016801b))))) (q (q (q (q (w 0x50c07a86570eda 0x1d440448993177e 0x1ce43ba80d1001a 0x743c0802f0ede) (w 0x612006c4e50efe 0x5f40558c2102ee 0x140457f8b5f0076 0x34313802b0326)) (q (w 0xec6088368806f 0x140457f84e5006e 0x1daa01bc02b0326 0x2340bb883f030a) (w 0xdb405480ab00e6 0x64c2808aff006e 0x39f201bc24b0056 0x1ddc1258b5f12a2))) (q (q (w 0x116424c8ccf12f6 0x34272802f006e 0x62c01c8cce806f 0x34272802b0326) (w 0x3601b87510112 0x1ce43ba80170ed9 0x22400682370ede 0x2c7a006c0370ea2)) (q (w 0x55402d854f0216 0x23b41758046806f 0x1dac01b877f1932 0x12cc57f84d5132a) (w 0x35841fc85010ef2 0x1e04017800d011e 0x64c00e802b09ca 0x1f42728b64801b)))) (q (q (q (w 0xe600680378dbe 0x1b7c09284e5005d 0xee3bb877b001a 0xde0068191006d) (w 0x3d43bf80a70955 0x16c06883f91372 0x62c1a584e5005e 0x37c25984d715fe)) (q (w 0xec00680370082 0x23c39c87750eee 0x1dfc28380b68077 0x2b2c0c8820b0d66) (w 0x1e040178ccf1ac2 0x1ce400e802b09ca 0x48401d851d0ede 0x3436f898b0286))) (q (q (w 0x2023c00d01be 0x141c2e585d104fa 0x642548afd0d62 0x2ff41db80b10286) (w 0x4844c58629107e 0x1dbc39c86df01be 0x1dec00686df079e 0x6601d851d008e)) (q (w 0xee00680df00cd 0x1343bb832d00a1 0x1b7c1e78d550c52 0x24c2023c0df005e) (w 0xf24443404d8056 0x16643bc8cdf03da 0x192c023877b009a 0x69c05880f50286)))))))) (q (q (q (q (q (q (q (w 0x37c00e87810316 0x121c4c0802f070a 0x1dbc39c87750082 0x10600c800d0dbe) (w 0x2a5c28783f10221 0x1a72023c7790b46 0x50c32c81f908ba 0x69c1e180b101ea)) (q (w 0x1365dc83350316 0x152c2e181d103e9 0x1dfc023804d0eee 0x1b7c3b787390eea) (w 0x37c4a0834b0966 0x3436384e5005e 0x125c26884d70032 0x542023c04115fe))) (q (q (w 0x1ddc66f83b706e2 0x2741e7802f1772 0x1354023877b01be 0x3436f804109ae) (w 0x3601b80390032 0x6614b81b90529 0x30201bc5e300d9 0x7640ac8b7f03fa)) (q (w 0x2f9c0ff80c08073 0x30469240418012 0x11e117823303fa 0xc52026c1451219) (w 0x3dc6ad405b8522 0x306c1dd40678f5a 0xc6418b856d03ce 0x29a43dc406d863a)))) (q (q (q (w 0x5ac1de858111f6 0x157c18c8317076a 0x1b603682370f32 0x23e18c831719d1) (w 0x1b6036809d8026 0x15345bf8c8716ed 0x192425984aa814f 0x37e18d83190b2e)) (q (w 0x1eec18c8145131d 0x37e03687b301be 0x93c09a898b0dc9 0x37c3c28c7f16e2) (w 0x1e1206fc06d0f66 0x139c0b48d93009a 0x37c175806d0f66 0x33a43ab404d8f5e))) (q (q (w 0x13618c8317009a 0x1b627286d10f59 0xc6c18c8317009a 0x218401e8a80809b) (w 0xc74483403d85e6 0x5a403340df8636 0x37c48587848223 0x37e02681110216)) (q (w 0xc5c06f88f30ead 0x37e02687b1063a 0xc5c2948c690775 0x159a088c31d0632) (w 0xc5c29183b5037e 0x1343d8831d0632 0x1b42026c0df0f66 0x37e18d8319062e))))) (q (q (q (q (w 0x20243d784e500cd 0x1343da8319062e 0x19e1268232809b 0x37e0b480df0f59) (w 0x1742099c2eb1495 0x37e06f831b063a 0x44403e824f0dc9 0x1ed2088c7b10316)) (q (w 0xc6418b81111012 0x24d406f41118f5e 0xc7418b811101c2 0x2743d8804d0ede) (w 0xc54453818a813b 0x1ed473386e481bf 0xeec40483cd00e6 0x1ebc18c8317076a))) (q (q (w 0x1d5c026876f0396 0x1b2026c09d011e 0x13418d8319062e 0x7450a8122809b) (w 0xcf41c08007080e 0xe6c066817b0656 0xd12003c05100f2 0xe6c02b89af02d2)) (q (w 0x1e4003832700a2 0x111c61c4007803a 0x139430d816280af 0x1e402b80650246) (w 0x285202bc01d00a2 0x56a02bc05700f2 0xc9402b81230d72 0x74028807914d6)))) (q (q (q (w 0x186003812700c2 0x1e4030832914d5 0x5a42a6816280c3 0x741948151064e) (w 0x19600380610ae6 0x15c09181691871 0x15e032801d00a2 0xd7c0a881d117ed)) (q (w 0x14403c8325147a 0x1c0308573003a 0x622003c05700ca 0x3282028c0830286) (w 0x2bba02bc04d01c6 0x15c0c3818b027e 0x1e7c381822100a2 0x186026879d0e7a))) (q (q (w 0x35b2032c16909cd 0x70c009811b01c2 0x4d443a816517de 0x1e6083879080db) (w 0xa6c676804304f1 0x23e02689b513ce 0x155c01585410369 0x14042ad8afe813b)) (q (w 0xb1c00d84990c4e 0x41e5028232819b 0xac00d81910199 0xaac66740cd80ca) (w 0x189c065811181c2 0x1d7a091c1691116 0x25c419a884b01be 0x4141f8844317d2)))))) (q (q (q (q (q (w 0x333c006829704aa 0x6c15782c303a6 0x30a093c1690a1e 0x1fa43f783b10142) (w 0x62c21f84410fb6 0x58404940c392f6 0x384667883501d6 0x24e00d801d02d2)) (q (w 0x13d409485e30186 0x48c22c814b09fa 0x143c02f81a1024e 0x30e0b4801d019a) (w 0x1c3c3ee8a090f85 0x1f2c5048716824f 0x367c3b141298fca 0x25cc5bf87c50e22))) (q (q (w 0xddc4c481e70252 0x14da093c1a1024e 0x154416181c50dfa 0xe1428181268253) (w 0x48c0a4845913ba 0x5a42a8801d18ba 0x30c0948ccf1c5e 0x7462e8169019a)) (q (w 0x6c4d6800c8247 0x4a429b802f065a 0x11640e881690186 0x48c0ec81dd0c4e) (w 0x30c1268bd08187 0x48c0e881d90222 0x1c02061c169019a 0xacc17581350336)))) (q (q (q (w 0xc541898a81030e 0x342208be918da 0x250c4fd4123803a 0x3ac2088c2501ba) (w 0x74066833f054a 0x74400d80c3000e 0x123c27a84fd0c46 0x3760ec81dd0c4e)) (q (w 0x13d406e8123005d 0x189c311845909fa 0x7440ec81dd0222 0x1c0b480cd046e) (w 0xd2206ec01b0186 0x74c0ef836f026e 0x140457f855b0c4e 0xf443c641238056))) (q (q (w 0x62c40e897b00e6 0x48c22c8bbf0026 0x123c06c80928247 0x75c445862309ea) (w 0x333c53b82c30222 0x6c066812301c2 0x5a4061800701ba 0xb0c44581108127)) (q (w 0x53a06cc169199e 0x24c27e80d90196 0x2f4c41a4093819a 0xbc11180db0026) (w 0x5a4061809304ae 0x30e0b484e70127 0x67c02d8775002d 0x1345df8089044a))))) (q (q (q (q (w 0x179c2f489e0819b 0x69443b874481b3 0x9444ba40dd833e 0x1445d380c88247) (w 0x13cc27783c5024f 0x23d40874137809a 0xd3c5fd414b981a 0x53e02684eb0192)) (q (w 0x54600e8d610fdd 0x5563f387c109ce 0xd8205fc2c3017d 0x2b5a0b1c0730112) (w 0x6442804165809a 0x10f407484590e1a 0x12f426081650886 0x3443ed87450966))) (q (q (w 0x5a6580872b018a 0x160404e80af0fd9 0x5a425583710aee 0xac27287c107f2) (w 0x27608580b90fde 0x2a0a014c02913cd 0x12f4260850102ca 0xddc5a941698966)) (q (w 0x49e026812682d7 0x195a0bbc04d0d75 0x13432c417b809a 0x616026888682fb) (w 0x192a0cdc04d0d39 0x13432741a7809a 0x6e60268afc8367 0x33ba0dfc04d17b5)))) (q (q (q (w 0x1345d341c5809a 0x74e0268d7083a3 0xdea00bc04d002d 0x1340a041d7809a) (w 0x7b602681ee8283 0x65a03dc04d00f5 0x1341104197809a 0x7ce02681f683df)) (q (w 0x1a2000c04d0001 0x1340644069809a 0x1b6036819c809b 0xde30b8037052d) (w 0x532019c0e90065 0x8340df40c9839e 0x6fe1bb89890ace 0x37a0b8c8df02e1))) (q (q (w 0x1eac0e5888101c2 0x1eac0b8850f01b6 0x5763cb815d055e 0xc441758d5f0411) (w 0x5c63cb82af0f56 0x1e5c0b880950025 0x366a04ac2c302ba 0xc2c036815d83ce)) (q (w 0x4c04a816f035e 0x360410441718596 0x342c08d41f582e2 0x5c40b381e703ea) (w 0x274c0ce41678026 0x36c15380e103ca 0x256165809502ce 0x59e3c0809700ba))))))) (q (q (q (q (q (q (w 0x1c5a0b8c0951431 0x64c3e58393040e 0x4c127801b09ca 0x59c5c986f702e2) (w 0x29204ac0950516 0x2963c187a3028a 0x57c17988250dc1 0x57e11483110c16)) (q (w 0xe042bd884b00e1 0x80c0bc806b19ea 0x57c27081930026 0x272c29b85c3025e) (w 0x6c18481d903c2 0x7c658814d055e 0xc03980210046 0x380c00e802b000a))) (q (q (w 0x34a200fc4e504ae 0xc54010c013046e 0x95c09780239096 0x1ea423588fc80d7) (w 0x4bc01187a10e06 0x139412b82af1396 0x6540544023803e 0x2241128237124e)) (q (w 0x4c15581af03aa 0x2a6015884501fe 0x288c4b5853f0e2d 0x139412b80a900d6) (w 0x2a3c12a801d003e 0x8d40e3406b8046 0xb6c15581e701c2 0x1ea44598145035e)))) (q (q (q (w 0x2fa43c187a10f4a 0x8c547825500d6 0x116a011c01f09ca 0x29400380c901c2) (w 0x95c0028783004e 0x4a035c02309ca 0x2dd416d853f17ba 0x324156800704aa)) (q (w 0x73c00f80050006 0x8d2054c01d028a 0x1c5c00982f31892 0x2a407080ff1ada) (w 0x139412b801d0726 0x8c0a281cf003e 0x2dc00340a980d6 0x95c61b8b750a06))) (q (q (w 0x22400b40c989ca 0x1e540648013047a 0x1e2c39d87970f22 0x7c00e80030152) (w 0x8e0358023039e 0x8dc1148a8100b9 0x4c0e482331cce 0x8c00f801d03d2)) (q (w 0xc4c17f86528047 0x2b84010406b9572 0x2ae402881a700d6 0x1e0c3ca80d10016) (w 0x8c3c5873b0f2e 0x7c2728257003a 0x6c0c881308043 0x2a3c155822b03aa))))) (q (q (q (q (w 0x1416280ff0932 0x86c0a340238042 0x2a46cf87008153 0x139412b8023003a) (w 0x7c6d180a98026 0x30540db8092803f 0x7e00f80a90042 0x7c3c1896b0e05)) (q (w 0x7e27282570046 0x8606d8007154d 0x8e0b284c10955 0x131c221845f1656) (w 0x4d40a1802107f2 0x2c00180e91ada 0x85c3cf873d003e 0x1eac272879b01a2))) (q (q (w 0xa7a010c027003a 0x1ea4156811b0bca 0x84381805301fe 0x139400e87ab0f36) (w 0x2b92010c1cf003e 0x3142e8874d1ac2 0xfe46b285e501a2 0x2a607f8e1880a7)) (q (w 0x141c2e58d770ba1 0x5f40bd86b30d16 0x358406880c50df6 0xa2c062c3f91b3e) (w 0x147400f82cb0016 0x2a600e80a915ea 0x36c41578a950621 0x2c40a182ab034e)))) (q (q (q (w 0x2245df899301c2 0x2a43e5873f0f7e 0x73c272801d0016 0x30429c400b8042) (w 0x73c5cb8425004a 0x4c023823710a2 0x73c00f84e50016 0x2ba460a400b8042)) (q (w 0x5bc157811b0042 0x814005801f039e 0x2c00d800700da 0x572005c01f0006) (w 0x46c00d806d035e 0x17b2010cbd3003e 0x77c4e580ab0326 0x70c15582af03b2))) (q (q (w 0x29ac1ce89311ca6 0x2f4c10b802b003a 0x42c56e81e709ca 0x96001800b0042) (w 0x394c67a819302f1 0xcfc4e585c30bda 0x4ac1578a7905c2 0x1400182ab055a)) (q (w 0x85c00f802b003a 0x342c0f384e517a6 0xc56e81e7004a 0x1600580210216) (w 0x2334108804f0629 0x20d41558255055e 0x74002833f0386 0x8400584e517a6)))))) (q (q (q (q (q (w 0x9545cc8098800b 0x131407082ad198e 0x2b43e140218392 0x2346d040258f96) (w 0xb2c03c80250042 0x5840aa80050026 0x7400584e50a1e 0x7240334021803e)) (q (w 0x32c412688cc804b 0x4c00e8021004a 0x42c10f4021800a 0x7240108c0d1082) (w 0x7c00580050026 0x178c0d640038006 0x22002c82d141a 0x4b409880d70062))) (q (q (w 0x20c0d3400b831e 0x14842e6401f809a 0x96415882950032 0x29c085890a8033) (w 0x23fc6c5810a8043 0x5f40f7402583fa 0x39407187390eea 0xc60288bbf1782)) (q (w 0x61c043813f02f9 0x1dd40f780570316 0x182023c0510e72 0x13e08980470566) (w 0xa640d780df00c1 0xc4023801301ce 0x346a018c04f0226 0x4fc0d340478cba)))) (q (q (q (w 0x15c0c58187010e 0x2db42e6404f80a2 0x13c0d181a50e9a 0x116449f81ef030a) (w 0x15e23a846f08ee 0x62c40e80870001 0x262c123406780a2 0xc5433f814503d2)) (q (w 0x39408a81a70002 0x17342e583ff00ce 0x6a40d587431336 0x146c28b85150a32) (w 0x15e028828b00ae 0x1f6c0c483b10a45 0x172c3f18123094a 0x14546ae87df0dd6))) (q (q (w 0x2361de851b0a2e 0x6843a782830e91 0x2340f78185009e 0x31dc25a83bd078a) (w 0x273c27788c109e6 0xc449f806100ae 0xc608984e500ca 0x13e45f82c30501)) (q (w 0x15e4ba8cc3067d 0x622030c1390179 0x11fc72f408d8176 0xc4202bc0570362) (w 0x26613182b904f6 0x11a053c23d002d 0xb1427280650396 0x84a023c4e5005a))))) (q (q (q (q (w 0x2a627280650a92 0x12e40548a370e21 0x2a601880470c56 0x11c054804f0e2d) (w 0x1c42023c2c30062 0x28dc1de8459036a 0x13e25c8a2d139e 0x69c04383390775)) (q (w 0x14140b580b50d7e 0x1c4405c870f06ee 0x2a638b80510df6 0x230422c80bf1a2d) (w 0x24fc02787170152 0x852027c10b0e1a 0x123471b84571242 0x40c162884510d2))) (q (q (w 0x194023804f005a 0x1e0a023c03109ca 0x273c054404f828a 0x2ae386810b1182) (w 0x2bc51685811385 0x24fc38880a90972 0x2be386810b0e2a 0x1b042f482bb193d)) (q (w 0x66c05783cb10aa 0x1c2c38680ab08da 0x1c544de893f0df6 0x60c2518100815f) (w 0x37c3548af301c2 0x13418682370d2a 0x28dc460886d10aa 0x72c28e89bd0796)))) (q (q (q (w 0x66401c88d48177 0x2ec3888a2d0e2e 0x1c0c3858715015e 0x10cc2728065008e) (w 0x384a01cce6b0062 0xef41e686d7049e 0x2bc05d87110072 0x1c0c27280650866)) (q (w 0x11c73587150e16 0xe942e140398062 0x3843888dbb077a 0x2efc4c98237047a) (w 0xe40098089002e 0x39ac381870b0df6 0x14ec03440398062 0xad447d82370b86))) (q (q (w 0x13ac5924047877a 0x2ac2c080a90282 0x25d42e0810b0e1a 0xf141de893f0e16) (w 0x2a638a83cb0e22 0x8dc12780cd0025 0x1c2c38180470152 0x1c4437f893f0df6)) (q (w 0x2a61e686d70796 0x2360c381270119 0x1c541258c5b020d 0x1cc36b8185137a) (w 0x6244c581d10026 0x1bec38581871326 0x116420a8051127e 0xd3c0d3804c8157))))))))) (q (q (q (q (q (q (q (q (w 0x129c1da83b7002a 0x13cc05580af827e 0x1bec02880a909e2 0x2ba054c6ff0e16) (w 0x316c43440ab80a2 0x13c2057c073058e 0xb205dc4f30156 0x2982057c4e5015e)) (q (w 0x35bc11985b500b6 0xbd42838527035e 0xd3c1ab83b50946 0x28b4026814f137a) (w 0x5f40d386b30d9e 0x3cc07780730106 0x2ec0c381891316 0xc401c80a9005a))) (q (q (w 0x1054272843300ca 0x26a026c4f309e2 0x19240f381fd0b02 0x16e2598a4103e2) (w 0x173a05dc1b301f1 0x2cc1ff82d71206 0x21c02d876b0176 0x2ac3c081870312)) (q (w 0xb40268a2d00a2 0x19401880390152 0x12cc27984e50866 0x220c3a6404d89e2) (w 0x1734157860f0bc6 0x67c0d28739052a 0x16e27280650346 0x159c3c580250fb9)))) (q (q (q (w 0x128c12f89e10fca 0x172c2e6899b145a 0x6a40d5831f0eea 0x145c28a85190642) (w 0x105402d804d0a36 0x2a401684f109e6 0x10cc03280310072 0x35a42e1402589ca)) (q (w 0x79c03b404d8ef6 0x13b43c08b6f0136 0x16042e1804d0efe 0x2a4016824f0b82) (w 0x139421980650062 0x1dec1de83cd0dbe 0x13601c80250796 0x36433f86730031))) (q (q (w 0x83c154824700d2 0x1e942c8891111f6 0x85c3fd87df0e92 0x11c3904019805a) (w 0x387439987190e52 0x78c0f084e10012 0x11e1de824d0b86 0x11c06380210dc1)) (q (w 0x3840f38b13107e 0x32c2fa807300b2 0xef412685c318b6 0xb400c83cd077e) (w 0x16041e683bf078a 0x11b427740198796 0x1cbc42680608043 0x612023c7490fbe))))) (q (q (q (q (w 0x1660e8813708da 0xc401c80190151 0x19402680250866 0x14402c401989ca) (w 0x7c010819a80b3 0x61c043813f02fa 0x1f7c3a480590316 0xefc1e283cb0ff6)) (q (w 0x23ec371401f80a2 0x8dc1278b588043 0xb400c801f0b82 0x10cc01880390152) (w 0x13401283cd077a 0x384400cc4e500ca 0x19401880390152 0x36a200fc43309ca))) (q (q (w 0x22dc00480fd01ae 0xb40c78db9091a 0xf14046405989ca 0xc54157800a80b7) (w 0x1640c5823701c2 0x4d4120810f015e 0x1d2402387a500b6 0x123400f85690fbe)) (q (w 0xe4054802d0032 0xf2c1de84330062 0x1940268025078a 0x79c1a6400b89ca) (w 0x1e7200cc1890542 0x1d0400c823703ae 0x1dca00cc1450f9a 0x1943c48019036e)))) (q (q (q (w 0x194a00fc00b09ca 0x79c16d8261034e 0x21c1a682ef05da 0x1d0441f8e270106) (w 0x1dcc3ce81450f9a 0x139400580650032 0x13940058789003e 0x2c3c48145179a)) (q (w 0x2e4227401989ca 0xbec14387d90b9a 0x2c3404c82b90622 0x62c07281b90d16) (w 0x1ba438480570216 0x8f411d802d0fa6 0x1f343a08065042e 0x1e7414580190596))) (q (q (w 0x7e272800b027e 0x62400f8cb50025 0x56471687ce803f 0x239406087d103ce) (w 0x960de8d6b0276 0x173411385210375 0x2642f481e70c2a 0x19d43458b0d05ce)) (q (w 0x39418881b905d6 0x4c0168709057a 0x1f5c0c580e1004a 0x62409a813f003e) (w 0xb2c3e6874100ca 0x2c3ce828b0032 0x1d0400b401f89ca 0x2c272879d0f9a)))))) (q (q (q (q (q (w 0x1c2454f87d6804b 0x940098e6b196a 0x7c272800b0f3a 0xddc227856c803f) (w 0x7f411987d10396 0x2241a6801303ce 0x2c032801f00e6 0x113a00fc01909ca)) (q (w 0x1f441bb856d0382 0xd34119887f03ce 0xddc5ff402580e6 0x224406087d10a72) (w 0x113c0df40318382 0xc4085814b0fa2 0x940c580f301de 0x1dcc02882cb0026))) (q (q (w 0x2f040168708804b 0x7c3b98025042e 0x6400584e500ca 0x1dcc00b8842803f) (w 0xb404487091782 0x2c3e687410026 0x5e00f823709ca 0x6415781bd0cb9)) (q (w 0x7c11b8315002e 0x5e272800b0f3a 0x1f5c15781dd10d1 0x8dc3ce88fb062a) (w 0x2c00b8773003e 0x2a343ce401989ca 0x5c3b980190e12 0x1394005801f046e)))) (q (q (q (w 0xaf40138b688017 0x6609f8186802f 0x389a00fc00b09cd 0xb60a2802585e6) (w 0x3d400040318e06 0x1c0a000cd6500ce 0x20740a28ccf004a 0x8fc12b814712d6)) (q (w 0x9600f801d0016 0x170c0cd80a102fd 0x8dc107853b0cb6 0x2ae418a83110c2a) (w 0x11e42388c7b057a 0x1c1c39f87cb0f36 0x47400e802b0f92 0x201201cc00b003e))) (q (q (w 0x11ac074818b02c6 0x14455c8000808f 0x1c5c38185e501a2 0xe402386fb0e2a) (w 0x94165801d0516 0x5a42554001803e 0x3441d981930073 0x200c3a68c17100a)) (q (w 0x13146b08948809b 0x1bec38b81b9016e 0x10d400a804d08d6 0x62c0c38c6f0086) (w 0x4620802f199e 0x7c00e802b023a 0x2fc12b40018016 0x5600084590016))))) (q (q (q (q (w 0x1f4039881d0721 0x3a45df80130316 0x422c80bf002a 0xc405f8700802b) (w 0x7422c80150e2e 0x8a00ac001003e 0x344221873b12c2 0xe4c02183f903d6)) (q (w 0x1a0c01d818b010e 0x51c005802f023a 0x11a400f8ccf003a 0x2c00a802f08be) (w 0x2f0473e80128047 0xbc00e878118da 0x1f9a01dc32d0016 0x358400980331cfa))) (q (q (w 0x110c1968d9f098a 0xfe4221803b07f2 0x4011800b005e 0x7c0058015199e) (w 0x4c1e8870e8003 0x2efc6b0870100e6 0x1c5c37f88b10316 0x540178ccf0002)) (q (w 0x600f801d0016 0x6c3cd81330319 0xbc3e482570006 0x5600f80010016) (w 0x79c0c2858900c5 0xa408f81a70fea 0x50c0098805010e 0x61c00c8bbf0316)))) (q (q (q (w 0x3a401280471882 0x117c40187e30e9a 0x2c00a846b08d2 0x24a00ac01f003a) (w 0x5600a801f0002 0x8dc06585c30e21 0xc4c070860f032e 0x634175821d0622)) (q (w 0xac001801b0e06 0x1c5c37d870b0002 0x1c54012845d08ce 0x7400a800b0e0e) (w 0x37c3814023803e 0x4c04781af16d2 0x333c4f38bbf010e 0x9416580231882))) (q (q (w 0x5400587070002 0x6000801f0126 0x13bc15e809f0f95 0x1f243de879b139e) (w 0x464e80158016 0x9604f84ee8047 0x5623280010029 0x7ca019c2bd00dd)) (q (w 0x62c0c3820f010e 0x1e2415e83150622 0x1d0401180e90066 0x1f5c00587bd0f9a) (w 0xda019c0150f3a 0xee0008037956a 0x1dcc3eb82b7006d 0x8c0008ccf002a))))))) (q (q (q (q (q (q (w 0x560058033005e 0x2c00e895d0f95 0x6c46f818c8047 0xc3cd82bd0046) (w 0x2c01787c904ae 0x400a89cd0067 0x400a803301d2 0x1360fd87ec808f)) (q (w 0x23a202bc97b0eed 0x40a3844110c2 0x76a02cc2bd003a 0x6c001805911be) (w 0x4003816d057a 0x3a4003800100ae 0xcc0238007009a 0xea02bc001002a))) (q (q (w 0x1c02682b701da 0x40198057008e 0x140c17e4033802a 0x8c02f805500da) (w 0x95c3e1879b057a 0x8e005802f0f92 0xee3fa8d611005 0xbcc0f488570625)) (q (w 0x15c0b9879480af 0x1e5202bc77f1006 0x15c157886100de 0x1ea400e88030efe) (w 0x954411879480af 0x15c47082970212 0x13440180470f52 0xcc01180e9003a)))) (q (q (q (w 0x5a026c001002a 0x5e15e816d177e 0xfc406a81750cc5 0x10fc00782890836) (w 0x178c08c81170882 0x185c40e80190086 0x1540ab81870316 0x3c01b800c801f)) (q (w 0x4011804d002e 0xcc00a804700aa 0xbac0c68cda801f 0x5e667831110c2) (w 0x401180e9001d 0x1b72007c0150066 0xc341778045038a 0x51416b883f05b6))) (q (q (w 0x6bc12a80db0e02 0xabc15d8111054e 0x38438a86fb0e16 0x1c1c07a80f1199e) (w 0x1a00ac00b001e 0x664bd870d139a 0x4f4153825500a5 0x1c1c38a80011372)) (q (w 0x8e00787170016 0x6c0058015002d 0x333c07a80030046 0x7438b801901c2) (w 0x2c3838001003e 0x5600787030abe 0xaac36b82511171 0x333c15783bd079a))))) (q (q (q (q (w 0x94279871101c2 0x1c5400088c11b7e 0x74384800b0e0e 0x5e0078703001e) (w 0x1c3c0058d610e0d 0x5c38b800f002a 0x14240df4019801e 0x14405a897b103a)) (q (w 0x1c02011c3771696 0x3846678031043a 0x1ac3598ae10046 0x2d2c55c81a702fa) (w 0x41bb80b500a2 0x1c1c38a86fb0e16 0x64381870f0016 0x5400780170e2e))) (q (q (w 0x2c00e84e6801f 0x4c6d086e6802b 0x62c5df812100e6 0x29da00bc00b005e) (w 0x3c14e801701c2 0x540058257005e 0x6a00ac001193a 0x30c0074017801a)) (q (w 0x6bc14c4015802a 0x4a4007401981be 0x333c6df40238016 0x2c38380010046) (w 0x8e00a8709002a 0x20c0c4804b17ad 0x10041e28a0d07ea 0x25ec27784f301ea)))) (q (q (q (w 0x4011870d066a 0x2c38386fb0e16 0x3c06180150e12 0x4c14e88808047) (w 0x3d401880c50e02 0x27340708ccf01ee 0x1c3400e8717001e 0x400587071372)) (q (w 0x3c04980150046 0x3ec02040018046 0xabc4528d19172e 0x2c0c580df00e6) (w 0x2007c1cb0002 0xb040c040158092 0x1a6429340238002 0x862012c3351772))) (q (q (w 0xc600089e700e6 0x3c07082c1172d 0x3e00082170102 0x4019c0cf177d) (w 0x8a007c00f0026 0xde007810b1216 0x1ec020cafb0dcd 0x4005873f0f36)) (q (w 0xd4c20b89608087 0x3d45dc89b91aca 0x95402180dd19d6 0x22407080b1106a) (w 0xac04e8993177e 0x2c007801f023a 0x8a01bc0370026 0x13a011c01d1cb2)))))) (q (q (q (q (q (w 0x35d2021c2410b2a 0x38441a80430b16 0x4c4c98089177e 0x3c08580370046) (w 0x8e00f8003003a 0x1f0c71681e71bed 0x38466340378016 0x401b8043898a)) (q (w 0x2c007802302aa 0x40058040806f 0x940d7812a8083 0x8dc11d85c30082) (w 0x2efc03880e11b62 0x55401b80130112 0x7c015800b001e 0x2b43e240258046))) (q (q (w 0x201bc7c30f96 0x940aa80370086 0x74011800b001e 0x29c0384041803e) (w 0x1fc02080130112 0x55408e803701ba 0x2c0118025001e 0x32007c01f003a)) (q (w 0x8e086808913ce 0x963c088b10f2d 0x1eac07b807513cd 0xde005802f0f02) (w 0x1312020cd610ef1 0xba021c78101ee 0x92011c00b0046 0x1c72012c7810052)))) (q (q (q (w 0x12aa006c00d1b12 0x34422181690766 0xf40c8873b07f2 0xa4041804f010a) (w 0x3407b89e7136a 0xac000855f004a 0x8c009811d003a 0x7c007800b005e)) (q (w 0xdc61a803a801b 0xbc0118013003a 0x30400f800f0016 0x64401c4023801a) (w 0x344221872d0766 0xfe455d81a11ac2 0x2c08e802b0002 0x1044f3808301ee))) (q (q (w 0x3c017801f001a 0x8c0a840258016 0x3401287f70086 0x2c007802f003a) (w 0xc6b1400d803e 0x22c6d0400f8016 0x62c54081528047 0x191470c823701c2)) (q (w 0x7c00680070002 0x7402e8217004e 0x92c01a4025803e 0x7c003800f004a) (w 0x20740e6400f801a 0x3dc0c3804f0032 0x3400b800b04ae 0x3e0078019803e))))) (q (q (q (q (w 0x400780330025 0x2c0528256804b 0xce5e58016804f 0x95c0078013004a) (w 0x3e006801f0016 0x21c13d82cf03a5 0x279c4da89f90106 0xabc2f1882f0c6e)) (q (w 0x153c00b81490c42 0x134426a832b0936 0x3c24c85010966 0x2c12b802b000e) (w 0x3400d8191003a 0x1e42007c01f0002 0x1e343708125002a 0x174016800b04ae))) (q (q (w 0x7c00e800f0452 0x140bb86b0804b 0x271c31885030a16 0x1e5c03c83350a7a) (w 0x343c587950f1a 0x7c0058257003a 0x142c0be86b2806b 0x14406889c70022)) (q (w 0x1fbc3fe860b103a 0x3740068c6d1006 0x2c12b801f003a 0x8dc1578aa8806f) (w 0x20fa01cca8110c2 0xd401b803906c6 0x3c0128097002a 0x1e5a00ac55f0516)))) (q (q (q (w 0x740068095006e 0x2ae45704025803e 0x1e5404481a71b62 0xd63c5873b0f06) (w 0x2401f802503d2 0x3c407a883501d6 0x540098bbf01c2 0x34005800f04ae)) (q (w 0x562af801f0006 0x4420a817d03d9 0x1445fd80d1000a 0x1fdc305882f103a) (w 0x1d3c3f287ef0ffa 0x25463687971006 0x2c2878257001a 0x22002c01f003a))) (q (q (w 0x414008c0eb0046 0x1b4403e83f10dc2 0x1e3c19a837717ae 0x2c12b800d0f1a) (w 0x8e00f850f0006 0x42012c02d0451 0x4600f8003001a 0x7c00e800d02b5)) (q (w 0x8c0088024805b 0x14fc01a4011801e 0x2efc07080f101ea 0x140088013004e) (w 0xfc12a800b04ae 0x3ac00f80030012 0x3c00a850f005a 0x645e84003801a)))))))) (q (q (q (w 0x5c005825701ee 0xe00f800d0006 0xe001800d0185 0x3400080db01a5) (w 0x4840108804800b 0x70411980a3046e 0x3dc0c580730186 0x2c002802f002e)) (q (w 0x6c0c880030056 0x16006801f0002 0x406182c102e5 0x3400f8007003a) (w 0x26019802e800f 0x2c0028013000e 0x16006801f0006 0x143c10082c10d45))) (q (q (w 0x2c0b080db00da 0x242003c00d0002 0x56c12a82970242 0x1cc014850f0146) (w 0x40c8802b0316 0x1c017801701ee 0x14001801b0016 0x3e006801f003a)) (q (w 0x400784990061 0x6c0038017005e 0x2c001800d003e 0x1c0044001800a) (w 0x3400f801b000a 0x4009800b0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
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
  have u166 := (R Z3671 u206 206)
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
  have good : Claims4 f s2084175 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4166,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,Z2088,(R (R Z3013 u90 90) u114 114)⟩,⟨(R u15 Z314 15),(R u18 Z1302 18),Z2253,Z3546⟩,⟨Z547,Z1516,(R Z2487 u128 128),Z3924⟩,⟨Z722,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2753,Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z400,Z1375,Z2275,Z3644⟩,⟨Z597,(R u34 Z1724 34),Z2598,(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R (R Z2802 u86 86) u114 114),(R Z4073 u96 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1196,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3223⟩,⟨(R u65 Z440 65),(R u84 Z1428 84),(R u45 Z2337 45),Z3813⟩,⟨(R u15 Z632 15),Z1792,Z2655,Z3999⟩,⟨(R u84 Z950 84),(R u39 Z2014 39),(R (R Z2909 u119 119) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1254,Z2228,Z3415⟩,⟨Z512,Z1490,(R Z2378 u109 109),Z3902⟩,⟨Z700,(R u98 Z1829 98),Z2706,Z4029⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2055,(R (R Z2964 u123 123) u125 125),Z4147⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1077 18),(R (R Z2115 u97 97) u109 109),Z3071⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1308 18),Z2257,Z3559⟩,⟨(R Z559 u79 79),(R (R (R Z1548 u86 86) u90 90) u96 96),Z2512,Z3931⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1910 34),Z2761,Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1158,(R u98 Z2158 98),(R Z3123 u128 128)⟩,⟨Z404,(R Z1391 u123 123),(R u45 Z2294 45),Z3726⟩,⟨Z612,(R u98 Z1739 98),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3953⟩,⟨(R u18 Z896 18),(R u98 Z1950 98),Z2871,(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1208 u20 20),Z2200,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R (R Z1443 u90 90) u96 96),Z2343,Z3842⟩,⟨(R u45 Z638 45),(R (R Z1798 u97 97) u103 103),Z2678,Z4009⟩,⟨Z960,(R u39 Z2018 39),Z2920,Z4122⟩⟩,⟨⟨Z275,Z1273,Z2232,Z3489⟩,⟨(R u15 Z519 15),(R (R Z1499 u95 95) u125 125),Z2435,Z3909⟩,⟨Z706,(R u98 Z1839 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4033⟩,⟨Z1025,(R Z2059 u103 103),Z2969,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),(R u34 Z2122 34),Z3091⟩,⟨(R (R Z350 u79 79) u103 103),Z1349,Z2262,Z3613⟩,⟨(R Z564 u79 79),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3936⟩,⟨Z816,(R u34 Z1922 34),Z2776,Z4061⟩⟩,⟨⟨Z172,(R (R Z1179 u95 95) u119 119),Z2166,Z3197⟩,⟨(R u1 Z417 1),Z1395,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3773⟩,⟨Z616,(R u39 Z1752 39),(R (R Z2641 u119 119) u123 123),Z3958⟩,⟨Z934,(R u39 Z1965 39),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1227 84),(R u111 Z2207 111),Z3321⟩,⟨Z455,Z1455,Z2368,Z3854⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1802 34),(R u84 Z2682 84),Z4017⟩,⟨(R u84 (R u82 Z997 82) 84),Z2025,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4136⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1282 u81 81) u90 90),Z2239,Z3496⟩,⟨(R u15 Z525 15),Z1503,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3914⟩,⟨Z713,Z1852,Z2733,Z4039⟩,⟨Z1039,Z2064,Z2978,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1130,(R u34 Z2134 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z356,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2268,Z3637⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3941⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1936 98),Z2782,(R Z4065 u96 96)⟩⟩,⟨⟨Z185,Z1184,Z2179,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z424 1),Z1406,(R u45 Z2332 45),Z3795⟩,⟨(R u45 (R u15 Z622 15) 45),(R u39 Z1765 39),(R (R Z2646 u119 119) u123 123),Z3983⟩,⟨(R Z940 u20 20),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2898,Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1239,Z2223,Z3327⟩,⟨Z498,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2374,Z3896⟩,⟨Z681,(R u34 Z1814 34),(R u84 Z2692 84),Z4023⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2051,Z2958,Z4140⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1290 18),Z2243,Z3517⟩,⟨Z536,Z1512,(R u111 Z2465 111),Z3918⟩,⟨Z718,(R u45 (R u39 Z1867 39) 45),(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨Z1048,(R u45 Z2076 45),Z2992,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1070 u81 81) u86 86),Z2093,(R (R Z3015 u90 90) u114 114)⟩,⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1303 18),Z2254,Z3547⟩,⟨Z548,Z1525,Z2488,(R Z3925 u96 96)⟩,⟨Z723,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2755,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z401,Z1381,(R u45 Z2281 45),Z3651⟩,⟨Z604,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R (R Z2804 u86 86) u114 114),(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u84 Z1429 84),(R u45 Z2339 45),Z3816⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z1793 u97 97) u103 103),Z2664,Z4001⟩,⟨(R u84 Z951 84),(R u39 Z2015 39),(R (R Z2910 u119 119) u128 128),Z4119⟩⟩,⟨⟨Z244,Z1256,Z2229,Z3417⟩,⟨(R u15 Z513 15),(R (R Z1495 u95 95) u125 125),(R Z2379 u109 109),(R Z3903 u96 96)⟩,⟨Z701,(R u98 Z1836 98),Z2707,Z4030⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2056,Z2965,Z4149⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),(R (R Z2116 u97 97) u109 109),Z3085⟩,⟨Z329,Z1341,Z2258,Z3560⟩,⟨(R Z560 u79 79),(R (R (R Z1552 u86 86) u90 90) u96 96),Z2513,Z3932⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1911 34),Z2762,Z4057⟩⟩,⟨⟨Z139,Z1167,(R u98 Z2160 98),Z3177⟩,⟨Z405,(R (R Z1392 u95 95) u123 123),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3756⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2623,Z3955⟩,⟨(R u18 Z898 18),Z1955,Z2875,(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u84 Z1214 84),(R u111 Z2201 111),Z3317⟩,⟨(R u65 Z449 65),Z1447,Z2344,Z3847⟩,⟨Z650,Z1799,Z2679,Z4011⟩,⟨Z961,(R u39 Z2019 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4123⟩⟩,⟨⟨Z288,Z1274,Z2233,Z3491⟩,⟨Z521,Z1500,Z2446,Z3910⟩,⟨Z707,(R u98 Z1840 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4034⟩,⟨Z1032,(R Z2060 u103 103),Z2971,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1094 18),(R u34 Z2125 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R (R Z351 u79 79) u103 103),Z1355,Z2265,Z3632⟩,⟨Z565,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3937⟩,⟨Z818,(R u34 Z1924 34),Z2778,Z4062⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1180 u95 95) u119 119),Z2170,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1400,Z2329,Z3774⟩,⟨Z617,Z1754,(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨Z935,(R u39 Z1971 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1232 u86 86) u96 96),(R u111 Z2209 111),Z3323⟩,⟨(R Z483 u2 2),Z1464,Z2369,Z3866⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1810 34),(R u84 Z2683 84),Z4018⟩,⟨(R u84 (R u82 Z998 82) 84),Z2028,Z2946,Z4137⟩⟩,⟨⟨Z300,(R (R Z1283 u81 81) u90 90),Z2240,Z3498⟩,⟨(R u15 Z529 15),Z1504,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3915⟩,⟨Z715,(R u45 (R u39 Z1854 39) 45),Z2736,Z4041⟩,⟨Z1043,(R u45 Z2065 45),Z2989,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1132,(R u34 Z2137 34),Z3111⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2269,Z3639⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1937 98),Z2787,(R Z4068 u96 96)⟩⟩,⟨⟨(R u84 Z186 84),Z1190,Z2185,Z3220⟩,⟨(R u1 Z426 1),Z1407,(R u45 Z2333 45),Z3797⟩,⟨(R u45 Z628 45),Z1770,Z2647,Z3985⟩,⟨(R Z941 u20 20),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2901,Z4101⟩⟩,⟨⟨(R u65 Z233 65),Z1242,Z2224,Z3328⟩,⟨(R (R Z506 u66 66) u90 90),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2375,Z3898⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1826 98),(R u84 Z2693 84),Z4025⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2052,(R (R Z2959 u123 123) u125 125),Z4141⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1293 18),Z2247,Z3521⟩,⟨Z541,Z1513,(R u111 Z2466 111),Z3920⟩,⟨Z719,(R u39 Z1868 39),(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨Z1063,(R u45 Z2077 45),Z2994,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1072 u81 81) u86 86),Z2106,(R (R Z3016 u90 90) u114 114)⟩,⟨(R u15 Z317 15),(R u18 Z1305 18),Z2255,Z3550⟩,⟨Z554,Z1536,Z2499,Z3926⟩,⟨(R u15 Z735 15),Z1905,Z2756,Z4051⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R u45 Z2283 45),Z3697⟩,⟨Z606,(R u98 Z1735 98),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R (R Z2805 u86 86) u114 114),(R Z4075 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),Z1202,(R u111 Z2197 111),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1430,Z2341,Z3817⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1794 u97 97) u103 103),(R Z2670 u20 20),Z4005⟩,⟨(R u84 Z952 84),(R u39 Z2016 39),(R Z2911 u128 128),Z4120⟩⟩,⟨⟨(R Z268 u2 2),Z1259,Z2230,Z3424⟩,⟨(R u15 Z517 15),(R (R Z1496 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3904⟩,⟨Z703,(R u98 Z1837 98),Z2719,Z4031⟩,⟨(R u84 Z1021 84),Z2057,Z2966,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1083 18),Z2117,Z3086⟩,⟨Z332,Z1343,Z2259,Z3582⟩,⟨(R Z561 u79 79),Z1617,Z2525,Z3934⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z2767,Z4059⟩⟩,⟨⟨Z141,(R Z1176 u95 95),(R u98 Z2161 98),Z3194⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3765⟩,⟨Z614,Z1746,Z2624,Z3956⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z1959 39),Z2878,Z4081⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1215 84),(R u111 Z2203 111),Z3318⟩,⟨(R u65 Z450 65),Z1452,Z2345,Z3848⟩,⟨Z652,(R u34 Z1800 34),(R u84 Z2680 84),Z4013⟩,⟨Z962,(R u39 Z2020 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4133⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1277,Z2235,Z3493⟩,⟨Z522,Z1501,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3912⟩,⟨Z708,(R u98 Z1841 98),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4035 u96 96)⟩,⟨Z1037,(R Z2061 u103 103),Z2972,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1095 18),(R u34 Z2128 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2266,Z3633⟩,⟨Z575,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u34 (R u18 Z2551 18) 34),Z3938⟩,⟨Z821,(R Z1929 u166 166),Z2779,Z4063⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1181 u95 95) u119 119),Z2172,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z421 1),Z1401,(R u45 Z2330 45),Z3793⟩,⟨Z618,(R u39 Z1763 39),(R Z2643 u119 119),Z3960⟩,⟨Z936,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4095⟩⟩,⟨⟨(R u65 Z227 65),Z1235,(R u111 Z2214 111),Z3324⟩,⟨(R Z484 u2 2),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2370,Z3868⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1811 34),Z2690,(R Z4019 u96 96)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2029,Z2947,Z4138⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1285 u81 81) u90 90),Z2241,Z3505⟩,⟨(R u15 Z530 15),Z1507,(R u111 Z2462 111),Z3916⟩,⟨Z716,(R u39 Z1855 39),Z2745,Z4042⟩,⟨Z1044,Z2067,Z2990,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1135,(R u98 Z2145 98),Z3112⟩,⟨Z380,Z1369,Z2270,Z3641⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),Z2594,Z3944⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1938 98),Z2793,(R Z4070 u96 96)⟩⟩,⟨⟨(R u84 Z187 84),Z1191,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3221⟩,⟨(R u65 Z434 65),Z1413,(R u45 Z2335 45),Z3800⟩,⟨(R u15 Z630 15),Z1780,Z2652,(R Z3987 u96 96)⟩,⟨(R u84 Z948 84),Z2011,(R (R Z2906 u119 119) u128 128),Z4115⟩⟩,⟨⟨(R u65 Z237 65),Z1247,Z2226,Z3359⟩,⟨(R (R Z509 u66 66) u90 90),Z1478,(R Z2376 u109 109),Z3900⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1827 98),(R Z2694 u114 114),Z4026⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2053,(R (R Z2960 u123 123) u125 125),Z4143⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1297 18),Z2250,Z3524⟩,⟨Z542,Z1514,(R u111 Z2468 111),Z3922⟩,⟨Z720,(R u45 Z1872 45),(R Z2751 u125 125),Z4047⟩,⟨Z1064,Z2080,Z2997,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1074 u81 81) u86 86),(R (R Z2112 u97 97) u109 109),(R (R Z3017 u90 90) u114 114)⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1306 18),Z2256,Z3553⟩,⟨Z558,(R (R (R Z1547 u86 86) u90 90) u96 96),Z2511,Z3929⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1906 34),Z2757,Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),(R u45 Z2285 45),Z3703⟩,⟨Z607,(R u98 Z1736 98),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3952⟩,⟨(R u18 Z894 18),(R u98 Z1949 98),Z2859,(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1205 u20 20),Z2198,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R u84 Z1440 84),Z2342,Z3823⟩,⟨(R u45 Z637 45),(R (R Z1795 u97 97) u103 103),(R Z2673 u20 20),Z4007⟩,⟨(R u84 Z953 84),(R u39 Z2017 39),Z2912,Z4121⟩⟩,⟨⟨(R Z270 u2 2),Z1260,Z2231,Z3488⟩,⟨(R u15 Z518 15),(R (R Z1497 u95 95) u125 125),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3907⟩,⟨Z704,(R u98 Z1838 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4032⟩,⟨Z1023,(R Z2058 u103 103),Z2968,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1087 18),(R u34 Z2119 34),Z3087⟩,⟨(R (R Z348 u79 79) u103 103),Z1344,Z2261,Z3602⟩,⟨(R Z563 u79 79),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3935⟩,⟨Z814,(R u34 Z1917 34),Z2768,Z4060⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3195⟩,⟨(R u1 Z411 1),Z1394,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3771⟩,⟨Z615,(R u39 Z1751 39),Z2636,Z3957⟩,⟨Z917,(R u39 Z1962 39),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4085⟩⟩,⟨⟨(R u65 Z221 65),Z1218,Z2205,Z3319⟩,⟨(R u65 Z452 65),Z1453,Z2367,Z3849⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1801 34),Z2681,Z4015⟩,⟨Z963,(R u39 Z2021 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4135⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1280,Z2236,Z3495⟩,⟨(R u15 Z524 15),Z1502,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3913⟩,⟨Z709,Z1850,Z2732,Z4036⟩,⟨Z1038,(R Z2062 u103 103),Z2977,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,(R u34 Z2131 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z353,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2267,Z3635⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1932 98),Z2781,Z4064⟩⟩,⟨⟨(R u84 Z184 84),Z1182,Z2174,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),Z1404,(R u45 Z2331 45),Z3794⟩,⟨(R u15 Z621 15),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3981⟩,⟨(R Z938 u20 20),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2897,Z4097⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R Z2220 u123 123),Z3325⟩,⟨Z486,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2371,Z3895⟩,⟨Z671,(R u34 Z1813 34),(R u84 Z2691 84),Z4020⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2031,Z2948,Z4139⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1286 u81 81) u90 90),Z2242,Z3506⟩,⟨(R u15 Z531 15),Z1510,(R u111 Z2463 111),Z3917⟩,⟨Z717,(R u45 (R u39 Z1866 39) 45),(R (R Z2747 u119 119) u125 125),Z4044⟩,⟨Z1046,(R u45 Z2070 45),Z2991,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1150 u31 31) u151 151),(R u98 Z2148 98),Z3113⟩,⟨Z384,Z1370,Z2273,Z3642⟩,⟨Z595,(R u34 Z1721 34),Z2597,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R (R Z2801 u86 86) u114 114),(R Z4071 u96 96)⟩⟩,⟨⟨Z194,Z1192,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3222⟩,⟨(R u65 Z437 65),(R Z1418 u20 20),(R u45 Z2336 45),Z3810⟩,⟨(R u45 (R u15 Z631 15) 45),Z1781,Z2653,Z3995⟩,⟨(R u84 Z949 84),(R u39 Z2013 39),(R (R Z2907 u119 119) u128 128),Z4116⟩⟩,⟨⟨(R u65 Z238 65),Z1248,Z2227,Z3375⟩,⟨(R (R Z510 u66 66) u90 90),Z1481,(R Z2377 u109 109),Z3901⟩,⟨Z698,(R u98 Z1828 98),Z2700,Z4028⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2054,(R (R Z2961 u123 123) u125 125),Z4145⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1299 18),Z2252,Z3545⟩,⟨Z546,Z1515,(R u111 Z2470 111),Z3923⟩,⟨Z721,Z1888,(R (R Z2752 u119 119) u125 125),Z4048⟩,⟨Z1065,(R u45 Z2083 45),Z3003,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
