import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 33539064504349) (lf 68727597867123) (lf 141838208024582)) (node (lf 14161207443) (lf 15906480269) (lf 3326211) (lf 14161207443)) (node (lf 1318945) (lf 5503533082) (lf 136349643374616) (lf 1318945)) (node (lf 16174686353) (lf 16712016103) (lf 16174686353) (lf 16174686353))) (node (node (lf 13356032135) (lf 4026990624) (lf 16712130791) (lf 13356032135)) (node (lf 3691175955) (lf 696403) (lf 3211569) (lf 3691175955)) (node (lf 161631833481222) (lf 139103322218653) (lf 128655075131446) (lf 161631833481222)) (node (lf 4094074931) (lf 129207784521898) (lf 4094074931) (lf 4094074931))) (node (node (lf 11476787339) (lf 5973286983) (lf 136905775554777) (lf 11476787339)) (node (lf 3959660571) (lf 16443482325) (lf 3318163) (lf 3959660571)) (node (lf 1908921) (lf 123709890896033) (lf 2031736) (lf 1908921)) (node (lf 1515577) (lf 138554371817676) (lf 1515577) (lf 1515577))) (node (node (lf 26939175854093) (lf 1679437) (lf 68727262117948) (lf 26939175854093)) (node (lf 3394471143134332141588) (lf 8120901657) (lf 1179664) (lf 3394471143134332141588)) (node (lf 3288702989) (lf 57181517660198) (lf 138554572243056) (lf 3288702989)) (node (lf 32989308665882) (lf 1990771) (lf 32989308665882) (lf 32989308665882)))) (node (node (node (lf 9799024774) (lf 4094009373) (lf 68727597867093) (lf 9799024774)) (node (lf 10182981059645284720658) (lf 62128917192777) (lf 3244303) (lf 10182981059645284720658)) (node (lf 2214797329) (lf 8389402717) (lf 1277980) (lf 2214797329)) (node (lf 32439284424723) (lf 16712016073) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 13490135177) (lf 1679561) (lf 16577781943) (lf 13490135177)) (node (lf 450583) (lf 14228807826) (lf 3350935) (lf 450583)) (node (lf 12282290311) (lf 1135028616360984732) (lf 1523770) (lf 12282290311)) (node (lf 7852204085) (lf 62129722712109) (lf 7852204085) (lf 7852204085))) (node (node (lf 13624500363) (lf 14027399367) (lf 136905641107641) (lf 13624500363)) (node (lf 221203) (lf 5906251846) (lf 3309933) (lf 221203)) (node (lf 58827831877675) (lf 1013431976446263456) (lf 136354475212896) (lf 58827831877675)) (node (lf 66524279136281) (lf 62129722695729) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7674566190327676371080) (lf 6241787981) (lf 139104597410012) (lf 7674566190327676371080)) (node (lf 121506572181645) (lf 123709622493337) (lf 131951059927056) (lf 121506572181645)) (node (lf 11812552870) (lf 1108013067185963174) (lf 11812552870) (lf 11812552870)) (node (lf 103916399648923) (lf 63779392733234) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 4764852231) (lf 12685099164) (lf 139104933028083) (lf 4764852231)) (node (lf 116558702747794) (lf 132506252353741) (lf 3227941) (lf 116558702747794)) (node (lf 794657) (lf 8389369885) (lf 131951865233436) (lf 794657)) (node (lf 11289920815357093109778) (lf 59380809351210) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5033287691) (lf 1630279) (lf 66528306077753) (lf 5033287691)) (node (lf 1253401) (lf 7852466261) (lf 3293509) (lf 1253401)) (node (lf 15503515783) (lf 53332488683552) (lf 131953878499386) (lf 15503515783)) (node (lf 30790016974870) (lf 68727060930605) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 1171471) (lf 15638077641) (lf 1121531562716496056) (lf 1171471)) (node (lf 3959644179) (lf 5503500310) (lf 3342709) (lf 3959644179)) (node (lf 12550758539) (lf 194620672491619) (lf 133056342933606) (lf 12550758539)) (node (lf 11511308765289750364184) (lf 62129655578672) (lf 11511308765289750364184) (lf 11511308765289750364184))) (node (node (lf 5570224147) (lf 14027432139) (lf 1139544861982818492) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 136904298930329) (lf 100065759117336) (lf 8117414157133615939724)) (node (lf 1450033) (lf 1908841) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 134706483716275) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11208351879) (lf 4094107681) (lf 136355885498580) (lf 11208351879)) (node (lf 3691192343) (lf 123709085524113) (lf 3211559) (lf 3691192343)) (node (lf 123705863905425) (lf 139103322218709) (lf 102266795671606) (lf 123705863905425)) (node (lf 102266796662930) (lf 130307900137643) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 10403029131) (lf 13423403142) (lf 66528238960696) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 14832804051) (lf 3342667) (lf 7969714099905612644488)) (node (lf 1368201) (lf 123710025212113) (lf 1884262) (lf 1368201)) (node (lf 1107986675685277862) (lf 132507057873101) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 9731956875) (lf 7181279307) (lf 68727329235005) (lf 9731956875)) (node (lf 85772310036618) (lf 6510288969) (lf 83572547584016) (lf 85772310036618)) (node (lf 128655344099466) (lf 16242229475) (lf 136355146301546) (lf 128655344099466)) (node (lf 16711622809) (lf 132506990739664) (lf 16711622809) (lf 16711622809))) (node (node (lf 10403094675) (lf 14832771277) (lf 3162371) (lf 10403094675)) (node (lf 2147696662) (lf 6241738779) (lf 126454038577176) (lf 2147696662)) (node (lf 1369155862660481040) (lf 66528037642313) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 4094124085) (lf 1108019665060905138) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1138823) (lf 68723570860085) (lf 66528306159701) (lf 1138823)) (node (lf 12013756563) (lf 1712209) (lf 3350935) (lf 12013756563)) (node (lf 2214830105) (lf 1810525) (lf 138548666662936) (lf 2214830105)) (node (lf 1466419) (lf 136905372803273) (lf 1466419) (lf 1466419))) (node (node (lf 10268778631) (lf 4026925088) (lf 16712130743) (lf 10268778631)) (node (lf 188435) (lf 7718215763) (lf 3277107) (lf 188435)) (node (lf 1499303) (lf 139103053717661) (lf 131953610063926) (lf 1499303)) (node (lf 7852171315) (lf 1941613) (lf 7852171315) (lf 7852171315))) (node (node (lf 13624270987) (lf 7047028807) (lf 136905775456473) (lf 13624270987)) (node (lf 237595) (lf 16443416725) (lf 3309923) (lf 237595)) (node (lf 1908873) (lf 1013431976714764496) (lf 2064508) (lf 1908873)) (node (lf 3825655861) (lf 138554573168844) (lf 3825655861) (lf 3825655861))) (node (node (lf 114908697059465) (lf 5436448843) (lf 68726725247036) (lf 114908697059465)) (node (lf 3394471143134332141580) (lf 66526963769429) (lf 123154966773776) (lf 3394471143134332141580)) (node (lf 7315267629) (lf 57181517430822) (lf 136355683172466) (lf 7315267629)) (node (lf 32989308600346) (lf 64329148555315) (lf 32989308600346) (lf 32989308600346)))) (node (node (node (lf 1105927) (lf 8389107757) (lf 68727597867061) (lf 1105927)) (node (lf 86321931657363) (lf 62127843385361) (lf 3227925) (lf 86321931657363)) (node (lf 270361) (lf 6510321693) (lf 123155772080156) (lf 270361)) (node (lf 63225878470707) (lf 1925227) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1006739467) (lf 1745097) (lf 1117028513516142774) (lf 1006739467)) (node (lf 100615582834835) (lf 1744981) (lf 3178821) (lf 100615582834835)) (node (lf 15503646887) (lf 1835231) (lf 123157785346106) (lf 15503646887)) (node (lf 7852236853) (lf 68726792478797) (lf 7852236853) (lf 7852236853))) (node (node (lf 9887797121270329483274) (lf 14564270279) (lf 1121531563521933528) (lf 9887797121270329483274)) (node (lf 3959644171) (lf 48384015122454) (lf 3285391) (lf 3959644171)) (node (lf 58827831861259) (lf 1013430876934635680) (lf 138553498501216) (lf 58827831861259)) (node (lf 3825639449) (lf 62129722499121) (lf 3825639449) (lf 3825639449))) (node (node (lf 7674638256168252850316) (lf 7315529805) (lf 139104597409980) (lf 7674638256168252850316)) (node (lf 121508719730829) (lf 136903762026649) (lf 136349106503696) (lf 121508719730829)) (node (lf 11812552846) (lf 1044962122311188646) (lf 11812552846) (lf 11812552846)) (node (lf 103916399583387) (lf 63779392602162) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 4764917767) (lf 16912982202) (lf 136905641320661) (lf 4764917767)) (node (lf 1237015) (lf 123709085556881) (lf 3260709) (lf 1237015)) (node (lf 88521223381137) (lf 68725987057749) (lf 133051376877596) (lf 88521223381137)) (node (lf 102816619585683) (lf 59380809154602) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 2885902347) (lf 6912811079) (lf 66528305946681) (lf 2885902347)) (node (lf 119307280507029) (lf 5973385237) (lf 3342661) (lf 119307280507029)) (node (lf 127005875298439) (lf 53332488618016) (lf 136351925076026) (lf 127005875298439)) (node (lf 30790016876566) (lf 13429734148749316948012) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 1140973579) (lf 15638143177) (lf 1121530463204868280) (lf 1140973579)) (node (lf 3959644171) (lf 1777753) (lf 3252619) (lf 3959644171)) (node (lf 15772115115) (lf 194621209395299) (lf 136354877866086) (lf 15772115115)) (node (lf 12416639129) (lf 62129655382064) (lf 12416639129) (lf 12416639129))) (node (node (lf 3422773267) (lf 14832738507) (lf 1139544861982818492) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 136903761928345) (lf 102264782405656) (lf 8117414157133615890572)) (node (lf 3288702993) (lf 66528037642343) (lf 3288702993) (lf 3288702993)) (node (lf 103366643761306) (lf 135805995344051) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13355835527) (lf 4094042145) (lf 138554908754132) (lf 13355835527)) (node (lf 204823) (lf 132506252353681) (lf 3162411) (lf 204823)) (node (lf 88521156264080) (lf 123709890928797) (lf 1490998) (lf 88521156264080)) (node (lf 133053122240658) (lf 129758144512202) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 11476770955) (lf 15436669062) (lf 66528238829624) (lf 11476770955)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 3178833) (lf 7969822190145161576584)) (node (lf 1908903) (lf 123710025212065) (lf 1917034) (lf 1908903)) (node (lf 1107986675685277846) (lf 139104127639757) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 9731956871) (lf 7181262859) (lf 68726792364093) (lf 9731956871)) (node (lf 102265051635858) (lf 8120967257) (lf 85771570872336) (lf 102265051635858)) (node (lf 3288703019) (lf 16242262243) (lf 138554169589866) (lf 3288703019)) (node (lf 1531963) (lf 132506990739632) (lf 1531963) (lf 1531963))) (node (node (lf 12013707411) (lf 15906513101) (lf 3187075) (lf 12013707411)) (node (lf 2147696654) (lf 5570650139) (lf 128653061865496) (lf 2147696654)) (node (lf 1450129) (lf 136905372803303) (lf 1450129) (lf 1450129)) (node (lf 4094124077) (lf 1099011914909499570) (lf 4094124077) (lf 4094124077))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 66528306159669) (lf 1204359)) (node (lf 14161240211) (lf 62128917192781) (lf 3244301) (lf 14161240211)) (node (lf 2214830097) (lf 6510321749) (lf 100066027552796) (lf 2214830097)) (node (lf 32439284441139) (lf 16712081641) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10268844169) (lf 3758489632) (lf 16577880295) (lf 10268844169)) (node (lf 3691175943) (lf 942163) (lf 3309875) (lf 3691175943)) (node (lf 1368199) (lf 139103053652125) (lf 136351656640566) (lf 1368199)) (node (lf 4094107701) (lf 68727060930667) (lf 4094107701) (lf 4094107701))) (node (node (lf 11476885643) (lf 5973352521) (lf 136905641238745) (lf 11476885643)) (node (lf 3959660571) (lf 9003002018649834406036) (lf 3342691) (lf 3959660571)) (node (lf 1044936280432230536) (lf 1013431976714764448) (lf 128657893703776) (lf 1044936280432230536)) (node (lf 3825655833) (lf 1974385) (lf 3825655833) (lf 3825655833))) (node (node (lf 114910844559503) (lf 6241755211) (lf 139104664527069) (lf 114910844559503)) (node (lf 103914386186389) (lf 66526963769417) (lf 126453501706256) (lf 103914386186389)) (node (lf 7315365933) (lf 56631426072614) (lf 138555109113976) (lf 7315365933)) (node (lf 32438948806682) (lf 64329148424243) (lf 32438948806682) (lf 32438948806682)))) (node (node (node (lf 1543626759) (lf 8389107741) (lf 13724918087124272185396) (lf 1543626759)) (node (lf 117108525703317) (lf 62128917192721) (lf 3178789) (lf 117108525703317)) (node (lf 6509830169) (lf 8389369941) (lf 126454307012636) (lf 6509830169)) (node (lf 63225878437907) (lf 59930564976683) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 1812062219) (lf 1745101) (lf 2039929) (lf 1812062219)) (node (lf 100615582834823) (lf 5973385299) (lf 3227973) (lf 100615582834823)) (node (lf 12282290311) (lf 1843297) (lf 126456320278586) (lf 12282290311)) (node (lf 1499191) (lf 68726792478765) (lf 1499191) (lf 1499191))) (node (node (lf 112710479126669) (lf 15638012103) (lf 1121531563521933496) (lf 112710479126669)) (node (lf 221195) (lf 5906251798) (lf 3277173) (lf 221195)) (node (lf 1342104577746755594) (lf 1859683) (lf 128658296356966) (lf 1342104577746755594)) (node (lf 8120639541) (lf 62129454063665) (lf 8120639541) (lf 8120639541))) (node (node (lf 7674638256168252833928) (lf 5436448781) (lf 139104597278908) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 136904298930377) (lf 138548129792016) (lf 8117288054694580748428)) (node (lf 11812520078) (lf 1108013067185733798) (lf 11812520078) (lf 11812520078)) (node (lf 102816351084699) (lf 63228495937586) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 4765048839) (lf 16912982172) (lf 139104664576213) (lf 4765048839)) (node (lf 1677910035) (lf 132505178579089) (lf 3309861) (lf 1677910035)) (node (lf 123705863938201) (lf 68725987057741) (lf 136349911810076) (lf 123705863938201)) (node (lf 133603213631667) (lf 58830449360938) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 5033385995) (lf 6912794631) (lf 66527500640313) (lf 5033385995)) (node (lf 119309428007061) (lf 7852499029) (lf 3162439) (lf 119309428007061)) (node (lf 1450151) (lf 53332220182560) (lf 138550948364346) (lf 1450151)) (node (lf 30239925518358) (lf 13429788191944845393964) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 1140973575) (lf 8560262142083443769480) (lf 2072701) (lf 1140973575)) (node (lf 102814874558611) (lf 6510288981) (lf 3187075) (lf 102814874558611)) (node (lf 15771984011) (lf 133606435250403) (lf 138553901154406) (lf 15771984011)) (node (lf 16711622839) (lf 62129386946608) (lf 16711622839) (lf 16711622839))) (node (node (lf 5570453523) (lf 15906480331) (lf 2023647) (lf 5570453523)) (node (lf 2214813719) (lf 6241804363) (lf 1245208) (lf 2214813719)) (node (lf 7583703085) (lf 62129454243913) (lf 7583703085) (lf 7583703085)) (node (lf 102816283967642) (lf 1108019665061036242) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 11208417415) (lf 3825606689) (lf 138555110105300) (lf 11208417415)) (node (lf 1677910023) (lf 1080978823225868432) (lf 3244331) (lf 1677910023)) (node (lf 19596214316) (lf 139103322218701) (lf 123157516910646) (lf 19596214316)) (node (lf 133053390676114) (lf 129758144512170) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 13624254603) (lf 1646665) (lf 66527433523256) (lf 13624254603)) (node (lf 7969822190145161560200) (lf 14832836821) (lf 3244369) (lf 7969822190145161560200)) (node (lf 1515697) (lf 123710025179345) (lf 1966192) (lf 1515697)) (node (lf 1107986675685179542) (lf 139104396091597) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 79174434898054) (lf 1486246156249423882) (lf 68727262249052) (lf 79174434898054)) (node (lf 102265051635850) (lf 6510288921) (lf 100065222246416) (lf 102265051635850)) (node (lf 4094009387) (lf 1892455) (lf 133057014022256) (lf 4094009387)) (node (lf 33539064487963) (lf 132506990543024) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 10403111059) (lf 14027432077) (lf 3227907) (lf 10403111059)) (node (lf 2147663886) (lf 6174687258) (lf 131951596797976) (lf 2147663886)) (node (lf 1974449) (lf 132506789404873) (lf 1974449) (lf 1974449)) (node (lf 4094124061) (lf 1108019114164240562) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1204363) (lf 8389107765) (lf 68727329415253) (lf 1204363)) (node (lf 14161436819) (lf 62127843418129) (lf 3162383) (lf 14161436819)) (node (lf 270365) (lf 6510321741) (lf 102265050841116) (lf 270365)) (node (lf 63225878454323) (lf 16175145161) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 110511187435657) (lf 178126521466952) (lf 16577880247) (lf 110511187435657)) (node (lf 188423) (lf 679955) (lf 3211577) (lf 188423)) (node (lf 1892519) (lf 1008927826794610844) (lf 138550679928886) (lf 1892519)) (node (lf 3825639445) (lf 62129722712141) (lf 3825639445) (lf 3825639445))) (node (node (lf 13624369291) (lf 7047094345) (lf 136905641238713) (lf 13624369291)) (node (lf 3959644179) (lf 5973368855) (lf 3244397) (lf 3959644179)) (node (lf 1400875) (lf 1013431976714698912) (lf 131956428636256) (lf 1400875)) (node (lf 8120639543) (lf 62129722695761) (lf 8120639543) (lf 8120639543))) (node (node (lf 114908697043081) (lf 5167996941) (lf 139104664395965) (lf 114908697043081)) (node (lf 121506572230797) (lf 136904298930389) (lf 128652524994576) (lf 121506572230797)) (node (lf 96768433111182) (lf 1108013067185963206) (lf 96768433111182) (lf 96768433111182)) (node (lf 103916399648939) (lf 63779392733266) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 2617368583) (lf 139100906021021) (lf 13724936101522781667380) (lf 2617368583)) (node (lf 116558434312338) (lf 12396644407632368042000) (lf 3195173) (lf 116558434312338)) (node (lf 270353) (lf 8389369933) (lf 128653330300956) (lf 270353)) (node (lf 11289668611578937106450) (lf 59380809351242) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 2885804043) (lf 14228750536) (lf 66528306077785) (lf 2885804043)) (node (lf 100065692762246) (lf 6241853525) (lf 3260741) (lf 100065692762246)) (node (lf 15503646887) (lf 53332488683600) (lf 128655343566906) (lf 15503646887)) (node (lf 31339772796951) (lf 68727060930637) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 112159850864778) (lf 14564335817) (lf 1121531563521802424) (lf 112159850864778)) (node (lf 483355) (lf 5906153494) (lf 3309941) (lf 483355)) (node (lf 1342130966025822218) (lf 63229100089443) (lf 131956831289446) (lf 1342130966025822218)) (node (lf 8120639513) (lf 62129655578704) (lf 8120639513) (lf 8120639513))) (node (node (lf 3422740499) (lf 7315628109) (lf 139104060407996) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 123709622395033) (lf 85772107743256) (lf 8117414157133615939732)) (node (lf 11409866894) (lf 1108012517094375590) (lf 11409866894) (lf 11409866894)) (node (lf 103366643826858) (lf 135806129692899) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 10134610055) (lf 4094107697) (lf 139104933028053) (lf 10134610055)) (node (lf 1677910023) (lf 132506252353737) (lf 3326245) (lf 1677910023)) (node (lf 123705863938193) (lf 105181121531399715324264476) (lf 138548935098396) (lf 123705863938193)) (node (lf 133603213598867) (lf 130307900334251) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5033517067) (lf 1468229558448218118) (lf 66528238960728) (lf 5033517067)) (node (lf 6789122479188201341064) (lf 14564368595) (lf 3342663) (lf 6789122479188201341064)) (node (lf 1515687) (lf 123710025212121) (lf 1835104) (lf 1515687)) (node (lf 828762948696850582) (lf 139104396091627) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1215980696489771014) (lf 1663051) (lf 68727329366077) (lf 1215980696489771014)) (node (lf 102814874558603) (lf 8120901717) (lf 3219847) (lf 102814874558603)) (node (lf 129205167022219) (lf 15705358563) (lf 131957099724906) (lf 129205167022219)) (node (lf 136901614297241) (lf 132507057660081) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10134659219) (lf 13758980237) (lf 2015454) (lf 10134659219)) (node (lf 1812127759) (lf 6241804315) (lf 123155503644696) (lf 1812127759)) (node (lf 7583703057) (lf 66527500755017) (lf 7583703057) (lf 7583703057)) (node (lf 1548349) (lf 1108019665061036210) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355901063) (lf 4026990640) (lf 16712130803) (lf 13355901063)) (node (lf 3691192343) (lf 1728595) (lf 3309867) (lf 3691192343)) (node (lf 1368103) (lf 123709890863261) (lf 126456051843126) (lf 1368103)) (node (lf 3825639475) (lf 129758144315562) (lf 3825639475) (lf 3825639475))) (node (node (lf 10403045515) (lf 5436416071) (lf 136905775554793) (lf 10403045515)) (node (lf 1269787) (lf 16443449557) (lf 3178845) (lf 1269787)) (node (lf 1908913) (lf 123710025113761) (lf 1982578) (lf 1908913)) (node (lf 1107986125593821334) (lf 131957302051020) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1187857) (lf 13691871370) (lf 68727262249020) (lf 1187857)) (node (lf 102264984453258) (lf 8120901705) (lf 102264245534736) (lf 102264984453258)) (node (lf 4094042157) (lf 57181517660230) (lf 136355548954736) (lf 4094042157)) (node (lf 32989308665898) (lf 132506722107568) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 12013723795) (lf 15906611405) (lf 3293443) (lf 12013723795)) (node (lf 1745010702) (lf 6174621722) (lf 133051108442136) (lf 1745010702)) (node (lf 16174686353) (lf 16175145191) (lf 16174686353) (lf 16174686353)) (node (lf 8389107771) (lf 2007157) (lf 8389107771) (lf 8389107771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e22b3c24f045d 0x2fc0f84569819e 0x15b6067852a8ad7 0x10da2b7c35506cd) (w 0x130424a457186e6 0x89c2b9c11d0962 0x6fc09b81ba8aeb 0x15e60e081ba8aef)) (q (w 0xed424884d3098d 0x54c0b743b5823a 0x15f605485688af7 0x6ea2bfc1fd0a21) (w 0x33c07d45818126 0x44408784e28b07 0x161621a83d489c7 0x222c3c225066a))) (q (q (w 0x7dc2b54589832e 0x162e1db83d88ad7 0x121624284d30915 0xda2245c4d30959) (w 0xedc1cd44ad825e 0x163e10781f08b1b 0xd2205bc1d3016d 0x35c0044591852e)) (q (w 0xc64117459381aa 0x1c06d4595863a 0x4bc0df40db81ba 0x14740e3854881bb) (w 0x129c26b848e8b2f 0x12ac11344a7823a 0x47424184968b33 0x89c0d385728907)))) (q (q (q (w 0x125e2138476834f 0x11422b9c411089d 0x1140f7459b8276 0x54c1cf459d83e2) (w 0x168620883f68b3f 0x112a2d1c3550739 0xdb22d2c41f0822 0xdb22d3c12706fe)) (q (w 0x4bc0b745a9825e 0x7fc0fe85168b57 0x14b40fe850c8b5b 0xd8e1b983628b5f) (w 0xf7a0e8c4a703a1 0xf0a253c24f04a6 0x9ec1e045b184f6 0xf3a2d9c3df07b6))) (q (q (w 0x135423c45b586e6 0x474000848d0b6f 0x16ee0fb81f08b73 0x22dec1c70ab1) (w 0x140223cc47b08f2 0x118223dc1c5038e 0x11c1d045bf8802 0x10c1d04045808a)) (q (w 0x71c11240438082 0x170e1db839c8b83 0x17161ff81f708d9 0x171e210841f06b1) (w 0x1726213842906b1 0x5aa2e5c2bf0831 0x62c0f045cd826a 0xf5e1eb83be8b9f))))) (q (q (q (q (w 0x10f22e8c4010a85 0xe9423145d386e2 0x175e1d283d28bab 0x17661ec813f07b9) (w 0x8ba2edc2bf045d 0x106c22545dd85da 0x1786170843a8bbf 0x178e2258141089d)) (q (w 0x89c00085b70955 0x6140c485b88957 0xa5e14b822e8313 0xd122dbc19503e9) (w 0x11a2127c347049e 0x109c0df45e5857e 0xb041fa45e7832a 0x15ce20f85728bd3))) (q (q (w 0xff22f5c09b01f1 0x100421d45ed832a 0x944124836c8bdf 0x17ce1d2838e8be3) (w 0xa3c113848b0979 0xa9c15084aa8917 0xbbc174822e854f 0x5c41b883de8957)) (q (w 0x12f60e78225087a 0xa5a2eec2e70bb9 0x30c17f42978522 0x17de06080f88beb) (w 0x41626c810509dd 0x12e22e6c5cd02dd 0x412e84810952 0x12e60ca83f684bb)))) (q (q (q (w 0x17e61b3813b06dd 0x3f22fdc4750bc5 0x74c0de45fd80a2 0xcc2094c1290bff) (w 0x2b409446018612 0x12ce25982268253 0xd7a301c0a9059d 0x107c23b460586e6)) (q (w 0x182608c83488c0f 0x6c2305c0a901f9 0x3e2306c09f0392 0x4f40de460f8152) (w 0x184e04081ba8c23 0xe041b4813708a1 0x97c00182388c2b 0x186605481b08c2f))) (q (q (w 0x861b480210471 0xa0c1e7461b86ce 0x187e05482cc8c3b 0xbfa310c41108d1) (w 0x12c41134623819e 0x189620e83f48963 0x97a313c2eb089d 0x1261ce839b0092)) (q (w 0x1054314c31908d1 0x18b618483328c57 0x11da317c3ff0ae1 0x30c17e4631884a) (w 0x6ec00e81b88c67 0x1ee03d80908c6b 0x17b22d4c4290b51 0x107c2cd45ed884e)))))) (q (q (q (q (q (w 0x185621086148b37 0x223fc47f0001 0x11f400044818902 0x11f6246811c8003) (w 0x472246c48f0239 0x124c08e448f8922 0x47624a811c8923 0x12d2113c4af044d)) (q (w 0x1354243449389aa 0x125626a849a890f 0x2246c4d70919 0x134c247400189a6) (w 0x12462658490891f 0x11fa113c4cb044d 0x1304258447f8982 0x120625484808937))) (q (q (w 0x126a1ebc27b07ad 0x10e2254c2df05ae 0xf4422f84af842e 0x12d606785ea8963) (w 0xfda260c1fd0441 0x15d2265c2a9010e 0xef42ec44d3848a 0x135e1bb857489ab)) (q (w 0x18de230856b05f9 0x472252c47f0949 0x60c30646398952 0x18ee061860e8c1b) (w 0xff215cc2b90bd1 0xf6215dc3f70576 0xefc31443c18782 0x18a610584828bd3)))) (q (q (q (w 0x6f225ec2e10979 0x45c1a3463d8266 0xfe231fc31f0526 0x47c1b64641853e) (w 0x191602880fa8c87 0x17aa323c1490ae9 0x60c2bc46498186 0x192e21084768af3)) (q (w 0x18de31b818307d5 0x1936170809b0599 0x11b2327c2a505f9 0xe8c1e74651841e) (w 0x64004465388d2 0x16060c185808cab 0x12232bc3ff07cd 0x10a423b4659876e))) (q (q (w 0xecc24d84c88cb7 0xebc2ba44c982ca 0xe941e745758762 0x197e1df84688cbb) (w 0x113a330c37b0c35 0x198e23081c107fe 0xbf2332c1ff0445 0x7c2333c0c30622)) (q (w 0x23a334c0bf0306 0x19ae07980f100f2 0x8ba336c41908d1 0x17fa191c323064a) (w 0xaf42f245ff8256 0xe9422e45e58cda 0xece26383b28cdf 0xf6a263c2290091))))) (q (q (q (q (w 0x472338c3dd04a2 0xd5431246738416 0xd541cd4625884a 0x10f40d4840e8ceb) (w 0x4ac0de4677886e 0x9bc132838e8cf3 0x19f623283d88cf7 0xda233fc4010cdd)) (q (w 0x7c2340c36f049a 0xe72233c3f908ce 0x9cc02443ef87de 0x7d2341c3550cea) (w 0x60c0d846858336 0x1a2606b81f28d0f 0xa5c1a3468b82ae 0x15be212856e8d1b))) (q (q (w 0x102620584090ae9 0x18da347c46308c2 0xdf41e04637854a 0xef4336437d8452) (w 0x109c0ca81b88783 0x2f403b80908d23 0x1ec23340778176 0x7c06c82a90172)) (q (w 0x95411d8003000a 0x88200fc22b004e 0x53a03dc43b0b8a 0x11a2048c48f093a) (w 0x6740df40d9877a 0xd9c125861a837f 0xbcc175822e8477 0xaf413c856684ab)))) (q (q (q (w 0x8ac1c185de85d7 0xe0e0ec845085e7 0x8ea233c1ff0441 0x66a1bdc42106f6) (w 0x66e0f781f30106 0x125623e84950299 0x18f224ec2970b15 0x6540f84567815a)) (q (w 0x171609e83de8b17 0xfd231ec4110bc5 0x171422844cb8996 0x5e424684a08d27) (w 0xb24009823682f3 0xeec3364013859a 0x5d42414237845e 0x126c267840c8943))) (q (q (w 0x1a561ff84ca8cdb 0x16ea34bc4450995 0x60c1f645bb832a 0x133e24d84ce8d33) (w 0x8ba1e0c22d0781 0x1354117469b84f6 0x1a7611683be89ab 0xcd421e83cd0449)) (q (w 0x1a7e15282cc879b 0xb22329c3ff0ca5 0xdcc1ea46a1854a 0x1a962c481f08d47) (w 0x11a211bc595046d 0x9fc1ec46a78776 0x111423446a9845e 0x17121ecc3bd07b2))))))) (q (q (q (q (q (q (w 0x112c2288417052e 0x1aae21184768b8b 0x17e213bc277009d 0x83c28246ad86aa) (w 0xc2e184830b0a4e 0x58413682b3034d 0x14920b0c0e301c2 0x54c0fa41a7839e)) (q (w 0xace1aa83a084db 0x15d2357c14702d5 0x81c11046b186f2 0x6a423046b3839a) (w 0x11fa35ac2070442 0x8ba35bc0c9019a 0x88235cc31f0636 0x88a35dc1f90396))) (q (q (w 0xadc1fa46bd820e 0x16c0b646bf857e 0x1b0e1a683668d83 0x1afa362c17f02d5) (w 0xadc15446c786aa 0x1b1e21286c6856f 0x1b261ab83fb0855 0xe841ce827504bd)) (q (w 0x133e26786768d97 0x3ca33bc19703e1 0x19d203cc0f100f2 0x49c0b446758786) (w 0x7cc04181ee8d9b 0x1b4602780ec8d9f 0x178a369c0c301f5 0x195c225441b8836)))) (q (q (q (w 0x1b5603f80088caf 0x1a1236bc19907f9 0x62c1f5468582a2 0x6400d836e8db3) (w 0x61410181de8db7 0x1b7620884ca8407 0x9d61ce82750741 0x1b7e29480c10a11)) (q (w 0x1b8613a83c30739 0x127a371c1ff03bd 0x19520a6c14d08fe 0x19560b58169007e) (w 0x7cc372c1510011 0x7cc36786548dcf 0x11ac16084188d9f 0xaec20e46e988de))) (q (q (w 0x1a0411c46eb87ee 0x4f409b81688ddb 0x1bc6146853c8ddf 0x14fa379c29707bd) (w 0xd3c28f45d18ba2 0x1bde13f83be8deb 0x1b22365c1530d95 0xffc32046c9884a)) (q (w 0x8a411583288c83 0x1be60a986ee8653 0x1bde23586f708d9 0x16ca37dc2d30689) (w 0x5b237ec16902a6 0x1b0236dc6db0262 0x16c0b346ff824a 0x8ba380c17b024a))))) (q (q (q (q (w 0x5b2381c2930532 0x1b54382c017003a 0x1c1e23a81bd0372 0xc8c13c8595064d) (w 0x9a426942798582 0x11741e7815f034a 0x1b0a160c3d108be 0x1040ac43238462)) (q (w 0xdcc1e8415982da 0x8ac14b837c864f 0x11ac13c846e86fb 0x134e14b834284f3) (w 0x92e129824b0add 0x1b0e11c80050551 0xa721b2c34f06c9 0x5a214ec22b045a))) (q (q (w 0x1fc0ce40418082 0x11ca03fc1bd0372 0x1c261168319077e 0x13a020c04102d9) (w 0x3cc23780390502 0x12ac2c8470b81de 0x4ec0b6470d8452 0xe142d9470f827e)) (q (w 0x1c4e09383568e23 0x7c40f981510da9 0xf601e82768dab 0x192213bc41f0b41) (w 0x109435645a18206 0x7e00f83288d5b 0x15a194c0070d09 0x82000c0010912)))) (q (q (q (w 0x862b7842506aa 0x5a2244c34f06c1 0x172423b415982b2 0x14408f816c8adf) (w 0x1c56138825e8d0b 0x6f40db84270339 0x15541b98564833b 0x1c6624c81208e2f)) (q (w 0x158a33cc4290cf1 0x15622a8c55106e6 0xdba2a6c54d06e6 0xe5c1ed436f8dda) (w 0x158e0ca86ea87b7 0x12521cec1530739 0xdcc21c449582ba 0x1c6e21383f88ddb))) (q (q (w 0x654348801d0375 0x1c760fb81ee803b 0x106238fc2e10d3d 0x1a7637b86e90d3a) (w 0x6600c80170379 0x6e2374c48d0e31 0x1c8e2148721825e 0x1182392c12b06dd)) (q (w 0xcc2320c2fd0c82 0xb7c21b472785b6 0x6ca394c5750d62 0x6c2395c1c9013e) (w 0x11d436d472d8316 0x74c09181bc8db7 0x1044226472f88ea 0xe40274731883e)))))) (q (q (q (q (q (w 0x141a399c0f301de 0x26c27947358186 0x2a404d84f08e6f 0x1cee05481b28e73) (w 0x1cf60e2810b0441 0x1b62390c4750e41 0x65438d46d9854a 0x496092816c8e37)) (q (w 0x18a239fc3130935 0x12842684629840e 0xc5418984b28e83 0x6a43a0840c8e87) (w 0xc5618a873e8e83 0x5aa39fc3e100fd 0x32c23c474582aa 0x1d1e178844e8197))) (q (q (w 0x8821d9c48f0765 0xc6c381448f8222 0x12ac3a4c349068a 0xaec154474b8c7e) (w 0x144357474d87fa 0x1d3e028816c8d5f 0x59e028811f02cd 0xd2a3a8c0a508f1)) (q (w 0xe14229475385a6 0x3040f0445383b2 0x1d5e381834a8eab 0x1d6634682e70689) (w 0xd141a382e90e05 0x129c13f822e8eb7 0x31c065427f87ba 0x1d42065c47d018f)))) (q (q (q (w 0xc7c2ee44a78142 0xfa23a8c3470692 0x130c08e8351080a 0x1d7604381988987) (w 0xf723afc0310601 0xaf413f43dd876e 0x1d862ca834484ff 0x48c020c0410e0d)) (q (w 0x1d8e1a783ec8e0f 0x11fa3b2c12302b1 0x5042564767802a 0xe1c11744ad8852) (w 0xdcc25783268ed3 0x1dae091807e895f 0x1d6a3b6c5dd0689 0x71c282475b8232))) (q (q (w 0x64625281908edf 0x1a22252c2a507d5 0x8540f8468982a2 0x1dce0b886848ee3) (w 0x1422039c0730321 0x70c23e4191841a 0x54c10a81f28eeb 0x1dde0bd86fe842b)) (q (w 0x69e23d81a709e1 0x5ec3bcc12302d9 0x48c308816c8ef7 0x11d431a477d88ea) (w 0xb1e16382fc8c6b 0x3e2104c2090905 0x6ea163c331058e 0xb323bfc47503a6))))) (q (q (q (q (w 0x1e0619880f905ee 0x1e0e27581c709b9 0x782163c0cf058d 0x4ac03f47858306) (w 0x118413584c880ff 0x1406f412b88ba 0xe1422844c98006 0x1e260e986788f0f)) (q (w 0x19b23bfc1950efd 0xd54392466d848e 0x4dc1b4472588ea 0x1e1a1b4c4750282) (w 0x14f23c5c47503b2 0x14523c6c53b074a 0x71c2a0476f8ede 0x23405e478f8a36))) (q (q (w 0x62c15283ec8f23 0x1ae028806a8f27 0xfda3cac3090ab5 0xfde23a83f50eba) (w 0x11fa094c1290e49 0x17fa068c0d101a6 0x30407d40d388ea 0x14c437685328bff)) (q (w 0xfc40fa47258a5a 0x2ac00447978dc2 0x18d623a81bb0c6a 0x1e02343c0a90d0d) (w 0x150a16ec2dd0136 0x1e3423147998f1a 0xad4267479b8a86 0x1e760678534899f)))) (q (q (q (w 0x15762b085ef0ab9 0x157a03fc42900fd 0xdcc21e455d8aba 0x1e861b985388f3f) (w 0x15c41428289099d 0xa161b983350662 0x1d2a144c1ad0e71 0x109c00e41138226)) (q (w 0x12e621384b8803b 0x158a267c4150bd1 0xe942a24563884e 0x10f42f787168bd3) (w 0x1e8e04d871e8e97 0x414081810909b5 0xd14174868c8207 0x64e0c98008820b))) (q (q (w 0x157421e874b0aa1 0xb062ba82c08aa3 0x157629a85ff0a2d 0x1d12346c10101f1) (w 0x15a4294474580b2 0x16602c86c48e97 0x5a23b1c2a50ec5 0x184a3d2c17d0246)) (q (w 0xa943af4087810e 0x20c04283fc8c27 0x21608584f48107 0x5a203fc4ad00fd) (w 0x1c7422f44ad82e2 0x1b241fc471d828e 0x43c08384da8d93 0x15042da85388ebf)))))))) (q (q (q (q (q (q (q (w 0xbf22dac78d0a7a 0x44429b47a7819e 0x1eae08885448f53 0x13ba27bc10b09ed) (w 0x1e1432047ad8216 0x1eb2102c205018a 0x17a42a34641820e 0x182614c86088bd3)) (q (w 0x142a3c2c10f09c1 0x1aba3d6c111020e 0x19c2357c1e302e2 0x73423e4671876e) (w 0x6460c885428f5f 0x145a035c06b01f5 0x7243cf47b1820e 0x150427a85390a36))) (q (q (w 0x1ed633385088f67 0x1a923dbc78d08b9 0x1aa344c6ff0d12 0x1b02035c0bf01ce) (w 0x1e341c846a58262 0x152a360c5430a76 0x4dc1b645e98bd2 0x5c40fb86ce8dff)) (q (w 0x1522367c2250442 0x44428e47b98222 0x17462e885408f77 0x3f40d9817102cd) (w 0xf642ee4167844a 0x1ef6028816a87b3 0x1ed23dfc4130bc5 0x1cd23dac543054a)))) (q (q (q (w 0x88a3e0c0f90ad2 0x9fc1a447c382ee 0x1f1605f80fe84ff 0x6cc08e80750ecd) (w 0x10ec0d182cd059e 0x14407f47678362 0x1f260ff868e8f8f 0xd2a3e5c1530b99)) (q (w 0x1f3e08c87cd8956 0x1e2a3e8c15f0905 0x5f41ef47d384aa 0xe142e247d5870a) (w 0xcdc19e83d88b8b 0x13521ecc4750b8a 0xa46114822d0522 0x1bca24ec7690939))) (q (q (w 0xe1e117838702fa 0x9cc12f44d5882a 0x171620f83f484e7 0xfec1fc85c90d91) (w 0x172620f86dc87f7 0x1b2619081170689 0x134a2c8c5910ec1 0x105c21f82970cfa)) (q (w 0x19862108660887f 0x5b21c2c3850d25 0xedc13c45fd8bfa 0xe6c13880488cfb) (w 0xffc23485d084e3 0xe6e29f82a507ce 0x10e20eac1d50e0d 0x15041cd80210f42))))) (q (q (q (q (w 0xf3c16f85748d27 0x102c29c83730f3e 0xd341cd86930042 0xaac115828304e2) (w 0x28c23c440b8a82 0x964153859905a2 0xe442f9800b006e 0xd34118823906f2)) (q (w 0x1e3430d836d0cba 0x16c420585b50a76 0x8ac29e82830a86 0x14e2153c5410556) (w 0xe6c1ad834f06d2 0xefc29d84cf0a7e 0x194c21c42ab845a 0xa9421783e68817))) (q (q (w 0xd34118853f0d42 0x14e430d836d0042 0xaac23a840b06e6 0x7040a08137054e) (w 0x14f419c828308ea 0x5b2153c5410456 0xa740bd814500c6 0x1e442844063854e)) (q (w 0x42c08384f5028b 0x13d406181448557 0x146c054872b01f2 0x4e4155811f0246) (w 0x150419e833f00c6 0x73c27a4063854e 0x516305851a8273 0x5b4020840b80a2)))) (q (q (q (w 0x4ec0a1813f0556 0xcf419f82a700c6 0x4ee0a986ce80c7 0xa9e30d824906cd) (w 0x146c1e9812f0959 0xe6c3c983a3072e 0xaae1a683550a7e 0x194256c78501f5)) (q (w 0x1960b7816900a2 0xe440fb83a304f1 0x1940a381e30d82 0x49c29d85290be2) (w 0xd34141853d0556 0x1f0a032c529019e 0x1c0c0fb84e10f0a 0x1e342a1862b08de))) (q (q (w 0x5be19c853d0746 0xe440b881470d99 0x14ec1ad816f07a6 0x5be1a682830a7a) (w 0xe8c1e981710d99 0x5bc1aa81530736 0x14f423a834d00ca 0x892032c3390506)) (q (w 0x1b6c11c416f8f1e 0xa9c12885f9027e 0xf52032c47500ca 0x14e41b9828302ee) (w 0x13842a0853d00ca 0x194031870280cb 0xb840e7843c80c7 0xd4c119835e80cb)))))) (q (q (q (q (q (w 0x131432e84090802 0x6a423484a10a86 0xb4c21e857107fe 0xdcc1e783a30696) (w 0xbfc01880568467 0xd8c11a86b701f6 0x11f408e811f090e 0x8743c781cd0082)) (q (w 0x1060b885410382 0x14240fb81070441 0x10242a1832108d6 0x10e421e83ff05be) (w 0xe8c2a083730082 0x8cc02f830302c6 0xf3c03284f50232 0x1cea020c54106e6))) (q (q (w 0x4bc28d80578f1e 0x2ac3c4421d823e 0x10e40d186388467 0x1e3c05481b10ece) (w 0x19427a82330a36 0xe541e483a704b6 0x54c004853b0722 0x5d42a0814702a2)) (q (w 0x11d410e836f069a 0x160a032c1710d4a 0x14a406781e30436 0x1440b4814700ca) (w 0x1960b8821d02da 0x892020c0410a72 0xa8400941518202 0x11f408e849b0926)))) (q (q (q (w 0x150a0d1c3a9074e 0xe8c1ff845708d6 0x1194265421d83ee 0xd5423a86830632) (w 0x46409c81508467 0xc8434187988273 0x87421d82d30696 0xf4c10f85090746)) (q (w 0x150429e8225020e 0xc842a1415180c6 0xb5c0d0834b0aea 0xde421d83eb05a6) (w 0xf541e98509043a 0xa941128107043e 0x150429e81510a7e 0xc8c350415180c6))) (q (q (w 0xdc4218843507ce 0x87e23a82a507aa 0x14ec1aa84c70041 0xde421a83a30346) (w 0x14fc1ea83d306e2 0x14f40a881cd043e 0x10409c85390a82 0x4e62a0853d00c6)) (q (w 0x13d2023c04704e5 0x1654284801f0b42 0x7e23a83370642 0x7dc10786bd0a11) (w 0x104351813882a3 0x10603185410a7a 0x13d40a1814100ed 0xcdc03185a1003e))))) (q (q (q (q (w 0xc8428483190676 0x1424061864f0a7e 0x7e1ae83030642 0x86c0c8806b0d11) (w 0x118c22e81f70ba2 0x150c18181710796 0x1a2c139859e80d7 0xbfc12b859e80ef)) (q (w 0xe8c18185090186 0x150429e83270f1a 0x7dc34741398a86 0x4e435c8077047a) (w 0x1ac19383a30f1a 0x150429e801f0a86 0xcec181804100c6 0x14fc1d18682803f))) (q (q (w 0x15042df879b08c6 0x18da03bc5430606 0x4e62a1853f0ba2 0x187c05f858b0a35) (w 0x186428d419185fa 0xa7c1fd871b0306 0xffc21784310322 0x14f43c687b707a2)) (q (w 0x1a5422e41918a82 0x1a0c1aa83a30572 0x1dc0fb81390322 0xc0c29e854300d6) (w 0xbfc12c848a80d7 0x8cc29d82fd0542 0x8f4061864f0a7e 0x1ac19085950a12)))) (q (q (q (w 0x11d4196801f0a72 0xc0c020805f00c6 0x8142a1401f8676 0x8f435c85950a12) (w 0x14fc15082630916 0x33c32782fd05fe 0xcb4181801f0a52 0x7e020805f08ea)) (q (w 0x87429c806507a1 0x47c29481e106c6 0x6ec0de871b0306 0xb3c21b809307fe) (w 0x10f430181c10a36 0xa7c2a0847505f6 0x150a032c2a50a7e 0x78422c81f708da))) (q (q (w 0x60c29480cf0c46 0x24c1ff81bb0e36 0x70428d82cf086e 0xa7c23a843d0c06) (w 0x146a035c2a50a7e 0x26c05484f50efe 0x19403540778126 0x15041228247047e)) (q (w 0xfe4306851a80cb 0x45c1a582bf0e36 0x168431185090a52 0xa9429f829f08ea) (w 0x724321873a80d7 0x13d4170851b0f66 0x83c20e41918a82 0x94c0c8871b0b16))))))) (q (q (q (q (q (q (w 0x2fc29481170696 0xbfc31185090462 0xb8423a85a1059e 0x8bc27a809b0a82) (w 0x9a43e784f500d6 0x194245826104c6 0xa7c15282a10a7e 0x19602f8541065a)) (q (w 0x3342b882b505f9 0x12ec24984790026 0x29c11f848b051e 0xb4c16682c90146) (w 0x4643e7834b04c2 0x7c032864d09ea 0x14f4196805f0082 0x12b200fc0630a82))) (q (q (w 0xad42cc847900a6 0x1384145828705fa 0x10616680a70146 0x166420180770a7d) (w 0x33c066852908f2 0xa2c14385410082 0xb3405380a309c2 0x14e40e086788083)) (q (w 0x88a02fc5710876 0x10402f406583ee 0x24c30f851b0a82 0x5dc0a84041859a) (w 0x1ae0bb83d280bf 0x1aa0a8c46f0746 0xdc132825d071a 0x33c3d381e30602)))) (q (q (q (w 0x5440fb805f0a52 0x18a425b8012806f 0xf54111837906e6 0xdc2a1878502ee) (w 0xb3402080a3014e 0x892009c4e10a82 0xde0bb85410b0a 0x89411181a50411)) (q (w 0xb5c01b82870966 0x1424080854105be 0xb4c1a58177022a 0x16ea009c4e10026) (w 0x88c09c8037817e 0x18cc284404185fa 0x10618180410642 0x5ba02fc7a70a51))) (q (q (w 0xc0c02f81770082 0x4e009878509c2 0x146a020c7850e95 0x10404980a90e5e) (w 0x1702020c01f09ea 0x17e270878502ee 0x88c07c80370a35 0x1dc3c2805f02ee)) (q (w 0xa9429f854109c2 0x14f427a80410026 0x14e2009c01f00c6 0x17b41ff83550ae2) (w 0x83c3cd40378e36 0x14f42c5803703ee 0x7242e940378a82 0x8c401b851b0322))))) (q (q (q (q (w 0xb3c14f82f70a7e 0x3e405f864d0e3e 0x26c3a586490a12 0x4c058810905c2) (w 0x14f423a801f09c2 0x62c0da40138a82 0x42c07c401f8152 0x10627a80378136)) (q (w 0x11d43b5405f83ae 0x1ae36c852880c7 0xffc22782d30d3d 0x2a4009847500d6) (w 0x18e29f80630a36 0x146c035c0a90e59 0x4c03181c100be 0x17e29f8529019e))) (q (q (w 0x17ac28d81d709e9 0x76427a810b0c1e 0x18e29480cf0026 0x14a403bc0cf006d) (w 0x78c0a381688163 0x166c2a1813f03fe 0x1d1c178841108a2 0x4c23a80b109ea)) (q (w 0x18c02f8529019e 0x11d4178838280bf 0x146c0b881d480c7 0x13d4085873d0446) (w 0x71430c40b180c6 0x7c4084c51b0306 0x13d401b80bf0b16 0x4c05881f700c6)))) (q (q (q (w 0x5dc00040b180be 0x89406680c9046a 0x42c01b82d101fa 0x18c27a41398136) (w 0x18e29c81c10272 0x1a7c09cc09b09e9 0x11420a8c2d305e2 0x14fc152815100c6)) (q (w 0x4c29e84750162 0xd9c1a6865680c7 0x8c416840b188ea 0x146c05480b102d3) (w 0x14fc15282f103ae 0x11d40b483668163 0x5a41a683e682d3 0x112a0b4c53f07fe))) (q (q (w 0x13d404d816902a2 0x11d429f82a50162 0x16a2058c0630026 0x187c165851b0462) (w 0x6c428d416985a6 0xa7c1fc871b0306 0x112427a809b02d2 0x18c02f847505e2)) (q (w 0x5a605880130382 0x19bc2f982f9006d 0x11d422583ff0a7a 0x4c0b485a50a86) (w 0x18c1aa853b069a 0x15ac01b41918162 0x1b020d1c10b0442 0xbd416841b58e3a)))))) (q (q (q (q (q (w 0x47c1b685f30462 0x146c054873b0cde 0x14ec0c884f503ae 0x18c29e834d06aa) (w 0x11d422583ff0382 0x2c40b485a50a86 0x2c603183690026 0x187a0b4c3f10e41)) (q (w 0x146c33785f305ea 0x840b485430a76 0xd340a8853f0e62 0xb4c176823b07fe) (w 0x18c0588451089a 0x18e009853d08ea 0x422058c0130702 0x17c23a83f90e36))) (q (q (w 0xbc427a8063088a 0xa7c16641098026 0x26c169810902d3 0x42600982f109ea) (w 0x6462a1878d0369 0x15ec13680510f89 0x47c348851b0152 0x6441aa853906c2)) (q (w 0x113c2b983ff07e2 0xdc400984750212 0x42602f8063069a 0x64623a82e70d2d) (w 0x15cc02f81530dc1 0x4c03181090322 0xc0c080834a836b 0x197433780f90506)))) (q (q (q (w 0x1d340ca851b0152 0x20e23a80bf0106 0x6f60f981f708bd 0xe4c1a582f90d19) (w 0x197433782830606 0x21c15442058152 0x51c102851b0bda 0x14ec3c68083037a)) (q (w 0xffc2098543036a 0x4240c8844f0ae6 0x17c009853d08ea 0xf9a041c06306e2) (w 0xffc0588539069e 0x14ec041853f054a 0x21c0a8844e810f 0x20c29f801308ea))) (q (q (w 0xcdc35385dc810f 0x9d2058c475089e 0xe24117810982a6 0x21a058c0b1082e) (w 0x21a0a8c05f073a 0x5441e1805f0212 0x17c03180870162 0xe041ac405f8026)) (q (w 0x18c009808300be 0x17e08385088027 0x4e03181410025 0x18e38686b90209) (w 0x8e01180ad016d 0x1b2041c37f07bd 0x3ba043c04d052a 0x8e2058c1f70606))))) (q (q (q (q (w 0xe9422f401b8036 0x4163b981b2816f 0x4262ca82ef0c11 0x92400d41518eb6) (w 0x49c041816d06d6 0x454031419186fe 0x5b42f8801a80c7 0x16e200dc7130b4e)) (q (w 0x78c017800d0292 0x12ca0dac0f901f6 0x118a0dec2d505b2 0x100422e420583fe) (w 0x8761db859e8413 0x88c11081730f5d 0x37621480dc82e7 0x144210fc1070981))) (q (q (w 0x13f42a384e90226 0x42c088810f020e 0x11d409181b88467 0x8ee083850e8373) (w 0x141a128c1c70a65 0x1452129c5f50c46 0x33c2984257820e 0x97613783b284b7)) (q (w 0x79213cc68703e1 0x5f436641e58316 0x117c15a840c850f 0x11f2145c1ff040a) (w 0x3dc25381e103f2 0x6c4063877481ef 0x3de0c480f701f2 0x53a0c4c16304b9)))) (q (q (q (w 0x2642b4414f893e 0x97608a824e8133 0xa3e1908115068d 0x8de17482ef046d) (w 0xa5629d87630a71 0x1db2153c11109ed 0xaae35c863f022e 0xf3a15cc309058d)) (q (w 0x3b2121c23f0486 0x16040f040ed817e 0x109c2bb42bf81f2 0x1da437942c7832a) (w 0xb2e20885c48593 0xb7211bc2f1046d 0x5f40c8410d821a 0xb5623a843e8323))) (q (q (w 0x1d3a16cc42d0aa1 0x1bfc39842dd82e2 0xb9e170879e85bf 0x1f2a176c1c50441) (w 0x176217ac6cb0086 0x3ca17bc3b904e2 0xe606f80db0072 0x36e27981cf0a65)) (q (w 0x3ea17cc0cf0a51 0x37a191c5830e6a 0x4d4308432d808a 0xfe01f80de866f) (w 0x176002800700b9 0x196206fc2510a31 0x24c3be425185ee 0x71c23342f780a2))))))))) (q (q (q (q (q (q (q (q (w 0xd4e18485428677 0x16b4283820d0a69 0xe601c80ee86bb 0xd641f6818301b9) (w 0x1aa206ec3e1069a 0x1bba15ec2bd05d6 0x58c23e42eb872e 0xd8611184630d6a)) (q (w 0xcc1b1c15b0121 0x5820efc1e103be 0x5f43834161848a 0xdae107864086d3) (w 0xa663a882990555 0xc84364824f0bb5 0x1f3c18d82c8849f 0x21e012829b010e))) (q (q (w 0x75e21181d70e8d 0x2ba155c17d0025 0x130427743898e0a 0x190407c809b0e6e) (w 0xc641c38012871b 0x1b7c2f54319863a 0x15e439c431d8c82 0x3e41c681e10126)) (q (w 0x13bc27981fd0c82 0xc7636f8475063a 0x1b4c07c82f70a31 0x1b7c28381070c76) (w 0x160c357822285ef 0x1daa1c3c10703fa 0x144c36c850503a6 0xbdc36f8475070e)))) (q (q (q (w 0xc6418e846d07fe 0x70415f42f78422 0xe1e38187ce863b 0x13521c6c17b00d9) (w 0x844237846d077a 0x84600982f70632 0x146a17bc29b0f9d 0xb221cbc0f90152)) (q (w 0x1dec26c439b877a 0x15a407f810f00a2 0x4e403b84f1019e 0x4e623a857680ef) (w 0x11ec27a85e10a81 0x197c1308226873b 0xdb4207837f099a 0xb3411882410562))) (q (q (w 0xfe41ab829f05a2 0x47c1ce83ff07ee 0x6c40d98183030a 0x6b423a845508f6) (w 0xb7a08fc28907c2 0xd5c16783810462 0x10442f183f705a6 0xa240d68475023e)) (q (w 0x6ce1488012823f 0x89e1db862b0939 0xc6408f81b30026 0x62c29f411f80ee) (w 0xa2423d81b38362 0xd2a130c11f00ee 0x7040d9429f87ae 0x71427f42cf8512))))) (q (q (q (q (w 0xa240d986d905bf 0xe061ff811f00ee 0xb4c0d9869f05bd 0x9841c082cf089e) (w 0x11d403b8289023e 0x3f4082822480ef 0x1de03b8528820b 0x1f402780250171)) (q (w 0xe407780f3000e 0x10642e5822d011a 0x1c2c02683868073 0x1dc08a831901e6) (w 0xbac1df407d8422 0xaa41a583fd04f6 0x1f404580b50332 0x74c09e81410de6))) (q (q (w 0x84403b811508ea 0xc64236841508de 0x84403b81150072 0x3c203ec31908da) (w 0xbbc11c82810992 0x5f41a5836d077e 0x49c0ac83d7027e 0x84403b811508ea)) (q (w 0x1b5a05ac31908de 0x2d423a83550252 0x454385808b0552 0x11b420a821100ee) (w 0x2cc14f40b58632 0xd5c36b872f0eca 0x1054385808b0552 0x11b401c8475016a)))) (q (q (q (w 0x84403b811508de 0xec1d040b38632 0xcb4078803d009e 0x132402780f08077) (w 0x6e405d80af0006 0xfc4255822f0052 0x105405983bb0076 0xe403e870b0116)) (q (w 0x1dc08a846f08da 0xfa014c3190422 0xa0403480f100f2 0xa4012838704f6) (w 0x11bc2368039082a 0x84403b81150632 0x134149838c8053 0x1dc0128211022a))) (q (q (w 0x74c09e83888073 0x2e416280bd0102 0xe1c2558415011a 0x45418c80250072) (w 0xafa01cc21100ee 0xbe43c2839703a6 0x11d401c803b8a52 0xe601481f700ee)) (q (w 0xea01ec10f09b9 0xa40fb807708ea 0xc641e0807705ee 0x146a014c0130072) (w 0xe604980a90272 0xa4178878b0025 0x129429f402980ee 0xfe1ec80128077)))))) (q (q (q (q (q (w 0x1f1a01cc03901f1 0x4dc28d816d0152 0x183a034c17d03a6 0xbdc31a851b0f0a) (w 0x7c42ce80bf00d2 0x4c18c83c10052 0x60c01d4069807e 0xc6423683ff00d2)) (q (w 0x15043d184f48077 0xee01f803b0a7e 0x1a632082f70ebd 0x5c403bc7bd0da5) (w 0x1a411082230ede 0x1e60fb81e70f4a 0x30c0e083690edd 0x1e403480390442))) (q (q (w 0xa401d820f03ee 0xfc18c80130782 0x79c03b876e8073 0xb2420a82bb0972) (w 0x7dc11181710442 0x11d401f803900d2 0xee18c8029041e 0x88c0b8801b0105)) (q (w 0x89c034803b06ae 0x83c0fb803908ea 0x4c14880290632 0x10541cd846e8037) (w 0xe418c801b08da 0xfaa00dc2ab0026 0xa6152864f0cd2 0x78a01cc4290acd)))) (q (q (q (w 0x13ba01dc0c503fa 0xf84179403f839e 0x98c135838e80d3 0x14bc1a7852c80ef) (w 0x1f637a852080f3 0x42c087806309b1 0x1b1c125822e8107 0x2ce0be816c815f)) (q (w 0x42c28040b5825a 0x96c01b84fc818b 0x140c3ce85ea806f 0x1d3404082c681df) (w 0x2060ca84270bda 0x812078c01b02a1 0x3ce33283330796 0xb0208fc35d0441))) (q (q (w 0x822094c1cd086a 0x117a09cc32f078e 0x1f420a8c3c70c52 0x56622f83d3034a) (w 0xec4358819f0985 0xc540a88159074a 0x15c421b83790e86 0x4a20a8c3130802)) (q (w 0xc4c200815105ca 0xb6c2f7851482a3 0x546285851502a2 0x1bb435881a10985) (w 0x4a41d884010872 0x16fc10483af0936 0xb94094c4010cde 0x544285851505c6))))) (q (q (q (q (w 0x56409c843682b3 0x1454200850b02a2 0xd4415183e68273 0xec43588483098a) (w 0x19bc2df8209034a 0x15c421d84370802 0xf520a8c5150802 0xde41228439042e)) (q (w 0x56416b812882b3 0x145420081510b7e 0x1434009865a8253 0x170422d8505095e) (w 0x46426d81770446 0x12ca08cc3c50202 0xde4314830d061e 0x4a0a8c45b0962))) (q (q (w 0xc343584159878a 0xb4c2f78437039a 0x54422f8159068a 0x4e409481190606) (w 0x17ba08cc5150802 0x46401f84ef05c2 0x134414541198a2a 0x1b8c25083e30253)) (q (w 0x2dc1d282030722 0x1284094413983fe 0xf8c33683d08253 0x80c1c886e30272) (w 0x9a40ff80b7056a 0x191a09cc3a5040a 0xf441348139048e 0x7fc05b82b50bae)))) (q (q (q (w 0x31a09cc3a5040a 0x31e07e80f900aa 0x18fc381824f0e11 0x546190801b068e) (w 0xd1a0acc6bb0195 0x3a405e419984fe 0x6ce13583b4834b 0x19f20dcc1dd0361)) (q (w 0x70411241dd8ce2 0xa1c1bf83da8407 0x882102c17d0322 0x128431480b70352) (w 0x7760ee83dc8423 0x882113c1c70441 0x9720dcc0f90372 0xb8403d42398642))) (q (q (w 0x104c3814245839e 0x5b42148336848f 0x100405b424b825e 0x9761908344849f) (w 0x9860bb810f0cc9 0x98e0ff866308cd 0x9a618283070b31 0x9ae18d82970ea1)) (q (w 0x78213fc6310a7d 0x11a2100c201030e 0x181c29f428187de 0x76438784508513) (w 0x224242804a8517 0xa840b1802b00c2 0x38c07084630d6a 0x83418886670446))))))) (q (q (q (q (q (q (w 0x3e405185a10da6 0x96417f402b8186 0x14ec18880c30056 0x6c02f85430a12) (w 0x38c13382fe8097 0xc44061820d0056 0x18604980f88057 0x2260ca84750376)) (q (w 0x1422070c1950ee1 0xaa071c05f0056 0x85436f402b80be 0x141405480f9017e) (w 0x12c00d805f0056 0x145c31d85268057 0xae00d805f0056 0x6c05f80e10dbd))) (q (q (w 0x1be402540e18056 0xac070805f0112 0x14d418e82208097 0x17c071804b06ba) (w 0x384015801b08ea 0xcf43c5829c8057 0xcf423a83828097 0x3860ea8089827e)) (q (w 0x2f405d808b0711 0x6c20d802b0286 0xcf4228833f0112 0x76402580e108ea) (w 0x76401280bc8097 0x11d420d85e30586 0x12c19f833d0036 0x11d412387468113)))) (q (q (q (w 0x12e0ec80890096 0x1c0c19e84750f7d 0x2ee19e85fa8113 0x1ccc0278007011d) (w 0x15ea027c66b04fa 0x16c202ec13700ba 0x1b440f5839f052e 0xcfc19c801b0e2a)) (q (w 0x35c3798796817b 0x2f2070c01b02ae 0x84c070805d011e 0x6c19c804b009e) (w 0x22409e833f0056 0x17605d8413088e 0x1c5402e827b0b3d 0xac027821301c2))) (q (q (w 0x2ec2098447027a 0x12c19f83390036 0x16cc009404f8112 0x6c0278141027a) (w 0xcf40a085de809f 0x176027801b08ea 0x1ccc081801b023d 0x8b410985e30586)) (q (w 0xcf419f833900ba 0x6c23a81c10096 0x177c37e829c8097 0xcf40a08137027a) (w 0x12c00d8475009e 0x13e14d80128097 0x11d419e87870096 0x42c26c404b8026))))) (q (q (q (q (w 0x11e40b9405d821e 0x7fc02a80530146 0x13843c285830ad2 0x6c02585430a82) (w 0x1ab429f40898a52 0x1e143c78104811f 0x2ee025851b0152 0x2ec05ec1d306d1)) (q (w 0x6540d140e18026 0x73c38f80e38a7e 0x38427a41038136 0x22402585410206) (w 0x464288404b8176 0x3862a685568113 0x40e152840107cd 0x46618783af08b9))) (q (q (w 0x47e29886050a59 0x12a09bc1d30e45 0x70c0ef404b809e 0x168c29f404f8316) (w 0x50e20f853e827f 0x14fa0b9c3f50a7d 0xd5429f41a387f2 0x7562c4853e8377)) (q (w 0x14fa0efc3e106b5 0x109429f420d87e6 0x8561f0842a8427 0x14fa0cac1950a7d) (w 0x65c29f42478826 0x9661f08358832f 0x14fa133c4970a7d 0x179c29f427b8c42)))) (q (q (q (w 0xa46312853e84fb 0x1792149c4cb0a7d 0x1afc29f429787c2 0x6fe1f081be853b) (w 0xca214fc6750a7d 0x19dc29f42ab87c2 0xafe375853e8577 0x14fa13bc2770a7d)) (q (w 0x8429f42c18ac6 0x7600e853e8043 0x14fa161c3e10d39 0xf840cd42b38566) (w 0xb161f082d88337 0x174203fc3e100fd 0x16dc29f42c787c2 0xb3e2e4853e8593))) (q (q (w 0x8da165c2cb0a7d 0x18f429f423787c2 0x2be057853e85af 0x14fa040c0810a7d) (w 0xac29f42818502 0xd1405d834a8057 0xb662bf85308177 0x10e215dc2bb0dcd)) (q (w 0xffc23042df8802 0x14ec1a7839085d7 0xdcc24442ef8a72 0xbde178873885e7) (w 0x1a7a17fc24f0a45 0x3ea182c2f10e72 0x9a423c80cd0c26 0x29c19a8331047e)))))) (q (q (q (q (q (w 0x1eea051c69f0146 0x42c27840a781e2 0x29e01e80a70217 0x8fe3e7804b0eb5) (w 0xd2a134c1070a09 0x1eea0d2c4ab034a 0x1d5a183c2690226 0x1f32046c08d01d2)) (q (w 0x9c35c804d00ce 0x19e183803c804f 0x8f436a87c90a31 0x1ae407585250172) (w 0x764046830301ce 0x69429184ab047e 0x5ec0368087009a 0x12c01280a70a4e))) (q (q (w 0x40413487bb00ce 0x12ac04680b8804b 0x1ddc012404d809a 0x68a012c10b007a) (w 0x45c3a4403d8306 0x190419082a680cf 0x1eb43af801b0212 0xf61ff803c80db)) (q (w 0x23615182b507cd 0x814053c1df0321 0xdbc0aa81de8173 0xdec03440e78012) (w 0xfaa074c4210cc2 0xa942e7864f08b2 0xb6c1e640eb8316 0x24c3e24109838e)))) (q (q (q (w 0x50c16b410b80a2 0x7dc10c827882f7 0x88c15a87408347 0x69605b85d50442) (w 0x89c0b881f703b9 0x8920ecc1c7044a 0x6c13f41dd821e 0x8fe0fe8754847b)) (q (w 0x9a611282dd01f9 0x9e600d84650685 0xaa413c86150521 0x92412f8293000e) (w 0xacc09f8213045e 0x23c0dd8275015e 0x9d430b82b2800f 0x6ec003822b011e))) (q (q (w 0xa442228020800f 0x6ec10986c302e6 0x1852057c23d011e 0xa42057c0af0376) (w 0x8a4057c0af0d86 0x8f404781bb0092 0x4fc1168048827f 0xdfc01040498376)) (q (w 0x8f4116829f0456 0x8600380490732 0x8411e80af011d 0xa7c09a86f2815f) (w 0x84c1148681049a 0xe6411e808f0376 0x2bc01080070092 0x8609380b2800f))))) (q (q (q (q (w 0x762c986ef0039 0x4a024c17703b9 0x23e195804b0faa 0x119a057c29d059d) (w 0x90421b40b3838a 0x1f2a09ac37706be 0x183a09fc60b00a2 0x7541364173817e)) (q (w 0x9e013804c8377 0xb22026c60f0a45 0xf40d8401d803a 0x6c364403d8876) (w 0x77600d828e83ab 0x8e2109c01b0b21 0x9ac3ac422b8036 0x10a409981be845b))) (q (q (w 0x138c041875e8267 0x8840bb87828107 0xf940d841bf8446 0x4a117c1c70876) (w 0x6409e814107be 0x4c05a804b08ea 0xc2b786ca8033 0x4cc00340038032)) (q (w 0x26c26c4007800a 0xdc112817701fa 0x6740e081d300ba 0x5c096805b00a2) (w 0x14a201bc003000a 0x74c02e80ef08ce 0xdc128819d0382 0x16c096800504b2)))) (q (q (q (w 0x99c00b8003000e 0x4f40ce40038032 0x4b4001857b02da 0x1dec02e4005800a) (w 0x8942b480da800f 0x6423b8423000e 0x5b40b88093015a 0x4b4001857b000a)) (q (w 0x7840d780f88007 0x1e0178090800b 0x1a6200bc3030c9d 0x584111401985f6) (w 0x30c1988333091e 0x2460188000806f 0x14aa044c0890a2d 0x4442a540ad8222))) (q (q (w 0x3be0838506816b 0x4b62e782190e59 0x53a099c3bb04f5 0x441b2413d88fe) (w 0xd41ca4141801e 0xb842a040338066 0xe14009403589ea 0xd4169804b08ea)) (q (w 0x26c34f80358656 0x38e0e780e28137 0xb3417e809d01a1 0x7fc20782a1056a) (w 0x38c295409d8356 0x120c08e84d1013a 0x894110815f0356 0x73c04d80350876)))))))) (q (q (q (q (q (q (q (w 0x276153810d0a92 0x27c23a81690079 0x4342a4851d0392 0xd604e809b006a) (w 0x150402584bd0025 0xd627a8085006a 0x1a8201ec22f0599 0x1e0429b409b8146)) (q (w 0xd60478034813b 0x39a000c0110001 0x16ac01c86790156 0x3f413480510382) (w 0xe6097803508ea 0xe601c809301a5 0x1cfa027c217009d 0x48c01a847503a6))) (q (q (w 0x28e05e8034813f 0x150428d81090a79 0x3463e98034817b 0x150204dc2db0135) (w 0x60c25240d385b6 0x14414540e387fe 0x39e01a84750c16 0x27a01cc0390069)) (q (w 0xe404fc25905ea 0x21e0c080868213 0x1ae408a8753086d 0xd43da82c70a82) (w 0xb1a086c01b0096 0xd3c1f383ff03ae 0x6c01a853b054a 0xcac01c8539025f)))) (q (q (q (w 0x13c23340398212 0x15f429a41098cca 0xa20afc527029f 0xd8403481f7058e) (w 0xd2c23c83030d72 0x1d2c16882d3046a 0xa9406680c90d3e 0x150c054860f022a)) (q (w 0x11d429c851b0f6a 0xcac00d804b006a 0xcac00980b90072 0x3d400b834a8053) (w 0x40435082d105a6 0x81404f4017854a 0x43201cc32b0026 0xd9c1be80e906e2))) (q (q (w 0x77c23a812f0a72 0x5c118801b0072 0x4c195804b0052 0x34400940178656) (w 0x68c18f85bf0a82 0x193c05f87b505f2 0x1a7c169834b0606 0x150c01280a90202)) (q (w 0x12c00d8029002e 0xb6c14240178656 0x3cc0d287948053 0x7fc0d2403983fe) (w 0x151c2a585450097 0x27e094813880d3 0x4a05cc7270a81 0x37a051c32b0146))))) (q (q (q (q (w 0x146c05481050ad2 0x4da047c08f0146 0x28e00b8035032a 0x3f402880210025) (w 0x23c051851b0152 0x74c31a40218656 0x65400e835702ae 0x28e00b80350102)) (q (w 0xafc0c1878f0361 0x146c054813f06ae 0x84047802b0146 0x11d400b832b0036) (w 0x6c17880e68037 0xac051851b006a 0x8404780170656 0xcac04380348037))) (q (q (w 0x4c3c2801b0202 0x5c195802b0036 0x92a00bc2670027 0x3e407d809300a2) (w 0x86009865a8037 0xae054871f09e5 0x6a01ac01304fd 0x3c426f401b85f2)) (q (w 0x15040ec851a810f 0x52c07b408f8042 0x173c0f280a503f6 0x14ec28d85690b06) (w 0x84047852905f2 0x146c19d8542811f 0x14d2051c5290a82 0x34629980df0bde)))) (q (q (q (w 0x6e047801b0145 0x1ca047c01308ed 0x6c402980550342 0x15611080fd01f2) (w 0x6e009801b04fd 0x2143d4806300bd 0x2f200dc01b0026 0x1ce29b801b0042)) (q (w 0x18e2015c0f10055 0x34420082070232 0x5d426f802b0a6a 0x14c42e082210092) (w 0x28e299851901be 0x28c05ec0cf072d 0x6e039801b0042 0x1ce0bb828d0b0d))) (q (q (w 0x6a051c0a90259 0x44c06240d18f52 0x11e2062c01304ae 0x3fc25f80110062) (w 0x24c18b818d05a2 0x374081808d07da 0xc04132807f069a 0x314067864f054a)) (q (w 0x14a408381110f0a 0x4b2008c01b01a2 0x940548529019e 0x4601a801b0022) (w 0xf200dc0130465 0x2a40dc40318152 0x1fe07884da807b 0x3040fe8005043d)))))) (q (q (q (q (q (w 0x3460288778818b 0x17dc0cf806f0369 0x8843b780c1047e 0x26c2a040dd86ba) (w 0x117a06fc5370137 0xb9409540e78312 0xc24316860105c6 0x5240b1839081d3)) (q (w 0xedc139846e81e7 0x9c41ee40f582aa 0x7dc1db822302e2 0x9642e1858d01ea) (w 0x14c07d40f58022 0x25c04a815908fe 0x47423e8179018e 0x13b4169806680a7))) (q (q (w 0x73c0298224818f 0x7e40fd80630a06 0x4c29a83c506ba 0xec017836281ef) (w 0x140c03185170aba 0x88411181cd039e 0x3d4009853501ee 0x3d606f85410716)) (q (w 0x142207bc1710ec9 0x73c00984f500c6 0x146a07ec1fd01be 0x8940b8806b0eca) (w 0x14a407a854101fa 0x3fe0c681b481fb 0x88c11380f70a35 0x3d607a854101fa)))) (q (q (q (w 0xc9c1ea81650365 0x3de1b981cd042e 0x25c04a809104a5 0x1f04191830309e6) (w 0x137c23680f103aa 0x1e7c02483ff05a6 0x37c0fb80f70e4a 0x14b42a080f50a62)) (q (w 0x21a04ac38b0022 0x88411180db02ee 0xc9c1d486e8810f 0x21c0e381cd042e) (w 0x12640158120812f 0x5d420284df091a 0x25c11287250092 0x1e4179811f002a))) (q (q (w 0x14c404380950a5e 0x3d42a080df0a5a 0x3dc27c402b8022 0x972043c1cf09fa) (w 0x143404ac237022a 0x3dc16c40978026 0xe2c0438097012a 0xc8412240878026)) (q (w 0x13ba04bc50d09f2 0x13f207ec2d905ce 0xffc376810380a6 0x25c07e832108da) (w 0x7ec0fc81fd03ee 0x12403f4097844a 0x1bec03d40fd85b2 0x25c07e8321022a))))) (q (q (q (q (w 0x1ee00981fd010e 0x1e01d80070bfd 0xd1c043c3a30c39 0xc840ea8117052e) (w 0x5d426c8007007e 0x13f427c837302ee 0x1e00981cf039a 0x1fe288817700fd)) (q (w 0xbc006818d0279 0x17dc2ff823f02b6 0x25403f403b8076 0x88411180070076) (w 0x3d42a0838b00f6 0x4c01580df0022 0x11cc254862e800f 0x47419083a3074e))) (q (q (w 0x13f427c803f064e 0x5438c403f89f6 0xbcc03dc48d0c0a 0xb642d7850f069e) (w 0x14f204bc1c7012b 0x77414185390d46 0x73c10b803f012e 0x7ec0fc81fd03ee)) (q (w 0x139408b8150807f 0xd0c0438472812f 0x1e7c37682d307fe 0x40c024809706e6) (w 0x7dc03580950642 0x8940fd81f903fa 0x14f2035c013007e 0xd1429c82d30f3e)))) (q (q (q (w 0x1ac07e8321022a 0xfe00981fd007e 0xd3c17980f300f5 0x1ae27d84fd09f2) (w 0x30411f80ff0075 0x88c11081cd00fe 0xba434d829680f7 0x45411581dd068a)) (q (w 0x73c035807b0642 0x8841118227039a 0x37c0158007007e 0x4c00880f50a82) (w 0xb1402480c6800f 0x15842aa835d01ee 0x222015c0130716 0xec28184ed0226))) (q (q (w 0x88411181cf02ee 0x150406f838b0056 0x1c2b085350022 0x1ba2015c01301ea) (w 0x7ec0fc8015038e 0xe9c1e7403f8a6a 0x904259404980ee 0xb1437684a10562)) (q (w 0x14d40fc803f044a 0x156c1a7860505e6 0x1ba201fc5610aaa 0x88c11381cd02ea) (w 0x54024803f0442 0x156c1a782f30c0a 0x15542b087170056 0x3d42a08011000e))))))) (q (q (q (q (q (q (w 0x78c0ad8052800f 0x1aec33281ff019e 0xec28a80630a02 0x4c1e285330cca) (w 0x199407385be802b 0x1004359852903fe 0x37c1e28007002a 0x4c03140158716)) (q (w 0xfe0e580528057 0x6b4060820103a1 0x140403180dd0a2a 0xd3c11080f3007e) (w 0x14cc2ac81ff0cca 0x115406f80110aa6 0x4c00a83c5000e 0x117c1d68490807f))) (q (q (w 0x18c0c7835d0946 0x4c22a80db038e 0xeac33d82088093 0x10e410582ad09ae) (w 0x1d402482210bde 0x1e41f386b307d2 0x126200852d0a5e 0x120c09a808d0965)) (q (w 0x13ec27c8053869e 0x3442ff850880d7 0x1ac1d9806301ba 0x73c22f826f02c6) (w 0x8842df8171039a 0x10041e284550cca 0x5401f804903fe 0x4c003801101be)))) (q (q (q (w 0xfe25a8532802b 0x9c0f0830301d9 0x2ac04581870d6a 0x2401f850103a2) (w 0x149408b80030e8a 0xe2c01d81090112 0x5c413084eb08aa 0x19940ba81ff0442)) (q (w 0xd7a013c55f0a66 0x101c25983750486 0x175405b82110cf6 0x9c2ac83a5069e) (w 0x14cc2af81ff0cca 0xec431c40278aa6 0xdcc25886b3075e 0x100429685310ae2))) (q (q (w 0x47425484368077 0xfe0b1854f0792 0xecc2b882af0e51 0x9bc11081cd007e) (w 0x7fc22f81630b7e 0xfe33280270802 0xfc1d280530a9d 0x73422f826f02c6)) (q (w 0x100433282210b7e 0x37c013803b03fe 0x1e0038011002a 0xbe40038017072d) (w 0x5607881a6800f 0x1a013c30305d5 0x44c020403b8f52 0xec17c805f0f0a))))) (q (q (q (q (w 0x192a003c013000e 0x4c355403b8026 0x5ea020c007007f 0x2f42944049815e) (w 0x1240af40418082 0x50c1ab85290572 0x14e00982888093 0x2e2031c2470c4d)) (q (w 0x1d74165406b86a6 0x4c1a4407584ee 0x1ee009834280f3 0x18fa043c0130689) (w 0x4c269408d8026 0x25e009875a812b 0xa62055c0130225 0x4c0cc40af8026))) (q (q (w 0x2f6009822c8173 0x20a033c01300cd 0x4c12e40838026 0x4c03680868027) (w 0x15b409640138202 0x10405681110152 0x95419281328183 0xa9c3d680c102f6)) (q (w 0x32a060c0070082 0x182c00f860f001e 0x70c027822303f6 0x3e1c58529007a) (w 0x177402e808d0c81 0x3c00fc01305e2 0x1c02980c1000e 0x13e06780ea807b)))) (q (q (q (w 0x10401e80ad016a 0x43c05784de8083 0x28a046c10101de 0xf4046804f0f3a) (w 0x14c00780070082 0x264281400f800e 0x14a40c58294807b 0x2bc2734041801e)) (q (w 0x13e080823b021e 0x10401d80110081 0x43c05784ec8023 0x1d2046c1010f62) (w 0xd5a03ac011035a 0x3c0038075006a 0x2660a780758022 0x1201cc42d0071))) (q (q (w 0x14a40ff822104b6 0x26400880070072 0x1a400780750a52 0x3c03a85290022) (w 0x1862002c007085a 0x152c04f81c3030a 0x1eac08885470bd2 0x1d4003842d000a)) (q (w 0x162948011001e 0x2ec181826302bd 0xbc40a181150156 0x143c02585108073) (w 0x6b406280390a2e 0x10b400285290022 0xe60078075000e 0x2cc27d804b09f9)))))) (q (q (q (q (q (w 0x1c2168039007a 0x3c008852900ea 0x21c17b81b08073 0x27c18181a9030a) (w 0x7fc1d28463016e 0x10b400d808d009e 0x14a400881ad000e 0x1d401c8101000a)) (q (w 0xaf406c4005801e 0x12400340118452 0x14ac020800f035a 0x2a402a84de801f) (w 0x8841ae80bd022e 0x1c03a8041000a 0xd7401380948073 0xac178874700c6))) (q (q (w 0xe40e081c509e6 0x14d402080070286 0x15f4007800500ea 0x1a013c7a9001f) (w 0x404002805f017a 0x2e2002c027001e 0x1d7a007c29b02fe 0xec00240278056)) (q (w 0xadc0bd4005800e 0xfc002851a8057 0x1e0ed8005800e 0xb7a01cc215011d) (w 0x15642ad80e10b7a 0xd3c360403d8a42 0x54c00240418a72 0x12e0f680048093)))) (q (q (q (w 0x1202ac1e90009 0x354002406381ae 0x1d60f7800480d3 0x1204ac1f30009) (w 0x83c002409983e2 0x28e0fa8004813f 0x12056c1950009 0x79c00240af832e)) (q (w 0x2de0f580048167 0x1205cc27d0009 0xaac00240bb8616 0x306003814c817b) (w 0x1252062c6cb0009 0x164c0024007800e 0x32e1608004818f 0x12067c6cf0009))) (q (q (w 0x66c00240d18592 0x35e136800481ab 0x1206cc21d0009 0x4ec00240db8f96) (w 0x37e1b5800481bb 0x12070c6510009 0x20400240e78376 0x3ae37280048103)) (q (w 0x12076c2bb0009 0x7400240ef8326 0x3ce09f8004803b 0xfb2002c58f0009) (w 0x284037807100fa 0x1c601780c080df 0xf203ec1f700e9 0x2ec01b403d8082))))) (q (q (q (w 0x7dc04f82270a0a 0x1cc3bb84e0806f 0xe429e803701da 0x1ac29b87a90a82) (w 0x352020c5370f52 0xc0c23840bb806e 0xf2c21c833307fe 0x17040e383a30792)) (q (w 0x146c29e854101ab 0x12405b803d05de 0x31207ac041028e 0x2ec2a04045808a) (w 0x57411140bb81ea 0xbc03780c102b6 0xf407c80fb014a 0x96402280bb0a36))) (q (q (w 0x372017c041017e 0x2441c9403d8f1e 0x3403980d50142 0x1bc0ba807080df) (w 0x3600685c10142 0x3ec00680290a3d 0x14ec01b845501f2 0xf40178541009a)) (q (w 0x1ea40358041017e 0x14740b98040801b 0x1ddc063400d801a 0x10400687ad09c6) (w 0x11405e80c4801b 0x23c02985c70053 0x5f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,319765470221819914),(1,129207717257351),(2,139100167577754),(3,33538594660362),(6,1117024664420090038),(7,132506251952273),(8,9335151512112833700045),(9,139103322177569),(10,9335169517711894126649),(11,1499250),(12,806207561795199003),(13,16107044897),(14,100616723734642),(15,139104932864033),(16,1892535),(17,824246703007891591),(18,12214255649),(19,1085491215523250209),(20,129207784358003),(21,1139547609083560050),(23,16712032438),(24,66528171720759),(25,58830448975883),(26,1892466),(28,136354878374003),(29,2040039),(31,2039991),(33,129207784038539),(34,15772434587),(35,14832722075),(36,1925291),(37,12013887643),(39,1121524965176066081),(41,2039922),(42,12685041819),(43,136351656108070),(44,132502560841867),(46,10201727009),(47,1277985),(48,10133700634),(49,10537361547),(50,12683968544),(51,123709554925713),(52,10537361555),(54,139103053250593),(58,12617924778),(59,58830449418317),(60,123709555343520),(61,123709823844560),(62,11946770493),(63,76473413541176364218327068),(64,15168102514),(65,16174415905),(66,1245217),(67,123709823844512),(68,9298276037809067155484),(70,1135044010395533345),(71,246),(74,12617859226),(75,123709823328401),(76,12617924762),(77,136347160158240),(78,123151208153110),(79,16980091037),(81,11946770586),(83,132506856513651),(85,123705595469969),(86,12282388594),(87,12013690994),(88,5903665253400881897533),(89,12685041835),(90,138553498501153),(91,12684976283),(92,100616455241842),(99,10537361542),(101,1135043460707311730),(103,11408965664),(104,100616723710066),(105,16643792985),(107,15772041370),(108,139104396075210),(109,1925262),(110,15771041824),(111,139100905734177),(112,139104597278877),(113,16443138163),(115,1058430584089526386),(116,37783396497502135961526304),(117,11476811910),(118,103364428873842),(119,100617327558790),(120,139103321661585),(121,15771033632),(133,10403111055),(146,11812323463),(160,517972787932028935),(162,12214075406),(179,765642726669811734),(183,136351656050720),(200,16175128802),(222,224306882355276),(223,9150404794864540024864),(239,15705333875),(257,12415533088),(262,135804921208946),(265,1139543211977146528),(275,66524480462880),(295,4612231017211802509372),(300,15436898419),(315,1139547610090455154),(320,76473671845176427259707506),(323,16175128746),(330,128658296430642),(339,15033630753),(353,9335169525961721348211),(357,1139547610090717298),(362,76473745681697816966865112),(366,11140472847),(374,32989040082969),(375,1053968764360294442),(383,594266229594006014790428229686),(386,9187491977932741435480),(459,12214075418),(517,12214984736),(553,1121530463808848025),(576,224851335921670),(625,15033565217),(715,1117015865104793657),(737,1139543212648317098),(742,1392782),(746,563012083009683516),(747,563012083009585200),(750,136904298930380),(766,96768163577878),(768,68725987016736),(773,3691249678),(775,3691249690),(780,3758546994),(790,68725986951200),(797,3691249693),(800,10470228001),(802,9596829722),(810,96768433021074),(825,222109737918516),(831,4612231017211802509404),(834,11811479567),(847,7718240278),(859,27179311110),(866,132502560841870),(887,1515690),(888,131947905556497),(891,1139544862251368636),(896,11409694855),(904,1135044011470176432),(943,10470162465),(955,1187975),(962,1179681),(967,16644489273),(972,138554573144173),(978,16174735530),(980,1835041),(981,128657893703713),(982,15033663521),(988,136354475212833),(1002,16712081616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xd3c00280190729 0x14e40a3853b0a12 0x30c284809f012a 0xde01783970033) (w 0x9dc16580af0055 0x340178357006e 0xbe05f83968057 0x1e64177402b8056)) (q (w 0x33400082d0806f 0xa94054860b0192 0x150c31686f1072e 0x3401580530a36) (w 0x372000c5370222 0x165c06e400d838e 0xa0402380d68057 0xedc06c8259041a))) (q (q (w 0xf6024808f0b86 0x1592014c2590051 0x33a006c527001a 0x149430080e90866) (w 0xe2c1e2800d01e6 0xac000803d0092 0x39a006c02900a6 0x164362805b018e)) (q (w 0xa400687ad09c6 0x272000c0010092 0x14dc28d80a901a6 0xe5c05f8018801b) (w 0x504240401980a6 0x182c0de80330192 0x18043168077072e 0x14e42a1853b069e)))) (q (q (q (w 0x14dc00c851b00a6 0x63d48001001a 0x5c29b87a90135 0x6000803f0002) (w 0x882006c0b30585 0x5629e81bf002a 0x49200cc0ed03ee 0x1e3c30c402b8816)) (q (w 0xac00c40338a36 0x5ba00cc0390002 0x15a00cc01902e2 0xae28d860b0d0a) (w 0x19ca01ec06501d9 0x1adc11182250386 0xf4005860f0a86 0x6401581710a36))) (q (q (w 0x5f4015400b8072 0xbfc293400b8016 0x2a00cc5250a42 0x9c02e400b805e) (w 0x212007c101001e 0x9e02f87850156 0x2015c77701d5 0x1bda005c00b004e)) (q (w 0x1fa013c09901c6 0xbb411184f50c76 0x146c01381f7013e 0x88a013c0010052) (w 0x59c0b881c3000e 0x14401b814702d6 0xe5c0a280a9005a 0xbc01480270a36))))) (q (q (q (q (w 0x110c2208010800f 0x114c08d40118bba 0x9e03d80e10536 0xb5401383410fa9) (w 0x2c04780110426 0x1c42008c0070002 0xa4005801102fa 0x1e0058053000e)) (q (w 0x2342eb821b0ba9 0xa0c00f801b009e 0x404043830300f2 0x2c0038029001e) (w 0xb4c18240078002 0x14c000800b000e 0x96402140078016 0x36c06b80d101de))) (q (q (w 0x12400380010006 0x11412c80168007 0x2b2001c003000e 0x24c2fe400b801a) (w 0x88c0e08171036e 0x3c43af400d8442 0x7dc091800d01be 0x40058099000a)) (q (w 0x202005c003000e 0xd5c0a3800b006e 0xa52005c0070006 0x34405180118306) (w 0xfc00380030016 0x7dc04c400b800e 0x3c0918011001a 0x1c000800b002e)))) (q (q (q (w 0xc161400b8006 0x1c00b800b016e 0x6dc0b88202801b 0x51c01b401782da) (w 0x34065800d0006 0x360018357000e 0x1440498123002d 0x12c05f80fb01f2)) (q (w 0x2c000800d001e 0x1541614001800e 0x1bbc08581b6801b 0x2c00681230b9a) (w 0x3600380030002 0x17c09180610171 0x2c05f800d003a 0x5aa006c0070002))) (q (q (w 0x1f411181710c8a 0x5e000800b017e 0x24380802300b9 0x1a4080800701ca) (w 0x22403a800b00c6 0x340008017020e 0x3406580030022 0x1e940018357000e)) (q (w 0x1c01f80070002 0x182c16e82228003 0xc01584e28007 0x2640fb81310a36) (w 0x1502003c00101d6 0x7dc00a8019044e 0x1e00380d70132 0x1e003802b0f09)))))) (q (q (q (w 0x409380030a35 0x19fa001c09903ee 0x2d400d824f0162 0x1eb43dc808b000a) (w 0x40406b87ab054e 0x190404b875e8013 0x1382002c00500da 0xc404482d300ce)) (q (w 0x142a0810f020e 0x1c00180250012 0xe0518001006a 0xe00181830065) (w 0x40018049014d 0x41438002800b 0xe0008035000a 0x4c29b4005805e))) (q (q (w 0x2a4088869f05a6 0x2240338784800f 0x44408382d30a6e 0x9400380a90d3e) (w 0x6440004007800a 0xd402481df000e 0x1a432a40098002 0x3c04187ad02fe)) (q (w 0x240018005000e 0x40108001006a 0x10076 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h39 h43 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u87 := (R (R (R Z4022 u23 23) u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1506,Z2966,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R u98 Z1950 98),Z3327,(R u65 Z447 65)⟩,⟨Z777,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3938,Z777⟩,⟨(R u84 Z1227 84),(R u84 Z2682 84),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u127 Z3049 127),(R u65 Z130 65)⟩,⟨(R u15 Z524 15),(R u45 (R u43 Z2065 43) 45),Z3546,(R u15 Z524 15)⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),Z2371,Z4045,(R (R (R Z938 u17 17) u20 20) u23 23)⟩,⟨(R u18 Z1293 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1801 34),Z3100,(R u65 Z232 65)⟩,⟨(R u15 Z621 15),(R u98 Z2160 98),Z3756,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2476,(R (R Z4112 u39 39) u103 103),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1394,(R (R Z2804 u86 86) u114 114),Z1394,Z1394⟩⟩,⟨⟨Z356,Z1905,(R (R (R Z3200 u61 61) u64 64) u190 190),Z356⟩,⟨(R Z694 u142 142),(R u43 Z2233 43),(R (R Z3906 u39 39) u103 103),(R Z694 u142 142)⟩,⟨(R u18 Z1088 18),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4164,(R u18 Z1088 18)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z2912,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1514 32),Z2977,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z483 u2 2),Z2028,Z3385,(R Z483 u2 2)⟩,⟨(R u15 Z782 15),(R u45 Z2332 45),(R (R Z3949 u39 39) u103 103),(R u15 Z782 15)⟩,⟨Z1247,(R u84 Z2693 84),Z1247,Z1247⟩⟩,⟨⟨(R u84 Z187 84),(R u98 Z1735 98),(R u127 Z3062 127),(R u84 Z187 84)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3613,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u84 Z951 84),(R Z2380 u109 109),(R (R Z4053 u39 39) u103 103),(R u84 Z951 84)⟩,⟨(R u18 Z1303 18),Z2757,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),Z3113,(R u65 Z239 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3816,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1032,(R Z2486 u128 128),Z4139,Z1032⟩,⟨Z1404,Z2872,Z1404,Z1404⟩⟩,⟨⟨Z401,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z401⟩,⟨Z715,Z2262,Z3914,Z715⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2642 u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1479,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2992,(R u1 Z101 1)⟩,⟨(R (R Z510 u66 66) u90 90),Z2051,Z3491,(R (R Z510 u66 66) u90 90)⟩,⟨(R u32 (R u15 Z787 15) 32),(R u45 Z2339 45),Z3957,(R u32 (R u15 Z787 15) 32)⟩,⟨(R Z1260 u17 17),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z207 1),Z1746,Z3086,(R u1 Z207 1)⟩,⟨Z565,(R u34 Z2131 34),Z3639,Z565⟩,⟨(R u87 Z962 87),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4061,(R u87 Z962 87)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2768,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),(R Z3122 u128 128),Z300⟩,⟨(R u45 Z637 45),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3849,(R u45 Z637 45)⟩,⟨(R u87 Z1063 87),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4155,(R u87 Z1063 87)⟩,⟨(R Z1418 u20 20),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z1418 u20 20),(R Z1418 u20 20)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1932 98),(R Z3228 u125 125),(R u1 Z421 1)⟩,⟨Z721,Z2268,Z3923,Z721⟩,⟨Z1182,Z2647,Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z2947,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1618 32),(R (R Z3015 u90 90) u114 114),(R u65 Z126 65)⟩,⟨(R u15 Z518 15),Z2055,Z3500,(R u15 Z518 15)⟩,⟨Z821,Z2367,Z4034,Z821⟩,⟨(R (R Z1282 u81 81) u90 90),Z2736,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z225 65)⟩,⟨Z613,(R u98 Z2148 98),Z3670,Z613⟩,⟨(R u84 (R u82 Z999 82) 84),Z2463,(R (R Z4108 u39 39) u103 103),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1389 u95 95),Z2782,(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u87 Z329 87),(R u45 Z1860 45),Z3196,(R u87 Z329 87)⟩,⟨(R (R Z666 u79 79) u109 109),(R u43 Z2228 43),Z3895,(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4160,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),(R (R Z2906 u119 119) u128 128),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),Z3317,(R u65 Z437 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u45 Z2285 45),Z3934,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1205 u20 20) u23 23),Z2664,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u32 Z1501 32),(R Z2961 u125 125),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1507,Z2968,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z2011,Z3328,(R u65 Z449 65)⟩,⟨(R u15 Z778 15),Z2329,Z3939,(R u15 Z778 15)⟩,⟨Z1235,Z2690,Z1235,Z1235⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u127 Z3051 127),(R u84 Z175 84)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u43 Z2067 43),Z3559,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u87 (R u84 Z948 84) 87),Z2374,Z4046,(R u87 (R u84 Z948 84) 87)⟩,⟨(R u18 Z1297 18),Z2753,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1802 34),Z3105,(R u65 Z233 65)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z2163 98),Z3773,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2482 u128 128),(R (R Z4113 u39 39) u103 103),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u32 Z1395 32),(R (R Z2805 u86 86) u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z386,(R u34 Z1906 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z386⟩,⟨(R Z695 u142 142),Z2235,Z3909,(R Z695 u142 142)⟩,⟨(R u18 Z1089 18),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4165,(R u18 Z1089 18)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z2921,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1515 32),Z2978,Z88⟩,⟨Z486,Z2030,Z3415,Z486⟩,⟨(R u32 (R u15 Z783 15) 32),(R u45 Z2333 45),Z3952,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1248,Z2700,Z1248,Z1248⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1736 98),(R Z3068 u107 107),(R u1 Z195 1)⟩,⟨Z541,Z2117,Z3632,Z541⟩,⟨(R u84 Z952 84),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z4056,(R u84 Z952 84)⟩,⟨(R u18 Z1306 18),Z2761,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1827 98),(R Z3118 u128 128),(R Z270 u2 2)⟩,⟨(R u15 Z632 15),(R (R (R u43 Z2192 43) u47 47) u171 171),Z3823,(R u15 Z632 15)⟩,⟨Z1043,(R Z2487 u128 128),Z4140,Z1043⟩,⟨(R u32 Z1406 32),Z2875,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨Z403,(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z403⟩,⟨Z717,Z2265,Z3916,Z717⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2643 u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1481,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1548 u86 86) u90 90) u96 96),Z2994,(R u1 Z103 1)⟩,⟨Z512,Z2052,Z3493,Z512⟩,⟨Z814,Z2341,Z3958,Z814⟩,⟨Z1273,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z211 1),(R u43 Z1754 43),Z3087,(R u1 Z211 1)⟩,⟨Z595,(R u34 Z2132 34),Z3641,Z595⟩,⟨Z963,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4063,Z963⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2776 u50 50),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1839 98),(R Z3123 u128 128),(R u15 Z302 15)⟩,⟨(R u45 Z638 45),Z2223,Z3854,(R u45 Z638 45)⟩,⟨(R u87 Z1064 87),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4156,(R u87 Z1064 87)⟩,⟨(R u84 Z1428 84),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1936 98),(R Z3229 u128 128),(R u1 Z423 1)⟩,⟨Z723,Z2269,Z3924,Z723⟩,⟨(R u32 Z1196 32),Z2652,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2953,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1620 32),(R (R Z3016 u90 90) u114 114),(R u65 Z127 65)⟩,⟨(R u43 (R u15 Z519 15) 43),Z2057,Z3517,(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R Z824 u79 79) u96 96),Z2368,(R (R Z4038 u39 39) u103 103),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2747 u119 119) u125 125),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z226 65)⟩,⟨Z616,(R u98 Z2151 98),Z3689,Z616⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2465,(R (R Z4109 u39 39) u103 103),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R Z1390 u95 95),Z2787,(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u87 Z332 87),(R u45 Z1872 45),Z3197,(R u87 Z332 87)⟩,⟨(R (R Z667 u79 79) u109 109),(R u43 Z2229 43),Z3896,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z1077 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4161,(R u18 Z1077 18)⟩,⟨Z1447,(R (R Z2907 u119 119) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1943 98),Z3318,(R u65 Z440 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u45 Z2294 45),Z3935,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u87 (R u84 Z1214 84) 87),Z2678,(R u87 (R u84 Z1214 84) 87),(R u87 (R u84 Z1214 84) 87)⟩,⟨(R u32 Z1502 32),(R Z2963 u125 125),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z2969,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),Z2025,Z3375,(R u65 Z450 65)⟩,⟨(R u15 Z779 15),(R u45 Z2330 45),Z3944,(R u15 Z779 15)⟩,⟨Z1236,(R u84 Z2691 84),Z1236,Z1236⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R u127 Z3055 127),(R u84 Z184 84)⟩,⟨(R u15 Z529 15),(R u45 (R u43 Z2076 43) 45),Z3560,(R u15 Z529 15)⟩,⟨(R u87 (R u84 Z949 84) 87),Z2375,Z4048,(R u87 (R u84 Z949 84) 87)⟩,⟨(R u18 Z1299 18),Z2755,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1810 34),Z3111,(R u65 Z237 65)⟩,⟨(R u45 Z628 45),Z2166,Z3774,(R u45 Z628 45)⟩,⟨(R u84 Z1021 84),(R Z2484 u128 128),Z4136,(R u84 Z1021 84)⟩,⟨(R u32 Z1400 32),Z2859,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z389,(R u34 Z1910 34),Z3220,Z389⟩,⟨Z703,Z2240,Z3912,Z703⟩,⟨(R u18 Z1094 18),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4167,(R u18 Z1094 18)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z2922,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1516 32),(R Z2989 u50 50),(R u1 Z99 1)⟩,⟨Z498,Z2031,Z3488,Z498⟩,⟨(R u15 Z784 15),(R u45 Z2335 45),Z3955,(R u15 Z784 15)⟩,⟨Z1254,Z2710,Z1254,Z1254⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1739 98),Z3071,(R u1 Z205 1)⟩,⟨Z546,(R u34 Z2119 34),Z3635,Z546⟩,⟨(R u87 Z960 87),Z2435,Z4059,(R u87 Z960 87)⟩,⟨Z1341,Z2762,Z1341,Z1341⟩⟩,⟨⟨Z288,(R u98 Z1828 98),(R Z3119 u128 128),Z288⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3847,(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1044 u17 17) u23 23),Z2488,Z4153,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u32 Z1407 32),Z2878,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z405,(R u34 Z1918 34),(R (R Z3226 u125 125) u128 128),Z405⟩,⟨Z719,Z2266,Z3917,Z719⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2645 u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1490,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1552 u86 86) u90 90) u96 96),Z2997,(R u1 Z104 1)⟩,⟨(R u15 Z513 15),Z2053,Z3495,(R u15 Z513 15)⟩,⟨Z816,Z2343,Z3959,Z816⟩,⟨Z1274,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z212 1),(R u43 Z1766 43),Z3091,(R u1 Z212 1)⟩,⟨Z607,(R u34 Z2134 34),Z3642,Z607⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4064,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2778 u50 50),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z305 15),Z1850,Z3177,(R u15 Z305 15)⟩,⟨Z650,(R u43 Z2224 43),Z3866,Z650⟩,⟨(R u87 Z1065 87),Z2525,Z4157,(R u87 Z1065 87)⟩,⟨(R u84 Z1429 84),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1937 98),(R u127 Z3258 127),(R u1 Z426 1)⟩,⟨(R u15 Z725 15),(R u45 Z2281 45),(R (R Z3928 u39 39) u103 103),(R u15 Z725 15)⟩,⟨(R u32 Z1197 32),Z2653,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2959 u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1623 32),(R (R Z3017 u90 90) u114 114),(R u65 Z128 65)⟩,⟨(R u43 Z521 43),(R Z2060 u103 103),Z3521,(R u43 Z521 43)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2369,Z4041,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2748 u119 119) u125 125),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z227 65),Z1799,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z227 65)⟩,⟨Z617,(R u98 Z2154 98),Z3691,Z617⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2466,(R (R Z4110 u39 39) u103 103),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1392 u95 95),Z2793,(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1875 u33 33) u39 39),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z668 u79 79) u109 109),(R u43 Z2230 43),Z3901,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),Z2594,Z4162,(R u18 Z1081 18)⟩,⟨Z1453,(R (R Z2909 u119 119) u128 128),Z1453,Z1453⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1944 98),Z3321,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3936,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u87 (R u84 Z1215 84) 87),Z2679,(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨(R u32 Z1503 32),(R Z2964 u125 125),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1513 32),Z2971,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),Z2027,Z3382,(R u65 Z452 65)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u45 Z2331 45),Z3945,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1242,(R u84 Z2692 84),Z1242,Z1242⟩⟩,⟨⟨Z185,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3057 127),Z185⟩,⟨(R u43 (R u15 Z530 15) 43),(R u45 (R u43 Z2077 43) 45),Z3582,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z2377 u109 109),Z4049,(R u87 (R u84 Z950 84) 87)⟩,⟨(R u18 Z1302 18),Z2756,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1811 34),Z3112,(R u65 Z238 65)⟩,⟨(R u15 Z630 15),(R u43 Z2174 43),Z3813,(R u15 Z630 15)⟩,⟨Z1023,(R Z2485 u128 128),Z4137,Z1023⟩,⟨(R u32 Z1401 32),Z2871,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z392,(R u34 Z1912 34),Z3222,Z392⟩,⟨Z706,Z2261,Z3913,Z706⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z2641 u119 119),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z1478,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1536,(R Z2990 u50 50),(R u1 Z100 1)⟩,⟨(R (R Z509 u66 66) u90 90),(R Z2033 u39 39),Z3489,(R (R Z509 u66 66) u90 90)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u45 Z2337 45),Z3956,(R u32 (R u15 Z785 15) 32)⟩,⟨(R Z1256 u17 17),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3085,(R u1 Z206 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z2128 34),Z3637,(R (R Z564 u79 79) u107 107)⟩,⟨(R u87 Z961 87),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4060,(R u87 Z961 87)⟩,⟨Z1344,Z2767,Z1344,Z1344⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1836 98),(R Z3120 u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3848,(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2499,Z4154,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 Z1413 32),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),(R u1 Z420 1)⟩,⟨Z720,Z2267,Z3918,Z720⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2646 u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2940,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1617 32),Z3003,(R u65 Z125 65)⟩,⟨(R u15 Z517 15),Z2054,Z3496,(R u15 Z517 15)⟩,⟨Z818,Z2355,Z3960,Z818⟩,⟨Z1280,Z2733,Z1280,Z1280⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1769 u33 33) u39 39),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u1 Z213 1)⟩,⟨Z612,(R u98 Z2145 98),Z3651,Z612⟩,⟨(R u84 (R u82 Z998 82) 84),Z2462,(R (R Z4105 u39 39) u103 103),(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z1388 u95 95),Z2781,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1852,Z3195,(R (R Z323 u23 23) u39 39)⟩,⟨Z652,(R u43 Z2226 43),Z3868,Z652⟩,⟨Z1069,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4158,Z1069⟩,⟨Z1430,Z2901,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1938 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u65 Z434 65)⟩,⟨(R u15 Z735 15),(R u45 Z2283 45),Z3931,(R u15 Z735 15)⟩,⟨(R u32 Z1202 32),Z2655,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1500,(R Z2960 u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u127 Z3045 127),(R u65 Z129 65)⟩,⟨(R u43 Z522 43),Z2064,Z3524,(R u43 Z522 43)⟩,⟨Z917,Z2370,Z4044,Z917⟩,⟨(R u18 Z1290 18),(R (R Z2750 u119 119) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1800 34),Z3099,(R u65 Z231 65)⟩,⟨Z618,(R u98 Z2157 98),Z3742,Z618⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2470,(R (R Z4111 u39 39) u103 103),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z1393 u95 95),(R (R Z2802 u86 86) u114 114),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨Z353,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z3199 u61 61) u64 64) u190 190),Z353⟩,⟨(R (R Z670 u79 79) u109 109),(R u43 Z2231 43),Z3902,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z1087 18),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4163,(R u18 Z1087 18)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2910 u119 119) u128 128),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1948 98),Z3325,(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3937,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u87 Z1218 87),(R u84 Z2680 84),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u32 Z1504 32),Z2965,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
