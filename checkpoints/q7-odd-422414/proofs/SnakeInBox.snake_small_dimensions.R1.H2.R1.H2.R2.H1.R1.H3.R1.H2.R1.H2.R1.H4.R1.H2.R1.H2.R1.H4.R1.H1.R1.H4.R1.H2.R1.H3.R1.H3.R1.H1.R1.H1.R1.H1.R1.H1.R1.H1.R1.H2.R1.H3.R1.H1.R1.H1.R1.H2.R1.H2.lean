import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2084043 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16643981413) (lf 286727) (lf 286727)) (lf 10994736881380117200906) (lf 1080978823225868432) (lf 134156727894194)) (node (lf 1171471) (lf 133603213598867) (lf 66526426882073) (lf 3244301)) (node (lf 1237015) (lf 103366643826842) (lf 1835222) (lf 9664200720)) (node (lf 103914386186389) (lf 15638143177) (lf 1925227) (lf 131953073193006))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 1450125) (lf 133055135768722) (lf 136905641320661)) (node (lf 95667109314694) (lf 31339772796951) (lf 119311441666201) (lf 3178801)) (node (lf 118207768879239) (lf 139100906021021) (lf 63229100089443) (lf 10201071640)) (node (lf 180238) (lf 7315497035) (lf 68727060930667) (lf 12482773050))) (node (node (lf 83572548509830) (lf 96218744414351) (lf 14564368533) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 6174687306) (lf 3211591)) (node (lf 101715631349897) (lf 1745097) (lf 57181517660198) (lf 10469531676)) (node (lf 827445) (lf 8707854109071898132620) (lf 16980484301) (lf 15704342592))) (node (node (lf 11476787339) (lf 16174686383) (lf 119311441748119) (lf 139104664527069)) (node (lf 10403111059) (lf 12416630936) (lf 53332555702301) (lf 3309933)) (node (lf 483355) (lf 126458200121478) (lf 66527500755017) (lf 827427)) (node (lf 126455515504774) (lf 7584096337) (lf 132506990739632) (lf 128657222615126)))) (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 12550758539) (lf 5839167571) (lf 2007157)) (node (lf 139279) (lf 133053390676114) (lf 66526963769417) (lf 3277079)) (node (lf 5838675991) (lf 35738222026805) (lf 6510313560) (lf 9664503824)) (node (lf 121508719763613) (lf 1663051) (lf 59380809351210) (lf 102266795671606))) (node (node (lf 11208351879) (lf 1941645) (lf 6241820755) (lf 136355885498580)) (node (lf 114908697059469) (lf 30790016974870) (lf 136903762026649) (lf 3309875)) (node (lf 819738705199775878) (lf 35738154893360) (lf 133606435250403) (lf 10201374744)) (node (lf 123705863938193) (lf 7315496973) (lf 13429734148749317144652) (lf 12483076154))) (node (node (lf 1006739467) (lf 96768768655502) (lf 9003002018649834406036) (lf 136905574121688)) (node (lf 1204243) (lf 35737953558553) (lf 1810525) (lf 3211609)) (node (lf 7969822190145161576596) (lf 5839069255) (lf 128108608643239) (lf 126454307012636)) (node (lf 56628003282983) (lf 5033746447) (lf 62129722695729) (lf 16912449600))) (node (node (lf 13624500363) (lf 1466419) (lf 14430134423) (lf 139104597278908)) (node (lf 14161240211) (lf 33539064487979) (lf 123709890928797) (lf 3277173)) (node (lf 102814874558603) (lf 7047028807) (lf 108807456308923179341512744) (lf 16241279011)) (node (lf 7046766631) (lf 62128917192777) (lf 1990771) (lf 138552827412566)))) (node (node (node (node (lf 1006706695) (lf 133056611369066) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 5839151123) (lf 68727329415253)) (node (lf 3154239495) (lf 4094107701) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 5838659603) (lf 68723570860061) (lf 15101305041) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 614411) (lf 130307900334251) (lf 123157516910646))) (node (node (lf 13356032135) (lf 26941189349391) (lf 7852499029) (lf 66528306077785)) (node (lf 114908697043081) (lf 101717107957911) (lf 136903761928345) (lf 3350935)) (node (lf 48932092846103) (lf 581699) (lf 827491) (lf 133051108442136)) (node (lf 123156108083344) (lf 15906480331) (lf 132507057873101) (lf 133053390143546))) (node (node (lf 2885902347) (lf 35737416622097) (lf 48934106488855) (lf 2072701)) (node (lf 5570224147) (lf 66524279136281) (lf 6510321693) (lf 3342691)) (node (lf 1269787) (lf 5839052807) (lf 127558852821158) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 4966629390) (lf 62129655578672) (lf 15704342595))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 53332287348821) (lf 3187075)) (node (lf 10182981059645553156114) (lf 32989308665898) (lf 139103053717661) (lf 3187075)) (node (lf 102264984453258) (lf 5973286921) (lf 132506789404873) (lf 102266258800686)) (node (lf 7046897705) (lf 123709085556881) (lf 63779392733234) (lf 131956428636256)))) (node (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 1548459) (lf 133605092925651) (lf 112434528969722038816768052)) (node (lf 96216999387271) (lf 7852236853) (lf 123709622509769) (lf 3326247)) (node (lf 84023517546404981246148614) (lf 11658630518499585720348) (lf 15101206689) (lf 10200834072)) (node (lf 8117414157133615890572) (lf 15705137290) (lf 129758144315562) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 26391433527310) (lf 16443416787) (lf 66528238960728)) (node (lf 114909770817673) (lf 828762948696850582) (lf 6241804363) (lf 3260741)) (node (lf 101715631349909) (lf 827465) (lf 1892455) (lf 95667980976156)) (node (lf 811043) (lf 14027432077) (lf 15906726093) (lf 14362001472))) (node (node (lf 10403029131) (lf 62126769446953) (lf 48384350666774) (lf 68727262249052)) (node (lf 10134659219) (lf 66524816023593) (lf 8389369885) (lf 3309929)) (node (lf 3959644179) (lf 118210990497927) (lf 1908841) (lf 12482723875)) (node (lf 127005338427527) (lf 5436448785) (lf 132507057856689) (lf 16912449603))) (node (node (lf 10537279629) (lf 92487031319405306755432466) (lf 66526963769431) (lf 3293443)) (node (lf 117108525703317) (lf 103916399648939) (lf 1135030266232471708) (lf 9663963152)) (node (lf 414364153013288972) (lf 13490512009) (lf 136355549880550) (lf 123156980039726)) (node (lf 58827026554891) (lf 132505178546321) (lf 134706483716275) (lf 15435874405))))) (node (node (node (node (node (lf 286739) (lf 16912449637) (lf 286739) (lf 286739)) (lf 12550791339) (lf 1080987069898653840) (lf 134156727763122)) (node (lf 1140973579) (lf 102266796662930) (lf 66526963769429) (lf 3227925)) (node (lf 1677910035) (lf 103366643761306) (lf 1843297) (lf 9664225296)) (node (lf 121506572230805) (lf 14564270217) (lf 59930565173323) (lf 133052584837166))) (node (node (lf 11208302727) (lf 1941681) (lf 133055269986450) (lf 139104664576213)) (node (lf 1187857) (lf 31339772698647) (lf 136903762043033) (lf 3244337)) (node (lf 118209782161559) (lf 16980091037) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 1745010702) (lf 6241787981) (lf 62129722712141) (lf 12482797626))) (node (node (lf 109960827576454) (lf 792729753094504590) (lf 16443482325) (lf 136905641238713)) (node (lf 7674638256168252850316) (lf 31339772813337) (lf 6174687258) (lf 3342663)) (node (lf 119309428007049) (lf 1745101) (lf 57181517430822) (lf 117658213859356)) (node (lf 1315106070263562274) (lf 5436432455) (lf 1135039063399416012) (lf 16107044928))) (node (node (lf 13624270987) (lf 132503030849681) (lf 14564384967) (lf 139104664395965)) (node (lf 12013723795) (lf 16644513974) (lf 68725987057693) (lf 3342701)) (node (lf 3959644179) (lf 1646665) (lf 66527500754985) (lf 15435874339)) (node (lf 126456052375686) (lf 6510223377) (lf 132506990543024) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 15772115115) (lf 63227757764691) (lf 68727597867123)) (node (lf 3154255887) (lf 3825639475) (lf 53332287234073) (lf 3178789)) (node (lf 47830433718279) (lf 35738222026781) (lf 6510313552) (lf 126453501706256)) (node (lf 121508719730837) (lf 630859) (lf 59380809154602) (lf 12214337590))) (node (node (lf 13355835527) (lf 1062952877965000844) (lf 7852433491) (lf 138554908754132)) (node (lf 88520417992841) (lf 30790016876566) (lf 136904298930377) (lf 3178813)) (node (lf 963853893275631750) (lf 4362567736) (lf 15705358563) (lf 126454038577176)) (node (lf 123705863905425) (lf 3984911095072614334476) (lf 13429788191944845590604) (lf 126456320278586))) (node (node (lf 1812062219) (lf 96218677297294) (lf 1761367) (lf 136905574121656)) (node (lf 1812111379) (lf 66524816023607) (lf 6510321749) (lf 3318163)) (node (lf 7969822186296669536392) (lf 6912811079) (lf 128108608413863) (lf 128653330300956)) (node (lf 30239724199943) (lf 5369315398) (lf 62129722499121) (lf 14362001475))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 14430036119) (lf 139104060407996)) (node (lf 14161436819) (lf 33539064487963) (lf 139103322218701) (lf 3309941)) (node (lf 85772310036618) (lf 5973352521) (lf 108807751456828358694338600) (lf 16643981347)) (node (lf 3825606697) (lf 53331750363153) (lf 64329148555347) (lf 15033213024)))) (node (node (node (node (lf 4764803079) (lf 136355146301546) (lf 4764803079) (lf 4764803079)) (lf 129204361715851) (lf 63227757748243) (lf 68727329415221)) (node (lf 122887) (lf 3825639445) (lf 123709622509781) (lf 3309861)) (node (lf 3691175943) (lf 35738221977629) (lf 15101304993) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 7181262859) (lf 130307900137643) (lf 12214640694))) (node (node (lf 7305658333200028598407) (lf 26941189316623) (lf 7852433429) (lf 66528306077753)) (node (lf 114909770817677) (lf 100617327796375) (lf 9150593986187843240136) (lf 3178821)) (node (lf 396347555212083220) (lf 614467) (lf 860261) (lf 136349643374616)) (node (lf 319523) (lf 13758980237) (lf 16175177963) (lf 136351925076026))) (node (node (lf 5033385995) (lf 62126769446959) (lf 47834326425623) (lf 68727329366109)) (node (lf 3422773267) (lf 35737953542169) (lf 8389369941) (lf 3178857)) (node (lf 3959660571) (lf 6912794631) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 62129655382064) (lf 16107044931))) (node (node (lf 9731940491) (lf 63225878437907) (lf 66526426882133) (lf 3195139)) (node (lf 86321931657363) (lf 32989308665882) (lf 139103053652125) (lf 3219847)) (node (lf 1286173) (lf 14027399367) (lf 136904835915977) (lf 11677466670)) (node (lf 1400875) (lf 132505178579089) (lf 63779392602162) (lf 133055940280416)))) (node (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 1400973) (lf 133604958691475) (lf 112434676543674628493180980)) (node (lf 79174434898054) (lf 7852171285) (lf 136904298930391) (lf 3162411)) (node (lf 100615582834835) (lf 11658900734477227950108) (lf 123709890961617) (lf 95667712540696)) (node (lf 1812127759) (lf 1679437) (lf 1062978719843958954) (lf 133053121708086))) (node (node (lf 110510650499207) (lf 26391433494542) (lf 14295916693) (lf 66528238960696)) (node (lf 114910844559497) (lf 101167352037526) (lf 6241804315) (lf 3293509)) (node (lf 101715094446217) (lf 827469) (lf 57731273482311) (lf 100066027552796)) (node (lf 335907) (lf 15906611405) (lf 139104396091597) (lf 15033172032))) (node (node (lf 11476770955) (lf 62126769446929) (lf 47834259308566) (lf 68727262249020)) (node (lf 10403094675) (lf 66524816023577) (lf 68725987057749) (lf 3342697)) (node (lf 221203) (lf 127008023044231) (lf 66528037642343) (lf 524323)) (node (lf 127005875298439) (lf 6510223433) (lf 132507057660081) (lf 123159664394326))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 53332287348761) (lf 3326211)) (node (lf 85772108734610) (lf 103916399648923) (lf 1135030266232406172) (lf 95667175669776)) (node (lf 88521223397525) (lf 14564335817) (lf 131957033582792) (lf 11677769774)) (node (lf 58827831861259) (lf 132506252353681) (lf 134706483585203) (lf 15704342629))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745452171) (lf 1080987069898621072) (lf 1099011914909499570)) (node (lf 1140973575) (lf 133053390700723) (lf 53332287332377) (lf 3277077)) (node (lf 1677910023) (lf 102816283967642) (lf 53332555800657) (lf 117657408552976)) (node (lf 121506572230797) (lf 15638012041) (lf 59930565173291) (lf 136351119769646))) (node (node (lf 13355786375) (lf 1548429) (lf 1744981) (lf 139104933028053)) (node (lf 26939175854093) (lf 30239992635415) (lf 136904298930389) (lf 3162419)) (node (lf 118209782145171) (lf 138551150198940) (lf 106994141352965631956762658) (lf 117657945423896)) (node (lf 88521223381137) (lf 7315529805) (lf 68726792478797) (lf 117660227125306))) (node (node (lf 109961364447366) (lf 96768768688294) (lf 14832803989) (lf 136905641107641)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 6174621722) (lf 3162451)) (node (lf 6789122479188201341064) (lf 14228750536) (lf 56631426072614) (lf 123155772080156)) (node (lf 1368103) (lf 5436432399) (lf 1974385) (lf 16241279040))) (node (node (lf 11476885643) (lf 16174686353) (lf 14564384919) (lf 139104597410012)) (node (lf 14161207443) (lf 16644513944) (lf 68725718556701) (lf 3285391)) (node (lf 3959644171) (lf 5436416071) (lf 66528037642313) (lf 15704342563)) (node (lf 3288670247) (lf 7583965201) (lf 132506722107568) (lf 133055269191766)))) (node (node (node (node (lf 9799024774) (lf 138553901154406) (lf 9799024774) (lf 9799024774)) (lf 15771984011) (lf 7718215763) (lf 66528306159701)) (node (lf 3154239499) (lf 4094074931) (lf 66526963769369) (lf 3195173)) (node (lf 47832447000599) (lf 68723839311931) (lf 6510280784) (lf 128652524994576)) (node (lf 121508719730829) (lf 7181279307) (lf 58830449360938) (lf 12214362166))) (node (node (lf 11208417415) (lf 1433647) (lf 6241853525) (lf 138555110105300)) (node (lf 114908697059465) (lf 30239925518358) (lf 123709622395033) (lf 3277117)) (node (lf 963870385950048390) (lf 4362567728) (lf 16242229475) (lf 128653061865496)) (node (lf 123156108116120) (lf 14027432139) (lf 13429788193594314358860) (lf 128655343566906))) (node (node (lf 2885804043) (lf 1450033) (lf 48934106587207) (lf 136905573990584)) (node (lf 1812127763) (lf 31339772715033) (lf 6510321741) (lf 3162467)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 127008828350631) (lf 131951865233436)) (node (lf 56628540203047) (lf 5369315342) (lf 62129454063665) (lf 15033172035))) (node (node (lf 1206980094371930122) (lf 63225878454323) (lf 972895731106496662) (lf 1139544861982818492)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 123709890863261) (lf 3342709)) (node (lf 102265051635858) (lf 7047094345) (lf 108807751488355205353373736) (lf 16912449571)) (node (lf 3288670217) (lf 62128917192721) (lf 63228563054643) (lf 126458870415456)))) (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 7718199315) (lf 68727597867093)) (node (lf 385039) (lf 7852204085) (lf 136903762043093) (lf 3326245)) (node (lf 5838659591) (lf 68723839311925) (lf 15101272273) (lf 138548129792016)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 129758144512202) (lf 126456051843126))) (node (node (lf 1122313) (lf 216198623455920142) (lf 14564368595) (lf 66528305946681)) (node (lf 114910844559501) (lf 101167352135846) (lf 8265118743802991411352) (lf 3195205)) (node (lf 396347555212083208) (lf 680003) (lf 893029) (lf 138548666662936)) (node (lf 352291) (lf 14832771277) (lf 139104127639757) (lf 138550948364346))) (node (node (lf 5033517067) (lf 62125695688721) (lf 48384350765126) (lf 68727329366077)) (node (lf 5570256915) (lf 66524816023605) (lf 6241820701) (lf 3211625)) (node (lf 237595) (lf 98531217821732469624815622) (lf 127558852591782) (lf 11677319203)) (node (lf 100617059360903) (lf 6510223437) (lf 62129386946608) (lf 16241279043))) (node (node (lf 10537246859) (lf 92484965266054652776169490) (lf 48934106603545) (lf 3227907)) (node (lf 117108257235091) (lf 32989308600346) (lf 1135030266232471756) (lf 83572547584016)) (node (lf 51131384569883) (lf 14564270279) (lf 136905372803273) (lf 11677491246)) (node (lf 32438747488267) (lf 132506252353737) (lf 63228495937586) (lf 136354475212896)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 1941675) (lf 133605092909203) (lf 112434676557187076642734132)) (node (lf 95667176464522) (lf 1499191) (lf 123709622509721) (lf 3244331)) (node (lf 118207768879251) (lf 12685107357) (lf 1013430876934635680) (lf 100065759117336)) (node (lf 213014) (lf 5436448843) (lf 129207784521898) (lf 136351656640566))) (node (node (lf 110511187370119) (lf 25841342136334) (lf 14832836821) (lf 66528238829624)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 6241738779) (lf 3342661)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 57731273482279) (lf 102265050841116)) (node (lf 434211) (lf 14832738445) (lf 16980517101) (lf 827456))) (node (node (lf 13624254603) (lf 11216124826914795094032) (lf 14564384979) (lf 68727262117948)) (node (lf 12013707411) (lf 66524279021593) (lf 53332555767837) (lf 3178861)) (node (lf 3959644171) (lf 117661167575174) (lf 62129454243913) (lf 14362001443)) (node (lf 100067236438150) (lf 7583965257) (lf 132506789224625) (lf 14362124374))) (node (node (lf 13758505101) (lf 133603213631667) (lf 66526426882121) (lf 3350935)) (node (lf 116558434312338) (lf 102816351084699) (lf 1135028616360984732) (lf 100065222246416)) (node (lf 121506840682651) (lf 15638077641) (lf 136355080093896) (lf 126455514972206)) (node (lf 10994520702000933650442) (lf 1080987069898653896) (lf 133605898215603) (lf 16107044965))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 15772016811) (lf 1728595) (lf 133605831098546)) (node (lf 3154255887) (lf 133053122240658) (lf 66526426865689) (lf 3211543)) (node (lf 3691192343) (lf 1548349) (lf 53332488683600) (lf 123154966773776)) (node (lf 103914654638221) (lf 8560262142083443769480) (lf 59380809351242) (lf 138550143057966))) (node (node (lf 10134610055) (lf 1941693) (lf 5973385299) (lf 138555110105330)) (node (lf 360314359609671688) (lf 30790016974886) (lf 123709622493337) (lf 3277107)) (node (lf 118209782145159) (lf 35738222010417) (lf 106994141370980030466244642) (lf 123155503644696)) (node (lf 123705863938201) (lf 7315628109) (lf 68727060930637) (lf 123157785346106))) (node (node (lf 1138699) (lf 96768768688270) (lf 16443416725) (lf 136904835801273)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 5503533082) (lf 3277139)) (node (lf 7969714099905612644488) (lf 1630279) (lf 128108608643271) (lf 10469810204)) (node (lf 30239724216359) (lf 5436399631) (lf 62129722695761) (lf 16643981376))) (node (node (lf 13624369291) (lf 131953275027600) (lf 14430134471) (lf 139104597409980)) (node (lf 12013756563) (lf 1531963) (lf 139103322218709) (lf 3178869)) (node (lf 102814874558611) (lf 5973286983) (lf 66528037642281) (lf 16107044899)) (node (lf 3825541159) (lf 62128917192781) (lf 1085497268139327664) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 7718232147) (lf 66528306159669)) (node (lf 122891) (lf 7852171315) (lf 66526426767385) (lf 3227941)) (node (lf 3691175955) (lf 68723570860085) (lf 15101305049) (lf 131951059927056)) (node (lf 6936696433977169445004) (lf 876619) (lf 130307900334283) (lf 117659958689846))) (node (node (lf 13355901063) (lf 26941189349415) (lf 7852466261) (lf 2039929)) (node (lf 114909770817679) (lf 101717107957927) (lf 136904298930329) (lf 3326269)) (node (lf 1253401) (lf 4362534960) (lf 16242262243) (lf 131951596797976)) (node (lf 123156108116112) (lf 14832738507) (lf 139104396091627) (lf 131953878499386))) (node (node (lf 5033287691) (lf 35737416622121) (lf 48934106587159) (lf 136904768684216)) (node (lf 3422740499) (lf 66524279136297) (lf 8389402717) (lf 3309923)) (node (lf 7969822190145161560200) (lf 6912925767) (lf 127558852821190) (lf 133051376877596)) (node (lf 56628003266567) (lf 5369282574) (lf 62129655578704) (lf 15435874371))) (node (node (lf 1207006482650996746) (lf 32439284424723) (lf 1777753) (lf 3162371)) (node (lf 10182981059645284720658) (lf 32439015923739) (lf 139103322218653) (lf 3252619)) (node (lf 102265051635850) (lf 7047159881) (lf 136905372803303) (lf 100067235512366)) (node (lf 7046832169) (lf 132506252353741) (lf 63779392733266) (lf 128657893703776)))) (node (node (node (node (lf 2617368583) (lf 133057014022256) (lf 2617368583) (lf 2617368583)) (lf 1450155) (lf 102158438002440724053245970) (lf 68727597867061)) (node (lf 96216999387275) (lf 4094074901) (lf 119311441764505) (lf 3309863)) (node (lf 5838921751) (lf 68723839311901) (lf 15101272225) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 13691871370) (lf 129758144512170) (lf 128655075131446))) (node (node (lf 9740205152083657170950) (lf 26391433527334) (lf 14832804051) (lf 66527500640313)) (node (lf 97317584773257) (lf 101167352135830) (lf 9150593986187708924056) (lf 3227973)) (node (lf 101715094462613) (lf 811075) (lf 958565) (lf 10469269532)) (node (lf 417827) (lf 15906513101) (lf 16980484331) (lf 548928))) (node (node (lf 9597722763) (lf 35737416572945) (lf 48384350765078) (lf 68726792364093)) (node (lf 5570453523) (lf 35737953443865) (lf 8389369933) (lf 3228009)) (node (lf 3959660571) (lf 127008023060679) (lf 127008761233574) (lf 12214255651)) (node (lf 127005875364007) (lf 7583965261) (lf 132507057856721) (lf 16643981379))) (node (node (lf 13758472331) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3260675)) (node (lf 117108525670547) (lf 32438948806682) (lf 1008927826794610844) (lf 85771570872336)) (node (lf 414364153013288980) (lf 15638012103) (lf 1117024664621465800) (lf 117659421818926)) (node (lf 58827831894059) (lf 123709085524113) (lf 134706483716307) (lf 138553498501216)))) (node (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 1548465) (lf 117661972979858) (lf 139104933028083)) (node (lf 95667176464518) (lf 31339772796967) (lf 136903762043081) (lf 3309867)) (node (lf 100615582834823) (lf 16980091067) (lf 1859683) (lf 102264782405656)) (node (lf 213006) (lf 6241755211) (lf 1941613) (lf 138550679928886))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 16443449557) (lf 66527433523256)) (node (lf 7674566190327676371080) (lf 1515577) (lf 5570650139) (lf 3162439)) (node (lf 119309428007061) (lf 1679561) (lf 57181517660230) (lf 10469507100)) (node (lf 827433) (lf 15906480269) (lf 16175177933) (lf 15435874368))) (node (node (lf 10403045515) (lf 11879702673) (lf 119311441748167) (lf 68726725247036)) (node (lf 14161191059) (lf 136901614297241) (lf 68725987057741) (lf 3244397)) (node (lf 221195) (lf 126457260597382) (lf 62129454243881) (lf 15033172003)) (node (lf 126456052433063) (lf 5436416017) (lf 132506990739664) (lf 126458199326806))) (node (node (lf 13758603405) (lf 133602945163411) (lf 48934106505241) (lf 3326217)) (node (lf 116558702747794) (lf 103366643826858) (lf 1843415) (lf 102264245534736)) (node (lf 86322065875085) (lf 14027399305) (lf 136355549880520) (lf 128654538260526)) (node (lf 10994736874783047434250) (lf 1008921229187940496) (lf 134156727894226) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208e12a825b0ee5 0x208c37d82530e01 0x20961f083ca9047 0x209e19883370a7d) (w 0x1752414c37b0689 0x156c3fa482b9046 0x1234395482d8fda 0x1234397482f8ab6)) (q (w 0x672418c8190fe2 0x384180483382c2 0x20de0a88300906b 0x153a41cc25b065d) (w 0x12841a2483b8a52 0x20fe2ad8638907b 0x1a4a420c2db0c79 0xcf40e186bb0d96))) (q (q (w 0x211615f82b69087 0xd12423c3ad1051 0x5840cf48498782 0x1adc37786de9097) (w 0x92a2d5c33d0b56 0x7cc181484d8422 0x47c0ea82ba909f 0x214e13e82fe90a3)) (q (w 0x1d3242ac253065d 0xc2c3a6485789a2 0x216e08d82b690b3 0x20aa42ec101056d) (w 0x7dc11c485f8ab6 0x218e31b85d490c3 0x32432c32f0a1a 0x1bc435248678502)))) (q (q (q (w 0x1a960e182770d16 0xca2434c2cb054d 0xc3c32d486b861a 0x8c022486d8c2e) (w 0xc41ab81e090df 0x21ce1b9835e90e3 0x166243ac2610bc1 0x16cc43bc24700c6)) (q (w 0x20da43cc20704c2 0x41c0d04837860e 0x86410e866690f7 0x21fe186832a90fb) (w 0x177a440c1a70f75 0x1bbc34148838b5e 0x128c32746838d02 0x221e257864e910b))) (q (q (w 0x1e82444c61f0c05 0x32445c7c90642 0x1fda446c16702d2 0xd12447c7a70642) (w 0x20f2448c4eb09ce 0x75c122483d892e 0x5bc005816c9127 0x5be13482f282db)) (q (w 0x1f9a44ac205048d 0x225e3dc878f0596 0x193244cc1d70579 0xb2c3fa489b8946) (w 0xcf244ec7910f76 0x19f434a489f8d66 0x17c125467d8386 0x39c157800d0d2b))))) (q (q (q (q (w 0x2286101830305fe 0xbfa451c61f0c99 0x912452c30100ca 0x8442cc48a78422) (w 0x22ae30f86009153 0x922456c5290b2d 0x15bc40d48af83ae 0x187c32448b1901a)) (q (w 0x1f8c2b787de9167 0x22de0eb8554916b 0x1d4a45cc1d70495 0xcb245dc30d0616) (w 0x156c3e148bd862e 0x103c3e248bf8f8e 0x1ce418b87869183 0x23162ad85429187))) (q (q (w 0x1a5610786950605 0x36c222818301fd 0x232629087ee918f 0x91a465c1550e89) (w 0xc8c0cb48cd841e 0xdf42be48cf89e6 0xada468c5e30bc2 0x1792469c11b04f6)) (q (w 0x14ba46ac37b0702 0x1e1246bc0670b32 0x1fda46cc77708f2 0x166246dc74509b2) (w 0xcba46ec219044e 0x1bc433748df84a2 0x70c002868b11c3 0x23962ac863a91c7)))) (q (q (q (w 0x1f02473c48d0c79 0x19bc00248e98596 0x182432d466f8ce2 0x23ae30585f28ce3) (w 0x1cca476c3070655 0x1e12477c2c90596 0x1dca478c7b303ee 0x213a479c76f0596)) (q (w 0x73411e484f860e 0x23de305865c91eb 0x239a47cc51f0b29 0x7342a248fb85a2) (w 0x194033859c91fb 0x184031859c91ff 0x240e165832e9203 0x165a482c55b0c7d))) (q (q (w 0xc1c33449078b5e 0x16bc33249098c12 0x243613885f49217 0x19a2487c43f0c51) (w 0x91a488c4c90c12 0xbca489c219043e 0x7dc2c5491584e2 0x24663048666922f)) (q (w 0x19aa48dc5210b19 0x15c42ef491d8b3e 0x154e0e28552923f 0x177a490c1cd054d) (w 0x110c33549238b3e 0x1acc37886c4924b 0x249e2ac853e8d8b 0x24a63c082510e1d)))))) (q (q (q (q (q (w 0x24a2495c22d04a6 0x168432f49299046 0x24be16887c6925b 0x1cfa498c5a10ba5) (w 0x10f41a249338622 0x182c32487c6926b 0x15f42ef49378c12 0x24ee25583449273)) (q (w 0x1f0249ec2690579 0x10dc1a2493f8b32 0x250e31586489283 0x1f024a2c4810c79) (w 0x19224a3c7bf0a42 0x182431d49498af6 0x25360f082bc9297 0xcf400288e10d65))) (q (q (w 0x9ac13788e28d67 0x2386331862c84d7 0xaf24a7c3f50689 0x9f4182495184fa) (w 0x255612685e692a7 0xd724abc43f0cc9 0xd0c27d495986ea 0x82c18244f989f2)) (q (w 0x110c2ff44fb84fa 0x2576334878692b7 0x257e09281270019 0xb6421983a91085) (w 0x5e432e865f05aa 0x6721d4c32b02ee 0x9f430349618212 0x2596305863c92c7)))) (q (q (q (w 0x1aca4b3c4cf0981 0xea24b4c38b0722 0x15524b5c31702aa 0x17fa4b6c37d06e6) (w 0x89c332496f8a52 0x25ce18b832a92e3 0x17d24bac5fb0c51 0x18e24bbc58d05de)) (q (w 0x16842c349798c12 0x941bc804492f7 0x25fe2b785e492fb 0x1aca4c0c1610989) (w 0x7424c1c4110812 0x1a5c2a2853f0abe 0x45400286790d96 0x116c0888391069e))) (q (q (w 0xf3c00b855d1306 0xe441a785450a7e 0x129c1a249858716 0x15642f24987895a) (w 0xb6c197863f049a 0x24ee252893a9313 0x13124a7c3ef129d 0x177a4c5c38f02aa)) (q (w 0x16324c6c5e50446 0x814006498f871e 0x67a4c9c1d91323 0x123431f49958112) (w 0x7c02249978ab6 0x13124ccc0c70186 0x2540cf499b899e 0x267e13e8600933b))))) (q (q (q (q (w 0x15762ae83e90b9d 0x193c4d0c5b70c59 0x17fc30381dd055e 0xd041bb841f0aa2) (w 0x14a42cb835d12b2 0x268e2d9857e92b3 0x19344d149a58c42 0x17fc3008435055e)) (q (w 0x173a4d1c345134a 0x13fc3bc89a787c2 0x26842ff49a9883e 0x15c42b987811352) (w 0x15640ee89a30682 0x167c294854f0aae 0x268e26786589343 0x26a630486230f0e))) (q (q (w 0xd5c2ff8779068a 0x26844ac846709fe 0x16742cb83950b3e 0xa0a4acc00b0a52) (w 0x14a44ac8607042a 0x125c38d49a18016 0x26ae080810708da 0x181c2c8807300d5)) (q (w 0x26be13482a8935b 0x22437d88f3135a 0x26ac0d0876f0102 0x26b63b789a106be) (w 0x2b4058820d00d5 0x6ac0a484450a3a 0x26bc30149b1894e 0x26be083846d087e)))) (q (q (q (w 0xd3c4d9c48108b1 0x4a408389af0eee 0xb444d0877d0016 0x6724d7c76f0e36) (w 0x3e439c89b582aa 0x26e61808770936f 0x1bec4ddc0890341 0x26c617189b0937b)) (q (w 0xf4c1f285e50f01 0x26c64d889bc937f 0x26f24dbc9b7028d 0x129c4d889b70356) (w 0x2c280812d022e 0xd7c4d7876f0c5e 0x26b64d089ad0eee 0x1c6a4d7c5b31291))) (q (q (w 0xd3c22c84a9021a 0x11bc24a87771363 0x1df43b78621135e 0x26f608b8458936f) (w 0x26844db89ad0f09 0x188424a89ae935b 0x27064d5819c936f 0x5444e1c1170339)) (q (w 0xe8c26249c58eee 0x271e4c189690796 0x5443b789c11389 0x26864d0835f135a) (w 0x26b6310896f136d 0x20439c807100d5 0x26540cf84d10df6 0x17fc0b085910a12))))))) (q (q (q (q (q (q (w 0x11b427d843f0ee2 0x254a27dc4ff0ef2 0x11bc27d49b7842a 0x5840ce810108da) (w 0x26841af89b70ee2 0x2706106895889f7 0xcf44e2c3db0a19 0x142435884cd0d7a)) (q (w 0x41408180050cf6 0x11b423784970e36 0x1dec3aa87750202 0x272627f8779084a) (w 0x6724e5c48d0a11 0xd7c27d81511392 0x1e0227dc9c1008e 0x16bc4e4c50d07c2))) (q (q (w 0x273628484cf0f0e 0x18844d7893b0a01 0x273e4e084fb0686 0x7424e8c4c90a11) (w 0x149c29f85450ac6 0x19e436586cf0d2e 0x67408a8111000a 0x1dec3aa877502c2)) (q (w 0x1dc402385810bd2 0x274e3c28777069e 0x274a4eac5030a01 0x13ec14e89b7139e) (w 0x26de4d089c10efa 0xbfa4e7c9610e35 0x275e13e89d391ba 0x74433c86cb0d2d)))) (q (q (q (w 0x151429f800503d2 0x1dc441981150222 0x11c3aa877513ae 0x1942ce851f053a) (w 0x27043be8777069e 0x13ee4d084fb136e 0xc1c4d0c1970e71 0x26de32c865b09b2)) (q (w 0x188c22384430f0e 0x19c2c785ff0c12 0x13ee2cf84fb00ba 0x11622c7c0810341) (w 0x11bc4d849c1869e 0x1ddc29489af0efa 0x26b631089ad0bfe 0x219c30385910609))) (q (q (w 0x6743b881511363 0x13ec1af89ab1066 0x24c23e89c69357 0x68c22c845b011e) (w 0x1dc41a7811702c2 0x1dec3aa87751362 0x1e1400680c9084a 0x14224d8c7770efa)) (q (w 0x135c4c149c789c6 0x23c049847d0cb2 0x45c0d1845908b6 0x18243118787069e) (w 0x26c40a880e70c06 0x1dd43be89ab0eee 0x342cf877b0eaa 0x26ae4d6878509f6))))) (q (q (q (q (w 0x11b24d6c21d0b39 0x275e4af89b186be 0x40408d89b30e35 0x26ce006827f01da) (w 0xd3c4d980e11299 0x111c3c289d70eee 0x9fc301843f0c42 0x14a43be89ab0ede)) (q (w 0xe5c27d800d135a 0x1ce227dc34309f6 0x13443c389ab8642 0x133c4ae89b3899e) (w 0x24ec4e6877892bb 0xd0c31089af08de 0x1c6c080814893af 0x276e267850893b3))) (q (q (w 0x1bea4aec4c912b9 0x8a404483fd0182 0x5840cf85b30446 0xc401589510ee2) (w 0x2734237846d004a 0x13ec003834312be 0x1e02012c4ff0ef2 0x142c1f089cd8b66)) (q (w 0x26a4301828312ba 0x167c27f8779004a 0x274a012c4fb0012 0x16464b1827d0b22) (w 0x1c6a35ec6bd0679 0x5440ce49a98292 0x14fc2ad89cc93a7 0x26824e6c5ff0a3e)))) (q (q (q (w 0x2374114865b0622 0x188c22384430f0e 0x5c44e6859f0c12 0x2400385910ee2) (w 0xe411480be8b23 0x20404486fb0356 0x25a41e583d107a6 0x11f424084110e36)) (q (w 0x1dbc08b845908b6 0xd3c4ea87790b22 0x275c3c280250eee 0x10943bd87550eea) (w 0x963be84fb001e 0x1c0128343072d 0xc42a8402589f6 0x14a42ff89a50a9e))) (q (q (w 0x1672012c4fb004a 0x156c29f44fb8a3e 0x1c6a4d0c7810b23 0x26843be49a58246) (w 0x273608382a89343 0x1dca4eac5d70c91 0x156c2e749d7861a 0x45404981a293bb)) (q (w 0x278610a886693bf 0xf2a4f1c51f0a7d 0x45c0d049e587a6 0x27a641f878093cf) (w 0x27ae08682d10551 0x1de24f6c9890ee5 0xb444e649ef93b6 0x27ce1a789a093e3)))))) (q (q (q (q (q (w 0x1dc24fac1170551 0xf842e949f785fe 0x27764ee878493f3 0x27ee38d810908b1) (w 0xad415b802d03c1 0x67425d845a93fb 0xbda4ffc1170cb2 0x12bc4fd4a0182c2)) (q (w 0x249c3274a0388de 0x28162dc8344924f 0x11bc2834025804a 0x28260b084c2940f) (w 0x27de183830d13ed 0x269a505c4391291 0x24ec5054a0d8b3e 0x6ac38d4a0b868a))) (q (q (w 0x18fc41182db141f 0x1152508c7730ba2 0x149c29f4a13869e 0xcf435d86cb0d9e) (w 0x277250ac47d08e6 0x133c32c86091292 0xd141f085b50f0e 0x942cf841908ba)) (q (w 0x1baa4eec7810efa 0xcf430d86bb0d96 0x18e431f83e7052a 0x285e2ad855d0b9e) (w 0x25243c288d913b6 0xd1421284350872 0x1dec3ba89dd0b72 0x1df4012859f0bd2)))) (q (q (q (w 0x147c2c849dd8f02 0x11bc4a486010f0a 0x37c4db84550c12 0x107c3c380e901d6) (w 0xd0c2da83bb077e 0x1e0401284070b3e 0x1de427f8777069e 0x1bea4dbc77d13ba)) (q (w 0x26fc28e8a198356 0x173c2e8824d07a6 0x156c22a84810e36 0x10d421b87850aee) (w 0x167c4db83451416 0xd3c3c08025080e 0x27743bc84ff0eee 0x66c26345778efa))) (q (q (w 0x454088896907a2 0x115423e89b788b6 0x1dd41a789af0f0a 0x1094203877b0eaa) (w 0x10643bb8439086a 0x942bb85b1068a 0x39415b45778efa 0x155c01782bc935f)) (q (w 0x277621c8a04937f 0x10dc4b8c9710cd1 0x28162da861f068a 0x130235bc6b70679) (w 0x8742ce8a0b8712 0x133c2bb8529080e 0x28160128a050f0e 0x14a407589dd0c01))))) (q (q (q (q (w 0xe5c003895893bb 0x107c1a1821d0b3a 0x28143bc84ff13ba 0x256601285770a52) (w 0xd724eec5590b9d 0x153c502c5510062 0x153a50ec5591437 0x58417a4a1f8afe)) (q (w 0x1dc43b98a21861a 0x16743c381f3042a 0xd1400683b10b6a 0x9420c841d06b6) (w 0x15fc50d40258a52 0x256450f80251447 0x1922012c5770a52 0x16cc01245778ade))) (q (q (w 0x256630f8664804b 0xaea512c645056d 0xd1c2364a2785be 0x28ae267850a9453) (w 0x1324516c46f0a11 0x187c4ac8949145f 0x1de41f08a2b0f0e 0x28c63c0802509fe)) (q (w 0x142a519c039017d 0x28de2648a3587c2 0x197251cc3e10a0d 0x6a437d4a3b8c12) (w 0x28fe04486fa947b 0x29062378a390ef1 0x25644a484c909d6 0x278a521c7870c3e)))) (q (q (q (w 0xe244b4859506de 0x29161e783cb0126 0x149c29f85c713fd 0xcf435d86cb0d9e) (w 0x10442048a4507ba 0x11bc4a4860908b6 0xd3c2c08117137a 0xe244c0877093ff)) (q (w 0x291e2ca8963148b 0x14fc2e389850795 0x1dd432c8a470a3e 0x1dbc1a7877b0eaa) (w 0xf9451e851c948f 0x23e44c24a3d87a6 0x1ce451e83cb0712 0x182452384c909b2))) (q (q (w 0x14044ff8a031292 0x1dec3aa8775069e 0x1ddc1a2839b0bd2 0x1df401287811462) (w 0x1e041a280251486 0x1aee35d833c91f3 0x17fa4c2c2db0e35 0x14fc30489ff8a3e)) (q (w 0x17fa501c55b107e 0xd3c29f4a318c5a 0x1432523c55b1487 0x292e1f08a4988de) (w 0x28aa526c2db0655 0x120c2d54a4f87c2 0x1dd428685cf0912 0x1e041f0855b0ef6)))))))) (q (q (q (q (q (q (q (w 0x293c2c0877d0736 0x1e043c284ff0ef2 0xd3c50a8a0294a3 0x17a43bd87550eea) (w 0x1e142ad839b0b02 0x29443bb877d0f02 0x15b247cc34511f2 0x7a629f854503d2)) (q (w 0x23722b6c3ef1271 0x187c4ac8667075e 0x285604483cc9407 0x1bec1c48a5187c6) (w 0x178c10b82650b32 0x1e1c529ca2b07a6 0x941a288f91406 0x85c2cb4a038ef2))) (q (q (w 0x156429f851f14ab 0x1ddc2ef85e3069e 0x9450184ff07de 0x280e47c83450efa) (w 0x5840aa89ab0ee1 0x1e1c335819f1357 0x1de437d80891456 0xf4c4a783b507e6)) (q (w 0xd140128a031272 0x2241e748f991f2 0x1b1419e4a038df6 0x295e1e98a2a8d8b) (w 0x1de44a4802514a5 0x23e4310849509fe 0xc7c52288dc94a7 0x944ac86670992)))) (q (q (q (w 0x1e1a522c8f90c42 0x2522522ca4514a6 0x294e2678621145a 0xf4c52cc2170bc5) (w 0xf4c5034a5b9456 0x14fc2ac85df0c92 0x133c4b38509089a 0x294c52d85990712)) (q (w 0x18842ff851f004a 0x1df4522877711f2 0x19242ac8a42940f 0xd0c50387791276) (w 0x23e431085ff0a3e 0x281e3be8a450eee 0xe24522c1570989 0x1ce418f88dd0ee2))) (q (q (w 0x256433384c909e2 0x18840128a070f0e 0x27a43be4a0791f2 0x294e1e9850c93d3) (w 0x230c1954a5b9272 0x169c2e74a5d85b6 0x298607c844894bf 0x1654531c069072d)) (q (w 0xb6c4d24a658b2e 0x19924d2c77311e6 0xf4c5014a6789ce 0x29a649c8a0387f6) (w 0x133c535c6650f0d 0x29be2838a6d8992 0x29a44f9c9f30ef9 0x1e14532834f0a3e))))) (q (q (q (q (w 0xe242ca4a698efa 0xd3c52388250a3e 0x29c452d878094e3 0x29a43bc88d90efa) (w 0x23e41a187850eee 0x1e0252dca07004a 0x4042364a69949e 0x13242854a71868e)) (q (w 0x29d63c3866514e7 0x29de3c083e114d2 0x24e41e98a2b14e9 0x295c49c4a7594ee) (w 0x29d4311878714d2 0x281c52d84ff0ef2 0x130a47cc02511f2 0x22443324a0782ae))) (q (q (w 0x296e1a783ca94af 0x18e2531c34314c5 0x286c46c8a758ab2 0x298c4564a778f0a) (w 0x23e401285290b2a 0x29e618682f094c7 0x7cc10587710ee6 0x864335878704d2)) (q (w 0xd141d788ad0c0e 0x94294859514c6 0x15bc2ef48f991f2 0x29ee0a884c294c7) (w 0x26f253ec1550985 0x132453e4a7f88de 0x1ce2540c4ed0e72 0x5544ca4a8394fa)))) (q (q (q (w 0x2a1e1a383ce950b 0xad2544c2c9065d 0x1dc2545c2b7005a 0x19c1cb4a8d85ea) (w 0x942fe8a64951f 0xdbc29f4a9191f2 0x147c1a789b708aa 0x109421c8a910c02)) (q (w 0x1dec3aa8775068a 0x1df43bb88f9080e 0x2a4606e80fe936f 0x7fa470c44311c1) (w 0x14cc2b441ff836a 0x186e29b861a8ad3 0x8021aac33106a9 0x14cc2b54201836a))) (q (q (w 0x187629b861c8ad7 0x9e230cc5370c31 0x6dc13b4279836e 0x9d60db827484ef) (w 0x16b20e8c1b303a1 0x14d42d445ad8a6a 0x105e19a84168b53 0x74a0fec1b503f9)) (q (w 0x6e429241d38366 0x148e0dc85228a4b 0x233a293c1b90a4d 0x6dc35248cf80fe) (w 0x25a619989688d4b 0x124c1c3351305 0x19ec00246798cf2 0x19ce33980048cf7)))))) (q (q (q (q (q (w 0x1233ac6750009 0x1a2c0e140058cee 0x1a2e34681c28cef 0x70a346c68f0385) (w 0x1a4c0e1468f8d22 0x1a4635a833c8387 0x1b3219ec6b90679 0x1bc435f46938de2)) (q (w 0x1a6e378869a8d6b 0x1a2a339c6f30ce5 0x1bcc348468b8de6 0x1ae637786d68d23) (w 0x1a3233ac6ef0ce9 0x1bbc35b468d8dde 0x1637280048d6f 0xcf2347c6e50d1d))) (q (q (w 0x1b2c33c433d8dca 0x1aee36586ba8cf3 0x1a6233fc6b10cfd 0x1ac435746998d62) (w 0x19ee358867a8d5f 0x148a292c3370a49 0xcdc2934523866e 0x149629885248a4f)) (q (w 0x149a291c5310a45 0x10e44ba45278a62 0x1afe03288d68d63 0x23e41a28419136d) (w 0x1e142b689a08d97 0x14fc23785590c92 0x94300851f08aa 0x1df447c86cb080e)))) (q (q (q (w 0x11f423986ba8adb 0x1dba36bc4550d9b 0x66c1e842b98572 0xe24372c4c708b6) (w 0x942b685f70b2a 0xd0c20f80eb080e 0x1ddc1a788f90d96 0x107a2b6c77d09fe)) (q (w 0x1b2e075800d06b6 0x190c31682190cd5 0x18042ab81dd056e 0x2407280eb06ba) (w 0xe5c1a183af083e 0x165403484ff1436 0x23e42b68529115a 0xe3c52d456d804a))) (q (q (w 0x88c2be85e48ddf 0xac414146f19272 0x235e193863a8de7 0x7824bac5d10cb6) (w 0x5844b049a18046 0x296e0d3871b136f 0x584549c38f098d 0x2a5e185832a952b)) (q (w 0x2a6639c82db12e5 0x178a54dc38f0981 0x3ac3004a9d8776 0xdac4214a9f883e) (w 0x2a8e16d832e9543 0x15862b085631085 0xc02552c06502d5 0x3a4553c3050432))))) (q (q (q (q (w 0x197441b84c29553 0x2ab641185d29557 0x23ca557c2ed0b15 0x19e43544ab1856e) (w 0x2ad60a982f29567 0x1c6c55bc10908ad 0x2aee23784af1573 0x270a55ec2590385)) (q (w 0x16ec49c4abf82aa 0x256e21b895a9583 0x2b0e30084390c0d 0x6a43b98a990e35) (w 0x1e1c3c286fb0356 0x18841e980890a3a 0x1bbc1e8843f0c46 0x256c37284070bfe))) (q (q (w 0x1ce254cc34f071e 0x13242768ac59316 0x2aa6554841e958f 0x7143c28a270e35) (w 0x18e43b781010212 0xdb44de84590a86 0x23c049898306d6 0x17fc37783d10c12)) (q (w 0xd141cd86e5080e 0x14ac3aa877b1532 0x13fc3bb834f071e 0x289e2b6877f0efa) (w 0x1e0254cc16303f9 0x19ba564c77f12f6 0x1aec44f869f1532 0x1341a88349074e)))) (q (q (q (w 0x161c2c684c1098e 0x1dd43bd83cd0796 0x19a254cc38f0eaa 0x56c33c4acb844e) (w 0x16e02d8190959b 0x68408a81110cf5 0x208c461832c959f 0xc4426c865e95a3)) (q (w 0xf2c1a38a1e95a7 0x15da56acac90a3e 0xd243594ad78c42 0x13a45624ad986a2) (w 0x27743244ac58992 0x1e042d08ad50c42 0x13644c549dd8efe 0x277451e873915ab))) (q (q (w 0xd145138781158a 0x27762b6877f071e 0xfec51fca3f0799 0x12044c44adb87a6) (w 0x69c3b9871b1313 0x2b6c28e8ad50e72 0x277456b8785158a 0x13fc3bb8345144e)) (q (w 0x27762b6877f071e 0x161c4ffc40713fd 0x299c4d5859f098e 0x1e1c44886230cd2) (w 0x1dfc1c7834513ba 0x195c26249dd8ada 0x299c0b082f30f0e 0x161c13e859f0ee2))))))) (q (q (q (q (q (q (w 0x147c13489eb0ede 0x17fc301871b0f0a 0x10d4253893b087e 0x13fc3bb838f13ba) (w 0x27762b6877f068a 0x27ae1e983f1147d 0x1ce251fc51f0b0d 0x147c50e4a67947a)) (q (w 0xfc40d4851c943b 0x28f41e680890df6 0x27745638ad50e72 0x2b162b6877f071e) (w 0x1dfa56ec0e5083d 0x4244dd4ac7958e 0x6a438d86fb15bf 0x2b5439c8ae1834e))) (q (q (w 0x1e041f78ac70a3a 0x277427f8777158a 0x1b42562c56d0efe 0xd1c3724ac78cf6) (w 0x147c5188a1f080e 0xe3c3bb86511592 0x2b343674ae38efe 0x1494047809312c2)) (q (w 0x1d543ba8ac90342 0x1c6c084877f071e 0x13fc3bb8ae3095e 0xd0c51385390bd2) (w 0x2b36562856d13ba 0x178c571c24d065d 0x2b9e203860295cb 0xd1c2ac81c50aa9)))) (q (q (q (w 0x45c4de863f0556 0x260a479c76f11e6 0x1164049808f0692 0x180a574c1a108ae) (w 0x9f45548aeb8c5a 0x2bb616c86a49553 0x131c134840715d5 0x1dc40b0830d05e6)) (q (w 0x19443c288f31552 0x28fa479c7730eee 0x177c50d8aa98b3e 0x13fc1c788f30ade) (w 0x2b142378acd07de 0x1dfc4ee8343144e 0xb9415b48f38ada 0x2b36168863c958b))) (q (q (w 0x2bbe04483e50799 0x210a578c15512c1 0xb6416a85650852 0x18f431c84c5098e) (w 0x295c33586091356 0xe6c3aa87750ef6 0x1e1c3c2838f09d6 0x15b43bf89dd11e6)) (q (w 0x147c51144298ee6 0x11bc214859f0b0e 0x1dfc27f838f144e 0x672511c7810ada) (w 0x10a44d584c7089e 0x13ac3c087770cd6 0xe3c479878709fe 0x10a64ee856d0efe))))) (q (q (q (q (w 0x1b3c2ac86cd1421 0x161c28f85251436 0x288c28e84290b3e 0x17a43ba877b0f02) (w 0x13ac1cd8a270a72 0x13fc4f587850eee 0x1dfc1c788f30f0e 0x178a214c9dd0ada)) (q (w 0x16ec3358a11843e 0xe3c27589eb0852 0x277447987870efe 0x12bc4e744298ada) (w 0xedc27f87770a3a 0x256430f86691356 0x1e1c4ee84eb0852 0x23b43b9456d91e6))) (q (q (w 0x145c32682bf139f 0x10a430f86690ada 0x2774479878709d6 0x1dfc49687808853) (w 0x15b62a482b48a2f 0x2112479c56f1319 0x934196484584d2 0x27ae1ad800c93bb)) (q (w 0x25a2511c4a515ad 0x130c2628a27882a 0x2bce2cf865894af 0x29f257aca650efd) (w 0x13fc3bb8af7881e 0xd1427487390992 0x1dda57cc4290f06 0x167c2f14afb89fe)))) (q (q (q (w 0x2bf645e824d0cbe 0x2aac57fc2690be5 0x130c0b087711557 0x10a43c1860b081e) (w 0x2c0e2408ab69603 0x173a582c1a70e36 0x156c5328b078b3e 0x2c263c0877d0a5a)) (q (w 0x287c36783470dad 0x14e42f7851f0a46 0x2c1428e83d31612 0x2c0426c84d70e72) (w 0x1dd43bd87870c16 0x103c2c0878515f2 0x130a36bc4290f06 0x111c0c94b01881e))) (q (q (w 0x26ac0aa86690e72 0x11f422a4b0982a2 0x44408a83c912d2 0x2c2e263819d033e) (w 0x10943aa877b1612 0x2c2a587c40f161b 0x2c14588c73902aa 0x1dec36b8b0f1627)) (q (w 0x2be41a284250eaa 0x10a43c1840f0f0a 0x2c3e2cf85948daf 0x2bea58ac1010339) (w 0x27dc32d46d78dae 0x147c532859f043a 0x1e1c2f985ef04d2 0x269416d89a893ef)))))) (q (q (q (q (q (w 0x1df24d4c773057e 0x14841a38b17943e 0x103c1c78a990dca 0x147427f83d30eee) (w 0x1e0c57c8345084a 0x1b5c214852f0efe 0x1ddc2078b128daf 0x1d543bd86d709fe)) (q (w 0x1e0c3c28345084a 0xa400646d78852 0x2176134885c9627 0x2c661e6804b098d) (w 0x1c6c55bc46f156d 0x124c3bb840f094e 0x1b5c2148783068a 0x2c6e1a489688daf))) (q (q (w 0x160c57a4b1d86a2 0x17bc56d859f0a3e 0x1e0c207860b0cb6 0x1b622c1c7770852) (w 0x189c22446d98d76 0x1dc40c981670846 0xc1c461830d01f2 0x2c0c38d86510b06)) (q (w 0x1ddc28e840f068a 0x10a43c18af909fe 0x160e3c286d70ee6 0x1ddc2078b0d0689) (w 0x1b5c2c187868daf 0x1e0c3c28af909fe 0x287431c45838852 0x103c55b46d78bde)))) (q (q (q (w 0x1c6c21487830eee 0xd142c18493094e 0x129e0d38b108927 0x1d543bd84810e36) (w 0x1d543bd84a68b07 0x129e20785831572 0x67a2c1c60b0bdd 0x1aec3704a1d82aa)) (q (w 0x1b542b44ab78b52 0x2b1c291468b8d16 0x10942538afa958f 0x124c2148783068a) (w 0x101c22b44938f0a 0x2c0e58a82b6894f 0x2c5a586c11f028d 0x196a588c347069e))) (q (q (w 0x10c0a54b178b42 0x2c860a88994963f 0x210a591c51f1621 0x56c0d14b258b4e) (w 0xd441a4845112d2 0x1d543bd8adb1406 0x11461fd86fb0112 0x15642e786550655)) (q (w 0x18243268649057e 0x1944207878113ee 0x740888b1a9407 0x11440d08455164f) (w 0x2243aa877b15b6 0x1dcc50183fb0df6 0x103c28e83d3084a 0x10a43c184ff0eee))))) (q (q (q (q (w 0xd1424984a515f2 0x1e042ac8b0688a3 0x189448586490cca 0x14741e984510f0e) (w 0xd1424984a515f2 0x2c1e2d085ce88a3 0x153c58485590f0e 0x1e041a3877d098e)) (q (w 0x2a6456d86e50a42 0x11443bf852f071e 0x13fc1e98777081e 0x109421487830a3a) (w 0xd1424984a515f2 0x18942db866488a3 0x2ca615f897295b7 0x28f430487390c9a))) (q (q (w 0x1e043b98a0313ee 0x2bf2501c40f0f0e 0x1e1c39c88c309b2 0x1ddc501877315c2) (w 0x2be456d84ff0a32 0x11441a28493094a 0x20aa252c4290f06 0x227c0d4878107ae)) (q (w 0x19bc39c85590ade 0x57c0ad81551436 0xd3c1a484c70efa 0x1ddc20786e506a2) (w 0x1dfc297838f09fe 0x1d543ba877b094a 0x11442498345084a 0x25c2228c4290f06)))) (q (q (q (w 0x15bc50d44938c4a 0x20ae2d985e0894b 0xafc461c6090c99 0xc341964a038cba) (w 0x103c540845095b7 0x130a540c4290f06 0x29aa57cc15509b2 0xf3a535c6090c16)) (q (w 0x22453585ef1646 0xfc41db83ef0df6 0x103c540851d07a6 0x1e1422884ff0eee) (w 0x1bea540c4290f06 0x2a8c38d4afd950a 0x2a8e0d387731046 0x2c8e39c84d91505))) (q (q (w 0x55458584d50985 0x103c26acb050e72 0x1d543bd84ff0eee 0x2a0421487830f0a) (w 0x2a8e0d48aa29503 0x2c2e0a882690601 0x6640ca80db01f9 0x2cb636b89e89657)) (q (w 0x182c2d88a750bbd 0xd3c36b877c94eb 0x29d43bf838f0dca 0x14543bb840f165a) (w 0x182c237845109fe 0x1b5e3c284290f06 0x16ec2978b1108a9 0x29d622884290b6a))))))))) (q (q (q (q (q (q (q (q (w 0x29d2588c6290cc9 0x1e0c27f8777081e 0x10a41a18b110852 0x1b5c3c3845109d6) (w 0x29b236bca8108de 0x188c53ac4c91596 0x1e0c2838a81868a 0x260a596c78107c2)) (q (w 0x20941e68351009a 0x1dec1c78a990b1a 0x29da54cc3e10eaa 0x149454c877f0a52) (w 0x159426586bb0d9e 0x1dec3bb86390a0e 0xf843c187850eea 0x1b041aa4b2f8a72))) (q (q (w 0x159400c86911663 0xf8431c8825079a 0x1dd43bd84cb1667 0x27a429c839b0f02) (w 0x141c1c7844b0f0a 0x2cd6596878107c2 0x165450f839513d5 0x9447c8529083a)) (q (w 0x27a45978b350efe 0xe6c3c087830f0a 0x2041e649eb965a 0x934494838f0186) (w 0xedc2e9877f0ee6 0x29b42cf83bf0b6a 0x2cbe3c083e10a0e 0x2cba59ac3af0b29)))) (q (q (q (w 0x27ae59689eb0c12 0xc1c3b989dd0bc1 0x27762dd84c90cd6 0xd3422a4b2d8a12) (w 0x1a4c20386bb0a4a 0xb5433b85ff0386 0x167c2c387730a3e 0x1dd43bd84cd14da)) (q (w 0x15a21a6c7830eaa 0x17fc36a852b0a72 0xdb41ea84070d22 0x188c1a685070982) (w 0x7c45968345084a 0xe3c31e86390ab2 0x1e0c3ba877b0efe 0xc8c39c434d8b8a))) (q (q (w 0x1b5626484d10cd6 0x17dc49c83d314dd 0x29be47c80250a52 0x29bc2ca86d51415) (w 0xd3401288f9080e 0xd363bb87830f0a 0xbcc22a816315b1 0x2b0c2ff8269080e)) (q (w 0x161c1a281fb0a3e 0x16ec3b883070b16 0x29b44ae86690b3e 0x1dec26484cd0862) (w 0xe3c30487550eea 0x2cb62d6858692bb 0x17fc35b851f0dbe 0x101c20483db07aa))))) (q (q (q (q (w 0xe3c4ae84c10a0e 0x17143c387750ef6 0x2cd4532495d8c12 0x94537890b166b) (w 0xd34304895d0efe 0xd363c187870eee 0x10645368aa90bfd 0x2774537c3450c46)) (q (w 0x147c31185fe93bb 0x167c2dd8587068a 0x141c20383d30bbe 0x18e42ac89dd0982) (w 0xc8c33549dd871e 0x1ce426485bb166f 0x29be5378b3989a2 0x1e0a362c6c5082d))) (q (q (w 0xed448549dd93ba 0x2cee29485f71272 0x2cec505ca0b0b29 0x101c20c83450daa) (w 0x27743bf802511f2 0x29ba4eec7830f0a 0x1324485877f071e 0x2cf62038a9a9677)) (q (w 0x27743048b3b0a11 0x1e0c3c389eb069a 0x13244d9866a869b 0xafc1348ab09367) (w 0x404535863d0be6 0x19ea4eec77708ae 0x162c2638051019a 0x2c6433d49eb871e)))) (q (q (q (w 0x148c2fa80cf12d2 0x1b3c4ee859f13d6 0x133426586bb0d7a 0xd3c1a483510992) (w 0xf8422a84570a0e 0x1d543ba877b0f02 0x1af24eec777081e 0xd241a884cd13d6)) (q (w 0xe3c22a84570982 0x16bc1a2877f084a 0x1dd43bd859f0b76 0x276422b4ab18eaa) (w 0x1dcc31e82bf05b6 0x29b45888a6b088e 0x103c55885e90992 0x141a4ecc7790f0a))) (q (q (w 0x2ac622a84c10786 0x1ddc20789dd13b2 0xd524ecc7850ef2 0xf344128b198032) (w 0x183c0e14b3b87c2 0x17ba59fc7550ef6 0xe3c2918b3f0972 0x1aec36086cf1676)) (q (w 0x156c2b385650d22 0x13343ba877b0b9e 0x18f259fc3e10996 0x2c4453584471352) (w 0x2cfc2cf8a6b94da 0x132422587850bd2 0x2d0e04986b29683 0xf2c1e883db009a)))))) (q (q (q (q (q (w 0x18e42ac854f068e 0x2c2426384150bd6 0x162c1a285210efa 0x1dec2cf85bb0b0e) (w 0x14bc1c787550eea 0x29aa5a2c5e90b02 0x29ae26487850bd2 0x2d162d78b450efd)) (q (w 0x1334264878514d6 0x1de45a087810996 0x1e1c3bc850913b2 0xe3c290858693b3) (w 0x29ae2cf85af0efe 0xd363bc89d90699 0x26a44ecc32b0ee5 0x2c443358447060e))) (q (q (w 0x26a6264878514da 0xf341e585211631 0x16bc3bf838f0b0e 0x26a42cf8b3f0f02) (w 0x1a4436087850bd2 0x1dd43bd84cd0a0a 0x120c23c848911b2 0x19ec3614b418f0a)) (q (w 0x2cec20a804b0032 0x13042628825079a 0x13cc1a24b4787c2 0x2d2e3358b4989e2) (w 0x262c58484f10e71 0xd143bf838f098a 0x1bea584c5bb0b5e 0xf8c2f18b4d84ca)))) (q (q (q (w 0x2d462858b4f87a6 0x2c2651a87811612 0x5544d58b4b0e71 0x2c225a5c4c51357) (w 0x101c2604b099682 0x14a42038a0a96a7 0x28fc2ff4b5591f2 0xe3c3118419147f)) (q (w 0x942dd877f068a 0x28d43c08b510b3e 0x1e1c584878311b2 0x2d6610f866a96af) (w 0x2cec412853b0b9d 0x943bf838f0b0e 0x2cee23c84890b3e 0x13243c18781166e))) (q (q (w 0x1b0426887390a0a 0x1dd43bd84cd0d22 0x29825adc4890906 0xd125aec6230832) (w 0x1ce45ad8b5d1672 0x1e0c5ab84c909a2 0x2364246871b1612 0x1e1c3c28779069a)) (q (w 0x29065208780869b 0x11bc59f844b13b9 0x27763c087850ef2 0x167c536843f1621) (w 0x13243bc85e913ba 0x285c3048b3293bb 0x1e1c3ba877b165e 0x943bf838f0f02))))) (q (q (q (q (w 0x1e0c22587850b3e 0xbd40f988ac942f 0x2ccc1c784bd0efe 0x132c26687750ef6) (w 0x182418389e90a72 0x26cc536866b0ee2 0xd0c259844b142e 0x132c4ee87831502)) (q (w 0x1e0452084c9099a 0x11bc3c387850ef2 0x255e21e89568967 0x27760a881571371) (w 0xd344f4ca2d0ef1 0x2d144ab8b10942f 0x290623787850bd2 0xe3c3118435147d))) (q (q (w 0x942dd877f068a 0x2cdc3c387830b3e 0x132c26887391482 0x12cc50b84c9099a) (w 0xd363c38779069a 0x2c62259c977098d 0x1a441e683cb0d82 0x18ea4bbc4890a0a)) (q (w 0x285e2b385d503d6 0x17c431d855b0a45 0x285c0e1828d0522 0x19742d386bb0d9e) (w 0x28e424484830cb2 0x287a51fc3e10c16 0x168432c4a4188ce 0x133c3058a3f1503)))) (q (q (q (w 0x1dcc4118864947f 0x123439c871b034a 0x2196285850d09a2 0x1d5451f8b410f0d) (w 0xf84432877b0eea 0x14342378a350f0a 0x16bc5a8486587c2 0x2c262d48658947f)) (q (w 0x1b7c51f87870c16 0x1dec28583d50d6e 0x120c24487810eea 0x295a51fc77f0f0a) (w 0x5540ce819f002a 0xf8c37d81a50e72 0x295e3aa877b0a16 0x153a2d4c6df0b51))) (q (q (w 0x2cb2597c3570ae2 0xd34597877d0a42 0x17a42c0852f0f02 0x2ce6049867a9667) (w 0x167c59fc2650bc5 0x1e04599860b0cb2 0x1bec36f8785071e 0xf4c1ea83e30d6e)) (q (w 0x1c6c52b8a3f0a16 0x23642448483091a 0x219428187750ef6 0x15644914a3f8f0a) (w 0x28fe51f850894af 0x29ac3bf838f12ed 0x13343ba877b0b5e 0x11e426787870996))))))) (q (q (q (q (q (q (w 0x2d06044884a9667 0x26cc0d287710df6 0x1ce426787871352 0x1c6c46c846f09a2) (w 0x17a45998785091a 0x21943c08a3f0f0a 0x6944f6871a9353 0x14341e983e30df6)) (q (w 0x1df45978b33869a 0x140c2d78a6b0a5e 0x29ae3c287870bd2 0xd345a2c3411621) (w 0x14341f186fb034a 0x27b21a6c7870a06 0xd3438d850d07a6 0xd363c285e914d6))) (q (q (w 0x167c2d789eb0efd 0x2cca4f5c7550eea 0xd2435e89eb168a 0x103c22b845506a2) (w 0x1dd43bd834d0eee 0x13243c285e90a06 0x134439c84cb099a 0x1e0451f84cf0f0e)) (q (w 0x153a1a6c9a910ca 0x28d43c0486586ae 0x27ae19f8a649353 0xcf40ad86c7082d) (w 0x2a6c28583d5098a 0x27b63ba877b071e 0x105a51fc529165d 0xf0c4b3899b01aa)))) (q (q (q (w 0x1b1c36785270a7e 0x142c1ea833d0d76 0x1dd43bd86590c62 0x1df42d787870b3e) (w 0x27b43bf8025147e 0x1e0c24484790906 0xddc1b985de882f 0x26a420b8b508d8f)) (q (w 0x105e3c2834d11b2 0x27b62f1837d0bc1 0x1dca51fca3f0049 0x2cce1268a6b865e) (w 0x2c661e68b190795 0x27ae29489eb16a9 0x28c220bc4170a11 0x12c1e84b458a52))) (q (q (w 0x6c4b4866f098a 0x1b3c29384590a8a 0x141c1ea86bb113e 0xd3c55884090822) (w 0x541e84b518efa 0x1dfa5aac35108b2 0xd5c1c78b579076 0x15642ad877d12ee)) (q (w 0x141423c8b3b0b9e 0x1dec24486910d82 0x167c26584cd0eea 0x12ec068819c8d83) (w 0x2cec0ad84c69677 0xf341a9804d0cf6 0xe3c2c589770796 0x1b043c085af0efe))))) (q (q (q (q (w 0x133c3c387550b3e 0x122435e850508f2 0x132c26687750ef6 0x25de29485948d83) (w 0x1ce426486c1166d 0x2364267878709a2 0x105c3c2834d0f06 0x18fc14a861a8d83)) (q (w 0x2cee1f0850c91b3 0x17fa4e4c6c11391 0x2cbc5374b5b8832 0x1dfc1c785870a3e) (w 0x133c3c3859f147e 0x134439c84c9166e 0xd343c184cf0f0e 0x2d6a51fc4171392))) (q (q (w 0x236431c4a6f8c46 0x186c14c89d891b3 0xfc0a64b5b8c7a 0xb6c38d84a1034a) (w 0x2d6c15f8773134a 0x14ec1e583e30df6 0xd8c19e86e911b2 0xe3c2c38a6f068a)) (q (w 0x16bc2dd877f0a56 0x1e0c3ba877b0b3e 0x134439c84cb099a 0x26963be84cf0f0e) (w 0x143419683d312a9 0x18243b986390ab2 0x26943358a6d060e 0x13243c289c9147e)))) (q (q (q (w 0xd3420b84cf0f0e 0x12e441249558d82 0x2a645ab49a588aa 0x1b3c3c1877d0a4a) (w 0xd3c3ba877b0d76 0xcf437488d90ab2 0x1dec4d283470692 0x132c26784cd0eea)) (q (w 0xd8c4ae8a76867b 0x147c29286cf0d76 0x16bc3bf838f0b0e 0x13343ba877b0b3e) (w 0x1e0c26787870996 0x1ddc19e87810efa 0xd3420b86c112aa 0x1ce42648b370f0a))) (q (q (w 0x105c267878709a2 0x16bc2c5877e8dd3 0xc1c546495d8b3e 0x1344ae866b1366) (w 0xf2c1e883db1306 0x115425c84bb16aa 0xcf43c086e9069e 0x1d543bd89550eee)) (q (w 0x1e1c26684c90f0a 0x1b041a68417099e 0xe8c1cf83ca867b 0x13c00a867a869b) (w 0x236220bc3cf0796 0x1a4c2a786e70ab2 0x1b0628f877d0a4a 0x1782373c3db0d75)))))) (q (q (q (q (q (w 0x101c2ff46e9843e 0x2556367852291b3 0x1b7a4aec9cf0cd1 0xd0447c46b98d72) (w 0x1b8458446df968a 0x147c2f746e18d76 0x273e1c483cc9393 0x28fe29489ad12ed)) (q (w 0x29de2ab83770aa1 0x2992546c08f0d65 0x2a662948977075e 0xc125abc5f90ccd) (w 0xe044414b5b850e 0x5a41814b5d86f6 0x2ae25b0c21516bf 0x116a55cc46f095a))) (q (q (w 0x9cc4b4834f022a 0x17bc2f984c70a46 0x135c26986bb0d9e 0x1b5c1b181610986) (w 0x16043aa87750ef6 0x1ddc20787870c16 0x1e0c3c2833d0ef2 0x1dfc2078a9496c7)) (q (w 0x1dc43c1877716c6 0x96416c886a96c7 0x2d9e2d98a6496cb 0x27ea5b4c33f0a52) (w 0xea24fdc46f095a 0x296c39c877309b2 0x1dd43bd89d70a3a 0x1de43bb87850eaa)))) (q (q (q (w 0x260a1d4c161067a 0x130c1c5839113be 0xea426489d7898a 0x2da43be834f13f6) (w 0x1e1c3aa877b02c2 0x253c1b187710eee 0x1de45b184290682 0x101c51843a9867a)) (q (w 0x58429584c713bf 0x1dfc1c7898d0ae2 0xd043b8894f0752 0xcf43bc8b630852) (w 0x1b7c1c48b528753 0xe2c3664a5b947e 0x28c420384550982 0xd3c28f85270d9e))) (q (q (w 0x160452d877d13e6 0x1ddc3c287750ef6 0x2d8c21483410bd2 0x2d4e1d4833d0ef2) (w 0xe3c2d08aaf0989 0x1e1c5a9877f0a2e 0x145e1d487810ee2 0x1b7c1cb800b083d)) (q (w 0x160429389f3147e 0xcfc2f487770f0a 0x1aec36783a90682 0x135c3ba877b09a6) (w 0x10a41b187870a2e 0x1b7e19e877916c6 0x1dfc2d0886d0385 0x1d543b98b650dbe))))) (q (q (q (q (w 0xea43c087710f0a 0x1dd43bd84d30d76 0xd8c3c3851709ae 0xcf43bc8b630852) (w 0x145e28f89de8753 0x2c8a36fc4c91555 0xcf43bc8785160a 0x25a2436c777081e)) (q (w 0x1b7c28e49df822a 0x1b5c1fa8ab910da 0x1e143c1860b081e 0x1de41d487770f0e) (w 0x284c3be46df867a 0x101c22a486d880e 0x2c1631a865c955f 0x69c39c84d912d5))) (q (q (w 0x1dec3b989890e36 0x2baa4b5c7550eea 0x11543b7840704fa 0x277a575c777137a) (w 0x130c22d84c102b6 0x18c457985de93bf 0x28c428f853f0ab2 0x2bac23989df080e)) (q (w 0x27ec4b5851d0992 0x1d543bd877d069e 0xea43bb87870f0a 0x10a41fa83630682) (w 0x25ae19e87790dbe 0x25ac575c5711319 0x1de436f842907ea 0x26144b246df867a)))) (q (q (q (w 0x2ab24b5c46f095a 0x2ab62d0898587ee 0x283a568cad10ee5 0x283e3b98ad114ba) (w 0x19dc56486930a49 0x1df452d877f071e 0x18f42ad85670c2e 0x12b438d82db0c7e)) (q (w 0x1e143aa877b08de 0x10a42f487810f0e 0x1dfa52ec33d0ef2 0x20ec3be4ad18b42) (w 0x174c41d8ad09647 0xdcc42f88230efa 0x10a41e983f706fa 0xb6412c832890bf))) (q (q (w 0x197430b8615164a 0x145c4bd4ad18cbe 0x167228bc38f1536 0xe5c28f8b538416) (w 0x1dfc52d8b6113e6 0x2a8c50745178a2e 0x1dfc1e98aac941f 0x103c4b589f70a3a)) (q (w 0xcfc3c087870c16 0x424574496b8ee6 0x12b452e871b09ae 0x1e0c42f851d08de) (w 0x1e143aa877b12d6 0x1b7c3c087770f0e 0x1dcc19e87790dae 0x182c2078aaa90bf)))))))) (q (q (q (q (q (q (q (w 0x25ac28b878292d7 0x132427e8ad1060e 0x1dd43bd877310be 0x1ddc3c387850eaa) (w 0xcfc36f87810752 0x1de436b83630682 0x2c8c3bf43a9867a 0xf341e7838f069e)) (q (w 0xdf41b986fb0112 0xea227ec3d307ee 0x1e1436f8781141e 0xc0a1d4c33d0ef2) (w 0xf5c52f45178416 0x1de427f83a88dbf 0x2bf439c43a9867a 0x261237dc1a70356))) (q (q (w 0x15c4296485f87a6 0x25ae2d7888314ca 0x14743be83810a9d 0x1b942648347069e) (w 0x1dfc297838f1536 0x1b5c19f83f512d6 0x13fc3bb840f0752 0x25ae3c1833d0ef2)) (q (w 0x2c4428e859f10bd 0x13bc541485f8682 0x1e0455c885f0992 0x103c1d486d712d6) (w 0xcf43bc84ff0eee 0x1ddc20784d50f06 0x1d543bd878309fe 0x135619e87790f0a)))) (q (q (q (w 0xb44085869903a1 0x150c22c86d105ba 0x156c1a785270c7e 0x160441d877d13e6) (w 0x1e0426a85e90f0a 0xb7613e82b48217 0x15643be835113c5 0x220c4f589690b2a)) (q (w 0x102420883890b5e 0x262c26184c50efe 0x1324277873902aa 0x1ddc1b187550ef6) (w 0x1a6621483f509fe 0x167c1c786c10b0d 0x177c3bf8409069e 0xe045ae8ab913f6))) (q (q (w 0x1a6428e846f06ea 0x1ddc2f486510f0a 0x135421483f509fe 0x1a661d4833d0ef2) (w 0x68a27ec4fd0851 0x168c4c1815f011e 0x1b044b4877f0b0e 0x114c1a783510216)) (q (w 0x27ec38d84090822 0x12b41ba83811572 0x1e143aa877b08de 0xd8c2f483a90ca2) (w 0x1e043bb84d50852 0xcf43bc84ff0d32 0x1ce40aa89d68217 0x42c28e84c909de))))) (q (q (q (q (w 0xea43aa877b09fa 0x1ddc26a842906c6 0x42e19e877909fe 0x5340a780d901fd) (w 0x262437d871a8753 0xfd408587850ee6 0x13fc3bb84d50852 0xcaa26ac33d0ef2)) (q (w 0x1c6a34cc63d1212 0x5544b089951432 0x13543c08aa30e72 0xcf43bc87850216) (w 0x42e19e877915f6 0xcaa19ec67d0dd9 0x7cc17844d5857e 0x1b5e4d685948d83))) (q (q (w 0x7fa37dc3d30a15 0x15aa38dc68d0d3a 0x138c28546d98db2 0x153c01881dc8f0b) (w 0xa2415e485f8aa2 0xafc237864c92d7 0xcba4c2c32b0a12 0x9941ff4989857e)) (q (w 0xd124ebc5e10bbe 0x12541a249e38aea 0x15cc43249f3893e 0x136c238850690cb) (w 0x153c1ba8a1a93ef 0x283e52985de93f7 0x286625884a90689 0x250a52dc08f1685)))) (q (q (q (w 0x15bc2bb8a5d8886 0x10f41da882894bf 0xd042ba89429053 0x2a8e2b989429507) (w 0x16bc2b786e90cd5 0x16dc46e866a9557 0x16bc2b78a0e955b 0x2ccc4f64a0f88de)) (q (w 0x7bc36c4ab9857e 0x2bf630886588db3 0x7460e886790d2d 0x16dc599c31f0cd5) (w 0xc0c07382869687 0x250a5b4c2ff16c7 0x197a5b5c34106fa 0x1dcc18b88bd0b96))) (q (q (w 0x19dc34d81fc96db 0xd0c57989d696df 0x15bc2bb89430c12 0xe245874b718f0e) (w 0x2dd613d82bc96e7 0x1e1c2678a8316e1 0x11b25b8c10b0ef2 0x193415d84390a96)) (q (w 0x2dde16f81230c9e 0x1e1a5bcc40708d9 0x2dc63bc8b7114d2 0x1e045bdc34316cd) (w 0xafc46186e096fb 0x1dcc4b3832f081a 0x178c2ca824d0712 0x1dec5be83450b62)))))) (q (q (q (q (q (w 0xf4c26785810eea 0x1e043c183d507b6 0x2a0c0858a2b07c2 0x14b451583e10f02) (w 0x1de43c3810b16e2 0x230e2db8b368dc3 0x15bc2ef84c90df5 0x42c3bc85af1556)) (q (w 0x134446187389557 0xf842858b378992 0x1de43708aab0f02 0x1b8459b87789557) (w 0x165c1d68a58966f 0x2dc62d7859514ca 0x2aac59b852d1352 0x178a370c7790dc2))) (q (q (w 0x250c2b7852d14aa 0x11441a185b107de 0x295608586e11506 0x2aae1a0834308a1) (w 0xd2422d80cf082d 0x105e36786d10d76 0x6c152839103a1 0x150c1e580cf03ca)) (q (w 0x105c291834f08b6 0x173c32985ef0be6 0x136439c8a3d0baa 0x1dd43bd84c909a6) (w 0x74636f840f0eaa 0x173c51e8b6d0e71 0x277a20bc59f0776 0x1d543bd83dd0786)))) (q (q (q (w 0xf3a329c40f0982 0x19bc1a4845b002a 0x173c12c8677164a 0x34c3b986530baa) (w 0x17bc2fa86110c26 0x1dd43bd85950a3e 0xe2426180530eaa 0x114420b840f0982)) (q (w 0x250c2ac81d11546 0x1e1c52a87811556 0x1e0c2c086e10216 0x18441ee8968882f) (w 0x6c58786590b9e 0xd3c22d8543019a 0xe2420b877d0a5a 0x15640e884c30982))) (q (q (w 0x1dec52a89430f02 0x2aac08585810eaa 0x1e0c20787870dc2 0x165a0e8c6e115f6) (w 0x18242f782190a3e 0x22442da866b0cca 0x147c532441788a2 0x192430485ef0b6e)) (q (w 0x1b8420b833f0ae6 0x1e0c20781d10216 0x9a415282b8882f 0x40430486430be6) (w 0xe242cd42a5838a 0x199426484c110fa 0x150c20785b7054a 0xe2426342a58ab2))))) (q (q (q (q (w 0x1ce43b8859b02ae 0x19ac4618b430432 0x277439c42b98b6e 0x132427786630986) (w 0x18242f982690572 0x116c152840f0c92 0x105c3be852d069e 0x42c3708783081e)) (q (w 0x13fc37041d183a2 0x2c1a0e8c1d10eee 0x1dfc3c082a587c2 0x1442d286b28573) (w 0x16342c383530696 0x15bc3be85210a7e 0x103420a899b0572 0x1d543ba877b1536))) (q (q (w 0x1dfc1c787830216 0x1e0215cc559099e 0x19642cf85a113ae 0x19241a083430c12) (w 0x133c3bf810b1286 0x7443bc87870572 0x103c1b38b46882f 0x167c36a8a9b1472)) (q (w 0x1e041f088250b9e 0x1d543ba85390ade 0x105c3bc838f0216 0x1e0c0e8877f0ab2) (w 0x7ec20a867a8b37 0x26cc35e87710966 0x1dd43bd84cd0996 0x161c2cf858d0eaa)))) (q (q (q (w 0x1a7c0b081fc8967 0x131420a80510cf2 0xd4c1a584b31536 0x1df4290853f0b1a) (w 0x1e0c3aa87750b36 0x1de40e8877f071e 0x1b622cdc559082e 0x20942e985cf06d2)) (q (w 0x167c2de878107c2 0x14e431787750ef6 0x132c26686d50ca7 0x17c417489d88cc7) (w 0x19243278609057e 0x16342cf89b30ee2 0x198c3be85210b0e 0x7443bf838f0f06))) (q (q (w 0x166c08584170ef2 0xe6c3298b4a8cc7 0x10343bb8865068a 0x14bc3c18a9b081e) (w 0x1de40e8877f071e 0x166c32486250cc6 0x1dc220bc4170216 0x17c413482ef060a)) (q (w 0x5440f986490c12 0x1df429084c50b1a 0x42c2cd8663082e 0x7443bf838f0f06) (w 0x132426c8a6685df 0x2a6c2f58658882f 0x1e0c56485cf082e 0x1e042d082ef071e))))))) (q (w 0x15642b781d10efe 0xbbc555810b1286 0xd3c57d44178f0e 0x14fc2ac89428b37) (w 0x105c3be85210b36 0x42c0e8877f0f06 0x20bc2ef1556 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(18,8966185102140568354862),(45,66497229585940075653529739),(133,16644423726),(182,12483526811),(183,98410317701146),(225,1819509228529057826),(232,1090000316936863790),(233,10847144912192706764806),(244,891353100192596835057327996998),(254,1342104577880973322),(255,1342130966160039946),(256,1342130966965346314),(309,2028404386284037923460473700827142),(314,11289668611578937106450),(315,11289920813158069854226),(316,11289920815357093109778),(338,563012083009781857),(348,73148646212345940218224686),(366,1094477526137757862),(375,1089994269622911022),(414,1679897640080572450),(422,6241755206),(426,12027736550504451858438),(468,65289816507427531120648328),(523,1135040161501265966),(532,1094498417932353582),(552,1013422079767593006),(585,139104932823253),(594,9187564043226314358984),(595,116004383023126),(601,344394668365640100155781598441439379177478),(618,12415672380),(636,138553499295900),(637,129206173646947),(638,8966131044649643204654),(651,129205234262170),(657,194620672491619),(658,194621209362531),(659,194621209395299),(681,1044962122311188519),(686,508966138433773641),(688,2454431560583631633390943951290402),(692,13282160193960348811304),(693,13282196222757367775272),(694,8597223194669492920498),(699,1121530463808970968),(705,563016481593114706),(711,1171478),(712,544997684231815238),(717,1013405580582772782),(724,1783487032405606476),(725,307042076882518956593744773186),(726,1639378441600868428),(780,13724918087124272185396),(781,13724936101522781667380),(782,13724936103172250435636),(823,14351864145614343323654),(824,134698563895356),(825,14499438098204019736582),(826,14647012050793696149510),(827,1747451634491129890),(828,14942159955973048975366),(829,15089733908562725388294),(830,1842027226665910306),(831,3350793),(833,2269453),(837,277330306866276256178634031138),(838,1787984031137464354),(839,1805998429646946338),(840,14499591248083033849922),(841,3187043),(842,846779546028261515),(844,9335043359741414219832),(845,3186987),(850,34458075451054643992657938),(855,3350845),(856,136355885244595),(857,2028448957264014187361744988487686),(858,3187015),(859,14647165200672710262850),(860,2990441),(861,14942313105852063088706),(862,15052993570294320398402),(863,1090000867430719627),(864,94012271190066),(866,2312442308819152052944432278290450),(867,132506990485703),(869,8523350641186648252554),(870,122408203798455938494070850),(875,15772434634),(879,68727060889677),(882,47834259341382),(883,122407429021691294629068866),(884,132506990739645),(887,58830785011792),(888,1117025214175772872),(889,837771247530205330),(893,14026547292),(909,262473513392659556898819031050),(962,68725986951197),(1041,95667176218673),(1042,62128917135430),(1043,6980165699),(1044,14832836817),(1045,132506923630768),(1046,9150621011627119288416),(1047,69518842983037269615321177),(1048,9150666047626010296409),(1049,483350),(1050,846779546229465235),(1051,102816283074587),(1052,62126769504273),(1053,1094503917638443206),(1054,119311441690777),(1055,544999334170386520),(1056,544999332492353561),(1057,247613398103517356856889901090),(1058,100615380738099),(1059,119311240405195),(1060,71334740879533037279838348),(1061,483342),(1062,1058448728514674830),(1063,102814672461867),(1064,828762948495417479),(1065,1094478076094898346),(1066,62126769504303),(1067,1080949679992873053),(1068,8855139778499468304443),(1069,828762948696744083),(1070,101167351095319),(1071,1044962122311057582),(1072,481917598943272974),(1073,4464621021529240969264),(1074,1121523315976626377),(1075,1094477525801844870),(1076,544971292731129894),(1077,562985691509096496),(1078,8486452629091186827310),(1079,109962371203209),(1080,968384434159337639),(1081,126457864577158),(1082,132506990739631),(1083,8707921645472109117579),(1084,132506923163787),(1085,3691192334),(1086,16980541611),(1087,68723839295544),(1088,725165861937872960),(1089,1139543212648366288),(1090,1121523864993988761),(1091,1121523865665077401),(1092,1139547611231568050),(1093,851266649557827642),(1094,102814874558598),(1095,8264992611671437213754),(1096,139103322218696),(1097,1040432131049119914),(1098,96768768458891),(1099,1117010367546572857),(1100,1040432131183337622),(1101,1121530462063755417),(1102,1117015865104793657),(1103,14315123807345938333762),(1104,6936818046562217615494),(1105,1139547611231617208),(1106,103366643826827),(1107,1058448728581857446),(1108,1062978718233223343),(1109,1139547611231699122),(1110,1094504467595583658),(1111,1040432131049119886),(1112,9298280537558256320614),(1113,1139547611231748312),(1114,9187528005075795230806),(1115,1044962120432017583),(1116,1040432130981970062),(1117,1134992872366907451),(1118,68723839205405),(1119,1117024656030490688),(1120,133046746112064),(1121,139103993299101),(1122,544997684231585830),(1123,14832328853),(1124,8634085096041432768608),(1125,123155772080155),(1126,842269899086741643),(1127,1139523416203935892),(1128,1117025214578606256),(1129,842274297670213779),(1130,132505715417264),(1131,4464634540573453688881),(1132,134156727894099),(1133,1135030261869445213),(1134,15772238013),(1135,35737886384145),(1136,136355885326525),(1137,247607957051741242705001398278),(1138,128101225758776),(1139,544999333096259609),(1140,1053908840372183095),(1141,563016481592983602),(1142,12684107832),(1143,1116976274834137143),(1144,9150422825756194070571),(1145,136905372786896),(1146,463901001343385614),(1147,563016481593065532),(1148,8966176081197418266670),(1149,544999333096251417),(1150,463924642386993199),(1151,129207784136843),(1152,129207784038539),(1153,66524816007216),(1154,544997684231733304),(1155,1139543212648317098),(1156,139102985822269),(1157,1139544862318485724),(1158,517967838720778295),(1159,136355885498585),(1160,139100838338653),(1161,12685009038),(1162,517946946456313882),(1163,486447588594638895),(1164,139104060145781),(1165,517972787932512298),(1166,139102986403949),(1167,1085497268072218825),(1168,463901551636135983),(1169,132506722107501),(1170,1139545411738575036),(1171,9187451427388851503174),(1172,1080959577744744497),(1173,1080943079768596527),(1174,563012083009683516),(1175,1116927895785627673),(1176,563012083009585200),(1177,702630265642000443),(1178,121510599164104),(1179,8560262096448073392192),(1180,9150670557827942711496),(1181,136904298930380),(1182,100616455241779),(1183,1062960574143217728),(1184,121510196510920),(1185,9298280542513307254996),(1186,544999332425170969),(1187,1053968764360220736),(1188,9187577558973267247304),(1189,134698295427128),(1190,8486326530506415587462),(1191,132506252378321),(1192,1094477526070509718),(1193,1094477526070542490),(1194,222108463186019),(1195,139104060383445),(1196,1139547611231781084),(1197,133605831188693),(1198,9335151500564067975214),(1199,118209782145162),(1200,5838684185),(1201,1094498968359362743),(1202,563016481593032760),(1203,68725986967626),(1204,30226244881179669325561862),(1205,8929061901822569136274),(1206,127007620407462),(1207,1099011915513651410),(1208,16980541660),(1209,68723839270941),(1210,37783396497502685851615297),(1211,1094504467595583690),(1212,134698295427160),(1213,563012083009732682),(1214,13355909257),(1215,1121528813870252208),(1216,6174621755),(1217,247614305056154502556540813318),(1218,9187577480348923600956),(1219,123709622419609),(1220,12415672368),(1221,7181402141),(1222,16175136976),(1223,7181451306),(1224,96218744242310),(1225,1040427732666998930),(1226,213009),(1227,4464621029226963206169),(1228,62871522110311706454532236),(1229,68725986902042),(1230,385050),(1231,1099011914909311159),(1232,126455515504777),(1233,68727262249057),(1234,4169401060955410587718),(1235,62129655578721),(1236,1080959574590849070),(1237,9335115460771932651547),(1238,130307900326090),(1239,950360688727310483),(1240,69521204589670402100478086),(1242,237590),(1243,5838954521),(1244,6936777508116310212654),(1245,180241),(1246,48384350666807),(1247,8523413676186859257991),(1248,56630755123222),(1249,5838921754),(1250,6510280777),(1251,68725987016733),(1252,124802355322962),(1253,66526963793945),(1254,30790016974873),(1255,13623754766),(1256,14831853656),(1257,1269782),(1258,9187577559523492823249),(1261,8389402712),(1264,8966176068551625236614),(1265,1121528814004502732),(1266,14026358854),(1267,5838921742),(1268,1008925625220300846),(1269,73450951463264430974533678),(1270,132506990485680),(1271,1008901982431936558),(1272,66524144877593),(1273,136903762043084),(1274,47832514355250),(1275,563003285574426704),(1276,62129655521328),(1277,1044962122311344342),(1278,1035929081647349934),(1279,134156726853715),(1280,3959832618),(1281,9187451394952519974969),(1282,8560329705974331408583),(1283,50583038287901),(1284,6174687291),(1285,1062978719843057746),(1286,130299712045153),(1287,76473745654670720973348961),(1288,132506990543037),(1289,56630755123282),(1290,5369315345),(1291,544999334170198057),(1292,136903761952921),(1293,1044962122311319752),(1294,237582),(1295,9150666051479267770566),(1296,68723839295530),(1297,9187573055923462873301),(1298,9187582049925356470422),(1299,284756435280554673344960806918),(1300,972895731106103367),(1301,8389402704),(1302,14563418204),(1303,14832836705),(1304,9298276039463033012434),(1305,62870046267194771252543623),(1306,7584096348),(1307,14831984737),(1308,62128917282904),(1309,134698563764284),(1311,133606435250378),(1312,74962256293718162583216328),(1313,57181517660247),(1314,50582501416989),(1315,544997684231815255),(1316,14563418192),(1317,14563549281),(1318,66524816048153),(1319,8389533793),(1320,6510166033),(1321,14026547288),(1323,132505110683753),(1324,132506990543019),(1325,247613398103517356855681761295),(1326,76171514217785310546993368),(1327,76171514204273961841959128),(1328,73752592536779443454320793),(1329,1121528814205984976),(1330,129758144512204),(1332,1080959576469938222),(1333,95661270106158),(1334,9003074053146342563886),(1335,1139544311555875029),(1336,972895731105456151),(1337,14831853648),(1338,9335151475270133456942),(1339,127008761258150),(1340,562985691509047338),(1341,10402627666),(1342,6174687261),(1343,119302850658359),(1344,563013732679901276),(1345,9298280542513911234761),(1346,237585),(1347,13355319310),(1348,35737819283481),(1349,101167352135815),(1350,2028448957264014187361744988528646),(1351,13691871387),(1352,116560246309013),(1353,7181320218),(1354,7181320251),(1355,35738087784477),(1356,1094504467595583709),(1357,7181402194),(1358,1085489020191482032),(1359,9003105606938889191635),(1360,2028461339082590766840669842767906),(1362,94018714427538),(1363,12550815898),(1364,130307362480202),(1365,123709353738286),(1366,139103993299146),(1367,116004383023174),(1368,436899747296108626),(1369,11326598117525976858630),(1370,32989308665885),(1371,277331515939669829996165791810),(1372,8892393603553398472750),(1373,75263934283220617913843758),(1374,122105677195633905359003682),(1375,5838921757),(1376,76473708761179823231574216),(1377,133605831123122),(1378,1116993324848447638),(1379,262474119589653374185372729350),(1381,139104597418204),(1382,544999332492271641),(1383,15089828501748159987722),(1384,20771641885506027784754795814830178338),(1385,68726724976669),(1386,8389484573),(1387,9187573055923462799573),(1388,2028456387322249135360833805762570),(1389,68723839295536),(1390,117661972979863),(1391,5838675985),(1392,8301818548025683533870),(1393,11878801464),(1394,1085497266527543352),(1395,134156727500883),(1396,3689745179342975287318),(1397,132506654998729),(1398,2454453842596353011830475079442450),(1399,7583907857),(1400,5838708761),(1401,130300517449820),(1402,8707881128468557938734),(1403,63228093325341),(1404,8389279773),(1405,123706735771694),(1406,563013182588420181),(1407,98414076256338),(1408,63228093325338),(1409,101167352135706),(1410,4612231004565807792185),(1411,563012083009781840),(1412,110016861793428818826592332),(1413,103366642786331),(1414,65288746488181016082055303),(1416,9335169527061367455956),(1417,91819019985034),(1418,1237018),(1419,563013732679901244),(1420,12027736550504988753992),(1421,247614305093043486554576797702),(1422,30226355602178159979806738),(1423,534850550051355962556565028998),(1424,1269777),(1425,73450914556247342731542574),(1426,20771479616325677961960456857401491490),(1427,30226355602178159979806743),(1428,101713214709789),(1429,66498742345056558871937164),(1430,110016824881923523581935690),(1431,1085494518957662409),(1432,14462706768234112671750),(1433,139104060407995),(1434,129758144512221),(1436,15089733908562725429258),(1437,7584096344),(1438,14160846940),(1439,132506990542993),(1440,483345),(1441,139103993299131),(1442,76171477315286115515269330),(1444,139103053611165),(1446,1085464828652666896),(1447,8892393588704085155886),(1448,21011026356650375228764521093730361361693957013538),(1449,129207784521915),(1450,48384350699527),(1451,9335147005764091478195),(1452,139104060407985),(1453,8929066404872709161106),(1454,1139543212648243401),(1455,846779545692643467),(1456,1058449279075721355),(1457,8929070911221921112234),(1458,4612231016109069262889),(1459,132506923581644),(1460,1089974476467519658),(1461,9298280542512233455817),(1463,247605539200129039993695125514),(1464,139104396075234),(1465,129207783759947),(1466,842273746773524627),(1467,75264155639668451246006425),(1468,972895730300797011),(1469,132506923581653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084043,get4 s2084043 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084043 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c20789ab098d 0x105c0e8877f071e 0x105c22885c115f6 0x17ae085857305de) (w 0xcac18382eb1371 0x17cc0a882690ee6 0x1924304840f098e 0x17ac3c1864f057e)) (q (w 0x42c0e8877f071e 0x16b22f5c2ef15f6 0xe942e381e90d72 0xf2c29f858706da) (w 0x17ac3be85210b36 0xe3c17784170ca2 0x18bc3bd81d10efe 0x289a0e8c7830216))) (q (q (w 0x11bc4ed41e9881a 0xc8c33642ef83a2 0x1324268859f0e72 0x1e041f08a390b9e) (w 0x11bc2ac86410ade 0x42c177878703a2 0x166e52581d0882f 0x42c2cd8a0f0f01)) (q (w 0x166e177878703a2 0xf4c1f088830f01 0x194e1e985e48bd7 0x14bc4fd84630a9d) (w 0x1de40e884170b36 0xbbe1778778882f 0x27cc2da8a6d0a11 0x1e1c320877908de)))) (q (q (q (w 0x166e08581d105de 0x1422331c40f1425 0x14fc1a9834b0966 0xae41c785210f0e) (w 0x1de42ac859b0efe 0x105c3be86630eee 0xae60e8878308de 0xbbc3c385eb0a19)) (q (w 0xae40e8846f0ef2 0x166e4f481d08573 0xe3c1a9834b0965 0x5c25945eb8a42) (w 0xf2c1e8854507b6 0xbbc3c3859b0bd6 0xae43bf838f0a42 0x1e0c3bc84170efa))) (q (q (w 0x1ddc2078aba8573 0x74408582b90936 0x117c47c41d18f06 0x20ec294837513f6) (w 0xbbe51286008573 0xbfa20bc3d30bc5 0x256222fc27d0416 0x12ce2b980251532)) (q (w 0xc022cdc1070339 0x11bc4f745eb84fa 0xae41b18b508d73 0x1dd43bd858111f2) (w 0x101c0e885e90eaa 0x1b5623787791562 0x14ac1a78aaf0bfd 0x1ae43c346d98efa))))) (q (q (q (q (w 0x16d44e889588d73 0x42c237877913e6 0x23e2370c1d10d72 0x11bc1c084b310da) (w 0x269436a44b38eee 0x1df41a7846f0ef2 0x42c35c84b30572 0xae6370877703a2)) (q (w 0xae4264890b0f01 0x42c30f84b30daa 0x1b843bb81d10d72 0x1e0453a8a388573) (w 0x187c23787790ade 0x12ce0e886b90216 0xafc4f484c912b9 0x42c30f84b30c96))) (q (q (w 0x17fa259c1d10d72 0x187c259852b08ba 0xae40e886b90216 0x1ddc25986d88dab) (w 0x42c30f846f0daa 0xae615c81d10d72 0x141c32c83d31245 0x15dc30484b3899e)) (q (w 0x42c51c87810ade 0x1ae63bc84cf0572 0x173c3bf859f13d5 0x15bc3c083e1054a) (w 0x133c0e8810b0ab2 0x15dc4d446d58ef2 0xf6c1b383ca8db3 0x266c21380d50d8a)))) (q (q (q (w 0xe3c54d85a50dc3 0x19642cf89eb0efe 0x1dd43bd86d90c12 0xae408581d10bd2) (w 0x1ae635c8779099e 0x1b6629588d91535 0x29a43bc486d8efe 0xf0c28548838f0e)) (q (w 0xe242ca851f0a7e 0x23e401284070982 0x744441857510da 0x1df43bc84cf0216) (w 0x962ac87870d72 0x23e420385f71415 0xe3c3708a9a8d73 0xd141cd86b90efe))) (q (q (w 0x167c51a87810aea 0x9430486210cb2 0x7442f487750ef6 0x27bc3bc84cf0216) (w 0x293c3bc40258f0e 0x2ae435c46e18f0e 0x1b12441c1d1099e 0x141c1e5842706ce)) (q (w 0xf8c5a685e691b3 0x266c06a88d907a6 0x1dfc1c78a9b0b4a 0x167c37087811106) (w 0x192432786090cb2 0x17a43ba877b004a 0x133c15c810b03a2 0x1aea012c7790f0e)))))) (q (q (q (q (q (w 0x130423b84710716 0x17fc367840708aa 0x147c2f485810a4e 0x12c00b86b288e3) (w 0x102420883db07aa 0x2a6c377899b07a2 0x5e1a784cf071e 0x167c4d485750d71)) (q (w 0x1dfc23886090cb2 0xd3c29f8543002e 0x1dec2ac86d50efa 0x42c0e887550eea) (w 0x42a00bc779099e 0x2c92238c2b90c92 0x1dcc29f83150abe 0x11dc35d86cf0a4e))) (q (q (w 0xf8451c85a713ee 0x1dec32788830f02 0x42c2f487550eea 0xd3c2c0865d0572) (w 0x167c0e889eb0efa 0x5c23886090cb2 0x279223bc779099e 0x167c25985df089a)) (q (w 0x16843c084cf0cb2 0x11dc3bf838f1536 0x133c23886090cb2 0x1e1c01280170ef2) (w 0x9618a832a802f 0x11c61a3834f1645 0x2f223bca350ef1 0xc8427b44b380f2)))) (q (q (q (w 0x1ae630f89590cce 0x21b236ac5bd0ccd 0x192423b87810ade 0x5c0e882b90c3e) (w 0x16bc5a742b98216 0x11dc3c0850b0572 0x256215cc0170ef2 0x187c15c84c91596)) (q (w 0x5e08581d1002e 0x147c15cca9f0bfd 0x13fc3bb834f0a7e 0x15cc3be85591556) (w 0x74400b842908ef 0x13fc00b46e18216 0x21b606686788ef3 0x167c2d0851f15e9))) (q (q (w 0x1ddc1a786590a7e 0x15643c3833f09fe 0x5c21485730efa 0x1b84304810b03a2) (w 0x1df613e89fc8dc3 0x260c22d819b0985 0xf2c1e783910126 0x1dfc3bc877708e2)) (q (w 0x1dec32c85a70b42 0x18243c383630eaa 0x10a425586e10c92 0x11c608581d1002e) (w 0x1e1c32c85cb14d5 0x193c15f86490c12 0x5c21484ab0dc2 0x11c6238810b03a2))))) (q (q (q (q (w 0x1e044a785751319 0x7442148aab08e2 0x1472238c10b002e 0x13fc3bb8ae109fa) (w 0x1ce4264810b0956 0x74400b842909b2 0x1922238c4710f0e 0x12ac238861f08ee)) (q (w 0x42c0e880170852 0xd043128948802f 0x74621c83448217 0x1872214c56f03c1) (w 0x11c62f785f5051e 0x2cfa23bc6250689 0xb7c42f44fd8b66 0x124c1a245cb8c9e))) (q (q (w 0x1b860b081a28927 0x13da39cc1010341 0x96433e47558682 0x1dee0a8819e8ef3) (w 0x1e0635d86eb0c31 0x18623c3c3af1269 0x10bc3c0433d867a 0x18842ff46198532)) (q (w 0x196246cc4191107 0xd1230cc65f0c32 0x197e2d78b5d12ae 0x10a47cc1171065) (w 0xebc4a0490b8046 0x250635382749247 0x14fa4abc56f0b95 0x10d4210495d86da)))) (q (q (q (w 0x153c1c08a1e934b 0x18fc2e6832e9353 0x103c22b45cd8a1a 0x26ce20784549357) (w 0x19224dcc8670601 0x199a4e8c6651052 0x10fc31549d78446 0x15fa4eec64b13b3)) (q (w 0x14a450f49df8702 0x27a644e863a93cb 0x27ae01680e50019 0x13443cf83210e75) (w 0x83c18149ef899e 0x282e0f9823893ef 0x1e72507c30b0659 0x12344ed4a2585b6))) (q (q (w 0x28f6294859c944f 0x1e72525c1f3048d 0x159c5924a55891a 0x57433d4a678aca) (w 0xb540124a6982b2 0xcac14a865c94d7 0x93c33b4a6d862a 0x56c0af867894eb)) (q (w 0x13b42748344953f 0xc24169832a9547 0x2abe12781c29557 0x2ac6014823f03b9) (w 0x2ae621f84350bfd 0x92255dc3210cd5 0x147c2a74ac98132 0x15242ee82489597))))))) (q (q (q (q (q (q (w 0x2bd6130824695c3 0x92a57dc435083d 0x105a587c249042e 0x10d456e4b238b3e) (w 0x165c1d8839695bb 0xc0259fc59d166f 0x36c0cc4b478502 0xe144cc40db832a)) (q (w 0x88c3354b4b818e 0x18c432c4b4d843e 0x27fe4ff897a8c63 0x2d3e18180e705fd) (w 0x2d460c882250325 0x19225aec1c50475 0x9c42f84a5d94ba 0x2df60d88b5096db))) (q (q (w 0x23425bfc57b1285 0xeb41ff4b8184c2 0x2e16071800c9707 0x2d6a5c3c2830c0d) (w 0x96c56d4b5b841e 0x2e2e0eb82ba9713 0x155a5c6c21d0bc1 0x7dc11b4b8f83ba)) (q (w 0x73c0e488e29723 0x199c1dd84f68393 0x9c42f941cf8cd2 0x193c2ac85d09727) (w 0x18242378648972b 0x2e6613882a6972f 0x2e6e014802b0aad 0x19aa5cec02f0aad)))) (q (q (q (w 0x71449e4b9f8b82 0x2e862a581e0927b 0x267a5d1c5210be1 0x15d42ef4ba58c3e) (w 0x16dc18f86668bbf 0x17fc0758283174f 0x16725d4c61f0c02 0xf3a1d8c5970762)) (q (w 0xf942ea4bab869e 0x2ebe04a81a0975b 0x1e443938bb1820e 0x2ed6129832c9767) (w 0x115a5dbc3e50e0d 0x2040cf4bb9822e 0x2ef60cc816a9777 0x1d325dfc09513cd))) (q (q (w 0x165a5e0c7af02a6 0x2a3c1814bc38b66 0xec42cb82270b3a 0x3ac1418a8f8416) (w 0x2e3a5e2c5ff0c02 0x2f1e1cb800706ba 0x5445e4c99d002d 0x5a5e6c3031797)) (q (w 0x4045d74bcf975e 0x2f4e1f083cc97a3 0xc0a5eac34f07a1 0x1a7a5ebc597044e) (w 0x2c4a5ecc1fd0cf2 0x2c4e123824500be 0x80c5edc303169e 0x199c221862897bb))))) (q (q (q (q (w 0x2c4a5f0c66b17bf 0x47c15e4be384c2 0x2b0c3164be583aa 0xf8c2854be78c02) (w 0x2fae15782e297d3 0x155a5f6ca7706b9 0xd3c3dc4bef8a52 0x187c1434bf18f7e)) (q (w 0x2fd6074860297e7 0xc7c2db8bdf1685 0x2fde18f8b6897bf 0x18a25fcc437083d) (w 0x16f45c04925924a 0x2ff62db859697f7 0x244c1814bff840e 0x24943134c018406))) (q (q (w 0x133c2688752924b 0x30162d988d09807 0x1782603c94f0bc9 0xe3c1e54c098b5e) (w 0x30361c783cc9817 0xaf2607c34707a1 0x182c3884c1183aa 0x187c3334c138e2a)) (q (w 0xe441c58982982b 0x30661088b3e982f 0x236a573c60915cd 0x2fd45a348db9806) (w 0x306e27f841e97eb 0x30765cd81d90491 0x307e1f883f70689 0x3086013802d0491)))) (q (q (q (w 0xaec15a8c23970a 0xed444884f6984b 0x2f0a613c4431692 0xe042bd4c29840e) (w 0x193a615c64b0c9a 0x10fc1a08c2d8af6 0x2a8221fcc2b0c56 0x173c0f582910746)) (q (w 0xe8e2e8865b0cb2 0x100e201833f0809 0x2b2a202c34307fd 0x88c1224aa1868e) (w 0x156c2e84acb843a 0x30be2fc852c9857 0x2baa618c03f028d 0xda619c341129e))) (q (q (w 0x14341e783710026 0x19aa01bc3e3014e 0x17821b8c667184e 0x2041234c278ade) (w 0x30de1c784c4986b 0x277a61cc3f90689 0x7dc2c449df8c8e 0xd74004841e9877)) (q (w 0x30fe2408acc987b 0xd12620c2bb0505 0x19c0b84c438ae6 0x311e2908544988b) (w 0x31263d984810e3d 0x312e3ce84810e39 0x15fa626c40f140d 0x12043934c4f86fa)))))) (q (q (q (q (q (w 0x11ec3fa447988f2 0x1c9223cc4790e66 0xa22628c7db091a 0x91a629c5fb01d6) (w 0x31561be857b0bba 0x315e1a083430801 0x1f9a62cc4070c0d 0x205223cc47918a2)) (q (w 0x314c15b4c51871e 0x31761c280c098b7 0x317e398847b0fe5 0x912630c52b0c0d) (w 0x38c1444c6380c2 0x21da632c2bb056a 0x318c12448778426 0x319e12d85d298c7))) (q (q (w 0x2476264891d0ba5 0x31a635e808d0cf5 0x3042230c46115b9 0xcd43624add824e) (w 0x1e0629b87808d8b 0x2dda5ecc1b517b1 0x14d45924b77892a 0x299e2998a66964b)) (q (w 0x15820e4c1b30391 0x1c04f45618a66 0xa045fa409d813a 0x2d6e0058b5a813f) (w 0xd3c1f1808b079d 0x1dc64ce877097eb 0x2812608c1d512d5 0xffa502c83b0a52)))) (q (q (q (w 0x14842a04c6b876e 0x31be1f1871498db 0x150a638c21d0489 0x7141244c73869e) (w 0xeb41cb4c758102 0xa2400481e098ef 0x31ee1a7880c98f3 0x264263ec0e90c0d)) (q (w 0x1945894c7f84fe 0x154453b857e9903 0x20342ad88209907 0x321e22380fc990b) (w 0x204a644c4ef0cd1 0x3132645c8050ab6 0x2fb42ab4c4d8992 0xe241c7893e97db))) (q (q (w 0x323630587e8927f 0x8445ed4c8f8fca 0x324e070816a9923 0xada64ac3850089) (w 0x9f45f34c978246 0x326e2de866a9933 0x1b5264ec40f0bdd 0xbfa64fc5bd124a)) (q (w 0xf943884ca1843a 0x206c30588169947 0x168e2d186b2994b 0x1ab2653c4d90ea1) (w 0x182c3ce46ad8d1e 0xc0c033816a9953 0x4244d54cab969e 0x312e625878e995b))))) (q (q (q (q (w 0x1e5a657c55b0c75 0x32c62cf85a11152 0xc0a659c1050cf5 0x98c1234cb5863a) (w 0x32e601782ba996f 0x9f416e802d056d 0x32f63bc86bc9977 0x26aa65fc3e51261)) (q (w 0x13bc0b54cc18902 0x14ac1ad85549987 0xa401382ba998b 0xdf41bd864e998f) (w 0x332e13e862a9993 0x3336182805f1225 0xbfa667c1d50495 0x87c6314ccd999a))) (q (q (w 0x334e070830499a3 0xada66ac27b056e 0x88c5f04cd781c2 0x336e111859699b3) (w 0xad266ec125056d 0x2b9c32e4cdf83ae 0x27643274ae78986 0x299c23e863899c3)) (q (w 0xb843264ce3964a 0x339e1018b4e99cb 0x146e324851b0cc9 0x179c28d8625129d) (w 0x33a61c789808a37 0x33ae00681e318c5 0x33b608b81070e49 0x33be3d389cb0e3d)))) (q (q (q (w 0x33c63f989cb0e61 0x1e92679c1550e79 0x1e3a67ac71f0212 0x33de676871d0212) (w 0x33e60e681070e55 0x8ea67dcc0d0f2d 0x1eac0438cfd839a 0x9441964cff8dfe)) (q (w 0x340e04a83d09a03 0x45c1554d05869e 0x8dc02688e29a0f 0x82c5fe4d098476) (w 0x342e0f9823697fb 0xcaa686c21f0489 0x1440ff4d0f8592 0x320ffc2f105e6))) (q (q (w 0x8ea688c11d0242 0x2543704d13812a 0x1e4444e82a88dc3 0x63c03d84f49a2b) (w 0x23433c4d178326 0x346e4b987449a33 0x2e4a68ec84b0f4d 0x2b40214b93881e)) (q (w 0x15c1154d1f86fe 0xe3c4024d2180c2 0x348e1e783cd069e 0x208e49588230f85) (w 0x180a692c00b0505 0x32243a14d2784fa 0x3226186830b0fd2 0x1c12694c1d71595)))))))) (q (q (q (q (q (q (q (w 0x136c35d4d2b810e 0x34be18a867c9a5b 0x1bb2698c22717b5 0xa543c04d338ef2) (w 0x196c19584df09b6 0x1af269ac5a1125a 0x1e0226dc4df09b6 0x196428483e7085e)) (q (w 0xc543bc84db0a16 0x15762d0855d1a6a 0x34b24e2c4891389 0x185435d4d2d89be) (w 0x76c08f82ba8c2b 0x34de2f48c649a6b 0x141a69cc8970655 0xb1433e46318c62))) (q (q (w 0x83c66642c5859e 0x34ee0b3800c999b 0x174269ec0d50d89 0x16aa69fc63b0caa) (w 0x84c12345ab874e 0x23326a1c9011a83 0x2e6c5f648cd812e 0x351e0ea82489a8b)) (q (w 0x2c161958b050a11 0x28860f98a210f71 0x192a6a4c15d0cdd 0x34e43dc4d4b8ade) (w 0x288651087a49a9b 0x34e26a7c4af0c99 0x238a69cc7b9061a 0xbd40d0815d0126)))) (q (q (q (w 0x1f2c53c826f0542 0xb04186875d0fba 0x16a634685a884df 0x9ba53cc5a10b11) (w 0x9be186832b058e 0x11bc25789db0fb5 0x16641d685e29aa3 0x15d41a285b304c2)) (q (w 0x3544326864f0c42 0x21fc15f82c90e4a 0x12bc59d87da9aa3 0xd9c29f4d5388de) (w 0x150414f81fe9aab 0x165c346851f0d3a 0xb1c186865b0b3e 0x193c30485590582))) (q (q (w 0xb243928d530c9a 0x35443f1887f057e 0x8b43ae87dd0fbe 0x19c45e2429f8fc2) (w 0xa7c45685290b3e 0x1ee4186878f1a72 0x21fc3dc429f8fc2 0x1a3434e81fe8ce3)) (q (w 0xb04186875d0fba 0x9c43dc8671058e 0x8b414f878f0fca 0x15646aa850c83ff) (w 0x136c2f0825d07d6 0x167c2c287e30d46 0x9342ae868d0cfa 0x9bc56d865b0cba))))) (q (q (q (q (w 0x1d743ee87cb0fb6 0x9be3ef830d045a 0x1f8c4a782610bc5 0x9bc32d859f0b42) (w 0xb043008ac30c12 0x14ac43f82cb058e 0x16043dc830d0f1e 0x29242bb426f8bd2)) (q (w 0x196c382860907c6 0x298c2f2859f04c6 0x984613429f8ade 0x15dc304865b0b3e) (w 0xa7c1e9850d08de 0x15645cb850c853f 0x168415283e10cb6 0x1f6c186829f0fc6))) (q (q (w 0x182458b88b4853f 0xa7c257864d0c9e 0xafc44b82c90e4a 0x1e3c137853910fe) (w 0x7fe0ff87b9061a 0x9be186816105e5 0x28840ff87e504e2 0x7fe3d287b90f1e)) (q (w 0xa7e17982a10339 0x107a150c25b1759 0x253a152c6071586 0x204525455d9446) (w 0x1a360cf867185ea 0x912351c0810491 0xfb45154a21838a 0x1e3c68787249493)))) (q (q (q (w 0x2e5e089866e9497 0x1ee40ff826904dd 0xc4455a41ff8f4a 0x19ac4f68b48956b) (w 0xc8c3f44d398b7a 0x19a41dd8a189aa3 0x225c30f864d182a 0x9346a8832f057e)) (q (w 0x35463dc81ff0fd2 0x1402472c60911c9 0x225c1974d55834e 0x35660b0868c9aaf) (w 0x356e6a887a5060e 0x5340a780f30259 0x7fc69c87e89abb 0x65406d8b129abf))) (q (q (w 0x1fa4335821d0452 0xf9c65e4d6183fe 0xcac28584830612 0x225c304863d1206) (w 0x1f2c60a86670fce 0x1ee43c7875d0fba 0x91c040884a997b 0x32f4330887d1ac7)) (q (w 0x2d2427783630fb6 0x357c3f18d610992 0x1e946aa8d511ab6 0xbd20ffc1ff0fd2) (w 0x283c3dc41fb83f6 0x9343d281ff0e86 0x54c185868c941f 0x283c3d287b90e86)))))) (q (q (q (q (q (w 0xa40f141ff83fe 0x67417582a8941f 0x33dc3c782c91496 0x1e943dc81ff0e4a) (w 0x93419687b883ff 0x32f6215861c9497 0x43c089804d0cdd 0x584419884b05ee)) (q (w 0x1f2c19782c70cee 0x1f94138875d0fba 0x1ee4184824d0f1e 0x7cc6b14a4b9496) (w 0x1f94138816105ee 0x1e9452587a50f1e 0x8a40cb41ff83fe 0x314c5c380e701ba))) (q (q (w 0xa14334866b0bf2 0x292e2ba8c06850b 0x14726a8c1f305e9 0x35562578625183e) (w 0x19a26adc16505ed 0x13442854d5f8c3e 0x24408981a09ac3 0x29d40ac815d0cde)) (q (w 0x576195832d053e 0x5760ae82c10655 0x57214fc0950471 0x5763ae87dd0f96) (w 0x1ee418687770f1e 0x358e0ff87a50fd2 0x178c46a83bb0689 0x359615181a091ab)))) (q (q (q (w 0xb3e16781c7054d 0x19dc0acc1591a91 0x2e5e0878b969a93 0x174a6b3c4890a0d) (w 0x1ee232ac5f10caa 0x1ddc3d2878f02ba 0x32f42fa415d83fe 0x1bb42918cbd8be2)) (q (w 0xb0433b867d0d26 0x14a45d44d69858e 0x93c046826a9753 0xba411e8237002a) (w 0x734434c8690556 0x1f743e588689ad7 0x23942a848698eba 0x2182472c5290c02))) (q (q (w 0xe8402785ad04a6 0x23943f0858d0b12 0x1f2c13482e904d6 0x1d743ee867d0dc6) (w 0x2d2414243a18612 0xc1c29488e514ee 0x1e940ae830b0e86 0x358c44b87e70f72)) (q (w 0xbdc029886c850b 0xa143f081f70b1a 0x1a4c29283a10552 0x72c0e381c30cee) (w 0xc242f48869038a 0x1f9c44b8d6b0fbe 0x358c32887b902ba 0x1e943c781ff0eee))))) (q (q (q (q (w 0xa163e587dd0eba 0x34433c81f51ab5 0x56417b43a18bea 0x1a4c1d0852303ee) (w 0xb3c0e581c30cee 0x1f9413882a91732 0x1f743e58d6b050a 0x7fc3bb878f0eba)) (q (w 0x1ee43d2815d0612 0x1c92142c8970fce 0x19241298a191512 0x15042d785590fc6) (w 0x13cc15c851f0a56 0x187c60a8d5f09e2 0x130a1d0c1cd0a72 0x3442f9861d0862))) (q (q (w 0x7d417680150cf2 0x19f411b823b0dda 0xab416383270386 0xe843f282711732) (w 0x1d743ee87cb039a 0x1d0c18483070ca2 0x1f821d0c62f0616 0xae428f85291876)) (q (w 0x30546af859f09e2 0x35a22d6c7df0c3e 0x9c415383271722 0x5940b186788c3b) (w 0x32f429181f705ee 0x19dc33e86930dda 0x18740e581c70386 0xe842d687e504e2)))) (q (q (q (w 0x19443ae87dd0f96 0xc2c3a18309060e 0x1ee40ae82850c5e 0x7fc3bb878f0f4a) (w 0x183c2f8415d9ac6 0x58e36781c30a46 0x34620b2c24d0475 0x3ac14141c78122)) (q (w 0xa161b6856a83ff 0x19da1d0c5af0bc5 0x10f446a456b972e 0x357c27787428b5b) (w 0xaa230ec3070616 0x1b2424846e399ee 0x88c2cc44918d22 0x16fc4f14691842e))) (q (q (w 0x30e2364c5e30bca 0x21b6364886987e6 0x1ddc46ac0951095 0x261651d898491cb) (w 0x308a4f1c1011065 0x75c5c582b518c6 0x2e466318c249477 0xdc2611c5210be9)) (q (w 0x912612c5e313da 0x29cc3354c3995c6 0x30ee2978d4494e7 0x186a685c1c51a15) (w 0x186e31d863f085e 0x34662b883f90bc9 0xb7c2b984b10c9d 0x2b6c1268d588963))))))) (q (q (q (q (q (q (w 0x1ee43d287e9061a 0x1ddc46a87a49ab3 0x2045874d599ab2 0x146a6b1c84b1ab7) (w 0x15042ac82610b7a 0x7140eb87df0a42 0xcb4126868c8a37 0xe3c174891a9ad3)) (q (w 0x157c33e86ed197a 0x1f7c3f185210a82 0x358c0e281d70a36 0x18bc328875d0fba) (w 0x1e940ae87e10fca 0x239434687a48a37 0x5843dc832d049a 0x7cc65b455f8f4a))) (q (q (w 0x26542c580810e0a 0x16bc3f0838f1096 0x30aa346c59f0f4a 0x1f7a46bc55b11ae) (w 0x1a343f188d71a52 0x18240b087e702ba 0x13bc335859f1912 0x1ee43d2830b0e86)) (q (w 0x157c1838d590a02 0x1a361c789168abf 0x157e3d2855f11c9 0x1e940b08d690f71) (w 0x19ac2db851a91af 0xc2430e874309de 0x1e9446b83070616 0x157c2808d590f72)))) (q (q (q (w 0x146c4ce87768a37 0x1d4a28dc7a502c2 0xcaa2afc74f0c16 0x2acc13c461d8596) (w 0x235e267882084f3 0x52a472c3e30a19 0x112c28049178046 0x30ae12889029567)) (q (w 0x213e196884f0471 0x70a644c08713cd 0x71411a4d59953e 0xc0c15d81f3046b) (w 0x68418381510202 0x2e426b1c32d033e 0x83c5af4d6983aa 0x35ae10d819696bf))) (q (q (w 0x8f26b6cb0b0551 0x35c60e28d6f83e6 0x2aba6b9c1511339 0x8741814d758cf2) (w 0x17ca6bcc2271aef 0x22744b94d7b881e 0x35f63fb87bb0e8a 0x116a342c0050d09)) (q (w 0x5a6bfc331066a 0x2040e282330492 0x34c13c4233849a 0x16846334d81836e) (w 0x95c1974c6787da 0x35ac1814d83858e 0x1ab6356831a9ad7 0xec26c2c4cf0cb9))))) (q (q (q (q (w 0x16e42cc4d878a52 0x362e01f80c09b13 0x19da6c6ca2d0c99 0x300400b4d8f8582) (w 0x17ec2fe8bc49b23 0x89c10f8c269b27 0x365e637850a9b2b 0x3622436c26510d9)) (q (w 0x4044e94d998416 0x36762c285f09b37 0x367e1f183e10e1d 0x13ea6d0c40f15f1) (w 0x8f42a2838903e6 0x13ee0e6834f1a0a 0x193a6d1c095002d 0xb2c15449dd93ba))) (q (q (w 0xc026d3c1171b4b 0x28aa6d4c18902fa 0xe0425a4dab87c6 0x36b6326864b087a) (w 0x80c6d7c25f048d 0x31766648c5c9b63 0x1c726d9c0950479 0x1c82512c8ef144a)) (q (w 0x2f0a477c8ef125e 0x4245d7492f8416 0x5f46af82869b6b 0x19aa6dbc32102ce) (w 0x113c2614db9843a 0x229618f88a4889f 0x2d241a285bb0cd5 0x193432786250aea)))) (q (q (q (w 0x2345cb889e9b77 0x131450e8427073a 0x142c284836b0986 0x2360aa84d1033a) (w 0x109c1ce809118d1 0x130c2628a1d082a 0x1344285850906d6 0x19cc343409182aa)) (q (w 0xafc46f4c698232 0x36fe1288d631b7b 0x16bc3864dc1810e 0x2a7c5574dc38e1e) (w 0x2343a84dc5822a 0x328618f8ca09b8f 0x113e284844f0339 0x14240ce84bb08ad))) (q (q (w 0x6946e087069b93 0xc5c5824dcb802e 0x2d8e10e8b629b9b 0x35da28bc31f0a2d) (w 0xc7c64d4d77863e 0x18f448885089b9f 0x194e2ac86529223 0x2f824fcc25313f1)) (q (w 0x35de180827d1aee 0x133c54d4dd1863e 0x375604a83ce9ba7 0x1d346ebc8bd0f85) (w 0x93451a8dd99036 0x2e3c436857b18ba 0x193414385f90c42 0x376e1c7899a98bb)))))) (q (q (q (q (q (w 0x377600b88230471 0x11b26efc4cf0e29 0x17ec6888a87950e 0xf4c1ff83430c56) (w 0x2546ee85750bc6 0x1404251801703e6 0x140425188850c9a 0xc0410b8209043a)) (q (w 0x6bc5e5831d0606 0x377604a8a1c9a23 0x378e51a8de18e9a 0x1cfa6f2c4471521) (w 0x37a604a8de7943a 0x48408e846b18b9 0x2e405980af0296 0x5c6f182650bc6))) (q (q (w 0x128c3268de5110a 0x37743a240b3834a 0x140446d80b30173 0x2a9c6bc81a5002e) (w 0x142a059cbcb1a22 0xed41ff411d9b3e 0x65c08e89ed0bc6 0x35e418182170436)) (q (w 0x35aa62ec31d1796 0x1324688c19f02a2 0x5c04a831d18ba 0x1eec46f870698bb) (w 0x4e415f801718ba 0x1d0a62ec1af0166 0x378e3dc87e912e6 0x37ae3a683171035)))) (q (q (q (w 0x3046f6c05f02d5 0x178c10e8229169e 0xc1c12683d31bd6 0xcac42a832f0a16) (w 0x1cfc046878a9bdf 0x37c63de875b0f6e 0x93420b4def9bde 0x2154197850b1bd6)) (q (w 0x5543a64df38656 0x37bc6bc8df29beb 0x5c46d8de9002e 0x1fdc68d87ba9bdf) (w 0x50462e81a51bde 0x178a059c0b3057e 0x2bce28583d315e6 0x31763e48dab0e01))) (q (q (w 0x94446f8d650475 0x1eec3c887071a37 0x37de35d8aae9bdf 0xcac4818483062a) (w 0x1c2438982cb13b6 0xf6c1ea87030df2 0x1bf26fcc50b07c6 0x1c526fccdf91b56)) (q (w 0x37e4410879f1856 0x2084481879e9bf3 0x37e46ef8251099e 0x317604a8def18ba) (w 0x371a6f7c0951a35 0x371e3eb88010ed6 0x1d043a387371bed 0xc54241848907aa))))) (q (q (q (q (w 0x2c144ed8a2b062e 0x1e726e3cdc71206 0x371e6e3873b1b9a 0x2546e38a1d0ea5) (w 0x6946be88db1be2 0x2ce00b80b318ba 0x9340e6897f0e15 0xc0c0f98239047a)) (q (w 0x142c1e9819f02a2 0x2fa437e4c5d9a36 0x5c62e811c9afb 0x317600b80951afa) (w 0x31746e3cbe90e01 0xc846dc830298bb 0x36e46db8ca09b73 0xc8462e84c90cd6))) (q (q (w 0x34e262ec0b3035e 0x1c4c165832f049a 0x371c1908d7d1a36 0x5c04a8017023a) (w 0x244428283cc9afb 0xb2c42a8dc3071e 0x13243358d1b0e26 0xb6416a86ac9223)) (q (w 0x36de12888df065a 0x1e4c3ab86fd0f3a 0xf32488c6511222 0xf8c0cf8db9897a) (w 0xc846be89110e02 0xb9c0d7809502e6 0x24460598c5d002e 0x1eec00b8def0e0d)))) (q (q (q (w 0x67a488c9110f22 0x2541968a3502ea 0x2d8c650417584a6 0x228c51a84c90cd6) (w 0x2d8e2518855057e 0xfce2f183f309ed 0x1b542de82650c4a 0x2d8c6f44c5d9b9e)) (q (w 0x140418f8c5d1bc2 0x232c0cf4b63834a 0x6945b180b898bb 0x138426e86bc96c7) (w 0xb2c0ba87509afb 0x287439d417590aa 0x5d604a81751b87 0x16f46e7844307e5))) (q (q (w 0x303c23643f38daa 0xcbc12683f29b9b 0xfca6f7c7510596 0x2a6c3e843f384ca) (w 0x6cc11e4df7866a 0x37746f74df9836a 0x5d46f08dc3002e 0x19f20bac017012a)) (q (w 0x5d46f84def8626 0x28743a84175802e 0x370a6fec0951bf7 0x37c404a8dfd0c3a) (w 0x5d600b8175060e 0x24440d28b630172 0x782059c0170166 0x128c5bb80f9122e))))))))) (q (q (q (q (q (q (q (q (w 0x2e616f81230576 0x24463dc8dc10e09 0x6bc32680b91995 0x2acc4888c970946) (w 0x244600b80b305be 0x21c42a58dbb0af5 0x2e4190842108da 0x22140d7827d0576)) (q (w 0x140464b84a30246 0x2cc16f88d31222 0x152c210846c90e3 0xe40f08b771223) (w 0x193415d8de50296 0x128c091888504fa 0x21c40d28501192e 0x21c605982df11a6))) (q (q (w 0x358a48bcb5d0575 0x254559c32f057e 0x358e5e882ba96c7 0x36ee13e852917cd) (w 0x25426e0cdbf0e25 0x2bca6b8c8531ae2 0x2c141838d711826 0x93449482510e2a)) (q (w 0x5c04a812316c6 0x2bcc6df8dde95e7 0x2546e08017012a 0x36fc3834af3802e) (w 0x2bce00b809515e6 0x18ea5b1c1231ae1 0x19f42ac82d50c1e 0xf4c1ea86bd0bca)))) (q (q (q (w 0x142428584830912 0x1c0c37c87090e22 0x2acc1268251049e 0x5c04a8b63023a) (w 0x3e40188b1e9567 0x243c314846d0682 0x48c64b82bb0d62 0xcbc2de8928963f)) (q (w 0x19ac3348b1f057e 0x2545b18ab30992 0x37046e580170642 0x6bc43880b315e6) (w 0x2ace00b8501012a 0x19a465086b1150d 0x1434264846f0cd6 0x28ac3e4888b0a16))) (q (q (w 0x2acc3dd870107c6 0x5c17381af012a 0x2cc280812310e2 0x2a1e18384d48d63) (w 0x2ace13e8b63192e 0x1af46f982d91a5d 0x120c24483d50b3e 0x157c4ed8a2b0cb2)) (q (w 0xc5c3a087470e6e 0x24440f455f960a 0x1f64401876d0ea6 0xc5c47b40918abe) (w 0x2443f987f70e8a 0x236c04a8dfb1566 0x157e6fe80168123 0x19ec0f9801b0479))))) (q (q (q (q (w 0x544066815f0606 0x12241ea819f0d7a 0x142428581a10906 0x2543a087470e6e) (w 0x2ace18f8095143a 0x1af433d801d07a1 0x2714066815f097a 0x1d1c39b81a1033e)) (q (w 0x134426684cb0e82 0x3174559c0951566 0x24400b80950abe 0x2cc2808871002e) (w 0x6946f486b1034a 0x113a059c0170d62 0x54c0cf455f82c2 0x68408089168d63))) (q (q (w 0x2bce6358c2690e3 0x21c258fc3231935 0x8c44254b63857e 0x5841868adb05ea) (w 0x67c0ac8a748463 0x67c17682389827 0x14dc299863885db 0x21c66de887098bb)) (q (w 0x1e2409182df122d 0x36da48bc2511a36 0xf8c48b87b31456 0x2543ac87a90dfe) (w 0xaea635c1af02e6 0x8ec19781c5057e 0x5c46a8c6a9937 0x1e9a635c5010166)))) (q (q (q (w 0x5c6358d1b91aa 0x377439e4c6b8166 0x5c6dbc8d51ae3 0x31ac0d280b31b7b) (w 0xafc0b78c9698d7 0x370646a87a09b7f 0x2ce059801718d6 0x1aca635c56f0c9d)) (q (w 0xe9455b4dcb82b6 0x9941d043a58cb2 0x37ce1058b689be3 0xe742624dfb9752) (w 0x67a6fec4cd0a16 0xc545578dff953e 0x38062678b051206 0xc0a701ccbb0019))) (q (q (w 0x1e40ca4e058412 0x1c004816a9c0f 0xcac42a8dea9c13 0x35e410585969bd7) (w 0x5142208a909c17 0x85c05e4441829a 0x331c65a80791c1b 0x86c0c74e0f8072)) (q (w 0x3812708c31d0606 0x7cc14f4e05863a 0xc045b088669c27 0x383c702800c9c2b) (w 0x8c2204e0f91a6 0x110608f8a8b0576 0x385e003800902e1 0x1e2270cc2651055)))))) (q (q (q (q (q (w 0x28646184e1b82c2 0x3cc06d84f31692 0x381a70ec0790646 0x39c42d4e078646) (w 0x21c6043887090b7 0x2e7a70fc0f90321 0x204a5cfc32309e6 0x2d8c19748f191e2)) (q (w 0x4440ce4b63812a 0x34e06981c69c43 0x213e0cf8151109d 0x389600b8e23812a) (w 0x94c3fe87d31ae9 0x1fe43e78d749c4f 0x14dc41381c89c53 0x167c2ac86591c52))) (q (q (w 0x389c2f185e512fe 0x7cc11e81b30036 0x5440af815b0606 0xf4c1838315033e) (w 0x9340d08a2b130a 0x2fca4c2c095099e 0x206c6fa887d1c3a 0x35e42f14bf39046)) (q (w 0x36e66dc850a9c3b 0x5441268e1d17e5 0x54408083030602 0xc7c18e875297e7) (w 0x28746dc83d317e6 0x94c04a81a1033e 0x2cc7128985002e 0x1c1af4985802e)))) (q (q (q (w 0x7825f9c39708da 0x8c13e84471222 0x2214326814d0292 0xb7c15d82b711a6) (w 0x2cc25189850246 0x44c6ff49118a02 0xf4c70e4985975e 0x67c6dc81511bff)) (q (w 0x94c40c824d1c3b 0x244400b80951c46 0xfce69c83f29223 0x94c7138a6b1035) (w 0x259c19a8e009c4f 0x14dc14c89690d5a 0x25431f863b0906 0x1b4c3e98b969c03))) (q (q (w 0x38042ac85690bca 0x7cc11e8df9039a 0x57c6dc830307a6 0x28740cf89c502a2) (w 0xb9c5d7810f0226 0x18ea2b4c307012a 0xc9c2b446d38ca6 0x38941268253049e)) (q (w 0xc0a2b4c911002e 0x54454f801b1ade 0x35be557819f0342 0x38061838095062a) (w 0x1b4e0cf86d31b71 0x5cc3568e298532 0xb9c700879f02ea 0x93c12680950c5e))))) (q (q (q (q (w 0x1e343ab8793064e 0x15a437e82530f32 0x5c4888e2504a2 0x80447a83548ad3) (w 0x2a7c33d869f0d86 0x3806198815b02be 0x2c12343c6870231 0xb546b74e2b899e)) (q (w 0x5d4190832b012a 0x1e4c3178e2b0f3e 0x1e3419682510dfa 0x24442b4861d0eae) (w 0x38747134175802e 0xc0c0f9823d0036 0x67c0a8815f02b6 0x19441268095175e))) (q (q (w 0x5c04a8307109e 0x35dc3ec80048ad3 0x8f400d81190d12 0x57c0ad830303e6) (w 0x4bc5d7819f02a2 0x15a408cc29d012a 0x5c183844b0c5e 0x15a470e87668ad3)) (q (w 0x254427824d04a6 0x37e408c4569802e 0x5c317844b012a 0x1c5208cc5691c56) (w 0x2aca048c0911c1e 0x67c0a880910642 0x18bc1958d01057e 0x15a408c8e2b012a)))) (q (q (q (w 0x2444059801702ea 0x44c60940918a02 0xc2404a8baf05da 0x8c5d0846c8233) (w 0x193415d814d18a6 0x5d616f8885192e 0x1eb45848df10f69 0x142421784271536)) (q (w 0x1ebc44f86dd0996 0xf541ed86ff172e 0x245c0af83d307c2 0x1d643d187a90f12) (w 0x2ebc46a819f1b72 0xc2c37b42ed812a 0x140404882ec8ad3 0x4643ce42ed802e))) (q (q (w 0x1ecc3eb88010ed6 0x46600b809105da 0x57c1608b9714e9 0x1d643d187a90f12) (w 0xcb419588d5033e 0x464176c095175e 0x305208cc0170122 0x5d2344c5b70646)) (q (w 0x1eca0bac1230946 0x2cc08c817511aa 0x4660488501002e 0x94c5578e290f5d) (w 0xb2c4818985049a 0x1d643d187a90f12 0x5c17688d5012a 0x1ab41ea861485db))))))) (q (q (q (q (q (q (w 0xa646dc89c5155e 0x1e8c3ac87710da6 0x93c12680950f52 0x5c12987af064e) (w 0xbb46b8817316c6 0x24408c88d5002e 0xe3c1004615802e 0x74369c23d07a2)) (q (w 0x29d433781c50d36 0xb540af815b0576 0xcac5d78771057e 0x2543d487a30eb2) (w 0xbb4091832d002e 0x5846df832a8ee3 0x46417686150ee2 0x240a048c5010122))) (q (q (w 0x944438411984a6 0x185654f8e2085db 0xa9214ac2950cb5 0x923b8c2b70236) (w 0x67c54f81c30582 0x93c04a8baf0226 0x1d7c3f587f71c4a 0x2443c880170f9a)) (q (w 0x213e71187a6804b 0x28743a2888f07e5 0x93432887a7012a 0x94438382530fe2) (w 0x1e9c00b8025109e 0x2d8c00b40258122 0x19346658c96909f 0x2e625182df0172)))) (q (q (q (w 0x10a2427c84f0049 0x221405c82bb0882 0x1b4a220c12305be 0x2a7c34d801d0036) (w 0x29ac0af8aaf14ea 0x1d7c3f58baf033e 0x1fd43fb80950f9a 0x213c12987f10882)) (q (w 0x9428080b3002e 0xfca012c0910f4e 0x1fc43838025063e 0x213c126825304a2) (w 0x9604887a7002e 0x16dc048c3970b31 0x921f9cb9f0416 0x359a012c01711aa))) (q (q (w 0x7a4261444187b6 0x379464b41e9898a 0xb7c05c864d0292 0x203205cc1230946) (w 0xd3c2a2469b899e 0x213e02686788da7 0x522438c34f0f55 0x17d2254c4a901f2)) (q (w 0x210a447c271081e 0x24463b387fd0fa6 0x165a48bc4cf1029 0x7fc30049858432) (w 0xebc33541ff8bfe 0xc1c3604ab38b2a 0x332442383710b32 0x1b064e886250c9e))))) (q (q (q (q (w 0xbfa4e8c9851565 0x7cc2cf8ab396ae 0x147c297858d0b0e 0x2d5e18f845e9613) (w 0x29925b1c2270b2d 0x222c39f49d193a2 0x194426484d10cd2 0x1a444b68b829743)) (q (w 0xafc5cc81c51c32 0x309c2b782710d82 0x37ea360c5af14c6 0x7dc6d94b99863e) (w 0x16f42f14c13839a 0x9343e183d318a7 0xe3c67e8bd3079a 0x10ac6c24ccb812a))) (q (q (w 0x19bc181889f060e 0x7e406a815107aa 0xf341b2835303e6 0xf4411e89671336) (w 0x332c3e48095071e 0x1d6c3de8c130f42 0x1f043b981cd0f6e 0x25427d41f98f7e)) (q (w 0x1f0a1b2c7bf0f16 0x241c1c4842b97a6 0x128c45944fb8b3a 0x304c60488be9827) (w 0x147c29685410ab2 0x380245fc7bf09f6 0xf444c083db06a6 0x3026267899b079a)))) (q (q (q (w 0xf0c28386310c31 0x15042a285e906d2 0x166428f852d0b3e 0x30241c4838b0b3a) (w 0x7cc45f87c9099e 0x25467e823d049a 0x1d6c3de83650f72 0x1efc0e687bb0f6e)) (q (w 0x1eec0fc85810f16 0x7e6012878b0ee6 0xf8c2f182650e01 0x594062436587a6) (w 0x155c5cd8023038a 0xf4c1f18701171e 0x1dcc1e883cd068e 0x1eec059838f02cb))) (q (q (w 0x943b9809503f2 0x18c62cf8a628787 0x161c3e1859f06c9 0x22fe1c78bd3079a) (w 0xf0c28f80950f76 0xf0e01287730f82 0x1f0c0b28b73134d 0x128c2e589570ab2)) (q (w 0x7e43dd80b30a02 0x943b980950786 0x2e6436087a08b97 0x2db43d046c18f16) (w 0x166443e820b0c12 0x1b043e18bd30712 0x1b063c587bb0b6e 0xc1c1388df30f41)))))) (q (q (q (q (q (w 0x1f1449b8d850be2 0x380249bc4a30f16 0x8f40e581e902c2 0xd9c2cf859903e6) (w 0x28e44d383cf0712 0x15bc3e183e117a6 0x1f2426789370ab2 0x1ef4280844b0d82)) (q (w 0x2542c087bb0eb6 0x14a43e2851f0ee6 0x1e2c1e181f90b96 0xe2436b41cb804a) (w 0xc1c333416582ca 0x5842f889150c12 0x23439f45cb84e2 0x1ef42e58be11116))) (q (q (w 0x1f143dd87b70eb6 0x15aa046c5af0ca2 0xb3c2f881a30c1e 0x2e82167c27102c2) (w 0x1224220836912f2 0x44c33d86c306aa 0x112c1678bcf021e 0x1d6c3de83910a02)) (q (w 0x1dcc04a87bb0f6e 0x1f0c1f08bd3079e 0x25429c87bb011a 0x2363e287c70ee6) (w 0x5440d1811303d1 0x361422083070602 0x9c43d0860b099e 0x1f2430585f104d2)))) (q (q (q (w 0x147c29487c5011a 0x1eec3ad87bd02ca 0x1f1c3b980950f16 0x5964f083b0811b) (w 0x9405981cb0119 0x2f4a046c3c303f2 0x2543b941cb871e 0xb3e20586b283f3)) (q (w 0x1dcc2908095117d 0x1a3442987a086ab 0xd942cf8227043a 0xe3c1e68bd30f86) (w 0xd543e281f90ee6 0x2343df87c10f76 0x7dc5004355804a 0xf0e13e87a106d3))) (q (q (w 0xf842ca85b30f85 0x102e68283cf0712 0x943b987bb069e 0x5d45fe80b88ad7) (w 0x2cc0fc856b0f72 0x941aa87bf011a 0x102c3b941f98a5a 0x1efc3b98095069e)) (q (w 0x182c4d1440b8a5a 0x165c3e4859f0ad7 0x28043d044fb89f6 0x71415e82690416) (w 0x25427d81f3047a 0x1f1c20587b90246 0x1eec3e2852d03f2 0x941aa8773011a))))) (q (q (q (q (w 0xf8427e87c283f3 0x2fd45d5870107a6 0x2543dd87bf0ee6 0x102e012877306aa) (w 0xc122e5c8d50ee5 0x82c4a6831d1c12 0x172c3d0827d08be 0x7e420587b90246)) (q (w 0x7e61aa8025011a 0x5244698b9f01fd 0x128c0918175068a 0x140425882df16ee) (w 0xd5604681f90166 0xd5428080b902e9 0x344a059c08d0166 0x134439f40b9849a))) (q (q (w 0xd560808bce82eb 0x102e2de86e90da9 0xf843e185bd06c9 0x1a36268898a8b97) (w 0x1eec04a85cb1819 0x1b0601287730f82 0x182c32c8d9d0479 0x7141e187c70f8a)) (q (w 0x48c64b82bb04d2 0xd1c2378b788787 0x1f141e8896512ce 0x9a41b448bf8f8e) (w 0xda664c8be70f42 0x93417f82270bc1 0x10ac11e823b03e6 0x9f44a881c50a92)))) (q (q (q (w 0x22fc1b489810f42 0xe3c26783c3057e 0x1eec2808123012a 0x1dcc05981f9011a) (w 0x943e086c10f92 0x57c1c984c686d3 0x2c443c385988727 0x20f424b84a10b6a)) (q (w 0x101c305846d0f92 0x147c2a685f50be2 0x71411e81f309f6 0x48c64b82bb04d2) (w 0x1e821e1c7c50f8e 0x282a215cbdf1096 0x167c55b85990b92 0x18ec32c83890716))) (q (q (w 0x182c45f84410906 0x10ac3e484cf12ca 0x48c04a83c3057e 0x1edc3de87c50a02) (w 0x7e404687730f76 0xda42c080b30f8e 0x9fc00643c3804a 0x14a42db89d08857)) (q (w 0x28f41c4899a892f 0x16d60f982f689f7 0x1e84134816109f6 0x125c3e48dbb17ce) (w 0x2343dd83c30a52 0x941b480b303f2 0x2360e68c6c804b 0x1eca059c38f15dd)))))))) (q (q (q (q (q (q (q (w 0x7e63d587af195e 0x5221b4c02d028d 0x1ed21e1c46908ba 0x46c00644979096) (w 0x372227dc2b71516 0x1eba2e4c47b0212 0x12343d946c191aa 0x1c4c24686f4917f)) (q (w 0x234e284850b07c6 0x13244618c0d0f81 0x379c04a85cb0a16 0x123441045cb812a) (w 0x22fc38f49378e6a 0x255e6da8734917f 0x25e640a84fd1035 0x143428484cf18dd))) (q (q (w 0x234c26789369347 0x1cd423d87e891a7 0x234e46989a293a3 0x20c24d1cddd0ea5) (w 0x140c284850b07c2 0xe3c51f87c09063 0x133c3e449e18712 0x1dee3bd8d789403)) (q (w 0x142c51a87c306ca 0x37042e58a01012a 0x65422280fc86cb 0x28d43e145cb831e) (w 0x282e01389509403 0x13d251cc1610f69 0x1e8c3424aef876a 0x2ad43a846858eb2)))) (q (q (q (w 0x205255ac7b31042 0x1af20fbc7b503ee 0x2c461f383e9090a 0x78212ac2551759) (w 0x31e46324b6d8062 0x32945d14b7393fa 0x1d0a5bbc817101e 0x53223dc71708f6)) (q (w 0xdfc0224b998086 0x347a5d0c0bd0186 0x8b44114ba3803e 0x2fd60b48e049047) (w 0xfca41ac0e31069 0x6d45b743f397ea 0x2ade29a8ab696df 0x292a2d4c5350b51))) (q (q (w 0x14d42d54a4b8682 0x9ae0db826a8b57 0x2daa584c5811611 0xc8c69c437b86f6) (w 0x10161a0840496d7 0x2dde40c8b77100d 0x20643f18ca51289 0xd1c1c349458e5e)) (q (w 0x304e2d087ee9813 0x2eaa3d2cc490f49 0x35fc3e54c4987ca 0x31e60ab874898cb) (w 0x320a652c27b0019 0x144a04ccb83ae 0x347e1038246800b 0x257a1d1cb250745))))) (q (q (q (q (w 0x184c13a4d3998c6 0x359e4ad8a308c27 0x15126b7c0770781 0x55c61b493d927a) (w 0x35de13d8cdc9ae3 0x350266ec27f19b9 0x86c5d04d41812e 0x1c40d64d7f848e)) (q (w 0x3026cec0c50182 0x24b20c3c0c5030e 0xf846054dbb899e 0x82418f83029b7f) (w 0x37e665283009b93 0x28d26fdc58f0485 0x34cc30d4e0189a2 0x34ce20c86028c37))) (q (q (w 0x1f020c7c1a5031d 0x20439c4e059526 0x70c00a884e9c1f 0xa5614a832a909f) (w 0xcac17981011089 0xc2413b4845833a 0x38662cf858a84ef 0x32da70ec1af028d)) (q (w 0x103c6114cb7812e 0x1f1462387c09847 0x2b041a24c478f7e 0x18d4557832e9583) (w 0x142c1ce83a50d76 0x120c2678a6b12ce 0x16cc5c0439d8912 0x27de4fb8df892cf)))) (q (q (q (w 0x52a4d7c0eb135d 0x31f21bac37506f2 0x14844c74c7d81ce 0x38964ad84f49c47) (w 0x3162167c413059d 0x2a440a3441384d2 0x389e101824a98b3 0x34ca714c3170e79)) (q (w 0x10743034d338c46 0xaea716c27f1c57 0x1041c34e2f85ca 0x38c61bb835e8083) (w 0x1e62719c3171259 0x27ea71ac6fd0542 0x38cc3f44e378ade 0x38ce3a187e10fc6))) (q (q (w 0x1812336c9d50cd9 0x51a302c4370886 0xcdc5634e3981fe 0x38ee477878a958f) (w 0x1f0271ecc371029 0x38fe3d0873f1ae2 0x1e2a720cc710bc5 0x390e04a87bf19fa)) (q (w 0x1f043e485a115a5 0x26ea569c7c30e7e 0x1c7c37f8e45820e 0x1eea723c1a70352) (w 0x289e3e38721144e 0x33f2724c40515dd 0x1e5c4028e4b812a 0x393e67487ee9c9b)))))) (q (q (q (q (q (w 0x55c0b7c16f15cd 0xc340b0816e9ca3 0xd0427a416f8992 0x101c5044e53867e) (w 0x371e6e387ba9cab 0x2a6429483bb1c49 0xf6c53687809c4b 0x276c285842f07aa)) (q (w 0xf144c047819b0a 0x1324515884b1caf 0x5be0b784ff0f76 0x2a7272cca030655) (w 0x147c6b34a9d876a 0x23cc56b8aee9acf 0x396e1dd893895df 0x1a4454e4e5d876a))) (q (q (w 0x38c4d84e5f875e 0x395c24b49b18012 0x1fdc26482e70a16 0x39420b7c16f09fe) (w 0x38c37943118622 0x394616f8c968de7 0x395e1da83bd1695 0x398632485470bfd)) (q (w 0x1fc2731ca350fed 0x33a44074c139826 0x399e1c7897a9ccb 0x20542958b3d1461) (w 0x204c4e5872c967b 0x1d124e5ca9b0fde 0x212a6b8c7ef1ae2 0xf16262850b078a)))) (q (q (q (w 0x39a626481611c9e 0x39a2735c2630491 0x34343334e6989fe 0xaf42fc8d2910fa) (w 0x9409181d71996 0x98c4f64d0d89fe 0x2bb61658aec9cdb 0x186a737c5af13d9)) (q (w 0x93473787f1105a 0x1944195832f0612 0x186e3fa875f0fd6 0x14a41dd8a6f09ed) (w 0xa4c5764e719532 0xbcc06781770656 0x13243a2830b033a 0x25ba149c7eb0bd2))) (q (q (w 0x132454c86611caa 0xb6c634430b82de 0x3441c880930596 0x28244c0884b0c36) (w 0xa4c5a4830b033a 0x1d7c3fa87bb02c2 0x132422584ff0f9a 0xa4e734816f0bd2)) (q (w 0xf12185c33f0ea9 0x23421e2c4c902c2 0x282230dc5af04c6 0x1986419810116f2) (w 0x1eea149c3c50525 0x2a5c3a243c5865e 0x22224b7c7bb0eab 0x9254cc4690de6))))) (q (q (q (q (w 0xb8410f887d048a 0x151c2368437039e 0x151e27f81ff0a92 0x472576ce6108d9) (w 0x13dc0e7821f1cae 0xb7c0d68aed086e 0x13242b7896f0a8e 0x2a6415f861f0c92)) (q (w 0x151e27f82e71146 0x13dc0e7821f1539 0x151c295894914de 0x151e27f861f0616) (w 0x393c1b288551cc9 0x21f44eb8245002e 0x18040ff82af0646 0x2d242ba85730a56))) (q (q (w 0xafc17384c90a8e 0xa4c30f86491146 0x2fca2a3c4ff02de 0x305446e83af1246) (w 0xc2c73889490b5e 0x1982491c4ff0c3e 0x151c4918b4906ee 0x187c45186491532)) (q (w 0x5bc17384c90526 0x126624c88908a8f 0x151c24c8a2d1ae1 0x397224cc4c902de) (w 0x1f0a330c30b1ce2 0x2894197485990b2 0x197c2798660945b 0x5bc5a484988cbf)))) (q (q (q (w 0x12662a38293093e 0x55c1838d510b31 0x11bc284849b0e8a 0x73c27b83bb075e) (w 0x5bc24c861f087a 0x151c149849b0992 0x151c149849f1692 0x18b44cf416f82de)) (q (w 0x1f044c5873e8527 0x151e512832a8933 0x1f243e1892d0f81 0x2de64c588149533) (w 0x2a0454d860913fd 0x399c3d749ff871e 0x13e25f9c7ad0f6a 0x2de43a944f989fe))) (q (q (w 0x31a60aa859a96f3 0x35c639987510f3a 0x203a727ca9b0f59 0x25447a4e5595aa) (w 0x1bfc5f487a69caf 0x10f447984b69cc3 0x80c18144b79ca6 0x5f60be81891ccb)) (q (w 0x1e9c0c4c38f14a1 0x26e2734c7ad0dfe 0x56c61b49b996be 0x120c24483d50d8a) (w 0x39ce4ed850b1536 0x1ecc5778a9d13e5 0x294437f82631ce6 0x1ea42f484c90896))))))) (q (q (q (q (q (q (w 0xe3c27f87a70f6a 0x373273ac16f0f5a 0x2a6c4dd84070202 0x1fbc383838f0112) (w 0x1c4c3848e729b9b 0x30da6d5cdab0e1a 0x95c08986171ab2 0x240c4dd846f0c7a)) (q (w 0x1c1c3c8889d1b9a 0x1fac3e6875f0fde 0x112c6e38dab0fea 0x13fc2f484c904af) (w 0xb7409182e48c2f 0x356613e81d7057a 0x356430b8d970fed 0x23cc73a84ff0992))) (q (q (w 0x1e0230bc4ff1c92 0x7645644781960a 0x223418e89b89593 0x39d430b82631592) (w 0x30cc551461789f2 0x356612b8d969867 0x13242258e730f65 0x1ed43d687a90bd2)) (q (w 0x5bc27c8c330f4e 0x23cc4148aee9b2f 0x30ce27c8c331b2e 0x35d26cbc867154d) (w 0x354089815f14da 0x240c54d8baf033e 0x1eec3fa8791012a 0x1fac3e6875f0fde)))) (q (q (q (w 0xf442038a289aeb 0x1b12514c38f1536 0x204c1ce8dab8906 0x56c51487650ff6) (w 0xdac1ea8101033e 0x142c5d78df708de 0x2542f4844b0a12 0x5c6ba85c5073b)) (q (w 0x35d6264861709fe 0x13fc6ba8025144d 0xf543624a278c2e 0x2ebc21380d10912) (w 0x208454d85090a16 0x289c40188150fee 0x13fc2f484c90896 0x254230bc617002e))) (q (q (w 0x34ea513c1db024e 0x35d642985eb00ca 0x13e430b8a27063a 0xed425b46179866) (w 0x2bbc21e84a309ea 0x393a25bc4ff0c2e 0x2a6c3f746178992 0xed47298e5a95df)) (q (w 0x14ac4ad84ff09ea 0x98454e4c33896e 0x14ac4ad84ff09ea 0xc5453a4dc7896e) (w 0x39841328a9c9b9b 0x5bc26484ff09ea 0x392625b852b12b6 0x1cb430c8485156d))))) (q (q (q (q (w 0x2a6c1b588150ff6 0x2ade284850b1bee 0x392e3f68e4b0f21 0x26c413281b10b95) (w 0xc1c61b860702a2 0x2adc196846f080e 0x14ac2e285e90a12 0x9347258e4d049a)) (q (w 0x942f1824d1c86 0xe6c729862f0992 0x13d41de83bb076a 0x256c27c8c3309fe) (w 0x371c00b84b70a56 0xbbe23082ee956f 0x267c3be86431319 0x13fc27a83b5156e))) (q (q (w 0x256c6198dc71c92 0x1c1a230c4b70a56 0x12de3c887271c8a 0xf8c0808a290e19) (w 0x14242858baf08de 0x359c73344b7896e 0x1ed43d78a9b080e 0x384a514c4c90f5a)) (q (w 0x15fc6624ab79046 0x34ec4dc4c3383b2 0xc7461989b996be 0x35643fb4a299452) (w 0x2904518425784ae 0x1fc2514ca2912b6 0x29063fb87ef13fe 0x1f243e089ff0f85)))) (q (q (q (w 0x3316411829e9867 0x30cc51a839d1035 0x25421cec0171482 0x13241ce4a4188d2) (w 0x118427f8e531452 0x203a514c16f09f2 0x142c54d8d5987c2 0x1b443bc89309acf)) (q (w 0xf8418a897b0a4a 0x1ebc3d3838f125a 0x1eb43d487b50f42 0x1fc2496c5390eb2) (w 0x25ee3fb87ef1cce 0x80c0a88bbb0495 0xc744dc81d91cca 0x13242f484ff125a))) (q (q (w 0xd6c0ec8556925b 0x11840b7892c9b8f 0x14244bd492d89f2 0x384e237851f12f7) (w 0xf441e7838f1ab1 0x29ee2648a7a9ab3 0x2bb2609cc130fed 0x4a42fe85f91c26)) (q (w 0x35d44468b470602 0xef405f8ab695db 0x13d46d482ff076a 0xb8432684430bf2) (w 0xd6c2368021004e 0x5bc28f8bf3144e 0x339255bc025002e 0x289c0128ab70bee)))))) (q (w 0x2ade0b7851f17e6 0x2bb455b846f12f5 0x24b428f8bf3004a 0x118427c8a2909fe) (w 0x2fcc18e84c902de 0x5bc23084f90a3e 0x12f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(11,1425454),(18,15033811097),(27,79792682979110599140712462),(32,574469467897426504578755592326),(45,66497229585940075653529739),(70,4243233079294842822703),(72,1062978718367301770),(78,11678122127),(79,1099011912359174291),(89,7584178193),(92,11878653990),(105,122406174435908355400884239),(109,8117414157133615882380),(133,9335174029561080512725),(140,544997681681326127),(142,131951059804252),(172,14351864159359312551942),(174,117660227911766),(177,8194393096125310396387571234308130),(178,73450914529229594131062918),(182,12483526811),(183,133605495595067),(186,85768417288256),(190,995398333731446941),(195,62871116281940435107168392),(196,7181443089),(199,56825306493165181198278796),(225,1819509228529057826),(227,14942159963120948363279),(228,255045873673483133110011969546),(229,62129588412430),(231,9335151502765642449052),(232,134704336044232),(233,10847144912192706764806),(244,34760307077106081101725702),(251,9298212957725321977899),(252,74962256289192566078259256),(253,481918149437112331),(254,1342104577880973322),(255,1099011914909302966),(256,1342130966965346314),(280,68723839295535),(281,3288653839),(282,752127529204400142),(298,62129386676241),(299,5111781309110132052625870996521052),(309,247607957310063223078670909446),(311,68723839295538),(314,11289668611578937106450),(315,757653760826863226768471777298),(316,2312358120432819174024336059219974),(322,13282196222757367849000),(329,76171477315281166437671095),(330,563009331411779637),(335,3221610538),(336,62129386823697),(338,1094498968627724434),(348,1099011914909532372),(354,15089981642828732096546),(359,19109680895795185690677187267669344262),(366,1094477526137757862),(374,100609676402705),(375,75264598406563315926360242),(389,123160135016604),(392,1094443435102265373),(414,297140974715023048830643142690),(422,6241755206),(426,1425559),(434,6510084143),(436,65288156192370657376403591),(440,1139540462124204220),(442,7416487435122425118868),(445,1135044011537080521),(457,7181320203),(462,5111781311830805528160632774705244),(464,1139543212648169648),(465,11419275138694105665279225301307527153371190722594),(466,20771540470983943131799324541116284994),(468,65289816507427531120648328),(472,129207784546474),(481,7933050312382290796692),(482,123151745220656),(505,139103993028765),(513,131956429430928),(514,123159598211216),(517,139104597450984),(521,133605830058035),(523,132506990280785),(532,9187564044322335940742),(533,1094475326778589318),(543,9298280542513844240568),(544,66526963793993),(551,53332488675354),(552,1013422079767593006),(559,1094503914685292727),(560,9298253520365921476823),(568,112434676557185976996888658),(571,1139547611365736648),(572,1117015867252736089),(573,7895909108658951888924),(584,2434136767347830231678982132613144),(585,1139547609688015048),(587,138550948364302),(588,128653330186304),(594,9187564043226314358984),(595,116004383023126),(596,75263491412736369298186390),(600,1121523314298642585),(601,6493974576207536177288),(603,4746638509378568833322274397741070),(618,12415672380),(621,123315045737123898500644930),(636,138553297920156),(637,828762948696744074),(638,132506923434129),(651,139103993028762),(653,14362820694),(657,194620672491619),(658,194621209362531),(659,194621209395299),(675,1116992773347090492),(681,1044962122311188519),(686,9187573055923462873297),(687,53332488675387),(688,299613227610234533880162320418),(692,5756032705081943482384),(693,563016481593196641),(694,8597223194669492920498),(699,1121530463808970968),(705,563016481593114706),(711,1171478),(712,544997684231815238),(717,3691200537),(721,153825742750172195952898288657786420150278),(724,33853944816841031007141922),(725,37480722275694266527842370),(726,1085489020795486384),(730,94012204007450),(740,6510272537),(741,56825417187140972361957516),(742,4464621025927824416824),(751,1121528814205796553),(757,1094478076094898330),(770,1094498969097773234),(777,757657087291571744494617780242),(778,14942254549158483615750),(779,1053963821322485818),(780,20771621605574722358532351492748804162),(781,76473708761182573486792849),(782,66524816048183),(792,1121528813870252141),(809,132502963167313),(810,309519770608064546719953993776),(815,5132063721434494096576327475470551),(816,42041866005991375639153274678920454300),(817,63228831531095),(822,626472924513770026206316077244),(823,14351864145614343323654),(824,6494042076869860474895),(825,14499438098204019736582),(826,14647012050793696149510),(827,1747451634491129890),(828,14942159955973048975366),(829,15089733908562725388294),(830,1842027226665910306),(831,3350793),(833,2269453),(834,10220333918252827754502),(835,118477903405421912725274630),(836,1139547611231772829),(837,277330306866276256178634031138),(838,7181443101),(839,1805998429646946338),(840,15772238001),(841,3187043),(842,846779546028261515),(844,9335043359741414219832),(845,1135033556780458077),(849,96768768655375),(850,34458075451054643992657938),(854,307039355139028688265290203164),(855,3350845),(856,3959660558),(857,2028448957264014187361744988487686),(858,3187015),(859,14647165200672710262850),(860,626472924476854022259514900667),(861,14942313105852063088706),(862,15052993570294320398402),(863,1090000867430719627),(864,131953878499375),(866,282280555275775397087943393298),(867,132506990485703),(868,1121528812595183792),(869,8523350641186648252554),(870,122408203798455938494070850),(873,56631426211878),(874,139104597450940),(875,15772434634),(876,9003105611338008584284),(879,68727060889677),(880,3959808022),(881,7896026202246511779890),(882,47834259341382),(883,122407429021691294629068866),(884,132506990739645),(887,58830785011792),(888,1117025214175772872),(889,102266997989527),(893,14026547292),(909,262473513392659556898819031050),(924,1237006),(938,8264843959344669614136),(952,73450582433781526690152601),(956,123616834470152191827386402),(957,15906332686),(958,8966153550553824026798),(960,37783138157505713306869820),(962,68725986951197),(963,121510599155912),(978,9150548933144977547322),(1041,131951059410991),(1042,62128917135430),(1043,6980165699),(1044,14832836817),(1045,132506923630768),(1046,9150621011627119288416),(1047,69518842983037269615321177),(1048,1117024659184558172),(1049,483350),(1050,103366643605651),(1051,102816283074587),(1052,62126769504273),(1053,1094503917638443206),(1054,119311441690777),(1055,544999334170386520),(1056,544999332492353561),(1057,247613398103517356856889901090),(1058,824194469963718682),(1059,119311240405195),(1060,71334740879533037279838348),(1061,483342),(1062,1058448728514674830),(1063,2028404384167974967734208441761807),(1064,828762948495417479),(1065,1094478076094898346),(1066,62126769504303),(1067,1080949679992873053),(1068,1080949679992578107),(1069,828762947153240211),(1070,101167351095319),(1071,1044962122311057582),(1072,481917598943272974),(1073,4464621021529240969264),(1074,1121523315976626377),(1075,1094477525801844870),(1076,132505379938449),(1077,562985691509096496),(1078,136905372631185),(1079,109962371203209),(1080,1035930174715650106),(1081,126457864577158),(1082,132506990739631),(1083,1062978716488294539),(1084,132506923163787),(1085,3691192334),(1086,16980541611),(1087,68723839295544),(1088,725165861937872960),(1089,1121529913046376658),(1090,1121523864993988761),(1091,1121523865665077401),(1092,1139547611231568050),(1093,851266649557827642),(1094,102814874558598),(1095,517967839056322615),(1096,139103322218696),(1097,1040432131049119914),(1098,96768768458891),(1099,1117010367546572857),(1100,1040432131183337622),(1101,1121530462063755417),(1102,1117015865104793657),(1103,14315123807345938333762),(1104,6936818046562217615494),(1105,1139547611231617208),(1106,139100771729547),(1107,1058448728581857446),(1108,1062978718233223343),(1109,1139547611231699122),(1110,1094504467595583658),(1111,1040432131049119886),(1112,9298280537558256320614),(1113,1139547611231748312),(1114,9187528005075795230806),(1115,1044962120432017583),(1116,1040432130981970062),(1117,1134992872366907451),(1118,68723839205405),(1119,9150422813660022513722),(1120,133046746112064),(1121,139103993299101),(1122,544997684231585830),(1123,14832328853),(1124,8634085096041432768608),(1125,123155772080155),(1126,842269899086766219),(1127,1139523416203935892),(1128,1117025214578606256),(1129,1135043455740936289),(1130,483375),(1131,1135043453593067613),(1132,1121529913046393045),(1133,138553498763357),(1134,15772238013),(1135,35737886384145),(1136,136355885326525),(1137,247607957051741242705001398278),(1138,6510280721),(1139,544999333096259609),(1140,1053908840372183095),(1141,563016481592983602),(1142,12684107832),(1143,136349642858551),(1144,9150639005139001606187),(1145,136905372786896),(1146,463901001343385614),(1147,563016481593065532),(1148,5838954551),(1149,544999333096251417),(1150,463924642386993199),(1151,129207784136843),(1152,129207784038539),(1153,66524816007216),(1154,544997684231733304),(1155,1139543212648317098),(1156,139102985822269),(1157,109962371137673),(1158,517967838720778295),(1159,136355885498585),(1160,72539681625894416395173928),(1161,12685009038),(1162,517946946456313882),(1163,1135035756072149085),(1164,139104060145781),(1165,517972787932512298),(1166,9334899240155627520048),(1167,1085497268072218825),(1168,463901551636135983),(1169,5132066197314351243353199526248598),(1170,1117027414004564156),(1171,9187451427388851503174),(1172,1080959577744744497),(1173,1080943079768596527),(1174,76171292807310782079099055),(1175,132506923581627),(1176,563012083009585200),(1177,702630265642000443),(1178,121510599164104),(1179,9298275989428407902297),(1180,9150670557827942711496),(1181,136904298930380),(1182,6752183927553227538483),(1183,129753781198912),(1184,14757656497436332810258),(1185,9298280542513307254996),(1186,623996742129952878801927929912),(1187,1053968764360220736),(1188,9187577558973267247304),(1189,134698295427128),(1190,8486326530506415587462),(1191,132506252378321),(1192,1094477526070509718),(1193,1094477526070542490),(1194,222108463186019),(1195,1134990677303287855),(1196,1139547611231781084),(1197,133605831188693),(1198,463924643125338182),(1199,118209782145162),(1200,5838684185),(1201,1094498968359362743),(1202,563016481593032760),(1203,1117025214511497391),(1204,30226244881179669325561862),(1205,8929061901822569136274),(1206,127007620407462),(1207,1008892084880891960),(1208,16980541660),(1209,68723839270941),(1210,37783396497502685851615297),(1211,1094504467595583690),(1212,9298095841595022508138),(1213,76171292807310782481801431),(1214,13355909257),(1215,1121528813870252208),(1216,6174621755),(1217,247614305056154502556540813318),(1218,129758144512189),(1219,123709622419609),(1220,12415672368),(1221,7181402141),(1222,16175136976),(1223,7181451306),(1224,96218744242310),(1225,1040427732666998930),(1226,213009),(1227,4464621029226963206169),(1228,62871522110311706454532236),(1229,68725986902042),(1230,385050),(1231,1099011914909311159),(1232,126455515504777),(1233,138548935098415),(1234,133055471313042),(1235,62129655578721),(1236,9150666051479267909830),(1237,63227824889878),(1238,130307900326090),(1239,116010826260627),(1240,69521204589670402100715667),(1241,63227824889926),(1242,237590),(1243,5838954521),(1244,8965964399368870273158),(1245,180241),(1246,48384350666807),(1247,8523413676186859257991),(1248,56630755123222),(1249,5838921754),(1250,8120967241),(1251,68725987016733),(1252,124802355322962),(1253,9150639026028245909586),(1254,30790016974873),(1255,13623754766),(1256,9298122867041077305433),(1257,1269782),(1258,9187577559523492823249),(1259,139104597016753),(1260,138554908754137),(1261,8389402712),(1262,1135044011537268920),(1263,131957033476281),(1264,133606165536832),(1265,1237051),(1266,74962367014719950362837190),(1267,5838921742),(1268,74961665777173691131297888),(1269,116009685147786),(1270,132506990485680),(1271,6973711533054597242934),(1272,66524144877593),(1273,136903762043084),(1274,47832514355250),(1275,6936818045462168944774),(1276,508966138030858287),(1277,1044962122311344342),(1278,1035929081647349934),(1279,1094443436511944796),(1280,131947905646656),(1281,9187451394952519974969),(1282,8966176093294126874824),(1283,50583038287901),(1284,6174687291),(1285,8965959893569615552647),(1286,130299712045153),(1287,126456052375695),(1288,132506990543037),(1289,56630755123282),(1290,5369315345),(1291,544999334170198057),(1292,136903761952921),(1293,1044962122311319752),(1294,237582),(1295,9150666051479267770566),(1296,96768768688167),(1297,9187573055923462873301),(1298,1116992773347090489),(1299,8966158069546815512711),(1300,76171477315285565759529175),(1301,8389402704),(1302,1116992773347090480),(1303,14832836705),(1304,9298276039463033012434),(1305,62870046267194771252543623),(1306,7584096348),(1307,14831984737),(1308,138550948364315),(1309,1040432681274704047),(1310,1094503917571096746),(1311,133606435250378),(1312,8966086009753754329254),(1313,57181517660247),(1314,50582501416989),(1315,544997684231815255),(1316,68727060832273),(1317,1121528813467541680),(1318,66524816048153),(1319,8389533793),(1320,6510166033),(1321,14026547288),(1322,9150404769024406110233),(1323,132505110683753),(1324,132506990543019),(1325,247613398103517356855681761295),(1326,9298280542513307295960),(1327,76171514204273961841959128),(1328,73752592536779443454320793),(1329,1121528814205984976),(1330,129758144512204),(1331,2535600816102142132265419658395682),(1332,15089733922307694616582),(1333,68727597441077),(1334,68725651284021),(1335,1139544311555875029),(1336,972895731105456151),(1337,1139540460714074192),(1338,117269494144196338226946082),(1339,127008761258150),(1340,563012083009732650),(1341,14832328786),(1342,6174687261),(1343,119302850658359),(1344,563013732679901276),(1345,9298280542513911234761),(1346,237585),(1347,12685090881),(1348,35737819283481),(1349,101167352135815),(1350,2028448957264014187361744988528646),(1351,15772434619),(1352,116560246309013),(1353,7181320218),(1354,7181320251),(1355,35738087784477),(1356,9298240005709217923132),(1357,7181402194),(1358,132505983885488),(1359,1823994135250690054),(1360,127558851780679),(1361,123709890822301),(1362,94018714427538),(1363,12550815898),(1364,130307362480202),(1365,35738087759897),(1366,139103993299146),(1367,122105197422654854925770786),(1368,100067437764751),(1369,76473524271219437389439146),(1370,9298276008122253246514),(1372,133605831155925),(1373,1139540462862295197),(1374,122105677195633905359003682),(1375,5838921757),(1376,76473708761179823500034248),(1377,133605831123122),(1378,1116993324848447638),(1379,32040297801453765893636102),(1380,1040428282691068039),(1381,15906234534),(1382,544999332492271641),(1383,15089828501748159987722),(1384,20771641885506027784754795814830178338),(1385,9298240005713512890427),(1386,8389484573),(1387,9187573055923462799573),(1388,2028456387322249135360833805762570),(1389,68723839295536),(1390,968374537145409671),(1391,5838675985),(1392,72846377854976078946623630),(1393,11878801464),(1394,1085497266527543352),(1395,8965919329282165276698),(1396,3689745179342975287318),(1397,132506654998729),(1399,1053965464550211666),(1400,5838708761),(1401,616566985868155841590272065680),(1402,132502896590990),(1403,63228093325341),(1404,8389279773),(1405,119311374639250),(1406,563013182588420181),(1407,98414076256338),(1408,63228093325338),(1409,101167352135706),(1410,4612231007314788229180),(1411,563012083009781840),(1412,9335074921779089465418),(1413,103366642786331),(1414,65288746488181016082055303),(1415,11745411214),(1416,1010193227901060130431339872281),(1417,792729753094414482),(1418,1237018),(1419,563013732679901244),(1420,12027736550504988753992),(1421,247614305093043486554576797702),(1422,30226355602178159979806738),(1423,139104395952285),(1424,1269777),(1425,132502963200081),(1426,2535581007851665260734022372622370),(1427,30226355602178159979806743),(1428,101713214709789),(1429,66498742345056558871937164),(1430,110016824881923523581935690),(1431,1085494518957662409),(1432,14462706768234112671750),(1433,139104060407995),(1434,129758144512221),(1435,1058470170870497418),(1436,15089733908562725429258),(1437,7584096344),(1438,623996742166819354151702462556),(1439,129207784259722),(1440,483345),(1441,139103993299131),(1442,76171477315286115515269330),(1444,139103053611165),(1445,70427603630808318149271692),(1446,16980345009),(1447,103366643761299),(1448,990879889489084564),(1449,129207784521915),(1450,48384350699527),(1451,1139544312159625399),(1452,139104060407985),(1453,8929066404873044705419),(1454,91812442529806),(1455,846779546028187787),(1456,1058449279075721355),(1457,129207784415402),(1458,4612231016109069262889),(1459,132506923581644),(1460,1089974476467519658),(1461,139104395591837),(1462,126457193283751),(1463,30225285546890751952355338),(1464,139104396075234),(1465,8929260061856649109678),(1466,842273746773524627),(1467,623996742129952889802278699058),(1468,1135035759427813468),(1469,132506923581653),(1470,67707963172961480080523408),(1471,623997044361407791259610415304),(1472,1117025214578606255),(1473,1008921229120831632),(1474,98416425255046),(1475,8966135548799832473746),(1476,563012080190840849),(1477,1040432681274695830),(1478,132506721845419),(1479,8523413684433464967302),(1480,828762948562706598),(1481,522480784532529207),(1482,9187451427389522673712),(1483,14351864157160289263626),(1484,534850550051387489403358281862),(1485,127008760782983),(1486,1040455769877831815),(1487,16980222109),(1488,53198639705774138227523718),(1489,14026924169),(1490,9335174031210079281335),(1491,139104597401787),(1492,9335174031210683621558),(1493,56630687957006),(1494,62129386684433),(1495,385046),(1496,3691372569),(1497,1008906382290452527),(1498,62126769537071),(1499,1008885488952279121),(1500,48384350765111),(1501,1171482),(1502,544750442702745451429784289418),(1503,5838921775),(1504,1080966175620202523),(1505,132506923581610),(1506,1099011915513610422),(1507,571996610354779223037291446446),(1508,1425434),(1509,1425563),(1510,103366643794090),(1511,1425430),(1512,1237039),(1513,62128917135374),(1514,56630687907854),(1515,1058470169796755610),(1516,19949416053143155257720838),(1517,846779546095444138),(1518,103366643810479),(1519,1139547061408850107),(1520,1139547061408858300),(1521,1085463728873496722),(1522,824256600088977543),(1523,1135043461848514738),(1524,6510313489),(1525,136351858450599),(1526,1040455773099180166),(1527,1094503917571063974),(1528,126458199072832),(1530,12550643851),(1531,1139543759182545066),(1532,121510397894802),(1533,1139547061341700271),(1534,139103993348283),(1535,139103993348271),(1536,102816082509966),(1537,138548934877277),(1538,1117025214511497392),(1539,1085495068646342832),(1540,8560262142083443261511),(1541,7181303878),(1542,7181303822),(1543,13355270158),(1544,73146875099735434166681735),(1545,9298240005718076661856),(1546,1139547611231781052),(1547,30226355597674560419545094),(1548,1058470169796796554),(1549,123709286932626),(1550,1040455770549117063),(1551,123709286916241),(1552,96768768532615),(1553,517972787932618802),(1554,1139543212715114672),(1555,1121528814205984944),(1556,132506923581615),(1557,544971292731105297),(1558,9187559539076259971256),(1559,134705611301043),(1560,65289410570967669760229521),(1561,9298253519816164606016),(1562,96768768688143),(1563,7181402138),(1564,788223404418801720),(1565,8929278100996183343247),(1566,963886882651439303),(1567,544999332425162777),(1568,6863017556168821358738),(1569,1121524415823773900),(1570,111612913737874),(1571,8929278100436763017254),(1572,508963388580306958),(1573,9150548930945954291766),(1574,995358745406431261),(1575,136355549880529),(1576,138554169589835),(1577,139104395854000),(1578,8597218681173656813710),(1579,131955691233424),(1580,534854176644378894203255701640),(1581,9039854957905986379926),(1582,8121000024),(1583,8929233021562488823895),(1584,1094503367748239538),(1585,96768768655499),(1586,14361845782),(1587,4612194984015662948369),(1588,3691225113),(1589,1121528813870317752),(1590,517972787999858726),(1591,1134986279256858705),(1592,130303940485286),(1593,57181517570086),(1594,96768767614991),(1595,14027415690),(1596,1035913683047768091),(1597,1135033558256771143),(1598,133605830647955),(1599,8965941876972687024262),(1600,792729752087707787),(1601,1117024664487215270),(1602,9298276032309361516649),(1603,134700376170642),(1604,47832447180817),(1605,9150639029324163661929),(1606,9298122849998177460310),(1607,9298249001915302977622),(1608,1058449279075877039),(1609,85772310077578),(1610,128103306305670),(1611,968375087236792473),(1612,9298276039463032807607),(1613,6752183906659150979086),(1614,63779392733271),(1615,1139547061408899260),(1616,139104127246514),(1617,1089950282312196177),(1618,842273747645841542),(1619,1116978477884440669),(1620,9150404784419448447030),(1621,914334090999971996),(1622,63227824889881),(1623,544999334170386488),(1624,500184299868763656465291255862),(1625,123615100178949695544115210),(1626,102815746990234),(1627,1085463728873414795),(1628,896317493198766215),(1629,1094477526137757831),(1630,112434676557185976996626482),(1631,563012083009323025),(1632,544998782669103126),(1633,9335065932719629418634),(1634,131951059394602),(1635,101167351849095),(1636,136903225057464),(1637,9150666051479267631279),(1638,102816284008587),(1639,824254950485901447),(1640,103915594236043),(1641,842270998262898835),(1642,842274297670353043),(1643,828762948696760467),(1644,1139547061408465073),(1645,129207784317098),(1646,1094492919300546707),(1647,1040432681274720431),(1648,9298280544163245916344),(1649,170161290386944800003175935223805742743586),(1650,1121530462130847896),(1651,103366643802259),(1652,7181402171),(1653,8486322025807343665286),(1654,117657945169943),(1655,8264979098123574673466),(1656,8929233021562958790748),(1657,102265050841115),(1658,963872585039691799),(1659,117659959230487),(1660,8486186851289478258711),(1661,1053942373731975182),(1662,463901001410535438),(1663,69520097465186833368743983),(1664,35738154819601),(1665,4966629423),(1666,56630687907887),(1667,47832514355238),(1668,16616688715105562351234600718490025990),(1669,94019451748399),(1670,626472622245417136849222557849),(1671,35738154885145),(1672,8117414171977022865422),(1673,3221610534),(1674,9150593966938469580822),(1675,5111721881337825933207185560600721),(1676,1085494517279621265),(1677,123157785346095),(1678,123157785346062),(1679,129204428857486),(1680,1062952877964779659),(1681,1053968762481016846),(1682,102266796662923),(1683,1099011913835569335),(1684,130307631538351),(1685,963849490866233359),(1686,122408351372412926619615298),(1687,123617277192009961460531234),(1688,1067455927836598442),(1689,1139544310817661106),(1690,1040432681274515591),(1691,837770698042949747),(1692,7932924207195684651159),(1693,842259452384067718),(1694,282280555275775397087943393307),(1695,37783396483986936012668976),(1696,1058442681200550027),(1697,1058470169058599051),(1698,1040455773099180175),(1699,824255500577259655),(1700,247607957310049706232072331270),(1701,1121530463808970936),(1702,1117010367546572860),(1703,1121530462734844057),(1704,94012271190042),(1705,9187455947484508856406),(1706,626472924550591456755938697361),(1707,9150548930941524910128),(1708,1080992559939502094),(1709,11745411087),(1710,4381530368342877992108297727049862),(1711,1139547611231649980),(1712,6510215197),(1713,101167352037423),(1714,31339772698638),(1715,1080992559939682386),(1716,828762948562706567),(1717,8117414171977022914708),(1718,6936817975635126476822),(1719,8707854109071898132619),(1720,1116992773616238712),(1721,1269807),(1722,8965964399369407144070),(1723,968376736571383955),(1724,15906332826),(1725,63779392643122),(1726,123314123386407213708361757),(1727,53199193144128995025076358),(1728,282270278373146871828672757766),(1729,35737819226129),(1730,68727262158908),(1731,1094503917571121322),(1732,129206375235754),(1733,62871559003796005113151628),(1734,1121530459982667868),(1735,117269494144199087408611362),(1736,102814673125422),(1737,1094503916228755635),(1738,136905372786877),(1739,1094477524124123270),(1740,129206375235771),(1741,1269911),(1742,554660008236408864685138469000),(1743,131951059804241),(1744,68727194968093),(1745,1425423),(1746,544971292731129878),(1747,544983388030165042),(1749,20106885878558996460207921833785753618),(1750,75264635291046463315312792),(1751,96218677125262),(1752,102816082436238),(1753,3154460710),(1754,5838856217),(1755,12483526703),(1756,53331682877454),(1757,563012083009724476),(1758,12483674268),(1759,62129588412486),(1760,12482773039),(1761,100066027552782),(1762,16617114680374698255545491563479261207),(1763,1040455773166362759),(1764,139100771532939),(1765,2028448957264014187361745592467462),(1766,960679253106959632739512737826),(1767,139104395952315),(1768,1139547057717436570),(1769,68726658179154),(1770,5369282607),(1771,1080932637562241053),(1772,1135039057962598448),(1773,68726658179098),(1774,385053),(1775,1134986277444886544),(1776,131951865233455),(1777,1135024764311224376),(1778,134702188167317),(1779,10469507086),(1780,10469507119),(1781,9298239962826452434991),(1782,85772310036623),(1783,123616354697178088592392221),(1784,1139543212648169617),(1785,1090000315057922230),(1786,131951865233435),(1787,15704227907),(1788,6936818045460759527558),(1789,792729753094504470),(1790,6510190618),(1791,1085470326345908305),(1792,7584096285),(1793,8965959894120512241802),(1794,128648363900954),(1795,9335043381186522202257),(1796,10470252679),(1797,129207784399002),(1798,6309507128873169551496),(1799,1237135),(1800,842261101785858196),(1802,73450914358082910672863366),(1803,12483518599),(1804,130299309146154),(1805,102266795638811),(1806,554662425350182837343914950792),(1807,66498779112442267255906444),(1808,5838684179),(1809,63229100089386),(1810,9298253517067185291485),(1811,102816082608270),(1812,6862891425685662310458),(1813,1094498968694833299),(1814,1094498968694874259),(1815,1116993324043141270),(1816,128108541304966),(1817,623994323983048618884050108481),(1818,8855256889684583260214),(1819,9187564043226314383574),(1820,534854175943384603354314457224),(1821,1116992773347082297),(1822,1135035757280067610),(1823,1053944577855815744),(1824,1085481871218172070),(1827,8301872591221211742263),(1830,8634112154473037430831),(1831,1053944573560766522),(1832,1121514516997619865),(1833,138553499295945),(1834,1080992561818894365),(1835,56628540203050),(1836,9187451394952520015932),(1838,9150670554528803823816),(1839,132506923540685),(1841,1135030259722100828),(1842,103366643802266),(1843,68727060914274),(1844,1053965470590435386),(1845,1085463728604979342),(1846,1085497266058682513),(1847,1139543212648112304),(1848,626471110792954177138867232924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084043 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c00b85a113f1 0x1eb43da87a10f5e 0x2bb64468d96956f 0x17ec53dca7b154d) (w 0x3394016846d080e 0x2adc1ad8a270aae 0x2adc0128bf515da 0x2ec43974aed89fe)) (q (w 0x14245d94b478f32 0x2fce251846f002e 0x2fcc13e82ef12c5 0x24b44bd8ab715da) (w 0x5bc2648a2909fe 0x2af2177c46109f2 0x2b4469f8a9f062a 0x156c16583630986))) (q (q (w 0x20143cb880f1546 0x37dc3b287fb1026 0x326454d8c33167a 0x185c26489b9001e) (w 0x14ac4ad8a31080e 0x5bc27c846105de 0x3934129880e925b 0x5c54d8c3312f7)) (q (w 0xc74264892d0526 0x256c51884070c2e 0x5bc23082ef0a56 0x264519429389f2) (w 0x32644e58257034a 0x2bba12bc52b0bd2 0x2a6459e8df70f02 0x132412b89b9060e)))) (q (q (q (w 0x28c420386170bd2 0xed40b784f908c2 0x256c14984f5077a 0x13241ce82ef0a56) (w 0x27fa12bc29308c2 0x1ed43d787ad0992 0xe764bd87c08527 0xef64ff85090fe1)) (q (w 0x203a30bc5090fdd 0x544732492d949e 0x1f0c72c899b060e 0x25ee1c789ff0fe2) (w 0x24b64bd892d0fdd 0x185a4bdce631035 0x25ec496846f077a 0x95c0b7829309fe))) (q (q (w 0x2d1a12bc4c908c2 0x944bd839d13fe 0x13fc2648257002e 0x29ea12bc46105de) (w 0x95c13e8963080e 0x14ac0b784610526 0x7942a0425785de 0x1a4c697832f0a4e)) (q (w 0xe9444f86bd0c6a 0x29ac1ea84830ac2 0x142c4e28b050a12 0x13fc71287a70f56) (w 0x16042f484c90f42 0x1e8c3d4875904ae 0x17140b787b50f66 0x13fc51a87a68527))))) (q (q (q (q (w 0x5bc14987af0992 0xbbe43d871e8527 0xcac126830717b5 0xe961658903073b) (w 0xef61dd83af1151 0x20643e183a50f31 0x164453882a888c3 0x28d43f68791113a)) (q (w 0x21ee51a87f48c2f 0x9a44b384610c2e 0x10f469386030a3e 0x13d421b844312b6) (w 0x84427f8e25077a 0x118614982570992 0xa9a30bc24d1205 0x1422496c2a919f2))) (q (q (w 0x266e3c8871d14aa 0x2482496ca25125a 0x24b43df878b1c76 0x110c3018269125b) (w 0x9472e84f5086e 0x394c23084c9002e 0x272e12b84ff1c4a 0x27fe3cc8a350f21)) (q (w 0xcd406b839104f1 0x223426184c5001e 0xc1c18a830102a2 0xcac13481b70bd2) (w 0x28d43dd40d7944a 0x24b44bd80d70f86 0x5bc2648017004a 0x3894230829309f2)))) (q (q (q (w 0x35e4e5825709fe 0x9e621b84431a4d 0x9e427a83af1b31 0x13fc06b825708c3) (w 0x28d43d740d78526 0x201c72b87988527 0x178c1638ae292f7 0x1ebc30c859f0b52)) (q (w 0xf4c1ea83db062a 0x14242858781146a 0x1ed43c487a10f4e 0x16a63ac87a90f46) (w 0xa040be8be31c21 0x10dc22284430c06 0x5f610883bd09ea 0xa7a30cc44319c9))) (q (q (w 0x16640f98a9d049a 0x186427a83bb075e 0x1e1c6cc89f28f03 0x5f401280170f02) (w 0x13fc2d48e5309f2 0x95c2c080d70c5e 0x5f626485e902de 0x13d44f984431291)) (q (w 0x28d45d944f99ca6 0x9400b81f312f6 0xeec1d783bd0b32 0x13242d4817d09f2) (w 0x18bc2c0816f0bd2 0x13fc12b8e2501ae 0x1a4437d85e282fb 0x11b41af8007072e)))))) (q (q (q (q (q (w 0x110c32686030562 0x16cc72f84f5086e 0x5bc3d38e530992 0xef472f89f2877b) (w 0x5f412b8e2501ae 0x13243d3829309fe 0x13fc23084ff02de 0x1bfa06bc17d04ae)) (q (w 0xf546d5417d8112 0x30dc06a850b0a12 0x112c3d98a9b0882 0x1eb43d387a90992) (w 0x95e36c87ac81ab 0xa4a1deca2f0f4d 0x1e9c26483bd0aee 0x35430f82570c3e))) (q (q (w 0x13fc06b85e90992 0x198414940d582de 0x5bc06b87a70992 0x10f44d8828284af) (w 0x95c27b84371a66 0x13fc06b830b1ce2 0x2b8c737425781aa 0x95c5a48293086f)) (q (w 0x35c26487a10596 0x1e9c3d9878901aa 0x305212bc16f09fe 0x252415f85af11da) (w 0x187c18583bd1146 0x15d414943bd8f42 0x13cc5a489f30c92 0x187c3d384c9077a)))) (q (q (q (w 0x13fc06a82571752 0x204a12bc0d702de 0x2a721dec7511316 0xc1c36a44418c2e) (w 0x110427b84430656 0x126426483bd0596 0xef627f80d70992 0xe94220c1f3131d)) (q (w 0x2a6c20385ff0a3e 0x1d144c587ee8887 0xf844c5874c88c3 0x28d440744998a16) (w 0xef4230c4610932 0x34ca1dec4ff0992 0x2b2427b820f10ce 0x1dbc1318a9d048e))) (q (q (w 0x294404080950dfa 0xe3c3c8873b143a 0x126451a87988933 0x13241de87910f2e) (w 0xef627f825701ae 0x13dc1da830b1581 0x35c1de852b14de 0x132427f846109fe)) (q (w 0x35c27f8e70877b 0x12665d8872088c3 0x16bc49c831f06e1 0xcba1b8c0d70616) (w 0x8441d2439d873a 0x2046d88712874b 0x1d440aa8a1d132a 0x31a439743a5874a))))) (q (q (q (q (w 0x46443d44f58e9a 0xe9400b802509ea 0x13241b889ff0992 0x13fc1de846104ae) (w 0x13241b88a00874b 0x118412b83a50f76 0x1fc21b8c4ff077a 0x2aca1d2c7f50232)) (q (w 0x7646e382031596 0x12da1dec3211372 0xcbc1268d19012a 0x20c41d24461944a) (w 0x5c012899b08c2 0x252c22143a5877a 0x1fd444e87f1105a 0x101c6b343bd8fde))) (q (q (w 0x20c4250812108da 0x26e45fd83bd06b2 0x13bc1908b49074a 0x132412b837101ae) (w 0x11b4090871c877b 0x1424203846f091a 0x1e743c887971536 0x2d244dc8359077a)) (q (w 0x95c1b884ef0642 0x1cb21dec4c901ae 0x104c49644439762 0x14ac22184139536) (w 0x110c20987968887 0x14ac1de8017004a 0x2d2427784c9074a 0xe9606b837104ae)))) (q (q (q (w 0xc844dc80991b61 0x95c1f983a4877b 0x20c21d2c0d706e2 0x5c0128413165e) (w 0x294438083bd1612 0x1eec19087c1071e 0x22a42d78a00877b 0x5c012849887e7)) (q (w 0xef45b0839707e6 0x2d241d2878b0f76 0xc8427784f30992 0xdc606b825706e2) (w 0x1fbc3f880b30e0d 0xef60408de6874b 0xe921f9c43d0c31 0xc7c0e74413823a))) (q (q (w 0xfce27f861f07e6 0x80c60a822317b5 0x13fc1f98025063e 0xfce06b837104ae) (w 0x8746728bdb0049 0x187c19089f313ae 0x13bc35c84f309de 0xdc41f984f309e2)) (q (w 0x1eb212bc0d704ae 0x13241b8c73d1316 0x2aa448f43f382de 0x921fcc3f9165e) (w 0x1bfc1fc8cef17f6 0x1e9c3d687b314a2 0x1e9c3d6838f0526 0x13241f984ef1692))))))) (q (q (q (q (q (q (w 0x214a1f9c0d702de 0x267c47085eb154a 0x19442943f99c5a 0x337400644438bd6) (w 0x98401288a505ca 0x9f454e8ac1144e 0xed61da84ff04f2 0x2b12230c27d1149)) (q (w 0x4940b5449984fa 0x34342308d970932 0x14ac1fc4499944e 0xc2c27b83b50932) (w 0xfcc13c80d709fe 0x94172427984ae 0x35d456e8cbb076b 0x9f413c84ef0642))) (q (q (w 0x9e612b80d707e6 0x186c1f9cddd002d 0x265437f82930e7a 0x132439e8e7102aa) (w 0x13fc3d3827901ae 0x17f423643f982de 0xb6c38f8123192e 0x197c3638a65057e)) (q (w 0x95c06b85af086e 0xa4c0b784ff0f66 0x1e9c1fc84f31692 0x5bc26487a109fe) (w 0x95a149c27901ae 0x9e414980d716ae 0x20a44af892284f3 0x95c13183a110ee)))) (q (q (q (w 0xfcc06b85af04f2 0x35c13c86890e7a 0x23740e7429382de 0xa4c4a4843d0f0e) (w 0x39c40aa89950dfe 0x1a2439e84ff0616 0x9e430f816f01aa 0x118400640d581ae)) (q (w 0x187c693841d144e 0x5bc5ab852a82df 0x95c13c80d5174a 0x49400640d581ae) (w 0x2e2a06bc2bd15ba 0x16f4670412589aa 0x5be6138d4b0ade 0x1a520e7c027199d))) (q (q (w 0x91c00b425799a2 0xa4e67f878884f3 0x32e2185c4d91489 0xd8402043a18062) (w 0xac00f83868083 0xfce50e873c86c3 0x78c631809b0491 0xfbc2eb8a6487f3)) (q (w 0x9145078246886f 0xe3c69187e0887b 0x6744198cf288c3 0xd3c57c87488933) (w 0x1672250c40f18f6 0x8aa25bc2111956 0x122c35e44f18406 0x132c2d544f3890a))))) (q (q (q (q (w 0x93451d801689eb 0x2ed419582bf09ef 0x81c29744f9865a 0x97c564824517da) (w 0x30403c81ac8b53 0x142c1d385d28c2f 0x15d40e8461987ce 0x35ba0e8c64f0c9a)) (q (w 0x1334285461b8b7e 0x1e4278465f87aa 0x81c12244f1863a 0x1a261d683fc8cc3) (w 0x4ae003800b0255 0x14400d81e711c5 0x67c11d8239019a 0xa5200dc2910342))) (q (q (w 0x79e26d867d1a5e 0x31214ac5bd1421 0x54465a44db8c2e 0x1ae631285768c2f) (w 0x1b1e197801b0659 0x40c09980cb0339 0x1b661868ad08197 0x6623c0c30d05e9)) (q (w 0x32023c3c229044e 0x4f4063487b8016 0x227603d813d8322 0x22a60d589870a39) (w 0xcbc19581e51a5d 0x247e04d891291c3 0x334a491c0971b61 0xabc666492d84f6)))) (q (q (q (w 0x32924bdc2571297 0x266e15d82b703aa 0x272e38082630f85 0x1eea4ffc1d70aad) (w 0x13ac335436586ca 0x2d7c25b4a0194ca 0x223470a44b79832 0x26fe0ed89be941f)) (q (w 0x17842f1852d086d 0x153c5f84a11984e 0x341400b4a27868e 0x28be20784c69453) (w 0x28ce10f8225018d 0x2bd21d7c3af072d 0x1f8a522c261171a 0x240c3894a55881e))) (q (q (w 0x289471d4a718e02 0x29ee5f883ce944b 0x1e9a54cc40f08b5 0x1c9a3aac7bb0eaa) (w 0x2a963dd87911a1e 0x5d63aa832b02e9 0x1d562ca83ad14c9 0x153a554c26117b9)) (q (w 0x213250dca1b06e6 0x15341b9835d0056 0x2ade551851c9567 0x1e4063803f0286) (w 0x17bc55089b2957b 0x17542ac86330c6e 0xfc1d44633881e 0x19c1d74aa19122)))))) (q (q (q (q (q (w 0x2b063488b430a2e 0xc42431c863065d 0x18c489431189b2 0x14a451e8b3f096e) (w 0x12ac2bd44b78422 0x36ba562c64d0c96 0x20dc4b04ad1840e 0x335c70148378656)) (q (w 0x7146d94aed84fa 0xc1c27c87c895df 0x68c22983d09613 0x2c2422082fe967b) (w 0x14ac28f881b102a 0x25412982349613 0x203c3bf89e112a2 0x80c61b84c51926))) (q (q (w 0xbfc26484ef03e6 0xc7c4528ca10cd6 0x9f455381511612 0x31f415242358a56) (w 0x13fc13e8aa7046a 0x5c4118236846b 0x85c10d80a10186 0x339c288851303e6)) (q (w 0xc7c650866b169e 0xaf40e2800b0012 0x28ba11bcaa701c2 0x1fa440a881f071e) (w 0x54427f82370eff 0x13fc3bf4237954e 0x19aa3bfcaa702a2 0xc7c4528ca11986)))) (q (q (q (w 0x2a9c11a82370efe 0x1dfe01d80c6846f 0x5c04a82391046 0x7cc10182170436) (w 0x8e6006816b0606 0x30dc3f08b011021 0x224411c8dc902a2 0x1324288851309de)) (q (w 0x8dc13d84ff063e 0xf3211ac651046a 0x2f6c5e4423788c2 0x131c1c98dca8473) (w 0xd441a484d709a6 0xe4e1c786e51536 0x17ba230c20716c5 0x1632452c5370a62))) (q (q (w 0xe4a4f0c1b50372 0x103c37288a50662 0x68a1c9c38f13c2 0xf2422d48a5812a) (w 0xd1c2aa49e18346 0x17742a482449613 0x2d5e695819e9687 0x98412285491055)) (q (w 0xe4062482b8422 0x9c05f4b5f8132 0x225c41c4b8d828e 0x2ea60478b96974b) (w 0x3140bf8027028d 0x5320bfc039018e 0x1ee25f9cb151312 0x2c540a34bfb9312))))) (q (q (q (q (w 0x69418e8194962b 0x30ce4c3807b0a1e 0x223401c8bbb017d 0x261c03d8c3302a2) (w 0x30ce0ae81a50a2a 0x147460f80f91629 0x2e3258ac039034a 0x2c540c281830a22)) (q (w 0x6940a8888d0072 0x61610b83028307 0x144401f8079018e 0x2c5618e81a51546) (w 0x64c28e80f9183d 0x30cc0c1831d162a 0x60e280815d034a 0x1f2c3ae87dd0d8d))) (q (q (w 0x2e3604a86c6962b 0x3052619c44501fd 0x167c2d087e9063e 0x32064c4864c98d3) (w 0x3202649c1830e49 0x357c30f84eb1276 0x193c25787249933 0x12d2655c2bf0592)) (q (w 0xb8432744b5804a 0x330e6ca8aa89973 0xcf2667ca1905c1 0x38cc32d82c109ca) (w 0x1fa4196825912e6 0xc74634831f0e86 0x17142f4875d0fba 0x1ee43f083070c5e)))) (q (q (q (w 0xcf42948460867b 0x1ee219ec15d0f1e 0xc1c19e8777176a 0x361c3108c42867b) (w 0x14a41058bc510be 0x174436d828488c3 0xcbc18a82c70cfa 0xa161298931176a)) (q (w 0x187c4518a191b59 0x13946678c8089cb 0x357c60a8c990776 0x31a414287e90c3e) (w 0x1ee412984610fc2 0x1d743ee815d0eee 0xcf431785390f1e 0x1f8465f87e8850b))) (q (q (w 0x1c144568461982a 0x2c4c126825f0446 0xa147328ce70406 0x3532142c15d067a) (w 0x80c00b433d860e 0x1dda08cc7e70232 0x1e3c08c839d10aa 0xa1444b87b902ba)) (q (w 0x89c1118c908233 0x139644b839c850b 0x1ee22e8cd570f71 0x80c27246db974a) (w 0x1182272c15d0f72 0x97c11187050b2e 0x139421e824d043e 0x118608c815d0406)))))))) (q (q (q (q (q (q (q (w 0xafc5248ac50fb5 0x1b6c5d387e9065e 0x1ee417f8705185e 0x8442e2821f04be) (w 0x1184126815d0a56 0x14ac108843d0232 0x118608c815d08c2 0x142a272ca191145)) (q (w 0xb2464946db9622 0x1e3c45e832f0e86 0x1ee41298b14917b 0x3ac1434a498eee) (w 0x1ddc04a8a48850f 0x2b161f6850a9493 0xe72588ccf70341 0x11843f24b158422))) (q (q (w 0x152432744619492 0x89c122843d0b2e 0x29241088b69043e 0x2e9644b82bf02ba) (w 0x182432d83271729 0x2e943f085a10c9a 0x1fa43dc8897057e 0x225c6a984610bd2)) (q (w 0x1ee43c782c90e4a 0x269c2cf8b3288c3 0xf84286849106de 0x57426484dd09c2) (w 0x118416587cb0fba 0x28d43dc878f0592 0x355226ec7430fb6 0x6ac32686251542)))) (q (q (q (w 0x193c2ac82a089c3 0x1384599c7051543 0x11846a982bf09ba 0x1ee43c782c90e4a) (w 0x60c5994461912e 0xb243928d5308c2 0x1ee43c782bf112e 0x137614682a688c3)) (q (w 0xcac19782590d5a 0xb9c3ae87dd02e6 0x2ea40cf4b338ca2 0x2e560a887cb0eba) (w 0xe3c4c785ed098d 0x9a45ca83008bdb 0x96433b82a70556 0xcac19783070626))) (q (q (w 0x2ccc3a1875d0fba 0x5743c787b908c2 0xaac0c18cf69667 0x25cc12d87430e0a) (w 0x118459987e9065e 0x38ca230c78f0f72 0x12bc27087e909b2 0x138c71944e18e86)) (q (w 0xc7c599c7430fd2 0x1c140c184e10fb6 0x225c164825b0e4a 0xc1c195832d057e) (w 0x1ee42e2878f02ba 0x80c5b44b958b02 0x107a5d2c15d1492 0x14ac2ff810b013e))))) (q (q (q (q (w 0x354c5d281190c3e 0x27e0ae85810b8a 0x1aec6be83e70a15 0x122418981c30cfa) (w 0x173419582590906 0x1f743f388971206 0x1ee43c787cb0eba 0xf9e36d85088233)) (q (w 0xfa61f4848b0a19 0xc4c33e83e71afa 0xb24544832b04b2 0x1f7408c809f0e4a) (w 0x1ee43c787cb0eba 0xa34371409f972a 0x2a2419582590d5a 0x1d0c0c187250592))) (q (q (w 0x1e3c3ae87dd013e 0x19443dc815d05ce 0xfb448e8ac4813f 0x27c382811984b6) (w 0x79a04fcb950f72 0x238412c83e707d2 0x60c39282c91512 0x2ccc2d08c670e0a)) (q (w 0x1d743ee809f0fd2 0x11842e2878f0f96 0x2a8204fc5810f72 0x225c16487251aa6) (w 0x1e3c12d832f057e 0x60c27041e78f72 0xafc44b82c90e4a 0xc4e3dc85c50f1e)))) (q (q (q (w 0x60c3a182331439 0x35b42cd43e788c2 0x1c940ae878f19ee 0x1c14189832f07ce) (w 0x2e5404f87db03ce 0xcba04fc5810f72 0x844122824d1aca 0x1f840e2884d0102)) (q (w 0x292423087b9013e 0x1e3a04fc78f02ba 0x84448341e79206 0x79e0f387b88627) (w 0x301a120c24117b5 0xf9e44884e70ae2 0x38621f4c1ef0d15 0xf9c33583ed871e))) (q (q (w 0xe7418381f30a02 0x1f8c18987e10656 0x79c126815d013e 0xf9e31788970f72) (w 0x7cc2c4859f1849 0x1484195839d060e 0x1ee444b83e70fbe 0x1f9431781e7049a)) (q (w 0x27c3f183130fc2 0x80c21e41e782ba 0x1f8c130815d0627 0x1f9c66183e7813e) (w 0x27c3f1815d03ce 0x15bc4fd857683cf 0x2a0c25244618fce 0x31aa270c7e70c8a)))))) (q (q (q (q (q (w 0x1184270858993b2 0x27c3f187e703ce 0x179412685d088c3 0x18ea270c09f0fc6) (w 0x18bc2ac85cd912e 0x1a2c50d84e08d17 0x34c42f044e18c5e 0x173631785cc8d17)) (q (w 0x18bc3dc889712e5 0x118464784e08db7 0x14b20f3c3e703ce 0x5740f3852f1056) (w 0x2d5a0f3c09f0fc6 0x16246a543e782a2 0x18746ca87e688c3 0x13863dc852d060e))) (q (q (w 0x60c2c4cc2b0e09 0x82c5b4815c8dc7 0x5743c784e10a5e 0xcaa270c09f0fc6) (w 0x1c9416484f31a5e 0x137c27187430306 0x1e3c3e5875d0fba 0x19a4543864c89bf)) (q (w 0x37bc6be44e38c4a 0x271419581830e86 0x138c3f3889708f2 0x1f7412784df0fd2) (w 0x21a43bb87cb0eba 0x27c3f183fb0fb6 0x1f9a0c1c46f0992 0x22f448187e909c6)))) (q (q (q (w 0x1324434878f0306 0x1f6c286846f0a16 0xf4c04f87e307f6 0x1f7a0c1c7b903ce) (w 0x7cc47a823d0aa6 0xe3c3f0859d086e 0x10de1c487050116 0x9446c18a89006d)) (q (w 0xd9c35e87b90cfe 0x142c286842d073e 0xf3c1a384370fb6 0x60c382808b079a) (w 0x1f8c3c787cb0fba 0x13840f38777013e 0x323c2e6403787a6 0x10de105815c8307))) (q (q (w 0x22f423ccd2b19f9 0x27c5e187e289bf 0x154221bc4e1086e 0x33f40e287df116a) (w 0x994382808b0476 0x1f8c12689030fce 0x27c3f1878f18a6 0x79c3bb803709c2)) (q (w 0x22d43f3408b8f72 0x1e3c2ac8183011a 0x79c3bb87e5013e 0x10dc3f0808b131a) (w 0xde01b809f0fc6 0x1622045c38f0b15 0x107a046cae510d2 0x60e180860718fa))))) (q (q (q (q (w 0x1ddc3f388970119 0x1b545548c150c46 0x1f8c3c7831f0b7a 0x1ee40ae8037013e) (w 0x79e4b987e8811b 0x1f6a21bc31d1bc5 0x1c9423784af138e 0xafc44b82c90c9a)) (q (w 0x1ee418e8743086e 0x57404687e90f1e 0x15042c28e56886f 0x17343f344e1839a) (w 0x1e3c32d84e1116a 0x156404f808d0fd2 0x138621b8609060e 0x1f9c18e86db0e85))) (q (q (w 0x1fa404f815d116a 0xeb436444e3811a 0x18841a2821f11ba 0x1f8c3f0833d0aea) (w 0x138421b8037013e 0x5c1308312867b 0x57404f87e3067a 0x79a189c4e30a72)) (q (w 0x1d0a0f3c7b9011a 0x1ee43c781e70dc6 0x68406982a883cf 0x29ac5168aaf033a) (w 0x1f2c3ae87dd19ee 0x1f9c04687e90f1e 0x1f9c0f388970f72 0x2eec12440d3912e)))) (q (q (q (w 0xcf6554801683cf 0x57404f87e301a6 0x147c2a040d38626 0x34c45a81cd178a) (w 0x1e3c04f80370ab2 0x1b241dc822a886f 0x18841a2820b0b66 0xc4c0ae8037086e)) (q (w 0x27c06987e30aea 0xafc57d864c886f 0x17fc1348281054e 0xdc0ae878f0c02) (w 0x944436870489c3 0x2343f4878f09be 0x1ee404f88b50fc6 0x10dc29584e10c42))) (q (q (w 0x15bc01b878f039a 0x27c06988b50fc6 0x57404f87e3067a 0x99423c40378626) (w 0x1e3c45a82610eee 0x27c3f18037049a 0xde01b824d0ba2 0x142428683eb1a59)) (q (w 0x193c3ed81c308de 0xafc65582c70582 0x240c19787050fce 0x1f2c3ae87dd117a) (w 0x1fa412680370f1e 0xc0a069c7b9011a 0x57410e822707ce 0xdc04f87e30bc2))))))) (q (q (q (q (q (q (w 0x286a189c0a301a6 0x28ac3ed433d8a52 0xf4c189870507f6 0x1f8c04687e90bca) (w 0x2360698037013e 0x1f8c01b82030d15 0x2343bb80d3013e 0x38d43c5403782ba)) (q (w 0x27e4608e04811b 0x344213804f0d65 0x546fe8a071302 0xdac0a9819d033e) (w 0x1af2027c50b0a12 0x238a069c3dd07ae 0x4cc0f68011052e 0x68409a832f0196))) (q (q (w 0x32e30586588023 0x2cfa0a9c98308a9 0x275c5ed415d8a52 0x203c29085f10c12) (w 0x205c29680670b3a 0xbfc429800d04d2 0x27dc0eb8807169e 0x7b618f820303aa)) (q (w 0x206c17d8b29056d 0xc743a687c303da 0x9a421f8b76852f 0xc1c19582bf056e) (w 0xa5c4a9852d0b2e 0x75c11382190f86 0x7544fb429783da 0x9346eb4313852e)))) (q (q (q (w 0x2234101874d17b6 0x206c14b81d50626 0xa5e15d81ed83da 0xa5c0f682bf1871) (w 0xcaa0f6c2030f86 0x67402580118022 0x1ff43b387d30342 0x23b417f42978f86)) (q (w 0x7b415882bf0627 0xc121f3c7c30406 0xc160f6810113a6 0x914126832d0f85) (w 0x7b418383050566 0x109e4e9830287d7 0xfae0f6810107d6 0x75c4f5852b12c5))) (q (q (w 0x10de107821105ba 0x12043e182db052d 0x49c14bc72f0fc6 0x40415a8b85023e) (w 0x7b41f3820f1032 0x35dc14b447987d6 0x11e40ea800d0236 0xf9c10788190202)) (q (w 0x249a14bc3eb03da 0xd3c29089c108de 0x10dc496800c87d7 0x11e61f381ed1976) (w 0x201c0eb8b9d17d9 0xf9c0f6810107d6 0x205c297844b052e 0x257c3f1880f08f2))))) (q (q (q (q (w 0x73c006429783da 0xa5c0f68211125a 0x40410f8dfa852f 0xf9e14b820f03da) (w 0x4041f3820f084d 0xc121f3c29703da 0x7b41598297041e 0xb2c3d041ed87ce)) (q (w 0x1d1c00d42978f66 0x287411d81b30e82 0x6e6f3832d065e 0x2342182c1610f5d) (w 0x9c417b43e78b7a 0xcdc2c387d087d7 0x7742aa44278666 0xbcc18481c288f3))) (q (q (w 0x44c047826b0cf2 0x137e0ce819f021e 0xb041638d49033d 0x13860d0832f0226) (w 0x2e5c17983090ced 0x5646c744e38336 0x9ac271819d0552 0x1384163808f0126)) (q (w 0xba4195426b865e 0xb1e0f281eb054e 0x65a174c1071065 0xf40a544e18876) (w 0x154e0d28c3089c7 0x37b22c4c16b0605 0xabc0ee45cd81ce 0xe0c49a45d18052)))) (q (q (q (w 0x5221c1c1450292 0x31da33fc14b0156 0x2f4c3fb468b80c6 0x16b641485ac8d67) (w 0x73a36dc2610489 0xac46528d69042e 0x23243f641cf86aa 0x1dde12989308dc7)) (q (w 0x3023c7c34f1531 0x26ac3dc48298436 0x225e10786da9057 0x22d638589c10e09) (w 0x1fa445886ef1029 0x83c159824a9163 0x73e080858f039e 0x5a21cc4390841))) (q (q (w 0x9407e41cf839e 0x2f440e748bd832e 0x2306104822a839f 0x23265f6846b0aad) (w 0x238640d82530f91 0x10e64d284390c99 0x238e6cf8bb70fe1 0x2f5a344c37d0d11)) (q (w 0x2e82483c21511fe 0x782039c00700e6 0xd92230c2bb08c2 0x35e42f183fb0656) (w 0x118400b82bf04ca 0x27413e81cf000e 0x18402f8303060e 0x249e1978364923b)))))) (q (q (q (q (q (w 0x6e12680950035 0x1124321877b0bc1 0x13fc28880950846 0x1dee1f7894f1276) (w 0x1dc03582fb1181 0x1cc1ff8b830b7e 0xdec00d877b035a 0x2fd407d8209123a)) (q (w 0x118416f827b002e 0x3ee13e81cf000e 0x6c2f18d731af1 0x6e00b8bf501f6) (w 0x142c38388cb1329 0x8da07dc3d311b6 0x178c1e980fb09fe 0x21e457a8d790102))) (q (q (w 0x2fd40eb8be304c2 0x6c1078cb7112e 0x75c21f401b84f6 0x3ee13e825712f6) (w 0xbee3dc84ff06c9 0x2541ffc2531935 0xbea21fc0171bc2 0x1f143e487c10726)) (q (w 0x9f40e78017087e 0x7844ee8549120e 0x2fd4003827d055e 0xbea21fc01b01f6) (w 0xafc6f587211b6a 0xaec16f801717ea 0x73c00d80fb087e 0x3ee10885968037)))) (q (q (q (w 0x367a21fc95b0571 0x1fba230c3d30bc6 0xe24185477b981a 0x16843e0430b8b2a) (w 0x17542e788e104a6 0x206c72a874c912f 0x1cfc57887b89183 0x247600b8deb0e42)) (q (w 0xf3a49ac55d11e5 0x36c437e495f87ca 0x20404a8089002e 0x26060d480c492f7) (w 0x2c3a443c2df110d 0x26360eb8bed1736 0x21760ce885d05e5 0x25424d2c1cf0575))) (q (q (w 0x282a4e3c031005e 0x86441a49d78052 0x8644a9492d925a 0x308c3e249d98bd6) (w 0x27763e087bf0f72 0x1c4a4d2c9a50569 0x187c2ff49eb8112 0x10fe06a843e93ef)) (q (w 0x1c6a142c28501f5 0x3ac4d8471b836a 0xfa629983e881d7 0x22720bfc1a502fd) (w 0xcd4167489d834a 0x60e3028182859f 0x35fa302c211048d 0x69455e49b184be))))) (q (q (q (q (w 0x281e0d7814e93f7 0x19a2019c09d0065 0x9343514a0b863e 0x28b60d28e0c8d47) (w 0x29263a88a850e25 0x20404a8d1f002d 0x2af61058b3e9543 0x14344e8878508f5)) (q (w 0x1e161c78a1488f7 0x24ec3268621129d 0x89c10f85e307de 0xbcc68086fe958b) (w 0x9a40d8819102a2 0x5c1b2802513fa 0x21a41a28a9d15cb 0xc1c310802501fa))) (q (q (w 0x89c10f85e3044a 0x2dcc13f8ac5064a 0x12d2192cd9513fa 0x12d62ff8ab908ba) (w 0x146c521850d0fd9 0x14ac2cc8847092a 0x11bc1e984b50a3e 0x290e02f8072896b)) (q (w 0x178c2ac82190969 0x2dcc5628227043e 0x15d4192864d1b2a 0x1fcc3718540864b) (w 0x39644e844b58fda 0x10e4283846f08da 0xd9413d81cf11b6 0x5c4d281c5096a)))) (q (q (q (w 0xc743be8307004a 0x73e6ca89a516da 0x11444e8c095046d 0x24bc0e783ef09fe) (w 0xf4c192877d0a5a 0x27f4113821f0bc6 0x73e2ba85591b2a 0x73e0e782270dd1)) (q (w 0x2dcc45185ad12b1 0x365410f81cf063e 0x2eac3f641cf844e 0x17fc22e851b0a1a) (w 0x365442385990a56 0x190423783d30432 0x87c2f185150bc2 0x25c2154325844e))) (q (q (w 0xc9421a84050c06 0x190404085e30a2a 0xc96113821f0bc2 0xc92202c7850e0d) (w 0x86457a824503aa 0x26a192c21f039e 0xacc303442b90d2 0x1934310842a886b)) (q (w 0x10d4236445183aa 0x10d42348c5a886b 0x253c29585010c9a 0x1884439845110f2) (w 0x7546ca83250c9a 0x178c10c8af5048a 0xc9610f8227039e 0x9f466a8ccd0019))))))))) (q (q (q (q (q (q (q (q (w 0x86412281d5064a 0x2bd2192c1cf043e 0x10d60e782191c1e 0x10d415b801b1335) (w 0x11ea21ac1cf063e 0x193423681910c4a 0x1434285846f0992 0x21b405784b5028a)) (q (w 0x36541af809b07f6 0x15645d189ed044a 0x87c2f183d30bc2 0x7540e28af5044e) (w 0x87c0e78219048a 0x37407389af0016 0xc9415b84350512 0xc9429685970e72))) (q (q (w 0x8641138af50102 0x37020e7cd95039e 0x73c15f83070656 0x254c296892e839f) (w 0x166463b8067039e 0x87c2f18d950432 0x1a2c57a8017044e 0x86410f85990bc6)) (q (w 0x212c1f941cf844e 0x5746928be6886b 0x332c103828517fe 0x1662228c5291852) (w 0x9842f1847b98ee 0x12d62d9820710f2 0x16b64808cdb048d 0xec42d8875514b1)))) (q (q (q (w 0x1df61e98dd48dd3 0x136c41180951935 0x9400b836512fa 0x240448384510506) (w 0x11ac1cb82230016 0x2dec50f8a3f07fa 0x13fc46c8ac30682 0x11b21fec34314ca)) (q (w 0x24041af824706aa 0x88c10e8b3f000e 0xff41a18a650832 0xc0a1aacab90682) (w 0x1e7a1fecb3f11fe 0x1fdc410873511f6 0x1c9c4f887f488a3 0x133c439c7910f0b))) (q (q (w 0x23ee228865910f3 0x11b401580311c4d 0x78c34a41218242 0x1e7c6d2888a9337) (w 0x8cc48149ed9042 0x34546c289ec93e3 0x2de24f6c30705ce 0xc1c4f688db0cba)) (q (w 0x34236899b0202 0x9a4012812106be 0x11424f6c4ff01d6 0xf4c378445190f2) (w 0x21cc378c50b1062 0x9a45c389ed08a2 0x17fc30484ff11b2 0x3ac53783550832))))) (q (q (q (q (w 0x21e655c83411586 0x1fdc3d3826f0f75 0x24dc42087c893db 0x1bc446b84cf0e6a) (w 0xac0188b0e8de3 0x94091846d06be 0x21e413e89ed0de2 0x236455c834109fe)) (q (w 0x17fc3048ac304d2 0x320a378ca6f0832 0x75c0068c6304c2 0x946e388d91c5a) (w 0x19fa420c6f109fe 0x21e6587809b05c6 0x200c3da804f0ea5 0x38a2027c7d90eda))) (q (q (w 0x38fc0278b051176 0x10c0d288db156a 0x21e45f5814b0292 0x21045c3800b01c6) (w 0x2ae41a080251b8e 0x13fc46c8ac304d2 0xd5420c85ff088e 0x65a027c6f114de)) (q (w 0x2c8c285484180f2 0x9a4228826511f6 0x9a4228883111a6 0x182427f88d91586) (w 0x13c53784190bfe 0x235e51c8e3c90f3 0x5c40b680590331 0x23241728b8a91f7)))) (q (q (q (w 0x1ed2464cdc703ae 0xb6c3d9493791aa 0x235445f4a9d8e3e 0x236446480170a12) (w 0x2ad643c804f0de2 0x5a562c4cf126d 0x21e455a8ac51192 0x1bc446c8a6f009e)) (q (w 0x13fc561826913da 0x2fd43a2404f94de 0x946e38ad5001a 0x1fdc3f787910f0a) (w 0xd5427f88d904d2 0x13c13e82810de2 0x28aa3c2ca6f1586 0x2ac46d88af51b3e))) (q (q (w 0x3614183869517b6 0x83e433820f04fa 0x26e4183861d1115 0x20843cf868d0ea6) (w 0x9f4173820f102a 0x17fc30488d91b8e 0x13c37883550832 0x83e3c28a6f1586)) (q (w 0x1cd43998b050e41 0x239c32e882086ab 0x11441838a2506aa 0xc0a228c27d04d2) (w 0x11b243cc2091ae6 0x222e1ad8557005a 0x222c433845110f1 0x1e141078025002e)))))) (q (q (q (q (q (w 0x17fc30486f1009e 0x2ae45378ac311b2 0x379a027c4ff0832 0x29240408355149a) (w 0x2aa465b8af5060e 0x264c5fa88db1062 0x219c2338557171e 0xa0402784ff1462)) (q (w 0x373c418420f84fa 0x11b21aac20f01aa 0xd142fd83571352 0x1e6220cc0d512e2) (w 0x11462468acd1676 0x1bc62288bb10f39 0x1e163968dbf0e5d 0x13443a883211371))) (q (q (w 0x1e14378801708a2 0xd1c23385ff0c12 0x4a420c833f143e 0x2ff46e7828104fa) (w 0xd54107804f01aa 0x17fc320846c841f 0x11742fd864c86ab 0x4a42a782e106aa)) (q (w 0x28d2094c28104fa 0x32e42b788c111b6 0x4a4231846713ee 0x219c1a28bf502ca) (w 0x13c27f820f10ca 0x10c70e412984fa 0x2fd46f2892302cb 0x942a7886708d6)))) (q (q (q (w 0x83e251886509fe 0x248c6f28043140d 0x190c006802517ea 0x219414085ff041e) (w 0x83e27f81290946 0x2fd44918a9102c9 0x128c107846910ce 0x4a4012804f10ca)) (q (w 0x88c5ee416589fe 0xf0c518831f0cd6 0x248c54881af17d6 0x13c06a8bf504ae) (w 0x219c107c4ff004a 0xe92094c1650252 0x83c1428cc31246 0x13fc094800d004a))) (q (q (w 0x232c0ce41658502 0x41c140800d17ea 0x9f43c881650e4e 0x65a094c4ff0252) (w 0x35aa0b2c079063a 0x67c39d8151063a 0x3545d8897b143a 0xc74688420f84fa)) (q (w 0x114450e871688a3 0x3f406a820f012a 0x9400b8281009e 0x4a627f81291b8e) (w 0x83e55381511525 0x54410789170985 0x3284335420f954e 0x101c1074451863e))))) (q (q (q (q (w 0x83e06a84510c0e 0x190647f820b02b9 0x83c378ca930fdd 0x101c55381510c82) (w 0x4a627f81290c0e 0x97c11184030781 0x2e3c10280591626 0x83e70b8c4502e2)) (q (w 0x1bfc3808adb0e29 0x97c6cf8a150c83 0xe240318247049a 0x367c2e783048f0b) (w 0x100c1e0859f033e 0x1e140358081012e 0x15640038077171e 0x133c727406b8a9e))) (q (q (w 0x22ac4ce8a3902c2 0x264c035800c80ef 0xadc10788ab1b8e 0xd1423486010c86) (w 0x153c2b7804f10ca 0x181c20e84670aae 0x1ae27f80d50252 0x101c0358077002d)) (q (w 0xa7a035c1290c0e 0x8c6e084db1252 0x3401280171736 0xe540f98207042e) (w 0x1ac51f8d87075a 0x15bc0278865068a 0x107423385570a9e 0x1ae27f81290c0e)))) (q (q (q (w 0x81c10c88bd0e89 0x361c2dc830b0766 0x1fdc0b086f1147e 0xadc107806b0f4e) (w 0x22ac2b78643068a 0x13c06a84ff10ca 0x107423484070252 0x181c233854f0c02)) (q (w 0x22641da82b680d7 0x1e9c54a87ee80ef 0x282427a89a6841f 0xa7e54a87d1101e) (w 0xf8458c82c50d85 0x1e243d7838f0c76 0x1d643d487ad0f66 0x14e41b18571053e))) (q (q (w 0x28940ba42c58ab2 0xb8c0d7850b0786 0xc1c14a83d310d2 0x2e7c2e080ff0cd6) (w 0x112c1628345143e 0x119c2a7820f0ca2 0x11a403b84ff080e 0x2614335407789fe)) (q (w 0x2f9c03b81758b6e 0x180420e860900d6 0x4a402780d50c0e 0x17c06081b080d7) (w 0x65a03bc1970332 0x1d400b80d51ae6 0x235437f41af9b7a 0x94436085e310d2))))))) (q (q (q (q (q (q (w 0x87c113832d04a6 0x3f41b281af060e 0x5c0ed800d009e 0xa0c2ab81d7004a) (w 0x4a40358467083a 0xacc20c41af89fe 0x83e2de85c11906 0x86410f88931b79)) (q (w 0x187c107866b0646 0x11ac15d420f81aa 0xb162a885570c86 0xc2e231854b0c9d) (w 0xc2c1aac3550a9d 0x17fc16282b3055e 0xb14107862c858b 0x17fc0358129009e))) (q (q (w 0x9146de420f835e 0x17043358219043e 0x35453b8345119e 0x2e1c06e8c7d009e) (w 0x6bc0358129041e 0xa542158912858b 0xd142dd866b03ba 0x19fc2a34395965e)) (q (w 0x244c040809b1bce 0x19ac231830717d6 0xcfc46785c1143e 0xb141ca81dd0832) (w 0x17fc02780d50c3e 0x37463e800b0012 0x6bc1078b8701c6 0x1eba162c06b0252)))) (q (q (q (w 0x1e9c3da87ad1b76 0x22ec195439585e2 0xed646d837115a6 0x2d440cb81a5123d) (w 0x13fc17083b500fe 0xf0e15f81dd01aa 0x21d220cc20702b9 0xc2c20c83c30b7e)) (q (w 0x379a185c1dd0a96 0x6441ca83f31176 0xf0412280af03e6 0x20404d807d04be) (w 0x35427f8acb161e 0x1df40c343958732 0x6440cb81b1043e 0x2840228db700fe))) (q (q (w 0x13fc1ca8025002e 0x136c662418781aa 0x9400b80a1008a 0x106434481f3042e) (w 0x15bc0c38a3f02ba 0xd541a3830b0aa2 0xb145188865068a 0x2c63e80dd01c6)) (q (w 0x6bc1078b870012 0x13fc094806b04d2 0x212c1494045809e 0x3674411809500d7) (w 0x87459f89071202 0x33241c28a650446 0x5c012857b067e 0x1fb472b879081c7))))) (q (q (q (q (w 0x13fc02280e28253 0x1cba071cbc50c86 0x5763cc87af05d2 0x1e4439382e90f4d) (w 0x6be103843c830f 0x3fa107c21719b5 0x1c1a149cde51c56 0x1fc444087a71712)) (q (w 0x1ed2162c1a50fee 0xd56267830b9682 0x6ba1cac84b0f5d 0x114071820f841e) (w 0xf0e6cf850c81c7 0xefe1df83b30b29 0x3ae20e80eb0c0d 0x83a1f9c8db0a15))) (q (q (w 0x2545e9420f808a 0x5c27f802502ba 0x82c09486d70712 0x5c27f804503e6) (w 0xec44f98cb88857 0x38c10780250856 0x18b45e240e389fe 0x3312071c04f01c6)) (q (w 0x29940d6833f1332 0x8740b881970eaa 0x85c10c820d0436 0x3f400b80d503e6) (w 0x38b454784ff004a 0xc12107c04f01c6 0x2540cf88cb13f2 0x1742cf8227032e)))) (q (q (q (w 0x2cfc2ce859711fe 0x3f41b28a8f041e 0x13c06a8025002e 0x38e0718e2d09fe) (w 0x2cfa107c8ff02e1 0x38c215c2070b5a 0x118e040843481c7 0x11ae20e82810c0d)) (q (w 0x38e07186e916cd 0xd9404a88550729 0x29044b144db802e 0x151e5da839489eb) (w 0x1dc2a5c095060e 0x341af807506e6 0x152e2a5819680ef 0x385c1ac834500fe))) (q (q (w 0x11406a836500ee 0x38b402780fd09fe 0xac006407792fa 0x1dc00b8c630492) (w 0x191416f83b508da 0x13c27f85ff1462 0xafc27a8e2d01c6 0x2df421a40778576)) (q (w 0x340b880810132 0x35427f8c630492 0x13c16f80fd09b6 0xaec15f8e2d09fe) (w 0xe1c424435989ea 0x7c2a7c40309b7 0xe6400680990436 0x318c124824518e2)))))) (q (q (q (q (q (w 0xd641728579004a 0x13fc03b845d08ce 0x38c022804f01aa 0x9203bc2bb1c5a) (w 0xd6617288d118e2 0x86c2a8c1970869 0x9140b880810432 0x10d22b7cc630492)) (q (w 0x13fc0d8809516a2 0x23b447d459781aa 0x6c404a843516a2 0x15bc00b836510da) (w 0x1dc1ac82df01fa 0x13fc022804f01aa 0xaec15f84f51c5a 0xd660cc843480ef))) (q (q (w 0x99400b81b1012a 0x13fc1308221043e 0x98401280fd01aa 0x249c00b456f89fe) (w 0x6c41ac459d89fe 0x1674125825f0102 0x93406a84ff01fa 0xd6610b821f0442)) (q (w 0x65a2cec05f02e1 0x167421a81950272 0xd64012824b0102 0x1dc110821f042e) (w 0x35427f82bb057e 0x1de27a8e2d009e 0x1942ce824b179d 0x2d421acc19702e2)))) (q (q (q (w 0x1e403a81b102e2 0x2e142c78d9c8b5b 0x15ec122837d15ca 0xc1c192821f0432) (w 0x35427f85ad06b2 0x3f408084f5008a 0xac43278c951c5a 0x11a451884650c0e)) (q (w 0x1dc0938123009e 0x36f46ad843480ef 0x1de27a8077024f 0xac615984690c0d) (w 0x93456988bb0659 0x264457a824706e2 0x10d40408da303aa 0x236c03b8e2d01c6))) (q (q (w 0x97c08e432589fe 0x19041aa826913da 0x91c126825f15ea 0x1eb208ec26913da) (w 0x125c6e983599096 0x27b4102811d0102 0x17fc0068269080e 0x75471680e30c02)) (q (w 0x47603b84ff004a 0x22142fd8e3108d9 0x18b416f8e510946 0x13fc01281d5023a) (w 0x1dc1588045009e 0x2d442ce8912823b 0x8140b844658332 0x11a64898247032e))))) (q (q (q (q (w 0x11a227ac0970019 0x6c427a85ad04be 0x11962d681d508ca 0x152a2a3c0950a8d) (w 0xd9470b859710da 0x16b4232801703c2 0x1dc27f804501aa 0x13c08e80fd064a)) (q (w 0x23442a3454b9c5a 0x65c183821f044e 0x5c0f083651c2e 0x3f42a585ad08ca) (w 0x35427f8325023a 0x1dc7168045009e 0x7cc6d98016823b 0xc74006885303aa))) (q (q (w 0x782192c1c517ea 0xc940b58e09199a 0x1dc08e827d13b2 0x1f2203bc0451c5a) (w 0xf1419787c3149e 0x11b42fd864d057e 0xe1a08ec4ff13e6 0x474518857908ba)) (q (w 0xbfc20183c1068a 0x2aa412682210446 0x13fc5ee82031b62 0x153a192c91301aa) (w 0xf16110822304be 0x236c1b8850b12dd 0x136c1e98403145a 0xf1421e821d0436)))) (q (q (q (w 0x291432782bf1972 0xfca1b8c0d509fe 0x61c23484659b3e 0x30427f80d501fa) (w 0x15ec1be843d0436 0x245c3845d06e2 0xb419281ff0c5a 0x77c01880070732)) (q (w 0x8c014804f01c6 0x151e022807703c6 0x367c28583551bbd 0x138c0a68293058a) (w 0x10f410d80c10a8e 0x15ec1be84ff0c86 0x245c3845d06e2 0xb419281ff0c5a))) (q (q (w 0xa401880070732 0x1dc0ef81e30046 0x151e027804501c6 0x367c32083550a15) (w 0x138c0a68293058a 0x7fc0048b8708ba 0xa4e27f804f00ee 0x3f40c3819708c9)) (q (w 0x934110825f0526 0x35427f857b0a8e 0x11741b886431c2e 0x7fc3168009170e) (w 0xc40038399064a 0x13c071802d0046 0x77c0f180291226 0xfca149c04500ee)))))))) (q (q (q (q (q (q (w 0x35407e818708d2 0x2bd410d800909fe 0xa4c13086c907a6 0xe6419281ff0c5a) (w 0x8c0148031000e 0x38c0ef81e3005a 0xd560278077008a 0x15041b385310921)) (q (w 0x1a6c1f9c8270a86 0x1564285850d085a 0x101620287ee88cb 0xf4c1aa812f08ca) (w 0x21b40e886c90736 0xdc4321829304c2 0x2e1c316845d0c5e 0xc41cc832503fe))) (q (q (w 0x2401680230052 0x7140ef81e3000e 0x11402784ff0896 0xe520e8c07701c6) (w 0x125c2ac8359160e 0x13fc0128b0f0102 0x1cb20efc0e303a2 0x77c0ae8735160e)) (q (w 0x77e2ac807701c6 0x5a149c4cf092d 0xa4c0408095161e 0x21b420282938a16) (w 0x74407184ff03be 0x13c03b81ff0c5a 0x4bc149818683bf 0x1dc0e884ff03be)))) (q (q (q (w 0x128c286818683bf 0x7fc31684ff08de 0x2e1a149c077009e 0xd84233809b0016) (w 0x5040d28403070e 0x31f42ce414189fe 0xd560318398864b 0xf04201809909e9)) (q (w 0x13fc19f807f01d6 0x26420140eb81aa 0x119c1e2838719d6 0x2d4409d80f3170e) (w 0x35407583450282 0xc9456584a3008a 0x13fc0128b0f06aa 0x18b432180e303a2))) (q (q (w 0xed4027807703fe 0x3ae07184ff057e 0x26a093c1d1024d 0x3f40a0c0090016) (w 0xd860d8835596a2 0x10740cb80dd0c0d 0x26412284f50432 0xc9406a825f00f2)) (q (w 0x22146cf81de86e3 0x9840ca80eb058a 0x7fc3168221043e 0xc941b8836100ee) (w 0x13c09381d1161e 0xb12075c4ff01aa 0x77c1e98e411b3e 0x6540cb8139110a))))) (q (q (q (q (w 0x3ac12282190436 0x2c3c192837106c2 0x18b40e880d509fe 0x49c027807703fe) (w 0x3f406e8e2a81d7 0x32e423081de858b 0x23ec22e821f044e 0x61c5a88c7d170e)) (q (w 0x7fc31680d50362 0x94162812700ee 0x49e02784ff01d6 0xf840ef82931971) (w 0x49c436818702ba 0x7fc31680eb004a 0x3ae03b804f09fe 0x13fc0d881650359))) (q (q (w 0x13c16280eb01aa 0x367c3bf8344824f 0x142c1e985e30782 0x82400681290732) (w 0x5c0f982170436 0x4a646d8e650606 0x23020b2c50b1549 0x6b61e985e307c2)) (q (w 0xc1c10f8aa502ca 0x49c70888db0252 0x11406a84ff1af2 0x3ac235807701c6) (w 0x1c9a093c04f058a 0x389c00b41298b36 0x67c0b2c081012a 0x49c0a880eb03a2)))) (q (q (q (w 0x1cbc2cd8798824f 0x136c08e857883bf 0xbfc20183c1107a 0x26c013801f0056) (w 0x88410f825f04c2 0xe6421e824b049a 0x9456582570406 0x13fc0e880eb024e)) (q (w 0x38c022804f01aa 0x3144359407780ee 0x377c28540e39036 0x4761458d8081d7) (w 0x2d62093c1611bb5 0x7fc30f83e70b7a 0x74603b804501aa 0x16f42b7895911a1))) (q (q (w 0x1dc022804f01aa 0x25620e8c1d11c5a 0x91a12bcd5f044e 0x87c10c8dbd08c6) (w 0x1eba149c3230517 0x72e3d387ad0396 0xb1470b81971b6d 0x91c012801703c2)) (q (w 0x874022804f09fe 0xa4c33582230452 0x72a027c07701aa 0x13fc0e880811096) (w 0x13c0128e2e8397 0x87427f81cb048e 0x95c149866b0446 0x2f3a027c07701aa)))))) (q (q (w 0x13c08082b118e2 0x354149866b0446 0x20bc31d404f80ee 0xba439941cb8c7a) (w 0x61c0ae81cb0f3a 0x1824512815d83f2 0x1dc0ff861f008a 0x72e02781d109fe)) (q (w 0x1fc43fa882d13d1 0x1b140648b868527 0xe9c2d58a95080e 0x17a451a89a70a6a) (w 0x563 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(8,2028458857761755621914343507148810),(11,1425454),(13,9298280512273448853643),(18,15033811097),(25,59848248285541806252294279),(27,14362787926),(32,4706088545755149215794972631105670),(34,133606166773975),(39,8966171586394890649783),(45,66497229585940075653529739),(53,69520097636370897739046926),(57,6493974573458757107851),(59,138554774405335),(69,7248633898),(70,1080963975791575094),(72,1062978718367301770),(78,11678122127),(79,1089999758523105306),(89,7584178193),(92,11878653990),(101,563016481593196636),(105,15053052125886106181698),(106,16309264599),(107,7932924208295196278922),(109,8117414157133615882380),(113,9298240005718076784654),(117,1134986277444780048),(125,1062978719843836079),(133,9335174029561080512725),(140,9334899240155895832593),(142,282270278373169389826809610246),(144,65289927305000408371634311),(146,8523220017002955939900),(147,68726658179131),(148,1008889885857603610),(149,117657945956491),(158,36558171682005433899783182154179158156),(160,9866182799),(169,2028458864109022075338154135601158),(172,14351864159359312551942),(174,5030631862445970854626665773826104),(177,8194393096125310396387571234308130),(178,12550717455),(182,12483526811),(183,9187568552323835166896),(186,139103993348316),(190,102264245534735),(191,534852967607865303783185719431),(193,73450582465323217091780786),(194,103366643818650),(195,1008908583327432800),(196,7181443089),(199,56825306493165181198278796),(214,76171034552863509212569681),(215,1058472368484516015),(225,1819509228529057826),(227,14942159963120948363279),(228,255045873673483133110011969546),(229,8966171586394890649752),(231,1121528814138532023),(232,1094507215770542266),(233,10847144912192706764806),(239,1080963976328511514),(243,96768768655386),(244,34760307077106081101725702),(246,1080966727188471920),(251,9298212957725321977899),(252,74962256289192566078259256),(253,481918149437112331),(254,1342104577880973322),(255,1099011914909302966),(256,1342130966965346314),(263,1058470169729523858),(280,68723839295535),(281,3288653839),(282,76473413581746698580353207),(283,1053968771003842574),(284,846779546095403034),(288,6936818041613878354063),(298,62129386676241),(299,139104933011676),(309,30225580753349874091950114),(311,68723839295538),(314,11289668611578937106450),(315,757653760826863226768471777298),(316,96768432914478),(322,129207784399023),(323,133055068422323),(325,12685099164),(329,74962256289213461228847200),(330,139104395854013),(331,1116994966062047287),(335,594281945592690945731332735035),(336,62129386823697),(338,1094498968627724434),(344,22199076354370845472014377323238621363728409968699),(348,1099011914909532372),(355,2398342472200115019817),(359,2332724718724998253256490438705158),(366,1094477526137757862),(372,3959873561),(374,100609676402705),(375,837753097467387918),(381,5771886639),(386,131953878499355),(389,138550948364305),(392,133599051866141),(393,842270998262194232),(402,1094498966748487823),(414,8966176093294126874833),(422,6241755206),(426,544757696257672149703024836751),(428,128655343566862),(434,15032909871),(436,65288156192370657376403591),(442,7416487435122425118868),(445,1135044011537080521),(449,66800678634040638034854036),(457,68727195131991),(458,131953878499342),(462,842269348994752568),(464,109413756493959),(465,11419275138694105665279225301307527153371190722594),(466,1080992568462934112),(468,65289816507427531120648328),(471,14832722058),(472,129207784546474),(478,10470154304),(479,129207784546445),(481,131951059804248),(499,1139547061341700272),(500,33853797224871843798065186),(501,517946396431958042),(502,15905677354),(505,2434146675099495572848423263846424),(508,8486322025807343648902),(510,1058470169864003754),(511,6752183933048570896398),(514,1053965467771469904),(517,139104597450984),(521,1080992568462934108),(523,132506990280785),(524,1094503917570875530),(531,15704358979),(532,9187564044322335940742),(533,15772434607),(538,12483526670),(539,73449143452635238231269527),(540,1121529362283692178),(542,1035927981665935530),(543,134156727894237),(544,11476492386),(545,1094478076094898315),(551,53332488675354),(552,139102986395826),(559,1094503914685292727),(560,1062946278747152465),(561,12483526799),(568,112434676557185976996888658),(571,1139547611365736648),(572,8560329690579020923014),(573,1062978718702846090),(584,2434136767347830231678982132613144),(585,1139547609688015048),(587,138550948364302),(588,12483526678),(592,9298194926833534427207),(594,9187564043226314358984),(595,116004383023126),(596,75263491412736369298186390),(600,1121523314298642585),(601,6493974576207536177288),(602,16175161519),(603,1094503917570973871),(618,12415672380),(622,274750367286599718),(623,247607957531442168560718463002),(624,66498779342142890883367052),(626,9335174031208602861721),(632,8707705472689995227281),(633,123314123386405014953541657),(634,788210208870621318),(635,1040432681273663534),(636,1040432126820360252),(637,828762948696744074),(638,132506923434129),(651,139103993028762),(653,14362820694),(657,194620672491619),(658,194621209362531),(659,194621209395299),(680,66497856892330522419757070),(681,65289410557456870878118033),(686,9187573055923462873297),(687,53332488675387),(688,299613227610234533880162320418),(692,5756032705081943482384),(693,563016481593196641),(694,8597223194669492920498),(699,1121530463808970968),(705,563016481593114706),(708,6936818038314068230282),(712,544997684231815238),(718,102264984453263),(721,153825742750172195952898288657786420150278),(724,8929264580848835149969),(730,94012204007450),(740,6510272537),(741,56825417187140972361957516),(742,98416760938639),(744,833264349032538255),(751,1121528814205796553),(757,1094478076094898330),(758,517972784442589210),(770,1058448728581857422),(777,757657087291571744494617780242),(778,14942254549158483615750),(779,102815746990107),(780,62128917159984),(781,8892321549808993648779),(782,66524816048183),(792,1121528813870252141),(793,571964872399149121081144975408),(800,1135009370342817808),(809,132502963167313),(810,309519770608064546719953993776),(815,794701),(816,129204428857510),(817,63228831531095),(822,626472924513770026206316077244),(823,14351864145614343323654),(824,6494042076869860474895),(825,14499438098204019736582),(826,14647012050793696149510),(827,1747451634491129890),(828,14942159955973048975366),(829,15089733908562725388294),(830,1842027226665910306),(833,2269453),(834,10220333918252827754502),(835,118477903405421912725274630),(837,14027415695),(838,7181443101),(839,1805998429646946338),(840,15772238001),(841,3187043),(842,846779546028261515),(844,9335043359741414219832),(849,96218407903247),(850,34458075451054643992657938),(854,307039355139028688265290203164),(855,3350845),(856,3959660558),(858,3187015),(859,14647165200672710262850),(860,9335174030110903435477),(861,14942313105852063088706),(862,15052993570294320398402),(863,1090000867430719627),(864,131953878499375),(867,30225580753343826241011726),(869,8523350641186648252554),(870,122408203798455938494070850),(873,56631426211878),(874,139104597450940),(875,15772434634),(876,20771641885506027784754795814830170146),(877,132502896591014),(879,68727060889677),(880,3959808022),(881,8634112177563386011744),(882,47834259341382),(883,122407429021691294629068866),(887,58830785011792),(889,102266997989527),(893,14026547292),(909,32040223802814887316750346),(924,1237006),(938,129758144512209),(952,73450582433781526690152601),(955,4612194984014522097711),(956,123616834470152191827386402),(957,1053965464550113294),(960,562985691508981786),(963,1067474068704567444),(967,63228831522838),(978,9150548933144977547322),(1041,131951059410991),(1042,62128917135430),(1044,7674638262215566803080),(1045,963833548081987606),(1048,1117024659184558172),(1049,483350),(1050,103366643605651),(1051,6899883972134162595865),(1052,62126769504273),(1053,1094503917638443206),(1054,119311441690777),(1055,544999334170386520),(1056,8117414155484147122321),(1057,247613398103517356856889901090),(1058,824194469963718682),(1059,119311240405195),(1061,483342),(1062,1058448728514674830),(1063,2028404384167974967734208441761807),(1064,828762948495417479),(1065,1094478076094898346),(1066,62126769504303),(1067,1080949679992873053),(1068,1080949679992578107),(1069,828762947153240211),(1070,828762940777127962),(1071,1044962122311057582),(1072,481917598943272974),(1073,4464621021529241034800),(1074,1121523315976626377),(1075,1094477525801844870),(1076,132505379938449),(1077,562985691509096496),(1078,136905372631185),(1079,109962371203209),(1080,1035930174715650106),(1081,9150593966942228054066),(1083,1062978716488294539),(1085,96768768565387),(1086,16980541611),(1087,68723839295544),(1089,1121529913046376658),(1090,1121523864993988761),(1091,1121523865665069209),(1092,1139547611231568050),(1094,102814874558598),(1095,517967839056322615),(1096,139103322218696),(1097,1040432131049119914),(1098,96768768458891),(1099,76171182126781460782907439),(1100,1040432131183337622),(1101,1121530462063755417),(1102,4462667441652123926058495919726737),(1103,14315123807345938333762),(1104,6936818046562217615494),(1105,1139547611231617208),(1106,3154329622),(1107,1058448728581857446),(1108,8302025739450220486801),(1110,1094504467595583658),(1111,1040432131049119886),(1112,623997044066228352080598138960),(1113,1139547611231748312),(1114,8486466123397393989648),(1115,1044962120432017583),(1116,1040432130981970062),(1117,1134992872366907451),(1119,9150422813660022513722),(1120,1135039063197450352),(1121,139103993299101),(1122,544997684231585830),(1123,14832328853),(1125,123155772080155),(1126,842269899086766219),(1128,1117025214578606256),(1129,1135043455740936289),(1130,483375),(1131,1135035761441079388),(1133,138553498763357),(1134,15772238013),(1135,35737886384145),(1136,1135039055814598703),(1137,131956428898385),(1138,6510280721),(1139,544999333096259609),(1140,1053908840372183095),(1141,563016481592983602),(1142,12684107832),(1143,136349642858551),(1144,9150639005139001606187),(1145,136905372786896),(1146,463901001343385614),(1147,563016481593065532),(1148,5838954551),(1149,66497856892333821424468114),(1150,463924642386993199),(1151,129207784136843),(1153,66524816007216),(1154,544997684231733304),(1155,129207784398987),(1156,139102985822269),(1157,109962371137673),(1158,517967838720778295),(1159,136355885498585),(1160,72539681625894416395173928),(1161,12685009038),(1162,517946946456313882),(1163,1135035756072149085),(1164,139104060145781),(1165,517972787932512298),(1166,76171182036743006830395448),(1168,463901551636135983),(1169,102816082436235),(1170,1117027414004564156),(1172,1080959577744744497),(1173,1080943079768596527),(1174,102816619356307),(1175,132506923581627),(1176,563012083009585200),(1177,702630265642000443),(1178,1121529914053157089),(1179,138550948364335),(1180,9150670557827942711496),(1181,136904298930380),(1182,6752183927553227538483),(1183,129753781198912),(1184,14757656497436332810258),(1185,9298280542513307254996),(1186,623996742129952878801927929912),(1187,1053968764360220736),(1188,9187577558973267247304),(1189,6899915550115495207051),(1190,8486326530506415587462),(1191,132506252378321),(1192,1094477526070509718),(1193,1094477526070542490),(1194,222108463186019),(1195,1134990677303287855),(1197,133605831188693),(1198,463924643125338182),(1199,62127104729102),(1200,5838684185),(1201,1094498968359362743),(1202,563016481593032760),(1203,1117025214511497391),(1204,30226244881179669325561862),(1205,8929061901822569136274),(1206,127007620407462),(1208,16980541660),(1209,68723839270941),(1210,37783396497502685851615297),(1211,1094504467595583690),(1212,9298095841595022508138),(1215,1121528813870252208),(1216,68009751991577410062631048),(1217,247614305056154502556540813318),(1218,129758144512189),(1219,123709622419609),(1220,12415672368),(1221,7181402141),(1222,1040455773099319471),(1223,7181451306),(1225,1040427732666998930),(1226,213009),(1227,4464621029226963206169),(1228,62871522110311706454532236),(1229,69520171445886089958613126),(1230,385050),(1231,1099011914909311159),(1232,126455515504777),(1233,138548935098415),(1234,102816686727334),(1235,62129655578721),(1237,63227824889878),(1238,130307900326090),(1239,116010826260627),(1240,6457081085311338004614),(1241,63227824889926),(1242,237590),(1243,5838954521),(1244,8965964399368870273158),(1245,180241),(1246,48384350666807),(1247,1040455771018903687),(1248,56630755123222),(1249,5838921754),(1250,8120967241),(1251,1094484123408851079),(1252,124802355322962),(1253,797233348828725264),(1254,30790016974873),(1255,13623754766),(1256,1053968771003842607),(1257,1269782),(1258,9187577559523492823249),(1259,1094477526070321287),(1260,133603213631642),(1261,8389402712),(1262,8929278100446426693682),(1263,131957033476281),(1264,391858252591349782),(1265,1237051),(1266,74962367014719950362837190),(1267,5838921742),(1269,136349106503695),(1271,6973711533054597242934),(1272,544971292731039759),(1274,47832514355250),(1277,68009752032120252874825873),(1278,1035929081647349934),(1279,1040455772025577647),(1280,9335115480016877265084),(1281,9187451394952519974969),(1282,8966176093294126874824),(1284,6174687291),(1285,139104597278907),(1286,130299712045153),(1287,8966176069101917806726),(1288,75264561580639609889235120),(1289,56630755123282),(1290,5369315345),(1291,544999334170198057),(1292,136903761952921),(1293,1044962122311319761),(1294,237582),(1295,9150666051479267770566),(1296,96768768688167),(1297,9187573055923462873301),(1298,136351656902713),(1299,1044959372725772352),(1300,95664424542282),(1301,8389402704),(1303,63227757674522),(1304,9298276039463033012434),(1305,936852637080494216),(1306,7584096348),(1307,14831984737),(1308,138550948364315),(1309,1040432681274704047),(1310,1094503917571096746),(1311,133606435250378),(1313,6493974575108494336139),(1314,132506721837198),(1315,544997684231815255),(1317,1121528813467541680),(1318,66524816048153),(1319,8389533793),(1320,6510166033),(1321,14026547288),(1322,1080981566031528019),(1323,132505110683753),(1324,132506990543019),(1325,247613398103517356855681761295),(1326,9298280542513307295960),(1327,76171514204273961841959128),(1328,73752592536779443454320793),(1329,1121528814205984976),(1330,129758144512204),(1331,2535600816102142132265419658395682),(1332,15089733922307694616582),(1333,68727597441077),(1334,68725651284021),(1336,1116971876116463632),(1337,1139540460714074192),(1338,117269494144196338226946082),(1339,127008761258150),(1340,563012083009732650),(1341,1035945567408619534),(1342,6174687261),(1343,119302850658359),(1344,563013732679901276),(1345,9298280542513911234761),(1346,237585),(1347,12685090881),(1348,35737819283481),(1349,101167352135815),(1350,2028448957264014187361744988528646),(1351,15772434619),(1352,116560246309013),(1354,7181320251),(1355,35738087784477),(1356,63227757641750),(1357,7181402194),(1358,9150422813657874776121),(1359,1823994135250690054),(1360,15772024847),(1361,123709890822301),(1362,1008906382290452540),(1363,12550815898),(1364,132503769145519),(1365,35738087759897),(1366,139103993299146),(1367,122105197422654854925770786),(1369,581901642305997168734142685359),(1371,8302007725051442626717),(1373,1139540462862295197),(1374,129207784398986),(1375,5838921757),(1376,139103993028785),(1377,133605831123122),(1378,1135009367189069871),(1379,32040297801453765893636102),(1380,1040428282691068039),(1381,15906234534),(1383,15089828501748159987722),(1384,129204361502862),(1385,9298240005713512890427),(1386,8389484573),(1387,9187573055923462799573),(1388,2028456387322249135360833805762570),(1389,68723839295536),(1390,968374537145409671),(1391,5838675985),(1392,72846377854976078946623630),(1393,11878801464),(1395,8965919329282165276698),(1396,3689745179342975287318),(1397,132506654998729),(1398,8965959894120512315530),(1399,11207565354),(1400,5838708761),(1401,616566985868155841590272065680),(1402,132502896590990),(1403,63228093325341),(1404,8389279773),(1406,563013182588420181),(1407,98414076256338),(1408,63228093325338),(1409,101167352135706),(1410,4612231007314788229180),(1411,563012083009781840),(1412,127558852329543),(1413,103366642786331),(1414,65288746488181016082055303),(1415,11745411214),(1416,117659959230478),(1417,792729753094414482),(1418,1058448728513847352),(1419,563013732679901244),(1420,12027736550504988753992),(1421,247614305093043486554576797702),(1422,30226355602178159979806738),(1423,139104395952285),(1424,1269777),(1426,2535581007851665260734022372622370),(1427,30226355602178159979806743),(1429,66498742345056558871937164),(1430,110016824881923523581935690),(1432,14462706768234112671750),(1434,129758144512221),(1435,1058470170870497418),(1436,15089733908562725429258),(1437,7584096344),(1438,391858802280054798),(1439,129207784259722),(1440,483345),(1441,72846377854976078946623658),(1442,76171477315286115515269330),(1443,1080963976328511535),(1444,139103053611165),(1445,70427603630808318149271692),(1446,16980345009),(1447,103366643761299),(1448,990879889489084564),(1449,129207784521915),(1450,48384350699527),(1451,963849490866233370),(1453,8929066404873044705419),(1454,91812442529806),(1455,62870636662092568835793031),(1456,1058449279075721355),(1457,129207784415402),(1458,4612231016109069262889),(1460,1089974476467519658),(1461,139104395591837),(1463,30225285546890751952355338),(1464,139104396075234),(1465,8929260061856649109678),(1466,842273746773524627),(1471,623997044361407791259610415304),(1472,1117025214578606255),(1474,98416425255046),(1475,8966135548799832473746),(1476,563012080190840849),(1477,1040432681274695830),(1478,3689646088054666289186),(1479,8523413684433464967302),(1480,828762948562706598),(1481,522480784532529207),(1483,14351864157160289263626),(1484,534850550051387489403358281862),(1485,127008760782983),(1487,16980222109),(1488,53198639705774138227523718),(1489,14026924169),(1493,56630687957006),(1494,62129386684433),(1495,385046),(1496,3691372569),(1497,1008906382290452527),(1498,62126769537071),(1499,1008885488952279121),(1500,48384350765111),(1501,1171482),(1502,544750442702745451429784289418),(1503,5838921775),(1504,1080966175620202523),(1505,132506923581610),(1507,571996610354779223037291446446),(1508,1425434),(1509,1425563),(1510,103366643794090),(1511,1425430),(1512,1237039),(1513,62128917135374),(1514,56630687907854),(1516,19949416053143155257720838),(1518,103366643810479),(1519,1139547061408850107),(1520,1139547061408858300),(1522,824256600088977543),(1523,1135043461848514738),(1524,6510313489),(1525,136351858450599),(1526,1040455773099180166),(1527,1094503917571063974),(1528,126458199072832),(1529,65287897906419076631494682),(1530,12550643851),(1531,1139543759182545066),(1532,121510397894802),(1533,117660160016432),(1536,102816082509966),(1537,138548934877277),(1538,1117025214511497392),(1540,8560262142083443261511),(1541,7181303878),(1542,7181303822),(1543,13355270158),(1544,73146875099735434166681735),(1545,9298240005718076661856),(1546,1139547611231781052),(1547,30226355597674560419545094),(1548,1058470169796796554),(1549,123709286932626),(1550,1040455770549117063),(1551,123709286916241),(1552,96768768532615),(1554,1139543212715114672),(1555,1121528814205984944),(1556,132506923581615),(1558,9187559539076259971256),(1561,121506505072786),(1562,96768768688143),(1563,7181402138),(1564,788223404418801720),(1565,8929278100996183343247),(1566,963886882651439303),(1567,544999332425162777),(1568,6863017556168821358738),(1569,1121524415823773900),(1571,8929278100436763017254),(1572,508963388580306958),(1573,9150548930945954291766),(1574,995358745406431261),(1575,136355549880529),(1576,138554169589835),(1577,139104395854000),(1578,8597218681173656813710),(1579,131955691233424),(1580,534854176644378894203255701640),(1582,8121000024),(1583,8929233021562488823895),(1584,1094503367748239538),(1585,96768768655499),(1586,14361845782),(1589,1121528813870317752),(1590,517972787999858726),(1591,1134986279256858705),(1592,130303940485286),(1593,57181517570086),(1594,96768767614991),(1595,14027415690),(1596,1035913683047768091),(1597,1135033558256771143),(1598,133605830647955),(1599,8965941876972687024262),(1601,1117024664487215270),(1602,9298276032309361516649),(1603,134700376170642),(1604,47832447180817),(1605,9150639029324163661929),(1606,9298122849998177460310),(1607,9298249001915302977622),(1611,968375087236792473),(1613,6752183906659150979086),(1614,63779392733271),(1615,1139547061408899260),(1617,1089950282312196177),(1618,842273747645841542),(1619,1116978477884440669),(1620,9150404784419448447030),(1622,63227824889881),(1623,544999334170386488),(1624,500184299868763656465291255862),(1625,123615100178949695544115210),(1626,102815746990234),(1628,1121523865061081240),(1630,112434676557185976996626482),(1632,544998782669103126),(1634,131951059394602),(1635,101167351849095),(1636,136903225057464),(1644,1139547061408465073),(1647,1040432681274720431),(1649,170161290386944800003175935223805742743586),(1651,103366643802259),(1652,7181402171),(1654,117657945169943),(1656,8929233021562958790748),(1657,102265050841115),(1658,963872585039691799),(1659,117659959230487),(1661,1053942373731975182),(1665,4966629423),(1666,56630687907887),(1667,47832514355238),(1668,16616688715105562351234600718490025990),(1669,94019451748399),(1671,35738154885145),(1673,3221610534),(1675,5111721881337825933207185560600721),(1676,1085494517279621265),(1677,123157785346095),(1678,123157785346062),(1680,1062952877964779659),(1683,1099011913835569335),(1684,130307631538351),(1687,123617277192009961460531234),(1690,1040432681274515591),(1691,837770698042949747),(1692,7932924207195684651159),(1693,842259452384067718),(1694,282280555275775397087943393307),(1695,37783396483986936012668976),(1696,1058442681200550027),(1697,1058470169058599051),(1698,1040455773099180175),(1699,824255500577259655),(1700,247607957310049706232072331270),(1703,1121530462734844057),(1704,94012271190042),(1708,1080992559939502094),(1710,4381530368342877992108297727049862),(1711,1139547611231649980),(1712,6510215197),(1713,101167352037423),(1720,1116992773616238712),(1722,8965964399369407144070),(1724,15906332826),(1725,63779392643122),(1728,282270278373146871828672757766),(1732,129206375235754),(1733,62871559003796005113151628),(1734,1121530459982667868),(1736,102814673125422),(1737,1094503916228755635),(1738,136905372786877),(1739,1094477524124123270),(1740,129206375235771),(1741,1269911),(1743,131951059804241),(1744,68727194968093),(1745,1425423),(1747,544983388030165042),(1750,75264635291046463315312792),(1752,102816082436238),(1753,3154460710),(1754,5838856217),(1755,12483526703),(1756,53331682877454),(1757,563012083009724476),(1761,100066027552782),(1762,16617114680374698255545491563479261207),(1766,960679253106959632739512737826),(1768,1139547057717436570),(1770,5369282607),(1772,1135039057962598448),(1774,385053),(1775,1134986277444886544),(1776,131951865233455),(1779,10469507086),(1780,10469507119),(1781,9298239962826452434991),(1784,1139543212648169617),(1785,1090000315057922230),(1786,131951865233435),(1788,6936818045460759527558),(1790,6510190618),(1791,1085470326345908305),(1792,7584096285),(1795,9335043381186522202257),(1796,10470252679),(1797,129207784399002),(1799,1237135),(1800,842261101785858196),(1803,12483518599),(1805,102266795638811),(1807,66498779112442267255906444),(1808,5838684179),(1809,63229100089386),(1811,102816082608270),(1815,1116993324043141270),(1816,128108541304966),(1819,9187564043226314383574),(1820,534854175943384603354314457224),(1824,1085481871218172070),(1827,8301872591221211742263),(1843,68727060914274),(1844,1053965470590435386),(1845,1085463728604979342),(1846,1085497266058682513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084043 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7e1588335053d 0xf3c405823307e5 0xe9c14f8367138a 0x10b41f089a70baa) (w 0x124214fca351676 0xdbc158c7d70cbe 0x1e22162c5330c6e 0x10b41624297852e)) (q (w 0xb1651a8b3b053e 0x1e643e182cb1031 0x137a162c297058a 0x2064182863b0ac6) (w 0x1ff43b387d30f86 0xd860fc88070f32 0x1e543df816109bd 0x32bc2b387cf0ec6))) (q (q (w 0x14cc1b782b10a66 0x2cec21681f9053e 0xa4c1628361146a 0x194422581cb025e) (w 0x7fc30f80450c12 0x74427f8077009e 0x13c06a8174809f 0x35412b404f80ee)) (q (w 0x2734390417580ee 0x289419581cb8f16 0x265c3e141d1804a 0x1eec3df87c70e42) (w 0x1c720fcca25065e 0x1e720ffc72b1242 0x28940ff89cd11ce 0x38244cd41ff90e6)))) (q (q (q (w 0x18240ff429382d6 0x9f418f80170cd2 0x7fe012845104d2 0x9f433582230879) (w 0x7fc228831f0406 0x11403b804f02ea 0x662022c0d509fe 0x2852027c0fd0362)) (q (w 0x1de3f88707176e 0x1dc1e1846f0241 0xe241cb8343009e 0x8843488bf5141e) (w 0x12d45ee829304be 0x35414085fd09fe 0x1de13e80450a56 0x24e4090c4ff03f1))) (q (q (w 0x19c63b8397067e 0xc0c12682230d22 0x72c12981de82eb 0x5d46028a250242) (w 0x14ac03b8025002e 0x11413e826909fe 0x59203bc30302a2 0x236c0cf89b903b2)) (q (w 0x97c1d28d9f0a16 0x14a45e68bdd1552 0x17e450584ff00ee 0xc0c0a880d5008a) (w 0x142c4ca8dde80ef 0x142c50a8dde8243 0x367c0904165871e 0x13a090c25f074a))))) (q (q (q (q (w 0xcfc1a189490946 0x1a441498067072e 0x97c11081210a52 0xa0427f8bdd1552) (w 0x1142fc8a0b04fa 0x1dc181815101aa 0x16641d98396809f 0x2f2202cc22900b2)) (q (w 0x13e1818151009e 0x28ac3cf89cd0e69 0x178c43983d3144a 0x133c0714077984e) (w 0x13fc5a38095146a 0x9400b80771766 0x80c10e82170a56 0x9a427f804f0416))) (q (q (w 0x1142fc8a0b04fa 0x3634418404f81aa 0x13fc46d82e1154a 0x34491841280ef) (w 0x9448982450052 0xc1c13e828100ee 0x282c46d821f05f2 0x13c18e80d50bf2)) (q (w 0x74203bc04509fe 0x309c2f185e11686 0x9f4134852b00ee 0x89c10f82f9060e) (w 0x1de27f8045009e 0x15ea090c8d11061 0x125424f88470bc6 0x2a94090864d0c96)))) (q (q (q (w 0x23740d7802505c2 0x89c46d80770a52 0x13c183831d043e 0x13fc2fc827d1416) (w 0x2a9a027c04501aa 0x244a03bc04f1796 0x80c17f81219776 0x13c553815100ee)) (q (w 0x1c3467486fe809f 0x6240b087ac80ef 0x285203bc077132a 0x133c6ef838f18de) (w 0x6ba03bc077122e 0xbbc3c441758a52 0x118c48941cb9096 0x383c23641d18646))) (q (q (w 0x17dc41e82470a9a 0x19a42e0821d1596 0x13fc01281d10cd6 0x354022852b009e) (w 0xd620e8c0d5169a 0x190404483951262 0x59440a41df9b3e 0xe946cf81df02cb)) (q (w 0x77e126826104be 0x5962308a2b02c9 0x59420284170749 0x178c609858682cb) (w 0x7e63f7838f07a6 0x5840fc86710ef5 0x1fdc3d387bb061a 0x65443d800c83f3)))))) (q (q (q (q (q (w 0x7fe0d2807901b6 0x77c0fc81ad0a15 0x59456481ff11b6 0x6b60ef852b0a3e) (w 0x2b2c0ec81ff0869 0x14ac06a81df035a 0x7fe04084ff004a 0x39a2140c38f0b0d)) (q (w 0x91c04081ff1096 0x77c06a81ad043a 0x114027802503a2 0x399c1ca41ad89fe) (w 0x15242f080e306b2 0x89c48982450102 0x7440ef81ad0432 0x13c022851f0a56))) (q (q (w 0x2eda071c4ff004a 0x6b61ca83cd17a6 0xe240d680890c81 0x88c10f86910cd6) (w 0x5d425a824d04be 0x35427f802501c6 0x6b2071c04f008a 0x19042cc83890112)) (q (w 0x98410b822303be 0x10d458985ca835b 0x8a412380810282 0x5d40b28227043a) (w 0x6b60d881ad02cb 0x1ac29480771a35 0x1140d68017012a 0x1ae27f80e3009e)))) (q (q (q (w 0x13c03bc0950395 0x59400b41ad81c6 0x6c4035824d035a 0x38c027804509fe) (w 0x2cec27f8d1c80d7 0x3640b2c46d08de 0x59206cc395083a 0xe5406c819701c2)) (q (w 0x10d406d80af0bca 0x1524114822701aa 0x13d420e8acb0a9a 0x2b24027821d048e) (w 0x11412f81750a56 0x2bc06d40d980d6 0x2b846318219001a 0x178c03c85491686))) (q (q (w 0x14ac56484350bc2 0x31445e940af84be 0x594733835882cb 0x364057839503f2) (w 0x13c28f80d509fe 0x114035825f02ea 0x3661868d0e815f 0x1e5a0d6cdbb0e59)) (q (w 0xc340d680d91b76 0x6c673387ac835b 0x6b43c582e90e41 0x263c40a41ad8362) (w 0x1ebc093880e8397 0x29140fc81cb035a 0x91c2a481f3043a 0x13fc05780810492))))) (q (q (q (q (w 0x14ac02780e30a3e 0x114035825f02ea 0x1ac03b801680d7 0x572035c0e3009e) (w 0x199410f860907ce 0x13fc29585b70cd6 0x1f0a03bc0d504ae 0x2cec2ac86090816)) (q (w 0x123431f863d0d32 0x1ecc174879c815f 0xb1c2c640af815e 0xe3c481816109be) (w 0x1c64391871f0e66 0x1cb439487210e3a 0x147c03b8529015e 0x1ac0228257144a))) (q (q (w 0x61c06a804f01c6 0x1ae02784ff01c6 0x88c2958a3b179d 0xc8c24c40778b6e) (w 0xadc08080770cd6 0x95c17289710bf2 0x97c38a407781aa 0x2be04a8089002e)) (q (w 0xf4c63783e112f1 0x93456d80af079a 0x38c56d87f681c7 0x294432040e3849a) (w 0xbec3dd801704be 0x934348838901c6 0x13f437f40e38b02 0x28d41e983e30f5e)))) (q (q (q (w 0x38c55041278a16 0x133c09340e39096 0x112c07187a70f6a 0x14ac03b84ff01c7) (w 0x2544578016824f 0x2b6c425824d0102 0x75c0ef81e682bb 0x57417d801702c2)) (q (w 0x21b424a8ad682bb 0x13fc225815c82eb 0x1ebc0ba86fe82bb 0x1eb43d981b10312) (w 0x576294851f02ba 0x309c04081651035 0x34a40eb81df0492 0x57449b8821002e))) (q (q (w 0x28ea0aec52909fe 0x2b14582416583be 0x5d649b8365061a 0x5d431788bf13b5) (w 0xb940b28017126e 0x13fc294815d0c5e 0x75c0ef8d3882bb 0x346c1868017024a)) (q (w 0x5743fb87a70f76 0x13fc03b81270a52 0x11b409f855080ef 0x3410d821906b6) (w 0x19940ef8c63048a 0x17f413f80810b3a 0x22645c58b0f0bf2 0x3542948d2903ae))))))) (q (q (q (q (q (q (w 0x49609184ff004a 0x13fc09280e30a55 0x114035804f00ee 0x49e12f8d4081c7) (w 0x3b409d81391465 0x21dc345800d0136 0xadc56e821f1226 0x17e42fb816d0cd6)) (q (w 0x25c455688c30b6e 0x48c092852b01c6 0x13c0358077004a 0x11602280d509fe) (w 0x13e3808b410f41 0x8e011801f0491 0x22ec39e83170f69 0x1de47d819280d7))) (q (q (w 0xcba071c56107d1 0x70c3bc80ed85ae 0x49624886bb0d7a 0x4e639f8a850e01) (w 0x226209dcb350a39 0x147c29685f504d2 0x45c3ca413f8bd2 0x59649d864e82bb)) (q (w 0x1efa0b6c06b0f41 0x14438d41759382 0x2a020c3c2f305e2 0xb7c6a741898c12) (w 0x6c604a8baa835b 0x212c02780890ad1 0x2cc3cb41cb922a 0x1c42059c7990dfa)))) (q (q (q (w 0x5840e5884b0112 0x72c0be84348397 0x11dc62740b38166 0x139c621417d86fa) (w 0x17ba0e5cb4d09d6 0x87c111840f1232 0x31e418187aa83a3 0x7442908b0102a2)) (q (w 0x13bc2648217043e 0x1eb20e8c1cb169a 0x2c040a881570606 0x13bc10b81d10e96) (w 0x55e5a684c9043e 0x1bbc651825f1451 0x20244088817071e 0x55c10f8223182a))) (q (q (w 0x2d340e588910aea 0x74627f87e482af 0x190c4d281c50a81 0x1f8401b86670a42) (w 0x13fc2ac851b0fbe 0x30540e5815703a2 0x28020abc21f0446 0x55c44885730a5a)) (q (w 0x2d3410f8223182a 0xafc19787c482af 0x88c60a824d0c9e 0x2d320e5c157043e) (w 0x2e4c39d41df989a 0x18245a684ef03be 0x1c5a0efc1570c92 0x221c5a684ef136e))))) (q (q (q (q (w 0x72c626815703be 0x132457b41df969a 0x103c57f41e7969a 0x79c39e82ff03f3) (w 0x192430484ef042e 0x77c10f8b4d02ae 0x2fec32741cb8396 0x13fc0ab824d0396)) (q (w 0x156401a8c0882af 0xf9415080a712be 0x24fc262403584b6 0x584181873c814f) (w 0x86c0cf815102aa 0x144c28884ef1466 0xc7c0c241cb8102 0x5440aa81610e7a))) (q (q (w 0xc0c2e682fe830b 0x79e3798c5883bf 0x85c1978223014d 0x72c063824d030a) (w 0x144c28884ef0992 0x88406240a7857e 0x144c28880a7017e 0x144c27384ef0752)) (q (w 0xd437f40a78a1e 0x143c2898bf2806b 0x13bc09c8155049a 0xafc1d44139814e) (w 0x139c09c873f065e 0x934277850f0a26 0x61608084988273 0x13bc2878513029a)))) (q (q (q (w 0x2cc44482e28397 0x2264630892483ff 0x81c2f181ff05be 0x1444123821d10fa) (w 0x13bc07f80df026e 0x13bc6db413789ce 0x91c10c813683ff 0x51a09bc1ff002e)) (q (w 0x72c0f38137030a 0x29c287851309ce 0x379a09bc13909de 0x61600b809509de) (w 0xafc1978c531255 0x6162888185002e 0xea40c28203048d 0x144c2738139026e))) (q (q (w 0x4de27780a70a1e 0x4dc0a08e0f1c71 0x139c289850f014e 0x265437f40a789de) (w 0x1cf44488155007e 0x130a09bc0a709de 0x212c04984c5182e 0x13244ca87090df2)) (q (w 0x29c01f836302c2 0x224409b84ff0a36 0x2f844638d96826f 0x61410e83830c9e) (w 0x20d46738b4f042e 0x143c28984eb063e 0xf4006803f070a 0x4e605381371122)))))) (q (q (q (q (q (w 0x214c64f8bdf0469 0x143c1c1864f025a 0x82418f8c33070a 0x13ac289803d0016) (w 0x4dc44884ef09fe 0x33640c241cb814e 0xfc16f88a110a6 0x4dc448831f007a)) (q (w 0x22cc171403d814e 0x8240e5803d17ee 0xe1409b850f0272 0x33ca01ec0a71122) (w 0x13bc24c40a782c2 0x4e64da874e826f 0x55454d85170e95 0x4e420784c302a2))) (q (q (w 0x4e44da87428273 0x13bc26484ff026e 0x4141b181e8826f 0x1f94392889102aa) (w 0x13fc3a187dd0eba 0x4dc277803d0992 0x1cc457b87168273 0x132409b81390212)) (q (w 0x77a09bc03d09de 0x29c600831f0406 0x8aa09cc19d02a2 0x145c1058ac100b2) (w 0x5a02cc31f0b6e 0x4e667b8baf0272 0xc7c277818304fa 0x60e27f803d026e)))) (q (q (q (w 0x4e46e8844315d9 0x22ca09cc31f05ca 0x60c29581390ae6 0x164448850f09de) (w 0x16627f8137007a 0x33d43908a970e2d 0x4e628d819d0212 0x16405384ff007a)) (q (w 0xebc2cc418389de 0xadc4fe812b040e 0x305433382e50bf2 0x102095c5290b6e) (w 0x18c2bc800700e6 0x237410f8295075e 0x4ec294812b1122 0x13fc28985110b6e))) (q (q (w 0x143c15f88a3144a 0x1060c1803d026e 0x42438b898b0e59 0x146c0538041033a) (w 0xf426484ff00b2 0x22c3cb403d89de 0x29c09c40418b3e 0x4ae568801680b3)) (q (w 0x9e209bc2bf10b9 0x22a209cc081012a 0x88c09c413b983e 0x19ac21a8183843a) (w 0x22a20c2c03d0516 0x265437e41cb87f6 0x17ba0efc19d022e 0x26dc28d41e78a46))))) (q (q (q (q (w 0x60c59e41ff89fe 0x1cb43358a95071e 0x7fc0b088c30646 0xf40c284ff0a36) (w 0x1bfc0d48e0683ff 0x6740d081510112 0x13fc67a8185007a 0x8a40cc41ff83fe)) (q (w 0x1552104c62901f2 0xf4c1be823716ba 0x14741b980951046 0x261c1a2813b002e) (w 0x8740ca80db1626 0x2e7c46182230452 0x7fc0d384ff163e 0x19a4311866b030a))) (q (q (w 0x208c11d413b807a 0x19a409d8208846b 0x7fc0d3803d0cd6 0x212c3d5413b830a) (w 0x1c3a104c0891892 0xa2e3d782799682 0x4ee0c283230275 0x8da149c9d1002d)) (q (w 0x14bc0be81391436 0x2c7c4618157043a 0x19ac3348d5f076e 0x12bc28e83d309fe) (w 0x7fc0d3803d0276 0x4ee0c28323030a 0x1ff43e988230d8d 0xd720abc7c30ece)))) (q (q (q (w 0x45c6e1417d938e 0x61604a8037175e 0x7fe50e89e70e75 0xa5617f85f907f9) (w 0x2541c78b3d098d 0xac66d38796853f 0x8e2162c1df006d 0x35e4111821d02a2)) (q (w 0xf409d831f0cd6 0x2c0458585f2807b 0x2fc133413b881e 0xe4c3f140bf8442) (w 0x23841298817101e 0xb1e16f8d348473 0xb5e112821b10a5 0x2a0a171c3670d79))) (q (q (w 0x14843d542ef8bd2 0x10f401242f18f5a 0xbee5f883d085f3 0xc3c08881c90a89) (w 0x2cfc3e481a30a3e 0xf40f981f517e2 0x1ef41b282f305ee 0x5843df87b90f6e)) (q (w 0x1f0c0f986da8393 0x2643808c4905ee 0x9a40b081c9002e 0x2044a882bd0f42) (w 0x1efc3dc8027000e 0x726014802b17de 0xf441ef8c1708b5 0x2643808bf1079e)))))))) (q (q (q (q (q (q (q (w 0x3c3ad87bd0102 0x1a7c10041f58f72 0x68c0af8a9f02c2 0x45c0fa801711ea) (w 0x160404081c90f16 0x1ee4007875b0f6e 0xa40158bef0f7e 0xe3c17d41c9808a)) (q (w 0xf6c28541f58f82 0x228c49d8dac8403 0x1c0217dc61f09ca 0x9562ac87c304aa) (w 0x1f0c3df83e50361 0xe41b441b18e02 0x246c2d0880c861f 0x21c36343238b16))) (q (q (w 0xd663ea8711010f 0x1cb2043c251010d 0x20a21adc7e112c2 0x1fe40434361842e) (w 0xda638587cf0ec6 0x14c43ff8c9d0fb9 0x24a419743718a6e 0xe1e67a819c8707)) (q (w 0xc141ccc9610e5d 0xe1e1798386874b 0x25821d3c0091821 0x6521d4c7351472) (w 0xece03f822b0776 0x258c15280e913b1 0x80c36d43b584fa 0x1afc04843bb83aa)))) (q (q (q (w 0x2462d9883b0416 0x338a1e1cdeb1bd1 0xcaa1e2c65b16ca 0x18dc1d143e780d6) (w 0xe9a1d1c2d505b2 0x171c06543e9823e 0x1ac39f43f38a0e 0x194460143fd8ca2)) (q (w 0xa340b144038e8a 0x18ec657856714ce 0xb9c18c41638c16 0x58c1d1829107fa) (w 0x169c35e86bb0d5e 0x1cdc3a388f70196 0x58e3058a810e82 0x1d143a884830912))) (q (q (w 0xfcc31c43198806 0x182c3a284030632 0x10342f743198ea2 0x299c33e86d10a46) (w 0x1d1c47b80cb0522 0x182c54087410e6e 0x20fc31e863903e2 0x1cfa1d1c7510c16)) (q (w 0xdac31d85d5064e 0x13fc3a143f38aca 0x23dc1f9816308e6 0xc643a8860b0746) (w 0xe8e26b86bc82c7 0x15942b38d2f09a6 0x1cdc3a3865712ea 0x287c25043f38e82))))) (q (q (q (q (w 0xe2419f86e5068e 0x17bc28f859514ca 0x171427f8743081e 0x2c5c32d874b0b3e) (w 0xc640b1865107e6 0x58e39f87510c16 0x25a4367861103cd 0x79e1c8838f0cf2)) (q (w 0xf3a18cc3d314ad 0x8fe040823f1612 0x6d40dc898f0ec9 0xbdc13b82f487e7) (w 0x3034126813884ef 0x134c61b43fd9262 0x149436786bb153e 0x1f543b48351069e))) (q (q (w 0x104452d44038ffe 0x100c37283d10812 0x7cc1fe83d707ba 0x1f941c7808b1cce) (w 0x1ffc3ea876909fe 0xf5e40f88170b42 0xf7626984091535 0x2702201caab1a91)) (q (w 0xb0c0e144058212 0xdb41ea80e28387 0x18fc28682990862 0xcac678832f0c7a) (w 0xb6c28187d50ed2 0x38e398848d0f8a 0xa34153822f0115 0x2a24195824f0d5a)))) (q (q (q (w 0x19ac2cf85af1022 0x1ffc3b482e70642 0x207c268874f0992 0xb2442a8817099e) (w 0x1ec2117c7c50f06 0x1372117c22f05d2 0x1af4404867d039a 0xf54126824f12fe)) (q (w 0x2074242848b07a6 0x14242858a890656 0x1ffc3ea876901c6 0x1e0c1648855102e) (w 0x1cc411787c50e62 0xb4c30c8124839b 0x1f543b4825310aa 0x12143e287830ffe))) (q (q (w 0x13ca092c48d0916 0x1b52117c9db1a5e 0xc862de85e70c86 0x1894264846f0cd9) (w 0xf4c434850b0a1a 0xc1c117881f0642 0xcbc195824d049e 0x1ffc3ea8769057e)) (q (w 0x34f2117c7c50f06 0x30dc2428c5f0916 0x132440885091536 0x14b45b9866b125e) (w 0x140c3ff816f0b7a 0x1714071881d045e 0x1cc40e6879b0cbe 0x38e126881f060e)))))) (q (q (q (q (q (w 0x142428684cb0dcd 0xb4c557867d09e6 0x1da412780e30656 0x1e0c32f87ff0faa) (w 0x1af2071c7c50e62 0x142428684cb07b6 0x38a0b7c65f09e6 0xb4c197832b1a5e)) (q (w 0x1ffc0b787690cfa 0x38e3e287310faa 0x492076c24f01d9 0x38c40b8b3b18be) (w 0x1cc4281878301da 0x1da41ac40e38f8a 0x1f1438882510ffe 0x38e071878301db))) (q (q (w 0x38c3f98db503a1 0x2a7a071c7830e62 0x2545d7819f022a 0xc5455784ff0fca) (w 0xcbc195803d103e 0x1e0c3ff87d50ed2 0x2a0c55b41258f8a 0x37140cf41cd895e)) (q (w 0x1f9404a8baf0d8e 0x1ffc3ea876909fe 0xb540e8c7c50f06 0x8be09287c5103a) (w 0x1c441a181cb102d 0x21c3158bb50992 0x353c40f829114da 0xafc117803d03a2)))) (q (q (q (w 0x1ffc3ea8769024a 0x49607187c50f06 0x3460ce80d1098d 0x1f543b482531719) (w 0x72e3e287830ffe 0x31a068c15b01a1 0x69401c81d180f2 0x4f2148c0e3045f)) (q (w 0xa44006413d834a 0xd12148c0e301e6 0x2abc01f86bb084a 0xcac15f82d5028a) (w 0x1c41488193060e 0x227450c881d027a 0x1b1c1268baf0202 0x5443ff87690faa))) (q (q (w 0x6943c18095033e 0xf6c1ea83d301c6 0x1fcc28484c90a1a 0x64a0a2c7c5024a) (w 0xf02148c149150e 0x18c01f83450b7e 0x3403880c3018e 0xa4407980f9045e)) (q (w 0x14241e984c9028a 0x72c40b87f30a1a 0x1b1c1268baf0202 0x5443ff87690faa) (w 0x4943c18095033e 0x51607181a50f8a 0xd141d9818b0c35 0x31c0308063007e))))) (q (q (q (q (w 0x8bc00680710186 0x69407980f910d2 0x345c21286bc80c3 0x207c18383d51a5e) (w 0x2d24195850b0402 0x52414882bf0992 0x51423780610aa6 0x205c3f980e3034a)) (q (w 0x9345d781010396 0x1da43ea86c7049e 0x2540cf81510ffe 0x1863e281250f06) (w 0x67c03081550e9d 0x1e0c0768783012a 0x18e08c87f280c3 0xb601680271099))) (q (q (w 0x227c367834b0a49 0x20c042866f0cf2 0x30346058711084a 0x1da41e983fb129e) (w 0x1f12041c7ff0faa 0x265438840858f02 0x2042071c06104c6 0x38c61285af07da)) (q (w 0x21440f82f5060e 0x18e01e806281c7 0x2962076c36f1419 0x263c2cf85a50106) (w 0x84440883d70116 0xf440f806103e6 0x32d40b087b102b6 0x5540b0874f0f62)))) (q (q (q (w 0x7cc3c0408382a2 0x97c6d881390f62 0x67c38880810f8a 0xf440f8083132a) (w 0x3b435e408380c2 0x23c264867b0cd6 0x212c285842d002a 0x2cec06783071bfa)) (q (w 0x67417b82f507c2 0x214071881f102e 0x1ffc3ea87690f62 0x207a042c0830fe6) (w 0x1324267859f1576 0x1a3461b808b0e9e 0x7cc04282111022 0x20e04187f300c2))) (q (q (w 0x26540408db10e21 0x1c42042c061033e 0x212c4ca813904be 0x2143d8808300c2) (w 0x2160b087b08107 0x1ec2071c4c90d31 0x5540b0874f063a 0x2f7404240ed8106)) (q (w 0x21604180ed00c2 0x1ec456d8063103d 0x205c3e283030e22 0x934130821704be) (w 0x20c0a880ed010a 0x34433d406180c2 0xe3c606808f0126 0x210a031cc0b05c6))))))) (q (q (q (q (q (q (w 0x18ec1b584830532 0x10f2041c32b0c7e 0x188460f40858bb2 0x91410f82fe81db) (w 0x156411f411983ae 0x5160448738824b 0x9341f281250ba9 0x1f0c45c825f0e02)) (q (w 0x4963b98261042e 0x62e3b981d70cc2 0x75c1228c1d18fd 0x80611188ac8397) (w 0x62c3e0838f07a1 0x2043b989ff068e 0x75c587818b0a5e 0x46c172422f8ee6))) (q (q (w 0x984631423f801a 0xb8e01382918136 0x11f4239838d0d79 0xbdc31f858d14d2) (w 0x147c00780450f72 0x9140e581f318fe 0x22643d0826904c2 0x1d6c2ac82e312a2)) (q (w 0x62c3e087bd0f6e 0x1f1c3b981d7045e 0xac14841cb857e 0x1dcc0eb81cb116e) (w 0xa461308a3a8397 0x98449a896d15e5 0x75c14881cb11e6 0x1f220e5c22f0ee6)))) (q (q (q (w 0x17e410c8a790cce 0x307444c851f18e2 0x318c0f9800d1842 0x1f043b981d7048a) (w 0xa463e1822f0316 0x1c043e185591759 0x22dc1a3895e85c7 0x1f0c3b9824d05c6)) (q (w 0x50414887010396 0x85c12441cb8396 0x75c0e582919172 0x22438041cb8ee6) (w 0x29e43e441cb8396 0x8646138c150f86 0x28ec3e0823f043a 0x147c44c818b03e6))) (q (q (w 0x3413f80d717da 0x75c1228c63045e 0x1dcc0e581251592 0x35606a806081af) (w 0x4961868a0310fd 0x7a20c5c5211ccd 0x28740e5c19d002a 0xb8e5f7806083d3)) (q (w 0xc8626584cd113d 0x1821acc0890df9 0x14a42bd436d8c0e 0xece27f8cec871b) (w 0x204a1e0c0891891 0x257460543d7981a 0x2f6434e83530d6e 0xfb61c7858d03fa))))) (q (q (q (q (w 0xcb2205c04500c1 0x10363d787c310b2 0x14742648189087d 0x147c0f983fd07a6) (w 0x6262d08e670116 0x2b9a1fec8a5002d 0x1e2c13e845f060e 0xc440ce87a1022e)) (q (w 0x13640aa80450f72 0x1f02188c03d0f92 0x55426c8311186e 0x113a188c03d0f92) (w 0x1ee439f84d102aa 0x1cfc18887bb008a 0x3bc341806e8623 0x29b42048049014a))) (q (q (w 0x2be4196817902ee 0x2bc450e831709b2 0x1260aa819d0222 0x1f405781f30455) (w 0x60c48987b504ee 0x1c5433c8db10d52 0x268c4ca808f002e 0x444024876d0fb2)) (q (w 0x28740ce8081002a 0xf42f48155157e 0x4dc1f3406f8736 0x1bdc6d8806b0e7a) (w 0x265439d8081002e 0x1f64e1819f053e 0x1af2052c9d903fd 0x19ec031c06306d6)))) (q (q (q (w 0x2940cd809315d2 0x1f40a880a702be 0x1d2c1c783dd01a2 0x1cdc3a087470ea6) (w 0xf41cd831100de 0x1f8456a87e880df 0xf4022806f0e86 0x1241c584c480df)) (q (w 0x2054024c4d902aa 0x22a2057c74b0fc2 0x1cd438a8c0b07a6 0x25844ca84c908a6) (w 0x262c3f484c7033a 0x11456a838f02aa 0x18c57440ef807a 0x16940fe808a80c7))) (q (q (w 0x2a7c33d869f00c6 0x2940cd80950126 0x584053815b02be 0x1d4c03e83dd02a2) (w 0x1cdc3a087470e86 0xc4403780af01de 0xa42031c03d008a 0x20404a801703ae)) (q (w 0x25409586f680df 0x1f60cf89950102 0x124573827d0a35 0x1f402284d9062e) (w 0xc4203ec0630622 0x29602280370092 0x29c057c0811b21 0x6740d08baf02a2)))))) (q (q (q (q (q (w 0xdc052873b022e 0x2afc3cf40a5808a 0xdc01e80a50ea6 0x276405340a5808a) (w 0x214a077c0a502a2 0x3bc03182110242 0x4860778bc9014a 0x48403588450f69)) (q (w 0x29401e831100fa 0x94170407d81de 0x88c2e08bdd05f6 0x11418f8a0b0cce) (w 0xe3c4074045807a 0x101c2ac84c7112e 0x307c31084490c92 0xfec28883d30302))) (q (q (w 0x19400640a582a2 0x12bc05280db0456 0x742052c0790a22 0x12bc28e8aa3007e) (w 0x28fc0768948807f 0x387a076c3f707f6 0xe5c02e8c1f00ce 0x29400b40ef87e2)) (q (w 0x87c11389130086 0x3e45a88077028e 0x6b4096806317ea 0x145428884ff0c42) (w 0x2c003803d0a32 0x40425440a58682 0xca409c82bf0346 0x146c00b809f0472)))) (q (q (q (w 0x5440b4806510f6 0x3e40cc8191060e 0xf428884ff00e2 0x2742032c51907f6) (w 0x378444b85591436 0x14bc01e83d309fe 0x1c444a801680e3 0x48660f83fb00ca)) (q (w 0x97c00b83fb00e1 0x3e410f8198826f 0x146428880b5026e 0x1c404b8016826f) (w 0x307c09b80650242 0x2b5437b406587f6 0x291445880890e1a 0x8dc0408095002e))) (q (q (w 0xf42e283d309fe 0x244c10d81988243 0xb7c0964169848e 0x2e8c0a3814f004e) (w 0x5a4149412d8282 0x4840bbc0f9025a 0xf4c27f852f094a 0x145462b83410a22)) (q (w 0x5dc03141798a32 0xf4c27f81791446 0x146428a8c570a22 0x2eac1b487be82ef) (w 0x25431081ad006e 0x16cc00b8a11184e 0xf4c27f8177096a 0x1d544e8417798ae))))) (q (q (q (q (w 0x5e61e984ff0a5a 0xe5c003835d08f1 0x5e4252852f0d22 0x13fc2ee85db002e) (w 0x1884223812d15ea 0x177410b88870c92 0xd041a18c5702ee 0x4b628a851909fe)) (q (w 0xb120bbcd0706b1 0x6540bcc15109fe 0x250c03e8221043e 0x1464288803d110e) (w 0xa020c0c12d0a2a 0x1e5c3cc879f1962 0x147c134828313ea 0x13fc01b82b90c06))) (q (q (w 0x2ca0c1cc1b007a 0x5e40ca830300fa 0x144410b8599043e 0xee41d683b70a32) (w 0x253c0c0837d0802 0x17e44ff40b3825a 0x99c1ae8cdf0c56 0x2cc0d682df1a6a)) (q (w 0x253c0c0837d0af6 0x2ce09684ff007a 0x155a0bcc5f90ad9 0x306c0bc86070566) (w 0x34d41ae8b990236 0xdf428c851509fe 0x4b401e862b0af6 0x221c1be82df035a)))) (q (q (q (w 0x2f3a0bcc12d129e 0x2320c0c1011842 0x8c00b809513ce 0x14640598181029a) (w 0x1454327894f0ab2 0x4b427f8179006e 0x8c0218d5c8047 0x13fc0bc851900fa)) (q (w 0x353c31585151992 0x952011c12d007a 0xafc00b8823065e 0x764330852e8303) (w 0x8c0598181183a 0xf428a8943129e 0x341c0464181825a 0xdc63181fd838a))) (q (q (w 0x7f412441ff89fe 0x13fc01b81ff0136 0x208c2ea815683fb 0x6040fe8017012a) (w 0xf44a18559129e 0x2cc096851507a6 0x55e01182bf02f2 0x17540468c890e1d)) (q (w 0x23627f80371046 0x5c0c181410491 0xeb42948549011a 0xdf432184010572) (w 0xafc1e984ff0ab2 0x212c3c4408d926a 0x26c5fa8d070283 0x1f427f80370102))))))))) (q (q (q (q (q (q (q (q (w 0x60e06d89928303 0x7140c082471226 0xcfc1dc835d0aaa 0x13fc03e85190a22) (w 0x244c10d818283fb 0x25b40e28181048e 0x146428881fd068a 0x25b41ae418180fa)) (q (w 0x13fc0c081dd0aaa 0x9246ea80168303 0x60e2aa83470056 0x76400b80950469) (w 0x2340c08183038a 0x4b41e98157126a 0x8c15f81790166 0x80c60d8b86811b))) (q (q (w 0x5c1fc843d0012 0x13fc2958237012a 0x5c1c181b082af 0x13fc01b8157035e) (w 0x55e15f83d3129e 0x55c1bd894f16fd 0x2cc0bc8023011a 0x8e28a803d025a)) (q (w 0x5c5ee816900d5 0xcbc1958239060e 0x1464288803d09fe 0x2ce18781e2811b) (w 0x6bc1248081046d 0x1b5c11b412d89fe 0xf4c27f80810d16 0xe2425083ca82af)))) (q (q (q (w 0xf43aa86d70f0e 0x5e628c851107a6 0x25409b812d002d 0xf4c0598179046e) (w 0x111c29680610a32 0x14541fb8b7f1292 0xdc01e802307f6 0x145461682df09fe)) (q (w 0x2ce01183f707f6 0x286c28f8c9d00c1 0x2cc3048643025b 0x5e627f82df006e) (w 0x1e820c0c3c3002d 0x604568808d15a6 0x51c5a880bb015a 0xa1c07480e5154e))) (q (q (w 0xf40bc84490846 0x8c1fd85190a22 0x13fc16f82bf0a2a 0x5c60e800c811b) (w 0x14bc032813700e2 0xd1404680f501f2 0xfdc1f883fb0166 0x88c6a040718046)) (q (w 0x1b5c3aa8c77178e 0x2ee1f883f709fe 0x2ec2a485a90301 0x3e4223864900e2) (w 0xafc16f8345011a 0xfc41fb84ff007a 0x1454059802307f6 0x4045688bce80e3))))) (q (q (q (q (w 0x111c0a780ad0292 0x14546a7803d0c56 0x23628c802300e2 0x38455381910931) (w 0x2340328b85001a 0x53c08080390162 0xf431584470292 0x353c01185190a22)) (q (w 0x5c2032c51500e2 0x106c18e859d014a 0x3e422481910332 0x1e40768c1f0c42) (w 0x8c032807d01de 0x8e28a85190a22 0xf444b406585c2 0x224c00b86c100e3))) (q (q (w 0x15641e9821f0432 0x2182046c5150c92 0x175440787af00de 0x1cc4d8824d002e) (w 0x6542ce81711c2e 0x14441e9808d01b6 0xfdc4a480230a32 0x1454324855907f6)) (q (w 0x662046c07d00f2 0x23418e8d270876 0x1884032807d00f2 0x19660f85190a22) (w 0x18844a482011741 0x1741a2800700d2 0x1940768c770d16 0x14641fd83f707e2)))) (q (q (q (w 0x5c2032c0230a2a 0x36c1158195041a 0x86c03a847a811b 0x73c03e845f011a) (w 0x315c2ee85b305c2 0x19401185190a22 0xe32046c5150c92 0xdf404682b9129e)) (q (w 0x23628a84ff0c92 0x88463b80670329 0x29628c85110d22 0x31dc03380750329) (w 0x86c114859880cf 0x144403e80671656 0x2541e640758a32 0xe2463b8877002e))) (q (q (w 0x1d410f88dd044e 0xc7403e407587a6 0x2c61058295015b 0x234310802300e9) (w 0x157462b8b2a80eb 0xb841da82d70a56 0x146428884ff00fa 0x2b403a80650046)) (q (w 0x5441838386811b 0x9fc21d8b5100ee 0x14ac56185ff04d2 0x144462b86211446) (w 0x23403a80650a32 0x8c170807d09fe 0x1cb44db87ac80ef 0x2b7c38640b38dde)))))) (q (q (q (q (q (w 0x1bc60640bb8e5a 0x2e2439040e18e16 0x2b7c38f87350e5e 0x13fc28d803d01c2) (w 0x1dc4a780bb0166 0x19401183d305c2 0x13fc046851b00ea 0x5c04a8c0c80cb)) (q (w 0xf4c3aa898d0176 0x60203ac4ff0a36 0x362446e82071656 0xeb41dc80750a5e) (w 0x25241708401076e 0x1464288862b129e 0xdec15f80230a2a 0x5c203ac065007a))) (q (q (w 0x81410d819501ee 0x5c62a891302d2 0x13fc0ab8237012a 0x177428c851107a6) (w 0x17742968a110242 0x1454324857713aa 0x1de03a8c5700ca 0x55c11b8a451b45)) (q (w 0x19429684ff07a6 0x2342d98754811b 0x190c09680650a5a 0x146c03280770c12) (w 0x1d603a8c5709fe 0x10a450d80910a5d 0xd745538b75129a 0x13fc004827b125a)))) (q (q (q (w 0x1de1f7803d06f6 0x129461385b30a5d 0x14b449789d0811b 0xc74595408d811a) (w 0x10041dc891d0123 0x146428884ff18ae 0x2ce01e837b0046 0x192400d84471779)) (q (w 0x87c2ee830305fe 0x2344a782170442 0x13fc00b80b300ee 0x145428c851107a6) (w 0x26a03bc03d06f6 0x98457a82451296 0x22e2046c2030776 0xeb46cc81d71876))) (q (q (w 0x23462b840116fe 0xdec28a84ff0406 0x1d41708077007a 0x1d603282bf0046) (w 0x1ce63b868b00e5 0x1c455383a50fc5 0x2842ac85d11486 0x286c6a28b9b002e)) (q (w 0xf4c27f81571126 0x87c1fd82e10a32 0xc7448e40718432 0x24437802112d6) (w 0x1c45d080bd1226 0xf427f8225043e 0x14bc17082bf0a32 0x351c4d8407187f6))))) (q (q (q (q (w 0x86c17f8db680ef 0x21bc15780bd0966 0x23628c8077002e 0x8415e82fd1c2d) (w 0x12cc0ca822b1742 0x247428c851100f2 0x146427f8077011a 0xfc401e85c3057e)) (q (w 0xf448e407787f6 0x80c02c408d89fe 0x252202cc4ff011a 0xbf4223800d137e) (w 0x36c0ca81990b3a 0x348411580591656 0x146428880770152 0x14bc17082bf0a2a))) (q (q (w 0x1c41fd83f10b86 0x19401e837b00ea 0xe643f140598046 0x111c32485590baa) (w 0x2cac0ca819902a2 0x145428883d309fe 0x97c48e80230a32 0x1c402c824d016a)) (q (w 0x1941bd82bf09fe 0x8c03a83fb007a 0x87c052818080b3 0x1c61fd803d04be) (w 0x295203bc2bf1239 0x167c13485f50b9e 0x82c2ac822b05fe 0x290c22381710c92)))) (q (q (q (w 0x1e406d81950332 0xf4c01e84ff00ee 0x23741fd80610a22 0x1cc36b8c1f0a3e) (w 0x8c15f806500e2 0x1d428a80590a32 0x1dc103889280ef 0x1c403986d70a5a)) (q (w 0x8c28c82e100b2 0x16603a8065057e 0x19640783931035 0x5a038c3930f2d) (w 0x1444040809502d2 0x284409082370a32 0x13fc4a78621088e 0x31ac1fd864d07a6))) (q (q (w 0x145432785dd0bae 0x1b5c11c407380b2 0x13fc1e6823b0712 0x1d5203ac095007a) (w 0x1f0c2e788970b3e 0x75c2a4801700ea 0xf44d281c50af6 0x193c2ac8cc907a6)) (q (w 0x1d6039851500b2 0x17bc3e0851f151d 0xf43e4840f0726 0x145402c864d0c12) (w 0x13fc03a803700c2 0x33dc09c81a080ef 0x5c101824d09fe 0x8c1e985d504a6))))))) (q (q (q (q (q (q (w 0x145402c864f0ab2 0x5a03bc07700ea 0x1cbc0328db5050a 0x1cc011803d00ee) (w 0x13fc03a803700c2 0x1dc28f8c9c80ef 0x182427f8075006e 0x18428a80590c9a)) (q (w 0x1e8408486e080eb 0xe942ea82530e42 0x28ba03bc559002e 0x4240b0840f13c2) (w 0x23603087210f42 0x1d543b284030f59 0x24c58382490a92 0x6841d4857b0102))) (q (q (w 0x8c084896118ca 0x93427f851b1992 0x175412c85cf0b3e 0x164327855900e6) (w 0x28601e83d30a2a 0x28bc02a826d0e35 0x2c1c0b082f505e6 0x28438f8735061a)) (q (w 0xdc403b822d00c2 0x15642ea808d04b2 0xf4c28a80590c9e 0x1d428d803d074a) (w 0x156011807309fe 0x1d6110821f1655 0x1fe03f80790801 0x15241928c1f06a9)))) (q (q (q (w 0x146c03b8245048e 0x1fc59580910432 0xf4c27f857b00ea 0x193c01185190a22) (w 0x193431080731992 0x15403e851500b2 0x26ec41986fe8047 0x82419e87c080ab)) (q (w 0xf43e487010312 0x13fc28d85190a2a 0x14a449887ac80b3 0x265442582091472) (w 0xa2c28d825b0112 0x1ce01e84ff07a6 0x1c2a02cc0590f85 0x6243868529148e))) (q (q (w 0x1cc389870f0e2a 0xae4627851f00b2 0x146428a862d129e 0xf427f851b0046) (w 0x9b426983c480b3 0xc340b085f31602 0x1c5437f87030c16 0x1c4c380870f0df2)) (q (w 0x18cc3d94073881e 0x96c104884b065e 0x13fc28d802307a6 0x146c039828b0112) (w 0x13c01e802309fe 0x16602c894f00c2 0x1ce08b835919f5 0xaf203ac30b0e29))))) (q (q (q (q (w 0x2bd203bc1471216 0x1b840d180170102 0x145407c80770202 0x7cc62b83410a32) (w 0xc34179826905ea 0x1c040b089610dea 0x16403a8b410a36 0x1bda046c4ff007a)) (q (w 0x2d04380808d0092 0xf427f80750a36 0xf3459381a08093 0x1d6437f8089079e) (w 0x146c1e980490f52 0x12602c842509fe 0x1660ef89e71c35 0x12427f851b0112))) (q (q (w 0x1bfc47c86fc811b 0x13fc28d8049011a 0xb2c4f881768093 0x23637e84ff006e) (w 0xe4c048c18900c1 0x13fc01b85190a2a 0x1c4c04687008143 0x11cc22b408d8046)) (q (w 0x12fc052c15b12d2 0xf340d1834906a2 0x1c4c1e9808d079e 0x45c37c87090046) (w 0x23627f80370dfa 0x2a602488dd1be5 0x1d8c059c47312d1 0x2a451f87f91016)))) (q (q (q (w 0x68c25f815b08ae 0xd441a48bab0712 0x8c0468089079e 0xf3427f803707a6) (w 0x2a61e9808d0112 0x79c05aca3f00c1 0xf341a484530712 0x1e4c3c6879f079e)) (q (w 0x45c08a815d0eae 0x2245d580a90222 0xf4c27f8037011a 0x260c05240a9807a) (w 0xe441c581a30ff6 0x30341f9834906a2 0xf5c1e783cd00e6 0x13fc01b83d30152))) (q (q (w 0x23604680890046 0x296030827d106d 0x2a608482db1982 0x1fc006837f1619) (w 0xc740c9819902ce 0x5c4948d0a80ff 0x47c5f282ff057a 0x3cc0068aff017b)) (q (w 0x146428a851100fe 0x1245fa831d011a 0x64c074842281b7 0x1952070c0f914c2) (w 0x1b5c134832d0a3e 0x206440980bd04b6 0x3cc305800d0e26 0x3844a7807f01b6)))))) (q (q (q (q (q (w 0xf4c18e8bf500ce 0x12428c85150a22 0x189c27f8061011a 0x1d32033c03d0046) (w 0x24ba03fcaf902c6 0x2f657c874b1392 0x182c3a88ca714f9 0x124033807f017a)) (q (w 0x1841c9840f0046 0x2034319832e80cf 0x1fe01e8c4904b6 0x5543a980f91c21) (w 0x206c4a7899502a2 0x208438a808900fe 0xf4c01e806100ce 0x19e02480230a32))) (q (q (w 0x34446805b12a5 0x3e403b811f0236 0x145428883f5129e 0x12413e807d0a32) (w 0x306c693405b811a 0x315c4ec81670c5a 0x8c01e807d00b6 0x19c02dc08d0092)) (q (w 0x2654108861680cf 0x28740438743002e 0x1c140448c0d0fc2 0x19c3ee87cb0eba) (w 0x19e27f804907a6 0xedc1be85d70801 0x147c1e78755144e 0x1ee420783d30bde)))) (q (q (q (w 0x8c3e3860b09fe 0xe4c3e0803d0f92 0x1ee438087c90112 0x13fc02d806100ce) (w 0x2ebc06b405b807a 0x1c84044810914f6 0x38ba033c7b90e02 0x1de04681d70046)) (q (w 0x1fe044805b0e72 0x6840848bab0e55 0x22402d83d300fe 0x21e58a823680ff) (w 0xb6c043814500ed 0x5c03f87e70e4a 0x19c024808905da 0x13fc1e98023011a))) (q (q (w 0x2a437a407780b6 0x1dc27f87050e26 0x8c04680670092 0x12602d84ff07a6) (w 0x149c36786150cf1 0x24c09c81f30116 0x16e19b81b9011e 0x8dc1c489ad0ea9)) (q (w 0x19e1e984ff079a 0x25400b825f00b5 0x201a02dc04900ce 0xf4377880d0312) (w 0xfec28c851507a6 0x322c40740778092 0x1d542cf805a80ff 0x286c03b807f00b7))))) (q (q (q (q (w 0xfec01184ff0ab2 0x16a043c5e90092 0x8cc2a1405b8bd2 0x203c40285d5069e) (w 0x13fc03b805b046e 0x21c02483fb07a6 0x21e2bf8a1a80b7 0xfdc01184ff00b6)) (q (w 0xda02dc04907f6 0x273a045c51b076a 0x87411186d70272 0x2012054c3d30eaa) (w 0xc8a05ec07f18e6 0x8cc2ea40db871e 0x19c06d807f017a 0x2a4032802307a6))) (q (q (w 0xf402483fb00c2 0x13fc0f9808700ff 0x1241fb83fb0046 0x8c27f8086817b) (w 0x21e02483fb07ee 0x174c2ea85851915 0x19c03f8139049a 0x2a403280bd010e)) (q (w 0xf4c01e805b00c2 0x16e02483fb0046 0x16840478b6f0b15 0x1f841c78c0d0eee) (w 0x1ee45358a170152 0x1f8c04582e7191e 0x16c28d87e90fce 0xf4c01e84ff0a62)))) (q (q (q (w 0x16e02483fb0046 0x1f8c73380a90fc1 0xfec01e84ff0fd2 0x160a033c05b0092) (w 0xed4158407f881e 0x9a43e0826f0f5a 0x307c03f80611586 0x8c27f8813102a)) (q (w 0xf4033805b0092 0x203403f8060810f 0x313c50d80771016 0x8c1e984ff0dde) (w 0x19c02d804907f6 0x16e0548087007a 0x19e26b85a70cb1 0x1de0af8391098d))) (q (q (w 0x1b2043c15b1c41 0x169c26283ab02aa 0x19d435e868109ae 0x25a41e6808f0cf6) (w 0x201c3b187f9010e 0x147c03f80610a52 0xd441a4834f0662 0x19ec1d184c080db)) (q (w 0x103c043807712d2 0x1dac405852900c2 0xd241a8806d1002 0x4aa036c331069e) (w 0x1b41e780811baa 0xfec02d8c1f084a 0xf4c01180490146 0x1240eb85a880db)))))))) (q (q (q (q (w 0x2a602d852909fe 0x2a400b8b1d1ba9 0x28e44478a2f0f3e 0x307c212851f0f6a) (w 0x1db440183d30092 0x16c2948061007a 0x375458e83cc8153 0x18d415540bd812a)) (q (w 0x1e7c0e281171772 0x84462781190aaa 0x17d413480a91566 0x14a4030840f0bde) (w 0x2f400b88210a3e 0x21c03688030eda 0x307c21284ff0046 0xf4c02483fb00b6))) (q (q (w 0x31ec29f40a9807a 0x206c0548c85101a 0xfec02d851f00da 0x1b601e80230092) (w 0x173c1a581e51649 0x156c2c885410baa 0x1a3c20a89408153 0x323c50b85ef0be2)) (q (w 0x2a43ef852900c2 0xb9c14e87b914d6 0x1f2c3ae87e70fc6 0x146c01b87e90fba) (w 0x307c212851f00da 0x8c02483fb00b6 0x1b601e84ff07a6 0x147c3f18e670fc1)))) (q (q (q (w 0x1b427f804907f6 0x2b46ba40a980b6 0x1f4627855503b6 0xfec01184ff02fa) (w 0x14ac297804907ee 0x11f44b440ad80b6 0xd741e589bd001e 0x15fc2aa40db868e)) (q (w 0x23a468381c501b6 0x204c3b287fb010e 0x10941fb80a10f2e 0x8c02483fb183e) (w 0x1b429584ff07a6 0xd72050c0a900b6 0x15fc00b88b717ca 0x9a41ad8087017a))) (q (w 0x1eb4186816105e6 0x10943b287fb0f82 0x145405080ad0312 0xfec60f83f70a32) (w 0x13fc1e980230092 0x16c036852b0a5e 0x238152 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(8,2028458857761755621914343507148810),(11,1425454),(13,9298280512273448853643),(17,123709084901489),(18,15033811097),(22,1058448728514551943),(25,59848248285541806252294279),(26,4381515518200488802777973406515214),(27,14362787926),(30,2072801),(31,616562149316110955959899332753),(32,1067481766761513002),(34,9335174031760975945910),(36,15101206672),(39,12483428416),(42,12483428374),(44,837769595913429006),(45,15168446673),(48,1982578),(49,133606368092316),(50,9298240005710761820247),(51,68727262289997),(53,1135009371148263485),(54,15772426449),(55,15503646735),(56,8633895950355446554678),(57,8633895960798927912983),(58,138550948528252),(59,671755),(62,16309297308),(63,563016481593114711),(65,164713947582160565438961515225572949950498),(66,72846525437937515333279914),(67,712723),(69,133605831131222),(70,123709085368464),(72,68010047067407401110872171),(78,11678122127),(79,1089999758523105306),(82,56524034088773082251984921),(83,12483526683),(84,123709084901462),(87,102814672338959),(88,1103515515140972731),(89,2454419176951518755056478582882310),(90,129208120066162),(92,11878653990),(93,1053925885352951895),(95,72543223819645215950618760),(101,563016481593196636),(104,606227),(105,15053052125886106181698),(106,14832820338),(107,127005874454574),(108,562985691509088281),(113,9334597487985141751864),(117,1134986277444780048),(125,1062978719843836079),(133,9335174029561080512725),(142,282270278373169389826809610246),(146,9187451394952520015931),(147,129204361502859),(148,1008889885857603610),(156,11812552719),(157,6936818008624502374487),(158,4462667441651053929332178511077516),(159,8375646064413279936594),(160,102266795638798),(169,2028458864109022075338154135601158),(172,14351864159359312551942),(178,1121523865665241272),(182,1135009371148230714),(183,1837523630058651673),(186,1035876298645831702),(191,534852967607865303783185719431),(194,117659959263279),(195,262473513687866013821801185320),(197,563013182924087399),(199,56825306493165181198278796),(214,1121530462734835865),(225,122105197386627706570162201),(227,14942159963120948363279),(228,1094503911664967744),(229,34760307077106081101725711),(230,5111783787408689496964476267896985),(232,7674638256169058181256),(233,10847144912192706764806),(239,100065222516762),(244,34760307077106081101750298),(246,1080966727188471920),(250,1053968771003711502),(251,9298212957725321977899),(252,98414076256343),(253,481918149437112331),(263,1058470169729523858),(279,1089998115698114606),(280,68723839295535),(281,3288653839),(284,623994928667409458959724453935),(287,9150418327106449653894),(288,6936818041613878354063),(299,139104933011676),(309,30225580753349874091950114),(311,68723839295538),(314,11289668611578937106450),(316,131951059927099),(322,129207784399023),(325,131953878761584),(331,1116994974383554617),(335,58829710942234),(336,62129386823697),(338,1094498968627724434),(348,1099011914909532372),(355,1121523313090437255),(359,2332724718724998253256490438705158),(366,1094477526137757862),(369,1058472919313989746),(372,3959873561),(375,9298280541962477576307),(376,8634112156672665083962),(380,8486511180290295414937),(386,131953878499355),(393,842270998262194232),(396,132498466873425),(400,14315123814493904764994),(422,6241755206),(428,100065222246415),(429,1053959970750283802),(432,936842740469186696),(434,15032909871),(438,124258908258418),(440,16242098277),(442,7416487435122425118868),(449,1080959577744744504),(457,68727195131991),(458,131953878499342),(462,842269348994752568),(464,109413756493959),(466,1080966175351767127),(467,8929061901823173116039),(468,1135009370880311383),(471,14832722058),(472,129207784546474),(473,123705259122711),(478,10470154304),(479,129207784546445),(480,62129319895057),(494,68726658097237),(500,8929061901823173140615),(501,517946396431958042),(502,145657968881091015157301359701184112377866),(505,1916963),(510,11677155350),(511,6752183933048570896398),(513,2028404388097574177292112233701382),(514,56630755123225),(517,1761394),(518,1080966175620202544),(524,1094503917570875530),(531,15704358979),(533,15772434607),(538,12483526670),(539,73449143452635238231269527),(540,1121529362283692178),(542,1035927981665935530),(543,134156727894237),(544,11476492386),(568,112434676557185976996888658),(584,2434136767347830231678982132613144),(585,1139547609688015048),(587,138550948364302),(588,12483526678),(594,9187564043226314358984),(595,116004383023126),(600,1121523314298642585),(602,16175161519),(603,1094503917570973871),(618,12415672380),(624,66498779342142890883367052),(632,8707705472689995227281),(635,1040432681273663534),(636,1040432126820360252),(637,828762948696744074),(638,132506923434129),(653,14362820694),(657,194620672491619),(658,194621209362531),(659,194621209395299),(687,53332488675387),(693,563016481593196641),(699,1121530463808970968),(708,6936818038314068230282),(712,544997684231815238),(721,153825742750172195952898288657786420150278),(730,94012204007450),(740,6510272537),(741,56825417187140972361957516),(751,1121528814205796553),(757,1094478076094898330),(758,517972784442589210),(770,1058448728581857422),(777,757657087291571744494617780242),(782,66524816048183),(792,1121528813870252141),(809,132502963167313),(815,794701),(817,63228831531095),(823,14351864145614343323654),(825,14499438098204019736582),(827,1747451634491129890),(828,14942159955973048975366),(829,15089733908562725388294),(830,1842027226665910306),(834,10220333918252827754502),(835,118477903405421912725274630),(839,1805998429646946338),(840,15772238001),(841,3187043),(842,846779546028261515),(849,96218407903247),(850,34458075451054643992657938),(856,3959660558),(858,3187015),(860,9335174030110903435477),(861,14942313105852063088706),(862,15052993570294320398402),(867,30225580753343826241011726),(869,8523350641186648252554),(870,122408203798455938494070850),(873,56631426211878),(875,15772434634),(876,20771641885506027784754795814830170146),(879,68727060889677),(880,3959808022),(881,8634112177563386011744),(882,47834259341382),(893,14026547292),(909,32040223802814887316750346),(952,73450582433781526690152601),(956,123616834470152191827386402),(967,63228831522838),(978,9150548933144977547322),(1041,131951059410991),(1042,62128917135430),(1045,963833548081987606),(1049,483350),(1051,6899883972134162595865),(1052,62126769504273),(1053,1094503917638443206),(1055,544999334170386520),(1056,8117414155484147122321),(1058,824194469963718682),(1061,483342),(1062,1058448728514674830),(1063,2028404384167974967734208441761807),(1064,828762948495417479),(1065,1094478076094898346),(1066,62126769504303),(1067,1080949679992873053),(1068,1080949679992578107),(1069,828762947153240211),(1071,1044962122311057582),(1072,481917598943272974),(1073,4464621021529241034800),(1074,1121523315976626377),(1075,1094477525801844870),(1076,132505379938449),(1077,562985691509096496),(1078,136905372631185),(1080,1035930174715650106),(1086,16980541611),(1087,68723839295544),(1089,1121529913046376658),(1090,1121523864993988761),(1094,102814874558598),(1097,1040432131049119914),(1098,96768768458891),(1100,1040432131183337622),(1101,1121530462063755417),(1103,14315123807345938333762),(1104,6936818046562217615494),(1106,3154329622),(1107,1058448728581857446),(1108,8302025739450220486801),(1110,1094504467595583658),(1114,8486466123397393989648),(1116,1040432130981970062),(1120,1135039063197450352),(1121,139103993299101),(1122,544997684231585830),(1125,123155772080155),(1126,842269899086766219),(1128,1117025214578606256),(1129,1135043455740936289),(1130,483375),(1131,1135035761441079388),(1133,138553498763357),(1135,35737886384145),(1136,1135039055814598703),(1137,131956428898385),(1138,6510280721),(1141,563016481592983602),(1142,12684107832),(1143,136349642858551),(1144,9150639005139001606187),(1145,136905372786896),(1147,563016481593065532),(1148,5838954551),(1150,463924642386993199),(1151,129207784136843),(1153,66524816007216),(1154,544997684231733304),(1155,129207784398987),(1156,139102985822269),(1158,517967838720778295),(1159,136355885498585),(1160,72539681625894416395173928),(1161,12685009038),(1166,76171182036743006830395448),(1170,1117027414004564156),(1172,1080959577744744497),(1175,132506923581627),(1177,702630265642000443),(1179,138550948364335),(1180,9150670557827942711496),(1181,136904298930380),(1182,6752183927553227538483),(1185,9298280542513307254996),(1186,623996742129952878801927929912),(1187,1053968764360220736),(1190,8486326530506415587462),(1191,132506252378321),(1192,1094477526070509718),(1193,1094477526070542490),(1194,222108463186019),(1195,1134990677303287855),(1197,133605831188693),(1199,62127104729102),(1200,5838684185),(1202,563016481593032760),(1203,1117025214511497391),(1204,30226244881179669325561862),(1205,8929061901822569136274),(1208,16980541660),(1209,68723839270941),(1211,1094504467595583690),(1215,1121528813870252208),(1216,68009751991577410062631048),(1218,129758144512189),(1219,123709622419609),(1220,12415672368),(1223,7181451306),(1226,213009),(1228,62871522110311706454532236),(1230,385050),(1231,1099011914909311159),(1232,126455515504777),(1234,102816686727334),(1235,62129655578721),(1237,63227824889878),(1239,116010826260627),(1240,6457081085311338004614),(1241,63227824889926),(1243,5838954521),(1244,8965964399368870273158),(1245,180241),(1248,56630755123222),(1249,5838921754),(1250,8120967241),(1253,797233348828725264),(1257,1269782),(1259,1094477526070321287),(1260,133603213631642),(1261,8389402712),(1262,8929278100446426693682),(1263,131957033476281),(1265,1237051),(1266,74962367014719950362837190),(1267,5838921742),(1269,136349106503695),(1271,6973711533054597242934),(1274,47832514355250),(1277,68009752032120252874825873),(1282,8966176093294126874824),(1284,6174687291),(1287,8966176069101917806726),(1289,56630755123282),(1294,237582),(1296,96768768688167),(1298,136351656902713),(1301,8389402704),(1304,9298276039463033012434),(1305,936852637080494216),(1306,7584096348),(1307,14831984737),(1308,138550948364315),(1309,1040432681274704047),(1310,1094503917571096746),(1314,132506721837198),(1317,1121528813467541680),(1318,66524816048153),(1319,8389533793),(1321,14026547288),(1326,9298280542513307295960),(1327,76171514204273961841959128),(1329,1121528814205984976),(1330,129758144512204),(1333,68727597441077),(1336,1116971876116463632),(1337,1139540460714074192),(1338,117269494144196338226946082),(1339,127008761258150),(1343,119302850658359),(1349,101167352135815),(1350,2028448957264014187361744988528646),(1352,116560246309013),(1356,63227757641750),(1357,7181402194),(1358,9150422813657874776121),(1359,1823994135250690054),(1360,15772024847),(1361,123709890822301),(1363,12550815898),(1367,122105197422654854925770786),(1374,129207784398986),(1375,5838921757),(1377,133605831123122),(1379,32040297801453765893636102),(1380,1040428282691068039),(1381,15906234534),(1383,15089828501748159987722),(1386,8389484573),(1388,2028456387322249135360833805762570),(1389,68723839295536),(1390,968374537145409671),(1393,11878801464),(1397,132506654998729),(1399,11207565354),(1404,8389279773),(1406,563013182588420181),(1408,63228093325338),(1409,101167352135706),(1415,11745411214),(1416,117659959230478),(1420,12027736550504988753992),(1421,247614305093043486554576797702),(1423,139104395952285),(1424,1269777),(1430,110016824881923523581935690),(1432,14462706768234112671750),(1435,1058470170870497418),(1436,15089733908562725429258),(1437,7584096344),(1439,129207784259722),(1440,483345),(1442,76171477315286115515269330),(1445,70427603630808318149271692),(1449,129207784521915),(1450,48384350699527),(1451,963849490866233370),(1453,8929066404873044705419),(1455,62870636662092568835793031),(1456,1058449279075721355),(1457,129207784415402),(1460,1089974476467519658),(1461,139104395591837),(1464,139104396075234),(1466,842273746773524627),(1472,1117025214578606255),(1475,8966135548799832473746),(1477,1040432681274695830),(1479,8523413684433464967302),(1480,828762948562706598),(1483,14351864157160289263626),(1487,16980222109),(1493,56630687957006),(1495,385046),(1496,3691372569),(1500,48384350765111),(1503,5838921775),(1504,1080966175620202523),(1505,132506923581610),(1508,1425434),(1511,1425430),(1512,1237039),(1514,56630687907854),(1516,19949416053143155257720838),(1518,103366643810479),(1522,824256600088977543),(1523,1135043461848514738),(1524,6510313489),(1525,136351858450599),(1526,1040455773099180166),(1528,126458199072832),(1530,12550643851),(1532,121510397894802),(1536,102816082509966),(1541,7181303878),(1542,7181303822),(1543,13355270158),(1548,1058470169796796554),(1549,123709286932626),(1551,123709286916241),(1552,96768768532615),(1556,132506923581615),(1562,96768768688143),(1564,788223404418801720),(1566,963886882651439303),(1567,544999332425162777),(1568,6863017556168821358738),(1571,8929278100436763017254),(1572,508963388580306958),(1573,9150548930945954291766),(1576,138554169589835),(1577,139104395854000),(1582,8121000024),(1585,96768768655499),(1586,14361845782),(1590,517972787999858726),(1594,96768767614991),(1597,1135033558256771143),(1598,133605830647955),(1601,1117024664487215270),(1603,134700376170642),(1606,9298122849998177460310),(1611,968375087236792473),(1613,6752183906659150979086),(1618,842273747645841542),(1620,9150404784419448447030),(1622,63227824889881),(1623,544999334170386488),(1625,123615100178949695544115210),(1626,102815746990234),(1628,1121523865061081240),(1630,112434676557185976996626482),(1634,131951059394602),(1635,101167351849095),(1658,963872585039691799),(1659,117659959230487),(1661,1053942373731975182),(1665,4966629423),(1666,56630687907887),(1667,47832514355238),(1668,16616688715105562351234600718490025990),(1671,35738154885145),(1673,3221610534),(1676,1085494517279621265),(1683,1099011913835569335),(1684,130307631538351),(1690,1040432681274515591),(1691,837770698042949747),(1693,842259452384067718),(1695,37783396483986936012668976),(1696,1058442681200550027),(1697,1058470169058599051),(1698,1040455773099180175),(1699,824255500577259655),(1704,94012271190042),(1708,1080992559939502094),(1712,6510215197),(1713,101167352037423),(1720,1116992773616238712),(1722,8965964399369407144070),(1724,15906332826),(1725,63779392643122),(1728,282270278373146871828672757766),(1733,62871559003796005113151628),(1737,1094503916228755635),(1738,136905372786877),(1741,1269911),(1743,131951059804241),(1744,68727194968093),(1745,1425423),(1752,102816082436238),(1753,3154460710),(1754,5838856217),(1756,53331682877454),(1766,960679253106959632739512737826),(1772,1135039057962598448),(1774,385053),(1775,1134986277444886544),(1776,131951865233455),(1784,1139543212648169617),(1786,131951865233435),(1788,6936818045460759527558),(1791,1085470326345908305),(1792,7584096285),(1797,129207784399002),(1800,842261101785858196),(1803,12483518599),(1809,63229100089386),(1811,102816082608270),(1816,128108541304966),(1819,9187564043226314383574),(1824,1085481871218172070),(1827,8301872591221211742263),(1843,68727060914274),(1845,1085463728604979342),(1846,1085497266058682513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084043 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3404385a51519 0xe3c1a483510b0e 0x1d9c3fe880f1816 0x147c05480230fa6) (w 0xfec02d8c1f084a 0x8e03683d30092 0x21c2c3808f0b45 0x302c1a48351181a)) (q (w 0x1f6440d881518a2 0x8c3f488030eda 0x307c212851f00da 0xf4c02483fb00b6) (w 0x61a011c03d09fe 0x1260f582710582 0xa2202dc8ad00c1 0x17fc030406d8bd2))) (q (q (w 0x2a630180608143 0x18a2056c52900c1 0x219c03040bd8bd2 0x3862f4852e81b7) (w 0x1082072c5f900c1 0x187c03040ed8bd2 0x3d620d806081df 0x18207bc27d00c1)) (q (w 0x9fc03040f98c42 0x4862f4852c8233 0x250a095c5e9121d 0x28c4030412d8bd2) (w 0x5164a88060826f 0x1820a3cb4500c1 0x256c030414f9076 0x576561806082af)))) (q (q (q (w 0x1820b1c5e914bd 0xae4030416992ee 0x5de4f2806082e3 0x2d6a0bcc5e912d5) (w 0x17a452e417d8bd2 0x60e2f489248303 0x1820c3cbe700c1 0x267c0304189940a)) (q (w 0x64e42980608323 0x1820ccc2dd00c1 0x2e1c03041a39a4e 0x6c61528060835f) (w 0x2da20e7ca3d00c1 0x1dc403041d98bd2 0x78e2f4894483bb 0x1820f3c5e9188d))) (q (q (w 0x26e403041fd98fa 0x8066ba806083ff 0x182104cd9300c1 0x283c030420b92a6) (w 0x86625b8060841b 0x182115c43700c1 0x17a44ee42358bd6 0x95621f8060846f)) (q (w 0x18212dc5e90871 0x275c030426793b2 0x9de441806084e3 0x18212bc25700c1) (w 0x17a404f427d8832 0x8e62f48238813f 0xe9a13fc5e906e1 0x17a41f442818bd2))))) (q (q (q (q (w 0x7362f481cc850f 0x8ba0e4c1c900c1 0x18c030422f8bd2 0x1f603e806080c7) (w 0x182022c04500c1 0x22c03040b18162 0x22e046851c80c3 0x148a046c8590f5d)) (q (w 0x1a4c337815903f6 0x1a9a0acc30d0cee 0x14ec0ac82750d1e 0x1e4c22988eb0bde) (w 0x18e40f8878d0eae 0x11bc4b282d50c16 0xda0acc111022a 0x5644d541f19366))) (q (q (w 0x127401b878b03e2 0x18bc4b28a2508de 0x33dc4d5415988de 0x1e7424d84af006e) (w 0x1e7a0acc46f02b2 0x25920acc159007a 0x8c45441f1857e 0x2a613480a883f7)) (q (w 0x42144c4070141 0x25840af878b144a 0x1e4c09781090902 0xa463ce878d0eae) (w 0x9343c48b5f03fd 0xcac197887f060e 0x2d7c18e81fe8527 0xa5612f80230352)))) (q (q (q (w 0xa543c486a504dd 0x1e4c535829305b2 0x1c74043879d0046 0xdc01e879f0522) (w 0xa463c581a909fe 0x1e2c5358aaf0d8d 0x2ebc0af81150cf2 0xa443b78095133a)) (q (w 0x1e343ab8793010e 0x1e7401e879f006e 0x27ec65c429189fe 0xa4e148864f0046) (w 0x63442581ff0f11 0x31406380810132 0x14745518293070a 0x63612f80230352))) (q (q (w 0x24ec03d825f1331 0x6a40c684af0956 0x33da03dc2910046 0x8c0d481a1007e) (w 0x1dbc04a829109fe 0x1b1c3c5403f80f6 0x9343c687570f26 0x1ec3b78095007e)) (q (w 0x15cc0908b52807f 0xc1c09d407b8302 0x1ec3ce8ca911ee 0x130450483890f12) (w 0x14743cb84c91546 0xfc0ac8393081e 0x8c27f879f006e 0x2c4201fc1a9007a)))))) (q (q (q (q (q (w 0x1ee37e808909fe 0x13fc01b413b807e 0x1e6401f86fd0782 0x69c03d41818f2a) (w 0x2cc260407b807e 0x103c33181150f3a 0x13fc01b82ef010e 0x13bc55181a106c6)) (q (w 0x1ec04583590992 0x1e4c3ca8181007e 0x1fa059c1590eae 0x734368879d0a46) (w 0x33dc1c98acf034e 0x8c27f879f006e 0x14e43c68757007a 0x26540af89bb0166))) (q (q (w 0xfc1ac803f0dfa 0x17d4147800482b3 0x2a7c36785230bde 0x3340af801d097e) (w 0x257c4258c0d079a 0x1bf41ac89bb132a 0x1bf41f2878d0eae 0x14e40ac8799007e)) (q (w 0xd6402c401d8166 0xfc1ac4059807e 0x5da059c7891096 0x257c0398795068e) (w 0x1bf42e283e51892 0x652039c359006e 0x2cc2f1831d0442 0xf7c44f41598046)))) (q (q (q (w 0x16c43cb8cfb07ba 0x19bc039879902b2 0x33408a815102be 0xf43cf81a103be) (w 0x261c01b839b06b2 0x22c257849d095a 0x1bf43c687570f26 0x4da039c01d007e)) (q (w 0x2bac54d852b080e 0x11cc35e408b8f2e 0x4540af867b02a6 0x6840ef83d9019a) (w 0x217a09bcbab069e 0x1e542b88219015a 0x1e4c3ce808b026e 0x132437e878d0eae))) (q (q (w 0xdc1ac894f06c6 0x88c2ef408b89fe 0xfc4a7808b1496 0x13a4277801d0166) (w 0x2d2045c0731546 0x1e5467d83cd0712 0x3541f280371756 0x1cc045879906b2)) (q (w 0x4ec00e803f0dfa 0xfe142885e803b 0x74200ec07b0039 0x37c1b6407384ca) (w 0x22e30480a880f7 0x382054c60b187d 0x2ce0068bed0426 0x351206ac36501ad))))) (q (q (q (q (w 0x914124821101c2 0x1cfc26c88f6826f 0x38dc177413b8f92 0x15cc0964153894a) (w 0x24cc3e4412d8682 0x1c1a035c16d00d6 0x29c26140eb81d6 0x16fc468415991b6)) (q (w 0x5de12f84f082db 0x31920c0c2a3065d 0xf420c6c7cb022e 0xcc42c681f3186a) (w 0x1f5a0e6c3370666 0xf4c2cf890314c6 0xccc19883cb084e 0x73412687b70b02))) (q (q (w 0xccc1988d02839b 0x7340efc01703a3 0x258417589f4839b 0x1f420ffc2c91a1e) (w 0x1dd20e6c1cd096a 0xccc19881cd1a06 0x13fc37287ca839b 0x21fc0248ada8427)) (q (w 0xcdc4864049861a 0x102c0c64221866a 0x1eda148c221051f 0x2142f2824d065e) (w 0xa443d1821101f6 0x7341478121053a 0x3ec2ed843c8523 0xa7411087a30422)))) (q (q (q (w 0xa440e6828f0242 0x3ec47e877481f7 0x7343e783370662 0x15644428c6481f7) (w 0x1c8c2a2853f0546 0xcc416582c90fae 0xafc0e687cf066e 0x151463a83d08443)) (q (w 0xa3e19b83330662 0x3ee07d82210f6d 0x14fc1e583190b0d 0x1f3c19b83330662) (w 0x3ee07d87d1039a 0xcd419983310dc9 0x1f3427f818c839b 0x1f4c1998331104a))) (q (q (w 0x7343e540fb81f6 0xc1c526418d8816 0xcd419b85f4839b 0x98c381418d831a) (w 0x1f3c0d0828f0112 0x88441287d28443 0x8863e683330662 0x884080893d0319)) (q (w 0x3ec3c683370662 0x37e20c6c1df0f9e 0x1a8c0d041df96c2 0x39ac3814221865e) (w 0x20941f180810fa6 0xccc19883cb07a2 0x3ec3c681d70f9a 0x3ee0c681d10eea))))))) (q (q (q (q (q (q (w 0xcd419983310425 0x2c414140fb81f6 0xd0c1cb86d6831b 0x102c0d8818d02e2) (w 0x2417181db015a 0x8240d8418d800e 0x9f20e8c0ad035e 0x102c10c81d10016)) (q (w 0x7460c680ad171e 0x4640fe807b032d 0x164c00683bf130a 0x1b5c59f8397075e) (w 0x306c5fc84e080f7 0x65c0d38c8683fb 0x15cc3164213832a 0x28410981571546))) (q (q (w 0x1740348b6303fa 0x1ec00588ff0dae 0x2b4205803d00fa 0x1760e8818d029e) (w 0xabc0b285b7028d 0xec41a28a7700b6 0xfc0d7407b815a 0x2c0d8841f00f6)) (q (w 0xd141bb8357072e 0x17405683b1039e 0x83c0cb807c807f 0x82421d81910452) (w 0x9dc07c8b6301ea 0xfc0ab815d00b6 0x15fc0c4405b815a 0x2860568bc280f7)))) (q (q (q (w 0xd04050840b00f5 0x310201fc05b007e 0x24018802f0c86 0xd740c480b106da) (w 0x2b427f8171187a 0x1b2c0c3402f80ba 0x299419f802f028e 0x1a401e805d015a)) (q (w 0x2992017c03f02d2 0xbe056802f0686 0xfc01785930169 0x23c0af819e805f) (w 0x3ec0818cb28063 0x6840ad8b38807f 0x5bc018803f033a 0x1eec3ad87bd0e42))) (q (q (w 0x87c4cc405b81f6 0x3f40bd814c80bb 0x102c280406981fe 0x28618e819280f7) (w 0xaea056c09f0f71 0x90c12680b19312 0x20404a801703aa 0x1eba056c0ad033e)) (q (w 0x20cc3d340b583da 0x12c08e40f58a12 0x270c4f382ad1a0e 0xaec67b40f981f6) (w 0x1e4c36340fd8202 0x25411d81b30302 0x1d8a07fc0fb175e 0x4760d981b90da6))))) (q (q (q (q (w 0xc820a3c31d0401 0xf6c0a7c031172e 0x55e07d850d0a12 0x57660c88ff02f9) (w 0x141419083671815 0xe4c406416981f6 0x20143ef8501007a 0x2546d8801682e3)) (q (w 0xf6c598417b8102 0x44c1e683d10ce6 0x56c4f380fb0342 0x3ec56c418982be) (w 0x1cac0d3851c831b 0x116c22a810908de 0x132426984d7031a 0x1dc04387f90ec6))) (q (q (w 0x1eaa0c8caf90e92 0x2c0450481511c16 0x13fc3ef840f0322 0x4845b8880d0046) (w 0x2040a88c008323 0x368a0cbc9e71386 0x2046ec824d0c0a 0x23419541af833e)) (q (w 0x213c35841b18f86 0x6c4206826d03d6 0x1d9c0ce82f305ea 0x2343a687af0ffa) (w 0x2360648bc101f6 0x6c600b8861101d 0x135c28e818d14fd 0x1eba0e7c4c909a6)))) (q (q (q (w 0x36c55341d191f2 0x243cc81d102ce 0x36e27f87e30016 0xc1c18682010f5d) (w 0x21120e8c7c30012 0x99a0f5c7af060a 0x1f0c0e881eb02ce 0x36e01e881b01b6)) (q (w 0x1ebc18288450f85 0x7463e187af061a 0x7440b3827b154d 0x59c01e881a82cf) (w 0x1e642378bb882cf 0x74606d840f02ce 0x484096807f1031 0x2a8c1d786d70a3e))) (q (q (w 0x1f8c03281d10a3a 0x36c00584ff0046 0x7ae01e881b034e 0x1f8a0f6c9bb0e1d) (w 0x4b409041fd89fe 0xebc05486d71032 0x19428e881b1546 0x2c0e88023007a)) (q (w 0x1cbc0b3879901b6 0x7b2054c1fd03d6 0x1e641d980a90352 0x2302054c1eb02ce) (w 0x2a40468df5035e 0x2a403e408d807a 0xe3c596408d811a 0x36e07d814e8153)))))) (q (q (q (q (q (w 0x19e2096c0fb0d99 0x3ec33d414f81f6 0x6be07d86ba82cf 0x1af20e8c0fb113d) (w 0x3ec33741eb81f6 0x7f607d867283db 0x2f62104c0fb153d 0x3ec684420f81f6)) (q (w 0x71e07d81c68427 0x360210cc0fb172d 0x3ec363424381f6 0x9de07d86d884db) (w 0x9aa008c0fb0021 0x3ec248426b81f6 0x34e07d80d284f7 0x100a0b7c0fb02dd))) (q (q (w 0x3ec002427d81f6 0x20e07d8082800b 0xc82141c0fb07d9 0x22c15440fb81f6) (w 0x223428d408b8c7a 0xa4618e851a851f 0x5e20eec40b03b9 0x83c4c7429383b6)) (q (w 0xa5651c829e841f 0x54458184d50f91 0xa8e18380f7154e 0x8d2152c1f31b65) (w 0x51211ac2a31b36 0x64c0f9823515de 0x82a11ac0170546 0xadc080822b13a6)))) (q (q (q (w 0xc4a105c23501ee 0x3dc10582bf0406 0x1d4105c2350f92 0x31ec3f440a38146) (w 0x7142ac854309fe 0xfec1318e410bca 0x28e40680a30e2a 0x82c0518937002d)) (q (w 0x6c60d887ae8147 0xca41868d3f0f65 0x1f040b0829e8417 0xa5440a422b8f42) (w 0x5c0d8822b0416 0xafc4fd8099049a 0x9dc38940998102 0x235c37c87090dfe))) (q (q (w 0x8b406b83950542 0xd8c2648099013a 0xf44ef857f0a3a 0x20427f851b0046) (w 0x69c01585550ab2 0x5e403e8cc705ca 0x26600480270052 0x1cc04e82611c81)) (q (w 0x8c17281a70132 0x5e403e8cc7003e 0x1ce00480270052 0x35c4c781f31871) (w 0x6a404e80bb045a 0xb7c2b98aa30a3a 0x14ac2aa80730c8e 0x13fc28d80230a3e))))) (q (q (q (q (w 0x1f466382bf0056 0x24013802902f2 0x8844258cf480e7 0x172a04cc081013a) (w 0x2ee03c81a91466 0x8c05d8099009d 0x20e437f409989fe 0xcac24b828b061a)) (q (w 0x111431682548363 0x1e4519818f032a 0x2e040d881f48417 0xb7c105809d1596) (w 0x1cc2ab8099034e 0x385c01e84ff0046 0xafc00f802b0102 0xa40bc807d198e))) (q (q (w 0x1a42039c009004e 0x27ec5198195075e 0x69c011800700f2 0x27425a81b08133) (w 0xf41728099013b 0xafc00f80811c2e 0x1cc0e4807d198e 0x24013802902f2)) (q (w 0xb7c05d809c8133 0xf403981c90132 0x7c0408e170046 0x5e403e8cc7057e) (w 0x7e00480270052 0x9e00b824d1a8d 0xe94039c855065e 0x97c05f40998a36)))) (q (q (q (w 0x8c01c81ab018a 0x1f1c2408904813b 0xe9403987bf0e42 0x1f0c1e0870080e7) (w 0x2f9449440bf8f7e 0x1bfc137886b04d2 0x2fc145883900ea 0x146c15f8073013a)) (q (w 0x1ce01e801f09fe 0x93449481ab0189 0x7144d080950476 0x214408f80170576) (w 0x9bc39a409d8046 0x27404c8a9d136e 0xf400f84ff0a36 0x2660398a8b04d2))) (q (q (w 0x7cc080824b07f9 0x5840e282f70576 0x1efc3e187c7118a 0x9a404c8bf10f42) (w 0x7c27f80731516 0xa4c08086e080e7 0x1e8406b822b005e 0x1cc27f851b0012)) (q (w 0x9bc0fb80168133 0xbc1348b0f05ee 0x7c0048293057a 0x27601e816103b6) (w 0x5c1868d510495 0x40408f88a50e6a 0x146c01e8961013a 0x5840ed801f09fe)))))))) (q (q (q (q (q (q (q (w 0x9b204ec09900e6 0x2c3c00b8253012a 0x2743d487590f5e 0x26403981db003e) (w 0x13c56d807480e7 0x7541248e6b049a 0x7c01e88d5002e 0xb6433b407380e6)) (q (w 0x9a04cca6b065e 0xc40f6809914ea 0x1ecc043800f14d6 0x1ea43ac87b50f42) (w 0x13fc28d803d00e6 0x69c0a64027803e 0x214403689a100fa 0x47c2578a8b0576))) (q (q (w 0x9c00482df058e 0x94411886fe804f 0x27611883a880e7 0xf404e8db50e3d) (w 0x5c27f851b004e 0x2740ea8b0e813b 0x1742e5401f803e 0x6a405d80790076)) (q (w 0x26dc390403b8012 0x146c013801f0f42 0x135c260401f89fe 0x11d458d8027831a) (w 0x99c207882b08b6 0x424452815102be 0x1ef43ad801f001e 0x1f2427f87b9010e)))) (q (q (q (w 0x7e202ec0d7007a 0x1f1c15e81450c16 0x17439082c7023e 0x13fc01e87c90f72) (w 0x2b1a02ec1db003e 0x1dc2fa876b0726 0x103c6bd860b010e 0x29d418d8328813b)) (q (w 0x21c03b81ed0d56 0x20846ee8d7b0c1e 0x9a404e88030eda 0x47c69a82bd057e) (w 0xb9c01e800f058e 0x1740ed8539003e 0x184c2fa40bb881e 0x1b4435485230bde))) (q (q (w 0x1dc38c8167029e 0x103c6da8393010e 0xb9c007829d00ef 0x2ec4ab8539003e) (w 0x373419540bb807a 0xaec0f68c9b057e 0x267408080cd02be 0x1d743ee8095175e)) (q (w 0xf400780bb0fd2 0x3e02e81db09fe 0xe8401680e10aad 0x9344c481db1716) (w 0x13fc0078017026e 0x3e02e81db003e 0x51402e8ae31841 0x7c0ed8199057e))))) (q (q (q (q (w 0x25fc1c1402d801e 0xb410b836105ca 0x284010811f057e 0x5140cc827100fa) (w 0x8c0ed805d001e 0x714152400f803e 0x7c0a2807d0142 0x2c411b402197a2)) (q (w 0x13fc5e882bd04d2 0xca016c00f0042 0x5ac1bb838502fe 0x5b46bc857d130e) (w 0x2400385e30bca 0x8e401640338046 0x8b400f803d0066 0x9a411b82bb05ca))) (q (q (w 0x13fc0108bd1057a 0x9a411b8ae3001e 0x2f4415d82bd057e 0xb600784ff0042) (w 0x3044c082250b11 0x7c0118009000e 0xd6c034814a8067 0x31b41a0838117d6)) (q (w 0x15642be82ff02a2 0x178c2f282271af2 0x8f40f980331046 0xa405c8d13012a) (w 0x5c401681c51342 0x8b400f80230012 0x3c01084ff17a2 0x48400f8007157a)))) (q (q (q (w 0xd82016c00f0042 0x247202ec9a10052 0xafc16f82fd0076 0x331402e82bb057a) (w 0x7cc10b821d0bc6 0x2f441168023007a 0x7c007802d09fe 0x2d2c0d4816a8077)) (q (w 0x178c2f28d790452 0x8c004800704ca 0x32d40a880ac8013 0x1c1202ec22d123a) (w 0x2446f86f50212 0x9a45d7823700ba 0xaec15e82bf05be 0x2af427f8bd1007a))) (q (q (w 0x3c0108121005a 0x2601d8007003e 0x5442a1834f16ad 0x178c2f28d790ab2) (w 0x2e468980331046 0x240e289a10052 0x48455e81710076 0x8c003822d0042)) (q (w 0x26007801f09fe 0x331c126898903e9 0x80c12582450102 0x7c004801703aa) (w 0x9c2010c00f09fe 0x8460c884d0242 0x3c004801703aa 0xa22003c007003e)))))) (q (q (q (q (q (w 0x2641f8a130c12 0x53407980390019 0x7b2007c1a50292 0x124a00fc0fb011e) (w 0xc0a010c0e110ca 0x224a014c217043e 0x59c0b7402d8406 0x40c3ab87930067)) (q (w 0xc45d78bb1020a 0x24c0ad81668073 0x5bc01f81a1033a 0xee01887570f26) (w 0xce38486f90065 0x4bc01d82c900b5 0x714110805a80bb 0xec00b81070556))) (q (q (w 0xe602e812f0072 0xf541e6839f0a15 0x24c0ad81ec8077 0xc401f81a1033a) (w 0xcc27e8910807f 0x28ac5f48a3507a6 0x6f41f98cbd099e 0x6e400080030376)) (q (w 0x744375803f036e 0xc432f816f035e 0x62458485091a 0x68441980930009) (w 0x265412e40038062 0xcbc350816111aa 0x41409881ed000a 0x17c42f784150006)))) (q (q (q (w 0x6fc0e08761134e 0x14dc29985310a6a 0x6018829d0002 0x1fe40cf83c70a7d) (w 0x17bc40088f30976 0x14cc2988c5d0ffa 0x1be2019c3d30a6e 0xfcc3b687671be2)) (q (w 0xcc0b781d1007e 0x239426583d307b6 0x276c2848b3b0a1a 0xe432f805b0002) (w 0x609784ff00f6 0x1ec4618b9f0041 0x5540f4402189fe 0xe60e5819e8067))) (q (q (w 0x58c2238d951081 0x21a424a85770d72 0xfe27f807b11e6 0x9d4169828d0655) (w 0x176129826c80b7 0x1ec0eb89a51a6d 0x13fc01282df09fe 0x16f41e98a7280d3)) (q (w 0x82056c8f31b2a 0x4056872f146e 0x380438b402180d2 0x4056872f0042) (w 0x1bec479402180d2 0x1cd42678a4f0e5e 0x8600080690042 0x1bd4397842510d9))))) (q (q (q (q (w 0x2fa451a83db04f6 0x18bc2678a2b13b6 0xf42034c65f0e52 0x1b740f6809306a6) (w 0xe3c29080a901a2 0x1c643978b710e5a 0xd12054c7350062 0x9ec0858363173e)) (q (w 0x3584265846f0e2e 0x17141f08a351676 0x197c03487350152 0x48431787290e56) (w 0x11b44d7825a80d3 0x214444284a31c62 0x1a4012812305be 0x13fc03d844b0042))) (q (q (w 0x16d417840218002 0x36c41238d41014e 0x10c05580b7034a 0xd0421d81490296) (w 0x26bc2fa80ed001a 0x1b2021c851080e 0x374548800d17ea 0x11b41af834106ea)) (q (w 0x325c42882690086 0x48c27f802500f6 0x97c197804e8087 0x350c6ac4069849a) (w 0x81403485e50272 0xef2036c347001a 0x345fa8913073a 0xafc03688a10406)))) (q (q (q (w 0xe740e281e680db 0x3562055c34716ea 0x2ac03485e50272 0x367c07540ab868e) (w 0x356404080890182 0x85c10d887d0bca 0x2c1cb86d70156 0xdcc1bc80bd00da)) (q (w 0x38c41af833f0682 0xd1c15f8121004a 0x7540158e268017 0x2e012800b0502) (w 0x80c1ce89470be9 0x2b741408269050a 0x1ec0908123004a 0x4ec3e3402b89fe))) (q (q (w 0xe74183831f063a 0x1b615f82031142 0xa0a055c1610f41 0x1eb43d985ef0c1a) (w 0x5843d487ab05e2 0x67c06680ad8062 0x130a01dc1a10076 0x564056818f1bbe)) (q (w 0x32407480df0cbe 0x8140c18667001a 0x4e4489821d0436 0x8b401d80810112) (w 0x9403d8069080e 0x81c6a18b368077 0x1b4034803b0dae 0x2c23684070056))))))) (q (q (q (q (q (q (w 0x1ec0908043057e 0x48c27f80250042 0x3cc073818e8017 0xa1c0bc809b00d6) (w 0x318c0c186670436 0xc1c449802d0492 0x1ec197832b049a 0x2e2c15f81d701aa)) (q (w 0x9409188991a52 0x2e010800b09fe 0x25c0a1885b0019 0x30c063813d16be) (w 0x377c0d2807904be 0x1324012897111b6 0x14241e983e30256 0x1ec005846f0a1a))) (q (q (w 0x2a2005c02109fe 0x1cac0908b3b13b6 0xf4c73689388057 0x32c51588d30b3e) (w 0x1cbc0548651099e 0x1cac09087330cbe 0x183c16a8cae805b 0xb41f088630ef2)) (q (w 0x1cac015848303d6 0x271432f87190e52 0x12e409f402d8e66 0x88458c81011906) (w 0x218c07d83270d6a 0xf8451a8b3b09f2 0x75c29c89c50b8a 0x1cd458f87168077)))) (q (q (q (w 0x142c5158d610992 0x1ccc016803b0e5e 0x1ec01087210e52 0x2c000844b09fe) (w 0x98c1728a3a8087 0x1cbc02183e30dea 0x1ec225802d0076 0x1ccc394872109fe)) (q (w 0x8600080210016 0x1c7c3978dff1b71 0x2354126825302a2 0x5c04a826d133a) (w 0x1c8439487190042 0x20a005c0010016 0x9a42ac82a703ca 0xc1c12683010bca))) (q (q (w 0xf4c165861d1206 0x9ec2828afc8043 0x1cac015859f0152 0x1ca44bf85e30242) (w 0x1cbc1ed83d30cbe 0x5a015c73307c2 0xac126826301fe 0x58438f87210042)) (q (w 0x197c38c872902a2 0x1bd41f0872f0e3a 0x36c01c402187c6 0xf6c010802b833a) (w 0x8638e87190e52 0x8640b488c30e59 0xc438c8729033a 0xb626887170992))))) (q (q (q (q (w 0x641b381ed01f5 0x56c25e83cb079a 0x143439a802d0073 0xc40108a2b0a16) (w 0x8638e87290e32 0x142c016c0310071 0x20460040398a1a 0x272a01dc4ff004a)) (q (w 0x8cc12485d50302 0x11c42918543038a 0xd9c1b783cb0972 0x28ac07d8169138a) (w 0x59c0f686d10dda 0x44c0878081011e 0xe40ce819f132a 0x40058021004a))) (q (q (w 0x10b427f844b00f6 0x10201cc50d0a16 0x76433581f30422 0x1a1a020c4c913de) (w 0x24242f9404383fa 0x10c067841505e6 0x67c04980410f12 0xc4016879f033a)) (q (w 0x8401280391456 0x112c03d80010016 0x142c264850d09fe 0x182444d876a805b) (w 0xa9c2f882bf0c6a 0x6dc0d981b90eae 0x1fea01cc4ff00f6 0x12e44888587096a)))) (q (q (q (w 0x70419c85ef134e 0x14c429a833b037e 0xe401685370a66 0x94285850d085a) (w 0x1ec000800b0042 0x502016c4ff0896 0x87411381d90272 0x1e6437e82630bc6)) (q (w 0x40058021004a 0xf4c27f844b00f6 0xe601683e307c2 0x2dac2b584b518a1) (w 0x1d643d987af0312 0x14e4425819f086a 0x88c0ec82f90272 0x167c012821d044e))) (q (q (w 0x120c284404187c2 0x1d3442b80328087 0x742019c7670ffa 0x1a610c81570906) (w 0x400580410041 0x1ec01c802d0896 0xc4034404189fe 0x7c02181ea80d3)) (q (w 0x674049815b02ce 0x1ff43b380690342 0xf541ed83e11032 0x98c538401f8062) (w 0x10400f85e3049a 0x40058021004a 0xb41f183d30896 0x7e27f807b0072)))))) (q (q (q (q (q (w 0x2c01082610049 0x112c27f807b0002 0x10e0bf888c8083 0x17944bf821d0109) (w 0xf4c01280410bc6 0x2c010801f005a 0x112c27f807b0002 0x340798e108083)) (q (w 0x2d7c25188cd0086 0x10e27f8025034a 0x3a015c3db0055 0x934080832f057e) (w 0x5f401d80430342 0x1f0c0158151060a 0x238c3fe87670066 0x9400f84a30082))) (q (q (w 0x112c000800b0042 0xb41ed83e107a6 0x627f807b0072 0x67c1f581f30271) (w 0x93413587ba8017 0x5843f5875f0016 0xcbc12c87f08017 0x7b415f8b710cee)) (q (w 0x17b413982b70fde 0x75c17b812104d2 0xc3412481f30fee 0x24c09c81010612) (w 0x20cc4228081011e 0x5843f5875f1096 0x1ec00587910f76 0x1c1a005c4ff0002)))) (q (q (q (w 0x1e9c005825f1682 0x5845e484ff0002 0x2e27f80010f4e 0x1fdc2f88b710dc5) (w 0xb4c19583150532 0x8243548aaf00b6 0xfc09081a1020a 0x943f887070e4e)) (q (w 0x1ec116825304a2 0x2c17387eb0ebe 0x232c0a887bb053a 0x3e27f800102b6) (w 0x3c00b831d17b9 0x67c00084ff1196 0x80c65a400f8016 0x8f429e81d2803f))) (q (q (w 0x183c0f9863b0be2 0x1aa4557830300b6 0xcac10483070d2e 0x93c39382db020a) (w 0x68400f8017004a 0x232c0ad800f0fea 0x1d7c03d819f02a2 0xa7400582e70fd6)) (q (w 0x3e27f80010f76 0x1eec3f5875f04d9 0x5a010c00109fe 0x5444658021003e) (w 0x3c27f80010016 0x1b8c2c6400f833e 0x9243f781d7071e 0x4e400b81f30422))))) (q (q (q (q (w 0x1ec0078081012a 0x3e00584ff0002 0x300200fc2030271 0x303a010c31d0482) (w 0x3843f78557071e 0x83a010c021114e 0x4840ae87ef0dc6 0x43c3a281510042)) (q (w 0x68450e819f0226 0xc41738017003e 0x94393401f8f22 0x1e4400f822d1762) (w 0x427f807b001e 0x9b41b2400f8016 0x1fac3af8017012a 0x3c12684ff0002))) (q (q (w 0xa45908706803f 0x2c00084ff04be 0x2892000c01f001e 0x1cba005c2db01ae) (w 0x56c0ce400f9676 0x11410e8192803f 0x1402010c31f0cce 0x6c65240258002)) (q (w 0x2fd469d8aa68037 0x71c16681c28057 0x300413480170552 0x7c0a88081154e) (w 0x1fac3af812913ce 0xb600087db021a 0x2ebc019c151015d 0x211201cc19d0342)))) (q (q (q (w 0xfe0b0803b861a 0x45400240418e42 0x1c82001cd7b0006 0x20cc0b08cf70076) (w 0x146c1d489b7000b 0x9401e80010f4a 0x7ac03381e28077 0x7bc2ac867d0bca)) (q (w 0x29ac197863b049a 0x123c2438c8d05b6 0x1c943ae87e90f72 0x9fc01e80230fce) (w 0x27aa021c001004a 0x120408481a102f6 0xc45358002808b 0x1cd4390860b010e))) (q (q (w 0x10c02287190e66 0xec173803d053a 0x73c2604003804a 0x21c1e481a90087) (w 0x20843b58d7113d6 0x1e3c1c9895480b7 0x1c6439a820900fe 0x113400c805b0902)) (q (w 0x6840ce8a990096 0xc625803719ee 0x9401e802304fe 0x4c419540038002) (w 0xa3c3a183170072 0x1fa43dc801b154e 0xf4000851b0e4a 0x6601280070006))))))))) (q (q (q (q (q (q (q (w 0x1eb402dc25f1541 0x22441983930dfe 0x4245d780170342 0x64012803d0752) (w 0x1a6084803880cf 0xaa033c01900ce 0x1c5c020871f0036 0x19c39a840f15f2)) (q (w 0x9401e80070032 0x25a401340038006 0xba4043845b0eb2 0x24c4b0804b081e) (w 0x9fc24c80590342 0xf41d48001006e 0x11d423f802519ee 0xe40008003006e))) (q (q (w 0x66000800319ee 0x6745d780330e3d 0x6438e88f90342 0x4001803719ee) (w 0x1ee40e682008007 0x1f9c28d800700fa 0x940018001006e 0x64022803a8033)) (q (w 0x1c0a3807c8033 0x401b851b004f 0x2244d886fe8057 0x2ebc0d080170102) (w 0x9400385131066 0x14740d480548067 0x1f4011846f0066 0xac0848003004a)))) (q (q (q (w 0x1eb2019c0250006 0xf43da87af0122 0xee23785131066 0x20cc3c48e470931) (w 0x23cc017803b0a3a 0x1eba01dc02308de 0x7141e58e6b01a6 0x1bfc07c896902ce)) (q (w 0x2040448093069e 0x1eac3c4815f002e 0x2ebc0d087590f52 0xec419819d003e) (w 0x11fc08480330056 0x94001802b08ea 0xa42f140198032 0xce034802a8053))) (q (q (w 0x6600180250032 0x1cd400080050e3d 0x160128019007a 0x140138cf70071) (w 0xe00180250002 0x142416d80e30fd1 0x1f9c3ed87b913b6 0xc65680058002)) (q (w 0x4602580108033 0x162e480030009 0x9f2013c2db0149 0x6840ce81ef0126) (w 0x1e9c16d863f065e 0x640018109004e 0x43ed87eb0ebe 0x9e00287bb0fea))))) (q (q (q (q (w 0xc01cc4a70115 0x1fd416880388077 0xc67b80050f22 0x401380370032) (w 0xf44b287e8800b 0x23b410040198002 0x1ee416d801900fa 0xdc3f3851b000e)) (q (w 0x144d580278002 0x1401381090006 0x101440540458006 0x1664e0879480ab) (w 0xea422c887f10e1 0x19e16d803d0006 0x1c03388ed0419 0xbc0ba82db00fa))) (q (q (w 0xbc00180590006 0x11401780550212 0x1660018005004e 0x154168810d0075) (w 0x9c02c8045005e 0x1102013c0050006 0x18403180a10a3e 0x1f843dc82db0032)) (q (w 0x401b87e70a36 0x235427b832c8033 0x51c3d9403b861a 0xee3ce88210076) (w 0xafc43f80a50f65 0x20843ce80070076 0xee03187c7007a 0x36413488370f65)))) (q (q (q (w 0x1f1c01d88ef0552 0xf402a8821008a 0x1401380190212 0x2ebc005403b8006) (w 0x1a12005c2db02ea 0x10cc20380f10346 0x116422b80130536 0x12c30481350266)) (q (w 0x68431e8833003e 0x4e0318173033a 0x2c00980390039 0x18c00180190076) (w 0x2e0138005008a 0x21fc183820119e9 0x2a009ccf70656 0x9c00180190212))) (q (q (w 0x84c38d4005800a 0x212c17b8327009a 0x3dc38f816105e6 0x3f415b81c504d2) (w 0x1ca415f82d905aa 0x33dc08087330e32 0x1439281150222 0x276c39a400b8002)) (q (w 0x1cac4d5802e8033 0x9a404e401f9382 0xc33181f1056e 0x1cd400087250e66) (w 0x2c0094027800a 0x1c013807d0002 0x7c0808cf7022a 0xc012803d0e6a)))))) (q (q (q (q (q (w 0x1c842c080010e4a 0x994629400b800a 0x1cbc1e983e30dea 0x1c9c0018b3b0a1a) (w 0x1c92009c005007a 0x2c39680010726 0x140098735000a 0x1cd400189da803f)) (q (w 0x83a013c0050026 0x3444e088330a4a 0xe61c78b550062 0x1c02081470e3d) (w 0x29d401c803b99ee 0x7b40b380990da2 0x3440188b5514d6 0x9c393807d071e))) (q (q (w 0x1ccc38c87290006 0x1c8439680010e4a 0x140098735003e 0xf428040058016) (w 0xa443a1400b8002 0x6740a881550602 0x1d0a009c0010a36 0xafc4b98aa7051e)) (q (w 0x6c0098101056e 0xc4ed87db000e 0x1fa428d8037000a 0x43dc800b0002) (w 0x1402005c003195a 0x4e00580010056 0x3d200fc01d00f9 0x9e0ce84570976)))) (q (q (q (w 0xc0ce815104ce 0x22d40d489b08057 0x254044806f002e 0x1c00181a10102) (w 0x424015807d0002 0xaa2015c00b0026 0x24c0ff82c90486 0x6740d080ab0096)) (q (w 0x1e4201cc01f0212 0x9c01585c9005a 0x9e00180130212 0x6f416180110155) (w 0xe40ce81a10382 0x7c00981090006 0xcc005802b004e 0xaaa005c00b004e))) (q (q (w 0x23ca008c221038a 0x3c002800314a6 0x3e00587270006 0x23c0cf805317a9) (w 0xd341ed8a13059e 0x2704284850d022a 0xc007872b069e 0x439287190e52)) (q (w 0x1c7a007c00b0e4e 0x95c26480210abe 0x1c9c000872501de 0x64002800f0016) (w 0x3e00587270006 0x1c7c00b801b1131 0x454003804100ee 0x26ac0808cf7022e))))) (q (q (q (q (w 0x1cac01e8735000a 0xc00087250cc6 0x1cba009c00b001e 0x149473385870c62) (w 0xc45aa81670da2 0x1c64002800301a2 0x1cd401180010e4a 0x1cb41c78539007a)) (q (w 0x2c0078013005e 0x1cac01d89c0800b 0xc009807d000a 0xf439a80010e4a) (w 0x3292001c00b001e 0xc1c69a82b50d2a 0x934197832d057e 0x146c3dc81d7026e))) (q (q (w 0x160018001006e 0x34d45c5811b0165 0x88404082bf1172 0x75c00180010342) (w 0x3e6bc81768017 0xd3c5d586530a85 0x2042ac8a448027 0x9841a780130a86)) (q (w 0x2e080800a8027 0x4fa00cc2790169 0x2fb4116822f0016 0x103c000800703ae) (w 0x326a002c025000a 0x2e5d7810100e6 0x6e04a804f092e 0x26740a885b30051)))) (q (q (q (w 0x5c01e80230036 0x13f200dc025000a 0x6e012801b0046 0xc1400682151969) (w 0x860a88de1011a 0x287439f831d03bd 0x40401083ff0156 0x26745d7809502a2)) (q (w 0x6c0028017000e 0x4846144005804a 0x24bc28d401b800a 0x10bc4b440218002) (w 0x2eac3318d7b06d6 0x8408e8d05022a 0x404066894d04d2 0x6444ce8baf012a))) (q (q (w 0x9413f8121000e 0x6c00b8001000a 0xc141ff80aa8037 0x844838ca48043) (w 0x2545d78101129a 0x6c2158017133a 0x9400380050242 0x29ac0a78aae800b)) (q (w 0x23c451c80ab022a 0x1442f18d790a36 0x8ec11e824d036a 0x2545d78151019a) (w 0x9fc00b8001133a 0x2fb40a981c503ae 0x1c01e80230002 0x6e00280e1004a))))))) (q (q (q (q (q (q (w 0x7cc3a1828f1969 0x1f843f48e2315aa 0x1c01e80010a36 0x314420786e4804f) (w 0xe4c01f87ac8053 0xac055809e8057 0x40b8834f0052 0xae012803d000a)) (q (w 0x80c1308a210025 0x140b880270056 0x4e01280010036 0x9e0008d790a35) (w 0x178c0138d790055 0x7d40808c9b049a 0x267404a8baf02a2 0x400d8013002e))) (q (q (w 0x4e00280250046 0x23843dc83930f81 0x5c04a823b0472 0x45f681c503ae) (w 0x140708007007a 0x1f8a00dc0250026 0x9e3f087e90316 0x400d81710056)) (q (w 0x4c0028025007a 0x1d2c446800e8057 0x103c0c58af90e1a 0x40138065000e) (w 0xa403283c1007a 0x4c0b88027069e 0xf400280010036 0x7d2007c02b004a)))) (q (q (q (w 0x3c00b809500ba 0x9fc013811d00ca 0x14009801b02e2 0x16012803d0002) (w 0x61404a89e70039 0x1e7c47c87b4801f 0x400780368027 0x1e7c0cb8012801f)) (q (w 0x746d0873a8027 0x73c1e484c08037 0x1d64207808708b6 0x2ac0538049034e) (w 0x279c4e18197011e 0x1604009801b022e 0x9fc01e80230006 0x401b800f002e))) (q (q (w 0x4a00dc025000a 0xdc0078017007a 0x3e01280050002 0x1d2c1e481a70085) (w 0xfcc1c9808708b6 0x8c001840f157e 0x23c08b800104fe 0x9400d807113ce)) (q (w 0x3c0008005006e 0x8fc08c8898800b 0x318c5c88ac9001a 0x3e00281d704be) (w 0x49c006811909f5 0x4e0018851000a 0x6e04b825f1129 0x2a8c00c8adb0069))))) (q (q (q (q (w 0x98410f81950a1e 0x15c02f8c63049a 0x1d458780810136 0xc03e81a70046) (w 0x940038005007a 0x3c11680d703ae 0x444198296801f 0x146c08b819d0156)) (q (w 0x94002801f0002 0x13a007c00f0023 0x7ea005c0950016 0x34642f18aa30b7e) (w 0x66c64d8021049a 0x2c03e8023133a 0x145d78101126e 0x3c00b8025007a))) (q (q (w 0x8ac28d400b8006 0x5c00580198002 0x14012802f001e 0x765df801e8017) (w 0x146c00780170016 0x2e00280250002 0x24c14682eb0485 0x279c4e189f5011e)) (q (w 0xafc30488d70cba 0x15cc00f81650c92 0x13a427683450962 0x2c257851d0992) (w 0x428d8023005e 0x1403e81a7007a 0x1eba005c0250006 0x1eac37f83c1096a)))) (q (q (q (w 0xfc007c0010a36 0xf4005804f00ea 0x4b43674021804a 0x1b7c28f85270012) (w 0x2d41a7855b0b22 0x1ea43d987ab0f6a 0x428d803d000a 0x59c3684027804a)) (q (w 0x21c2c880150a4e 0x206c24b88330062 0x1463d8821101a 0x146c012803d023a) (w 0x16c42540298002 0x2c0108967004e 0xa43da40218b02 0x9401e80050146))) (q (q (w 0x326c5358a74804f 0x1e843d9809503da 0x2354014c7a90eb2 0x4640068047004e) (w 0x4040888115129a 0x146c0108017175e 0x1c00280010016 0x34a010c581004a)) (q (w 0x2400a842d02ce 0x20cc0188c0b010e 0x206c40a849711ae 0x20843b68803101a) (w 0x140518c7b0f6a 0xf4000852b0a36 0x6c0064009804a 0x1bfc1b680158232)))))) (q (q (q (q (w 0x2f543728089080e 0x1eac3d6834f071e 0x1c000851b000a 0x13a00dc0250a56) (w 0x1400a4027807e 0x61a00ac025000e 0xae012803d000a 0x2c00d8015004d)) (q (w 0x4541378028802b 0x645d781010222 0x146c0048015002e 0x3402382690002) (w 0xac08c8025000e 0x1400580210a56 0x45c0088bce8013 0x2400f80010a36))) (q (q (w 0x3a004c025000a 0x39400982b713c6 0x6b4002800b0856 0x2400182df004a) (w 0x5c0f08d62801b 0xb7c01280070016 0x772007c0090006 0x3429588d7002a)) (q (w 0x132401e800b001e 0x69c01184af0a3a 0xc16f800500fa 0x362a005c0250012) (w 0x5c37f807904be 0x2240558a39024a 0x6840ce8081012a 0x147455184c9007a)))) (q (q (w 0x69c0118009095e 0x146c08b807d0006 0x14005801f0002 0x1c0a34003804a) (w 0x7a003c025000a 0x40038037032e 0x14012807d0006 0x1c00e80368013)) (q (w 0xc0008009002e 0x2802500fa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h84 h86 h95 h96 h97 h103 h109 h114 h119 h123 h125 h128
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
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2084043 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4149,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1048 u22 22),(R Z2060 u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨Z300,Z1280,Z2233,Z3375⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),(R Z3903 u96 96)⟩,⟨Z703,(R u98 Z1839 98),Z2700,Z4030⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 (R u82 Z1114 82) 86),(R (R Z2115 u97 97) u109 109),Z2994⟩,⟨(R (R Z352 u79 79) u103 103),Z1344,Z2258,Z3545⟩,⟨Z547,Z1536,Z2499,(R Z3925 u96 96)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1911 34),Z2755,(R Z4050 u96 96)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1167,(R u98 Z2158 98),Z3111⟩,⟨Z402,Z1395,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3644⟩,⟨Z608,(R u98 Z1736 98),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3947⟩,⟨(R u18 Z898 18),Z1955,(R u86 Z2799 86),(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u86 Z1212 86),Z2200,Z3220⟩,⟨(R u65 Z443 65),(R (R (R Z1441 u84 84) u90 90) u96 96),Z2344,Z3816⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1798 u97 97) u103 103),Z2655,Z4001⟩,⟨(R (R Z966 u81 81) u84 84),(R u39 Z2019 39),(R (R Z2907 u119 119) u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1057 86),(R u45 Z2065 45),Z2965⟩,⟨(R u39 (R u15 Z309 15) 39),(R (R Z1286 u81 81) u90 90),Z2240,Z3427⟩,⟨(R u15 Z519 15),Z1501,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3910⟩,⟨Z713,Z1852,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4034⟩⟩,⟨⟨(R u65 Z126 65),(R u86 (R u82 Z1121 82) 86),(R u34 Z2122 34),(R (R Z3015 u90 90) u114 114)⟩,⟨Z383,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2265,Z3560⟩,⟨(R Z559 u79 79),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2525,Z3932⟩,⟨Z818,(R u34 Z1924 34),(R Z2776 u22 22),Z4057⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1180 u95 95) u119 119),Z2166,(R (R Z3118 u123 123) u128 128)⟩,⟨Z406,Z1400,Z2329,Z3726⟩,⟨Z614,(R u39 Z1751 39),Z2624,Z3955⟩,⟨Z924,(R u39 Z1971 39),Z2872,(R Z4078 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u111 Z2209 111),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1452,Z2368,Z3847⟩,⟨Z652,(R u34 Z1802 34),Z2670,Z4011⟩,⟨(R u18 Z974 18),Z2028,Z2912,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4159,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R u45 Z2077 45),Z2971⟩,⟨(R u15 Z317 15),(R u18 Z1299 18),Z2247,Z3493⟩,⟨(R u15 Z525 15),Z1510,(R u111 Z2463 111),Z3915⟩,⟨Z719,(R u45 (R u39 Z1867 39) 45),Z2733,Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1132,(R u34 Z2134 34),Z3085⟩,⟨Z392,Z1370,Z2269,Z3613⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1937 98),Z2782,Z4062⟩⟩,⟨⟨(R u1 Z211 1),Z1190,Z2179,Z3177⟩,⟨(R u1 Z421 1),Z1404,(R u45 Z2333 45),Z3774⟩,⟨Z618,(R u39 Z1764 39),(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨Z938,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4093⟩⟩,⟨⟨Z275,Z1248,Z2224,Z3318⟩,⟨(R Z484 u2 2),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2374,Z3866⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1814 34),Z2679,Z4018⟩,⟨(R u18 Z985 18),Z2052,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u86 (R u82 Z1107 82) 86),Z2093,Z2989⟩,⟨Z332,(R u18 Z1306 18),Z2254,Z3506⟩,⟨Z536,(R Z1521 u22 22),(R u111 Z2470 111),Z3920⟩,⟨Z723,(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z2750 u119 119) u125 125),Z4046⟩⟩,⟨⟨Z172,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2151 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z397,(R Z1391 u123 123),(R u45 Z2281 45),Z3637⟩,⟨Z603,(R u34 Z1721 34),Z2594,Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R u86 Z2789 86),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1200,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1412,(R u45 Z2339 45),Z3799⟩,⟨(R u15 Z630 15),Z1781,Z2647,Z3985⟩,⟨Z962,(R u39 Z2015 39),Z2898,Z4101⟩⟩,⟨⟨(R u86 Z287 86),Z1260,Z2229,Z3325⟩,⟨Z498,Z1478,(R Z2378 u109 109),Z3898⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1829 98),(R (R Z2695 u84 84) u114 114),Z4025⟩,⟨Z1039,Z2056,Z2947,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4151,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u86 Z1051 86),(R Z2061 u103 103),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u39 Z304 39),(R (R Z1282 u81 81) u90 90),Z2235,Z3415⟩,⟨(R u15 Z513 15),(R (R Z1497 u95 95) u125 125),Z2435,Z3904⟩,⟨Z704,(R u98 Z1840 98),Z2706,Z4031⟩⟩,⟨⟨(R u65 Z117 65),(R u86 (R u82 Z1115 82) 86),(R (R Z2116 u97 97) u109 109),Z2997⟩,⟨Z353,Z1349,Z2259,Z3547⟩,⟨Z548,(R u86 Z1546 86),Z2511,Z3926⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z2756,Z4051⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1176 u95 95),(R u98 Z2160 98),Z3112⟩,⟨Z403,Z1397,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3651⟩,⟨Z611,(R u98 Z1739 98),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3950⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u39 Z1959 39),(R Z2800 u114 114),(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u111 Z2201 111),Z3222⟩,⟨(R u65 Z446 65),(R (R (R Z1442 u84 84) u90 90) u96 96),Z2345,Z3817⟩,⟨(R u45 Z637 45),Z1799,Z2656,Z4005⟩,⟨(R (R Z967 u81 81) u84 84),(R u39 Z2020 39),(R (R Z2909 u119 119) u128 128),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 Z1058 86),Z2067,Z2966⟩,⟨(R u39 Z310 39),(R u18 Z1290 18),Z2241,Z3488⟩,⟨Z521,Z1503,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3912⟩,⟨Z716,(R u45 (R u39 Z1854 39) 45),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4035 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u86 Z1126 86),(R u34 Z2125 34),(R (R Z3016 u90 90) u114 114)⟩,⟨Z384,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2266,Z3598⟩,⟨(R Z560 u79 79),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3934⟩,⟨Z821,(R Z1929 u166 166),(R Z2778 u22 22),Z4059⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1181 u95 95) u119 119),Z2170,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z411 1),Z1401,(R u45 Z2330 45),Z3756⟩,⟨Z615,(R u39 Z1752 39),Z2630,Z3956⟩,⟨Z934,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2875,Z4081⟩⟩,⟨⟨Z244,Z1236,(R u111 Z2214 111),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1453,Z2369,Z3848⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1810 34),Z2671,Z4013⟩,⟨(R u18 Z981 18),Z2029,Z2920,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1065,Z2080,Z2972⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1302 18),Z2250,Z3495⟩,⟨(R u15 Z529 15),Z1512,(R u111 Z2465 111),Z3916⟩,⟨Z720,(R u45 Z1872 45),Z2736,Z4042⟩⟩,⟨⟨Z139,Z1135,(R u34 Z2137 34),Z3086⟩,⟨Z394,Z1381,Z2270,Z3632⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),(R u86 Z2783 86),Z4063⟩⟩,⟨⟨(R u1 Z212 1),Z1191,Z2185,Z3194⟩,⟨(R u1 Z423 1),Z1406,(R u45 Z2335 45),Z3793⟩,⟨(R u15 Z621 15),(R u39 Z1765 39),(R Z2643 u119 119),Z3960⟩,⟨Z941,Z2011,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4095⟩⟩,⟨⟨(R u86 Z276 86),Z1254,Z2226,Z3319⟩,⟨Z486,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2375,Z3868⟩,⟨Z671,(R u98 Z1826 98),Z2681,(R Z4019 u96 96)⟩,⟨Z1023,Z2053,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 (R u82 Z1108 82) 86),Z2100,Z2990⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1308 18),Z2255,Z3517⟩,⟨Z541,(R Z1525 u22 22),Z2472,Z3922⟩,⟨(R u15 Z735 15),Z1905,(R Z2751 u125 125),Z4047⟩⟩,⟨⟨Z174,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2152 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z398,(R (R Z1392 u95 95) u123 123),(R u45 Z2283 45),Z3639⟩,⟨Z605,(R u34 Z1724 34),Z2597,Z3944⟩,⟨(R u18 Z885 18),(R u98 Z1948 98),Z2793,(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),Z1202,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1413,Z2341,Z3800⟩,⟨(R u45 (R u15 Z631 15) 45),Z1792,Z2652,(R Z3987 u96 96)⟩,⟨Z963,(R u39 Z2016 39),Z2901,Z4115⟩⟩,⟨⟨Z288,Z1273,Z2230,Z3327⟩,⟨(R (R Z506 u66 66) u90 90),Z1479,(R Z2379 u109 109),Z3900⟩,⟨Z698,(R u98 Z1836 98),(R (R Z2696 u84 84) u114 114),Z4026⟩,⟨Z1043,Z2057,Z2948,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 Z1052 86),(R Z2062 u103 103),(R Z2962 u123 123)⟩,⟨(R u39 Z307 39),(R (R Z1283 u81 81) u90 90),Z2236,Z3417⟩,⟨(R u15 Z517 15),(R (R Z1499 u95 95) u125 125),Z2446,Z3907⟩,⟨Z706,(R u98 Z1841 98),Z2707,Z4032⟩⟩,⟨⟨(R u65 Z118 65),(R u86 (R u82 Z1119 82) 86),Z2117,Z3003⟩,⟨Z356,Z1355,Z2261,Z3553⟩,⟨Z554,(R (R Z1549 u90 90) u96 96),Z2512,Z3929⟩,⟨Z814,(R u34 Z1917 34),Z2761,Z4054⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3113⟩,⟨Z404,Z1398,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3697⟩,⟨Z612,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3952⟩,⟨Z917,(R u39 Z1962 39),Z2859,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u86 Z1224 86),(R u111 Z2203 111),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R (R (R Z1446 u84 84) u90 90) u96 96),Z2348,Z3823⟩,⟨(R u45 Z638 45),(R u34 Z1800 34),Z2664,Z4007⟩,⟨(R u18 Z971 18),(R u39 Z2021 39),(R (R Z2910 u119 119) u128 128),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4157,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u86 Z1059 86),(R u45 Z2070 45),Z2968⟩,⟨(R u15 Z314 15),(R u18 Z1293 18),Z2242,Z3489⟩,⟨Z522,Z1504,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3913⟩,⟨Z717,(R u39 Z1855 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4036⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u34 Z2128 34),(R (R Z3017 u90 90) u114 114)⟩,⟨Z386,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2267,Z3602⟩,⟨(R Z564 u79 79),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3935⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1932 98),(R Z2779 u22 22),Z4060⟩⟩,⟨⟨(R u1 Z206 1),Z1182,Z2172,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1402,(R u45 Z2331 45),Z3765⟩,⟨Z616,Z1754,Z2636,Z3957⟩,⟨Z935,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2878,Z4085⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),Z1242,(R Z2220 u123 123),(R Z3229 u128 128)⟩,⟨Z455,Z1455,Z2370,Z3849⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1811 34),Z2673,Z4015⟩,⟨(R u18 Z982 18),Z2031,Z2932,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R u45 Z2083 45),Z2977⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1303 18),Z2252,Z3496⟩,⟨(R u15 Z530 15),Z1513,(R u111 Z2466 111),Z3917⟩,⟨Z721,Z1888,(R (R Z2747 u119 119) u125 125),Z4044⟩⟩,⟨⟨Z141,(R (R Z1150 u31 31) u151 151),(R u98 Z2145 98),Z3087⟩,⟨Z395,(R (R Z1389 u95 95) u123 123),Z2271,Z3633⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z2787,Z4064⟩⟩,⟨⟨(R u1 Z213 1),Z1192,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3195⟩,⟨(R u1 Z424 1),Z1407,(R u45 Z2336 45),Z3794⟩,⟨(R u45 (R u15 Z622 15) 45),Z1770,(R (R Z2645 u119 119) u123 123),Z3981⟩,⟨Z960,(R u39 Z2013 39),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4097⟩⟩,⟨⟨(R u86 Z281 86),Z1256,Z2227,Z3321⟩,⟨Z489,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2376 u109 109),Z3895⟩,⟨Z681,(R u98 Z1827 98),Z2690,Z4020⟩,⟨Z1037,Z2054,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u86 (R u82 Z1109 82) 86),Z2106,Z2991⟩,⟨(R (R Z350 u79 79) u103 103),Z1341,Z2256,Z3521⟩,⟨Z542,(R u86 Z1534 86),(R Z2487 u128 128),Z3923⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1906 34),(R (R Z2752 u119 119) u125 125),Z4048⟩⟩,⟨⟨Z176,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2154 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),(R u45 Z2285 45),Z3641⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),Z2598,Z3945⟩,⟨(R u18 Z887 18),(R u98 Z1949 98),(R u86 Z2794 86),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1205 u22 22),(R u111 Z2197 111),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1414,Z2342,Z3810⟩,⟨(R u15 Z632 15),(R (R Z1794 u97 97) u103 103),Z2653,Z3995⟩,⟨(R (R Z964 u81 81) u84 84),(R u39 Z2017 39),Z2904,Z4116⟩⟩,⟨⟨(R u86 Z289 86),Z1274,Z2231,Z3328⟩,⟨(R (R Z509 u66 66) u90 90),Z1490,(R Z2380 u109 109),Z3901⟩,⟨Z701,(R u98 Z1837 98),(R (R Z2697 u84 84) u114 114),Z4028⟩,⟨(R Z1044 u22 22),(R Z2058 u103 103),Z2958,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 Z1053 86),Z2064,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u15 Z308 15),(R (R Z1285 u81 81) u90 90),Z2239,Z3424⟩,⟨(R u15 Z518 15),Z1500,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3909⟩,⟨Z711,Z1850,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4033⟩⟩,⟨⟨(R u65 Z125 65),(R u86 (R u82 Z1120 82) 86),(R u34 Z2119 34),(R (R Z3013 u90 90) u114 114)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2262,Z3559⟩,⟨Z558,Z1617,Z2513,Z3931⟩,⟨Z816,(R u34 Z1922 34),Z2767,Z4056⟩⟩,⟨⟨Z194,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3117⟩,⟨Z405,Z1399,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3703⟩,⟨Z613,Z1746,Z2623,Z3953⟩,⟨Z922,(R u39 Z1965 39),Z2871,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1233 u84 84) u96 96),(R u111 Z2207 111),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1447,Z2367,Z3842⟩,⟨Z650,(R u34 Z1801 34),Z2665,Z4009⟩,⟨(R u18 Z972 18),Z2025,(R Z2911 u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1063,(R u45 Z2076 45),Z2969⟩,⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1297 18),Z2243,Z3491⟩,⟨(R u15 Z524 15),Z1507,(R u111 Z2462 111),Z3914⟩,⟨Z718,(R u45 (R u39 Z1866 39) 45),Z2732,Z4039⟩⟩,⟨⟨(R u65 Z129 65),Z1130,(R u34 Z2131 34),Z3071⟩,⟨Z388,Z1369,Z2268,Z3604⟩,⟨Z565,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3936⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1936 98),Z2781,Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1187,Z2174,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1403,(R u45 Z2332 45),Z3773⟩,⟨Z617,(R u39 Z1763 39),(R (R Z2641 u119 119) u123 123),Z3958⟩,⟨Z936,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1247,Z2223,Z3317⟩,⟨(R Z483 u2 2),Z1464,Z2371,Z3854⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1813 34),Z2678,Z4017⟩,⟨(R u18 Z983 18),Z2051,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4162,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u86 (R u82 Z1103 82) 86),Z2088,Z2978⟩,⟨Z329,(R u18 Z1305 18),Z2253,Z3505⟩,⟨(R u15 Z531 15),Z1516,(R u111 Z2468 111),Z3918⟩,⟨Z722,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2748 u119 119) u125 125),Z4045⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3091⟩,⟨Z396,(R (R Z1390 u95 95) u123 123),Z2275,Z3635⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R u86 Z2788 86),(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1199,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3197⟩,⟨(R u1 Z426 1),Z1411,(R u45 Z2337 45),Z3795⟩,⟨(R u45 Z628 45),Z1780,(R (R Z2646 u119 119) u123 123),Z3983⟩,⟨Z961,(R u39 Z2014 39),Z2897,Z4099⟩⟩,⟨⟨(R u86 Z283 86),Z1259,Z2228,Z3323⟩,⟨Z492,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2377 u109 109),Z3896⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1828 98),(R Z2694 u114 114),Z4023⟩,⟨Z1038,Z2055,Z2946,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u86 (R u82 Z1113 82) 86),(R (R Z2112 u97 97) u109 109),Z2992⟩,⟨(R (R Z351 u79 79) u103 103),Z1343,Z2257,Z3524⟩,⟨Z546,(R u86 Z1535 86),Z2488,Z3924⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1910 34),Z2753,Z4049⟩⟩,⟨⟨Z185,Z1161,(R u98 Z2157 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z401,Z1394,(R u45 Z2294 45),Z3642⟩,⟨Z607,(R u98 Z1735 98),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3946 u96 96)⟩,⟨(R u18 Z893 18),(R u98 Z1950 98),(R u86 Z2795 86),(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1211 86),Z2198,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1430,Z2343,Z3813⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z1795 u97 97) u103 103),Z2654,Z3999⟩,⟨(R (R Z965 u81 81) u84 84),(R u39 Z2018 39),(R (R Z2906 u119 119) u128 128),Z4118⟩⟩,⟨⟨(R u86 Z293 86),Z1277,Z2232,Z3359⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3902⟩,⟨Z702,(R u98 Z1838 98),(R (R Z2699 u84 84) u114 114),Z4029⟩,⟨(R Z1046 u22 22),(R Z2059 u103 103),(R (R Z2959 u123 123) u125 125),Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
