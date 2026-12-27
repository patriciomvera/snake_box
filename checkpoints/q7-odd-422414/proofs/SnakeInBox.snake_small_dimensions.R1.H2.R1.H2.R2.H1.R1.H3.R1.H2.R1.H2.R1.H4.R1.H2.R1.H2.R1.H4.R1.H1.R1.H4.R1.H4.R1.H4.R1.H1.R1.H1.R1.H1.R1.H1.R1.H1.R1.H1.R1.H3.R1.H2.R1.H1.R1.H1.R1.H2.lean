import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 118210990497927) (lf 136904835670185)) (node (node (lf 112711552835723) (lf 15704342595) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 123709085556881) (lf 68727597867093)) (node (lf 117108525670547) (lf 4094074901) (lf 53332287348761) (lf 3260709)) (node (lf 102814874558611) (lf 32439015923739) (lf 1135030266232406172) (lf 123154966773776))) (node (node (node (lf 4764852231) (lf 128654538260526) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 13490512009) (lf 129758144315562)) (node (node (lf 3154239495) (lf 15033213024) (lf 3154239495) (lf 3154239495)) (lf 216198623455920142) (lf 133605092925651) (lf 9150688575524852891828)) (node (lf 3691175943) (lf 30239925518358) (lf 119311441764505) (lf 3277117)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 123709890896033) (lf 13087473688))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 1679437) (lf 15906480301)) (node (node (lf 114909770817679) (lf 128658296356966) (lf 114909770817679) (lf 114909770817679)) (lf 11215841098488869093392) (lf 14295916693) (lf 136905573990584)) (node (lf 1253401) (lf 66524816023607) (lf 6241804315) (lf 3162467)) (node (lf 106113677861009) (lf 12953518240) (lf 1908965) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 123158187999296) (lf 5033385995) (lf 5033385995)) (lf 90068884478223274941366282) (lf 5436432455) (lf 63228495937586)) (node (lf 10134659219) (lf 133602810945683) (lf 47834259308566) (lf 139104597410012)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 68725987057749) (lf 3309941)) (node (lf 1859747) (lf 1745091) (lf 1044962122311188646) (lf 12483584058)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 1035937878814244998) (lf 59930565173291)) (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 14027399313) (lf 112434676557187076642734132)) (node (lf 117110136348821) (lf 12148170901) (lf 66526963769429) (lf 3309863)) (node (lf 102265051635850) (lf 32438948806682) (lf 1843297) (lf 128652524994576))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 15638143177) (lf 68726792478797)) (node (node (lf 96216999387275) (lf 133055940280416) (lf 96216999387275) (lf 96216999387275)) (lf 25841342136334) (lf 1089987672217763986) (lf 66528306077785)) (node (lf 100615582834835) (lf 100617327796375) (lf 119311441666201) (lf 3227973)) (node (lf 990879889489035404) (lf 68723839311917) (lf 106993846205060452603936802) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 7315529805) (lf 15839592656)) (node (node (lf 7674566190327676371080) (lf 133056611369066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284424723) (lf 16443482325) (lf 68727329366077)) (node (lf 396347555212083208) (lf 66524816023605) (lf 6174687258) (lf 3211625)) (node (lf 1008894837687255184) (lf 1597507) (lf 57731273482311) (lf 10469810204))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 5369315398) (lf 133605898215603)) (node (lf 10403111059) (lf 133603213598867) (lf 14564384967) (lf 3260675)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 68725987057693) (lf 3219847)) (node (lf 827437) (lf 1745101) (lf 66527500755017) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 105564793733166) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 7047028807) (lf 59380809154602)) (node (node (lf 1140973575) (lf 123159664394326) (lf 1140973575) (lf 1140973575)) (lf 11611234445) (lf 5839167571) (lf 139104664576213)) (node (lf 1237015) (lf 16443154581) (lf 53332287234073) (lf 3178801)) (node (lf 414364153013288972) (lf 12550750362) (lf 6510313552) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 630859) (lf 13429788191944442740780)) (node (node (lf 95667176464518) (lf 15704342629) (lf 95667176464518) (lf 95667176464518)) (lf 11745411214) (lf 7852433491) (lf 66528238960696)) (node (lf 118209782161559) (lf 101167352037526) (lf 136903762026649) (lf 3211591)) (node (lf 180238) (lf 95509714816837451367415836) (lf 8634112179769926238370) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 126456320278586) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 15906480331) (lf 15839592656)) (node (node (lf 936836693155217544) (lf 138554706460786) (lf 936836693155217544) (lf 936836693155217544)) (lf 92484965266054652776169490) (lf 1761367) (lf 68727262249020)) (node (lf 101715094462601) (lf 94298575369917379513745432) (lf 6510321749) (lf 3342697)) (node (lf 1335331) (lf 811075) (lf 57181517430822) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 1712209) (lf 1099011914909499570)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 14430036119) (lf 3326217)) (node (lf 3959660571) (lf 136901614182553) (lf 139103322218701) (lf 10939924496)) (node (lf 1417379) (lf 1630279) (lf 16712016103) (lf 15033172003)))) (node (node (node (node (lf 1006706695) (lf 123156980039726) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 5973286921) (lf 130307900137643)) (node (node (lf 3154255887) (lf 128657222615126) (lf 3154255887) (lf 3154255887)) (lf 1433647) (lf 5839151123) (lf 139104933028021)) (node (lf 5838675991) (lf 30239992635415) (lf 103971162662587912732344344) (lf 3277107)) (node (lf 121506572230805) (lf 35738222026781) (lf 15101304993) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 7181262859) (lf 139104127639757)) (node (node (lf 360314359609671688) (lf 16643981413) (lf 360314359609671688) (lf 360314359609671688)) (lf 26941189333009) (lf 7852433429) (lf 136905641238713)) (node (lf 963853893275631750) (lf 31339772813337) (lf 136903761928345) (lf 3211609)) (node (lf 123705863938201) (lf 4362567736) (lf 860261) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 14027432077) (lf 63228563054643)) (node (lf 3422740499) (lf 100617462112403) (lf 47834326425623) (lf 139104597410012)) (node (lf 119309428007061) (lf 106115288719529) (lf 8389369941) (lf 3342701)) (node (lf 811043) (lf 1859779) (lf 128108608413863) (lf 11678277678))) (node (node (node (lf 9887797121270329483274) (lf 1597541) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 6862972516324592599178) (lf 5436416017) (lf 66528306159701)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 66526426882133) (lf 3211543)) (node (lf 221203) (lf 9150449853405299277976) (lf 139103053652125) (lf 105562780467216)) (node (lf 1876137) (lf 5839052807) (lf 136904835915945) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 127008023044231) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 15705071722) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 14027432081) (lf 68727597867061)) (node (lf 99516339658901) (lf 7852236853) (lf 66526426882121) (lf 3309861)) (node (lf 102814874558603) (lf 32989308665898) (lf 1135028616360984732) (lf 9664503824))) (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 14564335817) (lf 1062978719843958954)) (node (node (lf 122887) (lf 15369764960) (lf 122887) (lf 122887)) (lf 26391433527334) (lf 118211795902611) (lf 9298262528114529304756)) (node (lf 5838659591) (lf 101717107957927) (lf 136904298930391) (lf 3350935)) (node (lf 990879889489084564) (lf 35738221977629) (lf 1013430876934635680) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 105565599039546) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 5436448843) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 133056342933606) (lf 114908697043081) (lf 114908697043081)) (lf 11215908654132547092496) (lf 14832836821) (lf 136904768684216)) (node (lf 48932092846103) (lf 31339772715033) (lf 6241738779) (lf 3309923)) (node (lf 123705863905425) (lf 1581216) (lf 1941733) (lf 13087506460))) (node (node (node (lf 9597722763) (lf 12885729344) (lf 9597722763) (lf 9597722763)) (lf 90068884532266470469812234) (lf 5436432399) (lf 134706483716307)) (node (lf 10403094675) (lf 102816619585683) (lf 14564384979) (lf 3162371)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 53332555767837) (lf 3342709)) (node (lf 434211) (lf 1679561) (lf 127558852591782) (lf 12885426211)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 1646665) (lf 58830516477995)) (node (node (lf 918828892453707914) (lf 16644595832) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 15101206673) (lf 139104933028083)) (node (lf 810733705035423890) (lf 16443154611) (lf 53332287332377) (lf 3162411)) (node (lf 102264984453258) (lf 102816351084699) (lf 53332555800657) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 15638012041) (lf 68726792478765)) (node (node (lf 96216999387271) (lf 136354475212896) (lf 96216999387271) (lf 96216999387271)) (lf 96218677297294) (lf 1089988771729391762) (lf 66528306077753)) (node (lf 118207768879251) (lf 101167352135846) (lf 136903762043033) (lf 3260741)) (node (lf 1812127759) (lf 68723839311901) (lf 106994141352965631956762658) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 7315496973) (lf 1933544)) (node (node (lf 936828446616682632) (lf 136355146301546) (lf 936828446616682632) (lf 936828446616682632)) (lf 63225878470707) (lf 14832803989) (lf 68727329235005)) (node (lf 101715094462613) (lf 35737953443865) (lf 6174621722) (lf 3228009)) (node (lf 1008911880453062808) (lf 581699) (lf 57731273482279) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 5369315342) (lf 134156727894226)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 14564384919) (lf 3293443)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 105181121531399715324264476) (lf 83572547584016)) (node (lf 827445) (lf 1876173) (lf 66527500754985) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 5973352521) (lf 58830449360938)) (node (node (lf 1140973575) (lf 14362124374) (lf 1140973575) (lf 1140973575)) (lf 15906218155) (lf 63227757764691) (lf 139104664576181)) (node (lf 1677910035) (lf 1499191) (lf 66526963769369) (lf 3244337)) (node (lf 88521223397525) (lf 102816283967642) (lf 6510280784) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 7181279307) (lf 16980484331)) (node (node (lf 95667109314694) (lf 15705350250) (lf 95667109314694) (lf 95667109314694)) (lf 96218677297294) (lf 6241853525) (lf 66528238829624)) (node (lf 118209782145171) (lf 100617260679318) (lf 136904298930377) (lf 3342663)) (node (lf 1745010702) (lf 1581121) (lf 8929260084949279064226) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 13758980237) (lf 1990771)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 68727262117948)) (node (lf 101715631349909) (lf 106115288719541) (lf 6510321741) (lf 3178861)) (node (lf 319523) (lf 1630403) (lf 56631426072614) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 6510223437) (lf 133605831098546)) (node (lf 14161436819) (lf 1482805) (lf 972895731106496662) (lf 3244301)) (node (lf 237595) (lf 7084382990303170461848) (lf 123709890863261) (lf 95667175669776)) (node (lf 1482915) (lf 5839069255) (lf 15638257865) (lf 15033720928)))) (node (node (node (node (lf 4764803079) (lf 11677769774) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 14027399367) (lf 129207851638955)) (node (node (lf 3154239499) (lf 133055269191766) (lf 3154239499) (lf 3154239499)) (lf 26941189349415) (lf 63227757748243) (lf 136905641074869)) (node (lf 47832447000599) (lf 30790016974886) (lf 103972048106303450790821912) (lf 3309875)) (node (lf 121506572230797) (lf 68723839311931) (lf 15101272273) (lf 102264782405656))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 7181262859) (lf 139104127639725)) (node (node (lf 79724190736521) (lf 16644874360) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622097) (lf 14564368595) (lf 136905641107641)) (node (lf 963870386017198226) (lf 66524279136309) (lf 8265118743802991411352) (lf 3277145)) (node (lf 106113677893777) (lf 4362567728) (lf 893029) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 15906611405) (lf 63779392733266)) (node (lf 5570224147) (lf 133602945179827) (lf 48384350765126) (lf 16980541676)) (node (lf 101715631349897) (lf 106115288719513) (lf 6241820701) (lf 3285391)) (node (lf 1368227) (lf 11953940565911115726914) (lf 127008828350631) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 1876163) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 6510223377) (lf 66528306159669)) (node (lf 86321931657363) (lf 4094107701) (lf 48934106603545) (lf 3178789)) (node (lf 3959644171) (lf 1531963) (lf 1135030266232471756) (lf 9664225296)) (node (lf 1482925) (lf 6912794631) (lf 16712016073) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1035945575462789314) (lf 1925227)) (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 15101206729) (lf 112434528969722038816768052)) (node (lf 117108525703317) (lf 7852171285) (lf 48934106505241) (lf 3326245)) (node (lf 85772310036618) (lf 32989308665882) (lf 1843415) (lf 15369109520))) (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 15638077641) (lf 129207784521898)) (node (node (lf 3154239495) (lf 126458870415456) (lf 3154239495) (lf 3154239495)) (lf 26391433527310) (lf 133605092909203) (lf 9298276040562678857908)) (node (lf 5838921751) (lf 101717107957911) (lf 123709622509721) (lf 3178821)) (node (lf 990879889489084556) (lf 68723839311925) (lf 1859683) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 12482797626) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 114909770817673) (lf 136354877866086) (lf 114909770817673) (lf 114909770817673)) (lf 1466419) (lf 16443449557) (lf 2072701)) (node (lf 48932092846089) (lf 66524279136281) (lf 5570650139) (lf 3342691)) (node (lf 123708011454617) (lf 12953518240) (lf 2007269) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 15369502784) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 5436399631) (lf 134706483716275)) (node (lf 12013707411) (lf 133603213631667) (lf 119311441748167) (lf 3187075)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 68725987057741) (lf 3252619)) (node (lf 827433) (lf 1745097) (lf 127008761233574) (lf 12886237248)))) (node (node (node (node (lf 1335435) (lf 100067235512366) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 5436416071) (lf 59380809351242)) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 1008921229187940496) (lf 136905641320661)) (node (lf 954862087250813074) (lf 12416622741) (lf 66526426865689) (lf 3244331)) (node (lf 1286173) (lf 12550815914) (lf 53332488683600) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 8486322024707362447522) (lf 8560262142083443769480) (lf 68726792233005)) (node (node (lf 79174434898054) (lf 138553498501216) (lf 79174434898054) (lf 79174434898054)) (lf 11745444006) (lf 1744981) (lf 66528305946681)) (node (lf 100615582834823) (lf 101167352135830) (lf 136904298930389) (lf 3293509)) (node (lf 213014) (lf 68723570810909) (lf 106994141370980030466244642) (lf 128653061865496))) (node (node (node (lf 110512261177481) (lf 12483076154) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 14027432139) (lf 1933520)) (node (node (lf 936836693155233932) (lf 138554169589866) (lf 936836693155233932) (lf 936836693155233932)) (lf 63225610002451) (lf 16443416725) (lf 68726792364093)) (node (lf 88520954929289) (lf 66524816023593) (lf 5503533082) (lf 3260777)) (node (lf 1008911880453062800) (lf 614467) (lf 57181517660230) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 5369282574) (lf 134156727894194)) (node (lf 14161207443) (lf 8929061901273753084066) (lf 14430134471) (lf 3326211)) (node (lf 1269787) (lf 136902151184553) (lf 139103322218709) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 1876181) (lf 13282128667113555558440) (lf 14362001443)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 88859811120682653817520134) (lf 7047094345) (lf 130307900334283)) (node (node (lf 3154255887) (lf 15369683030) (lf 3154255887) (lf 3154255887)) (lf 15906218125) (lf 7718215763) (lf 134706483601589)) (node (lf 1677910023) (lf 31339772796951) (lf 66526426767385) (lf 3309873)) (node (lf 121506840682651) (lf 35738222026805) (lf 15101305049) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 876619) (lf 15906726093)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 7852466261) (lf 66527433523256)) (node (lf 118209782145159) (lf 1515577) (lf 123709622395033) (lf 3162451)) (node (lf 88521223381137) (lf 35738222010417) (lf 8929278099347788546210) (lf 10469269532))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 14832771277) (lf 64329148555347)) (node (lf 1812111379) (lf 92487031319405306755432466) (lf 48934106587159) (lf 68726725247036)) (node (lf 119307817394325) (lf 101717107974297) (lf 8389402717) (lf 3244397)) (node (lf 352291) (lf 1663171) (lf 128108608643271) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 15033172035) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 5436448785) (lf 2007157)) (node (lf 7748434236364146507923) (lf 3825639475) (lf 1777753) (lf 3227925)) (node (lf 3959660571) (lf 9150449853405433594024) (lf 139103322218653) (lf 100065222246416)) (node (lf 1417385) (lf 6912811079) (lf 15638257833) (lf 827427)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 14564270279) (lf 129758144512202)) (node (node (lf 122891) (lf 136353804124246) (lf 122891) (lf 122891)) (lf 26941189349391) (lf 7718199315) (lf 139104664330421)) (node (lf 3691175955) (lf 30790016974870) (lf 123709622509781) (lf 3211577)) (node (lf 121506572181645) (lf 68723570860085) (lf 15101272225) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 133053121708086) (lf 1122313) (lf 1122313)) (lf 3288670217) (lf 129206375243915) (lf 16980484301)) (node (node (lf 88520417992841) (lf 16912449637) (lf 88520417992841) (lf 88520417992841)) (lf 35737416605713) (lf 14832804051) (lf 136905574121688)) (node (lf 963870386017198214) (lf 35737953558569) (lf 9150593986187708924056) (lf 3178845)) (node (lf 123705863938193) (lf 4362534960) (lf 958565) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 13087801408) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 14832738445) (lf 63779392733234)) (node (lf 3422773267) (lf 102816485367955) (lf 48384350765078) (lf 16980541660)) (node (lf 119309428072601) (lf 136902151184567) (lf 8389369933) (lf 3178869)) (node (lf 1400995) (lf 1646787) (lf 127558852821190) (lf 12215148598))) (node (node (node (lf 95117487743115) (lf 15435874371) (lf 95117487743115) (lf 95117487743115)) (lf 8633913990596238000266) (lf 53331750363153) (lf 68727329415253)) (node (lf 99516071190675) (lf 3825639445) (lf 53332287348809) (lf 3195173)) (node (lf 221195) (lf 33539064487979) (lf 1008927826794610844) (lf 13087408144)) (node (lf 1876141) (lf 98531217821732469624815622) (lf 16712016041) (lf 15704342563))))) (node (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 963880284776317062) (lf 59930565173323)) (node (node (lf 112711552868493) (lf 16241942642) (lf 112711552868493) (lf 112711552868493)) (lf 7315234859) (lf 123709085524113) (lf 112434676543674628493180980)) (node (lf 117110136316053) (lf 12416622771) (lf 66526426882073) (lf 3162407)) (node (lf 102265051635858) (lf 32989308600346) (lf 1835222) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 14027399305) (lf 1941613)) (node (node (lf 385039) (lf 128657893703776) (lf 385039) (lf 385039)) (lf 26391433494542) (lf 963886882651390098) (lf 2039929)) (node (lf 84023517546404981246148614) (lf 101717107859607) (lf 136903762043081) (lf 3195205)) (node (lf 990878240020267148) (lf 35738221912093) (lf 63229100089443) (lf 10201374744))) (node (node (node (lf 110512261111943) (lf 13087752250) (lf 110512261111943) (lf 110512261111943)) (lf 15637749927) (lf 6241787981) (lf 15906709713)) (node (node (lf 720655664502898824) (lf 138553901154406) (lf 720655664502898824) (lf 720655664502898824)) (lf 32439284441139) (lf 14564368533) (lf 68727329366109)) (node (lf 396347555212083220) (lf 35737953542169) (lf 6174687306) (lf 3178857)) (node (lf 123708011454609) (lf 12953518240) (lf 1892455) (lf 123155772080156))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 5033746447) (lf 134706483585203)) (node (lf 14161191059) (lf 133602945163411) (lf 119311441748119) (lf 3195139)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 53332555702301) (lf 3187075)) (node (lf 434221) (lf 1876169) (lf 1908841) (lf 1597475)))) (node (node (node (node (lf 1597579) (lf 102266258800686) (lf 1597579) (lf 1597579)) (lf 56628540137479) (lf 5973286983) (lf 59380809351210)) (node (node (lf 1140973579) (lf 16913031292) (lf 1140973579) (lf 1140973579)) (lf 7315234829) (lf 1728595) (lf 136905641320629)) (node (lf 954862087519248530) (lf 16443187381) (lf 66526963769417) (lf 3309867)) (node (lf 414364153013288980) (lf 12550815898) (lf 6510313560) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 1663051) (lf 13429720636300764741676)) (node (node (lf 95667176464522) (lf 15435874405) (lf 95667176464522) (lf 95667176464522)) (lf 11745443982) (lf 5973385299) (lf 66528238960728)) (node (lf 118207768879239) (lf 828762948696850582) (lf 123709622493337) (lf 3342661)) (node (lf 213006) (lf 68723570745373) (lf 133606435250403) (lf 133051108442136))) (node (node (node (lf 110512261243017) (lf 15369453626) (lf 110512261243017) (lf 110512261243017)) (lf 1044936279962468488) (lf 14832738507) (lf 1900752)) (node (node (lf 936836693155233928) (lf 136355683172466) (lf 936836693155233928) (lf 936836693155233928)) (lf 63225878437907) (lf 9003002018649834406036) (lf 68727262249052)) (node (lf 101715631349911) (lf 66524816023577) (lf 1810525) (lf 3309929)) (node (lf 1008911880453030032) (lf 680003) (lf 57181517660198) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 4966629390) (lf 134156727763122)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 14430134423) (lf 3350935)) (node (lf 1946378251) (lf 136902151184537) (lf 123709890928797) (lf 9663963152)) (node (lf 1384611) (lf 1026937276964864194) (lf 13282196222757233557544) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 7047159881) (lf 130307900334251)) (node (node (lf 139279) (lf 126458199326806) (lf 139279) (lf 139279)) (lf 129753983303820) (lf 7718232147) (lf 139104933028053)) (node (lf 3691192343) (lf 31339772698647) (lf 103972048137830297584173128) (lf 3162419)) (node (lf 86322065875085) (lf 35738222026797) (lf 15101305041) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 15369420854) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 614411) (lf 15906726061)) (node (node (lf 26939175854093) (lf 16242221170) (lf 26939175854093) (lf 26939175854093)) (lf 35737416622121) (lf 7852499029) (lf 136905641238745)) (node (lf 819738705199775878) (lf 35737953558581) (lf 136904298930329) (lf 3277139)) (node (lf 106113677893785) (lf 35738154893360) (lf 827491) (lf 10940022812))) (node (node (node (lf 1006739467) (lf 136351925076026) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 15906513101) (lf 64329148555315)) (node (lf 1812127763) (lf 102816619602099) (lf 48934106488855) (lf 139104664527069)) (node (lf 119307280490633) (lf 136901614297269) (lf 6510321693) (lf 3309933)) (node (lf 417827) (lf 1728707) (lf 128108608643239) (lf 11677319203))) (node (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 6510223433) (lf 68727597867123)) (node (lf 10182981059645284720658) (lf 4094074931) (lf 53332287348821) (lf 3277077)) (node (lf 3959644179) (lf 9150418326558640242840) (lf 139103053717661) (lf 102264245534736)) (node (lf 1482921) (lf 6912925767) (lf 136904835915977) (lf 1335397)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 15638012103) (lf 129758144512170)) (node (node (lf 3154239499) (lf 138552827412566) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 102158438002440724053245970) (lf 9298276040563618513076)) (node (lf 5838659603) (lf 30790016876566) (lf 136903762043093) (lf 3178813)) (node (lf 720662262378037388) (lf 68723570860077) (lf 15101206689) (lf 10201096216))) (node (node (node (lf 9740205152083657170950) (lf 136351656640566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046832169) (lf 112163810721930) (lf 16980484269)) (node (node (lf 114908697059465) (lf 16913309820) (lf 114908697059465) (lf 114908697059465)) (lf 35737416572945) (lf 16443416787) (lf 136905574121656)) (node (lf 963870385950048390) (lf 35737953558553) (lf 6241804363) (lf 3318163)) (node (lf 123708011454621) (lf 1581240) (lf 1876195) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 117660629778496) (lf 2885902347) (lf 2885902347)) (lf 90067113590792198824411146) (lf 15906480269) (lf 63779392602162)) (node (lf 5570256915) (lf 133603213615283) (lf 48384350666774) (lf 16980476124)) (node (lf 119309428007049) (lf 101717107875993) (lf 8389369885) (lf 3277173)) (node (lf 1466531) (lf 1679555) (lf 127558852821158) (lf 12482723875))) (node (node (node (lf 95118293049483) (lf 15436636262) (lf 95118293049483) (lf 95118293049483)) (lf 8633913991695749628042) (lf 15101206733) (lf 68727329415221)) (node (lf 99516339626131) (lf 7852204085) (lf 66526963769431) (lf 3227941)) (node (lf 483355) (lf 33539064487963) (lf 1135030266232471708) (lf 117657408552976)) (node (lf 1876149) (lf 127008023060679) (lf 15638012073) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23561e583d10b99 0x1eaa46bc42307dd 0x5fc0d648d98a26 0x231446c88a491b7) (w 0x23760b6838e91b3 0xfba46fc5af0bb9 0x9cc1c648e18a52 0x239619a832c91c7)) (q (w 0xe42473c2730565 0x23ae0b688e984a2 0xcc2476c1af054a 0x1872477c12d0446) (w 0xb941c648f18cc6 0xf541ec861c91e7 0x23de0bf81ae91eb 0x5247cc2590549))) (q (q (w 0x1c5a47dc1df05d2 0x7b416986fb0ece 0x23f61a0831a8e2f 0x102247fc30f0d49) (w 0x1bc31049018836 0x240e1348637055e 0x6c2482c8dd035d 0xc1c1754907822e)) (q (w 0x242e14986da9213 0x1922486c39b0771 0x1d9437a490f8c66 0x8942ef46f38de6) (w 0x244629586c28deb 0x19ba489c5370d85 0x18cc30e49158d16 0x24661b28200922f)))) (q (q (q (w 0x5248dc5fb0d79 0x5248ec8730fde 0x5248fc80b111e 0x523f2c85d0fca) (w 0x523f9c7f310ee 0x1cba3f0c8470fc2 0x248638283db0dde 0x248e2b8856d07dd)) (q (w 0x238248cc36b1231 0x89415648e18a42 0x249e2e286da924b 0x2c0c349298b86) (w 0xb141c241878312 0x170c2e286d88313 0x20bc3ee80149257 0x24b613382ae8fbb))) (q (q (w 0x217c41883411139 0x24c61128332925f 0x22aa499c52b0d81 0x24d641988610682) (w 0x1fbe44a87ef0401 0xe3249bc72507b5 0x246249cc1dd03be 0x80248cc9391252)) (q (w 0x2464405c8bf1016 0x1c1249cc36506d6 0xaca377c1ed0dde 0xc8c00a870580d6) (w 0x9941c8838d01de 0x24f634586c09277 0x24fe2df85c50cd9 0x25061c780710719))))) (q (q (q (q (w 0x250e40c82710fe5 0x18824a2c2730559 0x1a2c336494784e6 0x252e2d7861e9293) (w 0x231a4a6c5af0ce5 0x1a2c35e494f8be2 0x254e2f8889692a3 0x178a4aac63d0c99)) (q (w 0x256610d89578bea 0x178a4adc1c50781 0x894159495d844a 0x258624b88c292bf) (w 0x258e1cd83990fa9 0x21aa4b2c3ab0775 0xeac4134967892e 0xf642f249698f72))) (q (q (w 0x1c141c8496b87a6 0x205400a470584e2 0x664087496d8fb2 0x229a4b7c0e30996) (w 0xc2408749718b4e 0x25d60b987c692e7 0x25de2df85c50cd5 0x193a4bcc271055d)) (q (w 0x76c11749019202 0x25ee123864e845f 0x193432584250c05 0x17042e286be92fb) (w 0x4a4171832c92ff 0x108c214864e9303 0x205c27f88249307 0x1f1c2af88ac930b)))) (q (q (q (w 0x7d40fd8376930f 0x262e15d83bc9313 0x193c32584570c89 0x19124c6c1f90496) (w 0xc1c1c746458b86 0x26463b386e2931f 0x264e0f680010df6 0x1ac212ac25504b6)) (q (w 0x144c35949958bce 0x232c1a08868932f 0x1b9437180009333 0x1b9633b865e8dc7) (w 0x266e19f83410f61 0x2092116c1db0459 0x20424cec85704b2 0xaa24cfc80d0682))) (q (q (w 0xd144cb49a18416 0x269610585d29347 0x16ce0f085bf0b65 0x269e03880730c49) (w 0x192c32684250919 0x1b403786249353 0x26b61a083bc9357 0x15f24d7c6330c3d)) (q (w 0x19d436e49b18992 0x26d631986d89367 0x26de42e83411115 0x1b724dcc4c50d41) (w 0x153c4d949bb8616 0x26fe12c8610937b 0xefa4e0c6750db5 0x189c36f49c386b2)))))) (q (q (q (q (q (w 0x271e2f98648938b 0xc6a4e4c2030bc1 0x189c32449cb8416 0x273e26486de939b) (w 0x1cd639287670e69 0xe4a4e8c6970db9 0xd1443649d384a2 0x275e1d087be93ab)) (q (w 0x21b24ecc4c307dd 0x276e33a86770d7a 0xde24eec53307dd 0xc3c35149df83ea) (w 0x8ba4f0c6bd0d86 0xccc4f1c32d0486 0x1e843ca801493cb 0x44c887248f2b))) (q (q (w 0xb244c9472587b6 0x7bc00a42c7858e 0x264624283ee83df 0x279e35e85c513c1) (w 0xcca4f4c5a50cd9 0xb941c949eb85ca 0x248649081ec93db 0x225a4f7c4c50db1)) (q (w 0x16fc2d849f18416 0x7e402683ee8b63 0x27ce20e8406809b 0x15fe2bf83e90b01) (w 0x19aa2c0c2e5071d 0x149c35e49f58992 0x92c36049f78c02 0x1b7441349f98d7a)))) (q (q (q (w 0x115422e80ca93f7 0x4cc09a801493fb 0x112c147892093ff 0x1b541a4834d0972) (w 0xee40c781910da6 0x112e08c81ac851f 0xcb2500c2e50ce5 0xe6c1c242d985b2)) (q (w 0x281633b86b29407 0x1c92503c5550a8d 0xa3a504c431086e 0x178a505c3ab02e6) (w 0x19aa506c4250836 0xeac1dc4a0f8b5e 0xc2c33386a09423 0x28562f8864e9427))) (q (q (w 0x152a50bc1b70781 0x12443924a1982fe 0x14bc1f74a1b8932 0x179c3274a1d8a6a) (w 0x28861a786b5143f 0x26424eec52d13b9 0x5cc2a5499188fe 0xc2c1c64a23886a)) (q (w 0x289e04b81ae944b 0x344066802900a5 0x28ae2aa854a9453 0x6ba516c3350d65) (w 0xb943364a2f814e 0x28ce1c882ea9463 0x18ec3524a358616 0x87c19182010d86))))) (q (q (q (q (w 0x19ac339830b146a 0xf9420f84a70bbe 0x16bc30f840713e6 0x28de31b8200946b) (w 0xb6c51b4a398d2a 0xfbc51c866d1477 0x91c11585f3048e 0x20743ec85dd0bca)) (q (w 0x1b3a51ec5af102a 0x1a444138a3f8aaa 0x20641f78a418cea 0x13b42c283ff0cd6) (w 0x1cc3138a3d146a 0x1f64312861f087a 0x2c2d78815103a 0x9dc34a82ea887b))) (q (q (w 0x16bc21e866b0ce6 0x1e5a51ac00b0fb2 0x44408b84f30a42 0x144c1a28148947b) (w 0x290e4068a3d0f2e 0x1a5403b807d0401 0x2916339866f0c2e 0x2914523c2c50639)) (q (w 0x1dcc02483c1133e 0x20743ec808d012e 0x13cc0a681b1101a 0x28f401e8a430a42) (w 0x203440a8a350812 0x1da01ec8190b0e 0x80405f80c304de 0x59426581070b46)))) (q (q (q (w 0x53629780490386 0xdd418783070cdd 0x291c3374a438786 0x45c27984c5148b) (w 0x292e28384de9493 0x45c524881707ee 0x28d440f800b026e 0x29264068797068a)) (q (w 0x19ac33786171465 0x28ce3ec8107099a 0x6b2526c38f101d 0x29463dc8a4f82e6) (w 0x28ce519816b036a 0x1ec0d084c91489 0xcd40a5814f14a2 0x52e406800b1466))) (q (q (w 0x13cc2c281510079 0x28d42048a490a42 0x25c0d8403d902a 0x52c519c77302a3) (w 0x14842798a3d007a 0x28d42048a49101a 0x290c0a6403d902a 0x193a0a5c0490386)) (q (w 0x52c519414d88e2 0x29420a5c81d0fb2 0x209a521c163020a 0x70c5194a458c66) (w 0x494297814b1486 0x1a9c0058587027e 0x20542048a49101a 0xf651a803d102e))))))) (q (q (q (q (q (q (w 0x1b044fc8307146d 0x14c408d87968297 0x205c519c3f709be 0x19bc0a584f50a3e) (w 0x203440e87d90d1a 0x49426f4a43903e 0x290c01e88249493 0xe4c407403d946a)) (q (w 0x147c0a5866e9487 0x28f40d64a518d1a 0x295609281ac94a7 0x152a52bc81702da) (w 0x286c5048469088e 0x20345298a5694b3 0x2054204803d02da 0x1ec03b403d946a))) (q (q (w 0x155c3b9808d0f72 0x185c2c78a27035e 0x1314407866b02fe 0x161440c84f30b02) (w 0x28d613b89ec80ef 0x44427984f500ed 0x28d4407817f035a 0x1de01e88150812)) (q (w 0x87c529c5f50bbd 0x9bc34a820114af 0x1f642d7843d0cd6 0x11dc2c9443d903a) (w 0x154c39783db14b7 0x4376858f0e46 0x14843cb81150226 0x204c08884f309ea)))) (q (q (q (w 0x2064256881b0fae 0x1dc0b681ad0b0a 0x10f402a88150812 0x15545224077807a) (w 0x27742c34a458b1e 0x1a3452ec66f0296 0x20541f4881d0fb2 0x16242c34a5f80ee)) (q (w 0x298e2a7858e94c3 0x17342e985eb0421 0x1cfc3a187090b5a 0x48c08f80010dd6) (w 0x1f5c409817f035a 0x15430286531036 0x209440b83f7101e 0x1dc1898a3514be))) (q (q (w 0x28d601e843d103e 0x844375873f0e11 0x174c2e680010472 0x203c46d8123023e) (w 0x1543eb881311e6 0x1c431285a50626 0x10f440f881707ee 0xf601e8077146a)) (q (w 0x157c03bc1a70f71 0x133426488270d9e 0x185433586750d22 0x189c01e806900e6) (w 0x8461fb84de807b 0x52c40f84f51465 0x19ac33788170b5e 0x1f6440e868d14a2))))) (q (q (q (q (w 0x19cc30b8392887b 0x203c0b68a3391f6 0x102451e88db035a 0x296251ac815007a) (w 0x138404e80a30a06 0x4940bf81b309be 0x204c519880f07ee 0x34c256881b0fae)) (q (w 0x20943ec8815002a 0x163a519c817103e 0x157450d4a3d8ad2 0x27405185030d9e) (w 0x4940d984df09c2 0x19d4348882707ee 0x28cc0b680ef0cde 0x204c40f8a35102e))) (q (q (w 0x54313881b0fae 0x20943ec8815007a 0xa4c13c443d887a 0x28ce339862511f6) (w 0x27fe4ff840909e5 0x4440948a4b0f2d 0x205400a82e701ea 0x3a44f24a358fb2)) (q (w 0x27fc40b83f7146a 0x131434684cd104a 0x10f440682e70cde 0x5451985af103e) (w 0x10fc3ec8815007a 0xf61f48815007a 0x297221ec55513f5 0x20743ec868d14a2)))) (q (q (q (w 0xcc24fdc3e9102a 0x28ce10e89ff86be 0x22a21ec54f0879 0x18dc06580cf036a) (w 0x1644238847b0ee6 0xb40198a41087a 0x144c3cb812f09e6 0x161440c8a4509ea)) (q (w 0xf400183e90c4e 0xb9430b838c805b 0x1cbc1ed443d9402 0x18dc10e82008e5f) (w 0x137c19a81110662 0x1f6433a86950d66 0x28cc51b4a35903a 0x137c08881190f2e))) (q (q (w 0x1f6451a866f05b6 0xe8403b4a35903a 0x80441382950da2 0x1a5434884cd0992) (w 0x189c40e87d90cea 0x1dc51d866e80ef 0x28cc21e880f0316 0x28d42838797025a)) (q (w 0x14001881d0fb2 0xa542b7808a80ef 0x70c02080c90b46 0x11c404680970ee6) (w 0x1e5c504846908de 0x13d428185070932 0x203409284df09c2 0xfdc530881900ee)))))) (q (q (q (q (q (w 0x27ec412802d102e 0xfa440d87d71026 0xf400b8003095a 0x205421f402d903e) (w 0x8041108a5280ef 0x27ee01c85de887b 0x1a5421e81f51471 0xf401685af0cd6)) (q (w 0x1892016c81d0fb2 0x4c43cb403d8b4a 0x28de04681b0946b 0x6ca51cc6470d79) (w 0x11a251dc1230146 0xd1418e4a4188e2 0x28844084a458236 0x29461b086c29497))) (q (q (w 0xcb4529c035045d 0x5fc1c44a598656 0xcb40fb8a5294bb 0x18d41f74a538656) (w 0x207440a802d14bf 0x29861fb84da805b 0x19b4532c5a50b99 0x52e35e814b0bce)) (q (w 0x282423781ab0a99 0x299e2708123023e 0x52c41284db0a06 0x1f643eb881307ee) (w 0x12ec256848f1036 0xfbc2508817097e 0xb440e88150c6a 0x3b4196414b903e)))) (q (q (q (w 0x29ae12186c294d3 0x1892536c5f90bbe 0x87c2ef4a6f84f2 0x1a3c16d866c94e3) (w 0x1ca639483da94e7 0x101a53ac1250639 0x29de2ee85df0072 0x17c435e4a798bce)) (q (w 0x29be21f8a6e94f7 0xc203822b0bc9 0x80416d82df14de 0x19b42d78a770bea) (w 0x18d41f784a1097e 0x205440e87d90c6e 0xb60a585af005a 0xcc20a5c68b0db1))) (q (q (w 0xfc42794a6f86c6 0x29fe2aa859094fb 0x1b4a540c4f50b1d 0x25c3b94a838cea) (w 0x1a3c16d866e950b 0x137c08c8796950f 0x1cb639683da9513 0x19ac339830b0d49)) (q (w 0x2a361fb85cc9517 0x17ba547c4830c99 0x2a462e685d30472 0x163a549c68b0db5) (w 0x25c2354a958aaa 0x193254cc47b152f 0x2a7653f8a9b88e2 0xb45498a9f904e))))) (q (q (q (q (w 0x2a8e2ce83c09543 0x209a552c47f0c99 0x115440c8a7f0dbe 0xb432684711322) (w 0x2a9e40e881507de 0x2aa63b9809708d9 0x2a7239ac73507b5 0x2a762c28819005a)) (q (w 0x2a9c346802d0db5 0x2aac54e88269557 0x1af42f38a8c953b 0x2074550881913ba) (w 0x19ac2d283e9102a 0x2a7440b8aa70d1a 0x4142674a8d903e 0x187403a843e953b))) (q (q (w 0xd3c51a4aa18c3e 0x1b6251ac811133e 0x11c45544aab8ada 0x2ab63268aa98916) (w 0x153c2aa86d9104d 0x2ab2558c58d155f 0x164a556c81f07ee 0x26143268ab388e2)) (q (w 0xb440b8aad1032 0x4442794a8d951a 0x2ad62a78590955b 0x11c453f88270db2) (w 0x1a4454f4ab78c9a 0x2a342c28819156e 0xefa546c02d154e 0xfdc2344a9f8496)))) (q (q (q (w 0xfa403a8076954f 0x2ade2f88a7680ef 0x113c36f8a8b0b0a 0x205440e807707de) (w 0x2a344a585af0c3a 0x179c3574ab9805a 0x205453b89851577 0x1dc4a54abd904a)) (q (w 0x2a3401685af0c3a 0x20441cd86d280ef 0x80413683bf101e 0x20743ec85f90d72) (w 0x8aa55fc30b0cea 0x13a400a8a6d05ce 0x17742ef8a770072 0x209c5458555157e))) (q (q (w 0x19cc03a866b0dbe 0x2ae440c87d91296 0x205403b83ef089e 0xb42d7861d103a) (w 0x17c43244077951a 0x2a360b985488fb3 0x5cc5134ab98f72 0x2b061f8846c957f)) (q (w 0x2b0e19680350655 0x1b02562c6691541 0xb45624ac786ba 0x1732562c077102a) (w 0xfdc53384db082e 0x12fc562866d0b4a 0x1f5c40983ef095a 0x123c40a881d1036)))))))) (q (q (q (q (q (q (q (w 0x299e40f881700ee 0x25ca2d9c3d90b65 0x7842d8497381ca 0xbc60ef82f08b63) (w 0x129a115c1db0455 0x171435044a787ae 0x1a8e2e286a28d43 0x10122dac1e10b69)) (q (w 0xf4c203440587a6 0xbbe0ef82ee880f 0x9e2254c3d70951 0x77413e427983ba) (w 0x9ee0ee827a84fb 0x12aa21fc3d5087d 0x76c11844ab87ae 0x10261e984088463))) (q (q (w 0xbb234fc5c50d3d 0x77c17542ed83be 0x23fe2e288fe85d7 0x9fa352c5c50d49) (w 0x1704301427f83ba 0x24260ef89088c07 0x27ca4dcc5c51371 0x171450949f387a6)) (q (w 0x9860ea82609427 0x1a1a2f6c5b90bd9 0xf2c1fe46878b7a 0x98e0ea826287fb) (w 0x1a222f7c5b90bdd 0x16f434246898b7a 0xb560eb82d48d0b 0xb42169c1d705a5)))) (q (q (q (w 0x16ec31842d183ae 0x18be2dd862e8c63 0x97a24fc3cf093d 0x74c10a425f83aa) (w 0x84e0e98212842b 0x16a22d5c1d90b55 0x7642d645a983b2 0x28ce0968a328b5b)) (q (w 0x95238bc1d70e2d 0xf34504425583aa 0x286e1e78a1a9413 0x240249dc1f11275) (w 0x1c21e490187a6 0x1bae3758000887b 0x2376c6ed0001 0x1ba400046e78dce))) (q (q (w 0x1ba637d81ec8003 0x7b237dc6fd03d9 0x1c040f646fd8dfe 0x7b638181ec8dff) (w 0xf6a380c72707b5 0x1d9c3a043db8e56 0x1c1e3b387068e07 0x1b9a385c7670e15)) (q (w 0x1da437d46e78ed2 0x1c063b487008df7 0x1bf2393c7650e95 0x1d9439446fd8eca) (w 0x1cae3ad874c8e53 0x1bfa000c75b0001 0x1d6c1ed46ff8eb6 0x1bae39f86ea87b7))))) (q (q (q (q (w 0x1bc2396c73f0e59 0x1c8c37646f18e46 0x76e0ed80148ddb 0x520f9c1f30029) (w 0x74400a41e183c2 0x7760ee801483a3 0x520efc1df0029 0x1fa400a41f183e2)) (q (w 0x1cfe3fb80148e47 0x523a0c7fb0029 0x1edc00a474b9006 0x1d6e40380148e9b) (w 0x523b2c7ff0029 0x1c10040158ee2 0x360068200800f 0x802008c0110401))) (q (q (w 0xf442d542018fd6 0x16a61e885a88b57 0x16aa2d6c3d10b59 0x16dc2d445ab8b6e) (w 0x16b62db85ac8b53 0x16d23b3c3d90b61 0x12fc50945b58b7e 0x7861ec81e08ed3)) (q (w 0x1c8a0e8c7e703a1 0x21e439f47238792 0x80643d82008e7f 0x1d2a3a0c87f0e81) (w 0x1f0c3a6474b910e 0x1d6e445875a8e9b 0x523b2c8830ec9 0x170c21e40158efa)))) (q (q (q (w 0xfbc2508a66887b 0x1dc640e881500ee 0x11ba197c32f1019 0x1ede2a684e10356) (w 0x1dc63b8802d1549 0x3cc0ef8403094d 0x1ae436f88fe8fd3 0x1794123822b065a)) (q (w 0x3b407984070cda 0xfa422784a7000a 0x1d42c28a77087e 0x1dc42d7894b0c3a) (w 0x1dc640a802d00ee 0x193a3f5c435154d 0x19140fa87f78c06 0xc9448447fb8c9a))) (q (q (w 0x200e015822e8fff 0x201e006800703bd 0x1e5c43dc17f0895 0x45c18e4a138372) (w 0x1532553c34514cf 0x2b260bf8ac5886a 0x2842565c3990771 0x151a566c7b9069e)) (q (w 0x116c3264acf886a 0x2b4e21a8a1895a3 0x2b5625380f30cd9 0x15c456bc63d0dbd) (w 0x17a42f5892095b3 0x17ae038827a8bd3 0x152256dc0f1071d 0x123c5644add91ba)))))) (q (q (q (q (q (w 0x2b6656c882695bf 0x542570c6eb0e35 0x5cc52a4ae38232 0x27d625e89f495cb) (w 0x2b9e33684bf0ce5 0x6f44088acd0f2d 0x20943b981c70386 0x11c404b85a3104e)) (q (w 0x11bc26286910d1a 0x1edc247866b0fd6 0x2b361fb843513ea 0x15cc574ca230f71) (w 0x2b6c2534aeb8a9e 0x2094537879695b7 0x203408881190406 0x292426f85d10d5e))) (q (q (w 0x28c50d8413082a 0x1fac2378675013a 0x11043db848f0cd6 0x206c40e8acd07de) (w 0x10d440a85b10fae 0x207c2c2881707ee 0x682537c7711042 0x47c3764acd80ce)) (q (w 0x1bba576c1b10246 0x5d42a54aef8752 0x2bce3468a7a95e3 0x2bd61fc83f30e49) (w 0x11c42458a8508d5 0x153c2b78ae8950b 0x2bde2af8a2295d3 0x1e5c57cc5071441)))) (q (q (q (w 0x1ee40df81b91022 0x2ba454285a315ee 0xfbc5378af3104a 0x161440b8815103a) (w 0x2ba63b88821086a 0x248c57dc6910db9 0x20741f78ae9104e 0x1b342a54ae9902a)) (q (w 0x2aac0bf8385104e 0x18341728627101e 0x16941628a45101a 0x19ac3378797104a) (w 0x12ec29789dd098a 0x161440b843515d2 0x208440e881507de 0x16943064a458ee2))) (q (q (w 0x29e62d28a789557 0x2082574c0ed094d 0x2b8c3b94aeb95d6 0x2bf60dc81bd0f2e) (w 0x2bac2d18af70f72 0x29142c2881708fe 0xcc2575c7711042 0x1bb43a24aff8452)) (q (w 0x2c0e11f86ee9603 0x34008800712d9 0x2c1e247866e960b 0x29dc584c6271555) (w 0xf0a585c5f10c92 0x178a586caeb0b3a 0xc7c1f885e70406 0x267c0928a490d6a))))) (q (q (q (q (w 0xfcc50d499f901a 0x137426f80a3013a 0x9445124b0f8362 0x19bc2d286a50c26) (w 0x2b6e1728adb1516 0xbcc588c34d0e2d 0x19bc33a86a50d66 0xb1412b848f0932)) (q (w 0xe6c1c283870a9a 0xc4c56d880f02fe 0x206c40e8825133e 0x205c36288210ca6) (w 0x10d45868b0b1022 0x2bac27a847f0b0a 0x29141f48a6f102a 0x1b723b8c7711042))) (q (q (w 0xd14359499f8d16 0x2b6e0b9844a94df 0x7140df87970f72 0x29143b88ad895d7) (w 0x27a616289e88ee3 0x2392522c5d70655 0x4940d848e5858a 0x2c2e19a83be95b3)) (q (w 0x2822586c52d15e5 0x15242a58b13893a 0x2c5e1f88468962b 0x6b258cc6270d9d) (w 0x125c2a44b1b822e 0x2c7e5508820963b 0x205c590c4971519 0x15bc3dc854f0b0a)))) (q (q (q (w 0x208c40a881d07de 0x161440b4b238ee2 0xd9c1b68b04964b 0x189c3264b27903a) (w 0x197a595c6d51653 0x2b7656e8b2d858a 0x1b743dc84cd0345 0x136a597c16d02e6)) (q (w 0x48c2338a090a06 0x15340d681af023e 0x1f5c40d8b2f1663 0x5cc5984b33895a) (w 0xc40ed4b358f72 0x2ce608c84dc966f 0x2cf63cb8b3b89ea 0x2c7a59fc3f31411))) (q (q (w 0x2a1431385a50c0e 0x19dc40a86d10cb6 0x205c3b88823092e 0x207459983ee8c0f) (w 0x2c7e40b8497102a 0x1a7a599c5071671 0x12ac04484cf03f6 0x68c0d481810306)) (q (w 0x25a41cd8105101e 0x2ccc3cb86c50c0e 0x125c40a881d07de 0x161440b85a30916) (w 0x20443b888231646 0x1d42303c8250786 0x181c41347518dda 0x20945918585163e))))))) (q (q (q (q (q (q (w 0x1aba303c7711046 0x2cea53cc65b14f2 0x1dc44118817092e 0x181c28e852f0f2e) (w 0x147640a881d07de 0x1e5c303c1b91669 0x2c7e3eb881b0a0e 0x181e3eb881b0c0d)) (q (w 0x181c59acb390f2d 0x6ba303c497163e 0x1cb43ab4b1f82e6 0x2cee1468b398c5e) (w 0x2d0637d87490bd9 0x2c92580cb010b51 0x20741f784ad0c0e 0x14743b88823102a))) (q (q (w 0x87c028451d904a 0x2ccc3cb460782ce 0x1ee40b88a269667 0x2d0e0e381bf0ee6) (w 0x135c50481790365 0x2a1455483f907e6 0x1dcc04b87d71036 0xfdc23644d78916)) (q (w 0x9408f8b3e9553 0x135c0d884db168b 0x25c3eb881b150a 0x168c256848b0ee6) (w 0x208c2c28817092e 0x14742968b230ee2 0x135e40a881d07de 0x1ee44b4855f1655)))) (q (q (q (w 0x2bac4088afd104e 0x27442c2859f102e 0x20741f7851d1646 0x192a26bc4d7102a) (w 0x19d4360451d8c6e 0x2ae24b4c6d3066a 0x125c26b854f0ae6 0x1522542c7711046)) (q (w 0x168a57ec1730abe 0x161440b8a8508fe 0x2afc3b94a8589ae 0x2cae0dc8b329647) (w 0x2ae63dc855f1571 0x5cc598855b0a91 0x125c2adcb2b0f72 0x1f5c40d8585102e))) (q (q (w 0x2a143b88823104a 0x2cc6162838e950b 0x6a40d280e30219 0x18d455d86489667) (w 0x29e440f4abb8cee 0x208421a87b707ee 0x166c40b84971576 0x13d426b88150b0a)) (q (w 0x20943b888230cee 0x1b7c31e84d694f3 0x29e441384d70ae2 0x153c36e4a79950a) (w 0x2aee39883fc950b 0x1b7a5a3c44f0c39 0x2d2e31e8b498a9e 0x163a5a6c08d08dd))))) (q (q (q (q (w 0x171c2f64b4f9696 0x1c0433587490b62 0x151c20a8473091e 0x12b43488a850b1a) (w 0x1abc1208b4f07de 0x205441084350d66 0x208c409881b103a 0x2d462178546969f)) (q (w 0x2ac632684711561 0x2d4e03b802d0cc6 0x2d4c30e8b4916a1 0x2d3c0168077091e) (w 0x18c25a7c823104a 0x2d56309860d050e 0x19ac39485a50eaa 0x123c248847708e6))) (q (q (w 0x10d44de85470b1a 0x19d441388131036 0x26d45a38aa096af 0x2d5c410802d16a6) (w 0x205440b8b4f0cea 0x19aa5a7c823104e 0x1a442508aaf1612 0x207440a8b4b07de)) (q (w 0x1694348866a955f 0x189c31e860d07de 0x163424784710c92 0x1abc2f38aaf0a8e) (w 0x2abe21a881d102a 0xfba582c81d1609 0x153c5a58b5395f6 0x1b6a5acc81d102a)))) (q (q (q (w 0x1cd424f4b5b8c7a 0x2d76313860c8e6b 0x26d2557caaf1045 0x2d7e331864d08aa) (w 0x2d7c5a8cb510c39 0x123c25083ef1692 0x2abc410802d00ee 0x208c412881d102a)) (q (w 0x10d45ae86da955f 0x1dc33588210b4a 0x19d45ad83ef0942 0x207440a8b4f155e) (w 0x1bb2557c823104e 0x18442a6805f01ae 0x11842c64b4f886a 0xff25adc4db0a8e))) (q (q (w 0x28c3924b5d8042 0x11a4237847700b6 0x1abc2f385dd07e2 0x2cbc2a6849d0caa) (w 0x18441f785a7103e 0x2074313863d0c1a 0x10d43eb88131036 0x205432986050b6a)) (q (w 0x2d245afc6331042 0x15442a9854f104a 0x9042f64b619032 0x163a5b1c6b30d5e) (w 0x2d86413881916c2 0x208421a85a70c19 0x2d6a5b2c6270c66 0x2d845574b5b892e)))))) (q (q (q (q (q (w 0x169c5ae4aaf9032 0x10d4306846b08d2 0x2d2431386331042 0x154c2c587010e62) (w 0x13fc28788131036 0xfba5b0c8250a12 0x1b7c5b3c5770af2 0x2cbc2bb87b896d3)) (q (w 0x208421a854b1446 0x205431e863307de 0x2a6c2c84b2f903a 0x2db62478ace96d7) (w 0x1ee2597cb2f16d5 0x207440a817316d2 0x2cba5b8c54b16df 0x123c5a84b2f96c2))) (q (q (w 0x19aa5b0c0770b5e 0x10d434884a11556 0xb431e882107de 0x2dac40e88150c4e) (w 0x209c5978823130a 0x1a442508a9c9557 0x2dcc5a583ee96e7 0x2aac2a785570f72)) (q (w 0x144c3cb8b2f1046 0x207440a8aaf130a 0x2aae41388251032 0x27fa3acc6ef0eb1) (w 0x130c4f749ff843e 0x5b40ba8a4c93df 0x13d42c78818949b 0x1b7a597caab155f)))) (q (q (q (w 0x2d2e27a882516be 0x207440a863d16a5 0x2d2c36f88271046 0x2cbc2a785530aa2) (w 0x2aae41388191556 0x11ac234873116b9 0x1cc6287858b0e02 0x2daa597c6770d9d)) (q (w 0xa343174b4b8c66 0x19dc146c6cf0da6 0x1ca43aa8b4b104e 0x204c40d859108e6) (w 0x208441285090a1e 0x6bc00e8b149697 0x1ee40b981ad162b 0x164423d8773036a))) (q (q (w 0x17725a9c7d71036 0x2d525aec3ff0be6 0x2aac5ae881f0b4e 0x205432986050b6a) (w 0x2dce05186ec96bf 0x19dc5bacb290d9d 0x1d54412843516be 0x164423884730e52)) (q (w 0x144c3cb8b531696 0x206c4c2850f0a12 0x163c41285891026 0x2d4e185838e9697) (w 0x2c560bf8b1511b5 0x2d9441084350e61 0x154c409881b0c66 0x13fc2aa88270aa2))))) (q (q (q (q (w 0x15545a4882696bf 0x2d7e5a5882516be 0x6d40dd8a4b0f2d 0x164c238847b0ee6) (w 0x16d440f8b5d1556 0x162440a863316ca 0x1b7c41288270ca6 0x2d3c4104a4b904e)) (q (w 0x1f5c40986270c66 0xfe41f9872f0dbe 0x205c24b84dd09b6 0x153c409881b1496) (w 0x155c3dc85510aa6 0x2d7c5a58555104e 0x2aae1ff85dc9497 0x127a5a5c3e31541))) (q (q (w 0x152c1ed81790e6e 0x10d4567859108e6 0x2d725a7c8131036 0x37c24f4b5f8b5e) (w 0x17342308a071456 0x1cb439b87430b5a 0x1aa42c8847307b6 0x189c409881b0d9e)) (q (w 0x2d7c40f8633104e 0x14245a78821005a 0x2dac411850f09fe 0x127e4128a4b130a) (w 0x1cde32684250c95 0x2d824c2cb5f0059 0x2d2e40a85af1696 0x2a2a24fc49f0b1d)))) (q (q (q (w 0x742374b4f8b5e 0x6b25afc3f909be 0x15325b0c54101b6 0x16c3768b6102f2) (w 0x1cc4234846b07f6 0x18cc41084350c22 0x155441387d70c4e 0x143c397858b09fe)) (q (w 0x15442a988131036 0x2d862d7861c8e63 0x209c2a787310dbd 0x1cc624f88250aaa) (w 0x1a1e35a82ff0d0d 0x2d625b2c4a10cd5 0x10d430685a516ba 0x209c31389851042))) (q (q (w 0x209c2a786df0aaa 0x127c52588230aaa 0x2d663488b64930b 0x1aca343c6870d5d) (w 0x2dde4138b659366 0x14a40da804b02d1 0x204451a834f0f2e 0x6ec1e34a35866a)) (q (w 0x2ddc19a8a35078f 0x1724234847b0ee6 0x102c1ed875f0d0e 0x10d43068b5907de) (w 0x18cc31e88210b62 0x206c40e88150c4e 0x154c2a788231026 0x209c2ab87b90aa2))))))))) (q (q (q (q (q (q (q (q (w 0x261436f881f0aaa 0x1554413854f104a 0x1d7e3988a4b093e 0x1cb42058b571579) (w 0x18342d285ab0e86 0x189c3198821086a 0x15442a988131036 0x207c4118555104e)) (q (w 0x127c398875f102e 0x209c2a786df1496 0x20823b9c49f0aaa 0x1b7c31386330c22) (w 0x11bc23b8a1b00b6 0x136c29f8b5f08d2 0x1d7c40b877307ee 0x154c2a787d71036))) (q (q (w 0x1cc424f8555104e 0x1cc61ff85e2893f 0x11a23afc6930cd9 0x1a1a3b9c447088a) (w 0x1c0c2ee875d0bce 0x1a1e2d2881f0b56 0xf0a3aec4770e59 0x123c33549858376)) (q (w 0x292e3a185a8946b 0x6ba55ec6330dbd 0x1c9c3aa4b5788c6 0x1cb43ab828c8e4f) (w 0x93e024824e851b 0x177a3aac97302cd 0x294a3abc5e5083e 0x26d2529c6a511fe)))) (q (q (q (w 0x2a82478c63311e2 0x26d62d78b61089e 0x2dde2118429121d 0x9dc5bcc1830721) (w 0x13d429a8b3496f7 0xfdc09184e0966b 0x15342d482cf1412 0x1cb43a1865b0cbe)) (q (w 0x5fc2a4855d0ab2 0x204c40d8a790816 0x209c33b86050fae 0x127c40c8817092e) (w 0x2b225bec823104a 0x2df44108b7f892e 0x2df64078823102e 0x193a5c0c39b0775))) (q (q (w 0x284c1e14b838be6 0xe841cd87b91022 0x13d429a8a88970b 0x20442af828e9513) (w 0x168c5098b430f72 0x1f5c409881b170a 0x127c40c8817104a 0x28ec50d428f82fe)) (q (w 0x152c2a48431086e 0xfdc544828f0a9e 0x206c0bf8b83103e 0x203c40b88270fae) (w 0x207440a89910816 0x20645be877107ca 0x153c56e428f893e 0x20945958ab89427))))) (q (q (q (q (w 0x205c24b849f1032 0x2ae60918a089477 0x2cd451d8a130b45 0x19dc24b8a79090a) (w 0x205c41388251046 0x284e24f8819051e 0x282a51dc6ad0da5 0x6e43dc8a0b8abe)) (q (w 0x2bac4088af90f2e 0x2cae3eb88131036 0x123c1728a530cdd 0x205c52484db101a) (w 0x151c0bc8ab894a7 0x192255cc54909c2 0x17342f386a91632 0x2ae42478a8b0b4a))) (q (q (w 0x168c2a78a5309f2 0x207c1fb8a891656 0x20943eb881b103a 0xf941478817104e) (w 0x284c3b884850816 0x12145c1849f1032 0x127c40c8a130ee2 0x284e24b8adc851f)) (q (w 0xa3a529c26d0721 0xa3e24f88190b0a 0x16ca55cc6750d65 0x18cc4878aa10be6) (w 0x207c21485dc95bb 0x153c1f883f70b46 0x16d421a8acf0f6e 0x20542428add1042)))) (q (q (q (w 0x125c1478a7907c6 0x127c40c8585102e 0x205c24b855b1046 0x1f5c40d88230b0a) (w 0x156e24f8819104a 0x299253cc2e50655 0x18742f3881f07f2 0x18cc4878b4b1412)) (q (w 0x20842488499085e 0x5cc51185490a96 0x206c2a785750f72 0x161440b840b0fae) (w 0x1832532c771090a 0xfdc31384350d0e 0x2a2432488210922 0x10742148b77166a))) (q (q (w 0x209453285a309ea 0x161440b86530d8a 0x20642ad8771090a 0x43a147c28f093e) (w 0x3860b4816b01c2 0x6e40e18b230f71 0x2bac4088af90f2e 0x1dc4242828f104a)) (q (w 0x20642c288170ab6 0x15a42c8428f893e 0x156e2388590893f 0x1c341304687942a) (w 0xd741df48258dfa 0x177401c822a94cb 0xc1c1784a898bbe 0x1b02575c3330662)))))) (q (q (q (q (q (w 0xee42c7833509ea 0x126c08f84e095f3 0x2cae2fd83ee9647 0x149e293851f07dd) (w 0x2aaa59ac4f50b25 0x107453b4aab8bee 0x14c41f74b438bba 0x5b40d645318a72)) (q (w 0x2e1624784dc96fb 0x27825c3c36f0789 0x2e262f88a7b0992 0x235e261845511ad) (w 0x2e2e1f285fb13c1 0xfba5c6c63b0dbd 0x190c36f4b8f8c72 0x2e4e34c86dc9723))) (q (q (w 0xbba5cac6390dbd 0xe345cbc39101de 0xf9421289e09733 0x19d458c864a9737) (w 0x209c2f88a7b1633 0x2e7e1718332973b 0x16a432d867514f5 0x1cb43a184970b8e)) (q (w 0x2e86409881b0862 0x8c35e85e70ba1 0x35c3678a090cea 0xfdc30e84e10c4e) (w 0x15245d0881f0b66 0x13f427b8a07085e 0x1f5c40d849716b6 0x15543028823051e)))) (q (q (q (w 0x28525adc819104e 0x15545ce4ba188e2 0x2e761478819104e 0xcc425f85d909e5) (w 0xd8c09886c30d82 0x2e961ab86c09747 0xe3a5d3c48f09e5 0x45c5be4ba985ae)) (q (w 0xd5c183880d071e 0x1b044fc851b160a 0x18dc33a8739101e 0x2a841468701162a) (w 0x206c40a83e9095a 0xa3c35387d71026 0x1932146c8230c0a 0x2a5414683ef0c6a))) (q (q (w 0x11c42aa881d102a 0x2e2c53f847308ee 0x20745ad8b9d0b66 0xa3640c8827051e) (w 0x156a58aca6d1609 0x17c4324855b8a9e 0xa3c40c8633157a 0x2c142d28a6c96b7)) (q (w 0x2e7633a86990cb6 0xa325d5cb9507dd 0x1240b44b5b96b6 0x2ebe226864c975b) (w 0x2054319861d1542 0xa361468b5b0b66 0x2e2c26b86351549 0x2a96147828d103a))))) (q (q (q (q (w 0x2d6e1f283e909ad 0x205426b89231729 0x16945504b95903a 0x19d45ce865b0c76) (w 0x2e541f185f70d7a 0x2a94147828d102a 0x2032550c823092e 0xd5c3cbc7970236)) (q (w 0x2e5634c86c106d2 0x18ec26b86011609 0xc6419746018c72 0x19d435c865f058a) (w 0x188a197c2030222 0x2c142a3890b085e 0xcbc36c89f90a9e 0x174424b8b950c02))) (q (q (w 0xdc43cb432f8bce 0x29343dc460186c2 0x2e342a785750a92 0x197c1628601160a) (w 0x2e5435e86c30cea 0xfdc270832f092e 0x125c550881f0b66 0x2a94147828d1046)) (q (w 0x205c2c2828c865f 0x2644487428d865e 0x17c3148724865f 0x184c30683fb07ea) (w 0x17c440f85a70b9a 0x2b3c24a849d1456 0xa3c3eb88131036 0x155441084351046)))) (q (q (q (w 0x2c6435e46018bce 0x209c3008555051e 0xa3a311c28d1032 0x189c5a447978be2) (w 0x5fc12f47b98c1a 0x127402f86eb0e1e 0xa1c3dc8acf0a96 0x1734309860d07f6)) (q (w 0x204c3cb881f0b4e 0x208421a88230fae 0x29362f38623051a 0x2c5a550c63f1629) (w 0x2a9632485dd08e2 0x1af434c8aa11691 0x207c2d387b8962b 0x20542da8823162a))) (q (q (w 0x188c1468821086a 0x2dc258aca4d051e 0x125c40b8aab1542 0x20542da8823159e) (w 0x2c541468821086a 0xa3c52686bd0d32 0xe0452146238c46 0x1af433a865d058a)) (q (w 0x152c309816d04a2 0x2c54311881f0b4e 0x10d4411828f149a 0x27821c0c28d1042) (w 0x2d6c147881d0be2 0xfdc59246238702 0x17342f389e693c3 0x188c40f85a713c2))))))) (q (q (q (q (q (q (w 0xa3c14688211046 0x2c12311c38116b6 0x1532521c6431726 0x10d4411849716de) (w 0x2c94311828d1042 0x248c26b828f1486 0xe0440a881d0c46 0x135e14785f90bee)) (q (w 0x1af434c8aa11549 0x208421a862309ae 0xa3c40a828d0b6a 0x2a44393863089af) (w 0x184c20a8449050e 0x278423485cd0c1a 0x1b1426b881f0b4e 0x208421a83810c46))) (q (q (w 0xa3c353881b051a 0x1254589428d9046 0x125627a8a948703 0x235c55e44d7851a) (w 0xa3440e8815121e 0x188e26b88270f2e 0x1772393c471121d 0x16d45a1890f89d2)) (q (w 0xa3440a87970c46 0x135c40c46239032 0x149c31c8ab089af 0x206427a881d102a) (w 0xa3426b88270d6e 0x125c53049e1851e 0x209c3dc858e9487 0x208430084350b4e)))) (q (q (q (w 0x290c40b881913c2 0x208c27a8623103e 0x1c9c2c94601851a 0x13d440c84d7104e) (w 0x2062300c601051a 0x278627a8727952a 0x209c3dc8aaf0519 0x208421a85a709ae)) (q (w 0x208c311881f0c02 0x125c29b8b3c89af 0xa3c26b8523102e 0x2e92146c823051a) (w 0x9b41c644d78d1e 0x29b4544460185ca 0x1ee60968afe8c47 0x293634782df0cdd))) (q (q (w 0x2aba4f0c9e1104d 0xa344f0868b150a 0x11c44e649e1851e 0x27362aa858d0d9e) (w 0xa3c2f88a7b0cea 0x11a2548c81913c2 0x37c39a8477081e 0x18a4550ca2b095e)) (q (w 0x2d2c4108435159e 0x1af433a86cf0c4e 0xa3432988131036 0x20642aa89e1051e) (w 0x2b3a548c7971522 0x20842d88a35946a 0x173423085908b63 0x151c217861d0b4a))))) (q (q (q (q (w 0x16c403b802d091e 0xa3c14688150bf6 0x2a4440f88190aaa 0x2d42016c5e7104e) (w 0x1de03b848f0cc6 0x208421a8aa1159d 0x17ec1f7844100ee 0x19d434686cf0c4e)) (q (w 0x206c40e8815005a 0xa3c14686531026 0x209c39388190aaa 0x155439b8076805b) (w 0x103c39a4727851a 0x2a462c68469095e 0x37c54884710ca1 0x10d456786291456))) (q (q (w 0x1b3c31387271042 0x206c01686bd0cea 0xa3c14686531026 0x2064413855513c2) (w 0x13dc218872c805b 0x123c26d854709fa 0x18142d6866b0e86 0x1c92548c5a50ca6)) (q (w 0x11dc2398059003e 0x28ac23784910932 0x155421a8acf0fd6 0x17ec03b401f87ee) (w 0x2a4433a86cf0c4e 0x17342e8801f1042 0x179c3cb881f07ee 0xa343eb88131036)))) (q (q (q (w 0x7e40c8555051e 0x1de4f086bd051d 0x19d436786270e4d 0x20642aa801f00ee) (w 0x19242698a408e4f 0x15543678627139a 0x1c9c4108435159e 0x20642aa80770cea)) (q (w 0x7e413802d003e 0x1b6a016c3a50771 0x20542d840778c7e 0x278434586bd0be2) (w 0x16c6147801f051a 0x16c4393c6330db5 0xa3c146801f0d16 0xa3400f868b150a))) (q (q (w 0x2b54335401f851e 0x1e5e1728a588b63 0x26443ebc5fb0c9d 0x2d6c40e88151033) (w 0xa3c00f828d0ee2 0xa361498278803f 0xfba147c69b0d81 0x17c41174771897e)) (q (w 0xbe434448158bfa 0x1b6a17cc65b0cc2 0x18dc326481b8c76 0x1b0c1b18622903b) (w 0x6bc0b78aec8c47 0x207e33b86d282df 0x6ba410c3e50af9 0xfc42e6482782da)))))) (q (q (q (q (q (w 0x1cb43b08684939b 0x276622789d88d0b 0x1a124f0c3350635 0x19aa520c303096a) (w 0x1b3a542c4a10d1a 0xfba520c6d51482 0x27be3198b7713de 0x142548c12511b5)) (q (w 0x23fc1e04aa18056 0x2abe2fa864a954b 0xb42558c2e10cdd 0x17c43114ad58e32) (w 0x2bb62fb86bc8c47 0x12a257fc4150b99 0xdc43614b138976 0x125c26e4b158bf2))) (q (q (w 0x2c6624b84da962f 0x2c5a592c8fb071d 0x248c5d54b3d8232 0x2d2e162832a9693) (w 0x1b625a8c6990d81 0x1a4c36e4b5b8c72 0x2dc62f885dc96df 0x18f436c86b70c91)) (q (w 0x2e7618786da972b 0x1baa5d2c4c50d45 0x5d42a44bab8872 0x2ece13883909763) (w 0xe4a5dac34f107d 0x144c54a4bb784e6 0x2eee2d786249773 0x152a5dec251055d)))) (q (q (q (w 0x144c41f4bbf886a 0x2f0e23d85909783 0xee25e2c5130b1d 0x5ec3764bc7869e) (w 0xd240164bc982ee 0xee417f86d29797 0xadc37442ff874a 0x5f43754bcd856a)) (q (w 0x15bc1f74bcf82f2 0xd1c1dc4bd18ae6 0x120c4aa4bd3872a 0xad415b81ec97ab) (w 0x4400687dc97af 0x11ec3ba4bd9906e 0x2f660038bd897b7 0x2f7626284bb0cd5))) (q (q (w 0xe425efc0ab0561 0x175c1584be184e6 0x2f9625d84a697c7 0x177a5f3c1190361) (w 0x189c54d4be98436 0x2ba625d8ae897d7 0x10fa5f6c4350c25 0x18945f7c61f08a2)) (q (w 0x2f6641b8bd897e3 0xf025f9c36b0789 0xba41c74bf586ca 0x3fc0c081a297ef) (w 0x69407181a881ff 0x9342158a2897f3 0x91c1184bfb81a2 0xb7c347866c97fb))))) (q (q (q (q (w 0x1aa635486ce97ff 0xe32600c21b0559 0xa9a601c39101de 0xb2c32e4c058406) (w 0x191414982ae980f 0x302e0fa897c9813 0x77a606c44d0919 0xc2c1754c0f81d6)) (q (w 0x264a608c6730cd6 0x8941984c13850a 0x7740ed82b2982b 0x3066149864a982f) (w 0x17742f282470455 0x1894146861c9837 0x8341038992851b 0x1b6c22d857c983b))) (q (q (w 0xb2c32f4c1f8dba 0x308e4bf88ba9843 0x1b6a612c2cb0635 0x16dc4c94c278616) (w 0xcc2f24c2987a2 0x80c5a54c2b8062 0x30b610588a49697 0x287a617c5f10bbd)) (q (w 0x260c52f4c3188e2 0x30ce2ec822e94bf 0x189261ac68b1461 0x6c2228c61f08a2) (w 0x82c1534c37814e 0x30b661688329873 0x16c261dc12509b9 0x30f63358bdd09c6)))) (q (q (q (w 0x9b461fc6370c3d 0xc1c2e088071883 0x1b044fc86bd1212 0x19ac07983d7187a) (w 0xe6c1c14c3d8cda 0x97c375870e9887 0x34003874a988b 0x1c3f04c47916e)) (q (w 0xab2624c84f001a 0x3400381dd03b6 0x1ac59b4c4b8402 0x312259bc2af055a) (w 0x300c59b4c498022 0x312e0088c4a989b 0x994626cc4d0721 0x1b6c26486a0989f))) (q (q (w 0x1f92629c6df18a3 0x2194003800d0022 0x19b457388fe98ab 0x193c22b864498af) (w 0xc8c1ba4c598c96 0x101a62dc243060e 0x16bc2f24c5d8eae 0x219c1fb885e98bf)) (q (w 0x318e2d785de98c3 0xab2632c0f10cdd 0x31445c64c678486 0x12f42534c518c76) (w 0x273e4e786a098d3 0x187a635c63f1815 0x9941c84c6d8c76 0x31c6183838c98df)))))))) (q (q (q (q (q (q (q (w 0x1f524e7c9cf0d3d 0xcca639c5550aae 0xfa42464c7583b6 0x1f4c289879098ef) (w 0x31ee4c8864e98f3 0x31f642585570f79 0x11a263fc6330c95 0x10d42354c81886a)) (q (w 0x32161f8846e9907 0x164a643c2230665 0x19dc3c54c8988f6 0xb7c4714c8b8f1e) (w 0x10dc2188a1a991b 0x324612182b0991f 0x2c1a649c27317e1 0xf942c14b078cea))) (q (q (w 0x31cc4c3458387c6 0x32561b683c4930f 0x31625fbcc6517ed 0x129a632c2ad04e6) (w 0x89c1584c978b0a 0x8645ef4c999856 0x120424383ee9937 0xbc01a82b08903)) (q (w 0xcac64ecc0f090f 0x248c2be4c9f8662 0x32862648b6708aa 0x242e14986df1216) (w 0x31da651c269187d 0x1c41c74c7787ca 0xab2652c30b144a 0x1b413e4ca78526)))) (q (q (q (w 0x7d46338ca98562 0x26445c14cab8486 0x32be1f283dd195b 0x11b420c801b007d) (w 0xfe23d80b90b26 0x106636d8ca10dbd 0x263a650c5f10c95 0x9643074cb18bd6)) (q (w 0x32d61b686be9967 0xcc265bc48907dd 0x142534cb98496 0x315c1964cbb880e) (w 0x32fe19882ea997b 0x18d4660c5f307dd 0x331619f83bc9987 0x1e6a663c5a70ba5))) (q (q (w 0x1e62664c8570a0e 0x1e92665c83f0a0e 0x22aa666c4ff0a0e 0x333e66687b10a02) (w 0x334644885130f45 0xc2c33380f305e1 0x33561fb85d099a7 0x227266bc48f0ce5)) (q (w 0x2332667cccf19a2 0xc2c1954cd9886a 0x1ebc28088a899b7 0x337e03682ac99bb) (w 0xcc419580eb05e1 0x338e20484f299c3 0x22266fccdf0561 0x6a436f806508be))))) (q (q (q (q (w 0x131452f4ce58346 0x297e3618c590d7e 0x3162673c2470561 0x9c46074ce98bfa) (w 0x6ca607c38f0722 0x4440b44ceb814e 0x33be081816a99db 0x33c6397809b0dd9)) (q (w 0x16d2679c69d07dd 0x139c57445b587b2 0x2ba60db8bf489cf 0x334267ac1c117e5) (w 0xf544ec4ccd999a 0x33460db8b8693b3 0x31aa403c011100d 0x9a41574c6b83fa))) (q (q (w 0x321e09a8c8699ef 0x2e2a3f4c3d70fd1 0x7646144b8b87ce 0x31460fd8c509853) (w 0x2a2a661c5c31985 0xf3c39a4a8b92ee 0x1a162de86848e6b 0x32e2622c1d51889)) (q (w 0x7d46744cb9848e 0x2e8e28f8ba299d3 0x307256ec3dd15b9 0x16e42f44c1d83a6) (w 0x2bc00180b08bd3 0x4ec002813c815f 0x187c03a843e8163 0x804403413b8c3a)))) (q (q (q (w 0x201e1748bf6827b 0x2b725fbc1fd1815 0x2642364add87c6 0x3122605c3f708f6) (w 0x1a943364c49909e 0x28bc4074cf995ce 0x33ee1118aea901f 0x101a67ec3ab0da5)) (q (w 0x27ee46f85af13f6 0x173a67fc4570919 0x17645fe4d018b4e 0xd4c1df4d038072) (w 0x341e23d878e9a0b 0x9f2684c47b0ed9 0x342e1568cdf0526 0x34361ac83531895))) (q (q (w 0x1f92322c3e30c89 0xac2687c00f0026 0x344e0468d118406 0x4ea68ac44d087d) (w 0x34661f58d178b86 0xd4c5824d1b8b7e 0x141174d1d86b2 0x170c3254d1f85e2)) (q (w 0xfdc4634d218b82 0x349606080ac9a47 0x349e112821712f9 0x34a666f80ad0561) (w 0x180a695c02f0661 0x3c433946458c8a 0x315413381f09a5b 0x343e68782db05ce)))))) (q (q (q (q (q (w 0xd42697c071166d 0x4321a8c6fb0e3a 0x17c435f46fb899a 0x1afc185832c8e3b) (w 0x34ce0088c169a63 0x1c00680110eb5 0x179269bc8bb1a6b 0x19dc44f4c5d98ba)) (q (w 0x61269dc89b1a73 0x10ac0294d3d81d2 0x3506074838e9a7f 0xcb26a1c5eb071d) (w 0x185c3254d458262 0x35261728c569a8f 0x196a6a5c63f0dbd 0x273c03b4d4d892e))) (q (q (w 0xa4c1c64d4f8c7e 0x354e23f86509aa3 0x22fa686c5bf1a19 0x355645d88b70cee) (w 0x1d6c48f8677188d 0x3554003800d0022 0x3400881e09aab 0x4f26abc5bf000e)) (q (w 0x440ed4d5985ae 0x357625f86a29ab7 0x1c826afc55f0fa5 0x19dc41f46ff8dfe) (w 0x6126b0c83d0e43 0x358e601839100e6 0x3132665cccb1061 0x4543764d6584e6)))) (q (q (q (w 0x29e401a832c9acf 0x35641964d6985ca 0x2c5a6b5c035043a 0x100c2f14d6d8a0e) (w 0xc46954d6f8ece 0x109421186c29a57 0xb9416b86a29ae3 0x35d6074832c9ae7)) (q (w 0xcb2322c64518b1 0x8941954d778266 0xcc410f8d589af3 0x87c62e4d7b865a) (w 0x152458386d29afb 0x35fe4d580ac960f 0x1b0a6c0c3f70ba5 0x361635f8d83974a))) (q (q (w 0xf0a6c3c2cb0639 0x18dc31f8c091a4a 0x193c005864b08ae 0x355c1b9822b026e) (w 0xc3c1218327006a 0x1b0c53d85dd0bc6 0xc9e2f884eb09e2 0x30266388c671aad)) (q (w 0x1afc65a83671aad 0xd5c1b08d56996b 0x36261b986c09a4b 0x1ea400680110f29) (w 0x1d923d4c7a9000e 0x22cc008800d000e 0xd7c10b83309167 0x363604b88f69b17))))) (q (q (q (q (w 0x363e008800703b9 0xab26c8cd5719f1 0x18f42464d938432 0x2a226cac64b0c9e) (w 0x1a2c35f4d978be2 0x312c6598b269b33 0x1d042d3838d1892 0x8040ee86270be2)) (q (w 0x1c3a586331166 0x4f44a4800d0022 0xdb431f8d570b86 0x2c12593c3bf06ce) (w 0x1c0ee81db055a 0x18fc0088201001a 0xefc1b683670b86 0x36762d38cb29b37))) (q (q (w 0x1d046ce838d1891 0x2c9c6cd82991512 0x22cc4a4874b03ba 0x3409e8011000e) (w 0x18cc31f8d570402 0xd741b385c30c4e 0x3092593c3bf06da 0x311c1c68c490416)) (q (w 0x77c0ee87411292 0x355c1ae8bd9066a 0xefc1b3836d0402 0x366c49380069b37) (w 0x2c9c1df836d06ce 0x366c493800c9b37 0xefc1b3836d164e 0x366c49380109b37)))) (q (q (q (w 0xefc1b68367164e 0x355c1ae82991b2e 0x249e1df836706da 0x2c146cdcd211895) (w 0xefc1b68367124e 0x2c161188cde924f 0x192c6cec6b900ed 0x249e5938927077e)) (q (w 0x2c9e09281170f45 0x1e6a6cfc4550919 0x1eba6d0c84b178a 0x1fca6d1c8a9178a) (w 0x1fca6d2c74d0aae 0x369e0068011000e 0x6a40d180650111 0xc413e82ae9b53))) (q (q (w 0x5cc3de4dab8006 0x1e6c08c88489b5b 0x1e6408c88309b5f 0x45c3d54b27964e) (w 0x320c41d4db18416 0x36d600680149b67 0x311a6d3c8a31b4d 0x25461c4c478022)) (q (w 0x20fc10588c49b6f 0x3c009818a9b73 0x36f6053846e9b77 0x49418f4dbf87ee) (w 0xa8c02d8c129b83 0x19d44f44dc3854e 0x27a635888fd0b9e 0x31b26e2c2df0ebd))))))) (q (q (q (q (q (q (w 0xcfc1dc4c6d84da 0xe1402f82609b8f 0x4bc0ee42618706 0x35040ed4dc98256) (w 0xcac1968035194a 0x30da6e5c30b061e 0x2c7c3e34dcd8222 0x374604d86ea9b9f)) (q (w 0x212a6e9ca110f8d 0x125c6104dd591ee 0x1ac42e58c249843 0x37660b883849baf) (w 0x2fe21380bf00a1 0x376e2e285c10d79 0x11ac1fb84351181 0x71c1e14ddd88da))) (q (q (w 0xe3419182ac9bbf 0xf5c1f08a8a9bc3 0xb943374de387b2 0x277e0fd89de9bcb) (w 0x6ba6f3c225194d 0x37ae0bf8de9812a 0x2bba6f6c4351131 0x15843974aef874a)) (q (w 0x143c52d45618aca 0x37c6340872c9bdf 0x29da6f9c65319c1 0xe3a6fac5dd0836) (w 0x1aa42c642dd85ba 0x37de69d86b08d53 0x24726fcc2710719 0x37c39a4dfb8302)))) (q (q (q (w 0x1ba438382129bfb 0x1c1e13a82ae8427 0x30ac2034dff9356 0x25e23abc7570bca) (w 0x88c15849798152 0xee451d858e9c03 0x380e0bf83869477 0xee2702c17b0dc5)) (q (w 0x14dc3604e07925e 0x217c1cd8e069c13 0x5ec05189929c17 0x1b441c381b10516) (w 0x310c5c082c9062a 0xe6c3f6889310e2 0x4440d842c9866e 0x3836661864c862b))) (q (q (w 0x3162701c39b1c05 0x1932707cca10526 0x9447014e118916 0xb22701c84910be) (w 0xb261cd83b9067a 0x13d429b8a951121 0x18dc5d786209c27 0x17f42fd87ef07de)) (q (w 0x1b04361868f0d1a 0xcd419f87a31c26 0x2ebe4398895121a 0x2262709c40f0b99) (w 0x217c4188e0b175e 0x382e486885e975f 0xa0c37e870d04c1 0x1fb44498c431702))))) (q (q (q (q (w 0x382c19e83370736 0x20c444d82cb10be 0x164a130c299175e 0xb0423e85e71c26) (w 0x182438985610c96 0x1b4c37e86ef0c4e 0xb245c082570da2 0x1fb444988711122)) (q (w 0xb2644b839b0532 0x1b4431389910c99 0x19b457386750592 0x1d9c486833d066e) (w 0xe6c4188873112a 0x29ea164c60510be 0x189c650447d966a 0x13d453d86750da2))) (q (q (w 0xe6c50a84710b26 0x254c36145619122 0xcfc3d185610a6e 0x171c4868335125e) (w 0x98442f88310592 0xb260bf838484c3 0x226c16585618736 0x217c4188e0304c2)) (q (w 0x2b9c25342619092 0x80c1904b358ce6 0x5fc2aa8b06975f 0x382e58689909c07) (w 0xe1c5dec08d1779 0x1fba70ac1af1c27 0x6dc1e14e1786d6 0x386e04682b09c33)))) (q (q (q (w 0x1dfa70ecb270361 0x6c470fc097130a 0x5c43e28e19164e 0x3854710c2611092) (w 0x80c1564e239092 0x388470f81ae9c4b 0x21241d087c504c2 0xcd418e42619c46)) (q (w 0x38860df83c09c3f 0x388e34783670d81 0x6c2713c1210dc5 0x1ba437181210122) (w 0xee415f82bd066e 0xb02714c39b1702 0x5ec37e8e290e26 0xa0c19e833702ee))) (q (q (w 0x2e0462183b9070a 0x20c43f6889310e2 0xb1442f839b0532 0x3762714c84904c2) (w 0x80c1554dd98742 0x2341c1832104a2 0x386459388310362 0xb147148dd90f8a)) (q (w 0xf12715c84904c2 0x387e41881bb1c3e 0x16404881771325 0xc740d881ad0686) (w 0x1dfc715839f073a 0x2c9c3d188311c3e 0xb146ec87c51c32 0x224c3f6884904c2)))))) (q (q (q (q (q (w 0xefa130ce2910e2 0x1cd42a4439d860e 0x1b7c39b8b66873f 0xee2714c63f1c3f) (w 0x6e42c34e2b866a 0x10ac213864e9c5b 0x5ac07d813e9c5f 0x260c0278dab02d2)) (q (w 0xfbc3f78d0b1956 0x1a44349863d0c66 0x227c71486dd0dbe 0x36ae44a887304c2) (w 0x227c6d585750b0d 0x38526d5ce2d04c2 0x217c3e2839902e2 0x38c60188bfc9c5b))) (q (q (w 0x36ae4248dab1c59 0x38b64188dc70f45 0x38b40d6837f0639 0x1e8c5938831067e) (w 0x36ae424885f1b56 0x1a22716c04b019d 0x16c37144b18962 0x23dc1c4811d0242)) (q (w 0x84a344c17f11b6 0x23f46c38023046a 0x84e1ca83970596 0x1b8c10781210641) (w 0xa0c60086e9112e 0x5dc0bd838304a2 0xeec1dc8385066e 0xb2c3f6889310e2)))) (q (q (q (w 0x2eba719c2331136 0x1fbc6148ca70242 0x197434c86df0506 0xcdc0bb817b0706) (w 0xe14719892f067a 0xb2c42f83bb0772 0x1b7433a88311136 0x2ebe4248261113e)) (q (w 0x24bc4d68dd70425 0x217c3f68893113a 0x20c444d82cb0cba 0x17f429886c28427) (w 0x1fbc6ebc3710c7a 0x1a6443988950c7e 0x19d436f82990426 0x2124130889f0dba))) (q (q (w 0x1fba109cdab175e 0x122c2d14baf8c7e 0xb2c6d5889a9c67 0xc726d5c8311092) (w 0x20c45938e35867e 0x36ac109885f0f46 0xcf434486e88427 0x20c43f6889310e2)) (q (w 0x12247164e3790be 0x1ba415f877f036a 0x21c40d78689011a 0xef40bf87ed1126) (w 0xe543e28b671c6e 0x225416483970732 0xb2642f883110e6 0x84c1648b2711b5))))) (q (q (q (q (w 0x98444f88491b56 0xabc12883868427 0x1a2624085a28593 0x1b724adc36512b5) (w 0x31fc6554dab861e 0x36ac1df4e2d8496 0x38e670a88489c6f 0x38dc36f8e2d175d)) (q (w 0x84c1df8261113e 0x153c667858e975f 0x18fc5b54e379122 0xd941b587ef0a9e) (w 0x98444f83bf1c6e 0x38de4488baf0426 0x38dc71dc5990785 0x227c4938213175e))) (q (q (w 0x1642109c21304c2 0x116c1f742618aae 0x6c25d7c64d1306 0xc640d94317862e) (w 0x5dc70243198552 0x28ba702c6e902ef 0x4747134e3782fe 0x38f671b88169c4f)) (q (w 0x361a109c8490426 0x143c2c64e3f964e 0x390e12c83829c83 0x29ea722c63d07dd) (w 0x12c43304e479686 0x179c63f44b18cba 0x37460508dd09c93 0x1532725c0f305d5)))) (q (q (w 0x18cc3264e4d80ba 0x39462ba86de9c9f 0x964729c0a70551 0x2ebe2618bae9cab) (w 0x380e0bf81891c05 0x146e38087390a35 0x193432786411655 0x2cae2418cb68e73)) (w 0x2a0c57c4cb78e72 0x1507 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,1425454),(22,68723839270965),(30,129206173646947),(31,79792682979110599140712462),(38,7822338328240803946633),(59,16980541613),(87,11678122127),(88,117659959230615),(95,941344690694856838),(112,534854176828936409132123234440),(127,8117409665079062012051),(157,129758144512204),(158,1026919683100868776),(165,1139547611231781084),(166,1900625),(168,180241),(183,15089828501748160110606),(187,14351864159359312551942),(195,12483526811),(196,98410317701146),(232,80273610948643),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(246,14905419600110310195234),(247,873791246241448070),(248,873793445264703622),(249,873797843311214726),(256,107214464712872),(264,56630755123222),(265,117660227911766),(266,10847144912192706764806),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(295,8560118005452541993105),(298,2170465435547780508135207559380998),(303,10994520702001000833034),(304,6510215197),(305,10994736881380184383498),(316,837765199746654346),(317,1053937981860438154),(318,1053944578930204810),(319,1053944579064422538),(326,8670987639222433071242),(327,1121515068766748853),(355,16616688732438838669006218255830958086),(356,788208004142424090),(360,11289668611578937106450),(361,11289920813158069854226),(362,11289920815357093109778),(364,828762948898046099),(366,102816485163155),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,1089973376486105234),(380,112434676557185976996888658),(383,68725651284021),(394,1237006),(395,31339772698638),(396,2029371557530388611086),(403,1121523315237912727),(407,76473229105300411766177986),(424,2028399433919380983149711151349784),(448,34760307036575336273035270),(462,12953493683),(463,2312442310632614573846270505598994),(483,106115221397649),(493,14794739153262386675778),(510,12027736550504451858438),(514,126458200129735),(515,117661167575174),(516,126457260597382),(524,9335115476167445512386),(542,8744797146709144993927),(543,13691871370),(549,5838684185),(552,129207784546474),(574,1121530463136784464),(576,8412728724089973784721),(579,11745288327),(586,14563647585),(591,68725986951197),(595,117661972979858),(596,133055135768722),(597,133055269986450),(600,112434676557185976996626482),(619,1121529912375042229),(627,14564352151),(653,2434136767347830231678982132613144),(654,15772483757),(659,9187505488733838868674),(664,9187505488733100589209),(685,14832771169),(688,68723839295538),(703,138553499295900),(704,133603213631642),(705,138553297805468),(724,194620672491619),(725,194621209362531),(726,194621209395299),(728,1099011914909532372),(729,16242229475),(730,16242262243),(756,2454431560583041301546289728946210),(757,1053937981860438171),(758,1621353597059530792),(759,1621361843598065704),(768,1094503914618151085),(769,1117020816129196200),(771,314456800247770870948035793811314557714566),(785,9187519004480590168217),(791,1639370194860736556),(792,1639378441399271468),(802,76171477288263967927795880),(834,297140974714950986839901093940),(835,136904700600412),(836,564568668109027014758045581457),(847,1135043461982863540),(848,1117027414004367540),(849,1135041812513849524),(850,1135043461982617780),(852,37783396461469490047844432),(881,14351864145614343323654),(882,563016481592983602),(883,14499438098204019736582),(884,14315123789751604543522),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,3350793),(889,2269453),(890,1044962122311065775),(893,1103480874954039442),(894,14647165183078376472610),(895,11695686131284848214050),(896,14499591248083033849922),(897,3187043),(898,102816082608267),(899,129204361478283),(901,3186987),(907,282280554095039643588122443794),(910,136905574113464),(912,9150404784419448447030),(913,80273610948675),(914,2028448957264014187361744988487686),(915,16980541675),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,1044962121573015718),(922,282280555275775397087943393298),(923,1933513),(924,9187505485984589955245),(927,80273610948709),(928,1035908187906162790),(933,1089951383434608754),(934,702641815480746012),(936,13318846477486608433158),(938,534854176828931903333271257224),(939,1040455773099180175),(940,13466573562360965169186),(941,1116972981198831736),(942,122407429021691294629068866),(943,1139544311555596466),(946,1053922586415644778),(947,15705358563),(948,136355885244595),(952,9039931532844889342146),(953,6241755206),(970,684627416971264024),(971,73450729886136926427529384),(980,810742502202212376),(987,47834259341382),(988,1040432681274515591),(1003,16711811273),(1004,136905037242576),(1006,819735405792378934),(1008,837749804301860922),(1010,864771402066083904),(1012,8523350641186648252554),(1013,58830785011792),(1015,963869287847886934),(1017,1008886590141939808),(1019,1117019165385359528),(1021,76171477274750968546296008),(1023,837771247530205330),(1025,1035923583082487945),(1027,134156727574675),(1029,1135006073687965820),(1031,102266258800666),(1034,1121524411998199942),(1036,9187505493131684028610),(1037,139104597401773),(1038,15772287149),(1039,563016481593065532),(1040,1008927826257715356),(1042,2150183021712667094620374800023562),(1043,1269774),(1085,5838954521),(1113,1053941280395296874),(1130,6980165699),(1131,1026942225639678146),(1132,9150621011629736509529),(1133,483350),(1134,12550815771),(1135,1094503917638443206),(1136,8412692696941886718105),(1137,129205167079599),(1138,100615380738099),(1139,1058448728514674830),(1140,12550619179),(1141,12549709851),(1142,102807558807566),(1143,828762948495417479),(1144,9335147005213866090698),(1145,133603213631658),(1146,15839617219),(1147,483342),(1148,481917598943272974),(1149,8965991420966902775942),(1150,544971292731129894),(1151,1135043461982617785),(1152,127558785491078),(1153,129204361732235),(1154,12550815758),(1155,3691192334),(1156,837771247731761298),(1157,76472970747285193159450795),(1158,68723839295544),(1159,1044962122311344343),(1160,1121523864993988761),(1161,1121523865665077401),(1162,1139547611231568050),(1163,139103993348298),(1164,9334921798841869369497),(1165,136905573990601),(1166,963850593868234838),(1167,1134987379708313724),(1168,2028448957264014187371642338213922),(1169,9335079445721964413122),(1170,127005875364010),(1171,16980582593),(1172,2072805),(1173,16980418780),(1174,96218878427275),(1175,9150548936445525671993),(1176,1040432131183337622),(1177,1121530462063755417),(1178,9150593972441799458873),(1179,14315123807345938333762),(1180,7121285487298574753916),(1181,58639802166859630468505734),(1182,1139547611231617208),(1183,16309330098),(1184,12550815883),(1185,67706745750898610778406958),(1186,129205167055014),(1187,1062978718233223343),(1188,1139547611231699122),(1189,1094504467595583658),(1190,1094503917571162290),(1191,1135044010932404326),(1192,1139547611231748312),(1193,1121524414682021974),(1194,16980246733),(1195,127006881947814),(1196,127006881996969),(1197,123708011618457),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1089997560506671187),(1201,1134992872366907451),(1202,68723839205405),(1203,1089976668779077696),(1204,9187451394952519974969),(1205,15503745190),(1206,783706608773414958),(1207,121508115734677),(1208,8634085096041432768608),(1209,116560246309013),(1210,123155772080155),(1211,16309330130),(1212,102816082436235),(1213,13960028327),(1214,1117022465396867240),(1215,16711983288),(1216,842274297670213779),(1217,1777865),(1218,12953297041),(1219,138553498763357),(1220,1116994424628682904),(1221,35737886384145),(1222,1135035761374363817),(1223,102816753819802),(1224,1026944424327389378),(1225,2028404384168011861222355525255174),(1226,128101225758776),(1227,544999333096259609),(1228,9150639008432972570679),(1229,1116976274834137143),(1230,9150422825756194070571),(1231,139104933011676),(1232,463901001343385614),(1233,544999333096251417),(1234,463924642386993199),(1235,129207784136843),(1236,129757406134416),(1237,129207784038539),(1238,66524816007216),(1239,139103993348266),(1240,1103505068840812700),(1241,16980344949),(1242,8966180598543021744322),(1243,1116999922856960055),(1244,1117027414004408500),(1245,139102986346675),(1246,16979501149),(1247,486447588594638895),(1248,16980476021),(1249,12953510057),(1250,16980344941),(1251,129757875929289),(1252,1044962122311188519),(1253,463901551636135983),(1254,109408387129442),(1255,1117027414004564148),(1256,139104932823253),(1257,102816283836459),(1258,9150449786876590481433),(1259,7084252354570109820987),(1260,1026942225639629000),(1261,70125667395848190443806784),(1262,9187505493132019597506),(1263,1116998273120706712),(1264,101708516966438),(1265,69519986937908557633470598),(1266,8486326530506415587462),(1267,9298280542513307254996),(1268,601675432936124829964601581606),(1269,1094477526070509718),(1270,1094477526070542490),(1271,9335110972568355045570),(1272,8486466091509342396455),(1273,119311374540934),(1274,133605831188693),(1275,1121530462063894697),(1276,136905573990569),(1277,8966176093294126874824),(1278,995408227322675336),(1279,1040432130579177622),(1280,1094498968359362743),(1281,562985691509047322),(1282,563016481593032760),(1283,68725986967626),(1284,30226244881179669325561862),(1285,309521583517061521460642988061),(1286,127007620407462),(1287,1099011915513651410),(1288,68723839270941),(1289,842236909710966871),(1290,16711999696),(1291,106115221397657),(1292,6174621755),(1293,247614305056154502556540813318),(1294,8412728726838417309849),(1295,1704041),(1296,936815248852656153),(1297,7181402141),(1298,134702725243050),(1299,213009),(1300,62871522074282909435568268),(1301,68725986902042),(1302,101712946692184),(1303,385050),(1304,1099011914909311159),(1305,100616656593031),(1306,1099011914908655708),(1307,1171478),(1308,1121530463540412625),(1309,4612231007314788229180),(1310,68725987016733),(1311,68727262249057),(1312,20771621605574722358532351492748804162),(1313,63228831531095),(1314,8597223194669492920498),(1315,98410049232918),(1316,48384350666807),(1317,222108463186019),(1318,1121529911972421813),(1319,237590),(1320,1121523865061089449),(1321,129205167038618),(1322,5838921754),(1323,127008761110697),(1324,8486331036855090659496),(1325,6510280777),(1326,3959832618),(1327,623997044176904320624507682988),(1328,56630755123282),(1329,14831853656),(1330,16711688375),(1331,30790016974873),(1332,950360688727310483),(1333,1121523865060974759),(1334,1121523315976634537),(1335,544999332492271641),(1336,1044962122311065769),(1337,1121529913046130869),(1338,47832514355250),(1339,8560329705974331408578),(1340,1094477526137757862),(1341,136905574113496),(1342,972895731106103367),(1343,8389402704),(1344,14563418204),(1345,9187041551993266511932),(1346,1121529913046393045),(1347,1121529911972389045),(1348,8560329705972183711912),(1349,9298276039463033012434),(1350,6174687261),(1351,15839371409),(1352,5838954551),(1353,139104933011692),(1354,8389402712),(1355,5369315345),(1356,6510166033),(1357,1933393),(1358,73752592536779443454320793),(1359,15637946537),(1360,900812295659192457),(1361,123709622329528),(1362,9298276040561604960416),(1363,66524144877593),(1364,56630687957006),(1365,1121523315976626377),(1366,972895731106496535),(1367,15839584425),(1368,1099011913835520147),(1369,14026547288),(1370,14831853648),(1371,9187519004480456163522),(1372,134698295296056),(1373,14462706768234112671750),(1374,16980467932),(1375,237585),(1376,13355319310),(1377,101167352135815),(1378,7181320218),(1379,1121530462130938039),(1380,7181320251),(1381,35738087784477),(1382,66497229585940075653529739),(1383,7181402194),(1384,14832763085),(1385,7181402171),(1386,14757656497436332810258),(1387,16980345037),(1388,5838921742),(1389,5838708761),(1390,1139543762403983561),(1391,14160846907),(1392,11326598117525976858630),(1393,5838675985),(1394,5838921757),(1395,133605831123122),(1396,106115020071065),(1397,8929061901822569136274),(1398,1121530463137759433),(1399,123617277192009961460531234),(1400,50582501416989),(1401,1121529913381945557),(1402,2028456387322249135360833805762570),(1403,8389484573),(1405,139104530170069),(1406,8389279773),(1407,463924643125338182),(1408,262474119589653374185372729350),(1409,123616539322239865447612450),(1410,8486322025257118032006),(1411,8965919329282165276698),(1412,130307362480202),(1413,1581113),(1414,1121529913382019285),(1415,3689745179342975287318),(1416,20106885878549323872915251850792763410),(1417,133055471313042),(1418,1121523315305160857),(1419,63227824889878),(1420,63227824889926),(1421,3691200537),(1422,63228093325338),(1423,237582),(1424,63228093325341),(1425,63227757641747),(1426,8965991420965225054342),(1427,117659959230487),(1428,1704045),(1429,1026937277300359313),(1430,98414076256338),(1431,563016481593196636),(1432,12550619187),(1433,66498742309027761852973196),(1434,1094498968627724434),(1435,873794546387083410),(1436,269902968788159846498022473772),(1437,269902968788159846498022473789),(1438,63227824889881),(1439,247614305093043486554576797702),(1440,259998239548003133278107533346),(1441,8560329705974532849858),(1442,30226355602178159979806743),(1443,1062978719844114637),(1444,76473229087284363116740802),(1445,101167351095335),(1446,9597173830),(1447,623996742166823858302160109778),(1448,1139547609419415733),(1449,134702725243034),(1450,13429788190844796895306),(1451,5436432410),(1452,1139544311555875029),(1453,1139544861915709645),(1454,127008761372873),(1455,48384350699527),(1456,1094504467595583690),(1457,13282200732404309229640),(1458,1139531660124684344),(1459,9335079443521531822237),(1460,9335115476166841483421),(1461,15838486620),(1462,14160846940),(1463,139104530170037),(1464,136904701657286),(1465,15089733908562725429258),(1466,114357598847068),(1467,139103993274569),(1468,102815746990219),(1469,129205166907531),(1470,1269782),(1471,63229099958331),(1472,68723839295536),(1473,15503851721),(1474,116004383023126),(1475,136902150979737),(1476,76171514204268464082493656),(1477,1135044011537137865),(1478,139103993299117),(1479,76473302905787504613982402),(1480,139102986543277),(1481,139104932823221),(1482,9335174018565091754189),(1483,8929066404873380454570),(1484,1089973926376145066),(1485,76171514204266814009647305),(1486,139104060121269),(1487,842273746773524627),(1488,16711999569),(1489,9187518998433074962585),(1490,1135041812513890484),(1491,972895730300797011),(1492,102816619602074),(1493,122407687177019236001398790),(1494,65288783422205408773849233),(1495,1026942225639669954),(1496,50583038287901),(1497,102816082509963),(1498,9150404751430072582169),(1499,1058448728716075162),(1500,68727597703193),(1501,1094503917571096746),(1502,11744403471),(1503,7181402138),(1504,9150404769024406110233),(1505,6510313489),(1506,66526963793945),(1507,66524816048153),(1508,15089733922307694616582),(1509,68727597441077),(1510,117269494144196338226946082),(1511,1823994135250690054),(1512,8412728729037172129949),(1513,35738087759897),(1514,16980222097),(1515,122105197422654854925770786),(1516,819754099772031030),(1517,819734303528853558),(1518,133605831155925),(1519,96218408689799),(1520,129205167055002),(1521,1049465722005479566),(1522,119311374639250),(1523,5838675982),(1524,1044962122311000233),(1525,893009),(1526,7181451306),(1527,1058470170870497418),(1528,129207784259722),(1529,106114214789273),(1530,106115020095641),(1531,136355281420461),(1532,990879889489027212),(1533,8597119575042276073612),(1534,1049465169229701254),(1535,1121529913046163637),(1536,127005338452137),(1537,12550750355),(1538,91812442529806),(1539,522480785270726711),(1540,8375664084311025746090),(1541,463924093771964433),(1542,1008921229120831632),(1543,7158178969947227742342),(1544,8966135548799832473746),(1545,16616688737389691836617105506075492358),(1546,1040432681274695830),(1547,7158124910807975280774),(1548,15570673835),(1549,8523413684433464967302),(1550,2089335797133173826439968242941962),(1551,1139544861177446556),(1552,522480784532529207),(1553,15369437304),(1554,517946396499173414),(1555,139104060088499),(1556,29922832695026112912244742),(1557,127008760782983),(1558,8486511180284925698087),(1559,136904701657254),(1560,860241),(1561,8597079050343285055622),(1562,9335174031210079281335),(1563,385046),(1564,463901001410535438),(1565,48384350765111),(1566,9187577560622870315190),(1567,129207784284330),(1568,129207784399021),(1569,562985691509047338),(1570,163425616307353245215308726278),(1571,8929251051358054056050),(1572,837768498281513018),(1573,1026919682832433320),(1574,106665178685610),(1575,106665178685613),(1576,1139547061408850093),(1577,1139547061408858292),(1578,864790096045736000),(1579,9298276039463032791218),(1580,138554170474668),(1581,1116998273120755879),(1582,1040455773099180166),(1583,1094503917571063974),(1584,1035945574924869696),(1585,1094503917638443174),(1586,9298203951079246626982),(1587,101716571013289),(1588,121510397894802),(1589,139104865796269),(1590,1139539913509134509),(1591,102816082665626),(1592,102816753819818),(1593,138548934877277),(1594,58639654561363699512197254),(1595,123159598211216),(1596,9150287705671201398812),(1597,1044960472976752834),(1598,1008908581582118970),(1599,16980467944),(1600,7181303878),(1601,7181303822),(1602,13355270158),(1603,968374537145409671),(1604,6510280721),(1605,9298248963432396005392),(1606,1094503914618134703),(1607,30226355597674560419545094),(1608,101716571005070),(1609,1058470169796796554),(1610,136902151053472),(1611,123709286932626),(1612,127008761045127),(1613,96218610016391),(1614,873796745745850506),(1615,7158165463547801550986),(1616,16712040679),(1617,129207784300717),(1618,134702725243019),(1619,130303873360038),(1620,8633913992245572624550),(1621,1053944579802652841),(1622,8523422706478140170434),(1623,127008895672521),(1624,70729060363004822636822699),(1625,486447590205251631),(1626,9187577554575019221164),(1627,9187505485983650259089),(1628,128105386942614),(1629,963886882651439303),(1630,76171477315281164491440278),(1631,56221839824645732097507474),(1632,8597223195221127954626),(1633,8744815164959368052930),(1634,35737819283481),(1635,517972787932479526),(1636,9150422813659485626426),(1637,9150548930945954291766),(1638,1008923974476701785),(1639,1117015867252736089),(1640,136902150955161),(1641,134704335896755),(1642,57181517570086),(1643,133605830836307),(1644,138554169589835),(1645,1103483076057931942),(1646,8929233021562488823895),(1647,11745411211),(1648,8929061902373466046630),(1649,69521204589670402100478086),(1650,76472675432724834878128272),(1651,128104850071694),(1652,138555177124009),(1653,3154329622),(1654,7969822190145161461783),(1655,65288783476248604570755208),(1656,16617053857906804222925970537476907014),(1657,76473598022154291630325941),(1658,106114214731921),(1659,129204361732238),(1660,9298276039463032750258),(1661,73146875099735434166681735),(1662,563013731270271005),(1663,1067476271016509584),(1664,517972787999858726),(1665,128106460790951),(1666,12953510069),(1667,1134986279256858705),(1668,702640713217220636),(1669,1067481767030939814),(1670,8375691105909326864556),(1671,4929100957977402469016370397888576),(1672,11745214503),(1673,11744370703),(1674,14027415690),(1675,129207986045132),(1676,15772459234),(1677,1925349),(1678,7121276478999942758446),(1679,599232499111751435999570624679),(1680,229),(1681,1135033558256771143),(1682,1121521114201645228),(1683,9150648035428604960935),(1684,96218408681606),(1685,101167351849095),(1686,1094498966211616915),(1687,873794545380376715),(1688,9187523484988258820246),(1689,4624869764775942602002249773301894),(1690,9150611980242568675448),(1691,1116991675178483832),(1692,9298122849998177460310),(1693,9298249001915302977622),(1694,85772310077578),(1695,1049431082355728518),(1696,102816283811987),(1697,8633918497494601662635),(1698,968375087236792473),(1699,129208187379883),(1700,76171477315281164759933111),(1701,16980345005),(1702,63779392733271),(1703,1139547061408399533),(1704,130304678707373),(1705,129757943177421),(1706,76171477310752275358351477),(1707,124806650757288),(1708,8412557571359201657000),(1709,564559297457987292910505246854),(1710,1135041812513841332),(1711,1116978477884440669),(1712,9150675031733708955702),(1713,111612980969628),(1714,129205636915375),(1715,123615100178949695544115210),(1716,1094477526137757831),(1717,68915671629080378624761991),(1718,544998782669103126),(1719,8634121186418619629703),(1720,136903225057464),(1721,9298262511619103187123),(1722,828762948696760467),(1723,968375087236792467),(1724,1040432681274720431),(1725,69823878640316744065187990),(1726,8523413693229625057414),(1727,1058470166910853254),(1728,56631426211878),(1729,76171514217785310546690228),(1730,9298280542513306992820),(1731,517946396499173398),(1732,616567892008974100318041473176),(1733,824254950418882710),(1734,483345),(1735,68915929865476964667949194),(1736,76171477315255875388407976),(1737,96218677321863),(1738,1139538264107581584),(1739,9187519004478308466856),(1740,1139547611231748280),(1741,98967791960232),(1742,1139547610560274605),(1743,1008927826593251472),(1744,8264979098123574673466),(1745,8929233021562958790748),(1746,8264843986837359870045),(1747,1008905284121591904),(1748,66498447125093785481150608),(1749,139102986379445),(1750,102265050841115),(1751,963872585039691799),(1752,8486186851289478258711),(1753,1053942373731975182),(1754,564555065922452710034360025104),(1755,463901001410535441),(1756,9150620988537844391975),(1757,13087752347),(1758,4966629423),(1759,56630687907887),(1760,47832514355238),(1761,136123914136696357036982884273683326713862),(1762,1139544311555645621),(1763,35738154885145),(1764,7932973744041330139274),(1765,1103488573884522677),(1766,1237039),(1767,123155772080142),(1768,14942159963120948363279),(1769,8264843975289668640824),(1770,123157785346062),(1771,76473745636652471689748633),(1772,68723436568605),(1773,16711983320),(1774,1053968762481016846),(1775,15101075601),(1776,842274847426207914),(1777,138555110088899),(1778,1099011913835569335),(1779,1067480117562171565),(1780,3154329617),(1781,3959808017),(1782,128657222451275),(1783,8120967241),(1784,1002769215217660021804796280898),(1785,6863017558368784269427),(1786,8560329705974331482306),(1787,76171255823690161120264248),(1788,102816284008587),(1789,64684431138816591129526358),(1790,282280555275775397087943393307),(1791,129207784300683),(1792,100617059156103),(1793,1094443435437817915),(1794,2028404386283927211470834052063238),(1795,74961296887361746305032252),(1796,1121530462734844057),(1797,75264598429087362316902594),(1798,8671019180364488376514),(1799,9298280538115260866731),(1800,15839535249),(1801,788162924098306063),(1802,96211294445594),(1803,64684652625860011387723862),(1804,12953297049),(1805,11745411087),(1806,117659959230478),(1807,1139540463399223453),(1808,123708011643037),(1809,1121529912375124149),(1810,11745443879),(1811,14351864157160289263626),(1812,1139536063070838941),(1813,12415672380),(1814,1139512972722692265),(1815,1646729),(1816,1049465169229701263),(1817,1013430876934242449),(1818,292764215704494102),(1819,483375),(1820,7896044229291418288154),(1821,15101305025),(1822,117659421818939),(1823,64684246648835860362362935),(1824,544988887400448073),(1825,481918149437308975),(1826,9335119979767274209474),(1827,75264635327080758697967810),(1828,16980467817),(1829,950361788171845811),(1830,45081721692171),(1831,16980467920),(1832,139104060448925),(1833,3154460710),(1834,58827831894054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30541958cdf1939 0x337c64f4af9844a 0x106264fc217193b 0x247272bc64d0e6e) (w 0x92c5384e598252 0x11c455a86de94e3 0x1d7e16d875e956b 0x12244e34e5b8b5e)) (q (w 0x397e10185d09cbb 0x18c2730c0990efd 0x122432746318eb2 0x40c0d147598be6) (w 0x39960da81a49cc7 0x2da2733c6331525 0x14e43614b699cba 0x184a29cc3630bee))) (q (q (w 0x5fc70a4e5d8b4e 0x217c424889f0736 0x39ae125864a9cd3 0x39a440b8e371091) (w 0x39b62ff83ee9cd3 0x21240bf8e391c79 0x23dc5de86109c73 0x21243198899086a)) (q (w 0x1f142ba86df0c4e 0x161c42f88490732 0x26fa5dece391cd2 0x2ef471e49bf886a) (w 0x85c6704bbd9092 0x297e52f864a9c73 0x38f63e886770fa9 0x1b92734ca9510dd)))) (q (q (q (w 0x2b8416a4e6f892e 0x2b862aa88d285ab 0xe3a738c02b02cd 0x13442c34e7396fa) (w 0x39de1328c589ceb 0x2b6273cc2bb1359 0x2f3c0f64e7b814e 0x94410182a09cfb)) (q (w 0x5b408883910662 0x3272150c1af0362 0x2de273fc0090446 0x9946f04b7984e2) (w 0x1c0068c749bc3 0x31d66ac82010022 0x5b41c88291034d 0xc72741c1af1d03))) (q (q (w 0x28dc1584b319662 0x3a1e12882a89d0b 0x5b45174e898406 0x3a363758bd69d17) (w 0x197a747c2930721 0x24d45084e91892e 0x3a4e45688610f8e 0x1bda74ac1110359)) (q (w 0x17f45ec46f78002 0x3a66158801e9d2f 0x3a6e0468203053e 0xb560eb80dd05a9) (w 0x30dc00f4e9d8146 0xcf415f83bc9d3f 0x1bfe37f83b09d43 0x7a751c04b0195))))) (q (q (q (q (w 0xfdc4d24ea5945e 0x3a9e1328ea4934b 0xe32754c5fd14bd 0x2a043604ea79d4e) (w 0x3ab619b86e89d57 0x7a757ce9b0641 0x261c2c84eb198de 0x1826304865c9d67)) (q (w 0x1e3a75acbdb0b21 0x32940064eb79786 0x3ae624b8afc994b 0x174c21782510079) (w 0x82c1fb8dbf0552 0x3aee54086c2807b 0x7a75ec5f90bc5 0xd0418e4ebf814e))) (q (q (w 0x6541c74ec1824a 0x3b16149864c9d87 0x29fa763c1510f01 0x10a429d4ec988f6) (w 0x3b362aa86d29d97 0x30da767c265055d 0x29d43cc4ed1964e 0x2ed43cc4be797ce)) (q (w 0x27543ce4bb59336 0x1344593499b9336 0x3b4e08c8c3693ab 0x363a76ac2170561) (w 0xbba6c7c201001a 0x6040ca8b93133e 0x1a641b486c09daf 0x69c31c80889db3)))) (q (q (q (w 0xa4c00580fb04f6 0x3b6e4cf86df05de 0xbbc4b980eb02cd 0xdc44fc893d0d2e) (w 0x16c276eced90092 0x3b7409e4edf8d16 0x59a76ecddb1db2 0x1522770c04906e2)) (q (w 0x27e46ab44d589aa 0x4400681849dc7 0x3b9e56b83ee9dcb 0x1a5c2fd8ee996ce) (w 0x24da775c6c10d86 0x110c04d8eed9c4e 0x15242a58b1f095e 0x6b42c8858f0826))) (q (q (w 0x33c204dc1730aae 0x127425784430142 0x104c2a4854b163e 0x5cc2ab85910b1e) (w 0x49c37386f88143 0xa8419a898a99e3 0x18cc3c44eef8576 0x48c5e78bd69de3)) (q (w 0x22043fe80a09de7 0x3bd646487cf1162 0x3bde1af835518e9 0x13562c784d50359) (w 0xcb277ccdcb0db5 0x150426e4ef79dee 0x3bba77dc58f035a 0x6d43c08efd812a)))))) (q (q (q (q (q (w 0x3b6c1c74eff803e 0x7ec1498b969db7 0x350e6a1838c972f 0x1dd2623c8b7188d) (w 0xee2780c78d0682 0x26f42c74f038682 0x17fc32749bd8d66 0x18cc6a8827a9e0b)) (q (w 0xcaa783c38d1282 0x1c0068f0983b6 0xb947478c529e17 0x3c36494838f027a) (w 0xfac1f6857d1255 0x3c360fa8f0c9e1f 0x21ba788c555159d 0x29c2364f1394fe))) (q (q (w 0x3c5e745801e9e2b 0x13ca78cc5550f1d 0x199c6e48ac19582 0x12341f483df0d46) (w 0x29c2fd864d08e2 0x1b042c3852b003e 0xa4c2c3852b1222 0x7ec1c8838f04d6)) (q (w 0x13344b94f1b9e2e 0x3c7e0538b1e9e3b 0x261c5b58f218f8e 0x28f2791c1b5003e) (w 0x3a3c7914f2589ea 0x193278dcf171e36 0x69c6cfc7371b3e 0x3c5c74783910522)))) (q (q (q (w 0x54e0e68f1b02a6 0x32c791c06b0309 0xa4c14a8c031e4f 0x3ca62c884710c9a) (w 0x216c3df809b1055 0x2daa795c8630fc6 0x1efa794cf291d1e 0x3ca2796c0a7163e)) (q (w 0x374c4304f29930e 0x6d479488ad1ba7 0x3c6c19a815b02a6 0x16442388b7482a7) (w 0x17f4405867502b7 0x4f46c783929e37 0x5b45a98f1a9e53 0x3c6e00f80a7035e))) (q (q (w 0x3c6c78c82bb11d9 0x244429586c1014e 0x3b243bc4f1b803e 0x3c6e78d8f2f90de) (w 0x4f4798cd8f0719 0x3c6c1b483711e67 0x54c2c3852b1bb6 0x262c18b82a69e37)) (q (w 0x20cc3c083178576 0x29c78d8f3590c2 0x3c46714f1b803e 0x3cde0c280050256) (w 0x329479b8b531e51 0x1b042fe85fb0be2 0x32962958ddb1222 0xdc4772cee51e51))))) (q (q (q (q (w 0x14ac6ed8ca506d2 0x54c78d81b50b0e 0x32963968bd682a7 0xee44d68509074a) (w 0x1e0c3c68341152a 0x11dc239877b0ede 0x1dd278dc59108f6 0x3c6e78d8f299d92)) (q (w 0x234c4208e790f1d 0x26b44204f1b9e36 0x3c6415d855511a6 0x29c79a8f2f1e36) (w 0x201404d87d29e37 0x329204dc8891172 0x11cc3e087c90f6a 0xeac1d285090a1e))) (q (q (w 0x26b451d8a9514fe 0xeac51d409b8136 0x26e04d87bb107e 0x29c04d8b1f0fa9) (w 0x6d474989871e56 0x26e00f81531e36 0xaa41058a150f0d 0x6bc0b6839104a2)) (q (w 0x7c18b859108e2 0x329614286fe82a7 0x7c05381531d69 0x3a4e5e1877882a7) (w 0x3b6c1c8415382a6 0x3b6c76b8f069db7 0x7340a9854f0dbe 0x26c2c3852b1db2)))) (q (q (q (w 0x17d43988d9482a7 0x1e1c4b58e29027a 0xbdc47e82030416 0x5b437f838f05e6) (w 0xee40d782b5056e 0x1e0c3c68341077a 0xdec75a83170ede 0x3a4c494818d0d8a)) (q (w 0x7c2c380a7003e 0x26f42c5846a8e63 0xd047788d95886a 0x153c36f83170f1a) (w 0xd341a48ca49d6b 0xaec4c583bb054a 0x1f6c3ba883f194b 0x3ad63628eb5106a))) (q (q (w 0x6bc76bc54308d5 0x1cc475a877908f6 0xdec0e680a7031a 0x54e04d8153003e) (w 0x228c6eb863f1b4d 0x14ac76c8e1f10ee 0x22440e688771146 0x1cc604d8e7502a6)) (q (w 0x1e043988e791155 0x7c0a988611066 0x1cc65cb8d5082a7 0x363c09580e31dc1) (w 0x25041c6838f030a 0x38e2958ed91dba 0x2e5e32684830af9 0x352c03b863f0d2e))))))) (q (q (q (q (q (q (w 0x387e2ab8a229baf 0x161c7878dd701c5 0x158c39740e3836a 0x13245cb45638ace) (w 0x2e5e03b863f1a96 0x13d46ebcc8509e5 0xc744de848f0222 0x1f3c1628435159e)) (q (w 0xd0400f80a71a86 0x1b6c24189b09d6b 0x26c63198e4f0dbe 0x26c43e78d951d69) (w 0x29c3e98341172e 0x2b3c44049b1803e 0x74c1544d95879e 0x3c7c4d84eb583aa))) (q (q (w 0x2c7c3dd49b1803e 0x7c05389b11db7 0x3b761d186ee9363 0x26c600f89b11e55) (w 0x6d407185871e42 0x26e00f809b02a6 0x2e8c0828e71045d 0x4c419882470a56)) (q (w 0x1dfa071c3631222 0x35ca0a9c85f1dfa 0x14ac0e686c101c6 0xd8c73a81531a8a) (w 0x3baa0a9c01f0136 0x38c25484f307a6 0x14ac09881cd05ca 0x26040a985871a8a)))) (q (q (q (w 0x54e04d836312fe 0x39c62ec84a909e5 0x59c020822f1746 0x1b0419882471e3a) (w 0x14ac098891105ca 0x54c0da85871a8a 0x54e04d83631302 0xa82602cc050661)) (q (w 0x29c150c3bd066a 0x3b866e683309ceb 0x32f2775c42f08d5 0x1e3277ec2e50b5e) (w 0x80c1544f079dde 0x23cc74489ea9e37 0x3a24645815a9d13 0x4c473a82bb0f1e))) (q (q (w 0x3c62645c01f014e 0x7c0538c8b1dde 0x322e00f80a71e0e 0x29c6458eef0f01) (w 0x4c47444c8b803e 0xd2433d86b09ceb 0x1cbc32786ef0bce 0x1424287847108e6)) (q (w 0x1e0c3c5858f0b22 0xaec15b877b0ede 0x29c73a82a1056a 0x181c20442a1803e) (w 0x13cc1f281050072 0xb5c3b489b90d42 0x181e0988d450662 0xd7c1aa863f18e9))))) (q (q (q (q (w 0x153c36f86dd0c0e 0x29c0988e750542 0x3c1c77f801f1252 0x7340a9809b1916) (w 0xa8600f8587014e 0x2b02303cd511ded 0x1b7c36e86070ed2 0x16442c9854f09ea)) (q (w 0x1de423d8a7f10de 0x29c150886510c2 0x161c0988153003e 0x2c7c3e942a18136) (w 0x1da63138b6a8c0f 0x28ec1d58e3d02b5 0x1f5405088d082b7 0x56c44688bd1012))) (q (q (w 0x1f1c1d5881e8143 0x39d405088a9115a 0x2864c380a70c0e 0x56e00f80a70c0d) (w 0x1bb412880230551 0x5b406b817d0722 0x143c23981af0e5e 0x163c2c881b10a12)) (q (w 0x29c3e087c90f6a 0x13ca303c0a7163e 0x59c1f784090982 0x3c32788e10912) (w 0xcc46bd8da5048e 0xb8c024835f1466 0x352c56b8ef71ab2 0x4c478786070a9e)))) (q (q (q (w 0x7c053815b1b9e 0xd7c4bd833082b7 0x1dee6ac8ef68c0f 0x54c00f815b0141) (w 0xa840da809b0b0e 0x7c15081b51e5a 0x2860b881ae8137 0x4446024153814e)) (q (w 0x33fc650415b8362 0x25ee19a815a8543 0x2e041c3829d11ed 0x1aba560c17f0736) (w 0x3032645c5bd0b72 0x18cc3108e4f0e6e 0x4c41b18c04981b 0xc5e15d83171052))) (q (q (w 0xc5c42b8a7f1949 0x1f7c426877708f6 0xc5e0e6818d014e 0xcc2602ce37003d) (w 0xa9c1de8203066a 0x7c71b8316994b 0x212a18bc5870136 0x7c18b8cff9c6e)) (q (w 0x3c7c3de43178136 0x7c6e7ce371b4b 0xc5c0da809b1c7b 0x39d671b8842862f) (w 0x26e04d801f062e 0x1c9218bc5f10d85 0x112459d4eef82f2 0x177259dc6cf0da6)))))) (q (q (q (q (q (w 0x2e6277fc3d907a6 0x2d4c3604f0784da 0x1644221854a9e57 0x2f3c0d74f2d8aa6) (w 0x26b41d28bd71e5f 0x2cd279ac5551476 0x3cde1728d6903c2 0x37ea79cc26b0721)) (q (w 0x20c0d24dfb8306 0xc00281849e77 0x3a3c136861e9e7b 0x58426389729e7f) (w 0xa440cf4f4182d2 0x39e444e4f438722 0x3d1e09f81649e8b 0x2dee1c78b7b11f5))) (q (q (w 0x36d600380111b69 0x3d027a4c30b0279 0x4b456183310056 0xc002818a9e83) (w 0x346cb87409e97 0x365e00380111aae 0x1b0a7a6c17f1051 0x3d3e29883ef0bf6)) (q (w 0x5aa7a8c5fd0d85 0x15e45c84f5380a2 0x3c2e09e8f0a9eab 0xcc2784c1df1e11) (w 0x3d2436e4f57848a 0x26764ce88ca9eb3 0x25ee053897b0779 0x23b27adc0dd1ba1)))) (q (q (q (w 0x3d7600f88ed814e 0x3d7e457887d1d19 0x3d7c2de88d51839 0x285431385e70d9e) (w 0x74c011864d0c9e 0x5e41c882510552 0xe940d7816d02fa 0x6c453f8a8308e2)) (q (w 0x2a0e0538555056a 0x17f44a78ed91b2d 0x376c326864f1d1e 0x365e76b8590983b) (w 0x33c260ec16d1839 0x8c60e820b105a 0xe4412882a903a6 0x5b429584d10282))) (q (q (w 0x5f40bc8d9708e2 0x7c05381b1035e 0x7c2c38f5d1506 0x1334738822e9507) (w 0x594123802b05ca 0x260448886c102d2 0x4c41b18331065a 0x161c04d852b1506)) (q (w 0x30dc0908f2e9507 0xe94678cbd7183b 0x29c40288b91112 0xee419b8cf09ce3) (w 0x201445c88891ce2 0x17d43274cf1814e 0xc6c2388db91ce3 0x20fc05381af1b2e))))) (q (q (q (q (w 0xcdc69a83b905ee 0x38a460e8bd705e6 0xaec469878d1362 0x22ec44488ed19e2) (w 0x29c44588051172 0x2a0c41f801f0b0e 0x19347478d5899e3 0x5b4238838f0c0e)) (q (w 0x35ea69ac1af1b2e 0x34d26dcc77b06be 0x33c405381311176 0x22ee541801f0b0e) (w 0x2eb2541ce29172d 0x39145b44bad86be 0xf3c79a4b698eb2 0xc0c50486ff140e))) (q (q (w 0x1ad435885090b7a 0x11c475a8a1f014e 0x2c7c0d78def1b2e 0xdec61b811d0242) (w 0x30c43584cf1814e 0xadc1da8cf09c8b 0x22ec00f8f5d056a 0x8c743839099e3)) (q (w 0x6bc0d8816d179e 0x29c1d28e8797ae 0x6bc7228d969d6b 0x1bfc76bc3031c8b) (w 0x3ad442089b1031a 0xad405386a706f6 0x1f6c41a83b5056e 0xaec6788775105a)))) (q (q (q (w 0x7c45d85871eba 0x98c4d083fc9363 0x2f3c376870f0e66 0xff61e5817902fa) (w 0x3a1a399c6f9024d 0x20d41dc80a70692 0x3c0c3ed882d0776 0x22ee00f88bb1362)) (q (w 0x4c40538d211a69 0x22ee2c388bb003e 0x13ca4d8c2e51ded 0x334c123802b1866) (w 0x3514360833102d2 0x1b3a619c3631222 0x2162317c3a90c5e 0x2b3c429862f1c9e))) (q (q (w 0x15442c784b5095e 0x11dc71389370ea6 0x20a40be847108e6 0x365c3ef8845109a) (w 0x29c61b8e37035e 0x2f32317c01f1176 0x20a40be83371c4e 0x6bc3ef8845109a)) (q (w 0x30dc1dd83b91c6e 0x22ec3178cf1814e 0x14ac619462f803e 0xb6c6a24c338262) (w 0x38dc42b4d3586aa 0x7c04d862f1866 0x2f5a317c8bb0b0e 0xd044d68c1d1dae)))))))) (q (q (q (q (q (q (q (w 0x1f7c422884d1052 0x7c6788e37014e 0x1bfc2398df0983b 0xc0c6cb8def17ae) (w 0x21143ef880f1c8a 0xadc15a80a7109a 0x6344bd801f076a 0x38dc00f8c1d1b4a)) (q (w 0x33c600f88bb0c5e 0xaa4237843504c5 0x80c385802504c7 0x5e41988bcd0dc6) (w 0x203c19a834902fa 0x21143ef83b9186e 0x7c15a80a7109a 0x38dc60e81310776))) (q (q (w 0x22ec317801f19e2 0x2b0c0ee462f8b0e 0x2962407c38d1282 0x7dc16b88bb86aa) (w 0xcb40948b34983b 0x390c5a582a899e3 0x16bc6be4b4b84b2 0x7b419b802c9afb)) (q (w 0x30dc09081af179e 0x120c470402d814e 0xad415b802c9b4b 0x1fc445088ad1eba) (w 0x18bc419801f10ea 0x23b6476884a805b 0x58c452810516d1 0x369c15480490416)))) (q (q (q (w 0x2f5c541825105e6 0x1f1c0b68bcf0722 0x4440908b1f035e 0x21d43f888a1186e) (w 0x212c05388771146 0x2f5447082bb0f02 0xb447682bb0f02 0x21dc451809b1066)) (q (w 0x18bc425801f0b0e 0x23b64bd801e805b 0x38c3608d731a89 0xb2071c52b06c6) (w 0x3d0440a48ed91da 0xd8c48880e30662 0x8c13140e38262 0x2f345e7870b004a))) (q (q (w 0x6bc5e5817d17ae 0x21d43f888a1186e 0x22ac45682b5014e 0x2eb46d28606804b) (w 0x60c05942638262 0x3440668e8f0052 0x92059c0830c9a 0x26c00f88ed01c6)) (q (w 0x18bc425802d0b0e 0x1e04131877b1506 0xb409888ed0576 0x21dc451801f0136) (w 0x96317884b0b0e 0xb612582430bbd 0x9600f8e370049 0x26c2317cc2718a5))))) (q (q (q (q (w 0x11dc720470b8c02 0x152c1c08548902b 0x23b61b88f508703 0x25ee1b4868f0d81) (w 0x231a4d8c635151d 0x443a64a838aaa 0x2142547c00d000e 0x25fc7544b6987ee)) (q (w 0x916122880292ff 0x19b2401c5551199 0x35f25d6c66b1c96 0xf541464bd59466) (w 0x1c72613c3d9001e 0x113c36f4d7d8d1e 0x5a26d2c13b0c3a 0x39061af8df19eae))) (q (q (w 0x2b3c2c684731435 0x18cc6504e43902a 0x392e1058e549c8b 0x36fc4d2860b0551) (w 0x3152305c20b014e 0x21ac6e28b591cda 0x18f431f860d0b4e 0x11c4326864f0c4e)) (q (w 0x217c053843508d6 0x210c42e88650c16 0x23ac515460b9c96 0x21bc05384350552) (w 0x82c72588430c16 0x219c3b388691022 0x20ac053803c8c17 0x39242e7403d90ce)))) (q (q (q (w 0x23ae43389af0b4a 0x286423b83fb07f9 0x1554515846b08de 0x16343548a4087fb) (w 0x174c329841108c2 0x16942d986270b9e 0x10bc21886250c42 0x23ac437855507fa)) (q (w 0x30e415482510506 0x1f8c431803d014e 0x219c105886110b6 0x218430586051056) (w 0xf6012882b1022 0x315431f8a9b08d5 0x14ac21a8ed911da 0x33a1fec0a70b0e))) (q (q (w 0x306c2f28c2b0056 0xfc4238847b0ef2 0x161c295862288c3 0x1184235460b807a) (w 0x26c21a846188de 0x2044053803d10c2 0x189c3ec4623804a 0x11ac5f5860c8d53)) (q (w 0x16944d2c0a7086a 0x9440888690c46 0x315478388428c47 0x244432e83690596) (w 0x14ac415886b13b6 0x2c54722886f0be2 0x16bc2d285870a56 0x94311803d0c16)))))) (q (q (q (q (q (w 0xa242aa86d48c17 0x315439682f303da 0x330c2fa886f095a 0x11b423984770c66) (w 0x8142ef85e507e2 0xa4c15282a90406 0x189430e82510c4e 0x1f8c4318461085e)) (q (w 0x20ac42e881110b6 0xb2c4e0865c840b 0x94418c865c88c3 0xe3c1c6867502da) (w 0x1184421862f0db6 0x2044053863310d6 0x6cc09083808633 0x155440a838f02da))) (q (q (w 0x197416282cb1086 0x21ac18c886f0cee 0x218c10285a50b5e 0x29c41588610fc6) (w 0x26c305886d1022 0xf6311803d004a 0x83411c87510bdd 0x331c2e6843908ee)) (q (w 0xfdc6df8aa91646 0xff407142058b4e 0x26c102885f1866 0x1a9c430885b0fc6) (w 0x94408803d014e 0x8e60538810840b 0x1c4408881770365 0x83410382c30662)))) (q (q (q (w 0x23e415482890406 0x1e5a103c2591696 0x81c4218c3519d2 0x21a442d87e31816) (w 0x83640888670ece 0x24cc6a2893d1ae5 0xd8c2958a851866 0xb0c106885e8587)) (q (w 0xd8c102886b0472 0x219c01e88610136 0x816012876710d2 0x2692106c4930e49) (w 0x81a161c8110b4e 0x19ac4218675145a 0x302c26d848f1402 0x13fc1fb885b0fc6))) (q (q (w 0x2184161886b0472 0x814436803d0ece 0x94433881110d2 0x26fc4798842840b) (w 0x315454d86270526 0x11ac23d877904c6 0x81442f8d35086a 0x8e4408885d10ca)) (q (w 0x21a443082c310d6 0x26c012803d10ce 0x3d3c1478c54840b 0x18d4319897f0a62) (w 0x36fc217861d0c6e 0xd8c103c85d10ca 0x8e6012803d1022 0x26041268c6d1e15))))) (q (q (q (q (w 0x24440b48c1d01c6 0x217c29581311866 0x219404d83630472 0x814433803d10ba) (w 0xa3211cc5b3004a 0x181c376877b00aa 0x124c30e872f0c6e 0x11cc23b81110246)) (q (w 0x137c26d842f08e2 0x21946df846d1646 0x204442d87e310c6 0x204427f80a707ee) (w 0x21b42d9886b10ce 0xa3e33b8a3e84c7 0x26bc30f886f0c4e 0x9b452e88428587))) (q (q (w 0xb141af8355027a 0xaa410183330662 0x4c405382c304a2 0x8e4436826310be) (w 0x2184432886b0b66 0x941028811007a 0xcac33286be8473 0x174c2e682030bce)) (q (w 0xfdc1b182070b4a 0x30cc49e80e2840f 0xd8c103885f0a56 0xf401288110136) (w 0x315416d88ba840f 0x11c4088881d0c0e 0x219c1fb8aa909be 0x29c436886109fe)))) (q (q (q (w 0x219c1028239040e 0x98e0128811007a 0x1cd431386810d9d 0x10bc21880db0c42) (w 0x155451588150a92 0x9440d988eb10de 0x80c42182a902fe 0x218c6a2833105ca)) (q (w 0xc6642f81310ca6 0x210a1fece371021 0xd7c62a83fd0c02 0x217c69a88110632) (w 0x81c43680a704c6 0xf440888610472 0x816102802510ce 0x43a103c25914b9))) (q (q (w 0x5946bd89811eaa 0x4c461983ef1db2 0x14e41b18ba30a56 0x2174432809b0b0e) (w 0x8e601e8205004a 0x8e42c380e31865 0x3a7a071c03d0136 0x8fc12a42398222)) (q (w 0x29c09182a9054e 0xfc426f84db0936 0x179c2ef85dd0406 0x16d4359867b0d6a) (w 0x21a442d886310d6 0x179c19185de84ab 0x1acc33a86b50cda 0x19d403b4263866a))))))) (q (q (q (q (q (q (w 0x2cc5cb43198d66 0x1de410388431af6 0x2194641847108f6 0xb1440880a710c2) (w 0x4c4102809b1a8a 0x2a6a059c025007a 0x315464183fd8c7e 0x29c059835f06aa)) (q (w 0x2044434803d0b0e 0x33b426f40b3804a 0x29dc2ee83f10842 0x19dc35785e71686) (w 0x217c42e886b0b6a 0x28c46e58cf888c3 0xaa412c884305ca 0x204442e8c5d0406))) (q (q (w 0x1b3454d858c84b3 0x124e5a58cb30c4e 0x210c1728981101d 0x118412c85a50926) (w 0x217404d87b9014e 0x218427f8205007a 0x38c408886d10be 0x9443480b310de)) (q (w 0x184c12d8e428137 0x13fc21a855516be 0xcd412a82630b4a 0x218c42f84ff0136) (w 0x81401e88610fc6 0x21bc40880e310da 0x26e01288690166 0x19dc36786090551)))) (q (q (q (w 0x210a12ac86d10d6 0x80c12a82e5040e 0x4c46a28331058a 0xfc427a8ba6840f) (w 0x21ac2378a05140e 0x3a24421425590da 0x81c19a82551432 0x4c405384350aaa)) (q (w 0x38c01e88610136 0x21a4059886f1022 0x10ec2a6409b804a 0x276431040b382fa) (w 0x238429486390dbe 0x123c33b84f310de 0x16942ed86610cba 0x80c15482510586))) (q (q (w 0x21946a28331058a 0x21ac436813110ba 0x96647b8842840f 0x142436784311671) (w 0x281433b8255102a 0xa04628886f0aaa 0xcd41af835518aa 0x161c09880a7040e)) (q (w 0x218442d886310d6 0x21b4102803d1022 0x9404d860501c6 0x315431d8da4840f) (w 0x30fa12ac5af1cb6 0x9441c4425b8b5e 0xb140bf825b04c7 0x315477e8cbd1086))))) (q (q (q (q (w 0x4c469a89ff04aa 0xf410385af0b0e 0x9404d80e3040a 0xf670f87bc804b) (w 0x340204dc3bf0049 0x151433040e38416 0x81e70f87ba840b 0x342212ac5551431)) (q (w 0x96e21a846b1c3e 0x92161c0a71dea 0x704161443b8786 0x9400f843b036e) (w 0xb0c70c8f208587 0x1e22161c01f004a 0x96a230c8531bd6 0xf0c0e08461014e))) (q (q (w 0x96e012801f1c32 0x24e431f8d9f1a95 0x3a3a230c6c5077e 0x7042304493904e) (w 0x9412d84618786 0x163609e8b3489ff 0x36422e9c8f710b1 0xd941df4609827a)) (q (w 0x188e1b783be8c17 0x1824340c36b077d 0x124c32646cd9a42 0x261c3a8c59108e2) (w 0x182c0db86230d9a 0x7c012843b014e 0x96e12d84ff0586 0x1f1a161c4f509e5)))) (q (q (q (w 0x212c1e181b702a6 0x118412d801f004a 0x2bdc4564153804a 0x10ec0db87c702a6) (w 0x54e012825b114e 0x96e10080111e15 0x10ee09887551a89 0x3422230c35b077d)) (q (w 0x13fe0538591163e 0x303472787371215 0x36940e085bf1aae 0xd941b586330786) (w 0x7041e146cd984e 0x2a3c2b484fe8eab 0x13fe1b2836b1016 0x23dc3de849f10b1))) (q (q (w 0x13fc31b864d08e2 0xf0c0db8d21014e 0x26c366801f0eaa 0x22a224fc02502a6) (w 0x1ac4217867716c2 0x25f423885e708d6 0x29c31b864d0c96 0x22b445188ab1b4e)) (q (w 0x7c0a986cd093e 0xd941b5836f066a 0x25f204dc0250136 0x18dc5cc8d631776) (w 0xd946908ee504da 0x38641df836f06d6 0x2fc468c8d8e893f 0x127c0a944ff9aae)))))) (q (q (q (q (q (w 0x76a04dc09b004a 0xcb41958ac30252 0x94230809a82a7 0xe3c4a08184804b) (w 0x127e4878a6c8137 0x140628081191df5 0x16360088d570b19 0x3b941e18b970391)) (q (w 0x16247878299004a 0xefc6e7835906a6 0x1e5e0ca83c28d9b 0x3d544c2863f1351) (w 0x209c4de8d36904f 0x144c42b48bb8b12 0x209e2c4882691d7 0x209c3d485131a6d))) (q (q (w 0xd4c1ae83591176 0x162414c8025066a 0x144c3b546cd8d9a 0x163c2c8847b0f1a) (w 0x1b3636683be904f 0x153c5c68c8310d1 0xff662a83fd0b22 0x144c45dc14d0b25)) (q (w 0x1e741b0824b10da 0x23e62c48299004a 0x1b74436854f1789 0x23e41fe830f06ae) (w 0x9436680a70f3a 0x9621fec5890532 0x9660d7816d1752 0x23dc15488e91085)))) (q (q (q (w 0x4440b683310406 0x29c1fe81b1035e 0xd5c5a843fd8d9a 0x23a63c28db48d9b) (w 0x23e65dd829316c1 0x163c23d89851e31 0x144c469490b8b26 0x2614413490f8f66)) (q (w 0x94485890f0aaa 0x242e1ae85890532 0x24e62c489870b1d 0x1b52475c8eb0f35) (w 0x16f425a82531672 0xe1c20983cd086a 0x16445788f2d1d9a 0x243c475817f0742))) (q (q (w 0x261c14c802518f2 0xd7448589390b12 0x242e76987b284a7 0x341a49cced30f21) (w 0x25fe2c9858f0aaa 0x243c4d2c555104d 0x94c1df497f92fe 0x300c69f8f2684a7)) (q (w 0x3a3c14982951e7a 0x193c690864d1dca 0x2614639859108e2 0x162414c802512fe) (w 0xefc1ae835304a6 0x26a66f4877e84a7 0x1f52129c9c304a5 0x29c12c49c19e3e))))) (q (q (q (q (w 0x39d212cc3fd04a6 0x21ba4ecc3fd04a6 0x29c3a849db8aaa 0x94c12c8c5513b6) (w 0x43212cc9d907fa 0x1d460cf81a50996 0x21b44ecc5fd14a1 0x1e7473484f50a26)) (q (w 0xa6401283fd04a6 0x353a129c2590b12 0xbc4f5425983f6 0x28b61d9825287fb) (w 0x15ea52ec17f10b1 0x211437b4af188aa 0x4d40f046f78fbe 0x11ec3c54b158266))) (q (q (w 0x234c6ec87d29673 0xcd45024b4b90ae 0x2e8e13b8624972f 0x2e9e09e800713c9) (w 0x3410080071ab5 0x302e18582f09807 0x31625d3c359174d 0xb62606c1f50bea)) (q (w 0x347c67042d98252 0x2540ad4c1d94b2 0x30ce0c0879482b7 0x142547c7cb151d) (w 0x215a61cc1691be2 0x109c0294c519b42 0x34fa063c0c7019a 0xa405f4c6d849a)))) (q (q (q (w 0x275618989d4817f 0x32ba639c1831e71 0x17e424f4caf87ce 0x32ce4938258893f) (w 0x350265ec3571a61 0x7ec7864cc781d6 0x25f6690897c99c3 0x20625cdc3e71735)) (q (w 0x16ec318481987ca 0xb1e0eb82c68c63 0x32da39cc1fd0e71 0x7f47144cb783fa) (w 0x34264938ea899db 0x2e6a52fcd2114bd 0xf7440c4b9b8846 0x2ebe6908bae9033))) (q (q (w 0x11aa684c1f91a11 0xa4c6c74d1988f6 0x1b7456b8cf29a3f 0x34c61a983c099e7) (w 0x2e9e4948ba7077d 0x212269fc3d70cd5 0x112c3d748499992 0x25604a8b1e9a83)) (q (w 0x21626a7c78b0fa2 0x31726adc7b310f6 0x1c006801103b6 0x1eb26b9cd570402) (w 0x16c26bdc8990a0e 0x25126c8c5c507da 0xb8c0ef4d9f842e 0x60008ad49b4b))))))))) (q (q (q (q (q (q (q (q (w 0x2b56112896b15f1 0x142322c64512f9 0x25c3c54db59c5e 0x37a663c87c69bb3) (w 0x2c526f5c1f71c71 0x19fc1684df199be 0x1ef404a87769c53 0x38be0468ce6812b)) (q (w 0x542654cca90559 0x25c3c64e398222 0x39161718d769c87 0x35da724c21719bd) (w 0x2a43834d7785ce 0xabc14880c68e0f 0x1f941a787949c97 0xb944f189ea9cb7))) (q (q (w 0x7846a48f0893c7 0x3cc5754e699bc6 0xb8c0ee4e758666 0x3962743c391071e) (w 0xd3c3d74e598262 0x3ec0da81609d13 0x3ad6250866e9d53 0x67a766c34f0d65)) (q (w 0x2b14434419f836a 0x3bd604683149daf 0xee41c2811111c9 0xe541694ef7835a) (w 0x3bf6313861085a7 0xaec4c5833502b5 0x3c0e05482ae82b7 0xef24aac95507dd)))) (q (q (q (w 0x2cec39686ad17ae 0x2f2c50385910886 0x110e28785090aaa 0xe1a783c44f087d) (w 0x85c156425d84ba 0x3c3631b8bf69e17 0x5925d9cbb31d0d 0x3cc5344e87836a)) (q (w 0x1074210816694d3 0x17fc026842c883b 0x108624b8e4c809b 0x4ea726c1cf1b51) (w 0x1c44794f21889e 0x34b60778d2c9e4f 0x15ea797c5a717d9 0x126c1064f3593ea))) (q (q (w 0x126e1628cd6841b 0x1ef266bc39b1c05 0x1a4475a4e038756 0x3ce625286729d6b) (w 0xd8c21d4f4185ce 0x17042e186488877 0x3d3e20f84088c93 0x1b827a8c5f11685)) (q (w 0x132433846e19472 0x4c6084671897a 0x43a7aac3d907ae 0x3d5e0b18169061a) (w 0x2c027aec6330275 0x266c4154b0187a2 0x3d865df88cc9ebf 0x21a47b1c175177d))))) (q (q (q (q (w 0x19327b2c8430f7e 0x289c3b64f679a16 0x3dae0bf85489ed3 0x21b43ce8bb910c1) (w 0x3dbe63b8af09edb 0x209c7b8cad3114d 0x3dd608b81509ee7 0x2c1a7bbc11711b5)) (q (w 0x16fc68b4f798312 0xf8c1f2857a9a2f 0x3df62478a069ef7 0x3de2749ce9310c1) (w 0x3dfe1cd854f02fe 0x3e0605582e703b9 0x26d42d7845b1e69 0x3e0e2318a189e6b))) (q (q (w 0x3e1e53f8f8591ee 0x3dfc2c288610a9e 0x2b4622a8ad09eff 0x2bc650a8af315e1) (w 0xefa7c4cbbf114d 0x2b442bd89f51a1a 0x3436516801f1e1a 0x5fc51389850f01)) (q (w 0x3e1c2c28f7f0afe 0x3ac6714f7f8a9e 0x2e1c5fd4f87800a 0x116c22a81bb0ca2) (w 0x2ca4520445d88ba 0x2906238847308ee 0x174a594c5910b1e 0x153c1bd85911f06)))) (q (q (q (w 0x2fee7bf8585115a 0x2b1c3608f871211 0x242625e84c90cde 0x5d61d081751ef1) (w 0x1ffa7bcc4a505d5 0xd8c6a247ff81d6 0x1af42ea866a9eff 0x19b41b38f789f07)) (q (w 0x2b1e56386c10cd6 0x2a2a5d7c8d7175d 0x118c47b4b6d96da 0x3dc47bcc54b0b22) (w 0x3e2e2c2854f02fe 0x17044bb84ed0bb9 0xd045884f8d8b7e 0x3e3e31987369623))) (q (q (w 0x16bc22d8b590af9 0xbf458849b5936a 0x364141818f0772 0x6b41c283870776) (w 0x194c2a787c70732 0x3e3c5b342fd9142 0x21840bf82fd1623 0x2fec2c288a31156)) (q (w 0xf8c41042fd9f16 0x153c0bf8f789043 0x18cc20c864c9147 0x345c7c783ee9ef3) (w 0x3e4e2bc8f918aee 0x307a17ec8a305f9 0x2d6460f48a3897a 0x17ec5b34f958ece)))))) (q (q (q (q (q (w 0x13bc3ff89149f2f 0x228c7c184f28fff 0xdec49e87ff0d16 0x16143458f950b0a) (w 0x1a2c35e8ddb1f2e 0xbf47338bfb05fa 0x2b442be42fd97f6 0x24567c382ea9147)) (q (w 0x2fec7878f791f15 0x3dca733c5851042 0x153c1e181bb036e 0x3dce17e8e670b0a) (w 0x3ac55786d70cdd 0x178c01a81370456 0x942f983ff09e6 0x3e447b94f838b0a))) (q (q (w 0x3dce5fd8e670af2 0xfbc25e87ff09e5 0x1d9c22d85f70baa 0xd9c6ab881b1526) (w 0x376c35e89f9158e 0xbf47b9868b127a 0x3dc217ecbfb06f6 0x2ed41de45d596ee)) (q (w 0x2d9c54085d48fff 0x165427189771cce 0xbf62a78bfb05fa 0x2d9a2eac4c3183d) (w 0x16142bd481b9252 0x220a563c3df07c2 0x2b1c36b861d177e 0xf5c1ea866b02fe)))) (q (q (q (w 0xbf62a782fd07b2 0x2dde4348a230f7d 0x20fc5fdc1731635 0x2682733c7b10fa6) (w 0x16142bf4f73814e 0x130c50a853c9f17 0x99409e4f919ef6 0x3b0c1c88f9585be)) (q (w 0x10d454c4f97832a 0x214c3bb884b1f33 0x193c2fa8f971f37 0x2c927cecf6f0c92) (w 0x5e45df4b2596f2 0x142428784730e6a 0x3e7e54a8591159e 0x2bc47d0cad10a4d))) (q (q (w 0x153c2688f9f10ae 0x2164426884f0ca6 0xbf442985851096 0x123c0888dd69f47) (w 0x10d404b8acf02a2 0x3e7a6ebc8a70f02 0x3b243c4878d0f06 0x1a0c73e8bbe9d93)) (q (w 0x1acc15e82bf0242 0x375c4d6815109ea 0x229c3c08833126a 0x22ac45088750fe2) (w 0xaf62688e931d92 0xafe1c88f95071d 0x1614329854f0579 0x277c1388c08857b))))) (q (q (q (q (w 0x4cc0988d491cd2 0x894643833314f2 0x3adc4564c0985ca 0x16142a78c09057a) (w 0x16147b78a151f46 0x30261138bde857b 0x60c0c081dd166d 0x3024592cb251baf)) (q (w 0xaf67c58fa3057a 0x4840be82ff1d19 0x2b3c61b81af01be 0x22ac41980a7135a) (w 0x21d43f888a710c2 0x123c53e4e699142 0x10d45678a7d88de 0x3a3628487349cfb))) (q (q (w 0x1ff445888cb0886 0x4440d781791cfa 0x365427a841308e6 0x13442c78591186e) (w 0x7c73480a70ca6 0x110e2a782bd0b0a 0x161422180251ed9 0x11cc39a4443857a)) (q (w 0x30dc25780db0a1e 0x234c567858f0b22 0x110c45e88cd115a 0x1614329854f09a2) (w 0x27aa15ec2bd003e 0x772221c229026a 0x23cc2c080710302 0xaf4734c4430a1f)))) (q (q (q (w 0x3e4215ecfa31f16 0x130c295857b08aa 0x161415e8af195e2 0x3a4e56788a6857b) (w 0x1614764cad10af5 0xaf47b6c76713ea 0x3e461d28bcc857b 0xf0a7cac4550c99)) (q (w 0x27d43b389851f3a 0xbf42c28ad10af6 0x1694314860c9f3b 0x15ec25689f50e6a) (w 0x2efc40a80df15a2 0x13442c2884b140e 0x10d442686530a9e 0x215c17e885910a6))) (q (q (w 0xb7c304473585fa 0x16044c44f9f9a86 0x3e7c1e183bf032a 0x30342c280251f1a) (w 0xaf47ce87351eda 0x161457847359f16 0x1e947ba878095e3 0x39f43c44f6d9066)) (q (w 0x30dc27a847b0222 0x29c7b6858f0b22 0x33442a7801f1f3f 0x27d42c2857b08ba) (w 0x1cd47ce8af10ece 0x1cd453282bd1f16 0x6040f042bd857a 0x1cd627789ea88bb))))))) (q (q (q (q (q (q (w 0x1792578c21b1d79 0xe32668c403044e 0x60647d818103ba 0x60222ec18308b9) (w 0x31cc00641818306 0x3af608b8c3698e7 0x7727cec36b142d 0x8d42e74fa384e2)) (q (w 0x1c0c57783bd0b5a 0x2cec49b872f0d5a 0x11cc1d485090bd2 0x37bc51d858f1796) (w 0x3cd442588510b22 0x194c2a788430b0a 0x21343ef82bd0c0a 0xbf442c8857108a))) (q (q (w 0x19bc1ce89148b5b 0x12f426484c31a1a 0x15ec7bd8f351096 0xbf42d68ad10b0a) (w 0x241c3cd439d857a 0x116c22789468b5b 0x2a47b7864e922b 0xabc10c81db17fa)) (q (w 0xba4786813d055a 0x13246f2866f05be 0x24542bd8d17097a 0xaf413985851e6a) (w 0xd044f44947873a 0xc746d8831a93d3 0x1e645e0858e9677 0x2cee5da8b3b1066)))) (q (q (q (w 0x219c4158f5f1395 0x19bc1628b3b9676 0x2b442bd84bd0992 0x251c2a7801f004a) (w 0x251e15e85851e6a 0xe447b786170c99 0x27d41e181950376 0x3e2c4a38ad10af6)) (q (w 0x65615e8585073a 0x251e1f583ed0af5 0x2f0625e84c91bc9 0x16140ca8bfd9d92) (w 0x2ca44254195873a 0xe76426884510b2 0x3e5c6ab8b371e85 0x293433789f905d2))) (q (q (w 0x12f426584c913ea 0x9cc48a857b0a4e 0x27e46c44b29928e 0x343625e84c9149a) (w 0x3b226c4c2df11b9 0x2ca40128fa11a1a 0x16141ce89471f16 0xbf415e81950d4e)) (q (w 0x24221cec54f0ca6 0x3dec0ca857b0a4e 0x16144a382bd1e6a 0x294a484cad1073a) (w 0x293477147978f2e 0x15ec25e84c913ea 0x251c3cb8baf15a2 0x6547c5839d1212))))) (q (q (q (q (w 0x2daa1cec2bd0b0a 0x2764624857b8c6e 0xbf4425854f09ae 0x251c15e81951f42) (w 0x16145fe8585073a 0x25c3bb4195873a 0x163c2398e8c857b 0x20545df80df0b22)) (q (w 0x153c2688857159e 0x37e429884b109a 0xe7642987671469 0x175634585d514f5) (w 0x15e45b3852715d9 0x37c345839d0baa 0x213c0ca86530a9e 0x214a06fc2fd0b0a))) (q (q (w 0x161401ec84b007a 0x1324393439d85fa 0x17560ca8ad10afa 0x205606f87978b0a) (w 0x2052484c3030dfd 0x37c42781951622 0x213c7bc40df85fa 0x246a40ac1951042)) (q (w 0x232a48dcb670a4e 0xe7a4a3c7d31446 0x3cb42098509023a 0xe7e2c8858f035a) (w 0xa7c01180591889 0x39f45f68bbf074e 0x44406d83b911fa 0xd0456789ad063a)))) (q (q (q (w 0x1c4c78f82c0853f 0x1dc45982330dfa 0xef41dc83a70746 0x1ff445888a71786) (w 0x169416282df053e 0x13244fa8eb50986 0x153c6ca8ad10afa 0x11dc746429f8682)) (q (w 0x16442c7817908e6 0x1f3c3e38acf073e 0x153c268829f0f92 0x2ddc2a789470ca6) (w 0x37c0ca854f05fa 0x337c47d429f8b0a 0x20ec1038832873f 0x16142ea8585053e))) (q (q (w 0x33442f98d6e840f 0x3e7a14fcb25044e 0xa7c00f80250eb2 0xe9e2c88e928747) (w 0x121c23884f3091e 0x1c2ff864f1306 0x1d9c6e2854f18d6 0x2d9c1d18b250802)) (q (w 0x81c0ca85751252 0x1eb22eac54f01be 0x126c59d46fd9d7a 0x1d9c37e849b959e) (w 0x1bf424d883a8dfb 0x1d9c2ea801f004a 0x2d9c2ba854f0746 0x65410380df1252)))))) (q (q (q (q (q (w 0x81c4948b671f1e 0x199c04d4207832a 0x3c5400f43a3894a 0x11c406083f10562) (w 0x17d4121864f0bc6 0x15f475a82df027a 0x262449481c915a2 0x81c2c283c3077e)) (q (w 0x255224dc19501be 0x1d9c5ac857d08aa 0x20840ca89290936 0x313c48c44558b0a) (w 0x81c22a8025077e 0x11562c2819501be 0x11c42c2854f074d 0x312c24785ff0c9e))) (q (q (w 0x31ac4c184f31b8a 0xa7c20084870ece 0x24a422a8b67164a 0x3e0a14fc19501be) (w 0x2d7476186691306 0x123c23883a68937 0x1b5c2ff866b0c9e 0x1d9c1df873706ee)) (q (w 0xf0c761849b05be 0x2d9c2c2854f053e 0x37c103892908aa 0x81c22a8e19032a) (w 0xa7e4948f78840f 0x15f4227845b0c39 0x1e5c10343a796b2 0x371430b8b9c88ab)))) (q (q (q (w 0x81c7c984548937 0x130c6864207832a 0x11562c2868b183e 0x944fc8c4f1dc9) (w 0x3c3c22a852b1db2 0x81c34580df0b0a 0x6541038927032a 0x15e4494891a88ab)) (q (w 0x654103868b08aa 0x1ef45118852840f 0x2d7458489c688ab 0x31ac62444c38912) (w 0x36843af81310c0e 0x1ddc24484c30ece 0x212c42988571532 0x15d45b38853086a))) (q (q (w 0xbf42a7884f073a 0x16021cec207032a 0x161445144c39e4e 0x1756103839d1782) (w 0x35a413d802513bd 0x143c47984c3190e 0xe7417285d50aea 0x20541cec207032a)) (q (w 0x6522eac2fd0b0a 0x213c2ea8b671f1e 0x17561ce819505fa 0x2c544f5821d13c5) (w 0x188477c82771dca 0x15f422d844f122a 0x2f0478783a7136a 0x16140ca82070c02))))) (q (q (q (q (w 0x87424d8378874f 0x4d46b489eb0e16 0x15e468b850f11e6 0x6541ce85d5074e) (w 0x23ac2c7439d840e 0x153c2c2884b08c2 0x113e103839d05fa 0x1d9c2ed853d09e5)) (q (w 0x4cc7a08b9f06b6 0x208404d83a31c8a 0xe8e5e082e5183e 0x16141d18ec30785) (w 0x113c1728195073a 0x4d45d343a3840e 0x3b0c734850f1a62 0xe8c3008273074e))) (q (q (w 0xe7422782e5071a 0x78209ac207032a 0x129461a84430986 0xcb21cec68b1bca) (w 0x1804692893d09ce 0xb946f2839d0ece 0x2a4a1cec68b186a 0xe7406f43a388b6)) (q (w 0x37e0ca8207026a 0xc7435981110585 0x1f741e989b7026b 0x2400780131402) (w 0x19ac33a8673058a 0x65644583d907ae 0x54103c335078d 0xb0e21a8a99026a)))) (q (q (q (w 0x15f4161861d1105 0x222c0ca858510ee 0xb1433a86d70d16 0x2804339866b0fba) (w 0xf541ef8847158e 0xf4c1f0800f0026 0x37c1ec800907ae 0x4cc0ee40df85fa)) (q (w 0x3052099c333190e 0x18fc6c141959c56 0xb0e650871d0be2 0x31d46ac8c710659) (w 0x85c633833085fb 0x161444d439d85fa 0x110e157801e874f 0xfbc227c3d91a7d))) (q (q (w 0x24ac0a5868b0c7a 0xf642df89908937 0x15e634689f889cf 0xf0a2eac3f709c1) (w 0xc411846fd837e 0x1d7e1188d288e27 0x1e5e23f86470275 0x20561b683671895)) (q (w 0x246e6908915877e 0x251e1568e31055d 0x328432585b30f2d 0x377444c49558c9a) (w 0x236c6d649b5886a 0x358c31249c7835a 0x99414b4a3584e6 0x2b4630b8c66958f)))))))) (q (q (q (q (q (q (q (w 0x2bb628585110e5d 0x2c261ab8cdb0d81 0x1b0c36085fb0ee1 0x11cc2a985908ee3) (w 0x297c31e85269623 0x17f41b089d90c96 0x2c09c4b2983ea 0x2ce44544b3b8006)) (q (w 0x8c11b8c129673 0xa9c15280d700be 0x8e17d81b1035e 0x87c2fa835f049d) (w 0x93e34b8a7a846f 0x234217dc56919f9 0x8c1dd4b778dbe 0x3540d64023877a))) (q (q (w 0x311a06ac113028e 0x2e7e1e2836b06ca 0x34ba5d3c08d0365 0x55c0684bc18016) (w 0x311a0abc0850342 0x9cc1574bfd86aa 0x307e046801f1827 0x131c18481550219)) (q (w 0xe3c03381a7034a 0x5560c1800b0722 0x70c0c1ca1d0b45 0x30d61918df8898f) (w 0x179263ac3610659 0x94c4304cdb844a 0x33f61aa832c84a7 0x324c51acb791469)))) (q (q (q (w 0x6060c08b7a9a1b 0x2dee04680a71d31 0x318268bc5fd0c9d 0x23b2697c3f10bba) (w 0x2d4c36e4d318a62 0x340038d3296a7 0x306660c82ae9a67 0x3bfa69fcc711731)) (q (w 0x2ed47af4d638be2 0x35be630846c976b 0x29da6c1c8f51105 0x36562f88a779dfe) (w 0x138249cc9390f89 0x23d420c4da1892e 0x113409d4db18c66 0xd8464f444d8c3a))) (q (q (w 0x101c01988e69b8b 0x168a6eec5db0836 0x344025815f17a2 0x157c0ba415f8106) (w 0x38c62d78d0c82eb 0x112a722caa30d85 0x2d6c4ee48dd91ba 0x3cda5adc6c10b2a)) (q (w 0x394a6bac2e51aea 0x13642374e698406 0x26d42354e7d8366 0x15340598eee936b) (w 0xfe41f9855d0ab2 0x3a3621a87b7159e 0x74439f8723092e 0x16dc32d47238eca))))) (q (q (q (q (w 0x7643094e938b7a 0xf2c7464e9983aa 0x3a6424b87b71d26 0x2b8c3c84e8d886a) (w 0x2b8e0e381c50eda 0x15340d9846709c1 0x45428a83809d27 0x157c0b981ad140a)) (q (w 0x3b8e2eb82ac9d93 0x3bbe0558041019d 0x117c0258bd1098d 0x263a77cc0cd019e) (w 0x28742638cef0336 0xbc0644cef810a 0xbc0b14f0f82c6 0x10406880cf032e))) (q (q (w 0xbc24080ce832f 0x5a408280fb027e 0x1240da837102d6 0x3cd60888b309e4f) (w 0x12042d1819d01a1 0x24bc79a8163020a 0x6d410988311e4e 0x33d4024889510e6)) (q (w 0x166c0ab8a1c9e4f 0x22544398f270b2a 0x16547324157836a 0x21cc44a8a1d010a) (w 0x3c9e04681ae9ccb 0x37ec0208f358192 0x28740428e6502da 0x21cc10981b50b36)))) (q (q (q (w 0x6d47194e65912a 0x6642cb8f0e9c67 0x37ec0208e330336 0x33bc3f74199836a) (w 0x165c02580d10106 0x225443981b517a2 0x168c082848099df 0x39940cc8cef0346)) (q (w 0x21cc44a8213036a 0x28740428f3499df 0x55c0b681990b36 0x22544398cef0092) (w 0x55e2c38213036a 0x666042848301a1 0x1e8a241c1570f45 0xcd419f86c30a6e))) (q (q (w 0x38ce019840699df 0x92732c367077d 0x3a6c18f4f0f838a 0x2b9c07884a69e6b) (w 0x3cde16f838f0ce6 0x1c4e15787130559 0xef43e2833f0905 0xa9a241c83112ca)) (q (w 0xd9470b49659cc2 0x36de6db877e86cb 0x10d45f686590a99 0x385e51286da8cb3) (w 0x193a7afc273135d 0x18427b7c5e71bea 0x15b46564f79886a 0x8fc5a04cad9246)))))) (q (q (q (q (q (w 0x178420d8e329683 0x17d410d8e710562 0x38ce21a8efc8bc3 0x9442c38cad0dbe) (w 0x226444a8873189a 0x395a656c2131ebe 0x3134128860f0c4e 0x21cc65688970b4e)) (q (w 0x3d7c44c889b112a 0x21cc7234cad8426 0x2ada723c89d0be2 0x227443986bb1716) (w 0x2adc5a18316956f 0x17c465688731c8e 0x24bc3584ab7913a 0xcd43584b438d4e))) (q (q (w 0x21cc7b78b43077e 0x2ade6568ab71a76 0x9cc132899518b1 0xf140608d7e932b) (w 0x364c633864f18b2 0x1c4c4a382af03ea 0x35fc58589949aff 0x179c5a149958426)) (q (w 0x9cc1328c591617 0x359462c4d7f8426 0x35fc389894703ea 0x32b44ca821310e6) (w 0x11c47754995956e 0x33a4327808d0c4a 0x364e3898947055e 0x18ac1668bab03d9)))) (q (q (q (w 0x183c32e80270412 0x1fbc2e682f30b9e 0x33a42d38e5d0bce 0x9cc132889918b2) (w 0x1fb44498d9304a2 0x84c44d883110e2 0x2adc44b8cad113e 0x2452013c995113a)) (q (w 0xfd4397491584ca 0x82431586290dde 0x179c2e685cf0c1e 0x99444c8c590b4e) (w 0x84c6c9825104e6 0x20c443887ed1126 0x227433e867f112e 0x2adc013889f0cee))) (q (q (w 0x3132013c89b195a 0x9c2da827310e6 0x3e3c20c40278426 0x18cc44a88730c9a) (w 0x3b42315c5b50c1f 0x333c537467f92b6 0x19fc01289958f46 0x20c43ec889d1a76)) (q (w 0x18ac2d98027102e 0x227469d865c8cff 0xe34512871d058a 0x169444d86171a7e) (w 0x84c31585b50b66 0x1f1457489948fb3 0x265635388910ad2 0xd1435885e70c95))))) (q (q (q (q (w 0x26a255bc95b0f46 0x2eae1c789a982da 0x2adc44889950b21 0x2656238889f1a76) (w 0xc5c34d8f0f0a75 0xd9c65a83c11c8a 0x265444e85f11736 0x20c40fd87d90cfe)) (q (w 0x14ee31585b3004e 0x9b430b8aaf0fdd 0x16d42d9853b1732 0x2e9418b453b8426) (w 0x39e43bf467f8e3a 0x33343ecc1570e3b 0xd0401388170d66 0x34ec29d885f1062))) (q (q (w 0x1dfa4cac7c50c56 0x265255bc48b1316 0x205c55b889105f6 0x20c41a0889f004e) (w 0x18ac69d853b10be 0x18dc73887ee85f7 0x16d42d982fb0c9a 0x2ade5cc8212932b)) (q (w 0x16d455b86171941 0x26562d98995113a 0x328452f86171a7d 0x16d42d988730be2) (w 0x26540fd862b0426 0x205c418877f1e8a 0x2ade29d885f004e 0x34ec17d8b0b0c9d)))) (q (q (q (w 0xbee29d862b113a 0x122c187847d1121 0x17c43278a5f08e2 0x26540fd8ab705f6) (w 0xbee43985b30c56 0xcfc5768aef0771 0x15a43e281570f46 0x21c43f688930aca)) (q (w 0x3b742b1447d9062 0x37bc1dc81570f8a 0x274444e892f199e 0xadc15a847d113e) (w 0x205c43887ed1126 0x224444a88731656 0xece1d9854f0916 0x26b444f89d11139))) (q (q (w 0x2cac41883b30906 0x16442a7889510e6 0x11c424588910b26 0x246466743b3804e) (w 0x11f61df89271966 0x217c23e8555113d 0x22442c885930766 0xece23882130916)) (q (w 0x11c429dca7f1121 0x1ac415c85ec8acb 0x34ec1a289a1054a 0x189428b851904a2) (w 0xf6c44c874f0e76 0x12b421884350e5a 0x227c2b285891322 0x225443888731126))))))) (q (q (q (w 0x11b4207846b085e 0xae6238877f0132 0x22542428db11bd9 0x26423582b908fa) (w 0x225a15cc4710efe 0x9444d082a91392 0x10d444c86250f2e 0xf6e217877f0132)) (q (w 0xaec7508cc5007d 0xae4397885f0de2 0x164c2598445081e 0xfc41ed88910b22) (w 0x1dfc04c846b08da 0x21c444982130766 0xbec01388171062 0x3984152403f88e2))) (q (q (w 0xd9c6fb889c854b 0x2a7c3f783bf066a 0xece32782b98bce 0xea1edcd3b1685) (w 0xcfc08887a30082 0xb3448e831b0642 0xad43bf8c2901a6 0x27c0528099056e)) (q (w 0xbcc15185cf011a 0x82c4d08405045a 0x254c2f885fb0fde 0x179c1ed889d0bfa) (w 0x9c40b889b1062 0x9f90be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,1425454),(17,30225580753343826241011726),(18,15033811097),(19,1089988769783078998),(22,127008761127081),(30,1053965470590533690),(31,1089988771595075670),(38,4381525423837087609684343861354641),(59,16980541613),(74,837755302262030383),(77,102816283852946),(79,41875590787293676623418582401391706154),(80,3959660558),(87,11678122127),(88,117659959230615),(89,7181320203),(95,114910240563337),(99,50780788066544879878111366),(106,48382269923347),(111,16309264599),(112,534854176828936409132123234440),(113,4243233079294842822703),(127,8117409665079062012051),(153,532372856547274895651708911754),(154,532377692803698938757622718514),(157,129758144512204),(158,1026919683100868776),(165,1139547611231781084),(166,1900625),(168,180241),(169,7158165463548002771082),(170,990911227583766667),(171,7896026205001801146454),(173,100609676402705),(175,37887561937072620074647911202074861713),(183,15089828501748160110606),(186,133599051866141),(187,14351864159359312551942),(192,8966176072400452690054),(193,564568668108990981562980106393),(195,12483526811),(196,98410317701146),(202,8523220017002955939900),(203,534852967017569493424480067719),(204,923325895078453384),(207,5792971277609987088524),(232,80273610948643),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(246,14905419600110310195234),(247,873791246241448070),(248,873793445264703622),(249,873797843311214726),(256,107214464712872),(258,517967838250942491),(259,106113409359929),(262,19109680895795185690677187267669344262),(264,56630755123222),(265,117660227911766),(266,10847144912192706764806),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(283,1040432130579177617),(284,1425559),(290,126455515504777),(295,1139547610426310869),(297,1008911881928704047),(298,68725986902075),(300,139104865894573),(301,8412544060560386654376),(302,481918149437112331),(303,10994520702001000833034),(304,6510215197),(305,94012204007450),(316,837765199746654346),(317,1053937981860438154),(318,1053944578930204810),(319,1053944579064422538),(326,8670987639222433071242),(327,563016481593196641),(335,139103993135298),(336,9187519003380608991376),(338,7895855029176251047978),(348,76171255909309687304388694),(350,102264245534735),(351,8966144543353965183130),(353,9187568546823122878637),(355,2028404386284037923462673126735878),(356,788208004142424090),(360,11289668611578937106450),(361,757653760826863226768471777298),(362,282270278373146871828672757766),(364,828762948898070675),(366,102816485163155),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,1089973376486105234),(380,112434676557185976996888658),(381,1089995918756200534),(382,68915671624570731549229206),(383,68725651284021),(394,1237006),(395,136904701575352),(396,1139505821601431608),(403,1121523315237912727),(407,76473229105300411766177986),(424,2028399433919380983149711151349784),(434,7896075759992140144726),(448,34760307077106081101725702),(462,68915671624572380950904982),(463,73449401720560870023807110),(465,1139547611231658189),(467,133056007389270),(473,76171255823737995849465942),(483,106115221397649),(493,623994927707989598354050711638),(510,8965959893569615552647),(514,126458200129735),(515,117661167575174),(516,126457260597382),(524,9335115476167445512386),(526,7416487435122425118868),(528,517961787648368651),(541,616559429491433382307091914888),(542,8744797146709144993927),(543,13691871370),(545,11409670190),(549,5838684185),(550,129758144512209),(551,16376553667),(552,129207784546474),(554,1053944577855815738),(558,1022419930287661190),(560,12953510041),(576,8412728724089973784721),(577,64684246617316162340921392),(579,11745288327),(585,130304678666254),(586,14563647585),(589,9335174031209676832968),(591,1121523315976626345),(595,117661972979858),(596,133055135768722),(597,133055269986450),(600,112434676557185976996626482),(609,133603213631627),(611,564568668108990981562980049041),(618,53332488675354),(619,1121529912375042229),(627,124809670983889),(639,1058444880022667402),(640,6510272537),(647,8965991420967171367046),(653,2434136767347830231678982132613144),(654,15772483757),(659,9187505488733838868674),(664,9187505488733100589209),(668,1121523314298642585),(669,1008923972664475728),(685,14832771169),(688,68723839295538),(689,123314123386407213708361757),(700,1121529912375287977),(701,129204226891868),(703,138553499295900),(704,133603213631642),(705,138553297805468),(710,8966144558197707735208),(724,194620672491619),(725,194621209362531),(726,837753097467387918),(728,1099011914909532372),(729,16242229475),(730,16242262243),(745,138550948364302),(746,56630687973398),(752,1040455773099253929),(756,2454431560583041301546289728946210),(757,1053937981860438171),(759,1621361843598065704),(768,1094503914618151085),(769,1117020816129196200),(771,936849339149656214),(772,76171477315282263801692328),(773,12953493657),(775,139103993249878),(785,16711688345),(791,1139547061408858291),(792,37480722140563735033741346),(802,9298276034515498795176),(804,1876176),(812,517972784442589210),(824,1094498969097773234),(831,9298280542513239883956),(832,12953395353),(834,297140974714950986839901093940),(835,136904700600412),(836,564568668109027014758045581457),(847,1135043461982863540),(848,1117027414004367540),(849,1135041812513849524),(850,1135043461982617780),(852,136904701509741),(870,1139547609419407541),(880,9335174031759432679633),(881,14351864145614343323654),(882,563016481592983602),(883,14499438098204019736582),(884,14315123789751604543522),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(889,2269453),(890,1044962122311065775),(891,10220333918252827754502),(893,1103480874954039442),(894,15101075613),(895,2515266397298923014271456770277404),(896,14499591248083033849922),(897,3187043),(898,102816082608267),(899,129204361502859),(901,73450914538226897512505494),(905,1035927981598785704),(907,282280554095039643588122443794),(910,64682844556658727471996975),(912,9150404784419448447030),(913,70727547518295754155122775),(914,2028448957264014187361744988487686),(915,16980541675),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,1090001414502400173),(921,118477903405421912725274630),(922,8966086009753754329254),(923,1933513),(924,1121512869408030893),(927,80273610948709),(928,1035908187906162790),(933,1089951383434608754),(934,702641815480746012),(936,54407565547911714012545164),(938,12953264273),(939,1040455773099180175),(940,15503794321),(941,1116972981198831736),(942,122407429021691294629068866),(943,8486322025257118072966),(946,1053922586415644778),(947,15705358563),(948,7315660892),(952,75264044959201809361551544),(953,6241755206),(957,68915671624570731414888598),(970,684627416971264024),(971,1058474020705149137),(980,810742502202212376),(987,47834259341382),(988,1040432681274515591),(1003,16711811273),(1004,4340886312811741017688363560788015),(1006,819735405792378934),(1008,837749804301860922),(1010,864771402066083904),(1012,8523350641186648252554),(1013,58830785011792),(1015,963869287847886934),(1017,1008886590141939808),(1019,1117019165385359528),(1021,76171477274750968546296008),(1023,1116992773347090480),(1025,1135035756072149085),(1027,134156727574675),(1029,1135006073687965820),(1031,7158178974896976445586),(1034,9187505475537685831852),(1036,136904500322505),(1037,1139532215182966941),(1038,15772287149),(1039,563016481593065532),(1040,123160135016604),(1042,2150183021712667094620374800023562),(1043,1116976280136065116),(1060,9150548933144977547322),(1085,5838954521),(1105,123160135106716),(1113,1053941280395296874),(1117,15570051160),(1130,6980165699),(1131,1026942225639678146),(1132,9150621011629736509529),(1133,483350),(1134,102816283287577),(1135,1094503917638443206),(1136,8412692696941886718105),(1137,129205167079599),(1138,100615380738099),(1139,1058448728514674830),(1140,810742502202146832),(1141,9150422813660022513722),(1142,136903694557337),(1143,828762948495417479),(1144,9335147005213866090698),(1145,133603213631658),(1146,15839617219),(1147,483342),(1148,1094503917571096749),(1149,8965991420966902775942),(1150,544971292731129894),(1151,1135043461982617785),(1152,127558785491078),(1153,129204361732235),(1154,12550815758),(1155,3691192334),(1156,2515308499047396165929477815418908),(1157,1134990677303287855),(1158,68723839295544),(1159,9298275989428407902297),(1160,1121523864993988761),(1161,1121523865665077401),(1162,9187505475537820049579),(1163,139103993348298),(1164,9334921798841869369497),(1165,136902151102636),(1166,963850593868234838),(1167,1134987379708313724),(1168,2028448957264014187371642338213922),(1169,9335079445721964413122),(1170,127005875364010),(1171,16980582593),(1172,2072805),(1173,16980418780),(1174,96218878427275),(1175,9150548936445525671993),(1176,1040432131183337622),(1177,1121530462063755417),(1178,9150593972441799458873),(1179,14315123807345938333762),(1180,963856092365185052),(1181,58639802166859630468505734),(1182,1139547611231617208),(1183,16309330098),(1184,12550815883),(1185,67706745750898610778406958),(1186,129205167055014),(1187,1049465169229766826),(1188,1139547611231699122),(1189,1094504467595583658),(1190,1094503917571162290),(1191,1135044010932404326),(1192,1139547611231748312),(1193,1121524414682021974),(1194,1121529363961831649),(1195,127006881947814),(1196,127006881996969),(1197,123708011618457),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1089997560506671187),(1201,1134992872366907451),(1202,7895855029176251047974),(1203,1089976668779077696),(1204,9187451394952519974969),(1205,15503745190),(1206,783706608773414958),(1207,121508115734677),(1208,8634085096041432768608),(1209,116560246309013),(1210,123155772080155),(1211,16309330130),(1212,102816082436235),(1213,1121529912375025817),(1214,136355281420456),(1215,1135043455740936289),(1216,842274297670213779),(1217,1777865),(1218,12953297041),(1219,138553498763357),(1220,1116994424628682904),(1221,35737886384145),(1222,1135035761374363817),(1223,102816753819802),(1224,1026944424327389378),(1225,2028404384168011861222355525255174),(1227,544999333096259609),(1228,9150639008432972570679),(1229,1116998270905163831),(1230,9150639005139001606187),(1231,139104933011676),(1232,463901001343385614),(1233,544999333096251417),(1234,1116976280136294497),(1235,129207784136843),(1236,963855542072819759),(1237,129207784038539),(1238,66524816007216),(1239,139103993348266),(1240,15772262545),(1241,16980344949),(1242,1053968771003842574),(1243,1116999922856960055),(1244,1117027414004408500),(1245,139102986346675),(1246,1139477232688496696),(1247,59380809031727),(1248,138548935098415),(1249,12953510057),(1250,16980344941),(1251,12483526678),(1253,463901551636135983),(1254,109408387129442),(1255,1117027414004564148),(1257,102816283836459),(1258,83568722632727),(1259,7084252354570109820987),(1260,136903694672041),(1261,1135012665723953216),(1262,9187505493132019597506),(1263,1116998273120706712),(1264,101708516966438),(1265,73450729886136376067539078),(1266,8486326530506415587462),(1267,9298280542513307254996),(1268,73446708122085550532780070),(1269,1094477526070509718),(1270,1094477526070542490),(1271,9335110972568355045570),(1272,8486466091509342396455),(1273,119311374540934),(1274,133605831188693),(1275,1121530462063894697),(1276,136905573990569),(1277,8966176093294126874824),(1278,995408227322675336),(1279,1040432130579177622),(1280,1094498968359362743),(1281,562985691509047322),(1282,563016481593032760),(1283,68725986967626),(1284,30226244881179669325561862),(1285,309521583517061521460642988061),(1286,127007620407462),(1287,1099011915513651410),(1288,68723839270941),(1289,842236909710966871),(1290,16711999696),(1291,106115221397657),(1292,6174621755),(1293,247614305056154502556540813318),(1294,8412728726838417309849),(1295,1704041),(1296,936815248852656153),(1297,7181402141),(1298,134702725243050),(1299,213009),(1300,62871522074282909435568268),(1301,68725986902042),(1302,106115153797167),(1303,385050),(1304,1099011914909311159),(1305,100616656593031),(1306,1058470169796796555),(1307,1171478),(1308,1121530463540412625),(1309,4612231007314788229180),(1310,68725987016733),(1311,68727262249057),(1312,2535598340523962938990802953183298),(1313,63228831531095),(1314,8597223194669492920498),(1315,98410049232918),(1316,48384350666807),(1317,222108463186019),(1318,1121529911972421813),(1319,237590),(1320,1121523865061089449),(1321,129205167038618),(1322,5838921754),(1323,127008761110697),(1324,8486331036855090659496),(1325,6510280777),(1326,138550948364315),(1327,9298280537013198717100),(1328,56630755123282),(1329,14831853656),(1330,16711688375),(1331,30790016974873),(1332,116010826260627),(1333,1121523865060974759),(1334,1121523315976634537),(1335,544999332492271641),(1336,1040455771153162409),(1337,1121529913046130869),(1338,47832514355250),(1339,1044962122311319752),(1340,1094477526137757862),(1341,136905574113496),(1342,7969961796231353679886),(1343,8389402704),(1344,14563418204),(1345,1135033556780458077),(1346,1121529913046393045),(1347,1121529911972389045),(1348,8560329705972183711912),(1349,9298276039463033012434),(1350,6174687261),(1351,810742502202245148),(1352,5838954551),(1353,139104933011692),(1354,8389402712),(1355,5369315345),(1356,6510166033),(1357,1933393),(1358,73752592536779443454320793),(1360,900812295659192457),(1361,123709622329528),(1362,9298276040561604960416),(1363,66524144877593),(1364,56630687957006),(1365,1121523315976626377),(1366,972895731106496535),(1367,15839584425),(1368,1099011913835520147),(1369,14026547288),(1370,139104060317793),(1372,134698295296056),(1373,14462706768234112671750),(1374,16980467932),(1375,237585),(1376,68723839295535),(1377,101167352135815),(1378,7181320218),(1379,1062952328142102668),(1380,7181320251),(1381,35738087784477),(1382,66497229585940075653529739),(1383,7181402194),(1384,8744815161657745858729),(1385,7181402171),(1386,127005942538415),(1387,16980345037),(1388,5838921742),(1389,5838708761),(1390,1139543762403983561),(1391,14160846907),(1392,1135043453593067613),(1393,8301904116418536464412),(1394,5838921757),(1395,133605831123122),(1396,106115020071065),(1397,8929061901822569136274),(1398,123314123386405014953541657),(1399,123617277192009961460531234),(1400,1121523314097250473),(1401,1121529913381945557),(1402,2028456387322249135360833805762570),(1403,8389484573),(1404,1040438178900009135),(1405,139104530170069),(1406,8389279773),(1407,463924643125338182),(1408,32040297801453765893636102),(1409,123616539322239865447612450),(1410,8486322025257118032006),(1411,8965919329282165276698),(1412,1121515066753458342),(1414,1121529913382019285),(1415,3689745179342975287318),(1416,794701),(1417,133055471313042),(1418,1022435325195247754),(1419,63227824889878),(1420,63227824889926),(1421,3691200537),(1422,63228093325338),(1423,237582),(1424,63228093325341),(1425,63227757641747),(1426,8965991420966634496134),(1427,117659959230487),(1428,9187505487632917782697),(1429,1026937277300359313),(1430,98414076256338),(1431,563016481593196636),(1432,842257796472168470),(1433,66498742309027761852973196),(1434,1094498968627724434),(1435,873794546387083410),(1436,1089994264790581329),(1437,117657945956491),(1438,63227824889881),(1439,247614305093043486554576797702),(1440,259998239548003133278443110434),(1441,64684615718828625734991958),(1442,30226355602178159979806743),(1443,1062978719844114637),(1444,76473229087284363116740802),(1445,9298276008122253246514),(1446,9597173830),(1447,623996742166823858302160109778),(1448,1139547609419415733),(1449,1139531664554631322),(1450,13429788190844796895306),(1451,5436432410),(1452,1139544311555875029),(1453,626472924513743009007202222264),(1454,127008761372873),(1455,48384350699527),(1456,1094504467595583690),(1457,13282200732404309229640),(1458,1139531660124684344),(1459,9335079443521531822237),(1460,1035930174715650106),(1461,15838486620),(1462,76171477315281166437015644),(1463,139104530170037),(1464,136904701657286),(1465,15089733908562725429258),(1466,114357598847068),(1467,1090000866960703602),(1468,102816082534539),(1469,1359887),(1470,1269782),(1471,63229099958331),(1472,68723839295536),(1473,15503851721),(1474,116004383023126),(1475,136902150979737),(1476,76171514204268464082493656),(1477,1135044011537137865),(1478,139103993299117),(1479,76473302905787504613982402),(1480,139102986543277),(1481,139104932823221),(1482,9335174018565091754189),(1483,833234658661392472),(1484,1089973926376145066),(1485,1135044011537080521),(1486,139104060121269),(1487,8929093420972244148338),(1488,16711999569),(1489,1058470170803527819),(1491,9596780566),(1492,102816619602074),(1493,7896048734544205627439),(1494,9003105606937009897652),(1495,125359158403266),(1496,50583038287901),(1497,7158178974346683564166),(1498,1116998272919207993),(1499,1058448728716075162),(1500,68727597703193),(1501,1094503917571096746),(1502,117660630597718),(1503,7181402138),(1504,106664373215371),(1505,6510313489),(1506,66526963793945),(1507,66524816048153),(1508,15089733922307694616582),(1509,68727597441077),(1510,117269494144196338226946082),(1511,1823994135250690054),(1512,8412728729037172129949),(1513,35738087759897),(1514,73450914551752539801723033),(1515,122105197422654854925770786),(1516,819754099772031030),(1517,819734303528853558),(1518,133605831155925),(1519,96218408689799),(1520,129205167055002),(1521,1049465722005479566),(1522,119311374639250),(1523,6715299437806151417870),(1524,1044962122311000233),(1525,893009),(1526,7181451306),(1527,1058470170870497418),(1528,129207784259722),(1529,106114214789273),(1530,106115020095641),(1531,136355281420461),(1532,990879889489027212),(1533,3691225113),(1534,73146838206245638688153714),(1535,1121529913046163637),(1536,127005338452137),(1537,1026919682631073959),(1538,1425467),(1539,522480785270726711),(1540,127005338247303),(1541,1103514962096447634),(1542,138554170466473),(1543,7158178969947227742342),(1544,8966135548799832473746),(1545,129205167054990),(1546,1040432681274695830),(1547,7158124910807975280774),(1548,127555094290574),(1549,8523413684433464967302),(1550,599232499111769452597506064552),(1551,129205165998095),(1552,522480784532529207),(1553,15369437304),(1554,517946396499173414),(1555,129205704016046),(1557,127008760782983),(1558,8486511180284925698087),(1559,136904701657254),(1560,860241),(1561,56523075042764573104979992),(1562,6899915550115495207051),(1563,385046),(1564,4381495706021814894946548746158214),(1565,48384350765111),(1566,9187577560622870315190),(1567,129207784284330),(1568,129207784399021),(1569,562985691509047338),(1570,163425616307353245215308726278),(1571,1089970077414260850),(1572,837768498281513018),(1573,1026919682832433320),(1574,106665178685610),(1575,106665178685613),(1576,9150593969141251276858),(1577,1139547061408858292),(1578,864790096045736000),(1579,9298276039463032791218),(1580,138554170474668),(1581,1116998273120755879),(1582,1040455773099180166),(1583,1094503917571063974),(1584,1035945574924869696),(1585,1094503917638443174),(1586,9298203951079246626982),(1587,101716571013289),(1588,121510397894802),(1589,139104865796269),(1590,128103306305670),(1591,102816082665626),(1592,102816753819818),(1593,8412557569709195894923),(1594,1121496924475957398),(1595,123159598211216),(1596,9150287705671201398812),(1597,1044960472976752834),(1598,1008908581582118970),(1599,16980467944),(1600,7181303878),(1601,7181303822),(1602,13355270158),(1603,968374537145409671),(1604,6510280721),(1605,8121000024),(1606,1094503914618134703),(1607,30226355597674560419545094),(1608,101716571005070),(1609,1058470169796796554),(1610,136902151053472),(1611,123709286932626),(1612,127008761045127),(1613,96218610016391),(1614,873799495061987494),(1615,873799495061987497),(1616,16712040679),(1617,129207784300717),(1618,6752183906659150979086),(1619,130303873360038),(1620,1053944579131539622),(1621,1053944579802652841),(1623,15503990985),(1624,70729060363004822636822699),(1625,139104462839981),(1627,1121512868468334737),(1628,128105386942614),(1629,963886882651439303),(1630,1121523862846480534),(1631,56221839824645732097507474),(1632,8597223195221127954626),(1633,8744815164959368052930),(1634,35737819283481),(1635,12550594707),(1636,9150422813659485626426),(1637,9150548930945954291766),(1639,1117015867252736089),(1640,1040455773166362759),(1641,134704335896755),(1642,57181517570086),(1643,1094443435437858875),(1644,138554169589835),(1645,1040455772025577647),(1646,8929233021562488823895),(1647,11745411211),(1648,9335169496821240537242),(1649,69521204589670402100478086),(1650,76472675432724834878128272),(1651,128104850071694),(1652,138555177124009),(1653,3154329622),(1654,139101241450653),(1655,616564265563655676164814872631),(1656,73450582433781526690152601),(1657,9335079442971776008373),(1658,106114214731921),(1659,129204361732238),(1660,9298276039463032750258),(1661,73146875099735434166681735),(1662,824258249557745814),(1663,123157785346095),(1664,517972787999858726),(1665,128106460790951),(1666,12953510069),(1667,1134986279256858705),(1668,9187352353150288101545),(1669,1067481767030939814),(1670,129207784399023),(1671,4929100957977402469016370397888576),(1672,11745214503),(1673,11744370703),(1674,14027415690),(1675,16711811241),(1676,53331280142350),(1677,1925349),(1678,7121276478999942758446),(1679,1067478468093370536),(1680,229),(1681,1135033558256771143),(1682,1121521114201645228),(1683,9150648035428604960935),(1684,96218408681606),(1685,101167351849095),(1686,133605830647955),(1687,8560307181377647337536),(1688,9187505481585603715225),(1689,68915929865478614002499726),(1690,1094492919233421465),(1691,1116991675178483832),(1692,9298122849998177460310),(1694,85772310077578),(1695,1089973926577488042),(1696,1089954680358494234),(1697,1053945129088696492),(1698,968375087236792473),(1699,129208187379883),(1700,76171477315281164759933111),(1701,16980345005),(1702,63779392733271),(1703,1089956881395236911),(1704,130304678707373),(1705,129757943177421),(1706,76171477310752275358351477),(1707,124806650757288),(1708,8412557571359201657000),(1709,1135009370880311383),(1710,1135041812513841332),(1711,1116978477884440669),(1712,9150675031733708955702),(1713,16711999683),(1714,129205636915375),(1715,123615100178949695544115210),(1716,1094477526137757831),(1717,68915671629080378624761991),(1718,544998782669103126),(1719,8486466149785136529422),(1720,136903225057464),(1721,8523422700428678496424),(1722,73450139590326567721721994),(1723,1094492919300546707),(1724,1040432681274720431),(1725,8634040080387332194393),(1726,1121529913381683381),(1727,5111697116492189834161345967063126),(1728,56631426211878),(1729,15839289450),(1730,9298280542513306992820),(1731,517946396499173398),(1732,133603213615131),(1733,824254950418882710),(1734,483345),(1735,1026919682631098536),(1736,133606032556246),(1738,1121523315976618184),(1739,53331682877454),(1740,1139547611231748280),(1741,98967791960232),(1742,1139547610560274605),(1743,1058448729051619497),(1744,63227757641750),(1745,8929233021562958790748),(1746,7158178974346951868550),(1747,1008905284121591904),(1748,66498447125093785481150608),(1749,139102986379445),(1750,102265050841115),(1751,963872585039691799),(1752,1139539913643532488),(1753,1053942373731975182),(1754,92368641532038),(1755,64682844475593933508182063),(1756,69823878640316193571020950),(1757,13087752347),(1758,4966629423),(1759,56630687907887),(1760,47832514355238),(1761,136123914136696357036982884273683326713862),(1762,1121502972125503657),(1763,35738154885145),(1764,7932973744041330139274),(1765,1103488573884522677),(1766,1237039),(1767,12483526703),(1768,14942159963120948363279),(1769,8265006121920630620216),(1770,123157785346062),(1771,7158178969947429101702),(1772,133050571571215),(1773,16711983320),(1774,581901642305997168734142685359),(1775,15101075601),(1776,842274847426207917),(1777,138555110088899),(1778,1099011913835569335),(1779,1067480117562171565),(1780,9150593952648576835612),(1781,8929061902373466005673),(1783,8120967241),(1784,8375790184001080443031),(1785,6863017558368784269427),(1786,8560329705974331482306),(1788,102816284008587),(1789,7896048723000072126550),(1790,282280555275775397087943393307),(1791,129207784300683),(1792,100617059156103),(1793,6862891425685662310458),(1794,2028404386283927211470834052063238),(1795,74961296887361746305032252),(1796,1121530462734844057),(1797,75264598429087362316902594),(1798,8671019180364488376514),(1799,9298280538115260866731),(1800,15839535249),(1801,788162924098306063),(1802,96211294445594),(1803,1139540460647653546),(1804,12953297049),(1805,11745411087),(1806,117659959230478),(1807,7181443101),(1808,123708011643037),(1809,1121529912375124149),(1810,11745443879),(1811,14351864157160289263626),(1812,757657087291571744494617780242),(1813,12415672380),(1814,1139512972722692265),(1815,128104850071567),(1816,1094503917570973871),(1817,15905677354),(1818,292764215704494102),(1819,483375),(1820,1237009),(1821,15101305025),(1822,12483674268),(1823,64684246648835860362362935),(1824,7969817691493806317718),(1825,136349106503695),(1828,100617059377291),(1829,433331305990408097205903802502),(1830,4543804506497560867060990052827280),(1831,16980467920),(1832,139104060448925),(1833,3154460710),(1834,58827831894054),(1835,139104060473538),(1836,6752197464743073595478),(1837,58034047809302028981575737),(1839,91816201084998),(1840,963849490866233359),(1841,8117382631936224346265),(1842,16711688373),(1843,1116992773616238712),(1844,11207565354),(1845,15839207593),(1846,8597209675625615868073),(1847,563016481593024562),(1848,15503851689),(1849,12550815766),(1850,8929174493463661822102),(1851,9298212983018318323883),(1852,544971292731105297),(1853,5838921775),(1854,391858802280054798),(1855,101167352111239),(1856,8117409660680814100507),(1857,8117409660680814100494),(1858,11745411094),(1859,65288783368158364753363089),(1860,8928908745346887721017),(1861,1269807),(1862,68727195131991),(1863,130304678666394),(1864,63779392643122),(1865,47834258948118),(1866,1237018),(1867,9187527987488173162550),(1868,7181254691),(1869,3288653839),(1870,282270278373146871828672798730),(1871,1425430),(1873,7674750842310646415500),(1874,1425434),(1875,102816283992090),(1876,55616380669045303061651592),(1877,1121530459982667868),(1878,960671696029278924051612762146),(1879,247725470584586255),(1880,102815948292142),(1881,1135030261869453392),(1882,1139544310817661106),(1883,1134986279256858716),(1884,68727194968093),(1885,1121523862912901212),(1886,3691372569),(1887,1425423),(1888,544983388030165042),(1889,995398333932773533),(1890,13960061099),(1891,123154966773782),(1892,309521584070589938961857355801),(1893,8597191663976556691608),(1894,544999332492353561),(1895,102816082665614),(1896,117659959230511),(1897,5838856217),(1898,100617059377294),(1899,1053947871424413722),(1900,1139547609419391129),(1901,100066027552782),(1903,9335174031210079502548),(1904,101167352037423),(1905,1049465722005479594),(1906,8412557569709464420508),(1907,9335079442972581363906),(1908,9335079438573729497245),(1910,2028448957264014187373290934427658),(1911,7674633752569162375303),(1912,1139541007517171728),(1913,16617114680374698255545491563479261207),(1914,1237135),(1915,824194469963718682),(1916,39383004321653654294730391417405972622),(1917,53332220239894),(1919,15571148995),(1920,9150404794861318774800),(1921,96218677125259),(1922,13960290473),(1923,14832722058),(1924,7158165463545855164550),(1925,100617059385513),(1926,136355214311597),(1927,106114550341785),(1928,68726658179154),(1929,1135012665723846720),(1930,5369282607),(1931,1425563),(1932,1134986277444886544),(1933,91812375379982),(1934,134702188167317),(1935,385053),(1936,1062978719844114635),(1937,85772310036623),(1938,119305401016349),(1939,1171482),(1940,819734305408032822),(1941,9187451429043555442842),(1942,6510190618),(1943,63229100089386),(1944,8412557569709867106472),(1945,1026923531458674856),(1946,252231818991026191),(1947,1094498968627798197),(1948,1094498968694833299),(1949,8117346603139205382289),(1950,10470252679),(1951,1058470169796780186),(1952,1094498968694874259),(1953,6899861494274374975636),(1955,4381530368342877992106098368331910),(1956,1103507265045233832),(1957,12483518599),(1958,102266795638811),(1959,128108541304966),(1960,9187519004480657604802),(1961,4381495706021261492624337325392006),(1962,133603750527158),(1963,534854175943384603354314457224),(1964,9335079442970366541992),(1965,122406174435908355400884239),(1966,139103993348300),(1968,1135035757280067610),(1969,58830046584861),(1970,8633941019889576411200),(1971,1053956674497667238),(1972,85771570872346),(1973,6174687291),(1974,1008906382290845792),(1976,1053965464550211643),(1977,56628540203050),(1978,3691192337),(1979,3959873561),(1980,7248633898),(1982,116006866133066),(1983,1121514516997619865),(1984,4929105909737559610537468450955402),(1986,6174679099),(1987,69521204589670402100715667),(1988,1053965464550211610),(1990,133606166798551),(1991,16980467913),(1992,960679253106959632739512737826),(1994,15839502541),(1996,7181443089),(1997,1053965470590435386),(1998,106114214764697),(2001,7158178969948368552070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a052c4830549 0x9dc13683b3013e 0xfc727821304a2 0x9c0528816854b) (w 0x1a6c2bf84ce814b 0x55c29881c3020e 0x17ec63687ef07de 0x12ac06580cd0bfa)) (q (w 0x2c4d58069113a 0x179c04f83db0006 0x29415d864f0efe 0x393c44f889510e6) (w 0x30fc01f8027102e 0xbec15284510c4a 0xed418d409f90be 0x111c36786d50cae))) (q (q (w 0xa745eb846b0e5a 0x41e2418db6814b 0x173c25683f5014a 0x82c1f782f30ba2) (w 0x17f44a985fb0fde 0x224c2f383db113a 0x20c443888730fda 0x9c40b889b112a)) (q (w 0x8a052c85f113e 0x294327429d8132 0x30fc01f8e4f013e 0x189c312842f08a2) (w 0xecc17d82a50c3e 0xbec72782a5187e 0x1cc415c409f807e 0x84c01f864f0c9a)))) (q (q (q (w 0x92c6588376814b 0x193c1df89191a7e 0xe42152ccb3124e 0xa9405242b99352) (w 0x9c04f803f0426 0x2b3c32a860c814b 0x1a7436e854f086a 0x22743f783ef1686)) (q (w 0x225c4a98e710be6 0x189c31e863f01c6 0x21cc327864d0bce 0xfc44d88951062) (w 0x9c40b809f1132 0x254c44e42a5814a 0x20c42f383db01c6 0x193c01388171136))) (q (q (w 0x27c44c80a5054a 0x18cc2f54027807e 0xfe5ce8c71131e 0x27e4488ccf0b25) (w 0x27c63d85a115f5 0x2254439864f08e2 0x92c1b583c3124e 0x27e01387ef077e)) (q (w 0xf0c1df8f0f1311 0x249c1098873189e 0x19bc4038c68814b 0xb7c071c6930dba) (w 0x84c01380a5013e 0xb7c634866e813f 0x94471940a5900e 0x31341398899054b))))) (q (q (q (q (w 0x22544398e5710e6 0x235c68b42cd8426 0x2cac38e42fb93f2 0xdae44a88730c9a) (w 0x1dfc1d9cb2b0c9d 0xf6e1f785ff1cf2 0x1a4444e836b0c7a 0x225441888730d16)) (q (w 0x205c04f885f004e 0x21cc1ed4447859a 0x1b6c36e845b112a 0x39c44f843db902e) (w 0xb142c884710636 0x15b425e88910cde 0x205c36e854f07b6 0x21cc17d889c87b7))) (q (q (w 0xd041ed42fb912a 0x20c401386dd05f6 0x1fbc223809f10be 0x183c6a142fb859a) (w 0x84c01382fb05be 0x34b425342cd859a 0x227217dc38f0ce6 0x2a4c348881706d6)) (q (w 0xb3431f8077189e 0x84c013883110e6 0x381a03bc09f10be 0x227a04fc85f0bfa) (w 0x313c78742cd9422 0xd96109887306ca 0x2c9c1bb8b7d131d 0x84c1e183bf06ca)))) (q (q (q (w 0x217c03b82cc86cb 0xb343ec87c4859b 0xc72166c85f1062 0x2f5c0d681b11eb6) (w 0x224c5938bcb0ffe 0x227c41888710fda 0x24bc42f889d00ee 0xb36497889d059a)) (q (w 0x175c1b5cf270561 0x1fbc0b686451e6e 0x313c62682bf04e6 0x21cc1b282cd003e) (w 0x84c03b8027112a 0x54421c8e26859b 0x1ba430880ab0efe 0x201c1d486c9123a))) (q (q (w 0x226433a8683013e 0x339c1288d7f10be 0x31341df827104e6 0x21c443987ed1126) (w 0x1dc44f80271062 0x92c119889d0426 0x27a4013409f859a 0x205c418820b0bce)) (q (w 0x17d444b889d013e 0xb3412583bf10be 0x1ce422c8296813f 0x1fbc1f7826d0c6e) (w 0x2254439868f0d1a 0x30f42d285ce859b 0x179c1098027059a 0x20c410585fb0bfa)))))) (q (q (q (q (q (w 0x1b02166c09f12a6 0xba418d833517ca 0x20c4336866b058a 0x1dfa1b2c0270426) (w 0x41c43982bb196e 0x227c2fe87ef1062 0xefc42f895300ee 0x2ffc1b286b90d1a)) (q (w 0x20c410582cd0ece 0x254c2f88213004e 0x1d9c5ff42cd813e 0x7c6278d650fde) (w 0x27c2fe85f1059a 0x27e109802710e6 0xb361c682730ecd 0x20c403b8107113d))) (q (q (w 0x55c51e87c4820f 0x1b0c44887a309ea 0x227419a8cef067e 0x1dc44f88fd0636) (w 0x1dfc418820b013e 0x41e16281070576 0x41c42f89e1077d 0x41e418820b058a)) (q (w 0x25920abc1571da1 0x82c0ab877f0576 0x3aec49741579062 0x1f142b48a11066a) (w 0x1dc44f885f02ae 0x1d547684157813e 0x55e10981571756 0xe4c1288e610551)))) (q (q (q (w 0x193a1b2c0b51352 0x22441b2877f0916 0x27c109810702ae 0xae2083c8310416) (w 0x27c32582130526 0x16bc6fa4157816a 0x193c439815718b2 0x1dc04f8107112e)) (q (w 0x122c29d4027804e 0x193c23880270efe 0x9e04f8077113e 0x27c6b28e771899) (w 0x9c40b887300ee 0x259c76b40278426 0x27e24b8ac480ef 0x1c92083c83d1076))) (q (q (w 0x286406d84af00ba 0x6bc00e8f2d1762 0x163c2098171035a 0x95c4c9405d8b22) (w 0x6bc1c3805b003a 0xc044c94157835a 0x51c11e80190512 0x6c40a483bd01aa)) (q (w 0x84e50d84da81ab 0x24da11ec5af17e1 0x3541dc425788f2 0xae6132838c81ab) (w 0xc0642b83411085 0x24d21b2c95b1dc9 0xe221edc335077e 0x37841df44398596))))) (q (q (q (q (w 0xe141ca81ec888f 0x48404e82c70dd6 0x116e0d681af023a 0xcf41cb8e05035d) (w 0xef41dd8121066e 0xe54374447d8362 0x120e0d58e27070a 0x6b418e81771d59)) (q (w 0x27405182c70906 0xef423e8397067a 0xa240ab433d8776 0x47419e845b03ce) (w 0xdf41dc4157835a 0x79e11a823b0636 0x69a031c0630115 0x4b472c408b8982))) (q (q (w 0x116e0778f2286fb 0x11f60b380bd02c9 0x2d22037c06f1a29 0xe42241c52f0a6a) (w 0x30dc4b644bd80d6 0xca415882e30222 0x3a7c1928e7f1dea 0x25c445245178222)) (q (w 0x14be1fb8da08a33 0x21ac29acb1710bd 0xca438282388a77 0x8443bf42398a2e) (w 0x258426e45178f0e 0x1fac46645658422 0x12a22b4c89f129e 0x9ac14b44bf897e)))) (q (q (q (w 0x168627885e48aff 0x12fc36045eb98ba 0x269c1c844bf9626 0xc03e80c68bdb) (w 0xcc433f822e80fb 0xd842fe8d84818f 0x183e03684bc8be7 0x133c35c84930c95)) (q (w 0x16142cb80a70956 0x3c23f899113ba 0x1904040857e8927 0x124c0e5807d091a) (w 0x42c09e860f1736 0xd7400f8d2118e6 0x17cc063836305c6 0xb5c17282390006))) (q (q (w 0x19347458e8e80fb 0x7c690813d00fa 0x1f617282d70be6 0x376c324859b0919) (w 0x289a040c3e707d6 0x261c2c8878112ea 0x16144da40c788e2 0x2343268471018e)) (q (w 0x2cdc48182af1d1e 0x1c141ce8c73044a 0x1f41388f030102 0xb5c17182e50be6) (w 0x94a03ec00f0472 0x4f2040c85f0b0a 0x31e16b82e50be6 0x22a43d28b3d1121))))))) (q (q (q (q (q (q (w 0x94667801f145a 0x42e53282e5088e 0x1b92249c2e51965 0x14542868a0914fa) (w 0x5c359811309ea 0x1e943f98677186e 0x22843f888a9115a 0x31cc51680a71156)) (q (w 0x19dc76486b31bd2 0x1fc445488ad0f4a 0x7c51688ab1142 0xb8c17282c50216) (w 0x940fe81f505ae 0xd741928335088e 0x4f2085c493077e 0x42c16b89291386))) (q (q (w 0x35544cb87a88927 0xd6c1ac8da71a6e 0xb5c17283bf066a 0x31a286c4930216) (w 0x1434353835d1846 0x3cc2063c10b0926 0x42e1ac8353088e 0xd4c6d38a2d1a39)) (q (w 0x234154444786b2 0x14c4f589fd0406 0x15f469e81c91e7a 0x1b7c3488ec31042) (w 0x9444a086db18a6 0xe3c1e1835b0526 0x111c1c6835906a6 0xefc0638d210216)))) (q (q (q (w 0x3a544f5405394ca 0x1ac2249ccf90bae 0x124c454850d8cee 0x22b4325897d0bce) (w 0x5b419a8a2d00a6 0x42c223838d0526 0xd4c690838f14ca 0x14e1df8359018e)) (q (w 0x29940298a2d1155 0xefc690810b003e 0x2e741df4053818e 0xefc19a8ab8818f) (w 0xefc1ad80df199e 0x1b6c36f80c7139e 0x42e4fa85b0818f 0xd4e10b83591939))) (q (q (w 0x270c2e18d051895 0x31e063863f018e 0x1b7c2648ced1145 0x31c445863f0db6) (w 0x270c6828d36888f 0x1e32063c0c7088e 0x15541e181bb1786 0x172223c0c711a6)) (q (w 0x155440288891172 0x14c42b87d311a6 0x3272223c0c7088e 0x85c1ac8deb1bc6) (w 0x124e5e287a886b3 0x124c1ad8d2104b5 0xd661ac880b0aaa 0xd621adc2db19f9))))) (q (q (q (q (w 0x7c06384471a0a 0x1184475435980a6 0x21642aa858f00a6 0x31e029801f018e) (w 0xac415782931a4d 0x23447b444783fa 0x7c1ac80c7088e 0xd665328299018f)) (q (w 0x229a050c08d0141 0x14c6ea44619906 0xd645328447011a 0xd4c6828da686b3) (w 0x96a1a9c35910ee 0x1a9c1ae8c231386 0xd4c1ac8299018e 0x62419640c79a0a))) (q (q (w 0x301442543538222 0x7c51680c700a6 0x382c50a4053818e 0x3b3c00f40c783fa) (w 0x1dd21acc08d014e 0x263c6c7435d812e 0xd5c6be44478486 0x15fe1b189128927)) (q (w 0x89462e8c2b0561 0x312c10b8ca88be7 0xd4e1a981ac8c1f 0xff211cc2390661) (w 0xf5c50043fd8062 0x331c308c1dd03c2 0x39b463d461f91e6 0x119410684da8c57)))) (q (q (q (w 0x158c0b7809d0146 0x8e611c832a82df 0x347a195c21d06c2 0x37c08545638b86) (w 0x19561f388188217 0x2f0216cc35505b1 0x358c0634657801e 0x187e261861e818f)) (q (w 0x3d8a33fc5bf1b21 0x7e469846838abe 0x1bc66b18c4e8d93 0x106238ecd21175d) (w 0xdb468444199252 0x10ee295843a86db 0x34ca398ceff1be9 0x754412473b8402))) (q (q (w 0x3ce0798f868e9f 0x2d023b8c3d70ee1 0x6d40cb47d98b72 0xfe0fd803e832f) (w 0x2ca2026c3e50099 0xf3c106481783f2 0xbee33882fa841b 0x3be2338c1f51c95)) (q (w 0x7f40af48198b86 0xdb60fa836c82bf 0x132161c1fb0585 0x358c7a8404d8912) (w 0x20660da8818904b 0x1b720afc1b502bd 0x1a2c2fb83ef0746 0x20c6057803a8747)))))) (q (q (q (q (q (w 0x58a2eac1250ba9 0x1f12444c08511c2 0x228e2c281bf15c6 0x1dac3bf8adb0ed9) (w 0x289c0b988a291af 0x71c0df81c511ae 0x7a029c0530b0a 0x228e04680a719ee)) (q (w 0x170c45b80df0db1 0x25c47445c38b8a 0x14e02983c28db3 0x1c09e81390665) (w 0x3cca46bc0111806 0x346c00649139252 0x2974513492f89fe 0x80c11c494f8f1e))) (q (q (w 0x256e10b801e92a7 0x2a5a4b0c26d17e1 0x29c4da4965886a 0x25964b2878092cf) (w 0x261c4b6c8f708a9 0xf24c9c58512e3 0x26562c2803d91ee 0x26a613a8cc31295)) (q (w 0x19b466888df03be 0x16bc25284ed0942 0x237a4e1c44f141e 0x129427681f31352) (w 0x1a543498b4f1bc6 0x26a62d78cd11a36 0x328c49785f517d1 0x192a4e8c5af1393)))) (q (q (q (w 0x345431049e195a2 0x9a4481864d13d3 0x3ad41f749038c6e 0x342c66f863d11f6) (w 0x192c60683ff0806 0x25662fa89590436 0x27c631a844d0c99 0xfc473884711e29)) (q (w 0x7c49785f511be 0xfa409d89c90c6e 0x10246e684f29393 0x28665f889fd8006) (w 0xa6450c89fd04f1 0xc9401984f293fb 0x39241588c9d03ba 0x27f400f8f0b042e))) (q (q (w 0x3cc25083e105ca 0x2f741f28ae71392 0xfa409d8637125e 0x155461682a8864b) (w 0x45c42049fd8d9e 0x30dc4fe8a198f66 0x2fc24fec251014e 0x189c4fe85ed8bda)) (q (w 0x4ec686801f004a 0x272407983251822 0x2f741f483e50b0a 0x19ac33a8ae716b2) (w 0x268c42043258942 0x272645688d30f66 0x27f63d28aa71155 0x29962aa8a2d9066))))) (q (q (q (q (w 0xac253ec9c90d9e 0x13cc54fc0330072 0x9c46264aa7825e 0x2b1674d89ac956f) (w 0x945538ab703bd 0x2722553c58501e6 0x11c43fd49c994ca 0x272451687fb8b22)) (q (w 0xfa41f08c11154e 0x19d42c28a85058a 0x2d6419284a10cd6 0x2f741f28ae701e6) (w 0x212c2b0886094cb 0x3b344374aa7915a 0x2b842aa87b3121e 0x2a7c20447fb8ff6))) (q (q (w 0x1fec012813109e6 0x299402982e5154e 0x2f741f483e50b0a 0x19d457382c5150a) (w 0x2d6419284a10cd6 0x89466f81de8ff7 0x2b9c1f08f4114cb 0x1fec2c2802519a2)) (q (w 0x11f41258374953f 0x2b462ef82b1015a 0x22f442c805d0fa9 0x380a02ec88d1012) (w 0x3d9402e8a3b12c6 0x6d44c38b4b15c7 0x316c0b3816500a2 0x2c0758ad10436)))) (q (q (q (w 0x946688a9f1822 0x2b9c1628bdd07ca 0x19ac2668585150a 0x1fec5ac83250942) (w 0x2b4604181a6953f 0xb144e4876914f9 0x19d42c28a8515ce 0x2a7c5ac84a10cd6)) (q (w 0x272652e8f608ed3 0x62c0c380650351 0x2d64542897e94fb 0x29c4ca4b0b953e) (w 0x339c1bc4b13803e 0x17ac37a8c150152 0x17ae668822503be 0x215a594ce3710b1))) (q (q (w 0x23aa5a0c79b069e 0x17ac00f858f1c6e 0x2a1457383e11616 0x1da47a08a9f0ff6) (w 0x2a7e1a7890c8bd7 0x2992585c5551651 0x17ac585801f19a2 0x2d641f087691e82)) (q (w 0xefa2f5c7fb15ce 0xc945428c0d06ee 0x17ac0298b590ff6 0x17642b1864a8ed3) (w 0x1d5405682b1055e 0x3002532c1f5004a 0x94532860904fa 0x2c07584f30ed2)))))))) (q (q (q (q (q (q (q (w 0x17ac0298c11000a 0x2d645ee83ed0b0a 0xc942508ae7150a 0x6dc0d145eb8ff6) (w 0x34b44fe81750f8e 0x212c0298c111066 0x1da450188608ed3 0x17ac456884b02fe)) (q (w 0x2a1457382c501be 0x128433584cd0b0a 0x2adc47d45eb96b2 0x17ac3fd83e119a2) (w 0x3a2c1c8476995ce 0x13ca501c26b13fb 0x299620185e5006a 0x1822115cc0d0455))) (q (q (w 0x8ac2ef85f51406 0x1da400f8a6511f6 0xc943fd85eb05ca 0x2f745ac8ae7150a) (w 0x8ae1f683e10942 0x306c10d8c4f0c11 0x378c54584ed0bca 0xc961728f8d0456)) (q (w 0xe7a1f6cd4b0279 0xfb41cfc21b12d6 0x18f4557813c87db 0xf4c1ff83ef1a96) (w 0x8ac06f83ed1836 0xc9619282e51f1a 0x113c1f6c6b709e5 0x17ae1eb83d31dfe)))) (q (q (q (w 0x2a221f6c3ed0cd5 0x4f42f585f1189e 0x3e3409b8325093e 0x4f2192c2e905ca) (w 0x947c6849f0de2 0x313a2f5c585064a 0x4f42c28025001e 0x23ec6a58de28c13)) (q (w 0x3e3406f813d0c12 0x941cf85eb064a 0x1e92192c585064a 0x1eea1cfc8331d7a) (w 0xd6458f81af1d02 0xd6617280df1d7a 0x29c7418b1f0f21 0x8ac08680df06b2))) (q (q (w 0x3e34110813d05d2 0x9400f84030bca 0x8862c2832519a2 0x1a92192cd510dbd) (w 0x91c60183250be2 0x19b427685dd0bca 0x8ac06f82210ce6 0x13b45b842219f1a)) (q (w 0x941bc43598ce6 0x17ae0298931065a 0x300c2ee8b911981 0x13b42f285dd048e) (w 0x19cc1ac8cf907ae 0xd667c6822b01be 0x32c04ace370129 0x1a44a58647034e))))) (q (q (q (q (w 0x23e44d389ab04de 0x1ac06581ce8c13 0x191c58981a70352 0x161401280df052a) (w 0x1c414b40cb80a6 0x1fc06f80cb034e 0x43463686091626 0x8a41918f090456)) (q (w 0x3e3410f813d07ae 0x17941128025003e 0x13b42ee84a505d6 0x161406f822106b2) (w 0x32e06f8d4a80e3 0x179435c84f10661 0x176436145df8bbe 0xfb42ee460989d2))) (q (q (w 0xca4191860907db 0xcc22eec66b0bbe 0x4f4016821f0b42 0x8ac2ee86a50196) (w 0x1c433583591f1a 0x37c5ae8ee68197 0x32c7aa8f8d0456 0x9a411e45a18442)) (q (w 0x1764320864a8bbb 0x4f41f783ed185e 0x1684545849f1556 0x32c7aa8c1101d6) (w 0x3e34110835900e2 0x3dcc41940718456 0x3ddc42540cb914a 0x1c4a075c8330f4a)))) (q (q (q (w 0x43a110c92f04d2 0x18721accf1d1e72 0x6ba1f6c45f08a6 0x1a92229c8f71b5a) (w 0x3d0451886110656 0x11c46d48eb2893f 0x32c026842d039e 0xfbc29380470802)) (q (w 0x14004810d06da 0x1614012807101be 0x9e424f8251003e 0x24bc2fe822b17e2) (w 0x346c4f8813b0c6e 0x1f747b98740808f 0x12941748672885b 0x32c026897e8b43))) (q (q (w 0xfbc545840109c6 0x16842168009008e 0x2fc413c8251093e 0x18dc49780710456) (w 0x9468d89f10276 0x252023c01f0b0a 0x13b41b6804d1c9a 0x2eb460886a509c6)) (q (w 0x4ec31b892f01be 0x27c400783ef003e 0x8ac005810d1a36 0x11c13b8585004a) (w 0x13b402680948803 0x149c528409589c6 0x69c04a8a8b093f 0x37c13b80670802)))))) (q (q (q (q (q (w 0x2c08689a7003e 0xfbc2ff8585004a 0x24bc1158047001e 0x346c4f8813b0c6e) (w 0x193c238846a80cf 0xfbc2ff801f014e 0x18dc497822b001e 0x10bc68d89f10276)) (q (w 0x11e02380670c4a 0x147a587511d65 0xac40568089039e 0x11c459580eb04ea) (w 0x1b0c68b8c670486 0x17fc4c186c906da 0x3d545d683ef0d4a 0x11c686822b0b0a))) (q (q (w 0x27c409d8637125e 0x25fc55340679a36 0x4cc1af80ab058a 0x161440b8c9d03ba) (w 0x14c7248f0b1e82 0x19c10b82b11a1a 0x4ec31b892f008e 0x23dc423409593e2)) (q (w 0x85c158808d012a 0x24bc0238d0d00ce 0x11e4f8813b0c6e 0x2a2c2778cb918b1) (w 0x2802033c1f519d2 0x8ac03340958e6a 0x342c0124067808e 0x25c213bc37912fa)))) (q (q (q (w 0x62c0468291034e 0x100666f82b1055a 0xf4c22786bb09e5 0x29f40d145d987ae) (w 0x73c05389950bbf 0x100400f85d9196e 0x4f413b8363021a 0x1c411580df1a42)) (q (w 0x14c7a08585008e 0xcc4199809500ce 0x1ae035818a84ef 0x6a46dd8cb7039d) (w 0x68a200c053034e 0x20c03f81cf0316 0x37c2c284010bb3 0x3d04086809500a6))) (q (q (w 0x19cc0338977027a 0x4c411584ef1516 0x386c4c9427784ee 0x25413b84019626) (w 0x13bc3394095808e 0x24b40ed42778652 0x300c1eb8b130446 0x19c7a0893f0ce6)) (q (w 0x11c4c9808d012a 0x1aee33888268c13 0x1aec4598f111015 0x1b045538b130446) (w 0x261c24784e319a6 0x23402985850396 0x1aee19182c51326 0x247c3b286830fc1))))) (q (q (q (q (w 0x88c15782670e9a 0x1aec4bb813d1626 0x11c4c9808d0c12 0x182604a80671e82) (w 0x2444215866719c5 0xd8c21d8f7f0a56 0x9dc038822b0d4a 0x2542c280250446)) (q (w 0x12c06287f68877 0x5940b38933039a 0x19b4335832309c6 0x161408786090876) (w 0x3d0402980710456 0x31604a827700ce 0x343c4058c431891 0xb14029825104ce))) (q (q (w 0x3c4447b88528647 0xc8c157808d0ba6 0x76c162848f154e 0x11c227866d0cd6) (w 0x88c03380531e82 0xc8e04a8585004a 0x24443338f4f09e5 0x1a941b18f7f0a56)) (q (w 0x161401282230646 0x25413b80710456 0x69c133818a84ef 0x23dc3f04323855e) (w 0x182604680a90877 0x25da341c5d90645 0x1a0a35dcddb09c6 0x88c0d481cf0c12)))) (q (q (q (w 0x69a341c0530bb2 0x1764341822f1e96 0x37c35d8c030bb3 0x19c029858500e2) (w 0x9dc08680c5012a 0x1762341cf410456 0x2a7c69b45d980a6 0x202c3d48c4918aa)) (q (w 0x9dc08686830bb2 0x8ac06f8585018a 0x19c0298f4100e2 0x394c00f40c5812a) (w 0x23cc13bc22304a2 0x17661018c7303b6 0x61479e8df9045d 0x16042e283d70bb2))) (q (q (w 0x31451882e51402 0x1c47a08067012a 0x3ac1918eb280cf 0x142c280df021a) (w 0x1ce423882af0522 0xc46278bad0d4a 0x7d411682310012 0x256115806700e2)) (q (w 0x173c20785b70a35 0x12cc54188d50ba2 0x3162f385910b26 0x314191c965114d) (w 0x110423880950282 0x1ae465b87710e72 0x1a9427186a71832 0xc46278bad1822))))))) (q (q (q (q (q (q (w 0x8b411880050012 0x8ac2c284d10406 0x7d4033804700e2 0x15542e9409583fa) (w 0xc8c2c88b7b018b 0x2540238585196e 0x19c5d686a51eaa 0x3142c8422d8456)) (q (w 0x17662c980ea8b9f 0x100604a80470801 0x10044c285910645 0x1ce42388585008e) (w 0x19c5d686a51eaa 0x31407546838456 0x1a943118b7b0d06 0x2541158067175a))) (q (q (w 0x2c05640c58b0a 0x11c47b34623800a 0x8b604a8047045a 0x1a0e08680e51e71) (w 0x73c0d18d2d14f9 0x1a0c062840101be 0x8ac2c2822d004a 0x3d545d686a5196e)) (q (w 0x72a062c0670456 0x32da0e5c1cf15a2 0x69c21681c90012 0xa441358377003e) (w 0xe441df825104ca 0x1c406f85850396 0x3142d081f500ce 0x1eea0e4c22b0d06)))) (q (q (q (w 0x2dac06541cb82e6 0xafc1c8801f04a2 0x3d0c4c381fd03ea 0x1c42c28e8f0392) (w 0x8ac34180c500ce 0x7c13282b28197 0x5b40d7808d014e 0x25606280950196)) (q (w 0x94065c2650e25 0x16140fa80c5012a 0x1e2204ac06700e2 0x1e3a062c8031786) (w 0x2db20e4ccd91532 0x11ec4748f191a2e 0x3140e48a7f08e2 0x2b3c36386b0818b))) (q (q (w 0x22ac7bc848f07b6 0x33a42f382511516 0x22b44538c59055a 0x11c11580c51b4e) (w 0x1614012809500ce 0xab405589428393 0x2ab2116c2990562 0xf4c6f181b10a56)) (q (w 0x23405581ef07ae 0x161401282b119be 0x25dc09e867284d7 0x202c21a8a07091e) (w 0x724116826b1166 0x2540238585004a 0x25dc39d41c98b42 0x6c400f848f011a))))) (q (q (q (q (w 0x45c21a8c37140e 0x2f64459880b0f52 0x1e5448387dc84d7 0xac466f808d0156) (w 0x123c6748a8a8567 0x1eb41edc435140e 0xbd416a4401920e 0x10b6190831f05eb)) (q (w 0x1eca200c0a70801 0x2102200c4011d7a 0x7c200883b07b6 0x9ac2d0822b0566) (w 0x11c03380950392 0xace794884084d7 0x11c115826b0189 0x8b400f40c5812a))) (q (q (w 0x45c0a88c370f02 0x72406288330f4a 0x3162d080670b0a 0x369c0e4c24718b1) (w 0x17040a6422d8b0a 0x7244058c0314fe 0x25402380c5045a 0x5fc0ab8860818b)) (q (w 0x20cc425823306da 0x21d43f88da7114e 0x3df4608414d9142 0x22cc008880b086a) (w 0x5345d685c519d2 0x3147aa8bad0d4a 0x16140238067012a 0x2b7c60840478456)))) (q (q (q (w 0x19e45980111892 0x162c37180a308d5 0xd046f78b65126e 0x946558a171086) (w 0x2cc0bc89a30f36 0x2134414885718fa 0x153474c817f108a 0x10d456785510aa6)) (q (w 0x251c1d98622812b 0x27144df40b3855e 0x20a44d18856818b 0x9400f80c50f36) (w 0x3044005827d0166 0x2567aa8095091e 0x10dc46d8def1dd9 0x3dac2a685510aa6))) (q (q (w 0x5fc3fe88b11102 0x2c13e80b2818b 0x3142478c11029b 0x232c4d187ad004a) (w 0x3d5404a883b10a6 0x194c2e180df0b0a 0x3044247854c812b 0x3952062cf55029a)) (q (w 0x10d4062801f185a 0x254453884b02fe 0x170c115858500ce 0x11c5d6868b0ca6) (w 0x11c06f8d4b00e2 0x18fc0a5897c80cf 0x11c03880df03ea 0xfbc5958f04812b)))))) (q (q (q (q (q (w 0x3c72d888a818b 0xcd412d80c50012 0xde412d414d80a6 0x39344ca41c980a6) (w 0x9402980df014e 0x265c445422d8b0a 0x53406288770f42 0x1b7c31e81c9045a)) (q (w 0x183c012801f0d06 0x11c2e1822b01be 0x2547a085850ca6 0x27dc09e406780ce) (w 0x19c4a4868b0936 0x170c11580df012a 0x37c4d98653008e 0x37c36e4067808e))) (q (q (w 0x362a0a6c047012b 0x8b62c280250262 0x3d72135c3011051 0x23476a430193e2) (w 0xf6e71b88f7003e 0xc0403344019096 0x37c4cf4067808e 0xe4a35dc0470937)) (q (w 0x2ac0e64393966e 0x864021803b02c6 0xd641c9827103de 0xf5c03385a10456) (w 0x53433384ed09de 0xea1acc585004a 0x10c0b683939e4e 0xd64592838f0432)))) (q (q (q (w 0x9427684ef07ae 0x53433380670b0a 0x10c7ce809a8087 0x53433380670b42) (w 0x19c2d0809a8087 0xfbc0268e4c86b3 0x1b7c026c1f50c7a 0x90c12483928d8f)) (q (w 0x5b40f786c7077e 0x1a0c1ac838f1282 0x8ac06f85850086 0x168432980470b86) (w 0x13b427783d700ce 0x1232021c14d0cce 0x193c31e8b2b0836 0x16140a6c3d30c96))) (q (q (w 0x11c32985c30456 0xc0413d89fc86b3 0x11c0338487003e 0x1f721c9c35909e6) (w 0xb142d08393063a 0xcd40338a010ce6 0xe4e1ac84f30222 0xc3828025026d)) (q (w 0x92c1ac84f30726 0x7d42d085850486 0xd6603380431402 0x1f7409a83bf136d) (w 0x1aec2d088fb0eb6 0x19cc16280671402 0x2ada1c9c66b0cea 0x4bc1c984ed801e))))) (q (q (q (q (w 0x19c0218585004a 0x34f2333c4f106b2 0x7d413d8391009a 0xefc15886df0602) (w 0x11c2e180df0b0a 0x1a0c27883590ca6 0xd400480030456 0x28043338137005e)) (q (w 0xd603385a10086 0x18f41f785ff0299 0x37c2c286df07a6 0x13cc32980470b86) (w 0xd61158043006a 0x10e3d589cb0f31 0x10c5338997107d 0x612021ca2d176a))) (q (q (w 0xcd409a404d89da 0x16841c9875b0fba 0x19c50084e90d76 0x19ac33a8673058a) (w 0x18f4470413589c6 0x170c09ac1350012 0x37c02386df0ca6 0xd4026839104e2)) (q (w 0x4d2026c0670b42 0x194c2e1804d16f2 0x37c02386df006a 0x260c29e404d80ce) (w 0x8ac2c2804d026b 0x4d2026c0350d76 0x1aec115804d004a 0x10a01ac0350b0a)))) (q (q (q (w 0x7c1df86dd0cea 0x10e16282e506ee 0x7243d489a317b1 0xc9433a8da71a6e) (w 0x10e01280430cda 0xc9413282e50e25 0x1aec01a80431e66 0x1c402385c300ce)) (q (w 0xd606f85850ca6 0xf646278f170721 0x3c62021c0351aae 0x11e21a8591152e) (w 0x193431080651a29 0x132032c297009b 0x299c3d9404d852a 0xefc5da8a7f1082))) (q (q (w 0x19341bb8a2d08e2 0xa4c3b380251942 0x1614021826d04ca 0x1b7417282c51aae) (w 0x10e06f80350cca 0x10c1c7816d1d4d 0x3062021c0351aae 0x19e04682b10bae)) (q (w 0x1d9c6ab804312da 0x1c62c28987006a 0x2f0c3c48ad30eed 0x10d46838a96826b) (w 0x4d440185551e32 0x1c60218071130a 0xdda09ac5af0441 0x38641df83231742))))))))) (q (q (q (q (q (q (q (q (w 0x3dc209bc053130a 0x212c09b814d930e 0x161409a876700e2 0x1c60218053006a) (w 0x4de47b85ad1051 0x72600f80a700a6 0x10c2c28071004a 0xffc0a784f280e3)) (q (w 0xefc1f7837702ba 0x190c33186910ece 0x1b7c36e899f0c76 0x37c02980710786) (w 0xd46ab85bf07b2 0xd46a58d5680e3 0x11c466414f81be 0xc8a023ca9b14fe))) (q (q (w 0x184a023c0471536 0x118404682af04a2 0x57645384351536 0x2fe40d2865703c1) (w 0x572110c1b50106 0x3024110898716d6 0x5763b385a5008e 0x329c113822108a5)) (q (w 0x943b380df02ba 0x3e6a110c08d0b0a 0xabc046822111ee 0x53c06f815d0ac6) (w 0xd46ab8043004a 0x161401289030b0a 0x1d420a7c0351aae 0x2343118453166e)))) (q (q (q (w 0x11c2b18295055e 0x29c09b4047826a 0x8860a7804302bb 0x73c1108047003d) (w 0xd46ab83d90b0a 0x11e0a780710086 0x114c5fc80c10c9d 0x329c2eb829501be)) (q (w 0x10c2b182af0c12 0x355c09a87671812 0x2fe2110c047006a 0x2f8c66f81dd0182) (w 0x193404185d71dc6 0x30241ec89710c96 0x37c2c282210ece 0x11c6ab81350086))) (q (q (w 0xe6c6e34047806a 0x1d9c03380468183 0x11e01a8d57026a 0x11c033c15d003d) (w 0x1d9a023c14f0086 0x2d9209ac0df171a 0x144c18c42218a26 0x215c7bb883e8457)) (q (w 0x79c309422b8456 0x10d44d6817f02ae 0x1e4c3cf879b0f62 0x1eb43d3879d0f32) (w 0x169409a85af0456 0xd46ab899f176a 0x10c038814f008e 0x16140a780eb01be))))) (q (q (q (q (w 0x2b5474f40478086 0x44436f863b0ece 0x277c36e8665065a 0x23da075c0df133e) (w 0x15542bd41359146 0x161409a884b10b2 0xdaa09ac76701d6 0x20400f817f044a)) (q (w 0x147c579408199ae 0x1344040414f996e 0x3e640a787768103 0xf64040885310ae) (w 0x379c65040818b5e 0x20459488d3003e 0xe6c5858a3a8103 0x2a520a7cb2904a6))) (q (q (w 0x2ca40a786a711d6 0x1a9c4ef8ad5003e 0x37c2040c5850102 0xe6c00f8195044a) (w 0x22b4425886119fe 0x161407581350102 0x5640d3803c8103 0x77c148840309e6)) (q (w 0x2340358cdf055a 0x3054158866905ce 0x37c2d782251262 0x4c42c2802507b2) (w 0xf44818766807b 0x1c40238081004a 0xd46ab85850086 0xccc7c082ac807b)))) (q (q (q (w 0xf6410b8ed5162a 0x1b7a021c03d006a 0xd406f82ad0c2e 0x11c1238c7e808f) (w 0x185c4a34047807a 0x13ca038c64d0c9e 0x29fc27a8a5d1d2a 0x384a040c4a50b26)) (q (w 0x212c6ea817f0736 0x161404088ad10c2 0xf6406283e50812 0xf464d80350b7e) (w 0x3ae28f85788103 0x13cc0748bb70101 0x11c0f784a501e6 0x11c464d83e50812))) (q (q (w 0xf644d880c500e2 0x10c01a85af0b7e 0x1762023c03d0e0e 0x1484262866f05d2) (w 0x1c4238804709ea 0x16fc2c289b1018a 0x7bc25280430b5e 0x1c1c01a83d91936)) (q (w 0x27dc5c74043807a 0x37c345814b01d6 0xf401a85bf07b2 0x1de46c68842808f) (w 0x31678988608103 0x39aa079c16d17c1 0x85c7858c9d0c2e 0x23c42e7413587b2)))))) (q (q (q (q (q (w 0x37c2c984f509e6 0xcc6ea82730297 0x186c056808d090e 0xab466f82b104e6) (w 0x3594425414f8b0a 0x444190415791ee 0x566162866909e6 0x2edc33784ef0295)) (q (w 0x108c0ab82b302b2 0xabc2468b37011a 0x185c30a86350166 0x31fc32589010d4a) (w 0x53c10182470432 0x1c463b85bf07b2 0xd42d7803d026a 0x297a021c5850086))) (q (q (w 0xf642fe804713c2 0x11e01e81f5006a 0x1c402384710085 0xd42d7803d026a) (w 0x164c53f890e8087 0xe7c2c28025008f 0x9400f8c7f0167 0x29fc50c41358b0a)) (q (w 0x94059801e8297 0x4d42ff829f0b0a 0x10c01a803d07b2 0x4d602384008167) (w 0x31fc325861711e6 0x29e414f8134829f 0x53c123824b0bfe 0xd401e83d90166)))) (q (q (q (w 0x2ce2c28043004a 0x106c331831509e5 0x29c29383ef13f2 0xf64327864b0c6a) (w 0x10c00f80350b7e 0x2cc01e80eb0bfa 0x91c1258ee08167 0x11c4021801f0c9e)) (q (w 0x13ca075c03d0166 0x2a5427a88d9139a 0x128461b81111432 0x17f42ff83ef073e) (w 0x16fc2d283d90bce 0x10c012801f0b5e 0x18d401a8e4f0b0a 0x2cc238864d01d6))) (q (q (w 0x2cc238864f007a 0x199436e8c0c8087 0x1d9c10f80df0666 0x2ce01e80350086) (w 0x87c05984f112ad 0xd40218767007a 0x16fc4ac8ebe8167 0x10c01a876707b2)) (q (w 0x19946a140eb807a 0x199436e41358dba 0x1d9c06f8c0d120a 0x3ac01e8043006a) (w 0x25642c2802500ce 0x2cc01e83d90b7e 0x10e02180350ece 0x256401281350391))))) (q (q (q (q (w 0x37c2c28767181a 0xf6401e81f50b7e 0x36c2059c043006a 0x193a075ce4f1f1e) (w 0x307c0d841358496 0x7c023839e829f 0x193c30b8471055a 0xefc121824b0c96)) (q (w 0xf41b680b30b0a 0x10c029803507b2 0x2cc01a85bf01d6 0xd6021803d0d02) (w 0x21844d68e9b0361 0xc7c76387c7130a 0x1e941a2811717f6 0xc7c68981b0807b))) (q (q (w 0x6bc6c4884a8087 0x10444440b3921a 0x7fc06f8b250352 0xd40818585004a) (w 0x175c62c40eb836a 0x8f4252867302af 0xabc60480a90c12 0x9441628713055a)) (q (w 0xe6c0bf8387070a 0x7ec0fb80eb1096 0x10c088886110ee 0xd4419803d004a) (w 0x5662c288ad1ba6 0x5643c080970165 0x22ac01a8861126a 0x212a0acc585115a)))) (q (q (q (w 0x2efc0ba88a7191a 0x2ba44c387c712ea 0x20cc01e802502b2 0x161445688ab006a) (w 0x7c1118132807b 0x29c47984c30a1e 0x374c48680b31096 0x14c43082db10ee)) (q (w 0x19ba059c585006a 0x35e4498830f09de 0x2ca0acc03505b6 0x34d443087a5069e) (w 0xd4456803d00a6 0x37c5b785851156 0x5f474e403d806a 0x3ddc0d6831d0362))) (q (q (w 0x20cc3d280b3822e 0x1b0426b833506d2 0xbcc329866f09c6 0xf401a868f10ea) (w 0x3ddc3d241958b0a 0x212c41989330393 0x65416f82db060e 0xd42c2803d0d1e)) (q (w 0x65636e88d2807b 0x79e347869311a5 0x293c3c781bb0fa9 0xf0452e8117144e) (w 0x138c2958a4d0f66 0x126c71183671082 0xd140594219806a 0x87e44682f30ca6))))))) (q (q (q (q (q (q (w 0x261c5e187550f1d 0x210410f87b315d2 0x161410c81950dba 0x65601e803501be) (w 0x2ba40e089871d6d 0x1ecc4878a6e8433 0x79c42083c10432 0x19d4347830f0d26)) (q (w 0xf401a8585032a 0xd418783be832b 0x6ec5fd87d28433 0x20fc3d8897f0786) (w 0x26144c3421f8d8a 0x8ae36285130b1e 0x1e44337848f15f9 0xf0c1df81bb060e))) (q (q (w 0x1b144bf821f0456 0x87c24a8e22843f 0x65401e80350b0a 0x201c04d421f8432) (w 0x118c515422b85be 0x16444e384530356 0x1b144c3803d047b 0xd42c28ae90456)) (q (w 0x65610c821f032a 0x86627184ef02cd 0x5860b084eb02d5 0x19bc27184ef02d1) (w 0xd40b083110612 0xd40fb8db482c3 0xac01482b0843f 0x7dc0b08db50057)))) (q (q (q (w 0x16140e68025006a 0xac10f4161832a 0x19bc27184ef02c6 0x5841878307061a) (w 0x16140e68025006a 0x55c66f402b832a 0x7ec3b38c0903e6 0x1c4c30b897c82af)) (q (w 0x9401a81f71386 0x129455841618b0a 0x5840ab41cd806a 0xac2c28025006a) (w 0x55e0e68095089e 0x1040f9870715c5 0xc241838b4b0432 0x19b433582c505be))) (q (q (w 0x65401e803502ae 0x261c227802b004a 0x2560e68585012a 0xd404a83691265) (w 0x17611e805c812b 0x13cc23e85db0561 0x12942d0812b0ece 0xc2c015805d0136)) (q (w 0x163c27a8311061e 0x2543498025130e 0x17601e8585006a 0x11f402082310561) (w 0x1c1c3898dc902ce 0x163c27a805d1352 0xc443498de3130e 0xac04a868f061e))))) (q (q (q (q (w 0xf401a81f7004a 0x144c3ce402b8b0a 0x243c63c8a111cce 0x65401e8bb50b1e) (w 0x2dbc2c289870056 0x1b0202ec03501be 0x1a3c33784e31c56 0x3aaa04ac05d006a)) (q (w 0x1a3c01e8095060e 0x17424d8987006a 0xeac42c40958b0a 0x26a0abc9630f7a) (w 0x126c04a815705be 0xd402e868f039a 0x1e745fd87be80bb 0x654015805d1056))) (q (q (w 0xa64012815c8057 0x1762c2803505be 0x2564208cd71051 0x15547c2415d91fa) (w 0x3164378843018a 0x5744698cd710ad 0x2c6c3d9415d818a 0x13d454a884114ba)) (q (w 0x16140ae89330d82 0x37c5b78195007a 0xc1c16f830b058a 0x3a6c3ff415d806a) (w 0x2e0442b4137826e 0x11f43bb4161935a 0x337c15888f71b92 0x4dc0b08e9b055a)))) (q (q (q (w 0x2a5423d84f50d82 0x113c183830914fe 0x80c02e801f0616 0x2dbc16f80c502ba) (w 0xf40ca80df006a 0x3a6c19e405d8b0a 0x223445e88590ba6 0x3140ae81d300ba)) (q (w 0x37c01a8b6f05be 0x2540ca8585007a 0xd45b782df018a 0x161401e819501be) (w 0x1644231854a80bb 0x28843d94095835e 0x1554238858b018b 0x289c78c80eb008e))) (q (q (w 0x25457081ad0222 0x1741c7816d1bc6 0x37c01a802b16de 0x65404a89db007a) (w 0x37c5b7816d007a 0x25602e8035071e 0x6b40a58b570a99 0x123c27186c106d2)) (q (w 0x5b404a868f149a 0x37c5b7805d071e 0x177a04ac035007a 0x24dc6f781e7039a) (w 0x3c647138103036a 0x6b4513809d0f66 0x297442c85d31eee 0x21044468809117a)))))) (q (q (q (q (q (w 0x2542aa85510aa6 0x37c01a802b16de 0x16bc038402b807a 0x123c7b58acf10a6) (w 0x1644238866d0cde 0x3ae2f487d880e3 0x58428486b10516 0x9ac42b8b110d9e)) (q (w 0x1f7c414884510b2 0x19d43478f851086 0x163c2c8841305e6 0x1c40128066826f) (w 0x2dbc02e802b026e 0xd401e819501be 0x143a015c0950b0a 0x7ec0fb82fd04ee))) (q (q (w 0xccc10183d703fe 0xd401582db09de 0x321c38381f280bb 0x314447b80a7003e) (w 0x1d9c25283d71a6a 0x13bc196830f0cda 0xd427184d705b6 0x312033c5850056)) (q (w 0x11c42c586b30d96 0x19c57083b9008e 0xc3c36e83351a6a 0x37c16d84ef065a) (w 0xac01a84e309ae 0x2ee43ce4047807a 0xf4023886f10da 0x138c26b80531a6a)))) (q (q (q (w 0x13bc196830f0dba 0x37c01a802b05b6 0x11c2eb83b2808f 0xccc25083d703fe) (w 0x13bc196830f0cda 0x17401a802b05b6 0x161402e85df039e 0xc342528d3500a6)) (q (w 0xac16d84ef065a 0x2c4a02ec0df006a 0xc3c33681590b5e 0x13bc196805d0136) (w 0x129401a802b05b6 0x19c023897e80cf 0xc3c36e805d0136 0x13bc25284d7065a))) (q (q (w 0xb6c01e80df09c6 0x11e01580351a6a 0x271c03d8b7d034d 0x203c0888b1512fe) (w 0x1a4c6f18d77065a 0x2a1c339830f0622 0xb6c69a80470cde 0x37c01a803d0056)) (q (w 0x18742b186248057 0x1efc55f8778806b 0x11e0dc81c3007b 0x1762d18f210c39) (w 0xd5416c88ef1e11 0x1c6092883880cf 0x2565de8053004d 0x30f2062c9dd0d85))))) (q (q (q (q (w 0x397a06fc68f14e6 0xfdc03841378bce 0x219a0a5c4dd09b6 0xa2c37441598422) (w 0xee411d86d505fe 0xa0c3a7415d8776 0x5861c2838300be 0x656261827b11e5)) (q (w 0x18aa0e6c2511ef1 0x122c0cc84c70ade 0xd8c70441998092 0x79e6b2801e839f) (w 0x21ca10ccb27138d 0x125c596421f8b0a 0x9de0e283c2847b 0x5ac4b980fd0135))) (q (q (w 0x18fc03140e181c2 0x18e70880cf01a2 0x3f60b4830d02c5 0x165c2b8857500c5) (w 0x116c1c640638b32 0x289c00a429f8722 0x5cc004800f0026 0x25cc4b7838e802b)) (q (w 0x271a159c16301fa 0x16640b482d98222 0x300a174c5750b2a 0xac415782431d8a) (w 0xc56494830d0b2e 0x7a18cc5751b9d 0x58a18ac319062a 0x1664174831505b2)))) (q (q (q (w 0xf216cc5750b2a 0x92c772403d8aea 0x1934327863f007e 0x7c19a898b0f0a) (w 0xf62ba8597007a 0x24a41598d3d088d 0xabc132827101c2 0xb64070803d0562)) (q (w 0x18c2ca85990ada 0x3bd47ab403d8aea 0x1654031803d0c46 0xf62ba856d0b32) (w 0x15d40bf8acb1ed1 0xcbc22a403f866a 0x386513877880c7 0xace42e88651245))) (q (q (w 0x15d43e587c31245 0x248a174cacb05b3 0xba418ac84f108e 0x36343bc42e98566) (w 0x10ac0258063007e 0xcd417483dd07ce 0xf42b685750a9e 0xc542158062807f)) (q (w 0x15d42a7884f108e 0x1522031c03d0ada 0x23dc051854b191e 0x153c51387830ede) (w 0xf4025840b02fe 0xba60318585012a 0x165c32480151245 0x2c743a5401585b2)))))))) (q (q (q (q (q (w 0x221c1a98f54862b 0x248c33f88b68633 0x2542a78b1d0632 0xb641cc817f0b0a) (w 0xfe031803f05d2 0xfc159804b01c1 0xfe01e806302fe 0x19fc44a8b1d188d)) (q (w 0x18e2c281ff03fa 0x3b7c79b83751e8d 0xe3c4b983150c22 0x4c43981850722) (w 0x18c49183d9001e 0x153c2c280490082 0x16542cc856d0aea 0xb640b9803d007e))) (q (q (w 0x13c6da4015802a 0xf400a80450096 0x36b200ac5990786 0x15d44e3403d82fe) (w 0x10652787d0807f 0x2a3c5678a530f9d 0x125c2a4816d02e6 0x293c3e240418082)) (q (w 0x153c2c2803f0082 0x102c1c040418aea 0x1e8c4918173022a 0x1f1444987ed1136) (w 0x153c2c28873112a 0x1160208575002a 0x4643d78b210f21 0x15d42a78041008a)))) (q (q (q (w 0x31bc01e4041802a 0x1f3a022c1ad02da 0x125c00f8acf1826 0x1f143c887d11da6) (w 0x6c40d6808d02e6 0x542a78585007e 0x4d4198404f8aea 0x2c7c49c4063842e)) (q (w 0x18c00f80e1814e 0x16140278111164e 0x1042ba80150b2e 0x294c13680648083) (w 0x2ed4523404f8c76 0xbec76f87dd0232 0x3c00987a11402 0x18e1ec800907ae))) (q (q (w 0x2c9c61b8045003d 0x15d417d82e5008b 0x1962c280150082 0x11467084c31ae9) (w 0x17dc4a8404586f2 0x15d40328767008a 0x13c03189230b2a 0x15b400a8e3b0b1a)) (q (w 0x1162c280410cfe 0x9c1728d510c99 0x19fc2c68597008a 0x1e42022c0410b0a) (w 0x4646d7879d1596 0x18e04a81ad009f 0xf42c280151c76 0x1882032c575008a))))) (q (q (q (q (w 0x296459d82691e0e 0x1b6c1bc8665065a 0x1742d7863b1526 0x16342cc85970c76) (w 0x24f45da85850cfe 0x540208595066a 0x1eb202ec0651c76 0x6b408c87911446)) (q (w 0x11404a803d00ba 0x15d400a854f0b0a 0x15b4227862a808b 0x1142c2867f0ae2) (w 0x1b5c32640418082 0xfa020c5970082 0x3b4c0a74045964e 0x1965f0801e80bb))) (q (q (w 0x20f444280b30f5d 0x1a4c56e89228167 0x165c31987271b06 0x53e302804103fe) (w 0x189c159cf791075 0xb145da862f063a 0xb644c78b5085b3 0x5b41c7839104a2)) (q (w 0x350216ccb27035a 0x288c44c42e9963a 0xe3c0b682e90f8a 0x153c2c282d905ae) (w 0x15d400a8e3b0b2a 0x2920a7c14f0082 0x1042c2814f0d26 0xcd401e8062814b)))) (q (q (w 0xb6c33784a714d2 0x15d42c282190d26 0x10471d80150ada 0x1b34022414f814a) (w 0x29402080150b2a 0x29401f40418b0a 0x15d400a8e3b009e 0xfe2c280a5012a)) (w 0x161401e8b1d0129 0x11605285750a9e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,139103322218649),(15,1425454),(17,30225580753343826241011726),(18,15033811097),(19,14362787926),(21,1990871),(22,127008761127081),(26,1058470170803470504),(30,12483526683),(31,139103322218552),(32,139104932864221),(33,96211025977366),(34,139103322218611),(35,1013415480080408640),(38,1058441031597645965),(41,1581239),(46,1058448722607939606),(49,64684615736862268113485850),(50,129205166882862),(51,7158160958848662446218),(53,102264984453263),(55,14027415695),(56,1035927976699158551),(59,8929278079547182940186),(62,9298280512273448853643),(64,105565599694912),(69,8117526775161846710412),(74,14362820694),(77,102816283852946),(79,63229099958298),(80,9597050909),(87,11678122127),(88,117659959230615),(89,8929043870378138992692),(95,114910240563337),(96,562985691509088281),(98,75264192587205291147804856),(99,1121529913382019245),(101,8486344547104015622312),(106,2028458857761755621914343507148810),(111,1121529913650462901),(112,117658214400047),(113,9335146993666779160754),(117,20106703297252134850209573165670432802),(121,129205167054875),(126,7969808679346279465096),(127,8117409665079062012051),(131,8929278074049624719386),(133,134156727894237),(153,532372856547274895651708911754),(154,13960159401),(155,128104312660038),(157,129758144512204),(158,1026919683100868776),(165,1035927975759634514),(166,9298212978618190790715),(167,139104530211037),(168,180241),(169,7158165463548002771082),(170,990911227583766667),(171,1135009371148263485),(172,8486367013419199496214),(173,100609676402705),(174,117270416639048001968898082),(175,557135888979211046070353338513),(176,2150183024130998385228195511517224),(183,1282428977981055136912677754346740860418539549),(186,133599051866141),(187,14351864159359312551942),(192,8966176072400452690054),(193,564568668108990981562980106393),(195,12483526811),(196,98410317701146),(202,8966171564952266326188),(203,65289668811875002524770439),(204,564568667149584625152877076625),(207,5792971277609987088524),(228,1008889885857636407),(229,100066027552795),(230,11476500587),(231,1121530462734835865),(232,80273610948643),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(243,129205636915246),(246,14905419600110310195234),(247,873791246241448070),(248,873793445264703622),(249,873797843311214726),(256,107214464712872),(258,517967838250942491),(259,106113409359929),(262,2332724718724998253256490438705158),(264,56630755123222),(265,2028458864109022075338154135601158),(266,10847144912192706764806),(268,963872587053760664),(271,15101091926),(272,9335043359742018125849),(277,1099011912292016284),(278,118209782292633),(279,1035923583082487942),(280,1035927981128999046),(283,1040432130579177617),(284,102816686727334),(286,98414076256343),(290,126455515504777),(295,1139547610426310869),(297,1008911881928704047),(298,68725986902075),(299,117269494229780675877683217),(300,139104865894573),(301,8412544060560386654376),(302,481918149437112331),(303,10994520702001000833034),(304,6510215197),(305,94012204007450),(309,9150449853955188408377),(315,15101075609),(316,837765199746654346),(317,1053937981860438154),(318,1053944578930204810),(319,1053944579064422538),(326,8670987639222433071242),(327,563016481593196641),(334,30225580753343826241011729),(335,102815746982031),(336,9187519003380608991376),(338,15906201707),(345,1053942375611023402),(348,102816284008621),(350,102264245534735),(351,8966144543353965183130),(353,1121529363625869485),(355,2028404386284037923462673126735878),(356,788208004142424090),(358,1035952721415782575),(360,11289668611578937106450),(361,757653760826863226768471777298),(362,282270278373146871828672757766),(366,102816485163155),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,1089973376486105234),(378,282270278373169389826809610246),(380,112434676557185976996888658),(382,68915671624570731549229206),(383,68725651284021),(384,16980467938),(395,136904701575352),(403,1121523315237912727),(405,1121499123834757255),(414,30225580753349874091950114),(424,2028399433919380983149711151349784),(425,828762940777127962),(429,1094475326912929942),(430,100065222246415),(434,564568667112772208396558631065),(446,824242854582894678),(448,34760307077106081101725702),(462,68915671624572380950904982),(465,626472924476840515309997293762),(467,133056007389270),(483,106115221397649),(493,12282306619),(502,129207784546445),(510,1094477526070321287),(514,126458200129735),(515,117661167575174),(516,126457260597382),(524,1139540462124204226),(526,7416487435122425118868),(528,517961787648368651),(534,2312358120432929795938135138451462),(540,517946396431958042),(541,837749804301860878),(542,8744797146709144993927),(543,13691871370),(545,11409670190),(547,68915671633577930871070874),(549,5838684185),(550,129758144512209),(551,16376553667),(552,129207784546474),(553,12483526670),(558,1022419930287661190),(574,65288783350142316842197135),(576,8412728724089973784721),(577,76473229087284363452235929),(579,11745288327),(585,1121529913381675189),(591,616564265674340709086543667369),(595,117661972979858),(596,133055135768722),(597,133055269986450),(600,112434676557185976996626482),(606,102815746875531),(607,1121529362283692178),(611,564568668108990981562980049041),(618,53332488675354),(619,1121529912375042229),(627,124809670983889),(639,1058444880022667402),(640,6510272537),(646,563016481593163832),(647,8965991420967171367046),(651,8486466123397393989648),(652,8634112177563386011744),(653,2434136767347830231678982132613144),(654,15772483757),(659,9187505488733838868674),(663,63228831522838),(664,9187505488733100589209),(666,7896071217903967928342),(668,1121523314298642585),(669,8929188007554702639126),(685,14832771169),(688,68723839295538),(689,130304208887976),(690,1089997559567147030),(692,76171514168240765634838608),(703,1121523865665069209),(704,133603213631642),(705,138553297805468),(710,8966144558197707735208),(724,194620672491619),(725,194621209362531),(728,1099011914909532372),(729,16242229475),(730,16242262243),(745,138550948364302),(746,56630687973431),(750,8966176092740612628618),(751,8117405149934361149586),(752,1040455773099253929),(757,614088083216596963906486075542),(758,129207784399018),(759,1621361843598065704),(761,1040455773099319471),(768,1094503914618151085),(769,1117020816129196200),(771,936849339149656214),(773,12953493657),(775,70730573000523566361731244),(776,73449143448125039587704966),(783,1094477526070386822),(785,9866182799),(789,8412728724089638240425),(792,37480722140563735033741346),(802,9298276034515498795176),(810,16711950537),(812,517972784442589210),(824,52896887902249042893193350),(834,297140974714950986839901093940),(835,136904700600412),(836,564568668109027014758045581457),(847,1135043461982863540),(848,1117027414004367540),(849,1135041812513849524),(850,1135043461982617780),(852,136904701509741),(870,1139547609419407541),(876,810742502202146831),(880,9335174031759432679633),(881,14351864145614343323654),(882,563016481592983602),(883,14499438098204019736582),(884,14315123789751604543522),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,1121523313359052973),(889,2269453),(890,1044962122311065775),(891,10220333918252827754502),(893,1103480874954039442),(894,15101075613),(895,2515266397298923014271456770277404),(896,14499591248083033849922),(897,3187043),(899,129204361502859),(901,73450914538226897512505494),(905,1035927981598785704),(907,282280554095039643588122443794),(910,14832836802),(912,9150404784419448447030),(913,70727547518295754155122775),(914,2028448957264014187361744988487686),(915,16980541675),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,1044962122311319761),(921,118477903405421912725274630),(923,1933513),(925,8412526041763293757582),(927,80273610948709),(928,1035908187906162790),(933,1089951383434608754),(935,262473513392659557448776220682),(936,54407565547911714012545164),(938,12953264273),(939,1040455773099180175),(940,15503794321),(942,122407429021691294629068866),(943,8486322025257118072966),(946,1053922586415644778),(947,15705358563),(953,6241755206),(957,68915671624570731414888598),(970,684627416971264024),(971,1058474020705149137),(980,810742502202212376),(987,47834259341382),(988,1040432681274515591),(1003,16711811273),(1006,819735405792378934),(1008,837749804301860922),(1010,864771402066083904),(1012,8523350641186648252554),(1013,58830785011792),(1015,963869287847886934),(1017,1008886590141939808),(1023,1116992773347090480),(1025,1135035756072149085),(1029,1135006073687965820),(1034,9187505475537685831852),(1036,586851588373342892506077077646),(1037,1139532215182966941),(1038,15772287149),(1039,563016481593065532),(1040,123160135016604),(1042,1121523315976642774),(1048,59848248285541806252294279),(1060,9150548933144977547322),(1085,5838954521),(1105,15772000271),(1113,1053941280395296874),(1117,15570051160),(1131,68916667748755110045745304),(1133,483350),(1134,102816283287577),(1135,1094503917638443206),(1136,8412692696941886718105),(1137,129205167079599),(1138,100615380738099),(1139,1058448728514674830),(1142,136903694557337),(1143,828762948495417479),(1145,133603213631658),(1146,15839617219),(1147,483342),(1148,1094503917571096749),(1151,1135043461982617785),(1152,127558785491078),(1153,15772016813),(1155,3691192334),(1156,2515308499047396165929477815418908),(1157,1134990677303287855),(1158,68723839295544),(1160,1121523864993988761),(1161,1139513522142937256),(1162,9187505475537820049579),(1163,139103993348298),(1164,9334921798841869369497),(1165,136902151102636),(1166,963850593868234838),(1167,1134987379708313724),(1168,2028448957264014187371642338213922),(1170,127005875364010),(1171,16980582593),(1172,2072805),(1173,16980418780),(1174,96218878427275),(1175,129204697268392),(1176,1040432131183337622),(1177,1121530462063755417),(1178,9150593972441799458873),(1179,14315123807345938333762),(1181,58639802166859630468505734),(1184,12550815883),(1186,129205167055014),(1187,1049465169229766826),(1189,1094504467595583658),(1190,1094503917571162290),(1191,138550948528252),(1193,102816686727207),(1194,1121529363961831649),(1197,100616656707630),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1058470169796780170),(1202,1008885488549625936),(1203,1053968771003842607),(1204,9187451394952519974969),(1205,15503745190),(1209,116560246309013),(1210,123155772080155),(1212,102816082436235),(1213,1121529912375025817),(1214,136355281420456),(1216,842274297670213779),(1217,1777865),(1218,12953297041),(1219,138553498763357),(1220,1116994424628682904),(1221,35737886384145),(1222,1135035761374363817),(1223,102816753819802),(1224,1026944424327389378),(1228,9150639008432972570679),(1229,1116998270905163831),(1230,9150639005139001606187),(1231,139104933011676),(1232,463901001343385614),(1233,544999333096251417),(1234,1116976280136294497),(1235,129207784136843),(1238,66524816007216),(1239,139103993348266),(1240,15772262545),(1241,16980344949),(1242,1053968771003842574),(1243,1116999922856960055),(1244,1117027414004408500),(1245,139102986346675),(1246,1139477232688496696),(1247,59380809031727),(1248,138548935098415),(1251,12483526678),(1252,1135035761441079388),(1255,1117027414004564148),(1256,1094503917570916527),(1257,102816283836459),(1258,83568722632727),(1259,7084252354570109820987),(1260,136903694672041),(1262,9187505493132019597506),(1263,1116998273120706712),(1265,73450729886136376067539078),(1266,8486326530506415587462),(1267,9298280542513307254996),(1268,1062978718702846090),(1269,1094477526070509718),(1270,1094477526070542490),(1271,9335110972568355045570),(1273,119311374540934),(1274,133605831188693),(1276,136905573990569),(1277,8966176093294126874824),(1279,1040432130579177622),(1280,1094498968359362743),(1282,563016481593032760),(1284,30226244881179669325561862),(1285,309521583517061521460642988061),(1286,127007620407462),(1287,1099011915513651410),(1288,68723839270941),(1289,842236909710966871),(1290,16711999696),(1291,106115221397657),(1293,247614305056154502556540813318),(1294,8412728726838417309849),(1295,1704041),(1297,7181402141),(1298,134702725243050),(1299,213009),(1300,62871522074282909435568268),(1301,68725986902042),(1302,9150593966942228054066),(1303,385050),(1305,100616656593031),(1306,1058470169796796555),(1307,1171478),(1308,1121530463540412625),(1310,68725987016733),(1311,68727262249057),(1312,2535598340523962938990802953183298),(1313,63228831531095),(1314,8597223194669492920498),(1316,48384350666807),(1317,222108463186019),(1318,1121529911972421813),(1320,1121523865061089449),(1322,5838921754),(1323,127008761110697),(1325,6510280777),(1326,138550948364315),(1328,56630755123282),(1329,14831853656),(1332,116010826260627),(1333,1121523865060974759),(1334,1121523315976634537),(1336,1040455771153162409),(1338,47832514355250),(1339,1044962122311319752),(1340,1094477526137757862),(1341,136905574113496),(1343,8389402704),(1344,14563418204),(1347,1121529911972389045),(1349,9298276039463033012434),(1350,6174687261),(1351,810742502202245148),(1352,5838954551),(1353,139104933011692),(1354,8389402712),(1357,1933393),(1358,73752592536779443454320793),(1360,900812295659192457),(1361,123709622329528),(1362,9298276040561604960416),(1364,56630687957006),(1367,15839584425),(1369,14026547288),(1370,139104060317793),(1372,134698295296056),(1373,14462706768234112671750),(1374,16980467932),(1376,68723839295535),(1377,101167352135815),(1378,544971292731039759),(1379,1062952328142102668),(1380,7181320251),(1382,66497229585940075653529739),(1383,7181402194),(1384,8117346601489736564881),(1386,127005942538415),(1387,16980345037),(1388,5838921742),(1389,5838708761),(1394,5838921757),(1395,133605831123122),(1397,8929061901822569136274),(1398,123314123386405014953541657),(1399,123617277192009961460531234),(1400,1121523314097250473),(1402,2028456387322249135360833805762570),(1403,8389484573),(1404,1040438178900009135),(1405,139104530170069),(1406,8389279773),(1407,463924643125338182),(1408,32040297801453765893636102),(1409,123616539322239865447612450),(1410,8486322025257118032006),(1411,8965919329282165276698),(1412,1121515066753458342),(1414,1121529913382019285),(1415,3689745179342975287318),(1416,794701),(1419,63227824889878),(1420,63227824889926),(1421,3691200537),(1422,63228093325338),(1423,237582),(1425,63227757641747),(1426,8965991420966634496134),(1427,117659959230487),(1428,138550948364335),(1429,1026937277300359313),(1431,563016481593196636),(1432,842257796472168470),(1433,66498742309027761852973196),(1434,1094498968627724434),(1436,1089994264790581329),(1438,63227824889881),(1439,247614305093043486554576797702),(1440,9150422813657874776121),(1442,30226355602178159979806743),(1443,1062978719844114637),(1444,76473229087284363116740802),(1446,9597173830),(1447,623996742166823858302160109778),(1449,1139531664554631322),(1450,13429788190844796895306),(1453,626472924513743009007202222264),(1454,127008761372873),(1455,48384350699527),(1456,1094504467595583690),(1457,13282200732404309229640),(1458,1139531660124684344),(1459,9335079443521531822237),(1460,1035930174715650106),(1463,139104530170037),(1465,15089733908562725429258),(1466,114357598847068),(1467,1090000866960703602),(1469,1359887),(1470,1269782),(1471,63229099958331),(1472,68723839295536),(1473,15503851721),(1474,116004383023126),(1475,136902150979737),(1476,76171514204268464082493656),(1477,1135044011537137865),(1478,139103993299117),(1481,139104932823221),(1482,9335174018565091754189),(1483,833234658661392472),(1484,1089973926376145066),(1485,1135044011537080521),(1487,8929093420972244148338),(1489,1058470170803527819),(1491,9596780566),(1492,102816619602074),(1497,7158178974346683564166),(1498,1116998272919207993),(1500,68727597703193),(1501,1094503917571096746),(1503,7181402138),(1505,6510313489),(1507,66524816048153),(1508,15089733922307694616582),(1509,68727597441077),(1510,117269494144196338226946082),(1511,1823994135250690054),(1512,8412728729037172129949),(1513,35738087759897),(1514,73450914551752539801723033),(1515,122105197422654854925770786),(1516,819754099772031030),(1517,819734303528853558),(1519,96218408689799),(1520,129205167055002),(1522,119311374639250),(1523,6715299437806151417870),(1524,1044962122311000233),(1525,893009),(1526,7181451306),(1527,1058470170870497418),(1528,129207784259722),(1529,106114214789273),(1530,106115020095641),(1531,136355281420461),(1532,990879889489027212),(1533,3691225113),(1534,73146838206245638688153714),(1536,127005338452137),(1537,1026919682631073959),(1538,1425467),(1539,522480785270726711),(1540,127005338247303),(1541,1103514962096447634),(1543,7158178969947227742342),(1544,8966135548799832473746),(1545,129205167054990),(1546,1040432681274695830),(1547,7158124910807975280774),(1548,127555094290574),(1549,8523413684433464967302),(1550,599232499111769452597506064552),(1552,522480784532529207),(1554,517946396499173414),(1555,129205704016046),(1557,127008760782983),(1559,136904701657254),(1560,860241),(1561,56523075042764573104979992),(1562,6899915550115495207051),(1563,385046),(1564,4381495706021814894946548746158214),(1565,48384350765111),(1567,129207784284330),(1568,129207784399021),(1570,163425616307353245215308726278),(1571,1089970077414260850),(1572,837768498281513018),(1573,1026919682832433320),(1574,106665178685610),(1575,106665178685613),(1578,864790096045736000),(1579,9298276039463032791218),(1580,138554170474668),(1581,1116998273120755879),(1582,1040455773099180166),(1583,1094503917571063974),(1584,1035945574924869696),(1585,1094503917638443174),(1586,9298203951079246626982),(1588,121510397894802),(1589,139104865796269),(1591,102816082665626),(1592,102816753819818),(1593,8412557569709195894923),(1594,1121496924475957398),(1597,1044960472976752834),(1598,1008908581582118970),(1599,16980467944),(1600,7181303878),(1601,7181303822),(1602,13355270158),(1603,968374537145409671),(1604,6510280721),(1605,8121000024),(1607,30226355597674560419545094),(1608,101716571005070),(1609,1058470169796796554),(1610,136902151053472),(1611,123709286932626),(1612,127008761045127),(1613,96218610016391),(1614,873799495061987494),(1615,873799495061987497),(1616,16712040679),(1617,129207784300717),(1618,6752183906659150979086),(1619,130303873360038),(1621,1053944579802652841),(1623,15503990985),(1627,1121512868468334737),(1629,963886882651439303),(1630,1121523862846480534),(1631,56221839824645732097507474),(1633,8744815164959368052930),(1634,35737819283481),(1636,9150422813659485626426),(1637,9150548930945954291766),(1642,57181517570086),(1644,138554169589835),(1645,1040455772025577647),(1646,8929233021562488823895),(1647,11745411211),(1650,76472675432724834878128272),(1651,128104850071694),(1652,138555177124009),(1653,3154329622),(1654,139101241450653),(1656,73450582433781526690152601),(1657,9335079442971776008373),(1658,106114214731921),(1659,129204361732238),(1660,9298276039463032750258),(1661,73146875099735434166681735),(1662,824258249557745814),(1664,517972787999858726),(1665,128106460790951),(1669,1067481767030939814),(1670,129207784399023),(1671,4929100957977402469016370397888576),(1672,11745214503),(1673,11744370703),(1674,14027415690),(1675,16711811241),(1676,53331280142350),(1677,1925349),(1680,229),(1681,1135033558256771143),(1682,1121521114201645228),(1684,96218408681606),(1685,101167351849095),(1686,133605830647955),(1687,8560307181377647337536),(1692,9298122849998177460310),(1695,1089973926577488042),(1697,1053945129088696492),(1698,968375087236792473),(1699,129208187379883),(1700,76171477315281164759933111),(1701,16980345005),(1702,63779392733271),(1703,1089956881395236911),(1705,129757943177421),(1707,124806650757288),(1708,8412557571359201657000),(1709,1135009370880311383),(1710,1135041812513841332),(1711,1116978477884440669),(1712,9150675031733708955702),(1713,16711999683),(1714,129205636915375),(1715,123615100178949695544115210),(1716,1094477526137757831),(1717,68915671629080378624761991),(1718,544998782669103126),(1719,8486466149785136529422),(1720,136903225057464),(1721,8523422700428678496424),(1724,1040432681274720431),(1725,8634040080387332194393),(1728,56631426211878),(1729,15839289450),(1731,517946396499173398),(1733,824254950418882710),(1734,483345),(1735,1026919682631098536),(1738,1121523315976618184),(1739,53331682877454),(1740,1139547611231748280),(1741,98967791960232),(1742,1139547610560274605),(1743,1058448729051619497),(1744,63227757641750),(1745,8929233021562958790748),(1746,7158178974346951868550),(1747,1008905284121591904),(1748,66498447125093785481150608),(1749,139102986379445),(1751,963872585039691799),(1753,1053942373731975182),(1756,69823878640316193571020950),(1757,13087752347),(1758,4966629423),(1759,56630687907887),(1760,47832514355238),(1761,136123914136696357036982884273683326713862),(1762,1121502972125503657),(1763,35738154885145),(1764,7932973744041330139274),(1765,1103488573884522677),(1766,1237039),(1768,14942159963120948363279),(1771,7158178969947429101702),(1772,133050571571215),(1773,16711983320),(1774,581901642305997168734142685359),(1775,15101075601),(1777,138555110088899),(1778,1099011913835569335),(1779,1067480117562171565),(1781,8929061902373466005673),(1783,8120967241),(1785,6863017558368784269427),(1789,7896048723000072126550),(1790,282280555275775397087943393307),(1791,129207784300683),(1792,100617059156103),(1796,1121530462734844057),(1798,8671019180364488376514),(1799,9298280538115260866731),(1800,15839535249),(1802,96211294445594),(1803,1139540460647653546),(1804,12953297049),(1805,11745411087),(1806,117659959230478),(1807,7181443101),(1808,123708011643037),(1809,1121529912375124149),(1810,11745443879),(1811,14351864157160289263626),(1812,757657087291571744494617780242),(1814,1139512972722692265),(1815,128104850071567),(1816,1094503917570973871),(1817,15905677354),(1818,292764215704494102),(1819,483375),(1820,1237009),(1821,15101305025),(1822,12483674268),(1823,64684246648835860362362935),(1824,7969817691493806317718),(1825,136349106503695),(1828,100617059377291),(1831,16980467920),(1832,139104060448925),(1833,3154460710),(1841,8117382631936224346265),(1842,16711688373),(1843,1116992773616238712),(1844,11207565354),(1847,563016481593024562),(1848,15503851689),(1849,12550815766),(1850,8929174493463661822102),(1853,5838921775),(1854,391858802280054798),(1855,101167352111239),(1858,11745411094),(1859,65288783368158364753363089),(1860,8928908745346887721017),(1861,1269807),(1862,68727195131991),(1863,130304678666394),(1864,63779392643122),(1865,47834258948118),(1867,9187527987488173162550),(1871,1425430),(1873,7674750842310646415500),(1874,1425434),(1876,55616380669045303061651592),(1879,247725470584586255),(1880,102815948292142),(1884,68727194968093),(1886,3691372569),(1887,1425423),(1888,544983388030165042),(1890,13960061099),(1891,123154966773782),(1893,8597191663976556691608),(1895,102816082665614),(1896,117659959230511),(1897,5838856217),(1898,100617059377294),(1900,1139547609419391129),(1901,100066027552782),(1903,9335174031210079502548),(1904,101167352037423),(1908,9335079438573729497245),(1911,7674633752569162375303),(1912,1139541007517171728),(1913,16617114680374698255545491563479261207),(1915,824194469963718682),(1917,53332220239894),(1919,15571148995),(1920,9150404794861318774800),(1923,14832722058),(1924,7158165463545855164550),(1925,100617059385513),(1926,136355214311597),(1931,1425563),(1932,1134986277444886544),(1933,91812375379982),(1935,385053),(1938,119305401016349),(1939,1171482),(1941,9187451429043555442842),(1943,63229100089386),(1944,8412557569709867106472),(1946,252231818991026191),(1947,1094498968627798197),(1949,8117346603139205382289),(1950,10470252679),(1951,1058470169796780186),(1953,6899861494274374975636),(1956,1103507265045233832),(1957,12483518599),(1958,102266795638811),(1959,128108541304966),(1961,4381495706021261492624337325392006),(1962,133603750527158),(1964,9335079442970366541992),(1966,139103993348300),(1971,1053956674497667238),(1973,6174687291),(1974,1008906382290845792),(1977,56628540203050),(1978,3691192337),(1979,3959873561),(1980,7248633898),(1988,1053965464550211610),(1992,960679253106959632739512737826),(1994,15839502541),(1996,7181443089),(2001,7158178969948368552070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1144678e8910d5 0x38ec0a78041007e 0x112c04a4015802a 0x2c9a01fc03d0b0a) (w 0x18c1c2811111ca 0x1e443cd8399035a 0xf42c2803f0f3a 0x3b5467e8c02807f)) (q (w 0x29c0888333003e 0xb140d68829011a 0x125c32f8ae5163e 0x10601e88550f7a) (w 0x37aa022c3991c29 0x30843dd804f86be 0x20aa031c7d1151e 0x21ac62a8c21009e))) (q (q (w 0xf471e8063008a 0xfc36e86750082 0x544958585012a 0x1160228c04809f) (w 0x4440928cfd0f76 0x161404a803d138e 0x168c213816a80c7 0x1dc02384831692)) (q (w 0x1a74187806310ba 0xf402789bb0622 0xfc36e86750082 0x544958585012a) (w 0x1f445bf87ce807f 0x27c4294041808a 0x18ec03b804110aa 0xf400a86df007e)))) (q (q (q (w 0xd4a01fc585012a 0x169432d4041866a 0x2340538442808b 0x13e24084c6808f) (w 0x18aa031c563008d 0x7d40fb860f1eaa 0x211c4df8882813f 0x1a4404f8e3c814b)) (q (w 0x1b7c36e86330c7a 0x53e01f80151256 0x1dd216cc48b098d 0xba60d68125144e) (w 0x24ac31f8b6f0b19 0x53c01f8585002a 0x18aa01fc0150dbe 0x167c09a414f8c7a))) (q (q (w 0x86217dc3c3077e 0x9dc01f421980a6 0x161410c803e84ef 0x16a432d403f84ee) (w 0x12dc2598a430433 0x1bac39e87430ad6 0x3dac21884370dc6 0x5fc24b8ac90a9a)) (q (w 0x47c3c9879f0f5e 0x1b1446d81230232 0x25401f818d0b12 0x21ec04a42778b0a) (w 0x18c73e43158b0a 0x1eb436f8ac9086a 0x2dbc495858d171a 0xc543cc83db02fe))))) (q (q (q (q (w 0x5413b8585012a 0x9dc4ea88da84ef 0x21aa13bc585012a 0x3cd41de43159b8e) (w 0x312218cc33f0362 0x6f479d8ed51726 0x5b404680970eee 0x30dc0d681b1003e)) (q (w 0xc64414803f002a 0x16143cd8daf1086 0x2d045b2432384ee 0x210c1918cc910ae) (w 0x161413b8095002a 0x4213bc03f0dfa 0xa5404481630092 0x68c0d4800b01d2))) (q (q (w 0x26e41f481050bbe 0x21402740118d42 0x5449581a919ca 0xc8e01f82770372) (w 0x60a192c0151a95 0x24ac052863d1322 0x1b7434886df0c4e 0xfc00a82770372)) (q (w 0x7c10d8d0a865f 0xcbe00a86df065e 0xcbc2d78bd51821 0x339407d8c970b0a) (w 0x1a4401f82770372 0x2872197c0150dba 0x9dc00a892b0c7a 0x168c23889b486a7)))) (q (q (q (w 0x7c05280a706a6 0x189c3b38c110c1e 0x1a4467280fb192e 0x1614192858d065e) (w 0x6e436f86dd0022 0x54495803f04ee 0xcbe00a86df0c66 0x13c04f80a5003d)) (q (w 0x2fe4035404f8c4e 0x115c22f80c9034a 0xcbc0248633009e 0x4434883250b1a) (w 0x5449586df0dba 0xfc13b81b90b0a 0x36ec34e83228023 0x7ec73181030dba))) (q (q (w 0xfc13b81b9002a 0x26444768200809f 0x6e429b85a31256 0x1b7434b803f04ee) (w 0x352c0278011002a 0x339c00f4011802a 0x13e24b85d4807f 0x1ae4958f591e61)) (q (w 0x6c461b808d007d 0x91c11c8b27007f 0x27e00885850496 0x90c052cb7b0361) (w 0x27c5288b270d86 0x2e4c03588ed0b0a 0x29204fc0150022 0x16141b08243164e)))))) (q (q (q (q (q (w 0xe8c3b340c98a6e 0x3b7c2278d9916b6 0x5449585850d16 0x9c59385648403) (w 0x9de2fc82470472 0x9c11c8c3712b5 0x55407043238aca 0x290c3d540e1923a)) (q (w 0x7c07081190f5e 0xcac11c82e3042e 0xc8c0888b2718ea 0x14dc2968201002a) (w 0x3242c2801109ea 0x277431c85b481c3 0x24ac0708eff14ee 0x80413b8533002a))) (q (q (w 0x13d429b80c90a5a 0x5436f85850022 0x545c9806b013e 0x32441bb409f8022) (w 0x377c1df8623061e 0x26e0298d430136 0x5449582fb1eb1 0x246437e809a8193)) (q (w 0x27c00880c9077e 0x2e9a04dc0150dba 0x9c08382b1024a 0xc3c035835f0486) (w 0x3867bc88828193 0x54c0138a55020d 0x5b412880c901c2 0xe3c6a1838d1282)))) (q (q (q (w 0x1b7c31386dd0022 0x2322064c585002a 0x3867bc88991d22 0xe44083cf0b1e2d) (w 0x26ec07082511732 0x24ac06482c51eb2 0x19d436f86270022 0x3262c280150dba)) (q (w 0x2e641c8810700d5 0x5436e8011144a 0x35ec59e87ac81c3 0x41e46588991192) (w 0x1b7c31381cd01c1 0x27c0648015020e 0x32600a8abd0b0a 0x19cc3ee82c51d81))) (q (q (w 0x21cc42e888b1402 0x241eb800f0026 0x49476d40e187b2 0x41e0538027186e) (w 0x54e58f8ad90f75 0x26e00a8abd0135 0x5561c686650bd9 0x29c21a8e7d0a99)) (q (w 0x8067bc8788839b 0x384348814f0dbd 0x24ac36e869300d6 0x27c064809b002a) (w 0x546a585850022 0x561b187b88023 0x1892035cd8b0ef5 0x26e13983d907aa))))) (q (q (q (q (w 0x103c397409f9aca 0x3863298b8a8193 0x53e65084571429 0x3a617380e91261) (w 0x214213bc57715f5 0x92171c8530b4e 0x323c27042fb8e26 0x3184236846f08f2)) (q (w 0x218c04680ab0ef2 0xc8e42f80170fc6 0xc963198b471eb9 0x1eb214ec2bb0539) (w 0x3d62197c8990896 0x22bc14e43539256 0xd663c3887d0ff2 0x16dc45a8d4d1125))) (q (q (w 0x39bc3c7436b8b7a 0x92c6ac436d8f1a 0xdd62e083310666 0xdde029833113be) (w 0x35c436084cd07dd 0xe4e0028cfa8707 0x280459a80f10b01 0x994156439985ca)) (q (w 0x55c1dc439f8446 0xece09683928747 0x30ba1edcb0d09cd 0x8621f3cc031aae) (w 0x1bac50487430cfa 0x2cd210cc437086a 0x2fb43fe440185b6 0x1f3a211c1d503b2)))) (q (q (q (w 0x1bc438944279f32 0xa7a221c1f504ca 0xabc2218989036e 0x316413283c3077e) (w 0x12f4056429f80a6 0x99415682af0062 0x34843058c4a8887 0x1db421387c6889f)) (q (w 0x6dc2278e2f163e 0x1b141e18443053e 0x14c4d28f6c884f 0x24543894427884e) (w 0x14c2138ce90be2 0x109e362829f1a42 0x20cc3d289751635 0x2ee428687ae8887))) (q (q (w 0xc3c11584431cce 0x348402988151896 0x109c0e089850bce 0xa7c12583c3066a) (w 0x17c44a3422b8d8a 0x14c11582651312 0xa7c1e184270382 0xe1a0e0c3bf0d8a)) (q (w 0x2b3a115c38905a6 0x353a14fc5590922 0x30dc08b87af036e 0xf0c4118053107a) (w 0x45c61b8822836f 0x1d54029883d0f5e 0xce40f641b7836e 0x105423980ea83db))))))) (q (q (q (q (q (q (w 0x164c1818289096e 0x368c1de86b30d6a 0x162444288010772 0x1ebc289886b069e) (w 0xc6c14d8f7881d7 0xad415b86ff05ee 0x18cc4648cc50772 0x20041bd86df0c4e)) (q (w 0x23442ab854f116a 0x21ac411833f0aaa 0x2bb452d42d3836e 0xe545eb86ef0e5a) (w 0x33141dc82b5056e 0x154c1698855067e 0x22d444288010aa2 0xb4e0db886b1046))) (q (q (w 0x1bbc10582f70635 0xadc50a872f1186 0x14442388473056a 0x33141dc88cf0a16) (w 0x2004075858f0b22 0x208c19f88b5110a 0xb4c0db886b0f5e 0x2bbc576420b8f5e)) (q (w 0x367432842d3952a 0x13d437043958c7e 0x16442c986970a9e 0x23441ca84711656) (w 0xee462382b705a6 0xcd41ab8361077a 0x22dc45a88851002 0x6dc4358823110e)))) (q (q (q (w 0x33742888dfc85a7 0x163c5678bbf0a16 0x1b7c620854f1192 0xb0c31f85b3183a) (w 0xb4c2c488b5188e 0x6dc58880eb119e 0xb0e3d7820b107a 0x226c2f7829b19a9)) (q (w 0x189c24f87491ef2 0x230c3288ad70e02 0x2cac2a7855108ee 0x1a5c2c7859314ae) (w 0x1afc27a85b51192 0x22142fe89d918fe 0x2c4444388b7116a 0x21ac41182b7119e))) (q (q (w 0x26fc37f429b836e 0x1c9c2c788c90aae 0x1b3434c863109ea 0x200414d82c305e6) (w 0x3ac46782d3116a 0x1ebc105883d1622 0x208c15b82b511a2 0x1d7214dc1b710d6)) (q (w 0x2bb42c785930aa2 0xee41a38bd70dde 0x200415a82b70536 0x208c58888b5110a) (w 0xa6e0db886b0f5e 0xa1442a89530545 0x6dc4358823072e 0x154423b872e850b))))) (q (q (q (q (w 0x2c44576858f0b26 0xad414283ba8547 0xa160db886b1046 0xef41dc8aef0535) (w 0xa8c40086ef068e 0xb4c1428885116a 0x20f407588cf1622 0x6dc43587af0416)) (q (w 0xadc1a583bc81d7 0x21ac3d7882301d6 0x51405c40eb836e 0x11ec15d8c891316) (w 0x6dc43588230132 0x2663d780eb0f16 0x2644548ed3074d 0x2f3a04cc8230f5e))) (q (q (w 0x29c61b81af0246 0xe945eb85851136 0xef41dc801111a2 0x208c45a88851002) (w 0x6ba05cc1b710d6 0x29c61b80231de6 0x221440085851136 0x6dc4358823116a)) (q (w 0x21ac467834901d7 0xb620a2c0b9036e 0x1a8c2a7878b07d2 0x234417982ff053a) (w 0x51400880eb1c12 0x221440080b9066a 0x208c44388b7116a 0x2e604c81b710d6)))) (q (q (q (w 0x5e40d680db0a99 0x26405c802481b7 0x641bf82d48133 0x52418e80590606) (w 0xd1448389a3035a 0x662898885022e 0x2644bc81510f15 0x1d0c1fa85aa8173)) (q (w 0x24c37186eb126e 0x32043c584ad011e 0x11c424589911906 0x22dc45a88851002) (w 0x289435f408f910e 0x262049c27318e2 0x1f440b883a10592 0x1f44050885511a2))) (q (q (w 0x37640d740a190aa 0x5161cd838681d7 0xf0c05081bb01d5 0x51443586c506f6) (w 0x1cdc20c864c8143 0x23220dbc88701d7 0x6dc31386331ef2 0xcb2050c0a111a2)) (q (w 0xe6c0c441b786c6 0x1ac623885519fa 0x362c00888d1116e 0x626029886b0132) (w 0x82e24c811f1d25 0x189c314808f0c99 0x9cc4648f7917da 0x44468809904a2)))))) (q (q (q (q (q (w 0xe440bf885502f2 0x23e0b6817f10aa 0x11c42a82510289 0x14c0c4886b1d9e) (w 0x44404687af107a 0x6b40d7844b14aa 0x1614468889b011e 0x2152047c0990022)) (q (w 0x189c5bb40a18142 0x2efc7bc854f0aaa 0x94405082731192 0x28604788a90132) (w 0x2640d7808d055d 0x298c0d040a18142 0x3aa423e80bb09ea 0x22a4050816d0222))) (q (q (w 0x1d2c07d81b5011e 0x6c404c80ab0152 0x2ae04c82af011a 0x28405dc17f10a9) (w 0x5b419082c5071e 0x28dc04c82b10406 0x2ea405d41458142 0x51441e8ed5188e)) (q (w 0x2840b68099146e 0x320c5f58f78828b 0x23dc42a82731192 0x2ac12881450356) (w 0xb02055c0a10132 0x1c544c78c470466 0x48447b8bcf10aa 0x26414c88851002)))) (q (q (q (w 0x51605081ab02da 0x51441e8d8b17f9 0x4441dc83bd0512 0x6d45cf886b0132) (w 0x5163c580ab066a 0x2ea0c4c35f17f9 0x3a120d0c16d131e 0x5140d08c470486)) (q (w 0x1e2c05080990156 0x29609280a48157 0x28405581730fa1 0xac4101842c8157) (w 0x6c404680590122 0x2f0a048c099110a 0x2440d58d190a86 0x24604788a90142))) (q (q (w 0x39fc78481110171 0x20f40c4898100d6 0x221c45b837b0122 0x28405d80ab0132) (w 0x16440478b388123 0x2e4a055c08f1152 0x20f446786cd0e3a 0x221c1de8cc5069e)) (q (w 0x13d436688ce8173 0x516454858f1b46 0x6265c98221119d 0x6242a781450165) (w 0x2443d780b9076a 0x2ce04788a905e6 0x399441e8019119d 0x22a4059886b00a6))))) (q (q (q (q (w 0x6604887af011e 0x23c45485550155 0x23c2aa88a88157 0x163c6d18a408167) (w 0x6446880b30b22 0x23c45488b5110a 0x112434240198122 0x1b4c36a84130a16)) (q (w 0x22142c8858f1b46 0x22a42aa88a90f5e 0x24446880b3811e 0x21aa05cc01905e6) (w 0x36ac46783bf178e 0x399418a41899726 0x368c0a288cf107a 0x6405c81890a9e))) (q (q (w 0x6604887af011e 0x20f41218e1b120d 0x2e604c8053077e 0xd3c289854f16c9) (w 0x5163d788a91b46 0x371441e81170631 0x2e44358145119e 0x1ebc0478099110e)) (q (w 0x23e00c8c470122 0x311c04880b90f5d 0x45c71a40b98032 0xe3c5d982c5107a) (w 0x2ca0a2c099110e 0x51442a839b17a6 0x5b404c80ab1936 0x311c04887af0142)))) (q (q (q (w 0x21ac04788d10032 0x313c05d40198172 0x28444380990032 0x30042fa8d468033) (w 0xc1c498408f8bc2 0x28c06d86ec8123 0x32421a8c83013a 0x17c470740999902)) (q (w 0x142418189208143 0x1ad435882890826 0x3cd44d640ab8772 0x1aac1dc40b38682) (w 0x2ee13989248173 0x24c40888a3712bd 0x21b469287568193 0x14c42f82250a0e))) (q (q (w 0x5144a6853a828b 0x4cc13481111af2 0x1e7442e80ed044a 0x32413a87e50252) (w 0x89415880531262 0x32401782b08193 0x343a064c2251262 0x2b541568c990496)) (q (w 0x16bc0a2c22500a6 0x626064822518c6 0xfc41c4820508dd 0x29c412585a512ba) (w 0x944134808d027a 0x2b5415682b1060e 0x32416281890032 0x89443280bb1086)))))))) (q (q (q (q (q (q (q (w 0x11b205dc0531022 0x23466d83f11536 0x14c40880bb0b6a 0x204405d82251a16) (w 0x204411282b100a6 0x121c60740c980a6 0x324132838b06ea 0x16d437a822510ba)) (q (w 0x32602988110176 0x9f40f8812913bd 0x4cc62e418980a6 0xdc112885d19be) (w 0x16d40648cdb1262 0xab402988110176 0x3260298811044a 0xbc0d0ccdf0159))) (q (q (w 0x13e4219872e840b 0x1ad43098bc90a06 0x5c015885f0712 0x5141288d0f0b4a) (w 0x24c442182c5055a 0x179c125820513d6 0x21a4431885b0fc6 0x204411280c90176)) (q (w 0x51619a805310da 0x5144ae80330341 0x5160298811044a 0x28540638a0d0541) (w 0x514249836107ce 0x2044112886515aa 0x89415880530192 0xde20a2c0531022)))) (q (q (q (w 0x6860298189131e 0x6841ab85631941 0x4a405d80e915aa 0x3243f282e71262) (w 0x89442e82ad19be 0x14c40881451812 0x37942838ab881d3 0x3a41b08cab10da)) (q (w 0x3b4094885f0f3a 0x1f9417389310266 0xab466f8c09066a 0x2ec064814515aa) (w 0x14c42e8811044a 0xe6c4b4890c8177 0x3a662f80188193 0x3b62a88553126d))) (q (q (w 0x2f9a0a2c16d1e4d 0xcd40158027058a 0x5141c78053077e 0x38c4894145811a) (w 0x24a422382430716 0x38c0a282b081c7 0xefc6278c4d0056 0x516008858681c7)) (q (w 0x20ca0d0c58f1459 0xf346de42058022 0x943d242218796 0xa1600888408467) (w 0x6214dc5c51e91 0x19cc00c42a198ae 0xb0e77f887e856b 0x62164c02b0031))))) (q (q (q (q (w 0x2b9c00c42d399f2 0x82410782c6862b 0x83e64188ca8413 0xfec3948aff1901) (w 0x184c12f8c450e1a 0x1c2c3ce42c7886a 0x44409281191056 0x21940ba81ad1086)) (q (w 0x21bc0b9802b10be 0x2efc43443198022 0x21bc0b9855f0632 0x5cc26a43198022) (w 0x3b3c3bd438b8aae 0x217c1c587be872b 0x1efc18c88610056 0xdc467386c28633))) (q (q (w 0x3dc37980788717 0x12441458057016e 0x6440c786d505fe 0xeac2af8afd0776) (w 0x6b408f8adb163e 0x94414b405782e6 0x18c42c822b010e 0x3b541ca871b0b1a)) (q (w 0x27400f878f0dd6 0x1ecc4e0835b144e 0x15c404888d1082 0x23400e8111023e) (w 0x2b9458f8adb035a 0x44015865302e6 0xe8a00ec44107d6 0xe540ab87bd0082)))) (q (q (q (w 0x2343c8801f1daa 0x112c0e681110f76 0x1060d68a55035e 0x1cba031c58102a5) (w 0x1bb403cc0990826 0x18c0d580a3161e 0x1040b6803d02fa 0x1f3c21a829f01b6)) (q (w 0x1ed43e087c90faa 0x11041f58319003a 0x2bdc44f401d8022 0xac00e87c51132) (w 0x10c42a5401d8022 0x15e2af817300ae 0x21e3e78899119a 0x1e3c6408471098d))) (q (q (w 0x289c2a784d90f66 0x227c2a681ad0896 0x5cc51188bf111e 0x440158af7086a) (w 0x1e603c8b0e8133 0x5747bc83a904bd 0x1c3c03c855d0c52 0x28c5e786ed0dc6)) (q (w 0x5f403181ab014e 0x5b40bf803d02f2 0x1f143ea8041053e 0x1ed43e087c90f96) (w 0xc6400e80870132 0xac200ec0110056 0x234053801f044a 0x9c1728b068083)))))) (q (q (q (q (q (w 0x5cc2af8057012a 0x1e618c83ab0056 0xf403180a703cd 0x446f1801d02da) (w 0x1632031c02b0f8a 0x7c6c5835b19ee 0x23405387bb0f22 0x6bc52a844b0222)) (q (w 0x1e43e28063035a 0x18e00e8d1b0056 0x7c67b8ed50535 0x23405381cf036e) (w 0x44408c81af0f22 0x25203cc7c5035a 0xeac02b8b0705ca 0xac03c802b0abe))) (q (q (w 0x18e031801d0632 0xac01380570631 0x5b4032803c80f3 0x1eec09281ad186e) (w 0xac013801d00f2 0x1f54572884080cb 0xac013801100ca 0x5b42c0803c80cb)) (q (w 0x9cc479407980ca 0x278a043c065003a 0x160479e80870c3e 0x3bdc42c408780ca) (w 0xc64031808702ae 0x18e03c80650022 0xf451785f3003d 0x18c2d7802b0732)))) (q (q (q (w 0x16bc64c4065803a 0xb846ff81f280f3 0x31ea043c5af13a2 0x1e5c70640999a36) (w 0x1e40438ae70132 0xf47aa8a2f003e 0x17d42c640798b5e 0x16bc0158f371882)) (q (w 0x7c01581068133 0x18c03280791c62 0x16ec367402b803a 0x1a6c70440638b7a) (w 0x2bdc3b6406586d2 0x30642b480970f12 0x23405386d9003e 0x442388585136a))) (q (q (w 0xabc14881a880f3 0xbc1b1813e816f 0x188c05f816302d6 0x2de05b8c4a817f) (w 0x2fc05b8967003d 0x365403c80bf820a 0x165c23885850b6a 0x23b403283e51bb6)) (q (w 0x7207bc59f0b36 0x161407b8b0d017e 0x1946ed859708e2 0x167c5c3859b11da) (w 0x2aa41ac8866817f 0x29c34681cf004e 0x18dc00f89551942 0x2e1c05f892f1206))))) (q (q (q (q (w 0x1942cf84710b0a 0x259a032c59b11da 0x11c42c285b3089a 0x3de6e0835c817f) (w 0x179209fc6651489 0x325c09f86730652 0x1ee42038c390252 0x10942cf859b0b0a)) (q (w 0xc445618f52827f 0x21fa0a9c1f70616 0x57647a88830fd6 0x4fc4c88647043e) (w 0xd8c21281530d46 0x11c4008857f039e 0x1942cd8ddb0b3e 0x17c4323815c827f))) (q (q (w 0x166c6ed84711322 0x9c2cd86c302a7 0x5760328585027e 0x166c008815313cd) (w 0x4fc013806502d7 0x31c2c6418f8b0a 0x16142cd8ddb031e 0x63e0ae837106d2)) (q (w 0x2441782310149 0x9c2cd8ddb1322 0x5741b8818f0b0a 0x26d2032c065027e) (w 0x1614046806f006a 0x353400c406f88e2 0x223c01a8722814b 0x24007801307aa)))) (q (q (q (w 0x19209fc01107b2 0x1fac16140658916 0x63e1e1837282bb 0xa5c0d2826f0315) (w 0x1fc4f4419197f2 0xac30081910522 0x165c31b818f00a6 0x27e42c680650b3e)) (q (w 0x63e2cd8ddb0b0a 0x6462cf83c30055 0x3454039807f0349 0xa4414a862080e7) (w 0x165c0c880731666 0x9b40aa40738b3e 0x1a34032807280ff 0x224005810c80e7))) (q (q (w 0x22659984591b52 0x1cc2c68c950056 0x165c2c2818f0d1a 0x1942cd8ddb0b3e) (w 0x167c04440738916 0x27e4346802b0b2e 0x167c2c2858d192a 0x122c032859b1bb6)) (q (w 0xe641ed876682ab 0x1cc032858506e6 0x167c1e1815503ea 0x63e2cf83c282ab) (w 0x19ac17384c10bbd 0x1a34586876715ce 0x554039859f0b2e 0x7d40c783730056))))))) (q (q (q (q (q (q (w 0x574441419180ca 0x376c238899102a6 0x25403981910b36 0x222039c58502aa) (w 0x32544fc802b0d1a 0x161424580730b1a 0x166c6ed859f0b2e 0x16146b9407380ca)) (q (w 0x16140b580948113 0x4040c5415580e6 0x2dc1338291034a 0x26d4053801f055e) (w 0x165c238858500de 0x255403c81f50b3e 0x376c53d8a390b66 0x7d40aa80730b36))) (q (q (w 0x26d460c8ebe8203 0x7d42c2847100de 0x1132037c0730b66 0x1cc2d9806f0c6e) (w 0x1cc428e85b480df 0x1cc08086b900de 0x235c1b9406f8b0a 0x337c74f41018b0a)) (q (w 0xe8c191415d83de 0x16cc202828d0076 0xee00185850022 0xec01685a50149) (w 0x3d40ae80031a2a 0x2c9c1768da9030e 0x19d46ae84cd0162 0x9244fc8a5119d2)))) (q (q (q (w 0x1bc080824b0486 0x2540aa83e107d2 0x376c2cf85970b0a 0x2e6c19a80650b36) (w 0x3a7a01dc01100e6 0x90c5288b2718ca 0x166c2c281f50496 0x1be01d801100ca)) (q (w 0x365465086370b69 0x16cc6208966814b 0x11c42c2801f014a 0x2b2052c0111736) (w 0xe7c15782ad186a 0xdcc08080a504ca 0x166c6ed803b00de 0xee0c7807300ca))) (q (q (w 0x24bc4058e8d1165 0x122c01d406f8022 0x143af801e8077 0x133c01584ab017e) (w 0x29ec51c81531b52 0x1af4013848b08fe 0xd9c187830d06ae 0x161401d81f703f6)) (q (w 0xee2cf859b0b2e 0x23405380b7003d 0x26d4039c59f0b2e 0x1a34266895500f2) (w 0x161401381530d36 0x122c3608ddb08e2 0x1b0c2fe8647062e 0x26d2052c03b0b36))))) (q (q (q (q (w 0x6a40d18291009a 0x165c238858500e6 0x4c086404d8b3e 0x96c02684cd0706) (w 0x11fc36080651bb6 0xec36185fd062e 0x36a2026c0a50b36 0x165c02681fb0622)) (q (w 0x166c01d86c10b3e 0x87a026c47f0916 0x1b0c6ed899102a6 0x1e2032c59b0076) (w 0x122c026802b12aa 0xf142fe8647062e 0x19434d859f0d86 0xee2cd803b0d82))) (q (q (w 0x4435284e70b61 0x2642026c03b0b0a 0xec6f1804d03fe 0x3634423404d8022) (w 0x7f403740658efa 0x2644039c1ff03f2 0x254026801900ca 0xd746d9404d8b0a)) (q (w 0x4246d44065824a 0x27ea03cc3e903f6 0xcca052c5af0f2e 0x2c672081631542) (w 0x41405881290bbd 0xf942cf859b0b2e 0x1dac1cd8385058a 0x2543bc817f0896)))) (q (q (q (w 0x134029894f1b1a 0x1db205bc5850022 0x36343bc80b700ae 0x1614029894f012a) (w 0x2d140d840578022 0x1ddc04b846d08d6 0x11c402b884d0fbe 0x1342568585012a)) (q (w 0xba456c8f4c809b 0x161404a809700af 0x2a443ba40b7809a 0x25402680b70eee) (w 0x2b1407b404d8b0a 0x1dd42c280270682 0x2dc1e18778816f 0x2de01d878d0b3e))) (q (q (w 0x5e450484f909b9 0xfcc1fc8545017f 0x2dc236846b0366 0x1e0c01d878d08e2) (w 0x9c3ba81250ede 0x2cfc23540b78b0a 0x20bc4c884ad08da 0x49409187db106a)) (q (w 0x6ca07ac471023e 0x3584504865f01ba 0x264405284ad0032 0x210441788391436) (w 0x11c455487db106a 0xfe41f980f5090a 0x2962188437004e 0x3760eb81d30641)))))) (q (q (q (q (q (w 0x12b427c888b1321 0x282403188bc81ef 0x5e42a184dd01ee 0xfe41f981b30a8a) (w 0x11ac07a80a501ba 0x15142708471004e 0x25c07a81b308d6 0x1614013803b016e)) (q (w 0x18e68d801108e2 0x6cc4588a1b017d 0xfcc1fc84370862 0x11ac0328c830846) (w 0x11c4031820f08da 0x25c01d8585004e 0xb9446e4063816e 0x4646b680658032))) (q (q (w 0x68c07884aa814b 0x165c4c88105153a 0x1a7c2c2859f0b36 0x2de008803b03f6) (w 0x2bf43e780451881 0x1f4c6af8a8c808b 0x4fc05b80450cee 0xec02681fb03ea)) (q (w 0x64746849700e6 0x2de14e801e808b 0x2fe513816d17c2 0x1f3c3da87c90f82) (w 0x125c0268afd0eda 0x12aa06ec0191d1a 0x1a7c2678e410252 0x4403c810500de)))) (q (q (q (w 0x167c2cd85970b0a 0x1e600c80630076 0x1df44418c93016d 0x3c1e487e710f2) (w 0x37403c899109ce 0x647468073009a 0x3d0c03c4045808a 0x5b40b987d5020a)) (q (w 0x223c3c78991144e 0x4400c8073008a 0x27b2022c04d0b3e 0x4a40f0845d159a) (w 0x264408280b1025a 0x167c2cd8597090a 0xac008803b1bc6 0xe642df82e500a6))) (q (q (w 0x1ce0318585009a 0x2fc44c4045808a 0x1fb43bf80971906 0x11c4022889310e2) (w 0x34ba022c585009a 0x1694236844d0c8e 0x217c24b84710cb6 0xec43686770b0a)) (q (w 0x44031805310de 0x21bc04b8e8d10d2 0x64022885f0ef2 0x14c008858500e6) (w 0x30dc05d404580c6 0x1e7404b81191ade 0x1ce029885f0ef2 0x1bd42f18ddd0b69))))) (q (q (q (q (w 0xec2c289eb06ee 0x1e60318225009a 0x1e2058c09f1369 0x56c00f80b11c72) (w 0x18c039804d012e 0x1ce022858508e2 0x1dfc3c680a50ed5 0x18c02680730b0a)) (q (w 0x196a01dc0450076 0x1532022c4970cee 0x82a026c17d086e 0x122c01d407382f2) (w 0x2d3c34a8a0e8077 0xb2c19b816080f3 0xd7c64f40a58476 0x2de4a580188163))) (q (q (w 0xbc205fc5af01bd 0xb6c00c40dd8ca6 0x3de16f801881eb 0x62080c2e10031) (w 0x1a4c00c41098d1e 0x54e3358018827f 0x620aac66f0031 0x194c2da415b8b5e)) (q (w 0x58632982ee82bb 0x620b5c6530951 0x128400c41878d22 0x63e25280188317) (w 0x620c8c2e50031 0x194c2d941a385ce 0x6ce54580188353 0x620dbc9eb0031)))) (q (q (q (w 0x2d3c00c41e7950e 0x7e6586801883df 0x62105c8df0031 0x194c5c4420f93ea) (w 0x8ae5b08018843f 0x62118c5b10031 0x194c575423b89ae 0x92632989ce8487)) (q (w 0x6212dcd490031 0x194c12c425f93f6 0x9be6b4801884b3 0x62145c8f30031) (w 0x2a4c00c429594f2 0xa766f18018852f 0x62161cde50031 0x267c00c42db949a))) (q (q (w 0xb8659a801885bf 0x62172cbbb0031 0x23e400c42e799e2 0xbbe3298dea85db) (w 0x62178c6531ce9 0x2c9400c42ff9a5a 0xc3e2878018861b 0x6215fc2bf0031)) (q (w 0x5d400c43199eaa 0xc8e2c6801882eb 0x2e62194c6531a7d 0x60400c43378ca6) (w 0xd6671180188303 0x621b8cf370031 0x160400c43739c62 0x42e085801886ef))))))))) (q (q (q (q (q (q (q (q (w 0x621c1c653097d 0x184400c40c7818e 0xe8e30f80188743 0x621d3c3fd0031) (w 0x194c03b43c58bba 0x37e06f801880ef 0x620cac1950031 0x100400c427784ee)) (q (w 0xdae329836a8793 0xeca1c9c6530725 0x194c60543b38ca6 0xe661cc801887b7) (w 0x62071c0e30031 0xd6c00c43e192f6 0x7600e801886b7 0x62043c0870031))) (q (q (w 0xac00c40998132 0x1fe03f80188057 0x6203cc0790031 0x3c043bc4019817e) (w 0x18e03185a2817f 0x9f21f5c1f51319 0x33ca1fac1fb16a6 0xd0461241ff83fe)) (q (w 0x10062ab858e87fb 0x20ca202cf250f75 0x1eec27a85850802 0x20d46f7816e8803) (w 0x164c2b3882d0fb6 0x1eec2008027107e 0x2e544f7416f89ea 0x20e459382108833)))) (q (q (q (w 0x2e544128531084b 0x20dc0b7841902ba 0x153c2008027105e 0x2a0427a859308e2) (w 0x106629b8b2682df 0x2c5a0b7c16f0409 0x816200802709ea 0x1eec27a8a3d1065)) (q (w 0x5bc10284191082 0x189c6a942058802 0x10662f383ab0da2 0xd42213c55f103d) (w 0x106421383ad075e 0x20d45938119143a 0x1eec41788370fb6 0x9c39086af0482))) (q (q (w 0x81441f8a050802 0x81627a816f1082 0x5be0b784051081 0x5bc4198205162d) (w 0x5be200802709ea 0x13d45028335142d 0x9742d4420582de 0x5de38186e302ee)) (q (w 0xe6c0bb874716c5 0x1c643958b6282ef 0x196c2e4817705a2 0x1f6c26c84110dca) (w 0xd2433b86af105a 0x47c09184f5140a 0x90658c802682ef 0x20ac1208177162d))))) (q (q (q (q (w 0x13d42928027040a 0x5dc7108bb482ef 0x13d43538a05066a 0x2c9c58b417782de) (w 0x20fc2918537004e 0x5de14284f502ee 0x1b8c0be8421035d 0x164c2c7840d01da)) (q (w 0x2c6458b811f0246 0xf0419a8b64840b 0x2c0c1de424189ea 0x2e4355872f072e) (w 0x20a205cc6790cf6 0x1a220bac7bb02ea 0x60a082c105033a 0x12c5e880850186))) (q (q (w 0x12602480ce8097 0x21450e810502c5 0x33e29b83e08187 0x352082c2c502a9) (w 0x5f44c2882b176a 0x50408c85070896 0x20fc41687db106a 0x58e777830c82ab)) (q (w 0x60e417890d1052 0xec0de882f02c5 0x1c5c141838682c7 0x2e041cd856102fe) (w 0x60c1a681631052 0x20fc01d88351796 0x21040aa879900e6 0x6f42c280270022)))) (q (q (q (w 0x5544c2882a82ab 0x2f2c5eb802282ab 0x48c37583c31056 0x29c5178c3702fa) (w 0x20d40398155101a 0x9c0de882d0fb6 0x161441f80111082 0x168c3eb8bd082ab)) (q (w 0x20dc41781bd02c7 0x2bc20c1c03b02aa 0x20e45148c0913e6 0x277459380850422) (w 0x60c27a85370a66 0xec0de882f106e 0x60e0aa8585004e 0x58c2c285371da1))) (q (q (w 0xec0de882f106e 0x5560c1880d02aa 0x20a407087211425 0x168c2a78bd11ed6) (w 0x9c0aa8177092e 0x4401d85851082 0x5560de882f106e 0x1dd404b85851c39)) (q (w 0x58a0c1c15502c7 0x15a0b1c1550372 0x193202bc15506ba 0xa7c12b419d8076) (w 0x67431a883b1b66 0x35c091817d0dc6 0x4442081b105d2 0x2874013844106ba)))))) (q (q (q (q (q (w 0x1f6c41a80630a4a 0x20bc0aa8775105a 0x13e43974063906e 0x48c0be86ed0426) (w 0x6c4174847501ae 0x20e20cecaa907ee 0x20d441f819d1706 0x102c3ba882d0fb6)) (q (w 0xd7441788371322 0x55432a8585004e 0x20bc0318bd10ade 0x18e0b18183106e) (w 0x556075801110ed 0x15f4563819b057d 0xf4c1ef83191836 0x1624075813d0012))) (q (q (w 0x2abc36f818702aa 0x4fe15a85c5027e 0x5562fd863f0ca1 0x58e2fd84890ca1) (w 0x7f40b18b671a95 0x169c60341638c7e 0x358c6c1887f108e 0x18fc72841838c7e)) (q (w 0x5b44e98612830f 0x58421a8bbf0b4e 0x4c6c1887f0306 0x1b6c33a815516ce) (w 0x7f40fd8313142a 0x352c2a7863f052e 0x229c0b1896482ab 0x6a4192859110ee)))) (q (q (q (w 0x32842a7863f052e 0x61c31f815508e2 0x58612c81559a96 0x4fa0aac15518d5) (w 0x1b6c18983d907ae 0x3ba209fc63f02c2 0x7f40aa813f0e6e 0x4fe31f816104ee)) (q (w 0x15f2065c1f50195 0x1b6c26480111f2a 0x4fe31f813f0dbe 0xad2068c08301a1) (w 0x19d4082415581ce 0x20cc27a8ab2820b 0x1094013416182ee 0x149c0b08a1509ea))) (q (q (w 0x58641788370a62 0x5bc12081bb17b5 0x20fc2c7854f0b26 0x20cc54a884102c2) (w 0x24220b1c4f502ee 0x8fc14484150172 0x1ffc5e386b50d66 0x9c4708799176a)) (q (w 0x20fc0b1882b040a 0x164c0b08a950aa6 0x1f6c41a84f50b1e 0x63441b882f105a) (w 0x2e60bb883302de 0x153c54a8ad71081 0x5dc41984f50b1e 0x1ec0ed40b98172))))) (q (q (q (q (w 0x1ee1588eef019a 0x5720b0cce70e75 0x58e0168c0104e6 0x1782049c09302b9) (w 0x2ea047c08f02ba 0x5743ab416f84a6 0x5de15682b104e6 0x3866ca882501c1)) (q (w 0x60e0ab89d710dd 0x21043dd855f1639 0x66e27a8a48830f 0x67600480130271) (w 0x55e0c181571085 0x60e4c3803d0a91 0x19044be86350c89 0x34841f741bb92fa))) (q (q (w 0x7f669088e083b7 0x7ba102cd211439 0x348400641ef9a42 0x1e6908006801b) (w 0x149a109cd21043d 0x348409e421f9a42 0x8fe6908c7a827b 0x35aa120cd211ab1)) (q (w 0x34843bd42539a42 0x9666908d8e84af 0xafa12ecd211b71 0x348463942779a42) (w 0xa166908bd08507 0xbf2144cd211655 0x34841ce42979a42 0xab6690873a853f)))) (q (q (q (w 0x205215fcd210645 0x348416c42e99a42 0xbf6690836485b3 0x300a186cd210c1d) (w 0x348403543239a42 0x666690819880d7 0xf9a062cd210189 0x348404c43259a42)) (q (w 0x22669080888133 0x1e21a8cd210729 0x348402540799a42 0x30e69080c28097) (w 0xc7a0b0cd2102c1 0xc740d6817b0412 0x21d445280cb1096 0x32e14088331142))) (q (q (w 0x32c0508a37055d 0xba41b787a5022e 0x249c0298833066a 0x182c0e440cb877e) (w 0x212c655817b9b4e 0x14c419813f077e 0x3ac15283288393 0x4fc0e4891901c6)) (q (w 0x14c41988a710ee 0x70445640e3877e 0x5ec41940eb81c6 0xefc07183eb00a6) (w 0x53209fc0eb1096 0x212c09f89891c32 0x14c06580e301d6 0xfac32240cb877e))))))) (q (q (q (q (q (q (w 0xd5c129823881c7 0x2d3415740eb83f6 0xf341e5861304a2 0x88400f413f87a2) (w 0xdfc53a413f827e 0x53619f8dc70896 0x17d46008d4717d1 0x1b7c2a7854682f7)) (q (w 0x7261e783cd0c66 0x72444683cd04a9 0x21120e4c13f1102 0x4fc44081c9013e) (w 0x4fe600892e813f 0x204a04fc09f10e9 0xf341e5809f1b7a 0x16143db8870813f))) (q (q (w 0xf3c1e683cb013e 0xa6c03f82ea813f 0x26414641c98616 0x72411883e9087e) (w 0x91c0ad82c905c2 0x3a411382290416 0xb820e4c003000a 0x21e18c815b010e)) (q (w 0x24bc08083151c19 0xc64043800b078a 0x306c164803b06e6 0x3a4105824702b6) (w 0x5540d340878392 0x7741f681a305fe 0x2fc41ea843f1e0e 0x4061648399051a)))) (q (q (q (w 0x22e64b8c690115 0x6940d381b90df5 0xa142fb86a482ab 0x22c0a98155041e) (w 0x269c1e4803500d2 0xac080800f0016 0x91c0ad82c90022 0x89402981c90416)) (q (w 0x7ba007c0e9010e 0x2c2538011142a 0x76c20d83ff087e 0xf4c0ad845105ca) (w 0x21e0fc8069801e 0x62c21f8003080d 0xf94007845105ca 0x101a045c15b00d2))) (q (q (w 0x2dc61f843d0592 0x56c03483e5001e 0x44043808b00f2 0x1e62728cba80d3) (w 0x7bc2c286b704bd 0x3c0ad807902a6 0x1ae465f40798022 0xad40028039006e)) (q (w 0x32ec203825f00fe 0x29b42c282bf0462 0x1e4007815b01be 0x100c0c781f2806f) (w 0x7bc3f48cbb05a6 0x56c09d83e3006e 0x1d4008800f07a6 0x4ea03ac0690456))))) (q (q (q (q (w 0x1d60ad807507d2 0xe404c82b10519 0x101c12f80031856 0x18641f2800f0592) (w 0xe60ad806900ea 0xdc0f782c91975 0xde01c8011001e 0x3c1e9841f047d)) (q (w 0x29da007c0370072 0x160c1e08aa50d72 0x42c2cc82c90056 0xdc6578284806f) (w 0x6ca01bc20f07ae 0x83c01d8037142a 0x2740be81ae806f 0x27c0898d668073))) (q (q (w 0x6c40bc8b7280d3 0xa8c01c8069035a 0x21843f188630f3a 0x86c1584075813e) (w 0x4340c9816880f3 0x2c6c3d2407f821e 0x22e1958006810f 0xaaa04cc2c90b0d)) (q (w 0x234053801f0446 0x305c75f40b7835e 0x236c42540df811a 0x16417a40e98b1e) (w 0x295456c83211b82 0xec68b4101813e 0x43e53582b0821b 0x4ee0888331164d)))) (q (q (q (w 0x4f20a9c10d0131 0xe446378fa305ba 0x3ac0454155871e 0x1643b987248117) (w 0x282423785470a9a 0x27c24b850309f2 0x7646c087f881d7 0x389c076415b83a6)) (q (w 0x103c640418b8072 0x63e04f858b01da 0x64e23b84af126d 0x161c0088e8d118d) (w 0x8e20d3c8c1112e 0x6ce1b08a51048e 0x231c1c882a50dbd 0x9620e4c54f0aaa))) (q (q (w 0x7c1c88ecf1daa 0x2aea0f7c08d014e 0x11ac23786e708ee 0x7e604f81b10242) (w 0x8260be817915b2 0x153c31386df118d 0x10d45df8f791456 0x10e44288d0d1182)) (q (w 0x151a105c1a91072 0x7242c785910326 0x2c4468688c1086a 0x5fc0bc88510dc6) (w 0x11c128820b02da 0x29c04e80a3003e 0x27c0d488af0ff2 0xb2c0bf82628327)))))) (q (q (q (q (q (w 0x1c1c4288bf10393 0x1eac3c380251a1a 0x162441c89071786 0xc0446385550326) (w 0x157449b41938352 0x1b8c10c85470966 0x13427083f307f2 0x125c0a5807100e6)) (q (w 0x64c4528585112e 0xc0446388af0ff2 0x2bd2038c09f0352 0x6e42d1414b813e) (w 0x136c08c84f50f56 0x15642ae814b09c2 0x1cc45787f90a9e 0x64e57e87cd009a))) (q (q (w 0x189c0868b2f1189 0x2e8c5d4861d09fe 0x5b4428842f1e7e 0x64c58e8f6b0a8e) (w 0xec2c28897092e 0x1c40d48301118e 0x3ce0798a5480e3 0x66a025c04b0185)) (q (w 0x15642ae85a30296 0x10d45aa40c38a9e 0x62e04f818a8327 0x1baa0cdc09f1415) (w 0x27c376420b813e 0x86604f872c841f 0x1b8a110c09f126d 0x27c373422b813e)))) (q (q (q (w 0x8fe04f8bce8463 0x370a129c09f1889 0x27c6e84255813e 0x97e04f8e2684b3) (w 0x8a152c09f05a9 0x27c06a4023813e 0xaae04f833c81ab 0xa8a16ac09f0a35)) (q (w 0x27c00042a3813e 0x2ae04f80aa8003 0x3b2163c09f058d 0x298c16f409f813e) (w 0x1acc082831c81db 0xb7e6fd8094820b 0x5ba170c2c906e1 0xb24173416f80a6))) (q (q (w 0x17608c805c85cb 0x94a173c1190421 0x10d45f6860d050e 0xd5c5348be484a7) (w 0xaa0f3c23b03ce 0x6dc029822908ba 0x6442f5885906ee 0xa1e0fa81fb10b2)) (q (w 0x2164143812d0745 0x96c3b3805313be 0x444742428790b2 0x1d9c0c882251262) (w 0x216412d8287032a 0x96e7458376832b 0x238c00f428790b2 0x65442c8191050e))))) (q (q (q (q (w 0x9bc1d1832c832b 0x96c00f426f8322 0xd8415c880a84b7 0xdec137819506ae) (w 0x253c0cac25b0322 0x96e42080b5816a 0x158a137c1951651 0x1ecc31280670332)) (q (w 0x348c2e6844b0b4a 0x10fc2f381bd113e 0x1934327802b0b0a 0x9bc00f87071362) (w 0x96c52e878f0916 0x14c0ca8313111e 0x348c44f4199918e 0x80c2f385d10b0a))) (q (q (w 0x1e3c2458f670c9e 0x6644638195016a 0x2d4594801e816b 0x5fc0e640b5832a) (w 0x2ba0cac84310d2 0x6e406881999ece 0xc1c014803b06f2 0x90c0158d2b0666)) (q (w 0x14c002802f0062 0x1d9c2f185f103ea 0x1d42014c0310066 0x664068c083037a) (w 0x23fc08541998076 0x20c0cf81a50996 0x2bc6538bf68217 0x6640dc83630216)))) (q (q (q (w 0x3d2c00880290bca 0x34ac19983070066 0xbc01882430056 0x57a014c053000a) (w 0x2ba085c03b0012 0xde408580af9206 0xac6958333060e 0xc4121802903ea)) (q (w 0x42e0298005005e 0x42c1b180d1015d 0xccc1838f4b0052 0xc4121802b1a56) (w 0xa60298005005e 0xc1c0148135057d 0xbc69583330486 0x161401d80050062))) (q (q (w 0xbe700801e8053 0x1ba2018c0291c6e 0xeec1de83a9069a 0x2f3401740af9796) (w 0x2f2c01c822b015e 0x210c42b8073002e 0xc442687df10b2 0x161404a801100a6)) (q (w 0x6e40b4402f8052 0x23bc1ed82450056 0x4b429b8ac30662 0x14c1b18015039e) (w 0x1dda017c02f000a 0x356a018c2bb1582 0x3b4c3cd40d19582 0x254017801101a2)))))))) (q (q (q (q (q (q (w 0xa4700801f0b0a 0x210c43d879c8053 0x14c04a802f0052 0x15742a340298b0a) (w 0x13ec59f802f8296 0xddc24b853509c2 0x464675816d02fa 0x218c3f18029002e)) (q (w 0x21bc2c2885f00e6 0x34602980bb0022 0xccc0db86770479 0x1e7400a812d10da) (w 0x14c437885f01a2 0x8a401485850022 0x20147468b0081a3 0x19dc039804d0cc2))) (q (q (w 0xeda085c4971d22 0x8ac38f8bcd0762 0x3a4433d8073009a 0x22f440488d31e3e) (w 0xa0419a82c50216 0x4b412e87b90666 0xdec0088017002a 0x34411485c70052)) (q (w 0x38a43304015892e 0x1d1438d85a90cb6 0x1343c9820f0416 0x125c7698e8d00e6) (w 0xdec00b8313009b 0x5448585c70052 0x3e441dc40158022 0xcc41158ca5066a)))) (q (q (q (w 0x28bc08880d702fa 0x1fb444980a7186e 0x4400b8015113e 0x5606882290b0a) (w 0x161400a8177003d 0x6da00ac2290052 0x540148229090e 0x9ec50a89de802f)) (q (w 0x3c145812d002e 0x8a400a81b7052a 0xa401d800300a6 0x80c1288e52802b) (w 0x373401481b70516 0xec1ba864e802f 0x9447348dcd0052 0x5c0d4800317e2))) (q (q (w 0x38c19840d1802a 0x34413d8297043a 0xa6401480110006 0x20c2068c0151b9a) (w 0x61420f842b032e 0x6ec7478603040a 0x14001864d0c9e 0x7d401d80110012)) (q (w 0xcc44ef82990052 0x546e6805301a2 0xcbc03f81668013 0x34041f2842918b6) (w 0x179c301838d02da 0x944326864f1d1e 0x80c12280a70552 0x1402981a70012))))) (q (q (q (q (w 0x373414c80290076 0x7ec00a80170b0a 0x3444b080d103ea 0x5c0d480290006) (w 0xec7624005802a 0x1601480050116 0xa41c8816d016d 0xe7c00f4005800a)) (q (w 0x34aa004c029000a 0x240458e0101c6 0x7c00a80290022 0x6a41d34009800a) (w 0x88c0048c9311ce 0xa400a8005003e 0x36bc29740038006 0x2546ad890d10a2))) (q (q (w 0x27c04e822a800b 0x566ab80348013 0x77200bc2731835 0x7243f040298632) (w 0x22e146827e80ff 0x78403f882f19b6 0x1fe0ee83d507a6 0x336c13f82ed04f1)) (q (w 0xf4c0f0807f0052 0x25aa014c1dd07aa 0x336c00f80a71e36 0x77412881e107a6) (w 0x1b7c2ad864c80ff 0x94400887f31c66 0x7741ea89170eca 0x91c19140b783c2)))) (q (q (q (w 0x306c77f85e504ca 0x26dc28640d187a6 0xb840e08d631116 0x3dc15a40e383c2) (w 0x3bfc2f380e2825b 0x78400b80d11836 0x1f7401481dd07a6 0x38e05b891f00fe)) (q (w 0x3461eb812d01a1 0x1d9474685851239 0x2dc48f83d3002e 0x774014807f01a2) (w 0x7a00bc0e303c2 0x1d0412887dd1ee6 0x5f40344029802e 0x1e5461b8a2f0546))) (q (q (w 0x1cfc0e887f3004a 0x181c12b407f803e 0x3b4c08887a1016f 0xfdc44184e104da) (w 0x247c48e8e8d092e 0x1fc00885850076 0x7841ea808b0052 0x77400b8741003e)) (q (w 0x1f7412889a08053 0x7741ea808b0742 0x5c3a0802903c2 0xa600f80a7003e) (w 0x1edc27e84f71411 0xfdc521849700e6 0x1fc151812680ff 0x21dc008888e80ff)))))) (q (q (q (w 0x1be43f2807f0736 0x20bc118820f00a6 0x10e41c48387059e 0x9cc3f0817f11b6) (w 0x7441288f2f1106 0x1d0401481dd0e7e 0xb2448e407f802e 0x1382068c1250117)) (q (w 0x84422484131436 0x24747bc87eb07ee 0x211c04d82c90eca 0x74412881ab02fe) (w 0x1d0401481dd0e7e 0x38e04e80a3002e 0x1f841c482c50569 0x6b4068882f0742))) (q (q (w 0xf5c0f0825101c6 0x28c04e807f03ba 0x3461fb846e80ff 0x1d9421a8f2f0116) (w 0xa403f82510136 0x10ec00b874103ba 0x321c009801780fe 0x1fe18380298266)) (w 0x22e68685d71289 0x358c0a7821f062d 0x137 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,15100993671),(2,623991300930503716375684980792),(3,98967590600839),(4,247617327739620385313364500486),(6,98967590600843),(7,129208120254578),(8,2072801),(10,1058456975187476648),(11,94018043199622),(12,1121525515335147634),(14,1053966020749000818),(15,1425454),(17,3689641575109122867214),(18,15033811097),(19,14362787926),(20,64986515114354248252702858),(21,123707944304754),(22,127008761127081),(23,20771215890526632984631788582861946890),(24,6862837382490133766191),(26,1058470170803470504),(27,9298199468923451842674),(28,11),(29,1843409),(30,12483526683),(31,15637749782),(32,15503646735),(33,96211025977366),(34,563016481593114711),(35,1392655),(36,7674606730971398152334),(37,557131656484337686070839877773),(38,3083235779525256091065389540564998),(39,63228831522871),(41,1581239),(43,8301872602766084071478),(46,129205166333977),(49,123707273224246),(50,842273743283347481),(51,7158160958848662446218),(52,1841990940970115082),(53,6899906538517992513686),(55,8301845575671500136535),(56,1058472371369697382),(57,712723),(58,123158188458048),(59,8633940980852282884122),(60,127005338443918),(61,4219221571191198449120566513377422),(62,9298280512273448853643),(63,532370136464194273534947934346),(64,105565599694912),(67,1008889885857603610),(68,1040455221061714088),(69,1058474021040382127),(71,1040449173412192371),(72,8523229028602338467990),(73,75264192582680799255847027),(74,14362820694),(76,1835122),(77,136904701567160),(79,1747451637511462984),(80,1135044011000389803),(82,19109802622433807865576990167013924910),(85,164713947582160565438961510717025050492962),(87,117270416733627992190091298),(88,873798944769253529),(89,544971292730900495),(90,9298194964771249291378),(91,7674687808410349674646),(92,119309226369078),(93,127005874454574),(95,9150449851753615007760),(96,562985691509088281),(97,306288693402230076750398235179289443188746),(98,9187523507529656582328),(99,1121523315909173362),(100,9187451394952520015931),(101,1053965471060451424),(103,1121520014421336178),(104,56630687907854),(106,247614606623436526676418412554),(109,606227),(110,837768498751094899),(111,873778601320824847),(112,9298280536465590632563),(116,1008908577287110678),(117,2454456318477317161423346642075654),(118,1139547602573598808),(121,1058448728514027575),(122,100617462112370),(123,102816485367922),(126,7969808679346279465096),(127,8117409665079062012051),(128,34457595853724774448676870),(130,63473070155292609173970966),(131,117659959263279),(132,136905640812658),(133,74958013020095474299191302),(134,16711950505),(135,9187523502579907895438),(155,128104312660038),(157,963871486468358167),(158,98968060395688),(159,8671010145125203804330),(162,2072790),(166,391848905669009433),(168,180241),(169,16711491698),(170,7158178969948167291014),(171,1135012671697158205),(172,8486367013419199496214),(173,15435751459),(174,15705333875),(176,1049437680969285774),(177,8523238036900702134387),(181,116562393710707),(183,127008626892864),(186,6863008536322431139894),(189,129208119845033),(192,8670843515786073522290),(193,1135030263883202642),(195,76169041953189237910585370),(196,41210814433556603670356409465697288326),(197,30226724577590380475990039),(199,14315155341340832407641),(200,102816619585650),(201,1639378441265233996),(202,8633941019884945670191),(205,37783396425422548939063325),(206,117660831645847),(207,5792971277609987088524),(208,74961665777190731950784562),(209,100617327632498),(211,1053968771004129382),(212,15436898419),(217,1121515067021910185),(229,100066027552795),(231,1121530462734835865),(237,116561924391106),(239,873796743799586950),(243,1121513967241830514),(246,1000285776991254174422194733081),(247,842273747713081359),(248,873793445264703622),(249,873797843311214726),(252,2069045965934727234570058742218762),(254,977399330331181209),(255,1139531665427153077),(256,1053921484889997328),(259,106113409359929),(260,30831187401819954885124110),(261,1823976541990764550),(262,2332724718724998253256490438705158),(263,1841990940500246534),(264,56630755123222),(265,9298280536465255104627),(266,10847144912192706764806),(268,1824012830304206920),(272,1747451636638908488),(277,1751918947952836614),(278,118209782292633),(279,1035923583082487942),(280,1769933346462318598),(281,123156980039704),(283,1040432130579177617),(284,102816686727334),(285,1121515066753458290),(287,222653386547206),(288,842273747646120104),(289,6863013045421294633075),(292,1117027413601452147),(295,1139547610426310869),(297,32342381497763845858476038),(298,16616587303057544092882480982233595910),(299,6899906536868456636566),(300,1823983689890152463),(302,8523238035800989048982),(303,1751930493898776586),(304,6510215197),(305,94012204007450),(309,9150449853955188408377),(315,842269348861263986),(318,1053944578930204810),(321,842272097640358027),(322,1013431425616593053),(324,116562259886225),(327,563016481593196641),(333,134702188298408),(334,138555109695602),(335,6899906538517992652950),(336,9298276030114432434290),(337,224307083747353),(338,34456525915544701768908806),(341,3689641581156973805602),(342,810744151738220686),(345,1053942375611023402),(346,124258908258418),(350,102264245534735),(351,963869287847886962),(353,1098993770350174322),(355,145657968881091015157301323665789889429514),(358,1035952721415782575),(360,11289668611578937106450),(361,9298276030114096889970),(362,297135835857889432578000748568),(364,8302025737250526142609),(365,1121511768487010418),(366,102816485163155),(367,963856642323038294),(368,124257364779122),(369,8634112156672665083962),(370,8338757084265414074482),(371,56630755123225),(375,6863017558368448749683),(376,7785363769252576936051),(380,112434676557185976996888658),(381,8486511180289892745369),(382,68009198638803042557984921),(384,16980467938),(390,8633913996644156039340),(391,7158178974345475440754),(396,107214867447922),(401,98967590600871),(402,1121523312889266344),(403,1121523315237912727),(404,842274847359058035),(411,842273197957398643),(424,56524034363537195648860302),(425,1139531664017686696),(428,1121515067424546930),(429,824258247879999602),(437,14362239077),(438,76171476869363772042919952),(442,8597025012095827361942),(443,102816619380850),(446,824242854582894678),(448,34760307077106081101725702),(449,1121512318041210995),(453,9187451422445478813838),(457,6863013050369096867955),(460,1017931176080760946),(473,6863013050369298194547),(483,106115221397649),(506,76473192157743226671022218),(510,4464630015532946874406),(516,126457260597382),(526,7416487435122425118868),(529,1916963),(540,517946396431958042),(549,5838684185),(553,12483526670),(558,1022419930287661190),(600,112434676557185976996626482),(640,6510272537),(651,8486466123397393989648),(652,8634112177563386011744),(663,63228831522838),(668,1121523314298642585),(688,68723839295538),(689,130304208887976),(724,194620672491619),(725,194621209362531),(745,138550948364302),(769,1117020816129196200),(771,936849339149656214),(802,9298276034515498795176),(812,517972784442589210),(824,52896887902249042893193350),(835,136904700600412),(852,136904701509741),(884,14315123789751604543522),(891,10220333918252827754502),(894,15101075613),(899,129204361502859),(905,1035927981598785704),(921,118477903405421912725274630),(935,262473513392659557448776220682),(940,15503794321),(947,15705358563),(953,6241755206),(980,810742502202212376),(987,47834259341382),(1015,963869287847886934),(1017,1008886590141939808),(1025,1135035756072149085),(1036,586851588373342892506077077646),(1037,1139532215182966941),(1038,15772287149),(1040,123160135016604),(1060,9150548933144977547322),(1085,5838954521),(1105,15772000271),(1117,15570051160),(1133,483350),(1134,102816283287577),(1142,136903694557337),(1143,828762948495417479),(1147,483342),(1152,127558785491078),(1153,15772016813),(1155,3691192334),(1158,68723839295544),(1160,1121523864993988761),(1165,136902151102636),(1170,127005875364010),(1174,96218878427275),(1175,129204697268392),(1176,1040432131183337622),(1177,1121530462063755417),(1178,9150593972441799458873),(1181,58639802166859630468505734),(1186,129205167055014),(1187,1049465169229766826),(1191,138550948528252),(1205,15503745190),(1209,116560246309013),(1210,123155772080155),(1212,102816082436235),(1217,1777865),(1218,12953297041),(1223,102816753819802),(1228,9150639008432972570679),(1229,1116998270905163831),(1230,9150639005139001606187),(1238,66524816007216),(1239,139103993348266),(1241,16980344949),(1246,1139477232688496696),(1251,12483526678),(1252,1135035761441079388),(1260,136903694672041),(1266,8486326530506415587462),(1276,136905573990569),(1279,1040432130579177622),(1282,563016481593032760),(1284,30226244881179669325561862),(1288,68723839270941),(1290,16711999696),(1295,1704041),(1299,213009),(1303,385050),(1305,100616656593031),(1306,1058470169796796555),(1311,68727262249057),(1313,63228831531095),(1316,48384350666807),(1317,222108463186019),(1322,5838921754),(1326,138550948364315),(1328,56630755123282),(1332,116010826260627),(1338,47832514355250),(1339,1044962122311319752),(1341,136905574113496),(1343,8389402704),(1352,5838954551),(1354,8389402712),(1361,123709622329528),(1364,56630687957006),(1369,14026547288),(1370,139104060317793),(1374,16980467932),(1384,8117346601489736564881),(1386,127005942538415),(1388,5838921742),(1400,1121523314097250473),(1403,8389484573),(1404,1040438178900009135),(1406,8389279773),(1410,8486322025257118032006),(1412,1121515066753458342),(1416,794701),(1419,63227824889878),(1423,237582),(1425,63227757641747),(1427,117659959230487),(1428,138550948364335),(1431,563016481593196636),(1432,842257796472168470),(1433,66498742309027761852973196),(1438,63227824889881),(1454,127008761372873),(1455,48384350699527),(1460,1035930174715650106),(1466,114357598847068),(1470,1269782),(1472,68723839295536),(1474,116004383023126),(1478,139103993299117),(1481,139104932823221),(1483,833234658661392472),(1492,102816619602074),(1498,1116998272919207993),(1505,6510313489),(1509,68727597441077),(1510,117269494144196338226946082),(1515,122105197422654854925770786),(1516,819754099772031030),(1519,96218408689799),(1520,129205167055002),(1522,119311374639250),(1525,893009),(1527,1058470170870497418),(1529,106114214789273),(1530,106115020095641),(1533,3691225113),(1536,127005338452137),(1540,127005338247303),(1545,129205167054990),(1546,1040432681274695830),(1548,127555094290574),(1555,129205704016046),(1560,860241),(1561,56523075042764573104979992),(1563,385046),(1565,48384350765111),(1568,129207784399021),(1575,106665178685613),(1582,1040455773099180166),(1591,102816082665626),(1598,1008908581582118970),(1602,13355270158),(1605,8121000024),(1613,96218610016391),(1614,873799495061987494),(1615,873799495061987497),(1617,129207784300717),(1618,6752183906659150979086),(1623,15503990985),(1627,1121512868468334737),(1630,1121523862846480534),(1633,8744815164959368052930),(1637,9150548930945954291766),(1644,138554169589835),(1645,1040455772025577647),(1647,11745411211),(1654,139101241450653),(1658,106114214731921),(1659,129204361732238),(1665,128106460790951),(1670,129207784399023),(1672,11745214503),(1673,11744370703),(1675,16711811241),(1681,1135033558256771143),(1684,96218408681606),(1692,9298122849998177460310),(1698,968375087236792473),(1701,16980345005),(1709,1135009370880311383),(1713,16711999683),(1731,517946396499173398),(1733,824254950418882710),(1739,53331682877454),(1741,98967791960232),(1743,1058448729051619497),(1744,63227757641750),(1746,7158178974346951868550),(1747,1008905284121591904),(1749,139102986379445),(1751,963872585039691799),(1759,56630687907887),(1762,1121502972125503657),(1764,7932973744041330139274),(1765,1103488573884522677),(1771,7158178969947429101702),(1779,1067480117562171565),(1783,8120967241),(1785,6863017558368784269427),(1791,129207784300683),(1800,15839535249),(1803,1139540460647653546),(1804,12953297049),(1807,7181443101),(1810,11745443879),(1814,1139512972722692265),(1819,483375),(1823,64684246648835860362362935),(1825,136349106503695),(1828,100617059377291),(1831,16980467920),(1843,1116992773616238712),(1848,15503851689),(1849,12550815766),(1853,5838921775),(1858,11745411094),(1859,65288783368158364753363089),(1862,68727195131991),(1863,130304678666394),(1864,63779392643122),(1867,9187527987488173162550),(1871,1425430),(1873,7674750842310646415500),(1874,1425434),(1876,55616380669045303061651592),(1879,247725470584586255),(1880,102815948292142),(1884,68727194968093),(1886,3691372569),(1891,123154966773782),(1893,8597191663976556691608),(1897,5838856217),(1898,100617059377294),(1900,1139547609419391129),(1904,101167352037423),(1912,1139541007517171728),(1915,824194469963718682),(1917,53332220239894),(1924,7158165463545855164550),(1925,100617059385513),(1926,136355214311597),(1932,1134986277444886544),(1941,9187451429043555442842),(1943,63229100089386),(1958,102266795638811),(1959,128108541304966),(1978,3691192337),(1979,3959873561),(1980,7248633898),(1988,1053965464550211610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x38e0bd81a91a19 0xa2048c0911829 0x89413282710482 0x385c09f4029924a) (w 0x9cc4d786330352 0x206c0ff41279206 0x4ce10782a2825b 0x45408987db106a)) (q (w 0x44e01c8c371d7a 0x6b40518179041d 0x20d415180690362 0x4ca09ac0390fb6) (w 0x5e41e387830ede 0xcfc0d680a300ea 0x4d408b8f75120e 0x4fe19a81410072))) (q (q (w 0x1f243da81790265 0x241c5fd81ad0146 0x4fc01c8135022e 0x241c689831e8267) (w 0x44c09a801f022e 0x13ac58441138266 0x11142c841179be6 0x8aa099c47308d6)) (q (w 0x6c40d680a302f2 0x24ba034c03900d2 0x1b042388357103a 0x12c433a8a7f13f2) (w 0x78c40284230cba 0x1d8403481d703b2 0x2c4415182190442 0x1444285851309ea)))) (q (q (q (w 0x236c0518000826b 0xb0209fc0390362 0x1c440bf8e37144e 0x50c1158001077a) (w 0x196c24e813f022a 0x7940f587f50cba 0x4d42de85b703d2 0x173209ac0390626)) (q (w 0x150445781af08ca 0x322c32d88b9142a 0x11c42de85b90b6e 0x108c55e88088297) (w 0x52c151822100d2 0x164c2a7855108ee 0x1d409a8a950b1e 0x26408980531622))) (q (q (w 0x2d72034c1410b0a 0x26455e812d02ba 0x28c1c040758b0a 0x5fc5d488568227) (w 0x44c0d7413582da 0xc942668ad08227 0x276453d824f0426 0xc9c1448cbd0a3e)) (q (w 0x26450a8d630be2 0xbdc1dc41418b0a 0x45a0a5c2d1068e 0x2641128c150472) (w 0x161401283630b0a 0x285431f8ab4822f 0x26c1b083570f52 0x1a1a04dc11700d2))))) (q (q (q (q (w 0x45c04d87b30aaa 0x2ea43d4409b80d2 0x12b40b6879b196e 0x1dac68b81130192) (w 0x11c423b84f505aa 0x155453f8a951786 0x1e9c029879d0d4e 0x45e58887a10f26)) (q (w 0x8ac05183fb08dd 0x169c0c980db0ea6 0x1e4c18087ad086a 0x45c0a7c7b30072) (w 0x45e0d487ab1622 0x3d3c2798a690705 0xd8c47789110a56 0x26c08b80250262))) (q (q (w 0x1a42c2809909a2 0xf413182e28137 0x6d41a882af0e0e 0x5940b38051017a) (w 0x5ac78483e50982 0xf5c2478a690cc2 0xa0c06e405191de 0x3944b983091e12)) (q (w 0xf4c20483e5083a 0x23bc162805109e6 0x161401280991a8a 0x95a028c22d0262) (w 0x3d3c48040bd9276 0x88c01982b081bb 0x1a019c02501ba 0x4c40128393189e)))) (q (q (q (w 0x1e2c28099045a 0xb1a06ec17f1085 0x214c42b865b0cf2 0x5fc426885105c6) (w 0x6bc06b80e58072 0x152208bc1b10266 0x60c072819f1e32 0x34c07880e71622)) (q (w 0x99c12486db01be 0x25c02385630522 0x123c1eb8299022e 0x26417883230502) (w 0x37fc5f740df804a 0xc8c06f803504d2 0xf5c00380bd05e2 0x1441aa803309e6))) (q (q (w 0x9404d80990352 0x1e11681310b0a 0x55c07d80ef033d 0xa441d98243015a) (w 0xac466f82490db6 0x2641dc89250052 0xcd4112816f00a6 0x24c409e8de7182a)) (q (w 0x940988091045a 0x1e04d80070b0a 0x336c09e890302b9 0x22ea014c9310122) (w 0x13a429480290c06 0x4c4116800709ea 0x26c2c28099004a 0x6a454a814e800f)))))) (q (q (q (q (q (w 0x2fac53f40298f56 0x2c440a78555165e 0xce3d581a90f62 0x1ea464f81631c59) (w 0x1ecc3c88d4b00ea 0x164453f82610a9e 0x26404d87a10066 0xd600380690b0a)) (q (w 0x249466f807f06f1 0xd42388ad51ce2 0x161404c8033044a 0x1a404d800700a6) (w 0x1ea412383748067 0x11c4327864d1d1e 0x5b43cd8ba91b2e 0x30dc5178e370222))) (q (q (w 0x1c019801f014e 0x8d4055400780d2 0x193c16285e70636 0x11c41a089ad071e) (w 0x162c33e86ce8067 0xa4313814f05aa 0x285432681a90f56 0x11dc2388b110f4e)) (q (w 0x26143ce80330f62 0x5fc0b9879b0f22 0x2c443c987a702da 0xa623d876b0f32) (w 0xa40d6818b0225 0x1e643c987a708ee 0x1ea40b0810e8053 0x1eb43d88b8d1726)))) (q (q (q (w 0x234110818f1bde 0x28bc0d7825f003e 0x2c443c987a7035a 0x13d4259854f0072) (w 0x103c115809e806b 0x150c234846b0042 0x1ecc01a805182f2 0xa453f85910b26)) (q (w 0x1e643d387930072 0xd601c80508053 0x1461658eaf0555 0x1d62c980350b21) (w 0xbe42d48d110ba1 0x103c20b84690a7e 0x29fc04f818f1bde 0x83c11587450ec6))) (q (q (w 0x48408e808d013a 0x9403a81ad035e 0x26403480070052 0x1644259858509a2) (w 0x8c439940758b26 0x12744d9865e80ff 0x6bc051807f01b2 0xe401a8841035a)) (q (w 0x1a4003807514fe 0x164c2c284d10132 0x201201ac5910a9e 0xcd435686751266) (w 0x7643ed831b0cba 0x161404c81d703a6 0x213409388b080eb 0x14fc16588bd0c1a))))) (q (q (q (q (w 0x20d432d865d14fe 0xd42de85b70b76 0x942c8859300ea 0x26403480070052) (w 0x28fa01ac58509a2 0x3b6449988410cea 0x26405c8e9706d2 0x1934313864f0b0a)) (q (w 0x1d640968bd880eb 0x9443dd89471802 0x393c41d82b31c3e 0x1d441f828f1082) (w 0x1934313864f105e 0x2640348029004a 0x11ec3ba858509a2 0x1d6003803508e2))) (q (q (w 0xcdc02388f71051 0x193403a81fb0526 0x11c42c28099000e 0x240c66c4075806a) (w 0x211c1048ced051e 0x6bc22987df10ae 0xbec02385c711ee 0x7ec0fa8293066e)) (q (w 0x366a03fc627004a 0x26e23880251ce2 0x1ed43e480330f7d 0x5c75487bd0fa6) (w 0x9341258cf51936 0x1dda019c4710c9e 0x5b4019820101c6 0x94458f88f7035e)))) (q (q (q (w 0x251c046806d0222 0x11c43278161007e 0x26c6cd847b08e6 0xce03f8627004a) (w 0x5ac078882107e9 0x191407e84f3036a 0x6a44bc8d0d1b92 0xf740fb87130132)) (q (w 0x1614012898307ca 0x60c6d58166807f 0x123c0b580e71042 0x26407e84f3036a) (w 0x3722036c3e50b0a 0xfc036812f160a 0xf744c1841f0856 0x940fb87130c06))) (q (q (w 0x6d403d403f8b0a 0x236c4e3808d108e 0x94088812b0362 0x134403480070052) (w 0x161404c803508e2 0x7cc054807a80db 0xa3c42b407b836a 0x13ca04dc8f70ba6)) (q (w 0x21466181fd0946 0xac4066827d1a06 0x2c04d808d008e 0x189c0da812d00f6) (w 0x193c01f8c090eb2 0xd403f803308e2 0x1c014802500ea 0x1614268809900d2))))))) (q (q (q (q (q (q (w 0x10e463e400b80da 0x118c023854b04a2 0xff203dc03d08a6 0x2174423888b0406) (w 0x1ec70c800b12d6 0xcc238864f007e 0xa403a803500fe 0x13442c2809900d2)) (q (w 0x36c0fc400b800e 0x220c00b8435008e 0x4e21180390026 0x6bc042c16d05b9) (w 0x884284858e8137 0x3de446588b10012 0x28c023822b04a2 0x4c0f980d30136))) (q (q (w 0x2c04589790846 0x193c01f85c71812 0x11cc23b8471004a 0xcc03f86270072) (w 0x1a4014803500ea 0x161404c800709a2 0x4b45ae87868013 0x387c306876d0b4e)) (q (w 0x18cc778815d086a 0x1df43c6828f0f1e 0xcc313847b0012 0x1a4014803500ea) (w 0x161404c800709a2 0x2601a84710c9a 0x1df4100863503b5 0x3a1c03d400b8c4e)))) (q (q (q (w 0x1a6c005831100da 0x23b42b183691266 0x28544a382510a56 0x1a40038029004a) (w 0x2432785fb09a2 0x26403a84710c9a 0x2e01a847b0b0a 0x343446688030d9d)) (q (w 0x3b6449986750016 0x9442b18f7906d2 0x285431381a9128e 0x94476864d0c9e) (w 0x24295803508e2 0x26403480070052 0x11a003c4d10b0a 0x5fc0d7843904a2))) (q (q (w 0x196418088a68013 0x22b411283890352 0x11c1cd82b104a2 0x5fc47b8ef7011a) (w 0x24419805310c2 0x212c2c280070132 0x5fc7528585000e 0x262c280071096)) (q (w 0x22b432e83010a31 0xd1c1dc83a50606 0x8fc38d8bd70296 0x5040d481b1022a) (w 0xaec01287810f4a 0x22843f880990532 0x2184189800906f6 0x5e44ba816d00a6))))) (q (q (q (q (w 0x369a005c585000e 0x2c00f8dc5189e 0x1c2c28ba910ee 0x2e00481af02da) (w 0x2292009cc6f1b4d 0x229c128802d1e5e 0x367c14f8c9d02ba 0x21dc00981f5042e)) (q (w 0x172c10a40299752 0x944358865d0552 0x2f5c1c8814b0cf6 0x45411f87090e36) (w 0x9415b87a5069e 0x6c40888029003e 0x5b40bc800b1156 0x22843f88099035e))) (q (q (w 0x2184189800906f6 0x2e2c2800700a6 0x218445087f10045 0x8e003858500a6) (w 0x1e94455834f0779 0x7c009822d1b8a 0x21dc0b68ba90046 0x1c02988610012)) (q (w 0x2e0d7800b0b0a 0x89421a85190c25 0x94413982b1114e 0x2340538047003e) (w 0x161400380990016 0x28449a400b8012 0x19642a7831b0dbe 0x229c7bc86271f12)))) (q (q (q (w 0x369c042883304a2 0x1464604821b0fe6 0x32c45384350c26 0x94413282710406) (w 0x11c1588c130f02 0x552009c08d012e 0x3212011c21b044e 0x57445385e5086a)) (q (w 0x8e43b8023128a 0x3434453851904a5 0x4740b680230352 0x4c0d881af0242) (w 0x20cc01c837b003e 0xa6475e82328027 0x26400588330026 0x1e00480070b0a))) (q (q (w 0x261a780bb1769 0x6b2005cc4f1235 0x1c2c3401382f2 0x9603e8da48047) (w 0xa61418c33071d 0x1b02016c98f1e55 0x9c019c3571b96 0xd60038873012a)) (q (w 0x3b1c3e3820710c1 0xb2c0b88051063a 0x1fc442580870362 0x1c448811b1142) (w 0x9641a181ec807f 0x31bc162801f063a 0x2b64009816d071e 0x46c45087f1010e)))))) (q (q (q (q (q (w 0x11e14080071122 0x6b461b816d1d61 0x141c09a844a80a3 0x1b6003809500d3) (w 0x5fc03ac39b1ded 0x2124036879d00f7 0x1c04a80111ab6 0x2ed471f406d8046)) (q (w 0x1c424806d1996 0x14c5488cca80db 0x1c424809500da 0x1f1416f8ba880db) (w 0x227c42f85150336 0x14c003889d0fda 0x1c1b5801100d2 0x1a6011800300da))) (q (q (w 0x3a4409f81230001 0x19dc03980390003 0x1e4c3d887a30f66 0xbcc008831300d2) (w 0x1b41bd8023000e 0x2c9c5da8b3080d3 0x25c1b6407d800e 0xf041c781c7058a)) (q (w 0x6b40b6898f00fa 0x332c0138b270362 0x8c008806d00d2 0x1d43ce4069800e) (w 0x5fc593806d80a6 0x356c43d807591b6 0x440038849012a 0x287c358407d8046)))) (q (q (q (w 0x1e8c42f8d39069e 0x8c008803b113a 0x5b40f7407f800e 0x21608c844b0362) (w 0x1cc01c8bcb0001 0x1ec43d9879d0cee 0x14c03f80850f26 0xdec03480110626)) (q (w 0x151a000c02300fa 0x1cc23381bd0186 0x234c4028e671c86 0x14bc7468a4a80d3) (w 0x1e4c3d9823f008a 0x134c01080690a0e 0x6c40d68da100b2 0x46658027164e))) (q (q (w 0x8c008803b06d6 0x50c1dc4001800e 0xb7c3e283ab00a2 0x6cc01287ef071e) (w 0x21cc01a889f10be 0x13d400380950f46 0xc02980010022 0xea436840358046)) (q (w 0x8ac11086e90c5a 0x894002815b0696 0x37402c80a3003e 0x14c22581b1186e) (w 0xcc0698d5b06d6 0xcb4088819d0272 0x2c2436086750536 0x7dc0fd82f306ae))))) (q (q (q (q (w 0x400884f5000e 0x13ec28280230006 0x228c4974005806a 0x236c74688531daa) (w 0x30dc00f81b1011a 0x8c0088d5b0232 0x1ba034c005006a 0x6cc08c807f80a2)) (q (w 0x427a800500d2 0x1b2002c023006a 0x94014406982fe 0x1a43cd81b30066) (w 0x1ecc24b8afd0f22 0xc01a80050f42 0x4011801109ea 0x1f7c504802e800b))) (q (q (w 0x125c7bb807309c2 0x6c4051844b00b2 0x9c1b589c700ae 0x2c9c0088d5b000e) (w 0x9c27d85050046 0x9a014c007000a 0x7a017c0070896 0x348c75e807f15e2)) (q (w 0x1c01380111082 0x2bc4460403387e2 0x14bc746801f00ba 0x13841f88ed300fe) (w 0x125c2708033092e 0x5b40168007004e 0x427a8029005e 0x8c0038005164e)))) (q (q (q (w 0x7c5f087ac8003 0x30dc746879b02da 0x1ecc3cc8a91035a 0x140138b270002) (w 0x60118011000e 0xc002c30f0055 0x9c04a802980a6 0x44000829d000e)) (q (w 0x2ea4042402f8046 0xc1cc802b08ba 0x3de2019c00700a6 0x232c12882210c52) (w 0x28c07983910456 0x6c40b6817d003e 0x332c0d68013186e 0x201408c807d0066))) (q (q (w 0x141427d88d31172 0x44003802f0a0e 0xa2017c0010046 0x1c013809510e6) (w 0x25c33887768067 0x30dc0d8801f011a 0xafc001859911b6 0x43400384f50476)) (q (w 0x6c201ac0230002 0x168c0de88db057a 0xac01d84f5006a 0x464000802300a6) (w 0x8c000802f0066 0x28c6888100806b 0x20a402bc01f011a 0xcc46d8c370362)))))))) (q (q (q (q (q (q (q (w 0x40198119006a 0x11741c740358046 0xc0c883990056 0xb202ec00700a6) (w 0x1440d682bf02da 0xcc08c806d800e 0xbc01a8073821a 0xbe000802309ea)) (q (w 0x1f43d080010051 0x15a014c023005e 0x332c5938ad9186e 0x403e837b0052) (w 0xa601780070f46 0x1ecc00380750f35 0xbe011802f0022 0xbc02e8b2700d9))) (q (q (w 0x13d40038029021a 0x352000c0010046 0x2e14082402980b2 0x9c0008efa805f) (w 0xd140174035964e 0x44502889e80af 0xd3c002805d800e 0x21cc029800310be)) (q (w 0x1c013889d012a 0x40118b17000b 0x401180050232 0x1d617388c480db) (w 0x2da203ec2111071 0x46ad84df121a 0xc0c0834f0022 0x3c02981590056)))) (q (q (q (w 0x3c000807d0002 0xa7400780750232 0x8c002801100da 0x15c03a407f8002) (w 0x1fc08d806d001e 0x160118001000a 0xd3c02e830f0039 0x21cc029800310be)) (q (w 0x1c013889d012a 0x232c74688d280bb 0x38dc57c801e80ff 0x2141878856810b) (w 0x215a042c83f053a 0x21419a890d00ca 0x44469883f0006 0x215a032c01d10da))) (q (q (w 0xc7406082c511ba 0x1b443680651336 0x464008807511a6 0x4011800500ba) (w 0x5444c2878c80cb 0x46403280531cce 0x4011800500ba 0x56461b800880cb)) (q (w 0xb0c37b4009869e 0xc1425c848f01f2 0x51c26f84dd0036 0x4c02c86750292) (w 0x6b40d886b311b6 0x18a009c01d031a 0x1940048013005e 0x1b400e800100ba))))) (q (q (q (q (w 0x36ba004c0050046 0x4e593890d061e 0x402e81190011 0x6b2004c023000a) (w 0x1b402b80630396 0x4002805d00ca 0x1c0048053164e 0x9543a740058046)) (q (w 0xe241da839700b6 0x1e6c0bf838511ee 0xcb410182c50322 0xcd41a683490276) (w 0x4443d887930f4e 0x1e8c091811f164e 0x3a004c007000a 0x6e10887ab162e))) (q (q (w 0x2e5c19682c50215 0x1e8c3d880011486 0x7600287b3000e 0x143d080090025) (w 0xc00e802b000e 0x6c0888b270246 0x401180110f66 0x1e7430280070f46)) (q (w 0x440114009800a 0x2c9c00d85868027 0x14c00387a30002 0xd4a004c0050012) (w 0x1934327863f048e 0x11c42a78331065a 0x163c0888b27066a 0x477d89bd0b26)))) (q (q (q (w 0x1e9400387a30f62 0x1e8a00dc0050022 0x243d680071d1a 0x1400d87b3000a) (w 0x1ecc0008a94803b 0x94a02bc0050036 0x36c10888db0b56 0x16e21a8b5f0072)) (q (w 0x1a43cd8dd706ed 0x7c02d8b270006 0x83c0578745179a 0xe45af8bcb0456) (w 0x1e94015843501b6 0x1e4c3d3800100ae 0x1c3d187b10f42 0x1ecc00e879d0f5a))) (q (q (w 0x2600480050036 0x15041e181bf0341 0xcec61d8791054a 0xbc0b9817d0042) (w 0x236c0d681b11492 0x1e643d187b10002 0x14c593801d000a 0x252002c0070012)) (q (w 0x1f12004c0071ce6 0xcd4508838f05be 0x940048111065a 0x454a88910006) (w 0x21cc04a8027000a 0x217c0098007113e 0x260008b3d000e 0x2400380330b0d)))))) (q (q (q (q (q (w 0x6e031802a8027 0x6b426e854101d1 0x8600381e6803b 0x7c28b81bd0ce1) (w 0x23405380970082 0xafc00180010362 0x140a980070042 0x2292010c0230056)) (q (w 0x82017c2111df6 0x8600480130232 0x263c25d8ecb0d7d 0xb6c225816d005a) (w 0x4640008007003a 0xc72019c0050212 0x28c0a6833f054a 0x6b40d880dd00b2))) (q (q (w 0x2f92020c01b0232 0xb6c2ca859d01fe 0xcc015804100e6 0x24002800705e6) (w 0x20ca019c0210026 0x740108501008e 0x54c0038033057e 0x1400480130232)) (q (w 0xa406e401d8002 0x6c40f581e30672 0x4640008041035a 0x8400e801b0026) (w 0x2df41c840218012 0x16742968b330522 0xac01080730b2a 0x54c01982bf003a)))) (q (q (q (w 0x4640048005000e 0x24c07040098026 0x3b2009c0070be2 0xd200ec0050002) (w 0xfa010c00700a6 0x20cc43b801f0016 0x2c9c0028021186e 0x2e0048053000e)) (q (w 0xc8a010c0210011 0x2bc41588cf70032 0xfc4046801f0196 0x20cc52481b1186e) (w 0x9c00280010042 0x240298007164e 0x4017400b8016 0x14c0038b27004e))) (q (q (w 0x2c5a005c0090016 0x1c59380270002 0x2a8a00cc00900a6 0x222010c35906ce) (w 0x4340048021018e 0xa6002800b0032 0xfdc02888db10a1 0x4345248021057e)) (q (w 0x9c03e80050032 0xa40008007164e 0x26005800900a6 0x140008ab31429) (w 0x342005c0090f4a 0x83404e81af00c2 0x48c3b9847714c2 0xfdc108858f0b26))))) (q (q (q (q (w 0x1e9c000800b0f56 0x1e9400387a30f26 0x743d9400b8012 0x243d28001152a) (w 0x94498400b8016 0x1a4026879b003e 0x2c9c09281230006 0x1e840028b170222)) (q (w 0x290c3d580110f66 0x2c00080070f46 0x1aa430640198012 0x2d7c10787450b56) (w 0x1400080db0072 0xec00387a30f26 0x3c3d684350b8e 0x16004800b0032))) (q (q (w 0xc18780690f35 0x143d58211164e 0x1e8400080190056 0x443d980070f46) (w 0x1e42002c0090016 0x3c3d68af70dfa 0x2c9c10887ab0032 0x443d9800500a6)) (q (w 0x400487a30016 0x8947424001800e 0xb463782ac800b 0x361c1da80a48013) (w 0x2541be806a8017 0x2e0200cc001000e 0x64013400b8016 0x2c46cd4019800e)))) (q (q (q (w 0x222c00ec00100ce 0x41af82ee8043 0x1b0c09b8b08804b 0x1742014c00106c6) (w 0xb61fb8aa91862 0x174404685e71831 0x22017c3f7005a 0x6b40d8816d011a)) (q (w 0x24046838a8013 0x26000812515b2 0x1604881110009 0x1c04789030112) (w 0xc465240338046 0x174c018cc370222 0x97201ac0a70102 0x461b8111103a))) (q (q (w 0x4401d80350073 0xd60118033003e 0x309c081804b033d 0xe40b6803d0222) (w 0x70c00f8a2f186e 0x8dc01d881d0112 0x8c01980350002 0x25451a80188067)) (q (w 0x9d40104019800e 0x10bc01480eb0c4a 0x14bc3db84f50246 0x2c8c65184971486) (w 0xdac012806f07ee 0x56c6518019000e 0x328c686801900e2 0x6601180330352))))))) (q (q (q (q (q (q (w 0x1c04a8c41016d 0x12d450440218002 0x2aa45218e910826 0x840ad8dbf0246) (w 0x44406b89e5058a 0x1c45178c37014e 0xdac0d480030076 0x7c00380330046)) (q (w 0x3a3c12e40198032 0x82c5eb40218002 0x297406e81231796 0x19340108095133a) (w 0xaa408881d500be 0x30dc0b680d7054e 0x7c0038a2f014e 0x384101822506d6))) (q (q (w 0x4401d800718ba 0x640ae80230006 0x1f1416f83908043 0x227c7978af704a2) (w 0x4400380951132 0x125c3db40258006 0x1ec429402999b2 0x37403b40339d1a)) (q (w 0x69c1fb80290066 0x8c0088019000e 0x994712802e8053 0x14bc088802900d6) (w 0x640d38001004a 0x9601180070042 0xb5c74786070019 0x1c04a88731b4a)))) (q (q (q (w 0x80c1ba400d8002 0x34014802d1d1e 0x4444f2864d0c9e 0x28bc0538c3702da) (w 0x840d38025003e 0x8c001803b000e 0x2064708400d8032 0x2340058777108e)) (q (w 0x5447a680dd14ba 0x40d681b1138e 0x8c1b580110076 0x2e14c8007001a) (w 0x4940318f4d030d 0x9c01180110016 0x20fa005c007001a 0x4c2d28841008a))) (q (q (w 0x2240058d0d01e6 0x9c008808f1206 0x18140118007001a 0x29c56c80628027) (w 0x4c00f8019820e 0x8c003800d004e 0x210454888588027 0x4940598ad88043)) (q (w 0x1c013884110de 0xa6746883a804b 0x1ac40148e8d1331 0x9c03f80250cee) (w 0x8c0088007001a 0x32bc0708a770bce 0x1c008801302ba 0x13c42040138046))))) (q (q (q (q (w 0x6a4686800a804b 0x9a005c6050026 0xa200cc0070032 0x69c2978025024a) (w 0x4400c801f0016 0x8c003800d004e 0x3ae43dd400b8026 0x994194400d80c6)) (q (w 0x4e0058053077e 0x340928e19138d 0x1c02980270042 0x8c00580010022) (w 0x6600c801e801b 0x9c5f9801300dd 0x345fa800700a6 0x8c0058001038a))) (q (q (w 0x2c02980230032 0x3c2c09480168017 0x46c58a331c92 0x4e70c8000801b) (w 0x5e00581f704ed 0x2c17080f70599 0xa60058276804b 0xefc627836f0539)) (q (w 0x1c0a2800b0002 0x6240d18930805b 0xc3466f892503e2 0x25ac0058ad517be) (w 0x1c1c00e402f844a 0x24b4156401d9e1a 0x34a2019c0a91daa 0xbc11280230006)))) (q (q (q (w 0x2c011800f000a 0x10c46d826a800b 0x6c0038095024a 0x14017c0230016) (w 0x29c0188080800b 0xa1432082d88063 0xac01d87590c9a 0x2245948031053a)) (q (w 0x30dc08889ff06b6 0x7c01180110016 0x252018c001000a 0x6a01ac007032a) (w 0x7c01880399cf6 0x8c0038095000a 0xdfc15240058016 0x29d404e80a305ee))) (q (q (w 0x27243698ad914aa 0x31435e83350cea 0x76c29c85f70036 0xdc2b7857307b2) (w 0x1429b85a30a9e 0x1c04a803b001e 0x2c01581b90022 0x52002c0230002)) (q (w 0x10bc006890306b6 0x25c0a8846f0222 0x4428877707ee 0x1ec00380950016) (w 0x440028081129e 0xa74002801d0046 0x3600580230022 0x8c008800b0169)))))) (q (q (q (q (q (w 0x32945e58bcc801f 0x210c42b80a70456 0x38dc00ac84d0fbe 0x68c0ef8055001e) (w 0x44408f812313ca 0x254006801f186e 0x4414e8007000a 0x3601180030016)) (q (w 0x3d40d1803303bd 0x123c3bb82b5003b 0x10d406887b7012e 0x2c428885307ee) (w 0x1d9c0018007012a 0x1ec04040318046 0xc005801c8067 0xa84172401d8046))) (q (q (w 0x8c008800b0002 0xc400e8032806f 0x158400a401d800a 0x30dc088811f0246) (w 0x3c00e801f006a 0x1541628007012a 0xc008829d03be 0x1d9c01b81a30046)) (q (w 0x360058005001a 0x254092802f1d3d 0x2c006801b000e 0x240c15f400d8046) (w 0x2c0a98007019e 0x3e00680010046 0x1400f822f1dc1 0x8c001800b02a6)))) (q (q (q (w 0x16006800106c6 0x140078b751391 0x14dc2d1854f0022 0x2c01581b90076) (w 0x3400081cf0cea 0x20c75140058046 0x37452e80c90eee 0x6c40d6808d012e)) (q (w 0x54c06782bf0022 0x168c18c82850a9e 0x6e401d800d0a6e 0x254092802b0002) (w 0x2c002801b000e 0x29540ba40058046 0x254010800b007a 0x440028053000e))) (q (q (w 0x1600280130046 0xc1cc83d9061d 0xe011800b000e 0x31bc00b8079057d) (w 0x6c40d6808d02da 0xc013801b024a 0x8c0158005000e 0xe4013400d8016)) (q (w 0x3400f800f8006 0x8c0158005000e 0x54405f400d8016 0x12416982c5063a) (w 0x5b407980290ece 0xec0d881ad011a 0x6c09280010372 0x940038003004e))))) (q (q (w 0x4400680050056 0x22006c00b0046 0x9c000800d0a6e 0x8c01580030036) (w 0xe00380050016 0x2c011800f0055 0xc00f8007000a 0x4c01682fc8007)) (q (w 0x8c00081c517e6 0x8c00180530032 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h88 h94 h95 h109 h119 h120 h123 h125 h128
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
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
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
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1781,Z2693⟩,⟨⟨Z283,Z4093,Z283,Z283⟩,Z1076,Z2052,Z2977⟩,⟨Z492,(R u18 Z1305 18),Z2230,Z3493⟩,⟨Z650,Z1464,(R Z2379 u109 109),Z3909⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,Z953,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u15 Z317 15),Z4133,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1150 u31 31) u151 151),Z2093,Z3015⟩,⟨(R u15 Z529 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2253,Z3602⟩,⟨Z719,Z1510,Z2476,Z3927⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,(R u18 Z985 18),Z1905,(R u120 Z2795 120)⟩,⟨⟨Z388,Z4153,Z388,Z388⟩,(R Z1205 u56 56),(R u98 Z2152 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z565,Z1401,(R u45 Z2283 45),Z3765⟩,⟨Z820,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4070,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1046,(R u39 Z1959 39),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z434 65),Z1271,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z3229 u94 94) u128 128)⟩,⟨Z612,Z1429,Z2341,Z3848⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),(R Z2643 u119 119),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R Z1795 u103 103),Z2707⟩,⟨⟨(R Z296 u66 66),Z4099,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),(R u120 Z2056 120),Z2991⟩,⟨Z504,(R u82 Z1322 82),Z2235,Z3505⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2435,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,(R u98 Z1839 98),Z2761⟩,⟨⟨Z329,Z4138,Z329,Z329⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2115 u109 109),Z3085⟩,⟨Z541,Z1381,Z2258,Z3635⟩,⟨(R Z723 u94 94),Z1515,Z2511,Z3933⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u82 Z1010 82),(R u34 Z1917 34),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,Z1247,(R u98 Z2160 98),Z3195⟩,⟨(R (R Z590 u16 16) u140 140),Z1407,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3794⟩,⟨(R Z825 u79 79),Z1659,Z2597,Z3953⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2958⟩,⟨(R u65 Z443 65),Z1280,(R u111 Z2201 111),Z3323⟩,⟨Z616,Z1436,Z2345,Z3868⟩,⟨(R u18 Z896 18),(R u98 Z1739 98),Z2655,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,(R u34 Z1802 34),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨(R u15 Z305 15),Z4115,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1108 82),(R u45 Z2065 45),Z2997⟩,⟨Z512,(R u82 Z1334 82),Z2241,Z3545⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u45 (R u39 Z1854 39) 45),(R Z2779 u56 56)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4143,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2125 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),Z2265,Z3644⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1525,Z2537,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4059,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R u98 Z1937 98),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R Z405 u88 88),Z4166,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1256,Z2170,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z599,Z1415,(R u45 Z2330 45),Z3800⟩,⟨Z830,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,Z2011,(R Z2962 u123 123)⟩,⟨(R u65 Z450 65),Z1286,(R u111 Z2214 111),Z3359⟩,⟨(R u15 Z621 15),Z1440,Z2369,Z3899⟩,⟨(R u82 Z902 82),Z1746,(R u120 Z2678 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4025,(R u1 Z89 1),(R u1 Z89 1)⟩,Z949,(R u34 Z1814 34),Z2736⟩,⟨⟨(R u39 Z310 39),Z4119,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1129,(R u45 Z2077 45),Z3004⟩,⟨(R u15 Z519 15),Z1355,Z2245,Z3559⟩,⟨Z704,Z1503,(R u111 Z2465 111),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),(R u39 Z1868 39),Z2787⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4149,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1188,(R u34 Z2137 34),Z3112⟩,⟨(R Z560 u79 79),Z1397,Z2269,Z3726⟩,⟨Z816,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u34 (R u18 Z2557 18) 34),Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R u98 Z1944 98),Z2932⟩,⟨(R u1 Z420 1),Z1264,Z2185,(R (R Z3224 u125 125) u128 128)⟩,⟨Z607,Z1425,(R u45 Z2335 45),Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1695 65) 98),Z2630,Z3982⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4089,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1070,(R u39 Z2018 39),Z2968⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),Z2226,Z3424⟩,⟨(R u45 (R u15 Z631 15) 45),Z1446,Z2375,Z3903⟩,⟨(R u82 Z909 82),(R u39 Z1764 39),Z2682,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,Z1792,Z2697⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,(R u18 Z1077 18),(R u120 Z2053 120),Z2978⟩,⟨Z497,(R u18 Z1306 18),Z2231,Z3495⟩,⟨Z652,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2380 u109 109),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z960,(R u98 Z1836 98),(R Z2751 u125 125)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4134,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2094,Z3016⟩,⟨(R u15 Z530 15),Z1369,Z2255,Z3613⟩,⟨(R Z720 u94 94),Z1512,(R Z2487 u128 128),Z3929⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,(R u82 Z998 82),(R u34 Z1906 34),Z2799⟩,⟨⟨Z392,Z4155,Z392,Z392⟩,(R Z1208 u56 56),(R u98 Z2154 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z575,Z1402,(R u45 Z2285 45),Z3773⟩,⟨Z821,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3948⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4071,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1048,(R u39 Z1962 39),Z2946⟩,⟨(R u65 Z437 65),Z1273,(R u111 Z2197 111),Z3317⟩,⟨Z613,Z1430,Z2342,Z3849⟩,⟨(R u18 Z887 18),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,Z1799,Z2719⟩,⟨⟨(R Z298 u66 66),Z4100,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u120 Z2057 120),Z2992⟩,⟨(R Z506 u66 66),(R u82 Z1323 82),Z2236,Z3517⟩,⟨(R (R Z670 u79 79) u109 109),Z1490,Z2446,Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z964,(R u98 Z1841 98),Z2762⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,(R (R Z1176 u88 88) u95 95),(R Z2116 u109 109),Z3086⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),Z2259,Z3637⟩,⟨(R u15 Z735 15),Z1516,Z2512,Z3934⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R u82 Z1011 82),(R u34 Z1924 34),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R Z402 u88 88),Z4160,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1248,(R u98 Z2161 98),Z3196⟩,⟨Z594,Z1411,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3795⟩,⟨(R Z826 u79 79),(R u34 (R u1 Z1663 1) 34),Z2598,Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z446 65),Z1282,(R u111 Z2203 111),Z3325⟩,⟨Z617,Z1437,Z2355,Z3895⟩,⟨(R u18 Z898 18),(R u98 Z1740 98),Z2656,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u34 Z1810 34),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨(R u39 Z307 39),Z4116,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1109 82),Z2067,Z2998⟩,⟨(R u15 Z513 15),Z1341,Z2242,Z3547⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u39 Z1855 39),(R u120 Z2781 120)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4144,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),Z2266,Z3651⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1606,Z2538,Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,(R u98 Z1938 98),Z2912⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1259,Z2172,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z603,Z1421,(R u45 Z2331 45),Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,(R u39 Z2013 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z452 65),Z1288,(R Z2220 u123 123),Z3375⟩,⟨(R u45 (R u15 Z622 15) 45),Z1441,Z2370,Z3900⟩,⟨(R u82 Z903 82),(R u39 Z1751 39),(R u120 Z2679 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,Z950,(R u98 Z1826 98),Z2745⟩,⟨⟨(R u15 Z314 15),Z4121,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1130,Z2080,Z3007⟩,⟨Z522,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2247,Z3560⟩,⟨Z706,Z1504,(R u111 Z2466 111),Z3924⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u18 Z981 18),(R u45 Z1872 45),Z2788⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,Z1190,(R u98 Z2145 98),Z3113⟩,⟨(R Z561 u79 79),Z1398,Z2271,Z3729⟩,⟨Z817,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u34 (R u18 Z2560 18) 34),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R u98 Z1948 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z421 1),Z1265,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z608,Z1426,(R u45 Z2336 45),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z2636,Z3983⟩⟩,⟨⟨⟨Z275,Z4090,Z275,Z275⟩,Z1072,(R u39 Z2020 39),Z2969⟩,⟨Z486,(R u18 Z1299 18),Z2227,Z3488⟩,⟨(R u15 Z632 15),Z1447,(R Z2376 u109 109),Z3904⟩,⟨(R u82 Z910 82),(R u39 Z1765 39),(R u120 Z2690 120),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z1793 u103 103),Z2700⟩,⟨⟨Z288,Z4097,Z288,Z288⟩,(R u18 Z1081 18),(R u120 Z2054 120),Z2989⟩,⟨Z498,(R u18 Z1308 18),Z2232,Z3496⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u127 (R u111 Z2414 111) 127),Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,Z961,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u39 Z319 39),Z4135,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2106,Z3017⟩,⟨(R u15 Z531 15),Z1370,Z2256,Z3632⟩,⟨(R Z721 u94 94),Z1513,Z2488,Z3931⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,(R u82 Z999 82),(R u34 Z1910 34),Z2804⟩,⟨⟨Z397,Z4156,Z397,Z397⟩,Z1235,(R u98 Z2157 98),Z3177⟩,⟨Z585,Z1404,(R u45 Z2294 45),Z3774⟩,⟨Z822,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,(R u39 Z1965 39),Z2947⟩,⟨(R u65 Z440 65),Z1274,Z2198,Z3318⟩,⟨Z614,Z1432,Z2343,Z3854⟩,⟨(R u18 Z893 18),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4017,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,(R u34 Z1800 34),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z300,Z4101,Z300,Z300⟩,(R u18 Z1094 18),(R Z2059 u103 103),Z2994⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),Z2239,Z3521⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z965,Z1850,Z2773⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4140,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2117,Z3087⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),Z2261,Z3639⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1519,Z2513,Z3935⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,(R u82 Z1012 82),(R u98 Z1932 98),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R Z403 u88 88),Z4161,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1251,(R u98 Z2163 98),Z3197⟩,⟨Z596,Z1412,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3797⟩,⟨(R Z827 u79 79),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z447 65),Z1283,(R u111 Z2207 111),Z3327⟩,⟨Z618,Z1438,Z2367,Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R Z2670 u56 56),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z941,(R u34 Z1811 34),Z2732⟩,⟨⟨(R u15 Z308 15),Z4117,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1121 82),(R u45 Z2070 45),Z3001⟩,⟨(R u15 Z517 15),Z1344,Z2243,Z3550⟩,⟨Z701,Z1501,(R u111 Z2462 111),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u45 (R u39 Z1866 39) 45),(R u120 Z2782 120)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1184,(R u34 Z2131 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z558,Z1394,Z2267,Z3697⟩,⟨Z814,Z1617,Z2539,Z3941⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,Z1027,(R u98 Z1942 98),Z2920⟩,⟨(R u1 Z411 1),Z1260,Z2174,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z604,Z1423,(R u45 Z2332 45),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1692 65) 98),Z2623,Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4085,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,(R u39 Z2015 39),Z2965⟩,⟨Z455,(R u18 Z1290 18),Z2223,Z3415⟩,⟨(R u45 Z628 45),Z1442,Z2371,Z3901⟩,⟨(R u82 Z906 82),(R u39 Z1752 39),(R u120 Z2680 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,Z951,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4122,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1132,(R u45 Z2083 45),Z3010⟩,⟨(R u15 Z524 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2250,Z3582⟩,⟨Z715,Z1507,(R u111 Z2468 111),Z3925⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u18 Z982 18),Z1888,(R u120 Z2793 120)⟩,⟨⟨Z384,Z4151,Z384,Z384⟩,Z1196,(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z563 u79 79),Z1399,Z2275,Z3742⟩,⟨Z818,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u34 (R u18 Z2561 18) 34),Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4066,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R u98 Z1949 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z423 1),Z1267,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z610,Z1427,(R u45 Z2337 45),Z3842⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),(R (R Z2641 u119 119) u123 123),Z3984⟩⟩,⟨⟨⟨Z276,Z4091,Z276,Z276⟩,Z1074,Z2029,Z2971⟩,⟨Z488,(R u18 Z1302 18),Z2228,Z3489⟩,⟨(R u45 (R u15 Z633 15) 45),Z1452,(R Z2377 u109 109),Z3905⟩,⟨(R u82 Z912 82),Z1770,(R u120 Z2691 120),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R Z1794 u103 103),Z2706⟩,⟨⟨Z289,Z4098,Z289,Z289⟩,(R u18 Z1083 18),Z2055,Z2990⟩,⟨Z501,(R u82 Z1316 82),Z2233,Z3498⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,(R u98 Z1838 98),Z2753⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4136,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2112 u109 109),Z3071⟩,⟨Z536,Z1375,Z2257,Z3633⟩,⟨(R Z722 u94 94),Z1514,Z2499,Z3932⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,(R u82 Z1000 82),(R u34 Z1916 34),(R u120 Z2897 120)⟩,⟨⟨(R Z400 u88 88),Z4157,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1236,(R u98 Z2158 98),Z3194⟩,⟨(R (R Z588 u16 16) u140 140),Z1406,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3793⟩,⟨Z823,(R (R (R Z1658 u88 88) u94 94) u128 128),Z2594,Z3952⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,(R u39 Z1971 39),Z2948⟩,⟨(R u65 Z441 65),Z1277,Z2200,Z3319⟩,⟨Z615,Z1433,Z2344,Z3866⟩,⟨(R u18 Z894 18),(R u98 Z1737 98),Z2647,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4018,(R u65 Z30 65),(R u65 Z30 65)⟩,Z937,(R u34 Z1801 34),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R u39 Z304 39),Z4102,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1095 18),Z2064,Z2995⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),Z2240,Z3524⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,Z966,Z1852,(R Z2776 u56 56)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4141,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2119 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z547,(R Z1391 u123 123),Z2262,Z3641⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1520,Z2525,Z3937⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,(R Z1021 u88 88),(R u98 Z1936 98),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R Z404 u88 88),Z4165,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1254,Z2166,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z597,Z1413,Z2329,Z3799⟩,⟨(R Z828 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z449 65),Z1285,(R u111 Z2209 111),Z3328⟩,⟨(R u15 Z620 15),Z1439,Z2368,Z3898⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),(R Z2673 u56 56),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z948,(R u34 Z1813 34),Z2733⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4118,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R (R Z1126 u88 88) u94 94),(R u45 Z2076 45),Z3003⟩,⟨(R u15 Z518 15),Z1349,Z2244,Z3553⟩,⟨Z702,Z1502,(R u111 Z2463 111),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u45 (R u39 Z1867 39) 45),(R u120 Z2783 120)⟩,⟨⟨Z356,Z4148,Z356,Z356⟩,Z1187,(R u34 Z2134 34),Z3111⟩,⟨(R Z559 u79 79),Z1395,Z2268,Z3703⟩,⟨Z815,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u34 (R u18 Z2551 18) 34),Z3942⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4063,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R u98 Z1943 98),Z2921⟩,⟨(R u1 Z417 1),Z1262,Z2179,Z3220⟩,⟨Z606,Z1424,(R u45 Z2333 45),Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1694 65) 98),Z2624,Z3981⟩⟩,⟨⟨⟨Z244,Z4086,Z244,Z244⟩,Z1069,(R u39 Z2016 39),Z2966⟩,⟨(R Z483 u2 2),(R u18 Z1293 18),Z2224,Z3417⟩,⟨(R u15 Z630 15),Z1444,Z2374,Z3902⟩,⟨(R u82 Z907 82),(R u39 Z1763 39),Z2681,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u39 Z316 39),Z4123,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1135,Z2088,Z3013⟩,⟨(R u15 Z525 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2252,Z3598⟩,⟨(R Z718 u94 94),Z1509,(R u111 Z2470 111),Z3926⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4048,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z983 18),(R (R Z1900 u103 103) u109 109),(R u120 Z2794 120)⟩,⟨⟨Z386,Z4152,Z386,Z386⟩,Z1199,(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1400,(R u45 Z2281 45),Z3756⟩,⟨Z819,(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4068,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1044,(R u98 Z1950 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z424 1),Z1268,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z611,Z1428,(R u45 Z2339 45),Z3847⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),(R (R Z2642 u119 119) u123 123),Z3985⟩⟩,⟨⟨⟨Z281,Z4092,Z281,Z281⟩,Z1075,(R u120 Z2051 120),Z2972⟩,⟨Z491,(R u18 Z1303 18),Z2229,Z3491⟩,⟨(R u45 (R u15 Z634 15) 45),Z1453,(R Z2378 u109 109),Z3907⟩,⟨(R u82 Z914 82),Z1780,(R u120 Z2692 120),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
