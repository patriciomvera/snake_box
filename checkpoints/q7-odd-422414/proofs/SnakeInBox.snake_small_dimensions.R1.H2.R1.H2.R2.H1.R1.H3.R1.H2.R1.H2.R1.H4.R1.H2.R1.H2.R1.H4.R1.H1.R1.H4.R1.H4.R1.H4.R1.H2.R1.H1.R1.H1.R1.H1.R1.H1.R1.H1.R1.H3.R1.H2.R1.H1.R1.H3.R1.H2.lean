import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (lf 286727) (lf 90067113590792198824411146) (lf 133605092909203) (lf 3326211)) (node (lf 139279) (lf 133602810945683) (lf 1117012018962432152) (lf 15369109520)) (node (lf 119307280507029) (lf 136901614280857) (lf 57181517660230) (lf 16241279011)) (node (lf 1335331) (lf 6912925767) (lf 134706483716275) (lf 786499))) (node (node (lf 4764852231) (lf 7315234859) (lf 16443449557) (lf 3309875)) (node (lf 10805715081) (lf 12148170901) (lf 14698504347) (lf 10201333784)) (node (lf 32437539397651) (lf 32989308600346) (lf 16712016103) (lf 126455514972206)) (node (lf 1482921) (lf 13490512009) (lf 136905641320661) (lf 15369683030))) (node (node (lf 110512261111943) (lf 96218677297294) (lf 119311441748119) (lf 3244381)) (node (lf 7748434236364146507923) (lf 101717107957911) (lf 139103053766861) (lf 117658213859356)) (node (lf 120409073868947) (lf 35738221912093) (lf 130307900334283) (lf 133053121708086)) (node (lf 96218610196615) (lf 630859) (lf 66528238960728) (lf 15435874400))) (node (node (lf 13624254603) (lf 1581201) (lf 66526426882073) (lf 3187075)) (node (lf 5838659591) (lf 66524816023605) (lf 106994141352965631956762658) (lf 12885426211)) (node (lf 990879889489084556) (lf 1630403) (lf 139104127639725) (lf 12885450816)) (node (lf 7046897705) (lf 794697) (lf 68727262249052) (lf 133056342933606)))) (node (node (node (lf 1204359) (lf 102815948431499) (lf 8929206032956583854226) (lf 3244315)) (node (lf 3154239495) (lf 133603213598867) (lf 51133398278171) (lf 136349106503696)) (node (lf 119307817394325) (lf 136901614182553) (lf 128108608643271) (lf 16912449571)) (node (lf 811043) (lf 118210990497927) (lf 134156727894194) (lf 15436636262))) (node (node (lf 11208302727) (lf 15906218155) (lf 16443416725) (lf 3178821)) (node (lf 3422740499) (lf 16443154581) (lf 53332555817037) (lf 128653061865496)) (node (lf 6107127827) (lf 12550750362) (lf 136904835915945) (lf 138550143057966)) (node (lf 1876149) (lf 1663051) (lf 134706483601589) (lf 136353804124246))) (node (node (lf 756688309946753158) (lf 12953444521) (lf 14430134423) (lf 3342691)) (node (lf 117110136316053) (lf 101167352135830) (lf 139103053652125) (lf 15369207836)) (node (lf 981886983818403986) (lf 1581121) (lf 129758144512170) (lf 12482797626)) (node (lf 127004935774343) (lf 14832738507) (lf 136905641238745) (lf 16912449632))) (node (node (lf 11476885643) (lf 63225610018867) (lf 53332287234073) (lf 9663963152)) (node (lf 118207768879251) (lf 94300641436780481642561560) (lf 8929260084949279064226) (lf 14362001443)) (node (lf 1745010702) (lf 11953940565911115726914) (lf 139104127393965) (lf 12885688384)) (node (lf 15637749927) (lf 50033618231379) (lf 139104664527069) (lf 136355146301546)))) (node (node (node (lf 1335435) (lf 129205167055019) (lf 7852433491) (lf 3309861)) (node (lf 96216999387275) (lf 8929061900174174208146) (lf 50583642390554) (lf 10939990040)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 127558852821158) (lf 105564793733166)) (node (lf 1859747) (lf 1646665) (lf 68727597867123) (lf 16241942642))) (node (node (lf 11208417415) (lf 1433647) (lf 48934106488855) (lf 3293509)) (node (lf 5570453523) (lf 31339772698647) (lf 68725987057749) (lf 10469269532)) (node (lf 50031738707987) (lf 35738222026781) (lf 136904835670185) (lf 13087719478)) (node (lf 56628003282983) (lf 6107521035) (lf 9298276040563618513076) (lf 15369715802))) (node (node (lf 1812062219) (lf 1581231) (lf 53332287348821) (lf 3178861)) (node (lf 1677910035) (lf 35737953558581) (lf 1135028616763637916) (lf 136349911810076)) (node (lf 51131384569883) (lf 532536) (lf 68726792478797) (lf 12483035194)) (node (lf 127005875298439) (lf 14832738445) (lf 136905574121656) (lf 15705350250))) (node (node (lf 86321394720907) (lf 63225878437907) (lf 119311441764505) (lf 102264245534736)) (node (lf 118209782145171) (lf 106115288719529) (lf 893029) (lf 786467)) (node (lf 1745010702) (lf 1745097) (lf 1990771) (lf 128655746220096)) (node (lf 15637881001) (lf 50033618214931) (lf 16980476124) (lf 138555109113976)))) (node (node (node (lf 873787397950750854) (lf 8633859947400709554314) (lf 14832804051) (lf 3162411)) (node (lf 95667176464518) (lf 4094107701) (lf 14832853147) (lf 105563317338136)) (node (lf 1946378259) (lf 33539064422427) (lf 66527500755017) (lf 119858445107246)) (node (lf 1384611) (lf 860233) (lf 112434528969722038816768052) (lf 16913031292))) (node (node (lf 1122313) (lf 3154460686) (lf 48384350666774) (lf 3277139)) (node (lf 14161207443) (lf 30790016974870) (lf 68725987057693) (lf 102265050841116)) (node (lf 120407060603027) (lf 68723570860077) (lf 59380809351242) (lf 12214640694)) (node (lf 56628003266567) (lf 129206375243915) (lf 2039929) (lf 136354072559706))) (node (node (lf 5033385995) (lf 1417361) (lf 66526963769431) (lf 3285391)) (node (lf 47832447000599) (lf 66524816023607) (lf 6510313560) (lf 12214255651)) (node (lf 121506572230805) (lf 581699) (lf 16980484331) (lf 128655343566906)) (node (lf 8486322021408760414342) (lf 614415) (lf 2072701) (lf 16644874360))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 136903762026649) (lf 117657408552976)) (node (lf 1253401) (lf 136901614297257) (lf 1941733) (lf 15435874339)) (node (lf 106113677861009) (lf 1026937276964864194) (lf 63779392733234) (lf 14362001475)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 3195139) (lf 58827026571307))))) (node (node (node (node (lf 286739) (lf 102816082665643) (lf 133605361344659) (lf 3350935)) (node (lf 3154255887) (lf 102816619585683) (lf 1117012018828214424) (lf 126453501706256)) (node (lf 101715631349911) (lf 106115288604825) (lf 57181517660198) (lf 16241680498)) (node (lf 319523) (lf 5839052807) (lf 134706483585203) (lf 1597536))) (node (node (lf 2617434119) (lf 7315365933) (lf 14564368533) (lf 3178809)) (node (lf 720655664502898824) (lf 16443154611) (lf 990912328639266970) (lf 10201374744)) (node (lf 32437539397643) (lf 32438948806682) (lf 15638257865) (lf 128654538260526)) (node (lf 1876137) (lf 15638143177) (lf 136905641320629) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 12953444525) (lf 14564384967) (lf 3318163)) (node (lf 86321931657363) (lf 101717107859607) (lf 121510733389981) (lf 119857237147676)) (node (lf 120409073868939) (lf 68723839311917) (lf 130307900334251) (lf 136351656640566)) (node (lf 127005338443943) (lf 7315497035) (lf 66528238960696) (lf 15704342624))) (node (node (lf 10403045515) (lf 864786797510852752) (lf 66526963769429) (lf 3219847)) (node (lf 5838921751) (lf 35737953443865) (lf 106994141370980030466244642) (lf 12886237248)) (node (lf 990878240020267148) (lf 1663171) (lf 130307900154029) (lf 13087801408)) (node (lf 1384615) (lf 794641) (lf 68727262249020) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 1744981) (lf 3178789)) (node (lf 122887) (lf 6863008549520194945170) (lf 50033349713947) (lf 138548129792016)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 128108608413863) (lf 16912769148)) (node (lf 1368227) (lf 127008023044231) (lf 134156727763122) (lf 15704342595))) (node (node (lf 13355786375) (lf 1417357) (lf 1761367) (lf 3195205)) (node (lf 5570224147) (lf 1098979476296319124) (lf 68725987057755) (lf 133051108442136)) (node (lf 3959644171) (lf 102816283967642) (lf 16712016073) (lf 102266795671606)) (node (lf 1026919682631073954) (lf 6107537483) (lf 139104933028053) (lf 138552827412566))) (node (node (lf 900812294115631238) (lf 11745435793) (lf 14430036119) (lf 3211625)) (node (lf 954862087250813074) (lf 101167352037526) (lf 1135028616763703500) (lf 126454307012636)) (node (lf 981886983818403978) (lf 4362567736) (lf 129758144315562) (lf 13087752250)) (node (lf 100617059360903) (lf 15906480331) (lf 136905641238713) (lf 15435874405))) (node (node (lf 13624369291) (lf 32439284424723) (lf 66526963769369) (lf 10939924496)) (node (lf 100615582834823) (lf 106115288719541) (lf 8929278099347788546210) (lf 14362632278)) (node (lf 213014) (lf 1679555) (lf 9298226494919463764140) (lf 12885729344)) (node (lf 1515689) (lf 63227757764691) (lf 139104597410012) (lf 138554169589866)))) (node (node (node (lf 1597579) (lf 129204361715851) (lf 7852466261) (lf 3326245)) (node (lf 96216999387271) (lf 8929061901273685835922) (lf 50033282596890) (lf 95667712540696)) (node (lf 7969822190145161576584) (lf 1531963) (lf 127558852591782) (lf 11677491246)) (node (lf 434217) (lf 598087) (lf 66528306159701) (lf 16643981379))) (node (node (lf 13355901063) (lf 25841409253391) (lf 47834326425623) (lf 3342661)) (node (lf 12013707411) (lf 30239992635415) (lf 53332555767837) (lf 10940022812)) (node (lf 50031738707979) (lf 68723839311931) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 56628540153895) (lf 7181262859) (lf 9150688575524852891828) (lf 126458467762266))) (node (node (lf 2885804043) (lf 1433745) (lf 66526426882133) (lf 3244397)) (node (lf 1677910023) (lf 66524279136309) (lf 1794263) (lf 138548935098396)) (node (lf 88521223397525) (lf 12953526433) (lf 68726792478765) (lf 12483076154)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 136905573990584) (lf 16241279077))) (node (node (lf 112710479093899) (lf 92484965266054652776169490) (lf 136903762043081) (lf 105562780467216)) (node (lf 118209782145159) (lf 106115288719513) (lf 958565) (lf 1335392)) (node (lf 88521223381137) (lf 1745101) (lf 64329148555347) (lf 133053792796736)) (node (lf 15637749897) (lf 63227757748243) (lf 139104597410012) (lf 15637749897)))) (node (node (node (lf 1105927) (lf 8633913990596238000266) (lf 16443416787) (lf 3309867)) (node (lf 9346788458504) (lf 7852204085) (lf 121510733439131) (lf 13087473688)) (node (lf 1946378251) (lf 32439015923739) (lf 66527500754985) (lf 11677728814)) (node (lf 1417379) (lf 598025) (lf 112434676543674628493180980) (lf 119861129461846))) (node (node (lf 9740205152083657170950) (lf 3154427918) (lf 47834259308566) (lf 3293523)) (node (lf 12013756563) (lf 30790016876566) (lf 105181121517887267174711324) (lf 105563585773596)) (node (lf 102814874558603) (lf 68723570860061) (lf 59380809351210) (lf 15369420854)) (node (lf 88858040197222780681601030) (lf 129207314768011) (lf 66528306077785) (lf 138553095848026))) (node (node (lf 5033517067) (lf 12953395345) (lf 53332287348761) (lf 3309941)) (node (lf 3691175955) (lf 66524279136297) (lf 1859683) (lf 12215148598)) (node (lf 720662262378037388) (lf 614467) (lf 15906726093) (lf 133053390143546)) (node (lf 1384489) (lf 581647) (lf 68727329366109) (lf 16912449637))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 136903761928345) (lf 119856431841296)) (node (lf 48932092846103) (lf 136901614297241) (lf 2007269) (lf 15436374118)) (node (lf 88521156264080) (lf 1630279) (lf 63779392602162) (lf 14362894422)) (node (lf 32438747488267) (lf 102158438020455122562727954) (lf 3227907) (lf 32438747488267))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218878664843) (lf 8043744303020015894674) (lf 3293449)) (node (lf 3154239499) (lf 133603213631667) (lf 1794139) (lf 128652524994576)) (node (lf 119307817394327) (lf 136902151184553) (lf 57181517430822) (lf 16643981347)) (node (lf 352291) (lf 6912794631) (lf 133605898215603) (lf 1597541))) (node (node (lf 4764917767) (lf 1417387) (lf 16443482325) (lf 3277117)) (node (lf 1204243) (lf 12416622741) (lf 1810525) (lf 15369175064)) (node (lf 50031738724379) (lf 12550815914) (lf 15638257833) (lf 133052584837166)) (node (lf 1482925) (lf 15638012041) (lf 139104664576213) (lf 128657222615126))) (node (node (lf 110511187435657) (lf 11745468561) (lf 14564384919) (lf 3162467)) (node (lf 99516339658901) (lf 100617327796375) (lf 139103053766813) (lf 10469769244)) (node (lf 837755303000948874) (lf 68723839311901) (lf 130307900137643) (lf 138550679928886)) (node (lf 100616656707719) (lf 761933) (lf 66528238829624) (lf 16241279072))) (node (node (lf 11476787339) (lf 1466419) (lf 53332287332377) (lf 83572547584016)) (node (lf 84023517546404981246148614) (lf 66524816023593) (lf 133606435250403) (lf 1597475)) (node (lf 990879889489035404) (lf 1728707) (lf 16980484301) (lf 117660629778496)) (node (lf 12416524455) (lf 6510157841) (lf 68727262117948) (lf 138553901154406)))) (node (node (node (lf 1597575) (lf 129204227498123) (lf 5973385299) (lf 3227941)) (node (lf 3154239495) (lf 8929061901273753084066) (lf 50583642456138) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 9150449853405433594024) (lf 127008828350631) (lf 100067235512366)) (node (lf 1400995) (lf 963880284776317062) (lf 133605831098546) (lf 15705071722))) (node (node (lf 10134610055) (lf 1941677) (lf 48934106587207) (lf 3227973)) (node (lf 3422773267) (lf 1499191) (lf 53332555816989) (lf 136349643374616)) (node (lf 6107127819) (lf 35738222026805) (lf 16712016041) (lf 105565330604086)) (node (lf 1368103) (lf 7181279307) (lf 139104933028021) (lf 14630518874))) (node (node (lf 1138699) (lf 1433769) (lf 972895731106496662) (lf 3309929)) (node (lf 954862087519248530) (lf 100617260679318) (lf 995415378645057692) (lf 128653330300956)) (node (lf 981886983751221386) (lf 4362567736) (lf 129207784521898) (lf 117660227125306)) (node (lf 127005875364007) (lf 13758980237) (lf 136905641107641) (lf 15436914790))) (node (node (lf 13624500363) (lf 63225878470707) (lf 103972048106303450790821912) (lf 95667175669776)) (node (lf 118207768879239) (lf 101717107974297) (lf 827491) (lf 14630469667)) (node (lf 213006) (lf 1745091) (lf 1941737) (lf 15369502784)) (node (lf 1384585) (lf 63228026200147) (lf 16980541676) (lf 136355683172466)))) (node (node (node (lf 1335443) (lf 129205167022219) (lf 7852499029) (lf 3162407)) (node (lf 79174434898054) (lf 1482805) (lf 14832853203) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 33539064487979) (lf 127008761233574) (lf 13087653934)) (node (lf 827445) (lf 7047028807) (lf 66528306159669) (lf 16644595832))) (node (node (lf 13356032135) (lf 25841342136334) (lf 48384350765126) (lf 3342667)) (node (lf 10403111059) (lf 252231819058266134) (lf 68725987057741) (lf 95667980976156)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 1925227) (lf 119858981978166)) (node (lf 30239724199943) (lf 99740291233316286277107722) (lf 9298262528114529304756) (lf 128657491050586))) (node (node (lf 5033287691) (lf 12953428113) (lf 48934106603545) (lf 3309933)) (node (lf 3691192343) (lf 35737953558569) (lf 1786070) (lf 11677319203)) (node (lf 121506840682651) (lf 12953518240) (lf 13429720636300764741676) (lf 15369453626)) (node (lf 8486322024707362447522) (lf 1062970472097464460) (lf 136904768684216) (lf 16242221170))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 119311441666201) (lf 9664225296)) (node (lf 819738705199775878) (lf 136902151184567) (lf 1876195) (lf 827427)) (node (lf 106113677893785) (lf 1876173) (lf 64329148424243) (lf 136352327729216)) (node (lf 1400875) (lf 63228026183699) (lf 3162371) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 14295916693) (lf 3162419)) (node (lf 79724190736521) (lf 7852236853) (lf 14698569931) (lf 117657945423896)) (node (lf 3959660571) (lf 32989308665898) (lf 13282128667113555558440) (lf 11677769774)) (node (lf 1482915) (lf 14564270279) (lf 112434676557187076642734132) (lf 14362083414))) (node (node (lf 84122371432583) (lf 25841342136334) (lf 14564384979) (lf 3342675)) (node (lf 14161240211) (lf 30239925518358) (lf 139103053766869) (lf 10469531676)) (node (lf 120407060603019) (lf 35738221977629) (lf 59380809154602) (lf 126456051843126)) (node (lf 88859811120682653817520134) (lf 981896882577490058) (lf 66528306077753) (lf 827488))) (node (node (lf 10403029131) (lf 1581225) (lf 66526426882121) (lf 3342709)) (node (lf 5838659603) (lf 66524279136281) (lf 63229100089443) (lf 12482723875)) (node (lf 8117288054694580748428) (lf 680003) (lf 15906726061) (lf 136351925076026)) (node (lf 3825541159) (lf 4966629390) (lf 68727329366077) (lf 16913309820))) (node (node (lf 1171471) (lf 102816485367955) (lf 1117012018962530504) (lf 9664462864)) (node (lf 396347555212083208) (lf 106115288703129) (lf 1892455) (lf 15704342563)) (node (lf 105563922071696) (lf 5839069255) (lf 63228495937586) (lf 14630469699)) (node (lf 58827831894059) (lf 133605092925651) (lf 3260675) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 8929188018558074372242) (lf 3211543)) (node (lf 122891) (lf 133602945163411) (lf 51133398278219) (lf 133050571571216)) (node (lf 101715631349909) (lf 136902151184537) (lf 56631426072614) (lf 16644333688)) (node (lf 417827) (lf 127008023060679) (lf 134156727894226) (lf 1876163))) (node (node (lf 9597689991) (lf 11611234445) (lf 14832803989) (lf 3350935)) (node (lf 1812127763) (lf 16443187381) (lf 53332555817045) (lf 126454038577176)) (node (lf 3959644179) (lf 12550815898) (lf 136904835915977) (lf 136351119769646)) (node (lf 1876141) (lf 1044953874296258696) (lf 139104664576181) (lf 133055269191766))) (node (node (lf 110512261177481) (lf 1433773) (lf 14430134471) (lf 3309923)) (node (lf 117108525703317) (lf 101167352135846) (lf 139103053717661) (lf 10469810204)) (node (lf 981870491076804746) (lf 95509714830349899516968988) (lf 129758144512202) (lf 105565599039546)) (node (lf 127005875314855) (lf 893005) (lf 66527433523256) (lf 16643981408))) (node (node (lf 13624270987) (lf 32439284441139) (lf 66526963769417) (lf 85771570872336)) (node (lf 100615582834835) (lf 66524816023577) (lf 8634112179769926238370) (lf 1597603)) (node (lf 1812127759) (lf 1859779) (lf 16980484269) (lf 119859653066816)) (node (lf 11342766217) (lf 1728595) (lf 68726725247036) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 102816082649227) (lf 6241820755) (lf 3260709)) (node (lf 385039) (lf 8929043885775664726162) (lf 50583642456090) (lf 10200834072)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 127558852821190) (lf 102266258800686)) (node (lf 1466531) (lf 1035937878814244998) (lf 2007157) (lf 16241279043))) (node (node (lf 13355835527) (lf 15906218125) (lf 48934106587159) (lf 3260741)) (node (lf 5570256915) (lf 31339772796967) (lf 68725718605853) (lf 138548666662936)) (node (lf 6107389979) (lf 35738222026797) (lf 15638012073) (lf 12214362166)) (node (lf 30239724216359) (lf 7181393995) (lf 136905641074869) (lf 14630559834))) (node (node (lf 1812045835) (lf 12953444497) (lf 1777753) (lf 3342697)) (node (lf 1237015) (lf 1515577) (lf 1135028616763703452) (lf 133051376877596)) (node (lf 1286173) (lf 532540) (lf 1941613) (lf 119859250413626)) (node (lf 127005338427527) (lf 15906611405) (lf 136905574121688) (lf 15704342629))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 136903762043093) (lf 100065222246416)) (node (lf 118209782161559) (lf 136901614297269) (lf 860261) (lf 14631067738)) (node (lf 180238) (lf 1679561) (lf 1933544) (lf 126456722931776)) (node (lf 1908905) (lf 63228026216531) (lf 16980541660) (lf 138554706460786)))) (node (node (node (lf 1597587) (lf 6862972516324592599178) (lf 14564368595) (lf 3309863)) (node (lf 95667176464522) (lf 3825639475) (lf 14832853195) (lf 102264782405656)) (node (lf 1269787) (lf 33539064487963) (lf 1908841) (lf 117659421818926)) (node (lf 10773348927599370633250) (lf 729161) (lf 68727329415221) (lf 16912449603))) (node (node (lf 7305658333200028598407) (lf 3154460710) (lf 48384350765078) (lf 3162451)) (node (lf 12013723795) (lf 30790016974886) (lf 53332555702301) (lf 100066027552796)) (node (lf 102814874558611) (lf 33539064438813) (lf 59930565173291) (lf 12214599734)) (node (lf 56628540203047) (lf 129207314784459) (lf 9298276040562678857908) (lf 133055537627226))) (node (node (lf 2885902347) (lf 1581229) (lf 53332287348809) (lf 3342701)) (node (lf 5838675991) (lf 35737953558553) (lf 6510321753) (lf 11678277678)) (node (lf 86322065875085) (lf 1597507) (lf 13429788191944442740780) (lf 126456320278586)) (node (lf 8486285992611741450374) (lf 614471) (lf 1121530463204868280) (lf 16643981413))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 136903762043033) (lf 13087408144)) (node (lf 963870385950048390) (lf 101717107875993) (lf 1908965) (lf 1335397)) (node (lf 106113677893777) (lf 1876181) (lf 63779392733266) (lf 138551351017536)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 3187075) (lf 32438747504683)))) (node (node (node (lf 2617368583) (lf 4094009387) (lf 14832836821) (lf 3277107)) (node (lf 88520417992841) (lf 12416622771) (lf 14698569883) (lf 119856968712216)) (node (lf 6107144219) (lf 32989308665882) (lf 13282196222757233557544) (lf 15369355310)) (node (lf 1417385) (lf 15638012103) (lf 139104933028083) (lf 14362124374))) (node (node (lf 92919001325703) (lf 11745452199) (lf 119311441748167) (lf 3211609)) (node (lf 14161436819) (lf 101717107957927) (lf 121510733455517) (lf 13087506460)) (node (lf 120409073885339) (lf 68723839311925) (lf 58830449360938) (lf 128655075131446)) (node (lf 100617059377319) (lf 1679437) (lf 66528305946681) (lf 1876064))) (node (node (lf 11476770955) (lf 1384593) (lf 48934106505241) (lf 3252619)) (node (lf 3691175943) (lf 35737953542169) (lf 106993846205060452603936802) (lf 12483584058)) (node (lf 990879889489084564) (lf 811075) (lf 139104127639757) (lf 138550948364346)) (node (lf 7046766631) (lf 794701) (lf 68727329235005) (lf 128658296356966))) (node (node (lf 3154255887) (lf 133603213615283) (lf 1117012018962530456) (lf 9664503824)) (node (lf 101715094462613) (lf 136902151184565) (lf 57731273482279) (lf 15704809578)) (node (lf 105563922038928) (lf 6912811079) (lf 134706483716307) (lf 14631329882)) (node (lf 58827026554891) (lf 133605361361107) (lf 3293443) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa3f9c46b0d4d 0x1fcc3e047f5825e 0x45c19347f38fc6 0x1fe6272850e8fef) (w 0xb223fdc47506f1 0x84419247fd83ca 0x200610882408fff 0xca2401c1b7046d)) (q (w 0x201611c811703ea 0x72c165480782da 0xa14192480981d6 0x20361bd84349017) (w 0x8e2407c12f02d9 0xa2400c481183fa 0x198430e4813831e 0x205616c82b68c3b))) (q (q (w 0x16da40bc3330695 0x1fdc0b64819854e 0x207606a816e9037 0x15ba40fc29f0515) (w 0x73428848218ab2 0x209623b85d49047 0x6aa413c59f0b15 0x14ac2e7482985fa)) (q (w 0x1dec37580189057 0x4e409e8018905b 0x1dfc3778018905f 0x1c2c3cc80188ddf) (w 0x1d8c37180188f33 0x1bcc3c180188dc7 0x1d2c36f80188de7 0x20c611685f08dbf)))) (q (q (q (w 0x1fea414c3031051 0x13ec2f647fb88e2 0x52241ac4f91067 0xc7a0a4c14b001e) (w 0x13ec2f5414b84ca 0x1b6c00c483789f2 0xb643d446db8e62 0xde241cc7650e66)) (q (w 0x11643a1483b8982 0x174a41ec7370e66 0xb643e3483f88ee 0xb22420c7370ed2) (w 0x1bac0d5484385f6 0x18a41b446eb8f42 0x6340c78324908b 0x211c41a8828908f))) (q (q (w 0x1f7438581aa9053 0x65c30186128e17 0x184e03182408c07 0xc9405d82bf0032) (w 0x174a423c2030652 0x89419248498b3e 0x213603483249097 0x83c379484f864e)) (q (w 0x15942b748518e36 0x2156108854a90a7 0x152242bc59f0b11 0x14843d1485989ca) (w 0x21760e6824090b7 0x217e19983310da5 0x902430c345069d 0xd143944863841e))))) (q (q (q (q (w 0xd9c28a48658d6a 0x184c194486786c2 0x1c5400c4613841e 0xa8406648698dae) (w 0x1b1408f87ac90d7 0x13d427d858690db 0x75e0c581d690df 0x1742438c2770649)) (q (w 0xb22439c4f709f6 0x1c9a43ac0e70506 0x1eb243bc71708b2 0x21e636287c9095e) (w 0x21ee0cf81a5061d 0x15aa43ec1eb04c5 0xa7c193487f89f2 0x220e33085f49103))) (q (q (w 0x22160cb80050c16 0x170a443c1f903fe 0x164c2e248898a2e 0x223623585c49117) (w 0x17d62fb85f50009 0x86a2fbc58f0bc5 0xb64356488f844a 0x62c0ea489185ae)) (q (w 0x1c3416c871083ab 0x22560db823c9127 0x223244bc5910bc9 0x13d4274489985ba) (w 0x1ac2a644e98322 0x153c2a4489b80d2 0x194033854c913b 0x227e16c835080cb)))) (q (q (q (w 0x17ba450c5590a91 0x15642f548a38b1e 0x1d8c16c8794914b 0x12f625e883a914f) (w 0x17ba41dc4210b65 0x129445148a98546 0x22b6136831e9157 0x17b2457c1fd0a79)) (q (w 0x153c2f848b18b1e 0x22d6291856e9167 0x17c245bc1b7056d 0x198431b48b9884a) (w 0x140245dc6290c6f 0xb743ba48bd8a2e 0x230620f8378917f 0x163c2c885cf0ee9))) (q (q (w 0x15bc0f785329187 0x23160cf83108a67 0x173c2ea82a70b69 0x1dbc26e8770918f) (w 0xb240f281d69193 0x62466c2cd1197 0x18a2348c69b0d22 0x18a61b480051106)) (q (w 0x220e133826b1109 0xc3a0ccc1990031 0x231a187c35503d6 0xb32467c5cf09f6) (w 0xa1419548d1850a 0x235621085ea91a7 0xde2273c4f509cd 0xe32023c1a3008e)))))) (q (q (q (q (q (w 0xdcc26848d7873a 0xa1419344cf899e 0x2366212858689a3 0x236e29884730b9d) (w 0x23762e781f10ba5 0x1c3439388930571 0x1c3403f866e91bf 0x3c4079801891c3)) (q (w 0x239606b816a91c7 0xb22473c2850b19 0x16442e248e984f2 0x23b6255848c91d7) (w 0x23be1d583b10c51 0xd32478c4e50b0d 0xf3c2b548f3868a 0x23d60ba83548ad7))) (q (q (w 0x18a247bc12f0921 0xd4247cc3f107d2 0x47c24848fb85ce 0x8b42b548fd875e) (w 0xa8c192456b8ade 0x240608e816a91ff 0x5b2481c4ab0921 0x157c2a34905811e)) (q (w 0x24261428588920f 0xa8c485c3290515 0x17542b085b6921b 0x24340e382bf0356) (w 0x14442c3858d0546 0x235c1b8839f080a 0x24362728549071a 0x16a4487c55d0355)))) (q (q (q (w 0x162413d890e9223 0x148c0f483791222 0x143c28a81e903a6 0x139438a871f0dae) (w 0x245625585e09227 0x245e2c785a50e52 0xe1c2c3871b06f2 0x1c64489890d088e)) (q (w 0xeec1dc806b0a9e 0x1c7c36b854d0a92 0xee600784e50e2a 0x163410a85a90515) (w 0x1b5c27283b90b0e 0x11c4349490d801e 0x244e06780d5089a 0x1a4c23582dd01f9))) (q (q (w 0x162a07ec70d1226 0x9842d488df04ca 0x1c7c36b855d0356 0x20433680430b72) (w 0x244c01c80fd02de 0x1c3438a890d071e 0xae201cc71b09aa 0x108407ec58b04ca)) (q (w 0x10e246fc0d5089a 0x1c5c1c0891988c2 0x3c07a80d511be 0x1a4c16e890d0e42) (w 0x150c48548df8e1a 0x32421485870b16 0x47c0b5491b8dae 0x5cc48fc6b5123b))))) (q (q (q (q (w 0x3f248dc91b022a 0x247c038815d084a 0x246c16780ff0206 0x19b207ec70d001e) (w 0xe407e80ff87c6 0x11c438d844d1226 0xe3c38c88df0e1a 0x1ca201cc715121a)) (q (w 0x2040b740fd8ab2 0xe601c84d491bf 0x174c46e829f121d 0x11e406c8692921f) (w 0x1c5c48dc3810872 0x162c487844f08de 0x1c3438f86d70b42 0x38c21c491f8e42))) (q (q (w 0x248e1c088771243 0xe426987170e36 0x2434390891f0e4e 0x243c2c540398e1a) (w 0x5aa48fc5a108de 0x38c0b549259226 0x1c5c494c117124f 0xe408b870d124a)) (q (w 0xe64868715071e 0x1f435a807100dd 0xf8c0b684ad0cda 0x161c097854309b2) (w 0x113426884210e1e 0x243638d84d30e32 0x2432492c21511a5 0x5ac067844d089e)))) (q (q (q (w 0x1c64492870f025e 0xe438a838f09a6 0x24962928510921b 0x8342d481ab038e) (w 0x1b5c27283b90b0e 0xf841b4420d8e3e 0x189c25483b98c66 0x344002860109b2)) (q (w 0x113c238869301a6 0x1b5438980cf089a 0x134c38c840b0e3a 0x243408b816b0e36) (w 0x8340268715071e 0x12ac07e44718072 0x128c26a40fd89b2 0x162c487841f121b))) (q (q (w 0x11c438f86d70b42 0x24b624284d49257 0x128c497c4a509b1 0x21dc49689318e32) (w 0x24ae238892b0e36 0x11e4499c8e50d25 0x1b5c2d0858b121e 0x10d249ac1170e3e)) (q (w 0x1804313863d07f6 0x1c4c07080dd000a 0x1354242816b0daa 0x1c5c1c08117009a) (w 0x102c2b8871b10ee 0x24ac49a820d0e42 0xe601c84710e2e 0x178425781630d69))))))) (q (q (q (q (q (q (w 0x169421484250e52 0x150438c85870b1e 0xe41dd806100d6 0xe0421c40398a9e) (w 0x1c84227891a841b 0x162c38b84e5121e 0x1c7c2d0891f0b0e 0x150c19544718dae)) (q (w 0x1c3c08b88130b1a 0x1c6448987f502d6 0x1c5401c84d3071e 0x246e07e89309227) (w 0x1362495c71b10ee 0x20bc35a89318972 0x1b5c43b892d0e32 0x1694394871b0e2a))) (q (q (w 0x244c49580bb0b16 0x1b5c38a80390032 0x8a410b447188e2 0x20be2c6854d1026) (w 0x24ae471838f0899 0x33c07389190d25 0x1c5400c82870182 0x2d446640c18dae)) (q (w 0x24ac38b83810182 0x10842d084290e4e 0x11c438682870b16 0x6441784e50e42) (w 0x30636b87150072 0x1c8448989230e2d 0x1b5c00c82870e1a 0x161c2c685a10e36)))) (q (q (q (w 0xe406087150a82 0x14540f4891088e3 0x11c4269838d0a1e 0x3042a08587077a) (w 0x1c5438f86d70072 0x45c472403986e6 0x1c5c49687190946 0x243c23c841f0d26)) (q (w 0x1b5c2d0891f0b16 0xbdc16540c18e3e 0x3f438c4471838a 0x9ec11681aa905f) (w 0x1a4c01a8471059a 0x20bc227846b089a 0x1c5438f86d711c6 0x1c6c2698039000e))) (q (q (w 0x157412f81aa905f 0x1b5c13f83e30cda 0x32408848e38e3e 0x162c471828b103e) (w 0x3b4226802b122e 0x3f4227846b0d26 0x134c38c871b105e 0xe4004854f0dae)) (q (w 0xa142a183248057 0x18cc1b440c991ce 0x1a4a319c3df01fb 0x7140d5482f821e) (w 0xb3c06782cb0aba 0x163c2d485c50872 0x592471c71f0dae 0x31c0b981ab045e))))) (q (q (q (q (w 0x1a4c33680eb08e2 0x51424c88e507c6 0x1c7c36b891b022e 0x162c13d8009000e) (w 0x1c3426a80c911c6 0x21dc49087170702 0x1c6c38b83810e4e 0xe406087270056)) (q (w 0x1c541de402b8e42 0x238c39340c186e6 0x21dc48585870b42 0x128438b871b0702) (w 0x16a42d080c109a6 0x15042a285870b1a 0x1c36b87210056 0x2492015c0390012))) (q (q (w 0x2442060c1ab0392 0x161c2d480c1033e 0x1b5c01c802b09ca 0x3bc349402b8e3e) (w 0x30640f85d28073 0x174a064c8fb0e21 0xa7c2e9414585f6 0x16a619d831e8a8b)) (q (w 0xde2471c3250e1d 0x1c7c38a802b0ab6 0x242e01881d68057 0xc8a488c2c70592) (w 0x6844854913825e 0x238a485c2c70592 0xbec34948e38666 0x24660f582ca922f)))) (q (q (q (w 0x162448dc4db0a01 0x243e2e7890f0a2e 0x23bc1ee81670925 0x117421d80e101ba) (w 0xe044878727086a 0x1c7436b86d50e26 0x106c20b840b07ce 0xff438b83ff0e32)) (q (w 0x1c7c38a855b06f2 0xb22487c7210056 0x7942ea491f8172 0x1532491c5290a22) (w 0x71c2884925842e 0x9ec2c4492b8a52 0x245c386492d8b46 0x18b63168368922f))) (q (q (w 0xe3249ac0e30571 0x24de2878511006a 0x249249cc5210b9d 0x74c28a4925877a) (w 0x9fc4928007071a 0x24dc29281ab04f6 0xff420d858909ca 0x15742ad837907fe)) (q (w 0xac38a871f0dae 0x17aa015c90f09ca 0x1734164490f8b3e 0x24ee1bd844c924b) (w 0x162a49ec58f0bc9 0x1a4a49fc5a304f6 0x18c41b4494181ae 0x163415185b68c63)))))) (q (q (q (q (q (w 0x77c28f49438b0e 0x17b24a2c5010a0e 0x113c06049478b3e 0x3fe12c80fe8183) (w 0x1b5c2b7852d0356 0x12ac26c49498e3e 0xac4a387291297 0x168c2a2858a929b)) (q (w 0xac4a6844f1292 0x1c7c01585330e36 0x253645e856e8a8b 0x136c26987170702) (w 0xda24a7c3b70a8e 0x253c38c48bb9176 0x1c5438f83790a8a 0x15ba2a2c7210056))) (q (q (w 0xac4a4494f8a2e 0x11bc2e9829f0e36 0x25262a285a10b16 0x3024a8c44f09b1) (w 0x136449f827f0502 0x15bc29682250356 0x12ac2c5871f0dae 0x1364216894c8183)) (q (w 0x152c1d484ab11da 0x161c26d802b0182 0x252438b85450b42 0x8942a540c18e42) (w 0x306060871a885b 0xac06085ed0e51 0x10e2060c5450b42 0x113c23c869301ae)))) (q (q (q (w 0x22f645e85ce9293 0x134c38b83811292 0x161c26d80c10e32 0x3062a287210b42) (w 0x304015871f0a65 0x151c03683bc8183 0xb9c01c45458a92 0x1ca201cc7111126)) (q (w 0x252625284ab0bd6 0x24dc43b85170b81 0x6aa4a9c7270e2a 0x24dc2928955844a) (w 0x1c5438f83bd09a6 0xdcc36b806d0546 0x151c42c858d0b0e 0x255e060802b09ca))) (q (q (w 0x1c7c36b852912a9 0xa1c0e949558546 0xd422180191246 0x25542878511126e) (w 0x1b42c385f11286 0xf2436b88590b1a 0x1c7c38a895706f2 0x30401584e50a8e)) (q (w 0x1b5e290856e8183 0xb1a4aac08102d9 0x174a4abc2c90062 0xd9c274495985ea) (w 0x21ae059886a89d3 0xa42273c19109cd 0x62c0e94291831e 0x10161b2840483a7))))) (q (q (q (q (w 0x16d22d9c4fb0b65 0x64427545b589f6 0xe361b0838c89d7 0x1022147c18f051d) (w 0x63410b440986ca 0x86e0c6821a842f 0xef210cc18d0431 0xd9420343bd86c6)) (q (w 0x7660c581d8880f 0xe3a149c18f0525 0x13ec2d8438f86c2 0xa360c7828c8b63) (w 0x2062145c18f0515 0x13ec2db481989f6 0x207e0c7881e8b6f 0x223a41dc4fb1075))) (q (q (w 0xd8446b488f831a 0x1476277851c91af 0xed22cdc4f30b35 0x13bc28f43b586b6) (w 0x1676279859c8a3f 0x9d22ccc4f30b31 0x61c1394275830e 0x6ee0c181ba84e7)) (q (w 0x15522abc4f10aad 0xd741fd455589e2 0xfde1ae83f687f7 0x8021fcc35d07f1) (w 0x60c0de4201830a 0x13860c484e0837b 0x138a26fc18909bd 0x3ac23844e38312)))) (q (q (q (w 0x221e0c2888688e3 0x23e2477c35b11dd 0x66c42348f986ba 0x17fe2ff8004908f) (w 0x12300c6010009 0x17ec00245f98bf2 0x162fe80048bf7 0x65a2fec60b032d)) (q (w 0x183c0cb460b8c1a 0x65e30881968c1b 0xda2307c62b06d1 0x198432243698c5e) (w 0x185633086148c23 0x17e230cc6610c31 0x198c30745f98cc6 0x17ee32f85fa8c1f))) (q (q (w 0x18b2305c65f0c15 0x1964002462b8cbe 0x183632c860c800b 0x18121b4c65906d1) (w 0x190c31d46058c86 0x17fe32185fe8c5b 0x1802317c6430c61 0x62c00c46018c4e)) (q (w 0x6760ce80188317 0x620c8c1910031 0x63400c41818302 0x63e0c78018831b) (w 0x620cdc19b0031 0x1bec00c46278dee 0x18ee38180188c63 0x62321c6b30031)))))))) (q (q (q (q (q (q (q (w 0x1bfc00c46458e0e 0x6633580188cb3 0x6aa005c00b0355 0x540d540118022) (w 0x6ae37381aa802b 0x137a270c35f09c1 0xd7c27144df86be 0x138627684e089c7)) (q (w 0x138a26fc4ed09bd 0xd9c27344e389da 0x13ae27a84ea8cbf 0x6020c8c3670321) (w 0x1e1431341818dca 0x6ae3c381aa8c4f 0x18ea318c7890c61 0x1afc321463b8f22))) (q (q (w 0x19163ca86448c87 0x6232cc78d0cb1 0x114c31740198cee 0x8b443f445388ba) (w 0x16a2330c53308bb 0xb0440f45a9824a 0x44005818e8cc7 0x1ace06a82b88cd7)) (q (w 0xebc24946bf85ba 0xebc24646e7825e 0x101405f85888def 0x1bfe03482188df7) (w 0x1882373c3e70dcd 0xe0421a46218bfe 0x1c1e2b285328e07 0x16323c3c41911b1)))) (q (q (q (w 0x15ba3c4c5890836 0x374300445d88ba 0x180a3c8c16f01c2 0xdf431448d98686) (w 0x12bc47e495b8706 0x257e26d853892bb 0x192205cc0b90809 0x20324b0c4e10c02)) (q (w 0x180431e480d87ce 0x5400588688c7b 0xbf412b89638022 0x259638f83550606) (w 0x17124b3c3e70b15 0x1f40b6496985ba 0x25b6290856a92d7 0x23ba4b7c0e302dd))) (q (q (w 0x123c248897187ea 0x25d62a785e092e7 0xd524bbc0d502d5 0xc144b14979859e) (w 0x123a4bdc71f05fe 0x15d62f285a90aea 0x17bc35a842902bd 0x20ba2d4c117023e)) (q (w 0x1c44167803905ce 0x25f6300864e905f 0x25fe2aa862f0ca9 0x245a4c0c11d12a9) (w 0x163c2e94917924e 0x15d24c2c2cf1307 0xc9a2bac4af024a 0x262608b898784ca))))) (q (q (q (q (w 0x151a4c5c2f311e9 0x12942f8498d8792 0x13644c8c565131f 0x265625285ee9327) (w 0x192c27384fd0a39 0xf7c1f3860f0b0e 0x16944ca848d0732 0x7844c983790816)) (q (w 0x1c8c1d785c50b82 0x1c4c38e871f0e2a 0x12324c9c7250e32 0x139429949978752) (w 0x266e015871f1333 0x266c2a3898f132d 0x264c01580c107ce 0x264e39287190e4e))) (q (q (w 0x267629c82210aad 0x18ac26d86530a7e 0xfa41f083df0b0e 0xebc455848d07ce) (w 0x163c39487130e3a 0x22944c68544933f 0x267c391802b1336 0x1c5438b89930b1e)) (q (w 0x264e39287290e32 0x257a4cdc5650be1 0x25242c389a18a9e 0x26441bc85a507fa) (w 0x161a4d1c71f0e2a 0x14e41bc84db0b4a 0xf9c2b7854f0aca 0x170428b89a3091a)))) (q (q (q (w 0x268e1d7871f0e2a 0x17ba4b1c71f12c5 0x26444d2c3790b4a 0x264638f8715094a) (w 0xfe24d3c5650bd9 0x153c29c49a99176 0x268e4d187249357 0x26b62a383c90be1)) (q (w 0x3041fe83791332 0x1c544d187230056 0x266639287270e3e 0x136c1d789ab0bd9) (w 0xff406085870e46 0x26642c789a706f2 0x1c6438f87151326 0x18024c9c7250e52))) (q (q (w 0x14f42498057014e 0xf5c2464999875e 0x22c31449a3886a 0xf741f08053134f) (w 0x170428b850f06f6 0x16a424983f50ae6 0x14f41bc84dd0e42 0x1c7c2a785650a72)) (q (w 0xebc36a87130e3a 0x1c542b8853509d6 0x263c2b9c5590e46 0x129c25484a50e4e) (w 0x78428e49ab8e36 0x26c62e289af8b82 0x1ca438d89ab09b1 0xebc26e85389357)))))) (q (q (q (q (q (w 0x26ce2a785590e46 0x264a4d1c3ef1345 0x264e38c871b1356 0x26ae26384c906f1) (w 0x131c35a49b58be2 0xebc24888fd0b52 0x15942ac83790e46 0x17b22d4c71f0e2a)) (q (w 0x1c441a8882f0552 0x97c130825912c6 0x16a4417c3e30cda 0x1c9c43b871909ae) (w 0x265e4cb85468b53 0x26de06084e507ce 0x1c6c4c985a90e51 0x264e30186568b53))) (q (q (w 0x1c6a46ac41f11a9 0x26ee22789b989b2 0x26de38f89b70a65 0x16a24dec25912c5) (w 0x15cc2f849bf9376 0x26922b9c44f0e4e 0x1c9438f87150aca 0x129c2b985f10e52)) (q (w 0x16a44df84a50952 0x15ce39487190e36 0x15522d4c559105d 0x26fe2f085e50446) (w 0x194c2d487290b22 0x1c4c38e83df0c56 0x118c2338877089e 0x25ca2d4c7230e4e)))) (q (q (q (w 0x5ac4b9c16d003a 0x19b40b986b5023e 0x270636a871d07c6 0x143a329c6530aa9) (w 0x18024e1c3870a46 0x9dc44949c58116 0x1c44193835112c6 0x2594387825904be)) (q (w 0xebc2488117025e 0x16a41f1866d0e4e 0x118c23586931382 0x16a626c872708ce) (w 0x1fd2449c2a3064d 0x15e24b2c12f12e6 0x135c2d4497389be 0x5dc06486929383))) (q (q (w 0x15cc1f1866d02e6 0x26cc27587211386 0x15c424287150ab2 0x1ca2064c7270e52) (w 0x3242f845738be2 0x266439140c98e52 0x1b54389854f0ab2 0xe0c1be80fd0be2)) (q (w 0x1c5c1f78437086a 0x1294389871d0192 0x12b435a84a70952 0x27042d484ab0e52) (w 0x4a431c83f88193 0x1bdc1ef849106d2 0xdf6389871d075e 0xfe22d4c4e51385))))) (q (q (q (q (w 0xf5c4768903015e 0x18e432384e30a02 0x16ec1ef83690c5e 0x153c389871d0bc2) (w 0x16a439085590e52 0x118c1be87230056 0xfe6392846708b2 0x17aa2ddc39f0add)) (q (w 0x5cc4b184cd0b4e 0xdbc1b881ef04b2 0xf8c4db856f0cda 0x1c8c3928485105e) (w 0x118c235869306fa 0xfe4227846708b2 0x1ca439380c910ee 0x7741a18196905f))) (q (q (w 0xa542818351069e 0x1c844b184e30e22 0x14bc323825904c2 0x18bc33685a90a2e) (w 0xf7c1f189b70ade 0x1c9436a87130e3a 0x1164231837d0e46 0x32443b83f908ce)) (q (w 0xaa1bec82f0e4e 0xd4438843f98b52 0x159439445a984c2 0x102c20883790bc2) (w 0x20be2a7871f0e2a 0x250a1bec37d09b1 0x741ee499989ca 0x151a1c1c3830872)))) (q (q (q (w 0x135c1be49b389ca 0x171c14d859a936f 0x271e1fe85869383 0x14e426d89c31321) (w 0x153c1fc8723075e 0x12942f884ab0e52 0x32439284ab0e52 0x16944e343f986fa)) (q (w 0x27064e085c09323 0x1ca44e3c8a30b89 0x5cc02281129393 0xe4173869308ea) (w 0x272413082cf0e22 0x26441bc83e30cda 0x1c542ac856509ce 0x1ad425287250e3e))) (q (q (w 0x17c42558729095a 0x1ca4252872707f2 0x26dc064837d0956 0xe444cf89528073) (w 0x136c27086470c5e 0x156439183af0a72 0x12a4389871d0a9e 0x1c942558729094e)) (q (w 0xdf401c87170e42 0x1ca425285f10192 0x1c8a064c37d0956 0x17c42a785590a7a) (w 0xf741f088f900a6 0xe0421a84870706 0x1c7401c87170192 0x1ca425484a50daa))))))) (q (q (q (q (q (q (w 0xe64db837d0956 0xb2a064c5a70b11 0x21c1ee437d838e 0xf7c07e86010766) (w 0x156439180e107c2 0xe4636a87130e3a 0x1c4c38e83e106d1 0x1c4447a894087f3)) (q (w 0xa6431781970686 0x178c16781e10a32 0xfec2c888eb0b82 0x12d435a83f90c72) (w 0x153c1c887290972 0x103c36a87130e3a 0xe0421a84390156 0x16444a785c08723))) (q (q (w 0x18e41fd85f10e52 0x2ac1c883c507f2 0xe0421a8439081e 0x1c5c25280390e4e) (w 0x166c2e2439190ee 0x270428e819303c2 0x183c317864b0cb6 0xf5c4af850e8327)) (q (w 0xde421a852306f6 0x1c540c9840b081e 0x1c84389871d0e3e 0xd04172819687f3) (w 0x258c1a78351052a 0x1c74130825f0e22 0x18bc32084bb0daa 0x19b4389871d0c56)))) (q (q (q (w 0xdec28744878bb2 0x103c1bc84350a46 0x15c427584870816 0x15642b2872307f2) (w 0x1c7c38a85d90ace 0x1fe21fcc54f0e42 0x148c22e8999101a 0xfea243c36f06e2)) (q (w 0x146621a84390156 0xac391853907ae 0x1c7c39284e1090e 0x23aa243c54f0e42) (w 0x18dc2438591135e 0x18bc422864b0c8e 0xfe439484b10c1e 0x1c741f083df07c6))) (q (q (w 0x1c5c01c87270e26 0x1fe21fcc39110ee 0x1c8a243c02b0a46 0xdec1eb84870a72) (w 0x191c31b84e10a32 0x1c741f0862f108a 0x1c942a787210e26 0x1c442ef834e890f)) (q (w 0x15bc28b82610b82 0x1c740c983e30cda 0x64e1e2871307c2 0x1476307864b1361) (w 0x1ca425a859107c2 0x1c4c38e81930be2 0xe4443b84a50e4e 0x12c42b9419387f2))))) (q (q (q (q (w 0x64e25283f90326 0x3021c8c8bb0a31 0x1c7c38a837907fe 0x18ac32084ba87f3) (w 0x15ce1f385868977 0x15e42bb80b107ed 0x156c1db85468163 0x18ae2ac85f08b37)) (q (w 0xe4320c4d30e31 0xf640b641938326 0x64e0c984d88c97 0x26fa35ac5231041) (w 0x21da32ac62f0caa 0x64c01c871909a6 0x14541cf85108073 0x1c9e1ed84388327))) (q (q (w 0x20362db88191215 0x151243bc0870c51 0x22ee27289b30792 0x2082485c5810bd9) (w 0x4ec194494f8746 0xd3a4afc21512a7 0xf9c21a49998666 0x26be2df85e4933f)) (q (w 0x1bfa4bac9750add 0xca24d8c327044a 0x148c22e49b78416 0xe438d49bf86de) (w 0x270614282c68073 0x272626184bf06f1 0xe44e5c5590dad 0x12f42958820939b)))) (q (q (q (w 0x176e2ed8538939f 0x1444287803503a5 0xb2c14f8290806b 0x1c7c4b649d1859a) (w 0x113c2e949d38072 0xd3426c82cf13ab 0x175416785a893af 0x276616783508b53)) (q (w 0x113c336852b0b51 0xe425284d907c6 0xfcc06e843a8b53 0xf841ef887693b7) (w 0x276c21a83dd07d6 0xde243bc3810706 0x24ca4eec47308de 0x258c2518309022e))) (q (q (w 0x24dc2b7855d0a82 0x17542d783710836 0x1c542908939118e 0x134c01c87170e3e) (w 0xe7449b45418e32 0x11e41bc49338a1e 0xa8c2da49df88f6 0x238c15185d093c3)) (q (w 0x1c441a8834f059e 0x97c130854312c6 0xf8c2b7866d04b2 0x1c6c38a85211266) (w 0x150426980390e52 0x21c4d345418e32 0x276c43b83dd08a2 0x21de1ef83e10702)))))) (q (q (q (q (q (w 0x1643c886350769 0xf7c43b83d902da 0x14d436a87130e3a 0x1c8438c84d30e2e) (w 0x1c6c3928541076b 0x12fc4a888c68a83 0x984388834f10ca 0x129438f83e30cda)) (q (w 0x231a31ac0390a42 0xed2432c3710a56 0x1c6c39285410c6a 0x15842f843b58e32) (w 0x18d618385d48a83 0x1c42471c62b0769 0x7ac1a8896304ae 0x273c47149a7859e))) (q (q (w 0xe438f8715076a 0x134c49b43b58e32 0x1c7c38a852110ca 0x134c49948e38072) (w 0x13ac47180390a42 0xc5438748e38e2a 0x8a429d85e3064a 0x15bc132854f10fe)) (q (w 0x173c1b9858f0af2 0x1ca43918725118e 0x134c38b487f8e3e 0x145c2808381118f) (w 0x1c8426e803910fe 0x21fe391872511c6 0xe041eb85db0161 0x193431b85db928a)))) (q (q (q (w 0xf7c258862f108a 0x113c26e84d907c2 0x1ca4471872110fe 0xe42dc87130e3a) (w 0x1c8c38d87190e4a 0x16b44d3487f876a 0x1484471c9390baa 0x45c4728916926f)) (q (w 0xf9c43b83a90946 0x17542e7858f0aee 0x1c741c085010a2e 0xe446386d50e26) (w 0xe449b872109ba 0xed4391871b0e4a 0x277248bc71910fe 0x214e290893310a6))) (q (q (w 0x24de2d682ef0ba1 0xe438f871510a5 0x6ec2ff861690a7 0x10e41d981df0046) (w 0x140428389db1242 0x1c4c38e838110ee 0x231c0ddc4dd0daa 0x245c22788530e42)) (q (w 0x1c6c38c872510fe 0xed4391871509d6 0x18bc32689448c2f 0x6ec1d6845708a2) (w 0x1c4c38e838110ee 0x1c8446384dd0daa 0x1c9401c85b913a6 0x16a425e41bb8e46))))) (q (q (q (q (w 0x1c541da86170376 0x6ee38d87190e3e 0x17ba1dac3b7120d 0x157c2f845a98b5a) (w 0xca405d828e8c2f 0x80243bc32510a7 0x25d230cc5fd0c32 0x148449c887f8b1e)) (q (w 0xa0c16648c78e52 0x15dc2c78938920f 0x191c1f784fd09be 0x1c4c38e83ab0c5e) (w 0x173c28b8504922f 0x1784477858f0046 0x151c21d854f014e 0x245c39084e90702))) (q (q (w 0x114447683a9091e 0x1c741f789a308ae 0x14d439280390daa 0x1c6c0dd87290956) (w 0x1ca425588c691df 0x231e01c81bb0e36 0xb2c20d850b0899 0xbec07785d50ba6)) (q (w 0x251617785d2922f 0xc9a4d1c3e70899 0x45c0b549cf84ee 0x1c3419380d513a7) (w 0x11b44b182ef053e 0x18fc38785d311ba 0x183c4b2855d0b1e 0xdcc20585450caa)))) (q (q (q (w 0x1b54389871d0e2a 0x14d424280390b72 0x1952236c7250376 0xd441f682cf1306) (w 0x9841d4871111da 0x11b41bc855b0a8e 0x1c7438f87151296 0xf8425585350e26)) (q (w 0xf8c336872507be 0x13a443281bb0072 0xe438f88ef118e 0x258a236c71b0e52) (w 0x2734236460f9246 0x219617c85d48c7f 0x14b4463c1eb0ba9 0x8942d6896291df))) (q (q (w 0x15142a483c9114a 0x1c542ac88ef0a8e 0xe4236863f09d2 0x18a2236c1bb090a) (w 0xe141bf80570aa2 0x1374280853f0a72 0xfd448185210e42 0x1c4c38e86f707da)) (q (w 0xebc39280390daa 0x145c0dd84ab0e46 0xe443f85ce86ff 0x1ca41bf81bb0956) (w 0xe22a2c46d0e36 0x153c4c745518a42 0x4bc100463f8a72 0xfd402b85ff0c36))))))))) (q (q (q (q (q (q (q (q (w 0x88431f86f70922 0x140429f8539070a 0x1c4c2a8872109ba 0x1c8c1d787250daa) (w 0x145c2a281bb08da 0x15bc2b3860e8403 0x1c8426e863e8443 0x1c8c1d7872511c6)) (q (w 0xe42a281bb08da 0x13ac110460f8402 0x173c2d6846d0e2a 0x8862a280390402) (w 0x99418d832b0e1d 0x7d42e7858f0af2 0x1374248853f022e 0x80430782210e42))) (q (q (w 0x1c8c1d787250072 0x25c2100c1bb08da 0x113c4a5422187da 0x11b60dd83ed8402) (w 0x151623689cd0e51 0x15ba307c8210e51 0x24dc49589630ad2 0xe438f871513ba)) (q (w 0x154423687290402 0x1544499820088db 0x186e2a2871509d6 0x11b428881e30069) (w 0x1c542a284eb0c36 0xcc46b446d8aa2 0x1516221850e8067 0x1c6a236c46d0e35)))) (q (q (q (w 0x13621f6c1bb07da 0x1c544ee855f1292 0x6ec38d844f0e3e 0x8041f687290b92) (w 0xfbc381461b8072 0x1ca431f84d890ff 0x1c8c1bf83af09ba 0x21fc38b871b0c36)) (q (w 0x6ec227846d0e42 0x183a1bfc2010e4a 0x1c6a1bfc37f07da 0x186e227860f9296) (w 0x1ca431f89bb0401 0x1c8c1d784dd07da 0x6ec236872106fe 0x10fc06041bb8e4a))) (q (q (w 0x1fe4272839d1266 0x24942c442018e2a 0xfb62d1894486ff 0x10fe142820b0649) (w 0x243a236c9230069 0x186c320463f897a 0x26cc3818720914b 0xac1fc83e7076e)) (q (w 0x161a46bc7190182 0x1c842738381133e 0xe8c2e488d70a42 0x186c22780390e2a) (w 0x235e45287170376 0xf9c060847b1281 0x238e22784350872 0x24962d1827f0b15))))) (q (q (q (q (w 0x804390838111c5 0x229438b81bb0072 0x20bc21a420191ae 0x121c29c84b107ae) (w 0x136c1ef856f0a9e 0x1c5439089bf1266 0x1ca438b844f0ae2 0x12c41c844878e46)) (q (w 0xe041f083df1372 0x1c5c46b8201090e 0x1c74394861b114a 0x1c6c0dd85710e26) (w 0x26544dd4201889e 0xe40dd82010b3e 0x121e25589748403 0xe429089390b1e))) (q (q (w 0x26a230dc71b0402 0x240c20680af07c2 0x15ce2b986f6905f 0x1402452c72309ce) (w 0xea42a384db07ae 0x30401583e7091a 0x6ec38a852b114a 0x1c8438d84ab0072)) (q (w 0xae28b87290c36 0x3041f3857f132d 0xebc41786f68183 0xde41df80c10e46) (w 0x16842f0854f0a56 0x1c7c38a802b0b1e 0x6ec2b887130e3a 0x183c38d84ab0072)))) (q (q (q (w 0x168c4d3402b8e52 0x26f22bfc1bb0072 0x168c1f1866d03d6 0xac307c5cf0baa) (w 0x1c6c10080390376 0x11441d5862e8057 0xf9c21a848d08ae 0x14d427185870c8e)) (q (w 0x18a21d5c4db0ae2 0xf841ef8051003e 0x240c1ee83e907e2 0xe0425583af0dee) (w 0x153c29580c087d3 0x1c8c1d5858f0bc2 0xe04280850507d2 0x1c7428b85510e42))) (q (q (w 0xe40dd86d50e26 0xe2060c71b0956 0x17521d5c2010b9e 0xeac10080390afe) (w 0xae394802b0182 0x246c2cd40c18c82 0x14ac39083f90702 0x1c6401c85170a42)) (q (w 0x30438b81bb0056 0xfa619f834c8757 0x1c4438681b30c06 0x3f4349830705f6) (w 0x114422d83bf043a 0x10d41bc896308ae 0xb3c1f383ff053e 0x1c542e985870b12)))))) (q (q (q (q (q (w 0x1b54389871d0e3e 0x1ca4100871b0072 0xe040dd802b0e32 0x168c07f89628057) (w 0x139c1c085050056 0x1484296852b0e42 0xe438a85170756 0x30438b871b0376)) (q (w 0x1c6c01c81bb0c1e 0x159c2f6402b8402 0x148438a88a48183 0x6ec100859f0b9e) (w 0x17b207fc0390056 0x159448743ab8ab2 0xfc61ff84bd06f2 0x161c1f880ff0e31))) (q (q (w 0x148429583ab09ce 0x167c2e7871f0e2a 0xe40dd82010056 0x6ec015859f132a) (w 0x1bec2c3402b8072 0x3fe05385fe8073 0x15d20ddc2851221 0x45c0b642018676)) (q (w 0xfe6114821687e3 0x75a246c5af0ba5 0xde2273c52d0a42 0x15842f645518b56) (w 0x175417d846c8aeb 0x5b408d879088db 0x17841e386548aff 0x186e1b884cc8c1f)))) (q (q (q (w 0x6ce28d81b30a05 0x1662320c37b0a01 0x23022ccc62f0cb6 0x104c2cc46558792) (w 0x16842c3429d853a 0x1782349c3fd0cb7 0xde214ec5e7053a 0x1b562ac894f11aa)) (q (w 0x11f61b7837308f9 0x9ca140c2810b15 0x148423642738c3e 0x187e29385ce88db) (w 0x102237dc0cf02d5 0x163c2bd470d882e 0x1c7618485d48e2b 0x78c0e947218a52))) (q (q (w 0x20be1f784368e47 0xc9a452c3ef0869 0x16b42e948c19026 0x258c2d685d091ab) (w 0x235e12b825d12f6 0x17b2471c5a70bdd 0x10842da491b8b4e 0xf361e6807a9283)) (q (w 0xca24a2c125091d 0xf8c3374949841e 0x25c6173874292cb 0x15324bac46b1295) (w 0x11ac3a1497b89ca 0x49c09586009307 0xfa617083e8932b 0xcfc1a6829b0bc9))))) (q (q (q (q (w 0xf1e1e38556932f 0x1cec00a80110db5 0x269e09f8328933f 0x161a4cfc00b133d) (w 0xca2210c421082e 0x139421049b38422 0x26ee20b84049373 0x5ba447c88f0481)) (q (w 0x70c28849bd81ae 0x2e620b80b8937f 0x15342a483cb0779 0x11fc1b88480882f) (w 0x120639d899e88ff 0xc9a4cfc2fd06a9 0xe8c1bc49cd8512 0x13944dc893313c7))) (q (q (w 0x9fc2d185889373 0xca405d832493cb 0x27a61e7853293cf 0x27ae17e83030901) (w 0x221a4f6c11f02d9 0x11dc35049ef815a 0x8ea4f8c2d71082 0x9b42bc49f3835a)) (q (w 0x161c151828a93eb 0x87c44249f78b1a 0x27ee0e682ca93f3 0x27f60c6818b0481) (w 0x74a4ffc2d706a1 0x2806287851503d2 0x1cda501c1fd046d 0xfe42a349f193e2)))) (q (q (q (w 0x6dc31843f98a9a 0x6e40d88884940b 0x17b41e784cc940f 0x9b415b4a098bde) (w 0x283615185ec9417 0xd7e1af84ed1109 0x1f024c2c9850bc9 0x14842884a0f836e)) (q (w 0x99c19a831c9423 0x15a62b485f09427 0x15e250ac50b03ad 0x167c4844a1789ba) (w 0x6a44f185d09433 0x15324f1c28b103e 0x5ba1e5c5490796 0x6dc11d4a1b811e))) (q (q (w 0x287e4a58766943b 0x1742507ca0f0e6d 0xde42988a2183d6 0x279410584f90cd6) (w 0x12744f185470a9a 0x108421e80390b36 0x16242c380bf06ca 0x288e2ae854893c7)) (q (w 0x13dc3358a258416 0x23742e7881f053e 0x2fc1b289e30ba6 0xc724f1c5890b0e) (w 0x2c31d4a278666 0x2a514c7d50022 0x1b7a515c2490486 0x28b63aa80110016))))))) (q (q (q (q (q (q (w 0x28b2517c3e30ce1 0x10942d94a2d802a 0x1b8a518c5f10bda 0x1db40058011002a) (w 0x72c07582cc9467 0x16243c48818946b 0x19cc1f187689033 0x28e61f18672946f)) (q (w 0x79414f82bf0619 0x28f60c9838c9477 0x101251fc4e50a29 0x22e42d94a418832) (w 0x19c41f187508b67 0x290e2b085489173 0xc92522c2030651 0x16cc2d84a47853e))) (q (q (w 0x12ac25686d28b63 0x1b44235868c8b67 0x1ee4235869e9493 0x293614f82cc9497) (w 0xb32527c64909c1 0xf8c33d4a518396 0x1b0c25c87ba94a7 0x137439e45b38b66)) (q (w 0x295e112832894ab 0x105a3ffc27f0ffd 0x8442a64a598422 0x259e2c7896694b7) (w 0x1eb252ec3e30cf1 0x21e252fc67b07c6 0x2f42c545b38b66 0x126c5204879939a)))) (q (q (q (w 0x29061038a22939b 0xa8c47f8069064d 0x298e2d685ec94c3 0x51a532c4450595) (w 0xc94193806910f2 0x29a61d7849094cf 0xde2535c1fd0a75 0x18742fe4a6d8a46)) (q (w 0x29be26e85068c3b 0x1752538c1250921 0x11843504a7385ea 0x116c3e3446188b2) (w 0x1a72230c4610d5a 0xa4253ac79d08d6 0x29de1518583017e 0x1ea253cc3e70b19))) (q (q (w 0xb1a230c46114ea 0x2dc1484a758546 0xae253dc2cb058e 0x1ea53ec2d304ce) (w 0x17c402e8a7f87a6 0x1182540c15f02ca 0xd52541c44f0baa 0x95c2404a85860e)) (q (w 0x16bc1bc4a8784ba 0x2a2e06281149513 0x2a3607e80850c01 0x2a3e4ef83011515) (w 0x2e2275c36709d5 0x1841e640b98882 0xf3617989ea80c3 0x1952220c175133d))))) (q (q (q (q (w 0x5d4542465586c6 0x19ae00a866a93d7 0x27c2528c0f314a1 0x6241af49f18692) (w 0x250e437894286bf 0x16624d4c35d1351 0x6a4547459989e6 0x11be2378916951f)) (q (w 0x26248bc183140d 0xef204bc097000e 0x2662a3854900da 0x21e2335c1ab0cd5) (w 0x130430b48798512 0x185e12888d68983 0x28b246bc331069d 0x16dc2c44a078eaa))) (q (q (w 0x24143874a2d8f12 0x2a460e589d08e1f 0x1a2a549c4dd0a05 0xf8c3334a9587c6) (w 0x2a5e1c085048ccf 0x26254cc64909c5 0x2a761ba8a9b89f2 0xbac4b14a9f89ea)) (q (w 0x1b410b4aa185e2 0x2a962a48aa38a8e 0x2a9e2e882a30591 0x44554c01513f9) (w 0x90c12481ab1456 0x4400a86449457 0x14523ecc7d90016 0x16443d54a3d947a)))) (q (q (q (w 0xebc29f4aab8f4e 0x2abe2558776955b 0xc9a05ac0b5064d 0x3bc16446ff8dfe) (w 0x2ace14288189563 0x2ad62b385b10181 0x270255bc2290649 0x28aa55cc1bb03c6)) (q (w 0x64255dc24f012a 0x13d40058011002a 0x2afe13b866a957b 0x21c2560c0150315) (w 0x87c30c4871847e 0x16e0c2805b0c33 0x51a561c5910e85 0x1ae4f3832900d6))) (q (q (w 0x18024f3c0bd0b19 0x1802562c11b0232 0x5e41aa4ac781a6 0x270401882c89593) (w 0x2afc1644acb850a 0x144a566c031038a 0x442567c65f0716 0x9dc2da4ad181d6)) (q (w 0x3c416445b5850a 0x2b560e682c695a7 0xb2416581c7157d 0x123c4b385e495af) (w 0x2b6622c84d892cf 0x2b6e2e889410ba9 0xc2a56ec26d0571 0x7941618abd04ae)))))) (q (q (q (q (q (w 0x24e42878513054e 0x1484222844b0baa 0x291c0f58abc8587 0xbbc17c8abc95bf) (w 0xe36269838c95c3 0x1a42571c30b0ba5 0x2c3528011002a 0x2c32c46a58d4a)) (q (w 0x1f463e880150022 0x2b9617b81bf0595 0x2b9e00a800b0319 0x1742574cabd1459) (w 0x1b0a575c5ed0ada 0x5b44078aed823a 0x2bc61638a8695df 0x18c2579c5210069))) (q (q (w 0xab41368af3142e 0x6ac0c58abd15e2 0x1f4419286df04ae 0x2c514818d1142) (w 0x19ac0d580150022 0x13ec2cf85ad157a 0x9741288aeb0b1e 0x13e42b74a1784ae)) (q (w 0x167c2e84aeb89ee 0x2bd61d787ac95e3 0x23da576c12f15d9 0x15b430b4af7875e) (w 0x2be626e8a6a8c2f 0x18c457c8325140d 0x15b430b8231006a 0x1f4442b863b031a)))) (q (q (q (w 0x4433580150016 0x15642b38abd0356 0xbd417f84f90a9e 0x282a30bca17060a) (w 0xc945038af9836e 0x63431888571452 0xbd424082cf031e 0xbfc18281ab157a)) (q (w 0x20cc0054a29942e 0x285c18282ff1452 0x20cc0084a298c2e 0xbfc18286171452) (w 0x20cc00a4a29942e 0xc1417f86171452 0xbd41188af3142e 0x285c17f8305157a))) (q (q (w 0x185c12889628c2f 0xc1650b830505fe 0x185e07180d50d39 0x1362182c2570609) (w 0x1d4434b883388d6 0x5400586f2942f 0x17403d4a298022 0x1ae257dc16502be)) (q (w 0x35c3994afd823e 0x1a9a30bc6170d2a 0x6257fc1b701aa 0x1efc5144b018022) (w 0x5400586309453 0x28723e6c7cd0022 0x2c0e338875700fe 0x2c163a181b70fc5))))) (q (q (q (q (w 0xe04583c08f07b9 0x2c2e07182ba9613 0x902586c11d12ed 0x9fc0644b0f83c6) (w 0x290e1058a429623 0xd32589c1f5046d 0x9ac15e4b1585ae 0xa6c0cb4b17814e)) (q (w 0x63214dc4f303ba 0x26aa58cc0e901da 0x169c3e24b1b916a 0x2d40c54b1d8f92) (w 0xb1c164803114c2 0x1f1258fc2a3054e 0x23c11d4b218b46 0x2c960678a1a9647))) (q (q (w 0x1c6c15382a30592 0x1cdc42082b8964f 0x1f0426d8af29653 0x3543504b2b8af2) (w 0x4740b786c511ea 0x45c1938751011e 0x1cdc38d82a3120a 0x1eb2596c2a7164e)) (q (w 0x2c82597c6c513da 0x8e438d4b3184da 0xaf459888409667 0x2c82598c7370576) (w 0x9ac26f8b290af2 0x65c30185ff0c92 0x1e040fd81fd03ee 0x163c14a86f10f7a)))) (q (q (q (w 0x2cc40db81b5035e 0x9b45134b218e6e 0x16b42d187c90f8a 0x2b7440b8b1c9653) (w 0x1c6c5908b291082 0x2cb43b48b270e6e 0x2c9c4208350963b 0x17fa590cb2d0ed2)) (q (w 0xd0c0cb8b29810a 0x9bc0d781b50696 0x1ef43c082b90576 0xabc595434b8de2) (w 0x1c6c0d08237036e 0x1f14599834b0e6e 0x2c842d685a30f92 0x2c743a888ff03ea))) (q (q (w 0x1cdc38d858f052a 0xd2e5968769164e 0x2c7626980e30f39 0x1d42590c8f30d89) (w 0x2ccc0fa8325101e 0x1eb438d82a3011e 0x2c9c39b834b163a 0x170c27f8a0a8697)) (q (w 0x1b0426285ee89ff 0x275238dc7ab0f36 0x12e42f284d90b1e 0x47418f49d58f3a) (w 0x13ec27b85ce964f 0x1cfc0db87de9657 0x250a596c23b1022 0x2cc61b3836506da)))))))) (q (q (q (q (q (q (q (w 0x2312599c2850b15 0x1fc0b648c5834a 0x18ba59bc12f166b 0xcfc46c462f8962) (w 0x12d425880fc91b3 0x2cee1dd854c9673 0xb2a317c4b50c5d 0x29ea59ec1d101d6)) (q (w 0x7c0de4b3f8ae2 0xc9a0dec2370472 0xb4c3014b4184fa 0xeec4164b4385b6) (w 0x2d1e1078324968b 0x6f25a4c1371059 0x27d20dec5fd0c2a 0x43a30ac7a71556))) (q (q (w 0x94c52e49f581d6 0xd344d784d89697 0x2d364cc8764935f 0x17425a7c12b0be9) (w 0x182c3294b518a42 0x194e067816e8c17 0x1d325a9c11d0d81 0x91c3754b55969a)) (q (w 0xedc2a54b57849a 0x2d2c3ce4b598ab6 0x2d6e097831e9697 0x174a5aac25116a9) (w 0x3f25aec5a305fe 0x37c2fa4b5f932a 0x2d8e52e879c96c3 0x1ea25b2c33b164d)))) (q (q (q (w 0xaac1808b67913e 0x93437585a7018a 0x2d543d58733048e 0x163c44442ab8eca) (w 0x1b0446b87649113 0x1712155c74d0556 0x163c2cf87a908c2 0x13143fa879a96d3)) (q (w 0x1eac3a68b690bde 0x1a7416b861716aa 0xae25b4c7330eca 0x2db60b58b6b862e) (w 0x1b025b4c2ab16d1 0xaac34e8b69161a 0x1d92155c7330e9a 0x10442ce4b0d869e))) (q (q (w 0x37c02985f48823 0x1fd4407832301b6 0x2d9c3b24053825e 0x277c2ea4b698e66) (w 0xc242b2852d16df 0x1dec3d085670dd6 0x17bc2f88b690b5a 0x17ba5b8cb550f56)) (q (w 0x2c9c3604b738b3e 0x17cc0b98a7e964f 0x694151815f02c6 0xa3400780bb0166) (w 0x8bc53f428d8526 0x2cc0af816302e6 0x29dc4fb800f0176 0xa342f785f10b02))))) (q (q (q (q (w 0x9b415587a6845f 0xa36399874d04ca 0x1a7430b82d70571 0xa343b2873316e2) (w 0x13145ad879a8527 0x14c2fe42ab964e 0x1ba43cf877905aa 0x1e6c1a887650e66)) (q (w 0xcc419686c1098a 0xa4c3b282ab065e 0x2d543d5874d051a 0xa36099832280a7) (w 0x14a149c3090dd5 0x2d343d5405384a2 0x278c2a785f68557 0xaac3a645f390b2))) (q (q (w 0x141c1ca851e8557 0x2c5c18f45f78a06 0x138c0d949e384d6 0x17d42ff85fd0c8e) (w 0x17ce27285f294ff 0x65c26f85970af1 0x29c30085ff0c92 0x282c56e81b5035e)) (q (w 0xb6c4424b1784da 0x5c406f8a7e964f 0x2c9a53fc2670636 0xaf415b80df05a6) (w 0x7ec0db89e314fe 0x6c4ca4a7f83ee 0xdec59c8a0102da 0x153c1ee85e70726)))) (q (q (q (w 0x13944bd88590752 0x8e40fa8a7f0f46 0x1ba43cf8779011e 0x1e743d487170e66) (w 0x29fe29a85710f56 0x2c9e02982390e2d 0x2d3616d81af056d 0x36c06f85f50bfa)) (q (w 0x7ec18c831502e2 0xce419a808f164e 0x1ba43cf877914fe 0x1ea402987170e66) (w 0x204253fc74d0f56 0x2d563d28b27811e 0x2d6e093826b0645 0x14c38b8a7f16a9))) (q (q (w 0x59c15e4a7f8e9a 0xd7a5b8c23d16ab 0xce45b881b5035e 0x2d6c191831d0256) (w 0x22742f14b5b9426 0x36c06f835e8bc7 0x6dc27f82bd05b6 0x6bc50542db84da)) (q (w 0x137c3248b430c06 0x14d42f1833505b6 0x7d426d86e90f3e 0x9b45ad81f703f6) (w 0xb6c0fe87a485b7 0x2aac30a826d16b6 0x1ccc3d48a7f0f4e 0x1eac3a680530e2e)))))) (q (q (q (q (q (w 0xcd6047823885b7 0xace11e82b302e1 0x13fe02983350e2d 0x28722f1c127169d) (w 0x17cc3d18615811e 0x7f43d281f50e66 0x17cc18c89048be7 0x1c5c3a684ff0f56)) (q (w 0x178c2fe44ff80a6 0xce40da81af0be7 0xc8c18e8a1316e2 0x192414d89728673) (w 0x6d458b89950bfe 0x49c047823b036e 0x7f40fb81fb115a 0x1e7c374826d0672))) (q (q (w 0x5dc4bc429b8ef2 0x8cc33c8a0b113b 0xc64360816d00fe 0x9b419c829b0676) (w 0x1de416d84ff0f4e 0x1c5c39986e90f3e 0xaac3a687ab00a6 0xb6e06d8b608537)) (q (w 0x7ec0da81af1105 0xbfc1aa433983ee 0x25ce0fe831c89ff 0x220c3008a990365) (w 0x10442be41b384d6 0x197426f84118af2 0xb442fe86030c22 0xc5411b497985aa)))) (q (q (q (w 0x6dc54cc81514ff 0x16244448510962f 0xf0c2ab488989ca 0x1e9429f853b169f) (w 0x195c13283151112 0x1ba4197879f0c06 0x8bc2304b5b865a 0x64c28b89ab0b8e)) (q (w 0x1e8427288890a22 0x2c3419886c10ef6 0x20e43d487650e9a 0x16407f422f8536) (w 0x1e940fe853f0646 0x13845ad82b9045e 0x6bc0cb85fd0c22 0x15c454c81ad036a))) (q (q (w 0x2c5c3d1832d065e 0x1d9458687a91072 0x14c38b829b0bb2 0x1e7c374874d0e66) (w 0x7ec14640ff8ef2 0x164c05583f70bfe 0x8be31685790afa 0x137c0fe85e30645)) (q (w 0x65c2fe8611045e 0xae45058b4d036a 0x2c5c07f87a704da 0x1ccc374879f0ef2) (w 0xcb419780530e2e 0x1ea43b2874d161a 0x27fc34e40ff9072 0x156432f428d93be))))) (q (q (q (q (w 0x2dcc26384c50072 0x2a6627e859f128e 0x167438d8415091d 0x17fc055857b0b1e) (w 0x19740fd8319003a 0x65c30182370476 0x9b450582bd05aa 0x1de40db8a990f4e)) (q (w 0xcbc2ec86e90f3e 0x16e419886c1065a 0x139453587a4882b 0x131c262803909b6) (w 0x167c4a38b730a9e 0x280c4bc44c78f46 0x1676136832f056e 0x1e6c29e84c51165))) (q (q (w 0x1c6a4bcc13300b2 0x17fc09880af0e2a 0x137c0fe832312f2 0x180c308865d0822) (w 0x6d40d781970bfa 0x131c3d3826d0b3a 0x1ba43cf8779082a 0x1b04196832f0bb2)) (q (w 0x2c3407f85b90662 0x1c5c399874d0eca 0x8ea07fc29b00a6 0x8411d4411803a) (w 0x2d0c32484e30a0e 0x7dc0d984110576 0x1e7c3bc880303f6 0x2212010c1b70dd2)))) (q (q (q (w 0x7ec0fb82d30822 0xc745a682b7057a 0x6dc374879f0ef2 0x6cc13680208367) (w 0x860db89e31406 0x1e6c0e484031689 0xde437584930326 0x25ec1e585610752)) (q (w 0x8dc0fa831b10b2 0x3242c6878907ce 0x13943bd87a104ca 0x843d18a030f4a) (w 0xaf40b3823a8367 0x6ce0d9831f0637 0x29ac2a78b1b0be1 0x25e42ff864709c2))) (q (q (w 0x222419087a516a6 0x99413582af0672 0x1ba43d0879f0ef2 0x6b43d185710ef6) (w 0x13944504339836a 0xc743d281f50807 0x1e8c0d9833912e6 0x9b418d41b38042)) (q (w 0x137c2ca85788637 0x17fa19cc647032e 0xc6c0da8339024e 0xc745a681fb03ee) (w 0x1e9c13688ad12e6 0x1e7c3bc80210366 0x1c5c399874d0dd2 0x863d4829b00a6))))))) (q (q (q (q (q (q (w 0x97437585591235 0xc1407f41b384ae 0x2ca2010c0210536 0x7dc11b431b8112) (w 0x10460db8a7e863b 0x105619181670479 0xaf40d987a503fa 0xa2a0d9c1b70822)) (q (w 0x6cc3a64411817e 0x1ccc01080ff0536 0xb6a0d9c0530e2e 0xb4c2fe841503f6) (w 0x282c20ac2bd169a 0x1e7c3bc87a9063a 0x1e9c182826d0dd2 0x1ccc3a681b70366))) (q (q (w 0x3fc14d80530e2e 0x1c5c53f80208367 0xada271c74d00a6 0x1de418e84e3082a) (w 0x1c5c39986e90f3e 0xc763a687a900a6 0x14f4535805512c1 0x14fa20ac2231022)) (q (w 0x195c2708a6b169e 0x10542fe86030c22 0xc5415788890f4a 0x1de4132826704d6) (w 0x1e8c2ec86e90f3e 0x15c40d781b5035a 0xed425e89a484cf 0x13940c9812f0f36)))) (q (q (q (w 0x155a0c9c77b0f42 0xf0c02c86010cae 0x9ae2ec8a6b0a7e 0x48e09189790d81) (w 0x10543008a4f04d5 0x1ba43bc82b9014e 0x23d4360426b8246 0x4841a34315866e)) (q (w 0x17f430685f50c4a 0xb74169869d062a 0x48c1358337859e 0x1de419181930f4a) (w 0xd242ec86e90f3e 0x1e920c9c5710f46 0x64c0fa81fd0806 0x6d40d687a304ce))) (q (q (w 0x59c11c4193835e 0xfda133c26d0646 0x15f409281210b26 0x189426f83470af2) (w 0x2d0c306862d0c92 0xb7434e83150672 0x99c5b58a7d059e 0x1764374879f0a6a)) (q (w 0x48613683230692 0xcdc56e81671021 0xc8c09087a50246 0x1764374879f0ef2) (w 0x4863d3826d0692 0x15ec32485950c05 0xce411780ab09be 0x8cc19c85ff02e2))))) (q (q (q (q (w 0x7f40fd81f70632 0x64c3d3826d0242 0x1ea418e81b5035e 0x1d34374879f0ef2) (w 0xa6c02987170e66 0xc140d9802101fe 0x8f2010c0ff0536 0x4bc4b34053811e)) (q (w 0x206416440ff8956 0x4bc0a580fe8243 0xbbc17c86ea81ff 0x64e116854a8247) (w 0x9ec48841b3844a 0x97c12c86ea836b 0x8be49e89d683f7 0xccc119c2cf0699))) (q (q (w 0x9ae15385ec84cf 0x20b218ac4a512a1 0x2d2c38b431d81ce 0x2dcc1d189aa866f) (w 0x8219cc84915e2 0x22820dac1a1036a 0x6940da84e91546 0x15643b289d90462)) (q (w 0x20820dac3370556 0xaac375834783de 0x3042c089108747 0xe8c0cf82251142) (w 0x8419b82ab0462 0xe8e0da876513b2 0x151c0368ab5042d 0x6d41d184e91142)))) (q (q (q (w 0xaac2ac83370462 0x32613d80c8836b 0x235c36043a389ca 0x22d43bd87a11356) (w 0x1d3431585590eca 0x149441043b58556 0x6d61da81b487ef 0x19e21dac1ad0a09)) (q (w 0x204403f840384be 0x19e220ac6eb0e9a 0x96440884df80fe 0x32420a44e38e9a) (w 0x264c2ab44158042 0xcbc19682e50a0b 0x14fc1e1834f06a2 0x10543d384dd14d6))) (q (q (w 0x1764374879f09c6 0x1d343d181fd0f52 0x6f220ac7a50cbe 0xcbc196835105ca) (w 0xab4374879f069e 0x1d340fe87a90042 0x2d4c3a641bd89fa 0x10540de87a489c7)) (q (w 0xcdc1558765036a 0x6f62ac8946836b 0x151c0368225042d 0x15640de84e91142) (w 0x30409144158462 0x1dec3d0859f0672 0xf0c0d885048a7b 0x1374535853f046e)))))) (q (q (w 0xcb4360853d0f4e 0x1e7c1a7832f0662 0x7f42ec80210dd2 0x1e8c20a87a50e9a) (w 0x1b5a1e1c9cb0363 0x13ac49586eb0ace 0xd3c19886c1098e 0x13f429089370786)) (w 0x6d4010874d0362 0x6c619b87650556 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,117660227911766),(21,1425454),(25,119311374540951),(26,8560329705972183711912),(28,9003105606939157643476),(35,7822338328240803946633),(41,3154460710),(45,247610677466957843638193053736),(48,111611974123661),(50,129207784038539),(53,981896331747737756),(75,11678122127),(76,1062978719844090060),(88,102158511920029105136517204),(90,102816283811987),(92,119861331779735),(96,16980541613),(100,1139544311555612853),(126,15052993570294320398402),(127,8965680623108684742715),(144,76171477315281164491440278),(145,9187442420744721891414),(162,1121530462130856089),(164,119859250954395),(165,98410317701146),(192,80273610948643),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,129206173671594),(203,14905419600110310195234),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,107214464712872),(216,117660630597718),(217,15772237997),(221,73450729886136926427529384),(222,139104933011691),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(236,1035927981128999046),(253,117659824955478),(256,563013181447299101),(262,56630755123222),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(272,284756435538809090376894529542),(279,9187041551993266511932),(281,12415672380),(307,101713214709819),(309,139104060121269),(313,14757656497436332810258),(314,11289920815357093109778),(320,1099011913835520147),(325,837769598330101906),(326,5050884557559301908366382370136119),(327,1089971177462849682),(328,1089973376486105234),(329,75263528310739112467570774),(333,1135024766325276758),(334,20771621605574722358532351492748804162),(345,2029371557530388611086),(353,1121523315237912727),(365,14351864157160289263626),(386,16980582593),(391,9150454355355659141272),(394,14832836705),(397,14942159963120948363279),(398,64684283546847403920375894),(410,385066),(412,76473745663674069454094493),(419,16980467881),(421,134702322532448),(431,29922832695026112912244742),(436,14794739153262386675778),(446,1040432681274646678),(447,75264598406563314047271062),(449,48384350699527),(454,120409946644614),(455,126457260597382),(456,18943527403751223005433429638244778050),(465,9335147005214604058805),(469,16980541675),(474,91816201084998),(476,15052993577441682882626),(478,119860459298954),(483,200119438647340),(485,129207784546474),(486,869296444452053046),(500,68727597441077),(502,1121529912375042229),(504,1269774),(507,139103993389225),(508,8670987639222433071242),(509,12470512453668838203410),(513,117659086274576),(514,981902380739747986),(515,1089988771796639890),(516,1089990970819895442),(520,950361788171845811),(523,1058470171877130378),(528,133605831155925),(534,129758144315565),(543,1094503914618151085),(544,106115020071065),(553,122408203798455938494070850),(558,138554170474700),(560,136353804386393),(566,9187519004480590168217),(567,9187518998433074962585),(568,100616656593031),(574,136354006221005),(575,136354006220952),(576,819754099772031030),(579,1044903840812114011),(582,1121515068766748853),(605,2515266406971510306941989988876316),(606,9335079443522806939842),(608,139103993290957),(615,138553297944732),(616,133603213631642),(623,963849490866233359),(624,194621209362531),(625,963872585308356635),(627,1121524411998199942),(628,16242229475),(629,16242262243),(639,136902151151776),(652,102158438020457321854566470),(654,2454458794962264474872131665592386),(655,1621361843598065704),(665,1117022465396867272),(672,139103993299117),(674,1044962122311344343),(680,76473745672681269380055234),(682,1639370194860736556),(692,139102986543277),(693,1135035764528939229),(697,9003105606931707560027),(698,139104597401773),(703,15089828501748160110606),(716,297140974714950986839901093940),(717,129207784661197),(724,139104932823221),(728,1117027414004564148),(729,138553096110173),(730,9298262511619103187123),(731,1135043461982617780),(733,15839338695),(749,32887555836044991548041888464164121765243586773064),(753,14351864159359312551942),(761,2028404386283927211470834052063238),(762,14351864145614343323654),(763,13282196221657587449894),(764,14499438098204019736582),(765,14647012050793696149510),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3318025),(773,269902968788123804504984715298),(775,309520072581274047143182139458),(777,102816082608267),(778,6912663599),(779,117659959230487),(780,2028392006581302911773276692037642),(781,995415378108162204),(782,11326751249810657181730),(783,1121530463137759433),(784,11326598117525976858630),(787,80273610948709),(788,2028448957264014187361744988487686),(789,16980467932),(791,122408351372412926619615298),(792,1035908187906162790),(793,15052993577441682849858),(794,1121523865061171353),(795,3187027),(797,1089951383434608754),(798,12507189738243388162054),(799,626472924476854024459007885506),(800,109408387129442),(801,702641815480746012),(802,1116972981198831736),(805,614426),(809,1237006),(810,1026942225639629000),(812,1053922586415644778),(813,1121529913046376658),(815,15705358563),(816,76171477274750969888473288),(817,837771247530205330),(819,85771571437596),(821,1026919683100868776),(840,684627416971264024),(841,1121529913046393045),(850,810742502202212376),(857,30790016974873),(858,139103993389257),(863,66524144877593),(874,9335110972568355045570),(875,16712040679),(877,819735405792378934),(879,837749804301860922),(881,864771402066083904),(883,116005658124347),(885,963869287847886934),(887,981864992377716826),(889,80273610948704),(891,58830046847058),(893,1237018),(895,8633918497494601662635),(897,56630755123282),(899,9335169520463760695496),(901,1135006073687965820),(902,1089990971155439762),(903,102266258800666),(910,1121523865060974745),(912,1121523315305160857),(913,100067236438150),(915,48384350273551),(963,133605831188693),(964,133605831123122),(968,15089828501748159987722),(972,1134987379708313724),(998,1035926881885814886),(1000,1053941280395296874),(1004,1116991675178483832),(1017,1117019161626460249),(1018,6107389974),(1019,12550815771),(1020,1094503917638443206),(1021,8412692696941886718105),(1022,824256599686439062),(1023,1094503914618134703),(1024,1058448728514674830),(1025,56628540203050),(1026,102807491534862),(1027,12549742606),(1028,828762948495417479),(1029,133603213631658),(1030,623996742240588306150480822446),(1031,6107389966),(1032,58827831894030),(1033,8965991420966902775942),(1034,544971292731129894),(1035,68723839295544),(1036,9298276039463032791218),(1037,12550815758),(1038,3691192334),(1039,837771247731761298),(1041,1044962122311065775),(1042,1121523864993988761),(1043,1139547611231568050),(1044,9334921798841869369497),(1045,136905573990601),(1046,963850593868234838),(1047,517963990832963606),(1048,16980345005),(1049,66526963793945),(1050,2072805),(1051,16980418780),(1052,9150548936445525671993),(1053,1117027414004408500),(1054,1117010367546597430),(1055,1121530462063755417),(1056,1116998272918749241),(1057,1121496924475826326),(1058,14315123807345938333762),(1059,58639802166859630468505734),(1060,1139547611231617208),(1061,12550815917),(1062,102816283844747),(1063,12550815883),(1064,6899852479376994861102),(1065,8929066404873380454570),(1066,1062978718233223343),(1067,1139547611231699122),(1069,1121524414682021974),(1070,1040432130981970062),(1071,1134992872366907451),(1072,8389140509),(1073,842269348726947979),(1074,1121523865061089449),(1075,15503745190),(1076,783706608773414958),(1077,116560246309013),(1078,119857237196827),(1079,16309330130),(1080,842273747780362407),(1081,16711983288),(1082,842274297670213779),(1083,1089973926376145066),(1084,134156727574675),(1085,1116994424628682904),(1086,864792844959056016),(1087,517970588104065111),(1088,102816753819802),(1089,16616688732438838669006218255830958086),(1091,2170465435547780508135207559380998),(1093,544998782736703544),(1094,544999333096259609),(1095,8633913992245169733770),(1096,1116976274834137143),(1097,134702725243034),(1098,463901001343385614),(1099,563016481593065532),(1100,544999333096251417),(1101,129207784136843),(1102,106113409359929),(1103,8120705079),(1104,139103993348266),(1105,16980344949),(1106,517963990832963654),(1107,1116999922856960055),(1108,139102986346675),(1109,16979501149),(1111,486447588594638895),(1112,16980476021),(1113,16980344941),(1114,15839584457),(1115,463901551636135983),(1116,12483428410),(1117,73450951463264434129682626),(1118,9187577545770603921478),(1119,9150449786876590481433),(1120,8965991420965225054342),(1121,70125667395848190443806784),(1122,1116998273120706712),(1123,136904768684201),(1124,8634112159971199967296),(1125,69519986937908557633470598),(1126,8486326530506415587462),(1127,9298280542513307254996),(1128,1094477526070509718),(1129,1094477526070542490),(1130,1139547609419415733),(1131,4362559517),(1132,123617277192009961460531234),(1133,1121530462063894697),(1134,136905573990569),(1135,180241),(1136,819750799357165583),(1137,139104530170037),(1138,5838684185),(1139,1094498968359362743),(1140,828762948898046099),(1141,563016481593032760),(1142,563003285842837578),(1143,16711876777),(1144,1099011915513651410),(1145,68723839270941),(1146,106115221397657),(1147,50583642390587),(1148,2028466291749516060052333485178886),(1149,8120705049),(1150,58830046847005),(1151,134702725243050),(1152,3959660566),(1153,563003285842771994),(1154,385050),(1155,842273746773524627),(1156,1099011914909311159),(1157,1139544312227061939),(1158,990909579860197530),(1159,1139547611231781084),(1160,8486331036855090659496),(1161,50031738896426),(1162,563013732344275035),(1163,2089335797133173826439968242941962),(1164,100616656699542),(1166,6107144214),(1167,950360688727310483),(1168,48384350666807),(1169,1121523315976634537),(1170,1121529911972421813),(1171,5838921754),(1172,10402586679),(1174,1121529913046130869),(1175,14831853656),(1176,68725987016733),(1177,8560329705974532849858),(1178,47832514355250),(1180,136905574113496),(1181,972895731106103367),(1183,1121529911972389045),(1184,1135041812513890484),(1185,9298276039463033012434),(1186,414381199000559645),(1187,139104933011692),(1188,102816082509963),(1189,68725987041368),(1190,129749285093446),(1191,139103993274569),(1192,14563418204),(1193,102815746990219),(1194,213009),(1195,101167352135815),(1196,1121530462130938039),(1197,2028456387322249135360833805762570),(1198,68726658129949),(1199,129205166907531),(1201,810743601982406702),(1202,100065222598710),(1203,73448811145479500027363354),(1204,544999332492271641),(1205,1171482),(1206,9298280538115193733341),(1207,5838921742),(1208,9150404751430072582169),(1209,481918149437308975),(1210,563016480385097753),(1211,3691200537),(1213,1094503917571096746),(1214,13318846477486608433158),(1215,269902968788159846498022473772),(1216,3959660561),(1217,9150404769024406110233),(1218,9187451394952519974969),(1219,12550619187),(1220,12549775387),(1221,106115154288793),(1222,1062978719844114637),(1223,16980475997),(1224,1139544311555875029),(1226,15089733922307694616582),(1227,68725651284021),(1228,8389140539),(1229,16980345037),(1230,110016824859400576166346795),(1231,106115020095641),(1232,130307362480202),(1233,972895730300797011),(1235,120409073991837),(1236,282280555275775397087943393298),(1237,9335079443521531822237),(1238,1139540463869247693),(1239,4612231007314788229180),(1240,1053945129088696491),(1241,129205167055002),(1242,9335115476166841483421),(1243,129205167038618),(1244,601709892008019875145216262338),(1245,981904030141407378),(1246,5838675982),(1247,1044962122311000233),(1248,1094477526137757862),(1249,127008761372873),(1250,15089733908562725429258),(1251,1139531660124684344),(1252,8412710713539151020189),(1253,139104932946151),(1254,995413179554291858),(1255,102816619602074),(1256,8929061901822569136274),(1257,1269782),(1258,75263528306205270498312221),(1260,1515585),(1261,63227757641747),(1262,9187505488733838868674),(1263,9187505488733100589209),(1264,1135041812513849523),(1266,1121529913046163637),(1267,1094498966211616915),(1268,9150621013833391120584),(1269,136902150955161),(1270,6107144206),(1271,17780452848007418070235588965379039238),(1272,8006855301971831169081),(1273,11207565326),(1274,65288783485255803557019783),(1275,8966135548799832473746),(1276,16616688737389691836617105506075492358),(1277,1040432681274695830),(1278,7158124910807975280774),(1279,4362526745),(1280,8523413684433464967302),(1281,58827831894054),(1282,69518621698681120282239015),(1283,837768498281513018),(1284,1139544860774793372),(1285,517946396499173414),(1286,139104060088499),(1287,1035927976296177703),(1288,136904701657254),(1289,562982392705753130),(1290,8597079050343285055622),(1291,837753101695549498),(1292,9335174031210079281335),(1293,385046),(1294,56628540203022),(1295,8043645175991806656576),(1296,136905574121641),(1297,129207784284330),(1298,129207784399021),(1299,562985691509047338),(1300,98967590600800),(1301,1026926829993582734),(1302,9298276039463032750258),(1303,102264245854266),(1304,1139547061408858292),(1305,864790096045736000),(1306,824256600088977543),(1307,12886081600),(1308,105562780737600),(1309,1116998273120755879),(1310,1040455773099180166),(1311,1094503917571063974),(1312,129207784300717),(1313,1139539913509134509),(1314,102816082665626),(1315,102816753819818),(1316,9150287705671201398812),(1317,9150566928848098377817),(1318,833266548525547670),(1320,968374537145409671),(1321,119856431898714),(1322,8486321992267675230262),(1323,12550774938),(1324,8670987648018593210506),(1325,1058470170803527855),(1326,117657408643158),(1327,14630912090),(1328,134702725243019),(1329,139104932954293),(1330,977399328988913830),(1331,9003105602539030462620),(1332,58830046847002),(1334,8597223195221127954626),(1335,517972787932479526),(1336,414381198463688733),(1337,1121523865061171383),(1338,1103483076057931942),(1339,134704335896755),(1340,133605830836307),(1341,8929061902373466046630),(1344,76472675432724834878128272),(1345,1044952773643403353),(1346,136902150979737),(1347,106115087368246),(1348,75264672202539662455619765),(1349,65288783476248604570755208),(1350,16617053857906804222925970537476907014),(1351,616555801939071663091001532552),(1352,73146875099735434166681735),(1353,517972787999858726),(1354,138548129792097),(1355,57181517570086),(1357,1058471821681836236),(1358,129207986045146),(1359,15772459226),(1360,7121276478999942758446),(1362,8707921672960638042284),(1363,9187523484988258820246),(1364,4624869764775942602002249773301894),(1365,9298249001915302977622),(1366,58830449500202),(1367,9298023757610624966720),(1368,968375087236792473),(1369,76171477315281164759933111),(1370,1139547061408399533),(1371,130304678707373),(1372,8966153550553824026798),(1373,8412584591307429724294),(1374,124806650757288),(1375,8412557571359201657000),(1376,564559297457987292910505246854),(1377,9150404784419448447030),(1378,15089733908563463725062),(1379,123615100178949695544115210),(1380,106115221364881),(1381,1094477526137757831),(1382,68915671629080378624761991),(1383,8634121186418619629703),(1384,65288783485251954930679943),(1385,968375087236792467),(1386,1040432681274720431),(1387,69823878640316744065187990),(1388,66526963794007),(1389,9298280542513306992820),(1390,517946396499173398),(1391,1022419932166848682),(1392,1121521114201645228),(1393,616567892008974100318041473176),(1394,824254950418882710),(1395,68915929865476964667949194),(1396,76171477315255875388407976),(1397,229),(1398,119857236893723),(1399,119857236893710),(1400,1139547611231748280),(1401,9187519004478308466856),(1402,119853948862539),(1403,58830046847035),(1404,4243215040154167599151),(1405,66498447125093785481150608),(1406,837755298705260571),(1407,8486186851289478258711),(1408,564555065922452710034360025104),(1409,8486340022605814620207),(1410,9150620988537844391975),(1411,4966629423),(1412,56630687907887),(1413,47832514355238),(1415,96218677321870),(1416,1139544311555645621),(1417,11476000806),(1418,35738154885145),(1420,7932973744041330139274),(1422,120402966142999),(1423,1103488573884522677),(1424,702630267789516856),(1425,385062),(1426,1237039),(1427,7181131823),(1429,16711983320),(1430,8634112154469883305998),(1431,119857237196814),(1432,138555110088899),(1433,1099011913835569335),(1434,3154329617),(1435,50031738871825),(1436,123315045737123898500644930),(1437,1058470171944239243),(1438,1040432681274515591),(1439,6863017558368784269427),(1440,102816485163155),(1443,102816284008587),(1444,64684431138816591129526358),(1448,136905574113464),(1450,247725469846429711),(1451,117659825201238),(1452,129207314784426),(1454,1121529912375124149),(1455,2028448957264014187375489957715974),(1457,14362476630),(1458,68723436568605),(1459,1117010361103949879),(1460,1117010368218447958),(1462,274752016621166614),(1463,75264192587193745604542617),(1465,139104933011676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec293847b0ba9 0xaae0978904836b 0x29ea19bc3af115d 0x33c16543c3837e) (w 0x9444884415835a 0x1dda263c2f50a42 0x188413a4505943e 0x1fc425587b88a7b)) (q (w 0x164e01481108aaf 0x13522cac9871269 0x6b411a459d827e 0xca4165823583ea) (w 0x5b40b78117019e 0x184610789528c1b 0xaa310c07f0c19 0x295c13146258c1a))) (q (q (w 0x195e32982ca8c5b 0x1896015807f0c49 0x21d440486110c89 0x262415c46258c4a) (w 0xb6432ec0e3124e 0x1c6e339866f0e2b 0x19ea410c6110031 0x202441048599296)) (q (w 0x78c32b482190ea 0x216409f862d011e 0x18b60be88210cda 0x1a2c34484590e36) (w 0x1c6c344465787c6 0x62c166466d87c6 0x6ac00a800b0022 0x1674194471b957e)))) (q (q (q (w 0x89c0b148218406 0x4fc42c48858652 0x1c6c22c817d110a 0xf8c340868b0d12) (w 0x41c33682f705da 0x1ada32bc6570206 0x116416c88599262 0x11642ca88589113)) (q (w 0x222449886b71252 0x1c543a2485988b2 0x24c43f8471590b2 0x22c562863290b3) (w 0x1f5c3c9896f124e 0x1d0c0b986d10e0a 0x1b4442c845108ae 0x18ce32b81730e2a))) (q (q (w 0x1dd435d84591261 0x182409a47938eee 0x23c4b741358bf6 0x5cc31987928bf7) (w 0x50c36146098cae 0x91455f832b1296 0x83c0488241037e 0x21d449886c90c86)) (q (w 0x2afc19246339012 0x24412081bf048a 0x18cc3ee8799041e 0x246404887508b2) (w 0x1fc4319c8610da1 0x45c48240918122 0xac047860c8d93 0x15fc07e40918122))))) (q (q (q (q (w 0x1e4c0b9809090b3 0x195c0b986090123 0x276449886ba8c13 0xb3c32e488988b2) (w 0xbb412c871a8cbb 0x1f7432e874505ee 0x23cc368465d9112 0x40c32e87750fe2)) (q (w 0x5cc30487dd859e 0x16742ca46098cae 0x165621587371082 0x13c04d839b0075) (w 0x5bc07080dd0bfe 0x214201dc60502da 0xec03f802b1012 0xee1a18329032e))) (q (q (w 0x1bc43de80f9112e 0xa143e282830f02 0x13e17282e1064e 0x3e401d834f0ed1) (w 0xa0c3c086f10f7a 0xb94170867d064e 0x16442e287c70ed2 0x1f1c19382850f8a)) (q (w 0xbdc4428a288077 0xf14229409b820e 0x13c1a78343032e 0x1e0437887bd05ca) (w 0xee01d835107d2 0x1f1c19382770136 0x15ea027c7690cfa 0x9943e2859107de)))) (q (q (q (w 0x276407582c91596 0x4dc09f86f30f5a 0x1da42ca804f0276 0x13e30487c90f8e) (w 0x5f204dc84111e5 0x26c362404f809e 0x1b1204dc7c90ed2 0x1f243b4810790c2)) (q (w 0xe6e37d82c885c3 0xb82083c1070f91 0x1824027845382e6 0xd641ae843a809f) (w 0x61c056853c8b3b 0x11e4203890c815b 0x9f40b185d300c2 0x186062827f0546))) (q (q (w 0x58c03d83d30add 0x83c0f785d50212 0x5cc4b7808f0056 0x1ee439866b0652) (w 0x13a1e9c52d0ba9 0x13c215806100f6 0x286c015406182e6 0x184203c20300f7)) (q (w 0x186194832701c6 0x80c01588e10471 0x5cc03089648a7b 0x184494896480c3) (w 0x2afa030c9d902e6 0xac16581bf048e 0x5b40b5807f019e 0xbec302c11710e6)))))) (q (q (q (q (q (w 0x113c2c982ca8c13 0x182400c862d01d6 0x54c1cd82fb10ea 0xbec0b981170276) (w 0x7a44428abe82a7 0x174408281090596 0x42617d88730ba6 0xe6e23888850015)) (q (w 0x17e194805f02c5 0xdb4063839b031e 0x21cc13b81090b6a 0x54c19382fb10ea) (w 0x123a0a9c061009e 0x1814164460987de 0x21d409d879901d6 0x17c3cc460585f6))) (q (q (w 0x4242da80c70736 0xbec43a887304ee 0x54c3458605064e 0x17e027817300c2) (w 0x5ac25c80e30d6d 0x4262b1854a80c3 0x8ba0a9c9050055 0x249c35b839b868a)) (q (w 0x17c027811700c2 0x184494874480c3 0x158e107864280c3 0x17d418d801b0056) (w 0x1b1c35e85fd032e 0xd0c19f801b8d62 0x19ac11781db12de 0xb4400d431b90e6)))) (q (q (q (w 0x87415c816f05aa 0x9fc14483290636 0x174a00dc0e304ca 0x18162d1831b92a2) (w 0x1b0c09681290035 0xb442fe401b864e 0x16cc1cd801a8caf 0x261c2bd401b924e)) (q (w 0x20bc22785d30b1e 0x15ee36786c307de 0x15ea444c2a30635 0x16cc00d80e30736) (w 0x2914125866a8037 0x15ee4b7808f0056 0x2914015489790e6 0x1ea457c08f115b))) (q (q (w 0xc9a470c3290422 0x4d2302c605112e 0x5bc486c0870116 0xc4c193828f014a) (w 0x246e35886bd01c6 0x249c48d8889064d 0x1214302839b8736 0x15ee2bd83268c0b)) (q (w 0x174c1f3844f086d 0x21cc2bd85a3124a 0x1454365457b81c6 0xdec1c084db035a) (w 0x9bc4ed857d057a 0x5ac0b7890d015e 0x38c189857b0d9e 0x12e435886bd090a))))) (q (q (q (q (w 0x5f4030801b0c0a 0x8ba00dc04f00be 0x1adc2bdc3450972 0x17c027801b0c0b) (w 0x222613289348037 0x222448dc8f30d6d 0x17c00d82cf064e 0xd7c29f401b80c2)) (q (w 0xf6404582d50fd6 0xae4470811b0232 0xcf41a0816b02de 0xc9c132832903ea) (w 0xcf6369834f01c6 0x1d121a0c15102d5 0x18400d833d867a 0x20240a9401b80be))) (q (q (w 0x50c2bd88750c86 0x45c17d842b09aa 0x21d4404856280c3 0x63c01e8ad086bf) (w 0x174c2da836d0852 0x8f22b1c2fb10ea 0xac047816f082a 0xd1419481f506be)) (q (w 0x29145728abe86bf 0x6b402b823c882b 0x38406e82cb026a 0x23c0b7816d019e) (w 0x1af435882530056 0x1354242822f0972 0xc4c215835f02fa 0x1eea030c06105f6)))) (q (q (q (w 0xa143f781170c12 0x158e4a8856286bf 0x1e621afc35f0286 0xb2419280eb00d2) (w 0x964005457b90ea 0x16cc0a1879908e2 0x21d4439827706be 0xbec2bd435f85f6)) (q (w 0x1840be835f00c2 0x14b44578abe86bf 0x114407e85d50afe 0x13641f083df089e) (w 0x1c243ed879710e6 0x1054394457b8da6 0xd040b680cf011e 0x21cc2bd834f02a2))) (q (q (w 0xd7c19386d305f6 0x13c02f801b00c2 0x17e10581088037 0x18a2030c1731471) (w 0x22c084c3df08a2 0x5bc26c811b0232 0x1b843b583e102d6 0x1ddc35d84b90ec2)) (q (w 0x1cb4030815181c6 0x6c51c40618036 0x4261f081088683 0x1ec26c80e101ba) (w 0x1dac2b1804d04a6 0x1aec25c87610dc2 0x1b8a1afc77702e6 0xb2419380eb109a))))))) (q (q (q (q (q (q (w 0xd0417d887506be 0x6e027801b00c2 0x38c030c8df0cf9 0xd7e00d83418e6e) (w 0x1da41af8173020d 0x21444a941078036 0x188401588090de6 0x13c17d88750036)) (q (w 0x6c33e817d020e 0x41e29b8578809f 0x274a1afc2530055 0x114c0274415819e) (w 0x38c4b2401b8036 0xac027c08f02de 0x158e124866a8a6f 0x136422785d30546))) (q (q (w 0x2bc21b457b90e6 0x174c311844f0bea 0x28ac14a82a305d2 0x1440c181dd003e) (w 0xaf415c859d00fa 0xd24071896f124e 0x7e43985b904ca 0x1adc3a284b90af5)) (q (w 0x3e429b8243003e 0x7e183817902ea 0xf8c26c84590d11 0x199c25c8a9485d3) (w 0x5e40ba82e985d2 0x1fdc493401f803e 0x7e00f817912ca 0x199a2bdc3a50095)))) (q (q (q (w 0x14b455f44b98972 0x113c31a859d84ae 0x188e179887309b2 0x188a358ca610021) (w 0x2a540bc81750972 0x21c401544b982f2 0x1ac40c58a1b0356 0x3ac31a895903d2)) (q (w 0xb1c42580cf020a 0x21cc43a84b90592 0x1a1a25cc01f05e6 0x12e400d462387c6) (w 0x1fc515802a8973 0x12e4174472980fa 0x12e600d817902ea 0x213600d81790682))) (q (q (w 0x295c438c11712a9 0x23860f18abe915f 0x5bc06782cb115e 0x9dc17987bf0e52) (w 0x3ac42786f28e53 0x1ca417988750592 0x5e425c867d109a 0x1fc11c401b8036)) (q (w 0x7d4101807f8056 0x7bc4a885d48973 0x2136439827f0cd6 0x10944f044b98972) (w 0x129425c89510ba6 0x22be047802a8973 0x19bc07184071099 0x20bc4e4867a909b))))) (q (q (q (q (w 0x64227847b001a 0x21cc151827d0ba6 0x24ae0f78ada9253 0x21cc10789290cd6) (w 0x213450d802b0d0e 0x129433780e3080e 0x5f40aa83290972 0xb6415c44078036)) (q (w 0x1ddc3a287f101c6 0x101e203866c8973 0x5441cd827f112d 0x1814396415182e6) (w 0x1214252817302a2 0x101c0b984cf0932 0xcf43bb41518036 0x5cc267849902a2))) (q (q (w 0x18ca0a8c01b080e 0x101c0b987930e2a 0x54613281510972 0xc9a19ec155064d) (w 0xe6e19e84cf0932 0x12020a8c01b02a2 0xca40fa88890a7a 0xb3c00d817d02aa)) (q (w 0x101e0a883090602 0x12e6444891b0e59 0x5cc25c89350e89 0x5441678265080e) (w 0x2592203c01b0736 0x9941678173126a 0x24d43a144b982a2 0x99425c817d0cba)))) (q (q (q (w 0x101c0a88103059e 0x16d2081c01b0736 0xbec18d4151884a 0x6c0818151094a) (w 0x11643128688880f 0x40c1f1862c8973 0x40c0b984b902e6 0x1fa25cc173152a)) (q (w 0x10ac34487d91042 0x129456c81f504ee 0x6c0aa832902e6 0x40c20384b905ee) (w 0x5f4048810280ff 0x5f43ee840700fe 0x6c1cd840700fe 0x1744439859c80ff))) (q (q (w 0x5e40a882e905e6 0x1fc00f801b02ea 0x5d42678499064e 0x18200fc01b00fe) (w 0x1fe00f80e302e6 0x1fe03f801f05c1 0xca401581cb10a1 0x4140aa86210596)) (q (w 0x114c2e9817d0cfa 0x1cdc141815105f6 0x1fe00d801f00fe 0x24600f85950135) (w 0x19f43e3803b0ed1 0x1da40b9815513b2 0x1f2403f809105c2 0x6c1cd801b003e)))))) (q (q (q (q (q (w 0x19f439483408077 0x5e42678499064e 0x6c00f803b02ea 0x7e25585e48037) (w 0xee44889710d29 0x1fe44888bf0d31 0x2b9a048c0d71435 0x174a04dc1ab0022)) (q (w 0x442081c5ad0602 0x16ac147886b016e 0x10c18488dd1092 0x103c25d41058206) (w 0xa3e217848e82a3 0x51a170c8dd1579 0xde21a0c0150022 0xb6c422439b9336))) (q (q (w 0xf040448a8c880f 0x12444f683f5081a 0x12b426c8397091e 0x17e43034089823e) (w 0x15644c740e581ca 0x96412f866a885f 0x12e64ec860c88a7 0x1f3c3c586fd0111)) (q (w 0x1c6a29ec7e70d9a 0x5aa2cac2f705da 0x17b2147c4d9051e 0x1654164459d963e) (w 0x5ac24484368b2b 0x8a442945f989b2 0xe045374607834a 0xc92310c1b70c1b)))) (q (q (q (w 0xc241e946258dfe 0x18ce2fd84808c5b 0x197655e809b0a91 0x20c2336cb1d1435) (w 0x12f2343ca570932 0x1bfe2d4810308f6 0x1c5634482d90cdd 0x1ca62e288ab09b1)) (q (w 0x13641ef84b310b1 0x1f760d6860c8f27 0x44410c18b058d 0x133441b484d8016) (w 0x1962428c37506ee 0x183631d86310c1a 0x19ea32cc6c90055 0x21aa429c68b0956))) (q (q (w 0xf8c42948598852 0x1eac47986c09113 0x2c843b448918eca 0x19ac04d832a912f) (w 0x22fe08b88929157 0x113248dc09b0649 0x3a405e8929871e 0x22aa074c1470012)) (q (w 0x148435880e91126 0x20942e9852d0a56 0x22aa074c4771656 0xc0418483418682) (w 0x135423b8b2b01d2 0x1eac1a289d481d3 0x1ac418082928d63 0x3a426987650d82))))) (q (q (q (q (w 0xa4e44f868881d3 0x8e2358c4d316c5 0x24de19488ab83ea 0xac04788070055) (w 0x25863d784ba927b 0x1bfc12f86870dd5 0x25c626a87a10ef6 0x3f24bcc4ad11f9)) (q (w 0xd42259c4b70966 0x1bdc3c549879072 0x12ca3c5c35d0efa 0xb641a6498987c2) (w 0x31c2c981d6931f 0xb2c0f4847708de 0x164e17d882501de 0x12e24c9c9f30595))) (q (q (w 0x139409044b9811e 0x8d446849a5850a 0x2afc2ca42359016 0x1f244cc87509393) (w 0xa3e097828e93ab 0x275e2fd89990e89 0x27560d889d5145e 0x6c402785fb0e6d)) (q (w 0x1caa4f0c93d0056 0x4740b649e38bf6 0x1adc51cc08f143f 0x293e01589e30bf6) (w 0x24f40d889e102e6 0x29ae5b6834c93c3 0x264a53ec0e300f5 0x3f253fc16f019e)))) (q (q (q (w 0xf7c3c8879308a2 0x1b74387811b07c2 0xac04787530e92 0x1c3e0d68b2288a3) (w 0x1e4e2bf898909b1 0x3841f08b5f02d9 0x8bc0b784b1096a 0x23c53f422f8666)) (q (w 0x98a4c4c2fb096b 0xc6411c4a8d83de 0x170218cc08f02da 0x29fa54cc4f309de) (w 0xac551c08f13b2 0x287c35d49e193c2 0xac0478a3702e6 0x278649e89e10e8e))) (q (q (w 0x134c1f182ab0cf5 0x278449e802b145e 0x2b1615587ac943f 0xac50f8ad18ea2) (w 0x287e4f084d3127a 0x1ae456dc08f13d9 0x23c5774ae78e9e 0xac57384d3161b)) (q (w 0x5cc4f084d3127a 0x14842ea49e1943e 0x1e6c0718734943f 0x1cfc21784d895cf) (w 0x2adc04d442f907a 0x181c3354b17864a 0x143a303c835162e 0x197258bc36706c2)))))))) (q (q (q (q (q (q (q (w 0x21da58dc55904b2 0x224c2e94b218416 0x2ca613f86249127 0xf0625483c10921) (w 0xca25a1c0750145 0x2afc4884b458412 0x2d2609d8b489697 0x51a5a6c07502c1)) (q (w 0x21aa5a7c0070012 0x108e089810b0846 0x24da29bc53714b9 0x135409f802b011e) (w 0x2d4e1f18680926f 0x2c025adc8d91671 0x1812580c00b002a 0x89424046058bf6))) (q (q (w 0x4c36d4b5f8652 0x2d7c37f827d001a 0xc9c43985fb0e8a 0x414227879284fb) (w 0x1b6439786b70e8a 0xc9c047896f0e72 0xac32c860504fa 0x41629b893709aa)) (q (w 0xc9c132893516bd 0xb3c180830907e2 0x416015808f020a 0x46c13ec2db02dd) (w 0xb5416885fd120a 0x25c4074821d1122 0x1e7c37487330d82 0x23c29b81050ef2)))) (q (q (q (w 0x19aa074c9370056 0x20f43c941058546 0x1ce436c872f0d6e 0x24dc015808f14fa) (w 0x3a60748b6901d2 0x255c16580290845 0x7d419a411b81d6 0x14de04788068847)) (q (w 0x100a19ac3350055 0x12e4074440387c6 0x2a242e940e98056 0x12e654789df008a) (w 0x16b425c84c90bdd 0x2c07b46058602 0xde402285310226 0x277c2ea85d30b56))) (q (q (w 0xde429585d48dff 0x17ec39d479393be 0x1b6c502860c900f 0xd8c1fc89f71402) (w 0xd941b08013002e 0x18360158367001a 0x1dc0af80c70f25 0x12fc3c9489182c2)) (q (w 0x18ca448c8910986 0x96444883010612 0x27844ea88070cb2 0x6c430684d50056) (w 0x1dc0b0463381d2 0x2d3441b86050dfe 0x45237fc4d5098a 0x574021807713be))))) (q (q (q (q (w 0x181437f80c3002a 0x13542628b4d106e 0x18ee136863a8087 0x2c07182b910ae) (w 0x2af400a866b0022 0xb3c1848a070902 0x181432c8b4d0086 0x18cc2628837009e)) (q (w 0xac4f084d50c1a 0x452021c0e90362 0x1e4c1b880c70096 0xf4c306c87313be) (w 0xf4e17d887313be 0x1e4c30680c713e9 0x11c417d887313be 0x2a342b743d387a6))) (q (q (w 0x14c433589108c1b 0x14c617d8873036a 0xde4063842502bd 0x277c2ea85d30a62) (w 0x12e617d88730972 0x12fe25f80c702b9 0x44a319c0c50215 0x6d41d28911058a)) (q (w 0x17542e985ab06f2 0xe9617d887313be 0x15422d5c4c90ad1 0x40c2ea85d30a62) (w 0x14c617d887313be 0x175442481e914f5 0x1bfe0628a808aa3 0x29ec008800b0315)))) (q (q (q (w 0x201e43988490aa2 0x2bc2426c66b1099 0xb24165829103d2 0x664039815d0202) (w 0x21cc403884d08e2 0x42a080c4c905f6 0x39c00a82cb03ce 0x29ea080c1010186)) (q (w 0x67c2d583a50672 0x57617d8873034a 0x1b24261807902c1 0x1e6203cc02b07a6) (w 0x4c00b86df1332 0x1e4a03cc079001a 0x5820f3c2fb10e6 0x12fc0f383398986))) (q (q (w 0x1d4015808f07e2 0x1b7c117879883cf 0x5c1ab86e50f0a 0xac047800d0026) (w 0x8bc0f38078845f 0x2c014863280f3 0x79e07584710596 0x20821abc22f07a5)) (q (w 0x4f409c83a5831e 0x30c0cc884c8273 0x584039815f018a 0x79c09c83570986) (w 0xbec117887300f2 0x12e403b833880e7 0x1e40f3813900e6 0x1ce17d8873045e)))))) (q (q (q (q (q (w 0x1e617d88730201 0x4e403c86050dfd 0x21cc0ae853103ce 0x128a03cc4c505f6) (w 0x1e41b2836307e2 0x23c26a8073098a 0x6c401589e10086 0x293c0d8404381d2)) (q (w 0xac4c4804301d2 0xac4eb89e28087 0x204421740738362 0xac4f185fb011e) (w 0x10c55180730362 0x1cd2021c02b01d2 0xa142ca4073913e 0x1d3c18c802a80f3))) (q (q (w 0x1132074c34f09a6 0x29dc0f48029142a 0x2ac42e982cb0226 0x1782080c2fb104a) (w 0x2c6a09cc3430aaa 0x4e43af810311de 0x104c20686f70eb2 0x211432884a709b2)) (q (w 0xf7c1f0867105b6 0x1d4c39583e3025a 0xaac0b686dd0e92 0x11dc595808f1436) (w 0xac021893d01d2 0x4e418c875c8273 0x4e61a7802b127a 0x4020aec561128d)))) (q (q (q (w 0x2ac2080c0ef08ee 0x1d720f3c2ed04f6 0x3a409c81010556 0x24f4021802b13c2) (w 0xb6418c834c81d3 0x4e6269874f0e6a 0x4e4155889f0e55 0xf8459c41398056)) (q (w 0xac5518138845f 0x10e021893d01d2 0x632074c2f706f9 0x4e6192884f12ae) (w 0x286c58e8aa30e6d 0xc66021802b09aa 0x9dc19cc2ed1221 0xd2c2d843578342))) (q (q (w 0x10c49e87508697 0x174c2da8ab086fb 0xf4e23b82fb0b26 0xf4c165811b09cd) (w 0x46e07782fb104a 0x82c2b083bd0a95 0x14421e9c4d30b56 0x2b12217c1f103ca)) (q (w 0x10c18c837d09a6 0x24cc23640438056 0xdf65068a308633 0x123a03cc43f00f1) (w 0x174a110c4910442 0x12e618084718b46 0x141a25fc1b7152d 0x5432144c38702))))) (q (q (q (q (w 0x2ab2273c0110016 0x2fc40f450783fa 0x1622298c5870b12 0xfe2208c5870822) (w 0x15561b3801306c6 0x262099c1330bfd 0x148418c4593935a 0xd2e1a585ec8633)) (q (w 0x7d42a7890b0649 0x136c275853f0a72 0x4c609881328b2b 0xf8437b83df11f1) (w 0x16c60db8a028267 0x16d63b786150e21 0x181639686150edd 0x16d602185b50e59))) (q (q (w 0x18ce1f182590ce5 0x40c31686439466 0x1b7e3b484d508ee 0x1b962698a7d0ec9) (w 0x27cc28a46ff8ece 0xf1c13e86508f0b 0x14fc29c81f903fe 0xf741bd878509b6)) (q (w 0x1cb43b086e1075e 0x7e62ec87110ee2 0x1e1213ec6e50e59 0x9f43b343c786f6) (w 0x1c4404785b503f2 0x11dc23641f98086 0xc6213ec48509aa 0x1d8c13e876709a6)))) (q (q (q (w 0xf7213ec0430b6a 0xf1e3888319878e 0x1d9422c83d71241 0xf1c1d7876709a6) (w 0x1cb43b4827d0eea 0x10c388808f0b6a 0x9fc2928a3287af 0x7d4195856f0c66)) (q (w 0x14fc08b87470a9e 0x12ac48188f70a72 0x1bfc26d8769075e 0x7e43bb83d709d6) (w 0x10c3b885b50e5a 0x28cc590874683f3 0x20942bc830104da 0x11dc39687731186))) (q (q (w 0x1c844e587770a42 0x136c24284d508ee 0x7e42da827d09ca 0xf9c251427d8086) (w 0x134c4b7876487af 0x23c13e846d8ece 0x9f6021872d0e22 0xf1c1d488ab0a99)) (q (w 0x22c42bc43c78e22 0xacc2bc46e584da 0xc942c7811703ea 0x1d1c1be85ed064e) (w 0x23c2ac87730dca 0x37c11042b38e22 0xf84193811702e2 0x9b43a3846d0956))))))) (q (q (q (q (q (q (w 0x1ddc2c8857904ca 0x136c27287730566 0x1da4370876b078e 0x1dd4388808f0e5a) (w 0x7e42da804304fa 0x77c4be851e82e3 0x14041d983e10372 0xe0458489db14de)) (q (w 0x1b7c08d41df89ba 0x77c3b284d30202 0x1da43b086e113c2 0x10c38881710b72) (w 0x9f6047871083f3 0x1dc44088ab90e8d 0x7e43b9827d0e22 0x1dc43b7817105f6))) (q (q (w 0xfac31441f98086 0xeb41f081b90567 0x276c53784350766 0x6e61c084591612) (w 0x1d1c319825f1391 0x14fc1f181fd0ce6 0x134c0778767075e 0x1db426e81b90eca)) (q (w 0x1c443b086e10ed6 0x239c408874686fb 0x11641c0843507ce 0x1da41be877304fa) (w 0x7e43ba81710cbe 0x10c3b787110ee2 0x19cc12f864284fb 0x9f43b281e707c6)))) (q (q (q (w 0x1dd43b4837d0ee6 0x5c43b7877103f2 0x123451941f98086 0x156c12f89df0f26) (w 0xea433985470aba 0x1d8c3b68b0907c6 0x5c438882fb0ed2 0x290c426427d8086)) (q (w 0xd5c08d887503e6 0x3bc08088250226 0xbec13e876508ee 0x5c43b1876d13c2) (w 0x13a402181f90ede 0x272402683f884fb 0x3f42ae825f0c02 0x33c07083eb0a8e))) (q (q (w 0xea433983df07c2 0xf8c4ed8439086a 0x1b843b5876d1612 0x11641c087110ec2) (w 0x1dd427487730ede 0x153c2c88914809b 0xd5e45085490eee 0x19ac10589130e8d)) (q (w 0xb2c13282f705da 0x7d411e81ad059a 0x3bc047876706ae 0x1dd4026876509a6) (w 0x1db43b984e904fa 0x7e438881710ed2 0x9ec19c404d8086 0x19cc12c825f1466))))) (q (q (q (q (w 0x125c2f841f987c6 0x1da219cc54704fb 0x10c0b8804d03f2 0x7e60fe8912809b) (w 0x2b5c43a85ab0199 0x4041bc8103021e 0xbec237847701de 0x1db44f084d5036a)) (q (w 0x5c402680430ec6 0x135408d810086fb 0x4060b889e106fa 0x1c44290870f0a25) (w 0x4041c68043009a 0x13417d8b3d036a 0x50c194410182e2 0x1d1c43a86e30237))) (q (q (w 0x23c11e81f503fa 0x13ac51e81ad09aa 0x2cf402187110ee2 0x1da20dac171009a) (w 0x9ec0e38a330c66 0x1ea1bec2c90596 0x6d41be838d819e 0x6d6021804d02e2)) (q (w 0x171c28b870f0a21 0xafc288437d89d6 0x163c2e385890a2e 0x3021d4c2cf0b8a) (w 0x28cc1d6c5c50b1e 0x6d416782f705da 0x5c43b4876508b2 0xf1e02181010eea)))) (q (q (q (w 0x7e43a3825915ad 0x1da43b683e30ce6 0x2ac413287670e22 0x134c0b880ef009a) (w 0xbb432143f98086 0xf1c1fc846d85ee 0x10c3b881710ed2 0xfe61c682c8878f)) (q (w 0xe0c29f81ff0265 0x4ce22c83af0956 0xa14599849f064d 0x1d9c04788110e8e) (w 0xea42c784db0266 0x6d4167837d0b8a 0x1b843b5876508b2 0x1dd402681710ed2))) (q (q (w 0xf1c3bb87110202 0x8f2099c0430ee2 0x1dcc2c885e1020e 0x7e43a341078eea) (w 0x9940d68107050a 0x1d9c0778ab10596 0x113c4d1410789a6 0xf7447588ed06f6)) (q (w 0x1d1a0dac7750ee6 0xb3c0da88f7046a 0x1d9c1d784ab020e 0x4cc26980ef011e) (w 0x1c4408081710ed2 0x10c3b883c70eee 0x4ce1d68776820f 0x1c44047838d1325)))))) (q (q (q (q (q (w 0x28ca0dac04302e2 0xbdc17688eb0266 0x1d9422c81b5059e 0x1dcc3ba81710ed2) (w 0x152a099c1010086 0x11d42af85f10caa 0x164422687770ff6 0x14342be857907ce)) (q (w 0x8f40fa835709b6 0x2ac41658265035a 0x1dd407787630eda 0x11b43b984d30ece) (w 0x1c443b48133011e 0x41c080804d02e2 0xa1c0c741338086 0x25ec24e83bb0b1a))) (q (q (w 0x1354047823d03ea 0x6b402187630e22 0x13940b88b3d147a 0x6d602681070266) (w 0x15840ffc3390b25 0x8d627283a31466 0x1d9422c83a90369 0x4043ba81710ed2)) (q (w 0x13409984e50086 0x139451141b5820e 0xbdc0fa832285ef 0x4843a38265025e) (w 0x3a411a8a33134a 0x134c07781e70ece 0x5c409984e5036a 0x10c0838101009a)))) (q (q (q (w 0x5431d81f88087 0x281c00580110fa2 0x89404d404d8902 0x1ae2083c1ef0203) (w 0x60c3a487530112 0x1104047823b165a 0x48613681f88113 0x22450384810fa2)) (q (w 0x1f842d887e68267 0x1ae20b8c75b0e82 0x2ad409941b592f2 0x2260b8808904ba) (w 0x222099c3f10651 0xd2a044c3050a6e 0x2bd426e85390a9e 0x2243e187c50f82))) (q (q (w 0xac0218485060a 0x281c0478b2c8113 0x134c577874e83f3 0x13e047804f0042) (w 0xd540ba823582f2 0x22401580430a6e 0x1884269879c85ef 0x1cdc3e287c10f5a)) (q (w 0xac04482f70f86 0x1cfc57c87de8113 0x221c29f42f78eb2 0x1d74012851b075e) (w 0xd6413782690ea6 0xadc50582bb0a06 0x9626e81b714de 0x137401285070e55))))) (q (q (q (q (w 0x1d5c090873c804b 0x960b882f7004a 0x9a607184d30041 0x6dc50582bb0e9e) (w 0x134c0dc80208697 0x1ce436c872f0e86 0x2b720dcc34b0e6a 0x1d5c39e87b304d2)) (q (w 0x940b882f70372 0x6e63038a30804b 0x1f143e08af90ea1 0x6e4012c0250e6e) (w 0xb3c183830305fa 0x22601580430112 0x134c15e80e30535 0x6e63ac87b504da))) (q (q (w 0x1cd426981df0535 0x7f426e853f075e 0x1cac36c872f0e7e 0x77e0b885b90c2a) (w 0x25cc19d88f50d95 0x1f7c3f087e504da 0x1b32134c7570e7a 0x1fac0dc820111ea)) (q (w 0x122c2be41b98eb2 0x7f413683230a7e 0x14fc4f785788403 0xb4c2de84ab0442) (w 0x1d743af8385075e 0xe541ac82010dba 0x140c0f084ef14de 0xc8a0f0c1b709ba)))) (q (q (q (w 0x7f4136823d16aa 0x1884269829a857b 0x6e40f082bd0e9e 0x245c02941b9836e) (w 0x154c1d9829704e2 0x164429d853f0af2 0x1d0c3a281fd09ba 0x1cac39c872f0e7e)) (q (w 0x77c01281710372 0x17ec3d2417184d2 0x6e629e87b509a6 0x25040d282a30c49) (w 0x6e20efc6350ba2 0x1cd20f0c1b71526 0xe0439984d312ba 0x1d1435b84dd0a02))) (q (q (w 0x1e8a0f0c1e10e7e 0x25743d984d30bf6 0x1cf43ef87e50d96 0x25743db41e183c2) (w 0x1b3c25f87a709a6 0x1d043f087e70fde 0x27ac0ef851703c2 0x6e439f41df8056)) (q (w 0x99442586248373 0x1d0c3a285910af2 0x6e40ef84dd0c2a 0x10c044817111ea) (w 0x6c3d141e18056 0x25743d984d306aa 0x6e40f087e50d96 0xac044817111ea))))))))) (q (q (q (q (q (q (q (q (w 0x257436741b98086 0xe0449041e191ea 0x134c3d3845904d3 0x1f9c3f781e10f6e) (w 0x6e43a087ed0fc2 0xac021817103be 0x26c443b41718112 0x77e30a802a8373)) (q (w 0x77c1e6822510ed 0xb3c183802505fa 0x77e015804302e2 0x1e8c26984870f65) (w 0x23ac2e184590a2e 0x77c3f187e50b22 0x5c416783070112 0x9940dc41df8086))) (q (q (w 0x1d043f081b7056e 0xc1c17e802503be 0xac0218171059e 0x7d42208876804b) (w 0x257429f87510d8a 0x134c3d68af50402 0x1f2431084dd0f3a 0x1f0c39b87c50f82)) (q (w 0x2240158043004a 0x2261558758804b 0x5c626985fb0041 0x6e639f80890f6a) (w 0xd427b8ab50099 0x110447a83070606 0x48435c404d89d6 0xac021804d12f2)))) (q (q (q (w 0x48601581b9004a 0x1340efc9790d6d 0xac0dc80250242 0x131441841218086) (w 0x23c4088a070e9e 0x11040ba83550606 0x134c228802083c3 0x78459386b90e9e)) (q (w 0xac09080430372 0xebc04783188243 0x13ac01580890056 0x17ec14d4089804a) (w 0x1cfc3da81b989a6 0x806593802a83c3 0xac10081b90e9d 0xac090808903c2))) (q (q (w 0x6e4593872a8373 0x224090802b03c2 0x4864bc86668113 0x402044c93d0111) (w 0xbf401a887709ee 0x6e60ba83550606 0x78652e84d314a5 0x10c02689790d9d)) (q (w 0x8f2026c7e70056 0x180c09881af011a 0x1fbc50989030aa6 0x13843238649009a) (w 0x13f41d783370a7e 0x1c043c787d30e82 0xac3f3875b03fa 0x1340b887b6809b))))) (q (q (q (q (w 0xac0448741004a 0x1b3c4bc87e6809b 0x1e9a046c4eb0372 0x2343db84d30bf6) (w 0x22402687410056 0x1d42026c0250086 0x13401587c3164e 0x23656d86c48113)) (q (w 0x6e4046866d0f59 0x10c02687370112 0x9601284eb0056 0x7e2026c4590b89) (w 0x110447a830304ae 0x1f444bc84e68113 0xd5418182fd04ae 0x1d6459b8684811b))) (q (q (w 0x2340bc81218242 0x4c6242808910a2 0x1345828b0b0e85 0x6be586874e82e3) (w 0x163c0b8802109a6 0x197c1aa82cf0a62 0x22411a83050112 0x10c01580250262)) (q (w 0x4c612b8abc8113 0x6ac291856d1369 0xc0c27d8257006a 0x5c622088f50822) (w 0x1e543ec84bd1061 0x163c27d8523009a 0xc0c17e8531006a 0x8426a8355059e)))) (q (q (q (w 0x232026c043060a 0x13426981af10a2 0x9404481710056 0x484027404d8086) (w 0x5c4026808d82f2 0x10c04480250056 0xc0c17e8130809b 0x5d4046408986aa)) (q (w 0x10c0268089011b 0x78c288404d8056 0x95c33586248113 0x95c594812184ba) (w 0x5c601288350263 0x43a026c043009a 0x10a0dcc449087a 0x13ec33541f986aa))) (q (q (w 0x95c55e88190a62 0x2a140fc830305fa 0x23402680250086 0x2a52046c02b0086) (w 0x203c3af41fd82f2 0xdd427b845c8403 0x6a409841218242 0x8d63358ae88263)) (q (w 0x9c61a084d30dd5 0x9402181310241 0x1132012c08d009a 0x267c514404d889e) (w 0x1b12046c25d04ae 0x1d4404681751472 0x486012802b0086 0x236012808d0085)))))) (q (q (q (q (q (w 0x5c602181710241 0x1e74269895d0f59 0x1b140b887c90036 0x1f0c090808d02ea) (w 0x2132012c043004a 0xaa046c1ab002a 0x9404782f314fe 0x1b12012c0430056)) (q (w 0x18c2090c1751302 0x2c00a8011006a 0x5c627c856d143a 0x23c02789ed0ccd) (w 0x169c45a84e8809f 0x13a14bcabd097a 0x7e4015817902ea 0x48433e404f8086))) (q (q (w 0x7e40bc804f0ea2 0x13e4552404f8086 0x2af40b88aa48243 0xac0478257150e) (w 0x9402782fd0606 0x22ac47f404f8086 0x15642f688350cba 0x13c12e8257011e)) (q (w 0x5c602180250056 0x7e655e8a9d0681 0x199c1f189ed0cf5 0x1ac40478b2f011e) (w 0x23d40b883550036 0x10c015804f04c2 0x105c54e809a82e3 0x25bc375429b957a)))) (q (q (q (w 0x257c14d82bd89a6 0xb4c15e81f885a7 0x23c0b882fd079a 0xac012825d04ae) (w 0xb2a027c04f0086 0xac26a80ef0e1e 0x5c6021804f05e6 0x17c42f684f5052d)) (q (w 0x95c2aa855903fe 0x13c17983f883ff 0x13a42cd42978086 0xbcc5a8895913be) (w 0x21cc33582a304f6 0xba427142bd85e6 0x1b12169c08f02da 0xb4c3a887c916ca))) (q (q (w 0x7fc14b8265057a 0x5e447a855504ae 0x9402782f306aa 0x5c4269802b0086) (w 0x82c03581b282e3 0x1354558827703f2 0x6b4591886882f3 0x7e61638957109e)) (q (w 0x2afc37588350035 0x12840d9401b84ee 0x134c0fc801b136e 0x21d447a835502f2) (w 0x13c179802502e2 0x6e021825d0086 0x96193884f028d 0x17e2021c5451245))))) (q (q (q (q (w 0x1f62027c45b01ae 0xd5412a825b05d6 0x2c377417182ee 0x29ea0bcc0150022) (w 0x7e60e3852915e2 0xd540ffc26102f5 0x5e63d88178852f 0xaf612b87290fb1)) (q (w 0x1f62169c46b0eb9 0xaf412b86a508d6 0xb3c17582f505e2 0x199215ec2310036) (w 0x13641f1868908d6 0xaf615e84b485ef 0x18ca183c80f0e8d 0xc1c3b34319857a))) (q (q (w 0x1d9408b84d3139e 0x23c34c809102da 0x8c400d82bd060f 0xf8c12f86728647) (w 0xaf418c83231466 0xc6617788d4857b 0xc8e41a8abf1235 0x1c2a1a5c6811601)) (q (w 0xf8c42984ab04aa 0x19921abc48509b2 0x1fc21bec6a504aa 0x1a921c1c6af08d6) (w 0xbac12a817108d6 0xe0c25582f705ea 0xbac118801b06ae 0x16cc26c417185ea)))) (q (q (q (w 0xb4c34b4357890a 0x7dc4bf85e685a7 0xd6c1d784f30826 0xf0400f8321072e) (w 0xb4c097833b14e2 0x8c400d8a490706 0x5c41ab84850b66 0x95433d417185ea)) (q (w 0x95433c41f782f2 0xf8c0fb84d30dd6 0xc8604886ae83ef 0x7dc1f1809106f9) (w 0x8c400d82eb02e2 0x11842698a4a82e3 0xd5e2558a9483ef 0x12ac17b437d89b2))) (q (q (w 0xe8e1be83958706 0x95c26382a30119 0x113c4ac8a7310e6 0x5c425a43a986fa) (w 0x2d4c046417184ba 0x10ac26a813f139e 0x6c0bd825703c2 0xd540b882610462)) (q (w 0xdf41d483948767 0xecc13082310036 0x1abc22d87aa86fb 0xf8c340871a872b) (w 0x4fc19382c104ae 0x78421582e909aa 0x5c413082f505d6 0x9841d1417186fa))))))) (q (q (q (q (q (q (w 0xbd4118801b02e2 0x2cd433c417186fa 0x5c612e817083c3 0x8c400d82bd060e) (w 0xba615e81710c86 0x56c0b084270195 0x5c40488698860f 0xdf6118801b057a)) (q (w 0x1dd41d4c52d10c9 0x134c282844f08d6 0x5c434c837d0eca 0xba4118801b057a) (w 0xaf6115816282e3 0x1eea174c88905ed 0x4bc3dd42018402 0x3cc0c842f78ebe))) (q (q (w 0x2d94368437d81e2 0x5b21d9c75d0fe2 0x216042823d00ae 0xbd443982571695) (w 0xf361a48170878f 0xfe6335800b1199 0x440d5800b1581 0xb2447082ca884f)) (q (w 0xbc41fc4451906a 0x11b608f874e87f3 0x39c474446f8d72 0x2af4090866a890f) (w 0x1b0a090c91104f6 0x1d32245c9010fea 0x1d72246c69708b6 0x4ec5a24497942e)))) (q (q (q (w 0x10e29480428277 0x2d225ac2ef154d 0x4ec1e940b5816e 0x12fe0c2861887a7) (w 0x182a263c4f112fd 0xbe42a844e389e2 0x13c63be896089cf 0x220a0fcc2f903f1)) (q (w 0x14d42ca4505830e 0x139e0d084e68a0f 0x26a0fcc1a103f1 0xbac1aa42298452) (w 0x20d41fc84508a3f 0x11461b2858687f3 0x147c40582250645 0x63e141818e844b))) (q (q (w 0xf0a002c00504e5 0x4bc4aa42738342 0xf0e121866a8647 0xc92141c28315a5) (w 0x14de1638531847e 0x14da29ec2030135 0xa1c5694545957e 0xa1446588d08aa3)) (q (w 0x64455983a48aa7 0x2fc4e845559662 0x3bc18e4593859a 0x16561098b3a863b) (w 0x194a2d5c3fd0b15 0x11405145b180fa 0x16d61238178808b 0x1dbc3b98a6f0ee1))))) (q (q (q (q (w 0x171e38383788b7b 0x16fe30785bf06a1 0x179e23384630956 0x4422fcc0bf123d) (w 0xe9a1cec39d0742 0x2bea023c52f008e 0xd740a843a182fe 0x17ee034880a82a3)) (q (w 0x2ab205dc0bb13cd 0x1e1c265460789ba 0xace1f982b28c17 0x3fa1f9c26514f1) (w 0xb444740ff8666 0x9040f5853c8c1f 0x18661a286b88a7b 0x16aa310c20f0655))) (q (q (w 0x10042c645a58b4a 0x1982143c2870b57 0xe3a22ec45d09ee 0x95c04d439f873e) (w 0xf241e785468c67 0xe9c0f680488c77 0x190e29089328093 0x192657985210111)) (q (w 0xd9c1b2801713ed 0x19862ac80988ca7 0x29a203fc07f0e59 0x1d9c35d8771024a) (w 0x20433d466d8e8e 0x123a340c7f502de 0x25d43b446b1825e 0x1f22365c7750d32)))) (q (q (q (w 0x2bd447b46cd952a 0x35446f46cf8f86 0x1cfc30a87de8dbf 0x1b964b6875c8dc7) (w 0x259a37fc0d50fe9 0x13d454d47078296 0xdbc1b884ca8e1f 0x1d862d189388e9b)) (q (w 0x182a3b1c999146d 0x182e45d84e5079e 0xf7c1f089970b31 0x7e00f894b0826) (w 0x203c209c3d911ed 0xd323b6c4a50b33 0x9640bc4785930a 0x1e143dc479384be))) (q (q (w 0x1eb43b38333135e 0x1f0a3c2c4a50eda 0xf9c358479994d2 0x1f661e481b28f6b) (w 0x95c1a984711579 0xd4e1e7854704ba 0x11c600480b71251 0x1eb41f182610cf5)) (q (w 0x1e163c2876d0fc3 0x1eec18984130401 0x207a209c785094a 0x162c4ac85d308e2) (w 0x1c1a3c2c419084a 0xa2a092c33b024a 0x2dc331433b8802 0x173c28485868cc7)))))) (q (q (q (q (q (w 0x162417f833a8e0f 0xcee4ac85d30b0e 0x120c00d82530ec5 0x1d8e209841f0e9a) (w 0x110412182491579 0x120c4a1801b0ec6 0x107c3a6843d099e 0x17242c347638826)) (q (w 0x21bc4b6856f0cbe 0x107c26583cf087a 0x1da23f2c7630826 0x162c13284d9144e) (w 0x113c252856f0b92 0x1f943b1854b03ea 0x1d3421e886f0caa 0x104c20f84cb079e))) (q (q (w 0x1d8c12883348ec7 0xf3c3f2854b03ea 0x21bc3a684cb0caa 0xcd6209841f087a) (w 0x104c19a83150f91 0x1eb452584d8866b 0x12441ec8aee8827 0x111c2874763825e)) (q (w 0x13de27a84f710de 0x19ec3f2c2530035 0x1f9e26c83e31496 0x264426647ef8f5a) (w 0x201e45d84e5079e 0x22c16c82e701c9 0x203c1a880ab0762 0x4bc0b586b111ee)))) (q (q (q (w 0x1e0437887c70ed2 0x3963d684a50856 0x14ca1d8c36f0c35 0x20461d8861b8ab2) (w 0x19ea40cc5a71579 0x1db43f3481f84a6 0x2822072c4a501ca 0x2644504476d8832)) (q (w 0x14ac4d547e78cbe 0x112433188269043 0x1db4383844c8cc7 0xc4c42486630b3e) (w 0x1eb2383c59f0fce 0x1c1a3b6c7c315ee 0x167c2e78b2b1042 0x3940de833501ca))) (q (q (w 0xc4c0d740e5866a 0x1294128802b0ec6 0x201c30d41af81ca 0x1c1e12880e48c37) (w 0x144c018825d03a5 0xe1e2918387089a 0x17a405b85bb0899 0x197c2c389f70b1a)) (q (w 0x1ed443789ab070e 0x39419a84a50e0e 0x12943f78313035e 0x97412b8818870f) (w 0x1c1e2ac80990bda 0xcd40d784c9070e 0xf343b641af81ca 0xe1e25282510056))))) (q (q (q (q (w 0xe1a3b1c3cd0f59 0xec419a88510c36 0x2b941e182c8870f 0xf0e07782f303ce) (w 0xe1e0d7838701c9 0xd2425281710d9d 0x3940d782510056 0x1c1e26487068c37)) (q (w 0xac383861b0ec5 0x6bc072833504a2 0x198c22641af870e 0x149c28483790832) (w 0x15d44a3865f079e 0x237419d82ff157a 0x167c4248b2b0b9e 0xcd418980e5035e))) (q (q (w 0xec440389e881cb 0xcee01d8350835f 0x6ba1c3c4a50d9d 0x1efc284c6d50992) (w 0xe1e19a80e5070e 0xe1e1c3831501c9 0x3941c383150f59 0x15d620f8a08870f)) (q (w 0x3941c383350b3e 0x186c41a89aa8c37 0x3941c38473066a 0xdac1b684ca81cb) (w 0x1dfc57b878c866b 0x161c19a85e90a8e 0x3941b3836506c6 0x35403d40e5894a)))) (q (q (q (w 0x2424142880c870f 0x1dc447e86ba88e7 0x47e08f89768c37 0x198e35686d10e86) (w 0x25b2367c0831129 0x107c24184cb06ea 0x80c33547638e9a 0x1844460476d84fe)) (q (w 0x1ed6595896c8f1b 0xf7c4d4812914d1 0x252c37b846308ce 0x129421586e50fcf) (w 0x1d7c3a987550ae2 0x1b9607287590ea2 0x1a14344867f0fcd 0x227c39b47e787c6))) (q (q (w 0x28dc3f387ef8f8e 0x1db419347e78856 0x12943f3476d8652 0x83c56f47e78ae2) (w 0x3bc5598555118a 0x294416689c101e2 0x1b322aac285039a 0x155637285550fce)) (q (w 0x15562aa8aeb12d9 0x1552366c9af003d 0x94c52f455584a6 0x281a2aac5550fcf) (w 0x1da2406c25904be 0xf9c49d47ef8fde 0x20661d786f707ba 0x1fa2410c4631351)))))))) (q (q (q (q (q (q (w 0x33c40c87cf0bce 0x136450d878b089e 0x155401587ef011e 0x6c36545e7894a) (w 0x26a22f3c5550bce 0x1034055846707be 0x1fc437b84d91436 0x179c3ed87eb0f92)) (q (w 0xac2b884a50856 0x3cc46844678aaa 0x4dc0c641d183a2 0x155640584d100d2) (w 0x133c23385e783a2 0x11dc3b144678dca 0x119e23386cb8f6a 0x1d3c2f380730f71))) (q (q (w 0x119c3d8876712da 0x27a2039c4cf01ca 0x119e3a684cb06ea 0x1b96039865f0f0e) (w 0x1d443b1c253145d 0x2544fe47b581ca 0x94c00580150022 0x132c1ba824d048e)) (q (w 0x197c3c387b513ca 0x20323dac6e500e6 0x22e450e872b125a 0x3943ab802b011e) (w 0x1ed437280730cbe 0x119411184c6901b 0x1f3c354829d003e 0x1e2c37b83970fd6)))) (q (q (q (w 0x185439b401f89b2 0x5fc18344c78f82 0x163408b847108a6 0x7c22783e714d2) (w 0x1b8c32f857109b2 0x129400d8605098e 0xdd43a689e50b72 0x203426583d1077e)) (q (w 0x197c3c384cf0dca 0x7e3da802b00e6 0x15aa183c0b906fd 0xc1c1d481bb0b96) (w 0x7c14288e71212 0x1ed440684cb06ea 0x1cc32f87870dca 0x146c111861c803f))) (q (q (w 0x170c2f085e504ea 0x1624516858f052a 0x205415d82650152 0x11cc39a82d9036e) (w 0x12943dc87e70e32 0x1bb43d787870ae2 0x1ecc3b3874f0f76 0x15bc29685b48153)) (q (w 0x37c09a41bb879e 0x21450d816d01b6 0x1df40a781b7011e 0x212c0bc40858dda) (w 0xa1447383070752 0x6ec38c80850e6a 0x1ecc05489e50996 0x197c3c3801f0e9e))))) (q (q (q (q (w 0x7e26780e500e6 0x1ce3a88261145d 0x8d2042c0e5003e 0x13dc12b862504fe) (w 0x201424740a984ba 0x250c1f3802b011e 0x214054865f0f0e 0x21600f8251094a)) (q (w 0x1cdc35086df0cf9 0x33c40c86848153 0x136450d844f07c6 0x1294015808f0152) (w 0x214128826113d6 0xf1a054c01f099e 0x1b2c03980a904ba 0x7c0728251010a))) (q (q (w 0x234200fc01f0fc2 0x73c28a40738892 0x63419240858716 0x18443c68813026e) (w 0x36e09d80108153 0x16fa09ac0d51435 0x1d441f084d908c6 0x7c29a84a50e8e)) (q (w 0x1d7c3ae87490ea6 0x285a09dc25101ca 0x1294072875d0036 0x207434b413b8276) (w 0xf3c1e488548377 0x91c126866a8447 0x10942c5827f04eb 0x88c265870f0832)))) (q (q (q (w 0xada15dc13b003e 0x136215bc2b915fe 0xadc39b86951306 0x1fc45b42b78076) (w 0xade15b876f0e5a 0x1064212858b04ca 0xac00d89e90996 0x182c3a682bb094a)) (q (w 0x150c2994307803e 0x9fc18781550652 0x106421287870b16 0xc1c4f4801b0996) (w 0x1d3415d813b099e 0x132a15dc01f0c16 0x2cca183c37506ee 0x119c1bac419084a))) (q (q (w 0xaec1bfc01f0c16 0x152a09dc13b060e 0xaee1e483cf1626 0xa7427182d506a1) (w 0xf7c1f0833f0686 0x1d1c3a884d90d9a 0x1d4c3a4875f0e56 0x91c55e429d8dba)) (q (w 0x1e1c49288dd067f 0x132c4ee8419084a 0x2b8a1e3c3070446 0x1064212892511ba) (w 0xf24211854a87a3 0x9fc3fb4423879e 0xf4421184ca88c7 0x152c12f809a8847)))))) (q (q (q (q (q (w 0x17c1e789250c1a 0x108c32a89dd087a 0x1d341e3801b0056 0x4ec2dc829d060e) (w 0x15c4072801f0a6a 0x27743c2429d894a 0x182c3a6813b0996 0x108e14e8307003e)) (q (w 0x94433886cf0055 0xf242a581f504c2 0x1d5c3958423079e 0xa7400f860b01ca) (w 0x97427f8abc8847 0xf242a3805f06a6 0x2494170405f879e 0x132c20c84250f0e))) (q (q (w 0x97432e405f80be 0x277421e83cf124a 0x17e183825700be 0x7c09d829d0846) (w 0x1c1de842c853b 0x162c160844d071e 0x132c20c84250ba6 0xea4503855d0fb2)) (q (w 0xb86072874d07da 0x24fc2a3852d1579 0x10f41e787d90ade 0x4ec170865513ba) (w 0xc1c00f860b0e9a 0x2b8455c42e1853a 0xf241e787d90a8e 0xdd426583078446)))) (q (q (q (w 0x7c305813b05c2 0x1acc34f413b853a 0x99413f82750036 0x132c20c84250b16) (w 0x1d3439a87b113d2 0x7c3b382d90c16 0x1ee439a80e50e9e 0x974335429d8276)) (q (w 0x1064212858b04fe 0x1ec44f482570996 0x7c14e860b0e9a 0xa7609d80e50e9e) (w 0x88c38c81b70575 0xf1c00d42bb8e9e 0xaec26589dd07a2 0x1ec400f860b0f66))) (q (q (w 0x4ec39a80e50e9e 0x7c14e805f053a 0x17e072813b0e9e 0x132c305830706fd) (w 0x3943a7805f06ea 0x208200fc13b003e 0x29a405784d907be 0x10ac3ae86f707c2)) (q (w 0x1d643a88753094a 0x1d6432f857280bf 0x167c2ba89388277 0x26ac4ee861e853b) (w 0x167c09d829d0992 0x7c2b884a500be 0x17e072874f0eaa 0x1d443ac81b50e9d))))) (q (q (q (q (w 0x6ba0dac0e50277 0x6be072801f0eaa 0x6bc26684250755 0xa7602f81af803e) (w 0x1d74395889f0e8d 0x1c1c14e42bb81ca 0xa7602f801f0576 0xaee4d589dd1055)) (q (w 0x7c02f81bd0539 0x1b4447e87e8837b 0x129430d84a5113e 0x1ee444f8766853b) (w 0x77c39b429d853a 0x77e14e873f0e6a 0x1a6214ec807003d 0x214440842d9826a))) (q (q (w 0x77e0ef829d003e 0x73c0428523159d 0x6c19d41cf8152 0x2a183c1cf05c3) (w 0x197c5888247049a 0x20d44d583070152 0xd4e0de81df003e 0xada1bfc1350d51)) (q (w 0x1a7a15bc6f707e6 0x197c1bf82b7026a 0x1cd415b873e86ff 0xd4c015801b06fe) (w 0x26ac25283070cbe 0x7c0ef81bd106a 0x2c44125800a860f 0x2a40e7865f048a)))) (q (q (q (w 0x11d419d41cf906a 0x19ac0f781ed074e 0x2a4192838904fe 0xc1c1e982e10422) (w 0x77c0de88351356 0x270c15b42e1803e 0x73c283802b0036 0x1dc41d783e30ce6)) (q (w 0x156442a41cf8ed2 0xac00d82d8856f 0x73c4af83bd056e 0x26ac17087670e5a) (w 0x77c26484a5106a 0x920e7c01f037a 0x2ca20efc4010b06 0x21ec0ff830f04a2))) (q (q (w 0x7fe0de81cf052e 0xa5e121824904e1 0x7fc15bc2510035 0x9440e741ff839e) (w 0x4c6098830e85b3 0xca413f825d0c65 0xb640988155067a 0x6f40e7883503fe)) (w 0x131803e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1425561),(15,9298253509369731408066),(16,117660227911766),(18,981887535050621074),(21,1425454),(25,119311374540951),(26,8560329705972183711912),(28,9003105606939157643476),(29,1116992773347090489),(33,1121523315976626345),(34,7416311777693990502540),(35,534854177566900768565951275153),(36,70125667436420721613602950),(38,968389381894357081),(39,53332421566489),(41,3154460710),(45,247610677466957843638193053736),(47,73450877613230597279858874),(48,9664462870),(50,129207784038539),(53,981896331747737756),(57,8966086009753754329254),(60,73450914538226897512505494),(61,1425430),(63,9150449851754151936057),(66,1040455773166362759),(68,127558852821161),(70,8412544060560386654376),(72,5838856217),(75,11678122127),(76,1062978719844090060),(77,1026919682631098536),(84,8965991420966634496134),(86,282270278373146871828672757766),(88,102158511920029105136517204),(90,12550594707),(92,119861331779735),(93,133605830647955),(96,16980541613),(100,1139544311555612853),(109,8412557569709195894923),(114,1094496220117393467),(116,1040432130579177622),(126,15052993570294320398402),(127,8965680623108684783675),(128,125356406562984),(129,1139547609419391129),(130,1103507265045233832),(131,128108406931627),(132,2028481147634597923318648470061062),(141,120409073991819),(143,50031470288921),(144,4929207435025917687147930578157736),(145,9187442420744721891414),(146,8965680620359905665053),(152,5030639291295021850191834922795160),(153,12550750222),(154,3691372569),(156,7158178974896976445586),(157,1053962172055650362),(162,1121530462130856089),(164,119859250954395),(165,98410317701146),(168,307039356319764441215623823388),(169,1425434),(174,1139547611231772845),(184,100611824025647),(188,981883686357368922),(192,80273610948643),(197,873790146729820294),(198,873792345753075846),(199,7158178974346951868550),(200,124804368777350),(201,129206173671594),(203,14905419600110310195234),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,107214464712872),(215,5030639291597253305095492216504476),(216,117660630597718),(217,15772237997),(218,73450877613230597279793308),(220,7933050312382290796692),(221,837753097467387918),(222,73450397984372231272612022),(231,614091709883532988581238276278),(232,8966158069546815512711),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(236,1035927981128999046),(239,74055672550918790221095068),(240,963849490866233370),(243,1094492919233421465),(251,1116976276981891161),(252,9335174024610325127337),(253,117659824955478),(254,9298028296398651228257),(255,5030639291295021850191834922795164),(256,1135026965348057102),(262,56630755123222),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(272,284756435575738605669514952710),(273,1058467422225785007),(274,76473524077542662844252320),(276,1067478468093370536),(279,15053106169082507141186),(281,12415672380),(282,76171477315282263801692328),(307,101713214709819),(308,56630755123255),(309,139104060121269),(312,68915671611059932532801622),(313,8929061902373466005673),(314,125356406628527),(318,139104060399819),(320,1099011913835520147),(321,968376736571383955),(323,1094498968694874259),(325,837769598330101906),(326,5050884557559301908366382370136119),(327,436899747497435195),(328,1089973376486105234),(329,1116971876787609616),(331,68915893003518412955287638),(333,8670951598329846628490),(334,601709892007988350497647509660),(341,6107389999),(345,19109680895795185690677187267669344262),(347,1581209),(349,5132066197616324443839274392502429),(350,990887036314665108),(353,1121523315237912727),(361,9150422813660022513722),(365,14351864157160289263626),(372,9298276025714171052129),(379,1135026965348057115),(386,16980582593),(391,9150454355355659141272),(394,14832836705),(396,1139547609419407541),(397,1121530459982667868),(398,6752197464743073595478),(400,1134990677303287855),(401,6107389969),(410,138553297944771),(411,486447589735489583),(412,1139540463869247707),(413,136351656902721),(414,995398333932773533),(415,124806650781864),(416,68916815340722098231640220),(419,16980467881),(421,810742502202146832),(427,1134986277444886619),(431,1187886),(436,14794739153262386675778),(442,1094496219781619895),(446,1022435325195247754),(449,9298275989428407902297),(451,11677392921),(454,1425559),(455,126457260597382),(456,18943527403751223005433429638244778050),(458,9298122867041077305433),(461,9335079442972581363906),(462,7416487435122425118868),(463,128108541304966),(464,544755279586692096805764759696),(465,9298275989429750079579),(466,7158165463545855164550),(468,136903694672041),(470,1139505821601431608),(472,121510666248348),(473,9298276008122253246514),(474,91816201084998),(476,15052993577441682882626),(478,119860459298954),(480,53332421484570),(481,73450656225266368958029977),(485,129207784546474),(486,106115153797167),(488,5050921696969480116896857270435992),(489,9335110965419515945117),(491,990912328102002771),(500,68727597441077),(502,1121529912375042229),(504,1269774),(507,139103993389225),(508,5132019140479514595132232758034582),(509,12470512453668838203410),(513,117659086364758),(514,981902380739747986),(515,2028448957264014187373290934427658),(516,1089990970819895442),(520,9003105606937009897652),(521,1117012564556611674),(522,1269911),(523,1058470171877130378),(528,133605831155925),(531,1026919682631073959),(535,127008761127081),(543,1094503914618151085),(544,106115020071065),(552,134156727894211),(553,125356406628497),(558,9298276034515499057352),(560,136353804386393),(561,133603213615131),(566,981886977240703003),(567,981886983817609243),(568,69521204589670402100715667),(574,136354006221005),(575,136354006220952),(576,819754099772031030),(579,828762948898070675),(581,119857236893718),(582,7896044216647773003834),(587,1116994972370567226),(601,123314123386407213708361757),(602,1121523862846480534),(604,1121529912375025817),(605,2515266406971510306941989988876316),(606,9335079443522806939842),(607,247606446115881703097323814922),(608,139103993290957),(609,56631426211878),(616,133603213631642),(623,963849490866233359),(624,194621209362531),(627,9335174016363987919017),(628,16242229475),(629,16242262243),(632,539779337260333621221463228444),(635,133606166798551),(642,2028404386284037923462673126735878),(644,42041866005989561992155923255209418946),(652,102158438020457321854566470),(654,2454458794962264474872131665592386),(655,106115154485408),(664,102816284008615),(667,842274297670418607),(670,68915671633582329186009230),(672,139103993299117),(674,68915671629080378826129576),(680,1094492919300546707),(681,73450729886136376067539078),(682,8965991420967171367046),(683,9298276025712023183453),(689,8412584591307698462892),(692,139102986543277),(701,1049431081818857606),(703,15089828501748160110606),(713,8929174493463661822102),(714,1058470171944280203),(716,6174761019),(717,129207784661197),(718,9335115457474271305909),(722,1139544310817661106),(724,139104932823221),(725,1094498968694833299),(728,1237135),(729,138553096110173),(731,1135043461982617780),(733,15839338695),(734,73148646198845033249505318),(739,76473708711639128087265474),(749,32887555836044991548041888464164121765243586773064),(753,14351864159359312551942),(755,73450766905731361239654557),(761,2028404386283927211470834052063238),(762,14351864145614343323654),(763,13282196221657587449894),(764,116010826260627),(765,1094477526070419595),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(771,517972787932651562),(772,517964540790104090),(775,70729023424472431063023751),(777,102816082608267),(778,6912663599),(779,117659959230487),(780,6862891425685662310458),(784,842270998598467723),(785,133050571571297),(786,1053945129088696492),(787,80273610948709),(788,2028448957264014187361744988487686),(789,16980467932),(790,136903694557337),(791,122408351372412926619615298),(792,1035908187906162790),(794,1121523865061171353),(795,3187027),(797,129207784677581),(798,12507189738243388162054),(799,626472924476854024459007885506),(800,109408387129442),(801,9187519004480657604802),(802,1116972981198831736),(804,1121523315976356014),(805,614426),(809,133603750527158),(811,960671696029278924051612762146),(812,1425563),(813,1121529913046376658),(815,15705358563),(816,1139539913509388492),(817,9150404801464227528795),(819,85771571437596),(821,1026919683100868776),(822,70730204092665337591070784),(832,119856431587350),(835,139102919286957),(840,684627416971264024),(841,1121529913046393045),(850,810742502202212376),(856,50583642456123),(857,30790016974873),(858,139103993389257),(863,66524144877593),(868,1269807),(874,9335110972568355045570),(875,16712040679),(877,819735405792378934),(879,3691192337),(883,116005658124347),(885,963869287847886934),(887,981864992377716826),(889,80273610948704),(891,58830046847058),(893,1237018),(895,50031738937369),(897,56630755123282),(901,1135006073687965820),(902,1089990971155439762),(903,129207985979596),(906,9150404794861318774800),(909,68915671624575129729958038),(910,1121523865060974745),(912,1121523315305160857),(913,100067236438150),(915,48384350273551),(916,1139477232688496696),(944,1121529913381945525),(945,102266326229050),(950,8966144543353965183130),(963,133605831188693),(964,133605831123122),(968,15089828501748159987722),(969,119858848211034),(972,1053895095537590298),(998,1035926881885814886),(1000,1053941280395296874),(1006,752164366870962263),(1010,1253521),(1015,136352328237152),(1017,1117019161626460249),(1018,6107389974),(1020,1094503917638443206),(1021,8412692696941886718105),(1022,824256599686439062),(1023,1094503914618134703),(1024,1058448728514674830),(1025,56628540203050),(1027,5132051339615880605609152222871708),(1028,828762948495417479),(1029,133603213631658),(1031,6107389966),(1033,8965991420966902775942),(1034,544971292731129894),(1035,68723839295544),(1037,12550815758),(1038,3691192334),(1039,119858512216080),(1041,1044962122311065775),(1042,1121523864993988761),(1043,1139547611231568050),(1044,9334921798841869369497),(1045,136905573990601),(1046,963850593868234838),(1047,517963990832963606),(1048,16980345005),(1049,66526963793945),(1050,2072805),(1051,16980418780),(1052,9150548936445525671993),(1053,1117027414004408500),(1054,1117010367546597430),(1055,1121530462063755417),(1056,1116998272918749241),(1057,1121496924475826326),(1058,14315123807345938333762),(1059,58639802166859630468505734),(1060,1139547611231617208),(1061,12550815917),(1063,12550815883),(1064,139103590629532),(1065,9298140877039728304144),(1067,1139547611231699122),(1068,134702188167317),(1069,1121524414682021974),(1070,1040432130981970062),(1071,1134992872366907451),(1072,8389140509),(1073,842269348726947979),(1074,1121523865061089449),(1075,15503745190),(1076,783706608773414958),(1077,116560246309013),(1078,119857237196827),(1079,16309330130),(1080,1269777),(1081,16711983288),(1082,842274297670213779),(1083,1089973926376145066),(1084,134156727574675),(1086,864792844959056016),(1087,517970588104065111),(1088,102816753819802),(1090,8117409660680814149780),(1093,544998782736703544),(1094,544999333096259609),(1095,8633913992245169733770),(1097,9187451429043555442842),(1099,864776898751496248),(1100,544999333096251417),(1101,129207784136843),(1102,106113409359929),(1103,8120705079),(1104,139103993348266),(1105,16980344949),(1106,517963990832963654),(1107,1116999922856960055),(1108,139102986346675),(1110,102815948292142),(1111,1425423),(1113,16980344941),(1114,15839584457),(1115,463901551636135983),(1118,9187577545770603921478),(1119,134702725242907),(1122,1116998273120706712),(1123,136904768684201),(1124,8634112159971199967296),(1127,9298280542513307254996),(1128,1094477526070509718),(1129,1094477526070542490),(1130,1139547609419415733),(1131,4362559517),(1132,123617277192009961460531234),(1133,1121530462063894697),(1134,136905573990569),(1135,180241),(1137,139104530170037),(1138,5838684185),(1139,1094498968359362743),(1141,563016481593032760),(1142,563003285842837578),(1143,16711876777),(1144,1099011915513651410),(1145,68723839270941),(1146,106115221397657),(1147,50583642390587),(1149,8120705049),(1150,58830046847005),(1151,134702725243050),(1153,563003285842771994),(1154,385050),(1155,842273746773524627),(1156,1099011914909311159),(1158,222849156487367541195838472207),(1159,1139547611231781084),(1164,100616656699542),(1165,8412557569709867106472),(1166,6107144214),(1168,48384350666807),(1170,1121529911972421813),(1171,5838921754),(1172,69521204589670402100478086),(1173,9298280542510085734569),(1174,1121529913046130869),(1175,14831853656),(1176,68725987016733),(1178,47832514355250),(1180,136905574113496),(1183,1121529911972389045),(1184,1135041812513890484),(1185,9298276039463033012434),(1186,414381199000559645),(1187,139104933011692),(1188,102816082509963),(1189,68725987041368),(1190,129749285093446),(1191,139103993274569),(1192,14563418204),(1193,102815746990219),(1194,213009),(1195,101167352135815),(1197,2028456387322249135360833805762570),(1199,129205166907531),(1201,810743601982406702),(1202,100065222598710),(1204,544999332492271641),(1205,1171482),(1207,5838921742),(1210,563016480385097753),(1211,3691200537),(1216,3959660561),(1218,9187451394952519974969),(1219,9150548936445525672001),(1221,106115154288793),(1222,1062978719844114637),(1223,66524816048183),(1224,1139544311555875029),(1226,15089733922307694616582),(1227,68725651284021),(1228,8389140539),(1229,16980345037),(1230,110016824859400576166346795),(1232,130307362480202),(1235,120409073991837),(1237,9335079443521531822237),(1239,4612231007314788229180),(1241,129205167055002),(1244,601709892008019875145216262338),(1245,981904030141407378),(1246,5838675982),(1247,1044962122311000233),(1249,127008761372873),(1250,15089733908562725429258),(1251,1139531660124684344),(1252,68915671624570731414888598),(1254,995413179554291858),(1255,102816619602074),(1256,8929061901822569136274),(1257,1269782),(1260,1515585),(1262,9187505488733838868674),(1263,9187505488733100589209),(1266,1121529913046163637),(1270,6107144206),(1272,8006855301971831169081),(1275,8966135548799832473746),(1276,16616688737389691836617105506075492358),(1277,1040432681274695830),(1278,7158124910807975280774),(1279,4362526745),(1280,8523413684433464967302),(1281,58827831894054),(1283,837768498281513018),(1284,1139544860774793372),(1287,1035927976296177703),(1288,136904701657254),(1291,837753101695549498),(1292,9335174031210079281335),(1293,385046),(1294,56628540203022),(1295,136904701575352),(1296,136905574121641),(1298,129207784399021),(1300,98967590600800),(1301,1026926829993582734),(1302,9298276039463032750258),(1303,102264245854266),(1304,1139547061408858292),(1305,864790096045736000),(1306,824256600088977543),(1307,12886081600),(1309,1116998273120755879),(1310,1040455773099180166),(1311,1094503917571063974),(1312,129207784300717),(1314,102816082665626),(1315,102816753819818),(1316,9150287705671201398812),(1318,833266548525547670),(1320,968374537145409671),(1322,8486321992267675230262),(1323,12550774938),(1324,8670987648018593210506),(1325,1058470170803527855),(1328,134702725243019),(1329,139104932954293),(1330,977399328988913830),(1331,9003105602539030462620),(1332,58830046847002),(1333,292766415130648598),(1334,8597223195221127954626),(1335,517972787932479526),(1338,1103483076057931942),(1344,76472675432724834878128272),(1345,1044952773643403353),(1349,65288783476248604570755208),(1352,73146875099735434166681735),(1354,138548129792097),(1356,8121000024),(1359,15772459226),(1360,7121276478999942758446),(1364,4624869764775942602002249773301894),(1365,9298249001915302977622),(1366,58830449500202),(1367,9298023757610624966720),(1368,968375087236792473),(1371,130304678707373),(1373,8412584591307429724294),(1374,124806650757288),(1375,8412557571359201657000),(1377,9150404784419448447030),(1378,119853210361903),(1379,123615100178949695544115210),(1380,106115221364881),(1381,1094477526137757831),(1382,68915671629080378624761991),(1384,119859250462767),(1385,968375087236792467),(1386,1040432681274720431),(1388,66526963794007),(1392,1121521114201645228),(1394,824254950418882710),(1395,981902378725490711),(1397,229),(1398,119857236893723),(1399,119857236893710),(1403,58830046847035),(1406,837755298705260571),(1409,8486340022605814620207),(1411,4966629423),(1415,96218677321870),(1416,1139544311555645621),(1418,35738154885145),(1419,15571148995),(1420,7932973744041330139274),(1421,9335110972565871722641),(1422,120402966142999),(1423,1103488573884522677),(1425,385062),(1426,1237039),(1428,8966171564952132108460),(1432,138555110088899),(1433,1099011913835569335),(1436,123315045737123898500644930),(1438,1040432681274515591),(1439,6863017558368784269427),(1440,102816485163155),(1441,6383294111765278867592),(1443,102816284008587),(1444,7896048723000072126550),(1447,119857237680263),(1448,136905574113464),(1451,117659825201238),(1452,129207314784426),(1453,20771215915288153484462613428554760226),(1454,1121529912375124149),(1459,1117010361103949879),(1460,1117010368218447958),(1463,75264192587193745604542617),(1465,139104933011676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d400d82431051 0x73c0de81ff0262 0x9fc14b4131803e 0x7fe41a8211064a) (w 0x2d3c20080b51251 0x169419380250906 0x96c12a8340852f 0x16042a185ec84b7)) (q (w 0x264431d84cc85b3 0xc3c12d817a85c3 0xec441a829704fe 0x10ac14e81ff0036) (w 0x4c400f81bd039e 0xc9413f856283ff 0x9aa12dc8350422 0xc3c14bcb110a86))) (q (q (w 0xa76192833d06aa 0x11241d381e9006d 0x2642f48587087a 0x5dc194809705b2) (w 0xc3c1c4804102aa 0xa7413f88130cd6 0x257c41a89ab0992 0x4c40ff83d304b6)) (q (w 0x6c00f81bd039e 0x4c40ff83d304b6 0x4c60e781bd003e 0x167c504841f07a1) (w 0xd041168946839f 0x73c23b810311ba 0x4c42cf81bd10a2 0x27b435d41bd803e)))) (q (q (q (w 0x4c418281bc839f 0x20d415d41bd803e 0x4c42cf81bd0992 0x23f43ac4131803e) (w 0x268445a41bd8d72 0x91c50341ff9386 0x285c064825f0036 0xf8c33881ff0cbe)) (q (w 0xebc3a887590eba 0x1d3c0da89ab0eb2 0x7c07284a50eaa 0x17ec26840c98262) (w 0x2b541358270836b 0x15440cd41ff848e 0x1674138884f0622 0x74429281ff0036))) (q (q (w 0xa1421585c70ade 0xec426683cf06ea 0x3241ba801f10a2 0x6c46241ff8262) (w 0x6d45288acb0432 0xa140ff85551016 0x6bc064c1310192 0x2ac42c2844c835f)) (q (w 0xb3c173869701de 0xd4428485bb0132 0x1d54098801f0ab2 0x13244d580e50eba) (w 0x3943aa8747035e 0x154a0d7c0c9003e 0x9c41be88d1038a 0x88c2a5859d042a))))) (q (q (q (q (w 0x201c26683cf0792 0xdd4215885105c2 0x7fe00f8131087e 0x1e40e282970621) (w 0x202c0798acb11a2 0x7fc264870f0aaa 0x4c400f80c9035e 0xf0c16984d880f3)) (q (w 0x12943a881710056 0x4c403c87550692 0x120c22640c981ca 0x241c179865f0a1a) (w 0x77c14180f1050e 0xa1450483b1004a 0x97411241af86ea 0x7c03c81af067a))) (q (q (w 0x6be09880c9050a 0x155428f80f307f1 0x8440ff833d0bce 0xa1419281af087e) (w 0x4c400f80790192 0x236c1f68a0680f3 0x13240ae89ab13ba 0x482064c7550b3e)) (q (w 0x97c129825915c2 0x1e4064880705c2 0x19c4072801f0262 0x39402f875107c6) (w 0x7440da819080bf 0x167c59984011432 0x212405c82c88193 0x32432f843f15c2)))) (q (q (q (w 0x167c50c82851666 0x7c098807900be 0x1714067804c803f 0xd84453804d8572) (w 0x4c00b88e70db6 0x163c2c68265001a 0x1e541b383650b0e 0x13444e801880bf)) (q (w 0x17c3c184cd07c6 0x9942c7859f0f2a 0x239c2c685870db6 0x5c1b5874b066a) (w 0xd941b0836d0026 0x39400f8367001a 0x2944078818c8033 0x291c164401f859a))) (q (q (w 0x2462026c71b157e 0x114202fc04d037e 0x15941bc807986ce 0x2e641b890f0b3e) (w 0x2b2064cb030e55 0x6f43a740ad8116 0x5ac3fa8afc81cb 0x844035854c81e3)) (q (w 0x119423480fc80d7 0x486153830a81e7 0x4c61778a750ba5 0x9ca0d7c27915a5) (w 0x7744fc41bd83d6 0x8e405380570046 0xa640b7816d0476 0x29e11686d68047)))))) (q (q (q (q (q (w 0x7461a88023069d 0x6ca0b4c11702d1 0x1da20d9c56104fa 0xbb4164417182e2) (w 0x77e0a084d483bb 0x18b20ffc52d1441 0x2774463421993be 0x8961fb84e88447)) (q (w 0x15ba12dc3ef0925 0x16a4375427183de 0x440058aa884e7 0x26a13ec24704f3) (w 0x21da04dc3090602 0x148458b4297948e 0xa4e14986728533 0x1d3a01dc03b00fd))) (q (q (w 0x49203fc48b01e2 0x9242a240f1895e 0x1752092c1a90486 0x2d02019c2cb0066) (w 0x28a14ec82d1692 0x262c010402d805a 0x252c3ce40a38362 0xb6a16cc44f0577)) (q (w 0xfa41a185fd010e 0x1de4374879f069a 0x1ccc16783090f52 0x45c0b6816b03b6) (w 0x76c16c811283b7 0x10545a4803f0eca 0x76e051813f0f36 0x277a170c30311e9)))) (q (q (q (w 0xbce3d0877b0aca 0xbcc3d488390b89 0x163c2f88113089e 0x7ac08581590bde) (w 0x1eac5a4803f082a 0x76e05182e103b6 0x8b6062822d0dd5 0xbce2e682a70619)) (q (w 0xbcc11686fb0215 0x24bc2f742f3822e 0x1e745a4803d05e6 0xb643d542f3889e) (w 0x4fc3cd82f305b3 0x432179c0a303b6 0x45c0b580cf045a 0x2d2401e81db05e6))) (q (q (w 0x2764089422d8146 0x2d2401e8157005a 0xb44ec8114805b 0x1d92016cb49007a) (w 0x17c416c42f393b2 0xbcc20a810b02b2 0xf409f879b005a 0x8b43b280a31692)) (q (w 0x95422086ea805b 0x5cc016c1db005a 0x5660d081fa8147 0x1bc1e4804506f1) (w 0x31c061882d0412 0x1dec03a815b02c2 0x5cc01680210f42 0x56c038829c808b))))) (q (q (q (q (w 0x5cc01686eb018a 0x116022802102b2 0x56c03a88810dd5 0x840ac8173005a) (w 0x1bc18a8a8a80df 0x57c0ad80750dd6 0x5cc01681590f3a 0x1baa016c045007a)) (q (w 0x56401680c51686 0xb6022803d02e6 0x254408640458b62 0x57c0ad84a5013a) (w 0x114016879d02e6 0xb406281fa805b 0x26ea016c69d0146 0x4842ea4045893e))) (q (q (w 0x127c202406f8b9e 0xc9c2c68789017a 0xb5c016407584fe 0x1ccc43083510d82) (w 0x27626f8a1c805b 0x1cca051c8ff0bd9 0x84445040c3913e 0x4861358a30818f)) (q (w 0x30e06182510ec9 0x1a740acc9df0bad 0xb3c16b85650ada 0x2d5c1a885ad14c6) (w 0x1d943d087330ef6 0x56e06187a9060a 0x1a7417f89ff0ec9 0x14842e88b570602)))) (q (q (q (w 0xa9c5ab41618f52 0x2504151853083b7 0x840b081db143e 0x1484288815b0e66) (w 0x227c3b241618f52 0x586061816083b7 0x23fc2b6828d0bad 0x1dec1e58549148e)) (q (w 0x17da116cb570f42 0x23642bc864f055e 0x13741a8834f05aa 0x1e8c374879f0f4a) (w 0x954108822c84ab 0x1e9c39987650f52 0x5840ad87ab0042 0x14ea12ac2510186))) (q (q (w 0x1e9426e834f0bba 0x9ae3d181f50422 0x177429c805b0a75 0x13741a8834f05aa) (w 0x1d94135822d0f4a 0x16442cb87a904a2 0x1eac0b087a304aa 0xc4c399879f02b6)) (q (w 0x16e11887a70042 0x2d44061c0c30f51 0x13a45ab8a4711fe 0x8402d84eb0422) (w 0x84051887680b7 0x261a051c4eb0ab2 0x17b43b286eb0b5a 0x89427541618ab2))))))) (q (q (q (q (q (q (w 0x84051820b02c2 0x6c0bd40a389d6 0xa8c130832702aa 0x17b409083551462) (w 0x156405183050be2 0x28e275805b0042 0x6c34e846112d1 0x1ccc36b87a91556)) (q (w 0x48605184e900b6 0x9943d48aab0af1 0xa5c19288ff16a2 0x13a426d87a70a86) (w 0x48401080a309d6 0x55612e86ea8243 0x13ac09088770416 0x250450f41218042))) (q (q (w 0x4840ed417b96a2 0x21dc01041db8e66 0x894105887c844b 0x8402d812109d6) (w 0x28c0ed87a902f6 0x98a0edc1fb09d2 0x16c0ed81a50342 0xb43d541db8242)) (q (w 0x76c09087650146 0x48608b81e08147 0x76e13084df0471 0x19e40f0c08303a1) (w 0x484194420b805a 0x8413081db03ea 0x562090c05b0e2e 0x16b453183cf0ada)))) (q (q (q (w 0x216c28841598b52 0x8ec50e81ad0f46 0x5640fd86790106 0x1ea416782d70d3a) (w 0x1e843bd889f06a2 0x16c38b80a30e66 0x1eaa041c1210eca 0x4843b280830416)) (q (w 0x1c5c3bc86e90f3e 0x21e44e6405b80b6 0x169c19385ef0b16 0x16c12b815504fe) (w 0x167c4c340838042 0x28e041876500b6 0x1ccc44f81ff0f51 0x1bac05180830eca))) (q (q (w 0x9fc0b086248147 0x8402d80a30342 0x261a051c15b0106 0x16c0518567128e) (w 0x1012041c0830eca 0x28e20c849b017a 0x197a05ec4db0a05 0x9fc4f283250422)) (q (w 0x2f44f2412196ae 0x2f40fd809c817b 0x216c0908717036e 0x8402d87330a42) (w 0x139403a40bd8a2e 0x18940fa88030f46 0x95c375827f064a 0x16c399823116d2))))) (q (q (q (q (w 0x1d605e81ef0042 0x2f403a80c30055 0x249443c804480eb 0x1db45b487610b46) (w 0x2d5c128824d0f42 0x2d9a022c02100b6 0x9443b280450242 0x116010805b0e66)) (q (w 0x113c26c83e50c5d 0xd0c2ea879d032e 0x1ea416782d505a2 0x227c1a8834f0cf2) (w 0x1de4374879f005a 0x20c3d580750e66 0x95c59486ea805b 0x16c016876504ba))) (q (q (w 0xd2016c0450042 0x1d402d87a309ca 0x200a041c02d008a 0x22205ec32503ea) (w 0x1e8c04180c389ca 0xb6016807500b6 0x1ccc01680bd0041 0x27203ac0450e2e)) (q (w 0xb403a827f08a6 0x1e8439980450e2e 0x18a2010c02100b6 0x23dc055840d00aa) (w 0x5b400e83c1128a 0x13641cb811d02d6 0xd540f58100803b 0x22945738438805b)))) (q (q (q (w 0x1af43638022808b 0x1eea011c23b0306 0xd44011834513da 0x1d9c0e78023869e) (w 0xbac09240238046 0xcbc2f9816c80b7 0xd3c06f82d105aa 0x17f203ac16f06a2)) (q (w 0x59c16d831f065a 0xae42f186568107 0x22c282808302d6 0x1d419782d5010e) (w 0x200203ac34f06a2 0x3ac18e408383c6 0x44404f810e813b 0x2f6123866a813f))) (q (q (w 0x1a8206fc27704e9 0x1992090c79d137a 0x37c1c6412588b6 0x102206fc2c110e6) (w 0x112c28a41558836 0x174a0adca3d02b3 0xca20aac70d02aa 0x6de10a81619136)) (q (w 0x5ee165817b03ad 0x8a0e7c2f91255 0x82404783290286 0xac575866b01b6) (w 0x1c06f817b05ea 0x8e1428277039e 0x83c575824700bd 0x258a011c0df0046)))))) (q (q (q (q (q (w 0x9741288a29079a 0x23202fc25704ee 0x21a202dc05b037e 0x213c05a86f3079a) (w 0x16c02f89570592 0x16e02f82c71096 0x1efc1e685370e3d 0x2a8202dc05f00b6)) (q (w 0x69c3df83cd04a2 0x90c48d417b80b6 0x2a820d3c2f105d6 0xbc41758a29079a) (w 0x17c0bd81a71096 0x134c00c405b80b6 0x161c24a803880bf 0x9ec0ee40398f0e))) (q (q (w 0x64e103819282f7 0x52e067814b0591 0x23c269801b0241 0xac56282510056) (w 0xf34128805b0ea2 0x19ba02dc2510056 0x23c040802b048a 0x52e0a5816a8243)) (q (w 0x239a0d3c0df0595 0x73e0c6819106ca 0x10d205ac80b016a 0x21c04583db0566) (w 0xb1a0edc4b30afe 0x71417c81a7834e 0x7ee1c483a6838b 0x161a0ffc4f90451)))) (q (q (q (w 0x17c01c42078b3e 0x82e17684868073 0x86205ac1b50169 0xd1c58d41a38346) (w 0x6ae0d58278842b 0x11a05fc0bf08e1 0x10ac022404786e2 0x8661ae82b2808b)) (q (w 0x1882112c2990c85 0x25c01b42298286 0x92c0628100812f 0x432116c17302ca) (w 0x55c11cc0770ff6 0xf41928327045a 0x23c33d802b02e6 0x3b43bf816d12aa))) (q (q (w 0x11040ba802c81db 0x1f5400c85ea805b 0x4200cc4fb09f2 0x11b20abc29b153e) (w 0x6b40d3422d95da 0x16cc57780e484ab 0x4ea131c4d301cb 0x20a09dc4d315de)) (q (w 0x22a4335406580ca 0x1960328a588107 0x15ba0dbc1b714b1 0x41e1e5855b020e) (w 0x15740ab85250185 0x30e1b984d30132 0x1c1c78b250899 0x9d6269841704d7))))) (q (q (q (q (w 0x8c413a826b042d 0x9d6126802a84d7 0x30c1fe828504d6 0x55c21083710f12) (w 0x134c1b980990aba 0x12ac507823c84d7 0x35439a423d8bc2 0x3543a242798d3e)) (q (w 0x9e411e828d8d5e 0x8f60fa808f1436 0x153c11e8161082d 0x55c032802b0036) (w 0x9ac4fb80990aba 0xdc426980c3017e 0x1e244c8842106e6 0x1961fe85870b1e))) (q (q (w 0x1fc435788990e89 0x226439a40bf8f92 0x30e255869f0f72 0x58635086bf0f8d) (w 0x2fc061823d8e6e 0x1a4c1b9845c817f 0x30e1b8899100ca 0x3a4135c2470469)) (q (w 0x1a4c4c8837701de 0xc32074c0c30036 0x223c04a809f03e2 0x74369409f8a22) (w 0x1e5c38487db0ebe 0x217c30c401d8f76 0xecc336801d135e 0x43c02581730b66)))) (q (q (q (w 0x27c0e18a3b0222 0x3a44fb800f016e 0x10841b8801b010a 0x10a4349878904ca) (w 0x134c03283fd0b0e 0xe8a00ec0c31322 0xddc05f841308a6 0x163c349878904ca)) (q (w 0x264426983fd0b0e 0x1740b2409f803a 0x4ea02ec14d0292 0xc4205bc02b011e) (w 0x56c41189fb03de 0x1d7a05fc085039a 0x7da074c7bb0556 0xac26c82d30556))) (q (q (w 0x740618693017e 0xb9c40b4149813e 0x3a4255869f0e9e 0x2fc01540e982e2) (w 0x27c0a4855701d2 0x1a4c4c884d3003a 0xddc55d401d8186 0xaf404780e4813f)) (q (w 0x27c015825d046a 0x10a4349837700be 0x264426980650b0e 0x27dc05d800f0012) (w 0x761fe801d00b6 0x3c4362817502bd 0x27dc39b80bb02c2 0xc7a032c75100b6)))))))) (q (q (q (q (q (q (q (w 0x4bc03287690666 0x743e487ad0ea2 0x1a4c3c4826500be 0x134c1fe85870852) (w 0x70c135401d9322 0x214409861300cb 0x30c349836d06ee 0x27e4c88789003a)) (q (w 0x2fe10486c90651 0xe2c28a80310899 0x149405f823481cb 0x39440987230a22) (w 0x74142809f0056 0x26443c486930186 0xddc1b683fd0842 0x14540328a00803b))) (q (q (w 0x13dc00e8943088e 0x20c43354065850a 0x2fe0f789be813f 0x20c433585250111) (w 0x19603284f700be 0x2262c385c90899 0x22421e85830ba5 0x143c50082430616)) (q (w 0x3d427b80430cd6 0x1ba061c289050a 0x110c29080350486 0x194021866b0186) (w 0x2f201ac28509ee 0xd400d84f70086 0x6e4418894280cb 0x90c435817d1476)))) (q (q (q (w 0x17c06d8613048a 0x1be335801b003a 0x1bc40988311661 0xd427b805f0cd6) (w 0xd400d80bf00ca 0x1cdc09a86a0806b 0x1adc08b888480cb 0x1cd409089ed02da)) (q (w 0xa1402f84d3026a 0x2f6113813280df 0x2f605e83f102c5 0x23c05e89ed0d19) (w 0x32c02f806f0d3e 0x7243358289003a 0xac1c5851509ee 0x134c01a80850036))) (q (q (w 0x1be55b85f0806b 0x109c03785210b6d 0x111c287851503d2 0x17c01a858d0b12) (w 0x143a01ac4f7003a 0x1be2c684470a42 0x109c287856914d9 0x111c28a850f03d2)) (q (w 0x16340378a2d06ca 0x1be27b801d00be 0x7340d68b230055 0x111c200828b0a2a) (w 0x20c2042c03500de 0x112c16540bd80be 0x2fe28885150b96 0x30e221850b0ba9))))) (q (q (q (q (w 0xafc06180890a1d 0x2262c380bf058a 0x10bc0e381590595 0x2242db80bd0cd6) (w 0x161c03784f7003a 0x270c1cd4089810a 0x194c27b801d00be 0x74a05fc0350112)) (q (w 0x10c3358a11048e 0x27dc00480bf1286 0xd403780850112 0x1cda01ac01d09ee) (w 0x1d42021c7c11006 0x1eb439b86a10dfe 0x21642d580cc80df 0x2bbc237816c810b))) (q (q (w 0x73c0e285b68113 0x7ea05fc2871212 0x341bc89dd0082 0x15740ab852d003a) (w 0x134c54f81070132 0x1b6c40186308083 0x1004144858c8187 0x10c02382e8819b)) (q (w 0xde44a18389087a 0x334061800d0082 0x105c10b81f5017e 0x15740ab8035003a) (w 0x134c54f81070132 0x122020c02b0036 0x6c21e8447008e 0x7400983790a5e)))) (q (q (q (w 0x41c04c855d02ae 0x10400384d3153e 0x10c11189428087 0x10400983790a5e) (w 0x2642ae8157003a 0x9342698a9f020e 0x41c04c855d02ae 0x2992020c4d3153e)) (q (w 0x10e17c83a903c6 0x1124024c1e31231 0x239a021c0431286 0x74021407380e6) (w 0x23c0b2813a8087 0x8ac12c802b02fe 0x26602d805f048e 0x1c2c50389991465))) (q (q (w 0x6c0658098817f 0x7405f8099848e 0x10c143805b0082 0x902039c073017f) (w 0x98c03e888f040a 0x14c01540b7816e 0x202c029c1cb03ea 0x30e0d680db0316)) (q (w 0x51c5a78b4703ad 0x134427d83650186 0x2fc484828511ce 0x134c143804300e6) (w 0x91c0ea4043806a 0x1ce0cf8043006a 0x2de0398041016d 0x2fe06580b30b55)))))) (q (q (q (q (q (w 0x5fc0af80bb00b9 0x95c05b805f09a6 0x74123801b017e 0x2ee52b80b784b2) (w 0x23c01582030481 0x45c0b680c380fa 0x1ce05b80730176 0x2de1f1824d0695)) (q (w 0x1cc05b824d1451 0x92c51440bb8036 0x396125801a8197 0xf9c437866b0b19) (w 0x1c2c0bc83af11da 0x2ec06580e50fa2 0x1cc26980410036 0x1f443781aa8177))) (q (q (w 0x23b40b7802b07ce 0x1a9406a83af1436 0x12043e8870b02f2 0x185409a86a681cb) (w 0x2ec12f80e481d3 0x134c020804300e6 0x3a405b802a8083 0x10c01a804112ca)) (q (w 0xaa020c0bb00e6 0x237c50d867d0196 0x10439b86a101aa 0x10603980430176) (w 0x5e450386e713ed 0xcda021c7d1002a 0x22643ae40739166 0xac03986970e56)))) (q (q (q (w 0x101a039c24d0036 0x93400d40b787c2 0x1fa444c86a90177 0x1a7a039c0730e7e) (w 0x1cd43dc88990176 0x1ce269805f00e6 0x9340158a0f1405 0x10c03987c30ea2)) (q (w 0x167c26985710032 0x20c401a80410822 0x262021c04100be 0x232039c287003a) (w 0x4ea04cc05b0622 0x5fc04780bf1502 0x93412f80ef0056 0x10400e805f0092))) (q (q (w 0xb32065c07300b6 0x19ac0088099013a 0x6421580cb084e 0x1cc26985710082) (w 0x236c33540998086 0x26442b859f0172 0x7402f804300e6 0x134c2b880410032)) (q (w 0x10e020805f1146 0x1ce020805f0bdd 0x26600d80ef15c9 0x6402181070cc1) (w 0x10e26980410ae2 0x10405cc05f16e5 0x51c0318b0e8197 0x24c0be40638656))))) (q (q (q (q (w 0x70401f8037021a 0x214031820f0332 0x10c066801d09a6 0x160c223844906ca) (w 0xda031c01b00e6 0x70401f811712d6 0xd9403180a9064e 0x10c00d84470892)) (q (w 0x9201bc0730b06 0x334269803705c2 0xde03985830086 0x10c06684d30049) (w 0xde402383a0807f 0x11e2f8819f0aca 0x9240f181ed012d 0x664023830f02ee))) (q (q (w 0xdc05f803f109e 0x10400c801d00be 0x10c06684d30ae2 0x111c22483650196) (w 0x234200ec0730b06 0x1cc2c1801d0ffa 0x1a5200ec0430892 0x1d0a01bc6a7116e)) (q (w 0xec01b86b3111a 0xde015825d047a 0x163c2c68265049a 0x32c02188e70b0e) (w 0x7605d801d006a 0x163c126801b006d 0x16342c388e704ca 0x10c01a801d087a)))) (q (q (q (w 0x404192401d8196 0x64021801d013e 0x17c26985710082 0x91c32c83288033) (w 0x13d40808019157a 0x2bdc338401d8032 0xd61ab83e30d0a 0xde00c82431579)) (q (w 0x1caa01fc2791435 0x16c020c80f0376 0x134c02d808f007e 0x7401b801b0056) (w 0x10e4c787b8806f 0x2af4023c2470035 0x207434f40638032 0x23c56880350e6a))) (q (q (w 0x324407803e806b 0x1cc272803480e7 0x134c19f802b011e 0xd6031801d0032) (w 0xd400c82451579 0x1cdc40e86a0806b 0x23c020803e80e7 0x2160478040807f)) (q (w 0x134c01a803f0055 0x1a7a01ac063003a 0xac04783870082 0x10623583ac807f) (w 0x1d743dc86ff0e85 0x227c35640418082 0xec02086990d2a 0xd400c8abd16e6))))))) (q (q (q (q (q (q (w 0x17c00e803700c6 0x134c031806f09a6 0x96454a4035803a 0x26643e440419332) (w 0x91c01540418082 0x19c2020c04102e2 0x1043a883e304b2 0x7401b8035017a)) (q (w 0x1d1a00ec019157a 0xd63b386730646 0x7da01bc24d0039 0x2c940244041901e) (w 0x18e00e80370056 0x113c3f986410899 0x33c13c828d1296 0xde403283fd1436))) (q (q (w 0x134c28b852d0a5e 0x139427a84db06ce 0xd1c01b801b0056 0x9c4031855b0032) (w 0xba4032406f803a 0x1944ee85d480cb 0x18c03781eb04be 0x134c1a382710ab6)) (q (w 0x6400e84f506ce 0xde01b801b0056 0x19639a82ab0e55 0x1be00e824d115d) (w 0x110c50f82e900e5 0x7ac0f1825f0a26 0x17ba039c52509a6 0x6c039881b0b02)))) (q (q (q (w 0x197c126805f00c6 0x1bc00e80370032 0x6401f80648033 0x74126802b0036) (w 0x57a00cc4d300c6 0xac152808f02d2 0x760bb824f06aa 0x1b1400e889f0ed1)) (q (w 0x1a8406a811f00c2 0xde1298060803b 0x205c0b684630ea1 0x59401e8238807f) (w 0x6c0d4805f0152 0xf60b98019018a 0x1e0c01e88170ea1 0x6c01b80cf0ed2))) (q (q (w 0x17c00c8737003a 0x1f2426987ad112e 0x19f4040803e806f 0x643b48841006e) (w 0x1d4201bc7c90f8e 0x29a407887c30ffe 0x11042d986c510da 0x1cdc00e801b006e)) (q (w 0x1f243e3801900be 0x7a00ec4d30f5a 0x6d42aa802b0396 0xfc3a8808f1016) (w 0x9ec3c18897102e 0xb9c00c805b0ed2 0x16c0f387690d42 0x1f1c00c87c9003a))))) (q (q (q (q (w 0x7600c805f11c6 0xae40b7812d0159 0x7e06a86ff02d6 0xb3c18087370d42) (w 0x162c21e85d307da 0x168c3c082950ae2 0x134c3d6801d0032 0x20fc37f86a0806f)) (q (w 0x9ec14f87510e6e 0x742d1803704fe 0x7600c84d30f5a 0x1fc201bc5ef0fe1) (w 0x1b4a01fc5a30b4e 0xf8c48e868b02ee 0x11dc357835501aa 0x2d7417f87bb0e8a))) (q (q (w 0x7400c84d30172 0x15c416e801e80c7 0x7e3cb87bb052a 0x6c1f1824f0d15) (w 0x17bc3a2801f0d5e 0x17c2698063006e 0x25a200fc01d0032 0xd540fe86af0706)) (q (w 0xa9c2d3803f0e8a 0x6400f858f0b46 0x1764174401f803a 0xadc2d1803784c2) (w 0x6400f801d09a6 0x16cc0bb8680807f 0x252c26c82790e9e 0x113c21e892506aa)))) (q (q (q (w 0x134c01b8b5d05fe 0x7c2ec801d0032 0xf8c564867a806f 0x134c00c82fd003a) (w 0x19613f8a6680c7 0x2240b383d91205 0x19400e806300fe 0x7c26980190882)) (q (w 0x9200fc03f006e 0x9fc2c580378802 0x42c2228114807f 0x10f4224811280c7) (w 0x18c15482a10b16 0x235c33840638032 0x1961f186670ce6 0xfc037c01f003a))) (q (q (w 0xfe3f2801909a6 0x2408784750095 0x298447f80251632 0xaa415181a109a6) (w 0x168c2d38b3100ca 0x7400c8063007e 0xfe00f87e502fa 0xa7c2c5803700dd)) (q (w 0x134c3f2803f054e 0x100414040378032 0x11ac34c403f8032 0xe0c52488f30cc6) (w 0x74209803b09b2 0x134c2d98037003e 0xee00c805f11c6 0x162c21e82330ba5)))))) (q (q (q (q (q (w 0x18e01d80190b46 0x74031829f0635 0x2e42d980190b46 0x1d7a031c4d30076) (w 0x19642f86b9068a 0x18c032827f0049 0x168c01f80b909a6 0x1aea01dc0190076)) (q (w 0x1cb43b38699023e 0x7c26980370076 0x9e416b82b4806f 0xee39a87670d3e) (w 0xec199883f0085 0x1cd43b387bb0e9e 0x3fc395403b89a6 0x18e40a803f8e8a))) (q (q (w 0x1ddc3a384ab0b31 0x1fc407f875c80cb 0x1aba031c06500c6 0x252c3a282f712ee) (w 0x18c41f85d3089e 0x7c00e84d30076 0xa8c132805f11c6 0xee00c829f04fe)) (q (w 0x18e44f89990eb9 0xa7c4a5844f0ba6 0x238c13f80650546 0x7400f805f0032) (w 0x1f6c03a875e80df 0xec0c1806f0f2e 0x64471827f00ca 0xfc00f801d00be)))) (q (q (q (w 0x64471827f00ca 0xee00e801f00be 0x1a7a01fc0430e69 0xccc01f883f162a) (w 0x1cd43b387bb0e9e 0x238c00f84d30076 0xa7c13f82a300be 0x1740af403b8032)) (q (w 0x240c07682788087 0x1eea02ec16d07b2 0x5ac1ec805d0922 0x23ec357405d82da) (w 0xf413c84ab00cb 0x5ac067895510a6 0x2cc40ce805d0aae 0xc9c08b8137109e))) (q (q (w 0xdc47181a90076 0x134c00e805f0032 0xf45578766807b 0x7400f81a900ba) (w 0x2cc40ce811709a6 0x4dc427805f11c6 0xdc01d8019064e 0x9e43258492806f)) (q (w 0x10f42e9830102d6 0xdc2d1892507ce 0x6401d8327022e 0x21c05b403789a6) (w 0x1f6c17b820102d6 0x12a43a287970e12 0x238c01b84ab094e 0x134c00e805f0032))))) (q (q (q (q (w 0x168c41f869e807b 0x205c01f8b15059e 0x1d9c3dd874f0666 0x7c02f88e30e6a) (w 0xfe01b84d30032 0x162c1f386b10ec5 0x1cac031875e80bb 0x18e2d185990e8e)) (q (w 0x17400d80850055 0xec01f803d00c6 0x7400f805f11c6 0x155200fc0370032) (w 0x6940d0804d00a6 0xb340d683650352 0x6400f827b0892 0xee02084d8806f))) (q (q (w 0x125c01d808f06bd 0x6421e83ed03ce 0x19201dc01d003e 0xd3426b85c50bbe) (w 0xb3c0f3803b0aae 0x112416482a70bde 0x10f41f6805f04f6 0x134c00e801f0032)) (q (w 0x1dd44ba86988077 0x134c01d87670eee 0xfb402d81e7003a 0xb2415385ef087a) (w 0x6400f827b0892 0x5fc01b803b80be 0x16c26980370086 0xb24152840103ce)))) (q (q (q (w 0x6400f827b0892 0xec174403780be 0xa9c2f78037004a 0x112420083ed0592) (w 0x7402f84d3087a 0x7c00c81e704f6 0x1c44e98162804b 0x33c1be82e900fe)) (q (w 0x2cc42a882c90272 0x163415382a90b4e 0x79c012858b127e 0x6400e801f04f6) (w 0x153200cc4d300be 0xe9200ec54703fe 0x7e176820b1012 0x18d2012c0e30e79))) (q (q (w 0x16c010403793be 0x364353403b8362 0xf638184370e7a 0x9201fc5170769) (w 0x10621b84350702 0x11ba026c22f09b1 0xb3c0a5405395da 0x38c4aa866e80bb)) (q (w 0xb5c3b3405f82d6 0x71c0d340638d3e 0x17602e834c80cb 0x1cfa037cae51391) (w 0x2634330407194aa 0x7cc2bd40738ab2 0x20e41b808280ff 0x3ac042c0091521))))))))) (q (q (q (q (q (q (q (q (w 0x109c55e8a108113 0x62455686fc8127 0x188c3e24097830a 0x16c40e8740813f) (w 0x1c94047801b0d56 0x1aac47d87728153 0x134c04887a6815b 0x1aaa048c6ab0e4a)) (q (w 0x2de054877313fe 0x2e605489d90ee5 0x87c3ad8255046d 0x2a43b98725065e) (w 0x136425383b88177 0xd3a05ec3df01e6 0x2ee05487730176 0x1c0430182df06a1))) (q (q (w 0x2ec3c787d3017a 0x2b43f687b70172 0x1aac04880b70e82 0xd42048c0a90ee6) (w 0x1aac04880ad85c6 0x2463e280a90ee6 0x4a40b580ab0925 0x24600d80908153)) (q (w 0x23fa055c30116dd 0x94c04f40b78422 0x1c9c0b740918122 0x271a05cc0d7013f) (w 0x16c51b40bb894a 0x16c1298710817f 0x261440b40bf817e 0x7fc19440c98666)))) (q (q (q (w 0x13942cd89b88197 0x39651f8090819b 0x3a625384a91089 0x1a22076c0810cdd) (w 0x13ec08240818102 0x3d62c6809081e3 0x24200cc0190121 0x277446a40ff904e)) (q (w 0x3060608abc820b 0x41e12582450355 0x242085c5710521 0x168c048410d84f6) (w 0x4562c580908227 0x13aa08fc4e50121 0x15c420441218ae2 0x4de2cf80908267))) (q (q (w 0x24209cc3ff0121 0x1684048413b850a 0x5262b884e8828f 0x233a0a5c5711075) (w 0x239c048414d8ae2 0x56e3fc809082b3 0x2420afc7890121 0x15c44e8416187da)) (q (w 0x5964f2809082c7 0x2420b4cacb0121 0x27dc0484175924a 0x5f631f809082f3) (w 0x2420bfcb730121 0x24b404841859092 0x67647880908333 0x164a0cfc5710b79))))) (q (q (q (q (w 0x1d8404841a98ae2 0x6d646980908363 0xa5a0dcc5710379 0x81c04841bb8ae2) (w 0x1e603c8090837b 0x2420e0cb5d0121 0xe404841c389a2 0x5562b881548073)) (q (w 0x2420e4c1cf0121 0x196c04840b5816a 0x5760ae8090839f 0x2120e9c8e30121) (w 0x15c404440858ae2 0x33606680908113 0x2420eac4b90121 0x1c54339409182f6))) (q (q (w 0x1cd425684d882f7 0x1adc39b844f09a6 0x1ce41f081da83c7 0x8425b872f0db2) (w 0x254422786b703c6 0x15412d41db8e6e 0x3a42fa812d02da 0x37407084d90726)) (q (w 0x271a022c045105e 0x1562278355059e 0x442076c0ed02dd 0x794240407f80fe) (w 0x6c450880a7143e 0xde435a87448363 0xf141c8840b0962 0x1cbc39c8ad907c2)))) (q (q (q (w 0x84242873b0e62 0x20f408f859b0032 0x47c06681b10e86 0x33600c873b0e62) (w 0x20f41f083df0721 0x84242872f0e72 0x136c45e41b18032 0x6c423c81cf028e)) (q (w 0x6430b840b0272 0x156c26d894c828f 0x103c38141cf8b36 0x1d0c41e81b115b2) (w 0x1cb20d8c0190042 0x277c01b85d504ce 0x6c429587310e76 0x1d140a381cf06f2))) (q (q (w 0x1cf430b873b0e62 0xde3958019019a 0x5f409b894f1055 0x1cf401b81b10ab2) (w 0x1cdc39d8731019a 0x245208a00806f 0x57c0ce817901e2 0x166c29183790272)) (q (w 0x47c072815b03d2 0xdc1bd83810e7a 0x64010873b0e62 0x17041cc851c8013) (w 0x13641e284b1006f 0x13f432487431586 0x1cdc227872f0e72 0x2b45ad40cd8242)))))) (q (q (q (q (q (w 0x1ce4130872d069e 0xf84337872f0db2 0x1cdc22784d907c6 0x1cc439d89df0d2a) (w 0x21fc1f584ba81cb 0x1cbc39c873d007a 0xf8436a8121044a 0x1cdc0ed814f089e)) (q (w 0x277401089df078a 0x3943a2873b0e62 0xf6227873709b2 0x1ce42588ac3006d) (w 0xf1439b844f0e5e 0x5dc4b240378e86 0x136425281db00aa 0x252c3a2803d0e86))) (q (q (w 0x15622787350e6e 0x11401087fb0675 0x1cd401e80550e5a 0x1cbc36c8739089e) (w 0x134c39b873b0e62 0x156129866e808b 0x1cdc00d80e587c6 0xf601e804508fe)) (q (w 0xf40ed84c91335 0x137401b40458e8a 0xe641b486390162 0xefc39c87430b82) (w 0x2b0c26c84b10e5e 0x10ac22787371296 0x1cfa01bc03d08fa 0x2c426d80370b36)))) (q (q (q (w 0x17041cc83690c72 0x252c26c87350962 0x1d0c23e8ac30856 0x1cdc3978739089e) (w 0xde022803d077e 0x136c2cd80cd00e1 0x1cdc4a58735007a 0x1cf2058c44f008a)) (q (w 0x16e439f80cd0bb6 0x18bc32680b1006e 0x252c1f083690c72 0x113c26c84b10e72) (w 0xf41df80450e6e 0x156c1ea40378e5e 0x19bc03b8037076e 0x136439a84a507c6))) (q (q (w 0x1cdc0ed844f1296 0x1cda01bc045007a 0x6aa01bc03701ca 0x94c54a403d83de) (w 0x28f41098120808b 0x2fa03bc86713fa 0x49433e40b182e2 0x24e41538092817f)) (q (w 0x3361268247143e 0xde208fc4a5051d 0x2bac25e412195d6 0x565758014824b) (w 0x2a008caeb0021 0x2bac36a400b95d6 0x51e57589de8273 0x2afa0adcaeb0cd5))))) (q (q (q (q (w 0x2bac566415f95d6 0x5e6575817c82ef 0x8520becaeb1391 0x2bac046419d95d6) (w 0x6c6575853c811b 0x114a06dcaeb01b5 0x2bac13e41cf95d6 0x26e575809a83b7)) (q (w 0x4020d5caeb0355 0x2bac213410195d6 0xb6575802c83c7 0x24a037caeb00dd) (w 0x2bac055409395d6 0x41e57581068157 0x4120f3caeb1455 0x2bac01e410595d6))) (q (q (w 0x33657580cc807b 0x1034057863d07f5 0x22c1c0820d0876 0x1460b7816b00a2) (w 0x6941778177034d 0x5de1588350815f 0x2c5447283171269 0x94c33a41ed85ae)) (q (w 0x1c4a0f8c78107c6 0xd6c1ac81f1160e 0x15341268abc83e3 0x4b40b641938326) (w 0x34456341f3810e 0x4a44e241f583e2 0x7cc0fa816b02de 0x1b843b58699017a)))) (q (q (q (w 0x1a820fdc1f10ed2 0x71400541fd92ee 0x7fe00c84d4838b 0x185a090c5af0241) (w 0x144a100c0cf0596 0x14a417c81c70066 0x5dc39c81d08067 0x286c047823b0306)) (q (w 0x2b4301417783e2 0x1ce039862a815b 0x1be2057c0af0389 0x60e0c181890986) (w 0x1f43e6803d0e39 0x754071896f00a2 0x12020e2c1f10306 0x6c01081c50c5a))) (q (q (w 0x113c02381d50032 0x2fe1f180be838b 0x1d4436289810cf9 0x19cc198805c8407) (w 0x474493866f00b6 0xec33383e30ce2 0xd2a101c20309a6 0x18b40818205848e)) (q (w 0x97c2d48092840f 0xb6c0744209814e 0x7c426c83e103e6 0xf84206884481d3) (w 0x7cc16d84d70dee 0x6dc3ef80e907be 0x6c3d981490f82 0x9401084d30032))))))) (q (q (q (q (q (q (w 0x7c43e586f90e7a 0x21940f481a681d3 0x7c44ad41b785f2 0x23d401681ba83d3) (w 0x63a00cc05b0032 0x42439340238046 0x5ac0b7812b0116 0x2674556402d83e2)) (q (w 0x7c42ff4109875e 0x8460f886008377 0x12ea10ac1f10f21 0x7c41b4421783e2) (w 0x88e0f88844843f 0x17d207ec1f101f9 0x7c44ca422583e2 0x8ae0f8862e844f))) (q (q (w 0x2432117c1f11671 0x7c40e8423383e2 0x3ce0f880f283a3 0x13203ac1f100e9) (w 0x7c40f0404d83e2 0x2f60f880bc83c3 0x2d6a002c1f10009 0x7c4028423583e2)) (q (w 0x5fe497817e80a3 0x8b20b8c05b02e1 0x16c058414f829e 0x7c6093802c8163) (w 0x1eac015801b0641 0x1163e484d3008a 0xb3c02d83510eed 0x5a405a82c8845b)))) (q (q (q (w 0x27a05ac22d0276 0x2af400e4169889e 0x2f409681f4845b 0x134c3778a1b120a) (w 0x6c34889bd105a 0xac31381810de6 0x19da096c02b011e 0x1bcc09683e304a6)) (q (w 0xe041ee412d831a 0x16a426481048303 0x6364e780da820b 0x1ce411bc2110179) (w 0x4d406980d10db2 0x842068c1f31436 0x5bc0b5808b0252 0x1b6439c80bd03ea))) (q (q (w 0x19a411b423983e6 0x4a412782378cfe 0xb5c0b5808b03f6 0x8e406a86df103a) (w 0x3e40f980d10056 0xac127867a8477 0x1cd450d88df00c6 0x18e07c823b04f2)) (q (w 0xd4411b824f03f5 0x207415c808b04de 0x8e401580d50dbe 0x34607c81f301a2) (w 0x19ec1a8824f0ecd 0x9e450d88df0056 0x18e07c806301a2 0x34602d83510ecd))))) (q (q (q (q (w 0x1bb4119832f069d 0x25240a7423389a6 0x2340d7818b0466 0x1dfc0dd8197043a) (w 0x92c08b86ed0f5e 0xb7c16788df0cf6 0x21c04580d105c6 0x16c3b3816b02de)) (q (w 0x18c50d802b0396 0x1d3a0cbc4d303fe 0x49c0c586c3031a 0x72c0cb80a50232) (w 0x92c0b581170efe 0x286c01588df0cf6 0x29626981ff00c6 0x46659f84450261))) (q (q (w 0x1ee405281a70596 0x1d9c06882cf05ce 0x134c0ff806300b6 0x34652682ca814b) (w 0xf8444583df09e1 0x1d3c0a783331066 0x22041a687b903ee 0x1d9c07c82cf05de)) (q (w 0x85a0c5c11700b6 0xf84475888b07be 0x1ee40fb82e71066 0x1eea0c6c7af01f2) (w 0x174c082844f009a 0x14c0a78227031a 0xb2413b80f10e9e 0x1dfc0d081a50316)))) (q (q (q (w 0x16c3b386ed0f5e 0x33c26981ff00c6 0xd42026c0a501a6 0x1e4c33d405381f6) (w 0x136269804d07c6 0x2554482835f0cf5 0x892026c4d3009a 0x5bc0b5808b0252)) (q (w 0x55a052c1f303ea 0xf8c177823704b2 0x15e42c788dd0ba6 0x40018705012e) (w 0x88c05281870312 0x113c0f983df017a 0x6234846508d6 0x5bc3fa808b0009))) (q (q (w 0x15dc1fa805303e6 0x13b40ca86f50af2 0x6156800109e6 0x1f2c0b683db0a01) (w 0x15dc3eb82090912 0x13b454c87db0cfe 0xe25284f309de 0x29404b862b0e11)) (q (w 0xf8400180bd0446 0x13641f184a5094e 0xf7c0fd80011296 0x7fc031805b009a) (w 0x192000c0f909a6 0x24a001c1f905f2 0x29c16184b50092 0x22c11040058a42)))))) (q (q (q (q (q (w 0x94c344404982da 0x27ec0d38118809b 0x14e26981ff039a 0x16002801b05f6) (w 0x1a5c12c89cf0d49 0x23bc02480c9022e 0xf8c1f0844f0cca 0x16c34c84ab1296)) (q (w 0xf72031c68f0d46 0x1944112808b070a 0xebc26e81090152 0x7cc34780730d52) (w 0x139a032c6af0d3e 0x18c0324073836e 0x52434f86a707be 0x11342fc815480c7))) (q (q (w 0x20244128477073e 0x18c00d80ef05f6 0x426981ff000a 0x444050804a800b) (w 0x4cc1b8841d021e 0x42a025c8090bf2 0x21ac15083a501b6 0xe3c1b8839d0166)) (q (w 0x2024025844d06c2 0x6c26981ff1562 0xd2025c09901de 0x78c01ac24506a2) (w 0x19602d816300c7 0x194049c84702f9 0x1961b082ed059e 0x241c1a881ad033d)))) (q (q (q (w 0x16c01a837b00b6 0x3c00a83bd003a 0x6c1c7836f00ca 0x7617682cf0292) (w 0x2140e5802f0361 0x76176801b003a 0x28941a888c90af9 0x2944042800b04ca)) (q (w 0x264077801b00b6 0xbe26981ff0292 0xbc04980630351 0x74226836507ce) (w 0x7fc02582cf05da 0x3bc00d805b09a6 0xd44058401d8132 0x3bc017c9fb059e))) (q (q (w 0x56a00ec01d0036 0x9144294035848e 0x12e252801b0bde 0x1bc00a81e302c5) (w 0x5600d814b0096 0x16cc42981730085 0x77413b82a11152 0xf8c25280150416)) (q (w 0x26400e844f09b2 0x1426981ff01de 0xf8c1298664800b 0x74200ac001000a) (w 0x1a3c00a802b011e 0x16c00286990d46 0x5dc01540058002 0x1994130869904a6))))) (q (q (q (q (w 0x5cc2d9401587c6 0xf41548103021e 0x6c2698825107e 0x5402a801a803b) (w 0xf61f18001000a 0x6c12982510525 0xf8c0008005002a 0x22fc338403d807a)) (q (w 0xc040648049107e 0xd2c33988530d16 0x94433f8669040e 0xf8400d824704a6) (w 0xf423b862d07c6 0x7fc0008005002a 0x6c1f1881f09a6 0x134c0008005002a))) (q (q (w 0x94c191867c8003 0x426987ad0ea2 0x1eb43a8812f02a6 0x1f1a002c4d30002) (w 0x7440b8401591f6 0x23c35081350e6e 0x1ef4378802b0036 0x181c3e1403d8002)) (q (w 0xd3c4a984bf00d6 0x1f040e5823f0de6 0xa0c02981a70292 0x7fc16782e305be) (w 0x8c400283130f7a 0x7cc02d8769007a 0xd4426980010f5a 0x54000805b0ed2)))) (q (q (q (w 0x10e000805b0ed2 0x91452b88710cf9 0x10c35080ef00de 0x10e01e80050002) (w 0x7441f80b70f31 0xd443e382cf13e2 0x9140838769113e 0x1f4067867d049e)) (q (w 0x1eb40b6816b12aa 0x10c39b803d000a 0x40200ec4d30002 0xc9c41f81ef0546) (w 0x1f1c16788250652 0x643b4889f06a2 0x1400e811710da 0x134c00080430e6e))) (q (q (w 0x93c4ff8768800b 0x1435080d500c2 0x401e80430e6e 0xa9c14f81148003) (w 0x9040f58100800b 0x7604582268033 0xf602b80590a7d 0x10e2e785af0299)) (q (w 0x1da439b8a6b0ea1 0x1a7412c80be8093 0x9d2025c6a10002 0x79400c40539436) (w 0x7bc015807d1506 0x660008a1b02de 0x1a94039861700a5 0x118422785ad0096)))))))) (q (q (q (q (q (q (w 0x12e3508001072a 0x434e83ef0d61 0x220406585ec80a7 0x182408b8053091a) (w 0x23742e986a1072a 0x1a7c22784610096 0x492029c0010d3a 0x173c34d80530a56)) (q (w 0xe5402585ef094a 0x113c00084610d42 0x12c08f85ee80a7 0x1a7434b86a1072a) (w 0x28c0ba40558002 0xe400080c11102 0x15c02a869e80af 0x174c46e85ef00a6))) (q (q (w 0x1a841ca804b089e 0x197a02ac00108c2 0x14293815b02ba 0x15424a812501fe) (w 0x23742f780530072 0xe5402585cf0ba6 0x1a6c0008461089e 0x426a40058d42)) (q (w 0x12e44088928073 0x8bc095801d0429 0x1a6419980c900ba 0x1a7434786a300b6) (w 0x7c4493401d8002 0x1a8c00e86950c2e 0x76000869d0d1e 0x14e1778b1f0ba5)))) (q (q (q (w 0x1a941f182590cc9 0x7424680530752 0x1a8434e8457000a 0x113c00084610d36) (w 0x12c00c86a480ab 0x286c08b802b148a 0x15434a8617124e 0x1184227801d091a)) (q (w 0x434e86a108ae 0x22042e94005800a 0x760ba8113093e 0x1dec01d80530041) (w 0x1a1c1ca40558002 0x6dc01c80550dd6 0x1422d80210076 0x15e227800108c2))) (q (q (w 0xc9c0a081430335 0x2b407940238046 0x1e7c374899707be 0x116c010805b0eca) (w 0x1bac02b84d7043a 0x8401d8055036e 0x4230844f08b6 0xc640834055800a)) (q (w 0xf14064405780fa 0x84407e8057008a 0x49c045802b00c2 0x5ac0b78a1b0256) (w 0x1bc4230844f0ea2 0x1da422a845f0f7a 0x1e7400280d700b6 0x1a1c51440578002))))) (q (q (q (q (w 0x1e0c01c805700a6 0x154227800108c2 0x5bc0e580c280bb 0x17450d80230056) (w 0x35c02b80531452 0x14230844f0072 0x402a879d0f06 0x1b1444e87688047)) (q (w 0x47403a82b900c2 0x1bc43a881fd04da 0x43ce80d90f7a 0x235424c888080a7) (w 0x12c514405d8b52 0x7f40158117148a 0x1cdc06c80531436 0x14230844f0046))) (q (q (w 0x8e00080550f3a 0x8c0d080d70031 0x1400080550f3a 0x15c029c1ff0047) (w 0x7040f3405780aa 0x1f401581ed0ed2 0x1e7406b816f1436 0x1cda031c7510002)) (q (w 0x1184227806300ae 0x402a80050046 0x286c08b88ac80af 0x35c514806382d6) (w 0x7402a879d000a 0x1184029802300ae 0x7400c844f0002 0x113c02980d700ae)))) (q (q (q (w 0x1e74011800508c2 0x12a002c00100aa 0x2ec3d54019822e 0x1d944a584d905ce) (w 0x43d4879d0f36 0x8e30b809e803b 0x7602d80050039 0x13c3dc88fb0ecd)) (q (w 0x1f8a00ec01d00b6 0xf8c026404f80a2 0x1ea406b807b00a7 0x177c1a640558002) (w 0xb9c02bc4d90b8a 0x194394804480cb 0x154058800505ce 0x543b4401d803a))) (q (q (w 0x27a00ac05b003a 0x185c010801d800a 0x1a7200ac0150002 0x15600a8001003a) (w 0x199425282590105 0x71c01581e109b2 0x1434786a313f6 0xce2015c2c9002a)) (q (w 0x33c100802b0292 0x435085590c2e 0xb3c394402b802a 0x1a8435680050056) (w 0x15400a86990072 0xf8c0ce86648057 0x1a8416782c9021a 0x15430b80cf002a)))))) (q (q (q (q (w 0x1a62015c02b0002 0xae015801506a2 0x13641f08235069d 0x14475805585ca) (w 0x1a84356868f0d46 0x1a8c002805480cb 0x11435086ad0d1e 0xac0228057002a)) (q (w 0x1ab400280390d42 0x8a015c0150d32 0x54000869d00b6 0xae0158055800a) (w 0xb2433288a9039d 0x185c16783e3094a 0x27c39484d9019e 0x434e86ad000a))) (q (q (w 0x1aba02bc0150d42 0x5434c805700ca 0x138401e816c80b7 0x3741c083db03d2) (w 0x191c31c809f0a32 0xf84258822b043e 0x144a584d907be 0x434e868f0d46)) (q (w 0x15c357805b0d52 0x54350802b002a 0x24c4360401580aa 0x18c25282728057) (w 0x54002800309b2 0x43ce803b0042 0x4e40db81d68007 0x29ba01ec4c1018e)))) (q (q (q (w 0xf43d2816f07b6 0x48c05781a7035a 0xec01080150d0e 0x43d180390ef6) (w 0x57a001c0030292 0x1a1c09182c90806 0x1e7401d8021002a 0xc00080cf0072)) (q (w 0x1eac00282ba8007 0x273c080403d8002 0x1b0412f813f134e 0x1e741f189310cf2) (w 0xc3d5803d0f36 0x1400080210076 0x70a001c0050172 0x4ec00a80ff093e))) (w 0xf600080210076 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,215),(1,10201489433),(2,1245273),(4,71032472414033342697488407),(5,98967590600839),(8,98967590600843),(10,2031768),(12,1121515067021893659),(13,1425561),(14,10201260054),(15,7158160958848662446218),(16,14362787926),(17,963870386016682071),(18,1035927976699158551),(21,7895909093815544905814),(22,30226724550561634476802066),(23,127005875363990),(25,1121523315171057833),(26,98968060420264),(27,119309226369078),(28,218),(29,14362820694),(30,1139531112449458262),(31,128104312660038),(32,1035927975759634514),(33,9298280537014675087475),(34,16913227900),(35,1417369),(36,7084387493897159770134),(37,1121515067021893786),(38,136351186878480),(39,614087777147908495059185844246),(40,4206321569051258929174),(41,136351186878561),(46,9335174018015268659381),(47,100065222516762),(48,9664462870),(55,6899906538517992513686),(56,8634112154473641828406),(58,450395700824825890),(59,4685766509677164152980518955171955),(60,16376160370),(63,576945347090337350419834077318),(64,136349106503695),(68,6863013050369298194547),(70,828762948831117480),(72,824258247879999602),(77,1121498023584948377),(78,824242854582894678),(79,5906292758),(83,16711999661),(85,9187523495984113295513),(88,1499200),(90,1135009922716500082),(102,136904701575343),(104,100617462005910),(111,1121499123834839191),(114,100067302973494),(116,8486344547102538645527),(118,100065222246422),(122,124258908258418),(134,100617462112370),(137,136905640812658),(141,120409073991819),(144,9187582042779671871669),(150,94018043199622),(152,1121515066753458342),(155,139104933027954),(157,102816619585650),(162,1121530462130856089),(163,1121515617918664857),(164,15436898419),(168,307039356319764441215623823388),(172,1017928977057505394),(173,98968060395688),(175,842273747646120104),(176,1121515066753458290),(178,1121520564580032626),(180,14563336214),(188,76473745632143924662911090),(189,9150449851753615007760),(191,1139547602573598808),(192,56630687907854),(193,15435751459),(194,1139547609419415666),(199,7158178974346951868550),(200,124804368777350),(201,1058456975187501226),(204,1121520564311597170),(209,1121508470421790873),(211,1121499123901980838),(213,810744151738220686),(217,139103993290925),(218,842273747041992818),(220,837770147750289523),(222,1139547610090717298),(225,102816619380850),(226,75264118593023824991305817),(228,56524034345510701504708722),(233,139102986346610),(234,1121515066619011186),(236,1035927981128999046),(237,873797295501803662),(239,117660294799507),(241,98967590600871),(255,1785970),(257,120409006768272),(258,810744151469588496),(262,56630755123222),(268,2332724718724998253256490438705158),(269,1053944578930204810),(273,1747451636638908488),(276,986391134678147211),(278,1058456975187476648),(308,56630755123255),(347,1581209),(419,16980467881),(466,7158165463545855164550),(491,990912328102002771),(576,819754099772031030),(602,1121523862846480534),(652,102158438020457321854566470),(672,139103993299117),(714,1058470171944280203),(717,129207784661197),(775,70729023424472431063023751),(777,102816082608267),(779,117659959230487),(790,136903694557337),(795,3187027),(802,1116972981198831736),(815,15705358563),(850,810742502202212376),(897,56630755123282),(912,1121523315305160857),(998,1035926881885814886),(1006,752164366870962263),(1010,1253521),(1015,136352328237152),(1028,828762948495417479),(1035,68723839295544),(1054,1117010367546597430),(1056,1116998272918749241),(1057,1121496924475826326),(1070,1040432130981970062),(1073,842269348726947979),(1082,842274297670213779),(1095,8633913992245169733770),(1131,4362559517),(1151,134702725243050),(1168,48384350666807),(1171,5838921754),(1202,100065222598710),(1207,5838921742),(1241,129205167055002),(1277,1040432681274695830),(1278,7158124910807975280774),(1283,837768498281513018),(1300,98967590600800),(1303,102264245854266),(1306,824256600088977543),(1310,1040455773099180166),(1312,129207784300717),(1314,102816082665626),(1325,1058470170803527855),(1335,517972787932479526),(1356,8121000024),(1374,124806650757288),(1394,824254950418882710),(1422,120402966142999),(1438,1040432681274515591),(1448,136905574113464),(1452,129207314784426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2d4193813f0055 0x1401c879d007a 0x4010803b0276 0x35c00e40038006) (w 0x6fc04640038006 0xfc25a401d834e 0x54002817e8057 0x146431b8222807b)) (q (w 0x13641e284b107c2 0x15e05386a480ab 0x406784b50c2d 0x14290809f002a) (w 0xc000869d002a 0x54019805680b7 0x1401180010006 0x16c00180010d3a))) (q (q (w 0x5b402c8180802b 0xf843818219010e 0x83426c80e1078a 0x1400a86a70047) (w 0x434e868f0d46 0x7fc019c0030d42 0xf402a86ae80af 0xcc35086a3000a)) (q (w 0x543538381090a 0xc02b80010d3a 0x218c43a83a48007 0x5bc1a8807d059e) (w 0x184c0c740058006 0xd441678b3d058e 0xec3bd8765039a 0x5600180010042)))) (q (q (q (w 0x2cf44fd80e700ed 0xd4403e82cf10ba 0x734001800102de 0xcc067802e8067) (w 0xbe001801b0162 0x25bc22c82530101 0x400a802f107a 0xbc3f780030036)) (q (w 0xf607180e48067 0xbc001801b013e 0x54019802f0fde 0x6aa00ac0030036) (w 0x332019c04b148a 0xc00a801b089e 0xbc04f80208097 0x332025c04b0002))) (q (q (w 0x6c02580e3006e 0xbc01080150006 0x27403740158002 0x8400180010076) (w 0x12844d9402f8002 0x524517804b94b6 0x76c0738ae480af 0x166001801f13fa)) (q (w 0x5c1b1812d0a99 0x22404a8059002f 0x8a02cc5950006 0x25bc012883d0e72) (w 0x27a02dc18302de 0x196040806388b2 0x16e02f805b02ce 0xbc02b831300b2))))) (q (q (q (q (w 0x426a8595048e 0xc00d80150292 0x6c025875080af 0x1ae00084d50006) (w 0x1ac18980590fdd 0x13540a480030036 0x15e00a80570002 0x15c035c7e50005)) (q (w 0x174c295812080af 0x51c50383010156 0x1ce001874b0346 0x162025c1490095) (w 0x19fc016405984a6 0x60c4b280e307c6 0xb6039805f024e 0x1cda006c00d002d))) (q (q (w 0x1bc43de801780ea 0x164129802d0ed2 0x166c017804b00e6 0x6c2ca80571482) (w 0x52400084d50006 0x94c341402d802a 0xc00d804b87c6 0x116454c802280af)) (q (w 0x401d818300a6 0x54001801b00ae 0x175401f813080a7 0x34201fc00305f6) (w 0x113c04f80cf0056 0x2340258381007e 0x6e401d805305f6 0x5400080030036)))) (q (q (q (w 0xae001801b048e 0x18201fc0470005 0x28a40688253019e 0x6b412380030036) (w 0x1f0c3e0838114de 0xec01680150056 0xc00d81b90002 0x57c11484d48057)) (q (w 0x6c000802f049a 0xc00d82470006 0x1914107811a805f 0x8a409688fe808f) (w 0xbec06f8145003a 0x13542278459008e 0x33c07380eb013e 0x4001801b00de))) (q (q (w 0xc00d802f048e 0x33c0758004803b 0x163c180030036 0x6c002824700dd) (w 0x1f0c3e087dd0006 0xac00e879d0ed2 0x160168001002a 0x175412982a900fd)) (q (w 0x18b404d80110ba6 0xc00d844f00a6 0x1c002800f01ee 0x12941eb401d8002) (w 0x1b400e84d90082 0x54002802100d2 0x175200ec0390002 0x4418080c500fe)))))) (q (q (q (q (q (w 0x3dc22780530c5a 0x40038005001e 0xc00d82530406 0x9340ec400f8072) (w 0xf9c25180670482 0x3c26c8041094a 0x741298203027a 0x84001801b000e)) (q (w 0xe40008015000a 0x76404a888e800f 0x46018860e801f 0x44401380290481) (w 0xc040628011003b 0x94c101800f0016 0x6c22780530c5a 0xe400280150006))) (q (q (w 0x4601680070436 0x82007c253001d 0x38c01b402780b6 0xc0400e80010042) (w 0x2c10180c5004e 0x33c126800f04a6 0x1c10d8011013e 0x84001801b0072)) (q (w 0xb40008015000a 0x1e001801b048e 0x1bc43de80170ea1 0x1e00280070ed2) (w 0xc00d825300b5 0x249a007c0010042 0x8439e87cd0032 0x1f401940118002)))) (q (q (q (w 0x5e0b5816f022e 0x140402e85170085 0x10c407180710902 0x113c0008021002e) (w 0x3c31680110033 0x1354001801b089e 0x1b64011400f8002 0x3a4071873901c6)) (q (w 0x54001800f013e 0x1c0028021005a 0xc00d82470002 0x113c3168018801f) (w 0xb426a87ef04d2 0x1c001801b048e 0x400280210e6e 0x1600a800f0f82))) (q (q (w 0xc071862d002d 0x2c0f18a3c800f 0x1612880048017 0x6a005c0010015) (w 0xa002c003000a 0x434163400f856e 0x1400181cd05da 0xc040898b508023)) (q (w 0x2a00ac0050006 0x91400d400b957a 0x1944b740178006 0x401d896501c6) (w 0x94c001801b0022 0x6600a80030036 0x1cdc07188410091 0xc00d80110032))))) (q (q (q (q (w 0x4600a80010076 0x934008803f0015 0x3d2005c0030036 0x2af40ad822d093a) (w 0x11640404011800a 0xec00ac09f02de 0x1443e040198002 0x24406780190de2)) (q (w 0x401d84850006 0x6601c80050016 0x6400ec2470021 0x94c01c80030036) (w 0x6c12680030036 0xd1c00840198006 0x80c26281d30a82 0x22011c039000a))) (q (q (w 0x6cc01c400981c6 0x8e0358022804f 0xa60318705009d 0x401d8485000a) (w 0xec00280090072 0xe400c800b0002 0x1d4442088168057 0x8c022802b0ed2)) (q (w 0x5e200cc0390032 0x1e423d81470abe 0x140018137030a 0x51c1098b588047) (w 0x6c0028161003e 0x3200fc0030072 0x72006c3670026 0xc00d803915ca)))) (q (q (q (w 0xeec10981928027 0x7c00980e7074a 0xc00d82fb1012 0x3601c800d0032) (w 0x8c18483010021 0x4601c8003004e 0xc009c1c5013d 0x240058019090a)) (q (w 0xe4000803b001a 0xf8c1024009800a 0x2b9404880030036 0x6c0028015019e) (w 0x1ac000803b0006 0x24401f8a28801b 0x1f0402880cf15ca 0xc00d800d0de2))) (q (q (w 0x2c000803b090a 0x542006c039000a 0x10402a83e107be 0x20f41c088d709b2) (w 0x9439687390e56 0x1214002802901c6 0x2c00080390076 0x3600687ef001a)) (q (w 0xc00d800b0095 0x2b9401a8842802b 0x60c00a8051019e 0x401d84850036) (w 0x1432f81990006 0x3400580390012 0x2b941238a28802b 0x1bc43e08051019e))))))) (q (q (q (q (w 0x6c0028199002a 0x401d84850006 0x2c01c80090cbe 0x1ce402a4015801a) (w 0x27c21989210033 0x1041f381bd008a 0x12140028003038a 0x400a865f0076)) (q (w 0x3400580390012 0x1cdc58e80508013 0x24006c6f10f82 0xec2428005002a) (w 0x2600580390002 0x7240ac849f0369 0x70a005c0050322 0x8a451a800b03be))) (q (q (w 0x6c00280010276 0x132005c0390006 0x6c04f83e308b2 0x2c00080210006) (w 0x94c0bd40158012 0x38c396835107c6 0x84001801b002a 0x1fbc004800b0002)) (q (w 0x6a00ac0090016 0x2c0108003000e 0x3b4003c1690002 0x24000800b0042) (w 0x1c84240401d802a 0x113c002800303aa 0x2c0108017013e 0x8400e80070002)))) (q (q (q (w 0x5400480010016 0x84001801b007a 0x6e00480010016 0x6c39b8b1d000d) (w 0x2c0108039002a 0x112003c0010012 0x121400280110032 0x2c00080210072)) (q (w 0x59412f84808023 0x259400880170cbe 0xc39e8381038a 0x8401c8485000a) (w 0x240058001000e 0x38c0094011802a 0x121400280030022 0x400380210072))) (q (w 0x3400a80090016 0xe42428005000e 0x4004800b0042 0x1e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h88 h94 h95 h103 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1044,Z2106,Z3327⟩,⟨(R u39 (R u15 Z309 15) 39),Z1271,(R Z2274 u112 112),Z3911⟩,⟨Z595,Z1436,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4011⟩,⟨Z830,(R u39 Z1763 39),Z2947,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1083 18),(R u98 Z2157 98),Z3560⟩,⟨(R u88 Z396 88),(R u82 Z1322 82),(R u111 Z2317 111),(R Z3931 u112 112)⟩,⟨Z624,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u120 Z2678 120),Z4028⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2994,Z4117⟩⟩,⟨⟨Z177,(R (R Z1181 u95 95) u119 119),Z2200,Z3745⟩,⟨Z455,Z1370,Z2363,Z3950⟩,⟨Z663,Z1514,Z2732,Z4047⟩,⟨Z949,(R u40 (R u34 Z1906 34) 40),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u120 (R u88 Z1228 88) 120),Z2233,Z3866⟩,⟨(R u15 Z530 15),Z1407,Z2512,Z3987⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1689 65) 98),Z2788,Z4065⟩,⟨(R u18 Z985 18),(R u40 (R u39 Z2016 39) 40),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1057,Z2115,Z3445⟩,⟨(R u15 Z317 15),Z1280,Z2283,Z3916⟩,⟨Z604,Z1440,Z2623,Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R (R Z2960 u123 123) u125 125),Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1109 82),(R u98 Z2163 98),Z3632⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),Z2331,Z3935⟩,⟨(R u15 Z631 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2682,Z4033⟩,⟨(R u82 Z914 82),Z1852,Z3001,Z4122⟩⟩,⟨⟨(R Z188 u66 66),(R u88 Z1213 88),(R u111 Z2209 111),Z3774⟩,⟨Z501,(R (R Z1390 u95 95) u123 123),Z2375,Z3954⟩,⟨(R Z667 u79 79),Z1606,(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨Z953,(R u98 Z1936 98),Z3111,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1239,Z2241,Z3898⟩,⟨Z542,Z1420,Z2538,Z3995⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),Z2799,(R Z4070 u112 112)⟩,⟨(R u82 Z1000 82),Z2065,Z3220,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1064,(R u34 Z2125 34),Z3495⟩,⟨Z329,Z1286,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3921⟩,⟨Z615,Z1446,(R (R Z2642 u119 119) u123 123),Z4019⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2966,Z4098⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2179,Z3639⟩,⟨(R u1 Z426 1),Z1349,Z2341,Z3941⟩,⟨Z637,Z1503,Z2693,Z4037⟩,⟨Z924,(R u39 Z1867 39),Z3013,Z4126⟩⟩,⟨⟨(R u1 Z205 1),(R u120 (R u88 Z1217 88) 120),Z2224,Z3810⟩,⟨(R u15 Z513 15),Z1395,(R Z2379 u112 112),Z3959⟩,⟨Z681,(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),Z2761,(R Z4056 u112 112)⟩,⟨Z963,(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4144⟩⟩,⟨⟨Z275,Z1254,Z2253,Z3902⟩,⟨Z554,Z1425,(R u34 (R u18 Z2560 18) 34),(R Z3999 u112 112)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2912,Z4074⟩,⟨(R u82 Z1011 82),Z2077,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1072,(R u98 Z2148 98),Z3517⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1299 18),(R u111 Z2306 111),Z3925⟩,⟨(R u15 Z619 15),Z1455,Z2655,Z4024⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1811 34) 40),Z2989,Z4102⟩⟩,⟨⟨Z141,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3703⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2345,Z3945⟩,⟨Z651,Z1509,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4042⟩,⟨Z936,Z1888,Z3071,Z4131⟩⟩,⟨⟨(R u1 Z212 1),(R u120 (R u88 Z1224 88) 120),Z2229,Z3823⟩,⟨Z522,Z1401,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3983⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R u120 Z2781 120),Z4060⟩,⟨Z967,(R u40 (R u39 Z1962 39) 40),Z3177,Z4150⟩⟩,⟨⟨Z293,Z1264,Z2265,Z3907⟩,⟨Z565,Z1429,(R u98 (R u82 Z2586 82) 98),Z4005⟩,⟨Z820,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4081⟩,⟨Z1027,Z2088,Z3319,Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1051,Z2109,Z3328⟩,⟨(R u39 Z310 39),Z1273,(R Z2275 u112 112),Z3912⟩,⟨Z597,Z1437,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1764 39),Z2948,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1094 18),(R u98 Z2158 98),Z3581⟩,⟨(R Z401 u104 104),(R u82 Z1323 82),(R Z2327 u125 125),Z3932⟩,⟨Z626,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u120 Z2679 120),Z4029⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2995,Z4118⟩⟩,⟨⟨Z184,(R u88 Z1210 88),(R u111 Z2201 111),Z3756⟩,⟨Z486,Z1375,Z2364,Z3951⟩,⟨Z664,Z1515,Z2733,Z4048⟩,⟨Z950,(R u34 Z1911 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1229 88),Z2235,Z3868⟩,⟨(R u15 Z531 15),Z1411,Z2513,Z3988⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1692 65) 98),Z2789,Z4066⟩,⟨(R u88 (R u82 Z997 82) 88),(R u40 (R u39 Z2020 39) 40),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,Z2117,Z3488⟩,⟨(R u39 (R u15 Z318 15) 39),Z1282,Z2294,Z3917⟩,⟨Z612,Z1441,Z2630,Z4016⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,(R (R Z2961 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R u88 (R u82 Z1114 82) 88),Z2170,Z3633⟩,⟨(R u1 Z421 1),(R Z1337 u94 94),Z2332,Z3937⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),(R u120 Z2690 120),Z4034⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1854 39),Z3003,Z4123⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1214 88),(R u111 Z2214 111),Z3794⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),(R Z2376 u112 112),Z3955⟩,⟨(R Z668 u79 79),(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),(R (R Z2750 u119 119) u125 125),Z4052⟩,⟨Z960,(R u98 Z1937 98),Z3112,Z4141⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2242,Z3899⟩,⟨Z546,Z1421,Z2539,Z3996⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1731 98),Z2804,Z4071⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2067,(R (R Z3224 u125 125) u128 128),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1065,(R u34 Z2131 34),Z3496⟩,⟨Z332,Z1287,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3922⟩,⟨Z616,Z1447,(R (R Z2645 u119 119) u123 123),Z4020⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1800 34) 40),Z2968,Z4099⟩⟩,⟨⟨(R u65 Z129 65),Z1141,Z2185,Z3641⟩,⟨(R u65 Z440 65),Z1355,Z2342,Z3942⟩,⟨Z638,Z1504,Z2697,Z4039⟩,⟨Z926,(R u39 Z1868 39),Z3015,Z4127⟩⟩,⟨⟨(R u1 Z206 1),(R u120 (R u88 Z1218 88) 120),Z2226,Z3813⟩,⟨(R u15 Z517 15),Z1398,(R u127 (R u111 Z2420 111) 127),Z3960⟩,⟨Z698,(R u88 Z1649 88),Z2762,Z4057⟩,⟨Z964,(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),Z4147⟩⟩,⟨⟨Z282,Z1256,Z2257,Z3903⟩,⟨Z558,Z1426,(R u34 (R u18 Z2561 18) 34),(R Z4000 u112 112)⟩,⟨Z814,(R u98 Z1739 98),Z2920,Z4076⟩,⟨(R u82 Z1012 82),Z2080,(R (R Z3229 u94 94) u128 128),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨Z88,Z1074,(R u98 Z2151 98),Z3524⟩,⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R u18 Z1303 18),Z2309,Z3927⟩,⟨(R u15 Z620 15),Z1464,Z2656,(R Z4025 u112 112)⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1812 34) 40),Z2990,Z4114⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3704⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2354,Z3946⟩,⟨Z652,Z1510,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4043⟩,⟨Z938,Z1898,Z3085,Z4132⟩⟩,⟨⟨(R u1 Z213 1),(R u88 Z1225 88),Z2230,Z3848⟩,⟨(R u15 Z524 15),Z1403,Z2488,Z3984⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1666 1) 34),(R u120 Z2782 120),Z4062⟩,⟨Z970,(R u40 (R u39 Z1965 39) 40),Z3194,Z4151⟩⟩,⟨⟨(R Z296 u66 66),Z1265,Z2269,Z3908⟩,⟨Z575,Z1430,(R u98 (R u82 Z2587 82) 98),Z4006⟩,⟨(R (R Z825 u79 79) u112 112),Z1746,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4082⟩,⟨Z1037,Z2089,Z3321,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1052,Z2112,Z3357⟩,⟨(R u15 Z314 15),Z1274,Z2276,Z3913⟩,⟨Z598,Z1438,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1765 39),Z2958,Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u88 (R u82 Z1103 82) 88),(R u98 Z2160 98),Z3602⟩,⟨Z406,(R u82 Z1328 82),Z2329,Z3933⟩,⟨Z628,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u120 Z2680 120),Z4031⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2997,Z4119⟩⟩,⟨⟨Z185,(R u88 Z1211 88),(R u111 Z2203 111),Z3765⟩,⟨Z497,Z1381,Z2365,(R Z3952 u112 112)⟩,⟨(R Z665 u79 79),Z1516,Z2736,Z4049⟩,⟨Z951,(R u40 (R u34 Z1916 34) 40),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2236,Z3895⟩,⟨Z536,Z1412,Z2525,Z3990⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1694 65) 98),(R u120 Z2793 120),Z4068⟩,⟨(R u82 Z998 82),(R u40 Z2029 40),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1059,(R u34 Z2119 34),Z3491⟩,⟨(R u39 Z319 39),Z1283,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3918⟩,⟨Z613,Z1442,Z2636,Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u103 103),(R (R Z2964 u123 123) u125 125),Z4094⟩⟩,⟨⟨(R u65 Z125 65),(R u88 (R u82 Z1115 82) 88),Z2172,Z3635⟩,⟨(R u1 Z423 1),Z1341,Z2333,Z3938⟩,⟨(R u15 Z633 15),Z1501,(R u120 Z2691 120),Z4035⟩,⟨Z917,(R u39 Z1855 39),Z3004,(R Z4124 u112 112)⟩⟩,⟨⟨Z194,(R u120 (R u88 Z1215 88) 120),(R Z2220 u123 123),Z3799⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2377 u112 112),Z3956⟩,⟨(R Z670 u79 79),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2752 u119 119) u125 125),Z4054⟩,⟨Z961,(R u98 Z1938 98),Z3113,Z4142⟩⟩,⟨⟨(R u65 Z239 65),Z1248,Z2247,Z3900⟩,⟨Z547,Z1423,(R u34 (R u18 Z2551 18) 34),Z3997⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1732 98),(R u120 (R u88 Z2898 88) 120),Z4072⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2070,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1069,(R u34 Z2134 34),Z3498⟩,⟨(R (R Z348 u79 79) u103 103),Z1288,(R u111 Z2303 111),Z3923⟩,⟨Z617,Z1452,(R (R Z2646 u119 119) u123 123),Z4021⟩,⟨(R u18 Z898 18),(R u34 Z1802 34),Z2969,Z4100⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1150 u24 24) u31 31) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3670⟩,⟨(R u65 Z443 65),(R (R Z1362 u31 31) u155 155),Z2343,Z3943⟩,⟨Z643,Z1507,Z2700,Z4040⟩,⟨Z934,Z1877,Z3016,Z4128⟩⟩,⟨⟨(R u1 Z207 1),(R u88 Z1222 88),Z2227,Z3816⟩,⟨(R u15 Z518 15),Z1399,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3981⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2776 u56 56),Z4058⟩,⟨Z965,(R Z1955 u104 104),(R (R Z3122 u123 123) u128 128),Z4148⟩⟩,⟨⟨Z287,Z1260,Z2258,Z3904⟩,⟨(R Z559 u79 79),Z1427,(R u98 (R u82 Z2577 82) 98),Z4001⟩,⟨Z815,(R u98 Z1740 98),Z2922,Z4077⟩,⟨Z1023,Z2083,Z3317,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,(R u98 Z2152 98),Z3553⟩,⟨Z380,(R u18 Z1306 18),(R u111 Z2313 111),Z3929⟩,⟨(R u15 Z621 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2670 u56 56),Z4026⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2991,(R Z4115 u112 112)⟩⟩,⟨⟨Z172,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u111 Z2197 111),Z3706⟩,⟨(R u65 Z450 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2361,Z3947⟩,⟨Z653,Z1512,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4044⟩,⟨Z941,(R Z1900 u103 103),Z3086,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u120 (R u88 Z1226 88) 120),Z2231,Z3849⟩,⟨(R u15 Z525 15),Z1404,Z2499,Z3985⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u120 Z2783 120),Z4063⟩,⟨(R u18 Z972 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3195,Z4152⟩⟩,⟨⟨Z300,Z1267,(R Z2270 u112 112),(R Z3909 u112 112)⟩,⟨(R (R Z590 u16 16) u140 140),Z1432,Z2594,Z4007⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1751 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4083⟩,⟨Z1038,Z2093,Z3323,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,Z2114,Z3424⟩,⟨(R u39 (R u15 Z315 15) 39),Z1277,Z2281,Z3915⟩,⟨Z603,Z1439,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R (R Z2959 u123 123) u125 125),Z4090⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1108 82),(R u98 Z2161 98),Z3613⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),Z2330,Z3934⟩,⟨(R u15 Z630 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2681,Z4032⟩,⟨(R u82 Z912 82),(R Z1850 u104 104),Z2998,Z4121⟩⟩,⟨⟨Z186,(R u120 (R u88 Z1212 88) 120),(R u111 Z2207 111),Z3773⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),Z2374,Z3953⟩,⟨(R Z666 u79 79),Z1526,(R (R Z2747 u119 119) u125 125),Z4050⟩,⟨Z952,(R u40 (R u34 Z1917 34) 40),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1236,Z2240,Z3896⟩,⟨Z541,Z1413,Z2537,Z3992⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1695 65) 98),(R u120 Z2794 120),Z4069⟩,⟨(R u82 Z999 82),Z2064,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1063,(R u34 Z2122 34),Z3493⟩,⟨(R u39 (R u15 Z320 15) 39),Z1285,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3920⟩,⟨Z614,Z1444,(R (R Z2641 u119 119) u123 123),Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u103 103),Z2965,Z4097⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1121 82),Z2174,Z3637⟩,⟨(R u1 Z424 1),Z1343,Z2339,Z3939⟩,⟨(R u15 Z634 15),Z1502,(R u120 Z2692 120),Z4036⟩,⟨Z922,(R u39 Z1866 39),Z3007,Z4125⟩⟩,⟨⟨(R u1 Z199 1),(R u88 Z1216 88),Z2223,Z3800⟩,⟨Z512,Z1394,(R Z2378 u112 112),Z3958⟩,⟨Z671,(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),Z2753,Z4055⟩,⟨Z962,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4143⟩⟩,⟨⟨Z244,Z1251,Z2252,Z3901⟩,⟨Z548,Z1424,(R u34 (R u18 Z2557 18) 34),Z3998⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1735 98),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z4073⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2076,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1070,(R u98 Z2145 98),Z3505⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1290 18),(R u111 Z2304 111),Z3924⟩,⟨Z618,Z1453,Z2647,Z4023⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1810 34) 40),Z2972,Z4101⟩⟩,⟨⟨Z139,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3697⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2344,Z3944⟩,⟨Z650,Z1508,Z2707,(R Z4041 u112 112)⟩,⟨Z935,Z1886,Z3017,Z4130⟩⟩,⟨⟨(R u1 Z211 1),(R u120 (R u88 Z1223 88) 120),Z2228,Z3817⟩,⟨(R u15 Z519 15),Z1400,(R u40 Z2446 40),Z3982⟩,⟨Z702,Z1659,(R Z2779 u56 56),Z4059⟩,⟨Z966,(R u40 (R u39 Z1959 39) 40),(R Z3123 u128 128),Z4149⟩⟩,⟨⟨Z288,Z1262,Z2259,Z3905⟩,⟨(R Z564 u79 79),Z1428,(R u98 (R u82 Z2583 82) 98),Z4003⟩,⟨Z817,(R u98 Z1742 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4078⟩,⟨Z1025,Z2086,Z3318,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1081 18),(R u98 Z2154 98),Z3559⟩,⟨Z384,(R u82 Z1316 82),(R u111 Z2315 111),Z3930⟩,⟨(R u15 Z622 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2673 u56 56),Z4027⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2992,Z4116⟩⟩,⟨⟨Z175,(R u88 Z1156 88),Z2198,Z3726⟩,⟨(R u65 Z452 65),Z1369,Z2362,Z3948⟩,⟨Z654,Z1513,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4045⟩,⟨Z948,Z1905,Z3087,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R u120 (R u88 Z1227 88) 120),Z2232,Z3854⟩,⟨(R u15 Z529 15),Z1406,Z2511,Z3986⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1669 1) 34),Z2787,Z4064⟩,⟨(R u18 Z974 18),(R u40 (R u39 Z2013 39) 40),Z3196,Z4153⟩⟩,⟨⟨(R u15 Z308 15),Z1268,(R Z2272 u112 112),Z3910⟩,⟨Z594,Z1433,Z2598,Z4008⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 Z1752 39),Z2946,Z4084⟩,⟨Z1039,Z2096,Z3325,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
