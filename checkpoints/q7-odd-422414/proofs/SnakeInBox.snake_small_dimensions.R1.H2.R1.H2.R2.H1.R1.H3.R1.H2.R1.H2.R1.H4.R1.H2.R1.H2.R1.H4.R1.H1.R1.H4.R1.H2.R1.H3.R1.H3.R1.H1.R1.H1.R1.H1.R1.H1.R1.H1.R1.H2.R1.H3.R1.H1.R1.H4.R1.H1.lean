import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 6510223437) (lf 139104664576213)) (node (lf 3154239499) (lf 92487031301390908245950482) (lf 53332287348821) (lf 3162411)) (node (lf 1253401) (lf 136901614297241) (lf 1135030266232406172) (lf 10200834072)) (node (lf 319523) (lf 1876181) (lf 59930565173323) (lf 117659421818926))) (node (node (node (lf 11208302727) (lf 16242221170) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 63228026200147) (lf 66528238829624)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 136904298930391) (lf 3342661)) (node (lf 1946378251) (lf 103916399648939) (lf 63229100089443) (lf 138548666662936)) (node (lf 1876137) (lf 1646665) (lf 139104127639757) (lf 12214640694))) (node (node (node (lf 1006739467) (lf 16913399932) (lf 1006739467) (lf 1006739467)) (lf 26941189349391) (lf 1744981) (lf 139104664527069)) (node (lf 14161240211) (lf 30790016974870) (lf 51133398278171) (lf 3260777)) (node (lf 102265051635850) (lf 8389107765) (lf 2007269) (lf 136349911810076)) (node (lf 100616656707719) (lf 1663051) (lf 16175177905) (lf 16107651130))) (node (node (lf 9887797121270329483274) (lf 97318524526737) (lf 1761367) (lf 3293443)) (node (lf 5838659591) (lf 66524279136309) (lf 53332555767837) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 4026990640) (lf 1044962122311188646) (lf 1335397)) (node (lf 7046897705) (lf 7315628109) (lf 134156727763122) (lf 14362124374)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 132506252353741) (lf 9298276040563618513108)) (node (lf 385039) (lf 102816485367955) (lf 53332287348761) (lf 3162419)) (node (lf 101715094462613) (lf 1116994424628740264) (lf 53332488683600) (lf 102264782405656)) (node (lf 1368227) (lf 6912811079) (lf 59380809351210) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 63227757748243) (lf 136905641107641)) (node (lf 1812111379) (lf 7852236853) (lf 136903762043033) (lf 3162451)) (node (lf 3959644179) (lf 103366643761306) (lf 133606435250403) (lf 100066027552796)) (node (lf 1026919682631073954) (lf 5973352521) (lf 132507057627309) (lf 16107618358))) (node (node (lf 2885902347) (lf 26391433527310) (lf 7852466261) (lf 139104597410012)) (node (lf 99516339658901) (lf 101717107957911) (lf 50583642390554) (lf 3309933)) (node (lf 414364153013288972) (lf 95509714816837451367415836) (lf 56631493189671) (lf 12214255651)) (node (lf 127005875364007) (lf 6107521035) (lf 1990771) (lf 14362001475))) (node (node (lf 95118293082253) (lf 797232803100295312) (lf 48384350765078) (lf 3227925)) (node (lf 100615582834835) (lf 66524279136297) (lf 105180088500219139439820828) (lf 117657408552976)) (node (lf 8117414157133615890572) (lf 581699) (lf 13282128667113555558440) (lf 15704809578)) (node (lf 15637749927) (lf 15906513101) (lf 68727597867123) (lf 16107880534)))) (node (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 123709085524113) (lf 9298276040562678857908)) (node (lf 95667109314694) (lf 133602945163411) (lf 53332287332377) (lf 3211577)) (node (lf 119309428007061) (lf 33539064487963) (lf 123709890961617) (lf 123155503644696)) (node (lf 434221) (lf 6912794631) (lf 15772442795) (lf 133052584837166))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 102158438020455122562727954) (lf 1121530463204868280)) (node (lf 3422773267) (lf 12685090997) (lf 136904298930377) (lf 3244381)) (node (lf 6107389979) (lf 4094124085) (lf 1876069) (lf 10469720092)) (node (lf 56628540153895) (lf 14564270279) (lf 1974507) (lf 12482797626))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 14832804051) (lf 1139544861982818492)) (node (lf 1677910023) (lf 101167352135846) (lf 53332555817037) (lf 3309941)) (node (lf 103914386186389) (lf 139100906021037) (lf 56631426072614) (lf 1335363)) (node (lf 8486322021408760414342) (lf 15705145547) (lf 63779392602162) (lf 15435874371))) (node (node (lf 1140973579) (lf 63225610018867) (lf 119311441649815) (lf 3178789)) (node (lf 118209782161559) (lf 3825541145) (lf 139103322218701) (lf 15369109520)) (node (lf 180238) (lf 630857) (lf 136904835915945) (lf 16241680498)) (node (lf 12416524425) (lf 5436432399) (lf 68727597867093) (lf 15033172058)))) (node (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 1080978823225868432) (lf 66528305946681)) (node (lf 114908697059469) (lf 8929061900174174208146) (lf 123709622509781) (lf 3195205)) (node (lf 7969822186296669536392) (lf 32989308665898) (lf 123709823844512) (lf 128653061865496)) (node (lf 1417379) (lf 127008023044231) (lf 68726792478765) (lf 12214362166))) (node (node (node (lf 110512261177481) (lf 136355146301546) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 133055269994707) (lf 68727262249052)) (node (lf 10403111059) (lf 31339772796967) (lf 9150593986187843240136) (lf 3342691)) (node (lf 102814874558611) (lf 33539064504349) (lf 958565) (lf 126454307012636)) (node (lf 56628540137479) (lf 14027399305) (lf 1925295) (lf 12483076154))) (node (node (lf 13624270987) (lf 3288719377) (lf 16443449557) (lf 3195139)) (node (lf 3691175955) (lf 100617260679318) (lf 51133398294557) (lf 3219847)) (node (lf 121508719763613) (lf 851282596235411612) (lf 128108608413863) (lf 1335386)) (node (lf 7046766631) (lf 6241755211) (lf 134706483585203) (lf 16643981379))) (node (node (lf 139279) (lf 63225878470707) (lf 972895731106496662) (lf 3309861)) (node (lf 963853893275631750) (lf 101717107974297) (lf 139103053652125) (lf 133050571571216)) (node (lf 123705863938193) (lf 1745097) (lf 136904835670185) (lf 16912769148)) (node (lf 1400875) (lf 5369315342) (lf 112434676557187076642734132) (lf 15704342618))))) (node (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 6510223433) (lf 139104664576181)) (node (lf 3154239495) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3244331)) (node (lf 396347555212083220) (lf 136901614280857) (lf 1135028616360984732) (lf 10939990040)) (node (lf 352291) (lf 125358554317000) (lf 59930565173291) (lf 11677679662))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 63227623530515) (lf 66527433523256)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 123709622509721) (lf 3211591)) (node (lf 3959660571) (lf 103916399648923) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 1482925) (lf 5436416071) (lf 139104127639725) (lf 15369420854))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 26941189316623) (lf 5973385299) (lf 139104664527037)) (node (lf 14161436819) (lf 30790016876566) (lf 51133398212635) (lf 3342697)) (node (lf 102264984453258) (lf 4094009373) (lf 1892455) (lf 138548935098396)) (node (lf 127005875314855) (lf 6107537483) (lf 16175145169) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 48934106587159) (lf 3326211)) (node (lf 5838921751) (lf 3825655849) (lf 68725987057741) (lf 95667175669776)) (node (lf 8117414157133615939732) (lf 491576) (lf 1908841) (lf 15435874339)) (node (lf 11879653543) (lf 7315496973) (lf 1099011914909499570) (lf 15369683030)))) (node (node (node (node (lf 1335435) (lf 16107962464) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 123709085556881) (lf 9298276040563618513076)) (node (lf 96216999387271) (lf 133603213615283) (lf 66526426882121) (lf 3277107)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 6510313560) (lf 10201096216)) (node (lf 1400995) (lf 56630687899719) (lf 59380809154602) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 63228026183699) (lf 136905574121688)) (node (lf 1812127763) (lf 12416622771) (lf 136904298930389) (lf 3277139)) (node (lf 6107127827) (lf 846779546229620890) (lf 1053968771944571042) (lf 102265050841116)) (node (lf 1368103) (lf 7047094345) (lf 139104127393965) (lf 133053121708086))) (node (node (lf 5033385995) (lf 26391433494542) (lf 7852499029) (lf 139104597409980)) (node (lf 117108525703317) (lf 101717107859607) (lf 50033282596890) (lf 3342701)) (node (lf 103914654638235) (lf 103916399665309) (lf 57181517660230) (lf 12215148598)) (node (lf 127005875298439) (lf 7181262859) (lf 64329148424243) (lf 737347))) (node (node (lf 112710479126669) (lf 1080961229026328744) (lf 48384350666774) (lf 3162391)) (node (lf 118207768879251) (lf 66524279136281) (lf 105181121517887267174711324) (lf 9664413712)) (node (lf 1812127759) (lf 614467) (lf 13282196222757233557544) (lf 1966115)) (node (lf 12416589993) (lf 15906611405) (lf 66528306159701) (lf 133055269191766)))) (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 132505178546321) (lf 2039929)) (node (lf 26939175854093) (lf 133603213598867) (lf 66526963769417) (lf 3277117)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 123709890961569) (lf 10201374744)) (node (lf 827445) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 136351119769646))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 133605092925651) (lf 136904768684216)) (node (lf 5570256915) (lf 16443187381) (lf 123709622395033) (lf 3318163)) (node (lf 50031738707987) (lf 4094124077) (lf 827491) (lf 123155772080156)) (node (lf 30239724199943) (lf 15638012103) (lf 1974503) (lf 117660227125306))) (node (node (lf 11476770955) (lf 1450033) (lf 16443416787) (lf 1139544861982818492)) (node (lf 3691192343) (lf 101167352135830) (lf 68725987057755) (lf 3342709)) (node (lf 121506572230805) (lf 139100906021021) (lf 128108608643271) (lf 14362001443)) (node (lf 1384489) (lf 13691871370) (lf 63228495937586) (lf 15704342595))) (node (node (lf 1140973575) (lf 63225878454323) (lf 118211661586583) (lf 3195173)) (node (lf 118209782145171) (lf 8120639529) (lf 123709890863261) (lf 126453501706256)) (node (lf 1745010702) (lf 696397) (lf 136905372803273) (lf 16643981347)) (node (lf 15637881001) (lf 5436399631) (lf 68727597867061) (lf 827482)))) (node (node (node (node (lf 2617434119) (lf 1966181) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 1728595) (lf 66527500640313)) (node (lf 6493974569610265067656) (lf 1482805) (lf 136903762043093) (lf 3227973)) (node (lf 7969822190145161576584) (lf 32989308665882) (lf 123709823778976) (lf 16107372568)) (node (lf 1482915) (lf 126458200129735) (lf 13429720636300764741676) (lf 117659958689846))) (node (node (node (lf 900812294115631238) (lf 138554169589866) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488486540) (lf 117661972979858) (lf 68727262249020)) (node (lf 12013723795) (lf 31339772796951) (lf 9150562459341049888920) (lf 3178857)) (node (lf 102814874558603) (lf 68723570860077) (lf 1876195) (lf 128653330300956)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 1892527) (lf 15369453626))) (node (node (lf 11476885643) (lf 3288702993) (lf 14564368533) (lf 3227907)) (node (lf 5838659603) (lf 1515577) (lf 68725718605901) (lf 83572547584016)) (node (lf 121508719730837) (lf 1135011022027194524) (lf 15504007367) (lf 15033172003)) (node (lf 3825606697) (lf 7315497035) (lf 133605898215603) (lf 16912449603))) (node (node (lf 3154255887) (lf 63225610002451) (lf 118761685827734) (lf 3326245)) (node (lf 963870386017198226) (lf 136901614297269) (lf 1135030266232471756) (lf 136349106503696)) (node (lf 123705863905425) (lf 1876169) (lf 8855486620552901755048) (lf 100067235512366)) (node (lf 32438747504683) (lf 5369282574) (lf 139104933028083) (lf 1966170))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 6510223377) (lf 139104933028053)) (node (lf 122887) (lf 102816619602099) (lf 53332287348809) (lf 3309867)) (node (lf 396347555212083208) (lf 136901614182553) (lf 1843297) (lf 95667712540696)) (node (lf 417827) (lf 1630279) (lf 58830516477995) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 16644874360) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 63228026216531) (lf 136905641238745)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 136903762043081) (lf 3244363)) (node (lf 6107144219) (lf 103366643826858) (lf 106994141352965631956762658) (lf 10940022812)) (node (lf 1876141) (lf 5973286983) (lf 139104396091597) (lf 126456051843126))) (node (node (node (lf 2885804043) (lf 138554706460786) (lf 2885804043) (lf 2885804043)) (lf 25841409253391) (lf 6241820755) (lf 139104664395965)) (node (lf 10182981059645284720658) (lf 30239925518358) (lf 50583642456138) (lf 3178861)) (node (lf 1286173) (lf 8389107757) (lf 57731273482311) (lf 11677319203)) (node (lf 127004935774343) (lf 7181279307) (lf 132507057856721) (lf 136351925076026))) (node (node (lf 112709673787531) (lf 132503030833297) (lf 47834326425623) (lf 3350935)) (node (lf 47832446984199) (lf 3825655833) (lf 53332555702301) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 491568) (lf 66527500755017) (lf 15436374118)) (node (lf 12416524455) (lf 14832738507) (lf 133605831098546) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 133055940280416) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 132505178579089) (lf 9150688575524852891828)) (node (lf 95667176464522) (lf 102816619585683) (lf 66526426882073) (lf 3309875)) (node (lf 101715094446217) (lf 1531963) (lf 6510313552) (lf 117657945423896)) (node (lf 1466531) (lf 6912925767) (lf 58830449360938) (lf 128654538260526))) (node (node (node (lf 13356032135) (lf 16108011622) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 102157552558725185994768402) (lf 136905574121656)) (node (lf 3422740499) (lf 12685058227) (lf 123709622493337) (lf 3293523)) (node (lf 3959644171) (lf 102816283967642) (lf 1089997568963535010) (lf 10469531676)) (node (lf 30239724216359) (lf 7047159881) (lf 8855504637150434525356) (lf 136351656640566))) (node (node (lf 5033517067) (lf 25841342136334) (lf 7852433429) (lf 139104597278908)) (node (lf 1237015) (lf 100617327796375) (lf 1810525) (lf 3285391)) (node (lf 121506840682651) (lf 139100906021045) (lf 57181517660198) (lf 12482723875)) (node (lf 6715398561535624495238) (lf 58829979607051) (lf 63779392733266) (lf 15033172035))) (node (node (lf 112711552966797) (lf 1466419) (lf 47834259308566) (lf 3211543)) (node (lf 100615582834823) (lf 3825639449) (lf 139103322218709) (lf 123154966773776)) (node (lf 213014) (lf 680003) (lf 136905372803303) (lf 1966243)) (node (lf 11879653513) (lf 14832738445) (lf 66528306159669) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 15436914790) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 132506252353681) (lf 66528306077785)) (node (lf 44533509398543) (lf 6863008549520194945170) (lf 53332287234073) (lf 3350935)) (node (lf 7969714099905612644488) (lf 32439015923739) (lf 123709890896033) (lf 15369175064)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 1941613) (lf 138550143057966))) (node (node (node (lf 92919001391241) (lf 16108044394) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 118211795902611) (lf 2072701)) (node (lf 5570453523) (lf 16443220149) (lf 136904298930329) (lf 3162467)) (node (lf 50031738707979) (lf 4094124061) (lf 860261) (lf 10469810204)) (node (lf 56628540203047) (lf 14564335817) (lf 1974447) (lf 12482986042))) (node (node (lf 10403045515) (lf 3288719405) (lf 14295916693) (lf 3162371)) (node (lf 5838675991) (lf 828762948696850582) (lf 53332555816989) (lf 3252619)) (node (lf 121506572230797) (lf 139100905971869) (lf 15638257863) (lf 14362632278)) (node (lf 3288670247) (lf 1679437) (lf 134706483716307) (lf 1966147))) (node (node (lf 1140973575) (lf 63225475784723) (lf 118761685926086) (lf 3227941)) (node (lf 118209782145159) (lf 8120639513) (lf 139103322218653) (lf 128652524994576)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 136905372803241) (lf 16644333688)) (node (lf 15637749897) (lf 5033746447) (lf 112434528969722038816768052) (lf 1876058)))) (node (node (node (node (lf 4764917767) (lf 1966309) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 50033618231379) (lf 66528238960728)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 119311441764505) (lf 3260741)) (node (lf 7969822190145161560200) (lf 32989308600346) (lf 123709555343520) (lf 133051108442136)) (node (lf 1417385) (lf 117661167575174) (lf 13429788191944442740780) (lf 12214550582))) (node (node (node (lf 900812294652502150) (lf 16242311282) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 133055135768722) (lf 68727262117948)) (node (lf 14161207443) (lf 31339772698647) (lf 9150593986187708924056) (lf 3211625)) (node (lf 85772310036618) (lf 68723570860061) (lf 1908965) (lf 16107405340)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 131957100691630) (lf 126456320278586))) (node (node (lf 13624369291) (lf 3288670225) (lf 16443482325) (lf 3260675)) (node (lf 47832446984211) (lf 3825655861) (lf 68725718605853) (lf 85771570872336)) (node (lf 121508719730829) (lf 4094107697) (lf 15504007335) (lf 15033720928)) (node (lf 3288670217) (lf 6241787981) (lf 134156727894226) (lf 14362034262))) (node (node (lf 3154239499) (lf 63225878437907) (lf 118211594469526) (lf 3162407)) (node (lf 963870386017198214) (lf 101717107875993) (lf 1008927826794610844) (lf 138548129792016)) (node (lf 88521156264080) (lf 1745101) (lf 9150634525732254580904) (lf 102266258800686)) (node (lf 58827026571307) (lf 4966629390) (lf 136905641320661) (lf 16241279066))))) (node (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 53331750363153) (lf 139104933028021)) (node (lf 3154239495) (lf 133602945179827) (lf 66526963769431) (lf 3211569)) (node (lf 84122774184073) (lf 833265998702641304) (lf 53332555800657) (lf 100065759117336)) (node (lf 811043) (lf 5839069255) (lf 59380809351242) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 50033618214931) (lf 136905641238713)) (node (lf 1204243) (lf 4094074901) (lf 119311441666201) (lf 3342667)) (node (lf 50031738724379) (lf 103366643826842) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 1876149) (lf 7047028807) (lf 139104396091565) (lf 128655075131446))) (node (node (node (lf 5033287691) (lf 138555109113976) (lf 5033287691) (lf 5033287691)) (lf 26391433527334) (lf 7852433491) (lf 139104127525053)) (node (lf 86321931657363) (lf 101717107957927) (lf 50583642456090) (lf 3244397)) (node (lf 414364153013288980) (lf 8389107741) (lf 57731273482279) (lf 11678277678)) (node (lf 100617059360903) (lf 7181393995) (lf 1085497268139327664) (lf 138550948364346))) (node (node (lf 112711552835723) (lf 132503030800529) (lf 48384350765126) (lf 3244301)) (node (lf 84023517546404981246148614) (lf 8120639543) (lf 68725987057693) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 458800) (lf 66527500754985) (lf 15704342563)) (node (lf 11342766217) (lf 14832771277) (lf 2007157) (lf 128657222615126)))) (node (node (node (node (lf 89070240874630) (lf 136354475212896) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 132506252353737) (lf 9298262528114529304756)) (node (lf 95667176464518) (lf 133603213631667) (lf 66526963769429) (lf 3326259)) (node (lf 119307280490633) (lf 33539064487979) (lf 6510280784) (lf 10201284632)) (node (lf 1859747) (lf 5839052807) (lf 130307900334251) (lf 16107552814))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 102158438002440724053245970) (lf 136905573990584)) (node (lf 5570224147) (lf 16443154611) (lf 136903762026649) (lf 3342675)) (node (lf 6107127819) (lf 1548349) (lf 1089999767986790562) (lf 117658213859356)) (node (lf 56628003282983) (lf 14027399367) (lf 9298226494919463764140) (lf 138550679928886))) (node (node (lf 9597722763) (lf 11745452199) (lf 14564368595) (lf 139104060407996)) (node (lf 1677910035) (lf 828762948696850582) (lf 53332555817045) (lf 3277173)) (node (lf 86322065875085) (lf 103916399599773) (lf 57181517430822) (lf 12483584058)) (node (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 63779392733234) (lf 1876035))) (node (node (lf 1171471) (lf 32439284441139) (lf 119311441748119) (lf 3244315)) (node (lf 118207768879239) (lf 8120639541) (lf 123709890928797) (lf 9664503824)) (node (lf 213006) (lf 811075) (lf 136904835915977) (lf 16241279011)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 68727329415221) (lf 138552827412566)))) (node (node (node (node (lf 2617368583) (lf 15704342629) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 1080987069898653896) (lf 66528306077753)) (node (lf 79724190736521) (lf 8929043885775664726162) (lf 66526963769369) (lf 3178821)) (node (lf 7969822190145161576596) (lf 270248416591036442) (lf 123709823844560) (lf 126454038577176)) (node (lf 1384611) (lf 118210990497927) (lf 68726792478797) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 133605092909203) (lf 68727329366077)) (node (lf 10403094675) (lf 1499191) (lf 136903761928345) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 8389107771) (lf 893029) (lf 15369207836)) (node (lf 56628003266567) (lf 15638077641) (lf 1925351) (lf 123157785346106))) (node (node (lf 11476787339) (lf 3288719401) (lf 14832836821) (lf 3187075)) (node (lf 47832447000599) (lf 101167352037526) (lf 68725718605909) (lf 3187075)) (node (lf 121508719730843) (lf 139100905906333) (lf 15638257831) (lf 737315)) (node (lf 3825541159) (lf 5436448843) (lf 134706483716275) (lf 16241279043))) (node (node (lf 3154255887) (lf 32439284424723) (lf 118761685926038) (lf 3260709)) (node (lf 819738705199775878) (lf 94300641405253634983526424) (lf 139103053717661) (lf 16107307024)) (node (lf 123705863938201) (lf 1679561) (lf 132506789159081) (lf 16912449571)) (node (lf 8560118009301034123400) (lf 5369315398) (lf 112434676543674628493180980) (lf 15435874394)))) (node (node (node (node (lf 9597689991) (lf 16241279077) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 63227757764691) (lf 66528238960696)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 123709622509769) (lf 3293509)) (node (lf 1269787) (lf 32438948806682) (lf 1859683) (lf 136349643374616)) (node (lf 1482921) (lf 126457260597382) (lf 139104396091627) (lf 123157516910646))) (node (node (node (lf 1138699) (lf 16644964472) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 133055269986450) (lf 68726725247036)) (node (lf 12013756563) (lf 30790016974886) (lf 51133398278219) (lf 3228009)) (node (lf 102265051635858) (lf 4094074909) (lf 1941733) (lf 133051376877596)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 16175177937) (lf 128655343566906))) (node (node (lf 7453250302387237781643) (lf 11215841098488869093392) (lf 16443416725) (lf 3285391)) (node (lf 3691175943) (lf 31339772813337) (lf 68725987057749) (lf 9663963152)) (node (lf 6936696433977169445004) (lf 4026990640) (lf 127008828350631) (lf 1876003)) (node (lf 7046832169) (lf 7315529805) (lf 134156727894194) (lf 123159664394326))) (node (node (lf 122891) (lf 92484965266054652776169490) (lf 1777753) (lf 3211559)) (node (lf 963870385950048390) (lf 136901614297257) (lf 1135030266232471708) (lf 85772107743256)) (node (lf 123156108116120) (lf 1876173) (lf 1925227) (lf 11677491246)) (node (lf 58827831877675) (lf 1712209) (lf 136905641320629) (lf 16643981402))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x922424c3b50705 0x125c38b484b80ee 0x202c24b871a909b 0x4c40b6484f907e) (w 0x214e3ff87c510a3 0x201a42ac0b9064d 0xc9a426c831109a 0x4c43db4857823e)) (q (w 0x216e253838290b3 0x19e242ec2f50c41 0xdd40ca869f0d66 0x21860f282d290bf) (w 0xb4a431c2db05a5 0x5ba432c0e90522 0x6d412348678262 0x21ae14782d290d3))) (q (q (w 0x1cf2436c28f0649 0x1cf2437c7fb09aa 0x3bc23d4871866a 0x20b40e187a890e7) (w 0x21de101824890eb 0x21e60c68293001d 0x19c4344c6d70d11 0xafa43dc1950502)) (q (w 0xcdc1b0487d85ce 0x2206159861090ff 0x220e1d783b508f5 0xa5242bc32f10ad) (w 0x8c432548858556 0xcdc1b14887845e 0x199c36a86689113 0x1ac436a869a8ccf)))) (q (q (q (w 0x18ca274c4e906ea 0xd4c19346698952 0x22363aa800e9117 0x1472447c2fd0225) (w 0x1d640074891881e 0x224e3bc800e8eb3 0x3a3aec75d001d 0x13b41c1474f8e9e)) (q (w 0x127442d489589e2 0x15041ac864a893b 0x216e0d281a70a7e 0x4fe0a08009027d) (w 0x19220a0c26d0635 0x3a44bc53f0a82 0xb9c3f6474b8e96 0x121c3d648998f36))) (q (q (w 0x203a44dc79f0f36 0x19ca44ec79f05ce 0x1a460ca86910db2 0x1a2a44fc30105a5) (w 0x197e33b82830cbe 0x1d563f187550351 0x192a450c69706e9 0x6a2451c53f0a82)) (q (w 0x19ea3bcc8290ef2 0x18ba332c1950cca 0x15042ef467b8bf6 0xc92453c53b114b) (w 0x22ae19388a980b6 0x22b60c4818d05b1 0x18aa457c5fb0bbd 0x15b43f248b18bf6))))) (q (q (q (q (w 0x10943fb48b38fd2 0xcd43a148b5905e 0xd1c1b248b7866e 0x1ef419a87389173) (w 0x1c9c1a387949177 0x208c34882f6917b 0x1a463a3800e85ef 0x20223a3c8ad001d)) (q (w 0x4943f848ad8a42 0x15042ee48bf8e66 0x10d423b48c18a76 0x73e0c481ce886b) (w 0x230e29e85410c59 0x2316074828d05a5 0x231e3c084870f25 0x1ccc40884dd0fe1))) (q (q (w 0x232e101831c9193 0x9641b348cd867a 0x14c02b809a919f 0x9a60f5826891a3) (w 0x234e3ce81b50fed 0xc9a2d7c53f0b5d 0x195246ac2ab0562 0x433888d78dae)) (q (w 0x7f410288d9832a 0x2376101824c91b7 0x246fc2e71071 0x174232ac6570caa) (w 0xcbc1b146578bd2 0xb94173871e91c3 0x1f14101879291c7 0x239e173877a91cb)))) (q (q (q (w 0x18f2474c1b50499 0x6d42a848eb8bd2 0x63c29d852c91db 0x23be17383668a5b) (w 0x179c478c32f0c99 0x23d62cf864891e7 0x183247bc4590c19 0x23e63278649056a)) (q (w 0x162a47dc2790635 0x179c32548fd8406 0x2406290858c91ff 0x193a481c1b5057d) (w 0x1b5c354490588ba 0x158c2a546a98d2e 0x242612c86f6920f 0x7e4196490b8f1e))) (q (q (w 0x11dc1d8839e921b 0x21840e7490f88fa 0xa4016847c90c3 0x244e22b83829223) (w 0x11da48ac02d08f5 0x11641c149178762 0x126424f83829233 0x247625883829237)) (q (w 0xc2a48fc26d05b1 0x16dc2964921833a 0x11441c1452d8b26 0x18cc159860e9247) (w 0x123431049258c56 0x24a61558306924f 0x18ac31781f30af5 0x24b60f281ce9257)))))) (q (q (q (q (q (w 0x3a497c86105b1 0x235c34b47038e06 0x14aa34bc3750002 0x236246bc5bb0b72) (w 0x1842137c26f04ee 0x1462498c645056a 0x3a499c47708a2 0x103c1c14197832e)) (q (w 0x18ac2a08924926b 0x24e628f85de926f 0x146249dc28f05b1 0xcb249ec51d07ce) (w 0x94c2e3493f851e 0x146c1da85189283 0x251622c86489287 0x251e20485bf0706))) (q (q (w 0xe0a295c53b0a55 0xe7201cc1a10072 0xdf4280439d8762 0x127443944ff89fe) (w 0x21ce22e85dc8a03 0x25262bc84a50c55 0x252e31581f30c5d 0x1b9248bc91708f9)) (q (w 0x197c0ca494d80ee 0xf9c1f6809e8cbf 0xf8c115885e929f 0x18fc17782f3089a) (w 0xd8c0a381490c7a 0xf8e06a816c8457 0x1882226c28f0bc9 0x134c26249518bd2)))) (q (q (q (w 0xf0c1e4869692a7 0xd1c092822a92ab 0x255e1a383628457 0x256615785d90c19) (w 0x145c28c81790831 0x174a4adc37d06f2 0x13224aec58d062a 0x107434b495f8262)) (q (w 0x12b41c14961884e 0x12ac48e49638966 0x24d62048934923b 0x25961e381250991) (w 0xc924b3c3c70b19 0x5ba4b4c2af056a 0x48c0b6496b80f2 0x28400f803c92db))) (q (q (w 0x134c264401f814a 0x25c6044816e92df 0xb024b9c28f0bbd 0x4940b6497584da) (w 0x25e6193877c92ef 0xb024bdc07902e1 0x1354285497d85b6 0x2606071816c92ff)) (q (w 0x143a4c1c219127d 0x125c28549858806 0x2626266850a930f 0x5c24c5c1e3039d) (w 0xe34235498d80de 0x2646273850a931f 0x1c9a4c9c0b9125d 0x13543ca899586a6))))) (q (q (q (q (w 0x134c285499789a6 0x1a8635083749333 0x5b24cdc1170e09 0x3c4382499d823e) (w 0x268606982c0933f 0xfda2e2c5c50c55 0x38c0b849a387fe 0xc6a4d3c079134b)) (q (w 0xe7c23a49a9867a 0x26b619e87269357 0x11da4d7c9990f09 0x26824d8c4750056) (w 0xb024d9c77b05d6 0x26c44d549b581c6 0x26de250892a9357 0x73a4dcc4a10a2d))) (q (q (w 0xb4416989bb8052 0x26fe098831e937b 0xb44169819f1375 0x241e48386329377) (w 0x24aa4e0c131098d 0x16c43c749c388a6 0xe0c48e89c2938b 0x271e1c684669387)) (q (w 0x177a4e4c0bd05a5 0xdd24e5c5ff050e 0xad4193469b8d36 0x273e2b6862a939b) (w 0x19224e8c4530c55 0x12844d549d38bf6 0x275e31482d293ab 0x143223cc38508f1)))) (q (q (q (w 0x11fc28549d989a6 0x18f24eec4cd13b7 0x7a42bd49df917a 0x27862f3863c83d3) (w 0x1c1234fc69f06e9 0xabc30849e385ea 0xd8a4f2c5dd0bca 0x11fc30e49e785ea)) (q (w 0x15440ec856a93d3 0x26543be41d98a96 0xfea4cac131024a 0x1aa41ba49eb80f2) (w 0x27b6257862e8d53 0x143a4f7c1270991 0x12644d549f187fe 0x239c17a899e93e7))) (q (q (w 0x27d62768648933f 0x133426986490f29 0x27e6266850c93ef 0x14724fdc127098d) (w 0xfda4fec51b08ae 0xcdc18c49ff871a 0x280e08f84c69403 0x1334502c125098d)) (q (w 0x25aa503c4f30e4e 0xe141fd4a09824a 0x282e0b880cd08f6 0x282a506c2e506cd) (w 0xc743be4a0b80f2 0x14ae0c7852a941f 0x73214cc18d0531 0x150430441cd8312))))))) (q (q (q (q (q (q (w 0x18362a0860c8c13 0x14ba307c5410c1d 0x63414b452f831e 0x86e0c5821a852f) (w 0x182a0e8c18903a1 0x63414a460b8a82 0x22062a08880852b 0x16b2308c5410c21)) (q (w 0x14f42bd45ad8a7e 0x15f629e857c8af7 0x23da442c18d1109 0x63c46b48f78a82) (w 0x25662a0895891af 0x82a498c45d1261 0x14d42b4420b8306 0x17de29c85f68ad3))) (q (q (w 0xf3a1c9c3690725 0x60c10643cf86d6 0x15ae29a856a841b 0x17d22fcc5390bf1) (w 0x61414145f58a72 0xa060c282808507 0x6ea13fc18504fd 0x14dc2ce41bb8302)) (q (w 0x166e29b859a8b3b 0x10b2218c36d0861 0xdb4217442d86da 0x8260c18208885f) (w 0x14920dec1810379 0x61c2914525830e 0x149e0c385268a47 0xbda43dc18510f5)))) (q (q (q (w 0x13bc4ad42f78ee6 0x236e0c188da92b7 0x251a4aac36b12a9 0xdb44b045118a22) (w 0x19863308000928f 0x2331c6630001 0x196c00046598cb2 0x632e80008cb7)) (q (w 0x65232ec6710329 0x19d40ca46718ce6 0x19d633b81948ce7 0xdd20cac6790329) (w 0x1a741ba46778d32 0x19e636b86b486eb 0x19f2335c6d70cd5 0x1b5c340467d8dae))) (q (q (w 0x196636c86588d03 0x19da338c6d90ce1 0x1b5435f46778db2 0x196e36a865a8d33) (w 0x1a6a339c6d50ce5 0x1b34360469b8daa 0x636680008d3b 0xdd233ac6cd0ce9)) (q (w 0x1acc35643758d9a 0x198635986608d5b 0x1a3a34fc6b30d3d 0x1a54331468f8d2a) (w 0x6260c4800e8cc7 0x3a0cdc19b001d 0x62c007418f831e 0x6360c6800e8317))))) (q (q (q (q (w 0x3a0ccc199001d 0x1d8400746958ea2 0x1ad63b2800e8d67 0x3a35fc771001d) (w 0x1c9400746c18eda 0x1b563ba800e8d9b 0x3a36bc769001d 0x1c0d4400f8dc2)) (q (w 0x2e00581a8800f 0x1492006c00d0351 0xdbc29141a986de 0x14961b785268a47) (w 0x148a0d4c5330351 0x14cc29245238a66 0x149e29d852e8a4b 0x2562297c53b11ad))) (q (q (w 0x150449846d988a6 0x144620785108dc3 0x132c236816b07f9 0x1d461e389fe8e4b) (w 0x1e343c187618f02 0x145c4d5878b07fe 0x14ac2ee845908ba 0x1d443c64765938a)) (q (w 0xe0c2198781138a 0x145c1ff878b0f12 0xe0c3b28451089e 0x1d423b2c7830f12) (w 0x49c4d4476987fe 0x1dc616488848edb 0x1dd64e2852b0bb9 0x63246bc021039d)))) (q (q (q (w 0xf8a498c00b000e 0x5dc38289598262 0x26a6204878e92c3 0x106c4d48a070a2d) (w 0x4c41e384ca93ff 0x284619a8362940f 0x281c3be4a1385ea 0x1c1413689b3051e)) (q (w 0x30c21d89ff0946 0x27143c6852b0bbe 0x106c3c1876506fa 0xbd44ab49b38eea) (w 0x26ce4d9879293ff 0x13cc4b087690a35 0x13123b6c76d0e4e 0x28562668961878e))) (q (q (w 0x24ac20d84090a2e 0x27143c687650f12 0x35c497877a942f 0x1405e80c308d2) (w 0x12d43c0843b0e0a 0x106c50b847f0942 0x1d941be89b30eea 0x30c2ef47758f06)) (q (w 0x26a428b49b38876 0x1e244f284f1142f 0x27143b2852b06fa 0x286e12983649433) (w 0xcbc30e85630b8e 0x26a43c785a50c9e 0x14ac3c489e509e2 0x179c4e2876506fa)))))) (q (q (q (q (q (w 0x1dd450c847f0f26 0x15942b3885e9433 0x287e1a3863c943b 0x179c26684f30e4e) (w 0x1dd450c85fb0f2a 0x26ac3b04a218eca 0x1e2c510851707fe 0x1d864e2878d0f06)) (q (w 0x6541e685990b0d 0x15241c5869f128e 0x10740eb82df0372 0x11a416082c508d6) (w 0x1df4147877b01ae 0x12d43c087050eda 0x9b43b0847f0942 0x1d143bf87870bca))) (q (q (w 0x1d941ea878b0a56 0x1e544e2878d0f06 0xb7e3ba8a190bf6 0x133427989ad0c79) (w 0x68c02d821a8a93 0x1b843088327064a 0x2f44974761912a 0x8bc1ad476d800a)) (q (w 0x286602d813c935b 0x2886193822f0435 0x240608a23865a 0x1d863c48760944b) (w 0x1d842a4c5490ef9 0xdf43c488950f2a 0x285c2ec85e7138a 0x1d863b2877505be)))) (q (q (q (w 0x289e31e8857098d 0x13343ca841b0f06 0x17ec50b87950a92 0x17642f387650ec2) (w 0x239a2a4c77505be 0x11bc31082db05a6 0xdf423f8a250876 0x15243c982df0bb2)) (q (w 0x1d944e287750bce 0x239e20d8a068ec3 0x1e343c187610efa 0x1dea3b0c2df138a) (w 0x1c1423480d70eda 0x128425a87810876 0x17642a4847f0ec2 0x1d941be82df0836))) (q (q (w 0x198434642df8eea 0xcd4091831a8a93 0x1d9606a84688ec3 0x11fc25a87758e0a) (w 0x21ce2288872942f 0x28962ef84530bc9 0xb7c514c5b30f1d 0x28ae1c283f685bf)) (q (w 0x1934516c2370b59 0x198a4fac9f5145f 0x28c60b880e101b6 0x273a519c3450cc9) (w 0x13744b24a358bfa 0x259251cc727146f 0x10ea51dc727099a 0x3544bd4a3d817a))))) (q (q (q (q (w 0x5dc0bc87050dc6 0x2906455821a947f 0x102c521c1790a35 0x77c3324a4589e6) (w 0x29261298366948f 0x1a42525c6630d5d 0x1a46005800d000e 0xf8a526c41b0bc1)) (q (w 0x9b449c4a4f824a 0x294613688629273 0x24fa529c1e305a1 0x11f2510c28f1442) (w 0xe441fd4a55886e 0x10ac4aa407580ea 0x16c43b4878c94af 0x1da63c589ab0f02))) (q (q (w 0x17a427784cd13bd 0x13b43ca82df0f22 0x277e3c987890706 0x24aa502c4251409) (w 0x1e241c1845d08ae 0x25843c64a5993be 0x11d252dc4250b6e 0x18ac52d87810aaa)) (q (w 0x114422b84cd14b2 0x1e241c1878308ba 0x15564ef82df0f22 0x1e4450289d50f01) (w 0x1e0c22884cd05be 0x15544e784ef0e4e 0x1e241c1845d08ae 0xcf431e455593be)))) (q (q (q (w 0x17342c08638867b 0x172c31e49df898a 0x289c13685d08b97 0x4c452dc77d14b3) (w 0x1e442f48425098e 0x12343b24a5d85be 0x146452fc1770e0a 0x1e5452e84dd0e4e)) (q (w 0x1e4421287930aaa 0x293c3824a5d85be 0x131a530c41902f6 0x117c0b14a63884a) (w 0x2654092864d0e4e 0x122c2334a65823e 0x36c07083f512aa 0x299e265816d02de))) (q (q (w 0x11043a2878714ca 0x4945334a65884a 0x299452f8a698e4e 0x11043a2878714ba) (w 0x1e4c2aa87890706 0x297616f8791084a 0xcbc45e84530c99 0x5b4066836308ee)) (q (w 0x5ec382812505ea 0xe0c4ad84190e4e 0x155428c85170f12 0x17a426e8a1e94cb) (w 0x29b6066816c94d7 0x1e4a537c3530c99 0x297652e878114ca 0xb6c4cf82f51335)))))))) (q (q (q (q (q (q (q (w 0x29962aa85189337 0x1d92538c2f512a1 0x12b4382876588fe 0xe0c24c8781084a) (w 0x297416f87910f12 0x29ce470864c94bb 0x1e443c084250ec9 0x29cc3ca476585be)) (q (w 0x12b43b2870494eb 0x1e241c18a650932 0x29a60bb8a688ecb 0x1d143c3848d0e0a) (w 0x1d143c38a6894ef 0x1dd62128a770eea 0x1e54534c5e90b99 0x148420d84530c92))) (q (q (w 0x16fc3c6878b1356 0xb7c3c885b10b66 0x4940b74a778a2e 0x166c34f86c894f3) (w 0x16cc4d546c98452 0x19c435e856894f7 0x1dd453b878094fb 0x15543c483830882)) (q (w 0x29d23bac2df0f22 0x29d638282f514e2 0x1dd423f84ad08b2 0x1e241c18a5d0eca) (w 0xb7c3c887930aaa 0x1dd653682d28ecb 0x1e0a52ec11f12d5 0x137419e47658eca)))) (q (q (q (w 0x1d942558a64867b 0x1062532c7890706 0x1da253bc5170b62 0x16cc2e1862b08a6) (w 0xe0c25585170832 0x170c4e847698f12 0x275453087808b87 0x16dc0bc89c30e4e)) (q (w 0x145c5328a770b62 0x1e241c184ab0aaa 0x255a4e1c7830eca 0x5e451c49d185b6) (w 0x29943b285550ed2 0x19342e28a2c8ed3 0x1da43ca86050c92 0x1d9425585550a2e))) (q (q (w 0x270c3c687890706 0x28bc32445558f06 0x11da3b4c6050ecb 0x179c31749c38836) (w 0xd92516c63d05b6 0x13742634a2f866e 0x30c3b64a39824a 0x29864b2878c8edb)) (q (w 0x22543938a6b0f29 0x1e0c2aa878909e6 0x1552532c2df0f22 0x136426349a99352) (w 0x183226cc12514ce 0x13643934a67856a 0x145a535c42514be 0x29963c98a651352))))) (q (q (q (q (w 0x29de08f826d064d 0x13342f4833d14b5 0x1c1252dc4f30e4e 0x1e04538c4a314e2) (w 0x296e23f8a5b084a 0x155452d89a90a35 0x26a63c982df0f22 0x296e3248a670c9d)) (q (w 0x155427883e90a35 0x13c416f837d14b6 0x1e0c4d487950aaa 0x88c2ce49a994ca) (w 0x16c43c64a678b0e 0x1a463c4869094ff 0x2582354c6a9085d 0x265c3274a818836))) (q (q (w 0x641c94997899a 0x2a0e2d9878a8727 0xf1c2ca85870a42 0x15a2542c59f0f1a) (w 0x2a1e310861d03c2 0x2a261e385210b0d 0x2a2e2ca859f0f1a 0x117c197899b06c5)) (q (w 0x1e4c4fb8a5b0c9e 0x13e41c1499b899a 0x1c9c3278a8d89ee 0x26563c48125132a) (w 0x1b2a547c41b0989 0x115c4a24a918cca 0x2a4e1328690928b 0x296a54ac9db0f09)))) (q (q (q (w 0x25742654a97928a 0xfdc351839292bb 0x124c283867707f2 0x1a8e20d84748727) (w 0x11ec23a80bd0879 0x2a6e4e2878c9533 0x198a2cdc6c70b35 0xe1409783fd010a)) (q (w 0x13243a2877f08ea 0x2584215841b078e 0x2a6c28684010d42 0x11fc4638493091e) (w 0x142c3c9877f0f0e 0x1e341e38392953b 0x1dfc3c3859f1516 0x134c3ca84cf09a2))) (q (q (w 0x1e44334a8b890e 0x5d43be86e3153f 0x134c3ca899b132e 0x231c23f84d50e4e) (w 0x2a2c3c984970e0a 0x1e3c54e87930b92 0x266e5428794918f 0xde44a284531355)) (q (w 0x266c2d988f90c92 0x25163ca85c90f12 0x1094233838d1505 0x134c26689450f02) (w 0x231e463878f153a 0xdd409586ab085d 0x258428684010992 0x29fc3bf8787078e)))))) (q (q (q (q (q (w 0x1e3c2498487091e 0x25162858793118e 0xe3c235801507f9 0x1304057816c9337) (w 0x29fc09584ca94ff 0xfe41c880450cc6 0xf1c2c5839307ee 0x16543c7859f0f1a)) (q (w 0x121c26987950e8a 0x1e1c24986a10a0e 0xe4e26784d10efe 0xc7418c81330501) (w 0xbbc1738195043e 0x1a440e9836306ca 0xcbc1ab83550efa 0x1d141c9864f132e))) (q (q (w 0x1e5426a8727099a 0x1a2c34f88c709a6 0x1e1c3c9849306ea 0x251426784d10efe) (w 0x188c15285f68727 0x180421985dc94ff 0x29fe53f861c950b 0x18842fb82a906c5)) (q (w 0x5d401b811a9517 0x267c17a8705094e 0x10143718a8b05b6 0x1b3c53f854507ee) (w 0x2a141c183a106ea 0x1e3429583c70b0e 0x1e242ca859f0b4a 0x13443c8877f0f0e)))) (q (q (q (w 0x1e5426a8727099e 0x25021bac78b09a6 0x143c1b2894187fe 0xcbc2f3861d0ac6) (w 0x28a41ba864f13ee 0x1e5426687930f1e 0xe4c463894509a6 0x231e541878e86eb)) (q (w 0x16542cf858b0f19 0x265c1978a0e933f 0x251c022899f0c9e 0x266c1fb83fd0806) (w 0xe3423384bf0982 0xdd43c0878f118e 0x134426687450f0e 0xe4c4a284d30f2a))) (q (q (w 0xe4e30185de86eb 0x231e1ee83d907ed 0x119c23580af0861 0x267e201869e928b) (w 0x13aa507c2bb04fd 0x1772275c69b0d62 0x11c1e746b18836 0x5ba541c3fb07ee)) (q (w 0xf642c34a8b87e2 0xdd43c14a9d87c2 0x1a6634c86c686eb 0x86a550c39508e9) (w 0xc9a551c32d06a2 0x26ea552c64d0bb2 0x11ea4ddc6111102 0xab414b4aa78732))))) (q (q (q (q (w 0xca2554c32d0652 0x2ab610c8aab8276 0x11b2557c9350a35 0x9f44aa838d01c2) (w 0x17342e884cb0a46 0x136c26b869f0d6e 0x26a41d08131098e 0x15fc3a2877f0f0e)) (q (w 0x17a419e872714be 0x1e043c184250f2a 0x1e443c983750f0a 0x1e0c2128a06867b) (w 0x1e443c0833d0f1a 0x278c1b1433d8efa 0x24d428b84b3066e 0xdd43c287930f12))) (q (q (w 0x14ac4f246b786f2 0x13344b0841b0b66 0x1e0c3be87950d6e 0xcf416f83790f12) (w 0x16c43c683750f0a 0x16542e3433d8f1e 0xd74129863b0d6f 0x5dc2b187271172)) (q (w 0x11fc25d861d0c42 0x17a43c48aaf0a2e 0x1554204837d0f26 0x1e0c212896093c7) (w 0x16c43c689e3099a 0x1e443c083750f0a 0x11fc2598a7493c7 0x1e1420787930a2e)))) (q (q (q (w 0x133452c4a7586ea 0x1e043c1842514ea 0x18243c987910bd2 0x1e5419e89e306f2) (w 0x18260708954867b 0x27944f1c41b08cd 0x16cc3c5852b071a 0xde43c0878908fe)) (q (w 0x29d630c863c94b3 0x22f44f2841b14bd 0x1c1417a83630a56 0x2abc28b84b30b66) (w 0xde43c087930f12 0xdd43c282df081e 0x296451f851c917b 0x1e042d888bd0a06))) (q (q (w 0xb7c207837906ee 0xcf61ba8785067a 0x1e3a115c4dd0455 0x126428c433d867a) (w 0x11fc53848bd955e 0x103c2048554947f 0x1e5451f8a598a2e 0x1e4c1ba8785067a)) (q (w 0xde41d78a98947f 0x1e4451f878e94bf 0x26a424f8890947f 0xde41ca8a989353) (w 0x94c2b186b694e3 0xbd41b3861f0c72 0xde428181770e0a 0x144c28a8a6506ee))))))) (q (q (q (q (q (q (w 0xdd43c2833d1352 0x1e4c3ca87910bd2 0x297c28e4515899a 0x28fc28a878e8d6f) (w 0x127c52c878e8a2b 0xcf428a82df1353 0x1e3a51fc3750f0a 0x145416f849f1122)) (q (w 0x297e1ba8785067a 0x2584532c0cd1385 0x1e42d8878d02e2 0x1e0c28181790dc6) (w 0xb7c24f837906ee 0x297c266833d0a2a 0x1e3c1ba8785147e 0x145620d85d0867b))) (q (q (w 0xdf452d4a3f84da 0x250c28d855507d2 0x1e0424f86b694bf 0x13d43938783140a) (w 0x1e2452f84cd112a 0x1e441ba8785067a 0x1e242d288f88d6f 0x15543c7837d067a)) (q (w 0x1e0a502c3750f0a 0x1d143c3878114d6 0x1e4c3c883750f0a 0x1e1450289a90d6e) (w 0x13d451d46b786ea 0xdd43c286b70f06 0x298235bca9b067a 0x13d439384cd0b62)))) (q (q (q (w 0x1adc16f89430f06 0x1e3c19e83750f0a 0x281614782d09353 0x23ce31088f306c5) (w 0xcf43c98a3b85ea 0x2964259870508fe 0xdd43c286b705be 0x18242644a5f8f1e)) (q (w 0x49420e842702da 0x1e4c3a2878709b2 0x13d439384cd0742 0x1adc16f8a5f0f06) (w 0x136619e83750f0a 0x18260b68a65098d 0x1c9c28984cd024a 0x26a452f878309ea))) (q (q (w 0x1e0419e83750f0a 0xb6c1b1433d89b2 0x19cc341820a86eb 0x1a0e1cb847a89b3) (w 0xa6235bc5a50c91 0x26a616c82d70556 0x11b252fc2db06cd 0xe0a530c42901b6)) (q (w 0x2a9a24dc4a50936 0x12bc1c14a6581ea 0x138c28644af896e 0x29ae22e8924896f) (w 0x2ac622b83e71091 0x2ace1bc85731249 0x1a4255ac1230639 0xb2c0e64ab78562))))) (q (q (q (q (w 0x11ec2b0802903ca 0x2ae61ca8633039b 0x2aee2d183510c9d 0x2af6303834d0c99) (w 0xc9419480bf052d 0x21433186a6957f 0x29841fd8a8300fe 0x14842e646a7871a)) (q (w 0x2b0614682d89507 0x18ca561c2fb0c5d 0x2b1e2b88ac585fe 0x1552564c0350235) (w 0x1dea565c37906fa 0xc0c17d870501ae 0x1a5a566c6070c5e 0xe441c480490b2e))) (q (q (w 0x14842a5858d0b0e 0x25bc3c7856d0f16 0x1e1c4b084210856 0x1e4419e87450efe) (w 0x1e0c269878d078e 0x29ec3c74acf8ac6 0x10943c0892506f2 0xcf43c489610836)) (q (w 0x1e0c269878d0f22 0x27143c28795159e 0x2b462b6878e959f 0x10ac3314ad3867a) (w 0x1a843be895d040e 0x1e1c26884cf132e 0x16542c687450efe 0x4c4104495d8b0e)))) (q (q (q (w 0x10ac02486610d0a 0x88c4ae89610992 0x16342c383910712 0x2b4c3c585210a96) (w 0xf1c3c887450efe 0x1e143c189c50f1a 0x28aa56ac563159e 0xc3c1b14a2b87fe)) (q (w 0x179c16d85cf15af 0x265c3be862b0c66 0x14842c3858d0b2a 0xf1c3c88a290f16) (w 0x1e143c189c50f1a 0x265e56a833d159e 0x9b418a832d0ef9 0x7e431585e70b9e))) (q (q (w 0x1484264858d023e 0x2b544cb8a290f16 0x1e341e38791067a 0x249218ac783138a) (w 0x2b2c19e878915a2 0x2a643c04925862a 0x24da4cbc385071a 0x14844cb854b0ac6)) (q (w 0x1e343c889250f16 0xc54565833d138a 0x1df45668850924b 0x1a444dc8abd0f02) (w 0x132a348c5ab07d2 0xf1c3c88425132a 0x24943c189c50f1a 0x26e45158a98926f)))))) (q (q (q (q (q (w 0xcf434889370f02 0x1e0c4e2878d078e 0x249444a85551596 0x15c42b783150f12) (w 0xc444bc4691867a 0x47c1368363065e 0x179c21284cb0ba2 0x1e4431982db0c56)) (q (w 0x1e343c183c70d22 0x26e249bc33d138a 0x73444a83851346 0x1e2449b878114e2) (w 0x27143c683c70a4e 0x1a4431989250f06 0x1672348c33d062a 0xf7c11181d90d32))) (q (q (w 0x152c2c3858d0756 0x1e2c290899707ee 0x2b2c49286350d22 0x27143c683c7062a) (w 0x1e0c19e86130f0e 0x108452b41d98f22 0x76423f8998862b 0x271a348c7830f0a)) (q (w 0x2a540ec4699884a 0xe441c4895c924b 0x25721c4c521078e 0xff42a88403002e) (w 0x1e54492838907ee 0x1e341e385210d22 0x1e14514878b138a 0x285a1c4c7910f06)))) (q (q (q (w 0xe242508781084a 0x1e0c3c881d9067a 0xe264eb85de83b3 0xc92348c5ff1585) (w 0x171a492c28f0426 0x8dc326493784ca 0x1c14244850a92bb 0x134c19e86330602)) (q (w 0x2656147832692f3 0x265e3c1847f135d 0x14ac1c689e30bb9 0xa2c2f049a38f16) (w 0x265c3ca49d78bfe 0x2a542668a72932f 0x17ec569862d05b6 0x278e0ec8997067a))) (q (q (w 0x25844fb85a50b79 0x278c29585dd0836 0x17ec3c287890936 0x1e340ec8997067a) (w 0x278c4d149f7938a 0x17ec23f89f70f02 0x27140ec8997067a 0xe941fb49978f06)) (q (w 0x110c05986a90806 0x1ac44b049a392de 0x278e3c686b18a56 0x7644fbc78f0b62) (w 0x1e54514878509a6 0xf1c4d18960942f 0xe0c1ea85b10f1a 0x285c2fe878f0ae6))))) (q (q (q (q (w 0x17243bf87870f12 0x1e14269833d03b2 0x1aa23c4c795135e 0x14241fb8443074a) (w 0x1b8c0f58a929347 0x268c1ff84050b8e 0x25842cb896f0166 0x1e3c2d8878d078e)) (q (w 0x179c2ff86390b2a 0x1e1c3c4862b0c66 0xcf40ec85c90efe 0x1e143ca84d3132e) (w 0x10c00b86968dc7 0x107421384030802 0x25843a8896f07fa 0x5e1c684d3078e))) (q (q (w 0x1e2c1c6854f1536 0x1dfc3c3856315a6 0xafa3a8c7850e8a 0x5c2f2878984da) (w 0x1dec2d9878b0a56 0x1e3c319897905b6 0x27143c689610836 0x7643a2877f0f0e)) (q (w 0x1e142698997067a 0x5e3ca86e30ea2 0x1e0a371c34106c5 0xd4c27e4017802e) (w 0x1d162fd89d30c96 0x278a3a8c5a70c95 0x17ec315878f0ada 0xcf400b81d9132e)))) (q (q (q (w 0x1e163c785b10f06 0x274c3268237156d 0x252c3178785099a 0x7644cb80170bf6) (w 0x26cc2ee4017867a 0x1c9e4ab87268f0b 0x26f23c3c0ab0cc1 0x26843bd478b851e)) (q (w 0x1df4193826d051e 0x564382863d066e 0x5c0ec8177029a 0xb6c52c88910e4e) (w 0x15cc31586330bce 0x76416f84b10f1e 0x1c9e3ca833d002e 0x1e3c16f84b114b1))) (q (q (w 0x5c0ec8727099a 0x27dc3c14727867a 0x1c9c2fd862b0ade 0x76400b82df0962) (w 0xedc28b84cd067a 0x12c439385fb0c56 0xcf40ec801705be 0x7660f7857a802f)) (q (w 0x97e12f86710d0d 0x18aa19ec7690705 0x168452d4687876e 0x3340b847278706) (w 0x1df620d847c8ed3 0x15323c6c37909f9 0x21ea3cac5670362 0x1b442fa4979853a))))))))) (q (q (q (q (q (q (q (q (w 0x106c4a945f58d3e 0xaa422485f4932f 0x10dc07984769347 0x18fc4d18638935f) (w 0xddc1be84b89347 0x271607188509367 0xa524f1c3bb0971 0xa4c19649f7855a)) (q (w 0x248e1f28922942f 0x1632514c68b04fd 0x113c21e4a2b840e 0xdf42d28a5a94af) (w 0x15c4182863294b3 0x2a4e1be85ac94b7 0x119a54ac42508d1 0x21e41934a9b884a))) (q (q (w 0x1c9e44a8726956f 0x2af613f868f0d41 0x181c31742a18542 0x146c25888949587) (w 0x11643074acb8a3a 0x2f40c44acd8c5a 0x8541944acf8052 0x2b4e0fc824895a3)) (q (w 0xd9256ac4a308f5 0xbd43d64ad9866a 0x2b7602d818a95b7 0x21ea56fc3470f5d) (w 0x4b43314ae18162 0xbbc3714ae38252 0xd8c152863c95cb 0x95c32e4ae78682)))) (q (q (q (w 0x4bc3304ae984aa 0x13bc1c14aeb8256 0x2bbe28b8aed89e6 0xd8a578c3df0b39) (w 0x652579c33105da 0x1d2a57ac25504ae 0x1d2e3d1800d0016 0x13cc2788adf0e51)) (q (w 0x1d2e003874a95bf 0x2bde22c844f0bb9 0x10ea57cc3530c9d 0xab43264afb889e) (w 0x28f62278a3c95fb 0xc9a3a5c7a30e95 0x2dc0b44aff8526 0xef400f40b782ca))) (q (q (w 0x193a00fc0a503ea 0x177a580c233046a 0xc92581c28b0bfe 0x1c42582c329017e) (w 0x2c1e172889d0952 0x18aa584c1ab0495 0x16542c44a6b94d6 0x2c362f386309617)) (q (w 0x11ea14bc2af052d 0x632587c475159e 0xabc14a4b118176 0x18ea589c5e50bba) (w 0x88446c4b158b32 0x2aa610a8aa8962f 0x1e7a58cc203048d 0x147c2c64b07960e))))) (q (q (q (q (w 0x79414c82d29637 0x2c764d481cf033e 0x2c7e0db81af11b1 0x193432583eb09f9) (w 0x2c8e46188249643 0x2362592c279057d 0x11ea593c36f0a66 0xc62594c3bb0766)) (q (w 0xac41834b2b847e 0xc9a596c62f1296 0x123442e4aa39546 0x2cbe0da880690bb) (w 0x193a598c1ab048d 0x6ac48f4b338b56 0x2cd629087f8923f 0x173a59bc45d0c5d))) (q (q (w 0x17ec4b94b398a42 0x164c19082949677 0x192432583e5055a 0x126c3c24b3d8b42) (w 0x177c2ee80c3167a 0xc1a59fcaf70bf6 0xa543c287450946 0x69c0d0853f1646)) (q (w 0x2cf43098af7167e 0x17ec2ef85dd0186 0x168c1a8864a967b 0x2214155853d1262) (w 0x2cf4317894b0c56 0x17ec2ef85dd0186 0x2cfe03d8170967b 0x202a5a0c38d07f5)))) (q (q (q (w 0x2d0e42087fb1332 0x34c5a2c08902e1 0x2d263cf8711168f 0x2d0a597cb2f0f3d) (w 0x11fc59e87850942 0x38c2344b4b95ee 0x2d3e037816e969b 0x5a5a8c0891349)) (q (w 0x2d564168b539206 0x2d5e3e081230e79 0x5a5a5c5b11695 0x5342814b5992e2) (w 0x5a5adc5170a3a 0x3342dc8b5d968a 0x16c42db892b1652 0x2d7e5a5862b0a7a))) (q (q (w 0xff25b0c0cd1689 0x2d964168b63871a 0x24ac1bc8b5f0f09 0x18ac29e85b10b6e) (w 0x19843424b4b9696 0x1c35f4b5f8412 0x1d3a5b3c8210016 0x2da63dd800b000e)) (q (w 0x74612885bb03a1 0x18325b4c00d16d1 0x2dae327864b08ba 0x2db62ef8a251101) (w 0xc925b7c4050a19 0x3042f04b718562 0x2dd61a88abe96e7 0x18325bbc4510875)))))) (q (q (q (q (q (w 0x16d42d64905920a 0x1934325821b07d6 0x25743244b79910e 0x15842db852692bb) (w 0xaae1558b7096f7 0x2dc60f581e504a1 0x1d0a305c9050c15 0xb62482c4d309aa)) (q (w 0x14bc2ef4b7d8312 0x1d0424b86fe96ff 0x1ffc24b870e9703 0x11dc31485dc9707) (w 0x2e1e2dd890e970b 0xfe25c4c3c707ed 0x71c16c4b8b878e 0x1cc42738800971b))) (q (q (w 0x28744194905920a 0x14d42f485ed0eee 0x2e4602b8328971f 0x2e4e2d885b30a55) (w 0x2e5628c893d0a05 0x1e925cbc5fb0c95 0xfac2d64b998a42 0x29362f38a4c9737)) (q (w 0x2e761bb83790a05 0x2bfa464c9051191 0x2e6c3264b7396e6 0x11fc28c4b9b8c96) (w 0x11dc4d880f6973f 0x102c20883829743 0x18bc1dd81e89747 0x7a43194ba58c5a)))) (q (q (q (w 0x2e94307845906f2 0x2ea62438620974f 0x283a5d5c0370229 0x171a507c29d015a) (w 0x16cc2be4bad8ae6 0x7ac2e34baf8b8e 0x2ece49a85169763 0x13225dac59f0c95)) (q (w 0x104c1c14bb7878e 0x2a64002839e9773 0xd543264bbb887a 0x2efe1018588977b) (w 0xe0a5e0c6890cb9 0x14842a84bc38ade 0x1f142468708978b 0x121c2468710978f))) (q (q (w 0x1c7c244880e9793 0x125c3864bc99792 0xdf420c4bcb8fbe 0x106c2f24bcd86f2) (w 0x2f245e587ec979f 0x2f2e1e3883a9793 0x2f4623a83b31355 0x2f4e38e84891019)) (q (w 0xb5c16880bb0531 0x2f5e1ff851697ab 0xdf427685ad0ca5 0xddc4b188908b5b) (w 0x11d41d9863297b3 0x2f76144832697b7 0x4725efc91b0a39 0x1f43314be18192))))) (q (q (q (q (w 0x11bc51e4be38d42 0x7a629e81e8947b 0x2e32498c00d1261 0xdec5594b8d81ea) (w 0x2c9e0c38b269567 0x27925edc4a517b5 0xdb435449e59182 0x17d629c85f48d53)) (q (w 0x2e925afc18316bd 0x60458f4ba59186 0x287629a8a1c963f 0x23a5c7c5eb171d) (w 0x3f2046c08d0006 0x2dca047c0fb000a 0x2455440fb8526 0x101403d83fa81fb))) (q (q (w 0x1eec5b44aa9871a 0x289430885de96d3 0x2f960e389a896e7 0x153a5f3c5210a99) (w 0x140e74be9871a 0xe3441942998532 0x2fb61cf847a97d7 0x145a5f7c0c10bc9)) (q (w 0xde41be84510832 0x2fce2ae85de97e3 0x5a25fac38b128d 0x2a543ef4bf78192) (w 0x1fba5fcc80d0fe2 0x11da5fdc7eb0bd2 0xef401e4bfd88a6 0x2ffe07882d2877b)))) (q (q (q (w 0x193a5b6c28f16d9 0x70c2954c018b4e 0x300e1478a0516e6 0x1732486c11f1219) (w 0x182c3a84c05884a 0x13cc48d460b8b4e 0x1e2c0f18a04980f 0x944163832483c7)) (q (w 0x2c006818e9813 0x24c2605c53b000e 0x114c3074c0d850a 0x21042f4883c8c1f) (w 0x1a4e33a8692981f 0x4f2608c5e90f59 0x304e582832900ba 0x198a60ac5d91741))) (q (q (w 0xd3c1944c1781a2 0xb4a60cc32d181a 0x306e1478a050052 0xa40e08c0d05a5) (w 0xc2e080830a983b 0x11dc23e83b11225 0x307e27a813c9227 0x2e6c5b58a930c19)) (q (w 0x18ca610c2b31527 0xcb21dac3b7076a 0x8d45b54c238172 0x3cc1694c259526) (w 0xb5c0e18c0c984f 0x293431e4c2985a6 0xbfc6054a4d898e 0xd341934c2b85f6))))))) (q (q (q (q (q (q (w 0x27364e68972985b 0x1c0a617c3070c5d 0x1c38a800b001a 0x83c5824c318e2a) (w 0x34003818a9867 0xb4c15881e5186b 0x48c3984c3785b2 0x30ee0b788671873)) (q (w 0x1fc261ec5fb0c59 0x4c461c4c3f878e 0x31061e3895e9873 0x310e07180d30e19) (w 0x31163db89870e11 0x261e40689870e39 0x1b343ae84d50eb1 0x34003875c8d9b))) (q (q (w 0x3543d9475d8016 0x3543cd4c478e12 0x1c5a624cc430e0e 0x3a625c1b501a6) (w 0x20143ae400f8016 0x3400386b48ebb 0x2d9a626c8150016 0x6d41254b67801a)) (q (w 0x1eb40da8830989f 0x314e04483fc98a3 0x38c1614c55871a 0x91c0228b1698af) (w 0x179c49c4c598496 0x24e630f887d0a9a 0x91a1c9c28b0725 0xb941b14c5b83f2)))) (q (q (q (w 0x317e60e82d698bb 0x652630c2770589 0xa9629c81d7054a 0x13ea631cb6105a5) (w 0x31960b1815f00d6 0x18aa633c07d0cc1 0x20aa634c5410a7a 0xfec1fc838d078e)) (q (w 0x31b60f5826a98d7 0x28404e81ed04d5 0x9ae14785e083db 0x31be29785910435) (w 0x592490c1a31241 0x1dc0b74c71899a 0x1dc3744c738262 0x31de26f869e98eb))) (q (q (w 0x1a82519c3411465 0x25a263cc4e309be 0x28145b98acf0432 0x25cc147844d10d6) (w 0x124c4c2486b96da 0x31de2718c7698f7 0x31f60e580ed05ad 0x22325eec13917b9)) (q (w 0x2cc3544c7f8272 0x2f765ee888c9903 0x142a641c139064d 0x10ba53ac36314ea) (w 0x4b432a4c858886 0x322625a862e990f 0x2e8a2cdc6730b35 0x19ce28e851909de))))) (q (q (q (q (w 0x1fa2645ca4512c6 0xaec0b64c8d8b6a 0x289421d4c8f8636 0x6ac1624c918bca) (w 0x32565d1851c9927 0x3fa64bc0df0ca9 0x81c18e4c99818e 0x32764b586e89937)) (q (w 0xb021afc32f06bd 0x32860b68c9f8622 0x17e2651c4d513f5 0x179c28a4ca5888e) (w 0x2abc25585188a2b 0x329e09a831e8957 0x193222dc45b02d1 0x12b45d14ca988b2))) (q (q (w 0x1932655c5190a36 0x37c0b84cad8bf6 0x4b432a8083195f 0xd946478ae90252) (w 0xb741b14cb186c6 0x2241244cb19962 0x1f843e48cb09967 0x1e04658c79b0ea6)) (q (w 0x32343d987ef066e 0x15441d3856a996b 0xaf40b84cb78a9a 0xba40d682be9973) (w 0x321e0948c869977 0x36464b4cbd8cba 0x14262498508992f 0x25f265fc2030631)))) (q (q (q (w 0x13cc48e4cc1819a 0x1472661c51b0a3a 0x32c43d94cc5882a 0x174a658cc8d0f02) (w 0x148c652c5cf194a 0x197433286790da6 0x9ba663c2e305ba 0x91c00a825700fa)) (q (w 0x21f4161830f049a 0x332e19981b51993 0x1d4c3f087c91991 0xf6c2ce4cc98666) (w 0x1f9c666c58d0b12 0x1994365830f0b6e 0xcc43a983330fc2 0xc7c0258786999f))) (q (q (w 0x16dc3f382030b1a 0x19e40d48ccf0582 0x6cc0d681950cba 0xcc419985c91992) (w 0x1fb444c8ccb0fca 0x1e0465a86351962 0x1d4c3d9879b191a 0x329a0d4c7c90fc2)) (q (w 0x2bc21686610402 0x1ab42e785d30bd6 0x80c643831e8f0f 0x197433c87870a46) (w 0x2c9465d81b3032a 0x6a43f582790582 0x1d4c3f087c91996 0xccc64687810f36)))))) (q (q (q (q (q (w 0x1fb43d98cb10662 0x167c3f441a99132 0x32b427b87850a56 0x1e1e2a185fb172e) (w 0x17e43ee844b098d 0x5433080af0ba2 0x92c36982010626 0xd740ca8665048e)) (q (w 0x9e459282c505c6 0x1f240da87870fd6 0xcbc31a87530fc2 0xcd439783310666) (w 0x2efc3f345f98c26 0x13dc3c2851f0a52 0x17ec5cb8cad0b2a 0x2c6466347878fca))) (q (q (w 0x9e419982bf06ba 0x4d609a87dc9633 0x4d433081330fb9 0x32942918203063e) (w 0x197433286790da6 0x2c640d981ad032a 0x17e43c387eb04f2 0x18d43a987e10f92)) (q (w 0x1cbc1988333065e 0x32c40d48613066a 0x32343c0879b0f66 0x94c1254135996a) (w 0x17e60418c668353 0xa520fdc1fb048d 0x180432642958186 0x2c662d887e88f0f)))) (q (q (q (w 0x193a521c4151485 0x10345dc4c6789ea 0x22443387dc9773 0x329e3d98c8d0f02) (w 0x32c613382650ea9 0xc7418c80b112f1 0x32d6066885092f3 0x2e965d282af174d)) (q (w 0x29225d3c5210ba5 0x3a44464cbb85b6 0x30f41dd81d8998f 0xeec54641d98cf6) (w 0x332633d8c3d195a 0x68c30382ad1735 0x188c22485f6855b 0x2a442ce45f78c3e))) (q (q (w 0x332e0ba81649523 0x19941ed86cb0b39 0x18ca667cbbf0b1a 0x181c5cd4cd193b6) (w 0x5c400d8c8699a7 0x3356044824d02de 0x199466bc6c3196d 0x336e1e387dc99b3)) (q (w 0x2bd266ec08910cd 0xf1c47e4cdf8bf2 0x338648e851891fb 0x212a655c17b1955) (w 0xb9c1b1484b84b2 0x3396173872899c7 0x1ffa2a4c5490505 0x23ba673c84709a6))))) (q (q (q (q (w 0x8545554ce984b2 0x306609d8c189557 0x34003800b16f9 0x121c4cc4b7d981a) (w 0xc9c4d6832c99d7 0x196c3378136935b 0x19be464850a826f 0x1ea2676c11f12e1)) (q (w 0x1522677c74b0aea 0xd9a2a4c1850162 0x33ce1718cf184ba 0xa7c1a4c6930691) (w 0x33d6269863c8d27 0x197267bc38d11d9 0x176c5a54cf985ba 0x12144c24cfb8bb2))) (q (q (w 0x267267ec6a1130b 0x101437b4cff819a 0x340e04480169a03 0x142a566cacd0c65) (w 0x1ac1c14d05890e 0x34266248b449a0f 0x1c1a685c0890499 0x4da56dc8e315b6)) (q (w 0x3545a24d0d8eae 0x30d60058c349a1f 0x131a688c5fb0f09 0x2c09e4d1388c6) (w 0x16943274d15801a 0x346654683831a2f 0x110c1eb808317c5 0x131c2648a790856)))) (q (q (q (w 0x1354286850b0752 0x99c4984be3824a 0xb6c4674d1b84ca 0x1bdc2cf86f49a3b) (w 0x1f4c3b38be29a3f 0x348641b873b102e 0x2df617e82f916f9 0x344e2858d1302d9)) (q (w 0xc925becb7d05a5 0x20845b34a419482 0x348e1a88c0096cf 0x349637d82e70dc9) (w 0x349e1b2836304b2 0xfea694c18905a1 0xf1c4b74d2b8112 0x34b60448a7892df))) (q (q (w 0x11fc4c84d2f8e7a 0x3406680850c9a63 0x2102699c9570e5d 0x1fea69ac73d068e) (w 0x1b1269bc73d024a 0x32e41254d398caa 0x1eba65cc259119e 0x22465c4d3b91de)) (q (w 0x34f617389569973 0x1dac40d8be31079 0x34fe39e87d50ff6 0x1a826a0c33f06c5) (w 0x1ffa272c4e509c2 0x25843e94d4394f2 0x9326a2c36d0f96 0x19926a3c1830302)))))))) (q (q (q (q (q (q (q (w 0x350c3a04d49867e 0x2c2416b4d438112 0x352e19783749613 0x2df26a6c34711d5) (w 0xb6c3194b7d981a 0x344e0988d129a9f 0x2c226a8c12302dd 0x3002584c171019a)) (q (w 0xb6c5844c0186ae 0x25161d189449aa7 0x9226aac9910e55 0x35660b78d578626) (w 0x18726adc3650112 0x2c226aec5390a6a 0xccc0ca4b099a3a 0x347634f82ef05e6))) (q (q (w 0x347e2ca88fd1a3d 0x1caa6afccdd0fe1 0x30ea6b0c7b51a5a 0x35866b08d638112) (w 0x35963ee80e30f39 0x1b226b3c12b0d2d 0x1b2631c863d07be 0x134428683d70991)) (q (w 0x1f745f1872e9ad3 0x1fac3e487e10ea6 0x31fe09d8c7e9ad7 0x4f26b6c06902c9) (w 0xd8a6b7c003000a 0x30346164d719a6a 0x7e46594c2d8016 0x35d65198c789ae7)))) (q (q (q (w 0x3e003800d001d 0x35b26bbc1310f2d 0x1dc5844d6d86ae 0x35e606481129613) (w 0x20e2694c18d1a51 0x354c1b348e591ca 0x356c00b4d538112 0x35ee06d816c9ab7)) (q (w 0x19a26bec0b10bf1 0x36061828d7f8aea 0x39a564c2fd1591 0x325c5744d838cda) (w 0x168c1ab8b969b0b 0xbe41438bfe9b0f 0x36260648116850f 0x33526c5ccdd0f89))) (q (q (w 0x3564574816f0626 0x2c22189c3310112 0x2bac6bd4b0984b2 0xb5a66ac0830bf2) (w 0x1422598c1f91662 0xc5426345098806 0x17fc31743158992 0x6d45f44d598606)) (q (w 0x36361c685509af7 0x5826c7c0450cc1 0xd2c3aa4ab19562 0x339667287409b23) (w 0x1b026c9c6c70b39 0x36560058007001a 0x1fcc3ab87cb10bd 0x206c3ea885e9b2f))))) (q (q (q (q (w 0x1bc050485f8ed6 0x235e0f388d69b33 0x366e41d84d30ff1 0x2cae13c8b2b1649) (w 0x17742ef80c31109 0x367e11a809a9b3b 0x36860da82031a15 0x1a5a6d1c3511261)) (q (w 0x100c0db8da5883e 0x2f1423383cb078a 0x121c62a8b4114c2 0x35a435043c5871a) (w 0x1f4041816b0cc6 0x26fe10189be94c3 0x2fd62348bf508d5 0x1b44350856514fd))) (q (q (w 0x142c66a8663099e 0x1f45fa80db1332 0x142a53fc4870106 0x29fe2438a7f09a2) (w 0x25925fac0cd16b9 0xf342654cd589aa 0x335439543cd825e 0x6d45f34cd58f7e)) (q (w 0x1efc63986f49b4f 0x1ef455486e698e7 0x36a615a85de9553 0x1fa26d5c8670f8d) (w 0x31cc3fc4dad81e2 0x1c3c66e870898e7 0x2c00387589b5f 0x20746ca400d801a)))) (q (q (q (w 0x36c61c6882c9b2b 0x36ce3e08cdd0ff5 0x1f12006c7f50019 0xbec5614db5892e) (w 0x3e378800e9587 0x1d0a6dacdb50e11 0x213c2854db79a5a 0x2fec31e4db98a0a)) (q (w 0x22ba6ddc7ef0fda 0x16445104dbd9262 0x14a6294886a9443 0xb5c23e802d121d) (w 0x36ae6d5880090d7 0x20026dfc57503ed 0x63a6e0c7c70262 0x20f26e1c0f301ea))) (q (q (w 0x20ea6e2c84112a2 0x5ba6e3c7c70406 0x372603e824d0092 0x1db44d4802d1639) (w 0x37166e2883e9b97 0x11dc23e83b10979 0x23dc5fe860c9b9b 0xac238839c97fb)) (q (w 0x1cac09287b4873b 0x373e01681ce88e3 0xa664de829917a9 0x20f441a8c0f1671) (w 0x25b4428873097ab 0x1c6c24487e89ba3 0x2aa655487b28913 0xa921dec1f50779)))))) (q (q (q (q (q (w 0x2ec42a42a58302 0x273614289cc90ab 0x182a4fac4ed13e9 0x113c5f8460b8346) (w 0x30de1178c3697e3 0x322a2cdc5370b35 0x1f2c6864c8b82ea 0x2a4629b8a909a1b)) (q (w 0x300a137c18504dd 0x230c5d24c03833e 0x2f661bd8bd8974b 0x20b24fac60113e9) (w 0x1f225eac83f17aa 0x374e1b487d71536 0x12ea6eac2311869 0x14b225dc51d13fa))) (q (q (w 0x2f1c3d943d387a6 0x13bc22d85189baf 0x14642568aae88b7 0x37661c687f6955f) (w 0x376e39c81270fed 0x37762a083810f09 0x1ece3d984870f6d 0x1eda514c0011451)) (q (w 0x1fba6aac7c71aaa 0x1cca6efc811090e 0x151c1234b819702 0x2e8c48d89329bc3) (w 0x2a841c1440b8816 0x2a8623f89c29267 0xfba4deca531379 0x121c405406780ce)))) (q (q (q (w 0x1f12529c83f0fd2 0x247c2a847b38f66 0x106c1c285d3123f 0x2eda6f1c47708f6) (w 0xa346134de5824e 0x379e2908de2984f 0x37326f4c84f1b89 0xa4407985e108b2)) (q (w 0x73a6e6c437135e 0xbd438d41e783ce 0x14145e48dc51bd7 0x37be282866e9bdb) (w 0x2dcc502824f12d1 0xa3c2978b7f16da 0x14ac4e68b72849f 0x24ea4e6c28f1306))) (q (q (w 0x24fa5bfc28f10c2 0x1db405c844d1442 0x93c5bf80f90012 0xcdc4f340f99bda) (w 0x21043e0871b1443 0x37a207cc0f91bdb 0x24ba6f4c5051bd6 0x27326f8c28d01e6)) (q (w 0x24bc06686c1133a 0x37a4147824f1b9a 0x3e66f680f90a0a 0x3a4462892d1581) (w 0x21044cc87fa925b 0x28cc57a83649bd3 0x31de2858c7918ee 0x3c423b8a3f125d))))) (q (q (q (q (w 0x37b60788746947f 0x303c41e8a3f14a5 0x37a423f80f90a0a 0x37ce0788de6947f) (w 0x11dc41a841b1505 0x20f452985b901e2 0x11fc51f882d181e 0x28fe07c85051bd2)) (q (w 0x2a0e0c78b6d1a51 0x2734282813b0cdd 0x24b46d684871506 0x3e451f824f16fe) (w 0x28fe2b28c768cdf 0x89c1ed81af10bd 0x17cc31f854f10fe 0x254c67a86150c32))) (q (q (w 0x20b4249848f002e 0x6be26987c1066e 0x185431f85810a95 0x16e441a895319ea) (w 0x1fec19b84d3035e 0xe14420882d0f82 0x3c423b847b0836 0x37a423f8487194e)) (q (w 0x2b0207cc0f90cde 0x32420d7c28d10c2 0x30b22c0c9830a56 0x281230ac32906a2) (w 0x15468a81bf16e2 0x21b4196834d06a2 0x1602337c28f042a 0x8446164581851e)))) (q (q (q (w 0x242c046158c2a 0x218662d83288b03 0x1bfc3878be30e39 0x2b0638987010e16) (w 0x1ce43fb8be3105d 0x2dc63b187d11026 0xca2569cad30659 0x2c441964b319662)) (q (w 0x62a5f1c0e90316 0x30b61948327051a 0x240262dc0f1198d 0x142c0b6883d0986) (w 0xc9c41a81f9051e 0x1cf41a98aad0652 0x1a82480c7fb12ee 0x198c26884cf0aca))) (q (q (w 0x33c068850b0c46 0x1f543b587fb1202 0x1c6c17a803f1036 0x20b407c8505109e) (w 0xd40ba809a9203 0x14c02b82531212 0x34fc1a983291662 0x2cc640e861505fa)) (q (w 0x2cc21e2c0890789 0x5c4808bf516fe 0x24b438d490181f2 0x1b04616832f13ce) (w 0x3344bb49019202 0x1cf43fd8d3f16fe 0x34fa598c0170276 0x1b0405c813916fe))))))) (q (q (q (q (q (q (w 0x240600b89011662 0x2cc606381750225 0x11fc2438477194d 0x262c0f3809e998f) (w 0x24046d98016813f 0x142c20d8cc69203 0x262e39e886f1946 0x2e0a4c6c98d04a1)) (q (w 0x3340788db510a2 0x34fe21985e09947 0xc2a381cded0e05 0x1c0c69481970336) (w 0x5433580e68337 0x35a453c816d1142 0xc2e3ee87e10e5e 0x142a335c3531859))) (q (q (w 0x1da2381c50514a6 0x94416b8d2980de 0xd8c1b282db04a6 0xca430a832f037e) (w 0x21443fd4dad842a 0x1f026dac7c1019a 0x33f24c5c7fb1316 0x33f600a80db0cc6)) (q (w 0x2bcc31183331439 0xd9a6f4c2f513ce 0x25420383651a3a 0x3241318d94812b) (w 0x5d40b08d6d0142 0x1c6c04a86f700c6 0x133426783ff1bd2 0x1f543b5850b0a1e)))) (q (q (q (w 0x152a203c06f1036 0xcc41058a1d0b0a 0xe1418d831f0666 0x198c23d84cb015a) (w 0x1a7c350841b0d0a 0x123c2498a53198e 0x262c2038d1d88fe 0x4c44338d69002a)) (q (w 0x8f428287fb10a2 0xfc40d87d50ed6 0x36d440e8dad0f82 0x101e416881d1b5a) (w 0x6fc38d8be3059d 0xd8c6ca82db05ea 0xa34197834d06a2 0x1b0448080f9185a))) (q (q (w 0xb6c01a8b30859f 0xcbc1aa83631b2a 0x31c0ba8d6d02c6 0x37a404a871b0dee) (w 0x214443384cf019a 0x1f543b587fb10de 0x143c1ee84cd1036 0x544aa43558a16)) (q (w 0x214409888670996 0x316c663841b0ff6 0x121c2478493109e 0x206c3b5850506aa) (w 0xb3c3e086c1014e 0x20b448080f9080e 0x33423f8de6859f 0x16e40b6850b106a))))) (q (q (q (q (w 0x19bc437883d0e06 0x207448080f90276 0x3e6167811f105a 0xd94005832f17ed) (w 0x28401a825304c2 0x1c6c37b8175013a 0x133c1ff8de9012a 0x1dac285850f099a)) (q (w 0x347440e881b0faa 0x35a40668867002a 0x1dac11e850502da 0x1f0401f881b0faa) (w 0x14408f87fb027e 0x20b448080f900aa 0x11dc52940f9859e 0x21bc285426188fe))) (q (q (w 0x1fa403f8cfc86ab 0x5b440d87d50ed6 0x243c0b787fb1ad2 0x47c3fd850b099e) (w 0x141405c80c104c2 0x3e616780f90d82 0x9860ca80151b1d 0xb3e2858aa1098d)) (q (w 0xb3a07cc0f9107d 0x1ffa203c16d019a 0x16e43c947039b16 0x33452847038e06) (w 0x213e0b683630636 0x2fb222fc45f02cd 0x113e21e8379089e 0x1cfa22fc45f0c19)))) (q (q (q (w 0x374c6ae8723078a 0x3484243850b09aa 0x240600b8d6b16e2 0x135448287371b59) (w 0x8ac6d68dde9317 0x1f243f187e10e5e 0x142c24384930ea6 0x16c448085051316)) (q (w 0x61c2e949018b02 0x1a843318a51830a 0x2a6c07080db0716 0x162a529c425152a) (w 0x193c26181f90b2a 0x29fc1a9816f0652 0x294c422876f106e 0x133c2668d5d1332))) (q (q (w 0x1a5a550c50b09a2 0x2a6c07080db0746 0x2a843b1882f152a 0x13442678d5d0a1e) (w 0x7e45854aa18a16 0xd4c194864f1617 0x1fac3f387ef0a42 0x374c2668aa10fca)) (q (w 0x2af2550c50b1332 0x18e42e7842b07be 0x377c5fd834113be 0x1fac3f087c91b76) (w 0x67c5858b6a93bf 0x2c2e30a83530652 0x377c26989df13b1 0x1fac3f385211616)))))) (q (q (q (q (q (w 0x123c24987e50fc6 0xadc00b8aa1090e 0x16d401f830d0a0a 0x282550c58101f2) (w 0x16c45504b3182ea 0xf12480c0f91202 0x1fdc3ab87f30f96 0x2af21e2c7dd0ff2)) (q (w 0x173c2e68565016a 0x2b9426f85e90c3a 0xf143c18dad1002 0x1fe4290850b153a) (w 0x1fcc3e5830d056e 0x1f7424387f70fea 0x160448087fd0b62 0x2a5c6f143c581f2))) (q (q (w 0x2d142c380cd0b2a 0x241439f8521078e 0x1cfa2c0c4cd09aa 0x125c0928ac11be6) (w 0x1604285840708fe 0x160600b8b711a42 0x1ce439f8df30e75 0x11fc24b81250dfe)) (q (w 0x16c44c5850b080e 0xf1407c85b10b02 0x262e2908b0a9203 0x364a54bc8971615) (w 0x161c2c6869b03fa 0x2a5c3ed83c718f6 0x117c3264a978a42 0x18541a98063033e)))) (q (q (q (w 0x20646cd86f508bf 0x117c37c4aa1899a 0x1bca560c8451042 0x2a5c40a883308be) (w 0x13445848aa11582 0x26646ae84cd099e 0x378a22fc0170a16 0x2a5e23f852116c2)) (q (w 0x20ec28685e90d91 0x2a5c40b87d31b36 0x262a54bc493091e 0x1c624c5c3531146) (w 0x17044c586f51662 0x15c1428b6b0b7e 0xd4c194832700a6 0x14e5848497152e))) (q (q (w 0x11541a7845102cd 0x11dc5648c0d087a 0x18c0788175125e 0x208437c871d02cf) (w 0x59c37945bf8012 0x16fc0298815109a 0x117c23f84971612 0x2407c8505002e)) (q (w 0x3e2029c901078a 0x16c402981678b6a 0x2d845bf405381f2 0xcb410a801708bf) (w 0x243a029c053051e 0x2d140668de314ae 0x1fe429087f70ffa 0x1fdc3fe80090b7f))))) (q (q (q (q (w 0x3e42d883c500a6 0x1cc44648d4c909b 0x16d43c149019002 0x213602980f9109a) (w 0x2dfc17a80f10e1d 0xc9c1978dad06c6 0x1fd4426828f139a 0x277a029c3c500a6)) (q (w 0x124c3f287e70a42 0x142c2868487091e 0x22321e2c5051192 0x1b3628286cd1a0a) (w 0xf1428584870fd5 0x1b341468aa31192 0x1b361868505056e 0x2af2426cdf10335))) (q (q (w 0x17342e983a30bda 0x14842128467014e 0x1fbc42288331126 0x357426784d11b36) (w 0x142c28789991ba6 0x14844ef850c9317 0x1f943f587e709a6 0x121c24784931bbe)) (q (w 0x262e28282b71316 0x262a4efc425174d 0x213418686cd0cd6 0x1b3607c85b100a6) (w 0x2e3c1b3822506c5 0x188426888450fb6 0x262e28589990c46 0x1b3607c85b50d99)))) (q (q (q (w 0x8bc2da85b10435 0x1b341478327065a 0x28fa366c05301f2 0x2544572861d05e6) (w 0x16c45514a3f8bd2 0x1f742438a3f1002 0x1f2c07c8783109a 0x1fdc14687570fe6)) (q (w 0x1b343fe80530eb2 0x1c3a54bc0f90b6a 0x2bfc496832f13ce 0x1b343ac8a970b6a) (w 0x219a029c0f900a6 0x130c18e46cd94fe 0x2efc2c68a910452 0x20cc17782f30a42))) (q (q (w 0x21144c58d9b0eee 0x13444cc87c71b8e 0x2fd458e44c38a16 0x243a496c0530012) (w 0x16c407c444f889e 0x2a5e1798cf09317 0x252496c1671259 0x1bf46d584cf09a2)) (q (w 0x209c3e387770fb6 0x2564cc850b0a1e 0x60c0c2831f0e99 0x2a844cd89469543) (w 0x11a41d184c1097e 0x36aa55ecca708d6 0x314a53fc7db14fe 0x2b261c68ac1878e)))))))))) (q (q (q (q (w 0x347c3274b0b8f7e 0x32fc43b832f04b2 0x1d9c3e986cc90ef 0x32441368b0b137e) (w 0x357429585c90012 0x1b3600b8ca7090e 0xf1c4cd81330d2d 0x3244136831f130a)) (q (w 0x1f443de882b0406 0xfc00486cd0ec6 0x13442678d5d0a56 0x5c65384870a16) (w 0x1b364df883a8267 0xd8c1b282ef15e9 0x193434f832f1337 0x24bc48786d918f6))) (q (q (w 0x1ec43a687c717ea 0x13346ae8999002e 0x337428584d1099e 0x2e22585c053002e) (w 0x2cc63df89610a0e 0x11ec20d838519ba 0x4cc23f8ca3198e 0x2c2c0298017125a)) (q (w 0x4ce029892d0266 0x36ac42880ad14c1 0x209c3bb87db0d9a 0x3e42da81328d9b) (w 0x186457a83668267 0x14341eb86c90d3e 0x123c2698ae512a6 0x337400b46c98926)))) (w 0x4ce4c58132925b 0x174c2e683a30541 0x150c4251536 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,98967590600794),(7,810742502202146832),(11,1425454),(15,70427603630808318149271692),(28,954875282531164297),(41,614087779620082984498081243233),(51,71334740861516989502693515),(58,56630217678855),(70,11678122127),(71,117659959230615),(74,76169189473101931264827480),(79,569515288634114005683500318854),(91,8117414157133615882380),(124,9150666050926625734753),(125,1099011912359174291),(126,8929066404873044705419),(153,5030607089437724010683382805307483),(154,117660227911766),(155,1825580289944514897476308764278790),(159,12483526811),(160,98410317701146),(179,9150620989091291906145),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,9150553435094935224454),(212,97309933486094),(215,69520134534379144305860742),(221,10846928735012546469894),(222,10847144912192706764806),(230,574474002033400409435051335854),(231,1035923583082487942),(232,55012618834602977764950150),(236,76473745663680668939780273),(241,73450729886136926427553966),(243,1035923583015133318),(244,1080992019110232231),(246,594274089419844137426158207116),(253,265738769448411174),(260,10994520702001000833034),(261,10994736874783114616842),(262,10994736881380184383498),(269,1053937981860438154),(277,309521583517147093152165019677),(295,9298276039460415529135),(303,247603725700719154157431570448),(304,16616688715104353277841031299877453839),(308,833263249520951440),(309,1099011913835569335),(311,2028404386284037923462673126735878),(319,11289668611578937106450),(320,11289920813158069854226),(321,11289920815357093109778),(323,1094492919233421465),(330,950361788171845811),(331,1103514961828012178),(332,599232499111769452597506064552),(336,10505658188981600842273464695372623772619775590418),(338,1819518574713471015),(341,102816753819818),(342,9335174029561348661427),(359,7932775544971701477402),(367,1094498417932353582),(379,614054529363309102598229131288),(389,291307627997847813215238245050525889527826),(393,3689646085856381231138),(394,284756435575738605669514952710),(414,626472924366164552817562976456),(420,2515266397298923014271456770277404),(426,131951865110616),(431,12684034096),(442,1515580),(452,75264598406563314047271062),(457,1139544311555645621),(462,14564253847),(474,136903225057464),(478,128103306305670),(482,23021416409798554522806822295446257576062222811190),(486,58829979664395),(487,12175328519691929477130),(489,8929287110393790283914),(497,5838684185),(515,968327252373364762),(517,68917073721255861844885649),(534,12470404365078758055954),(535,12470512451469814947858),(536,12470512453668838203410),(538,972895731307430035),(550,1094498968359362743),(551,8929260077797285707910),(557,8301994203254759858316),(559,73450729886136376067407919),(568,102265050841115),(572,972895731106103367),(580,1080981568514433113),(589,1121521666105204940),(590,1026940026482163865),(597,9187564041576979857568),(599,1121521666105114777),(603,68725986951245),(605,74961702814824861019668632),(609,41875590789774392183632111771264417839),(620,2150183021712667094620374800023562),(626,123314123386407213708361757),(628,2028478672963555933725056765018140),(629,2515266406971510306941989988876316),(639,138553499295900),(640,8412683683694915035271),(644,66526963793993),(648,9335137994166656245969),(650,134704335314994),(657,194620672491619),(658,194621209395299),(659,16242262243),(660,76171477315286115515064503),(661,15705358563),(662,1090000867967975594),(663,1859759),(676,282270278373146871828672757766),(682,1013422079767593006),(692,1621353597059530792),(693,1621361843598065704),(701,1080992019110232232),(702,1117020816129196200),(704,337600321879096814119900201195398971007067),(717,32947139636544433371283490),(718,1639378441399271468),(726,626471413208890032881357258924),(727,1135037413930401964),(735,329432215763831719792349267560926079041583),(737,9187564034979104710865),(738,9187577559523492823249),(741,4612203982967640916019),(762,297140974714950986839901093940),(763,112434676561689027270869044),(764,14942159963120948363279),(772,972895723186774042),(773,9335169527061702738093),(774,1117027414004367540),(775,1135041812513841332),(776,1135043461982617780),(778,76472970648196653763477643),(810,14351864145614343323654),(811,563016481592983602),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,2269453),(820,1121523864993988761),(821,76471457997153916479946886),(823,626471110534501579180253347979),(824,14499591230488700059682),(825,8412728726285708402833),(826,14794739135668052885538),(827,14499591248083033849922),(828,3187043),(829,1139547611231617208),(830,3186983),(832,3186987),(833,972895730502123655),(835,1121530462131069129),(836,3186995),(839,3350835),(840,1121529912375042229),(841,2515266397298923009767857142906908),(842,80273610948675),(843,2028448957264014187361744988487686),(844,517970588104065111),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,118761685827667),(851,2332739578841431260239334627360802),(852,282280555275775397087943393298),(854,3318099),(856,73753441168080966322454619),(857,80273610948709),(858,1035908187906162790),(859,1139544862318362829),(863,1089951383434608754),(864,131951194357894),(868,170161290184088513899007948732683174404130),(870,41875428411623279380996865872586301487),(874,1116972981198831736),(875,1053922586415644778),(876,136355885244595),(880,136355885326525),(881,8389066805),(897,136355213951096),(914,409875400350056518),(915,626472622208501129055070486728),(930,626472924476854022259514900667),(931,824241204979908742),(933,819754099772031030),(935,837749804301860922),(936,1139544862318100653),(938,963869287847886934),(940,80273610948698),(942,1008905284121591904),(944,3959832605),(946,9335151511563212128460),(948,1237006),(950,1035943925054292115),(952,837771247530205330),(954,101167352135706),(956,1135006073687965820),(958,118210788769875),(962,1099011914909532372),(963,1139544311153205436),(964,98410049232934),(965,73450729886136926427529384),(966,1008927826257715356),(970,544992186337779753),(985,9150593984536695742522),(1060,1026940026280878284),(1061,3154460689),(1062,614087780653118682969928712326),(1063,100609340956698),(1064,6107389974),(1065,136351925075990),(1066,103366643605651),(1067,102816283074587),(1068,1008908577555570715),(1069,139103590367388),(1070,66528238821401),(1071,72538648572195291275821096),(1072,6936818029510726639654),(1073,100617260548153),(1074,1094475876802961555),(1075,6107389966),(1076,463901001410535466),(1077,8486470663287348846742),(1078,1094478076094898346),(1079,131951865110621),(1080,131951864815675),(1081,133605831188693),(1082,1080956830509482038),(1083,5131994366866435703798039363051534),(1084,1094477525801844870),(1085,282280554095039643588122443794),(1086,66524144877606),(1087,68723436617776),(1088,1135043461982617785),(1089,118211527385238),(1090,837771247731761298),(1091,139104596893867),(1092,8389091384),(1093,1139513522008596634),(1094,963850593868234838),(1095,55314591967526261657600136),(1096,1085491219751575712),(1097,1134987379708313724),(1098,1139536065151606984),(1099,16980418780),(1100,1117010367546572857),(1101,9150593984536427307062),(1102,1117015865104793657),(1103,1121496924475826326),(1104,14315123807345938333762),(1105,16980418748),(1106,133606032556210),(1107,16309330098),(1108,846779546229497995),(1109,103366643826827),(1110,8634085096041432768608),(1111,1139547611231699122),(1112,1139547611231748312),(1113,1121524414682021974),(1114,1089997560506671187),(1115,138548934582331),(1116,8389001245),(1117,1035930179346415677),(1118,8892357587952868188320),(1119,123155772080155),(1120,16309330130),(1121,16711983288),(1122,842274297670213779),(1123,6241755206),(1124,138553498763357),(1125,481918149437284378),(1126,4612167936026263920666),(1127,3758481425),(1128,6494024117452704669832),(1129,1035927975893524519),(1130,102816753819802),(1131,126455515504777),(1132,2028404384168011861222355525255174),(1133,2170465435547780508135207559380998),(1134,481917598876090382),(1135,1117021357562339383),(1136,1548344),(1137,136349642858551),(1138,9150639005139001606187),(1139,116005658124347),(1140,463901001343385614),(1141,563016481593065532),(1142,463924642386993199),(1143,8120623152),(1144,139104597278781),(1145,1139531660124684344),(1146,1139544862318485724),(1147,1117027414004408500),(1148,76473708765686722736128212),(1149,517946946456313882),(1150,486447589735489583),(1151,139104060145781),(1152,9298167905236173086810),(1153,463901551636135983),(1154,138548934877277),(1155,9187451427388851503174),(1156,131951059410991),(1157,131953073455153),(1158,102816282927131),(1159,1035946125889290374),(1160,118211594215559),(1161,8412710711340798935190),(1162,972895728220422279),(1163,118211594494102),(1164,1103507267595632840),(1165,1026944424662982860),(1166,1121521666642092236),(1167,6752183927553227538483),(1168,136351858401432),(1169,1026942225236975816),(1170,8966176069101918019757),(1171,544999332425170969),(1172,833265998635532440),(1173,75264635363109006095352008),(1174,11677687867),(1175,8486326530506415587462),(1176,1026919683100868776),(1177,69823878770938177635631308),(1178,1085492869623087313),(1179,8892393620597372199057),(1180,73446708122085549928800294),(1181,1094477526070509718),(1182,123709555318944),(1183,1094477526070542490),(1184,1085497268138287153),(1185,123709823721632),(1186,836881924263586380632608612425),(1187,2028466291749516060052333485178886),(1188,1121530462063894697),(1189,136905573990569),(1190,819734300642893839),(1191,8154384215269987958920),(1192,563016481593032760),(1193,563003285842837578),(1194,247615514018863101733507317766),(1195,8389066781),(1196,50033618018329),(1197,1080987620124303517),(1198,139104597278893),(1199,50583642390587),(1200,58830046847058),(1201,1026944424662892697),(1202,58830046847005),(1203,58830449500202),(1204,134702725243050),(1205,213009),(1206,3959660566),(1207,563008783803703322),(1208,385050),(1209,1099011914909311159),(1210,98410049232918),(1211,6107144214),(1212,2312442300960211771139970346336296),(1213,180241),(1214,101708516966422),(1215,53332421574685),(1216,5838921754),(1217,8966176068551893532811),(1218,6510272585),(1219,8929233021562958790748),(1220,14831853656),(1221,9150643532928488882273),(1222,792729753094504470),(1223,56630755123222),(1224,68725987016733),(1225,69519986937908556828139654),(1226,1094478076094898330),(1227,950328247362216010),(1228,68725987041368),(1229,14905514202091837841442),(1230,1269782),(1231,122407429021691294629068866),(1232,30790016974873),(1233,20771621605574722358532351492748804162),(1234,5838921742),(1235,5838921745),(1236,8929061901822569136274),(1237,1035946675981140168),(1238,9298001285247925452954),(1239,1094493471136735379),(1240,118761685926023),(1241,1117015867454570701),(1242,47832514355250),(1243,616567892894588977933727752392),(1244,1121520017039089872),(1245,623996742240588306150480822446),(1246,8486331036855090684078),(1247,481935191867539503),(1248,50583642456123),(1249,118761685434451),(1250,50033618018359),(1251,56630755123282),(1252,950360688727310483),(1253,1121529913046130869),(1254,623996742166801316111747072139),(1255,1121530463808970968),(1256,12416163869),(1257,1139547611231781084),(1258,9187514500331140169928),(1259,1121529911972421813),(1260,68725987041360),(1261,14563418204),(1262,14832836705),(1263,4243233078744281964594),(1264,134698563764284),(1265,9150634522432981614804),(1266,9298276039463033012434),(1267,8120664089),(1268,119305132736616),(1269,5369282577),(1270,1121530461929537689),(1271,414381198463688733),(1272,14026547288),(1273,8486515702034347999432),(1274,76473524289237686672859340),(1275,851282596369686674),(1276,14831853648),(1277,414381199000559645),(1278,123709354016928),(1279,68727597146137),(1280,68723436568618),(1281,85218325913682),(1282,1094477526137757862),(1283,58829979664443),(1284,6107144209),(1285,118761684860945),(1286,3691380761),(1287,1378133375638200343),(1288,3959881757),(1289,66524413141017),(1290,121503216263250),(1291,1094477525197996179),(1292,94018714427538),(1293,1450044),(1294,2454431560583041301546289728946210),(1295,68727262117917),(1296,68727597391897),(1297,8633918497494601515146),(1298,133605831123122),(1299,56523849670887885788373074),(1300,1338782651207984607975840436797446),(1301,481939041164943371),(1302,9187451394952519974969),(1303,8389091376),(1304,15089828501748159987722),(1305,15089999657227509891106),(1306,9187573055923462799573),(1307,68726658129949),(1308,68725584314397),(1309,1139531660124684313),(1310,14564352151),(1311,20771641890458694931521535151039701026),(1312,8633923006042299809964),(1313,1085491220019650705),(1314,123708816728209),(1315,123616539322239865447612450),(1316,1450040),(1317,12507189738243388162054),(1318,73448811145479500027363354),(1319,50033617772569),(1320,7718191139),(1321,19109741775212855961536997177013321738),(1322,1094492920239800467),(1323,133055471313042),(1324,9335169527061703000269),(1325,1121523315305160857),(1326,1269777),(1327,1515568),(1329,517964540790104090),(1330,1040450275608289415),(1331,110016824859400576166346795),(1332,563016481593114706),(1333,76171514204269013838307544),(1334,1237018),(1335,1139544860908806301),(1336,1089998117913944265),(1337,139104597278776),(1338,563016480385105980),(1339,103366642786331),(1340,6107144206),(1341,1085486271882215624),(1342,259998239548003133278107533346),(1343,2810147085701336082560017621899423154685992994),(1344,116005658132571),(1345,623996742166607659126263726214),(1346,1139544311555875029),(1347,13282200732404309229640),(1348,517973337956999259),(1349,5436432410),(1350,1139536064882999453),(1351,116004651491402),(1352,37480722140563735033741346),(1353,626472622208523650349258932396),(1354,517963990832963606),(1355,8120508433),(1356,1089989871509602502),(1357,517963990832963654),(1358,58830449516621),(1359,6107389969),(1360,12482535450),(1361,76473192009122789901680778),(1362,76473524199153047258488986),(1363,1040450275608019079),(1364,69521130672053427271843887),(1365,846779546028187787),(1366,1058449279075721355),(1367,8892357587952867737753),(1368,564566249851307184059699069068),(1369,9298280542513911234761),(1370,32989308600349),(1371,8965964399367460831366),(1372,616564265785070719723181252782),(1373,1139539913106481325),(1374,35560621663048897550961570877043556362),(1375,8929070911221921120426),(1376,58829979566127),(1377,1139547609419407541),(1378,1121523865061089449),(1379,1121523315305275561),(1380,481941791085092911),(1381,9335174022963675136160),(1382,9298280542513306992820),(1383,116009685147786),(1384,846779546028163211),(1385,6899884008966661201934),(1386,1013428126947156118),(1387,32439351533611),(1388,3959816221),(1389,136351656902713),(1390,94018647244934),(1391,8302030241399103266870),(1392,282280554095039643588122443803),(1393,15089733922307694616582),(1394,8389599285),(1395,8389361717),(1396,14315123789751940145186),(1397,14942272563556993163270),(1398,1026944424931295389),(1399,8412728726288929980573),(1400,1639378441399312428),(1401,3959857177),(1402,14905419600110645796898),(1403,133605831155925),(1404,1139540462862295197),(1405,119311374639250),(1406,1139544860908757171),(1407,1094478076094660755),(1408,139102986313901),(1409,1121529913046163637),(1410,103366643761299),(1411,8265118744350733107257),(1412,12281307153),(1414,1121523865061097589),(1415,972895730300936330),(1416,98416425255046),(1417,8966135548799832473746),(1418,563013732276863021),(1419,16616688737389691836617105506075492358),(1420,15772336214),(1421,124801751007274),(1422,599232499111764944048062873734),(1423,2089335797133173826439968242941962),(1424,9335151502765642449052),(1425,15369437304),(1426,517946396499173414),(1427,29922832695026112912244742),(1428,128107534688406),(1429,34758831188952601950822447),(1430,9187577545776375971992),(1431,8486511180284925698087),(1432,579412157015248275708928639034),(1433,1139531665762648237),(1434,1053905541636317274),(1435,1121517817747382456),(1436,522480785875066930),(1437,9335174031210079281335),(1438,9335174031210683580598),(1439,3154296849),(1440,56630687957006),(1441,138554573062232),(1442,385046),(1443,3691372569),(1444,1008906382290452527),(1445,9187577560622870315190),(1446,48384350765111),(1447,1171482),(1448,5838921775),(1449,783682963769843762),(1450,8855473078956150153266),(1451,131953878859803),(1452,1425434),(1453,76170628643448889009602715),(1454,1425430),(1455,163425616307353245215308726278),(1456,1237039),(1457,56630687907854),(1458,1080990360245190670),(1459,1089970077414260850),(1460,837768498281513018),(1461,9335169527061367193780),(1462,76171477315281164759933111),(1463,6510313489),(1465,9298276039463032750258),(1466,76473487157030168680571050),(1467,121510397894802),(1468,9335151508261589835914),(1469,1089998668676251814),(1470,68915671624570731414888598),(1471,73450729886136376067539078),(1472,9150593952648576835612),(1473,1116976276981891161),(1474,75264598406562216347639958),(1475,968389380350853254),(1476,58829979648070),(1477,58829979648014),(1478,968374537145409671),(1480,846779544618786955),(1481,1974499),(1482,9298172441827256565916),(1483,1139547611231781052),(1484,8486321992267675230262),(1485,9335151511563211866284),(1486,138553297805468),(1487,123709823385689),(1488,7969961829223346929810),(1489,1026944424327389329),(1490,623997044361407791257462661287),(1492,544999333096513592),(1493,65289410570967669760229521),(1494,9187564045973885362352),(1495,74962293209714411527602344),(1496,8892393620597372297385),(1497,8892357587952868196564),(1498,1139544862318485692),(1499,58830046847002),(1500,1085492868750647441),(1501,73148498561854702704287944),(1502,1139544860908757149),(1503,486447590205251631),(1504,11326751249810657181730),(1505,9187528014429429596364),(1506,517972787932479526),(1507,9150422813659485626426),(1508,1117015867252736089),(1509,1135035757280059467),(1510,131955691233424),(1511,133605830836307),(1512,1049465171511795922),(1513,8929233021562488823895),(1514,76171477310785264868442162),(1515,123709823844433),(1516,1085491218744606873),(1517,1121514518809747640),(1518,529895163227562166648887623766),(1519,8412728725739174199456),(1520,65288783476248604570755208),(1522,73146875099735434166681735),(1523,517972787999858726),(1524,57181517570086),(1525,1135033558256771143),(1526,8486475169636828758150),(1527,1094498966211616915),(1528,1080987619922960528),(1529,1099011915244781735),(1530,1425559),(1532,8929233055646141317142),(1534,9150688575523980214422),(1535,968375087236792473),(1536,1139543211641249949),(1537,623996742166819330510323900585),(1538,522480785270988887),(1539,8412728729038313152669),(1540,465521978879489530049099808910),(1541,124806650757288),(1542,8412557571359201657000),(1543,1135040163111444597),(1544,9150404784419448447030),(1545,914334090999971996),(1546,606664069463339737252917084306),(1547,123615100178949695544115210),(1548,68915671624569631903293579),(1549,1094477526137757831),(1550,68915671629080378624761991),(1551,9335065932719629418634),(1552,5132063722038993922395282962063532),(1553,842270998262898835),(1554,626472622208523650349258932401),(1555,968376736571383955),(1556,69823878640316744065187990),(1557,1121521114201645228),(1558,6936818045460759527558),(1559,75264635254996223537774744),(1560,810742502202212376),(1561,846779546028318867),(1562,1026919682631098536),(1563,68915745411550324989280394),(1564,10469466139),(1565,10469466126),(1566,1139547611231748280),(1567,123152483745867),(1568,58830046847035),(1569,117657945169943),(1570,8264979098123574673466),(1571,963872585039691799),(1572,117659959230487),(1573,8486186851289478258711),(1574,1035926881885814886),(1575,463901001410535438),(1576,9150620988537844391975),(1577,4966629423),(1578,56630687907887),(1579,47832514355238),(1580,136123914136696357036982884273683326713862),(1582,4026982425),(1583,68915671629080378624622727),(1584,265742617134940179),(1585,101167352135727),(1586,5111721881337825933207185560600721),(1587,1139540463197847709),(1588,16711983320),(1589,8634112104443983560718),(1590,1080965627274182828),(1591,124806113878154),(1592,6936696433977169379421),(1593,1053944577050624047),(1594,963849490866233359),(1595,20771215915286642327188087994321272866),(1596,123315045737123898500644930),(1597,8120967241),(1598,1040432681274515591),(1599,7896048723000072126550),(1600,282280555275775397087943393307),(1601,846779546229514387),(1602,12470512453119216607250),(1603,14351864159359312551942),(1604,1121530462734844057),(1605,1026944420635943057),(1606,14362730582),(1607,270248417060904986),(1608,1094498968627724434),(1609,91812912316438),(1610,8412728726289198088337),(1611,14351864157160289263626),(1612,64684246671374755394920582),(1613,481918149437112331),(1614,117657408552986),(1615,2250768520160596942870),(1616,274752016621166614),(1617,74961333753828850078064729),(1618,112434676557185976996626482),(1619,14362820694),(1620,1139531666568159420),(1621,1026944424863801489),(1622,1139547611231649980),(1623,3691102215),(1624,8892294512816187121750),(1625,3221610538),(1626,10134183995),(1627,13282196221657587449894),(1628,3691372561),(1629,1515697),(1630,2028404386283927211470834052063238),(1631,481918149437308975),(1632,101714959458354),(1633,9187505493131415257245),(1634,1085491219751239825),(1635,7748470262960195641433),(1636,76473745663674069051441309),(1637,66497856761726133561598092),(1638,13429788190844796633130),(1639,168797834445712715574075383027014320848930),(1640,1121523862912901212),(1641,76473745650166568704188588),(1642,8633913981795178340410),(1643,15053083652733704405030),(1644,2434144198313054525625848377425954),(1645,117654925525067),(1646,6107389999),(1647,247607957051781782249547120655),(1648,9187505493132220924064),(1649,8120664119),(1650,1116992773615460380),(1651,1135043453593067613),(1652,66524144853009),(1653,563016480385097815),(1654,1269807),(1655,9187527987488173162550),(1657,3691323409),(1658,563013731606028348),(1659,463924643527843887),(1660,117269494108169190139822114),(1661,9187573052623585460403),(1662,16617317556469959705399141654495092746),(1663,1269911),(1664,131951059804252),(1665,1425423),(1666,66526963794007),(1667,8412670170694258139277),(1668,117659959230511),(1669,3154460710),(1670,27202970889757340920266758),(1671,5838856217),(1672,9335174031210079502548),(1673,436899747497435195),(1674,8412526040113757782171),(1675,1139543211641512124),(1676,76473450448206100000374941),(1677,8892357563211104788625),(1681,1139543211641364653),(1682,1116992772810154000),(1683,1116992772810178607),(1684,1237135),(1685,5369282607),(1686,6107291677),(1687,131951865061423),(1688,119305401016349),(1689,963856090553565240),(1690,138554572505149),(1691,16107405339),(1692,13466420430076284846086),(1693,1135007169977983024),(1694,68727597359133),(1695,1099011914171326642),(1696,3758530589),(1697,136349911810095),(1698,15704227907),(1699,3154403342),(1700,123616354679154344234074141),(1701,1548473),(1702,563016481593065501),(1703,136904768684089),(1704,3959660558),(1705,12281315375),(1706,9298167921731196092474),(1707,2250768515762013560846),(1708,1121529912375025817),(1709,11677425712),(1710,8121000024),(1711,123151745245231),(1712,12483526703),(1713,10469466159),(1714,117659958722583),(1715,16617195854582279560451134473835200518),(1716,53332421484570),(1717,8929187987764097499183),(1719,10470252679),(1720,138554572505144),(1721,11476009007),(1722,2535548817784198423396314847182882),(1723,837769592356388891),(1724,55617266144289887205113992),(1725,468430991934283823),(1726,122406174435908355400884239),(1727,9187564034427402395801),(1728,1121528812796190873),(1729,118477903405421912725274630),(1730,2028404385075001414378051304873994),(1731,9335174031210683146397),(1732,65288783476248604570755222),(1733,1116994970223075375),(1734,56631426211878),(1736,64684505060910222651138134),(1738,131953476337832),(1739,27203930336646697224339496),(1740,7674638256168252833807),(1742,9003105606937009922230),(1743,71635238106271946609098888),(1744,481941788937347119),(1745,76472970657206052846985384),(1746,156546505898354161178027518096747805097990),(1747,4243233079294842822703),(1748,1094498966950027442),(1749,138550948364302),(1751,102264782315544),(1752,131956831084615),(1753,16107651119),(1755,1134992876326576175),(1756,1117024659184558172),(1758,626472924476817994559859818664),(1759,75264524430413293931511944),(1760,138550948364315),(1761,1022435325195247754),(1762,9298276038914215706680),(1763,9298212957725321977899),(1764,3154427915),(1765,599232500034174211926862971030),(1766,74962366942651357987012755),(1767,1035937327380496551),(1768,10469466134),(1769,1089988763675459651),(1770,1067478468093370536),(1771,9150548933144977547322),(1772,126449877704775),(1773,1035913683047768091),(1774,133606032556246),(1776,3874280180669672185898),(1777,65289927183382873440575586),(1778,481935743770910749),(1780,2454426604289412336470331196981273),(1781,131951596871737),(1783,138548934877272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2986079876d121d 0x133c26882a1194e 0x1ee415b850b0a1e 0x1efc29080a70f62) (w 0x328c6f142a18f7a 0x1414150847f0f66 0x1ef43df85210e9e 0x14c099892d0f86)) (q (w 0xa443b685e48543 0x3374295874f1617 0x14c09982a1002e 0xa86585819a8267) (w 0x4ce07c85b10265 0x4ca449c9991125 0x1a7c4cd413382ce 0x193c220832f130a))) (q (q (w 0x14842c4859511f2 0x1fe426683dd0406 0x20042d8850b0a1e 0x1d5c3f987cb147e) (w 0x1ff43da87f70fea 0x16d400b48f9890e 0x3e465388f91337 0x16fa47cc0530266)) (q (w 0x1fdc07c80170b62 0x23e40b38a610ffa 0x1ab44a241678266 0x2b9412b8af518ee) (w 0x143c2858a2f09be 0xd746f045bf890e 0x16545d4861d177e 0xcbc326864f0bce)))) (q (q (q (w 0x2b8247cc203090e 0xc7417782f304aa 0x23e41b18365197e 0x20042d887f90406) (w 0x1f2c28584cd0b7e 0x17243da87570fe6 0xe8c2a745bf890e 0x1d5c3e58a1d1b2e)) (q (w 0x329c2df899a928b 0x25122dfc7f7056e 0x95412b8979047e 0x28bc57284df06c6) (w 0x143c1ee87f3066e 0xd7412349458a16 0xb5c13681ab197e 0x3c416d820317fe))) (q (q (w 0x1fe447982f50e1e 0x13344a288010b62 0x1fdc2e482b70a16 0x1fe41898cbe928b) (w 0x1f2c49785b104da 0x328c07c87570fe6 0x16fc3da8017128a 0x59c2da831381f2)) (q (w 0x14e07c80530266 0x2722099cad11859 0x1db458e40c38186 0xabe1578afc82cf) (w 0xefa3b6c9cd1505 0x11da01cc5770072 0x11fc2438d6b14da 0x4ec48280170a16))))) (q (q (q (q (w 0x224c3ac4905823e 0x224c09c8dee9127 0x1f741e287ea928b 0x21344a2848718fe) (w 0xf161868053056e 0x10fc2c089010ff9 0xf14004813b120a 0x329a1e2c0530a0a)) (q (w 0x10fe2438cc71946 0x1fdc3fe8a3f1001 0x130e2618d5d0f96 0x10fc6538ca302cd) (w 0x5c55084c3090e 0x16d4029811f078a 0x264439d416781f2 0x22dc18e82031b8e))) (q (q (w 0x59a1e2c5051aaa 0x87c43d41679316 0x1cbc52987388987 0x133c26a8dd30e7e) (w 0x5bc2708cfc8b03 0x1d5c39887dd02da 0x143c1ee85810f96 0x29b422743dd8a16)) (q (w 0x4ec6ae83dd09c3 0x294a1eec11f007e 0x10946b484cf079a 0x1a5435a888d0a16) (w 0x1d640cd86bf0d66 0x14c08f83dd0dae 0x23ca1eec0f90b62 0x2e428584cd10c6)))) (q (q (q (w 0x59c02983dd017e 0xf760cd888c82cf 0x13540b680af098d 0x1f743e4872f0616) (w 0xf7409d84e10617 0x121c029811f056e 0x59c249848f092e 0x4e423b830a89c3)) (q (w 0xadc27080b90182 0x121c23f8053023e 0x59c249848f092e 0xc2e2da892e82cf) (w 0x1ad410188f90639 0x2c72270c6d70e9e 0x16062da811f14da 0x14c2c080bf1325))) (q (q (w 0x59e07c85b502ce 0xe42e3826903c5 0x78e1f783830aee 0x2e0438c84d512c1) (w 0xffc28784971706 0x3c451e847303c6 0xd44321830b1a2a 0x25a43708b730cde)) (q (w 0x14402d813b10da 0x150421d819b00ba 0x25cc512841b0182 0x3e4282828f089a) (w 0x176295816700a6 0x31ca0cdca7f1065 0x27c0448aa910ee 0x23cc16d801705ae)))))) (q (q (q (q (q (w 0x1541368abd019a 0x1384648803f00a2 0x2a8429585c90336 0xffc08f8d691332) (w 0x16fc28584cd0a1e 0x329c24380171aba 0x179c4318ba88337 0x2fc05c80c10bc6)) (q (w 0x16d4653852b0336 0x1740b3805301f2 0x5a408682d48173 0x9b40ba809f013a) (w 0x2543908a6d065e 0x133c6f4831d063e 0x20cc3ed8dc7099a 0xffc02880550f8e))) (q (q (w 0x224c4cc850b078a 0x47c550850f1ad2 0x79c08e4051802e 0x52c16b8daf093a) (w 0xb6c17a85a502a2 0x1b6447986490c9a 0x4fc536892f121e 0x47c28584cd112e)) (q (w 0xc4c02880f9002e 0x2e40b3805300ba 0x25636687c680a3 0x9b436c88f10635) (w 0x10fc20d830b1662 0x11fc23d8385099a 0xb3c269809501f2 0x14c08f80b91946)))) (q (q (q (w 0x5c189848f0926 0x146028816700ba 0x59c02880090541 0x3e42da80b90a56) (w 0x14e05f8bee80a3 0x259a028c98b00a1 0x10a46d2405d8a42 0xf0c24088a0812b)) (q (w 0x195462a8699130a 0x1fb45a280db01c2 0xfc41187d90ee6 0x113a04fc8311086) (w 0x1b543ff809f16c2 0x27e028879300a2 0x2f3a05cc45f0f25 0x2e46c5410d84da))) (q (q (w 0x1443ff809f0f26 0x6ba04fc0f90b6a 0x1e4c04f8b45019a 0x1e4c3ff8d8b00a2) (w 0x27e07c85b500a2 0x26da05cc6011a7d 0x10dc2f2414b8bfa 0xa3455141678522)) (q (w 0x66e2508c6882d3 0xe7a0d7c2cb0c65 0x370c52a41e38766 0xb0a0f3c527031e) (w 0x19ec5ce42699892 0x21f2150c1770216 0xb3e3d4882d036a 0x177a16ac9e10c55))))) (q (q (q (q (w 0xc2e317894b1252 0x69c0d083071185 0x28d421989d48627 0x171432943c58942) (w 0x117e1d78474887f 0x2d2a239c2190315 0x2edc40044e18bb2 0xf941e845779076)) (q (w 0x160626387fa87a3 0x24d43fa8c411031 0x101e09884068b7f 0x1e9c4158089189d) (w 0x202461f895e8b8b 0x3344e185808bc7 0x190e62087fa8b03 0x19264d5841b13f5))) (q (q (w 0xcdc09881411499 0x2222329c4cd0283 0x30e4466466f85ce 0x194c3fc87311336) (w 0x1ace620883a8d2b 0x16c434a8801099a 0x1bac101884a8d2b 0x5c0bc8cdd0ff2)) (q (w 0x13342df85b50a3a 0x16fe34a85b109de 0x1a561bb837909f5 0x26aa35ac9610de9) (w 0x106c4e046cd9502 0x100c57385f48dab 0x266428684490802 0xfc44af46d799ea)))) (q (q (q (w 0x1d3e51683628db3 0x1e4e13382650019 0xcdc53a874f0ffd 0x16fc26686530fe2) (w 0x143436c8daa8e9f 0x2b1236cc801061a 0x133436c484d8aea 0x16fe3a785bf1022)) (q (w 0x2dca36cc8c11265 0xb0a3a7c1a70a76 0x18aa174c2e90362 0x13bc2798c691786) (w 0x18cc2dd81cc90c7 0x21ee046805e90ef 0x24aa449c30117fd 0xfb400f48cd98d2))) (q (q (w 0x154c2ee48f187ce 0x34c39448f98c56 0x23e647c84749203 0x1fea482c45108ba) (w 0x1aca2dfc5bf0ca6 0x16fc40084cd0b6e 0x2e7432487428d67 0x16fc3598801099a)) (q (w 0x24a654f86fc8c93 0x2e8c494492b82f2 0x1924277892b0a3a 0x19262df88011052) (w 0x192434a86d51355 0x1acc2df8801099a 0x19264b088188b7f 0x288438746b38836))))))) (q (q (q (q (q (q (w 0x128c26681410ffe 0x1fc20a0c5bf0942 0x133432986d58a16 0x5060a085bf08fe) (w 0x5a329cb8510d5 0xd405249298b72 0x190c41a492b975e 0x1c8445b89e68c87)) (q (w 0x12842518c07108e 0x24ce0a088290b7e 0x25162958a8113c9 0x2774408495f9076) (w 0x50649981410b7e 0x16fe4b089fb0e75 0x11dc499c0cd1ba1 0x1cc22dfc5bf0836))) (q (q (w 0x16fc3ff870f1426 0x1bac61c896a930b 0x5ec28e498b8b7e 0x26144c589938822) (w 0x13d442d8895099a 0x14024c2c141061a 0x2e0c285498b872e 0x30fc4f749c38fe2)) (q (w 0x232a4e4c8090e66 0x16fc39887f9066a 0x13342da80171872 0x27342df87fa939b) (w 0x2ec2f245bf899a 0x2d7205dc4771626 0x11dc06689cd8b6a 0x27ee26689c10836)))) (q (q (q (w 0xccc1988a1d0bed 0x3c43ce45f786c6 0x17dc16d82e70236 0x1b443fb8175006e) (w 0x101434f85b30dd6 0x14345c1848f0802 0x18d42e484cd0a16 0x1ffc3ab87f30f96)) (q (w 0x1fc43fa8a8d0742 0x16fc4c2814113f6 0x3c429580ba880b 0x270420d84770db2) (w 0x133418685e31b72 0x26140a084f709f2 0x10143fd84050b7e 0x31c0758114880b))) (q (q (w 0x178e03187588b7f 0x131c20d8cb508ed 0x1fea2fbc4cd0262 0x10142fb86d18b62) (w 0x17de1bb878c880b 0x1a0a3acc2ef0cb9 0xb24185468381ea 0x14ac56582a10bbe)) (q (w 0x22542b783b71652 0x17ec3158c690cf6 0x23c443d81988f1b 0x5fc1838a650b76) (w 0x24cc23d430787da 0xc0444288af0aa6 0xd641198887060e 0x114427e8b210562))))) (q (q (q (q (w 0xf444a588f9086e 0x4fc2fd862b0cf6 0xc340a084050f1a 0x16d46b18016827f) (w 0x17dc2fd813f119a 0x4fe0a084050f1a 0x2f442ef84370ee1 0x2a342b78b290a56)) (q (w 0x31a433d830d027e 0x50420285fb0c56 0x22544998b28827f 0xc1e2fd862b18d2) (w 0xc1c2fb85b11199 0x1fc2183c5b70bf6 0x101c3fd435990a2 0x15cc59480cd06b2))) (q (q (w 0x4fc18384f5151a 0x17ec3158c69099a 0x1cca09fc141080a 0x1b6429543079422) (w 0x127c44a40bb8176 0xd644ed89c886b3 0x50409f830d10b6 0x16c436a8405899a)) (q (w 0xc34266885b06b2 0x101e0a0813f08fe 0x5c2ee82031635 0x18842da841b0bce) (w 0xbd44048c3f12c2 0x2014407849d0e22 0x13e409f847f099a 0x1b560a0840709ea)))) (q (q (q (w 0x1b52359c6b31181 0x270a36ac13f13ba 0x16c436a87f5093a 0x133420384f509f2) (w 0xd62203c13f0282 0x142c40546d590b6 0x216e23f84cd0ee3 0xc340a086d5080e)) (q (w 0x101c405487b827e 0x276c0a0887b09ea 0xd9a203c13f099a 0x27743f8487b95b6) (w 0x4fc20384a1080a 0x221635987f4880b 0x5042668405151a 0x50609f8407094a))) (q (q (w 0x142c25085b11015 0x101c266814108fe 0x33a43d3413f827e 0x5c4b088390dea) (w 0x2d1448086fe8283 0x5c2638125080b 0x1efc2d986cc880f 0xa3c4dd48c1899a)) (q (w 0x16d420388f192e6 0x16cc4d5852b0836 0x4fc5ce88c1099a 0x6d44b0882a880f) (w 0x133456d8adf057e 0x131c08f832704da 0x1b9a460c32f099a 0x502480c72b1412)))))) (q (q (q (q (q (w 0x14ac20d85b511e2 0x5ec48085b31356 0x4fc2668b95080e 0x29ea0a0c4ff173a) (w 0x5065ce814108a2 0x13343df85b31289 0x240656d8362880f 0x106c16f88f11182)) (q (w 0x16cc29589e50b6a 0x115c2518503080e 0x13fc5ce813f0282 0x101e69a89008283) (w 0x20fc39e89ff0e35 0x2e742dd82df1b6e 0x1cea460c4ff0282 0x131c092890192c2))) (q (q (w 0x251612788f09267 0x14ac4f2841b1265 0x20ea460c4cd1182 0x16040b6498592ca) (w 0x128c26685819a6e 0x23060a088c109fe 0x50446084990b01 0x28e20a0c4ff099a)) (q (w 0x2e7428989ab0836 0x1cac3e385b709fe 0x36640b74581827e 0xd944b582530dce) (w 0xfb43958347024a 0x4fc3e3850307ce 0x270622889f29183 0x16dc4e085811181)))) (q (q (q (w 0x16065ce84ff0282 0x230649d891516fd 0x7e42c985db0659 0x5ec04489090492) (w 0x1334263811f080e 0x24561f583e50836 0x23c42c88a03127d 0x16e416f84cd122a)) (q (w 0x106c27f8b9d0a06 0x16042d885131356 0x13fc0a085b71382 0x16dc4e08b95173a) (w 0x144e0a08b9d09fe 0x24fc51e8d6f125d 0x23c44dd85910bc2 0x144c2518407051e))) (q (q (w 0x27042c085b90b62 0x2e7427f81410b6e 0x251469e879c8283 0x2e742d9852b1382) (w 0x1ffc09f87b51002 0x1fec27f81410e62 0x5060a086d10282 0x1d0a203ca391201)) (q (w 0x25843df4513930a 0x20ea480c7b50b03 0x128420386cd8d9a 0x1c3a48ac9d50836) (w 0x255c0bd898585ca 0xd1c1b282590dd6 0x245440087310f3a 0xb7c25083c5172a))))) (q (q (q (q (w 0xef42e349158b6a 0x1545018793129e 0x230407a817d027a 0x24541478893135a) (w 0x16d4581850307d6 0x275420d84371202 0x31a449a85b30a56 0x4fc25083c5172a)) (q (w 0x2e7427f8141099a 0x242445c873c877b 0xb943d443c59b6e 0x36dc20289570e36) (w 0x253c119886c880b 0x4f468a805500b6 0x26bc53289ad007a 0x10145638691051e))) (q (q (w 0xb7c3e083c502f6 0x31a45ce813f0b76 0x12844828503077a 0xef43fd84ff0282) (w 0x15ec0d781d0807b 0xd6c119819d04a2 0x15402d847b064a 0x26b46b7813d073e)) (q (w 0x17fc2de84a10f82 0x10dc25088cd0bb2 0x2e7409f803d13aa 0xf61de84ff0282) (w 0x128463489050295 0x74651b8834835f 0xef40d7803d1729 0x13fc0a084a1173a)))) (q (q (q (w 0x6be04488e8807b 0x1b9216fc5b10079 0x26b21dec6f3036a 0x1f1a09ec219027a) (w 0x4f43da872b1472 0x17642ea8593027e 0xfac16f88cd0bfe 0x106c21b89230a06)) (q (w 0xf42db89d51382 0x13fc0a084a118d2 0x83c498403d973a 0x2aac55b413d8516) (w 0xca409e83268283 0xb7e43c8a22827b 0x25841fe841b08f1 0x123c35443c5878e))) (q (q (w 0x205c41c86c9080b 0x5bc09583c50ece 0x11fc1d48401019a 0x142c2868b451a8a) (w 0xea604485c908c2 0xf1603180690435 0x11fc23cca8f08ed 0x72c07a893a89ff)) (q (w 0x16c09c818a8397 0x20222ffc86d132a 0x233c35a46c992c2 0x5dc0bc801715b6) (w 0x1acc5768c071122 0x16d42c0803d128a 0x14ac43989e50836 0x1606266813f0b66)))))))) (q (q (q (q (q (q (q (w 0x106c36483a912bd 0x160400b852b13ca 0x14ac43984cd0b6a 0x33459f45818b66) (w 0x330c0bc86e708f2 0x1eec26684a1126a 0x1b5c1a08ae88d67 0x1ee43a68c4f192e)) (q (w 0x5bc09787c70f62 0x2a3c32946b5899a 0x2d1406686b50f2e 0xf1c35987b70112) (w 0x13343df87bd002e 0x21cc01e813f0b92 0x160430985b30a56 0x305419346538b6a))) (q (q (w 0x5640bb899515fe 0x15cc4488b5b0c56 0x12846348aed126a 0x9b45a946b389e6) (w 0x106c4d585e5160e 0x14ac403879f0d92 0x17140258d848d6b 0x2d143b388170f4e)) (q (w 0x106c4b08953098e 0x11fc36689ab15ce 0x5c35a850b1a8a 0x194c3598695099a) (w 0x14ac439803d0b02 0xe222e2c5b50b66 0x2c5114389947a 0x3d42ff8157069e)))) (q (q (q (w 0x11341c4884d1182 0x13ec1bf85c5051e 0x16d43298b030d66 0x14ac439803d0b02) (w 0x8a45e045818b66 0x18e431e82830ace 0x2dcc2f3829b0c3e 0xb0c13680ad0bbe)) (q (w 0x1e7417381b510fa 0x1ffc2da878311e2 0x1fcc43985c9099a 0x1fdc3da88010eae) (w 0x36406f81368453 0x2246e48b4502de 0x1d5c3e58145036a 0xc9411685c6826f))) (q (q (w 0x343c5834f0c4e 0x11344b98389109a 0x1e0c09b879d051e 0x13ec1f383eb0b6a) (w 0x1fdc1148b030d66 0x14ac43985810f6a 0x4de01e813f0b66 0x13bc2798c070db1)) (q (w 0xa0e4b088348453 0x8a42c0c41b099a 0x24246b942298a76 0x5640a681790652) (w 0x47456d83608b8b 0x4ec430832f02b6 0x15840e681ab161e 0x2e8c1db83b91212))))) (q (q (q (q (w 0x16ec00b85c50a3a 0x2bb41ca822909de 0x106c2668649180e 0x736277822913ca) (w 0x72c4b986e10bfd 0x63a0e6c229039a 0x11fc3b842298272 0x19264848cb28b8b)) (q (w 0x5c40583a91081 0x1f040e685bb099a 0x73609f803d026e 0x2bb42b7839510ed) (w 0x218c36c8c690baa 0xea627784f30942 0x194e18280350239 0xd9a359ca03064d))) (q (q (w 0x62c19246b5960e 0x504364c8790272 0x4ec43c41419556 0x2e82366c3250652) (w 0x22ac2eb8631060a 0x275c60588550436 0x320c0c5463188ee 0x1b34318821110f2)) (q (w 0x11d42a989b10bfe 0x4dc01e85bb0f82 0x8a22a9c1cd027e 0xf1c41a42298276) (w 0xea442d463187fa 0x4dc01e81cd0aa6 0x1b362668a028aa7 0x154c20d85db064e)))) (q (q (q (w 0x154e09f81370f82 0x1b5e484808915a5 0xa3c61581c305a1 0xcb446886d68db3) (w 0x175c63681f11446 0x5c2b8894b0c66 0x55c2e2813f0f82 0xd3c1a58c0b02b2)) (q (w 0xf41d487c10aa6 0x734266813f026e 0x72c2ff45538b76 0x1b2609d86c88baf) (w 0x2e8436bc5d90615 0x84461a8a5b0ee3 0x2bfc193832910f2 0x1f04581837f0d92))) (q (q (w 0x1b3436b83268f07 0x26c4553841b01de 0x1f042eb87c10f06 0x212c0f686f68baf) (w 0x2320f6c1f900ae 0xcb402f87710ca6 0xb7c00581ed0012 0x2361a780171606)) (q (w 0x23416f8ac70015 0x1582046c34f1606 0xe640038b0f0ae2 0xd3c0ac808d0006) (w 0xdfc2eb815702b6 0x1f0458183ed07ce 0x7b636482de811b 0xb7e3d48b470e35)))))) (q (q (q (q (q (w 0x5c2ebc50b1691 0x1132329c4a908fe 0x194c1c4c28f0712 0x21cc27d87c1011a) (w 0x7341d485bb0aa6 0xf4401e813f099a 0x23609b87fb026e 0x14ac439858113c9)) (q (w 0x4dc3fd8137011a 0xc2c2ec86b2839b 0xe5c4d885010836 0xea6634852b0282) (w 0x56466183b705a9 0x13cc26683a9065e 0xb562508c6915da 0x11dc5ed826d1981))) (q (q (w 0x1ebc4b0841b0bca 0x14ac26682d51076 0x16f42508c6915da 0x2340e6813f0f82) (w 0x62a16ac03d026e 0x55c49f83a9842a 0x1a0c0b385ff0b7a 0x31a457682d50a56)) (q (w 0x4fc0e687c10942 0x73601e8137011a 0xb564d585d91199 0x17144d5841b0505) (w 0x4dc04681cd0d2a 0x276c4d5408d899a 0x1fea0e6c9610836 0x16e4046c08d026e)))) (q (q (q (w 0xa0e2d887c0826f 0x2321e8c13f011a 0x322c38d45018b62 0xb0c62780d31212) (w 0x1ea417381b50112 0x24e22a9c83f105a 0x154c00b458185ce 0x23409b85010b6e)) (q (w 0x154e280881d007a 0x26bc34182290ed9 0x1d3c4788c0715da 0x13bc2a9828f0a52) (w 0x4dc1e8808d007a 0x114422b89aa8453 0xb0462582be8a53 0xd2c2c88b728aa7))) (q (q (w 0x2792329c327065a 0x131c192841b0b22 0x1334329811f02ae 0x1b26173883e8d67) (w 0x1ea4359826d16aa 0x1a541e8803d0a52 0x8a4280808d0b6e 0x55c4364501826e)) (q (w 0x14a447886530b22 0x2342db8695007a 0x11741354653851e 0x194c28046b388a2) (w 0x8a61e881370452 0xa0a280ccbb0c65 0x13845d04653827e 0xca457f83270b22))))) (q (q (q (q (w 0x12840ac814d02ee 0x92448684c689c3 0x18ac23a841b0bb2 0xedc1d789090112) (w 0x13342708cc31746 0x12846348aed09de 0xf4409b85b1002e 0x4de01e808d0452)) (q (w 0x11d60bc8b090dcd 0x330a270c7691105 0x22457684e108ea 0x31a404685b9002e) (w 0x8a42508137007a 0x260c0c54475827e 0x11d42ff8157127e 0x2bb409b89af0d06))) (q (q (w 0x23401e84a118d2 0x289c42041378452 0x233416a841b0bce 0x6d43d442d59356) (w 0x12a42eb4475905a 0x5c26682d508fe 0x26ac2ea88cc85ab 0x8a42d882d489c3)) (q (w 0x1a542db83d10b72 0x30ba16ac08d026e 0x114422e89d71296 0x3d423985928baf) (w 0x11ce46084e1135e 0x16444368157127d 0x1a5401e84730712 0x16c42dc83e507d6)))) (q (q (q (w 0x16dc16a86b309f6 0xf440468229026e 0xf4368808c807b 0x1efc50a87b4807b) (w 0x13c427680bb0836 0xf414187bb06b2 0x1004202408d827e 0x2edc059850d0a16)) (q (w 0x1f144b085090177 0x1edc3dc84cd08c2 0x1ac43df41378f7e 0x8a64ee87b682af) (w 0x17ec11489cf0f81 0x133409b85fb02ae 0x2343da803d0b92 0xd22046c653027e))) (q (q (w 0x233c37941378552 0x24cc086855282af 0x6a42e3410d8a56 0x158c13685df0c82) (w 0x55c0da858110fa 0x133408689930112 0xb9c29585b5002e 0x264c67486ea821b)) (q (w 0x4345a280d30e1e 0x5c6a185b5002e 0xd6444a84ed126a 0x13342da85b3110a) (w 0x25943d3410d807a 0x4340abc79d0e52 0x16ec5ae410d899a 0xd641ca847b019a))))))) (q (q (q (q (q (q (w 0xf42668885112a 0x179406689748353 0x13344b0841b1226 0xb9c16ac8350453) (w 0x259441c43898a56 0x133444283890e82 0x6a408684f10ff6 0x4362668157007a)) (q (w 0x55e39989651011 0x1fec41a89650e79 0xe2626685b30353 0x1e743cf81cd0f4d) (w 0x734696873a87a3 0x158c2c0415782ae 0x6d447782530b8e 0xf440ab87ff0fee))) (q (q (w 0x13342fb85b5002e 0x2a1427e83eb07ce 0x43401e83890a56 0x5a086c4cd0352) (w 0x55e2dc87fb1a5e 0x1ca2086c10d0b62 0x1a8a0d4c79d1a5a 0x1fec41a896113b6)) (q (w 0x13d426685b31016 0xd4c4518a8d072a 0x736046803d021a 0x7b21c4c5b30f51) (w 0xdc4c580a500c6 0x1bd4441871902ea 0x94c12c80cd01a6 0x16d400b88ef168a)))) (q (q (q (w 0x262c2f180a483db 0x1c3c0ba8037086e 0x34c37588831226 0x2d141298259019a) (w 0xb9c0f6822911de 0xd4c4518a8d09f2 0x16d400b852b007a 0x190468d85c683db)) (q (w 0x1bec2ee85e517a2 0x2dbc20d83ff08fe 0x203c4b0850d0a16 0x13340f687ff1072) (w 0x4341a988a309ea 0xf40e6852b0726 0xb543fd41ed811a 0x7b441f852b05ce))) (q (q (w 0x2341a988a309f2 0x7360e6803d021a 0x1e7c3d380bb12c1 0x7343ce87ad0f42) (w 0x13d42e484cd08c2 0xd4c4518a8d0742 0x2ee01e810d011a 0x4ec195826d059d)) (q (w 0x10dc4c586c10432 0x33406989130e36 0x16dc41f87a9168a 0x2ec2d885b9002e) (w 0xd4c4518a8d09f2 0x2ee01e810d011a 0x762086c4a10f19 0x171446641cd83d6))))) (q (q (q (q (w 0x17ec26685b50b76 0xf405d810d0bee 0x7b622b85d683b3 0x24c42ba8bb11879) (w 0x8a62d9852b115e 0xb3e0528d011015 0x15c461e8c6d03e2 0xd346ca42d582fe)) (q (w 0xb542de43d186a2 0xf9c1f6822907a2 0x13f4323834d06a2 0x133418981ed1642) (w 0x2ec08685fb011a 0x2c820ecc1d9007a 0x14ac29488af1b46 0xf405d85fb011a))) (q (q (w 0x302c6de41ed8bee 0x114459083510453 0x252c18181ed11f2 0x7642548c690cf6) (w 0x2ec2fd808d021a 0x35bc195410d807a 0x2cb45cb80f70b1e 0x10dc67d8acb0542)) (q (w 0x18ac5e883b71652 0x17ec04684a1112a 0x43459e853b0b6e 0x1ad207bc03d0176) (w 0x76623f89090a16 0x7620f6c90906c9 0x2940f6401f803e 0x73400f8c3d03e2)))) (q (q (q (w 0x252c254817f0b62 0xd441f383ed1816 0x2c8427e832f069a 0x5c07b85f70a52) (w 0x17ec04684cd0b72 0x2ec0868b3d0b6e 0x4ec0af401f807a 0x262c084810b031a)) (q (w 0x22bc18582931652 0x33245cd852b0472 0x126c315856f0ae6 0x3de2fd83531146) (w 0x168c2c782ab1815 0x33244a480f7167a 0x228c54685fb09f2 0x13dc27a874506a6))) (q (q (w 0x23405d801f09f2 0x25943df401f807a 0x4fc3da84cd0e56 0x1a0c2d98050811b) (w 0x2ec2538c448177 0x2a343e087b70f8a 0x13343dd808d09ea 0x2ee00f803d027e)) (q (w 0x2654436868315b9 0x1504370889506b2 0x11ea07bc16712e6 0x22541ac839517ea) (w 0x3dc29d852b0a5e 0x42605d801f007a 0x1b844ca8a1910d9 0x42e5c9816712e6)))))) (q (q (q (q (q (w 0x16e4ca805b10d9 0x7c417e817f059d 0x2fcc0058a0503d6 0x16c322834d06a2) (w 0x133423081cb07ba 0xf9c1bf828f007a 0x42c35984fd07da 0x2e00f80bb0212)) (q (w 0x2e34370805b07b9 0x2c29585bd12e6 0x2ec085828f08c2 0x156c487400b803e) (w 0x10dc074816703ce 0x2c00280091b9a 0x2482005c01f0212 0x306c1c1821b1316))) (q (q (w 0x21b4451805b171a 0x2c27c83530bfe 0xf405d828f0d66 0x4fc141800b803e) (w 0xd645fa88c08177 0x3dc2db85b90a76 0x7c05d800b007a 0x3d407c880a81ef)) (q (w 0x2492084c4bd1182 0x1c5bf410b86a2 0x3c41438bff05fa 0x13f41bf85b90212) (w 0xa3c07b85f70b6e 0xf42d8810b0d66 0x3de00f80bb0016 0x84012809b0c91)))) (q (q (q (w 0x7e400b893b18da 0x5340aa80f51836 0x16e44ca85ff10da 0x42c2d880f706a6) (w 0xf400f800b0176 0x14ac16488ae8017 0x19ec315856f1652 0x23427c8a8d0936)) (q (w 0xf400585fb003e 0x2ca2010c13f0f76 0x1b5444a862b16c2 0x2332046c7bb0bf6) (w 0x17dc2db85b113b6 0x17ec266808d0f6e 0x842dc8017027e 0x2da2046c03d0016))) (q (q (w 0x2a3424d89490d22 0x1eec2fd84f91b0e 0x7c09f8021011a 0x302a010c03d0016) (w 0x16c1a683510db2 0x10dc59d81cb031e 0xb4a046c5fb04d6 0x42c615867b147a)) (q (w 0xa3c135808d0a56 0x2c01085fb1676 0x2eea005c03d003e 0x7e00589ab0a52) (w 0xb645c680f30315 0xf61c6846c8043 0x17ec2768b930f09 0x18ac2b98894811b))))) (q (q (q (q (w 0x17ec04684a118d2 0x1ed453c872a811b 0xf1c63587e68177 0x124424a86a081ef) (w 0x42e2dd80168213 0x19a086c0f30869 0x134428640678b52 0x2cc34b413f8802)) (q (w 0x75c58b414d888a 0x92405580490036 0xa8c0b8816f0496 0x5b20aac36706ca) (w 0x2a606781030152 0x18cc1d981e905ad 0x59e254830108f6 0x41c0658bb90139))) (q (q (w 0x58408780a4820f 0x14b20bfc06b02c3 0xa34611418d9826 0x71c1468188831f) (w 0x34aa0c4c2d705a6 0x109426541cd870a 0x79e290883883b3 0x145a0f4cd390b39)) (q (w 0x26ac00f8bb30b86 0xc943e042398b66 0xa0e13c87c084d7 0x7a2150c6c50b39) (w 0x29620f4c20703fe 0x5e428c42cf89e2 0x2f4431542d589ea 0x2eec21c430b939e)))) (q (q (q (w 0x1bfa1eec60506ff 0x326221ac72f1a1e 0x7dc08e811b0052 0x99c18280350cd2) (w 0x11b2014c575109a 0xc1c3db4267884a 0x10e61a88b32860f 0x342a228c4cd098d)) (q (w 0xf1c0ec44578356 0x129e60f864e88e7 0x359a07bc0f707f1 0x136c26b84cb079a) (w 0x1c944b0838f070e 0x14cc2e64387878e 0x61c2c6438f8a72 0xda41c344bd8306))) (q (q (w 0x12f42128725071e 0x2240b94387878e 0x5cc1fa846c871f 0x2bb455741738996) (w 0x3b444743f597b2 0xdd408944bd8066 0x5443aa803314da 0x47c197834f0696)) (q (w 0xfd43f4415198fe 0x1f8c23f89990fbe 0x197403f8c9689c3 0x1f841b18ae5068a) (w 0xc143f687c90ea6 0x5b40e9879b05b6 0x46a27dc11f02de 0x31fc01984fb09c2))))))))) (q (q (q (q (q (q (q (q (w 0x13ee65387dd19fe 0xec45468ca90971 0xec40a781148763 0xbc64e8c8b0136) (w 0x47c3f1816f00de 0x329c63f803302a2 0x33fc18281e503d6 0x29204dc4fb0fde)) (q (w 0x1fa21d8c7e91962 0x14a63f184af0b4a 0x14a43f688990c41 0x179c327811b08fe) (w 0x26c08981530c9a 0x54463f803319fe 0xce65384fb0fde 0x3240a78d9f0ea9))) (q (q (w 0x18a415983088137 0x16ac42480a48613 0x3240a78755046a 0x29b408944fb8fc6) (w 0x47c22c830909f6 0x13ec4c4864c89f7 0x11fc3ef8c7f0062 0x138627087ee89f7)) (q (w 0xcc0a887dd09f6 0x13ee3f18c8b194e 0x1bc066809b0229 0x13ec08f816f02da) (w 0x329c63f80310066 0x29b452f811a8137 0x13ee63f8031023e 0x44c0a9864f09c1)))) (q (q (q (w 0x1f7427d8a5f19fe 0x329c63f803102a2 0x2ee43f441538136 0x53c294c0a509f7) (w 0x31fc01887e30196 0x192c270414f84a6 0x1f7467f81130612 0x54c0a78c7f0062)) (q (w 0x329c0a880330136 0xcc53681148067 0xc408f8153029e 0x3642019cca718fe) (w 0x1f8c645409b869e 0x5460ba8032829f 0x45204cc0991561 0x14a20a9c06f0ed2))) (q (q (w 0x65c08d806303d6 0x31c06587e301fe 0x3fe0ba803502a6 0x13ec05283bf1a0d) (w 0x9c08d81eb03e6 0x54c06580ff0046 0x3fe01a81750fc6 0x1f243a987e102a9)) (q (w 0x58c1a985ae82a7 0x7dc2e381110b62 0x32c25c4309833a 0x7ce0f983bb0226) (w 0x5742d883c50651 0x44404c80a50612 0x5d44d981f303ee 0xc146df4111806a))))) (q (q (q (q (w 0x54c12987e90222 0x22c01180250f02 0x4d401a814f0fc6 0x292011c06f02a2) (w 0x242088c06b081a 0x13e052804f0b6a 0x5d404c80cb1771 0xd40ba87e3009e)) (q (w 0x1fa407f802302a2 0x98c0a987808047 0x8e037802304a6 0x28a027c08902a9) (w 0x5d43f48cb113e2 0xd40cf814f0fbe 0x27e40b140918046 0x28c1ff8363065e))) (q (q (w 0x5d408e82db03d6 0x54401a814f0fbe 0x266048847f0046 0x26406587e309f5) (w 0xe0c01583be81ff 0x18c035811b032e 0x28c04e81eb03de 0x26406580c701fe)) (q (w 0x1f8c011809108fe 0x2f82011c03502ea 0x13ec04e406b93ba 0xf941c180370123) (w 0x31c446821100be 0x1a40af81650196 0x4d4011809b0fc6 0x2f7202fc1750066)))) (q (q (q (w 0x1d54064815f00c6 0x8c04d81750066 0x1d5202fc05f026a 0xcc0af806911aa) (w 0x4d4011809b02ea 0x57c034875500d6 0x8c04d87df02c6 0x5d40a78033026a)) (q (w 0x1fa2035c05f0062 0x3243aa8069020e 0x5d401187e300d6 0x1d54034809080d7) (w 0x5d43f180cb0192 0x58c4ee81148123 0x17c018806b0122 0x4d4011809b0fbe))) (q (q (w 0xce0ba814f0066 0x276c08a405f9a52 0x58c0af84cd012e 0x26c0a787df02ea) (w 0x17c01981350046 0x14341ff83b080bf 0x2e44446406b8062 0x1a40b284cd00d6)) (q (w 0x17c06380c90eaa 0x8c04d803302a2 0x4d40ba814f0fbe 0x1c32019c70d0047) (w 0xb6c1728633096a 0x1ae1368a2280bf 0xca048c4af0cf5 0x22e41b3872f05ca)))))) (q (q (q (q (q (w 0x12cc4c940338f36 0x2666558895012f 0x197a04dc0ad0cbd 0xa7c15f409d853e) (w 0x41e2f38b3881ff 0x192a08ac1a319a5 0x29f208dc34d12d2 0x5dc1fa411d83be)) (q (w 0x54615c8cb6829f 0x54e0118ce90dd1 0xb940848a3306c5 0x139c39780230e1a) (w 0x1f243a987e109c6 0x352c317415d8f36 0x13920afc6050c9a 0xd8c011872f1a92))) (q (q (w 0x1fb444c8bc918f6 0x9540ae87ef02be 0x1f243a987e104ae 0x1f7c3f18bb90f02) (w 0x11fc26687e9082a 0x1fbc0af87ec82bb 0x1e6c0ae803311de 0x143426687e31772)) (q (w 0x10543ef850f08fe 0x57664683ff0fd2 0xce0198c75189d 0x57e3f58da70fcd) (w 0x65e2ca8cdb0b0d 0x16cc3f287e70a42 0x7ce3f485b10fd6 0x7cc2e382530065)))) (q (q (q (w 0x1f940af85630fde 0x16c43cd87810b66 0x32c20f9cc8d0fd2 0x1ec0fc86e90236) (w 0x94c2e08c4f048e 0x46e2d987e5036a 0x7cc08d81970b8d 0x1fac3f38521026a)) (q (w 0x16cc3f2815f0ac6 0x1fa42d8879b0f02 0x964125411b991a 0x5740afc6e900f6) (w 0x16cc3f281b50236 0x32343c087e90f36 0x5761e3858a8237 0xb6c44c85751879))) (q (q (w 0x29020cbc11b0fd2 0x238409a879b0f12 0xe4c0da8755032e 0x16cc2d88b930fca) (w 0x1fa43cd8c8d0f02 0x10ea0cbc1350236 0x7ce19385e500a6 0x7ca108cbb90b8d)) (q (w 0x2e4c3f281b50f12 0x18043c088990b66 0x169c3a885b5172e 0x1fa43cd819706a2) (w 0x1fba0cbc1350236 0x160c0d741f392ae 0x1f9c0da863b0a9a 0x98e2d985b10fca))))) (q (q (q (q (w 0x1cba0f9c19703e5 0x54e3cd81f302a6 0x5b40b88d7d0581 0x3124572887b15ea) (w 0x1e6c3e487530fc2 0x22643f681970fde 0x1ba40118d3283e7 0xc160cb87ef119e)) (q (w 0x22643f6815303e5 0x18ba0a9c7e91336 0xa4c15f82db15f6 0x1e6c2ef85dd04da) (w 0x98a0f9c11b026a 0x1e6c2b1803306ba 0x22cc3f481970fde 0x98c182826884c7))) (q (q (w 0x2c6429581f30bce 0x1fa42b6879b036a 0x1fa44cd81531166 0x65c01987ee82a7) (w 0x264439740338f36 0x1f7c386847f0046 0xb6c02f82e50c66 0x1fbc43e82bf0fda)) (q (w 0x1e6c0da8153032e 0x9b401982590dd2 0x57c0118d088067 0x2262011c79b036a) (w 0x139c4ab82db19a2 0x65c3f780230e5e 0xc14684402382a6 0x1f7c5c98b7300be)))) (q (q (q (w 0x54c3cd80330046 0x8e3f4811b032e 0x16c45c98da91481 0x8c019c28b0346) (w 0x8f409a811b0fd2 0x8c2d987e48047 0x16d43c040238fd2 0x1e9a011c7e90046)) (q (w 0x236202fc79d08e6 0xc74022801503fe 0x1a8208dc16d02de 0x1e7209ac481090a) (w 0xa9c46c4153952a 0x40c0ee8013044a 0x5c408283670152 0x2a62f486388027))) (q (q (w 0xd8c12d825d0eb1 0x128400f410386ca 0x2e1c3f441059372 0x14842e9841b084a) (w 0x20f42dc87fb106a 0x20b4192886d04da 0x2df20afc1c70392 0x6fc40e815f041e)) (q (w 0xbd449387e8832f 0x179c159883f184e 0x1c6c5cd81150d82 0x85c1078c35042a) (w 0x6fc40e815f032e 0x57e0df83d1038e 0x30346ca82b105a5 0xb4a0cbc1bf103a))))))) (q (q (q (q (q (q (w 0x57c420832313a2 0x7760cb834f0e7a 0xb4c1368ba517a9 0x16e4197836305b6) (w 0x65c11781dd127e 0x4ca0cbc15f0392 0x1fa20eec197038e 0x298c26383850efa)) (q (w 0x1cf441a84dd178a 0x1b0409d87fb0b72 0x210441681ab017e 0x20f40e381dd023e) (w 0x57c0cb886d0392 0x4e409d86c0817f 0x98e0cb8c3283e7 0x1cf460482531171))) (q (q (w 0x83c05f4269841e 0x1b0402a826905a6 0x65c0af884104c6 0x1560e381dd03e6) (w 0x3ec41f8c0f143d 0x1cf442082b305f6 0x1b043fd84dd0312 0x1546068d951152)) (q (w 0x57c42081bf103a 0x7740f9873d032e 0x2fe16b8055838e 0x7643f440fb9a96) (w 0x47c3fd844f078e 0x16ec2dc8133106a 0x24001893b107a 0x2f5207dc0fb00aa)))) (q (q (q (w 0xf6c5484133984a 0xa144708a9282bf 0x16ec5ea80bf05b6 0x9b402a893b0b72) (w 0x47c5a782508313 0x83c1a883290266 0x16ec2dc8bd50312 0xa1413680551276)) (q (w 0xca452e86f68267 0xd8c128832f0116 0x83c16d836704a6 0x2fc09982ff1b2a) (w 0x3ec14686c1050a 0xbf46ca408b80aa 0x22c16c40bf85f2 0x4c1b1405580aa))) (q (q (w 0x5c40b680430027 0x22e40d876b0faa 0x1fa412882150041 0x22c0b8848d00de) (w 0xb2416582db019a 0x1c6c41f81eb00aa 0xaaa07dc0bf1b2a 0x12340454133842a)) (q (w 0x4cc15580210fd2 0xb6c066883f01f6 0x1c6c02a82c90596 0xbfc6ca4021817e) (w 0xc92010c02105f6 0xb2416d80fb91c2 0x86010820f00aa 0x154066899d0659))))) (q (q (q (q (w 0x62669b816c8267 0x1540668bd506a6 0xa3c13685bb0b72 0x267419441978266) (w 0x154066819703bb 0x2b3c295844c832f 0x85410b8a050392 0x123417a808a83d7)) (q (w 0x3d4045c71b0fd2 0x3341688b1101da 0x1540108215107e 0x309c0454263832e) (w 0x98c0e386c101d2 0x8410a883f019a 0x1fea045c19700aa 0x11fc4834197870e))) (q (q (w 0x98e1c68521131e 0xa3c5028acf0bc9 0x14bc4168263107a 0x8402a80cd0b76) (w 0x1b02131c8350116 0x1fa2079c0f301ea 0x16e402a80f304c6 0x16e459c883484c7)) (q (w 0xb44136883d105a 0x9a60108a050bce 0x9a431681ef1319 0x85402a80cd0b76) (w 0x22e010808b04c6 0x22c60682331319 0x85402a80cd103a 0x8601082d104c6)))) (q (q (q (w 0x334010821503b9 0x4ca010c26300aa 0x1541668263042a 0x359423540218042) (w 0xb9c3e240559536 0x4ce4d287aa8117 0x7763fd81310f81 0xc7a10ac2030b19)) (q (w 0xcc40ca426384f2 0xccc65e816e84d3 0xd9406f82dd05c6 0x1972145c17106ce) (w 0x5ac64b831b0662 0xb046438cf8854f 0x9be13782a702da 0xccc171807f010a))) (q (q (w 0xa2e1b283670516 0x7540ed8ad7057d 0xaae0698850854f 0x105a159c1751755) (w 0x5dc4a142c992b6 0x13d40bb851a8597 0x19344b48abe859b 0x12b4259872685a3)) (q (w 0x7460e887fa860b 0x16f2184c8ad100d 0x16d40104323847a 0x33821a6cb61002e) (w 0xec65768a4502f2 0x1e3a133c38d04cd 0x10e21ddc021168a 0x2ce43fc43bf89e2)))))) (q (q (q (q (q (w 0x1cea1f2c7fd078b 0x122440543f59672 0x174421283e4881b 0x105e229843c87cb) (w 0x32520c6c2190319 0x74439e443998d2 0x134c68941d19082 0x79446a8c348877)) (q (w 0xd361a682d688a7 0xae016802b1275 0xb60c7822f10a9 0x8bc2298c0b1149) (w 0xac40f2828f127e 0x21b442a818a83cb 0xb4637844c8317 0xb6004818f017a))) (q (q (w 0xb4c16c81e51329 0x15745bf418f851e 0xb640c780530a5e 0xb61478005005a) (w 0x1bd2029c1a316e9 0x79612c88350422 0x8460e082ff0699 0x1bea117c53f1ba9)) (q (w 0x17ec2ee445380f2 0xce2da803288e7 0x62a244c37d13e9 0x14ec6ee418b80b6) (w 0x12ce26e8de4895b 0x29aa0b4c00902d1 0xde40a544b998d2 0x13660c184d88297)))) (q (q (q (w 0xc1208ec5350239 0xde401c4305896a 0xa60ba80288073 0x5fa0a6c36d0299) (w 0x118402a417f82ea 0x2561b6809480ab 0x7a2164c3790591 0x2ab40c641e98306)) (q (w 0x79612981e4831b 0x2b121eec62507b9 0xbfc16b8561073a 0x1421cec5710386) (w 0xe040a540518c26 0xe620980388297 0x59a164c37d0591 0x20640f2416781e2))) (q (q (w 0xdf62fd83dc83cb 0x153201ec0e30079 0x2b6c31043818a6a 0xcee19d8b1487bb) (w 0x1f72270c1270e65 0x3de07b83fb1bb2 0x132c262811f18e1 0x139e0d5834c87f7)) (q (w 0x247227dc2510b79 0xf9445a4529834a 0x30ec05d43e58ba2 0x144e28988008177) (w 0x1f1a2adcdc10aed 0x1f122b6c80119ba 0x5022b8c70905ea 0xaac3db414186a6))))) (q (q (q (q (w 0x15de3f8879f0e22 0x1ca22c1c49b1589 0x2f2c400458f824a 0x16ae14e85488b23) (w 0x24c22d7c4430d51 0x22bc65689d3046e 0x22e04587968b83 0x1c1a2e1c6c90f51)) (q (w 0x18422e2c7171206 0x8dc4e9445988b2 0x19bc3ff4237995a 0x177619b8c5c8baf) (w 0xc1a2f1c2ab0f81 0xd1c3e34307913a 0x2ef22ffc8b70e56 0x287408e46038c06))) (q (q (w 0x2ecc35b891a823b 0xbc41b34611912e 0x18a607187a485e3 0x18a2320c91d0c65) (w 0x119e2348467071a 0x142c287840318f1 0x2b9c113865c8c53 0xd941b181db0c7e)) (q (w 0x136610f84d88c8b 0x191e18d83190092 0x86e02d821b10d9 0xec2324cc1b16fd) (w 0xb22329ccc30822 0x2462348cba3082a 0x1a5627a82d51286 0x29145ef891b0d21)))) (q (q (q (w 0x1a8e1808c888d23 0x13c427681a51785 0x23fc2e646a99602 0x1ac61198235084a) (w 0x47c6ed83290f79 0x8cc358852114c6 0x2c0427a84cd045a 0xca43df46b18d52)) (q (w 0x1cec531811f024e 0x8cc27a822d0d62 0x1cc2358cb01099a 0x189c1a646b395b2) (w 0x1acc3da864b157e 0x68c129854d0356 0x8d45cb8563045a 0x1fdc29084f50466))) (q (q (w 0x2c0435887f90d52 0x8d45cb883c8d63 0x22542b986b10466 0x1faa358c1a51602) (w 0x6ac2a646b39532 0x192c2908627069a 0x329c3f287e70046 0x1ac43598a990ac6)) (q (w 0x69435488950766 0x8cc11a8b9709da 0x27bc3cb46a99602 0x1312358c7290f3a) (w 0x1ac46bd87f7116a 0x63414c8ca7002e 0xecc2dc83d31532 0xf0431388950ade)))))))) (q (q (q (q (q (q (w 0x158c354852d0c96 0x8b40d2819d0346 0x13c427684f5099a 0x2c041198235172e) (w 0xb6c1b0422d8a02 0x13d439b88948467 0x12b625688208a5b 0x10d2238cc3908e1)) (q (w 0x225221ac08914f2 0x17ec4a546a98ade 0x1ace0ae87a68d63 0x5b4071896b0dc9) (w 0x1b2654f86f68d6b 0x8a2366cd770f39 0x24240aa46d18d62 0x1dac40d86d58faa))) (q (q (w 0xde430687648daf 0x217438746d986ee 0xd8a370c7dd0ffe 0x1bc27d46e98b86) (w 0xedc0b782c70ac2 0x247428b83b5075e 0xefc0d28527067a 0x47c2d382351576)) (q (w 0x193c11883250652 0x277c416423586a2 0x1fa441e87fb106a 0xb261648d6e858f) (w 0x2f3404c84350dc1 0x66460c80210aaa 0xefc0d2819d0592 0x8c41948b050bce)))) (q (q (q (w 0x193c2d38abb0db2 0x23dc28b860d06a2 0x6660d1895d046a 0x8d40cc8a6d17f9) (w 0xca408f895d0346 0x6661a8864f0462 0x168c109818d07a5 0x16f20c6c351077e)) (q (w 0x29c2109c18d0042 0x29dc2e842359236 0xd44164c42514c6 0x1fa40cc85e7099a) (w 0x298c5db87e6867b 0xcf44438329023e 0x6640c684cd06a2 0x22520c6c7fb107a))) (q (q (w 0x694109818d046a 0x2eb20c6c199077e 0x8b42768895126a 0x63430585a70a52) (w 0xd441df81a50332 0xb411884a6831b 0x634436805b132a 0xc0463e418d86a2)) (q (w 0x84e2e48ab28333 0xb8c57481fb0cb9 0x20447441fb85ba 0x37463042018402) (w 0xf5c1ef858681bb 0x7840eb854c845b 0x31a4158822883af 0x8a6656867b0d62))))) (q (q (q (q (w 0x21fa11ac4f70f0d 0x80c65f82470572 0x3674317433d866e 0x1efc29087bc875f) (w 0xefe5cc87a6876f 0x15aa1e9c20310d1 0x161467b43df8d86 0x10d61c683fd11d2)) (q (w 0x8a2253c6850419 0xe4434b4229846e 0x10ac21089670092 0x2edc1fe822d0746) (w 0xf1c5c589610a42 0x10ae201850c8843 0x13de36d86f1029d 0x13ee21281310995))) (q (q (w 0x1be4294c07702a9 0x96429445558fae 0x207c60287e08a53 0x168e29c85330fe6) (w 0x1c6a2dec0770ded 0x2f92306c1dd07c6 0xbe46bc467b800a 0x8ec1f581648d63)) (q (w 0x2f40c7423b80da 0xa3c2268c910182 0x1b666e7847a817b 0x46423b84550879) (w 0xb5c61385b511ae 0x4665ff828f01e2 0x11561f383eb0b8d 0x147465583ed12c5)))) (q (q (q (w 0x142c30c8cf487db 0x117c4d546f186c6 0x177c21b89f688bf 0x1c3665685fb08e6) (w 0x60c0c389670ecd 0x1cbe5db88088e4f 0x5c40b68073190d 0x1d161a9886c8e6f)) (q (w 0x1a423a7c5b5107d 0x1d3c00b469182f2 0x1d4e0b780890e9f 0x1a5422d80690b59) (w 0x13d428d8a451746 0x16b65798cbc88b7 0x112c1d584010239 0x188c28782a9044a))) (q (q (w 0xd8c4c383670c42 0xbd428287d70ede 0x57208ec71d092e 0xd2414f82bf047e) (w 0x28341b1825504ae 0x193c2ca859f106e 0x207c3b7830d06a6 0x211426a873f099a)) (q (w 0x1e44172883d09a6 0xaa415587c28553 0x19940da80fe8553 0x95c2d986a1105e) (w 0x124424a840104aa 0x142c2868a0d06c6 0x20f440f87d70ede 0xaa438e879105ca)))))) (q (q (q (q (w 0x42207fc71d0ffa 0x1d42154c9991466 0xaae2d385c70c4e 0x1814266847f087d) (w 0xffc5dc850d0a1e 0xcbc15488450556 0xd8c5b3825304ae 0xb6c17d82ff06ce)) (q (w 0x208440f87d70ede 0x125464042a98f22 0x25845db849117a6 0x16c426688370a16) (w 0x207c5b385a70c9e 0x1c743fe813f0a0a 0x15ac11f8be88557 0x160c35e815d0fd6))) (q (q (w 0x171c68b86770b2a 0x13342678403105e 0x142c28785b31772 0x18b423f88370c0a) (w 0x1f5c2ba884d0b62 0x210c09f8821103e 0x5763c8825704a6 0x20dc26a88fd0691)) (q (w 0x2a4423f8bb50a16 0xaac14d8ac30c0e 0x207c3b7832f02ba 0x4fc08e88430552) (w 0x1c743fe80ff0f56 0x1e4412b8255108a 0x143c267899e82bb 0x2bd433281090a16)))) (q (q (q (w 0x95c0ae836305da 0x207c3eb876f04aa 0x1ff438e8791027e 0x1f0c273824682bb) (w 0xaae3c883330442 0x143c26784030d41 0x10fe09f81090a16 0x1e4412a82ab06c9)) (q (w 0xd8c519815c8557 0x1dbc33282ed06ce 0xaac3eb881f087e 0x210c3fe813f0552) (w 0x1c7407f87ab023a 0x47612b82f081ff 0x1e4408e80ff1079 0x1dbc2aa40ff8e3a))) (q (q (w 0x57637c8259103e 0x350207fc0ff0f22 0x48432a8ae905da 0x3443f586910e7e) (w 0x343c0aa816f019e 0x1be44108089168a 0x1dbc3eb881f0a52 0x1e4438e80ff101a)) (w 0x1ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,16309264599),(6,98967590600794),(7,810742502202146832),(9,247614606660330014823837515786),(11,1425454),(15,1035949424827359432),(16,131953946189999),(17,14362787926),(20,75264524574524632911257745),(21,1094484123408851079),(22,133603213631635),(25,133606837543093),(28,72845750544066088493457553),(30,56630687973431),(39,450396249842376738),(40,1035928528602734689),(41,9335142475223409205418),(42,819718360006320198),(45,1094478076094898315),(46,517972787932651562),(47,8633895944856009097242),(51,72845898136035275971076235),(53,8633918495294235951155),(58,56630217678855),(69,1116994974383554617),(70,9335174031211086225629),(71,117659959230615),(72,76473745663674070125183129),(74,2332724718724998253256490438705158),(75,123708548259985),(76,1139536065151049873),(77,2312442300355490579888528234397719),(78,2312442301262406305528384630046738),(79,1117019163707097185),(84,563016481593196636),(91,8117414157133615882380),(92,1139544310817661106),(93,12483526670),(94,1094498968627798199),(95,1080965627676819609),(97,116010826260627),(110,391845606865551379),(121,1080982120351064202),(123,1053968771003842574),(124,9150666050926625734753),(125,102816283967544),(126,8929066404873044705419),(127,133052585148530),(129,14315218391733132083217),(130,9187514500331140153544),(131,1103445137805860914),(132,123314123386405014953541657),(133,1892398),(134,972895731307700371),(136,72845344589573134576918664),(138,9335174029561348718773),(140,596756620140142950258021163161),(141,17780452848009836217045239751548026898),(142,3154452505),(153,1089971173032910862),(154,123314123386405015691821122),(155,2515308499047396165929477815418908),(158,73450656103665879947215002),(159,6510305357),(160,9335146978822566682758),(165,75264598469620858474914005),(166,2028471242300489109506482273075206),(167,1085492869622636697),(168,891353099860532900090033365032),(169,6715132805171774930966),(170,3689646078708750237710),(171,16108052636),(174,133050571571247),(175,37480722136060135406370850),(176,36558171682005433899783182154179158156),(179,9187559539076192723097),(180,76473192009125538680750227),(185,409875400349663254),(191,4462667441652123926058495919726737),(196,16107405334),(197,8965964399369407094918),(198,1139534413333717165),(199,1094477526070411414),(202,14905419600110310195234),(203,1080932637764051031),(204,1121523313090437255),(205,136904567431383),(212,100066027552815),(215,56628540203050),(221,10846928735012546469894),(222,10847144912192706764806),(229,8966158069546815512711),(230,13355319343),(231,1035923583082487942),(232,138554573144220),(235,56631425966121),(236,517963990765748250),(238,16107651099),(241,128108541304966),(242,71335257478441286274261039),(243,9150638968851158327395),(244,2515288694122941222529935329083398),(245,73449143452635238231269527),(246,131951059501103),(249,1080966725443477638),(253,960671695807917995167299452962),(256,463903200903553035),(260,10994520702001000833034),(261,10994736874783114616842),(262,10994736881380184383498),(264,1121499123834757255),(265,9298280541962477576307),(266,481939041164943407),(269,73450877464594764998754476),(276,1139547611231650008),(277,309521583517147093152165019677),(278,58830449418317),(279,130304208887976),(281,12415631408),(282,1139544310683238557),(283,1139547611231649965),(284,75264524628598618725212360),(285,507612242114560930430376452250),(295,9298276039460415529135),(303,247603725700719154157431570448),(304,16616688715104353277841031299877453839),(305,517946396431958042),(307,517970588104056854),(308,122105197404644304371384354),(309,1080967276608700474),(311,16616688732438838410733783525577801734),(319,11289668611578937106450),(320,11289920813158069854226),(321,1080966172868272179),(323,1094492919233421465),(325,3689646084756601176098),(330,950361788171845811),(331,1103514961828012178),(332,599232499111769452597506064552),(336,1747464832456163372),(338,1819518574713471015),(339,265742617873309737),(342,9335174029561348661427),(343,139102986346675),(345,65289410557456870878118033),(355,8929305124244289142834),(356,56826413126651923451830359),(357,1013430875927584921),(358,1139534414742790297),(359,9335169527061703041229),(360,76473487305652255388516522),(362,1139534415279661201),(367,131953610391599),(372,544992183451983894),(379,614054529363309102598229131288),(386,76473487373228242582053017),(387,9150593969143265067104),(388,8634112177563386011744),(389,9187577559522083528914),(393,136904567079064),(394,284756435575738605669514952710),(401,131957100691503),(413,563013732276854829),(414,4612167936026800947247),(420,2515266397298923014271456770277404),(422,102816686727334),(426,131951865110616),(428,9335079445721964552407),(431,12684034096),(442,1515580),(446,76473745672684019904045256),(447,8929260078351202803912),(448,56631627628582),(451,563013182521303127),(452,15503638582),(455,3154329622),(457,1139544311555645621),(462,1121523315976364201),(468,842269349062525062),(471,75264635376617605148655798),(472,9187505493130878361745),(474,136903225057464),(475,8634112156672665083962),(477,131953946189846),(478,8486322008206566809616),(479,8634112154473641828406),(482,8633598707281676681266),(486,58829979664395),(487,12175328519691929477130),(488,1139542659805175976),(489,3948067134974747607087),(494,9150404799263123865688),(495,1837534625711849512),(497,5838684185),(498,73148646198803254827737138),(502,68917073689703725948608653),(506,70727916354087589706612764),(509,56825417187133271686398026),(514,20106885878558996460207921833785753618),(515,8633778856763591450706),(517,68917073721255861844885649),(518,1080987070233772121),(523,134706416476306),(528,2332742054721878788405403396096014),(533,6510313545),(534,12470404365078758055954),(535,12470512451469814947858),(536,12470512453668838203410),(538,3948067150367910387726),(540,9187491977384999256209),(541,563003285842878523),(543,15052993577442152562713),(550,1094498968359362743),(551,8929260077797285707910),(552,121502142447642),(553,136349106503695),(554,1085495068377850032),(555,11207565354),(556,1135043461982658740),(557,5132043911673302775957305420914833),(559,1035946675981140177),(563,1035927975759634514),(568,12483526683),(569,1139547611231699154),(570,1080990366620311591),(572,7969961796231957798986),(580,9335147007963584798933),(589,1121521666105204940),(590,1026940026482163865),(595,14905446625006609326090),(597,9187564041576979857568),(598,15369683058),(599,1121521666105114777),(601,563008783400787997),(603,68725986951245),(604,9298280542513307295960),(605,74961702814824861019668632),(606,6752269527285920596103),(609,2312442299146564760276648040136722),(620,262473513392673069347169959946),(624,8264843959346414444571),(626,123314123386407213708361757),(628,2028478672963555933725056765018140),(629,2515266406971510306941989988876316),(635,8892344039765488893968),(637,517963990765748283),(639,7932775542222855282762),(640,136904768684209),(644,66526963793993),(648,9335137994166656245969),(649,1135035759427813468),(650,134704335314994),(657,194620672491619),(658,194621209395299),(659,16242262243),(660,450396249775161361),(661,15705358563),(662,1139534415615557660),(663,1859759),(676,282270278373146871828672757766),(681,8486186851839771033647),(682,73145325262443629743824930),(685,1135035761441079388),(692,1621353597059530792),(694,138550948364335),(696,1116994972370288697),(699,1008908583327432800),(701,1080992019110232232),(702,1117020816129196200),(704,8965662612559271223334),(711,819740900195745819),(712,138554169589835),(717,32947139636544433371283490),(718,1639378441399271468),(721,16242098277),(725,282270278373169389826809610246),(726,2028404386283632045547957185093638),(727,282280555386464868729455443986),(734,131951059394575),(735,65289927079803932852248712),(736,626472924476817994562544238760),(737,136355549462585),(738,69519949927261940864114712),(741,4612203982967640916019),(747,1116961433104900151),(750,68723436609561),(753,1080966171257659417),(762,297140974714950986839901093940),(763,123160135016604),(764,14942159963120948363279),(767,138550948626493),(769,1139544311152943261),(772,972895723186774042),(773,9335169527061702738093),(774,131953878827095),(775,1135041812513841332),(776,76473561187224485581480148),(778,76472970648196653763477643),(788,15053106169082507100226),(792,1080992559536848910),(800,9187523509180333392056),(801,131957099561019),(802,14315236406133789261858),(803,2150183024130998385228195511517224),(804,73450729886136926427529366),(809,9187505493128194007185),(810,14351864145614343323654),(811,563016481592983602),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,2269453),(820,1121523864993988761),(821,76471457997153916479946886),(823,68727597391927),(824,14499591230488700059682),(825,8412728726285708402833),(826,14794739135668052885538),(828,3187043),(829,8929061901823173116039),(830,3186983),(832,3186987),(833,972895730502393991),(835,1121530462131069129),(836,3186995),(839,3350835),(840,1026944424528289937),(841,2515266397298923009767857142906908),(843,2028448957264014187361744988487686),(844,517970588104065111),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,1121530462734835865),(851,2332739578841431260239334627360802),(852,76473745618639724729868509),(854,3318099),(856,55315034689386229911437448),(857,8633895941007986835498),(858,100065222516762),(859,1139544862318362829),(863,1089951383434608754),(864,131951194357894),(868,131951059755067),(870,102266795638811),(872,76473745663674070930456748),(874,8855085728705661911054),(875,131951059394574),(876,69521204589650608743833750),(880,1117010365533552730),(881,8389066805),(884,136355549462588),(888,4612231007314788442172),(897,136355213951096),(902,626472924476808984064419119286),(914,409875400350056518),(915,15704219683),(919,8634085085595334041626),(923,14351864159359312510993),(930,9335146978823103660189),(931,824241204979908742),(933,819754099772031030),(935,16643981358),(937,16643981338),(938,963869287847886934),(942,1008905284121591904),(944,3959832605),(948,1237006),(954,101167352135706),(956,1135006073687965820),(965,73450729886136926427529384),(970,544992186337779753),(985,9150593984536695742522),(1061,3154460689),(1062,1121528812863414441),(1063,100609340956698),(1064,6107389974),(1065,136351925075990),(1067,102816283074587),(1068,1008908577555570715),(1071,72538648572195291275821096),(1074,1094475876802961555),(1075,6107389966),(1076,463901001410535466),(1077,8486470663287348846742),(1078,1094478076094898346),(1079,131951865110621),(1080,131951864815675),(1081,133605831188693),(1082,1080956830509482038),(1085,136351656902704),(1086,66524144877606),(1087,68723436617776),(1088,1135043461982617785),(1089,118211527385238),(1092,8389091384),(1093,1139513522008596634),(1098,1139536065151606984),(1099,16980418780),(1101,9150593984536427307062),(1102,1117015865104793657),(1103,1121496924475826326),(1104,14315123807345938333762),(1105,16980418748),(1107,16309330098),(1111,1139547611231699122),(1112,1139547611231748312),(1116,8389001245),(1117,1035930179346415677),(1118,8892357587952868188320),(1119,123155772080155),(1121,16711983288),(1122,842274297670213779),(1123,6241755206),(1124,138553498763357),(1125,481918149437284378),(1126,9187577558973267247304),(1127,3758481425),(1129,1035927975893524519),(1133,2170465435547780508135207559380998),(1134,481917598876090382),(1135,1117021357562339383),(1136,1548344),(1137,136349642858551),(1138,9150639005139001606187),(1139,116005658124347),(1140,463901001343385614),(1141,563016481593065532),(1142,463924642386993199),(1143,8120623152),(1145,1139531660124684344),(1146,1139544862318485724),(1149,517946946456313882),(1156,131951059410991),(1157,131953073455153),(1159,1035946125889290374),(1160,118211594215559),(1163,118211594494102),(1165,1026944424662982860),(1167,6752183927553227538483),(1168,136351858401432),(1172,1925166),(1173,41210956514417442177399991615158886540),(1174,11677687867),(1175,8486326530506415587462),(1176,1026919683100868776),(1178,1085492869623087313),(1179,8892393620597372199057),(1181,1094477526070509718),(1182,123709555318944),(1183,1094477526070542490),(1184,1085497268138287153),(1185,123709823721632),(1187,2028466291749516060052333485178886),(1190,819734300642893839),(1192,563016481593032760),(1193,563003285842837578),(1194,247615514018863101733507317766),(1196,50033618018329),(1200,58830046847058),(1201,1026944424662892697),(1202,58830046847005),(1203,58830449500202),(1205,213009),(1206,3959660566),(1207,563008783803703322),(1208,385050),(1209,1099011914909311159),(1211,6107144214),(1212,2312442300960211771139970346336296),(1213,180241),(1214,101708516966422),(1215,53332421574685),(1216,5838921754),(1218,83568923975735),(1220,14831853656),(1223,56630755123222),(1224,68725987016733),(1226,1094478076094898330),(1227,950328247362216010),(1228,68725987041368),(1229,1974318),(1230,1269782),(1232,30790016974873),(1233,20771621605574722358532351492748804162),(1234,5838921742),(1235,5838921745),(1236,8929061901822569136274),(1237,1035946675981140168),(1238,9298001285247925452954),(1239,1094493471136735379),(1241,1117015867454570701),(1242,47832514355250),(1243,616567892894588977933727752392),(1244,1121520017039089872),(1246,8486331036855090684078),(1247,481935191867539503),(1250,50033618018359),(1251,56630755123282),(1253,1121529913046130869),(1254,1974294),(1257,1139547611231781084),(1260,68725987041360),(1262,14832836705),(1264,134698563764284),(1265,9150634522432981614804),(1267,8120664089),(1268,119305132736616),(1269,5369282577),(1270,1121530461929537689),(1278,123709354016928),(1280,68723436568618),(1282,1094477526137757862),(1283,58829979664443),(1284,6107144209),(1285,118761684860945),(1287,1378133375638200343),(1288,3959881757),(1290,121503216263250),(1291,1094477525197996179),(1293,1450044),(1294,2454431560583041301546289728946210),(1297,8633918497494601515146),(1298,133605831123122),(1300,1338782651207984607975840436797446),(1301,481939041164943371),(1302,9187451394952519974969),(1303,8389091376),(1304,15089828501748159987722),(1305,15089999657227509891106),(1307,68726658129949),(1308,68725584314397),(1309,1139531660124684313),(1310,14564352151),(1312,8633923006042299809964),(1313,1085491220019650705),(1315,123616539322239865447612450),(1316,1450040),(1317,12507189738243388162054),(1319,50033617772569),(1320,7718191139),(1323,133055471313042),(1324,9335169527061703000269),(1329,517964540790104090),(1330,1040450275608289415),(1331,110016824859400576166346795),(1332,563016481593114706),(1334,1237018),(1335,1139544860908806301),(1337,139104597278776),(1338,563016480385105980),(1340,6107144206),(1346,1139544311555875029),(1347,13282200732404309229640),(1348,517973337956999259),(1349,5436432410),(1350,1139536064882999453),(1352,37480722140563735033741346),(1353,626472622208523650349258932396),(1354,517963990832963606),(1355,8120508433),(1356,1089989871509602502),(1357,517963990832963654),(1358,58830449516621),(1361,76473192009122789901680778),(1362,76473524199153047258488986),(1363,1040450275608019079),(1365,846779546028187787),(1369,9298280542513911234761),(1370,32989308600349),(1372,616564265785070719723181252782),(1376,58829979566127),(1380,481941791085092911),(1382,9298280542513306992820),(1386,1013428126947156118),(1389,136351656902713),(1393,15089733922307694616582),(1394,8389599285),(1395,8389361717),(1396,14315123789751940145186),(1397,14942272563556993163270),(1399,8412728726288929980573),(1400,1639378441399312428),(1401,3959857177),(1402,14905419600110645796898),(1403,133605831155925),(1404,1139540462862295197),(1405,119311374639250),(1407,1094478076094660755),(1409,1121529913046163637),(1410,103366643761299),(1414,1121523865061097589),(1423,2089335797133173826439968242941962),(1425,15369437304),(1426,517946396499173414),(1427,29922832695026112912244742),(1429,34758831188952601950822447),(1431,8486511180284925698087),(1434,1053905541636317274),(1435,1121517817747382456),(1438,9335174031210683580598),(1440,56630687957006),(1441,138554573062232),(1442,385046),(1443,3691372569),(1446,48384350765111),(1448,5838921775),(1451,131953878859803),(1452,1425434),(1455,163425616307353245215308726278),(1456,1237039),(1457,56630687907854),(1458,1080990360245190670),(1459,1089970077414260850),(1461,9335169527061367193780),(1462,76171477315281164759933111),(1463,6510313489),(1465,9298276039463032750258),(1467,121510397894802),(1468,9335151508261589835914),(1469,1089998668676251814),(1476,58829979648070),(1477,58829979648014),(1478,968374537145409671),(1481,1974499),(1483,1139547611231781052),(1485,9335151511563211866284),(1487,123709823385689),(1489,1026944424327389329),(1495,74962293209714411527602344),(1497,8892357587952868196564),(1499,58830046847002),(1500,1085492868750647441),(1503,486447590205251631),(1506,517972787932479526),(1507,9150422813659485626426),(1512,1049465171511795922),(1514,76171477310785264868442162),(1515,123709823844433),(1519,8412728725739174199456),(1523,517972787999858726),(1525,1135033558256771143),(1526,8486475169636828758150),(1528,1080987619922960528),(1529,1099011915244781735),(1532,8929233055646141317142),(1536,1139543211641249949),(1537,623996742166819330510323900585),(1543,1135040163111444597),(1544,9150404784419448447030),(1547,123615100178949695544115210),(1549,1094477526137757831),(1550,68915671629080378624761991),(1552,5132063722038993922395282962063532),(1556,69823878640316744065187990),(1560,810742502202212376),(1563,68915745411550324989280394),(1567,123152483745867),(1569,117657945169943),(1571,963872585039691799),(1572,117659959230487),(1573,8486186851289478258711),(1574,1035926881885814886),(1575,463901001410535438),(1576,9150620988537844391975),(1577,4966629423),(1578,56630687907887),(1579,47832514355238),(1580,136123914136696357036982884273683326713862),(1582,4026982425),(1583,68915671629080378624622727),(1585,101167352135727),(1586,5111721881337825933207185560600721),(1587,1139540463197847709),(1588,16711983320),(1597,8120967241),(1602,12470512453119216607250),(1603,14351864159359312551942),(1604,1121530462734844057),(1605,1026944420635943057),(1607,270248417060904986),(1608,1094498968627724434),(1609,91812912316438),(1611,14351864157160289263626),(1613,481918149437112331),(1615,2250768520160596942870),(1616,274752016621166614),(1618,112434676557185976996626482),(1619,14362820694),(1621,1026944424863801489),(1622,1139547611231649980),(1623,3691102215),(1627,13282196221657587449894),(1628,3691372561),(1631,481918149437308975),(1633,9187505493131415257245),(1634,1085491219751239825),(1637,66497856761726133561598092),(1638,13429788190844796633130),(1639,168797834445712715574075383027014320848930),(1642,8633913981795178340410),(1643,15053083652733704405030),(1644,2434144198313054525625848377425954),(1646,6107389999),(1647,247607957051781782249547120655),(1649,8120664119),(1650,1116992773615460380),(1651,1135043453593067613),(1652,66524144853009),(1653,563016480385097815),(1654,1269807),(1655,9187527987488173162550),(1657,3691323409),(1658,563013731606028348),(1663,1269911),(1665,1425423),(1666,66526963794007),(1668,117659959230511),(1669,3154460710),(1670,27202970889757340920266758),(1671,5838856217),(1672,9335174031210079502548),(1673,436899747497435195),(1676,76473450448206100000374941),(1681,1139543211641364653),(1682,1116992772810154000),(1683,1116992772810178607),(1685,5369282607),(1686,6107291677),(1688,119305401016349),(1690,138554572505149),(1691,16107405339),(1693,1135007169977983024),(1696,3758530589),(1699,3154403342),(1700,123616354679154344234074141),(1701,1548473),(1702,563016481593065501),(1703,136904768684089),(1704,3959660558),(1705,12281315375),(1707,2250768515762013560846),(1708,1121529912375025817),(1709,11677425712),(1711,123151745245231),(1712,12483526703),(1714,117659958722583),(1716,53332421484570),(1719,10470252679),(1720,138554572505144),(1722,2535548817784198423396314847182882),(1725,468430991934283823),(1727,9187564034427402395801),(1728,1121528812796190873),(1729,118477903405421912725274630),(1732,65288783476248604570755222),(1734,56631426211878),(1738,131953476337832),(1744,481941788937347119),(1747,4243233079294842822703),(1752,131956831084615),(1753,16107651119),(1760,138550948364315),(1762,9298276038914215706680),(1763,9298212957725321977899),(1765,599232500034174211926862971030),(1767,1035937327380496551),(1771,9150548933144977547322),(1773,1035913683047768091),(1781,131951596871737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21141a38c8b0e7d 0xfac28142a98132 0x32ac1f689fd1256 0x53c04c817b012e) (w 0x96441e86f9082a 0x3fc3c8882104a6 0x207c3eb876f009e 0x2084154404f8f22)) (q (w 0x1dbc1b2855501fe 0x3312154c791103e 0x96441e86f902f6 0x13c25a87910552) (w 0x2bc265404f81fe 0x278a154c12b02da 0x12f417e81f70196 0x294358806916ce))) (q (q (w 0x5d40278031004a 0x5d40b0402581fe 0x1afc01280a282c3 0x3fc0ba80c7021e) (w 0x1a7c2208382804b 0xbbc0898af5006e 0x58c197836305b6 0x4cc0b08063004a)) (q (w 0x127425787eb1086 0x2d14066882102fe 0x1dbc3eb815504a6 0x2240b7811f103e) (w 0xffc07f81750f22 0x133428784030802 0x96027880d0a16 0x43e08b8d4b02c5)))) (q (q (q (w 0x9c034803916cd 0x44405180a50706 0x9e0ba88210062 0xe0c5b385a907dd) (w 0x29402c8037006a 0x9c35f80630142 0x43c06380cb0192 0x142c1ff84cd004a)) (q (w 0x20f440688210a1e 0x5541298b45019a 0x47c40f876f0fae 0x13c3c8808902de) (w 0x19a012c0ff02ea 0xe0c5b3823b02b6 0x15c02c8037006a 0x1afc03180a1014a))) (q (q (w 0x32c0648bb9004e 0x9e0ba8821018e 0x28cc63284410d41 0x10ac422832f0802) (w 0x133454683630a1a 0xacc08b810f05b6 0x5d4012847f004e 0x20f440680ff1042)) (q (w 0x95c1298b45019a 0x207c3b787d702aa 0x1e44044816f023e 0x4943fe4025809e) (w 0x2240b780250e7e 0x963c8815d0f22 0x5ca013c0d31941 0x11aa018c42701b6))))) (q (q (q (q (w 0xd6287817107e6 0x94201bc4cd11e5 0x16d441e403983f2 0x7240284025804a) (w 0x327c1b1404f838e 0x13d4165405782da 0x18e30b836280b3 0x1a6c13a84230ba5)) (q (w 0x2a4436286c70caa 0x6411381df0b3a 0x93412383a7008e 0x14842c683db17ce) (w 0x19e2d8871a8033 0x1b6a050c5b30e35 0x12cc42586ff0d22 0x19c38c87150406))) (q (q (w 0x29644a8a588147 0x287419b84450c79 0x187419d85cf04e6 0x29439085e90b9a) (w 0x1c2c38080250a42 0x1c7c38b83d50e2a 0x1c3c051899a8193 0x28e38d87090e42)) (q (w 0x179423782d315b5 0x32fc310826d05b6 0x1c142f3832f08fe 0x16942da86110c9e) (w 0x1c2406480a3112a 0x1c6448d849f08fe 0x1c7c05080670a56 0x1c5424c871b0942)))) (q (q (q (w 0x113423786488147 0x179c3108adb05b6 0x225405285b50c22 0x14ac48d849f08fe) (w 0x128438f80a100ce 0x28c38a84990e36 0x326601878a814b 0x173420d8b6110d5)) (q (w 0xb6c06480250a42 0x1c6438b87050c42 0x1c7c1ee85b50e3e 0x28c38d80a108fe) (w 0x32625080a500ce 0x9b43828adb0b89 0x944b985df0b6a 0x324065c5e70bd2))) (q (q (w 0x1c6c05180a50e42 0x1c7c03380a10a56 0x32c38f40678942 0x96436d40a18a56) (w 0x145c20a83650147 0x296033863d099a 0x1c4c38587010a51 0xd1c37f86910db6)) (q (w 0x16d438a8705014a 0x2862d887210142 0x145c5d9843308bd 0x3260058024814b) (w 0xcdc38f84cd11d6 0x32e05087090e42 0xbbc290859b0c75 0x96c12e85cd09b6)))))) (q (q (q (q (q (w 0x17a4475836506c6 0x9436d841b0e1e 0x145c052841508be 0x28438483370196) (w 0x19c38a87010e3e 0x8e2050c7170e42 0x19c38a89b9081e 0x2d1438240cb8142)) (q (w 0x7c0058ab281ff 0x16cc05080670196 0x16cc00580a4803f 0x3fa050c0670e2a) (w 0xf1c23c80cd0b6a 0x1c3c26685b10e32 0x32e38a80671766 0x165437f8af90e11))) (q (q (w 0x5bc2c381250262 0x16c438c8521078e 0x1c5c05080250e1e 0x145c20a86db00f2) (w 0x19c00f80cb09da 0x1aa4458401f8b66 0x13d428c40678452 0xcdc51688888143)) (q (w 0x7e00f871a8197 0x3fe0b680150629 0x43e26784d11141 0x2e6a088cb3d0049) (w 0x1e437241139842 0x1c4406b8bf88267 0x13bc49a8cc281af 0x576069801e82b7)))) (q (q (q (w 0x158c5f341619892 0xce4139831a82c7 0x5760ae8c4282e7 0x1ffa0bfc1230e81) (w 0x920e3c8391716 0x21c41b241c9942e 0x2c65541f78f82 0xc6c2e584c68017)) (q (w 0x31433380608473 0x107411380410126 0x5240a3863f15ce 0xd1c26e8a3906ca) (w 0x5b406d8a4f14f2 0x14dc31c4041824a 0x65c42040618a72 0x89c2cd4093906a))) (q (q (w 0x1b40348418818b 0x51e294801680db 0x2f665380bd0045 0xc20a4c42514d1) (w 0xb7432340318256 0x920cbc1db04f2 0x1784012423b8bbe 0x9d62e4852684b7)) (q (w 0x92155c5db0049 0x172421e42b38baa 0xbc62fd80248597 0x9217ec6010049) (w 0x10dc01243158866 0xf762ec80248673 0x92147c28f0049 0xa4c01243eb8bfa))))) (q (q (q (q (w 0xa4614880248527 0x921f6c44d0049 0x24ec01243ef93a6 0x10762448024881f) (w 0x92211c5c91531 0x21cc0124427950a 0x10ce51280248857 0x9221bc9af0049)) (q (w 0x172452c443d954a 0x122657b8024889b 0x92248c5c91351 0x172407e44959606) (w 0x125e2e484b881fb 0x9224ccaff0049 0x2db4012449f915e 0x12e65b980248967))) (q (q (w 0x303a25ec5c90c15 0x306c01244c78b92 0x139e4b9802489b7 0x92277c86d0049) (w 0x2e5c0124527940a 0x15ae2e48b6a8aab 0x922c1c5c91525 0x272c01243938726)) (q (w 0x16a665680248b3f 0x922e2cc910049 0xa1c01245cb90ca 0x17562e48dc4850f) (w 0x372a14cc5c90531 0x17245ea45d98b92 0x177e5f980248bb7 0x92127c24f0049)))) (q (q (q (w 0x2e4012414b8296 0x113e2e4844e8173 0x920e5c1cb0049 0x4f4012405b80b6) (w 0x16062c08024827b 0x2dea167c5c9059d 0x24fc01245e18b92 0xdfe2e4837e8bcb)) (q (w 0x922fdcd110049 0x234012447388e6 0xa5e2e48296811b 0x922fec5c90c1d) (w 0x7ac01240918122 0xb462e482d083d7 0x92300c9950049 0x172456640338066))) (q (q (w 0x63e0c780248c0f 0x295a0c5c18b0049 0x1724182460b8b92 0xb60168024860b) (w 0x105a307c8a70049 0xac01244178b92 0x14e2e480528057 0x92163c5c9058d)) (q (w 0x5040124237846e 0x184636880248283 0x92301c6030049 0x86c01245c18b82) (w 0x189e32480248437 0x92316c70d0049 0x1d140124235846a 0xf962e483e48c73))))))) (q (q (q (q (q (q (w 0x19ea2d1c5c90b45 0x8a4012463d8b92 0xebe1d780248453 0x92052c0a50049) (w 0x1724089406780ce 0x35e2e480d68227 0x92005c00b0049 0x2f401245c99ab2)) (q (w 0xc5c10f8364804b 0xb7415d865d0666 0x21c43e040bd85c6 0x18fe5f882ca862f) (w 0x192624c83a90651 0x162226ec4dd176d 0x121c3ff46678a42 0x50c0b246778fe2))) (q (q (w 0x2b6c4a840b7816e 0x59627889b28287 0x1334250850b0f3d 0x27743cf44f188fe) (w 0x1eba33dc7a306b2 0x13c43d6867b1a9a 0x1e7a278c729099a 0x25444c88adb0946)) (q (w 0x19ee3d6872908fe 0x1274226c44d0f51 0x19ec3d784f10f46 0x1a6e56d88f28d2b) (w 0x1eb433d87af0d2a 0x1e72278c4f108fe 0x1e7c33dc47f12fe 0x1ca234ac7290942)))) (q (q (q (w 0x1a54278467b8cf6 0x1a56698872889e3 0x1aa63d28c49131d 0x12d44b182cf0f51) (w 0x312433d879f0f46 0x1e74011847f152a 0x12d4624467b89e2 0x8c23f81528d63)) (q (w 0x26443cf46bd89e2 0x1ac43d7872908fe 0x13c6278867b0d7a 0x16543d484090b8d) (w 0xd1c45c863b04a6 0x1eba1a3c9630ac6 0x1eb2204c67b0d2a 0x19ec3d784f10286))) (q (q (w 0x10243cf834708fe 0x13c43d68c110c3a 0x1e8c394867b0f5e 0x326c291414388fe) (w 0xd1e33c8655190e 0xcdc1a386bb150d 0x1a2c34e8a86868f 0x17342a2834704fe)) (q (w 0x1d2423283a70cae 0xbbc2f4861d0f32 0x36c070847f12a2 0x102602a8022868f) (w 0x1a842748a3311d5 0xd1c54a8469083e 0x8c1ea8409074e 0x1d243d084a312c6))))) (q (q (q (q (w 0x50c0a287a30f32 0x17a430e81e10a0a 0x254456d847f12a2 0x1b920f0c47f0c26) (w 0x54a1a3c3b112f6 0x128425a80231892 0x54e23f81e10f5a 0x50c25887a3068d)) (q (w 0x1a6a0f0c4a11892 0x7843d684f508fe 0x7860a181530f5e 0x4cc1ff8b8b0f39) (w 0xc1404c82cd0f4e 0x1e8c0a987af03c2 0x11c0ec41538286 0x43c32a812f02de))) (q (q (w 0x384287850b0746 0x1540f0ca9501b6 0x1d243d0802300ab 0x54c3cf847f0f32) (w 0x291c1b343478f3a 0x18c30b86a10666 0x4a031c5eb0bda 0x12341f1812f15b6)) (q (w 0x1d243d0810101aa 0x34221d8c7ad0f32 0x5e43394409896a 0x1c1c1d8879c88cb) (w 0x5e43298c8b0046 0x1dea1d8c7a30d22 0x1e843d485b50a52 0xec437287990e92)))) (q (q (q (w 0xb341f4864e8763 0x33cc6a443e986a6 0x1d0437d813506ca 0x121c3ec88230ee6) (w 0x104c2e344698a16 0x160403d85630dda 0x20245978807086a 0x14042e3407b856e)) (q (w 0x24da21ac5730b4e 0x22c1b144138826 0x12c61ab84bc891b 0x13a60d183510ad5) (w 0xbf41c185b300f5 0x6942d885a70c96 0x14b4328407b802e 0x13c6064864e85fb))) (q (q (w 0x3002280c5730825 0x169c0d28501151a 0xd5c2d38c668a03 0x69421a8a8c8a47) (w 0x1e437644359802 0x1fc440485011716 0xffc26685b10a1a 0x10d66008523086a)) (q (w 0x12bc011850b01ad 0x13e421a847f0936 0x15542918c01099a 0xd5c2d381a5056e) (w 0x8a21ac4b101af 0xffc278850d00f6 0x187c52485630b8e 0x13e427a84cd05ce)))))) (q (q (q (q (q (w 0x10d432585e70c9e 0xadc2da85a706ae 0x158c6bd802280f7 0x104e15b84130192) (w 0x33cc16e83d30691 0x349c37d88cf04b2 0x20e44188d190826 0x5c03d88230ee6)) (q (w 0x69415b86350b6a 0x8d406b8145043a 0xd5c2d384350c9e 0x23ea03dc5b10b66) (w 0x54465240d7866a 0x19d433286cf0d86 0x10820a8c2dd05c6 0x16d400b89670482))) (q (q (w 0xd8c197864f099a 0x1efc3da815106ce 0x18d43dc87b10e9a 0x336211ac5a7043a) (w 0xe040da843584ae 0xd9c2da8017036a 0xae41c044b1843a 0x61413884b102a2)) (q (w 0xd4432585e70b9e 0x169c10e8635046a 0x18941be8bd0846b 0x8c12381e50ae6) (w 0x6d402982c903f2 0x13342f38605002e 0xd44327864b0b6a 0x8d429083b70ff2)))) (q (q (q (w 0x16c430985a7056e 0x13a404588e083cb 0x1fda11ac5a7097a 0xd4432784cd12ca) (w 0x7943de882b0e72 0x169c15b82350b62 0x35c39c41e580f6 0x2cd40a840d79bb6)) (q (w 0x49c0c187f30b62 0x284447d831905ce 0x9e410e8635066a 0x49e03d81e501ae) (w 0xfd211ac5210e75 0x169c32585e70b62 0xb9c11a81508593 0xb2419783630b62))) (q (q (w 0x35c09387230e6a 0x87431a81e504f2 0x1fc206bc5b300f6 0x11fc1d7412789c2) (w 0xbc40f2cb930a16 0x5fa11ac237099a 0xadc093823519c6 0x49e18680d700f6)) (q (w 0x16c446588df06c5 0x5fe09385b5002e 0x79440488cb002d 0xbc418685b10b6a) (w 0x49c0bf8237099a 0x1152093c0d7056e 0x10ac2be84fd1436 0x348c246417f8bee))))) (q (q (q (q (w 0xadc2d98b9302fe 0x49c06b807b033a 0x324234802282ff 0xd4411a87b683cb) (w 0xadc093817f0aaa 0x8da093c0d70b4e 0x14a4692417f811a 0xd8c15b88e30132)) (q (w 0x338c3b987d91046 0x5fc0d285b5002e 0x1bea093c0d7024e 0x5fe4188413119e) (w 0x187c2b18a490b8d 0x16d400b85e702fe 0x117449a88950b66 0x15540d2864f0c96))) (q (q (w 0x35c2d38127065e 0xd74628824a82ff 0x349403b82b705ce 0x5c0bf88e30132) (w 0x69415b85b30b6a 0x49c19780d70aaa 0x8740f2417f8b4e 0x227412983d5099a)) (q (w 0xf9c5d78265056e 0x674325845d09fa 0x1ec327817f0bee 0x169c093832f0aaa) (w 0x2ebc129836701ae 0x5fc2fb84fd07ce 0x193c325855508ba 0x1ec06b8127065e)))) (q (q (q (w 0x8a03dc19d0b4e 0x126c2d9847f0d52 0x35e3d487a3095e 0x49e20f844b0b99) (w 0x8941d58063026d 0x279c311862103be 0x12743838adb10f6 0x13443d680550046)) (q (w 0x142c28780d71332 0x1d243d0847f0f3a 0x50c0a287a30f32 0x1e7202ac1530f3e) (w 0x7e435940639332 0x193c16885950b42 0x18c3d784f906a6 0x1e7c0a1847f0f3a))) (q (q (w 0x219a031c05502a6 0x198c21f40d780fe 0x214406880cf01ae 0x1e7c3cc87490f42) (w 0x1c1c031879702a6 0x18e3ce83470952 0x1e744cc844d0f5d 0x11fc031850b099a)) (q (w 0x15602a81530f3e 0x1fd2031cce7101d 0x285444b4137952a 0x20a20a1c5b91032) (w 0xcbc19b833505fa 0x54e29f854106f6 0x9642e38415001d 0x6940d081a704a6)))))))) (q (q (q (q (q (q (q (w 0x5fe40e853f0a7a 0x54c3dd813709cd 0xb6c3aa80d506c6 0x230c0cd871508fe) (w 0x150429d86a318d2 0x4de0d381a50342 0x20643bc85210291 0x6840d385b90286)) (q (w 0x15042738425034a 0x1a6427341438a76 0x31343aa853b0a82 0x66e0d381a1034a) (w 0x67640c85b11039 0x20a430c835f0c95 0x67429081490b9a 0x50c00b817f0336))) (q (q (w 0x150429d84e7084a 0x4dc41287f50a7e 0x69c0d28755189a 0xb6c14c41438342) (w 0x8f40bf819b86c2 0x69c0d087bb02a6 0x52444b8828833b 0x5c2dc88190a42)) (q (w 0x313453184cd033a 0x6943aa87bb0262 0x50c25681a1034e 0x50e09b88250fea) (w 0x16d412982331379 0x25ac0078415175e 0x69c0d0853f06f6 0xc6c136881d034a)))) (q (q (q (w 0x1fd43dd813102a6 0x5fc4cd400f826e 0x1c5425181188293 0x5241b382db05ea) (w 0x20940a1800f103a 0x2b0440c400f826e 0x6ac2b085b7070a 0x14f429d80890496)) (q (w 0x3c2dd801702fe 0x12d4634400f8fea 0x52447741198626 0x207408c88250f46) (w 0x32428c400f801e 0x14c404484208233 0x1fd426987cf0ebe 0x6843bc800f100a))) (q (q (w 0x16d400b81a7034a 0x4dc2d88818826f 0x4dc2d98814826f 0x21f416d8b22826f) (w 0x16cc62681b5057e 0x69c0d085b5002e 0x139c13687a3034a 0x150429d81370c1e)) (q (w 0x69c0d0819a826f 0x183c1368a008287 0xcf43d181430293 0x5c3dd8203066e) (w 0x1eec10181488287 0x198404288dc8293 0x9cc0258af5163e 0x32fc465858d0162))))) (q (q (q (q (w 0x50c12a81490a42 0x16cc40c8c4d0406 0xcdc2da80170b62 0x14c43bc81370f76) (w 0x69c0d087cf0ebe 0x25042864137834a 0xcbc29f853d06ca 0x4dc4518897099a)) (q (w 0x18f2007c00f100a 0xc0433440f581ea 0x3e007881c826f 0xbc446640998132) (w 0x52616580c88287 0x22520a9c00f0705 0x3c288417f801e 0x676007891a8337))) (q (q (w 0x26da0d0c00f1269 0x3c4b141a5801e 0x1e0078006834f 0x22f20f2c00f0935) (w 0x3c5774233801e 0x8de0078a8c846b 0x2e8a132c00f1261 0x3c5d94299801e)) (q (w 0xb2e0078c1c8593 0x30a2168c00f186d 0x3c62f42fd801e 0xcf60078caa8627) (w 0x102a1a3c00f1915 0x3c30a4351801e 0xd66007835886bf 0x53a09ec00f0279)))) (q (q (q (w 0x3c048414f801e 0xd860078bde8123 0x1842182c00f0609 0x3c2e0437b801e) (w 0xe06007864086fb 0x1a421c1c00f0ca5 0x3c22d43ab801e 0xfd600784aa875f)) (q (w 0x292033c00f00cd 0x3c00540a5801e 0x56e007815a8017 0x10c2007c00f08c9) (w 0x11b422180b31496 0x10c042838d131e 0xd32205c17102da 0xb2e0d182fb0596))) (q (q (w 0x5a209c2bd06cd 0x1ec41b7836b042a 0xdac1b48c52842b 0x22240cb8a2e883f) (w 0x23b43bf4197866e 0xda42d987d10b6a 0xda4392442b86de 0x1f52218c36d06d6)) (q (w 0x10c43e4442b8856 0xdb41b589528863 0x113629784b28897 0x1f4a218c4310f95) (w 0x8562da82150b62 0x1cb410a828f1115 0x131426584d5023e 0x1e643e5836d06d6)))))) (q (q (q (q (q (w 0x1adc0f244558856 0x1f3222dc2f10452 0x112c3ed445588aa 0x112e3e687cb08aa) (w 0x11fc47982db0c4d 0xfb428b87d9147a 0x2e4c0d080c9093e 0x112c2da828f0172)) (q (w 0x16cc21587990862 0x6844dc40b9842a 0xcc21980c90972 0x85414785b10a56) (w 0x16cc218844b0172 0xce3ea842b0f32 0xcc1b6836f0ba5 0x1ec205cc91f0067))) (q (q (w 0xd9c18882db069a 0x15440d5803306ca 0xda41b7842b0f32 0x16343e940338fa2) (w 0x1dfc12885b903f2 0x6ac01982530486 0x5c40b6806f0aa2 0x1f441b7836b06d2)) (q (w 0xda43e880b9019a 0xce215879906de 0xcc20f85bb0efd 0x146c0a784188067) (w 0x13d44a1809907d2 0x1fc097816e8173 0xcc0678c168343 0xc4614c89b8842b)))) (q (q (q (w 0x1a1b4c0c908b5 0x3341c742118422 0x11340e08017081e 0x1e26d8211000e) (w 0x4e408f8a6d0e8d 0xd2c1a780070276 0x1e08f84ef0c72 0x199209dc0210f81)) (q (w 0x145a1a5c25504ae 0x10c2d5436b8532 0x26044d282c518ae 0x12242fd436d8066) (w 0x89c12b8a9086df 0x142c26a87fa871f 0x20fc33787c087d3 0x5521f6c8410f52))) (q (q (w 0x92c0c084130f42 0x104e0198b450112 0xcc04380810ca9 0x7e4187826a8103) (w 0xa7c5748081049a 0xafc477826d015a 0x11d441f85c30586 0xcbc40d876b0f52)) (q (w 0x90c1b640818dd2 0x38c0b883670106 0x1fa40718a94810f 0xecc1bc842284d7) (w 0x18721bcc8cd0c56 0x107e2b2854b074a 0xfda108c2cb0421 0x1a5a165c4c50a0e))))) (q (q (q (q (w 0x13142658043118e 0x122c241895507fa 0x1d8a211c033084a 0x10ae0c081871b1a) (w 0x100c0d08c97021d 0x10c6019850f0a16 0x141c08783a51711 0xb7c00b43a58066)) (q (w 0x3bc0e582df8b76 0xd4c08f843c8867 0x21044b0886f0996 0x10cc23e841b12a6) (w 0x20d43fd83c70732 0x288a21ec0c90b6e 0x158c08f85610556 0x1c6c17586230996))) (q (q (w 0x202c25084a3107e 0x72c3d48003087a 0x11f420d8aa708fe 0x1fec1e383990866) (w 0xaae2dd85b7106a 0x132c15f811f00d5 0x128c41f871b05d6 0x20d41e387a90942)) (q (w 0xf74117832a80d7 0x180c537811f0c9e 0x258443784cb06a6 0x1ac40589531082) (w 0x16ec15581ab038a 0x106c55381cb0006 0xf1c1cc843308fa 0x3242db88350ff6)))) (q (q (q (w 0x224218817080d7 0x1ea423f881b0ed6 0x71600b880b0ff6 0x5dc2df81f1022d) (w 0x340a063c0c70946 0x46a08bc16f0b72 0x7dc50881db15e6 0x1f0440d876b062e)) (q (w 0xd8a0e5c0330e7a 0x9046a841f1862e 0x1f040fb831d045f 0x3542155c3170e7a) (w 0x9cc10f81db04c2 0xc6c18e81f103ee 0x1f0440d876b02da 0x7de01983170e7a))) (q (q (w 0xd941b181db12f1 0xbae361856884c3 0x103423583f30a1d 0x1fa438d80d502e2) (w 0x269c37b432b9016 0xfce2e185d48733 0xb1415281b90cc1 0xa9601980e3136a)) (q (w 0x29c0fbcb5703ed 0x10ce0408928881b 0xcc46e8cdf048d 0x10f62908834848f) (w 0x36c41fb84bf138d 0xcbc62e43f7905a 0x1fec2f181390932 0xce425184768897))))))) (q (q (q (q (q (q (w 0xe64226c7e901d6 0x1c6c1a3844b0e36 0x25643f443998896 0xb43e086c90756) (w 0x1c6c1cc87a90ff6 0x63c44487c08897 0x3a4148825b0182 0x112c1cc87a91082)) (q (w 0x13d41ab864c8183 0x172c05f82db0182 0x30622583990f52 0x1641ab806d016d) (w 0x2405c82cd09ea 0x116422e851880b3 0x16406082f91102 0xe643d485cb017e))) (q (q (w 0x112c2e583010896 0x317202cc3990f52 0x5dc2254027804e 0x774427405980b2) (w 0x1b63e083370f82 0xc9c044876905a1 0xa340108017065a 0x1b6004806d0272)) (q (w 0x2400281390cd5 0x5c2de816e816f 0x3060ee85bb017f 0x21aa074c033028d) (w 0x30e00480f30186 0x1954199825d0cb9 0xb6c579836306ce 0x219c061801500e2)))) (q (q (q (w 0x1dac05380c110a2 0x2dc3e087fb1036 0x1bdc38d806d1082 0x18343f483ab0066) (w 0x2de0368841016e 0xc1403c8b8b1069 0x26428c83ff0dee 0x13d405b8177059a)) (q (w 0x1643fd806d1082 0x1ea423f8b4c80db 0x1fec02c842500da 0x11fc251826a816f) (w 0x16403687a90ff6 0xd1c4bd86f680b3 0x30603687a901c6 0xec1bb83b906c1))) (q (q (w 0x1fa407585bf018e 0x5dc1a380590182 0x5744bd403b800a 0xec37b806d0f52) (w 0xec05b800e8077 0x3c1d587e8801f 0x7740b6400f8076 0x16600781888077)) (q (w 0x5ec25183510a39 0x38c3f4815d019a 0x282437b405980b2 0x3c39e87fb00b2) (w 0x34dc08b81d080b3 0x3c206406d801e 0x2dc01080e8816f 0x35438d80990dee))))) (q (q (q (q (w 0x1643d4881b0ed6 0x3c69b816d00da 0xd6451d883e816f 0x1fa4036847f0942) (w 0x1fea060c71b016e 0x106c0078d3708a2 0x1fa400480f308ee 0x30e02c87a9016e)) (q (w 0x264060810d06d6 0x1fa403680590f52 0x30c28c406d816e 0x1b400780c102fa) (w 0x145c1ff89ea8183 0x128c56a80c3070a 0x3cc03686f70182 0x1643d480b70fd2))) (q (q (w 0x28243fd40098012 0x16637b800f0e7a 0x104420406d867a 0x12d40d383d502ca) (w 0x2de230873d0ff6 0x8aa02cc09900b1 0x164420804106e2 0x1fec40d876b107e)) (q (w 0x3c004844d0e7a 0x2cdc28140598066 0x1041b183d505b6 0x1cf43fd88411a6a) (w 0x16e405f4041816e 0x13b403385fb0a56 0x34dc02c80410132 0x1b422680b708c2)))) (q (q (q (w 0x259a020c00f0012 0x20d202cc3c714ce 0xaac00b85b90396 0x10438d80a7005a) (w 0x2600780091a6e 0x243d4815d02d9 0x260078d370082 0x196a007c03311b5)) (q (w 0xcc000402d8066 0x10601986608003 0x28c2036c0330cc5 0xcc27540b78066) (w 0x306019869e817f 0x1a82061c0331141 0xcc32a40c78066 0x3ce019865881d3))) (q (q (w 0x17d2086c0331345 0xcc35341398066 0x5960198aea828f 0x2d7a0bec03315c5) (w 0xcc58f41898066 0x72e0198a1c834f 0x17e2115c03318b1 0xcc64b425b8066)) (q (w 0xa360198c8684d7 0x1522148c03309c9 0xcc0aa42ab8066 0x426019810882ab) (w 0x46a0f4c03303d1 0xcc137411b8066 0x4e019801284df 0x4d2145c0330515)))))) (q (q (q (q (q (w 0xcc31441358066 0xbe6019852885a3 0x10fa196c0330841 0xcc2d643478066) (w 0xd5e0198a2886a3 0x621acc0330e6d 0xcc6ba40198066 0x43e019810e86c3)) (q (w 0x102a0f0c03303c1 0xd4c1aa40338066 0xd544c485a886ab 0xb0a1aac9991082) (w 0xdae3d4801708ea 0xd9c14f822504bd 0x6d40d8897b18ba 0x1dac40d82c30582))) (q (q (w 0x34c3d482e5105a 0x1c2f241b18f52 0x24bc0e08dce800f 0x5c5b082d908f6) (w 0x6c60d88021051e 0xcbc1b182db18c5 0x299400b86c100b6 0x706010828f086e)) (q (w 0x8ec3d4826d1341 0x14ac31085e709ce 0x72a11dc2f508fe 0x17cc2f88371868a) (w 0x2104311862106c6 0x1dac2db882d11e6 0xbd40ce83d508fe 0x128c38d84a1107e)))) (q (q (q (w 0x8ee11d883e86ef 0x4c02d80d30f51 0x1dac40d8363065e 0x8ec03586c1007e) (w 0x20fc17a847f0012 0x8ee251871b0942 0x8ec1bb84f302ad 0x6c60d88157833a)) (q (w 0x1c6c0d881c105bd 0x5dc0e841b182ae 0x35c20e0c067127a 0x264032817b07f6) (w 0xd8c2dd890b065e 0x1b043d485c311de 0x12e2032c83f0012 0x16c43a855f07a2))) (q (q (w 0xadc147828705b2 0x54c1e381c100ca 0x150c2db8395106a 0xc5420d847b0ff6) (w 0x1b040d8815708ee 0x220c28b405b8012 0x11ec064805b073e 0x282c37b405b82ae)) (q (w 0x1964dc833d07fe 0x10cc41a8bd71711 0x1ac01580c900ca 0xe143fd81b100b6) (w 0x340a02dc15708f6 0x21bc42086310282 0x20d41e3896112a6 0x202c3fd839f0b6e))))) (q (q (q (q (w 0x16c23d841b070a 0x21bc4b0415788ee 0x5c19788351556 0x1ea40408ce30866) (w 0x6c63fd883f01f2 0x16542c982b30c55 0xf0c41a810d0432 0x206c4a989610782)) (q (w 0x210426986130836 0xecc0d883550452 0x1b040ab83a1072a 0xce4064880b0ff6) (w 0x16c23d84770836 0x2ba41358b44821b 0xfc42dc8017189e 0x134c4ec883515ce))) (q (q (w 0xb2c42083c9078e 0x1dac40d83550286 0x50e416880b0ff6 0xf1c16588f31685) (w 0x20fc2e18433106a 0xac1cb87a90286 0x106c064810d00d6 0x1fec23d8477070a)) (q (w 0xaa2015c05b1016 0x684074812b1516 0x143c2858403021e 0x11fc3b5881b0022) (w 0x16c40587fb0056 0x5040c781c480d7 0x266439e884103e6 0x16c40587fb07d2)))) (q (q (q (w 0xae035802b08fe 0x9b40b6885706c5 0x3342e1805b8582 0x16a035c7a90056) (w 0x191202dc02b019a 0x192407484d3065e 0x47c09580851016 0x206c0b6817100ca)) (q (w 0x210406687fb0ed6 0x1b0401f80c90452 0xfe01580eb01de 0x16c01f82e50e35) (w 0x202a01fc06b0f52 0xfc23f84a106aa 0xaa01fc7fb00d6 0xeec01f801716c2))) (q (q (w 0x2dda015c02b019a 0x56c1fa403f8292 0x1966ab836480b7 0x19bc41c406b82de) (w 0x3ae41d87a70f7e 0x20ea077c27b0589 0x4363bb88270236 0x259c2c382230311)) (q (w 0xbfc3bc4141878e 0x1f1c2ae840e8287 0x55e470821a8293 0x52407688e10315) (w 0x14ac16d89210f8e 0x55a076c7c70966 0x1f1c16d80ed049e 0xcbc676860081db))))))))) (q (q (q (q (q (q (q (q (w 0x24a43e382db06c6 0xdd43ba40ed81da 0x68c1a789ad023e 0x177a0a4c32f051e) (w 0x149c0e18779056a 0xac40a14157851e 0x7e4685414381da 0x73c0cf835b000e)) (q (w 0x149c26d81570356 0xc3400b81490286 0x1c67f8600800f 0x50c22b840e8287) (w 0x5c00384ef03f2 0x7ac4ce85e4800f 0x1c14782d3019a 0x1de410780fa8287))) (q (q (w 0xb6c07682fb05fe 0x1c147830d0286 0x16d42b68016800f 0xbcc32e4007800e) (w 0x2b941b28367068a 0x3ee687870881db 0x19720a1c3cb1455 0x12418d414984d6)) (q (w 0xccc0a841578632 0x28bc1b283670a42 0x1dac40d883511de 0x81c153826e82b7) (w 0x20b40ad826310ce 0x62641a876b1036 0x62e0ee88fb0f81 0x1dac01d80d704d5)))) (q (q (q (w 0x1dac32e87fb0f82 0x3a432e403b9036 0x6600c866681af 0x25520cfc12f00d9) (w 0xc439284850902 0x68e1c68699084a 0x1ea2073c34701cd 0x4ac03641b18506)) (q (w 0x8540b8816d010a 0x6843a487a1068e 0xfe41ec850c8383 0x3fc0b741c58802) (w 0x73e14f836281ff 0x1fea0e8c27f05da 0x3a408741eb8c62 0x81e0798d8283e7))) (q (q (w 0x6844338851010a 0x10c424780c28433 0x97a10dc1a104d6 0x21f4198833303aa) (w 0x65211dcce311de 0x245c0a9424f84b6 0x9be254822882a7 0x31a128c251002d)) (q (w 0x112409c42838cca 0x8e43788ae70806 0x134c4ec899919ea 0xfba09ccd69066e) (w 0x1a941e742398b42 0x4fc10d402d805a 0x2140be428790a2 0x124025858c82fb))))) (q (q (q (q (w 0xac60b28af4851f 0x1fda107c20f002d 0x4a159c7570066 0xdc28540138086) (w 0x1e742c7816c806f 0x78454d42b58762 0x5c44c2801283c3 0x1d5c3f9879d02da)) (q (w 0x263c01a88068027 0xb2e1e680e8806b 0x1fc0b7804b16c5 0x231c20189c7012a) (w 0x263c285850f01c2 0x21643f84095871a 0xbee1818d8885bf 0x252181c0e100d9))) (q (q (w 0x38416543158856 0x1094689810f01b6 0x19dc42988390ee6 0x329c24284870f66) (w 0x1dac0f087fa821f 0xb1e0d882c68597 0x4ea18cc0e90d75 0x2bd209dc7fb0d92)) (q (w 0x27143e343398082 0x1ca219ec8010f5e 0x260402f43558762 0xd6e12a826080bf) (w 0xdd6292806d0d71 0xdde28683f10991 0x1f143cb8c7b0435 0xe9210dc13f0f72)))) (q (q (q (w 0x20e41cac43104d6 0xe5e0d088230f5a 0x1543d388e708ed 0x14cc02c88168733) (w 0x25bc3df43a18d8a 0x86c3db43b38f6e 0xf1c15480e88437 0x6843d087a70186)) (q (w 0xa1c13583a08773 0xe5c2678c7b0772 0x684393813f06ee 0xe5e0b7808502da) (w 0x3414284840512c1 0x26643dc87c50f7e 0x4ac6e0813f09a6 0x329a1d0c2df0262))) (q (q (w 0x2640ae43b98756 0x211c19b88fa8777 0x1e8426c43c18f5a 0x22c4a887c68787) (w 0xccc13443c98f8a 0x3a40208103152e 0x1cc14f82aa8207 0x5c40b682c100e2)) (q (w 0x1ecc4cc407386c6 0x10ec3cf42698f6e 0xf3e2dd892c879b 0x10c21eac9710215) (w 0x1f02143c2870926 0x1baa1e7c3cf0b66 0xf3c3fd43d98132 0xfa61438850879f)))))) (q (q (q (q (q (w 0x1a321e7c5b3079d 0x12da140c2810082 0x42416843ef8802 0xfbc176866507eb) (w 0xfee13982f707f3 0xd62202ca2f1a75 0x104342440b84d6 0xbbc574440d8416)) (q (w 0x1ac1b180e1051a 0x103e0448b4512e2 0x1d82210cd05107d 0x1f143d6874104f2) (w 0x31c24782d08867 0x9aa21bc3ef18f6 0x30c6a8896d00fe 0x323c50840bf817e))) (q (q (w 0x5b221fc123066a 0x1b20bec17102fa 0x11260be80df01b2 0x2ba2225c0891335) (w 0x5bc0328d47051a 0xa74056811a80cb 0x1d844b687a10e92 0x33940ed8123087e)) (q (w 0x11362ff836306ca 0x11463da8cd50f6d 0x76222ac72f0fe1 0x1b120ecc7f1187e) (w 0x164154801101d2 0x4fc1e381a100a2 0x1edc3df8797076e 0x115e3da874d0f8a)))) (q (q (q (w 0x3374066863d002d 0x202441c885100a2 0x3d402844598ff2 0x1ffc3f8801708b7) (w 0x176222ec851168a 0x11ec23b809f0c7a 0x119450387f088cb 0x1242232c4770836)) (q (w 0x27c002860b1222 0x161c04281e888d3 0x2a7443389670552 0x1fc416f8c3f08aa) (w 0x33423284690612 0x16c431a845908ba 0xd4428867683d3 0xe8c52881f288ab))) (q (q (w 0x219c54d842500fa 0x1fda0f9c50f0a16 0x5c0f98757012a 0x168c087809f0c7a) (w 0x115406d80e1019a 0x76204fc3cf194e 0xf3c22c809f05be 0xf3c0f485b1194e)) (q (w 0x1e7c3668396813f 0x16c422b809f0f3a 0x2ad204fc635079e 0x1cd41f4410f866a) (w 0x98c21f81830e62 0x11c422883070866 0x87c34941d9856e 0x338c02e87950582))))) (q (q (q (q (w 0x1ef41db821b11de 0x1d343e287bf0116 0xf3c15b87b50f72 0xe5a0ecc1d9028a) (w 0x71405f41e98262 0x31ec2f5807916de 0x1ffc3fb83c50476 0xadc0f487570fe6)) (q (w 0x36843fc40bf84f2 0xadc0f480bf0fee 0x357c4b5823a817f 0xb7c3ad8803101e) (w 0xf3c0ec8279017e 0x27e31a809f0b62 0x98c0378039002d 0x9e40988867137e))) (q (q (w 0x76604f87c0817f 0x329c2d184870595 0x7a422d87a883d3 0x27c41f8db3002e) (w 0x1bc01c41e9879e 0x6ac0ee816f04c6 0x20fc477887d04a6 0xadc13c8081002e)) (q (w 0x202c1e7809f03d2 0x1fcc32e409f813e 0x7620f4c131051a 0x94c01c409f813e) (w 0x316062863a8073 0x1fec19b85e919e9 0x16c43e08841107e 0x7662d8880b013e)))) (q (q (q (w 0x14320f9c68f086d 0xd8424781cb045a 0x1e541e4861f068a 0x9fc15b82e719c6) (w 0x107c2e780b503e6 0xedc2f485cd15ca 0x1f143df87c70f7a 0x16720f9c7b90e9a)) (q (w 0xa3403586c504aa 0x16341ed89710112 0x16d400b8dc7177e 0x14843bb80510022) (w 0x10b211dc8331076 0x111c33280bf0d5e 0xcc419981ab01b2 0xb044da85d30b9e))) (q (q (w 0x338c592879504a6 0x1ebc202827905ce 0x1ddc41d85210476 0x7cc4198847104e) (w 0x2fe1e7809f03b2 0x208c19d83fb0b9d 0x16642c4423b8ee6 0x17bc17b42cb83fe)) (q (w 0x1dcc411823b07f2 0x9cc0d382468477 0x232c65f812d0252 0x1dcc411801711ca) (w 0xadc11d42479072 0x28bc19b836303b6 0x1974205825e8477 0x1eb41e082dd025a))))))) (q (q (q (q (q (q (w 0xb2c123823d0476 0x1484517836303b6 0x208c3b988311072 0x7640f980bf066e) (w 0x31211dc3cf013e 0xd8c27182ef05e6 0x1d9c19b8a2f14ea 0x4a40c280d6818b)) (q (w 0x5c4658cbf025a 0x14dc11380c50b6a 0xd8c17782f30c76 0xcdc0288011145e) (w 0x1d2420f828281af 0xcec1df87a50f42 0x137c17382ef05e6 0x29d41b180c509c6))) (q (q (w 0x17a406b85e9066e 0x7640f980bf0476 0x107a05fc3cf013e 0x20d4416885f0a42) (w 0x18ec27184df044e 0x20fc2f48ae514ea 0xcdc517888903b6 0xf3c0f980bf1082)) (q (w 0xa0a05fc1d9013e 0xcec0ed8a9d088a 0xd8c4758ae5083e 0x17a419b8a2f0b9a) (w 0x200c40788071022 0xc2440487b70eb6 0xf3c04f81d9017e 0x32941878ccc813f)))) (q (q (q (w 0xccc33286cb0da6 0x89c2c440bf8662 0x16d412340c583fe 0x75c05f8365018a) (w 0x20e429087731046 0x35e3e285b11062 0x2fc0ef81d517cd 0x756290836306ce)) (q (w 0x208c2d8883901ae 0x1f141e788310ee6 0x53c38b40d7907e 0x1c40b741d98e72) (w 0x34406783510082 0x65432e825f06b2 0x53c03c80ba83e7 0x8ee04c86e703ff))) (q (q (w 0x1b9c07d83b91ac1 0x8ec2da801705f2 0x266a11dc74d0f72 0x27a12fc6e705f2) (w 0x6c4c7423b8476 0x2f142a581bb0c36 0x329c33f8521071a 0x1c4c380801f0ce2)) (q (w 0x6ee11e81d90e32 0x53c04c81ff0db9 0xd746ad83cf0376 0x27c17382f505e6) (w 0x6ee1998331066a 0x7fe2908203199d 0x1cec39c87230e6a 0x1b7c37781fe8507))))) (q (q (q (q (w 0x13d452186f50de6 0x5c12c82570506 0xccc0dd83670b6a 0x35c04f83350662) (w 0x6ee11d83cf0b62 0x954141822f021d 0xbbc1b285b5002e 0x13da0ffc36305e6)) (q (w 0x290c2da801704b2 0xd9417a81ff09ea 0xf3c11d81bb06c6 0x6ee2d880d7013e) (w 0x4745df815f0b19 0x16d439080171b8e 0x17fc1988333029e 0x47641d87770f8e))) (q (q (w 0x48c3b0827d0219 0xbcc390814f0e86 0x4741b182ef05ea 0x1f1c419883b0a42) (w 0x27c1e785b10376 0x4763e0810d81ae 0x28618281770141 0x7ca0afcdeb062e)) (q (w 0x206c38d85671212 0x11fc30f82d50ed6 0x13d432688f30bce 0xcc4197882d062e) (w 0x23ca0ddc3670666 0xc5c27a8177173e 0x10320afc15f0376 0x87c022801504fa)))) (q (q (q (w 0x35443b081830482 0x1cf2022c10f12da 0xd946f580450142 0x35c2bf815f06c6) (w 0x47404f83cf021a 0x1fec1fb8a62808b 0x11fc2518ca703ba 0x5dc166851907fe)) (q (w 0x43e18b80a189ea 0xeba0afc2f50e36 0x9740f941bb82f2 0x1c6c0dd89090dee) (w 0xcbc18b876b1036 0x57c1b383330662 0x9f40fb410f821e 0x1c6c050873d0ec2))) (q (q (w 0x114087836305ea 0x43406b809f023a 0x1160868841079e 0x2860ed82ed03e5) (w 0xadc091817305ed 0x1c7c0a7844d0e82 0x314123823d0142 0x28bc290836303b6)) (q (w 0x20c43e28839066e 0x27c1e788230ee6 0x2862d880450c6a 0x1a2c31d85990ce9) (w 0xbcc0a7827f0bfe 0x1ee431a857105ce 0x2a7405440d78e9a 0xd1422181cb0b2e)))))) (q (q (q (q (q (w 0x35c1b189510c3e 0x173457285cf016a 0x1d343de87bf076e 0x49c06340d78bd2) (w 0x14843328ca7083e 0x1c643808717003e 0x145c2b189e8821b 0x1d4103410f8b8e)) (q (w 0x1c8c36e812d1682 0x35440b780ab03b2 0xffc1e7844b02e2 0x128c6534075882a) (w 0x43c0a78074823b 0x14dc1f08227021a 0xbd4266863b0b2a 0x94c0ed82e705de))) (q (q (w 0x17a4517836311d6 0x16c405080d7066e 0x1d602283cf013e 0xbbc0ed876b0b35) (w 0x89c47583e106c6 0x20fc2f483370c76 0x111442f409f945e 0x20b429085cd083e)) (q (w 0x18ec1f08227013e 0xd8c47581db05de 0x1f0419b85e9145e 0x1141e78075107e) (w 0x2b4139811a808b 0x5ba03ac16d0636 0x16c40ee409f8896 0x315433680e68143)))) (q (q (q (w 0x5c079806d168a 0xadc02885b50022 0x39c10d89cc81cf 0x1f143a687b9078e) (w 0x1ed4095812f0f7a 0x7743df8505079e 0x2946eb40e78142 0x53c2b888f308fe)) (q (w 0x1edc0ee84f50f8a 0x370423883cf01ce 0xcc413040e7808a 0x80c04480650322) (w 0x1442da8011002e 0x7140614065856e 0xdc0b5826b091e 0x19436682e700ae))) (q (q (w 0x1fcc3ab812d18f6 0x1ffc09885b10ff2 0x4c46e087fb0262 0x5c17c86ea80af) (w 0x1fcc3ab85b51486 0xa644a184ba80cb 0x13d404c83ab02f2 0x13d403287fa8187)) (q (w 0x39c098805705be 0x1141e78dc108e2 0x39e02782d680af 0x3ce02b809f0f81) (w 0x1bca086c0570ea5 0x43e40387170132 0xc7a038c0710205 0xb6c13683670072))))) (q (q (q (q (w 0x144073804f171a 0x1c6c17a81f08073 0x202c09d80990186 0xe42958427009f) (w 0x5b4066816f00de 0x1144b88017013e 0x3cc0868117079e 0xb6c479403980ae)) (q (w 0x121c21080e7099a 0x107402780168187 0x25c400b80c31016 0x329c0b680cd022e) (w 0x43404f80450072 0xa1c3d4403980ae 0x5b43b5881b0ff6 0x202c1dd86f6809f))) (q (q (w 0x13c0b6896b0f52 0x3cc086809f0072 0x1b4357403980ae 0x1c420404f885e) (w 0x2102003c039008a 0x3241f488110466 0x5d44008777104e 0x1d0c03887210dfa)) (q (w 0x10fc06c80d3194e 0x5400387af067a 0x1ddc400886702da 0x1140868039104e) (w 0x24a2003c0f300ae 0x44036403999ba 0x97a02bc051086e 0x1c63a687b91486)))) (q (q (q (w 0x4ac02b82df0f82 0x1ee43a687b5025e 0x772061c0c908e2 0x1fcc02b82df00ca) (w 0x4c409681290eae 0x45c23880c90186 0xf3c02280070e06 0x30e0a787c080cb)) (q (w 0x86c671815d0bfe 0x18d43a687b50f2e 0xbcc1e140f3800e 0x1014444866f063a) (w 0x25c403f80f3066e 0x5bc0b68ae50afe 0x18d403287030142 0x53c6234065800e))) (q (q (w 0x9a40ee8471139a 0xa0432340a18f6a 0xcc179840f01c2 0x28bc44487f70fe6) (w 0xcdc098812d0252 0x1142bf842b0142 0xf3c0328ae5194e 0x45c15b80070e06)) (q (w 0x4bc0dc82aa8067 0x22c4c08c57136a 0xf3c3de87b50f2e 0x36c261408b808a) (w 0x1e840b6831b063a 0x222433782f30d9a 0xcc0458337080a 0x1c0c0328ca715ca)))))))) (q (q (q (q (q (q (w 0xce0038635008a 0xe84064807103b9 0x1963da84710c6a 0xaa426584d7009d) (w 0x5403f83c7176e 0x1efc032816d02de 0xcc003874d0f6a 0x772022c461008a)) (q (w 0x196238804f829e 0x39c0088339002d 0x3c403282df00a2 0xb6c17782f50e1e) (w 0x1d5c3f98a2f06c6 0x4c409681290ffe 0x11419b884f066e 0x2f1a032c007079e))) (q (q (w 0x2d8c0b5898f0186 0x1c63da8471078e 0x1c2426e80c30e55 0x1efc134807107c6) (w 0x1c665387bd0f6a 0x11c402b804f05bd 0x1fcc3ab8129025a 0x4c444482f50e1e)) (q (w 0xcdc42781310ffe 0x1c1e7806500e2 0x11fc304404f8066 0x175a02bc4d31332) (w 0x1e72032c6cd0262 0x323c0c280ad0432 0x404032816d0636 0x11419b888915b6)))) (q (q (q (w 0x116027800708c2 0x1c63e28ae50115 0x26043ce83b10799 0x329c038844d00ca) (w 0xcc02780eb008a 0x3b2003c0070c6a 0x1f412d80e915ea 0x12c016403395ca)) (q (w 0xb65a083fd07ae 0x14dc31d404581c2 0xba404e404f8a72 0xd8c16083450162) (w 0x1c626689e080cb 0xc413380e10845 0x55203ec699071a 0x357c00b408b9a8e))) (q (q (w 0x30e064826e8143 0x314a042c085195d 0x3a410480e78722 0x16411186c50d02) (w 0x163409f81a10b0e 0xedc3df83c70552 0x27a02cc74d0f7a 0x16c402c809f8262)) (q (w 0x265c4d540ed8c6a 0x99c0b88ca707e2 0x3ce4cc847f13b2 0xe7c220801112a9) (w 0x26ac23d847906fe 0x329c07081a28203 0x4ac07980cd0202 0x100c23f80ff0426))))) (q (q (q (q (w 0x1f1c26989d91332 0x3ce3dc874d0f7a 0x3b600380ed013e 0x2d8c1e385b10f7d) (w 0xdba07fc7bd0112 0x133411488f50a56 0xda465380ff1a26 0x3fe17885b5002e)) (q (w 0x4ac00b8c550b5d 0xecc2da83c712c2 0x100420185b10f7e 0x1f1c26989d91332) (w 0x27c07f87b90f7a 0x27e00383cf01da 0x2efc13981c51521 0x3144cd8089197e))) (q (q (w 0x7540eb80bf06ca 0x184c2d887f90a42 0x1fdc3f987570f6a 0x440f1847a817f) (w 0x1c3c10381370952 0x4b409480cd07f2 0x5c4b88b4504aa 0x1d5c15b84610b6a)) (q (w 0x222451781db0fe6 0x141c06540ed8f6a 0x329c18a814708fe 0x1d5c3da857f01da) (w 0x3b63fb83ef0fe6 0x32fc46e8273034d 0x5c0a181290112 0x16d429082cb00ea)))) (q (q (q (w 0x22240ed80ed0ff2 0x1c05f8337145e 0x1d5c1e787f70f6a 0x1ada03ac09f0fe6) (w 0x2ec180809109f2 0x5c06a80890e1e 0xda42da8ca70566 0xd6c124409185e2)) (q (w 0x16d400b80890406 0x200419b87f3056e 0x16c43fc87b50122 0x27c00383cf00ea) (w 0xe601c87c080eb 0x1b45038817068d 0x243c053841b0432 0x5403f8727089e))) (q (q (w 0x11844288867019a 0x24b407a87c1056e 0x1d41e780390f82 0x20b41c58a9a8123) (w 0x36c03680c7026a 0x35a42678047002a 0x344c27d885110ce 0x168c52887c10262)) (q (w 0xf3c0488ca7084a 0x11e03a87fb00ea 0x24611c81e50451 0xe204fc43b1081) (w 0x11bc16b403980ea 0xdf423982ff037e 0x134c32140a78452 0x14ac2cf80a71082)))))) (q (q (q (q (w 0x4c45ac80c90f82 0xdbc11440a78f82 0x344c266809f017f 0x14ac3e080a7194e) (w 0x1d400383cf0072 0xe603a87fb008e 0x202c3db85b50141 0x3cc3da40398072)) (q (w 0xccc153803a808f 0x62c14582630662 0x16c43b5881b0f52 0x16c43e087fb0262) (w 0x3594159403b8072 0x4c409c884080eb 0x2860648091013f 0x329c42880e30f51))) (q (q (w 0x16c43fd87c10142 0xee01c80070076 0x1ed402c8635008d 0xe942184047800e) (w 0x1a14652820b0a66 0x10419883330da6 0x23ec06c844904d6 0x1c9c1bb827904c6)) (q (w 0x15c1cc8cdd0342 0x17c0668015194e 0x184c098885110ce 0x1c3a02cc047000e) (w 0x11fc25480d90026 0x1e74230830b085a 0x10a415240138836 0x111c3578013194e)))) (q (q (q (w 0xf142e984490bce 0x9e42908143018a 0x1fcc3ce87f90516 0x11c02c87f70eae) (w 0xccc0c44013800e 0x334098839911f6 0x329c4338851002a 0x1f043fd813100be)) (q (w 0xec01c83cf0026 0x266464289528027 0x11e23083690f8e 0xe34071813508d5) (w 0x1b43558047194e 0x4fc0d080850002 0x1e5c3df83c70552 0x11e3dc874d0f7a))) (q (q (w 0x1ddc2ad81a10729 0x15c41d87af104e 0x14ac064862d10a2 0xcf202cc0470262) (w 0x10ec68984cd017e 0x11c02c80a1994e 0x87400640478a56 0x12a42e48d7f03d2)) (w 0xb6c64782e305ba 0xcdc2ee88890e1e 0x2143ab83691002 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,2031802),(4,16107970707),(5,1013428123927191666),(6,75264524569990792217059383),(7,264949393471234821048244518918),(9,123157785501793),(11,1425454),(12,20605366676720917908702815054700265506),(15,123709487775768),(16,131953946189999),(17,14362787926),(18,124259176169558),(19,32439351566361),(20,75264524574524632911257745),(21,131955825270898),(22,17614360255194815228671485333272117254),(24,6107619347),(25,309521583516948913874618408966),(26,1035951065503817750),(27,1139477232688496696),(28,15033909431),(29,129207650173025),(30,56630687973431),(31,121510263677074),(32,1823976541990764550),(34,17614360255194815228671485333607694350),(35,5050916749138848276354673962393691),(39,8389435452),(40,1035928528602734689),(41,9334894774494520754291),(42,119309226369078),(43,968342645871697946),(45,1121528813467205789),(46,517972787932651562),(47,1053942376081055770),(48,8389435484),(49,1135043460572577885),(50,170161290346355219273933755374384372211734),(51,9335174024612942643314),(53,32438814629902),(54,1841990940500246534),(56,134705006485564),(57,4206118888374182002705),(58,8486466144289860304983),(61,139104395567159),(62,36574249258405229039902754),(64,1117024664419745839),(66,450567),(67,4206249493862954754095),(69,54978802999310),(70,9335174030110500823154),(71,117659959230615),(72,9335174026811630346354),(73,1135039063197114455),(74,34760417793613067897724962),(75,123708548259985),(76,139103321661585),(77,2312442300355490579888528234397719),(78,2312442301262406305528384630046738),(79,1135039054003003451),(80,5050879604891417285343011628867643),(81,684626311486234648),(82,72846267147486191104483442),(84,563016481593196636),(91,1842020078632157194),(92,9335065914028267380889),(93,12483526670),(94,960671695807917995166426939415),(96,1824012830304206920),(97,1139547609352052850),(98,481939040158228525),(100,14832820338),(101,1121515062860415035),(107,41210956509472332034648571414173343802),(110,391845606865551379),(115,56629815271431),(116,1751918947952836614),(117,9298276034512546087018),(119,517944196267687955),(123,1053968771003842574),(124,9150666050926625734753),(125,837753099413569583),(126,6899902034917157068915),(130,9187514500331140153544),(131,1103445137805860914),(132,15052993577442018426905),(133,1892398),(135,9335088385292863995920),(136,9335174026812032729202),(137,626472622134709627167687671923),(138,9335174029561348718773),(140,1013428677843878002),(142,1013429225653477462),(153,100065222246415),(154,15052993577442018517068),(155,1121523864993980569),(157,131953677688976),(158,6936818041063652671602),(159,6510305357),(160,264948790447220592726694248454),(164,247604632505755320172889169930),(165,75264487744117670493724786),(166,2028471242300489109506482273075206),(167,132506251927705),(168,20605468108575976795742621877712289826),(169,968390482211733654),(170,450386354170511374),(171,32989308665867),(173,72544182771074832508837936),(174,123705259122711),(176,1013409981917487127),(177,1049401942277414950),(178,1824007879146037254),(179,9187559539076192723097),(180,76473192009125538680750227),(190,224854087581718),(191,139103322218696),(198,1139534413333717165),(199,842273745968218226),(202,14905419600110310195234),(203,37783175091530654948974638),(204,1121523313090437255),(205,1139543211977154769),(206,123709622509772),(207,15089846498554013696006),(208,745483),(210,75264635363109005894017224),(211,255045873156951779398740230154),(212,100066027552815),(215,56628540203050),(216,1080966177365057587),(222,10847144912192706764806),(224,819708464602726425),(226,6510190606),(227,1117021358502051854),(228,842266599142613106),(230,13355319343),(231,3758530611),(232,11289668611578869784594),(234,2515315931222801004913538726559778),(236,8892366595144202551320),(238,16107651099),(240,34760307099634528223420450),(243,9150638968851158327395),(245,131957099380750),(246,131951059501103),(253,960671695807917995167299452962),(256,463903200903553035),(259,212942008510136900825406062598),(262,10994736881380184383498),(263,102815948431406),(264,1121499123834781831),(265,9298280541962477576307),(266,1841990940970115082),(276,1139547609688113266),(277,16616587303057544092882480982233595910),(278,58830449418317),(282,1013428677374443677),(283,139103053611165),(295,247603725626923168463912583183),(296,792727004046802990),(301,1823983689890152463),(306,98968060395688),(307,517970588104056854),(309,1751930493898776586),(314,15705333875),(319,11289668611578937106450),(326,1751932692922064902),(327,58830448975883),(328,15052993577442286829597),(329,102816350888050),(330,950361788171845811),(331,1103481976277581939),(332,123709286916241),(336,1747464832456163372),(341,34456525915544701768908806),(342,9335174029561348661427),(343,139102986346675),(344,247615512838154373681889107974),(345,1035890592498507798),(346,123707272380438),(355,72544183289049821075652723),(356,1085491220020134100),(359,9335169526510873321587),(360,1837537374155579480),(367,123157785346075),(373,1837526379173314600),(376,139104933027954),(380,54978735783953),(381,75263602079690012673384598),(382,8523238036351483216022),(385,15089828484155235778570),(392,9187491979584224264337),(393,6899911046515666370695),(396,1625818158386462726),(401,131957100691503),(405,131956429471896),(406,284758551601791844287768707086),(414,1135009372893577303),(419,1837523630058856473),(420,2515266397298923014271456770277404),(421,15089887040847741313058),(422,102816686727334),(426,123707272380444),(427,143617366974359995321851920390),(431,9334894775043940892811),(436,1139547611097391218),(437,8855473083362115518486),(438,34457595853724774448676870),(440,2535600813684069037527286237528098),(442,34458297014635613919461382),(444,75264635363109005290037363),(445,9335174016363585175666),(448,1121523865665241272),(449,1121520013012082833),(451,563013182521303127),(452,15503638582),(455,37480722140563735369343010),(457,1139534963089514610),(462,1121523315976364201),(468,842269349062525062),(469,123709487816849),(472,123707273224246),(474,136903225057464),(475,8634112156672665083962),(478,8486322008206566809616),(479,8634112154473641828406),(482,8633598707281676681266),(487,1892538),(488,1139542659805175976),(489,3948067134974747607087),(490,1892378),(492,1139534411051253776),(494,134704335839346),(495,1837534625711849512),(498,8634112118189758013490),(501,136905641074802),(502,1135043461646860470),(503,8389402701),(505,9298276037810811986008),(506,15053106169082507001881),(508,309515236545760514124502286361),(515,8633778856763591450706),(516,9187491977934889467951),(521,12214206511),(523,134704335569011),(526,9335133493865563725938),(527,544999333499256905),(531,1139534964968824946),(534,12470404365078758055954),(536,30226724568591977314271255),(538,19940509272580542673949471754703650850),(539,1837537375564890209),(540,9187491977384999256209),(542,1080992561147732067),(543,3959873565),(551,8486470630299449475187),(553,136349106503695),(559,1035946675981140177),(563,1035927975759634514),(569,1139547610090717298),(570,1080990366620311591),(586,1121520564580032626),(587,9298280537015010918515),(591,1139547610090455154),(595,14905446625006609326090),(611,1135039055613829235),(639,7932775542222855282762),(649,1135035759427813468),(650,134704335314994),(661,15705358563),(663,1859759),(681,8486186851839771033647),(692,1621353597059530792),(693,9335169523759611019379),(699,1008908583327432800),(701,1080992019110232232),(704,4464625533376749035558),(705,626472622134709627167352127603),(712,138554169589835),(717,32947139636544433371283490),(721,14362239077),(737,136355549462585),(738,1017931175476478066),(746,9298276037806315470904),(749,76171477301774766809440306),(750,68723436609561),(752,1044962120431878259),(766,1135041810433212531),(767,138550948626493),(771,9298280537012527595635),(773,119311172780147),(790,626472923849592661209804882034),(799,8855450581305018941555),(803,2150183024130998385228195511517224),(811,563016481592983602),(815,2312442300355490579888528234397714),(818,15089887040847405711394),(819,517973337956999210),(830,3186983),(832,3186987),(833,972895730502393991),(835,1121530462131069129),(836,3186995),(854,3318099),(858,100065222516762),(864,131951194357894),(874,8855085728705661911054),(875,131951059394574),(876,69521204589650608743833750),(880,1117010365533552730),(881,8389066805),(884,136355549462588),(933,819754099772031030),(935,16643981358),(942,1008905284121591904),(970,544992186337779753),(1062,1121528812863414441),(1063,100609340956698),(1064,6107389974),(1075,6107389966),(1076,463901001410535466),(1080,131951864815675),(1086,66524144877606),(1087,68723436617776),(1089,118211527385238),(1092,8389091384),(1101,9150593984536427307062),(1103,1121496924475826326),(1117,1035930179346415677),(1119,123155772080155),(1122,842274297670213779),(1124,138553498763357),(1126,9187577558973267247304),(1127,3758481425),(1129,1035927975893524519),(1136,1548344),(1140,463901001343385614),(1141,563016481593065532),(1142,463924642386993199),(1143,8120623152),(1156,131951059410991),(1172,1925166),(1175,8486326530506415587462),(1187,2028466291749516060052333485178886),(1190,819734300642893839),(1200,58830046847058),(1205,213009),(1208,385050),(1211,6107144214),(1214,101708516966422),(1216,5838921754),(1229,1974318),(1234,5838921742),(1238,9298001285247925452954),(1242,47832514355250),(1244,1121520017039089872),(1260,68725987041360),(1270,1121530461929537689),(1280,68723436568618),(1287,1378133375638200343),(1303,8389091376),(1305,15089999657227509891106),(1307,68726658129949),(1312,8633923006042299809964),(1313,1085491220019650705),(1337,139104597278776),(1340,6107144206),(1348,517973337956999259),(1352,37480722140563735033741346),(1361,76473192009122789901680778),(1372,616564265785070719723181252782),(1380,481941791085092911),(1389,136351656902713),(1394,8389599285),(1395,8389361717),(1396,14315123789751940145186),(1400,1639378441399312428),(1402,14905419600110645796898),(1405,119311374639250),(1410,103366643761299),(1414,1121523865061097589),(1426,517946396499173414),(1427,29922832695026112912244742),(1429,34758831188952601950822447),(1431,8486511180284925698087),(1442,385046),(1443,3691372569),(1448,5838921775),(1458,1080990360245190670),(1467,121510397894802),(1468,9335151508261589835914),(1485,9335151511563211866284),(1506,517972787932479526),(1512,1049465171511795922),(1523,517972787999858726),(1525,1135033558256771143),(1526,8486475169636828758150),(1544,9150404784419448447030),(1560,810742502202212376),(1572,117659959230487),(1573,8486186851289478258711),(1574,1035926881885814886),(1575,463901001410535438),(1576,9150620988537844391975),(1577,4966629423),(1578,56630687907887),(1582,4026982425),(1597,8120967241),(1604,1121530462734844057),(1607,270248417060904986),(1609,91812912316438),(1619,14362820694),(1627,13282196221657587449894),(1628,3691372561),(1631,481918149437308975),(1637,66497856761726133561598092),(1643,15053083652733704405030),(1644,2434144198313054525625848377425954),(1649,8120664119),(1652,66524144853009),(1653,563016480385097815),(1655,9187527987488173162550),(1670,27202970889757340920266758),(1671,5838856217),(1685,5369282607),(1686,6107291677),(1691,16107405339),(1696,3758530589),(1699,3154403342),(1703,136904768684089),(1704,3959660558),(1705,12281315375),(1712,12483526703),(1714,117659958722583),(1719,10470252679),(1720,138554572505144),(1727,9187564034427402395801),(1728,1121528812796190873),(1738,131953476337832),(1747,4243233079294842822703),(1752,131956831084615),(1753,16107651119),(1781,131951596871737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563551 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e740068075194d 0x27a006c0470f6a 0x1f0429580c90c5a 0x1f0429580a1001a) (w 0x4c00687fb001a 0xe41e780070076 0x1d7403d88108027 0x2f401482fb1112)) (q (w 0x9ac254880b02ea 0x1fc3998ca70dda 0x10fc06680e300f2 0x1e7c2bb885110ce) (w 0x1d6c40187f105be 0x1c01c80130f6e 0xa62528ab88027 0x25201cc4a50425))) (q (q (w 0x3140a8403b826a 0x20ca023c52103aa 0x7ec59240599402 0x25c4146881b08ea) (w 0x41c41a4075810a 0x56a03cc82d06f2 0xfac4f64047808e 0x1fdc02b883280ff)) (q (w 0x27e0c38374812b 0xaaa050c0b70075 0x20c16282c3053a 0x129a053c043036a) (w 0x313c024821f0082 0x36406f816b11d2 0x5b40538170817b 0x574071811c814f)))) (q (q (q (w 0x127c14a8472817f 0x31e6d888ec818b 0x5a06ac217002d 0x8f449740db8a5e) (w 0x3ce07e801681db 0x5a07ac23d1545 0x8f40b440fd827a 0x40611e8a4081ff)) (q (w 0x1b62010c021002d 0xea400b4103847a 0x43611e836a820f 0xa200bc13b002d) (w 0x14545e84029847a 0x24208bc6330c5e 0x39411540918192 0x21a416280dd0306))) (q (q (w 0x173a08dc30f036a 0x45a08ec5390a66 0x39407441178952 0x1c6c08b802301ba) (w 0x7ec10082db05ca 0x11d40d88b25058a 0x1dac40d882d0f82 0x31c4164117856e)) (q (w 0x44428f80910046 0x1c49482b7022e 0x17442b18b0c8123 0x11dc1c2841b0a9e) (w 0x12a416280cd08f6 0x4460bc8382818f 0x9e408e81971081 0x45e048857f0f82))))) (q (q (q (q (w 0x1f0415b876b00e9 0x27c66b4075822e 0x4b4416808502fa 0xaec15c8185191e) (w 0x76c16e864704ee 0xcdc0278889145e 0x2fc08c8022809f 0x210204fc2b701c6)) (q (w 0x244309857f009e 0x13e3e0800700ea 0x5ec0bb85ff03d9 0x27e5a2815d013e) (w 0x1d40488013009e 0xa8c171811a809f 0x1d61b2836710d2 0x9a027c5b1009d))) (q (q (w 0x13a013c72105ca 0x2cac43f404f8b6e 0x11c4164091866e 0x11e13c811d0ed6) (w 0x11a05fc43d1059 0x18d441a80070c26 0x1e2023c04f0f82 0x11c16383ed0942)) (q (w 0x13c15b87c104f2 0xd7459240478026 0x9e465f81b507a6 0x9e4101805900f3) (w 0x11e1e7804680b3 0xadc24f82ad0189 0x36c08bc047009e 0xcf40114119800e)))) (q (q (q (w 0x146426680c90196 0x10fc39e84b502ee 0x4c3e08047056e 0x1c6a065c119000e) (w 0x46406580270bba 0x128420440cb8f82 0xadc08b852b00ce 0x32c0278013008e)) (q (w 0x32c023809f000e 0x1fc21c40478026 0x266c023409f896a 0x45e27a8a428197) (w 0x89412b82710691 0x4661b18367057e 0x46e0fe825510d1 0xd9c08c833f0869))) (q (q (w 0x18d41db815106c6 0x6d43dc874d0c26 0x1efc3de80070236 0xd740ab4123809e) (w 0x39406e807501d2 0x1c640fd80c70046 0x6d403c82c50ece 0xb6c13c811d056e)) (q (w 0x48c065407585ca 0x1bcc08b88ba80f3 0x32c46781b506c6 0x1e40098047164a) (w 0x76419a8cbe818f 0xb9406580751056 0x13c03c8279018e 0x1e60098007008e)))))) (q (q (q (q (q (w 0x23424f82af0189 0x13c15b852b00f2 0x16cc0098007008e 0xd0421a4079808e) (w 0x3362046c36306ce 0x23416e80c585c6 0x1ef43e381b50236 0x1d343dc87bf076e)) (q (w 0x242063c04f00f2 0x35a03ac82b00ea 0x4c3e380c70c26 0x32c0278079008e) (w 0x20ec03a80ea8123 0x1e415b809100b2 0x1a02cc0cb009e 0x13c02382b7001a))) (q (q (w 0x1b9a006c7b700b2 0x53c0bc815d00e6 0x11c1b185ff00b6 0x13e003807900b2) (w 0x1fc2ff80710591 0x1c240a784b51912 0x1c02782db05ca 0x11c03c87c700b2)) (q (w 0x95c04d400d801a 0xd9c15f82c30682 0x53c3a1404f86c6 0x53c3874027804e) (w 0x222464781310e62 0x10fc01383370bba 0x4c0068079008e 0x9e51982ea801b)))) (q (q (q (w 0x3602385b30019 0x8a2023cd510dfd 0xa202ccafb16ee 0x44443840298ade) (w 0x1f040ee8017109e 0x1c009800d0f52 0x52c0648310801b 0x366d9800c802f)) (q (w 0x11e6878089008d 0x29202dc99b0019 0x40c16b40718192 0x1ce18084a91afe) (w 0x4c006814f1ac1 0x15cc24b407580b6 0x26e408280c909ea 0x2ec1ff84a1001a))) (q (q (w 0x11ec1c280891a56 0x128402d8b45019a 0x28a006c0070026 0x11c687806b0222) (w 0x329c00380fb0112 0x1d402d8013001a 0xbbc1c74007879e 0x4e0608af4801b)) (q (w 0x20cc41d8beb1789 0x16e02c8472808f 0x2a42035c30d000d 0xd0c2c683db067e) (w 0x2fc3ca866719c6 0x20b441f873d106a 0x1a03ac7a90ed6 0xa240034079850a))))) (q (q (q (q (w 0x24606a800680ff 0x1a04dc325000d 0xc9c00340a38652 0x3061a980068177) (w 0x9fa063c06b0419 0x83c00340cb80d6 0x35e149800681ab 0x1a06ec321000d)) (q (w 0x231400340e5869e 0x3ee0e4800681d7 0x1a081cb05000d 0x3cc0034123892a) (w 0x3d607a800681e7 0x1a093c06b141d 0xc4c003412985fa 0x4c61c98006825b))) (q (q (w 0x343209cc06b0691 0xd7c003413b80d6 0x3f607e8006827b 0x1a0a1c9ad000d) (w 0x40400340ff81fe 0x8601080068203 0x1a0a3c34d000d 0x1ac32f414b831e)) (q (w 0x14e0298006829f 0xd5a0abc18d000d 0x41c003415b80d6 0x2e605c8006820f) (w 0xdb20afc211000d 0x1ac043416980d6 0x5ce1e88006810f 0x502003c02b000d)))) (q (q (q (w 0x1ac0e8402b80d6 0x19603580648283 0x27205ec06b0179 0x1ac053409d80d6) (w 0x4660358118814f 0x174a027c06b009d 0x36405680af077e 0x2604071806480d7)) (q (w 0x20b441f88410b86 0x1963d4876b1036 0xbc424f80dd1735 0x121c01e883081bb) (w 0xf601184671136 0xefc3d78c110b99 0x5f60f3883082f3 0x354083807f0b05))) (q (q (w 0x18d4060807480ff 0x1d403f80ba80eb 0x2de203fc92903f2 0x2ec03f8005052e) (w 0x3cc49481f900ea 0x28c19786e880eb 0x338c3d4407580ea 0x123c116837080ff)) (q (w 0x21044ec82710c3e 0x170c2ed83f3017e 0x20b43fd87a9098e 0x20fc41a807f0ed6) (w 0x1d4494880b01e7 0x1fc19780a280eb 0x251c01e41878e9e 0x4fc0428c7b004a))))))) (q (q (q (q (q (q (w 0x1fec3d480070342 0x14ac03a876b1036 0xf6405883f0122 0x61a03ac32f00fd) (w 0x2604012403d807a 0x1e72012c7a9000e 0x1fea03fc7a500ba 0x24441a882d00ba)) (q (w 0xa5c5cd418983f2 0x14c03a81030136 0x14e4948189107e 0x9203ac92901e6) (w 0x47c03a89290a56 0x1ea201ec80b007a 0x2fc41a802b010a 0x24a43fd812b025e))) (q (q (w 0x26e06981c080eb 0x68405f802b1069 0x5bc03580150ff6 0x56494807502da) (w 0x11cc06b800700b1 0x24a42958015093e 0x214015403d807a 0x4ac09780bf106a)) (q (w 0x1312015c92900ae 0x8c21289a507e2 0x1fec4ec84d30056 0x2582015c7a91082) (w 0x21409f84d3128e 0x1dac40d8841106a 0xd402184850566 0x8c4c080e3134a)))) (q (q (q (w 0xac49487a9000e 0xae4cd880b007a 0x8201ac48703c1 0xea015c02b1336) (w 0x1f9c13380310606 0x37201dc1a11056 0x62201ec99b01aa 0x10e4cd81871336)) (q (w 0x1ea202cc009020d 0x26d203ac023134a 0x1d4099845305ce 0x26d415a40758046) (w 0x1d404c8adb1892 0x1c01185c504da 0x2442958059000a 0x1a002c0430056))) (q (q (w 0x19401140598086 0x16002804300b2 0x26946b2812506a9 0x166011817102de) (w 0x92002c99b0009 0x19629580c11a6e 0x1e9c3948a370f5d 0x338c03ac79d0762)) (q (w 0x194051832f0056 0x14051874f1252 0x1e9a002c99b0086 0x35bc5f6404380fe) (w 0x19625183ab012e 0x17c011896b0dee 0x5b4021815d019a 0x7e4048899b023e))))) (q (q (q (q (w 0x114a021c0050056 0x11da03fc32f19c6 0x19403f81030c7e 0x8c066815d0946) (w 0x17c03a816d02de 0x10c002811f0056 0x10e4cd80531252 0x2604624809900e9)) (q (w 0x14e01186b502da 0x1408f899b0049 0x1602189290a56 0x1bc0998c9304a1) (w 0x9603a815d02e2 0x5b40b7815d0265 0x5200bc053002e 0x3ec01f40159336))) (q (q (w 0xf4239841d0452 0xf606d89291336 0xcbc0bb8c5d003d 0x69200fc0bb0286) (w 0x7c1d8403f8d0e 0x117c01f83dd0286 0x7e06485191372 0xa6420883eb1199)) (q (w 0x2600485c4807f 0x23c012802f020d 0x7d40bb839b03de 0x18cc69b83b50af6) (w 0xb1416081ab05b6 0xfc004826d01ae 0xad403785190a2e 0x7c02c805302d6)))) (q (q (q (w 0x36c0918929007a 0xac00280151336 0x9b44be83b4804b 0xfc1f380090832) (w 0x15e46a782c0805f 0x56400480fd04da 0xbc28e8d37046a 0x14c0b582b5004a)) (q (w 0x48c4cd801f00b2 0x5401e892901b6 0x28a004c02b000a 0x36c4235401f83f2) (w 0x128425a80231892 0x35bc1cf402588fe 0x26e423d888302ee 0x5b406480cd0a32))) (q (q (w 0x2408f8053002e 0x544cd8929004a 0x266c010802b000a 0xf2c02040058216) (w 0x1e7451b87288013 0x5ba00ac7a70f5e 0x22400bc171017a 0x9604080048043)) (q (w 0x82015c57f0041 0x1441687a90ed6 0xcfc00740218afe 0xd8c12b806b01be) (w 0x54408c8367021a 0x20d45e280190236 0x20b423a8021017e 0x18d43b5881b0f52)))))) (q (q (q (q (q (w 0x860128613000a 0xbe13882dd057d 0x232015c76b0055 0x2fc41a811b018a) (w 0x210423a802f0056 0x1dac40d87a9105a 0x9430980050042 0x187a012c5b10043)) (q (w 0x124c35d85ed0ad2 0x12c01b826b164e 0x34c2c4858b021e 0x5c40b7859500d6) (w 0x954121823f0ad6 0x338c477882b065e 0x6cc0d682e719d2 0x140c08c51036a))) (q (q (w 0x2f9c29a800e8057 0x5c03580df04ae 0x60c0178171189e 0x208c0be8150806f) (w 0xd9c1b288ef0442 0x6bc0c180370482 0x3c12d824c807b 0xb0c13d8af501be)) (q (w 0xb9c43e88ef03a6 0x204c418882b189a 0xac017803d0ec6 0xae002863500f6) (w 0xcbc1b2800d06c5 0x16342ca83db0ad6 0x22a006c6350cce 0x173a01ec245047e)))) (q (q (q (w 0x81c2f6868b0282 0xe3401fc00f0002 0x9040b8806b003a 0x15443d382050e92) (w 0x1e8401e854d0ace 0x3420987a5077e 0x1e941df87ad0f4e 0x94002802b0e92)) (q (w 0x22401b400d8042 0x8a015c1b5035e 0x2d1c07187171b02 0x1ec0158c4d168a) (w 0xf6c07482a0806f 0x934333858d036e 0x32dc1c88318807b 0x95401e823f178a))) (q (q (w 0x104c055828f04ae 0x1e9c4b88b450112 0xdc3a487a5077e 0x342d886130c6a) (w 0x5a006c021000a 0xeb401340179a8e 0xb9c671861f0c42 0x9c417082be804f)) (q (w 0x1e5429a8194806f 0x7f42908da70082 0x5c03580df040a 0xdc0b88d4711d2) (w 0x1b466b4037836a 0x1ac06f81df040a 0x15340b88c4f11d2 0x22401b4043836a))))) (q (q (q (q (w 0x20e40448042806f 0xde01b877302fa 0x17a44778257004d 0x1d8c40988311066) (w 0x532013c005006e 0xa7c475863b07c2 0x2f1201bc0b502b6 0xa3c01b81b7003a)) (q (w 0x107c2e7817102de 0x30443d38089006f 0x5e43d783bf0f5a 0x9c3a487a10f4a) (w 0x14e0068005004a 0x351c00b85210085 0x5e00286130112 0xd0457a81650fed))) (q (q (w 0x18bc16d836306ce 0x1c5c25484770bfa 0x33406f80d30046 0x140b889a502de) (w 0x5c41988130ec6 0x3401280050112 0x49c0e7401780a6 0x8740d385ef0b9e)) (q (w 0x6dc000868b0f42 0x1b41ef40018e92 0x92c00e83a703be 0x2bd2021cbc517ce) (w 0x18cc16d808b0dc6 0x6dc000804119de 0x5bc035828f0086 0x1e843a4861302e2)))) (q (q (q (w 0xefc3d280550f5e 0x5c2d880890f4e 0x84002800d00a6 0x3606c80ee8003) (w 0x7f410281ad0291 0x224124824b02e2 0x1d8c14d8005002f 0x5d417d40219026)) (q (w 0x1c5c09084a90e72 0x334069826b0046 0x1d8c0b889a502de 0x90c006825a80a7) (w 0x2ba43798053001b 0x9c01082f915ea 0x1d8c00280010536 0x86012882b1026))) (q (q (w 0x204c3b1829b002d 0x48409c8ce2802f 0x5bc029826b1062 0x954379800d02e2) (w 0xbe457a8ae904ae 0x20ac0108635002e 0x414d87631026 0x940158005004a)) (q (w 0x1ac0d3400d800a 0x92c0b8820503fa 0x9540d340178492 0x1d2414d86130086) (w 0x304401b40218f42 0xa3c01087ad02f2 0x5c40b7801700d6 0x1d2414d87af0112)))))))) (q (q (q (q (q (q (q (w 0x1e9c1df87a50f42 0xa6c04480168043 0x5e3d387a50f42 0x1040d3801d0aa1) (w 0x5c40b7806b051e 0x90400c8550804f 0x95457a80270486 0x1e9c0108635002e)) (q (w 0x1d243d087a5077e 0xa6c0028025001a 0x22400240018002 0x5e12182c2801b) (w 0x104017881b15e9 0x364126824b040a 0x146a3817101be 0x861c281ea8033))) (q (q (w 0x11fc2548623107d 0x842f0847b0ac6 0x640d582bd0e36 0x38c01180d3019a) (w 0x342d9883502e2 0x16cc000400d8002 0x42db800d0f52 0x365a280048003)) (q (w 0xaf400cc00f0499 0x37c0b2402585ba 0xbe43724027832a 0x104c572834a8057) (w 0xbfc0e18146805f 0x15657282b080a7 0x2104070883f0ff6 0x1dac6a98b4507aa)))) (q (q (q (w 0x1fec0cf834680bf 0x5c44b880cf01a2 0x1dac044880b0e36 0x42db81671036) (w 0x28cc1fa4065800a 0x81a035c3f906c6 0x2ac097806d068e 0x3e400887fb00db)) (q (w 0x224405817112e2 0x415b881b0ed6 0x16dc0328461000a 0x2b941a5843680cb) (w 0x34da037c83f02aa 0x22436b816f0756 0x282032c065000a 0x2d940e2816f0096))) (q (q (w 0x22440587e9105a 0x16dc002876b1036 0xbbc6a0407f80ca 0x5bc0888d36810b) (w 0x1fc00280890dae 0x1f46d8804480ff 0x206c41f87e9105a 0x2245a289710156)) (q (w 0x14032807f0ed6 0x28a022c5b70afe 0x8dc08f864f0462 0x1fec53c873d02de) (w 0x5cc08a8d950052 0x9d40028323073a 0x3ac09e86c08053 0xcac08f81990602))))) (q (q (q (q (w 0xc8c1ce802907aa 0x22402282750002 0x182c23e4029800a 0x5c4066802108f6) (w 0x1fa401a87fa8043 0x202c3b5881b0042 0x25c408f80ff107e 0x40448029000a)) (q (w 0x51a010c045000a 0x11ec18081370ab2 0xb44084847f0e36 0x1c6a014c80b1036) (w 0xb44084802901e2 0x28cc40583ef1036 0x21043b5881b06c6 0x11ea014c00504ae))) (q (q (w 0x12a409b80f10ab2 0xd41fc871a806b 0x95c01482db028e 0x1dac40d800504aa) (w 0x14045880b1082 0x24c3f440299036 0xa3c10a83f4806b 0x7140b889710e36)) (q (w 0x1401480bf02ce 0x202c420876b1036 0x202c01a806f106a 0x206c3b580891082) (w 0x11400280010042 0x5cc08a8d948043 0x1e4303402982ae 0xb6c0a382d30aae)))) (q (q (q (w 0x1b5406681111ae2 0x1dac40d800502e2 0x44a014c0530052 0x55c09482db11c2) (w 0x128c6f585d4806b 0x14e41f847708fe 0x106c029805f0fd1 0x2ba434480cb0cae)) (q (w 0x2ac01a884115ca 0x5540b88971019a 0x1415b8029107e 0x1732014c76b1036) (w 0xa41914035806e 0x1400080210112 0xa62d98021808a 0x1c64068806d0ff1))) (q (q (w 0xa4201bc8171012 0x116287850b0806 0x1c5c068806d0fed 0x8fc0214053900e) (w 0x2ac290828f007a 0x204c029405f9a8e 0x1184039803700be 0x25c431a8613056e)) (q (w 0x16c46a38b45019a 0xec01640378112 0x20ac0e2838d01c2 0xee05588090fce) (w 0x30409a80450e71 0x7e410280a3016e 0xc040a381ab049a 0x1f940e28d0f0e2e)))))) (q (q (q (q (q (w 0x184c01d805f100e 0x25c408f8b450c6a 0x205a022c0891a8e 0xdc022881300be) (w 0x354c5a2897104aa 0x22431a85b10c26 0x1400080210052 0x66c2d285c6806f)) (q (w 0xbfc2ba884d0702 0x334076807904ca 0x146a98b4504a6 0x401b815702be) (w 0x1aa01bc0290042 0xe1c3fb404587de 0x11438b80730fca 0x204c419882b100e))) (q (q (w 0x95c12a8b45019a 0x2242d88d471aa6 0x2024022871880a7 0xa3c0d340459076) (w 0x17c2908341011a 0x95c12a80ab008a 0x56a032c3631a8e 0x474389828f01a2)) (q (w 0x2ac2998193102e 0x51c0d5804280d7 0x19429082db051e 0x184c15b806b008a) (w 0x9544b88b450156 0x2246a38d5304ae 0x181c0b1803a808b 0x9b403c81ab023a)))) (q (q (q (w 0x1cc180889f028e 0x3346a38053008a 0x2242d88b4512e2 0x19f40de80188077) (w 0x1fda00cc25715d2 0x1bcc0888739146e 0x1162d888331056 0x41423d83ff0399)) (q (w 0x1cea01cc0390942 0x384088802d14f2 0x2ac3f386f5071a 0x2246a38b4512e2) (w 0x18dc333402d800a 0x9b42e7823f06c6 0x6ac0a382d905b6 0x148402f828f0086))) (q (q (w 0x351c0228039005a 0x334055825504b2 0x184c5a289711aa6 0xec00285b10112) (w 0x40028029006e 0x16142e7402d8042 0x6c0658c53049a 0x2ba400c8689003a)) (q (w 0x6e063824c8033 0x660448d470031 0x195a00ec5b10041 0x20c01980b30162) (w 0x174201bc16d02e2 0xca01cc0ad015e 0x17ac00940338106 0x95402f40138bda))))) (q (q (q (q (w 0x208c41c883102aa 0x2246a38971168a 0x1b41e287f68077 0x4740aa801307ca) (w 0xc00880f504da 0xadc02881c518f6 0x47c0448d47168a 0x7c02e400392e2)) (q (w 0x201c45f87f10182 0x25c408f80031012 0x45c39c40038076 0x1fdc17c8d2d0de6) (w 0x460448d471026 0xb6c20b817f14e5 0x113c09684770d06 0x1732009c157033a))) (q (q (w 0x1f74290832d0982 0xf64370401f8fce 0x2246a3801f00fa 0x2a243ee401f800a) (w 0x243fc40458fce 0x11403e8c5501c2 0x2bd433286cb15e2 0x95412b801f0bda)) (q (w 0x2246a382f902aa 0x145a289710156 0x4400980f70b46 0x22407f8003059e) (w 0x25c408f8b45019a 0xfa001c0050076 0x8fc5e280470722 0x95412b828f007a)))) (q (q (q (w 0x209c41d81550a42 0x2ac01d80031066 0x2245a289711a8e 0x400e8005056e) (w 0xe01680290042 0xdcc222859b0151 0x1a240658657085a 0x95c57a8ae90d5a)) (q (w 0x2b946a3815504aa 0x69c340801a8013 0x351c0aa825515d2 0x118c2a3861c8023) (w 0x93406586570b9e 0x4bc02486890012 0x5bc0aa801115d2 0x2601b803915ca))) (q (q (w 0x1a342e7812706c5 0x69c02085ef0682 0xa3c12a8043036e 0x20e4418817d02aa) (w 0x2ac0448d471046 0x552008cb4512e2 0x351c409882b0032 0x2d144b880ab0112)) (q (w 0x2429080348027 0x56a004c5e91a8e 0x4745f3828f036e 0x2429a8533102e) (w 0x442f48ae50026 0x2d144b88d470156 0xa400185b10112 0x415b8005005a))))))) (q (q (q (q (q (q (w 0x170c1b340018042 0x312400640039212 0x33408f814a8013 0x40028b4502de) (w 0x1a008c0050112 0x242d880138002 0x5841d881a88033 0x13a00dc005168a)) (q (w 0x6200ec36704aa 0xda400340198022 0x16cc003401f8002 0x3a010c0090002) (w 0xd8c4748553053e 0x1c5c38c8c3103a6 0x36406980df0e26 0x4c4003807b001a))) (q (q (w 0x400c80210a56 0x7c56d80050112 0x1e7404d8170801f 0x22400787070f3e) (w 0x94027400f800a 0x1c64209825504ae 0x312c38987010e42 0x2d1406c80d301be)) (q (w 0x7e00280890002 0x1c1c3cf81c10f39 0x8400c800f003e 0x26008801b0012) (w 0xf7416080cd02a5 0x193408085a504da 0x1403d84270c9e 0x1284038400f8002)))) (q (q (q (w 0xcbc00740198002 0x6e1718024801f 0x1dcc628801d108d 0x7e00080051046) (w 0x8600080a70009 0x9601180e30019 0x8a014c0130f52 0x44014402d810e)) (q (w 0x61404e40298b62 0x6d42c0887d0a6a 0x1ebc0178436806b 0x1d243d0879f0f5a) (w 0x1fdc6758832805f 0x38c0108831100e 0x1d243d0802a806f 0x6600c80128057))) (q (q (w 0x128c06480a50101 0xe60048001000a 0xee37589770db9 0x140098b510045) (w 0x16a01ec5b30027 0x424f80d70186 0x12a457d403f8012 0x127c239837b01ae)) (q (w 0x4091800900f6 0x74044801a8083 0x101c3ab87f911a6 0x11dc20d851300c2) (w 0x3406680d901be 0x2425480050002 0x104464852b0082 0x164462940438a56))))) (q (q (q (q (w 0x4ec02688e8808b 0x2244b88c530fee 0x12c135404789a6 0x104c6298d4715d2) (w 0x184573808912e2 0x11ec1c28045008e 0x3406680d901be 0x10400280090952)) (q (w 0x93c00d40458a56 0x36406f82e305ba 0x2cbc010811b003a 0x1d6c4088809100e) (w 0x10c0a280451006 0x14ac00080130082 0x9401e8029000a 0x1a40728cca8027))) (q (q (w 0x1d2c0648015023e 0x1e740048d8100ae 0x6e3d780010246 0x6c00ecac90045) (w 0x1e843a482f90dca 0x1ea43d280050f3a 0x14ac01f87a70a56 0xa4009879f0712)) (q (w 0x170c003802c8027 0x1ea40098001000a 0xb9c41840078b66 0x13fa00dc021010e) (w 0x71c1e384310a0e 0x1dcc41c87ff0112 0x338a012c0cd1046 0x1401282e7001e)))) (q (q (q (w 0x272007c0010192 0x46c43e8ce303a6 0x201c597880f0eba 0x3c401875b1012) (w 0x3404080d900f6 0x14ac0008131000a 0x3e071801a801b 0x14000800d0046)) (q (w 0x3600980070052 0x5c41e380e700d9 0x1e843a4808902de 0x1e943ce87a708c2) (w 0x1e743d2801d000a 0x14006879f0f4e 0x9a006c0070052 0x46c02b8ae705c6))) (q (q (w 0x1ffc031801f0042 0x1dcc4078839108e 0x8c00288231062 0x5c0b8401b806e) (w 0x25402a8832802f 0x7640987630fee 0x7e00080350009 0x37c00f801d100d)) (q (w 0x95412b801701b2 0x6c17388ef19c6 0x1400680370046 0xbc00980070052) (w 0x440098005001a 0x425a8066800f 0x5dc05c400d8012 0x16cc00140138012)))))) (q (q (q (w 0x340048099000a 0x95c0a74003800e 0x21408d80d910fa 0x1bbc37a86dd11de) (w 0x1bcc01d83bd0dbe 0x32e400280010df6 0x14ac01f802b000a 0x26401480050006)) (q (w 0xe00380130012 0xb6c01180870029 0x5ec088809f0016 0xc0148001000a) (w 0x1d2004c0070012 0xc0038029007a 0x2c00c80068017 0xef40718168801b))) (q (q (w 0x16403b894d0106 0x4004800d0046 0x26002800b000e 0x36003800b0072) (w 0x6000800f0009 0x1e743d780310065 0x43a487a10f5a 0x24006802300b2)) (w 0xc00380050016 0x22 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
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
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4132 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R u39 Z2013 39),Z2997⟩,⟨(R u39 Z316 39),Z1259,Z2224,Z3517⟩,⟨Z565,Z1430,(R Z2379 u109 109),Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2706,Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z2070,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z403,(R u18 Z1297 18),Z2255,Z3641⟩,⟨(R u15 Z620 15),Z1478,Z2499,Z3939⟩,⟨(R u82 Z909 82),Z1799,Z2787,Z4042⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4164 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1132,Z2117,Z3220⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2283,Z3797⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3959⟩,⟨Z951,Z1852,(R u119 Z2889 119),(R Z4061 u56 56)⟩⟩,⟨⟨(R Z270 u2 2),Z1211,Z2170,Z3325⟩,⟨(R u15 Z530 15),Z1398,Z2342,Z3899⟩,⟨Z719,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2644 u123 123),Z4003⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,Z2051,Z3012⟩,⟨(R u39 (R u15 Z320 15) 39),Z1267,Z2230,Z3553⟩,⟨Z594,(R Z1442 u96 96),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3924⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1752 39),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2080,Z3113⟩,⟨(R u1 Z411 1),(R u18 Z1306 18),Z2259,Z3697⟩,⟨(R u15 Z630 15),(R (R Z1497 u95 95) u125 125),Z2525,Z3944⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),Z2795,(R Z4046 u56 56)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z497,Z1370,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3816⟩,⟨(R (R Z695 u16 16) u142 142),Z1525,Z2610,Z3983⟩,⟨Z961,(R u39 Z1867 39),Z2912,Z4081⟩⟩,⟨⟨Z287,(R Z1229 u96 96),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3415⟩,⟨Z541,Z1403,Z2351,Z3907⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),(R Z2670 u56 56),Z4008⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z2966,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4140,Z88,Z88⟩,Z1057,Z2055,Z3017⟩,⟨(R (R Z352 u79 79) u103 103),Z1277,Z2236,Z3582⟩,⟨Z607,Z1453,Z2472,Z3931⟩,⟨(R u18 Z894 18),(R u39 Z1765 39),(R u119 Z2739 119),Z4031⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R u82 Z1109 82),Z2089,(R Z3121 u123 123)⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2266,Z3745⟩,⟨(R u15 Z634 15),(R u32 Z1501 32),Z2541,(R Z3951 u109 109)⟩,⟨Z926,(R u98 Z1827 98),(R u127 (R u119 Z2834 119) 127),Z4051⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),(R u98 Z2148 98),(R Z3228 u125 125)⟩,⟨(R u15 Z517 15),(R (R Z1389 u95 95) u123 123),Z2331,Z3848⟩,⟨Z703,Z1535,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3991⟩,⟨Z967,(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4091⟩⟩,⟨⟨(R u15 Z302 15),Z1239,Z2205,Z3488⟩,⟨Z548,(R u32 Z1411 32),Z2369,Z3911⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1719 34),Z2682,Z4012⟩,⟨(R u82 Z1010 82),(R u39 Z1962 39),Z2977,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R Z2060 u103 103),Z3087⟩,⟨Z383,Z1286,Z2250,Z3633⟩,⟨Z615,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2484 u111 111) u128 128),Z3935⟩,⟨(R u82 Z902 82),Z1792,Z2762,Z4036⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,(R u82 Z1121 82),(R (R Z2111 u97 97) u109 109),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1343,Z2270,Z3774⟩,⟨Z650,Z1506,(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z937,(R u98 Z1838 98),(R u127 (R u119 Z2847 119) 127),Z4057⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1190 32),(R u98 Z2157 98),Z3319⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),Z2336,Z3868⟩,⟨Z713,(R Z1547 u96 96),Z2630,(R Z3998 u109 109)⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z2948,Z4099⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1248,(R Z2220 u123 123),Z3495⟩,⟨(R Z560 u79 79),Z1423,Z2375,Z3915⟩,⟨Z818,(R u98 Z1736 98),Z2693,Z4016⟩,⟨Z1023,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2991,(R Z4128 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u39 Z2016 39),Z2998⟩,⟨(R u15 Z317 15),Z1260,Z2226,Z3521⟩,⟨(R (R Z588 u16 16) u140 140),Z1436,(R Z2380 u109 109),Z3921⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2707,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2074,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z404,(R u18 Z1299 18),Z2256,Z3644⟩,⟨(R u15 Z621 15),Z1479,Z2511,Z3941⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2788,Z4043⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1135,(R u34 Z2119 34),Z3221⟩,⟨(R u65 Z452 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2285,Z3800⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1514 32),Z2594,Z3960⟩,⟨Z952,(R u39 Z1854 39),(R u119 Z2891 119),Z4062⟩⟩,⟨⟨Z275,Z1214,Z2174,Z3327⟩,⟨(R u15 Z531 15),(R u32 Z1399 32),Z2343,Z3900⟩,⟨Z720,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2647,Z4005⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),(R Z2962 u123 123),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4137 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,Z2052,Z3013⟩,⟨Z332,Z1268,Z2231,Z3559⟩,⟨Z597,(R Z1446 u96 96),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3926⟩,⟨(R u82 (R u65 Z862 65) 82),Z1754,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1095 18),Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2261,Z3703⟩,⟨(R u15 Z631 15),(R Z1498 u125 125),(R Z2537 u97 97),Z3945⟩,⟨Z917,(R u34 Z1811 34),Z2799,Z4047⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z498,Z1375,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3817⟩,⟨Z700,Z1532,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3984⟩,⟨Z963,(R u39 Z1868 39),Z2922,(R Z4083 u109 109)⟩⟩,⟨⟨Z288,(R Z1230 u96 96),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3422⟩,⟨Z542,Z1404,Z2354,(R Z3908 u109 109)⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1666 1) 34),(R Z2673 u56 56),(R Z4009 u56 56)⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z2968,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,Z2056,Z3071⟩,⟨Z356,Z1280,Z2240,Z3602⟩,⟨Z612,Z1455,Z2474,Z3932⟩,⟨(R u18 Z898 18),Z1770,(R Z2751 u125 125),Z4032⟩⟩,⟨⟨⟨Z175,Z4157,Z175,Z175⟩,(R u82 Z1113 82),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2267,Z3756⟩,⟨Z637,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3952⟩,⟨Z934,(R u98 Z1828 98),(R u127 (R u119 Z2837 119) 127),Z4054⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨(R u15 Z518 15),(R (R Z1390 u95 95) u123 123),Z2332,Z3849⟩,⟨Z704,Z1536,Z2623,Z3995⟩,⟨Z970,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4093⟩⟩,⟨⟨(R u15 Z305 15),Z1242,Z2211,Z3489⟩,⟨Z554,(R u32 Z1412 32),Z2370,Z3912⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1723 34),Z2690,Z4013⟩,⟨(R u82 Z1011 82),(R u39 Z1965 39),Z2978,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4145 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,Z2064,Z3091⟩,⟨Z400,Z1288,Z2252,Z3635⟩,⟨Z616,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2485 u111 111) u128 128),(R Z3936 u56 56)⟩,⟨(R u82 Z903 82),(R (R Z1793 u97 97) u103 103),(R Z2776 u56 56),Z4039⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4161,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1126,(R (R Z2112 u97 97) u109 109),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1344,Z2273,Z3793⟩,⟨Z652,Z1509,(R u98 (R u82 Z2577 82) 98),Z3956⟩,⟨Z938,(R u98 Z1839 98),(R u127 (R u119 Z2850 119) 127),Z4058⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1196 32),(R u98 Z2158 98),Z3321⟩,⟨(R u15 Z525 15),Z1394,Z2337,Z3895⟩,⟨Z716,(R Z1552 u96 96),(R u119 Z2632 119),Z3999⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z2958,Z4101⟩⟩,⟨⟨(R u39 Z310 39),Z1251,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨(R Z561 u79 79),Z1424,(R Z2376 u109 109),Z3916⟩,⟨Z821,(R u98 Z1737 98),Z2696,Z4017⟩,⟨Z1025,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2992,(R (R Z4129 u56 56) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u39 Z2020 39),Z3003⟩,⟨(R u39 (R u15 Z318 15) 39),Z1262,Z2228,Z3524⟩,⟨(R (R Z590 u16 16) u140 140),Z1440,Z2435,Z3922⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2719,Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2076,Z3111⟩,⟨Z405,(R u18 Z1303 18),Z2257,Z3665⟩,⟨(R u15 Z622 15),(R (R Z1495 u95 95) u125 125),Z2512,Z3942⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),Z2793,Z4044⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4166,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1141,(R u34 Z2122 34),Z3222⟩,⟨(R Z483 u2 2),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3810⟩,⟨Z671,(R u32 Z1515 32),Z2597,Z3981⟩,⟨Z953,(R u39 Z1855 39),Z2897,Z4063⟩⟩,⟨⟨Z277,Z1224,Z2185,Z3328⟩,⟨Z532,(R u32 Z1400 32),Z2344,Z3901⟩,⟨Z721,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2655,Z4006⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z2053,Z3015⟩,⟨(R (R Z350 u79 79) u103 103),Z1273,Z2233,Z3560⟩,⟨Z605,Z1447,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3929⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1763 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4154 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),Z2262,Z3704⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),(R Z2538 u97 97),Z3947⟩,⟨Z922,(R u34 Z1813 34),Z2802,Z4048⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2137 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,Z1381,Z2329,Z3823⟩,⟨Z701,Z1533,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3985⟩,⟨Z964,Z1872,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4085⟩⟩,⟨⟨Z293,Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3424⟩,⟨Z546,(R u32 Z1406 32),Z2367,Z3909⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2678,(R Z4010 u56 56)⟩,⟨(R u82 Z1008 82),(R u98 Z1949 98),Z2969,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2057,Z3085⟩,⟨Z363,Z1282,Z2241,Z3613⟩,⟨Z613,Z1464,Z2476,Z3933⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2753,Z4033⟩⟩,⟨⟨⟨Z184,(R Z4158 u56 56),Z184,Z184⟩,(R u82 Z1115 82),Z2094,Z3177⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2268,Z3765⟩,⟨Z638,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3953⟩,⟨Z935,(R u98 Z1836 98),(R u127 (R u119 Z2841 119) 127),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1184 32),(R u98 Z2152 98),Z3317⟩,⟨(R u15 Z519 15),(R Z1391 u123 123),Z2333,Z3854⟩,⟨Z706,Z1545,(R u119 Z2626 119),Z3996⟩,⟨(R u18 Z971 18),Z1905,Z2946,(R Z4095 u56 56)⟩⟩,⟨⟨(R u39 Z307 39),Z1245,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z558,(R u32 Z1413 32),Z2371,Z3913⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),Z2691,Z4014⟩,⟨(R u82 Z1012 82),(R u39 Z1971 39),Z2989,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4146 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2065,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z401,(R u18 Z1290 18),Z2253,Z3637⟩,⟨Z617,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2486 u111 111) u128 128),Z3937⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),(R Z2779 u56 56),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4162 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,(R (R Z2115 u97 97) u109 109),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1349,Z2275,Z3794⟩,⟨(R (R Z666 u79 79) u109 109),Z1510,(R u98 (R u82 Z2583 82) 98),(R Z3957 u56 56)⟩,⟨Z941,(R u98 Z1841 98),(R u119 (R Z2855 u103 103) 119),Z4059⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1199 32),(R u98 Z2160 98),Z3323⟩,⟨Z528,(R u32 Z1395 32),Z2339,Z3896⟩,⟨Z717,(R u32 Z1617 32),(R u119 Z2633 119),Z4000⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R Z4114 u109 109)⟩⟩,⟨⟨(R u15 Z314 15),Z1254,(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨(R Z563 u79 79),Z1428,(R Z2377 u109 109),Z3917⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1739 98),Z2697,Z4018⟩,⟨Z1027,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2994,(R Z4130 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z2029,Z3004⟩,⟨(R u39 Z319 39),Z1265,Z2229,Z3546⟩,⟨Z593,(R Z1441 u96 96),Z2446,Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1751 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2077,Z3112⟩,⟨Z406,(R u18 Z1305 18),Z2258,Z3670⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2513,Z3943⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),Z2794,Z4045⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4167,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3223⟩,⟨Z486,Z1369,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3813⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1516 32),Z2598,Z3982⟩,⟨Z960,(R u39 Z1866 39),(R Z2911 u128 128),Z4064⟩⟩,⟨⟨Z283,Z1227,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3375⟩,⟨Z536,(R u32 Z1401 32),Z2345,Z3902⟩,⟨Z722,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2656,Z4007⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2965,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4139,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,Z2054,Z3016⟩,⟨(R (R Z351 u79 79) u103 103),Z1274,Z2235,Z3561⟩,⟨Z606,Z1452,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1764 39),Z2733,(R Z4030 u56 56)⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,(R u82 Z1107 82),Z2088,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2265,Z3706⟩,⟨(R u15 Z633 15),Z1500,(R Z2539 u97 97),Z3950⟩,⟨Z924,(R u98 Z1826 98),Z2804,Z4049⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z1168 119),(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z513 15),(R Z1388 u95 95),Z2330,Z3847⟩,⟨Z702,Z1534,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3986⟩,⟨Z966,Z1877,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4088⟩⟩,⟨⟨Z300,Z1236,Z2200,Z3445⟩,⟨Z547,(R u32 Z1407 32),Z2368,Z3910⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),Z2681,Z4011⟩,⟨(R u82 Z1009 82),Z1955,Z2972,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R Z2058 u103 103),Z3086⟩,⟨Z380,Z1285,Z2242,Z3632⟩,⟨Z614,(R (R Z1468 u31 31) u157 157),(R (R Z2482 u111 111) u128 128),Z3934⟩,⟨(R u82 Z901 82),Z1781,Z2761,Z4034⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,(R u82 Z1120 82),Z2106,Z3195⟩,⟨(R u65 Z437 65),Z1341,Z2269,Z3773⟩,⟨Z643,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z936,(R u98 Z1837 98),(R u127 (R u119 Z2843 119) 127),Z4056⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1187 32),(R u98 Z2154 98),Z3318⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),Z2335,Z3866⟩,⟨Z707,Z1546,(R u119 Z2627 119),(R Z3997 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2947,Z4097⟩⟩,⟨⟨(R u15 Z308 15),Z1247,(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨(R Z559 u79 79),Z1418,Z2374,(R Z3914 u56 56)⟩,⟨Z816,(R u98 Z1735 98),Z2692,Z4015⟩,⟨Z1021,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2990,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),Z2067,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z402,(R u18 Z1293 18),Z2254,Z3639⟩,⟨Z618,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2488,Z3938⟩,⟨(R u82 Z907 82),(R (R Z1795 u97 97) u103 103),Z2781,Z4041⟩⟩,⟨⟨⟨Z194,(R Z4163 u56 56),Z194,Z194⟩,Z1130,(R (R Z2116 u97 97) u109 109),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2281,Z3795⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3958⟩,⟨Z948,Z1850,(R u119 Z2888 119),Z4060⟩⟩,⟨⟨Z244,(R Z1205 u56 56),(R u98 Z2163 98),Z3324⟩,⟨(R u15 Z529 15),Z1397,Z2341,Z3898⟩,⟨Z718,(R (R u32 (R (R Z1627 u16 16) u31 31) 32) u160 160),Z2636,Z4002⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4115⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1256,Z2223,Z3500⟩,⟨(R Z564 u79 79),Z1429,(R Z2378 u109 109),Z3918⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1740 98),Z2700,Z4020⟩,⟨Z1032,Z2011,Z2995,(R Z4131 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
