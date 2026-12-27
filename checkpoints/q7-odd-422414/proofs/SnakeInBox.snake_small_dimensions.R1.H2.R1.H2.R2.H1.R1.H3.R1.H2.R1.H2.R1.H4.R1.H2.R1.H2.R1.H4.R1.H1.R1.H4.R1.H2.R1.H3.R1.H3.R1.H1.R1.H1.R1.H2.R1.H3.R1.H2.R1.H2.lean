import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2088985 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094124077) (lf 3293463) (lf 9518817198302440800262)) (node (lf 10403094675) (lf 14832771277) (lf 13825605710) (lf 10403094675)) (node (lf 990895282651824268) (lf 1810525) (lf 16241680498) (lf 990895282651824268)) (node (lf 96768768688294) (lf 1657386792527921200) (lf 133056611369066) (lf 96768768688294))) (node (node (lf 13355901063) (lf 581699) (lf 3440955) (lf 13355901063)) (node (lf 118207768879251) (lf 132505178595529) (lf 1753240) (lf 118207768879251)) (node (lf 1417385) (lf 106993846205060452603936802) (lf 15369420854) (lf 1417385)) (node (lf 63225610018867) (lf 68727597867123) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 86321394720907) (lf 118211393167559) (lf 3359083) (lf 86321394720907)) (node (lf 972878684850667656) (lf 7852433491) (lf 15436316774) (lf 972878684850667656)) (node (lf 15637749927) (lf 1612345848116068390) (lf 15704342595) (lf 15637749927)) (node (lf 16443220149) (lf 1892535) (lf 16443220149) (lf 16443220149))) (node (node (lf 113810124955787) (lf 129206509478091) (lf 3416479) (lf 113810124955787)) (node (lf 102815008776331) (lf 8120901705) (lf 15704768618) (lf 102815008776331)) (node (lf 8633859947400709554314) (lf 129758144315562) (lf 16107880560) (lf 8633859947400709554314)) (node (lf 1116994424628740264) (lf 139104597278908) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 1204363) (lf 103916399665309) (lf 3359023) (lf 1204363)) (node (lf 12013756563) (lf 1695823) (lf 15436218470) (lf 12013756563)) (node (lf 10671571094) (lf 139103053766861) (lf 102266258800686) (lf 10671571094)) (node (lf 1450033) (lf 132507057660081) (lf 1450033) (lf 1450033))) (node (node (lf 110511187435657) (lf 11953940565911115726914) (lf 3522881) (lf 110511187435657)) (node (lf 118207768879239) (lf 132505178546321) (lf 16107372656) (lf 118207768879239)) (node (lf 1876141) (lf 1089997568963535010) (lf 138550679928886) (lf 1876141)) (node (lf 102816619602099) (lf 68727597867061) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1171471) (lf 1035941177416278150) (lf 3375473) (lf 1171471)) (node (lf 50031738707979) (lf 14832836821) (lf 16912711804) (lf 50031738707979)) (node (lf 8560118009301034123400) (lf 66528037642343) (lf 119860592590926) (lf 8560118009301034123400)) (node (lf 1396146674501730326) (lf 1693419988130267192) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 113811198828687) (lf 129206375243915) (lf 3408255) (lf 113811198828687)) (node (lf 120409073868939) (lf 136903762026649) (lf 16912728188) (lf 120409073868939)) (node (lf 11879686315) (lf 62129722712141) (lf 15369715802) (lf 11879686315)) (node (lf 33539064487979) (lf 3162371) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 1543626759) (lf 139100906021021) (lf 3522863) (lf 1543626759)) (node (lf 117108257235091) (lf 113813078204559) (lf 16644178040) (lf 117108257235091)) (node (lf 319523) (lf 139103053652125) (lf 119858445107246) (lf 319523)) (node (lf 7583703081) (lf 132506722107568) (lf 7583703081) (lf 7583703081))) (node (node (lf 13624254603) (lf 1745101) (lf 3260743) (lf 13624254603)) (node (lf 118208171532423) (lf 12470404363979179180050) (lf 1335452) (lf 118208171532423)) (node (lf 30239724216359) (lf 958565) (lf 119859250413626) (lf 30239724216359)) (node (lf 8929043885775664726162) (lf 2040051) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 113809185431691) (lf 14564335817) (lf 3391859) (lf 113809185431691)) (node (lf 120407194837147) (lf 9003002018649834406036) (lf 12215107638) (lf 120407194837147)) (node (lf 32438747488267) (lf 9150634525732254580904) (lf 133054732320846) (lf 32438747488267)) (node (lf 3825655849) (lf 1121530463204868280) (lf 3825655849) (lf 3825655849))) (node (node (lf 114908697059469) (lf 129207314768011) (lf 1245328) (lf 114908697059469)) (node (lf 103914386186381) (lf 121510733439179) (lf 13825761358) (lf 103914386186381)) (node (lf 15906250925) (lf 139104396091627) (lf 133055537627226) (lf 15906250925)) (node (lf 1414162721943142426) (lf 3350935) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 10134610055) (lf 4094107697) (lf 3473719) (lf 10134610055)) (node (lf 954862087519248530) (lf 113813011087502) (lf 1335448) (lf 954862087519248530)) (node (lf 1400995) (lf 761945) (lf 12214362166) (lf 1400995)) (node (lf 132503030833297) (lf 1666395641519816754) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11476885643) (lf 1630279) (lf 3162467) (lf 11476885643)) (node (lf 119309428007061) (lf 120410953375891) (lf 13825704014) (lf 119309428007061)) (node (lf 96218610196615) (lf 2007269) (lf 136351925076026) (lf 96218610196615)) (node (lf 12685090997) (lf 1990887) (lf 12685090997) (lf 12685090997))) (node (node (lf 96217938927759) (lf 8560262142083443769480) (lf 3449251) (lf 96217938927759)) (node (lf 120407060603019) (lf 14430036119) (lf 14631026778) (lf 120407060603019)) (node (lf 102816082649227) (lf 1630361895557480490) (lf 1753189) (lf 102816082649227)) (node (lf 101717107974297) (lf 1711436585662906428) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 936845489248256136) (lf 1053962173398212746) (lf 11678122030) (lf 936845489248256136)) (node (lf 846763051944411276) (lf 120960977617050) (lf 1876131) (lf 846763051944411276)) (node (lf 26941189349415) (lf 139104396091565) (lf 16242221170) (lf 26941189349415)) (node (lf 103366643761306) (lf 3547567) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 8389107771) (lf 3178789) (lf 1138823)) (node (lf 10403111059) (lf 14027432077) (lf 1753232) (lf 10403111059)) (node (lf 87421577519247) (lf 8389369947) (lf 16644333688) (lf 87421577519247)) (node (lf 96768768688270) (lf 1657386792527724592) (lf 136355683172466) (lf 96768768688270))) (node (node (lf 7305658333200028598407) (lf 614467) (lf 3473723) (lf 7305658333200028598407)) (node (lf 87421443301511) (lf 114912858284177) (lf 14630977626) (lf 87421443301511)) (node (lf 1482921) (lf 106994141352965631956762658) (lf 126456051843126) (lf 1482921)) (node (lf 32439284424723) (lf 66528306159701) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 112709673787531) (lf 127008023060679) (lf 3391851) (lf 112709673787531)) (node (lf 972878684850651272) (lf 14564368595) (lf 15704752234) (lf 972878684850651272)) (node (lf 12416589993) (lf 1612345298024710182) (lf 16107044931) (lf 12416589993)) (node (lf 1499191) (lf 1761463) (lf 1499191) (lf 1499191))) (node (node (lf 113811198697611) (lf 113813212455051) (lf 3539325) (lf 113811198697611)) (node (lf 120407194820747) (lf 119311441764505) (lf 16107421808) (lf 120407194820747)) (node (lf 8633913990596238000266) (lf 129207784521898) (lf 16242098290) (lf 8633913990596238000266)) (node (lf 1116994424628740248) (lf 139104060407996) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 1335435) (lf 139100906021045) (lf 3408175) (lf 1335435)) (node (lf 14161240211) (lf 12322848423588720623686) (lf 15704653930) (lf 14161240211)) (node (lf 10671571086) (lf 121510733389981) (lf 11677491246) (lf 10671571086)) (node (lf 3288719405) (lf 132506990739664) (lf 3288719405) (lf 3288719405))) (node (node (lf 110512261177481) (lf 1679561) (lf 3547567) (lf 110512261177481)) (node (lf 118209782161559) (lf 1080978823360118984) (lf 16241590386) (lf 118209782161559)) (node (lf 1876149) (lf 827491) (lf 12482797626) (lf 1876149)) (node (lf 102816485367955) (lf 112434676557187076642734132) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 43433863536647) (lf 7047028807) (lf 3457393) (lf 43433863536647)) (node (lf 87421711769747) (lf 16443449557) (lf 1294371) (lf 87421711769747)) (node (lf 1400875) (lf 66527500754985) (lf 15369617486) (lf 1400875)) (node (lf 1396146124410372118) (lf 1693419988130136120) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 6420178585566483398790) (lf 129207314800843) (lf 3441023) (lf 6420178585566483398790)) (node (lf 8043618172539877081226) (lf 136903761928345) (lf 11678277678) (lf 8043618172539877081226)) (node (lf 12684992683) (lf 62129722712109) (lf 126458467762266) (lf 12684992683)) (node (lf 1414163272303001642) (lf 3187075) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 4764917767) (lf 139100905971869) (lf 3359031) (lf 4764917767)) (node (lf 99516339658901) (lf 114363102478534) (lf 16912613500) (lf 99516339658901)) (node (lf 352291) (lf 778331) (lf 126455514972206) (lf 352291)) (node (lf 97318524526737) (lf 1085497268139327664) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 10403045515) (lf 1876173) (lf 3457359) (lf 10403045515)) (node (lf 7896026205551422750854) (lf 120410953392339) (lf 11678220334) (lf 7896026205551422750854)) (node (lf 56628540153895) (lf 1876195) (lf 126456320278586) (lf 56628540153895)) (node (lf 12416622771) (lf 2040039) (lf 12416622771) (lf 12416622771))) (node (node (lf 87420906365063) (lf 15638077641) (lf 3424627) (lf 87420906365063)) (node (lf 102814874558611) (lf 14564384967) (lf 12483543098) (lf 102814874558611)) (node (lf 58827831894059) (lf 1925227) (lf 136353267253326) (lf 58827831894059)) (node (lf 8120639543) (lf 2072701) (lf 8120639543) (lf 8120639543))) (node (node (lf 792713258540826760) (lf 981897982156300426) (lf 1278096) (lf 792713258540826760)) (node (lf 121506572230797) (lf 121510733373595) (lf 1753123) (lf 121506572230797)) (node (lf 12684992653) (lf 139104127639757) (lf 136354072559706) (lf 12684992653)) (node (lf 103916399583387) (lf 3416479) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208351879) (lf 499769) (lf 3522871) (lf 11208351879)) (node (lf 1237015) (lf 1712209) (lf 11678187566) (lf 1237015)) (node (lf 1466531) (lf 729169) (lf 113261912113206) (lf 1466531)) (node (lf 132503030800529) (lf 1666395090623021106) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13624369291) (lf 56630151028807) (lf 3408231) (lf 13624369291)) (node (lf 828746454143238280) (lf 133605361344659) (lf 1753244) (lf 828746454143238280)) (node (lf 8486322024707362447522) (lf 1892455) (lf 13825065027) (lf 8486322024707362447522)) (node (lf 12416622741) (lf 1990871) (lf 12416622741) (lf 12416622741))) (node (node (lf 113810124972175) (lf 1663051) (lf 3187075) (lf 113810124972175)) (node (lf 120409073885339) (lf 972895731106496662) (lf 1294437) (lf 120409073885339)) (node (lf 129205167055019) (lf 130307900137643) (lf 1876182) (lf 129205167055019)) (node (lf 101717107875993) (lf 1711436585126035516) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 936845489248239752) (lf 14027432139) (lf 12214992950) (lf 936845489248239752)) (node (lf 990878240020267148) (lf 120960977551514) (lf 15435874339) (lf 990878240020267148)) (node (lf 1360113478899417126) (lf 8855504637150434525356) (lf 16644874360) (lf 1360113478899417126)) (node (lf 102816283967642) (lf 3383707) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 8389107765) (lf 3309861) (lf 1204359)) (node (lf 12013723795) (lf 15906611405) (lf 14630912090) (lf 12013723795)) (node (lf 87421510402190) (lf 139103053766869) (lf 16912769148) (lf 87421510402190)) (node (lf 96768768655502) (lf 1657386792259289136) (lf 138555109113976) (lf 96768768655502))) (node (node (lf 84122371432583) (lf 680003) (lf 3522875) (lf 84122371432583)) (node (lf 100615985504407) (lf 132505178595473) (lf 1876120) (lf 100615985504407)) (node (lf 1876137) (lf 106994141370980030466244642) (lf 128655075131446) (lf 1876137)) (node (lf 63225878470707) (lf 66528306159669) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 95118293082253) (lf 118210990497927) (lf 3441003) (lf 95118293082253)) (node (lf 1269787) (lf 14832804051) (lf 16107405424) (lf 1269787)) (node (lf 15637815465) (lf 15504007367) (lf 16643981379) (lf 15637815465)) (node (lf 1396146674501828646) (lf 2039929) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 96217938911367) (lf 129207314784459) (lf 3359103) (lf 96217938911367)) (node (lf 120409073901723) (lf 119311441666201) (lf 16241639538) (lf 120409073901723)) (node (lf 8633913991695749628042) (lf 1941613) (lf 16644751480) (lf 8633913991695749628042)) (node (lf 1116994424628641944) (lf 1139544861982818492) (lf 1116994424628641944) (lf 1116994424628641944)))) (node (node (node (lf 1335443) (lf 103916399599773) (lf 3440943) (lf 1335443)) (node (lf 7748434236364146507923) (lf 114912858300615) (lf 16107307120) (lf 7748434236364146507923)) (node (lf 10671538318) (lf 139103053766813) (lf 113261375242286) (lf 10671538318)) (node (lf 3288719401) (lf 132506990739632) (lf 3288719401) (lf 3288719401))) (node (node (lf 5033385995) (lf 1745097) (lf 3293509) (lf 5033385995)) (node (lf 100615985488019) (lf 1728595) (lf 16644243576) (lf 100615985488019)) (node (lf 1026919682631073954) (lf 860261) (lf 113262180548666) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 9298276040563618513076) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 87420906365067) (lf 14027399367) (lf 3482023) (lf 87420906365067)) (node (lf 87421711769739) (lf 16443482325) (lf 1335454) (lf 87421711769739)) (node (lf 32438747504683) (lf 66528037642281) (lf 126457662455886) (lf 32438747504683)) (node (lf 1515577) (lf 1693419987324829752) (lf 1515577) (lf 1515577))) (node (node (lf 7600842263877932630150) (lf 120410416439435) (lf 3473791) (lf 7600842263877932630150)) (node (lf 86322065875085) (lf 1117012018962530504) (lf 12215148598) (lf 86322065875085)) (node (lf 15906218155) (lf 68727060930637) (lf 128657491050586) (lf 15906218155)) (node (lf 1414163272303001626) (lf 3285391) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 9597689991) (lf 139100905906333) (lf 3408183) (lf 9597689991)) (node (lf 117108525703317) (lf 114363102478478) (lf 1278104) (lf 117108525703317)) (node (lf 811043) (lf 778319) (lf 133052584837166) (lf 811043)) (node (lf 97318524493969) (lf 1990771) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476787339) (lf 1876181) (lf 3293523) (lf 11476787339)) (node (lf 84122774184073) (lf 118211795902611) (lf 12215091254) (lf 84122774184073)) (node (lf 30239724199943) (lf 1908965) (lf 128655343566906) (lf 30239724199943)) (node (lf 12685058227) (lf 2040023) (lf 12685058227) (lf 12685058227))) (node (node (lf 96216999387271) (lf 14027399305) (lf 3342709) (lf 96216999387271)) (node (lf 120407060603027) (lf 14430134471) (lf 13825720398) (lf 120407060603027)) (node (lf 58827026554891) (lf 1630362445917470794) (lf 138552290541646) (lf 58827026554891)) (node (lf 66524279136297) (lf 1711436585663037532) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 936828446616682632) (lf 1053955576194228362) (lf 1294480) (lf 936828446616682632)) (node (lf 121506572181645) (lf 120410684874907) (lf 1753251) (lf 121506572181645)) (node (lf 15906349229) (lf 139104127639725) (lf 138553095848026) (lf 15906349229)) (node (lf 103366643826858) (lf 3449251) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13355835527) (lf 466993) (lf 3359035) (lf 13355835527)) (node (lf 152833659912198) (lf 7583965263) (lf 12215058486) (lf 152833659912198)) (node (lf 1859747) (lf 1859683) (lf 14362787894) (lf 1859747)) (node (lf 1466419) (lf 16309313747) (lf 1466419) (lf 1466419))) (node (node (lf 13624500363) (lf 56630151012359) (lf 3424615) (lf 13624500363)) (node (lf 972861642219094152) (lf 1089988771796639890) (lf 14631010394) (lf 972861642219094152)) (node (lf 8486322021408760414342) (lf 1612345848116297798) (lf 1753155) (lf 8486322021408760414342)) (node (lf 16443187381) (lf 1990839) (lf 16443187381) (lf 16443187381))) (node (node (lf 113811198713999) (lf 58829979639883) (lf 3375485) (lf 113811198713999)) (node (lf 102815008776339) (lf 1777753) (lf 1876126) (lf 102815008776339)) (node (lf 129205167022219) (lf 129758144512202) (lf 15436791910) (lf 129205167022219)) (node (lf 136901614182553) (lf 139104597410012) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1812127763) (lf 14832738507) (lf 12483428410) (lf 1812127763)) (node (lf 990895282651873428) (lf 990912328639266970) (lf 15436374118) (lf 990895282651873428)) (node (lf 1360113478899384334) (lf 9298240007367613317292) (lf 133056342933606) (lf 1360113478899384334)) (node (lf 1548349) (lf 3162391) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1335431) (lf 8389107757) (lf 3326245) (lf 1335431)) (node (lf 14161207443) (lf 8707854109071898132620) (lf 1876112) (lf 14161207443)) (node (lf 87421510402190) (lf 121510733455517) (lf 100067235512366) (lf 87421510402190)) (node (lf 96218677297294) (lf 132507057856689) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 92919001391241) (lf 811075) (lf 3375425) (lf 92919001391241)) (node (lf 118208171548823) (lf 132505178579089) (lf 15704719466) (lf 118208171548823)) (node (lf 1482925) (lf 133606435250403) (lf 131953610063926) (lf 1482925)) (node (lf 63225610002451) (lf 68727597867093) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 112710479126669) (lf 118211393151111) (lf 3457387) (lf 112710479126669)) (node (lf 50031738707987) (lf 14295916693) (lf 16241623154) (lf 50031738707987)) (node (lf 15637881001) (lf 1908841) (lf 14362984526) (lf 15637881001)) (node (lf 1396146674501828630) (lf 1693419988130267224) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 113810124955783) (lf 120410282221707) (lf 3383707) (lf 113810124955783)) (node (lf 120409073868947) (lf 136903762043033) (lf 16644292728) (lf 120409073868947)) (node (lf 7315267629) (lf 68727060930667) (lf 16913186940) (lf 7315267629)) (node (lf 1531963) (lf 3129438) (lf 1531963) (lf 1531963)))) (node (node (node (lf 89070240874630) (lf 139100906021037) (lf 3457327) (lf 89070240874630)) (node (lf 86321931657363) (lf 114912858300559) (lf 16241524850) (lf 86321931657363)) (node (lf 87421510402190) (lf 139103053717661) (lf 14362722350) (lf 87421510402190)) (node (lf 7583703087) (lf 132506990543024) (lf 7583703087) (lf 7583703087))) (node (node (lf 11476770955) (lf 1876169) (lf 3342661) (lf 11476770955)) (node (lf 118208171532435) (lf 63228026183699) (lf 1294492) (lf 118208171532435)) (node (lf 1368103) (lf 893029) (lf 14362820666) (lf 1368103)) (node (lf 133603213631667) (lf 9150688575524852891828) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96216999387275) (lf 14564270279) (lf 3359091) (lf 96216999387275)) (node (lf 102815008792731) (lf 14832803989) (lf 11678236718) (lf 102815008792731)) (node (lf 58827026571307) (lf 132506789159081) (lf 128656685744206) (lf 58827026571307)) (node (lf 3825655861) (lf 136905641107641) (lf 3825655861) (lf 3825655861))) (node (node (lf 7600842271574514024582) (lf 129206509461643) (lf 3539327) (lf 7600842271574514024582)) (node (lf 121506572230805) (lf 977398781112287384) (lf 12483584058) (lf 121506572230805)) (node (lf 12685025453) (lf 68727060930605) (lf 131956025983066) (lf 12685025453)) (node (lf 1414163272302936090) (lf 3293443) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 10134560903) (lf 1135011022429913260) (lf 3424567) (lf 10134560903)) (node (lf 810733705035423890) (lf 114363102445710) (lf 1294488) (lf 810733705035423890)) (node (lf 1368227) (lf 778333) (lf 102266795671606) (lf 1368227)) (node (lf 132503030849681) (lf 1666395641519816786) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624270987) (lf 125358554317000) (lf 3318163) (lf 13624270987)) (node (lf 119309428007063) (lf 133605361361107) (lf 12483526714) (lf 119309428007063)) (node (lf 56628540203047) (lf 1941733) (lf 133053390143546) (lf 56628540203047)) (node (lf 16443154611) (lf 2039991) (lf 16443154611) (lf 16443154611))) (node (node (lf 113809185431687) (lf 15638143177) (lf 3375481) (lf 113809185431687)) (node (lf 102814874558603) (lf 14430134423) (lf 1753246) (lf 102814874558603)) (node (lf 102815948431499) (lf 1630362445917274154) (lf 14631485530) (lf 102815948431499)) (node (lf 8120639529) (lf 1711436585663037500) (lf 8120639529) (lf 8120639529))) (node (node (lf 936845489248256140) (lf 1053962173263995018) (lf 1335440) (lf 936845489248256140)) (node (lf 121508719730837) (lf 120960977617098) (lf 14631067738) (lf 121508719730837)) (node (lf 1433647) (lf 139104396091597) (lf 15436914790) (lf 1433647)) (node (lf 103366643826842) (lf 3482023) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11208417415) (lf 175925887434800) (lf 3391803) (lf 11208417415)) (node (lf 87421443301523) (lf 114912858316945) (lf 13825671246) (lf 87421443301523)) (node (lf 10773348927599370633250) (lf 63229100089443) (lf 119858981978166) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 2007157) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 7453250302387237781643) (lf 12027628456416746422278) (lf 3457383) (lf 7453250302387237781643)) (node (lf 972878684850667668) (lf 1089990970819895442) (lf 1876124) (lf 972878684850667668)) (node (lf 11879653543) (lf 1612345848116297766) (lf 15435874371) (lf 11879653543)) (node (lf 12685058197) (lf 1892567) (lf 12685058197) (lf 12685058197))) (node (node (lf 96217938911371) (lf 120410416455883) (lf 3391869) (lf 96217938911371)) (node (lf 120407194820755) (lf 8120901717) (lf 15436333158) (lf 120407194820755)) (node (lf 6862972516324592599178) (lf 129758144512170) (lf 15705227370) (lf 6862972516324592599178)) (node (lf 833265998702641304) (lf 139104597409980) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 5570224147) (lf 15906480331) (lf 1179715) (lf 5570224147)) (node (lf 990895282651873420) (lf 120410617757850) (lf 15704809578) (lf 990895282651873420)) (node (lf 1360112928808026126) (lf 1657386792527921232) (lf 138553901154406) (lf 1360112928808026126)) (node (lf 4094124085) (lf 3277079) (lf 4094124085) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def p2088985 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa145c3150515 0x8da088c111022a 0x1164206458784a2 0x162e14f82948b13) (w 0xfe4214458d80ba 0x163e17282368853 0xf9a2c8c349078d 0x115c2c9c3fb08ca)) (q (w 0x10b421b84048b2b 0xf2a216c229023e 0xfdc21f43cb8b2a 0x16662ca85908b2f) (w 0x112213dc27b0b0d 0xe14232c46508ce 0x8da2cdc34907ce 0x8a2cec29f0546))) (q (q (w 0x5ea011c28f04aa 0x52c0fc4255826e 0xf9c1fc846e8b3f 0x133c0ad84d28b43) (w 0x1696051810c8b47 0x13622d3c3130aad 0x74c0e245a98626 0x16b6101821e8b57)) (q (w 0x16be0b5816d07bd 0x143c2d8c0a70211 0x29c28e45b3899e 0x3a2dac109014a) (w 0x16e602f85b789ea 0x3a219c44d0865 0x107a2ddc0d501b2 0x13dc00745bd88c2)))) (q (q (q (w 0x17062d885a68b7f 0x3a2e1c505001d 0xae400745c589de 0x11ae23583e68b8f) (w 0xbea2d0c5a10835 0x163a2e4c30904be 0x1a42a4458f85c6 0x1842a445118a22)) (q (w 0x18400745cb8b7e 0x173618a84f50a8e 0x143a2e3c5c705fd 0x3a2e7c54700d2) (w 0x174611b84f989f2 0x15a22e9c0e3001d 0xc4c2ba45698626 0xcdc19c83dc8aeb))) (q (q (w 0x175e276800e8bab 0xf9c207844d08d9 0x10422ecc17d081f 0x74c2b2441187f2) (w 0xc2411b45db8a3a 0x177e230845e8bbb 0x101a2f0c069021d 0x4221f8c11f07e2)) (q (w 0x178e06e8407813e 0x1796030805f0a19 0x39407080dd0b7d 0x17a60ad81808bcf) (w 0x17ae07080dd001d 0x105a193c32706bd 0x3dc04c45898b12 0x1aa04cc1bf059e))))) (q (q (q (q (w 0x1ae14b8293006e 0xd0207bc26d05ed 0x13ac00741bf8692 0x17b6278800e859f) (w 0x17be272831f09c1 0xbb6117823505d9 0x95e12882570721 0x1102225c3f70895)) (q (w 0x119e22b844188ce 0x42c051809f0ba5 0x54c0f745f1821a 0x79409181e28be7) (w 0x7e404481b083c7 0x1164229408983ea 0xbc01a807283cb 0x17d613e8274805f))) (q (q (w 0x144403482f905fe 0xb5414c45f782ee 0xc542d484d505fe 0x17ee06884ba8bf3) (w 0x120a2fec067001d 0x2bc08445ff80b6 0x180e2c782da8c03 0x28417f825f0522)) (q (w 0xd241bf46058572 0x138c224860786ce 0x8dc22782a107f6 0xa6c15682b3072e) (w 0x91c054829705b6 0x163c1dd84e50742 0x182e02b84748c13 0x125a306c31509aa)))) (q (q (q (w 0x91c14c825f0c12 0x1172304c31509aa 0xf541aa84418882 0xa5c15084e306ce) (w 0xc0418382370482 0x97c00782b905f2 0x16ec2fc825b04da 0x133426e85a90c12)) (q (w 0xefc26f831509aa 0x135c1dd84e50742 0x3c30284968c13 0x183e18a84d504da) (w 0x8dc150860709c5 0x1aa303c2810536 0xfec224860705aa 0x3c227805100c6))) (q (q (w 0xab415c82b3072e 0x16ec30782ff05f6 0x13941d0831509aa 0x118420a406b8776) (w 0x182c035460788a2 0x133426e85a90c12 0xefc26f831509aa 0x91c14c406b89ae)) (q (w 0x51e0a382588c13 0x17d2307c4570799 0x7ec17f82f9006a 0x694156852d01ca) (w 0x17d61cc8397033a 0x184605880af001d 0x184e17f810f04da 0x185624783bb0905)))))) (q (q (q (q (q (w 0x185e1df83bb0af9 0x185c2ae83b90ac5 0x20c05885d28c2f 0x184a2e9c10d0216) (w 0x1282309c10f05ae 0x17c62d384f50be2 0x16240e2461989ae 0x6940a9817f0b13)) (q (w 0x17fe2ff85468c37 0x58230ec4d7062a 0x7dc0fd861f82d6 0x18403385eb0c43) (w 0x7ec01a861e8bd7 0x116c1f4461f83ee 0x188e08f80010806 0x2720a7c14f02aa))) (q (q (w 0x8fc21883ed07fe 0xd0c110824b0026 0x105c21e81c9067e 0xc7c18a840d07ea) (w 0x134c02d847c82ab 0x14c242423f8a5a 0x3a125c0e50bce 0x135423a80e700ae)) (q (w 0xcc12585a9099a 0xc54189823f03f6 0x69c0aa817f0296 0x5560ce80490c36) (w 0x13942a8805b0c29 0x14d20aac31502aa 0x6942a784e10bd6 0x55427f8581062a)))) (q (q (q (w 0x18720aac19d02ee 0x5560aa824b8776 0x4221f6c28f0721 0x46c0da81b1010a) (w 0x19c2f381fb03f2 0xe8418f85f487ff 0x154c2aa85510a92 0x70c2ff83b507fe)) (q (w 0x52c20a83f308a2 0x5fc12583150626 0x71420b83f5081a 0x122a1ffc04902aa) (w 0x10c618a854f00b6 0x10c40a983ff047d 0x105c1fa840d02fe 0xc540248155038a))) (q (q (w 0xffe1d084e6847f 0x17bc27283b50732 0x92c11f84d709d2 0x71420a83f308a2) (w 0x1ac257415582aa 0xed427484e109ce 0x1184228406b89ae 0xeec2f7806a847f)) (q (w 0xae42fb406b89ae 0x143403285ed01be 0x1802125c5e50a22 0x13ac007847d81be) (w 0x1794125806900ce 0xc542e7824b8a22 0x554035c06b0626 0xe6430381c682ab))))) (q (q (q (q (w 0x55409b806a8a6b 0x137c02d848880d7 0x187418a83bf0a9a 0xecc2b2406b80d6) (w 0x185c2b3855d0742 0x134402d847a82ab 0xc5403583c30a36 0x17ae0a9817e8bcb)) (q (w 0x37c2f6c0ad0211 0x147403080670b6e 0x17942d384d70a8e 0x72a035c06b062a) (w 0x15722f2c3990c0e 0x18121d9c3b3076a 0x19c030800f01be 0x15ec2a98503095a))) (q (q (w 0x74c2b984e70aca 0xffe1ff84e8895b 0xed42bdc5ff09ad 0x1ac1898315095a) (w 0x37c302849c80d7 0x146c0338061001e 0x148427684d10a3e 0xc54035857b0786)) (q (w 0xfa4000406b8626 0x69430b43e987d6 0x15ee0b4816287d7 0x6122fac4610815) (w 0x18622fbc1870af6 0x4640c345ff80d6 0x17de2fb8605822e 0x17fc03586050ba5)))) (q (q (q (w 0x4ee08b813a8c0f 0x174a258c4b1001d 0x37c06884b1000e 0x18562ff806b01c6) (w 0xe8427781a50bc9 0x13ac0fd8137063e 0x13fc27684fd0a02 0x46408d85030a0a)) (q (w 0x185408786130136 0xed41e1806b0c0e 0x14162ff83bb077e 0x15422f2c3150971) (w 0xc5428d4607862a 0x154e18a85528c27 0x42a2aac3150aa9 0x18662f2861581a2))) (q (q (w 0x1862312c03d05fd 0x1522282c06b0a0a 0x7ea2a4c313062a 0xa642df819d007a) (w 0xb6405880af0a6a 0x147c067810f0136 0x18661dd85710786 0xfd4062842103d9)) (q (w 0xe6404d8453021e 0x14c40d282030a6a 0xe840e984bd0c32 0x15ac2b88573063e) (w 0xf0c189856d0a3e 0x15241dd83bf076a 0x17fc03585050aea 0xf6422083588a0b))))))) (q (q (q (q (q (q (w 0x7dc0fd81fd0296 0xd640fe859e8883 0xfd422e844507b2 0xe64227845307f6) (w 0xc0412d8441033a 0x125a220c2f905fe 0xa6412f85358b1e 0x135426e85a905a6)) (q (w 0x36c25742d3862a 0x36e0d284d30882 0x4bc09b8187099d 0x26c11c82da8883) (w 0x105421d81cb0686 0xe6422883f30882 0xe841e184d101b6 0xeec27283b509ce))) (q (q (w 0x91c2dd84ae8877 0xd6412d82990bf2 0x16a4222843b0296 0x13541df84df099a) (w 0xe62169c2d3062a 0xb4c1fa845301b6 0xe841e184d10b52 0xeec27283b509ce)) (q (w 0xd541b384e281b7 0xfd411b84450542 0xa5c229825b04be 0xb5415983970532) (w 0x13941d080db055a 0x135427484e109ce 0x137426f85ef062a 0xefc1dd85050b52)))) (q (q (q (w 0x1ae03585ff076a 0xe8422e831707a9 0x139427483b509ce 0x16a4135835d06ca) (w 0x1334194831509aa 0x135c1df83bb09ba 0xa8411b40db80d6 0xacc142829306fa)) (q (w 0xb4e17f82fb05aa 0x5fa18bc1a503e1 0xc5c2d18397826e 0x36c1fd8409083a) (w 0x137c1e184d10092 0xb4c062814b09ca 0xca41ae836302da 0x9ac1df83bb099a))) (q (q (w 0x137418a84d500d6 0x109206dc4d70b52 0x118c18b83f987f2 0xc0407383d509a6) (w 0xb5412382f7001e 0x31406d80390532 0xd940b6814b05a6 0x13941ae83630742)) (q (w 0x9ac19484d109ce 0xf0c1da83bf0776 0x137426684d509d2 0xc5403584d70b52) (w 0xa6412384ba81b7 0x10961d083d88813 0x34400784090971 0x102606d831501be))))) (q (q (q (q (w 0x91c2df80cb0979 0x10242d385490532 0x432204c0db0626 0x12f406585bf0162) (w 0x10ee06d83130b4e 0x9ac220c0d10971 0x1ac01c84090876 0x102608c80db062a)) (q (w 0x1026204810b01b5 0x12428883970ad5 0xc5418984ac8877 0x19c2e34445876a) (w 0x26c084446384d6 0x10540d28445038e 0x36c20f83f30812 0x194033850c882b))) (q (q (w 0x46420a80df001e 0x10241df843b006a 0x52c20f83f30816 0x105606d8313062a) (w 0x5b4194826b06b9 0x4dc0af85770a9a 0x10ec20a817702fe 0xc54189806b077e)) (q (w 0xe540a5811901b6 0x107c1f9840b03ce 0x105620480350092 0x5b41cc831d06b9) (w 0x4dc135815f02aa 0x173c2a3817702fe 0x36c18a806b0b4e 0x6940f3814b0232)))) (q (q (q (w 0x114c20f83f30816 0xd4024842107ea 0x16c424f44098812 0x102221dc4630843) (w 0x80c2aa4409882a 0x464035803508c6 0x1894007441581b6 0x2c4057844585ae)) (q (w 0x46406d8415021e 0x10541018574882b 0x10541018566882b 0x102418b81eb018a) (w 0x422204c14b034a 0xb1415e8087810e 0x9ac07282ff05f6 0x1ac2d385470a5e))) (q (q (w 0x180420ac0db062a 0x114e06d83950812 0x1ac08780350875 0xe542048415062a) (w 0x111221dc0db0232 0x1054229843b0162 0x36c08c83950812 0x9ac03386088877)) (q (w 0xe406f852d001e 0xc54035843b01ca 0xe54204841501b6 0x33c25e443b8232) (w 0x170425144458626 0x102421d8531088a 0x147a204c0db0626 0x182221dc5a70786)))))) (q (q (q (q (q (w 0x37c0af800f00d2 0x5b416980e50072 0xb4e194826b06ba 0xf0c1df85210a36) (w 0xe542fd84538232 0x102421d831501b6 0x57a231c06b0626 0xaf400480ad0bc2)) (q (w 0x118c17f82fb058a 0xf04194835d02da 0x105428e826b03ce 0x10ec229855b0a8e) (w 0xc4c03583950812 0x2b608c80db062a 0xa8414a80670b99 0x5b4142837d046e))) (q (q (w 0xaec15b839d06ba 0x1ac13582ff05f6 0x156c2a385630bf6 0x79e05680db062a) (w 0xeec2a8857905a5 0x36c18a806b03ce 0x2b430b833b0232 0x169c1dd857083cf)) (q (w 0xc4c05681e70577 0x9ac1948362815b 0x79e2a885790a02 0xd8c1ce85fb05fd) (w 0x79c1dd854704d6 0x1ac30b833b0576 0x2b406d83150626 0x117418083d483cf)))) (q (q (q (w 0x113c06f83fb05f6 0x69403383990b9a 0xd140aa851d0532 0xca41b2833b0782) (w 0x9ac1b18361063a 0x13d42b38547082a 0x2b418a806b0ab6 0x55606d81e7072a)) (q (w 0xaf608e83330651 0xb1613583150841 0x5541df82bd06c6 0x1ac056839501b6) (w 0xd8c135844103ce 0x1ac0aa83bf057a 0xe5405680db062a 0x80c0f6415583ce))) (q (q (w 0x31422e83fb083a 0xc4c2228531034a 0xd1610183d685a7 0xe84222853105a6) (w 0x42418983b50ae6 0xd8c1b2826f0c22 0x10ec1df832906be 0x15a42ba854909ee)) (q (w 0x79c1ca81550b4e 0x1ac18980db015a 0x169c135854680d7 0xd2430740ad862a) (w 0x556308810881b7 0xd7a0f3c2c50159 0xe442b742c586e2 0x5f41a383490312))))) (q (q (q (q (w 0xfd422b840d079a 0xb4e209841707f6 0x9bc18984f702a9 0x55605681e70a92) (w 0x9ac0f3c31509a9 0x56c0c1437d8b52 0x22c30184a2873b 0x19c14885690b7e)) (q (w 0xec056826b04c2 0xf06189837d02aa 0x127c00a858f0181 0x152c13280df001e) (w 0x184408683c10a92 0xdf40aa803b015a 0x13da1e0c1cd062a 0xb4a1fac4f104d6))) (q (q (w 0x69416d81c505ba 0x16fc09b85310116 0x15cc2b585110bce 0xa3c148843b0576) (w 0xefc1da826b00ce 0x184408680490782 0xec189831507ea 0x2b61be80ad02aa)) (q (w 0xc5405684410a91 0x154a056c37d02aa 0x74c273415583a6 0x3a135c4d7076a) (w 0x39406f815f00ca 0x174c01a86110212 0xd8c1ae811906ea 0xa3e1dd83bf057a)))) (q (q (q (w 0xca2169c1a50735 0x179c0af437d823a 0x1844086806700d2 0x184201cc1190072) (w 0xe4085810900c2 0x15242d483130232 0xdf41ae837506c6 0x15a42d383bf0776)) (q (w 0x177201cc06b015a 0xc542a34069860a 0xbdc182823686eb 0xd7416a824106e6) (w 0xefc1dd837d0532 0x1ac26b84dd03ce 0x16da1e0c039015a 0xdd21fac2d90042))) (q (q (w 0xfd414c8375851e 0x42c08680e301be 0xe4056806b0782 0x2b41ba806a8783) (w 0x21c17f43758072 0x19c14785cd01be 0xe4056806b06ea 0x183400740878782)) (q (w 0x133401c82ff0572 0xdf41e08363006a 0x135c1df83bb09ba 0xf02147c0ad010e) (w 0x3a1bac0870c1a 0x94416d43f5899a 0x8dc12082930813 0x20c17b8305081b)))))))) (q (q (q (q (q (q (q (w 0xa3c1ba83f50572 0xd8c1ae803506e6 0x79c1df83bb06fa 0xf0404384d709ba) (w 0xe603580ad0072 0x21e09383af0b5d 0x49c2d782cb075d 0x39c041816305b6)) (q (w 0x2b615c83bb076a 0x16a4035830d095d 0x163c05082da851f 0xdf609b861a86eb) (w 0x97c1488375092d 0x135c15c81e709ba 0x1032148c5a907ea 0xbdc04183050612))) (q (q (w 0xfd415c829105fe 0x13742d484d700d6 0x6dc1f0429183ce 0x582044c1f50112) (w 0x6de1f1808902da 0xe6c1cb85f508a1 0x134c26781a502a6 0x17bc27084d109ca)) (q (w 0x103604381608783 0xa460f3860b0521 0x7e420ac20b0361 0xab41e084178c3e) (w 0xd4031803705fe 0x12414880090066 0x13342d4803900d6 0x137c1dd83c303ce)))) (q (q (q (w 0x222031c4d7077e 0xbc4310840d082a 0xacc14c826d05ea 0xed41e182d50572) (w 0x102414b40898776 0xc1404282370482 0x17240fd82f90362 0xdea148c3bb0786)) (q (w 0xebc11b83dd0542 0xb440548096855b 0x97c156853505b6 0x91c14b85a90532) (w 0x79c1da83bb00c6 0x135c035803909ba 0x5240c4821e812f 0x109c21f833f068e))) (q (q (w 0x104c20c83fb07ee 0x7c00b81c903c6 0xb2c16d809b0152 0xbcc156826b012e) (w 0x91c14c829704be 0x58414880e707ea 0x844105820f025a 0xeec2f783b503fa)) (q (w 0x133c1e184d1026e 0x18c04483bf09be 0x16a426e84cd03ce 0x5e035803909ae) (w 0xfd418280e705f1 0x97c1208247046e 0x135c0358295052e 0x18c0f384dd0b52))))) (q (q (q (q (w 0xb6c05483f4812f 0x97c146858f06ea 0x79c26e85a909ae 0x39c12383f48293) (w 0x16a426b82ff0532 0x1032073c06303ce 0x78e17c81f9060a 0x39c0f182f3036d)) (q (w 0xeec1da83c3002e 0x13340f380630112 0xe426b85a909ba 0x9b417f401780d6) (w 0x1ac044801701d2 0x13742d484d70072 0x5e03181e7099a 0xb54120806901ed))) (q (q (w 0x1a2044c26d0532 0x39e14c82f70482 0x90414b8149092d 0x97c0448305046e) (w 0x135c26e806301ce 0x3a60f385a900d6 0x108c0a4c44d088d 0x54c18b8359036f)) (q (w 0x31427284d303c7 0x39c12d80e905f2 0x79c26e85a900d6 0xeec1df84df0bde) (w 0x135c1e184d100c6 0x5c267803909c2 0x48409182ac802f 0xbc411b80230276)))) (q (q (q (w 0xa6414b83f504be 0xb5c16a82b90566 0xed41e18039002e 0x18c04483bb077e) (w 0x135c2d484dd03ce 0x7041ee401780d6 0xa84156837b07c6 0x5c41ee4023846e)) (q (w 0x49c04383af0306 0xbc4011c2970046 0xeec1da82d50566 0x90401140e984be) (w 0x8e1dd83b5046e 0x48e0b681710305 0xf8c0b5816f0305 0x7cc0c341238246))) (q (q (w 0x20c1fa801f0bee 0xf8c1ee82cb05b6 0x79c03180890072 0x5c03584d709ba) (w 0xb6a041c5a905f2 0x7cc00f83e10596 0x614056816307ea 0x20c1bd83890306)) (q (w 0xbe404484cd051a 0x16a412f802301d2 0xe426b84dd03ce 0x1ac03180170246) (w 0x4f409f8182803f 0x25c12385f702c6 0x1334091801f052e 0x3a404483bf0786)))))) (q (q (q (q (q (w 0x13740f38063002e 0x1ac01c84d70b52 0xb540734017851e 0x79c03180170532) (w 0x1ac26b85a909ba 0x7e18984f6802f 0x8e00b82d90219 0xf8c1ee81c1075d)) (q (w 0xbcc118806384fe 0x1ac2a482750a96 0xec1dd83b50072 0x8c413e80628107) (w 0xe4035856904ee 0x7b2031c3bb076a 0xfdc2848423034a 0x58c1c484470306))) (q (q (w 0xd940ba837b06aa 0xb2c1f083dd03fa 0x1c05882db04f6 0x5c07280c50072) (w 0xa5c12f806b0baa 0xbcc17a83150106 0x8c12d803b00c6 0x3c30282ce8113)) (q (w 0xec03180df0112 0x78c25b4089802e 0x34407280c50112 0x96c01d8063002e) (w 0xb6c2c784a68113 0x22404bc4ff0c22 0x1ac2ea80170072 0xbd418a808304be)))) (q (q (q (w 0x8c01d806305e6 0x111c0a983568113 0x108c0c183f70a26 0xdec0f681630712) (w 0xf740fe836502ea 0xb6c13d82cb07c2 0x13f42998611034a 0x3141df8039063e)) (q (w 0x1ac2ea801701ca 0xc54041829704be 0xec03182f305ea 0x25c044802304b6) (w 0x1ac2ea80170072 0xbd418a808304be 0x8c01d806305e6 0xd5c0db81ee8113))) (q (q (w 0xe240c1851502a6 0xd940ba837b02c6 0xb2c1f083dd03fa 0x14dc30882db04f6) (w 0xeec01c85810a02 0x175400b80e5018a 0x20c14b825f00d6 0x18c17982f5062a)) (q (w 0x25e011825b0076 0xfdc28384230be5 0x58c1c484470306 0xd940ba837b06aa) (w 0xb2c1f083dd03fa 0x184418f82db04f6 0x149427685230a2e 0x97c14b80970112))))) (q (q (q (q (w 0xbd42ea83150106 0xec03180e505e6 0x5c01c806b018a 0x96c01183bf0786) (w 0x20e189843a80c7 0x18e00b80630215 0xbfa044c4610885 0x179204bc10f05ae)) (q (w 0x152400b809701a2 0x17c401180630532 0xfe40f54023802e 0x25e30e802280c7) (w 0x14c2056c0170c02 0xc4c05680df0bce 0x17f2073c005002e 0x3a6276861300c2))) (q (q (w 0x43e1dd83c3082d 0x18408783150a59 0xe4035800f0066 0x7ea091c023002e) (w 0x46c00f84ef01ca 0xc4c2e5401f802e 0x4ee2a4828900ce 0x48c18a80670a59)) (q (w 0x48e00f8023002e 0x4ec09180e5021d 0x8c00b803900d6 0x5dc300801f803e) (w 0x7a087c017012e 0x39e04b817701ce 0x37c06e83130a61 0x52c0a980e68247)))) (q (q (q (w 0x8c00b80390862 0x4fe1b2838a81cf 0xaea0b8c3130ad5 0xfcc20f83170626) (w 0x5c404183970816 0x5c05680c501be 0x25c1df80230092 0x48c087408381ce)) (q (w 0xf8a041c0170106 0x5b404380ad859a 0x584094816b0b5e 0x1ac004800d0106) (w 0x25c1dd83b50072 0x49c0d8406b82ee 0x5940b080e50c3e 0xeec1e18119006a))) (q (q (w 0x3c033854e8107 0xc542a64087862a 0x181c0aa837d01bf 0x124043800f00ce) (w 0x3a41dd83bf076a 0x4ec041801f0786 0x5dc01c80170046 0xe5c09b8588810f)) (q (w 0x181c0d2815501be 0x8c024801700c2 0x1861dd83bf076a 0x13f428081d306f9) (w 0x184043850309fe 0x3a409d8083003e 0xe40bb80e700d6 0xf0c0118049002e))))))) (q (q (q (q (q (q (w 0x25c1dd83bf076a 0xc4c18a824a803f 0x5c01c8097003e 0x19c2d240178046) (w 0x8e0c7848c803f 0xa5201cc4590879 0x5141a840618066 0x8da035c38b071e)) (q (w 0x12640074083849e 0x67c0d18622810f 0x37e026810a812f 0xae092802b046d) (w 0x396184826505f5 0xca2073c3a10795 0x9d2074c3bb077e 0x43e17c82f70076))) (q (q (w 0x182091c36706a9 0x11a41f340618076 0x5162d081c68277 0xf9a082c04d0209) (w 0xa741bf415588da 0x596020803e82c3 0x117c0b5c4610275 0x8a20bac3d502e3)) (q (w 0xfe423741b1885e 0x106a0dbc3e703e2 0x11941f341c78856 0x79e1a4833c83c7) (w 0x3a0b5c16b083d 0x184408680cb00a6 0x133c2598479019a 0xb420f8c4eb0b66)))) (q (q (q (w 0x5ac0f641f3812a 0xd7401e827282d7 0xce41d741ed86be 0x57e08c815e83f7) (w 0x4f20b1c11902c5 0xce41d64117822e 0x82e19b837a827b 0x3a2107c1190af5)) (q (w 0xcc41d540e9823a 0x90611282b08453 0xc82123c1150645 0x454192424b822a) (w 0x44e089814e822b 0x47a000c3ef0001 0x101408f414f8806 0x93e23783e6823f))) (q (q (w 0xff212fc45b0871 0x10dc200426588b6 0x9b621b843484d7 0x3a000c4370001) (w 0x464007411d823a 0x46e08d800e8233 0x3a13ac4fd001d 0x13fc00742778a02)) (q (w 0x3e23b800e84f7 0x4b2003c0070259 0x34096400b8016 0x4b61138246801b) (w 0x452123c2270495 0xcac0964115844e 0x91e1958246825b 0xf2208ac32b0229))))) (q (q (q (q (w 0x115c1c083d70432 0x4ec2c9844b0bbe 0x164c213421982aa 0x78e0f183828497) (w 0x78a103c20707e1 0x5c41ec41e386ce 0xa361b881ec8513 0x48a147c0530219)) (q (w 0xe8418f859108ce 0xdbc1b6842c8247 0xf8c0e081fa8523 0xc4411b41c187ba) (w 0x7c424d4299861e 0x4fe1a3813e83e3 0xe3214ec22b03d9 0x41a129c38f04a6))) (q (q (w 0x35c0fc42a180a6 0x64410f42ad82ba 0xea41d3829103ae 0x8da0c8c3db07b2) (w 0x8da0ebc30b060e 0x161a148c2eb05d2 0x302158c2c90502 0xde41ef42b3804e)) (q (w 0x45412f814e8577 0xb3e02d810a8597 0xa52168c1d705f5 0x24404642d5806a) (w 0xd2c099833e8123 0x9be13782948267 0xa4a16cc2610b15 0x16541e6429384c2)))) (q (q (q (w 0x8c41bb81c085d3 0xbc6118820a85d7 0x143a179c0cb020d 0x164c06d41f183e2) (w 0xbd606585d681b7 0xbd2125c24b0b59 0x6340a742f5819a 0x9842c642ff8316)) (q (w 0x3400585d684c3 0x612182c0070a42 0x35417e430980aa 0xd7c13f827285fb) (w 0x1484182427386c6 0xb3c00f82f4860b 0x7e25a84d1093a 0xa5414b827d0105))) (q (q (w 0x3fc04081008107 0x4060a081168103 0xbe208bc16f071d 0x6941cc406980d2) (w 0x21400c811a8283 0x9f604780be810b 0x2be25080af010d 0x9d218ac0e30215)) (q (w 0x10440bd4317826e 0xc8e0d281c48643 0xbea12bc257046d 0xadc0344325861a) (w 0x9fc1b14069846e 0x103c0bf427f86be 0x18e031824e856f 0x19408643298406)))))) (q (q (q (q (q (w 0x2c1fa432b8146 0x137400684dd000e 0xf7c16681fa8663 0x2b40fd42cd87c6) (w 0xdc41c640ad827a 0xd2e0658600827b 0x19402c805f001d 0x42c01a81f880cb)) (q (w 0x2140fb435181c2 0x82a042c3510216 0x56c1b1420b850a 0xf7c10583e0850b) (w 0x4e609c83088417 0xc2602a804f07e9 0x9c417dc0d905f5 0x14402b83f486a3))) (q (q (w 0x6640cd833080af 0xd5e01480bc8663 0x8da1b1c3b509ad 0xc0c26c436f8552) (w 0xdde01d80ea86eb 0x135a1bdc3c30b6d 0x24c061437d8786 0x27c05185d68703)) (q (w 0x3a619980e8871b 0xe3202bc05b00ad 0x28c1474333814a 0x20e1648082871b) (w 0x58a19fc31f067d 0x58e1ad803d02da 0x16120b6c0cb0bd9 0x4221adc57f0692)))) (q (q (q (w 0xf40af4397814a 0x160a1d3c35f06ba 0x159a1d5c57d0692 0xd621d6c5630742) (w 0x2b415d43af84ba 0xffc27240ad86f2 0xf061a483c88577 0xaee1de83b70575)) (q (w 0x7ea1e4c1970305 0x7ee10582cd05e2 0x2ba0b8c1710849 0x1c08c40af8162) (w 0x2c007420b801a 0xbc6190824e859b 0xc8603e81a30395 0xf2e05080a90231))) (q (q (w 0xb2a1e6c0170b25 0xf6c0b383a10752 0x4ec2ef831907b2 0x816102820682cf) (w 0x42c103c0cd0b6d 0x33c04281088597 0xea60658406810b 0x5062b183ad0281)) (q (w 0xca21d6c0cd01bd 0xbca1eac14b002e 0xee42ae42f3813e 0xf6e00d810087b3) (w 0x4ea114c2c10451 0x5c12742c1802e 0x42c04f85b887bb 0xcac16543e38212))))) (q (q (q (q (w 0x32c2db42cb85e6 0xcac16583e300be 0xb2e06481b680bf 0xc8a02fc05f0941) (w 0x135a179c5630b42 0x81a02fc4bb00be 0x120c167838d0196 0x452103c4bb0942)) (q (w 0x4c0bf834302a6 0x97c132809d0022 0xc8c0cf81a305fe 0x45609b81c50392) (w 0x158c0a0816701cd 0x13cc2ac83530772 0x92c23581e50406 0x5062ae80170ace))) (q (q (w 0x157c0a983eb0651 0xe408a818d0282 0x93c20881c708d6 0x159c125855909e6) (w 0x143c2b285db002e 0x506297851d00be 0x155c0d180c702d5 0x12c0a7861507d2)) (q (w 0x73c0a8814d0092 0x92c0bd817d03a2 0x80c27985590a7a 0x12e1278411026e) (w 0x12ec025821d0229 0x71c20884f30ab2 0x151c2358039049e 0x5aa025c55d040e)))) (q (q (q (w 0x93c0e381a30642 0x12c19d83b2818f 0x14bc00b81410ace 0x135c02f850f0a3a) (w 0x75409881c48097 0x18e0a980628283 0xe40b3c115043d 0x11ac2148411038e)) (q (w 0x394034416b849e 0x12ec1b880d104a6 0x87c0c4818f0ac2 0x176c0b540698ab6) (w 0x147400b84f30ab2 0xd1c09e856081cb 0x5f41a08189031e 0x47c00080110026))) (q (q (w 0x72c2af8151029a 0x158c0d2806303d6 0x59c0e881cf0762 0x10a420881c70072) (w 0x93c23580c70b7a 0x13cc2ac853d0276 0x39428e8137002e 0x12c02f850f0a5e)) (q (w 0x157c1b883268027 0x440bf814b02a6 0x158408f826b013a 0x63c0c6818b033e) (w 0x71c10f85ab0392 0x93c06384290822 0x147429784f30ab2 0x5c025805f0a1e))))))))) (q (q (q (q (q (q (q (q (w 0x5c28e852f05e6 0x1a41ac855e8023 0xb412f8557025a 0x67c04b82ff0192) (w 0x62c0bc81eb03de 0x22421484d7043e 0xe5409d824f0b7a 0x14bc27985590a7a)) (q (w 0x4c409a80170096 0xb602f850f0a3a 0x7ac034c179043d 0x4ec12785bd0852) (w 0x440168563034a 0x17c287851d0a5e 0x15942ed855d002e 0x8a41cd40118026))) (q (q (w 0x97c22a82470732 0x7440e7814f07e2 0xb403481c4805b 0x10a40e381eb029a) (w 0x4ec12785bd047e 0xec42b181a500c6 0x147429784f30ab2 0x12c1e9805f0a1e)) (q (w 0x4c00883c5002e 0x7a408a817a8023 0x10440e380390b56 0x4e09b824f08d6) (w 0x442b285db07b2 0x147402f850f002e 0xb62ac84f30a5e 0x90400081510595)))) (q (q (q (w 0xe641cd83a300fe 0x6136813b047e 0x54c0db807d0139 0x9ac12f8001048e) (w 0x50409a811f029e 0x93c0a281c70646 0x4c0168563034a 0x147427985590a7a)) (q (w 0x80400b805f0a1e 0x1594297801103fe 0x86c19140018bb6 0x93c0e383b10ac6) (w 0x41d98017026e 0x143c28e852f0022 0xa9c1b7400180be 0x6f40dc83de8023))) (q (q (w 0xe3401985b68027 0x70c0b685b5021a 0x12ec2508483014a 0xe02000c00109ae) (w 0xe84264402d83b2 0xc0c144404b898e 0x18e005820a80bf 0x3fa034c1370bb1)) (q (w 0x34166407d808a 0x85403e407f800e 0xa1c040837680fb 0xc1c04a80fa812f) (w 0x24c10980fc813b 0x3260ed82b2818f 0x3fa072c04100e9 0x28c1504097812e))))) (q (q (q (q (w 0x47e15880fa822b 0x1da082c0cd0209 0x3ea096c1890092 0x18a098c21702e6) (w 0x4dc19f406382d2 0x1fe243807e826b 0x12e02585910981 0x166209dc04d0629)) (q (w 0x29c057413d8742 0x2b609380ac815f 0x137a02fc31300bd 0x50627184e70b32) (w 0x4320a6c3c30941 0x170a032c0a500ca 0x4f613b8275027a 0x35c1cb82bb0281))) (q (q (w 0x12e2c984570096 0x178c26f82bb0b31 0x12e0a6804b027a 0x131427180cf072d) (w 0x192025c14d0096 0x8140d840658bc6 0xdb40b884fb0a7e 0xeac1a4835b069a)) (q (w 0x63c1c28383065a 0xb8416f83190636 0x4f62c9844903e2 0x12c09e83c30ac1) (w 0x12c032837c8097 0x2025c3bd029a 0x12e02580658786 0x7ea02cc0590219)))) (q (q (q (w 0x6bc08d82ad02ae 0x7e40fb81ad0352 0x844042411b8422 0x2160258497092a) (w 0x12c1cb811b095d 0x35c257404b810a 0x33c258408581c2 0x34c1fa40dd81ba)) (q (w 0x21406e811b895e 0x9ba025c04b010b 0x12c032413d80a2 0x50604780ba8097) (w 0x1f407e82130019 0x23c01380290532 0x53e18682f8829b 0x12e02583c30ac9))) (q (q (w 0x96201ec03d05a9 0x11c2015c34f0056 0x29626b80a501be 0xdec052810909ad) (w 0x2942f684d6814b 0x38406e40a58786 0x46a032c0a500ca 0xf0c00084af01ae)) (q (w 0x12c2032c0a500ca 0x3541fa40a581a2 0xc7c1d740dd81b2 0xcd419b838a81bf) (w 0x43c13882f681c3 0x46e058828e821f 0xce419a81df07a1 0xada0a8c12b024a)))))) (q (q (q (q (q (w 0x6120b3c017026e 0x28405e4169832e 0x63c10f416b811e 0x5e606785b082db) (w 0x39a0bdc01708d5 0x5c0a240e7802e 0x5f600b8218828b 0x6da0aac01702a9)) (q (w 0x5c2cc418b802e 0x5d600b8174833f 0x78a0b8c01702e1 0x5c17841a3802e) (w 0x1a600b80688353 0xba206dc01701b5 0x5c02541ad802e 0x5e00b859a8097))) (q (q (w 0x6060c083db0305 0x4220c1c04101f5 0x32c13b40cf819e 0x123c082838d0212) (w 0x6be27284ab098e 0x27c05183ad04ed 0x12ac263848f035e 0xac406141af89ca)) (q (w 0xac403d41b781f6 0x3cc03a41cb817a 0x10a422e819081e7 0x64610183dd079a) (w 0xb02072c05101c9 0x54c0c541d58bbe 0x76e1df824883b3 0x5cc03d41df85b6)))) (q (q (q (w 0xf34224417382de 0x8fc16041e3870a 0x5160d2814483df 0x5520eac1d507ad) (w 0xa941c741f78866 0x154012807883f7 0xeb42f185b683ff 0x12ec25084d7071a)) (q (w 0x782000c4830002 0x2f20dec3cf037a 0x1c408f40198032 0x11c153807a823f) (w 0x81604780fa8403 0x552103c36703a9 0xbd4084420b8b2e 0x86e19981088433))) (q (q (w 0x62a0bac3a102e9 0x34c07c418b834a 0x90613483608453 0x12bc23a80d70305) (w 0x91e0ad835e8307 0x43a0a7c14f095d 0x38403540f781ee 0xae116802a80d7)) (q (w 0xaaa070c0a703bd 0xaa4015410f845a 0x43e118810e8057 0x1342068c0d10211) (w 0x4c407e41df83a6 0x92e01b82788263 0x139a127c0ff095d 0x2840a041df83be))))) (q (q (q (q (w 0x94e2c7816a8283 0x11ca12fc0a10119 0x64c23a4265804a 0x9b601280bc84d7) (w 0x2f2114c08f0451 0x9520ddc0c10376 0xb0c05e425582a6 0x5d6181817484df)) (q (w 0x139c0c7801709bd 0x5cc10b401789c6 0x85e163826e82e7 0x98c021803d007d) (w 0x4fa021c05100c2 0xed400040618536 0x6c08083ec827f 0x6e2f4839d050a))) (q (q (w 0x81a080c3870301 0xeec0d741818742 0x46c1a58086835f 0x11c424b8495075a) (w 0x68408940878942 0x13c0b2411b834e 0x81e1ca82be82cb 0x702131c3950579)) (q (w 0xe5417541c1872a 0x2b61ca80ac84df 0x5fc13d81530b89 0x42408680490066) (w 0x6540c9800a8067 0x20407580fe82ff 0x3ae0d281d88103 0x175a0c9c3330431)))) (q (q (q (w 0x7660828357011e 0x76410cc3ad0665 0xd5a0ecc5210532 0x76408a80a301de) (w 0x3ca051c5210532 0xcca077c11500a6 0x3ce08380750082 0xbd4079804d0435)) (q (w 0xa405182b101de 0x11ec26885210532 0x175a051c49d096a 0x13402982f5040a) (w 0xbd2038c10b00e2 0x1c603880ef871a 0x2ec1f081430379 0x3b4078833304da))) (q (q (w 0x1d4079804105ea 0x64a038c07100f2 0x1c6038804d00a6 0xbd403e80c70609) (w 0x13440388025004e 0x11ec24e84b50146 0x1344077810a80e3 0x14c2eb40a3896a)) (q (w 0xccc26840c7809a 0x13426840bb8176 0x134205dc0a30176 0x2ec04780ed818e) (w 0x5ca05dc0a3096a 0x41c07c811f0372 0x2e405b80cf0196 0x3bc063810c81df))))))) (q (q (q (q (q (q (w 0x12d4038852109a2 0x175a077c0bb016e 0x6d404640f1871a 0x3c4065813101fa) (w 0x2e403882c90586 0x95c25a80b7019e 0x87c0b681890a4e 0x145c10183cd084e)) (q (w 0x134402c80cf0a0e 0x148407780470082 0x73425a80710a52 0x1342046c0bb016e) (w 0x28a05bc4b50432 0x2dc05e808f01da 0x101a046c4b5011a 0x12d426880c705ea))) (q (q (w 0x782046c08d004a 0x23405140b78372 0x28e24e808d88f6 0x304163826501c1) (w 0x44053858f017e 0x45c15382a9092a 0x4a423984af03f6 0x7840b7821506f2)) (q (w 0x2e60e18121024e 0x405c80ad035d 0x2e60668108815b 0x16aa056c13f0159) (w 0x4dc18f81330236 0x87a05dc135065a 0x44c0fe81d1031a 0x6740d081a703ea)))) (q (q (q (w 0xabc08940c78296 0x7141cd81cf03a2 0x8f405d8539018e 0xd0c19681530442) (w 0xc7c09a8137075e 0xe41ee81c70852 0x5540a4817b03ca 0xa412980008177)) (q (w 0x125c23a84dd0532 0x137a063c4af0622 0x2cc0e48243026e 0x9641ee8021038e) (w 0x4e009809b070e 0x8dc24b82e50001 0x86257830f0622 0x15c184801900dd))) (q (q (w 0x1ec03c80f50082 0x1c40ef80128033 0x7c401681bb0702 0x8400c81970662) (w 0x125c008802906c6 0xc4411b80c708ea 0x4e26e84af061e 0x2fa00cc3c30145)) (q (w 0x13e40f0808f013e 0x1fc1d6838d00ca 0xbb426e84bf094a 0x8609481250256) (w 0x4141a5838d0ba1 0x137405384bf00fe 0x4a4092822f0256 0x8425282350466))))) (q (q (q (q (w 0xeb41d485d08043 0x137425f807f071a 0x4a4092822f0256 0x542016c2350466) (w 0xed41db802d05de 0x8611a822f0042 0xb623a805107e9 0x3ea028c2d70001)) (q (w 0xc625780310076 0x163a01dc021046d 0x8400640578042 0x2e010800a801b) (w 0x75a003c021000d 0x8414840658042 0x1c6010829880df 0x4203cc02105a1))) (q (q (w 0x840e540118042 0x27e01081b680ff 0x18a041c0210105 0x842ce40638042) (w 0x31e010817e8167 0x94a065c0210299 0xefc29e40218042 0x89411382d2819b)) (q (w 0x7dc14540cf83de 0x3b60d7853c81c3 0x65c23f40ef819e 0x56c12381010722) (w 0x98c0e180ef0a56 0x14aa077c0cd01da 0x38429d40cf819e 0x88412383890036)))) (q (q (q (w 0x33c14d82630446 0x3340e180ed01de 0x4dc10583428037 0x89c110801b0a16) (w 0x14f200dc0cd0a7e 0xd52067c545076a 0x52419e828b00c2 0x5ec0aa80390866)) (q (w 0x14fc11382230442 0x18600d8541019a 0xd1c1c582a508fd 0x8840bd8039067a) (w 0x5540a4835506ca 0x14fc00d8541044e 0x18429d8223019a 0xe40f380ce8037))) (q (q (w 0x150c113822102f6 0x6e066853f0036 0x14f400d83c30a31 0x18607482c48037) (w 0x6c2048c2b50121 0x6c0c840cd8036 0x12a40bc84e28037 0x24c07c40cf898a)) (q (w 0x1bc06140e1818e 0x1041fa406f83ba 0x12bc24b807703fe 0x11d400884750612) (w 0x2a401281ba8187 0x3b60b884e681d3 0x39a061c1970185 0x40c00e82db05ba)))))) (q (q (q (q (q (w 0x1e200ec17700da 0x85c103406d84ce 0x1e400e849280f3 0xed4051849103a6) (w 0x2c400280030786 0x54029832b03e2 0x34408481af00ce 0x1602984730162)) (q (w 0x1a400ac3bf0911 0x122a00ec0a30092 0x1840d780150176 0x7401180ad02be) (w 0x12140f884810006 0x5e400283c30146 0x14c195847301a2 0x43405883b500ce))) (q (q (w 0x14c23840038162 0xe058810d0006 0xec0038245028d 0x782002c047008a) (w 0x1ec1da81430786 0x2a401280e90182 0xc24b800308ea 0x560018496800f)) (q (w 0x30405e80950009 0x2a423a802501d2 0x12bc0018007002a 0x1a405140058006) (w 0x7c41df83c309be 0x1ec02480550312 0x11d4012804700ea 0x140018057095e)))) (q (q (q (w 0x11d2002c003092e 0x9424b40078006 0x7c2003c003000e 0x7840a18139002e) (w 0x3a414d83c3076a 0x25400883bf0182 0x125c00380a9017a 0x140018475095e)) (q (w 0x36c10e81e2800f 0xefc26f40158692 0xb7414d8015002f 0x4427182e709ce) (w 0x1400ac47505c6 0xe0018497000e 0x138407f81fd0301 0x12bc020835101b2))) (q (q (w 0xae417e400588ea 0x1c17d83f4800f 0x5a003c4af0006 0x1240c4801d80d2) (w 0x30c03a807b03e2 0xc1fa80410022 0x11d424b8029095e 0x1241ea803e8047)) (q (w 0x12bc020818f003a 0x7f4070401d88ea 0x5940a5802f03d6 0x8c271801d03e2) (w 0x134c0d283dd07f2 0x12bc00183f50082 0x6423a84970052 0x1c0d78065060e))))) (q (q (q (q (w 0x12bc00183f501b2 0x19402b8356803b 0x74011c0a1011e 0x12bc24b80070616) (w 0x53c274400788ea 0x7625782b901aa 0xfd406c832509d1 0x12bc0018007003a)) (q (w 0x50c16b80c0800f 0xec005802900e6 0x24c04a807d00ae 0x36401b826701ee) (w 0xfd418680410062 0x125c001801d09d2 0x760038475095e 0x440c481a309c5))) (q (q (w 0xa403a80730536 0x99c04e84e10076 0x125c0208271006e 0x8a008c475095e) (w 0x6d409840238616 0xae412f802301fa 0xc00883f5011e 0xf4c23a84af092e)) (q (w 0x12bc003801d01ba 0x29c06840078006 0x1c05780d08023 0x4409d8470803b) (w 0x12c2008c007003a 0x11cc0538107009a 0x11f40018011092a 0x38c0524011800e)))) (q (q (q (w 0xc003847d0022 0x98c13984c2800f 0x62c075814b077e 0x640f88007018a) (w 0x16c0538059096e 0x4340d7849508e6 0x29c0848495014e 0x1340864011892a)) (q (w 0x125405384730022 0x6605380868023 0x7600c805b0219 0xefc13983170065) (w 0x47400383dd0822 0x1640f880030232 0x741e180a30696 0x660088019020a))) (q (q (w 0x2e4001834b001d 0x4400c8471014e 0x2f401380b6801f 0x8141034011817e) (w 0x6611882810506 0x760b5808b0195 0x8e126800303b5 0x6600c808b040d)) (q (w 0x560078015092d 0x4dc0f8804f02d1 0x137c27385ab025e 0xf740e383bf076a) (w 0xf0c05181af034a 0x26c0a2402588ea 0x139c10381d305b6 0x1c0d783b5021e)))))))) (q (q (q (q (q (q (w 0xfd401283c30146 0x134c01180150006 0x6401d4025801e 0xb6c01481af056a) (w 0x5401280a102d6 0x12bc24b80070046 0x4200ac00f08ea 0x1c41f281f300a2)) (q (w 0x6c1b2839f09d2 0xc64170837f0782 0xf340d6844908ae 0x139c02581df0692) (w 0x12bc24b809508ea 0x137c27184cb09b6 0x15c1df8003076a 0xa7c15282a30166))) (q (q (w 0x3c24b847509a6 0xf22008c0150536 0x5602e806b02c6 0x6cc12f80c50315) (w 0x2fc1e182b5003e 0x984049803b035e 0xf2c107806307ea 0x61c0ca814b007a)) (q (w 0x134c2578003030a 0x44007847500ba 0x5427181bf025e 0x17414a82970472) (w 0x4423a817b0072 0x5600784df09ce 0x28c09b8323035d 0x23c05f81cd0786)))) (q (q (q (w 0xc01680198142 0x137c1ee81c7095e 0x640f8401b83e2 0x9541e1808c8033) (w 0x4f403b84e10312 0x6c00c83f50082 0x10440e3801503e2 0x4423a800307ba)) (q (w 0x3c26f84d3095e 0x39401083f4802b 0x12bc00a822b0052 0x3c00884750006) (w 0x52c18e827e802b 0x12411c81670686 0x5ec01c82d90526 0x4b42f54019826e))) (q (q (w 0x4dc00c84e104aa 0xf7420883c30146 0x11c26f84d303e2 0x11d417282e30076) (w 0x3c00a84af0022 0x13a409184e28033 0x2040068213035e 0x96c013819704d6)) (q (w 0x1d403b808309c2 0x6402e82610b1a 0x1c001804307ea 0x11c27384df05ba) (w 0x11d417282e30076 0x3c00a84af0022 0x125a00ac00f092e 0xe840be4019801e))))) (q (q (q (q (w 0xfd41e5827c8037 0xd740f6835f04d2 0xf040e6801b06ca 0x98c00c80030692) (w 0x1c1e68457095e 0x139c1d0801509be 0xa74035401b801e 0x8e1d08344803f)) (q (w 0x4400d801f09c5 0x13a4011836504c6 0x139c00a83cd08ba 0x6e00784d3000e) (w 0x37c1cc81e900bd 0x8fc04484e1063e 0x7e27383a10582 0xe4c0cb8199074d))) (q (q (w 0xf1c0cf834709c6 0x98c008801b05ba 0x7c1b283a108ea 0x13a4273845d0046) (w 0x135426f83cd08ae 0x134c00384d9002a 0xfc4066401b801e 0x4cc1cc83a50746)) (q (w 0x8ec1e180a3034a 0xc7c1b4836b03ce 0x5ec01c83490222 0x7416d401f865e) (w 0x8ac1fa83cb0492 0xd740f6835f04d2 0x7623a84af0006 0xc7c12e801f06a9)))) (q (q (q (w 0x741b28160803f 0x98c1a4801f09c2 0xf3422484e709b2 0x137c160823f0112) (w 0x64269801b09aa 0x138c003800f002a 0x8b4035401d801e 0x9741aa83650382)) (q (w 0x9bc14684e1063e 0x22426c82630026 0x4e26a84df0582 0x92c13c80c700ed) (w 0x7c404b82870426 0x37c1aa815306ca 0x134c270831f04ba 0x11d402384d509b2))) (q (q (w 0xdcc0e0401f895e 0xb9402b8071003e 0x6c009801d05c6 0x12bc26f82c10112) (w 0x54008800f000e 0x1a40f840078032 0x1d40c480c70092 0x10404980b500f6)) (q (w 0xed400381ae801f 0x1ec0a180c0800f 0xefc0034011804e 0x24c10480f8800f) (w 0x35c0ab81f88027 0x114106822907ea 0x12bc24b80070006 0x7e4003401588ea)))))) (q (q (q (q (w 0x6e0cd82008033 0x90426c836502e9 0x33c0c084e100da 0xb9c02b84e70036) (w 0x9c06b81af05ca 0x11d424b80150016 0x1c10884e903fa 0xd940ea401d895e)) (q (w 0xe840c084e10482 0x8e1da84e6803f 0x6c06781af003e 0x540058497004e) (w 0x6e00384af08ea 0x13a200fc0ab0191 0xc04076401b8036 0x125c013818300de))) (q (q (w 0x3c26f402588ea 0x28c12682430022 0x7c01280950076 0x84400e801b09d2) (w 0x54005801903fa 0x35c0098475035e 0x3e0038497095e 0x6bc002837502e1)) (q (w 0xac0118007019e 0x25404c803b001e 0x13a400e801b004a 0x11d400c81fd0422) (w 0x4c0058009035e 0x1c24b84af01ae 0x4dc00b4005802a 0x94400f80a30352)))) (q (q (q (w 0x13a2004c475092e 0xa0412782110346 0x33c04a80090076 0x66c0a1829b013e) (w 0x7c427080750312 0x5640ae8035005e 0x2c01380050296 0x125c00380d70026)) (q (w 0x1600a8475095e 0x9c0a0814300fd 0x23c00980fb001a 0x141fa80d30142) (w 0x12bc24b80070006 0x242002c01508ea 0x9c01d800d0356 0x34c050808f06ae))) (q (w 0x11c1fa80570042 0x11d400a80050082 0x1c0018497095e 0x29c0428108800b) (w 0x1c0028003092a 0xc0bc80868007 0x8007000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2088985 : (runProg 5 (evenMask 217) (s2088985,get4 s2088985 0) p2088985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h43 h48 h55 h59 h61 h95 h96 h97 h112 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u32 (R u16 Z787 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z793 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z796 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z797 16) 32) 48)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088985 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1502 32),Z3428,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z437 65),(R u98 Z1942 98),(R Z3906 u8 8),(R u65 Z437 65)⟩,⟨(R Z723 u80 80),Z2329,Z4012,(R Z723 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2881 u55 55) u64 64),Z4159,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1663 1) 34),Z3593,(R u65 Z129 65)⟩,⟨Z542,Z2043,(R (R Z3929 u12 12) u43 43),Z542⟩,⟨(R u82 Z906 82),Z2511,Z4043,(R u82 Z906 82)⟩,⟨Z1239,Z2966,Z1239,Z1239⟩⟩,⟨⟨Z275,Z1777,Z3801,Z275⟩,⟨(R Z616 u80 80),(R u34 Z2125 34),(R Z3955 u14 14),(R Z616 u80 80)⟩,⟨(R u82 Z1000 82),(R (R Z2619 u55 55) u59 59),Z4093,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u127 (R u123 Z3062 123) 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z341,Z1881,Z3875,Z341⟩,⟨Z658,(R u48 Z2240 48),(R Z3976 u15 15),Z658⟩,⟨Z1072,(R (R Z2750 u119 119) u125 125),(R Z4120 u43 43),Z1072⟩,⟨(R Z1442 u96 96),(R (R Z3226 u125 125) u128 128),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1532,Z3536,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z1958,(R Z3912 u8 8),(R u65 Z449 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2363,Z4018,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1182,Z2901,Z1182,Z1182⟩⟩,⟨⟨Z185,(R u34 (R Z1729 u2 2) 34),Z3619,Z185⟩,⟨Z547,Z2056,(R Z3936 u12 12),Z547⟩,⟨(R u82 Z912 82),(R Z2538 u97 97),Z4049,(R u82 Z912 82)⟩,⟨Z1262,Z2978,Z1262,Z1262⟩⟩,⟨⟨Z300,(R Z1795 u97 97),Z3826,Z300⟩,⟨Z638,(R u98 Z2154 98),(R Z3960 u14 14),Z638⟩,⟨Z1021,Z2652,Z4104,Z1021⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3093 u59 59) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z346,Z1888,Z3882,Z346⟩,⟨Z664,Z2265,(R Z3980 u15 15),Z664⟩,⟨(R u82 Z1103 82),Z2756,Z4126,(R u82 Z1103 82)⟩,⟨Z1452,Z3317,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1536,Z3543,(R u1 Z99 1)⟩,⟨Z489,Z1997,(R Z3916 u8 8),Z489⟩,⟨(R u18 (R u1 Z833 1) 18),Z2375,Z4024,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1200 32),(R (R Z2910 u119 119) u128 128),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1739 98),Z3647,(R u65 Z227 65)⟩,⟨Z556,(R Z2086 u43 43),(R Z3942 u14 14),Z556⟩,⟨Z922,(R u34 (R u18 Z2561 18) 34),Z4055,Z922⟩,⟨Z1285,(R u127 (R u123 Z3045 123) 127),Z1285,Z1285⟩⟩,⟨⟨Z330,(R u98 Z1836 98),Z3835,Z330⟩,⟨Z648,Z2166,(R Z3964 u15 15),Z648⟩,⟨Z1037,Z2697,Z4111,Z1037⟩,⟨(R u32 Z1399 32),(R Z3123 u128 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z383,Z1898,(R (R Z3895 u8 8) u12 12),Z383⟩,⟨Z705,Z2307,Z3994,Z705⟩,⟨(R u82 Z1115 82),Z2781,Z4130,(R u82 Z1115 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3328,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1617 32),Z3577,(R u65 Z125 65)⟩,⟨(R Z510 u66 66),(R (R Z2010 u111 111) u119 119),(R Z3921 u12 12),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 (R u16 Z2448 16) 48),Z4036,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,(R (R Z2934 u59 59) u61 61),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z3765,(R u65 Z237 65)⟩,⟨Z607,Z2103,(R Z3949 u14 14),Z607⟩,⟨Z949,(R u98 (R u82 Z2587 82) 98),Z4063,Z949⟩,⟨(R u82 Z1325 82),(R u127 (R u123 Z3055 123) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z334,Z1850,Z3861,Z334⟩,⟨Z653,(R u123 Z2216 123),(R Z3971 u15 15),Z653⟩,⟨Z1063,(R (R Z2726 u55 55) u61 61),(R Z4116 u43 43),Z1063⟩,⟨Z1423,(R (R Z3200 u61 61) u64 64),Z1423,Z1423⟩⟩,⟨⟨(R Z404 u80 80),(R Z1904 u97 97),(R Z3900 u8 8),(R Z404 u80 80)⟩,⟨(R Z718 u80 80),(R (R Z2325 u111 111) u125 125),Z4004,(R Z718 u80 80)⟩,⟨Z1130,Z2794,Z4148,Z1130⟩,⟨(R (R Z1497 u95 95) u125 125),Z3339,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1504 32),Z3488,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u98 Z1944 98),(R (R Z3907 u8 8) u43 43),(R u65 Z443 65)⟩,⟨Z761,(R u48 Z2332 48),Z4014,Z761⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2883 u55 55) u64 64),Z4165,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1666 1) 34),Z3594,Z139⟩,⟨Z543,Z2044,(R Z3930 u12 12),Z543⟩,⟨(R u82 Z907 82),Z2512,Z4044,(R u82 Z907 82)⟩,⟨Z1247,Z2968,Z1247,Z1247⟩⟩,⟨⟨Z277,Z1780,Z3803,Z277⟩,⟨(R Z617 u80 80),(R u98 Z2145 98),(R Z3956 u14 14),(R Z617 u80 80)⟩,⟨(R u82 Z1007 82),(R (R Z2620 u55 55) u59 59),Z4095,(R u82 Z1007 82)⟩,⟨Z1341,(R u127 (R u123 Z3063 123) 127),Z1341,Z1341⟩⟩,⟨⟨Z342,Z1882,Z3879,Z342⟩,⟨Z659,Z2253,(R Z3977 u15 15),Z659⟩,⟨Z1074,(R (R Z2752 u119 119) u125 125),(R Z4121 u43 43),Z1074⟩,⟨(R Z1443 u96 96),(R (R Z3227 u125 125) u128 128),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1533,Z3538,(R u65 Z29 65)⟩,⟨(R u65 Z450 65),(R Z1979 u55 55),(R Z3913 u8 8),(R u65 Z450 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2364,Z4020,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u32 Z1184 32),(R (R Z2906 u119 119) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z186,(R u98 Z1735 98),Z3620,Z186⟩,⟨Z548,(R Z2058 u112 112),(R Z3937 u12 12),Z548⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2551 18) 34),Z4051,(R u82 Z914 82)⟩,⟨Z1267,Z2991,Z1267,Z1267⟩⟩,⟨⟨Z319,(R u34 Z1802 34),Z3829,Z319⟩,⟨Z645,(R u98 Z2157 98),(R Z3961 u15 15),Z645⟩,⟨Z1023,Z2656,Z4107,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3094 u59 59) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z347,Z1892,Z3883,Z347⟩,⟨Z670,Z2269,Z3982,Z670⟩,⟨(R u82 Z1107 82),Z2757,Z4127,(R u82 Z1107 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3318,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1545,Z3572,(R u1 Z103 1)⟩,⟨Z497,(R (R Z2005 u111 111) u119 119),(R Z3917 u8 8),Z497⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 (R u48 Z2385 48) 63),Z4028,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1211,(R Z2911 u128 128),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1740 98),Z3684,(R u65 Z231 65)⟩,⟨Z564,Z2091,(R Z3943 u14 14),Z564⟩,⟨Z926,(R u98 (R u82 Z2577 82) 98),Z4059,Z926⟩,⟨(R u82 Z1316 82),(R u127 (R u123 Z3049 123) 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z331,(R u98 Z1837 98),Z3837,Z331⟩,⟨Z650,(R u123 Z2204 123),(R Z3965 u15 15),Z650⟩,⟨Z1038,Z2700,Z4112,Z1038⟩,⟨(R u32 Z1401 32),Z3177,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1900 u97 97),(R (R Z3896 u8 8) u14 14),(R Z400 u80 80)⟩,⟨Z706,Z2311,(R Z3995 u43 43),Z706⟩,⟨(R u82 Z1119 82),Z2787,Z4131,(R u82 Z1119 82)⟩,⟨Z1481,Z3331,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 (R u16 Z1618 16) 32),Z3579,(R u65 Z126 65)⟩,⟨Z512,Z2011,(R Z3922 u12 12),Z512⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u16 Z2453 16) 48),Z4038,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1227,(R (R Z2938 u59 59) u61 61),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z238 65),Z1752,Z3786,(R u65 Z238 65)⟩,⟨(R Z612 u80 80),Z2109,(R (R Z3950 u14 14) u43 43),(R Z612 u80 80)⟩,⟨Z965,Z2594,Z4079,Z965⟩,⟨(R u82 Z1328 82),(R u127 (R u123 Z3056 123) 127),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z335,Z1852,Z3866,Z335⟩,⟨Z654,(R Z2218 u111 111),(R Z3973 u15 15),Z654⟩,⟨Z1064,Z2736,(R Z4117 u43 43),Z1064⟩,⟨Z1428,(R (R Z3201 u61 61) u64 64),Z1428,Z1428⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1932 98),(R Z3901 u8 8),(R Z405 u80 80)⟩,⟨(R Z719 u80 80),(R (R Z2326 u111 111) u125 125),Z4005,(R Z719 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2802,Z4150,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3341,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1513 32),Z3495,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u98 Z1948 98),(R Z3908 u8 8),(R u65 Z446 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z2361,Z4016,(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2884 u55 55) u64 64),Z4167,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1668 1) 34),Z3596,Z172⟩,⟨Z544,Z2047,(R Z3933 u12 12),Z544⟩,⟨(R u82 Z909 82),Z2513,Z4045,(R u82 Z909 82)⟩,⟨Z1248,Z2969,Z1248,Z1248⟩⟩,⟨⟨Z287,Z1781,Z3805,Z287⟩,⟨Z618,(R u98 Z2148 98),(R Z3957 u14 14),Z618⟩,⟨(R u82 Z1009 82),(R u123 Z2634 123),Z4099,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3071,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z343,Z1886,Z3880,Z343⟩,⟨Z660,Z2258,(R Z3978 u15 15),Z660⟩,⟨Z1075,Z2753,(R Z4122 u43 43),Z1075⟩,⟨(R Z1445 u96 96),(R Z3229 u128 128),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1534,Z3539,(R u65 Z31 65)⟩,⟨Z455,Z1985,(R Z3914 u8 8),Z455⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2365,Z4022,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u32 Z1187 32),(R (R Z2907 u119 119) u128 128),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1736 98),Z3639,(R u1 Z212 1)⟩,⟨Z550,Z2064,(R Z3938 u12 12),Z550⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2557 18) 34),Z4053,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z3013,Z1273,Z1273⟩⟩,⟨⟨Z328,(R u98 Z1826 98),Z3830,Z328⟩,⟨Z646,(R u98 Z2160 98),(R Z3962 u15 15),Z646⟩,⟨Z1025,Z2665,Z4108,Z1025⟩,⟨Z1394,(R (R Z3096 u59 59) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z349,Z1893,Z3884,Z349⟩,⟨Z702,(R Z2270 u112 112),Z3984,Z702⟩,⟨(R u82 Z1109 82),Z2767,Z4128,(R u82 Z1109 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3324,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1546,Z3574,(R u65 Z115 65)⟩,⟨Z498,(R (R Z2008 u111 111) u119 119),(R (R Z3918 u12 12) u14 14),Z498⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 (R u48 Z2390 48) 63),Z4031,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1214,Z2912,Z1214,Z1214⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1742 98),Z3704,(R u65 Z232 65)⟩,⟨Z593,Z2094,(R Z3944 u14 14),Z593⟩,⟨Z934,(R u98 (R u82 Z2583 82) 98),Z4060,Z934⟩,⟨(R u82 Z1319 82),(R u127 (R u123 Z3050 123) 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z332,(R u98 Z1838 98),Z3849,Z332⟩,⟨Z651,(R u123 Z2210 123),(R Z3969 u15 15),Z651⟩,⟨Z1039,(R (R Z2721 u55 55) u61 61),Z4113,Z1039⟩,⟨Z1403,(R (R Z3198 u61 61) u64 64),Z1403,Z1403⟩⟩,⟨⟨(R Z401 u80 80),(R Z1901 u97 97),(R (R Z3897 u8 8) u15 15),(R Z401 u80 80)⟩,⟨Z715,Z2320,(R Z3996 u43 43),Z715⟩,⟨(R u82 Z1120 82),Z2788,Z4132,(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3333,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 (R u16 Z1623 16) 32),Z3589,(R u65 Z127 65)⟩,⟨(R (R (R Z534 u12 12) u15 15) u43 43),(R u48 Z2019 48),(R Z3923 u12 12),(R (R (R Z534 u12 12) u15 15) u43 43)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2488,(R Z4039 u43 43),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R u123 Z2952 123),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z239 65),Z1765,Z3787,(R u65 Z239 65)⟩,⟨(R Z613 u80 80),(R Z2114 u97 97),(R Z3951 u14 14),(R Z613 u80 80)⟩,⟨Z967,(R (R Z2615 u55 55) u59 59),(R Z4081 u43 43),Z967⟩,⟨(R u82 Z1329 82),(R u127 (R u123 Z3057 123) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z336,Z1866,Z3873,Z336⟩,⟨Z656,Z2223,(R Z3974 u15 15),Z656⟩,⟨Z1069,(R (R Z2747 u119 119) u125 125),(R Z4118 u43 43),Z1069⟩,⟨Z1440,(R (R Z3224 u125 125) u128 128),Z1440,Z1440⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1936 98),(R Z3902 u8 8),(R u1 Z417 1)⟩,⟨(R Z720 u80 80),(R Z2327 u125 125),Z4006,(R Z720 u80 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2805,Z4155,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,Z3422,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1515 32),Z3496,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),Z1955,(R Z3911 u8 8),(R u65 Z447 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z2362,Z4017,(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2898,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z184,(R u34 (R u1 Z1669 1) 34),Z3614,Z184⟩,⟨Z545,Z2053,(R Z3935 u12 12),Z545⟩,⟨(R u82 Z910 82),Z2525,Z4046,(R u82 Z910 82)⟩,⟨Z1251,Z2977,Z1251,Z1251⟩⟩,⟨⟨Z288,Z1790,Z3806,Z288⟩,⟨Z637,(R u98 Z2152 98),(R Z3958 u14 14),Z637⟩,⟨(R u82 Z1011 82),Z2647,(R Z4103 u43 43),(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z344,Z1887,Z3881,Z344⟩,⟨Z663,Z2259,(R Z3979 u15 15),Z663⟩,⟨(R u18 Z1089 18),Z2755,(R Z4123 u43 43),(R u18 Z1089 18)⟩,⟨Z1447,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1535,Z3540,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z486,Z1988,(R Z3915 u8 8),Z486⟩,⟨(R (R Z776 u95 95) u111 111),Z2374,(R Z4023 u43 43),(R (R Z776 u95 95) u111 111)⟩,⟨(R u32 Z1191 32),(R (R Z2909 u119 119) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1737 98),Z3641,(R u65 Z226 65)⟩,⟨Z551,Z2083,(R (R Z3940 u14 14) u15 15),Z551⟩,⟨Z917,(R u34 (R u18 Z2560 18) 34),(R Z4054 u43 43),Z917⟩,⟨Z1274,Z3015,Z1274,Z1274⟩⟩,⟨⟨Z329,(R u98 Z1827 98),Z3833,Z329⟩,⟨Z647,(R u98 Z2161 98),(R Z3963 u15 15),Z647⟩,⟨Z1027,Z2692,Z4109,Z1027⟩,⟨(R u32 Z1395 32),Z3113,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z352,Z1894,Z3886,Z352⟩,⟨Z704,(R Z2271 u112 112),Z3986,Z704⟩,⟨(R u82 Z1113 82),Z2768,Z4129,(R u82 Z1113 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3325,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1548 u96 96),Z3575,(R u65 Z116 65)⟩,⟨(R Z506 u66 66),(R (R Z2009 u111 111) u119 119),(R (R Z3919 u12 12) u15 15),(R Z506 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 (R u16 Z2439 16) 48),Z4034,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,(R (R Z2933 u59 59) u61 61),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3756,(R u65 Z233 65)⟩,⟨Z601,Z2096,(R Z3945 u14 14),Z601⟩,⟨Z935,(R u98 (R u82 Z2586 82) 98),Z4062,Z935⟩,⟨(R u82 Z1323 82),(R u127 (R u123 Z3051 123) 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z333,(R u98 Z1839 98),Z3858,Z333⟩,⟨Z652,(R u123 Z2212 123),(R (R Z3970 u15 15) u43 43),Z652⟩,⟨Z1057,(R (R Z2724 u55 55) u61 61),(R Z4114 u43 43),Z1057⟩,⟨(R u32 Z1412 32),(R (R Z3199 u61 61) u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R Z403 u80 80),(R Z1903 u97 97),(R Z3899 u8 8),(R Z403 u80 80)⟩,⟨Z716,(R (R Z2323 u111 111) u125 125),Z3998,Z716⟩,⟨Z1129,Z2793,Z4142,Z1129⟩,⟨(R (R Z1496 u95 95) u125 125),Z3335,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3591,(R u65 Z128 65)⟩,⟨Z539,Z2041,(R Z3928 u12 12),Z539⟩,⟨(R u18 (R Z900 u2 2) 18),Z2499,Z4040,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,Z2965,Z1236,Z1236⟩⟩,⟨⟨Z244,(R Z1768 u43 43),Z3789,Z244⟩,⟨(R Z614 u80 80),(R Z2115 u97 97),(R Z3954 u14 14),(R Z614 u80 80)⟩,⟨(R u82 Z997 82),(R (R Z2616 u55 55) u59 59),Z4091,(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),(R u127 (R u123 Z3061 123) 127),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z340,Z1880,Z3874,Z340⟩,⟨Z657,(R u48 Z2235 48),(R Z3975 u15 15),Z657⟩,⟨Z1070,(R (R Z2748 u119 119) u125 125),(R Z4119 u43 43),Z1070⟩,⟨(R Z1441 u96 96),(R (R Z3225 u125 125) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1937 98),(R Z3904 u8 8),(R u1 Z421 1)⟩,⟨(R Z721 u80 80),(R (R Z2328 u111 111) u125 125),Z4008,(R Z721 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2880 u55 55) u64 64),Z4157,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1501 32),Z3427,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2088985 ok2088985)
