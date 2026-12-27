import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 835638) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 62128917192721) (lf 3416479)) (node (node (lf 25840603766799) (lf 16107044966) (lf 25840603766799) (lf 25840603766799)) (lf 11142112670088899674126) (lf 121510733439179) (lf 3244363)) (node (lf 30238247673863) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 8043492070650799079562) (lf 5436416071) (lf 9298240007367613317292) (lf 10469965852))) (node (node (node (lf 4765048839) (lf 12483231802) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 14698586323) (lf 3522845)) (node (lf 783705509597364358) (lf 62125695639569) (lf 53332555767837) (lf 3244381)) (node (lf 48929945346057) (lf 12550758555) (lf 1612345848116297766) (lf 10939924496)) (node (lf 1302559) (lf 15638012041) (lf 64329148555347) (lf 10604183582))) (node (node (node (lf 92919001391241) (lf 983107) (lf 92919001391241) (lf 92919001391241)) (lf 90067113590792198824411146) (lf 14564368533) (lf 3244331)) (node (lf 1204243) (lf 16174686353) (lf 139103322218701) (lf 3211625)) (node (lf 972878684850651272) (lf 4228309039) (lf 59930565173291) (lf 10200834072)) (node (lf 53328528793629) (lf 6241755211) (lf 66528306077753) (lf 1335398))) (node (node (node (lf 10403045515) (lf 131956428636256) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 14564368537) (lf 3211577)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 1843297) (lf 3506545)) (node (lf 85232590957988797898440714) (lf 1745091) (lf 59930564993069) (lf 86871887822876)) (node (lf 1859747) (lf 5436399631) (lf 1056831) (lf 123156980039726)))) (node (node (node (node (lf 1597575) (lf 983094) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 123709085524113) (lf 3547567)) (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 97318524510351) (lf 120960977617098) (lf 3440975)) (node (lf 87421443301523) (lf 66524279021593) (lf 827491) (lf 3539325)) (node (lf 1286173) (lf 7047094345) (lf 13577380161132188991568) (lf 95668115193886))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 5973385299) (lf 3473695)) (node (lf 1187857) (lf 11879702697) (lf 68725718556701) (lf 3408225)) (node (lf 84122774184073) (lf 1532061) (lf 66528037642343) (lf 13087408144)) (node (lf 86441664369572614550798358) (lf 7181279307) (lf 1666395641519685682) (lf 442403))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 1728711) (lf 3408175)) (node (lf 5570224147) (lf 63225610018867) (lf 139103053652125) (lf 3391851)) (node (lf 32437673631771) (lf 1507504) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 18143888220177) (lf 7315628109) (lf 13872528070710125068344) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 835685) (lf 13624369291) (lf 13624369291)) (lf 1417387) (lf 123709622493337) (lf 3473723)) (node (lf 10182981059645284720658) (lf 1515701) (lf 53332287299617) (lf 3424627)) (node (lf 120407194837147) (lf 1745101) (lf 110016824868412175078228012) (lf 10469425180)) (node (lf 1482915) (lf 12322848423588385046542) (lf 8658067569) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 1080987069898653840) (lf 3490065)) (node (node (lf 87420906365067) (lf 16107061360) (lf 87420906365067) (lf 87420906365067)) (lf 96768768655502) (lf 120410617757850) (lf 3162451)) (node (lf 10268893319) (lf 101716906541208) (lf 1876195) (lf 3441023)) (node (lf 10478164982626875817996) (lf 14564270279) (lf 132507057856721) (lf 119857371365406))) (node (node (node (lf 7305658333200028598407) (lf 835651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 7852499029) (lf 3178789)) (node (lf 97316511015049) (lf 16174686383) (lf 123709890977997) (lf 3514795)) (node (lf 119309428007063) (lf 2072757) (lf 66528037642313) (lf 9664512016)) (node (lf 87421577519247) (lf 99740291233316286277107722) (lf 66528306159701) (lf 1597475))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 129204361715851) (lf 66526963769429) (lf 3178801)) (node (lf 10134659219) (lf 63225878470707) (lf 9298154428528259072156) (lf 3309933)) (node (lf 50031738724379) (lf 811075) (lf 1062978719843958954) (lf 10201374744)) (node (lf 10625756950164884619280) (lf 13758980237) (lf 14020102025498824900700) (lf 1335416))) (node (node (node (lf 24740957921293) (lf 16107044965) (lf 24740957921293) (lf 24740957921293)) (lf 1417357) (lf 52233044189267) (lf 3547567)) (node (lf 954862087250813074) (lf 31339772698647) (lf 106390194929471083827036192) (lf 3408249)) (node (lf 102815008776339) (lf 1630279) (lf 132507057873069) (lf 119857237147676)) (node (lf 1482925) (lf 1712209) (lf 8657969249) (lf 138550143057966)))) (node (node (node (node (lf 1543626759) (lf 12483084346) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 63227623530515) (lf 3424537)) (node (node (lf 96217938927759) (lf 16912449650) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 68725987057755) (lf 3391835)) (node (lf 1253401) (lf 1414164371814629402) (lf 57731273482311) (lf 83572547584016)) (node (lf 10537312397) (lf 15638077641) (lf 132506990739632) (lf 10604036126))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 16443416787) (lf 3309861)) (node (lf 936828446616682632) (lf 132503030833297) (lf 139103053766861) (lf 3359079)) (node (lf 972861642219094152) (lf 1135009372759752860) (lf 108807751488355205353373736) (lf 9664659472)) (node (lf 10671538318) (lf 981896882577490058) (lf 68727597867061) (lf 15033720928))) (node (node (node (lf 5033517067) (lf 15033213024) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 53332287234073) (lf 3424567)) (node (lf 12013723795) (lf 102266662445218) (lf 6510338079) (lf 3408241)) (node (lf 50029859659787) (lf 1859779) (lf 68727060930667) (lf 131951596797976)) (node (lf 811043) (lf 15906611405) (lf 16980549869) (lf 102266258800686))) (node (node (node (lf 1171471) (lf 983141) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 12765570287955625001034) (lf 3260741)) (node (lf 17044108140563) (lf 11437260579666835849238) (lf 15101296848) (lf 3539321)) (node (lf 120409073901723) (lf 12027736542807803314182) (lf 139104396091565) (lf 10469818396)) (node (lf 1368103) (lf 6510223377) (lf 3227907) (lf 14630469686))))) (node (node (node (node (node (lf 1138823) (lf 15704342582) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 132506252353741) (lf 3449251)) (node (node (lf 2080514063) (lf 933990) (lf 2080514063) (lf 2080514063)) (lf 11142112670088899641358) (lf 121510733439131) (lf 3342667)) (node (lf 30238650327059) (lf 66524279136297) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 8043618172539944263826) (lf 5973286983) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 14698569875) (lf 3359007)) (node (lf 783713206245908618) (lf 11216124826914660876304) (lf 68725987057741) (lf 3342685)) (node (lf 48932092846103) (lf 102816283967642) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 18144022454295) (lf 8560262142083443769480) (lf 64329148424243) (lf 138549069316126))) (node (node (node (lf 110511187435657) (lf 1597560) (lf 110511187435657) (lf 110511187435657)) (lf 90068884478223274941366282) (lf 14832803989) (lf 3260715)) (node (lf 5570207763) (lf 8855234388183685070992) (lf 123709890863261) (lf 3309929)) (node (lf 1269787) (lf 4228309023) (lf 1630362445917470794) (lf 10939990040)) (node (lf 18144022437905) (lf 7315497035) (lf 66528305946681) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 15033319520) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 15101272265) (lf 3359035)) (node (lf 1220629) (lf 7852204085) (lf 53332555800657) (lf 3539313)) (node (lf 87421711769747) (lf 1679561) (lf 68727060930637) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 6375956551) (lf 778303) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 16912449590) (lf 1204363) (lf 1204363)) (lf 92370185240710) (lf 132506252353681) (lf 3383707)) (node (node (lf 2080497671) (lf 15704408170) (lf 2080497671) (lf 2080497671)) (lf 792729753094504590) (lf 990912328639266970) (lf 3457359)) (node (lf 10268893331) (lf 11511025036863824265240) (lf 860261) (lf 3359103)) (node (lf 51129237069845) (lf 7047159881) (lf 13577380161132188991536) (lf 10603642910))) (node (node (node (lf 11208351879) (lf 1876035) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 6241820755) (lf 3490079)) (node (lf 82209907429036952849072140) (lf 97318524493969) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 101715094462613) (lf 2072763) (lf 62129454243881) (lf 119856431841296)) (node (lf 86441664369572614550798350) (lf 7181393995) (lf 1666395090623021106) (lf 1335350))) (node (node (node (lf 900812294652502150) (lf 15369715802) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167038635) (lf 1728663) (lf 3440943)) (node (lf 3422773267) (lf 63225878454323) (lf 8265136760400524181660) (lf 3457387)) (node (lf 50029859676187) (lf 581699) (lf 130307900137643) (lf 13087473688)) (node (lf 53328528777241) (lf 14027432139) (lf 13872528070709319761976) (lf 933923))) (node (node (node (lf 13624500363) (lf 1876070) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 123709622395033) (lf 3506491)) (node (lf 86321931657363) (lf 12416622741) (lf 106390194929471084095537232) (lf 3309941)) (node (lf 102814874558603) (lf 1876173) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 1417385) (lf 1504253957957566478) (lf 8658067553) (lf 131953073193006)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 1080987069898621072) (lf 3522833)) (node (node (lf 96216999387275) (lf 16107110512) (lf 96216999387275) (lf 96216999387275)) (lf 96218677297294) (lf 1810525) (lf 3277139)) (node (lf 10671546515) (lf 1531963) (lf 1908965) (lf 3473791)) (node (lf 10537361557) (lf 15638012103) (lf 132507057856689) (lf 123155906297886))) (node (node (node (lf 13745036271623) (lf 1597542) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 7852433429) (lf 3195173)) (node (lf 114908697059465) (lf 132503030849681) (lf 139103322218715) (lf 3539297)) (node (lf 119309428007061) (lf 1417373) (lf 66528037642281) (lf 128652524994576)) (node (lf 87421510402190) (lf 129207314784459) (lf 66528306159669) (lf 1597603))) (node (node (node (lf 5033287691) (lf 14630666330) (lf 5033287691) (lf 5033287691)) (lf 129205167022219) (lf 53332287332377) (lf 3424565)) (node (lf 10403094675) (lf 63225610002451) (lf 9298167940976408625308) (lf 3342701)) (node (lf 32437673615379) (lf 1630403) (lf 129758144315562) (lf 15369175064)) (node (lf 319523) (lf 14832771277) (lf 1711438235534524524) (lf 16912449571))) (node (node (node (lf 9887797121270329483274) (lf 16108003440) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1941677) (lf 51133398278171) (lf 3178821)) (node (lf 954862087519248530) (lf 30239992635415) (lf 123709890961617) (lf 3424633)) (node (lf 120407194820755) (lf 6912811079) (lf 139104127639757) (lf 123155772080156)) (node (lf 1876141) (lf 6510223437) (lf 3162371) (lf 12482723894)))) (node (node (node (node (lf 2617368583) (lf 128655343566906) (lf 2617368583) (lf 2617368583)) (lf 89464347826477860678582280) (lf 63228026183699) (lf 3490073)) (node (node (lf 96217938911371) (lf 16912449656) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688745) (lf 53332555816989) (lf 3473755)) (node (lf 31338296188951) (lf 1414164371814563866) (lf 57731273482279) (lf 85771570872336)) (node (lf 14832345237) (lf 14027399305) (lf 132506990543024) (lf 128653464518686))) (node (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (lf 58827831894059) (lf 14295916693) (lf 3326245)) (node (lf 936845489248256140) (lf 11879653521) (lf 139103053766813) (lf 3424615)) (node (lf 972878684850667668) (lf 4228341815) (lf 132506789159081) (lf 138548129792016)) (node (lf 87421510402190) (lf 1053954476615417994) (lf 112434676543674628493180980) (lf 1876003))) (node (node (node (lf 9597722763) (lf 15369764960) (lf 9597722763) (lf 9597722763)) (lf 8633913990596238000266) (lf 66526963769369) (lf 3473719)) (node (lf 14161207443) (lf 98968060313746) (lf 778331) (lf 3441009)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 62129722712141) (lf 10201481240)) (node (lf 1368227) (lf 15906480269) (lf 16980484317) (lf 11677491246))) (node (node (node (lf 25839664226315) (lf 1876088) (lf 25839664226315) (lf 25839664226315)) (lf 26941189316623) (lf 12765570287955625000986) (lf 3293509)) (node (lf 30238247673875) (lf 11437260579116744491030) (lf 15101264080) (lf 3187075)) (node (lf 120409073868947) (lf 13490512007) (lf 139104127393965) (lf 128653330300956)) (node (lf 30239724216359) (lf 7583965201) (lf 3293443) (lf 15033172022))))) (node (node (node (node (node (lf 1204359) (lf 16107044918) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 123709085556881) (lf 3482023)) (node (node (lf 3154255887) (lf 983142) (lf 3154255887) (lf 3154255887)) (lf 11142112669538808283150) (lf 121510733373595) (lf 3359055)) (node (lf 30238650327047) (lf 66524279136281) (lf 125359560868002) (lf 3441021)) (node (lf 8043618172539944263818) (lf 7047028807) (lf 62129722695761) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 981901281160872082) (lf 3408159)) (node (lf 783713206245908614) (lf 11879702701) (lf 53332555702301) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 1532085) (lf 1612345298024710182) (lf 9664118800)) (node (lf 18144022454287) (lf 1663051) (lf 1666395641519816786) (lf 11677319203))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 90068884532266470469812234) (lf 1777875) (lf 3309867)) (node (lf 1812127763) (lf 1466419) (lf 139103322218653) (lf 3342697)) (node (lf 17044376608787) (lf 4228243487) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 53328528793625) (lf 6241787981) (lf 13872528070710125199448) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 15033368672) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 15101272217) (lf 3391803)) (node (lf 15944596496403) (lf 11363716797751741530132) (lf 53332555800609) (lf 3359091)) (node (lf 87421711769739) (lf 1745097) (lf 68727060930605) (lf 10940022812)) (node (lf 1384611) (lf 5033746447) (lf 210015311609918) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 95668720124038) (lf 1008921229187940496) (lf 3178765)) (node (node (lf 3154239495) (lf 15704457322) (lf 3154239495) (lf 3154239495)) (lf 96768768688294) (lf 120960977617050) (lf 3490127)) (node (lf 87421443301511) (lf 12416622745) (lf 893029) (lf 3383707)) (node (lf 51129237069837) (lf 7047028745) (lf 13577380161132188794928) (lf 102265185058846))) (node (node (node (lf 13355835527) (lf 1597541) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 7852433491) (lf 3522847)) (node (lf 82209907429036952849072136) (lf 132503030849705) (lf 105181121517887267174711324) (lf 3473761)) (node (lf 119307280507029) (lf 16980074677) (lf 66527500755017) (lf 123154966773776)) (node (lf 86441664369572614550765582) (lf 6107521035) (lf 2007157) (lf 12482723875))) (node (node (node (lf 1138699) (lf 14630568026) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 118761350283414) (lf 3457327)) (node (lf 5570256915) (lf 63225475784723) (lf 9298167940976811344028) (lf 3178861)) (node (lf 50029725442067) (lf 614467) (lf 129758144512202) (lf 119856968712216)) (node (lf 53328528777233) (lf 14832738507) (lf 2072701) (lf 1335410))) (node (node (node (lf 7453250302387237781643) (lf 15704342629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450157) (lf 1008925627771322520) (lf 3522875)) (node (lf 99516339658901) (lf 1482901) (lf 106390194929471084095537184) (lf 3252619)) (node (lf 120407060603019) (lf 1876181) (lf 139104396091627) (lf 10469531676)) (node (lf 1482921) (lf 1504253957957533710) (lf 8658034801) (lf 11677876270)))) (node (node (node (node (lf 873787397950750854) (lf 12483076154) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 1728595) (lf 3277077)) (node (node (lf 87420906365063) (lf 138554572243056) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 53332555817045) (lf 3342675)) (node (lf 10671546503) (lf 32439015923739) (lf 1941733) (lf 3506559)) (node (lf 121506572230805) (lf 13490512009) (lf 132507057660081) (lf 10604027934))) (node (node (node (lf 22541666230281) (lf 15704342595) (lf 22541666230281) (lf 22541666230281)) (lf 58827026571307) (lf 14564368595) (lf 3227941)) (node (lf 114910844559503) (lf 11879686289) (lf 123709890977949) (lf 3309923)) (node (lf 119309428007049) (lf 2072749) (lf 62129453998121) (lf 131951059927056)) (node (lf 10671571094) (lf 120410282221707) (lf 68727329415221) (lf 14631067738))) (node (node (node (lf 2885902347) (lf 14630715482) (lf 2885902347) (lf 2885902347)) (lf 6862972516324592599178) (lf 66526426865689) (lf 3359031)) (node (lf 12013707411) (lf 63225878437907) (lf 6510338139) (lf 3285391)) (node (lf 50029859659795) (lf 1663171) (lf 129207784521898) (lf 10201382936)) (node (lf 352291) (lf 15906513101) (lf 1711438235534524508) (lf 16912769148))) (node (node (node (lf 918828891648401546) (lf 933989) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 51133398212635) (lf 3195205)) (node (lf 954862087519273109) (lf 11437260579666835947558) (lf 123709823844560) (lf 3449251)) (node (lf 102815008776331) (lf 4899528711) (lf 139104127639725) (lf 10469810204)) (node (lf 1876149) (lf 6510223433) (lf 3187075) (lf 548918)))) (node (node (node (node (lf 4764852231) (lf 131953878499386) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 12470404363979179180050) (lf 3244315)) (node (lf 96217938911367) (lf 62125695688721) (lf 68725718605853) (lf 3490139)) (node (lf 48930482233367) (lf 1414162721943142426) (lf 57731273252903) (lf 86871082516496)) (node (lf 14832345229) (lf 15638143177) (lf 132506722107568) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 933955) (lf 110510650499207) (lf 110510650499207)) (lf 58827026554891) (lf 14832836821) (lf 3309863)) (node (lf 936845489248256136) (lf 16174686377) (lf 139103322218709) (lf 3457383)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 128108407095464) (lf 85772107743256)) (node (lf 18144022470681) (lf 8634058123378647646346) (lf 134705476960436) (lf 1876131))) (node (node (node (lf 10403029131) (lf 15033221216) (lf 10403029131) (lf 10403029131)) (lf 8633913991695749628042) (lf 66526426767385) (lf 3506487)) (node (lf 14161240211) (lf 1482805) (lf 6376087583) (lf 3457393)) (node (lf 50031738707987) (lf 1646787) (lf 62129722712109) (lf 10201530392)) (node (lf 1400995) (lf 5436432455) (lf 139104597410012) (lf 13087653934))) (node (node (node (lf 25839664226311) (lf 16913309820) (lf 25839664226311) (lf 25839664226311)) (lf 25841409253391) (lf 12765570287955624935450) (lf 3342661)) (node (lf 17044108140551) (lf 1515577) (lf 1859683) (lf 3219847)) (node (lf 120409073868939) (lf 109964519030918) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 56628003282983) (lf 62128917192777) (lf 3326211) (lf 827446))))) (node (node (node (node (node (lf 1335431) (lf 933942) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 132506252353737) (lf 3514795)) (node (node (lf 2080497675) (lf 16912449638) (lf 2080497675) (lf 2080497675)) (lf 97318524510375) (lf 120410684874907) (lf 3408207)) (node (lf 10256632912558071889926) (lf 66524279119897) (lf 1876069) (lf 3473789)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 62129722695729) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 1744981) (lf 3440927)) (node (lf 783713206178758790) (lf 132503030849709) (lf 68725987057693) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 1532077) (lf 1908841) (lf 102264245534736)) (node (lf 17044242358287) (lf 6107537483) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 1777815) (lf 3359023)) (node (lf 3422740499) (lf 32439284441139) (lf 139103053717661) (lf 3359083)) (node (lf 17044376608779) (lf 1515697) (lf 1630362445917274154) (lf 10200989720)) (node (lf 53328528793617) (lf 7315529805) (lf 13872528070710125199416) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 138553498501216) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 14564270233) (lf 3440955)) (node (lf 29139004497941) (lf 1482931) (lf 53332555735073) (lf 3391859)) (node (lf 102815008792731) (lf 1876169) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 1417379) (lf 1504253957957566534) (lf 8658067577) (lf 11677777966)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 1080978823225868432) (lf 3375377)) (node (node (lf 3154370575) (lf 138554169589866) (lf 3154370575) (lf 3154370575)) (lf 96768768688270) (lf 120960977551514) (lf 3539279)) (node (lf 10671562903) (lf 12416524441) (lf 958565) (lf 3408255)) (node (lf 10478164982626875818004) (lf 14027399367) (lf 13577380161131920359472) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 1876163) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 6241853525) (lf 3293473)) (node (lf 114908697059469) (lf 11879702673) (lf 123709890978005) (lf 3490145)) (node (lf 101715094462601) (lf 1482909) (lf 66527500754985) (lf 15369109520)) (node (lf 86441664369572064459407374) (lf 7181262859) (lf 68727597867123) (lf 12483584058))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 1777753) (lf 3522863)) (node (lf 5570453523) (lf 32439284424723) (lf 9298167940976811278492) (lf 3244397)) (node (lf 32437539397643) (lf 680003) (lf 129758144512170) (lf 123155503644696)) (node (lf 53328528744465) (lf 15906480331) (lf 68727329366109) (lf 983075))) (node (node (node (lf 15944059559947) (lf 15705350250) (lf 15944059559947) (lf 15944059559947)) (lf 15906250925) (lf 1794139) (lf 3350935)) (node (lf 117108525703317) (lf 2007221) (lf 106390194929471084095471648) (lf 3375481)) (node (lf 120409073885339) (lf 1026937276964864194) (lf 132507057873101) (lf 13087506460)) (node (lf 1876137) (lf 1504253957554880526) (lf 8658034785) (lf 11677925422)))) (node (node (node (node (lf 1105927) (lf 15369453626) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 63228026200147) (lf 3211543)) (node (node (lf 96216999387271) (lf 983154) (lf 96216999387271) (lf 96216999387271)) (lf 26941189365777) (lf 53332555817037) (lf 3359067)) (node (lf 711652314142883974) (lf 1414164371814629418) (lf 2007269) (lf 3539327)) (node (lf 10537361549) (lf 14564335817) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 40133852274697) (lf 15705071722) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 14832804051) (lf 3260709)) (node (lf 792713258540826760) (lf 16174686381) (lf 139103053766869) (lf 3342691)) (node (lf 828746454143238280) (lf 2072733) (lf 108807456308923179341512744) (lf 9664610320)) (node (lf 10671571086) (lf 129207314768011) (lf 68727597867093) (lf 15033172003))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 8633913991695816810658) (lf 66526963769417) (lf 3408183)) (node (lf 10403111059) (lf 102816485367955) (lf 794719) (lf 3375473)) (node (lf 32437673615371) (lf 1728707) (lf 1941613) (lf 128653061865496)) (node (lf 417827) (lf 14027432077) (lf 1711438235534458972) (lf 11677384750))) (node (node (node (lf 918828892453707914) (lf 1876082) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 52232909905995) (lf 3227973)) (node (lf 1237015) (lf 11437260579666835947542) (lf 15101296856) (lf 3473785)) (node (lf 120407194820747) (lf 6912794631) (lf 139104396091597) (lf 15369207836)) (node (lf 1026919682631073954) (lf 7584096337) (lf 3195139) (lf 1597494)))) (node (node (node (node (lf 4764917767) (lf 12483182650) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 12470512450370236071954) (lf 3490077)) (node (lf 711647915559436422) (lf 62125695672337) (lf 68725987057749) (lf 3539291)) (node (lf 31337759301641) (lf 11584834533905444192282) (lf 1612345848116297798) (lf 9663963152)) (node (lf 990878240020267148) (lf 14564270217) (lf 1085497268139327664) (lf 10604134430))) (node (node (node (lf 92919001325703) (lf 1597554) (lf 92919001325703) (lf 92919001325703)) (lf 58827831861259) (lf 16443449557) (lf 3522857)) (node (lf 936845489248239752) (lf 132503030800529) (lf 123709890928797) (lf 3178857)) (node (lf 972878684850667656) (lf 4228341791) (lf 1925227) (lf 86871619387416)) (node (lf 18144022470673) (lf 5436448843) (lf 66528306077785) (lf 835619))) (node (node (node (lf 13624254603) (lf 128657893703776) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 15101272277) (lf 3522871)) (node (lf 14161436819) (lf 3825639475) (lf 778271) (lf 3482023)) (node (lf 50031738707979) (lf 1679555) (lf 68726792478765) (lf 138548666662936)) (node (lf 1466531) (lf 5436432399) (lf 1056863) (lf 119858445107246))) (node (node (node (lf 1140973575) (lf 15704342630) (lf 1140973575) (lf 1140973575)) (lf 11142112670088899674150) (lf 12765570287405265141786) (lf 3211591)) (node (lf 30238650343447) (lf 31339772813337) (lf 63229100089443) (lf 3375485)) (node (lf 6862900449933387776138) (lf 1646665) (lf 9298226494919463764140) (lf 10469916700)) (node (lf 56628540153895) (lf 62127843385361) (lf 3350935) (lf 1876022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2276396829d0fc1 0x227e1fb84d707cd 0xa02450c39706dd 0x1c3435c48a38102) (w 0x188e3868622914b 0x2192453c6f50c95 0x1d52454c85d0a52 0x116c3ac48ab88b6)) (q (w 0x2172456c89310c2 0x1bca455c8851156 0x1bd436d48af8dea 0x119c1b746db8de6) (w 0x22ce38686469163 0x22d637986f50d55 0x14a42e248b789e2 0x21340ad88189173))) (q (q (w 0x22f631186a69177 0x22fe305870b0bc9 0x1a9a460c70d0ddd 0x1c3438548c38e1a) (w 0x231e2f286a7118b 0x1c3433148c989e2 0x220420087309197 0x233e30286bc919b)) (q (w 0x231437748d18a4a 0x1952469c5e5118b 0xf2c45048c19182 0x235e38686d691ab) (w 0x17942c788d98e16 0x18b6304862c91b7 0x15a433b86ed0d9d 0x1ac4308456986b6)))) (q (q (q (w 0x237612782928c23 0x1b5a46fc20304fd 0x1c542f248b39166 0x238631586070e2b) (w 0x238e2f286090e2d 0x23963c4824f0f19 0x239e1aa83590a99 0x23a620081cf09e1)) (q (w 0xa02475c15b0355 0x235c35c48ed8476 0x23be2b685968d73 0x13dc27c843511a9) (w 0x19da478c48f091a 0x12ac1ad86a10dda 0x23ce2b6854c8957 0x13ea47ac30d03ed))) (q (q (w 0xac41a448f788d6 0x1c0438186a891f3 0x23f608781b891f7 0x1e2447fc10f0369) (w 0x119408781389203 0x241604d80149207 0x241e3eb87f70f56 0x1f5442389050fe1)) (q (w 0x242630586fe920b 0x1aba485c3370f45 0x1b7c345490d8d62 0x244620384fa921f) (w 0x1962346c6b10d19 0x22f427749138c06 0x245619d878c917b 0x1a9c34bc70d0d2d))))) (q (q (q (q (w 0x2466303866a922f 0x189448dc7030cc9 0x246648c869c923b 0x247e41287b50029) (w 0x52490c6970dfd 0x52491c7d5108e 0x52492c7b91052 0x594493c80f0f5e)) (q (w 0x9b419c492982c6 0x19f2496c3491257 0x24be31d835b0bfe 0x197a388c7110bc9) (w 0x12f41b748e391c6 0xc3c47a49318982 0x118623088b091eb 0x60a458c6050c99))) (q (q (w 0x5fa0c1c1850016 0x520bfc00f0026 0x1ef61b781858f7a 0x1222499c1770029) (w 0x212a49ac35506ae 0x197249bc85b09aa 0x24e631582f90c0e 0x24ee28a85170bb9)) (q (w 0x1772313c9130c4d 0x24f61b785bd07aa 0x24fe3fb87ab0029 0x179432686df0e25) (w 0x193a4a0c2830c9b 0x12e41b7464f8c12 0x251638187009287 0x7da303c6070c55)))) (q (q (q (w 0x1eac3eb83250552 0x18ae13687f30ffe 0x1f543f882a503ed 0xc9c47a494790fa) (w 0x1fcc3ff87ab11eb 0x251c15487f08f57 0x2526339835a928f 0x1f5643e87d503ed)) (q (w 0x251a4a5c33503ed 0x18ea4a3c80b0682 0x6da2ffc1e30bfe 0x4240da463b8136) (w 0x24924a7c171129b 0x247a4a8c7e1049a 0x254e0bc817502e2 0x524aac24f0519))) (q (q (w 0x154a4abc17502e2 0x246c32b4959849e 0x257617d831912b7 0x1a124afc1730369) (w 0x258e35389618e1a 0x1e8a34cc7030d31 0x243c31449658bce 0x17ac2f388648c53)) (q (w 0x17b42f8886492cf 0x1fec2f7880892d3 0x216c4a5886692d7 0x229c32c494b8f72) (w 0x110c0cd80f2914f 0x1f624b6c0d105da 0x1e324b7c789067e 0x25be4b78345067a)))))) (q (q (q (q (q (w 0x25c6069819301e5 0x1e82291c5290a45 0x1ae42c7497389be 0x1e9c3ee80148d73) (w 0x110c0ca80f28f4f 0x13fc3cd419581a6 0x217a4bbc79f12eb 0x17bc442497989fe)) (q (w 0x934147497b90ba 0x16641cc853c92fb 0x5243bc497f8b36 0x6b24c0c8190f32) (w 0x17bc449498391c2 0x16724b4c96910c2 0x1b724c2c397073a 0x127442446dd8c0a))) (q (q (w 0x154a4c3c77310ce 0x16024c4c26904e6 0x1b1a4c5c51507aa 0x263e377898d8e1a) (w 0x26462c486db0b95 0x204c4c9c23b0635 0x26562f1814302f2 0x265e0f581f10621)) (q (w 0x26661b884150899 0x1ba24cdc4df0f25 0x9ac2bf499d8dea 0x16742cc828d07aa) (w 0x7e410188610fc2 0x171c17a85271152 0x182c30086ef0cae 0x177c2d386e50dce)))) (q (q (q (w 0x217427f885b0bc6 0x219443385af10be 0x268626d8848933f 0xac43f049a382f2) (w 0xbd4454820310c2 0x180437786570b8e 0x267c37286e70c16 0x13fc2f185df0b4e)) (q (w 0x219c2d7885f10ba 0x166443049a590ca 0x15fa4d3c5570ab2 0x26a62ce859907a6) (w 0x22a442488610912 0x171c1d28477082a 0x1b9437885430b4a 0x1c0430586010d8e))) (q (q (w 0x8ac4d385d30dfe 0x265c1a382e90622 0x217427f885b0bbe 0x219443385af10be) (w 0x204c47a886305fa 0x1ee417e89a505a2 0x11de43187fb10b6 0x1662363c70d0dc9)) (q (w 0xf542bf470d8aae 0x7bc115859d0b32 0x12441e683ba91eb 0x18c0db49a5891a) (w 0xd4c1ab844c934f 0x1fe4101884c9357 0x175448486e4935b 0x177c16885a70dcb))))) (q (q (q (q (w 0x12440b484d29213 0xd5c1af8361126a 0xba419c44d386aa 0x26c637785ca935f) (w 0x1bcc2ea86030e09 0x45408980148de7 0x26d62cd88909367 0x26424dbc5150afd)) (q (w 0x26462ef85590a52 0x6dc06b81151265 0x251437849338372 0x26ee2e385d11373) (w 0x6e40db811512a5 0x11de26b8476937b 0x229e14288a705e9 0x26fe2f182d10476))) (q (q (w 0x18c4e0c26904b1 0x1ee44d189c38646 0x271637d85f29347 0x271e0f180010c62) (w 0x266a4e4c235047a 0x218c4df88131346 0x135c162827700f2 0x26fe26b885e9347)) (q (w 0x116c2e449a39346 0xa544cf88629397 0x1964301864b0506 0x178c03c89a305ea) (w 0x16bc3d0499f89ae 0x273638186e69347 0x26924e7c4d71335 0x212449281730846)))) (q (q (q (w 0x1f8426d809b013a 0x274626b89a59052 0x267e4cf89d3939e 0x21744cf820313a5) (w 0x8ec142499f89ae 0x275626b87fa93a7 0xc143a7499f933e 0x276643288ff13af)) (q (w 0x26542d284711091 0x1bfc33286e70baa 0x191c324860b0c02 0xd240da82950506) (w 0x177c4d2810f0406 0x16bc3fd80790bc6 0x218c42e84ff10ca 0xc143a7899b10be))) (q (q (w 0x11dc43387fb10ca 0x11040794471933e 0x4dc09f83250883 0x191e1cf804888ef) (w 0x11c2373c9a30f45 0x17cc000447189ae 0x5a40db45f38bea 0xc1416888968beb)) (q (w 0x1b624cac2f905f6 0xac42ce46d9928a 0x268e2d785a8933f 0x96a4d2c1731249) (w 0x276e149829104ce 0x27760ed81dd0525 0x7b419c49db93b6 0x8ec3f749df83d6))))))) (q (q (q (q (q (q (w 0x135c43149e19042 0x27960bc848c93c7 0x135c4f3c7b91265 0x2682238c47109a6) (w 0x11c623884d389ae 0x113c23089d70b91 0x11c44cd49a19052 0xb4418f447189ae)) (q (w 0x80c14249d78bc6 0x1826304866c93d3 0x1492336c3051395 0x144428249cb8406) (w 0x232c37f49eb83c2 0x27b625385d09197 0xb1416883231025 0x19c034855493df))) (q (q (w 0x1134016893293e3 0x12241d988651342 0x17542d48493082a 0x180c37786ff0dd2) (w 0xc6433186670c16 0x11c42f185df05a2 0x219c42d87b91052 0x174a331c4d309ae)) (q (w 0x198c43146e98aae 0x454492466389ae 0x134c0b981771343 0x16bc43149f389ae) (w 0x1fec4f9866310ca 0x5cc0bb8813124a 0x134c26b886702f2 0x198e26b899b0286)))) (q (q (q (w 0x266e43189ef0ff5 0x27be3dc89b30369 0x20a433184df0f26 0x1942aa49f389ae) (w 0x27ac4f989f580c6 0x27ce26b882908e2 0x12444f9844b0375 0x27de4e784d30cc6)) (q (w 0x6ec4fb83b71365 0x134c33189f3139e 0x11c426b88290f72 0x198e29485ca88e3) (w 0x21844f9c56d0a9d 0xa0c142889d0462 0xbd432c86030c96 0x11c42f187e10406))) (q (q (w 0x1a1646b8684913b 0xd541db84d713dd 0x11843a748d789a6 0xb444e844d060a) (w 0x27ac03c8095013a 0x26cc42e886510b6 0x121c1d983550f72 0xb440348173124a)) (q (w 0x273c46b81791026 0x177244ec8630ff6 0x227449948d78b5a 0x22764e783550f72) (w 0x134a4f7c225027d 0x10042c7489d913a 0x256e4ad82f493ef 0x22724fcc56d0bb9))))) (q (q (q (q (w 0x27400a489d89ae 0x6d40bc817304aa 0x15d449980631366 0x27ac2aa854d03ba) (w 0x27ee16885aa9367 0x250a4fec067134d 0x250e24484b7896e 0x27a24ffc4d71051)) (q (w 0x27fc4d949e98bc6 0x134c44e8471139e 0x26ce06d81b4913b 0x4c230810b0899) (w 0xcb619682da9403 0x5ec2464a039386 0x1b2e36f86ca940b 0x28262a48a078cd2))) (q (q (w 0xa3a505c2ef0bb9 0xa3a506c26904da 0xbc1054a0f843a 0x28461478293043a) (w 0x1ed63dc84d50f69 0x1ee64ed80670525 0xf3c2ee82ef0b79 0x24dc1de8369079a)) (q (w 0x273a1dec89d08e2 0xb4418c493793ce 0x284e11d854693cf 0x281e2a38a070635) (w 0x1a41de84d7126d 0x24de26a87f8877b 0x8ec409832d0645 0x195c30086c90a92)))) (q (q (q (w 0x27643f084ff05ee 0x217c42e88631336 0x540358a1109ae 0xe9444e84710bc6) (w 0x6ec08a811301ee 0xcb61de89d5139e 0x195c4cdc7030d91 0x80c11d89950a92)) (q (w 0xc8c27f87a70f5e 0x1f043e689dd0e86 0x340ee81df0f8a 0x43c08a89d5065a) (w 0xef40dd80f70226 0x273c44e85e3074a 0x6ec2258490865b 0x265626b8924877b))) (q (q (w 0x5cc4ca80071265 0xcb426983bd02ee 0x2da196c9ff139e 0x182418b43bd8576) (w 0x22ce45982809267 0x6d24ecc4d710b9 0x1426b881312ae 0x273c08980130022)) (q (w 0x27fe26b881292af 0x1ebc50ac1790645 0x1ebe4e781df0f6a 0x134c4ff81791405) (w 0xcb44e7889d08e2 0x9dc4ab84718f5e 0x26fc118823b0f5f 0x135442647b5913a)))))) (q (q (q (q (q (w 0x24dc3fd495790ba 0x26fe08981b4926f 0x135442949ff939e 0x180433289d710c6) (w 0x255c49b89e90c92 0x273c4ff814302e6 0x1ebc3da832d00f2 0x227400580111382)) (q (w 0x7c416d47af84ee 0x97412c81791386 0x124249bc1dd00c6 0x27624abc35506ae) (w 0x1994300864913d2 0x6d24e1c9e313ae 0x4544e189d98286 0x11c44ea8079132a))) (q (q (w 0x273c19684d3126e 0x6d2238c277113a 0x19424889378896 0x11c419689cf00c2) (w 0x11c63da87af09a6 0x19cc269c6fb0d21 0x227423889d08d23 0x2fa196c32d139e)) (q (w 0x15642eb4471873e 0x15241f185248df7 0x180430186c90d76 0x8ec14286490c96) (w 0x16321f1c5e309fe 0x1bd435d46018ab2 0x1b26258836e8d77 0x162a3d7c43d06dd)))) (q (q (q (w 0x150613f85210a82 0x165c2cd82270a79 0x117c231836e8f6b 0x1b224cac44d113b) (w 0x1af42a049c3895e 0x180c30286d70c96 0x195432c865b0c16 0x177c182852905f2)) (q (w 0x150614e82030bc6 0x151a301c2510525 0x22c414046058d96 0x9cc4c5460b8cd2) (w 0x1d2c3a180148c97 0x196614a83488cab 0x212a35ec4db123d 0xba41a4474389b6))) (q (q (w 0x274637f85d6939f 0x2ec15d804b0171 0x271433940b98122 0x271a339c35b0002) (w 0x14824e2c2c7059e 0x1ae629482030d72 0x13424eac4db10a9 0x1ae24f1c32b0652)) (q (w 0x79400a46b98bbe 0x27a6203836e83cb 0x1fe24ffc091036d 0x136c3a64a0389b6) (w 0x13ec1e984f6942f 0x6dc06b81b89433 0x24be49781e29437 0x13da50ec26d0691))))) (q (q (q (q (w 0x177250fc4f9072e 0x1141b7443f887e 0xda4267404583de 0x100427844cd899a) (w 0x288635886e0899f 0x288e3eb80810e49 0x1232512c2af051d 0x13e2513c491079a)) (q (w 0x23142e44a29880a 0x28ae2d788c58bca 0x1c3a516c8c709d9 0x179423c8a2f8d32) (w 0xe9c1d6867288f3 0x122403483ba875b 0x189c0d64a31891a 0xf642bf462785ee))) (q (q (w 0x28ce15e85988aff 0x6a251ac5590a85 0xdba51bc15b067e 0x167251cc46b08d2) (w 0x100c4f44a3b8a4e 0xeac0a5847c93d3 0x165c137857e947b 0xf542a84a3f8b3a)) (q (w 0x29061cb88d506de 0x290e19f81490351 0x14a422d88b70b95 0x1c640df873c916f) (w 0x2ec011804a948b 0x126423e404b817e 0x283e5078292948f 0x245e23d891709d9)))) (q (q (q (w 0x1aba524c2290091 0xfdc2c646af9442 0x292e1fb84ee9443 0xbda526c9f50141) (w 0x2440d948e391c6 0x1c4e38985e48367 0x6a2345c68b0dbe 0x20c4c146df91c2)) (q (w 0x29461fb8588949f 0xd22529c3f509e1 0x1c3c2f24a558576 0x29662538a2c94af) (w 0x1c3a52dc4991459 0x17442f287010e06 0x19f633e835a8e03 0x174a387c2290691))) (q (q (w 0xd0c3eb4a5d8dfe 0x1c2c46184ea94bf 0xc7c30487168e17 0x1b6c2c448c38bca) (w 0x1f9c3f585291172 0x298617e83488db7 0x197a531c32b0fb1 0x1940db465f8ce2)) (q (w 0x299e24985d694cb 0xd2205dc0770175 0xaf42ce8a698456 0x29b607b81b494d7) (w 0x13da537c3f109f1 0x197c17d4a71889e 0x234e46988b894e7 0x29d61ec83d509e9)))))))) (q (q (q (q (q (q (q (w 0x147a46cc8d90bc9 0xfdc2754a778a52 0x19de33b835a94f3 0x29ee2c486d90ba1) (w 0x1996332870314ad 0xe942a947038636 0x56c18f4a7d8462 0xecc258848894ff)) (q (w 0x2a0e0ad847c9503 0x15a233dc67b06b5 0x1c2c2f2456984ca 0xfac4b184ee8e17) (w 0x1a46348835a950b 0x1a72543c2c10e45 0x297c3c4469d8d62 0x2a2619d87d894bf))) (q (q (w 0x153c2a6806b0771 0x199633283189517 0x13ba546c5dd0fe1 0x28bc23d4a8f918e) (w 0x10f427d4a2f8bca 0x24c42ee4a9189f2 0x6d403081b89527 0x2a5e04181aa952b)) (q (w 0x8324f5c35913d5 0x145c2de420d83b6 0xb6e0ef82da8a2f 0x952212c3570849) (w 0x77412b425583ba 0x96e0ee825a84af 0xee212cc1dd04b1 0x76c10543b986aa)))) (q (q (q (w 0xd4e1a9837c8417 0x97216cc1df05b1 0x14542be425d83ba 0xeee1aa83ba86fb) (w 0x16022bec35511a9 0x144c29e45818a2a 0x14160f085048a7b 0x22e2121c1d50485)) (q (w 0x142c29b45bd8bda 0x16ee28785ba8a6f 0xec21bcc34b06f1 0x75412243b1869a) (w 0x14e62858538848b 0x159a2b5c50d0ad5 0xd3c20e45678a1a 0x107e1a7841e883b))) (q (q (w 0x81a120c1d50481 0x764281420783a6 0x14060ec85008a07 0x28da336c5ef0cd9) (w 0x26c30148b989ba 0x235626a8a468c07 0x2842474c5f111d1 0x17c426749dd93ba)) (q (w 0x284625f84f6899f 0x27224aec33b12b9 0xd0c31349c983aa 0xeb61a683ac8c4f) (w 0x245a51bc4d514b5 0x7744e0491789aa 0x22de2f788b69383 0x249ec93b1279))))) (q (q (q (q (w 0x17f400045fb8bf6 0x17de2fb80008bfb 0x78a000c5f90001 0x18cc0f145f98c62) (w 0x18ce31a81e28c63 0x78a31ac63703c5 0x18fc10d41e38c72 0xb9632982e48437)) (q (w 0xd6a31bc67506b5 0x1c5c2f2435b8cf2 0x186637a86188bcb 0x186a172c6f505c9) (w 0x1ac430f461b8d62 0x184e33886128c3f 0x86a310c6710c41 0x1bf42fb421b8ce2))) (q (q (w 0x18c637e86308bef 0x231bc6fd0c6d 0x1bb431940018dda 0x18e637686768c67) (w 0x18d231fc6d50c85 0x1b541ad46358daa 0x18be352862e86b7 0x19ea2fdc6a50bf5)) (q (w 0x19bc2fe46438d4a 0x76e0ed80148bfb 0x520f4c1e90029 0x77400a41e183c2) (w 0x77e0ef801483bb 0x520f3c1e70029 0x1f0400a46538f0e 0x19c63e680148cdf)))) (q (q (q (w 0x5233ac7c90029 0x1f4400a46778eca 0x19ee3e280148cf3 0x7da00ac7210029) (w 0x340fb4007800e 0x4600881f6801b 0x140a0fbc7b303ed 0xd44280450386a2)) (q (w 0x140e28485028a03 0x612280c5090a01 0xd642824185905e 0x7861ac81e08a0b) (w 0x194a0fbc82f03ed 0x20cc33746538f1e 0x19c641f86708cdf 0x19da33ac83b0ce9))) (q (q (w 0x210c33c46778ede 0x19ee41b867a8cf3 0x264a00ac7290029 0x17ac51b46a5867a) (w 0x1b5634c86868d63 0x7ac376c53d0b39 0x1ed437ac9b704de 0x1c5e19d87d68dfb)) (q (w 0x77a390c1510631 0x1f7a3b2c00d000e 0x1a6452b478789b6 0x11e61d584788f67) (w 0x1f06296852f125d 0x2c06e89c10645 0x22fc37f85d48f8b 0x1f3646c858c8f93)))))) (q (q (q (q (q (w 0x6da314c6290355 0x1e43c487d18286 0x1a741f58a3d08fa 0xeac3898715121e) (w 0x167413789b69327 0x9cc1be4a378b2e 0x6dc02d819e86fb 0x23642c44a4782ca)) (q (w 0x2a6624e8a3c94b7 0x67c06882ed01e1 0x1a2c1f540f1836a 0x2a6e2618a288d17) (w 0xc9c12cc06304b1 0x2a7e0db8323153b 0x2a862c686d90ba5 0x3400880070f4d))) (q (q (w 0x18a631483ea9547 0x61a552c3051189 0x1e40dc4aa7800a 0x20c1fd86289553) (w 0x2aae3d9847c8c53 0x12323e6c5590f99 0x1222556c143082a 0x155c5454aaf8796)) (q (w 0x14a453d85590fd2 0x16bc25784930fd6 0xdbc25e87f10fda 0x27ac3f387dd0fca) (w 0x26743444ab187e2 0x2ad61bb83ec9567 0x106c1d6407f80fe 0x136c23d847d156f)))) (q (q (q (w 0x6dc08a8a4c9573 0x1fc55c8143036a 0x14b43eb83430f12 0x1a5c45f88af0b8e) (w 0x1bfc38282fd12c2 0x155c2ca85d10692 0x1e943f187dd1516 0x27ac3f687ef0b5e)) (q (w 0x1f9c205872307e2 0xfaa03fc7df09b6 0xb1403c85a71566 0xf9a526ca9f036e) (w 0x454487899506e2 0x5d423e87a70d36 0x1f64526814302e2 0x1f5c1a1833b0f12))) (q (q (w 0x1fa427f89930756 0x10dc249842700fe 0x1fb42d784bf0ece 0x1f9c1f884bd0fe2) (w 0x1f7c3f78ab109b6 0x1f743f2836f095e 0x1f94548836e80ff 0x248423d4a4d8fba)) (q (w 0x1fe03f8a4c9243 0x1b82526c4930ba9 0x155c2cd4a9f8d3a 0x1c5e38b87d89563) (w 0x175439085a308f5 0x2aee2d185d49567 0x160255ec5570a99 0x1fc27b4abf84d6))))) (q (q (q (q (w 0x2b062ab858880ff 0x1b6e2d785590db5 0x1fa561c02b03b5 0x1f743f2836f08be) (w 0x1bce37985c880ff 0x159e2b386430da1 0x13d2368c6db0fd5 0x2540dc46db881e)) (q (w 0x16f44c78a34958b 0x2b24c7c5af09fe 0xbf408f8349052a 0x1f6416887d6823f) (w 0x15343f44ac782de 0x2a9655287d69593 0x2b2e50081110f4d 0x24ba566c45f09ed))) (q (q (w 0x163a567c5650ac6 0xbf42e08349052a 0xd2413682c295a3 0x1bbc56885ca95a7) (w 0x2b4637785c50dae 0x1e9a536c14314d9 0x162256ac17702e6 0xdf42ee4ad78ab2)) (q (w 0x2b6e1d2848895b3 0x2aca56ec32104a9 0x2a32559c49d02a2 0x24f2546c5ad0b5e) (w 0xbbc28b493d9416 0x2b7e50c807e9417 0x1fac3f483ab131d 0x14143f387b50a9a)))) (q (q (q (w 0x1f941ec83cd07a6 0x2b863f7807f0fda 0x100c28286d11591 0x13e41f883cb07aa) (w 0x1fc3f687e515c2 0x24f2368c44f0fde 0x1fc426084f907aa 0x1fc1b487dd0da2)) (q (w 0x1d12368cadf0fbe 0x16bc2278465154a 0x282e50585dc927b 0x1d9a552c07907d5) (w 0xf342a64ac9866e 0x150c131856a95bf 0x1f945514ae18a92 0x1a46348841e9547))) (q (q (w 0x1f84571c49b1591 0x1c2e1fb870a95cb 0x23142e282190a6d 0x22bc27f85a115cf) (w 0x1b043678ae10e22 0x11e420b86370c72 0x168652b899b0756 0x1fa41d584ff0a85)) (q (w 0x166a570c5570ada 0x1fa4574c56d0582 0xfcc1fc85a10e46 0x243427583f107ea) (w 0x1fc43ed87e30e2a 0x2b943f7870b0fd6 0x1fc43ef87e10fda 0x131c264836e8b43))))))) (q (q (q (q (q (q (w 0x13260e08ac8898f 0xfc41fc8a870b35 0xc3c5514a8789de 0xcd4572c3310692) (w 0xfdc294858f052a 0x1e455a8ab895d7 0x1e2448088fd0286 0x2b8454384c909d2)) (q (w 0x1b5c3f38aeb0fd6 0x1a644cd868d121a 0x1f8c52b8715117e 0x1d1422884570f4a) (w 0x1fbc3ef8ae308b6 0x1f842d087f10fda 0x13a62ff86d28993 0x2a8a21fc43d087d))) (q (q (w 0x282a15cc2bf0572 0x8542e342bf887e 0x1f222d0c5330b1e 0x15642e846d38b5e) (w 0x2ad624c86d2950f 0x2ad423784e10991 0x16bc2ea44c98fde 0x2ae60e58ac8956b)) (q (w 0x1f9a570c3651415 0x13243f64ae395d6 0xc3c1868aa28993 0xe4c1c7859695d7) (w 0x166c1cc85988727 0x2bb61ee851e8733 0x28c2577c2c10b39 0x16bc2e94af18aee)))) (q (q (q (w 0xf141e083e695e7 0x166415c840c878b 0x282c1b283690b2e 0x16b417785c50a4e) (w 0x2a8a15cc7ef0bba 0xb045724af58662 0x2ae43a281cd0e46 0x2b961e783ba9573)) (q (w 0x1b0438888af15cd 0x5a424646378c6e 0x2b9e1978aa28d83 0xb7c0f185650ba5) (w 0x190c35a85010b4e 0x28ac2d085c50a62 0x1c44457899d0b5e 0x1c4c36e8a57128a))) (q (q (w 0xcc415d8aa295ef 0x73439183350692 0x2bee17e8ac915f3 0x1a8631c86a10959) (w 0x169c2d280cf0839 0x15bc1d9854c95fb 0x2c06197800c95ff 0x1c8c581c2c10691)) (q (w 0xec2582c2fd07f2 0x2c1e1f683e700a6 0x2c1457e851909fe 0x18e44a4868109a6) (w 0x28ac2d785c50a5a 0x22bc4ce87db0fc6 0x128c38a868d0e22 0x18dc3f58b05893e))))) (q (q (q (q (w 0x1f6c3f183f507ee 0x18de2d7849f0946 0x1fb43f78b050fcd 0x15645794b058992) (w 0x2c143f585bd15ee 0x127c3f685af0c6e 0x1e943ed87e30946 0x1c4445784c90fde)) (q (w 0xc231bca57128a 0x45404a837b007a 0x6ac0fc878915aa 0xf741ef87230a4a) (w 0x50c55c84f107f2 0xe941d4848f0d42 0x13fc2d285430b62 0x10841b7837f0fce))) (q (q (w 0x15dc3f48a31082a 0xae42ab856d0af2 0x1f6c3f187e50fba 0x18b424984e10fde) (w 0x22bc4ce86bb0bca 0x243452b899b0e22 0x1f7c31b87f10e2a 0x2bec462403d8992)) (q (w 0x1c5448684f10fe2 0x2be457587448d43 0x2a341398ac90396 0x13c43f884930d42) (w 0x1fac38a890d07ee 0x1fb431b87ef007a 0xaf415b8ae6807b 0x14642e382fd0692)))) (q (q (q (w 0x138c3f384ff160e 0x1f6c3f186390d02 0x16bc251845708a2 0x1f5a31bc4a70ece) (w 0x171c2b281e30602 0x16843f385290b12 0x1b7457e86370fd6 0x1c4c4ce88af0d1a)) (q (w 0x252426987110e2a 0x1f8c25185af0c86 0x114422b87a50fb6 0xf242b4463789c6) (w 0x14a42b4c5890b1e 0xedc56e848c8d03 0x15342a7843904d2 0x1fac2b689f91416))) (q (q (w 0x1f6c3f1853f0d02 0x27ac3f884930fde 0x78c11b8a628d43 0x14842ab81ff0a8a) (w 0x2bf42d985bf151a 0x1f8c321894909a6 0x298e27f87a50fb6 0x2a361e483c10a85)) (q (w 0x1aec3f78a630fad 0x295c4cd8711133a 0x1fa427f8a8d0fd2 0x266c36e87e70d42) (w 0x18dc3f88a570e26 0x115c26487df0926 0x1fbc01e84e308a2 0xcd455c403d8fda)))))) (q (q (q (q (q (w 0x1b1225dc4bb0ece 0x16bc3f646378bfe 0x2bc415c46a18f92 0x2b1c2474a638fba) (w 0x2ae42d583a50ece 0x155c2bc84150a86 0x1fa427082b914c6 0x2ba43f484ff0976)) (q (w 0x1c44457899d0fce 0x1fc43f68a571336 0xfc41fc87230d42 0x1c54516890d09d6) (w 0xf43f7870b0fd6 0x13b215cc4c90fbe 0x1a8225dc5d511f6 0x952350c7ef007a))) (q (q (w 0x298e246832104d2 0x12dc1c98acb0899 0xe4e3f287dd14c6 0xe4c21084811415) (w 0x15342a783b3076e 0x150a1c9c56d13d6 0x298e2fc83a90ac2 0x15242b080510481)) (q (w 0xfcc1d483eb0a86 0xb44349863f06b6 0x1f6c3f185a715fa 0x18fe53189488ac3) (w 0x1e9c169804d0be5 0x3dc085811111c6 0x282a531c7a50fb6 0x150c19185570906)))) (q (q (q (w 0x1f6402683af1382 0xb1416982d10be6 0x113420a84210b56 0xddc0ff863f14c6) (w 0x16cc28f852106e2 0x1f5c2b085bf0b86 0x266c34687e709fe 0x295c38a86bb133a)) (q (w 0x1fb41c987e90e22 0x113c3d287db0fc6 0x116c3a2845108ae 0x13243ef87ef0572) (w 0x1fc21c9c6a10fe2 0x116c3a286d315c6 0x1c4c36e87ef0572 0x1fb41c987eb007a))) (q (q (w 0xae62d78a86807b 0xb6a1c9c3b7091d 0x158619184c985ce 0x23ba2e1c8bd0351) (w 0x13da31fc397073a 0x27a427c46a19472 0x165c1ce84fa917b 0x27062ab859e91df)) (q (w 0x16023e2c0df0f89 0x298e2aa854d0496 0x25b609f896d0281 0x2442543cacd1179) (w 0x13da368c6d108c6 0xe94247493d927a 0xf449e87e09573 0x29343f887ed0fde))))) (q (q (q (q (w 0x1fbc2d78a57128a 0x282a49ec7f10fda 0x13e403f83d506d2 0x2b045454ac7943e) (w 0x1c4c4c986dd0fd2 0x1f9c4f583f10a52 0x118c36884fb0fd6 0x131425987670fbe)) (q (w 0x2b1c24989310982 0x1f8449e87e50fba 0x282a01ec7ef007a 0x34407946d18aee) (w 0x2afa3f3c13f0282 0x1fa62a6855507b2 0x18ce31986410485 0x129c27788fb0bad))) (q (q (w 0x10f41e988a091f7 0x24f62b785969143 0x264e388899d0b49 0x2af62c483a51579) (w 0x2afe1b2836900fd 0x24f255bc417156d 0x3fc0d4493d93d2 0xf641e784889583)) (q (w 0x2b261fb8ad6958f 0x1632565c26b04a9 0xb242d34ad58d5e 0x15cc50545b58b6a) (w 0x22d42764ad786de 0x2b7619a8af4916b 0x1482571c3650995 0x1eba573c52f03fe)))) (q (q (q (w 0xf3c2cb4aeb879a 0x18fc21f836e95e3 0x1a40db463f8ada 0x1bd61e786f495e7) (w 0x1ed2578caf1146d 0xe2428f46f58dea 0x2bde058804895eb 0x163a368c3690da1)) (q (w 0x246418d46af8d5e 0x2b5e4988ad69233 0x2b762ce82bd15b9 0x2be63f085ef0fdd) (w 0xf43f885e70fdd 0x2c1649884f695f7 0x1fba313c0ff0c4d 0x2c2601e87eb0bda))) (q (q (w 0x1f741ce893109f1 0x2be427d8add0fca 0x2b765848afb007a 0x1f943ee845f13d1) (w 0x2b744f484bd09ee 0x1f943ee8afb1612 0x13e201ec03d15f2 0x2b5426747dd8966)) (q (w 0x73425d44cf8802 0x178455044bb894e 0x2a8619487168fcb 0xaec55183250e2d) (w 0x2a843b384bb0e46 0x9b401e85e10b5e 0x1f8422783490fda 0xfdc2c74ad58fde))))))))) (q (q (q (q (q (q (q (q (w 0x17842d786f295bb 0x1d9c25387ed15f3 0xbf4227803d1542 0x16dc5678a2095f7) (w 0x172429985310b72 0x1aac36e88af0b96 0x1e943ed87e30d5a 0x29e2510c03d0bc2)) (q (w 0x172a584c03d0bc2 0x22bc51085d70b0e 0x2c2435486ab128a 0x1fbc57d8ad49443) (w 0x2b3a56ac7e10fe2 0x2b7257dc5b90b6e 0x14cc2e582150bc2 0xc242e54b098bc2))) (q (q (w 0x163a184c5e10a66 0x2c2e2f083fd0a62 0x1fbc5858b0915f5 0x251445785d50bae) (w 0x1ab435486ab0dba 0x17843d287db0fc6 0x29e401e8349052a 0x1d9a53cc03d0bc2)) (q (w 0x1fba550c4a71542 0x25142c785d50b7e 0x13bc35686a90dba 0xaec0e087230802) (w 0xc941948aa30ece 0xa542f0878912de 0x2a8453c834904da 0xbb409d496f807a)))) (q (q (q (w 0x8940588ad29613 0x1d14087813f0372 0x29e44b787ef08b6 0x1fac01e83491542) (w 0x25be0a8847a8163 0x2b543f080b10fe1 0x178451087ee8163 0xf455082fd007a)) (q (w 0x10ec0794a218fd6 0xb4011844d0272 0x6e40b381750f4e 0x1e240878901129e) (w 0x1f5c19d83430fb2 0x1fbc22d8745061a 0x1fc4058803d1442 0x24fa058cad50fc2))) (q (q (w 0x1e26030843b82c6 0x1d1a3ecc2770141 0x93c1914901821e 0x202422d89009443) (w 0x29e61d5847c9203 0x2a862988533159d 0xc8a21dc1650875 0x55c2fe4ad584a6)) (q (w 0x5642fd4b0b82a6 0x12fc1b74b0d82aa 0x5e42484b0f8986 0x2c4e17383229623) (w 0x1ffc008800d127d 0x245e24d8916962b 0xa4258ac0071629 0xacc1474b17812e))))) (q (q (q (q (w 0x2c6e153828e9633 0xa32364c43d0d91 0xacc1484b1d84b6 0x2c7e0b381b68567) (w 0x289c248824f0775 0xeac2a44b218646 0x2c962cc88049647 0xee2593c1710369)) (q (w 0x2ca62aa854f079e 0x2c52595c4470371 0xc3c1a44b158ffe 0x2022597c2bb165b) (w 0xcbc58a4b3188b6 0xe840254b338666 0x82a59ac0bf045a 0x16fc2e842218442))) (q (q (w 0x174636b86ff0b12 0x2cde19383251629 0x1a92552c5e31549 0xfec39246a582a2) (w 0xc3c58a4b39900a 0x13740d54b3b861a 0x7e41494b3d8296 0x2d060e68760967f)) (q (w 0x169a5a1c4b70919 0xa9c4bf4b4585a2 0x193c1404b4783d6 0x180411d88b29693) (w 0x275e11889d69167 0x174a5a5c0d903bd 0x44c4af4b4d8abe 0xa7e14f81e292bf)))) (q (q (q (w 0xa4a5a7c24d0ac1 0x6e25a8c1dd03b6 0x5dc4d24b53822a 0x256e4ad8318934b) (w 0x15325aac3d90b01 0x1952565c5551596 0x7f44e34b578226 0x13fc2d241fd840a)) (q (w 0x2d6e14e872696b3 0xe945aec5570aa5 0x16a64e685a896bf 0x9fa35cc29d0d71) (w 0xb4417a427f8c9e 0xd4428489c696c3 0x2d96139858096c7 0xbd25b3c4011121))) (q (q (w 0x26e42e94b69860a 0x2db6101885c96d7 0x215a51dc3f11475 0x271a5b7c8530b5e) (w 0x63a037c06f00e2 0x169a038c14d01ca 0xf3c2aa4b7189fe 0x23c38e43cf8a9e)) (q (w 0xfec2c74b73810a 0x1936326828496eb 0x2dde1a283410f15 0x25025bcc08f1305) (w 0x2db43fd49418406 0x2dee1fd872c96db 0x2df61d984b1091d 0x20743ce81490ef9)))))) (q (q (q (q (q (w 0x2e0625384ec96ff 0xfaa5c1c5710a9d 0x17c45284b8587ee 0xf3c5b2854e94a3) (w 0x24ce49985e4970f 0x2e2612085fb0c89 0x19c25c5c2af0e6d 0x2e3643b800d000e)) (q (w 0x2e3e15482a5000d 0x2e4615482a51719 0xa325c9c94f0f2d 0x7dc006800703ba) (w 0x76e006800703b6 0x205c0068007124d 0x76e0fb81da972b 0x249a5cbc46509ed))) (q (q (w 0x26c4838b998676 0x9dc0da81b7021a 0x2e7604e81b89737 0x2e6449f4b9f821a) (w 0x204419d87f89733 0x2e7c0bb8b989743 0x24543c54ba39736 0x2e960b9894c922b)) (q (w 0xd045444ba39746 0x1eac19e87d69513 0x166c4024ba79512 0xfaa5d4c3f107f6) (w 0x1b562f1847d0daa 0xe941d589891005 0x1e41398ba90daa 0x12740a88269051e)))) (q (q (q (w 0x1eac3b4880b0e4a 0xa3c04c83350666 0x1eae1938ba704d2 0x34147809b0f2d) (w 0x2e7c3cb4ba9849a 0x6140ed4bab800e 0x2c541a18bab1752 0x2ea45c980109753)) (q (w 0x2b0a5c9cb150686 0x2b0e147828d00c2 0xc3c18683271725 0xc9c1a08aa29727) (w 0xc345c98ba9966e 0x2e9e5d38b93861e 0x2eae1a1833f0fe5 0x2e6c5d5894d1229))) (q (q (w 0x2eb65d589151737 0x2eb413487f71585 0x2ebe5c98ba71676 0x2ebc0b987ab1741) (w 0x24545d38b3b175a 0xa323d5cb931756 0x203c56180050416 0x2eac48a82691736)) (q (w 0x2eb60088b949737 0x1eac19d88171736 0xc3c1868b93174e 0x297e5bb8a5e8f57) (w 0x24523d5c3470f55 0x440ed4b939756 0x120c21b842483b7 0x1c00686529737))))) (q (q (q (q (w 0x1a141f54ba78f2e 0x1a161fd83ab0c02 0x2e9e3cb8011174d 0x2dae2f08b6b0b8d) (w 0x1a125d7c3fb0e39 0x2daa342c5e30bc2 0x26da5b5c5590a52 0x2ec62cc859d07aa)) (q (w 0x6ea5d9c4230899 0x17225dac10902e2 0xeac54248b5916a 0x2a162f185e107f2) (w 0x88c5dbc21f0519 0x124451383ba9773 0x15e62bc8b468777 0x15d612485750a9d))) (q (q (w 0xa2a513c09d0375 0x1e0a5ddc223043e 0x24925dec4990936 0x2efe409817502e2) (w 0x2f060f9857112fd 0x2f0e3b381cb0e89 0x116c48bc5e1122d 0x1e0422d873c978b)) (q (w 0x215422d874c978f 0x1d9c5e287449793 0x22da5e2c7ef0fbe 0x27a42ce4bcb87f6) (w 0xd601a806e979b 0x2f3e04e809b1731 0x2e565ca833b1629 0x2f46409849b0ed5)))) (q (q (q (w 0x4458a833b102d 0x2eec105829297a7 0x44c08a8b9900ce 0xcf43eb81b9036e) (w 0x15cc4ca4bbb8676 0xfb41d283710a9a 0x11ea2b9c5e307d6 0x115422e85a30ad2)) (q (w 0x1b5c568831d0b8e 0x25843048699115e 0x15cc34786870d12 0x17842948bcb0ff6) (w 0x1fdc3fe87f50bc6 0x1ffc282853f0b9a 0xc7619d8801100e 0xc72282c56d0b31))) (q (q (w 0x96c282880507f6 0xce45db833b0462 0xba418882a90456 0x1e2406e87690392) (w 0x1c940da8ba10286 0x26404d811312be 0x2eec03c809d120e 0x1eac3a3899705fa)) (q (w 0xcec19e87d71012 0x15a610f820a863b 0x168e147828d013a 0x16bc29385051045) (w 0x1aac457866d0b96 0x26c12d83f909e2 0x116c54485e30bc2 0x1e2617483108d13))))))) (q (q (q (q (q (q (w 0x168c3448291043e 0x207c40c8bcb103a 0x2a244cb82fd0bc6 0xc743a488210fe6) (w 0x2f2c40c46898f56 0x178c34482b1103a 0x20843f98a8905fa 0x1a263d5831d0e92)) (q (w 0x14c43008643053d 0x2a1a14fc5e10612 0x140a184c2b11352 0x207a483c5ff0d6e) (w 0x208417e85c90b5e 0x2f324d4c5e1063a 0x2ede1588a87097a 0x2eee40c8529103a))) (q (q (w 0x172c29389a91046 0x205c40782fd0bc2 0xc743f98a891042 0x203c2938bba9353) (w 0xf9a5ddc821102e 0x1ee40db4bcb8756 0x2f561d583ea8f73 0x7e43dc807907f6)) (q (w 0x178c40d84ff0a42 0x15ca3dcc8a512c2 0x44c1fd81b501ba 0x205c4078079179e) (w 0x27722b9c7f31512 0x4545cc88a580ce 0x2e660dc81b70226 0x15cc4af87b91741)))) (q (q (q (w 0x207c4f58b99179e 0x2a245db881d1032 0x258440788170fe6 0x1e2611587888ae7) (w 0x2a243d58bbb0ae6 0x26fa2b9c31d0fe6 0xce45e787b982c6 0xc44154821f0522)) (q (w 0x1fcc54487ab132e 0x15cc5ebc2e9063a 0x1a2440989a90dde 0x2a2c12d49a9863a) (w 0x26c14a85570b46 0x27ac5cc858f0b12 0x2edc25986d7103a 0xfc45eb8bbb0ae6))) (q (q (w 0x113c27b8a1909f6 0x1a2440987891352 0x203c3d589970bc2 0xc743f98a89102e) (w 0x13dc22785ca8d13 0x2eec2b984c50dde 0x2a2441082fd0bc2 0x204c0e4876b0fe6)) (q (w 0x1eac3a48689039e 0xa3a2b9cbd7063a 0x44c08a892700ce 0xabc04c81b9036e) (w 0x1fcc54485730e4e 0xc84147431d863a 0x4540ba8015055e 0xc740dc81b70226))))) (q (q (q (q (w 0x1a260b889be8ae7 0x27404c809b0029 0xc7434485731353 0x289e08a8a268ae7) (w 0x774545c4230775 0x9340bc8957144e 0xfe42784a27849e 0x126c078876e976f)) (q (w 0xd840e78a850926 0x278c22384f6950b 0x6d403a8a8512a2 0x247c190836106be) (w 0x2740ee867b0caa 0x91c054827700f2 0x9343448a27049e 0x1d419081b680eb))) (q (q (w 0x1d62b9831d0f56 0xba418882a90b45 0xc8a03ac7ab00ea 0x2546174857385b6) (w 0x1f7e3ef83410ff1 0x24fa4f1c06b03b9 0x1fea3d3c7a70682 0x215a542c7e10682)) (q (w 0x2eee5de8771094e 0x2f5e39d85af0e6d 0x22d25ecc5af10a5 0xc7245ac5e30bc2) (w 0x2f0c5e24bdb8656 0x2cc40e48916978b 0xd0439287470ed2 0x2e6c27b8a85178a)))) (q (q (q (w 0x1f7c0a18415088a 0x2be624e8af8950b 0x1da4404880b100e 0x1fbc57c87ec978b) (w 0x2f141a087670fe2 0x2a143ef844d089e 0x254016817902ce 0xbf408a81b9036a)) (q (w 0xc7434480750f56 0x28642684a8597b6 0x18c4a84af989ee 0x2a143d38175036e) (w 0x254618e868900ea 0x1fae40283410fd5 0x1da542c4ff1001 0x2f1605b80bd07ae))) (q (q (w 0x15825edc95114bd 0x2f7e3d38bdd80c6 0x2f7c0058a550141 0x6dc0148bdb17bf) (w 0xc9c5518a5f036a 0x2f7c59b4aa3864a 0x6dc0148aa30682 0x2a8e5ed8a5f036a)) (q (w 0x201a5d4c3251751 0x2f7e3fe87a9156e 0x1a6c36e8b5d0b19 0x178c2f08bdf08f6) (w 0xd2414a86851006 0x1c941fd86d5074a 0x297c0dc80790fd6 0x2f7e1b988008d37)))))) (q (q (q (q (q (w 0x1a1c4a28b5d0bad 0xe9434d8bdf07da 0x1a141fd88030daa 0x17843b48725093a) (w 0x1fac1a482950bc6 0x1a1e52f81b900f2 0x1b841f683850b1d 0x2b4307861112c2)) (q (w 0xfec2f185e1006e 0x1f8c55b87ec806f 0x10cc1d6469b8f4a 0x1bfc038818f0baa) (w 0x11ec34f86970c42 0x1d140e480370d36 0xfec07986d5026e 0x2c4391849d157e))) (q (q (w 0xd043f187a50ece 0x17840dc80790d0e 0x5c3ef8a5f0bc6 0x1fac1a48947052a) (w 0xc8411282bd022a 0x59c0bc832b064a 0x5d40b887a70286 0xd2415d8a5f1546)) (q (w 0x4da01bcba917b6 0x43401f813f0882 0x2c6190828a80e3 0xa944398325000d) (w 0x16321d6c2b10552 0x15641fd847d153e 0xa4c12787570756 0xa5415783ad0e32)))) (q (q (q (w 0x1d7c017849d0162 0x50c0bc874d0e7a 0x17840db8b9f0372 0xcac01b809d0bc6) (w 0xeb631583488163 0xc4c219c7470f56 0x2e3a220c03704ee 0xd243cb862b864a)) (q (w 0x11041a1873f0f56 0xd22058c0370162 0xc945d344418f56 0x1cfc22082a9054a) (w 0xd0c2194441806e 0xdc13b83130882 0x110611281368867 0x2d42343c175036d))) (q (q (w 0xaa4152832503ee 0x1a6e01b86870692 0xc8a34fc7ab176a 0xa2419281f703be) (w 0xd2404d82a50552 0x1a14195890483bf 0x19d4594867b0dab 0xd2414a82b10512)) (q (w 0x7840ef817912a6 0x1e43d582771352 0x1a7c4a780370136 0xaa419280108d3f) (w 0x1a2432a46e1854a 0x10cc34f80370136 0x5c40db47238162 0x1a7c34386548ecf))))) (q (q (q (q (w 0x1d9c39180b10866 0x2c619484330e46 0x10ce5d383431629 0x77a343c24f1651) (w 0x6dc01b809d00ea 0x237401781b883bf 0x784594469f813a 0xa4a34fc24f0d3e)) (q (w 0x6e40178321013a 0x1a7c33d809d0e47 0x77c0bc8175006e 0x27439181de8d3f) (w 0x1d434d4723806e 0x77c39180370362 0x6e403c86d480eb 0xabc15880150cea))) (q (q (w 0x1a7c01b8277052a 0x5d40bc8723123e 0x76a03ac07503be 0x1a6e19383251772) (w 0x5d40c283490642 0xdc0ef872300ea 0x2c4d983ba80eb 0xd8c1b284d083bf)) (q (w 0x1b565dd89868d3f 0x1d234fc69f143d 0xd0c3ce40758d12 0x2ad44034723900a) (w 0x116c27686a9128a 0x2c40de85e30bc2 0x1da4195880b094e 0x1c8a3b3c3290686)))) (q (q (q (w 0x202c400830916d6 0x201c2d788031012 0x202c21981ef0026 0xdc4aa83431012) (w 0x8ac10f82fd0656 0x20243b387fb0692 0xc9c19284330686 0x2dac3cc430980ea)) (q (w 0x93c3cd8bb10e46 0x1e8c3cf86e71772 0x8ac3c587a1060a 0xc9421983090ecf) (w 0x2c403a83270656 0x1aba184c349006e 0x133c47485b71542 0x133e0e484010976))) (q (q (w 0xa9415483250865 0x1d401b83090d5f 0x155c5508b248613 0x251445785d70b96) (w 0x16dc2dc86a90d56 0x116c25388b509da 0x1ea43fa85e30bc2 0x93c5d846a98ffa)) (q (w 0xea414f47a5851a 0x1b744578aa50b12 0x1bfc383870512c2 0x1ff43d487f50bc2) (w 0x25c39283fb0ab2 0x1fe214fc5b90b6e 0x1fdc249849d11e2 0xa7c37943a98ffe)))))))) (q (q (q (q (q (q (q (w 0x200214fc5e10df6 0xfb42a285890a32 0x1c1c4b0898d0dba 0xea437d829f0ba2) (w 0x200c392855907f6 0xc840ee8079012e 0xa44118824f049a 0x2c42f185e11772)) (q (w 0x1da417e87f70612 0x1e9439188090652 0xc9c59b821f0456 0x1fec03a80370b9a) (w 0x8ac0de88090d52 0xbf41948b370ed2 0xc4c1d683430162 0xa7e1a1803704ee))) (q (q (w 0xa7c184c32b1015 0xaa4219429f8686 0xdc192829f054a 0x1abc01b429f80ea) (w 0x82458b43a980ea 0xc943b38ba6875b 0xea41a483270656 0xdc0588075053e)) (q (w 0x1014204836e806f 0xa4017829080eb 0xea62f485d28163 0x5b61db816d091d) (w 0x104620883630825 0x2ee4148806304b5 0x104e111821f03d6 0x4e2219c5290b15)))) (q (q (q (w 0xbbc4fc40438086 0x136c1d5868a85df 0x174603c828e8a33 0x13d2345c99d0b55) (w 0x1a6453c46a993d2 0xeac3c846af94ae 0x17a42ac8a5a8de7 0x1c8e11d85448e0b)) (q (w 0x226a3b3c4990f21 0x1e9e4b388670bde 0x1f7e27f88d10e25 0x1f8e19e81511555) (w 0x1a7a3f5c7ab0275 0x2ccc008840f0662 0xaa4158826d12be 0x2e641a48bcf0132))) (q (q (w 0xc743fd8a1909f6 0x1d1c3ff8b931662 0xcec3eb8313089e 0x9cc4bf431d867a) (w 0x116c39f48b583e6 0x23a636e8b7491a3 0x24161b28369081d 0xa324a3c3ab111d)) (q (w 0x24043f5495580c6 0x113c3fd8b1505da 0x1f5c1a482a9054a 0xc743d5833b067a) (w 0x259e1cd80488fd7 0xd244b682a9055e 0x1eac5cf84fb09ee 0x113c3f587d7130f))))) (q (q (q (q (w 0xc7618e833b067a 0xc4c18e833f1229 0xccc1978ba6863b 0xfc088813e8fd7) (w 0x25564aa8290922b 0x26a61b18a391221 0x26ce15e82b7174d 0x6ea52dc40b16e5)) (q (w 0x6f456041bb8226 0x2a7e04d897c94bf 0x2a8e15e82b71629 0x1da552c3f71009) (w 0x5243b4405f80be 0xad415d8b149557 0x2b0625a88f0957f 0x6b258bc89d09f5))) (q (q (w 0x118c3644b25811e 0x1ffc3fb8a03166f 0x43449f4b5d865a 0xa7c5d54b6b8212) (w 0x2e6e06e8b9a853f 0x2baa2bfc5150afd 0x13745414aeb86aa 0x18062f486009507)) (q (w 0x2ad23b2c0110ec9 0x17a437d4ab58bce 0x2ea60868ac48df7 0x2e4a2bcc1f30af1) (w 0x92458d4bab979e 0x2e565e98b94976b 0x2a5a51ec4db1479 0x136c54c4a9789be)))) (q (q (q (w 0x137626e88ea9533 0x292a475c1d916c5 0x24d45184a4b8be2 0x1a461a7869096c7) (w 0x2e22564c5f11591 0x7ac5e04b8983aa 0x1c60f680709783 0x234a0efc17303bd)) (q (w 0xc05c48d38bda 0x28ae2f38a2a8173 0x1c2a53dc5e914f5 0x137c314470b8be2) (w 0x16862f685a08c53 0x2a82567c50d159d 0x17ac25d4aa18a16 0x2bee2868afa8977))) (q (q (w 0x1f020fec1d303f9 0x2e645c947c18a16 0x47e08d811e9733 0x292568c5ed15a1) (w 0xee2051c0a30006 0x2962a6854f00d6 0x13723b2c1f70ec9 0x135c5c2433f867e)) (q (w 0x292e26b8a4a89bb 0x2d1a15cc5ed0571 0x2c5a74b4783e6 0x1c60028070969f) (w 0x11e2385c4d70e15 0x17ac47d447989b6 0x22ce2f488b291f7 0x1e0a340c5ed0d01)))))) (q (q (q (q (q (w 0x2eb25c2c8670382 0x14a45684bad902e 0xc744048bcf9002 0xcec4034bd38676) (w 0x104c282880a97b7 0xba42e481db0b5e 0xbf43d58789132e 0xc742f082b10692)) (q (w 0xcec3ff833d0fae 0x1e245e988048f13 0x20245ed86ef0676 0x127455a47898676) (w 0x1e26189878897a7 0x2f6e5c989510691 0x18541ad85350c69 0x63c061842d01d2))) (q (q (w 0x1fd418e8151122e 0xac440287fd0f52 0xa941548b9505ba 0xc4c1578725039a) (w 0x30e19d833d0fae 0x163c0618ba31741 0x1acc35686210dba 0x129c2b2856309e2)) (q (w 0x202c25d81cd11f6 0x46459983310ed2 0x2e4c18e85e30bc2 0x20141578725052a) (w 0xa941548b950562 0xc4c19d833d0fae 0x202c26788088187 0x178459983310ed2)))) (q (q (q (w 0xb743fe87a90fea 0x1d1c15282a9172a 0x1c942f1831d052a 0x1f5c1588805055e) (w 0x30c19d8313067a 0xcec3fd831317b6 0x1f5c14485528187 0xfac1d2833b067a)) (q (w 0x155c3c489610bc6 0xc4c0898b9281d3 0x2ac0198034863b 0x16343718613015a) (w 0x1fe41d5880301d2 0xfac18e81b502e6 0x1ea43fa85e30bc2 0xa543c489610ffa))) (q (q (w 0x30416e82b1100a 0xcbc3b481c91436 0x2e4c15282a9172a 0x1f5c18982af0e4a) (w 0x286c03c833b067a 0x202a019c3131726 0x2eac5cc40358662 0xcf43eb87470066)) (q (w 0x261a019c33b0626 0xcf43eb803308ca 0xc4c5c980c30676 0x1482019c31317b6) (w 0xc55340ad89fe 0xabc1588b388187 0x1f5c0198bdb01d3 0xce19d8313067a))))) (q (q (q (q (w 0x1c6a18ec3f90e75 0x9ac12d433b87f2 0x26da19ec28d12aa 0x7e414844bb86c6) (w 0x14542cc44cf80f2 0x12ec29e45358a26 0x158e0338ac28977 0xc2e31886610615)) (q (w 0x226a309c49314dd 0x6da30ac8870a52 0x18c604d862182ca 0xd941b484370db5) (w 0x153403582548c6b 0x2640dc46618a9e 0x153c1e785808d5b 0x220c29488968d67))) (q (q (w 0x21fc294888c8db7 0x1e260088b508dc7 0xaa40fb8b8f001a 0x4433c47d7854a) (w 0x245e43d8007001a 0x17544b0cafb0bad 0xcc01b878c930f 0x76a14fc29f14df)) (q (w 0x292553c327064a 0x130c44e4b3993d6 0x21dc2d7887c9733 0x16bc5c64bdf90f6) (w 0x3400886791246 0x153a5efcbdf000e 0x440f04be1849e 0x2f8e2888007001a)))) (q (q (q (w 0x22425f2c3fb0e6d 0x214a5f3c8950b5e 0x20225f4c77f093a 0x14a42e34beb8b5e) (w 0x394073806e97db 0x17f2037c191031e 0x17f2072c147028a 0xaec5d340e781fa)) (q (w 0x51636c860081fb 0x178c24e89211569 0x1acc137854e831f 0x1b6614e871c84df) (w 0x2ec2490cbaf0b1d 0x179c36944bb8976 0x2ebe0bd8ac28da7 0xd2427b822512d9))) (q (q (w 0x2fc616882f697df 0x2fce1748bb917c5 0x2fd601980370e91 0x12425fbc4fb0659) (w 0x4545ab817714ca 0x26563a58753132a 0x1cfc4ca8483126d 0x12bc1b7838f09be)) (q (w 0x1d2c19687530962 0x12c444e8bf7142e 0x1d2c3a9832d142e 0x265608a8b56926f) (w 0x1d4c00680110ca9 0x19ea532c753000e 0x21bc008800d000e 0x4400381dc96af))))))) (q (q (q (q (q (q (w 0x2fee042872697f3 0x1dc238bc7170079 0x6ac19f8bfd8292 0xcc11d8a0697ff) (w 0x300627f884c940f 0x1fca601c3ab1091 0x2ff2602c0330682 0x14d40ed4bfd82b6)) (q (w 0x3026118828c980f 0x8ec4014c0b83f2 0x17bc5474c0d8fe6 0x249424d891e981f) (w 0x1c4924c118cee 0x52609c00d0022 0x1c6260ac677039a 0x232260bc1cd0396))) (q (q (w 0xcc5b04c198bde 0xac12d828e96c3 0x56c3b04c1b8006 0x136c5e54c1d82a2) (w 0x307e0a5876a9797 0x308610180ff0ea9 0x1cb25eacbd51005 0x52611c1c3038a)) (q (w 0x216c6094c25801a 0x44003866e9827 0x2e32613c86b001a 0x182c18d4b8d8022) (w 0x9fe13f85e48c17 0x30a640482031109 0x30ae01985e90e25 0x1992616c14914bd)))) (q (q (q (w 0x23c3c946658066 0x30c601481b4985f 0xc5c18c80550485 0xf6c2c042438066) (w 0x84c17181e287b7 0x4440ee4c338a1e 0x2cc0244c358216 0x80c43f40b38736)) (q (w 0xa0c4768803186f 0x30ee2ac87229873 0x30f62f483fb0f99 0x1aaa48cc91908f9) (w 0x82414846198c32 0x1aae24f86428413 0x30fe251849f0cf9 0x294a620c3b70aa9))) (q (q (w 0x128c3554a5388ae 0x16bc2dc89068d57 0xc0c18085fe920f 0x2a0e1d28a829887) (w 0x17062c585c10ba5 0x6da622c1631299 0x24c4be4c478132 0x25f636585448127)) (q (w 0x2bf2624c16513fd 0x55c2f94c4b89a6 0x313e01988be989b 0x30aa628c3f71191) (w 0x166a629c55912fa 0x149c3864c558816 0x15bc1d985528e1b 0x13dc25f80748767))))) (q (q (q (q (w 0x2a6c51c8c5789f6 0x316e03c829098b3 0xcc18d891d035d 0x317608285f2923b) (w 0xcc0ad84990b85 0xa3a26cc5eb09b2 0x27a42cd45c384d2 0x31861cc84b698bf)) (q (w 0x28e2110c02b0441 0x126c4b74c6387aa 0x319627c832c92df 0x1d24f3c03313cd) (w 0x319e27b84f908d2 0xa3a634c2d10cc9 0x14142094c6b8132 0x31be1a48c6d8456))) (q (q (w 0x2a3a638c5ed17d9 0x279a639c0330936 0xe1429c4c759236 0xdba63bc5210a4a) (w 0x31e62cd898507b2 0x167a281c5030e45 0x298417c4b35966a 0xa140d382fa98f7)) (q (w 0x31fe019893298fb 0x3172626c1531899 0x7ec4e24c5d8206 0x320611982390402) (w 0x1752641c45709d5 0x8ec4994c858932 0xa6c57d49338066 0x256e019895a8537)))) (q (q (q (w 0x78c28085b30b4d 0xa541414c878d6a 0x2b762f88adc9913 0x13e2645c56d0b35) (w 0x113c27d4c8d8816 0x31e2648c3f1191f 0x318c15f4c79887a 0x318e25984f909ee)) (q (w 0xf9a649c23b062d 0x19f41d8837307ea 0x126452543738d06 0x31b61568c6c8763) (w 0xfaa58ec9551639 0x13a42b54c95810a 0x325e2498a4a89d3 0x31da46dc52911b5))) (q (q (w 0x23c19f46c58d8a 0x326629d836e98ef 0x13da509c3ab1425 0x8ec3054c9b886a) (w 0x327620488f68c17 0x1e0a64fc1690369 0x224a650c77f0b5e 0x18740b04ab19562)) (q (w 0xa4401e40018002 0xa5403c81f904f6 0x9ee1d0804882c3 0x18761fc83f70e69) (w 0x1e2a3e4c4990f91 0x345fc4ca3811e 0x340c04bf983ee 0x21dc5c64ca58022)))))) (q (q (q (q (q (w 0x329e0428736971b 0x152e035854b15c9 0x2b9639d84990e55 0x21423b3c7670f45) (w 0xc8a654c77d0296 0x19f2655c76517f2 0x1b7a656c4a50942 0x142c2e24caf82b6)) (q (w 0x181c59e4cb18a1e 0x1a641df847c9967 0x32d624b8a57151e 0x60600180050301) (w 0x309600380111849 0x223265bc15b0fe5 0x185c08349e193c2 0x185e550858e820f))) (q (q (w 0x320a65cc041026d 0x2adc23d4c8387ea 0x110c09c4cbb88fa 0x4c3374cbd887a) (w 0x22840cf4cbf801e 0x1c00886769983 0x5940d94cc3801a 0x1c00886748367)) (q (w 0x20e44974cc5801a 0x2ec2497c7c710e2 0x17ea663c59904e6 0x29fa664c15d02be) (w 0x9cc2cc4a7f8476 0x89c1338bf89997 0x33360e0876a84cf 0xd22667c2030159)))) (q (q (q (w 0x52c3144c899912 0x2fb444646298756 0x2082668c87f1112 0x334e40c881d17da) (w 0x33560e081c70e35 0x215236cc6d90f39 0x208444687810d4a 0x2e165c287a28d4b)) (q (w 0x335e40e823b1111 0x7c60f681f10585 0x2d0666a8b410e39 0x207266cc08f0f19) (w 0x301438b4b5b96b6 0x23845ff4c05806e 0x189663a862491c3 0x1dca555caab0fe5))) (q (q (w 0x71c26c4c75837e 0x34003891e99b7 0x70439e4cdd8022 0x72c3b04cdf838a) (w 0x331266fccdf0e7e 0x212c66e4cc590e6 0x338622d882099bb 0xfe439c845b0e31)) (q (w 0x3092671c4ed09de 0x73c38d4ce58e5e 0x330a60bcc170e7a 0x226a673ca650396) (w 0x1d22674c75f08b6 0x129c3c04ce199c2 0x13b424c831c99d7 0xfdc4394ced89e2))))) (q (q (q (q (w 0x338c24c8ce899df 0x33c6525887299d3 0x33ce15a82c11989 0x33b2675cceb1135) (w 0xfdc4564ce999d2 0x22b627084ed09de 0x33b60e381cf0e7d 0x33b438e81c50e31)) (q (w 0x33d6042872a99db 0x1cac67a829d0505 0x12643af4cf590a2 0x33de57281cf0e9a) (w 0x339c53281cb0eed 0x33e61978b8c99cf 0x27ac330c56d0cc1 0x2eda67ec33519f7))) (q (q (w 0x338c6748ae51792 0x11b61b4846c976f 0x1cda580c3331601 0x28ac4484bc987f2) (w 0x8ec4474ce9912a 0x33a44494cff9046 0x26c645f89b099d3 0x2f444084d018a52)) (q (w 0x340e1fb879c97a3 0xcbc682c33316ad 0x1cbc1978c249a0f 0x33560e38cd5184b) (w 0x34263b5814b1021 0x2dd230bc6170b19 0x10ca46cc29d11b2 0x1cec39987350ab2)))) (q (q (q (w 0x22245f38b709a17 0x22e43b84d0d9122 0xcc407e4a439486 0x1c0207ec349066a) (w 0x33ac5254d0f8ab2 0x330e3bb8cc299d7 0xcea466c8cd0c01 0x95219dc31d094e)) (q (w 0x5dc0db425593fa 0x24457949fd8122 0x332e15b8cca95e7 0x61a688c0610141) (w 0x8c0594d1380c2 0x9d613a83da8167 0x30ca1edc10f1329 0xaec679499583a6))) (q (q (w 0xc6601983189867 0xc7a18dc0330635 0xcc18b431f8066 0x1c860198720862f) (w 0x25ba476c03311d9 0xdac49e496f89aa 0x297e1a18a5e927b 0x2fba4d4c35d1351)) (q (w 0xd0c6164bef861e 0x294e26b8a52985b 0x10ca4f6c5eb13d9 0xcc30544338bda) (w 0x320e2f78c828c17 0x18d24bfc53512fd 0xcc4594635886a 0x159e28685669167)))))))))) (q (q (q (q (q (w 0x2ffa483c1d9120d 0xcc48c4bff8066 0x32060eb8c809233 0x18a24a0c3411281) (w 0x14342744629837e 0x230e01988c289d3 0x271261cc0331871 0x17ac3e441d783ae)) (q (w 0x271626f8b788f93 0x2aca381c0330e05 0x17ac5164ab38066 0x31f61a28c7c96f3) (w 0x1ba30bc5e70c2d 0x178c602406f8392 0x24f61af893c980b 0x2fc24d4c3671351))) (q (q (w 0x17bc5294bf18066 0x320e26b8c8294a7 0x29e2642c5eb1909 0xcc6494a7989b6) (w 0x241e28789069927 0x1f3253fc03314fd 0x14d463c47cd8bd2 0x135626a87c898f3)) (q (w 0x32ea3e4c3451389 0x135c1b94cbb89b6 0x135e1fc83ea86e7 0x33ce4498d0d1101) (w 0x19ba686c26b17f1 0x156442f4d1589fe 0x335c14e87329a2f 0x31244924cd78476)))) (q (q (q (w 0x5160a282b89a33 0x346e408849d0ed5 0x34764d88a2b0c29 0x2cf268fc1c30e35) (w 0x1b6c5ba4b3d837e 0x1cfa691c7371a43 0x6f43c14a45948a 0x6f43be4d258f46)) (q (w 0xc9448b4d278f3a 0xc945c64d29864e 0xcbc6094d2b864e 0x34be51c84fa9a5b) (w 0x319c25784b100ea 0x29140de8d1e9a63 0x34ce23488bc9a3f 0x34440da4d3589ee))) (q (q (w 0xfec4594d118372 0x13ec238804a9167 0x1de40a8884c8097 0x26c468e86da88e3) (w 0xc9c12786b29a3b 0x33ae67588929a6f 0x328225dc4bb12fd 0x2f642eb85d3093a)) (q (w 0x31d43c94bd98ba6 0x2ad263acb410e5a 0x502650c6f1128a 0x33a24b3c4fb12ce) (w 0x184c2c44ce99a3a 0x1bdc4a286dd0df6 0x14a42ac85cb0de2 0x184e69387588b97))))) (q (q (q (q (w 0x1ce2378c1bd0ee5 0xa743984d1d8386 0x14a46134d279102 0x34e66628bdf0b8e) (w 0x13ea69dc15114f1 0xa744594d3d881e 0x1d6c0de877e9167 0x350634e8a789a7f)) (q (w 0x29143b081c90e39 0x8c418b4a459a3e 0x350e15483489a3f 0x342a6a2c1f913b5) (w 0x21fa4fbc52913ee 0x23364fb8887119a 0x27fa4fbc1dd0d65 0x2d2c1914d0b82ea))) (q (q (w 0x5c40b386769a8f 0x31061288c409a93 0x191e09d8647026d 0x352e0b881750cf1) (w 0x27ca6a6cc490cf1 0xee26a7c66104d2 0x15c45a343cd879a 0x31862ed8c609aa3)) (q (w 0xe461c883950279 0x1e6a1cac41516c5 0x13fc5914d5394f2 0x7f616581fc9aab) (w 0x355e26d84df0f21 0x1e626acc4df0f2d 0x137c3ce4d5b89be 0x357e26f873e9abb)))) (q (q (w 0x21426b0c4db1099 0x136c3954d6389b6 0x2dbe26d8b6e9acb 0x1e8a6b3c4df0ca5) (w 0xdf45054d6989be 0xcb42598a310842 0x28d426f897686fb 0x15642c486d7131a)) (q (w 0x137c3cd49778bbe 0x35ae26f879e931b 0x1224363841516b1 0x25dc2c483a50dae) (w 0x15642ef85290b5e 0x4bbcd6b131a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(25,516155),(26,12147720246),(27,1531967),(30,95663820357678),(33,7969898747490334834833),(34,7822338328240803946633),(37,68009751991583457846370444),(47,918845935957803149),(55,386577386038278509654456906192164514570246),(56,6789163014883785252999),(58,8412728724089973784721),(63,8301953677456122576942),(73,842269899086766219),(81,95668115996815),(82,1062978719844090060),(86,13208386729564038815782),(88,96768768532615),(89,114910240563337),(92,62871522033746114272919691),(93,515044718053547159299254501514),(97,981886983818403975),(114,123615100178952994481725446),(115,1012654900665982928595003260938),(116,97318523772982),(120,66498742214450520209424524),(126,1139511871398879262),(131,14462490561363849658374),(143,82209907469565501607387150),(162,309521584070648513798452412464),(176,423372453121941519),(182,1058466873409249419),(191,878304192523108507),(192,981871590655615111),(193,981886983952629915),(194,125903880405126),(199,309521584070549420860808339482),(202,121508115734677),(217,716158662482206859),(221,87421510377614),(235,2028404386284037923462673126735878),(237,8412526042313250930856),(238,873792345753075846),(239,128657558593683),(240,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(248,1080963428250927248),(251,107214464712872),(254,156547004622481810268906287430199360503818),(259,10847144907794660253702),(260,792729753027199111),(261,11275657350),(262,11678310534),(269,130870057148278909912268808),(272,15637733519),(288,10994520702001000833034),(289,94911671576630320557309996),(290,10994736881380184383498),(298,837765199746654367),(299,1053944579064430763),(300,1053937981860438159),(301,1053944578930204810),(302,1053944579064422538),(307,1049464069583937707),(311,9298240006267967250602),(314,138554573168781),(317,1049431081818857606),(319,38689094494803559316799526),(333,20771641895413477735140884063891873826),(335,1294399),(345,1085463728604979342),(348,114852565094406983399596124),(351,139104060408025),(364,12483723443),(365,12081062034),(370,15532680958410100195348),(375,1139543212648267957),(388,12550373430),(389,247605237042488134778759692312),(395,172627285393450),(396,172627285393434),(397,172627285327898),(398,1134986279256858705),(399,1414162721943142426),(406,1835103),(413,9297861653862831333457),(414,8744810635517526139046),(415,10551947470165694996494),(425,13423403142),(429,14794739153262386675778),(441,555396320233986056471815510634630354583562),(444,1468229558448218118),(446,76473413581743398904676447),(456,7416487435122425118868),(457,1058466873409224843),(458,1053963273782263891),(460,132506990485680),(468,1711436585663078508),(470,792729753027223687),(472,12987070839973862924320),(473,1085496717511073962),(476,119860459298954),(477,1053962723422060682),(478,761188061149233288),(482,1504253958830006342),(486,121510666264714),(487,129207784546474),(493,87421308977176),(497,284758551601769308144737239054),(520,131956429430928),(521,1053944579802652841),(526,1522266157712302098),(527,1522279351851835410),(530,119860996235410),(537,13577348635934797389872),(541,716158662817660982),(543,139104060383445),(544,6789199049178161004692),(560,1026940025743884441),(566,1008925627301560472),(568,981870487519322139),(571,56524071171448703609356424),(572,4722848418613416312894),(597,2028478672963555933725056765018140),(603,9335079443522806939842),(605,9298244509314483323048),(611,9335079443521531822237),(612,1466514),(614,1135030266232520860),(615,96768767614991),(617,3187027),(618,563013731606028350),(619,12322861942083848118286),(620,309514329630138465305336471574),(622,1504264404458881038),(628,307042983687456028022492430370),(640,194620672491619),(641,896375582583995310105178890287),(642,1139543212648366256),(651,16443408564),(652,4722848418062922137614),(657,13208413754460270542886),(666,16175112368),(667,13282160193960348811304),(668,13282196226605859799080),(670,15638003880),(672,20106865613482366968483541180318138385),(677,15906463915),(688,102815746965650),(689,7158129430351393734795),(691,277331515939597768003812868140),(692,12416508038),(693,13429788193594314162220),(697,842272097774551186),(698,1139539913509036205),(700,139104395583661),(702,1026940026280878283),(703,1135037413930541228),(704,1135039063399170220),(720,113652604392412726822567977),(721,833262699832230047),(724,1878064824006098994),(730,13651153627726985224245),(733,13724936101522781667380),(734,13872496542763753201752),(736,7708226811946787259666526789640240),(737,96768768712846),(741,4563859111255079386727093814100024),(744,96768768688143),(754,237503102304318),(761,14351864145614343323654),(762,120407194837134),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,13577366650333239574576),(769,1058442130840871051),(770,1914089222441615402),(771,3514655),(772,3547451),(773,3947868970543292301326),(776,3514641),(777,8855148809893817745441),(778,138546787524713),(779,61147023406922231373257586619848196130),(780,2892057),(781,3514649),(782,131951059804241),(783,3514653),(784,87421711663243),(785,3383583),(786,1292596318933803034),(787,232749654376493142173167067150),(788,34156102417206701061283857),(789,1026923531257372807),(790,3547423),(791,3318049),(792,96217939026059),(793,2150183021712667094620374800023562),(794,1080987619922960528),(795,13318999609771288756258),(796,14647165200672710262850),(797,96217939001483),(799,76473450479740094625972418),(801,14942313105852063088706),(803,55616786497414924738887814),(805,138554573168849),(806,38689094494803009225408526),(807,3547439),(809,711649014735487006),(810,684627416971264024),(812,1507377),(815,3547447),(816,76473450479738993033724076),(817,113643749955255696299327544),(818,576512433309761562),(822,13872496542762679066649),(823,80273610948710),(824,80273610948722),(825,2028448957264014187361744988487686),(826,1080944184179867760),(827,702641815480746012),(828,80273610948728),(829,1053922586415644778),(830,15052993570294320398402),(832,4103505916690493054526937070523963172245274690),(834,309519165923762275976738906126),(835,8670987648018593210506),(836,12550660243),(837,1896078671618916402),(838,3514703),(840,34458075586179676921987090),(843,3383643),(844,3416411),(845,8412557572458511982762),(846,3514715),(847,1135030815786868892),(848,8412728728487684751513),(850,94909310897861870102708271),(852,72846193360509896266252482),(853,122408351372412926619615298),(854,96217938968721),(855,38689574254288856049762330),(856,4612122917624927993888),(857,9298240006267967209642),(860,2454451367624186462040841685164049),(861,3449191),(862,981864992377716831),(864,990912328638914717),(866,1010267275345448851108805279782),(867,3383667),(868,68917073748282960992862402),(869,3481963),(872,139104395952333),(873,4612231017210527318078),(874,1135030266030686301),(876,8855148803289835233310),(877,7651336297),(878,3481969),(879,38689094494794762149904406),(880,1026923531257372819),(881,128650444619881),(882,1670905838888190044),(883,1134993975368638494),(884,1711498159119638644),(886,1085481872828793000),(888,8264843959342521901081),(889,981871587366625310),(890,76171219020332837100937416),(893,1711436585461702748),(894,76171219020332837100945608),(896,38690238436163497690366014),(897,576512433309696026),(898,37783101309060161110409278),(901,508960090381549630),(902,132502963200105),(903,11812544649),(904,230906032537662),(905,233105055793214),(906,235304079048766),(907,102266259095598),(912,1414180314733232157),(913,13355929156955920621615),(929,15369715807),(946,1026919683100868776),(947,9298140884736309698590),(963,119858445148206),(964,4624869764775942602002249773301894),(978,623994626140594960057253593254),(979,16913268865),(981,12416393279),(983,8412710712439907877058),(985,190773858123838),(986,1085497267870892232),(988,10671595667),(990,64080595611984007657504902),(992,2454431560583041301546289728946210),(994,1053958323832209555),(996,576486592974413846),(998,37783101309054662612598832),(1000,10671472667),(1002,1135006073687965820),(1003,1026919682966675598),(1004,648596970684858415),(1006,139103322202320),(1007,316947410622438425180156444710),(1009,316941063208429071974319644701),(1010,37783212016548399215534128),(1011,65289816507438526236926088),(1012,9298240006267967611082),(1013,92369581219870),(1102,1026944424662892738),(1103,1504264404458881094),(1104,1026942225639678146),(1105,91276186993368266130579473),(1106,788215157075591307),(1107,153521491862228812826698629134),(1108,123152886472800),(1109,123155503693913),(1110,871582328814471303772095873056),(1111,3449209),(1112,3481903),(1113,37783101309035418944151566),(1114,132502963724456),(1115,2454451367624149564049094705676313),(1116,10551947470165694996502),(1117,981886980193509403),(1118,8892357587952868163778),(1119,227057741840446),(1120,3088695),(1121,4722789853673566847002),(1122,38690090862203211029659704),(1123,194072393007166),(1124,38689205319405182097276960),(1125,3121467),(1126,61149599567608196705190767747211730992),(1127,3481959),(1128,5829855740962542395422),(1129,36574286196931022201487422),(1130,12765709902292852490266),(1131,139104060407925),(1132,38689795660254834403434513),(1133,316949224232528776009104212016),(1134,1058448728514674830),(1135,91277699689437103546294314),(1136,4421951569577415685875874931138574),(1137,38689094494807957900247062),(1138,8670739917045080899614),(1139,15839617219),(1140,15680308985534808981521),(1141,29922832695026112912244742),(1142,11142315338119512449038),(1143,1085497267669565641),(1144,8412728728488691384474),(1145,1139543212648317130),(1146,76171219020309195453202601),(1147,123709018415257),(1148,16174743727),(1149,37782916796577929243131933),(1150,10671562894),(1151,10671571097),(1152,716155360390094902),(1153,1013397337601638536),(1154,131955691233424),(1155,37783396502000237560561704),(1156,309520072913306434920503533623),(1157,86871955701790),(1158,3514721),(1159,3481935),(1160,132506252411081),(1161,3449143),(1162,972878685924434055),(1163,98967590600824),(1164,28413151371721600143802394),(1165,3416379),(1166,28411933665912711857487886),(1167,981864992377716826),(1168,911171626797153476288197296158),(1169,1134987379708313724),(1170,1008886590141939808),(1171,837749804301860922),(1172,6862904954082770862138),(1173,1135009372759793820),(1174,1135009373028253852),(1175,594245071879327059109264850984),(1176,9335079445721964413122),(1177,4722848419710780194863),(1178,14765744323),(1179,121506236194840),(1180,10588710352276196474902),(1181,16980418780),(1182,8892389116998885998797),(1183,80273610948662),(1184,38689426680315922522431502),(1185,76472970792326687528386754),(1186,3416445),(1187,1135035757280059467),(1188,14315123807345938333762),(1189,1008905283852796000),(1190,87421510426771),(1191,102815008759955),(1192,12416442431),(1193,842260551895662682),(1194,96768768655499),(1195,14698438810),(1196,1062978718233223343),(1197,2176968032516785356826),(1198,2176963526167573512214),(1199,14698143891),(1200,517250467903359840429511331488498450759714),(1201,2892111),(1202,1134993976173994014),(1203,557138306461838821665126088838),(1204,16107962497),(1205,15033442358),(1206,995414277253963912),(1207,12765583798204147130397),(1208,116560313409685),(1209,10604183647),(1210,8633787858466026315806),(1211,38884381549087087039031979278320001104),(1212,8634085096041432768608),(1213,15033442406),(1214,1914089222441812010),(1215,132506990280872),(1216,837756402579324955),(1217,38689094494794762149871630),(1218,132505715417264),(1219,63140926257734355373512043279721758754),(1220,15772237997),(1221,1135039063399211180),(1222,128653464518751),(1223,309521584070648513799190675530),(1224,2535600816102068336287974356025400),(1225,38689906390261073732845630),(1226,1819518574713471015),(1227,12416557208),(1228,118757322809415),(1229,3416427),(1230,3449203),(1231,132506722107567),(1232,8264857500385557954656),(1233,13651153631026661179442),(1234,8265127720761850642528),(1235,94018915745931),(1236,132506252288153),(1237,14497112214),(1238,119852807610407),(1239,1135009373095297180),(1240,38690090808160015501213752),(1241,1085466478122352670),(1242,1062963873080819824),(1243,1135037413930401964),(1244,3121529),(1245,316950433453554850310979813432),(1246,102815008669786),(1247,10671571091),(1248,1085495067505197165),(1249,8412728729038447247554),(1250,4722645731887213174806),(1251,2028404384168011861222355525255174),(1252,2170465435547780508135207559380998),(1253,13208332681418425950255),(1254,3416435),(1255,1482928),(1256,1855553423610314844),(1257,91277847263391892178780174),(1258,14630715487),(1259,94906986144187786790887450),(1260,10671538203),(1261,8633913992245169733770),(1262,96218677174414),(1263,138550948733084),(1264,1053944579064004651),(1265,914337388460916870),(1266,990912328639144095),(1267,1414193508872806426),(1268,8892357587952331268290),(1269,227),(1270,14020088509751603503133),(1271,7969822199492084179094),(1272,129207784136843),(1273,1139543212648317098),(1274,129207784038539),(1275,5111761502371808633840335143911558),(1276,1139544862318485724),(1277,13651108582383788974135),(1278,120407194738827),(1279,87421510361227),(1280,8412661165696778182803),(1281,14630510646),(1282,990912328639144083),(1283,3984978645767281827866),(1284,1418692713071067178),(1285,139104060408020),(1286,11745468558),(1287,96218677321870),(1288,123709555384477),(1289,13355929156955450859567),(1290,986391134678106271),(1291,119856968753176),(1292,15101264077),(1293,10671513742),(1294,1507501),(1295,15101296841),(1296,1058448728716075162),(1297,783705503623798799),(1298,96218677125262),(1299,986391134476787871),(1300,123709823754385),(1301,37783396492988639521259576),(1302,38689205319407381657403424),(1303,38689094629935189986885658),(1304,8634067138824709439682),(1305,132506990739625),(1306,13356005721448725102666),(1307,9298244509318241714380),(1308,8412728726838417309849),(1309,132502963167313),(1310,12765628834750780399645),(1311,76171219020335037466517712),(1312,581900735574752482063663251626),(1313,708167594684214036332414230550),(1314,711654513233231905),(1315,990879339733221515),(1316,900821639964467334),(1317,1585329197751697440),(1318,1711489363026616436),(1319,38689094494794762149871633),(1320,1657386792527921249),(1321,1585333595798052896),(1322,12349415569),(1323,228707009282110),(1324,316950432568012044583183843357),(1325,8892344068353730928655),(1326,1855553423610380396),(1327,86441664338046867269173273),(1328,1441849),(1329,76171182131347189529133243),(1330,810742502202212376),(1331,1711489363026616428),(1332,15637807273),(1333,16174940329),(1334,10670530583),(1335,10603716638),(1336,15101296729),(1337,15975159621249294188566),(1338,130307229155533),(1339,13208413754460270772294),(1340,1558304301117038618),(1341,37783212016548400826384464),(1342,129758143275051),(1343,94904624852840169098043423),(1344,1058469622188753101),(1345,12766061180315008196639),(1346,63229100056630),(1347,1085492869623152834),(1348,102266258841655),(1349,1053962719663906954),(1350,1630361895557636173),(1351,38689205319407381120532512),(1352,15101239504),(1353,76473561164708137047490754),(1354,10671538315),(1355,10551816850933027127313),(1356,12765709907790410276893),(1357,123708816728209),(1358,1053945128820236431),(1359,842269899086880907),(1360,2535600816102142132265419658395682),(1361,132503232192566),(1362,131947905556534),(1363,1026923531190263976),(1364,10671538191),(1365,837755296222011419),(1366,120960976576539),(1367,990912328639324365),(1368,936845487570288749),(1369,63145348290971402350547985950191345693),(1370,1711436585998639196),(1371,284756435538809090376894529542),(1372,120960977158219),(1373,114852675792885822756905011),(1374,911194901644447085988177117259),(1375,98967925956662),(1376,8412728727937257545882),(1377,7158129430352400441490),(1378,87421241925767),(1379,130306826453197),(1380,13577366650333239771233),(1381,8670987639222433071242),(1382,15101296853),(1383,2535581007851665260734022372622370),(1384,15200662114420969373776),(1385,1080965077316993168),(1386,1058448728715903115),(1387,76473229087284363116740802),(1388,9335151511563212128460),(1389,120960977616971),(1390,1657386792259428400),(1391,1062978719844114637),(1392,139104060408009),(1393,8265136760399987286172),(1394,9298140877039728304144),(1395,13208413748962376736809),(1396,1139543212648169617),(1397,1026942225639629000),(1398,13208337187768711651403),(1399,132506722107537),(1400,9298244509318241714379),(1401,111611101716619),(1402,13208332681419164295238),(1403,7379494858986439647366),(1404,9298172442927037055132),(1405,2535600817311215543840439949131810),(1406,111838108835827811588194388),(1407,1085496717980950733),(1408,125355601141899),(1409,16174743697),(1410,9335079445721628868802),(1411,827043686533885362014318592070),(1412,972878686729740438),(1413,123615100291544634567647238),(1414,122407096840658888262115334),(1415,8412728729037172129949),(1416,986403780672577695),(1417,102816485294234),(1418,98967590600758),(1419,1026944424058912962),(1420,1085463728873414798),(1421,1085463729074946190),(1422,8633913992795529773222),(1423,102815008792718),(1424,66196437098682903925309578),(1425,1630361895557619754),(1426,86441664369580860955156502),(1427,102815008735379),(1428,1058470171877130378),(1429,14563926158),(1430,11812544665),(1431,11342651537),(1432,53332287078425),(1433,11275575350),(1434,72846488431829688402452620),(1435,8412728729038447386818),(1436,129758144446668),(1437,101716369547318),(1438,86441553689107622403383310),(1439,96218677100583),(1440,711654512695975969),(1441,76472970792326687394119834),(1442,13651113095330338922551),(1443,132506990272685),(1444,15975159617400802197518),(1445,873796744135131270),(1446,14020102025498824892461),(1447,102816082509963),(1448,7158124910807975280774),(1449,10671472775),(1450,1135039063399309484),(1451,1053941280395296874),(1452,13651113095330943262802),(1453,8855274904080005603375),(1454,121510598271030),(1455,129204025663563),(1456,11437499272096421175334),(1457,1053963273782313164),(1458,138554573168844),(1459,1080926589241925649),(1460,93696215411453015573708825),(1461,716156463526002742),(1462,123151745146919),(1463,1135026960985923679),(1464,13651113095330943262770),(1465,86871082655759),(1466,13577380161131920097297),(1467,10603716655),(1468,37782510954696409776373792),(1469,1008885488952279121),(1470,1058469622188712090),(1471,8855274911783164182555),(1472,871548477895258300936769241117),(1473,1085496717980573866),(1474,9298167906338033598497),(1475,1135039063265132714),(1476,163425616307353245215308726278),(1477,97318524043280),(1478,98967590600818),(1479,1026919682966675591),(1480,810745251450994802),(1481,12483543103),(1482,837768498281513023),(1483,15101296793),(1484,8412728729038312980637),(1485,14832787611),(1486,96217938968711),(1487,96217938993287),(1488,119859250413631),(1489,8080511670033413513279),(1490,120407194804371),(1491,810742502202261534),(1492,87421443252359),(1493,837765747757408319),(1494,837768498281513018),(1495,66195846802871445708161179),(1496,9298244509318241452204),(1497,986407078938722451),(1498,1085496714558021774),(1499,7140032168157253448672400932323360),(1500,101716571013289),(1501,1135026963334570077),(1502,1134992874514653275),(1503,8264857502583775559738),(1504,132506923172013),(1505,6420169582762187407393),(1506,53199082445646305766228104),(1507,702645111263797276),(1508,79172488405073),(1509,1504261105521393734),(1510,72846340947976033335263408),(1511,15200662114419895566390),(1512,8265123232005697019962),(1513,14020088512500852285469),(1514,100953939437436430279163918),(1515,1134986279055695888),(1516,940910600227007778617708978284),(1517,12483690559),(1518,842257802512687243),(1519,1135006073687965813),(1520,1062978719843836079),(1521,124806650757288),(1522,79172488536145),(1523,1135039055613829232),(1524,981870489063276637),(1525,68727329415222),(1526,113643749955257346237980728),(1527,123709555024025),(1528,11437499272096421175318),(1529,1022418831984132266),(1530,10201063448),(1531,14497218655),(1532,1026919682631098536),(1533,837748699420811279),(1534,981870484633411611),(1535,708167594684214036332414230542),(1536,981847947866824794),(1537,1008926170479853643),(1538,1425471),(1539,8892141388229699272872),(1540,96768768655403),(1541,96768767647783),(1542,1053944571010342955),(1543,36573585135081780064796704),(1544,67707889381477186628796509),(1545,1008905284121591904),(1546,47153494062834282639663137),(1547,702645114417979425),(1548,36573585135079581041541152),(1549,70729023428980979902242951),(1550,711654509138894875),(1551,6862891406993494630427),(1552,5608057922228349820951),(1553,1008885483583037465),(1554,774711505421729808),(1555,98967590600806),(1556,8053448743),(1557,1909594969065898043),(1558,86441664356074460052430873),(1559,1008893184392421391),(1560,87421510344839),(1561,98967925956720),(1562,873792346222944394),(1563,1053900590612340775),(1564,11142887295272188502030),(1565,109412398870107956040917039),(1566,37783101309054661404524561),(1567,123315045737123898500644930),(1568,1058470171944280203),(1569,123617129618052973334986786),(1570,87421711753363),(1571,96217939001489),(1572,87421711687819),(1573,117581687070618017579352148),(1574,117570471193471488694116358),(1575,227057741840443),(1576,38689795628729638756794400),(1577,37783101309056862575353898),(1578,1085497267669303441),(1579,8412728726287990104209),(1580,8412728714190879137937),(1581,96768768655375),(1582,117570471175457090184601610),(1583,72846488521928623011676336),(1584,76473450448211049077817520),(1585,9335079445721830146201),(1586,14765654111),(1587,8412728728487013326993),(1588,4722884448507799199770),(1589,792729753094447249),(1590,9335137971074227364009),(1591,9335137971073623384233),(1592,13872496542763753201720),(1593,316941969976580762539573641245),(1594,1008893188419747873),(1595,10551947470166701637663),(1596,8892326058356624605360),(1597,11437773993322890969110),(1598,6288294709540321106910483858055195),(1599,576512433309761578),(1600,247607957310063223079140941863),(1601,1585333595798208585),(1602,1711436585662947419),(1603,549957784193497929607120731413282958934050),(1604,11142662116940020236302),(1605,1139543212648169648),(1606,132506252443793),(1607,15101198425),(1608,15100223569),(1609,1414189110826254383),(1610,12322848423588384858129),(1611,1585388572453380128),(1612,72846377841457033391915177),(1613,123709823819987),(1614,123708548259985),(1615,120407194837142),(1616,1697925787116527708),(1617,86865042857999),(1618,564566551012904980684949651611),(1619,79172487995407),(1620,8855419025868774957083),(1621,8412557569709464420506),(1622,123314123386407213708361757),(1623,316941063171404971189557518358),(1624,1693423836756484184),(1625,129660651740331165289259022),(1626,316941969976580760890507526170),(1627,837719562094108699),(1628,6789163011584847675537),(1629,7017998479299053705291418459914246),(1630,995412625906122888),(1631,13087326310),(1632,564566249851460306447029665932),(1633,810742502202245148),(1634,1080962878159519856),(1635,1135039612953886896),(1636,122407096840672632358789126),(1637,16175136941),(1638,6862891410292029530143),(1639,108203104088588605979025455),(1640,113647882534843212341526584),(1641,113647882318670430227349560),(1642,6346436645264831029279),(1643,594281947880267333963476230187),(1644,837756396002205711),(1645,309514329630138465305269288977),(1646,981883686357368922),(1647,711654513232846881),(1648,837753100084912186),(1649,871555732151291876750899511328),(1650,810742502202146832),(1651,54408008319310178454085665),(1652,623994320071920006407150616632),(1653,106394770366050197517901856),(1654,711652313672720417),(1655,131956764057681),(1656,12987588817702684950560),(1657,13651725653608265285682),(1658,747788327320975547755443642406),(1659,76170370100764090078830625),(1660,94569275564146),(1661,9335137998012329345196),(1662,1139543212647989422),(1663,9298212957725321977899),(1664,316949224232528776009641082936),(1665,1080950778497736734),(1666,1053941280126771306),(1667,128654136025194),(1668,8043618171433854951451),(1669,102815008694411),(1670,1067478468093370536),(1671,316950433269073898224575283262),(1672,783713756404383878),(1673,8043618171440365453455),(1674,5387070839946763657315),(1675,8634085101539662078048),(1676,67705712670180088998838368),(1677,8043618171438351753274),(1678,648584319253864473),(1679,172634801659954),(1680,13577380161682279890961),(1681,13577452226972966854704),(1682,9297870667660967288857),(1683,1080943082251624495),(1684,12550733944),(1685,12550733938),(1686,1008900885806555232),(1687,8412728721890614984857),(1688,8412728727937257513105),(1689,72846193360509896333213849),(1690,8892357587952868016281),(1691,9298240006267967332527),(1692,7626810005295018690518505038487608),(1693,12765628834750780629021),(1694,8855450584057690783888),(1695,702645112404189215),(1696,1932103070188789786),(1697,12349464745),(1698,8633913992243559088167),(1699,58639802099289691528446086),(1700,6899798441129537486876),(1701,842260551895662712),(1702,5866771760855215292536),(1703,9335137998015013798062),(1704,132506923163821),(1705,104580717184511244448808986),(1706,13355960682153648021546),(1707,14631026783),(1708,15369224287),(1709,10604036191),(1710,131951999451231),(1711,86871619919896),(1712,14630568031),(1713,131956025983071),(1714,119856431882256),(1715,711649014735487071),(1716,138549069316191),(1717,10604134495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d24aac1f912a9 0x2bc26b6c00f0026 0x1bf237ac6f50a26 0x165a37eca370a26) (w 0x2dc2578c5130a2a 0x177c19182c50dca 0x2dc626d88108dcb 0x28126b7c4db10ad)) (q (w 0x4c6b34a058846 0xf5415f4d67801e 0x35ce27b8d71913a 0x359a26fc4df0f15) (w 0x1bd42444d678012 0x1bbc3638b59082a 0x1b446b485af0b92 0x2274231844f0bbe))) (q (q (w 0x357c1828d591ace 0xcb44b984f508ca 0x356c6b5898d09be 0x2abe5578a308deb) (w 0xcb45058a7506f9 0x357456d898e86fb 0x13d437a844f088a 0x356c4b98d6b065a)) (q (w 0x27a46ae46f5931a 0xfc455789770842 0x359c6ac832d0dea 0x2b1a37acd5b12e6) (w 0x25de44e82bf088a 0x27a41be498f865a 0x13d4557842106fb 0xcb437a8d69131e)))) (q (q (q (w 0x2a0237acd671ab2 0x13dc4c7c89d088a 0xcb46ac8d670dea 0x356458b46f59aae) (w 0xcb437a84b11ace 0x21ec421836e94eb 0x26e415c4ac788c6 0x21dc43d886f1a72)) (q (w 0x7bc0f9887310fa 0x25b449b487d83ea 0xe6c27982fd060a 0xcb425784b106de) (w 0xc1465085c69373 0xedc2268c35126e 0x26343f4854f0902 0x14a453d85570ab2))) (q (q (w 0x27ac4b98d5b0b5e 0x27a41b78d5d071e 0x35ac26f8d671ad2 0x12cc24985df1ab2) (w 0x13cc1f884af0962 0xede37a832d14ea 0x26ea240c8c117e1 0xedc6ab44df8bbe)) (q (w 0x1bd604288b2876f 0x1ce43f788211126 0x1af23f7c89b111a 0x22ce004800f0026) (w 0xedc460c1151589 0x26360b180f092e7 0x26ee22f893b15ad 0x20dc42385cb197d))))) (q (q (q (q (w 0x21f436480091ada 0x124c22785df0dfa 0x1b2619684b10966 0x155453582890dd9) (w 0x121436487e91596 0x6e40da817902ee 0x2b1c18289eb088e 0x117c1db84b30962)) (q (w 0x1b261968465126e 0x6d2376c4db109d 0x172c37646fd822a 0x1ed42a68d611ac6) (w 0x22746b783d913d6 0x22cc57583051262 0x2d74364874313aa 0x113c2328c65126e))) (q (q (w 0xc8a2e5c32d0bbe 0x257c0c246c9944e 0x172e2e58bf690fb 0x6d2513c10f0d59) (w 0x4542264a759736 0x27de0f389f694f7 0x109435e837b14f5 0xcb42318365076e)) (q (w 0x136e26d885286f7 0xcb42e5846309f5 0x27de0f089f68b97 0xeda1c9c1770725) (w 0x8a40594a7b8c76 0x43c47e89030276 0x172c19684f3076e 0x2b16016844c9207)))) (q (q (q (w 0x2b6e1db81150372 0x5d40db80630dc9 0x2dc43448adb0d7a 0x35bc5b784371212) (w 0x1d0c1db893106de 0x13cc2498a031166 0x27542e583d3065a 0x358437684db09fe)) (q (w 0xedc53a844c95d7 0x29d62e5832d09e6 0xedc04d88a514f5 0x1e1c2a08a1696b3) (w 0x44c1bd8b59021e 0x358c6b28a7501ee 0x2bac2038409071e 0x1bb41db89d51ac2))) (q (q (w 0xdee2e5832d1406 0x13dc6b1844f1321 0xfc41968305150e 0x280c45987430b96) (w 0xcb24c8cd6f13aa 0x45435e4aeb972e 0x26425aec3b70226 0x35845758a171ae6)) (q (w 0x1d0c37685cb065a 0xcb21bdc37b1166 0x5d433a46ed89ee 0xfc435c499182e2) (w 0x270c54346b98b96 0x2fde2e5832d080e 0x124c27f8909101d 0x32fc49f81790b5e)))))) (q (q (q (q (q (w 0x20dc4ab883f126a 0xedc004800f1086 0x11145574c3586f6 0x19d45a78a9c98cb) (w 0x4540bc89bd0dca 0xe3c4848a75103a 0x11bc2e584931386 0x220427f880512be)) (q (w 0xedc5fb88891122 0x1bb2372c37b065a 0x2f9c372890998ca 0x172c61a8bf71126) (w 0x1b961bd83b712be 0x1b944238bf71129 0x96419146e586f6 0xf8c40b8179137a))) (q (q (w 0x1fc042886b0406 0xb6c20582b10e5e 0x21bc439853510ee 0xd9c0f9836b0ffe) (w 0x177c4af86e503ea 0x11bc2e583b7065a 0x29ec3f6425986f6 0x220c338854102ee)) (q (w 0x201c44b87371116 0xf8e1bd83b712be 0x15061a48997135d 0x200c40d848119a1) (w 0x177c2a08295028a 0x16bc2c185cb07e2 0x124403283ba8dcb 0x11bc1db8179137a)))) (q (q (q (w 0x514401486b86f6 0x172c1f886e51372 0x12d42a082950926 0x19e20a2c32d06f6) (w 0x21ac0a287ef16b2 0x43c225893707c6 0xe3c53a80f7022a 0x172c25789c300ea)) (q (w 0x257c61a82590b06 0x24241bd83b7065a 0x172c1db895f186a 0x2d64491414586f6) (w 0x29d435c81150fe2 0x270c03a838f0e76 0x211c2e5832d095e 0xedc4af88871016))) (q (q (w 0x226444384ff1212 0x514423889b111e 0x51612c837b0b96 0xedc4fe897310f9) (w 0x5141b3836b081e 0xdec2e582590b06 0x10846b8837c828b 0x12cc49a893b155e)) (q (w 0xdec2e5832d028a 0x2fc453689e6828b 0x2ad4384865f0c12 0x35bc24983b709b6) (w 0x27545b883051406 0x4544f142599406 0x27ac53a854f0fd2 0x192c0a283b712be))))) (q (q (q (q (w 0x172c4e189e9071e 0x24b21bdc32d095e 0xdf60fa81ef0622 0xd5456582b10fd1) (w 0x27ac1be837b001e 0x51412c84b50a82 0x275a12cc937065a 0x13f40da8a410286)) (q (w 0x1b1c5f885a701ee 0x1be4377865f0c12 0x1bb4227845f0b92 0xc1426d8b6f05a2) (w 0xedc19685df13aa 0x285c12c81450b96 0x2dc450188b30e86 0x1114360837c86f7))) (q (q (w 0xedc19686ed131e 0x9641bd8145126a 0xdee4fa81b684b3 0x2b6c35e837d93e2) (w 0x14a46b189e9086e 0x3584052855709be 0x13cc1e9868913d6 0xedc2e5832d0926)) (q (w 0xc144598743028a 0x2d7455443e39406 0x94c327829d0502 0x358c6b287870462) (w 0xf544ac85530df2 0x15f42e489e900ea 0x177c227845f113a 0xedc2e5832d0bc6)))) (q (q (q (w 0x2dbc4598743028a 0xc145b783e30dda 0x35bc50b8a0313aa 0x94c0ee43e384b2) (w 0x44c0a284c90646 0x255c0da81b70052 0x9641f183b702f2 0x2a1c221890284b3)) (q (w 0xf8e19685cb13d2 0x2bac50c83b90fd1 0x6e40da806113d6 0x43c1968465028a) (w 0x1d0c45983e3076e 0x2bac12c43e384b2 0x65401681e889b7 0x1842418903089a))) (q (q (w 0x26ac5d281b9036a 0xcb423283b7021e 0x3ca12cc25909b6 0xbae09c813f05d6) (w 0x29212cc25907c5 0x35cc2e543e38ada 0x2d72241c259065a 0x27ac1c78a7506fa)) (q (w 0xedc19684831262 0x1d0c0a282590b96 0x24d424141459166 0xcb412c84b31276) (w 0x96645f8145828a 0xcb62f685e71129 0xede4478a7910ad 0x166a241c3050ead))))))) (q (q (q (q (q (q (w 0x17a4449433d867a 0x20c39544db8bce 0x137e0a28caf1306 0x33b43a78c230f25) (w 0x172666a8c1289fb 0x172e53c81450f65 0x177e0a281511231 0x2c3a2f1c1151695)) (q (w 0x325439d46b99222 0x193218ec145063a 0x217a326c1450406 0x1ed2357c1450d5e) (w 0x1b061e986bd87b2 0x273a363ca690b31 0x102427d46e58582 0xc0c0ff82f88ddb))) (q (q (w 0x1c26624867a8df3 0x313a3a1c26904a9 0xcb444d4787828a 0x1fbe0a28a8e8f67) (w 0x523f8cd1710c1 0xfdc428486b810a 0x22ce1878d4290fb 0x4e245fc3ab1469)) (q (w 0xe62481c0eb0216 0xd8c57149098ada 0x22342f68888926f 0x21542f6885092b3) (w 0x304c2f7891692e7 0x1e842f6879c931f 0x26f60df80149373 0x8ec4f085ef10bd)))) (q (q (q (w 0x27560a283130e2e 0x275e44285ed1101 0x24c24f1cc1d0631 0x136c3d949f588c6) (w 0x223c51e87a289b7 0x52c52f47b38f06 0x1d743c087a11012 0x23c3264a03828a)) (q (w 0x1cc41018724942f 0x28f60b388fe946b 0xfb41d583f71111 0x219a520c14507de) (w 0x3fc59247f18fe2 0x514402879d0eb2 0x29d612681dc94db 0x29ee44082031009))) (q (q (w 0x22044028a170f39 0x2a3e227870a942f 0x2c92388c1450e21 0x22b249cc1451272) (w 0x1a9a463c145118e 0x5145174a9d84b2 0x1bce379879a945f 0x1c865e988cb0e41)) (q (w 0x232e18c88cb1569 0x6b20d4c1450351 0x51427841ad828a 0x13b60a284ec89e3) (w 0x6ba0d5c1450355 0x51423e41af828a 0x11ee0a2847a88fb 0x13aa277c14509dd))))) (q (q (q (q (w 0x51423f44eb828a 0xfae0a283ea88ff 0xfa21f6c14507d9 0x5141f343e9828a) (w 0xfbe0a283ee87cf 0x28b24c1c1451305 0x5145154a2d828a 0x22de0a288b69457)) (q (w 0x2312471c14511c5 0x5142f248c5828a 0x295e0a28a568bcb 0x1c4a38ac1450e29) (w 0x5145834713828a 0x230e0a288c29553 0x2aca36fc1450dbd 0x5141e24aaf828a))) (q (q (w 0x23ee0a288fa878b 0x232201ec1450079 0x5143f148c9828a 0x1c160a287048fc7) (w 0x264a3efc1450fbd 0x5144694993828a 0x297e0a28a5e91a7 0x1c02559c14517a9)) (q (w 0x5145ff4701828a 0x1c5e0a2871695b7 0x1992369c1450da5 0x51448c4665828a) (w 0x2b8e0a28c2c9233 0x3062575c1451879 0x5146074b07828a 0x2d660a28c2a964b)))) (q (q (q (w 0x24ca5aec14518a5 0x5143e64933828a 0x2dbe0a28c7e8f9b 0x31ca48ec1451239) (w 0x5145bc4b71828a 0x9fe0a2827e96f3 0x5824a0c1451281 0x51465a4161828a)) (q (w 0x1c0e0a2870297ab 0x338a527c145149d 0x5144564bf7828a 0x189e0a28626915b) (w 0x33a25ffc14518d1 0x5146804c0f828a 0x308e0a28d0e9833 0x238246cc14511b1))) (q (q (w 0x51426b48e1828a 0x290e0a28a4289af 0x2eda5c0c1451701 0x5144d84bb7828a) (w 0x29660a28a589363 0x236a615c14518a1 0x51465748db828a 0x30b66598714828b)) (q (w 0x7ac111857f0b3d 0xa3c015820a986b 0x100c2c880a4987b 0xa34110828e8b23) (w 0x6a445c8c1e8443 0x307e6528caa9173 0x19f2627c0830359 0x19c2229c45308b2)))))) (q (q (q (q (q (w 0x18840dc81150226 0x188663c84fa88b3 0x13ba628c08f07d9 0x6aa629c3f3092e) (w 0x3e42fe4c658292 0x10ac066867298d3 0x258e4b184ee98e7 0x2ea40da81630ce1)) (q (w 0x24433841b38366 0x2a742754c7f812a 0x3256087875a953b 0x32866248737039e) (w 0x329608681090ce1 0x2e32655c3371131 0xccc1978197077a 0x31fc33881b7004a))) (q (q (w 0x32943ad81cf0e6e 0x32520cbc1131942 0x65e0cb877f0396 0xef6303808f035d) (w 0x3256187830d1719 0xaec67c4ca18692 0x67c4508140995f 0xccc6578ca0833f)) (q (w 0x7043ad87370efe 0x65c3cf81c5038e 0x32ce52a8b8c832f 0x3b61998c9501da) (w 0x10609b804119f1 0x1dfc1998c9501da 0x1e7c0e381c10e6e 0x102076c197036a)))) (q (q (q (w 0x2fa020c193192a 0x10265ac1391142 0x32e45c640418666 0x1cdc020877e997f) (w 0x3b40cb81c70382 0x17ac24c8a9c8083 0xcdc09f8899089e 0x2a741998c94953b)) (q (w 0x214c01180331792 0x5a40d98671103e 0x6e4030816302ce 0xa0c14d85668367) (w 0x32042168c830bae 0x193c37f83a70756 0x1c0c33284d5121a 0x96451787e3100e))) (q (q (w 0x1e9c44b87150bca 0x21d412f83351132 0x1fb427087cb107a 0x224214dc49b0066) (w 0x3254581813b151e 0x214c019849b0536 0x5c40698173103e 0x73439b86ad18fe)) (q (w 0x6e403c81b30efe 0x3b40a180410f3e 0x31fc0dc4041832e 0x1dfc076c1b502c6) (w 0x73c0e5879f0e6e 0x65c020875b038a 0x65e0ce80be8083 0x17920cecc7909f1))))) (q (q (q (q (w 0xa6e0d781b38c5a 0x1ab654d889d18ad 0x104431883f10ee 0x231437f8960951f) (w 0x207c107803304b2 0xcbc1998329171a 0x201c18287cb107a 0x160c1968b0f06fe)) (q (w 0x20fc44b84c51132 0x1d6c27c849310ee 0x2a6e227804110c6 0x2741eb898d0ce1) (w 0x116444e845f0136 0x70c3cf804110c6 0x22843ad8a8f0e6e 0x263643b883f1536))) (q (q (w 0x17b440389411105 0x1e7c22c8079112e 0x1fb414e875b0386 0x11665478737131a) (w 0x224441f8877150d 0x2636020886308b2 0x274254dc2bd18f1 0xd042f389d184b2)) (q (w 0xac43f685970aae 0x201c54d8b8d139e 0x13145878899073a 0x225c4c6849309e6) (w 0x21dc22c88910666 0xe760208863107e 0x131444c85e91a41 0x1164150898688b3)))) (q (q (q (w 0x96436b86ff112e 0x124c39b87cb107a 0x20fc43b8b0f06fe 0x218c26288990bd2) (w 0xdc40f44598082 0x224422c89878066 0x2a3c1ce84f70d72 0x104431883f10ee)) (q (w 0x117437c8afa873b 0x303c2e38589023a 0x1f2c41e88830db6 0x225c18285cd0b06) (w 0x1bbc36b85e50cbe 0xfc4403898704b2 0x14c44b044598eb6 0x26c446286ff0a66))) (q (q (w 0x201c4c3830504b2 0x124c3e5883d112e 0x116427d84f9089e 0x11663ad804110c6) (w 0x21dc27d89f509f1 0x11760208863107e 0x117403a84bd1599 0x104431883f10ee)) (q (w 0xe743bf81c90e6e 0x116622c88990eb6 0x116422ec5ed112d 0x2e34138804a88b3) (w 0x32344e784fb1536 0x116444882c10816 0xe743bf81c90e6e 0x104431883f0eb6)))))))) (q (q (q (q (q (q (q (w 0x193c64082828097 0xe762f286650e06 0x116641e8875194e 0x1fb4695881f02a2) (w 0xa5416082bd0562 0x179c40389870b36 0xf643bf88531132 0x2c3c4e18931112e)) (q (w 0x21dc27d84f91472 0x10443189a9107e 0x4344b346f98096 0x26c58d49618276) (w 0x197c13c82f8931b 0x1fb422c85e50e06 0x263607b8ca5131a 0x26340dc80b30271))) (q (q (w 0x179c40f815104d2 0xbf464a8897064e 0x2fbc403898712c2 0x214c44c81bf0f3e) (w 0x12bc25e84430efe 0x1cdc23484f7161e 0x26a437c840b13d2 0x104431883f10ee)) (q (w 0x2a844d846f98096 0x11ec22785d5085a 0x214c57c8bd9093a 0x10443187cb107a) (w 0x1a7444c877f05fa 0x17b412c86ff0e2a 0x1eac37c8891112e 0xa8422c447b8096)))) (q (q (q (w 0x5c5cf81d70fda 0x16423d8ba50ce2 0x1c0c34682c707d6 0x21d448287150cca) (w 0x17b440387ab107a 0x1be4448804b112e 0x6d4030814300f2 0x97c1f887370372)) (q (w 0x7ac695881f0666 0xb1c23d42a1866a 0x225c2f688070cca 0x13e44e186f91122) (w 0x20fc43b8a9111ee 0x11ee025804110c6 0x319c03a84431969 0x207c23d80b30542))) (q (q (w 0x9b46958271066a 0x12c41f88770666 0x10443181b903d6 0x4e2150c1b50286) (w 0x207a23dc4f7032a 0x8040fd81d7064e 0x1bec44586030fda 0xbe40fc83351132)) (q (w 0x179412c865f0dfe 0x13427b849311c6 0xa8407b8ca50262 0x1eac40388970bda) (w 0x218c41e887505fa 0x1be4448804b0082 0x2b52150ca1d04be 0x130c523460382ea))))) (q (q (q (q (w 0x2fbc19c8a39025a 0x27fc31d82c303e2 0xc0c31781e291ef 0x320405482f903a2) (w 0x21d43f682c30466 0x74616387cb107a 0x2742317c2590dfd 0xbe4181863304c6)) (q (w 0x74413b829303f2 0x182418d8319058e 0x1043e588750cbe 0x201c07b81a10232) (w 0x22442f6804d130e 0x12c65288990df2 0x7b424e85e50a7e 0x5dc3bf892d10a6))) (q (q (w 0x50c030816500ce 0x21dc301881f11ee 0x13244c38349107e 0x218c1508c950212) (w 0x1be444885ed0082 0x1360258ca51132 0xfc437f8a6709f1 0x222c3e6855904b2)) (q (w 0xd2414a8899009a 0x10443182a1192a 0x22442f6804b130e 0x11643f6404d8df2) (w 0x2e345c881510576 0xcc43bf8853103e 0x13419b8c630656 0x20fc43b88970bda)))) (q (q (q (w 0xd2414a86f91122 0x10443182a1192a 0x12c4c388070212 0x2fbc059896c809b) (w 0x2bda0e8c4f709f6 0x2e3417681370046 0x8944b8813691ef 0x11ac23488f703da)) (q (w 0x1340dc81b503a2 0x218c1508c950692 0x2fba026c04b0082 0x218c02581d188ca) (w 0x119409d42a18082 0x9b41508b8d05da 0x12c02088630692 0x1cdc65a8c668543))) (q (q (w 0x9c4199877f037e 0x21dc0998135068e 0x1e7c0208863107e 0x12c1508c95009a) (w 0x1a74541806c8267 0x1c5405980390ce2 0x214c0c1813901c2 0x1d44e18443086e)) (q (w 0x1dfc0df87370812 0x9a4199881f05b2 0x20fc43b832704e2 0x13dc27d84930f3e) (w 0x325444b85ed0266 0xa843d5830f061a 0x2244025804110c6 0xa6a059c04d0df2)))))) (q (q (q (q (q (w 0x6fc39b80b700f2 0xccc40f877f0292 0x17b41a3832704e2 0x1eac64a812f112e) (w 0x1e7c37c88910096 0x4ce05980f7009a 0x207c38a81490779 0xaec3f68d2b068a)) (q (w 0x6fc39b8b8b08ba 0x1e7c37c88910efe 0xd2405980f7009a 0x50c22c404d8266) (w 0x201c27c83d7033e 0x28e409687ed0986 0x2fbc15482250bd2 0x207c5c688990066))) (q (q (w 0x3164194832f066e 0xd2414a826d009a 0x20fc43b80b30266 0x2244025804110c6) (w 0x2c2b140418df2 0x1361278a0e8097 0x230a059c20103ad 0xd4c226412d8476)) (q (w 0x2ddc14e88a28267 0x17bc44b41358342 0x5ec06d83ba833f 0x2834507800c81b7) (w 0x15c45c342a1849a 0x9c405f43458a9e 0x13fc44643bd84da 0x1a3c31681aa8ac7)))) (q (q (q (w 0x3400387888ae3 0x13da37ccbb50d1f 0x30f414647898926 0x228e149803c8f57) (w 0x13e247bc2630635 0x131427b496180ea 0x26363768b0492e3 0x2c1209cc0f30271)) (q (w 0x1ac2b949d19222 0x15c0fe406b8016 0x239c41b41fd8196 0x15c62b883ea8ae7) (w 0x299e00780130029 0x1fca541c0810355 0x2a3e61c88191282 0x22e652188b91021))) (q (q (w 0x290e2a683cb0149 0x1c4a548c49309dd 0xac04f4a9b8dba 0x16a62d48a568057) (w 0x1c4a52fc14b14bd 0x1a6c1a44a9d921e 0x28ca34dc24f0562 0x18bc37d4a338aae)) (q (w 0x2a9a566c5e90c5f 0x18846464aa7965a 0x18143894ad58816 0x26a45878d348c0b) (w 0x2be0578cc0960b 0x4e61b283970271 0x1c4a1cbc08f0355 0x96452e4b1b8d96))))) (q (q (q (q (w 0xb6a52ec5590bd2 0x10042774b9181be 0x319c64e8930976b 0x30e6042894097b3) (w 0x27ca61ec49b08f9 0xc1446249f3849e 0x33060a1847c996b 0x4e2302c3ab0c09)) (q (w 0x41407241398736 0x1fba072c1ab035a 0xbf45814cd18932 0x338e1d283ea99ab) (w 0x14124b2c9650f41 0x29a6402880b14d2 0x2a8c19a86c71629 0x179c402880b0662))) (q (q (w 0x1c5a674c8090bda 0xeac0a88a0718de 0x200c3f983370ed2 0x326c4f44ced8aae) (w 0x1fe449a8a310ffe 0x15dc2ed832b19da 0xcd458a8a6919d2 0x201440583311546)) (q (w 0x25ac40485ed0bce 0x326c44e84f49937 0x1ffc67687f9126a 0xcd458a8a690656) (w 0x15dc4b583311546 0x33a42ed85ed100a 0x29a640485e71016 0x326e01980370fe5)))) (q (q (q (w 0xa0c1428cd716b5 0x6411b89c699af 0x1b7c0d5831b00a2 0x295c48d87150c0e) (w 0x1c0c3f940198066 0x33a60a182310642 0x20242f686631001 0x33b60a8847c8cc7)) (q (w 0x34062f584a70fdd 0x82a61ec1511879 0x6e2507c293141e 0x286c49f81b7114a) (w 0x50c2f48702914b 0x201419287f3006a 0xa4c1188b8f0562 0x22943ff802f0162))) (q (q (w 0xd2452c1b9036e 0x2d7c2c640358bd2 0x1a3436b8ab307d6 0x201401a871504b2) (w 0xac407482a5162a 0x1e414a82890552 0x26c49f81730ff2 0xd64528c9b013a)) (q (w 0xd41a48ce90b45 0x26fc49f403594d2 0x229404e809b01d3 0x2745a94035806a) (w 0x2ace20389c2914b 0x15224ddc4631375 0xc9460f4b1b9636 0x9cc2ed857e96bf))))))) (q (q (q (q (q (q (w 0x29ce53985e4983f 0x1f8411d8a091925 0x13fc3fd87ab05a2 0xcd43d34a0990ba) (w 0x24cc0fe831a99d3 0x7e414687e10476 0x22a448d88cf0a42 0x13fc4308a570e26)) (q (w 0x33a442e897f1412 0x2164413825f03d6 0x9cc019826d10be 0xc9c40941fd84d2) (w 0x9a43d541fd83fa 0x7f60fe886284bf 0x1ce2454c2d11185 0x20d2504c719060a))) (q (q (w 0x33a61a683510a86 0x29ba687c5e7112d 0x16c03b4d178686 0xeea03bc0bd017e) (w 0x2f6005817b0f8a 0x1f1615b82bd1719 0x51601980ff0289 0x1eba690c6db0b1d)) (q (w 0x1ebe09b813b073e 0x11ae234846b15ad 0xfba45bc3f7116d 0x228463c4d39811e) (w 0xa9e153876498f3 0x17922b9c56d0ae5 0x24843ce4d439692 0x25e64bc885c9243)))) (q (q (q (w 0x1e6c3ce8ac90f45 0x17e1e8805e9aaf 0x1e4a1e8ca9b0b1d 0x2dec43047678ece) (w 0x2f0c3f0461d8c3a 0x6ce0d9833e8fc3 0x1b744ce88cd19e5 0xd2219fc7130e22)) (q (w 0x17bc40948cd856a 0x1c924eac9e113aa 0xabc1a44bc38106 0x68468b829a9ab3) (w 0x33142f689168537 0x356e1988335198b 0x245c6aec5e70fa9 0x343e68788989abf))) (q (q (w 0x358619a8331131d 0x34a61928d5d1a51 0x2f32364c1790d91 0x5f43384bcd9932) (w 0x25dc27b417d82f6 0x326628a8d0c92ef 0x2e945d489fd0cf5 0x24f61b4893c9a1b)) (q (w 0x3522563c45f158d 0x17ac5c04d4982ea 0x12e625c86d09703 0x237a025c00f0095) (w 0x17c45da46d18682 0x2ed60198c6491bf 0x2b0206dc00b01b5 0x14d463c4c6592ae))))) (q (q (q (q (w 0x34a61958d2898f3 0x1ed251fcaf1147d 0xd8c36047b595e2 0x30d61158c348d83) (w 0x18ca347c1f70d1d 0x1a4035463383aa 0x1ae2f48c2280d3 0x236a2f4c5eb14b1)) (q (w 0xa7c53648db8bda 0x24e61a1893894b3 0x31ca099c10f0265 0xd0c0724a6d869e) (w 0xcb61968c0e81cb 0x11621a1c34104b1 0x17bc19f44598066 0x303e2f68c18867f))) (q (q (w 0x1b02326c3410c99 0x17c461546c186d6 0xa8604d82a08be3 0xd12279c4f31ae1) (w 0xcc4704345849e 0x285e5bb8a1691c3 0x2dde187830d000d 0x304a60cc1510ee5)) (q (w 0x9ac4bf41fd83fa 0x14ee29d859e9847 0x17b43c081491041 0x1cd2615c1a116fe) (w 0x28c2639c7390bda 0x22f420184350c7e 0x28c63ee89351276 0x215a6aec151140d)))) (q (q (q (w 0x1ce26b1c8550bce 0x2e9a6b2c73b0bce 0x2cd26b3cce50106 0x208a138c27104e6) (w 0x290a59ac8210bce 0x17b43be4d698b2a 0x17b44104d6b8f02 0x156447d4d6d903a)) (q (w 0xcec51648fb87ee 0x1bc43a7433b9192 0x160405246f199be 0x166c13385968b03) (w 0x99e1e7856f1486 0x290e3a680ff0ff1 0x1eaa3d9c7b310ad 0x34240d542498492))) (q (q (w 0x2c04f4adb95b6 0x1d9c3f74d09800a 0x251c42b4767853e 0x71c1fc87ee928f) (w 0x71407f89829adf 0x1a4621486909ae3 0x2fb43d040cd819a 0x99c1f14d738f32)) (q (w 0x1c54303839684cf 0xfac26e8b7a872f 0x1d9e3b3879296f7 0x1e7249cc0ff1271) (w 0xc1445b4d75811e 0x35de08580e0916f 0x31d2153c2ad054d 0x32642aa4d79865e)))))) (q (q (q (q (q (w 0x118c27a4c998a9a 0x2fa444c4d7b8f6a 0x7e410188a297d3 0x11e02387e69147) (w 0x20723f3c07907dd 0x8c0dc4d7d87ee 0xfd461f4d7f821a 0x18ca6c0c4ed09e2)) (q (w 0xc6418b805504c2 0x2974373879e8c67 0x1e743d18a6f0f36 0x360c4728bb89b07) (w 0x2e9c10f822b0f4a 0xc9419382af1ab2 0x2396195831304ee 0x1e82390c2d10e41))) (q (q (w 0x29bc3cf84930da6 0x1e5c3c789310f46 0x26cc5968ba694df 0x26f64de86769b07) (w 0x2400780130f1e 0x33940df8cc29b0b 0x24c26c3c331174e 0x7bc1878a39008e)) (q (w 0x130425e84c503da 0x11c19a8d86808f 0x361e2628a451b0a 0x1da439286291005) (w 0xeac1f54629900a 0x362e03283cc9b13 0x30760a58c1d0ed5 0x13143bb876f1261)))) (q (q (q (w 0x205c40789309b1b 0x2ff460e88109b1f 0x307659781f697fb 0x11615d804500ed) (w 0x1fe203bc23b0e05 0x145c56c4cb7996e 0x227228bc36306ca 0xc143b44ad9927a)) (q (w 0xd542aa4d918e7a 0x150a6c9c24f06b2 0x14821dfc3bf078e 0x2aa1e3c2190426) (w 0x184448688df031a 0x13fc40c40ab8802 0x2a14401418d9036 0x2a1611d86d08c23))) (q (q (w 0x15526cac0790c4d 0x2c3c27c4d9793d6 0x91632282449b33 0x15b62b68adf07c5) (w 0x2c8c02a83770ce5 0xefc1c0841b082e 0x11e427f8a7907de 0x1b2c48783ab1b12)) (q (w 0xe0638a869d0e26 0x1c0a339cabd07d5 0x9ea55ec6651902 0x73c464422d845a) (w 0x30c42fa427b87f2 0x1b9c6b94adf82d2 0x1cd4040879c9863 0x36762f7888c9b37))))) (q (q (q (q (w 0x321a6cfcc4317d9 0xb7c6434da18c86 0x174c2ac85651542 0x171410c85310d56) (w 0x1db43b1877511a6 0x1bfc377849f0b5e 0x17b4388899d04b2 0x1594621876885bf)) (q (w 0xb7c22b8c3f0ba6 0x1d8c3ba82590dfe 0xb7e2d785ed0eda 0x1402643ca2b0f01) (w 0x1c444ce8afd14ba 0x134c12c86ef17da 0x115c35589490d6a 0x127c25182df190e))) (q (q (w 0x17b43b68775177a 0x1dcc3c085af0b9a 0x1db6369878085bf 0x124c5cb42df85be) (w 0x1db23bac76d05be 0x3644515844f0f12 0x1db616f87810eea 0x1e723bac4b31461)) (q (w 0x19e23c4c7a30e0a 0x2c4a518c1150226 0x52150c2a1049a 0x44c08a83db039e) (w 0xcbc199801097db 0x18ec04e8926990f 0x2a2464d4d91836e 0x105c55088e89513)))) (q (q (q (w 0x2ad40c787e50e0e 0x20343d685e10b5e 0x2e3a0c7c3fb0066 0x7740c380b1065e) (w 0x6e450d89dd04a2 0xdc4078817036e 0xa7c019846f180a 0x1c1e4a8829e8163)) (q (w 0x346c0c78143137d 0x2eb464382dd0ed6 0xac415482a5103a 0x20843838349052a) (w 0x2eac40f8727102e 0xcc058829f0132 0x2c62378c05006e 0xcbc68d87d108f9))) (q (q (w 0x180403c86d70d2e 0x2eb439383fb0d0a 0xa5415482a5055e 0x301414f846f0692) (w 0xcc058881b0756 0x2c447c881c8163 0x2c63838033180a 0x2c20c7c45b1119)) (q (w 0x2c8c3e14601806e 0x2ec2342c1d503b2 0x8ac0ed4697864e 0x14d41a489cf064e) (w 0x334234bc6970e0f 0x308c11047d18bd6 0x23a61938c948fcb 0x23e65438ab3162d))))))))) (q (q (q (q (q (q (q (q (w 0x6dc08a81750ce1 0xcac68749bf8372 0x34ac1158cc69757 0xcac59483491122) (w 0x25041188295053a 0x1e44038bab0c9a 0x220c4f5809d0fda 0x6d40bc81750ce2)) (q (w 0x1a244df8c7f0e6e 0xa45ee86709763 0x1a244df8bb10362 0x2ec60058560937f) (w 0x214c6878be90b95 0x2a6e54d86168b97 0x33e2611cca71a85 0x16345f282bb056a))) (q (q (w 0x156438986dd052a 0xa3401e4cd1930e 0x207c5c68a13043e 0x273c1a483290666) (w 0x1564302823119a2 0x22444c387130d96 0x241a509cd0f1132 0xf045468547046e)) (q (w 0x225c29485310956 0xca452e881f0862 0x1f3438286fb042e 0x214c25a84f907e2) (w 0x295c36589451426 0x21d441e89870e26 0x156468784e10312 0x19c2218c8991122)))) (q (q (q (w 0x12ae4608c490f72 0x19c22a3c9eb1a6d 0x2c9a483c09d0136 0xb6e19282db01b2) (w 0x201c3138305112d 0x284e11283488c4f 0x4dc09d839f0092 0x104313875b11d2)) (q (w 0xb143f687370102 0x36400282db0f3e 0xc9c65f439f81aa 0xc9c659462791d2) (w 0x34fc6ca8bc4964f 0xaec11483290eb6 0xc9c40382fd171a 0x3541cf8627164e))) (q (q (w 0xb1400580d905ae 0xb6e26482db0f3e 0x179c1cfc9870bc9 0x18b444b832b1132) (w 0x325452a8d2a8c4f 0x1045414b27864e 0x261c3138b270e6e 0x193444146278fda)) (q (w 0x20444b85e7100e 0x2c9c19182310e6e 0x50c19588990fda 0x2ec216dc2db0c4e) (w 0x6d40db8ca500c6 0x59c47484768c4f 0x19c465281b90046 0x1e7c4a7862702ea))))) (q (q (q (q (w 0x26fc3cf42db85b6 0x23a607f89c48c4f 0x1fb44c380410c4e 0xb6e16d875b100e) (w 0x189e3ad845b112d 0xb6a4dfc2bd1799 0x124c15f42db9756 0x274450385df0aae)) (q (w 0x20fc43b83ab0476 0x343c19b877f02a2 0x214c40f819f10c6 0x177c67e888a8bbf) (w 0x177e16d8d0f0fda 0x177c22ec45d1121 0x23dc35a85028bbf 0x230c16781d70bf6))) (q (q (w 0x1ec3cf81b70286 0x8040fd80790102 0x1f2c13f8a850502 0x8ec4038875107a) (w 0x1b2c1cf86090c9e 0xa1203dc9870e26 0x57c0eb820100fa 0xa6414b893300ee)) (q (w 0x261c43a883d00f6 0xe7c327823b100e 0x102c61a8c8c80f7 0xcdc1998431171a) (w 0xd2403b81510efe 0x1ec39b853f139e 0x56c0db879e80fb 0x23dc47544318286)))) (q (q (q (w 0xb3c3028b230112 0x1e416e84311186 0xa045c6820103f6 0xa5415d82b504fe) (w 0x201c03d873700fa 0x193c40f823b10a6 0x1c4c365839f0c12 0x1040d9407b930e)) (q (w 0x214c4c3879f0102 0x2af417c407d8e6e 0xa54167c34905fa 0xe762f2865f073a) (w 0x27ac32682311651 0x3dc0da81651106 0x201c43a883d073a 0x222c653898700fa))) (q (q (w 0x78a03dc81f00f6 0x7ec4718cc905fe 0xa0c11983150402 0xbfe2f2864f0502) (w 0xbf447180b305f1 0xa5414c82970692 0x3dc087875b05fe 0x57c21881b500f2)) (q (w 0x179432f807b0286 0x261c43a883d0f96 0x1f439b8853100e 0x1fb416d881f0bbe) (w 0x6d40618d1080f7 0x544653839d01ee 0x20f403e807b0efe 0x207c403898710ea)))))) (q (q (q (q (q (w 0x1fb416d85df10a6 0x7ec16e89c680f7 0x2e3411c82330402 0xaec15a82810506) (w 0x21d441e87cb052a 0x75a03ec807130e 0x3254107875b0202 0x201c43a883d171a)) (q (w 0x1834269841e8167 0x175421683a700e6 0x2fa451787e30322 0x8cc05983351132) (w 0xd2438186650472 0x1e4060807d139e 0x6d40dc8061030e 0x1c5430f80a901ee))) (q (q (w 0x295c4a285e50c9e 0x207c3bf8151130e 0xb3a039c04110a6 0x225a054c5e50cbe) (w 0x8cc0eb82f90606 0x197c3818665157a 0x21d44c388070bca 0xe740468089107a)) (q (w 0x261c43a883d00e6 0x207c3bf8151100e 0x10463b407390a6 0x207c039879f0113) (w 0x261c38a860710a6 0x224076879e80e7 0x32bc054408d81ee 0xccc4038875107a)))) (q (q (q (w 0x261c38a8607011a 0x8a40cb84f8811b 0x273c1a48311015e 0x6d403e8c4501a2) (w 0x1e7c03c8c7f18ae 0x50c0ae815b0862 0x17943278073011a 0x207c4c3883f10ee)) (q (w 0xb6c3f6807b10a6 0x1f141a440738bbe 0x28b41fa869080f7 0x21d424d8b7112de) (w 0x1c544868c530d3a 0x1264655407d930e 0x261c2558bc90fde 0x3241ce408d8082))) (q (q (w 0x2dc44b7807d07be 0x1dfc0a8849b0fc6 0x21d441e8041011a 0x261c38a869d100e) (w 0xb6c044881e80fb 0x1fb438a860710a6 0x1e7a044c9870bbe 0x1cc431808900fa)) (q (w 0x207c3f688530bbe 0x2ac22c407385b6 0xaec4488737194e 0xcc414a8b8d0f8a) (w 0x325419b83490efe 0x1040cf8807066a 0x1dfc0b488fe80fb 0x1fb403e8899094e))))) (q (q (q (q (w 0x189c03982db103e 0x1c5402087ef1192 0x2bba03ec987033e 0x22616083490456) (w 0x9c401c8ba50ce1 0x273c0448b8d077a 0x2f2444889fd0582 0x1cc03e83f107ee)) (q (w 0x201c4c38d708073 0x252203ec08f033e 0x314421783c10706 0xfdc2f884dd1496) (w 0x325403d4089811e 0x2244488333065e 0x6ac5da8c4d0efe 0x181c346890d020a))) (q (q (w 0x1d6c02087151306 0xe43cf808f00fa 0x21d441e87cb033e 0xb6c40f8807130e) (w 0x270c69a40398fda 0x29f41f5407b9352 0xa74487888b1846 0x2f945ac86f50c96)) (q (w 0x343c27d8737194e 0x12cc51c8c9d1132 0x261c5cb84b11386 0x21dc41f807b1122) (w 0x12cc4bb407d903e 0x3192044c83f10ee 0x2a6c14a854102d2 0x113c65a85b90b6e)))) (q (q (q (w 0x1f2c27c84f707e2 0x23a43cf8899107a 0x21dc02080891a1e 0x1d6c4038897130e) (w 0x1cc01c886300fa 0x23644887ed05b6 0x26c410d812105f1 0x16dc57d8aa103f6)) (q (w 0x175c14a85d50b72 0x270c25a837f0a82 0x1f2c448808d0926 0x179432f8899107a) (w 0x2246878a57128a 0xc1443b883f130e 0x1f43ad8807112e 0xb6c039803910c6))) (q (q (w 0x12c447c407d8fda 0x1f45438877107e 0x20fc039803910c6 0x188427c403990ee) (w 0x124c55c84dc80e7 0x1b7c064847e80fb 0x22638a869d02aa 0xe94249896307d5)) (q (w 0x1222046c491091a 0x188c1d286a71522 0x2340a181ab0ae2 0xe443b82a0811b) (w 0x2ae5a780388153 0x2be149821d1a55 0xbe017802911b9 0x19c45a580d71441))))))) (q (q (q (q (q (q (w 0xbe01c802f107e 0x27ac4f840ab8156 0x2d7a017c02f0156 0x5d40be8877064e) (w 0x184149821d02d6 0x2ae01c804b049a 0x2a7c39b8c4f0f3d 0x24e01c89870126)) (q (w 0x1e7c4c18079015d 0x1c5430380930152 0xe412680f7130e 0x24e02080ab1756) (w 0x19c406b883f1a8d 0x2f944da40a98126 0x1a342ab8d8907e2 0x222c4c387150c0a))) (q (q (w 0x8c406b8c471756 0x19c401780db10a6 0xe414480790126 0x1e44c1879f0152) (w 0x261c5d580f70082 0x2ae06b81b68153 0x6a40a583290efd 0x2be4c387150c0e)) (q (w 0x2bc3cf80a90155 0x3dc02080db10a6 0x24c3388bab005e 0x50c0bc85ca8127) (w 0x261c58f81b70656 0x2f12054c0291116 0x1cdc5c58329064e 0x261c52740ab8072)))) (q (q (q (w 0xbc054879f01ee 0x9401480ab0082 0xbe5d580930006 0x1d6a049c4551969) (w 0x2a8457d809311fa 0x1e7c2c685330a62 0x313c1fd8b7505ba 0x20f43e58b8b0fae)) (q (w 0x2264020803910ee 0x201c4c387150c0e 0xa440fc8c7a8127 0x1b7407b88070126) (w 0x179432f889916b2 0xe44c3802f103e 0x3dc4c38c7a805f 0xa5414881f9100e))) (q (q (w 0x261c2f2865f005e 0x44c483402f8072 0xbc03c89830f3e 0x3dc0208039130e) (w 0x1e41f5402f912e 0xfdc680409387e2 0x2ae63089f88153 0x273c19c81eb04bd)) (q (w 0x31bc5c640af8072 0xe425b82ef066a 0x2ce41f88771212 0xe45c582b116cd) (w 0x35e634845281a3 0x177433e85ad1b3d 0x201c2ab855d0ab6 0x225c36d84570b12))))) (q (q (q (q (w 0x22bc43a883d0f96 0x124c12c86d70e22 0x261c46487ef085e 0x222c4418041033e) (w 0x48636d870481db 0x261c44580ed1132 0x5762c385d281db 0x90c1638aa1112d)) (q (w 0x15942a38807103e 0x9dc41e87cb0b1a 0x246c12c86d70072 0x14fc2c1898714ae) (w 0x16fc44b415f9132 0x96437f815f02ba 0x191407688c9085e 0x261c3f7883d0d56))) (q (q (w 0x226443a819f0082 0x207c163824282bb 0xe413b8547100e 0x261c52b891b0a7e) (w 0x17fc2d0889682bf 0x163c13285cf02be 0x30fc322815d0b12 0x21d441e87cb0d56)) (q (w 0x96436b8711115e 0x67c02089870fde 0x57644c80ed0b06 0x5740afc457112d) (w 0x67c02089871192 0x225c340888282bb 0x96436b8875107a 0x57c2e6853f130e)))) (q (q (q (w 0x1fbc21780ed02ba 0x1040cf89871192 0x116c650875a81db 0x1040cf89871192) (w 0x3b444880390af2 0xccc65040ed912e 0x1dfc44b845b0eb6 0x232407688991a02)) (q (w 0x1060cf8041130e 0xe41588d211121 0x67c4c382590dae 0x2e32020c041052a) (w 0x22442cd89cf04e6 0x1041f880d107ee 0x3b41158b0281db 0x2f241fb88910b3a))) (q (q (w 0x10602080d107e2 0x2262068cc790d71 0x22445c687cd0662 0xa5415882a9054a) (w 0xfc44458039130e 0x225c607889081db 0x2e3427b8c6d089e 0x21dc19a89310656)) (q (w 0x273c4418987107e 0x104431834905fa 0x149c663415d8072 0x113c44b89b1065a) (w 0x343c1a482fd130e 0x166438380ae82bf 0x2c3c60f86fb1122 0x1bfc0af84f70926)))))) (q (q (q (q (q (w 0x57444c8d0f04b2 0xe44c3883f10ee 0x3b4445804110c6 0x218c41f819c81db) (w 0x3b401c82b10082 0x13d4498857e82bb 0x166c110826b02ba 0x20fc43b82b10b3a)) (q (w 0x3b402088630072 0x2264687862e82bb 0x20fc43b84931262 0x222c0208863130e) (w 0x218c27c815d1122 0x12ea076c0ed0082 0xac451b8bcd0fca 0x5761b2836313d2))) (q (q (w 0x261c1828c8f181d 0x225c441804110c6 0x1d6c01c815d1122 0x218c07683631a5e) (w 0x57e43b883f0082 0x22440af83f10241 0x20fc43b889902ba 0x222c02088630072)) (q (w 0x1a42090c98701da 0x2b4453c8479029a 0x2b8424984b310a6 0x155c2ad83370efe) (w 0x224444b86db0b12 0x218c43a83f1080e 0x3b41bf888b0082 0x1c5434e82590dae)))) (q (q (q (w 0x2c5a090c121130e 0x20fc020886306c6 0x486076812110ee 0x22440a6c2b11309) (w 0xe427d88970bda 0x11720aec04110c6 0x3b4090815d080e 0x292076c04110c6)) (q (w 0x343c50f84b30bb6 0x104431836313d6 0xbc24281b48243 0x10443184b30fd2) (w 0x292017c89113d6 0x1b5c2c4815d8aae 0x225c294802f04b2 0xd8c4f58883130e))) (q (q (w 0x484203889107e2 0xbe0208863143e 0x1c5436b868d0ce5 0xfc44f5898704b2) (w 0x10443184071122 0x224444185290242 0x225c0208863080e 0x1cdc017879f0106)) (q (w 0x3b402088630812 0x218c0a68910805f 0x303a090c0390082 0x13ec3ad844f060a) (w 0x48444888971a5e 0x20fc43b8363005e 0x220c0208863130e 0x34dc14a80ae805f))))) (q (q (q (q (w 0xfc44988b0f0b1e 0x20fc43b84fb09ee 0x218c2c1803913d6 0x1b5c01780ed0082) (w 0x14a46078259089e 0x2be44189870bda 0x1a6c2a08b0f150d 0xbc41f88771942)) (q (w 0x3b402088631aa2 0x1642017c0390562 0x27cc64585050166 0xac44f5804110c6) (w 0x2bc448802f0072 0x1b74691402f81da 0x207c2f6889916b2 0x2e3469588910662))) (q (q (w 0x22cc14a82b1054a 0xc143ad8d590692 0x225c017803905fa 0xe62c98220805f) (w 0x1061b185770f69 0x313a017c02f100d 0x56c0d740af8386 0xb3420c85aa8167)) (q (w 0x1b3436785f30c72 0x85c2c3856b09d2 0xe14029801d04ca 0x193c056828504fe) (w 0x273438988cf0bca 0x13fc58d83c314ae 0x1d340bc8b7c81db 0xcc300829f0e92)))) (q (q (q (w 0x2b5c3af85af11a6 0x1d743a58753005e 0x1d2c44e8463089e 0x4863aa845f0ea6) (w 0x27a4360856f1af5 0x1d2c44e81210eb2 0x2972090c45f0ea6 0x13cc27c414d8b5e)) (q (w 0x234c2d7875f1262 0x1d2c231844f17ea 0xbc3ae87590ea6 0xb2c185415f8eaa) (w 0x2d341e385a705a2 0x1c4437f86bb133a 0x179c51585af04b2 0xbc27f80410ebe))) (q (q (w 0x1d743aa87510e82 0xc043e0416b8066 0x27a40b5874882fb 0x4843ab815f08be) (w 0x113c3a9874b113a 0x27a4020889c8243 0x1d4c3a5845f02be 0xac461c87448083)) (q (w 0x167a0b5c747052a 0x149c38c816b0dd2 0x1bfc17e85c51606 0xdc12c88c50dde) (w 0x57c4f48755089e 0x4843a9874b08be 0x1d74020875f0bce 0x57e2d7802e8243)))))))) (q (q (q (q (q (q (w 0x1d74020875f0242 0x4860af875c8083 0x2c0c38c816b0691 0x1d743aa875f0bce) (w 0x28cc532416b85fa 0x149c19383250ba6 0x1bbc37f816b0b8e 0x1d742f38bf504b2)) (q (w 0x13da090c75f0242 0x10412c86ff149a 0xcc3ae875f0bce 0x1d7c0af81210e92) (w 0x2a745e541218eba 0x1d4c02089d082d7 0x1d1a090c1210e96 0x22fa0c8c02f17fe))) (q (q (w 0x1b4c017419789fe 0x124c498875f033b 0x1d2c3a986ed09ee 0x236a0cfcbf50082) (w 0x27ac69b8745053a 0x16bc03587570eaa 0x4843af8759005e 0xfc427b849317ea)) (q (w 0x1d740cf871909f6 0x1d7a0cfc32b0082 0x270c498874d0e42 0xd94508873d09ee) (w 0x1d1c020874b0ea6 0x6be3ae819f0e92 0xc5c10f8c090079 0x273c38c8311053a)))) (q (q (q (w 0x1d4c0d780750692 0x179430482d10e96 0x163c14a874717ea 0x1d2401787870dae) (w 0x1d541f88529033e 0x4843ac875d0bda 0x16a2020c04109f6 0xb443698bff08e6)) (q (w 0x302c18b41218b5e 0x197c304819f96c2 0xeac48c41af85a2 0x125c4a4421b8476) (w 0x1ee432a421d892a 0x1d72110c8c11892 0x2ab42d442438bde 0x238a126c2d11152))) (q (q (w 0x9ae1688bff0346 0x1cfc5fa82fd005e 0x1d1c19487490442 0xcbc53282bb0692) (w 0xcdc3af85eb0666 0x80c3aa42718e9e 0x1794168865f05f6 0xbc2b085eb0e92)) (q (w 0x3dc3a283370ebe 0x195403181b50c76 0x2b7c4af85f502d2 0x1d1c3a7827109fa) (w 0x257c32a427197ea 0x337c60b89fd1182 0x4b2138c74f04e2 0x1d743ab87450bde))))) (q (q (q (q (w 0xb444f589f113ba 0x6e43a3874f005e 0x5d43a480670286 0x230432a8091036e) (w 0x1d240a88190852f 0x1cf466f82970d12 0x9c43a6874f0486 0x1ce40e388648323)) (q (w 0x27d454342438f42 0x21bc41b829793a2 0x274214ccd9d10be 0x24c469942a18eea) (w 0x33fa166c9a913a2 0x9dc4f085e70532 0x179c44642999112 0xa6419582cf911e))) (q (q (w 0xa642c189588533 0xb6e13b89d48533 0x205c40782971ad9 0xbfe19582990476) (w 0xc2e42385e71085 0xe7e0fa81ef1abd 0x22744f486bd150d 0x136c193830b073e)) (q (w 0xe9e17f846308be 0x1b1a1dec3271a51 0x26dc1de83c7857a 0xe9c17f83271432) (w 0xbfc59a82ff09b6 0x1e9a14cc2990476 0xa6614c82db0656 0xb6e40285ed1011)))) (q (q (q (w 0xbfe3af85e70eb9 0x4f41c880270091 0x367442f413d889a 0x202c2f388088723) (w 0xef607f8040874f 0x123220cc5e1114d 0x17bc410441f8966 0xc3c65c44319026)) (q (w 0x273c45a8d5e88ab 0x265c47a4459965a 0xd2422c82e90622 0x221c2f3888488b3) (w 0x2c8c27f802e88bb 0x270c2bf88ee88e7 0x11cc6b18a871566 0x117436886491336))) (q (q (w 0xc2c14c87a7052a 0x116415b839f074e 0x18940d442cf859e 0x151427f897a88b3) (w 0xb4418b86690d96 0xbc4b5832b0862 0xe4414c83c70aae 0xe461678d61059e)) (q (w 0x203c10dc1510435 0x20dc412876f0656 0x24ec54343c7859e 0x86c66e443183ee) (w 0x330c21884930966 0xcd41988b57175a 0xe44167832b066e 0x24c44f4853a8437)))))) (q (q (q (q (q (w 0x12cc25e8c1f078e 0xaf40f783910926 0xf1e16783370436 0x86c1c881ef150d) (w 0xeac6ae4431878e 0x20dc412880f0ede 0xcac2ee85570862 0x10c61e382cf066e)) (q (w 0x317a239c3611415 0x176423982bd03de 0xb3c1e3821b0862 0x10fc4e844898722) (w 0x10c42ec84730912 0xb3c10d81ef0722 0x24d41504431878e 0xb3c1c883c70862))) (q (q (w 0x24d210dc21b03de 0x12cc47882cf8966 0x25a40a1815112e6 0xf1e0428c728723) (w 0x7d40f781f31989 0xa1410189d68863 0xb6c14c85e1087f 0x19a4458808f0436)) (q (w 0xb4414c8c2b063e 0x86c16d802f1ada 0xd2415d83c688e7 0x199c4898bf105fa) (w 0x6e40a180f7063e 0xb4414c8079036e 0xb6c017832b1ada 0x22c421f43c78436)))) (q (q (q (w 0xb6c14c85e10cd2 0xc7a1e3c3c70436 0x11cc4dc83c70722 0xb4421882991ad6) (w 0xb6c017832b1ada 0x86c6ad83370436 0xc7e50c8d3c8533 0xf1e50d8187036d)) (q (w 0x86e10d829909b5 0x2ce214cc2d1005d 0x1b0447c8b170b2a 0x86c26d830b150e) (w 0x1d62218c9cf03ea 0xcc4218443f8bda 0x17b42b9883a8863 0x11ce29f88430616))) (q (q (w 0x2b52244c2c118a9 0x80c22e44958582 0x2f8c1958660892f 0xcd4255c21b04ee) (w 0x357a258c4311ab6 0x10c418884b1143a 0x80c53089388863 0x136c21882bd08ba)) (q (w 0x70c17f83a712ca 0x2b546b282ff12ca 0x11cc26d8431057a 0x1a419c42ff8436) (w 0x23e46cb80d1079a 0x1a60398403150e 0x1a40f283210df9 0x34419c86030d12))))) (q (q (w 0x7b423982c5150e 0xaf410d81ef03d6 0x1a617f843109b6 0x243c1f583a51b2d) (w 0xbd420c865b0462 0xbf41d385e100d2 0x1cc04283f10692 0x10c415e8ad51aca)) (q (w 0x125c10d847309b6 0x10fc3ae4069874e 0x80c14c895c85ff 0x35b41c882db13ae) (w 0x7bc19b8d6b0656 0x14cc0690862 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1427393350175690775158579862549573200995631122),(21,752188008854315146),(23,114),(25,516155),(26,11745353782),(27,1531967),(28,1085497817961980074),(30,11677450286),(32,15100739608),(33,7969898747490334834833),(34,524949448326766572244862992529),(35,9335065932722246852761),(37,96768768565387),(38,1058448728514699406),(47,111611974221965),(52,1135030811357093935),(53,4612208498113751253054),(55,386577386038278509654456906192164514570246),(56,6789163014883785252999),(57,1085491219214647472),(58,8412728724089973784721),(59,576519580135317530),(61,8892357587952800907417),(62,100953386305342292403920910),(63,8301953677456122576942),(68,38688983868390008162607123),(70,4442367676705420938900396105261070),(73,183632468762698),(81,95668115996815),(82,1062978719844090060),(84,4612194978515755728925),(85,626471413245788026278073876656),(86,13208386729564038815782),(87,10551816850382868627473),(88,102262970736703),(89,86441553689123015700430862),(92,62871522033746114272919691),(93,515044718053547159299254501514),(94,1053962721878720659),(97,981886983818403975),(102,34458075608697675058839579),(104,72846193360510444545376413),(107,136129065463146919049809389030130734678022),(109,1053962721878532243),(114,8296213649545309759541139105619982),(115,1012654900665982928595003260938),(116,716157012409368630),(118,95792299224248597953014906984616354941461959855620130),(120,66498742214450520209424524),(126,1139511871398879262),(131,14462490561363849658374),(143,82209907469565501607387150),(144,316950433453550337362684764215),(150,4722848400468722704410),(153,7969939305726108442758),(154,11142342353119804121105),(156,63173790476715710720688274),(158,534853572365972554773314044048),(162,38688983800832165461352473),(166,4612231017211802509374),(174,1058470171877408877),(175,8389599349),(176,34088149114895),(181,4722848418062922203198),(182,1058466873409249419),(190,20106703344296274342267208209044701218),(191,878304192523108507),(192,981871590655615111),(193,981886983952629915),(194,125903880405126),(198,1053944575104409658),(199,1053900593431257113),(200,8264843990136363687960),(202,121508115734677),(203,109412398879118454434881627),(206,68727597662270),(207,6369444191570174390305752890138674),(212,10551816850933027127318),(213,10551816850933027127310),(214,10551816850933027094542),(215,130872714015390714592428087),(217,38688983814345163366719502),(221,87421510377614),(232,15100879001),(235,2028404386284037923462673126735878),(237,8412526042313250930856),(238,873792345753075846),(239,128657558593683),(240,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(248,1080963428250927248),(251,107214464712872),(254,1053965470187978848),(259,10847144907794660253702),(260,792729753027199111),(261,11275657350),(262,11678310534),(269,15704530991),(270,117269494288334069109948482),(272,716158662616424472),(278,128102769434758),(288,10994520702001000833034),(289,1008893187614244897),(290,14905446625006609326090),(292,1058442681200779432),(294,4462672369230480880070081273847850),(298,837765199746654367),(299,1053944579064430763),(300,27717009470),(301,1053944578930204810),(302,1053944579064422538),(303,96768768712872),(307,76473450479740095230066868),(309,316947408962033279270964699167),(311,9298240006267967250602),(312,1008926723255050264),(314,138554573168781),(317,4722803380416172728337),(319,4722645732437975711782),(331,1139543212178546882),(332,8855450548868284276758),(333,4722614197893325832206),(335,1294399),(336,9335137994166656262338),(339,8892357563211104788655),(345,1085463728604979342),(348,114852565094406983399596124),(351,139104060408025),(358,9335137994166656057497),(359,139103322202307),(364,12483723443),(365,16107184182),(367,67705601845583414087368732),(370,15532680958410100195348),(373,65289816381322892860866696),(375,1139543212648267957),(383,131951596937240),(388,12550373430),(389,16913031297),(395,172627285393450),(396,172627285393434),(397,172627285327898),(398,100954603745421208274419759),(399,1080987620124197008),(406,9298239943586542501944),(413,623968933220035436399846473760),(414,72846414644858892733243558),(415,5111761502066551584104579361816624),(417,227057741520943),(418,9298217483319410811053),(425,13423403142),(429,14794739153262386675778),(441,555396320233986056471815510634630354583562),(444,1468229558448218118),(445,1058470167917576331),(446,129207784169611),(448,174243681686432774924282416069688022024206),(456,76473413554672313385066523),(457,1058466873409265803),(458,1053963273782263891),(459,4722645731887213174810),(460,132506990485680),(462,21269676336945844846341055246007189518),(463,138553834438785),(468,1711436585663078508),(470,792729753027223687),(472,12987070839973862924320),(473,1085496717511073962),(475,104581381609640741120475162),(476,119860459298954),(477,1053962723422060682),(478,1013393482733314071),(479,1630361895557537869),(482,183624683593798),(483,8043618173089699971210),(486,121510666264714),(487,129207784546474),(488,4722875446807511941168),(493,87421308977176),(497,9335137998015014060236),(499,183623811153990),(500,1504246260973486094),(501,183623811153934),(502,183623811121166),(503,183623408467982),(520,131956429430928),(521,1053944579802652841),(526,1522266157712302098),(527,1139534415481421978),(530,119860996235410),(536,1013402285336698927),(537,13577348635934797389872),(541,716158662817660982),(544,6789199049178161004692),(553,123314123386405014953541657),(554,761192459732680849),(556,284744949562805006250505617430),(560,1026940025743884441),(565,76473229087284363452235929),(566,1008925627301560472),(568,981870487519322139),(569,15772180609),(571,56524071171448703609356424),(572,4722848418613416312894),(573,68010047157495888950247560),(574,1558296054712582170),(575,1558295504352788506),(576,13909362977973501091862),(577,8633760840166997958711),(580,132506990682257),(586,132506252230801),(597,76473450232011325506068527),(603,9335079443522806939842),(604,139104395944141),(611,9335079443521531822237),(612,1466514),(614,1135030266232520860),(615,96768767614991),(617,3187027),(618,563013731606028350),(619,1504255606821888014),(620,309514329630138465305336471574),(621,16913399937),(622,1504264404458881038),(623,539785383180577664990590525462),(628,307042983687456028022492430370),(629,12987084341976316444752),(630,12987084341976316444704),(631,12987084341976316379168),(632,12987084341976047943712),(633,9335079445721696051394),(638,1008893188151312417),(640,194620672491619),(651,9335133493865228083380),(652,4722848418062922137614),(657,13208413754460270542886),(666,16175112368),(667,13282160193960348811304),(668,13282196226605859799080),(670,15638003880),(672,1135009372491186328),(677,15906463915),(688,102815746965650),(689,1053908291220725859),(691,277331515939597768003812868140),(692,12416508038),(694,9335137998015014084826),(698,1139539913509036205),(702,1026940026280878283),(703,1135037413930541228),(704,76171182131347190468673708),(721,833262699832230047),(724,4722888963653842223154),(730,13651153627726985224245),(733,13724936101522781667380),(734,13872496542763753201752),(736,7708226811946787259666526789640240),(737,96768768712846),(740,67706487500997273770532895),(744,96768768688143),(753,873796744672108682),(754,28992077886),(756,4612122915973915475997),(760,508960090112901152),(761,14351864145614343323654),(762,120407194837134),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,8389353535),(770,4722852930459380727850),(771,3514655),(772,3547451),(773,3947868970543292301326),(776,128650578780214),(777,8855148809893817745441),(778,138546787524713),(779,61147023406922231373257586619848196130),(780,2892057),(781,3514649),(782,131956428898385),(783,3514653),(788,594281946773462707133961650207),(789,1026923531257372807),(790,3547423),(792,96217939026059),(793,6368939089060275454118814315561000),(794,1080987619922960528),(795,13318999609771288756258),(796,14647165200672710262850),(797,96217939001483),(799,76473450479740094625972418),(801,14942313105852063088706),(803,55616786497414924738887814),(805,138554573168849),(806,4722830383870988599310),(807,3547439),(809,711649014735487006),(810,684627416971264024),(812,1507377),(815,3547447),(817,1693415588204314678),(818,70372704010266),(822,13872496542762679066649),(823,80273610948710),(826,1080944184179867760),(827,702641815480746012),(828,80273610948728),(829,1053922586415644778),(830,15052993570294320398402),(832,4103505916690493054526937070523963172245274690),(834,199027308847139),(835,8670987648018593210506),(836,12550660243),(837,1896078671618916402),(838,3514703),(839,8412526041763293757582),(843,9298244509315221553327),(844,3416411),(845,1085496718114906287),(846,3514715),(847,1135030815786868892),(848,8412728728487684751513),(850,94909310897861870102708271),(852,72846193360509896266252482),(853,122408351372412926619615298),(854,1026944423119003793),(855,579423642954255266904088756250),(856,4612122917624927993888),(857,9298240006267967209642),(860,72846193360510446021918877),(861,3449191),(864,16175046861),(866,1010267275345448851108805279782),(868,986391134678147231),(869,3481963),(872,11142297321521979711530),(873,563016481593065534),(874,1135030266030686301),(876,8855148803289835233310),(878,3481969),(879,4722645723640808816662),(880,1026923531257372819),(881,128650444619881),(882,16174719121),(883,1134993975368638494),(886,123709555286161),(888,8264852999535111446559),(889,1053962170175938590),(890,4612194984013112664081),(892,596758131740044746872449204366),(893,1711436585461702748),(894,10671571079),(896,4722929496601989447742),(897,70372703944730),(898,4612194984016132833342),(900,70728027219216661935603818),(901,508960090381549630),(902,132502963200105),(903,11812544649),(904,28186771518),(905,28455206974),(906,28723642430),(907,12483674158),(912,37783396492986988307603485),(913,13355929156955920621615),(929,102266259726495),(946,1026919683100868776),(947,623989487689222133035544346654),(950,5755947164180303822876),(963,27717009467),(964,623994321178661605931961794590),(978,623994626140594960057253593254),(979,16913268865),(981,96768768688296),(983,564567458592812495182448738452),(985,856730678146176969954925969500),(986,132506990543048),(988,10671595667),(990,64080595611984007657504902),(992,2454431560583041301546289728946210),(996,576486592974413846),(998,4612194984014522073136),(1000,4612122917624391122976),(1002,1135006073687965820),(1003,1026919682966675598),(1004,648596970684858415),(1006,139103322202320),(1007,38689869460746876463071270),(1008,8264925057129149480993),(1011,183628039012422),(1012,9298240006267967611082),(1013,92369581219870),(1015,4722803382616404246560),(1016,9298240005718076661856),(1077,5387097863744825712655),(1086,1080983763846643793),(1102,1026944424662892738),(1103,1504264404458881094),(1104,1026942225639678146),(1105,6272532552837344190503),(1106,11745353863),(1108,4722884429266077171738),(1109,123155503693913),(1110,106394327247860266573725728),(1111,3449209),(1112,3481903),(1113,11745435801),(1115,36574175471427282517884953),(1116,708167595791297905581151739926),(1117,981886980193509403),(1118,8892357587952868163778),(1120,10671497351),(1121,576493191252230170),(1122,4722911482202137542712),(1123,72541157563590242977955872),(1124,4722803380417380991008),(1125,37783396492987538063376410),(1126,12349448337),(1127,3481959),(1128,5829855740962542395422),(1129,4464634545523806371902),(1130,12765709902292852490266),(1131,139104060407925),(1132,4722875446806303858705),(1133,4464621029225822404656),(1134,1058448728514674830),(1135,12987016787981905428497),(1136,65892213129641477445771278),(1137,4722645736836559159318),(1138,842269348190101534),(1139,15839617219),(1141,29922832695026112912244742),(1142,11142315338119512449038),(1145,1139543212648317130),(1147,1414190210337841178),(1148,8892357587952800989378),(1149,4612194984015662678045),(1150,10671562894),(1151,10671571097),(1152,716155360390094902),(1153,972863841443668104),(1154,131955691233424),(1156,1139543212648112304),(1157,86871955701790),(1158,3514721),(1159,3481935),(1160,132506252411081),(1161,3449143),(1162,972878685924434055),(1163,98967590600824),(1165,3416379),(1166,2176904968926251892750),(1167,981864992377716826),(1168,911196410293036476090521354270),(1169,1134987379708313724),(1170,1008886590141939808),(1171,837749804301860922),(1172,6862904954082770862138),(1173,1135009372759793820),(1174,1135009373028253852),(1175,594245071879327059109264850984),(1176,9335079445721964413122),(1177,576519580135342127),(1178,14765744323),(1179,1008927827197239452),(1181,16980418780),(1182,1085496718383653069),(1183,80273610948662),(1184,4722830383871055749134),(1185,76472970792326687528386754),(1186,3416445),(1187,1135035763588563019),(1188,14315123807345938333762),(1189,1008905283852796000),(1190,87421510426771),(1191,102815008759955),(1192,12416442431),(1193,842260551895662682),(1194,96768768434215),(1195,14698438810),(1197,2176968032516785356826),(1199,14698143891),(1200,8412728728488221622417),(1203,557138306461838821665126088838),(1204,16107962497),(1206,995414277253963912),(1207,12765583798204147130397),(1208,139103322177693),(1210,8633787858466026315806),(1211,9335079445721897459906),(1212,1053965465825337440),(1214,1914089222441812010),(1215,132506990280872),(1216,837756402579324955),(1217,4722645723640808783886),(1220,15772237997),(1221,1135039063399211180),(1222,9335079445721628819601),(1223,1008905284121591937),(1224,8855279415932480438384),(1225,4722888963654916128830),(1226,1819518574713471015),(1228,118757322809415),(1229,3416427),(1230,3449203),(1231,132506722107567),(1232,8264857500385557954656),(1233,13651153631026661179442),(1234,8265127720761850642528),(1235,94018915745931),(1236,132506252288153),(1237,14497112214),(1238,119852807610407),(1239,1135009373095297180),(1240,4722911475605067776056),(1241,1085466478122352670),(1244,131951999590430),(1245,9335110970919289036994),(1246,47153494062834282639138847),(1247,72846193360505497414287529),(1248,1085495067505197165),(1249,8412728729038447247554),(1252,2170465435547780508135207559380998),(1253,13208332681418425950255),(1255,1482928),(1256,9335137994166656237762),(1257,91277847263391892178780174),(1259,16107184230),(1260,10671538203),(1261,8633913992245169733770),(1263,138550948733084),(1264,1053944579064004651),(1265,11585266932798737309746),(1266,990912328639144095),(1267,1414193508872806426),(1268,8892357587952331268290),(1269,227),(1270,14020088509751603503133),(1271,7969822199492084179094),(1272,129207784136843),(1274,9335079445721964552386),(1275,76171182131329593450250374),(1277,13651108582383788974135),(1278,120407194738827),(1279,87421510361227),(1280,8412661165696778182803),(1281,10552249264675096559707),(1282,120960977428627),(1284,684626312023171088),(1285,139104060408020),(1286,11745468558),(1287,96218677100678),(1289,12349415561),(1290,986391134678106271),(1291,8855148794497970069546),(1292,15101264077),(1294,1507501),(1295,15101296841),(1297,783705503623798799),(1298,96218677125262),(1299,96217938993297),(1300,123709823754385),(1301,4612231017210124419128),(1302,4722803382616941117472),(1303,4722780864068645797914),(1304,87421308977272),(1306,79167991635984),(1308,8412728726838417309849),(1309,132502963167313),(1310,102815008792729),(1311,9298244509318241820880),(1312,100954161428872561898864654),(1313,981868287690530839),(1314,711654513233231905),(1315,990879339733221515),(1316,900821639964467334),(1317,1585329197751697440),(1319,4722645723640808783889),(1320,1657386792527921249),(1321,1585333595798052896),(1322,12349415569),(1323,27918336062),(1324,86447051251253678101094432),(1325,8892344068353730928655),(1326,563013732679901246),(1327,10551947467966604615705),(1328,1441849),(1329,76171182131347189529133243),(1331,107212048482320),(1332,1056822),(1333,16174940329),(1334,2028471242300489109506482273075206),(1335,1013431425616298014),(1336,15101296729),(1337,4722645736286467702806),(1338,7158178969948368552070),(1339,13208413754460270772294),(1340,1558304301117038618),(1341,131948911910951),(1343,94904624852840169098043423),(1344,1058469622188753101),(1345,86440483710397902728937489),(1347,1085492869623152834),(1348,12483674175),(1349,1053962719663906954),(1350,1630361895557636173),(1351,91282533294870901417173006),(1353,76473561164708137047490754),(1354,10671538315),(1355,10551816850933027127313),(1356,12765709907790410276893),(1357,174245343505405994484886526460796766388258),(1358,22482518078),(1360,2535600816102142132265419658395682),(1361,132503232192566),(1362,131947905556534),(1363,1026923531190263961),(1364,100957481266341228285886534),(1365,837755296222011419),(1367,7708172398800220013494626989596701),(1368,936845487570288749),(1370,1711436585998639196),(1371,284756435538809090376894529542),(1373,114852675792885822756905011),(1374,316942875637783676450943328282),(1375,98967925956662),(1376,8412728727937257545882),(1377,7158129430352400441490),(1378,972892978300444807),(1379,123709622419576),(1380,13577366650333239771233),(1381,8670987639222433071242),(1382,563012083009683518),(1383,2535581007851665260734022372622370),(1384,15200662114420969373776),(1385,1080965077316993168),(1387,76473229087284363116740802),(1388,72846451646456524242100418),(1389,708167595791297905581151739918),(1390,1657386792259428400),(1391,120407194837127),(1393,10551803352778528759833),(1394,9298140877039728304144),(1395,13208413748962376736809),(1396,1139543212648169617),(1397,4612194984013313998865),(1398,13208337187768711651403),(1400,16175112400),(1401,111611101716619),(1402,13208332681419164295238),(1403,7379494858986439647366),(1404,9298172442927037055132),(1405,2535600817311215543840439949131810),(1406,111838108835827811588194388),(1407,1085496717980950733),(1408,125355601141899),(1409,16174743697),(1410,8892357587951122882713),(1411,4464548963385447268384),(1412,972878686729740438),(1413,123615100291544634567647238),(1414,122407096840658888262115334),(1415,8412728729037172129949),(1416,986403780672577695),(1417,102816485294234),(1418,98967590600758),(1419,1026944424058912962),(1420,1085463728873414798),(1421,4722848421910810181674),(1422,8633913992795529773222),(1423,102815008792718),(1424,66196437098682903925309578),(1425,1630361895557619754),(1426,4464548965584470523936),(1428,1058470171877130378),(1429,14563926158),(1430,11812544665),(1431,11342651537),(1432,53332287078425),(1433,11275575350),(1435,8412728729038447386818),(1437,101716369547318),(1438,86441553689107622403383310),(1439,96218677100583),(1440,711654512695975969),(1441,76472970792326687394119834),(1442,13651113095330338922551),(1443,132506990272685),(1444,15975159617400802197518),(1447,102816082509963),(1448,7158124910807975280774),(1449,10671472775),(1450,1135039063399309484),(1451,1053941280395296874),(1453,8855274904080005603375),(1454,4612194984015730008106),(1455,68916815340717699916611740),(1456,11437499272096421175334),(1457,1053963273782313164),(1458,138554573168844),(1460,93696215411453015573708825),(1461,716156463526002742),(1462,123151745146919),(1463,70372704010282),(1465,86871082655759),(1466,13577380161131920097297),(1467,1026922431410020487),(1468,4612122918174683807776),(1469,12323433926726932578318),(1471,8855274911783164182555),(1472,12987070831177165439005),(1473,1085496717980573866),(1474,9298167906338033598497),(1475,1135039063265132714),(1476,163425616307353245215308726278),(1479,1026919682966675591),(1480,14161445043),(1481,12483543103),(1482,837768498281513023),(1483,15101296793),(1484,8412728729038312980637),(1485,14832787611),(1486,96217938968711),(1487,96217938993287),(1488,119859250413631),(1489,8080511670033413513279),(1490,120407194804371),(1491,810742502202261534),(1492,87421443252359),(1494,837768498281513018),(1495,66195846802871445708161179),(1497,986407078938722451),(1498,10551803340134145040398),(1499,871585958027008477621142691872),(1500,101716571013289),(1501,1135026963334570077),(1502,1134992874514653275),(1503,8264857502583775559738),(1504,132506923172013),(1505,79168461332495),(1506,53199082445646305766228104),(1507,702645111263797276),(1510,596756016009261034817843495081),(1511,15200662114419895566390),(1512,8265123232005697019962),(1513,14020088512500852285469),(1514,38689205305888334693007386),(1515,1134986279055695888),(1516,9335079445720152088721),(1517,12483690559),(1518,842257802512687243),(1519,1135006073687965813),(1520,1062978719843836079),(1521,124806650757288),(1523,1135039055613829232),(1525,68727329415222),(1526,5866744738157469376545),(1527,123709555024025),(1528,11437499272096421175318),(1529,1022418831984132266),(1531,106391080584874496673677344),(1532,1026919682631098536),(1533,837748699420811279),(1534,8043618172539943247899),(1535,576523978181894170),(1536,981847947866824794),(1537,1008926170479853643),(1538,1425471),(1539,8892141388229699272872),(1542,1053944571010342955),(1543,4464621029226359275576),(1544,67707889381477186628796509),(1545,1008905284121591904),(1546,47153494062834282639663137),(1547,702645114417979425),(1548,8264843959346414444571),(1549,70729023428980979902242951),(1550,878300894927724689),(1552,5608057922228349820951),(1554,774711505421729808),(1555,98967590600806),(1556,8053448743),(1558,38688983814330319892619278),(1559,1008893184392421391),(1560,931007077698989339636171997214),(1561,98967925956720),(1563,1053900590612340775),(1565,109412398870107956040917039),(1566,12765583798203610259485),(1567,123315045737123898500644930),(1568,1058470171944280203),(1569,123617129618052973334986786),(1570,87421711753363),(1571,96217939001489),(1572,87421711687819),(1573,117581687070618017579352148),(1574,117570471193471488694116358),(1575,10551816850933027094545),(1577,12987084341976249245728),(1580,8412728714190879137937),(1581,96768768655375),(1582,117570471175457090184601610),(1584,76473450448211049077817520),(1585,9335079445721830146201),(1586,1026944424796725402),(1587,8412728728487013326993),(1589,792729753094447249),(1590,9335137971074227364009),(1591,9335137971073623384233),(1592,13872496542763753201720),(1594,1008893188419747873),(1598,6288294709540321106910483858055195),(1600,247607957310063223079140941863),(1601,1585333595798208585),(1602,1711436585662947419),(1603,125355601141907),(1604,11142662116940020236302),(1606,132506252443793),(1608,15100223569),(1609,1414189110826254383),(1611,1585388572453380128),(1612,1058470170803470504),(1613,516150),(1614,123708548259985),(1615,120407194837142),(1617,86865042857999),(1620,8855419025868774957083),(1622,123314123386407213708361757),(1624,1693423836756484184),(1626,38690090862199910749888537),(1627,981886976972283931),(1629,7017998479299053705291418459914246),(1630,995412625906122888),(1632,1558330689396105290),(1633,810742502202245148),(1637,16175136941),(1638,6862891410292029530143),(1639,108203104088588605979025455),(1641,113647882318670430227349560),(1642,16174424121),(1643,6125881982250684735367682497757198),(1644,837756396002205711),(1645,309514329630138465305269288977),(1646,981883686357368922),(1647,711654513232846881),(1648,837753100084912186),(1649,183632065593358),(1650,810742502202146832),(1651,54408008319310178454085665),(1652,199027308986435),(1653,106394770366050197517901856),(1654,12765561280205473407005),(1655,131956764057681),(1656,12987588817702684950560),(1657,13651725653608265285682),(1658,747788327320975547755443642406),(1659,76170370100764090078830625),(1661,9335137998012329345196),(1662,1139543212647989422),(1664,4612122911575868964893),(1665,1080950778497736734),(1666,1053941280126771306),(1667,128654136025194),(1668,86871284777103),(1669,102815008694411),(1670,8634062602235907547242),(1673,8043618171440365453455),(1674,5387070839946763657315),(1675,10603716663),(1676,67705712670180088998838368),(1677,8043618171438351753274),(1678,648584319253864473),(1679,172634801659954),(1682,9297870667660967288857),(1683,1080943082251624495),(1686,1008900885806555232),(1687,8412728721890614984857),(1688,8412728727937257513105),(1690,8892357587952868016281),(1691,9298240006267967332527),(1692,1504242962169978911),(1693,12765628834750780629021),(1696,1932103070188789786),(1698,8633913992243559088167),(1700,842260551895662620),(1701,842260551895662712),(1702,5866771760855215292536),(1703,9335137998015013798062),(1705,104580717184511244448808986),(1706,13355960682153648021546),(1707,911200040096166688525550100510),(1708,12349464721),(1709,139104328417409),(1711,1135006073687965825),(1715,6641602578040927420431),(1716,8892389113699881328817),(1717,131951865372700),(1718,131953878638650),(1719,4722803382615196033041),(1721,113644856791426966202286110),(1722,1080950779504091151),(1723,7748434236364347834515),(1724,1008905832937685025),(1725,1085497267669663952),(1726,1080966171660525626),(1727,87421443186823),(1728,8276094666767776804783863443767328),(1729,8892141386029535010846),(1730,878288799226003489),(1731,9335065932719830728737),(1732,1504261105521393678),(1733,121510666264719),(1734,1139534415615557660),(1735,9335065932722649645114),(1736,6862977012776253407290),(1737,129205704024239),(1739,15772237994),(1740,8412728721890346549405),(1741,8855148803294063091727),(1744,276877924064535709366595673838073737355698426647740450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a417e88b11911 0xbc16889e712b6 0x3fc4dc81b900f2 0x35b41c8829901ee) (w 0x80c0f785e10656 0xcdc6b582db13ae 0x33f214cc43100d2 0xa6417f42db8656)) (q (w 0x86c13b806905b6 0x136c0238b9680d3 0x356c10d847300d2 0x7cc1cf429989b6) (w 0x16544e78d5e85b7 0xb6c51c8d2f17de 0xe9e15e8b2c873f 0x4ec0a0802512cd))) (q (q (w 0x12242218d5f061a 0xe7c69a8a3906de 0x964d483a705b6 0x332c01283310955) (w 0x11cc4d4853d127a 0x1a414c83a70436 0x1a604780b2804b 0x353a14cc2691705)) (q (w 0x25a410d82770656 0x964f580250f4e 0x86e63084b312d1 0x12cc10d81ef131d) (w 0x153210dc331066a 0xa446c5839f93d6 0x86c1a48d5b043e 0x9401e85db11ce)))) (q (q (q (w 0x31b44bf421b8bc2 0xcac2f08025007a 0x86e1a4821b0bb6 0x76c1958c6f12d1) (w 0xf419a821b1276 0x106619885e1004a 0x24ec0ed832b18dd 0xf419883350436)) (q (w 0x2b5a218c5e1004a 0x2b8c4dc8099120a 0x8c418d866b0c0e 0xe4410f8bb90522) (w 0xbfc1a48a1f09f2 0x29a42188d6b1ada 0xcdc2398419165a 0x86c49d81db0656))) (q (q (w 0x1784012803d066a 0xaa46ad421b8662 0xf410d82ff8562 0xf210dc5e1004a) (w 0xbfe2f0802505fe 0x301c6ad43918692 0xcd42f08025007a 0x104c1c844198662)) (q (w 0xbfc20c821b0656 0x86e2f08025007a 0x8fe11f83af0a91 0xc2c2a080d1150d) (w 0xac43d38b2d05b6 0x9401e821b09b6 0x1a6c34b40d18bc2 0x86c26d82b105b6))))) (q (q (q (q (w 0x3442f08025007a 0x86c1398d5e81a3 0x273c6af8b4701a2 0xf410d84db0562) (w 0x9606885e1004a 0x2152068c1770c75 0x86e012888d0a32 0x174216dc0050991)) (q (w 0x173c4498381054e 0x1f3c43c8841032e 0x1c444ce85a710f6 0x13fc1d58543058a) (w 0x65e01287130d96 0xb5c0cb832b1135 0xbc44282db0cf2 0x65c1dd8854832f))) (q (q (w 0xb6c33c80df111a 0x176c2eb889a832f 0x2f842ab8a050926 0x96437f81970d0e) (w 0x9416d867913d6 0x5aa0cbcb4f006e 0x19041bb863915ea 0xeac58d82411712)) (q (w 0x90601287110d76 0xd220cbc1970645 0x93c157832717e6 0xb5e1278196854f) (w 0x27c684862b1585 0xb5c030884310f6 0x2746a542db849e 0x5ec153868685ff)))) (q (q (q (w 0x18416d80970cf2 0x2ac2153c2d705fe 0x86c30283f107f6 0xb5e012888d10aa) (w 0xa2416b80db0369 0xbfc01b80790462 0x26c04e8679054e 0xbfc0cb80990e72)) (q (w 0x70c596875c81b7 0x2aea0cbc7390f42 0x9643328a2f0dfe 0x941cb42a7804a) (w 0x2e84058882285af 0x2a741f640b18066 0xbfe012871485b7 0x293a185c02507a1))) (q (q (w 0x9416d4391804a 0xe5e371888885b7 0x2aa41e283c30e01 0x14c04585fd0d06) (w 0x1c5434683e707da 0x9f453943af804a 0x941a088a905a2 0xf460428a34878b)) (q (w 0x6e40a180f70789 0x1e3a20cc079036e 0x23443d04431811e 0x117601284f0887f) (w 0x1712239c02509d9 0x942e34489804a 0x12ae012858c892f 0x175a258c0250b11)))))) (q (q (q (q (q (w 0x942c544bb804a 0x136e01285d28993 0x13aa276c02509dd 0x942c744eb804a) (w 0x13c6012898289df 0x238a281c0251459 0x9403f4505804a 0x966012825880ff)) (q (w 0x1792299c0251189 0x94388453b804a 0x15260128a568a8f 0x11e22b5c0250e25) (w 0x944614479804a 0x15c601286de8adf 0x1e1a2b9c025155d 0x944644577804a))) (q (q (w 0x146601285188af3 0x264a2c3c0250fbd 0x945ba4589804a 0x163601287ee8b17) (w 0x24ca2c7c0250cc9 0x945b74591804a 0x9fe012827e8b27 0x25022d0c0251961)) (q (w 0x943e445c5804a 0x172e0128bd48b8f 0x2fda2e8c0250e05 0x9445645d3804a) (w 0x175e0128cd28bab 0x23622ecc02517fd 0x9447045db804a 0x177e0128bb68bbb)))) (q (q (q (w 0xd0a2f0c0251361 0x943264343804a 0x179e0128a2e8bcb 0x285a26fc02509bd) (w 0x9462945eb804a 0x17be0128a8e8bdb 0x62301c0251151 0x940a24019804a)) (q (w 0x18360128c2c828b 0x1812310c0251635 0x9414d4605804a 0x188e01289208537) (w 0x16a219dc0250675 0x9446345a9804a 0x4b6012812c8c4b 0x32d2313c0251ae5))) (q (q (w 0x940d9462b804a 0x18be0128d808367 0x1da31cc0250ecd 0x9455e4077804a) (w 0x191601286ae8c83 0x35ba1c0c0250701 0x9454d4649804a 0x196e0128c308c9b)) (q (w 0x9ea1cec0250739 0x94046427b804a 0x2260128088811b 0x5aa076c02501d9) (w 0x942e0416b804a 0x48601281208b83 0x932330c0251539 0x94135424d804a))))) (q (q (q (q (w 0x9ae5b98cd6804b 0x199617d89130a8d 0x1092333c6d50c89 0x145434d46358c6a) (w 0xcac4f58be11a6e 0x19c615886968cd3 0x247a339c32b0cd2 0x1a341628d890d92)) (q (w 0x19d417f850507f6 0x24fc18280150cf6 0xdc34480f707b6 0x6d403c809b01b6) (w 0x19a445281b7188e 0x350417f40db8ce6 0x248a300c601093a 0x35240a186010656))) (q (q (w 0x5d4334867b12a6 0x36e06d8171114a 0x19a60178d150c41 0x251c39d84d710cd) (w 0x26c1288a0e8ce7 0x176401742518006 0x1a4616885048d07 0x1a5e2b584ff12f9)) (q (w 0x1b2c3028c010a89 0x193c29d46058ad6 0x206c2c388188d5f 0x1e6c4ba87228d7b) (w 0x14a405646c78f32 0x206466787f28d93 0x25445c946cd9036 0x1b6e4608d188d9f)))) (q (q (q (w 0x1b7e40e85f11025 0x1fea371c5f11009 0x1e6a374c8050be2 0x4b2380c77b0382) (w 0x2e6c226412d85a2 0x257c37689368e07 0x10ec1a9893f0142 0xd40dc802d00c2)) (q (w 0x23043924707889a 0x326c49b827b0876 0x72c28147118ff6 0x1d1c38881690ed2) (w 0x326c23184670ff6 0x2022388c44f0926 0x12dc389c80b0da6 0x12de24987f70ffe))) (q (q (w 0x29e43928ae91005 0x1c2c34e81cd100a 0x1fec26682ff0a06 0x228422784930286) (w 0x12dc3fc87ff0fee 0x1b4c40544cd8ed2 0x326c26087128e2b 0x320c65d47198926)) (q (w 0x202417f869d121a 0x1fec266843b002e 0xdbc25b87f90e32 0x50c64d87a90ffa) (w 0x10f43ff87f70926 0x1c1c3888b9b0e0e 0x70428144b79736 0x1e2c0c187dd0ff6))))))) (q (q (q (q (q (q (w 0xd220c1c7691936 0x1d1c39282c10262 0x1c2c0e581cd100a 0x4c62278c9b0a06) (w 0x12dc09889f50ff5 0x1fdc45081830ed2 0x202c249844f0ffe 0x326c24988090da6)) (q (w 0x1e2c47f87468263 0x1fec28181c10396 0x4c4369880b13ea 0x124c3fb87ff1012) (w 0x4c63b48c9b089e 0x1c520c1c1cb0bd1 0x133624988090656 0x2012383c55709b5))) (q (q (w 0x202c5f588d3117a 0x1fdc3ff845f0656 0x202464d84cd089e 0x129c36944cd9002) (w 0x202464d87690e17 0xc2626687fb0612 0xc1c55041318262 0x28ac26d84890952)) (q (w 0x1fd43d48beb0da6 0x202464d8769089e 0x1fcc2bb86ff0dde 0xc1c279880a860f) (w 0x117c45e84f9100a 0x4c418484650082 0x11b2183c7f70ffe 0x1f04576446d86c6)))) (q (q (q (w 0x2bf42a182370b66 0x1ea440086110d2e 0x1b2c2a3899d0d76 0x1ff41ad86930ad6) (w 0x113c2bc853f0fea 0x18fc37144a986fe 0x1ffc2548803099b 0x1332254c44f0fee)) (q (w 0x133622787f70ffe 0x133440186110a85 0xdbc2108943074a 0xafc2ab846d0952) (w 0x126c25284a10ff2 0x140c365880b0926 0x1ffc404856b0306 0x1fcc64d844f0fee))) (q (q (w 0x1fec0e581190612 0x201208cc769060e 0xcd459d83f71606 0x11cc27581cd0e4a) (w 0x139c32c84aa8307 0x155c2bd8b3b0be2 0x1fe425c8805057e 0x202c09881830936)) (q (w 0x15dc35386d70e16 0x4643a384611012 0xc243f983070ff6 0x1da422787f70ffe) (w 0x96435341199936 0x70c08f81ac8263 0x20143928a230b0a 0xd245518abf0552))))) (q (q (q (q (w 0x1d1c1978b3309b6 0x1bfc303848908ca 0xbfc17e860f0dde 0x113c2d78a2b04b2) (w 0x202414f878b0232 0x47c19b880a823f 0xf5c078411f8232 0x13e422f818386de)) (q (w 0xa7e0b484b5143e 0xa74305839f1005 0x6e403c809d007a 0x287c1b783d50afa) (w 0x22f440289610e4a 0x1fcc0a184f908be 0x1fdc21d811502ce 0x47c08c8c9b0ffe))) (q (q (w 0x287c27c845f0306 0x46408f87f70ffe 0x1314389411f88ca 0x46464d811f0926) (w 0xafe1948118823f 0x46419b8ab51015 0x326c12c86ff1012 0xc265518348860f)) (q (w 0x14c42b282cb1b41 0x201455088d3029a 0x1ff419784db0612 0x86464d87f50f52) (w 0x128c24f848905fa 0xcdc4058beb1456 0x1fec08c844f060e 0x1bfc3778809023e)))) (q (q (q (w 0x326c2a3899d04b2 0x2cea10cc2bf0fe6 0xcdc3b442bf8666 0x1da40e587fa860f) (w 0x1fdc3ff84c71262 0x1ee4624893e8613 0x72c183439f9182 0x1141988b1487af)) (q (w 0x724392833500ea 0xf5c3fd84c50ed2 0x1d1c184836306ca 0x2afa022c7f70ffe) (w 0xcd459d83490662 0xcc419a8b148613 0x1c940e687fb008e 0xc1c02287f70612))) (q (q (w 0x2634514889c808b 0x1ffc3b481cb0ff6 0xc243a380450fee 0x2e5c3fd4309866e) (w 0x7240e6874706cb 0xc2439283370ed2 0x9645e74045808a 0x113c1f888051012)) (q (w 0x1ffc50c84f9117a 0xc261b48c9b0fee 0x326c404870b005d 0xf5e3fd80451016) (w 0x1da2184c7690612 0x1fdc3ff8c6707ae 0x1bfc55084ba87af 0x14cc12c85e10b72)))))) (q (q (q (q (q (w 0xbf44f287f9093a 0x1fd43d483490a82 0x109c022880b1936 0x113c6468805086a) (w 0x1ffc27b89611012 0x1d1c0e587fb0fee 0x193221ac76907ae 0x10d414a8abf05ba)) (q (w 0x109c40283f11012 0x1fec4b08c8d09f2 0x1ea41eb87470396 0x326c3fb87ff0fea) (w 0xf5e3b480451016 0x7343a386a10ff5 0x1ffc1eb87250392 0xc2618487690fee))) (q (q (w 0x1d1c3fd8c670e49 0x1e2c0de81c1037e 0x1da43fb87ff0612 0x202c64d819c8613) (w 0x20241848493008a 0xf5e23186ec8613 0x109e1b484430f5d 0x10d60488095127d)) (q (w 0x10ee1848b2f1665 0x291c1128b6b026d 0x71c1b24461965a 0xc2459984610f16) (w 0xc2415f843b0e4a 0xe6c15f814086cb 0x10ec184840f057f 0xf4c3ff87f71142)))) (q (q (q (w 0xafc206446186ca 0x10ec1848461160a 0xf4c3ff87f71142 0x130c69742bf86ca) (w 0x10360b288fe87a7 0xf4c3fd81c70f16 0x1fdc1848365057e 0x118621d87250ffe)) (q (w 0x2dac0da84b7005d 0x1fec0e3878b08c2 0x1ffc1b282bf07a6 0x10ec39283090fee) (w 0x2dac0da8193057f 0xd96184840d0612 0x1fec15f819b09ed 0xc241b2878b038e))) (q (q (w 0x1fec232843b0e4a 0x1c941b2878b038e 0x1fdc35642bf8876 0xf4e18483658ffe) (w 0x14cc57d86ff0975 0xdfc4df880504b2 0x124c58784c3087a 0x1fdc3ff87f50f52)) (q (w 0xc24022880b1936 0x1036404820f089e 0x2a1a21dc6ef0cc5 0x2ccc1a482fd081a) (w 0x10363ff87f70612 0x201412c844f0875 0x326c1a482fd081a 0x1b5c57d84c8881b))))) (q (q (q (q (w 0x236c294825907fe 0x2ccc107880111a6 0x326c3fa87a91012 0x1144058309089e) (w 0x10345518805052a 0x6721e9c3d30e4a 0x326c27b88090926 0xf4e1e980451016)) (q (w 0x1e2a1ffc6b909ed 0x73c0e28725073e 0x1d1c18483d30ff6 0xcbc18442bf857e) (w 0x5a456042bf857e 0xe7e4f587e88613 0x1b5c40286590b15 0x1bbc63882fd0a52))) (q (q (w 0xf4e4028c9b04b2 0x2fac1e983650e49 0x25c440588011012 0x1fdc3ff83ff023e) (w 0xf4e0178365823e 0x16321ffc5cf0b19 0x15aa206c81317a2 0x5242ec443b919e)) (q (w 0x118604085c4887b 0x2152236cc191091 0x32f2239c78102a2 0x12a6221813b1492) (w 0x2b9c2c383771391 0xd0427f82031646 0x1e5c0e08776896f 0xc3c00644c790b6)))) (q (q (q (w 0x70433b44c9861a 0x71c00a44cd924a 0x4b443744e7924a 0xcdc2634533807a) (w 0x15ee4598ba6898f 0x173e3a981bd0eed 0x6f43b78075162d 0x12f426085cf0082)) (q (w 0xcdc0d08a450de2 0x6e45f6892480eb 0x44c4d044bd96a6 0x182e44e898c8b9f) (w 0x5442ec460f8982 0x1ddc195863f975a 0x11419b81f503de 0x2da4421464d866a))) (q (q (w 0x3c004866f0406 0x1fc29d865f0026 0x61a03fc35d180a 0x3c03f8c4701b6) (w 0xcac6c7407f8026 0x12cc260807f05a2 0x1934307874b06ba 0x182a03fc045066e)) (q (w 0x12cc03f884b104a 0x7243a6407f8982 0x1412305c72b0ee2 0xcc1688c0f023a) (w 0x1ce419587270c1f 0xa5c39a87311412 0x1140e4872f0e52 0xc14307876a8c9b)))))))) (q (q (q (q (q (q (q (w 0x1df43bc87810656 0x1dbc3bb8045052e 0x10403f864d066e 0x29142048b1680ff) (w 0x1fc537878f0f2e 0x1fe19b80750982 0x163a204ccdf0f25 0x6d4307c2d10286)) (q (w 0x1a24089876b0c9b 0x1c3c05b46638396 0x1741988ce70576 0x198c33b8091036e) (w 0x72c19a80451182 0x1d419b807f0812 0x198e1988c12816f 0x23044fe895f1249))) (q (q (w 0x1a864f58b288cef 0x26401982550c8a 0x6e43448143177e 0xcd42e78925036a) (w 0x95633b88491182 0x1143f083c50739 0x2894019882710b2 0x50c0338bbf01ee)) (q (w 0x95404881b70372 0x102424980b71182 0x64403a833700fe 0x1dca03ac33700fe) (w 0x305c396874f0392 0x1d619b807f00ea 0x1734187830d1295 0x304c0ca844080ff)))) (q (q (q (w 0x1fc1a483350662 0x1fe03a810f036a 0x24667281cd1985 0x113c30e813109d5) (w 0x89415e8c0512da 0xcd419880911166 0x1fc03a84930692 0xcd404840b798ea)) (q (w 0x1fc05b830f061a 0x1d203fc07518ea 0x23b443740b783a2 0xb0c16684191a9e) (w 0x2dc0fb8be3175a 0xcc419a853b0c9e 0x9dc14a807500fe 0x4ca05bc0450682))) (q (q (w 0x6d427d8703071e 0x179c20a810f08ca 0x330c5d68b9502a2 0x1c5c4598b9f19ba) (w 0xcc419a8493016e 0x2de03a807f0966 0x2cb466e863f1985 0x1141988335016e)) (q (w 0xcac03a807f0966 0x2dc6c3807e816f 0x2eb40a585d880ff 0x7d40f9884b0656) (w 0x114259804717b2 0x11603a8c9d1b1a 0x2cbc19a833103ed 0x1d464e8a6f008a))))) (q (q (q (q (w 0xfe42bc404580fe 0x2de17382d8808f 0x151a098c2bf0dd1 0xb440cf414b933a) (w 0xfe01f8136832b 0x249a0cfcc050079 0x2e520b9c17302ee 0x7cc0f781f5006e)) (q (w 0x956195881683a3 0x21ea15ec4b31275 0x7cc0f787d5033a 0x234a0cec49303ea) (w 0x7d45ef8c2714e2 0x67443d81f303de 0xb3606d803c8587 0x9343688d67102e))) (q (q (w 0x2941d2823107d6 0xdac2888c990a9e 0x309c3ff802f0a2a 0x193c0fa81ef03e6) (w 0xb662b5890f0a76 0x362425b82cd1acd 0xb445b188171096 0x169c20a80cf0592)) (q (w 0xb6443784ff0b12 0x1aec4ce899b121e 0x2f7c2a385490ad6 0xa5401787ff184e) (w 0x165c29a840b07e2 0x7d40ce82c310e6 0x141c1b581f303de 0x21ec41585150a26)))) (q (q (q (w 0x54412a40cf83a2 0x36342a4869914f2 0x212c49d849306ce 0x21bc06782bd03a2) (w 0x14541b58511014a 0x612067c0cf057a 0x2445d289fd1752 0x7bc0fa8ce7098e)) (q (w 0xcdc265885b03e6 0xdac1b6893b019e 0xfc45788cf08123 0x216c2bb858d0d4e) (w 0x24449d8493019e 0x1a5a048c32b102e 0x33bc42d41858ab2 0x6761f88af1019e))) (q (q (w 0x8c41268329102d 0x2bf427f886f0a9e 0x1ddc22b835b0d26 0x124c24f84a3133a) (w 0x2c942a38d010af2 0x1454283851117be 0x212c3ff887b1056 0x1f54067885b0fa2)) (q (w 0x7cc0ce8c270122 0x67601781f503de 0x205c0a180a50a65 0x28f447f8adf173e) (w 0x1d4c28a836b0a22 0x1ffc2a388af0cda 0x2f7c067885b10f6 0x7cc0fa8091005e)))))) (q (q (q (q (q (w 0x98c0be425583de 0x212c12680250912 0x124c24f84a309ca 0x2ad464284db102e) (w 0x1f5441587bb0652 0x22bc2a48945184e 0x216c43d87ff0a8e 0x2440178bdf019e)) (q (w 0x6740f781f303ea 0x95403087bc804b 0x1e5c3dc88fd11fe 0xdb41b58367004a) (w 0x22bc3368753105e 0x216c43d87ff0a8e 0x7d40488bdf019e 0x1dda012c1ef03e6))) (q (q (w 0x21ec01780250e16 0x2443ea80cf10b6 0x7440fa81f303de 0x24614e8460804b) (w 0x24d2067c2fd0329 0x1cca0bec17f096a 0x5fe3928731199e 0x1e743c484010f25)) (q (w 0x2d6a0cac79b0e3a 0x194a059c6d90166 0x7143a4419d89ce 0xb4434541d18f1a) (w 0x19bc49384ff0a8e 0x80c2c341ef8cf6 0x7ce49f866f0cf6 0x20643988cdb110d)))) (q (q (q (w 0x7d63cc885d109a 0x1fe43f984d91015 0x9363c582bf0ff6 0x284a12aca130281) (w 0x4be0018117025e 0x4bc15ec0251601 0x50419984c8825f 0x111c0018117025e)) (q (w 0x1abc2f7412f804a 0xdc416d42c3807a 0x4d2113c2270746 0x6540bf8a7b04f2) (w 0x5b4017826b0bde 0x193c2a386bb16e6 0x33d20bfcb930a76 0x7d42e282030166))) (q (q (w 0x181c327817f049a 0x8bc29382ff0a76 0xc07b820d044e 0xf45b982bd066e) (w 0x187420883291726 0x95c03640b389ee 0x33d2036c16d076a 0x2d6c303864f00d2)) (q (w 0x80c17f853b0db2 0x1b412681f50b8a 0x13dc30e80b306de 0x3dc01e80a316e6) (w 0x2e4c1998337001e 0x111c45980250652 0x45c07781290256 0x6640cd82bd0006))))) (q (q (q (q (w 0x4ac15e8a55025e 0x1a60018117025e 0xaf40c984c904a9 0x1ab2036c0250666) (w 0x1b403440a3804a 0x1a60018117088e 0x45c03483a70579 0xccc0ed40698006)) (q (w 0xf445a4406d804a 0xdba059c27f0a76 0x942be40ef804a 0x4a60128930822f) (w 0x2272095c0251401 0x944f4412f804a 0x46012801082db 0x1a006c0250019))) (q (q (w 0x945494007804a 0x6560128a8682ff 0x22820ccc0251179 0x9456b41f5804a) (w 0x89e0128764841b 0x2e3a117c0251685 0x94354424d804a 0x95e01286e084ab)) (q (w 0x1f5a0edc02503b5 0x94631426b804a 0xb360128c6684f3 0x2fe216cc02518b1) (w 0x9427942db804a 0xd6e01289f485cf 0x2e621b3c0251385 0x94587436b804a)))) (q (q (q (w 0xdbe01286f886db 0x26321b8c0250d1d 0x944e8439d804a 0xed60128b048747) (w 0x2c5a1e2c02516bd 0x9463243d1804a 0x1066012869a8823 0x2f32223c02517b1)) (q (w 0x945604461804a 0x12de0128976893f 0x2dda235c02508d5 0x9456c44c7804a) (w 0x99e01282668997 0x321a26cc025154d 0x946cc44e7804a 0x1ee012807a89d7))) (q (q (w 0x23e2055c0250155 0x9469a44f3804a 0xa5e01282968a0f 0xa82288c0251a61) (w 0x9469742a1804a 0x60e01281828a27 0x109a14fc025053d 0x941844427804a)) (q (w 0x132601284c88613 0x662012c025166d 0xd7c1b4836306da 0x273c59681fc8333) (w 0x8ec5b6827e86d3 0x9fe14a82b1007a 0xda6019885f06d2 0x204c019827f10bd))))))) (q (q (q (q (q (q (w 0x1456168859084ff 0xba299c14300ed 0xf442f85358a2a 0x76a2bec7fb0066) (w 0x179e4e783490826 0x104c4e783690621 0xd2413f88130afa 0x77c601427f84fe)) (q (w 0x2645bd892506d3 0x1a3403c809b013a 0x204c019885f05fe 0xa3c506825a8afb) (w 0x2bac433404b8096 0xa943968c130662 0x12c14a82a9055e 0x204c13f803310c2))) (q (q (w 0x199c424404b90be 0xdc195816702f2 0x15f4430425b8286 0x96c13f804b0afb) (w 0x96e13f857c8097 0x2184346836916f5 0xdc195867105fe 0x27404c892504b6)) (q (w 0x6dc42f80790136 0xaa4331404b8096 0x170204dc3350692 0x96e17e8349052a) (w 0xccc1a482a91a59 0x15f621e881286d3 0x10ce14a843310b9 0x1fc44e7886510c2)))) (q (q (q (w 0x345c12c86d70662 0x17060fe804b0ff6 0x345c27883290de1 0x1e4c3a780ff18b6) (w 0xc3c111804b0ff6 0x170420985c1043e 0x219421983488447 0x26c12c86d70fe2)) (q (w 0x1fec0258d170446 0xcac338404b90c2 0x88c20981fc8447 0x12c15889cf0692) (w 0xccc197857a8097 0xd442d7858883fb 0x1f9c1474433869e 0xbfc310868d0462))) (q (q (w 0x15ee1a8834d0696 0xac4459832f00d9 0xd3c1a889fa80db 0x19841f3414b8296) (w 0x52e0a5802e869f 0x93c5f08039133d 0x17064f5814b101a 0xfc41a6834b069d)) (q (w 0x10ec292434f8b82 0xd3c3ed85c18406 0xd3e41883510696 0xd0440684190fb5) (w 0x88c1a7c34f0066 0x2034019857a8c7f 0xd3c41a82b10c7e 0x1f6c1a085c0869f))))) (q (q (q (q (w 0xd441a58831069e 0x20c453b8840869f 0x10ee21d83510696 0xcac4228433005d) (w 0x10ce3ed83411082 0x20343ed83410295 0xcc21d414b8866 0xd06406834f1072)) (q (w 0x1e42c288dd19d1 0x14941f783e703f2 0x1aec48786cb0a3e 0xd341a585470ad6) (w 0x20e4418814b06a2 0xd0401b8341069e 0xd0603c85f48297 0x6aa0a5c14b0fe9))) (q (q (w 0x39a0acc08702b2 0x16aa073c14b01f2 0x248a07cc51f1332 0xdc21a5c1150226) (w 0x93c0268a0d1626 0x1ee44608d4c809b 0xd3e22d8502869b 0x9221a8c03308b1)) (q (w 0x28a409741eb83d6 0x219c051873a8493 0x1e8c69281c50386 0x15462e4433908e) (w 0x122221dc14b05ae 0x1166296851f0706 0xc2615883090a81 0x301401b82b117b5)))) (q (q (q (w 0x15ee17384f68a4b 0x2e522c2c4b3096d 0xcd41a483310552 0xdc3678c050b83) (w 0x18fe5d18b928beb 0xa54157858b0e4d 0xd242928033103a 0xc1424b86f70dba)) (q (w 0x207441085af0a52 0x20643a487f30a4a 0x17d441186cf0066 0x301401b863f0066) (w 0xcc2e080b08067 0xbc01b8a890d9e 0xde2b682ee8067 0xbfa058c54b1415))) (q (q (w 0xcc29d42ef8066 0x96601982588a4b 0x87229dc0330af1 0x181c1fa815918ba) (w 0x52c17f85790a06 0xe0c0b5454b8066 0x52c01984e3043a 0xde01b82668adb)) (q (w 0x4ea133c2310add 0x3ac23289030452 0x35d44c881ba8adf 0x183c40e41bb80f2) (w 0x5ee017880502f6 0x34022bcc0330a09 0x6ec2f2458b8066 0x34dc359803d0462)))))) (q (q (q (q (q (w 0x22044f583270656 0x2c1dd8805000a 0xcc05b817b01be 0xc8c11885ea816f) (w 0x253c07a40df82f6 0x38417684430336 0x5ec06f811313ca 0x37c590803c81bf)) (q (w 0x108c019817b0016 0x13fc44440df816e 0x29646ac803c81c3 0xbf40518861038a) (w 0x2bc282877d0e6a 0x1e743ac80ff15c6 0x201416882ff0c0e 0x2dfc2c740af8066))) (q (q (w 0xb440578d7701d6 0x20740bd8013100a 0x108c05b802f01be 0x2840db40af92be) (w 0x20740a18682816f 0x20144a680051322 0x1df40a8868281bf 0x201405788510f72)) (q (w 0x3d4344881c81eb 0x5ee00982d881eb 0x1241b1839b07a1 0x119408589030ade) (w 0x126009800502f6 0x70c40283bd0721 0x1e7402487590e6a 0x4c051803301ea)))) (q (q (q (w 0x12465485708093 0xcc05780f50f3a 0x1e746ba829a82f7 0x224c390881c8337) (w 0x66c01e82af09b2 0x6fc39a8447112a 0x2144009817b0c26 0x1e740248ca90efa)) (q (w 0xf601980af01ea 0x2c16683cd073d 0x18044448013088e 0x21440098447112a) (w 0x2bc0248ca90efa 0x3d43ce803d077a 0x6fc041860c807b 0x1df4428803d0e6a))) (q (q (w 0x3d43ce80af0092 0x126402803d8066 0x2be1e884c109f1 0x15c2024c0491121) (w 0xcc141417b8066 0x6ee01982808337 0x6a2140c0330509 0xcc0d641a98066)) (q (w 0x6ae01981aa835b 0xbe2141c03305ed 0xcc17a42858066 0xbde01982fa85eb) (w 0x272217cc03309e1 0xcc28142fb8296 0xd8e0198a2a85ff 0x151a1c8c0330d61))))) (q (q (q (q (w 0xcc2a4439f8066 0x1306019856a879b 0x17ea23cc03308f1 0x52c2fe44f18296) (w 0x14160a586808a07 0x25222a3c14b0c85 0x52c33e45498296 0x15be0a585f28ad7)) (q (w 0x2a5a2b8c14b0bed 0x52c56745c18066 0x17d60a58b0c8be7 0x2e222fbc14b1615) (w 0xcc28c45fb8296 0x17f601987048a33 0x16222c3c0330b0d 0xcc2c645898066))) (q (q (w 0x1be0a5806e8b1b 0x1aaa2b3c14b0acd 0xcc369463f8296 0x19860a58c3e8c87) (w 0x2c1a331c03315d5 0xcc59246678066 0x19f601987cc8ce3 0x31721b9c14b06e5)) (q (w 0x52c0eb46818296 0x1a2e0a58c4c83af 0x2de2347c14b1901 0xcc26a46938066) (w 0x1a660a58cac89ab 0x582000c14b0001 0xcc2e541618066 0x1a6e0198cf48b97)))) (q (q (q (w 0x303a196c0330659 0xcc03546a98066 0x176e01985da80d7 0x178230bc14b0c2d) (w 0xcc2f445e18066 0x17c601985f08bd3 0x137a355c03311b5 0xcc45c44df8066)) (q (w 0x1abe0198c4e8d5b 0x335a229c14b08a5 0x52c00c46b18066 0x3960a580e48033) (w 0x2972306c0330c19 0xcc31046b98066 0xcee019833a8c43 0xcfa2d4c0330b51))) (q (q (w 0xcc314433f8066 0x189601986248c53 0x6ca315c0330c55 0x52c31741b38066) (w 0x1b3e0198ada8c5f 0x2cf2368c0331145 0x52c32046d38066 0x191601986448c83)) (q (w 0xe06019814b0701 0x2a0a324c0330c91 0xcc18546dd8066 0x1b8601987888617) (w 0xb7a371c0330ed9 0xcc13d42df8066 0x236019808c84f7 0x2a2044c0330111))))))))) (q (q (q (q (q (q (q (q (w 0xcc16b40a98066 0xa9e01982a685af 0x3b2090c0330241 0x902076c14b0066) (w 0x872120c14b0066 0x52c06b421d8296 0x86e019821a81af 0x52e0a58033075d)) (q (w 0x5320b5c03302d5 0xcc0f9414d8066 0xebe019866883e7 0x11a059c0330165) (w 0xcc38540478066 0xb0e01982c28cd3 0x7ba0c2c0330309 0xcc34841ef8066))) (q (q (w 0x1b7e01986de8d23 0x2b32374c0330fa1 0xcc34b46f78066 0x181601986048d2f) (w 0x1af237cc03313a5 0xcc33246bd8066 0x4c601981308ccb 0xffa206c0330819)) (q (w 0xcc0ac43ff8066 0xd3e019834e82b3 0xa12019c0330875 0x1bc221dc5250cbe) (w 0x6845fe46f18342 0xa8616782a08e0b 0x1022034c00b00d1 0xb3c13c44098de2)))) (q (q (q (w 0x1bc601289ba84f3 0xd12385cc1b1639 0x193c29243458aea 0x1d842c587a28aeb) (w 0x4b439347118f26 0x6ac36e8a230e66 0x1b760cf82ef0c0e 0x17ea389c5c7033d)) (q (w 0x2c8c2a1871584c6 0x233c26047178756 0x50c16b4719815a 0x1cc6137828c8e5f) (w 0xc4239bc8f70975 0xd244e7859d0456 0x1d162b785f88e7b 0x309239ec2b10e79))) (q (q (w 0x50c301474b8666 0x976565825c8ea3 0x255a046c3f70119 0xf9431047538642) (w 0x19ec0f984ff0bca 0x67c337893f0462 0x1bfc24c84ba83e7 0x1344646475984b2)) (q (w 0x2c441af8361163e 0x24923adc35506ae 0x2c4448f875b0eb2 0x179403c843110d6) (w 0x67c1ab88f31246 0xd540f0854d0aae 0x1d641958a628eb3 0x7cc1aa835f03c2))))) (q (q (q (q (w 0x9743378231127e 0xbc0f081dd06aa 0x9760a185d083e7 0xabc6ac85690521) (w 0x5f60be89568ad3 0x249c118825d12ad 0x1d660a181aa84bb 0x7743a9825d03b9)) (q (w 0xeac11883ae84bb 0x7cc0ee8d930cf6 0xc5a1d7c25d123e 0xbc3a9c23105a2) (w 0x24fc49385250c12 0x5841c043af875e 0x19ac4f341618e32 0xfac1e0858c8cd7))) (q (q (w 0xf06177868d07e6 0x1d6e045837707dd 0x1d96520887d07d9 0x741c1856f0439) (w 0x55423a83e707d6 0x15c4083415582b2 0x876666878c820f 0xf9e3ae81c50f41)) (q (w 0x337c0e283631215 0x10fc01782bf060a 0x15020e2c1c507ce 0x126448f43e78582) (w 0x2b9462488c11246 0x116c31544758f72 0x18aa3b3c73917ae 0x248c22d876d8b5e)))) (q (q (q (w 0x1d9c4608c49069a 0x73c15f87b9066e 0x19320e7c02f038a 0x1dac5f8834d81ee) (w 0x14943c1865f0656 0x2f1c3c0830506c6 0x72c0e2802f039e 0x46c17b41c5857e)) (q (w 0x67a08dc2d116c2 0x80c08d41cb9ab2 0x126446541cf8cbe 0x1d243af815b05a2) (w 0x1d740178329066e 0x1d3415f8cdf0e7e 0x126627081c504e2 0x6462708191182d))) (q (q (w 0xcdc3af8cf70c85 0x88427082710eba 0xbc24c81c50322 0x716020874e8323) (w 0x2182110c7b90db5 0x204c42f827f0dea 0x197c08d802e84e3 0x2740cf8b6d0a4a)) (q (w 0x5944098925097a 0x1ee40e282bf02ce 0x9c208dc1910442 0x219c110872d1b2e) (w 0x6dc0328063066e 0x6d42e78631033e 0x46e19481910236 0x1a245df89ff1249)))))) (q (q (q (q (q (w 0x1a0a110c8c10626 0x19dc110881308da 0x46c3b981c90e5a 0x46e0c881c5057e) (w 0x8861ce835b0491 0x169c2b7850f0bf1 0x75416882330472 0x20843b6882284e3)) (q (w 0x8e4475827086b7 0x8040fd835b0466 0x193c4ce81bb0336 0xe7c16e802f089e) (w 0x2d400884fb0a4a 0x150414a82bb056a 0x1e400980c10442 0x149205ac3c7030e))) (q (q (w 0x5cc017866f039e 0x24a2060c2bf12be 0x50c06080b50d06 0x46c0c881c5057e) (w 0xc1433c40b59182 0x30601782d10af2 0x6d407b8113124e 0x6440e282bf016a)) (q (w 0x255c2f140b59182 0x73e0bc8a15036a 0x9dc0f986890ac1 0x19e2138c8c10d12) (w 0x248c017849d0c86 0x7cc0e7891f0656 0x9c46a4868904ee 0x206a05ac0b51182)))) (q (q (q (w 0x208c37f86fb1b2e 0xbc2ec8259103a 0x101409784f70926 0x17434f80b90816) (w 0x8840a1817500ce 0x2bcc62489fd13fe 0x46c15f80b5001e 0x1c9c0e4876a80bb)) (q (w 0x50c0b2868300cf 0x1740c881c5057e 0xb445048578816b 0x6240e48067005e) (w 0x1740c881c5057e 0x2e605a81b501ee 0x1e020c4c691005d 0x19c1688579060a))) (q (q (w 0xdac07841f3857e 0x80c69340f188be 0x5b46cb82c30d62 0x3c427b84fb097e) (w 0xbc0f985250c9e 0x6440e282bf0172 0x3dc007805d04ee 0x18c03c811b036a)) (q (w 0x2d40db806500b6 0x1cd40e4877c80b7 0x196371802e80c7 0x21414e85c50ef1) (w 0x5fc2d6862a810b 0xafc042871a816b 0x190c39c408580ba 0x1fc078c73b0173))))) (q (q (q (q (w 0x1fe27b8493005e 0x5fe2a081f11255 0x5fc05783d50169 0x113c231812f0e72) (w 0x160c04281c900fe 0x17408d8277057e 0x1ed203fc191038a 0x118c09781f507b2)) (q (w 0x28406186fc810b 0x21450c84f3078e 0x71403f8063032a 0x17413b811b0322) (w 0x7243b7407f80b6 0x71403f80858e52 0x1a4203fc05d0322 0x210c07b80b5860a))) (q (q (w 0x5fe40789ab005e 0xbc19b8363108d 0x5fc2278ac7060a 0x6440e282bf06be) (w 0x16dc30b417f8236 0x208c0f8c81d0b72 0x1e40cd81d30c82 0x2b4c14a81e516a6)) (q (w 0x96436b82770692 0x75a0f9c5250c9e 0xc642e882330472 0x7c20ebc5250c12) (w 0x75c41187ad16b6 0xc4410781e5002e 0x1b5c2d0862b03e6 0x75a0f8c2590dde)))) (q (q (q (w 0x21e448b8017041e 0xccc0f886791042 0x60c0a18337065e 0xdac275819907e2) (w 0x113c22f8463025e 0x190c51841838f72 0x10941c7844d0696 0x12fc1b6802f096a)) (q (w 0x13dc27d89710926 0x1fc3dc817f0306 0x6440e282bf00b6 0x1e0a02dc05d0236) (w 0x1b8a03fc73b0392 0xbc0c1c643093a 0xcac03f80630c16 0x71402e805b0652))) (q (q (w 0xebc0e741d78322 0x6dc5ee81790dfa 0x1fa0e7c68902f2 0xbc24983290c86) (w 0x7c60078297032a 0xd8a05bc6fd016d 0x6c4016844d089e 0x35220d8c2770142)) (q (w 0x6e408a80150392 0x59c5cd807f0362 0xc143448277016e 0xa5c0ca802f057e) (w 0x7c405b8167010a 0x9dc0c881c503ae 0x46c02d81cf00ba 0x1e040e48738816f))))))) (q (q (q (q (q (q (w 0x1740c881c50363 0x16e02d8329016e 0x26ac01780f70d21 0x2160bf808480bb) (w 0x241d782af18d5 0x21405bc00f0026 0x67c06d8191038a 0xa54331408580b6)) (q (w 0xc443ea8b570692 0x79400a8551066e 0x19d40f083af03d2 0x6641ea83cb114a) (w 0x1ee4231812f09d6 0x19ea0bfc3330c62 0x19e449186ff0572 0x229433a82590fd2))) (q (q (w 0x12d41dc816d13d6 0x25c4249802f097e 0x5fc27b8a1909f6 0x6c20bfc7b90c62) (w 0xbc03a807f0c86 0x16c0cf808502fe 0x13dc2498191038a 0x1c8437140758236)) (q (w 0x18c017860b0333 0x13e439e807f004a 0x6c406d8067015e 0x6440e282bf02fe) (w 0x16c0cf808500ea 0x2cac03a40258236 0x113c46b862a80cf 0x1ccc0e4877a839f)))) (q (q (q (w 0xa54144867d0aa6 0x19c0e7807f0a82 0x7d408b83d500c6 0x6c401283f10806) (w 0x5fc03a845f025e 0x46c0c881c5057e 0x21402d819f01b6 0x8842e189ae804b)) (q (w 0x356415780990146 0x67c06d8085004a 0x1502012c11b00b6 0x184a02dc0a3055e) (w 0x8ac10f87a500ca 0x239419381bd1986 0x6440e2843300b6 0x356417482af004a))) (q (q (w 0xc42031c2210146 0x3c00983af1772 0x356417480630012 0x1e3c0e1872880c7) (w 0x56c208872a80cb 0x8c403c891d0286 0xca4393828d0522 0x1d2c1548349043e)) (q (w 0x71415f81c301fe 0x940318a450322 0xd8c08e869080cf 0xd240cb82fd005e) (w 0x242c3f5878d0552 0x18c52280670652 0x940c881c5057e 0x1a4417e836880c7))))) (q (q (q (q (w 0x3fc1948813005e 0xafc03184090f26 0x18e0128191038a 0xbf419481891025) (w 0xd240e2879301fe 0x19e0128191057e 0x2d203acb6d0cc9 0x210c407802f01fe)) (q (w 0x19c05183290f1e 0x940c881c5057e 0x28c19781f680cf 0x19c15d82b51a5a) (w 0x80c21d40678322 0xafc0de80ff0ef2 0x67c0338191038a 0x29bc514407f80c6))) (q (q (w 0x2163c78463025e 0x21427b86ed14dd 0x19c204807f010b 0x92427b407f804a) (w 0x1e04182807e816b 0x102404281bd057e 0x940c881c500ce 0x1ac43218c2880cf)) (q (w 0x193c32580a50652 0xf4448884330a4a 0xdac26284b513d6 0x124c017836d0986) (w 0x6440e2806516e6 0x67c03384fd148a 0x1e8203fc02500c6 0x15c433f41179a3a)))) (q (q (q (w 0x14c4100837900ae 0x32c1f683eb0d52 0x1c7c39a8283050a 0x17840e180ff0536) (w 0x197c177868d060a 0x1aa43cc40cb8a4a 0xc145b980cb0f3a 0x65422783f1022e)) (q (w 0x19403f84f709f2 0x18c0cf806709fa 0xafc0c881c5004a 0xebc368866e804b) (w 0x4440348285013e 0xbf432f844d01ee 0x240c4b685250c6a 0xed41b6838f0736))) (q (q (w 0x119427b84b509f6 0x2fbc19981f680c7 0x18e2328063065e 0x1963c186e30ef9) (w 0x1e8a033c1bf01e1 0x19403387a10c86 0x119427b80450926 0x19e15f802500c6)) (q (w 0x1fe00184c912cd 0x32e1a9812b1379 0x32c26381110279 0x2fbc29e8ccb00fe) (w 0x10dc4d48a6f1432 0x3614033816d0886 0x13dc27d82bf00c6 0x19e017802508ca)))))) (q (q (q (q (q (w 0x149430486430d49 0x1fe177869d0f66 0x3564157825f135d 0xf1203fc07f033e) (w 0x192c052807f064e 0x286428889eb165e 0x13ec20584f70926 0x20da03fc465005e)) (q (w 0xebc2d7806b1b2e 0xd5442188471076 0x1fc004800f0026 0x102c27b8493008a) (w 0x1194033802f09f6 0xccc60e4045804a 0x19c02282d9065e 0x1a0414d4045804a))) (q (q (w 0x1ae597802480cf 0x29619783330fa9 0x30cc13786b916ad 0x1a42065c2db0582) (w 0x67c101895b0346 0x32c1a481db05fa 0x2945d68bdf05a2 0xccc15f8329066e)) (q (w 0xccc5978c27174e 0x94017832f13d6 0x2e9c0e08c12814b 0x19a401740cb9986) (w 0x1e8419a8b8501e3 0x1e4c012830f0196 0x45e0528761008a 0x29545d3411b919a)))) (q (q (q (w 0x32a08bc1170236 0x1ae02280a500d6 0xbda065c70110bd 0x68c32f828d03f2) (w 0x16442c78525033e 0x46e15f821d05a2 0x46c08ec57d0ee5 0x2622065c2bf0196)) (q (w 0xbbc0d2868d19c6 0xfc408e821d0bb2 0xafc08b80cb0b36 0x9cc1348327056a) (w 0x32e03580a5008a 0x45c05281c100c9 0x474065806b066a 0x11415f806b064e))) (q (q (w 0x1ae0178117014a 0x94035830d1605 0x1e740e0877c8197 0x46e4e7806a822f) (w 0xba08bc11710c1 0x1ac1988b8505be 0x70402280cb022e 0x30bc0cd40cb814a)) (q (w 0x52429286410c9e 0x32c42c87731026 0x1140528295057e 0x32e08d82af033e) (w 0x1143c980f10f41 0x3c407e8b8481e3 0x1ac18680cb0ec2 0xc9402280a5004a))))) (q (q (q (q (w 0x1a2c033406b80d6 0x8cc0fd82010bf2 0x193c0dd819b0472 0x1ac6bc40678a4a) (w 0xfc00340a5808a 0x67201fc111098e 0x31d4012810b00d2 0x1faa034c04500d6)) (q (w 0x31d4199830f0b92 0x139c1878a128197 0x94022806b18ea 0xaf42648a1281e3) (w 0xccc01f80f1033a 0x294022806b18ea 0x32c09b40f1804a 0xccc01f806901e2))) (q (q (w 0x1140358c75004a 0x340ce403f814a 0x71c3d1400d800e 0x1a2078c8670e76) (w 0xaf2034c0250222 0x3ac0ce8349044a 0x1140358c75007e 0x1a60128069027e)) (q (w 0x2454006ca1d0019 0xfc07580a500d2 0x1140358c75004a 0x3f62dc82e480d3) (w 0x19c1cf8301058e 0x1edc42c87931026 0x29400640818102 0x9463a803f01d6)))) (q (q (q (w 0x1cb2006c04500d6 0x3f2040c7930102 0x1c9c033868f0602 0x7540cd839f0e3a) (w 0x19e292864f0376 0x171403381c70f31 0x1bbc2d0808116e6 0x113c121829504b2)) (q (w 0x38c03482bf0692 0x1ac63a8329007e 0x34459819f008a 0x294065400d804a) (w 0x94006804500d6 0x3c419b8c74801b 0x36022806b001a 0x44596830f0881))) (q (q (w 0xcdc038403f81a6 0x18405084c7000e 0xcc419a88ff11fa 0x2692022c025001a) (w 0xcdc0c38c150b0a 0x22cc5cf803f03ee 0x43c02280db066a 0xcc447f88fd00c2)) (q (w 0x249a022c025001a 0xcac19a803f0d06 0xafc19880451182 0x50c47e8061021e) (w 0x116012800d11fe 0x191a033c9ad0d35 0x35fc57b40698326 0xbb409d813708ce)))))))) (q (q (q (q (q (q (q (w 0x3408788fd139e 0x1ae012830d03da 0x36c45980691259 0x19bc2e2819f0396) (w 0xd2414a826d007e 0x23f40308079021e 0x13dc492406991fe 0xd8c24984e5089e)) (q (w 0x248c33c82fd0c86 0x346c15c881a80e3 0x176437f88211046 0x153c0cf80df0686) (w 0x9cc134828d12fe 0x257c6228011068e 0x27ac10580710d12 0x23fc0a188fd00c2))) (q (q (w 0xbc0358069061e 0x9415f800d008a 0x25fc2ec85d680d3 0x1bbc17e834704e6) (w 0x1c60a185af04b2 0x50c03885d91041 0x119423d4071925a 0xe944f58aca8103)) (q (w 0x327c51e867307d6 0x73417787830d1a 0x1e439d886707f2 0x274460804500c2) (w 0x23f403480230102 0x3447f810f00d6 0xccc2634081804a 0x2ca42f782950692)))) (q (q (q (w 0x18403c8a3d0e86 0x23f404e819f11fe 0xc9c263406193d6 0x23fc03080c308ee) (w 0x23f40118005021e 0xc3c03884c680c3 0x23fc0bc8169125a 0x1c42ba806080e3)) (q (w 0xbc03580690102 0xafc012800d008a 0x9614a85ee801b 0x13da022c65b0f39) (w 0xf433a4061853e 0x1ae145819e80d3 0x1c0a038c5ff0ad5 0x30449f408186a6))) (q (q (w 0x1ee41ed80f7124e 0x24fa04ecc491182 0x23043dc8c490d06 0x249c04e81b50286) (w 0xca446087b91892 0x6d40848708813b 0x5940b1867a8143 0x2d5a050cba90142)) (q (w 0xcc419a84c914aa 0x126c006858c814b 0x342c33d40c1909e 0x12ea061cba9129e) (w 0x223c1fb87370ace 0x206c0a8849b014a 0x296686884f0186 0x6d406980430265))))) (q (q (q (q (w 0x10a4052867b0212 0x246c4b785cb082a 0xbbc1e686ff0d3a 0x34060838704b2) (w 0x206c0a8844f1752 0x1dec686884f0186 0x1dec24d82ff0142 0x34686884f0142)) (q (w 0xcc419a8b568087 0x3402340a1874e 0x162a023c0430e66 0x9cc3bd859b07e2) (w 0x344e78b571a0e 0x296050888f074e 0x155c086822d0b2d 0x12ec09d814107e2))) (q (q (w 0x1dec176858b094e 0xadc5ab830d065e 0xe9c021800d014a 0x96437f80a1111e) (w 0x159462184968143 0x141425883ff0cc2 0x1f0c446839708ae 0x222443f800d10da)) (q (w 0x222420088df085e 0x1b5c377844f0142 0x3412c80470d4e 0x10e02187331006) (w 0x3412023c4150b51 0xe9c19f40a1861e 0xd2414a8d07165e 0x19a43bd832f0142)))) (q (q (q (w 0x206a050c88d111e 0x1dec21e80a58656 0x10c3cd8803066e 0x1dec194881a8087) (w 0x223c050866905a2 0xbc44688030086 0x28604585f68087 0x197c03c8d4505ed)) (q (w 0x1d5a060c52505f2 0x14ea061c043031e 0xabc44487330802 0x1782065c00d0562) (w 0x2224069c53b1476 0x3443f80cb0d52 0x10c3ab888d060a 0x19b2061c0c31006))) (q (q (w 0x223c12c86ef02be 0x1d5c4468803066e 0xc6a065c77b0086 0xcac40d814f0472) (w 0x1a64447891b0a06 0xbfc2f483cd0712 0x21b43e186670bc2 0xc14061819f001a)) (q (w 0x404065888d08b6 0x10c3ab880301f6 0x16ec17085788187 0x49a06fc5470dd6) (w 0xe241c6845d0c32 0x116c18285e101be 0x10c3ab888d0186 0x1284436800d1006)))))) (q (q (q (q (q (w 0x18ac06584a7094a 0x10c3ab888d08b6 0x223422d82ff1006 0x37e00680430eae) (w 0x10c3ab834f1119 0x62c4f340e3801a 0x195c30d891b024a 0x223c0528bf10cba)) (q (w 0x30c06f80e3094e 0x2234182845b0196 0x3440180430eae 0x6c00e85868087) (w 0x15402b8620803b 0x30e123819e814b 0x5ea065ca0d033d 0x1340cf40df8e0a))) (q (q (w 0x38e15281ea809b 0x3ae10384f10c79 0x1552078c6af0e4d 0x3ee0098355075e) (w 0x14ea07ec5f11101 0x1c3438c410187fa 0x42611881f90d2e 0x42e0ea81d30501)) (q (w 0x1da440188fb1009 0x45e17184da8223 0x21e208dc28f033d 0xd943b4411d8b42) (w 0xfcc25184ec824b 0x2ac21c822e824f 0x2ae25c890901de 0x22c1fa837507d1)))) (q (q (q (w 0x140435a84f10c7e 0x123c20a83a50b56 0x3be29f8493091a 0x204c40e83f70ce1) (w 0x1434528412b9042 0x1144317412f8a16 0x4ee0938a530ad6 0x5ea09ec1050359)) (q (w 0x140a050c2f90142 0x28605081050206 0x12da0a0c31505ed 0x21220a7c4b3059e) (w 0x115c28241518c8a 0x17c40afc6d708a2 0xfdc40a82590256 0x1144282412b903a))) (q (q (w 0xfdc2f88a4b14a6 0x16bc6424163825e 0x1bfc41088231022 0x9942a2416584b2) (w 0x156c2584187846e 0x2cfc38c4189877e 0x63e2d784da8317 0x6461fb81551495)) (q (w 0x67a0c9c1a119b1 0x113c354419799b2 0x224c0468864833b 0x25e04b819e8347) (w 0x9642f8815f0ce1 0x1a8c1e084ac82bf 0x39c04581ac834b 0x208a073c1570bee))))) (q (q (q (q (w 0x4f20d8c8110dd2 0x5642b7413d8116 0x181c2b683770112 0x14ec0b5858d0756) (w 0x20646be881b05de 0x123a0acc8150f5a 0xe9469c416b8fd2 0x69621781a48377)) (q (w 0x7643e18b5d0fa5 0x1bb409441bd83aa 0x6fe5e184f71016 0x51426f88250145) (w 0x84c0e980ea828b 0x13dc376836681d7 0x7265da8bc30387 0xf4c3b4814905ad))) (q (q (w 0x12c0cf41cb8fe6 0x1d8c0368740839b 0x3ac17b41cf8f8e 0x3ae1688bf102a6) (w 0x22320ebc2691639 0x120433641d98906 0x1d3442b85af060a 0x1b438241eb90aa)) (q (w 0x13e450f840e83db 0xa3c118831a83e3 0x2cbc5d641f380f2 0x202a100c333065e) (w 0x200c4028c0d16ba 0x10c42f42078c22 0x81e28a82068427 0x6846518bb5060d)))) (q (q (q (w 0x292c04781a4843f 0x29ec10180a101fa 0x5240ab81d316da 0x87c168812d18fa) (w 0x181c2bb86a70476 0x193c1cf891305de 0x84c10385cd0a4a 0x32dc03b40a188de)) (q (w 0x29fc4d68c7c80ef 0x28403b82d1025a 0x244c3278609001a 0x84c11d839f0a4a) (w 0x202203bc19f005e 0x12c1098ac90a52 0x1b5c402880100ee 0xc1a050c80b04b2))) (q (q (w 0x14ac0c540fd8292 0x163c06382cb0032 0x1ff440085d10462 0x181c0d580790f52) (w 0x3f4017817b05de 0x201403b82130142 0x15640c788848033 0x28612c86ff110e)) (q (w 0x16ac2d3842d0839 0x1a5405084ff01fb 0xe7c4ce81050bee 0x6f4168815302b6) (w 0x157411b86968143 0x3ac27f85a7132a 0x2fc417b801b09e2 0x9dc0de80a105f2))))))) (w 0x55c1cf899d1226 0xb4467982d102a6 0x84c017839f133a 0xdc01900ee))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(3,98967590600839),(6,33),(8,98967590600851),(10,657604719695413264),(12,594281949282409034750087135263),(13,5111761502069503355869455934808091),(14,517972787932028935),(18,11142887365099833909262),(21,752188008854315146),(23,114),(25,963133975028233171429191049239),(26,11745353782),(27,1139543212648317146),(28,1085497817961980074),(30,8855450546118566215735),(31,6641602570893766344851),(32,15100739608),(33,15704342625),(34,113648325283739071741886494),(35,116006262300722),(36,131956496031856),(37,128657894269024),(38,1058448727105191982),(45,76170628544355401341272209),(46,972884725855617079),(47,111611974221965),(48,68010194907110304973562008),(49,8301746488232354381879),(50,1135039057962623004),(51,11142914404287569936431),(52,72543850833281343355224119),(53,792727004046802990),(54,132502896484505),(55,47189622319117936396342877935039029254),(56,247613398103517349159771635746),(57,1085491219214647472),(58,8264573720826032283670),(59,72544183262012829342326815),(61,1085491219952844953),(62,100953386305342292403920910),(63,76170628544340006903423121),(64,8154433768060699721862),(66,123705662513182),(68,409868250168680467),(70,66196436765371991681392654),(72,4169428061659701960721),(73,183632468762698),(75,79724190687278),(77,1139533863376511072),(78,10671595665),(81,123708078530705),(82,58830448975883),(84,563012082338103325),(85,76473450479735145279914138),(86,13208386729564038815782),(87,139103322112194),(88,1139531666232533163),(89,79168058810410),(90,123709823664273),(91,107214129062033),(92,648587073536360464),(93,515044718053547159299254501514),(94,1053962721878720659),(96,4746544413844701197895758948589590),(97,102815948431406),(101,11610996782),(102,34458075608697675058839579),(103,777520043248326983419626479671),(104,120408268595339),(105,72844274430684240670031904),(107,16617317561419300461217300369379508230),(109,12550791327),(111,8043618171432110120982),(112,8855491060922825105507),(113,15772016813),(114,1012721392360838498943123038222),(115,1012721392508412451532799434777),(116,716157012409368630),(118,168799163856272483143475468774585410043938),(119,18582268726655054913111449876323181348351140994329077260369930),(120,86445058939791640270987286),(122,131952066846832),(124,7505377983706775189520537713655858),(125,1058470170333364358),(126,111838108831314865574789138),(128,508960090112991264),(131,16321753051493542756696070),(132,72844274655902706757886055),(133,166029410197518),(136,72544182955734514409062432),(139,1711436585125748789),(140,119307481538614),(141,96768432914478),(142,25233760344),(143,123709621690422),(144,4612231017210325721143),(146,123702776086556),(147,1585335794821341216),(148,1139534415615557826),(149,39881383593849869940448195789160136736),(150,4243233054552609906714),(151,202317723639905),(152,131956428439606),(153,7969939305726108442758),(154,11142342353119804121105),(156,63173790476715710720688274),(157,123323420671536547930841120),(158,1288059732145463303),(160,93693927983656080322551830),(162,4564081950131269654578454163824662),(165,2535588434585428005264579235143698),(166,563016481593237611),(167,16980386011),(168,8634085152665811779610),(170,3724613747799689189566023328769605180508594203),(172,594281947880055682373779718175),(174,1058470171877408877),(175,2515318406498379772378629068685344),(176,2332742055024220959802851399704610),(177,7464798281412636652810498506235936),(178,9298140900130680479802),(181,76171182131347190535766170),(182,1085491219483205826),(185,8080511661237051899962),(189,17594266632214),(190,1013430325769355422),(191,68009235478240846884831376),(192,981871590655615111),(193,5755947167478973341787),(194,4612203994514123972650),(195,13355924648405873598509),(196,111234531356220838533414989),(198,1053944575104409658),(199,1711436585998639212),(200,3925385819705789055910756245440619124931944475),(201,837701419682488335),(202,132506252443842),(203,837765198806204431),(204,386275075653531644853609783351),(205,1360113478899384334),(206,977347647177023544),(207,1425454),(209,594278926783500677364739989518),(212,1288047087694594070),(213,1288047087694594062),(214,1288047087694561294),(215,130872714015390714592428087),(216,76170370253860637745037344),(217,409860003831472142),(221,1504313880669970463),(223,68010047220529234658451471),(225,1013430327178707089),(226,10201333784),(228,47524464933754590441014683584094789661),(229,8301872532389957468191),(230,128657893621806),(231,788191509790031896),(232,6862900447730471485473),(235,8633913992795529765030),(236,1053925882802413623),(237,810744701695393960),(238,873792345753075846),(239,128657558593683),(240,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(245,5111707007920773706026071016005654),(246,72845824249963293366804507),(247,579412158823240888856177426487),(248,1080987620392665232),(249,11585348008035242688527),(250,121510599205058),(251,107214464712872),(254,788216806745776158),(256,837755852622536762),(260,792729753027199111),(261,11275657350),(262,9335110970918752026818),(265,15705309290),(268,14563565622),(269,1053962167625842702),(270,6862900449929494741025),(272,139103321997457),(273,132506856153263),(275,98968060395688),(287,1630361895557357579),(288,1193230081073897613502191509241534831472558090),(290,14905446625006609326090),(294,98967926202503),(296,129204361617547),(298,8892344074404938547394),(299,102816216899731),(300,413),(301,114861530230044503286054969),(302,986382336437338246),(307,94012204007450),(309,98967926202510),(314,138554573168781),(316,139103322202265),(317,53332219731985),(319,1085496168090648672),(320,1360112928808026126),(322,1396146674501730326),(331,139104395993282),(332,132506923581613),(336,139104395993307),(339,4612203982968177778714),(345,1085463728604979342),(351,442401),(358,1013430875457790097),(359,139103322202307),(363,25840670990362),(365,98967590625448),(371,1139534415347196098),(373,65289816381322892860866696),(375,428),(378,1396146674501828646),(379,1396146124410372118),(380,17594266599438),(381,264949393471234821048244518918),(383,53332488683552),(387,16978984988),(388,5111763975229314401154978599395480),(389,62129386946608),(395,172627285393450),(398,100954603745421208274419759),(399,1080987620124197008),(406,1135039055613591608),(413,9297861653862831292448),(414,72846414644858892733243558),(416,120407194837007),(418,1058470169796796589),(422,716135566630379543),(424,34758794277436860271902742),(433,563016481593032760),(434,123705595158582),(435,1013431426891710658),(437,1013431426757443741),(438,1013431425616593053),(439,72846451475293346767110286),(440,810744151738220686),(441,67797402372312751034157166825516400650),(445,1058470167917576331),(446,129207784169611),(448,284758551601791844287768707086),(456,563003285842886688),(457,1058466873409265803),(458,1053963273782263891),(460,132506990485680),(462,1139534415279964305),(463,420),(465,1139543211977146562),(467,16174620825),(468,1711436585663078508),(470,792729753027223687),(471,94018043199622),(472,12987070839973862924320),(473,1085496717511073962),(474,1085491218274820249),(475,104581381609640741120475162),(477,1053962723422060682),(478,1013393482733314071),(479,1630361895557537869),(480,53331481591822),(486,416),(487,129207784546474),(488,123709018439874),(489,15100780598),(491,15101141137),(493,87421308977176),(497,9335137998015014060236),(499,9298244482924861915281),(501,183623811153934),(502,183623811121166),(503,183623408467982),(518,67707889516590669115113504),(521,1053944579802652841),(524,132506923262127),(526,1522266157712302098),(527,1139534415481421978),(531,8154420253965228908694),(536,107212987293711),(538,716152614832693302),(543,711652310518538270),(547,1139534413803233425),(553,15052993577442018426905),(554,761192459732680849),(556,113652235457531251960594505),(560,72846082621489861283414185),(565,9335110970919087521945),(568,981870487519322139),(569,981870488727281691),(570,76170370132296434296004624),(572,58830046847058),(573,68010047157495888950247560),(574,1558296054712582170),(575,1558295504352788506),(580,1693419988130267224),(586,132506252230801),(587,1693419988130267192),(591,1013430325702008986),(596,547234787217611050929297162374),(597,1657386792527724592),(600,1657386792527921232),(604,139104395944141),(608,424),(611,101716369547399),(613,8892389116998886039746),(614,67705601940171652054917151),(615,96768767614991),(617,3187027),(618,68727262158939),(619,1504255606821888014),(620,102816149790873),(621,208915598835820),(622,1504264404458881038),(623,8043428966921446613014),(628,307042983687456028022492430370),(631,1657386792259289136),(632,1823976541990764550),(633,1085491219952926914),(640,194620672491619),(641,1841990940500246534),(643,1085491220019953817),(648,1013430325701976209),(649,1013424279059447961),(650,517972784979566639),(651,9335133493865228083380),(652,58829979648014),(657,13208413754460270542886),(658,432),(665,85219332284463),(666,58827831959599),(667,13282160193960348811304),(668,13282196226605859799080),(669,53332220182560),(672,1135009372491186328),(675,1824012830304206920),(676,1747451636638908488),(677,2028481148239097677074515515138071),(688,102815746965650),(689,1053908291220725859),(692,96216999379078),(693,1837523629186318408),(694,117269752556264099083411545),(695,1751918947952836614),(697,940939013525403965817992208413),(699,3383355),(700,30790016974870),(701,1139534415548522690),(703,1135037413930541228),(704,76171182131347190468673708),(707,517972787932479526),(708,63779392733266),(709,563003285104230429),(710,53332488618016),(713,3959832618),(721,833262699832230047),(724,63779392602162),(730,13651153627726985224245),(734,13872496542763753201752),(736,1288047087694594065),(738,463901001410535438),(739,25840670990358),(743,1008893737839968352),(744,3959767066),(745,12987192454206232166432),(746,12987588775371487281184),(748,63225878470682),(749,62129386676241),(750,8043483010116975058958),(751,106394770266968808303108128),(752,66527433523256),(754,463901001343385614),(755,1053944579198673068),(757,1080950779504091178),(758,1585320401255899168),(759,11142887365091176865806),(760,62128917250080),(761,309519165997517732022256468002),(762,14942272545964605792262),(763,15089702383366206349318),(764,14315123789751604543522),(765,17531121683048928624328710),(766,563012083009781840),(767,15089887040847405711394),(768,563008783400542234),(769,517946396431958042),(770,981847947933999146),(771,3514655),(772,3547451),(774,409845160357371918),(775,85219869155383),(776,128650578780214),(778,138546787524713),(782,131956428898385),(783,3514653),(784,58830449360938),(785,111230030553349177599197214),(786,1080947479962943520),(787,13872663175949965525022),(788,72544182955744959366873119),(790,3547423),(791,123323420671525002857349152),(793,6368939089060275454118814315561000),(794,8855450585157671731344),(795,13318999609771288756258),(796,76170591758938245439946782),(797,96217939001483),(801,68727597850716),(804,53332488216593),(805,138554573168849),(806,716154811841994807),(807,3547439),(809,711649014735487006),(810,684627416971264024),(812,1507377),(815,3547447),(816,15053106169082507141192),(820,563016481593106461),(821,1927603866393042970),(822,13872496542762679066649),(823,80273610948710),(826,1080944184179867760),(828,80273610948728),(829,1053922586415644778),(832,14351814606019314769930),(833,3959873562),(834,199027308847139),(835,8670987648018593210506),(836,12550660243),(838,3514703),(841,563003285909995552),(843,517973337956999210),(844,15052993577442286829597),(846,3514715),(847,1135030815786868892),(848,129207247388810),(852,544997684231733304),(853,544997684231667760),(854,86446239720617418101612566),(855,1288047087694561297),(857,9298240006267967209642),(861,3449191),(862,8633913959253377761318),(864,16175046861),(866,1010267275345448851108805279782),(867,896339316432751875460639875102),(868,108203325485551235583762470),(869,3481963),(870,108207494769468566795665455),(871,86446239720617418101612558),(872,765690008891220007),(873,10551947454772330766350),(874,1135030266030686301),(876,8855148803289835233310),(878,579412159856285568130745622554),(879,8855446063957603205152),(880,76171181784504590567866398),(882,16174719121),(883,1134993975368638494),(884,563003285842821152),(888,9335110970919221928130),(889,1053962170175938590),(891,68727060914268),(892,11142315338119445266446),(897,995414278193504406),(898,981886983817388059),(899,208923115102324),(901,8633913992795529773191),(902,132502963200105),(903,11812544649),(904,76170591488721168286089246),(905,95659659354134),(906,32945368614000418885812230),(907,7342497225312351914061631659786246),(913,13355929156955920621615),(919,85215305531423),(920,76171182131347187582714022),(929,102266259726495),(930,247603725516224686323537100806),(936,698121168120897578),(937,1414224298956513335),(940,1288114707726852110),(941,1504258905356886023),(946,100954161428939082754998286),(950,4612231017210124361753),(981,96768768688296),(986,132506990543048),(988,10671595667),(1002,1135006073687965820),(1004,648596970684858415),(1013,92369581219870),(1077,5387097863744825712655),(1103,1504264404458881094),(1106,11745353863),(1109,123155503693913),(1112,3481903),(1113,11745435801),(1115,36574175471427282517884953),(1117,981886980193509403),(1120,10671497351),(1127,3481959),(1130,12765709902292852490266),(1138,842269348190101534),(1141,29922832695026112912244742),(1150,10671562894),(1151,10671571097),(1152,716155360390094902),(1154,131955691233424),(1158,3514721),(1160,132506252411081),(1161,3449143),(1167,981864992377716826),(1169,1134987379708313724),(1170,1008886590141939808),(1171,837749804301860922),(1175,594245071879327059109264850984),(1178,14765744323),(1183,80273610948662),(1193,842260551895662682),(1194,96768768434215),(1199,14698143891),(1208,139103322177693),(1210,8633787858466026315806),(1212,1053965465825337440),(1216,837756402579324955),(1221,1135039063399211180),(1229,3416427),(1230,3449203),(1233,13651153631026661179442),(1234,8265127720761850642528),(1235,94018915745931),(1236,132506252288153),(1237,14497112214),(1238,119852807610407),(1241,1085466478122352670),(1248,1085495067505197165),(1253,13208332681418425950255),(1255,1482928),(1260,10671538203),(1261,8633913992245169733770),(1263,138550948733084),(1264,1053944579064004651),(1265,11585266932798737309746),(1269,227),(1270,14020088509751603503133),(1271,7969822199492084179094),(1272,129207784136843),(1275,76171182131329593450250374),(1278,120407194738827),(1281,10552249264675096559707),(1282,120960977428627),(1286,11745468558),(1292,15101264077),(1299,96217938993297),(1304,87421308977272),(1306,79167991635984),(1311,9298244509318241820880),(1313,981868287690530839),(1314,711654513233231905),(1317,1585329197751697440),(1320,1657386792527921249),(1321,1585333595798052896),(1325,8892344068353730928655),(1327,10551947467966604615705),(1328,1441849),(1331,107212048482320),(1333,16174940329),(1334,2028471242300489109506482273075206),(1335,1013431425616298014),(1338,7158178969948368552070),(1339,13208413754460270772294),(1340,1558304301117038618),(1341,131948911910951),(1344,1058469622188753101),(1349,1053962719663906954),(1350,1630361895557636173),(1354,10671538315),(1356,12765709907790410276893),(1361,132503232192566),(1362,131947905556534),(1365,837755296222011419),(1371,284756435538809090376894529542),(1378,972892978300444807),(1380,13577366650333239771233),(1381,8670987639222433071242),(1384,15200662114420969373776),(1390,1657386792259428400),(1391,120407194837127),(1395,13208413748962376736809),(1404,9298172442927037055132),(1407,1085496717980950733),(1409,16174743697),(1412,972878686729740438),(1416,986403780672577695),(1417,102816485294234),(1418,98967590600758),(1420,1085463728873414798),(1422,8633913992795529773222),(1428,1058470171877130378),(1431,11342651537),(1432,53332287078425),(1433,11275575350),(1440,711654512695975969),(1442,13651113095330338922551),(1447,102816082509963),(1448,7158124910807975280774),(1450,1135039063399309484),(1456,11437499272096421175334),(1457,1053963273782313164),(1458,138554573168844),(1462,123151745146919),(1465,86871082655759),(1471,8855274911783164182555),(1472,12987070831177165439005),(1473,1085496717980573866),(1475,1135039063265132714),(1480,14161445043),(1485,14832787611),(1486,96217938968711),(1491,810742502202261534),(1494,837768498281513018),(1495,66195846802871445708161179),(1497,986407078938722451),(1498,10551803340134145040398),(1500,101716571013289),(1501,1135026963334570077),(1502,1134992874514653275),(1503,8264857502583775559738),(1504,132506923172013),(1505,79168461332495),(1506,53199082445646305766228104),(1512,8265123232005697019962),(1513,14020088512500852285469),(1520,1062978719843836079),(1523,1135039055613829232),(1525,68727329415222),(1527,123709555024025),(1528,11437499272096421175318),(1533,837748699420811279),(1544,67707889381477186628796509),(1552,5608057922228349820951),(1555,98967590600806),(1556,8053448743),(1559,1008893184392421391),(1563,1053900590612340775),(1565,109412398870107956040917039),(1566,12765583798203610259485),(1568,1058470171944280203),(1573,117581687070618017579352148),(1590,9335137971074227364009),(1606,132506252443793),(1608,15100223569),(1609,1414189110826254383),(1611,1585388572453380128),(1614,123708548259985),(1617,86865042857999),(1627,981886976972283931),(1630,995412625906122888),(1632,1558330689396105290),(1639,108203104088588605979025455),(1642,16174424121),(1644,837756396002205711),(1648,837753100084912186),(1653,106394770366050197517901856),(1654,12765561280205473407005),(1657,13651725653608265285682),(1661,9335137998012329345196),(1665,1080950778497736734),(1668,86871284777103),(1673,8043618171440365453455),(1679,172634801659954),(1691,9298240006267967332527),(1692,1504242962169978911),(1693,12765628834750780629021),(1700,842260551895662620),(1703,9335137998015013798062),(1705,104580717184511244448808986),(1706,13355960682153648021546),(1707,911200040096166688525550100510),(1708,12349464721),(1715,6641602578040927420431),(1716,8892389113699881328817),(1725,1085497267669663952),(1726,1080966171660525626),(1729,8892141386029535010846),(1732,1504261105521393678),(1734,1139534415615557660),(1736,6862977012776253407290),(1737,129205704024239),(1741,8855148803294063091727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28628186611495 0x6e00c801b0d05 0x3ae0d083371301 0x16ac20a8c970919) (w 0x96435382d109fe 0x50c017839f133a 0x69619b8b7e8317 0x3ae0d080eb0316)) (q (w 0x1a0c07583370e09 0x12c10980190036 0x292a00cc00d00ee 0x55c0a182d101de) (w 0x22043df886902a6 0xbbc34682590d4e 0xcdc443839f133a 0x20040d08981005e))) (q (q (w 0x6e00c885d1176 0x1acc29286090ea5 0x1de00c89eb01c6 0x282075cd1f0d65) (w 0x1374045889f0706 0x202c0b583a50262 0x1ff43d48805196e 0xbbc353868d00ee)) (q (w 0x50c00c89eb0aee 0x1de017815302ae 0x5240b183370f01 0x96436b86a70b9a) (w 0x6c0d081a50a7e 0x3aa00dc01900ee 0x27ac19b87fb05a2 0x18240a4877301c6)))) (q (q (q (w 0x6400d802f0a4a 0x1acc11885d08037 0x6400d89eb01c6 0x14fc0b1880880ef) (w 0x200440280770b9a 0x15dc35386d70bb2 0x1de017801b0032 0x6c03b86830ff5)) (q (w 0xb8c02381a28037 0x8cc10a88eb0602 0x80c2f285c516c2 0x1adc34a80fd0a02) (w 0x54c0d3810b0bee 0x193c4ce853f02ae 0x171c082846f0a4a 0xe7c48982d10032))) (q (q (w 0x67c16b801b033e 0x19642e240198036 0xbdc5b081a705fa 0x67c0ad88bb135a) (w 0xb5c168839f1226 0x6c0cf8019008f 0x1f45254019805e 0x6840a18cb71946)) (q (w 0x115c0804077833e 0x1a3403b82d680fb 0x67c2bb82ef0d4e 0x6400d87fb100a) (w 0x80c0a085e48033 0x6600680188037 0x13fc4c0806d0ea9 0x73c2fb869501fa))))) (q (q (q (q (w 0x160c0d0810501fe 0x54c0ad814905a2 0x3044aa82f680ef 0xe7c489899d00ee) (w 0x84c03bc2d10562 0x99c14740a18032 0x19ac30381ab00f2 0x6415882d10142)) (q (w 0x9ec07384528143 0x1ea43fe8bc30782 0x30617786070e4a 0x5243b4806d0e8e) (w 0x1c9417786070b82 0x28601780190142 0x2c62073c1ed1485 0x181c0d5807904ce))) (q (q (w 0x1de16880770cd6 0x3ae58184131665 0x2c62077c70d0d2d 0x2ed403c82b30212) (w 0xbbc30380eb0ed2 0xbc15880771002 0x1de10980190142 0x1be2050c535033d)) (q (w 0x3ae0cf81a11946 0x18bc06bc0d7020d 0x1da419b880b0b8e 0x5240ab81530bee) (w 0x15dc35387a90ffa 0x8ec40086970786 0x193c075820505ae 0x8ec30885250c42)))) (q (q (q (w 0xbc0508801033e 0xa3203bc21300ee 0xc5c118828f0056 0x39c16882b11882) (w 0x56c03b80190342 0xae4f585250c12 0x244c17c84cf05ed 0x33540d740a1873e)) (q (w 0xb44050802b0562 0xbc29280190562 0x34a015c02f0bb2 0xac440480c119aa) (w 0x1da403687471662 0xae01580190292 0x181c30481f30355 0x6415882ef0a4a))) (q (q (w 0x10ac17f402b8056 0xb8c2d4841d0852 0x2d84119821503c6 0x140410185e50b8a) (w 0x1adc34a80fd0a12 0x69c08585f709e2 0x55c0ad82d1020a 0xe7c4ce891302a6)) (q (w 0x14fc38985250c9e 0xac0cf82d7033e 0x1532060c02f00ee 0x17dc2ab801f0376) (w 0x171c404813b031e 0x1bfc35387a90ffa 0x27ac6a7880b0aee 0xb5c0cf82ef0d1a)))))) (q (q (q (q (q (w 0xac060802f033e 0x67a015c0770032 0x1fec109804b0a2a 0x1d3c07f80a080ef) (w 0x3063fd82b100da 0x153c2fc8557022d 0x8c41198b61042a 0x164c37f89130b8a)) (q (w 0x9641cf8c2f0d02 0x353c03a8b6d10ce 0x55c3b980c1033e 0x1edc42c81a10292) (w 0x1fec16889eb10ba 0x6600c802b00ee 0x6401585d90ff5 0x1a6200cc00d005e))) (q (q (w 0x292c00083ed0706 0x20540ac8d7d0dbe 0x1a3412c86a71026 0x140c0d3881d05de) (w 0x2943f98103020a 0xae3d6881b031a 0x18842a182d30e29 0x123c20a83a50b56)) (q (w 0x292c4088493091a 0x1a9c40987f302b2 0x266c1cf899d04b2 0x740c6881d079a) (w 0x6440c881b05f2 0x206c0c680a50056 0xbc0a182770032 0x152452988208057)))) (q (q (q (w 0x21c2178a8d0d02 0x1eb440a86df1496 0x964353881b1026 0x6ac40e83cd1336) (w 0xac0bd82ef0c0e 0xbc00c818d0fe6 0x206c36488208057 0x1fcc101839f0d76)) (q (w 0xac0cf802f1032 0x872015c019103a 0x1c9c0d081d10402 0x64409802b038e) (w 0xe042718d888057 0x20540d08cd90a96 0x1a3440d88130f5a 0xbc40c87f305de))) (q (q (w 0x1a6432440758032 0x428186510546 0x29411a8033042e 0x336416b85e50b8a) (w 0x1b3435e838500ea 0x1eb440a81a10406 0x1aec40d88131032 0x6340158583073e)) (q (w 0x1fcc0818105005e 0x162c41140018032 0xcf458e83f1066a 0x1a6402c85028067) (w 0x155c2c686970a86 0x149c2ce859907e2 0x7e435e80ad070a 0xac4036876b0066))))) (q (q (q (q (w 0x40c3a48001033e 0x1eb440a810501fe 0x206c40987f31032 0xf344cd839f0d76) (w 0x64017818d0056 0x8c407780ac8003 0xac4148828f03f2 0xbe403c8193033e)) (q (w 0x206c40c802f0002 0xac00c839f0d76 0xae53082848003 0x912000c00d0001) (w 0x171402a826109e2 0x40c08281a70bca 0x15c28183728067 0x13741e08191085e))) (q (q (w 0x20540d386df1496 0x14fc40988190f5a 0x964353881d0002 0x414177868d0c0e) (w 0x15600c87f30206 0x140c410813b0255 0x1540d5808700af 0x204c40c87ad102a)) (q (w 0x96435380010a7e 0x40c08282ef0c0e 0x15a02ac0190fe6 0x1c9c15780a105a6) (w 0x3364357813d033e 0x1540bd82f9009e 0x20643d688150342 0x429f88130fe6)))) (q (q (q (w 0x181c12c86a7005e 0x13e006801905de 0x2ac410813b1045 0x6ac36780e50286) (w 0x1dac3d68815101e 0x2cbc4e7836e80ab 0x15403c80830e4e 0x204c40782b100da)) (q (w 0x964353804f0002 0x3fc3a482ef0c0e 0xb5a02ac0190fe6 0x15402bc19f0066) (w 0x643f988190f5a 0xaa000c0010a7e 0x1fcc158829103f2 0x1e41cf8913009e))) (q (q (w 0x65c00c800105f2 0x640d0800105f2 0xc345844001801a 0x3dc45980e3175a) (w 0x43f983bd08ca 0x20643d6853f00ae 0xba40ed40198fe6 0x356415780e3075a)) (q (w 0x1e40cf87270ad2 0x6417c85c70d5e 0xbaa015c2ef0c0e 0x103c1cd838f1766) (w 0x18c27d8a19120a 0x6841de851108ca 0x1da2027c0f70002 0x13c08f83650392))))))) (q (q (q (q (q (q (w 0xac00081a102fa 0x4a4008813880ab 0x160402bc331098a 0x3dc4d588b301c6) (w 0xef42328a1909f6 0x164023819e80b3 0x41de846509ee 0x181c02a89eb0056)) (q (w 0x15cc0df404785de 0xd943fc87690bba 0x15402387f7023e 0x1bfc303869d0c12) (w 0x42bb82ef0a4a 0xa4a023c02f0056 0xb4417b81f91a3e 0x1494304839f1226))) (q (q (w 0x49402ac2f900f2 0x171c0bd819f0292 0xac023802f0002 0x27ac57f84f28057) (w 0x684000802b02fa 0xed402d8726808f 0x181c0cf86ad0d5e 0x417780190b8e)) (q (w 0xac02389eb006e 0x12a45e084c68033 0x13ec57c8d69084e 0xed4283846500fe) (w 0x68407b83bd1352 0xed4382835080b3 0x27ac01b80590032 0x1b6000802b008e)))) (q (q (q (w 0x1b4020814501bd 0x27ac01b800100b2 0x16600c802b008e 0x1da4405849d054d) (w 0x1641b287f9196e 0x27ac01b80010032 0x3ea00cc02b008e 0x64015c009001e)) (q (w 0xaa00cc02f13d6 0x70c393402b86b2 0x50c24f4047889e 0x66006801880b3) (w 0xabc2b48a0d0e15 0xbe4393807900db 0x181c3f9804f0d5e 0x5ea03ac01905de))) (q (q (w 0x41e9804f00b2 0x13c02a802e80b3 0x1b45e1405580ea 0x1543b48bb500f2) (w 0xbbc303807500b2 0x171a02ac00d0032 0x72c02a819f009e 0x3402a819f0002)) (q (w 0x13c25a8194809f 0xac42a040558002 0xef455581aa80b3 0x1640cf85c716e6) (w 0x1ec0d082a107ce 0x41778607009e 0xa841f3406d80aa 0x1ec02a806d148a))))) (q (q (q (q (w 0x13e00081a1009e 0x202ac4650779 0x18c1de406d8146 0x1d600083d30342) (w 0x1b403a84df01e1 0x341778607009e 0xef4223807e80db 0x1c1400081a102f6)) (q (w 0x2d203ac04f00da 0xbbc34e8a790926 0x403a88030ff2 0x13c03687050032) (w 0x134419a805680eb 0x13ec50c88b3120a 0xef402a86dd09ee 0x40bd80f7005e))) (q (q (w 0x13c03687050032 0x18a43fc405780ea 0x13c00c807500ae 0x200cc00d00da) (w 0x113202bc019092a 0x10dc65e84a9004e 0x13dc48883a315f2 0x5ec07b8055077a)) (q (w 0x13c00c806d0e0a 0x6ca00cc0570002 0x643f987f91786 0x66006804f00ae) (w 0x20943b784b50915 0xd5c0a1815b0292 0x1544d5402786aa 0x9c0bd804f81ee)))) (q (q (q (w 0x643fb800d101e 0x124c2c640018002 0x1d840fe873e8033 0x1e8437386690cda) (w 0xb4464940278f46 0x15e07689ca80ab 0x1e6436384ff0406 0xf344cd839f0d76)) (q (w 0x1b611d87850f2a 0xbda03ac5af09a9 0x6da03bc2d1069a 0x193c37c80790a66) (w 0x31b40ed407f8a4a 0x353c1588349139e 0x17340af87a08107 0x1bbc01340a18f2a))) (q (q (w 0x9e000878d0aee 0xd2439f89ef0fd5 0x2d8407b82fd0246 0x9c0cf820305ee) (w 0x149432f878d05a2 0x284388844f0002 0x1e643ce8d030be2 0x9e29f80010f26)) (q (w 0x20746be815f1041 0x2ae2e688151032 0x18942c68a270c39 0x28c45ce86788183) (w 0x19bc0b1867481a7 0x243422d83db173a 0x34c12c86d705de 0x2644608b5081bf)))))) (q (q (q (q (q (w 0x257c06f853b0c3a 0x17344f5853f1882 0x19bc08a864c8133 0x292c249839312be) (w 0x2640cf8a7b0406 0x243432f80ab00ee 0x9c29f82ef0a4a 0x6d45ce89a48133)) (q (w 0x26c17e857901ee 0x197c03b8b6d033e 0x26440982d10a4a 0x22944fb4099804e) (w 0x26e4f58c4112be 0xc72055c099004e 0x2304032861d0b16 0x2b2c4fb83a515be))) (q (q (w 0x257c0cf82ef0d1a 0x249c101807681bf 0x27ac06f40e78cde 0x2ae01380ab0132) (w 0xe4c47f84930c49 0x2ae01380ab02ee 0x27f41c9861d0031 0x67c68f87308033)) (q (w 0x27ac03b81f916da 0xb4429286090cbe 0x9c04c80ab1026 0x20e19a8082804f) (w 0x1cfc199832f1b05 0x1b9c334866d0ec2 0x1e8c2bb86ef0f42 0x43c687930133)))) (q (q (q (w 0xeba055c9eb0106 0x273c2d1833915be 0x310407182b10692 0x113c2438ac481bf) (w 0x230419d81b50372 0x2b2c0738adf022a 0x197c4af80df033e 0x38e4f580830a4a)) (q (w 0x38c073c17706f5 0x37a071c0ab13d6 0x1dc5b6819f12be 0x38c40985250cbe) (w 0x27ac01380830156 0x340c0508638804f 0x43c987990f3a 0x1d440da40838a7e))) (q (q (w 0x3043dc811317a2 0x22945948231075e 0x1b7a050c9eb04a2 0xdf435040ab99c2) (w 0x27ac05080df8e86 0x1ba448f40a18106 0x11d43dc83f91246 0x1d0c35040e39776)) (q (w 0x28601380a081d7 0x1da076cd7d0361 0x149432f8811135a 0x6d4118875081df) (w 0x67c12885cf1652 0x197c4f5807716da 0x229449240f18a4a 0x3c440940fb84a2))))) (q (q (q (q (w 0x20e01380830142 0x28600080990f19 0xac41a480cf02c9 0x182432f89eb006e) (w 0x2844f580df0a4a 0x67a050c9eb006e 0x1dcc5b687b901f6 0x197c304857300ee)) (q (w 0xbbc29286ff0d3a 0x204c42488670aee 0xdc00080a10f26 0x9e013808313d6) (w 0xde0da8b9d02e5 0x7ac2ea809d1779 0x20e07b810f0bbe 0x15ac2d9855d0bfd))) (q (q (w 0x2a342d3842f14a2 0x292c294807d15ce 0x1e8416889750be2 0x1e143c687990f3a) (w 0x1b5c177890d0f2a 0xe7c4ce86bb04b2 0x67a050c3cd1336 0x1b240878203006e)) (q (w 0x206440e88210156 0x19542278132806f 0x105445b85f10a2e 0x7bc337867503d2) (w 0x3040698493114a 0xdc02a819f01a2 0xe7c35d85250c12 0x401382130142)))) (q (q (q (w 0x9c10980a103be 0x1e447e40c18002 0x20446be80ab1b12 0x13bc28e884c8157) (w 0x1e414a8d890eca 0xfdc0fc89db163a 0x96436b82ef0d1a 0x33c07a8674819f)) (q (w 0x33e00080a1114a 0xcd4067860f0c75 0x2ac02a8077033e 0x182432f82ef0d1a) (w 0x410980a10a4a 0x2b22055c0270182 0x34c491866f0a52 0x1540cf40c1914a))) (q (q (w 0x1b5c29286090182 0x6c09640c184b2 0x3dc0cf80791156 0x2a5406881b711fe) (w 0x33cc2f880c102ee 0x197c4af803705a2 0xe7c4ce86bb0a4a 0x6e00082130142)) (q (w 0x292c07180050181 0xb440418cf3152a 0x284055801b01da 0xbbc48682130002) (w 0x6e013839f133a 0x8ec61d80570e45 0x21744bc819f16da 0x204c3db88610096)))))))) (q (q (q (q (q (q (q (w 0xe7c35d821310b2 0x9c00d83cd1336 0x67c15885e68037 0x2642e6833500da) (w 0x84c000878d0f26 0x36444528172806f 0xe542c4404b92be 0x14ec2c685bf0926)) (q (w 0x2a34625854880af 0x14ec2c6842f0b7e 0xf344cd839f133a 0x150c16089c080db) (w 0xfc41fc83dd0e4e 0x1b344e5852700da 0x1aec237804b033e 0x20541e6899b073e))) (q (q (w 0x2434529818d1032 0x168c1a4406d85de 0xcdc0d840838562 0x167a04cc27f081a) (w 0x2641f883e1004a 0x67c36689cb0a4e 0x150c11885570106 0x1b440883ab1aaa)) (q (w 0x1aec292864f0426 0x9fc1e6899b073e 0x20840c68819006e 0xac40eb8082804b) (w 0x15403b819f03f2 0x197c1098037004a 0x9c012c5250c12 0x1fa00dc02f0036)))) (q (q (q (w 0xde0cf80278406 0x1b647f8d1311f9 0x1ff4400815f1011 0x2a942e688050a7e) (w 0x3a203fc01b0ff6 0x643b48adf02d2 0x6640287fb0152 0x202c00c86e90ff1)) (q (w 0x2a94000878b00fe 0x33ea00cc01b0ff6 0x43c58335006a 0xfac1a0876880ff) (w 0x266177868d0b16 0x29ac39286e51629 0xe9404c83f107f2 0x1d0c0738acb1706))) (q (q (w 0x27ac000878b006a 0x1d440440998ff6 0xbc3fd80990ff2 0x6c00c807f1016) (w 0x8440c381e28033 0x3e418585470596 0x2404294807d0d92 0x8643d487fd1012)) (q (w 0xe7c4ce86bb100a 0x266c5468131085e 0x1fec552858d079a 0x1fcc10988010c22) (w 0x15ba03ac0010f16 0x152407c802105aa 0x2a3448085210a3e 0x163429d8057085e))))) (q (q (q (q (w 0x1aec10c87a90ffa 0x2434529839f133a 0x20043fd880905de 0xf344cd8611047e) (w 0x10d419b80ba80af 0xfe439282c113fa 0x12e402b833507e2 0x15e10987fb03be)) (q (w 0x1fe41d58c3d060d 0x1d4177869d00ae 0x43c587fb0fe6 0x15e00d80190426) (w 0x1fe40b489010369 0x1fec55281310dd2 0x43c587fb0222 0x6c02b880b0032))) (q (q (w 0xfe4581872480eb 0x24041b1853b05fa 0x19a43b48169036a 0x24044ec407f9012) (w 0x1fe41d5839111aa 0x1d4177869d00fe 0x1e2c3fd80571016 0x6c00c82130002)) (q (w 0xbf402e4019805e 0x1b5c25582950692 0x203c2f88259089e 0xac00c401b87ee) (w 0x17619b8c1080af 0x3c1ab800916c6 0x292c249835f0026 0x15c177890d1052)))) (q (q (q (w 0x6a03ac0191076 0x20a403a88470ab2 0x6441d80570426 0x6c02b80248037) (w 0x10fc3b6401b805e 0x1eaa012c73f0f42 0x8ec0cf82b113be 0x25c44f140578462)) (q (w 0x1e3c13c846b0f22 0x80c0ff863280eb 0x189c5b086230b66 0x1d439f8305010a) (w 0x1b5c377865f0c12 0x1e5416885770a4a 0x1e64294853f0f1a 0xbc00087a10f3a))) (q (q (w 0x15741c1807080eb 0x2bc1f884b115a2 0x6242d385b10b66 0x25d416881ff14ee) (w 0x1e143c787950d92 0x1b5c3cd85290f1a 0xe7c4ce86bb04b2 0x43cc83cd1336)) (q (w 0x1e743d08075005e 0x43c01f40718002 0xcdc01fc06d11fe 0xcd403882790662) (w 0x1fe37884f680eb 0x12c204cc2cf0966 0x13ec50c83f102ba 0x27ac29486a9089e)))))) (q (q (q (q (q (w 0x8341c7844c8143 0x2fc448282e701ee 0x207411080af0c6a 0xc14050883b007a) (w 0x197c2708075038a 0x26412c86d70a4a 0x8c454a8b28807b 0x1762050c60301ee)) (q (w 0x2ae04c882108e6 0x206423880a117e1 0x197c0558305007a 0x13840e280990a4a) (w 0x1c403a833713d6 0x1da01ec01b005e 0x182432f8055186e 0x58418540558a4a))) (q (q (w 0x2084408881b0a52 0x86a04cc8150f5a 0x1e414a84ef0a52 0x1d4c0fc86d1051a) (w 0x182432f809900ee 0x26612c86d70a4a 0x21443be8d3b1111 0x1a742498099103a)) (q (w 0x2bc1f8814f05de 0x2862bd80ae8133 0x21342388a7910fd 0x28424980991032) (w 0x53c177869d02fe 0x1d6038822100ea 0x206441085290d99 0xe7c35d8055103a)))) (q (q (q (w 0x124c6768d8c8133 0x20dc05b81f10756 0xd741af880f104a 0x53c04c819f00ea) (w 0xbc177869d00e2 0x103a01ec01b007a 0x70c28985f306fe 0x113c39f8a810752)) (q (w 0xc1418084150852 0x1144d185bd0606 0x1e143c786e705a2 0x1bbc3c687a30f42) (w 0xe7c4ce82590dfe 0xbc000879d0f32 0x1cfc051806280e3 0x1e3c0cc8045060a))) (q (q (w 0x1bbc3d087a30f1a 0xbc000879d04b2 0x11600080710f22 0x16bc2ed80470b79) (w 0x2064410819f0a52 0x11e40e804b1046 0x2a041e8864b0a9d 0x30a444389a3082a)) (q (w 0x26c0cf87430406 0x27ac02382d100ee 0x96437785250cbe 0x12e022839f133a) (w 0x4c1aa825d0aa9 0x27ac0258009001e 0x12e00d803d005e 0x16a031cbd3110d))))) (q (q (q (q (w 0xe3c207405b944e 0x13dc50c84fb0e06 0x1c6087846511fe 0x13bc03acc910bc1) (w 0x96436b8529060a 0x226c2b988548137 0x18c42640a19042 0x150414a80a10136)) (q (w 0x1c40e2817f00ca 0x944452806900b6 0xbbc34e804509c2 0x96437f85250c12) (w 0xa14182882080c7 0x484443406980ee 0x1a41018c291032 0x2a5407b810f038a))) (q (q (w 0x18c0cf80eb01de 0x149432f804509c2 0xf4025801b005e 0xebc5b28550808b) (w 0x3c009835506be 0xf402283590012 0x25d43738b44808b 0x1c72025c78d0f32)) (q (w 0x14a437083fb010a 0x1e743cc87a10f36 0x19ec1fd85fc80c7 0x229429480151246) (w 0x33cc068805b01a6 0x11c04c82d1033e 0x964377802f12be 0x4031839f133a)))) (q (q (q (w 0x221c0a6802e802b 0x54440888510fe 0x23045cd8132802b 0x119447f80b507ae) (w 0x11e000806300e2 0xc14196844f063d 0x5fc34f80650142 0x1a7427081c500b6)) (q (w 0x1bfc292860905de 0x18c04c819f04b2 0xbc02380150002 0x17f412d8074802b) (w 0x211c41b85290ab2 0x5441d88431066 0x11412c86d70dfe 0x18200ac03d0036))) (q (q (w 0xa5c00a403d896a 0xdc41b40458036 0xb3c1d783e30106 0xd7c3c7880f1066) (w 0xd64004800f0026 0x5400d8001008a 0x101c5378194806f 0x11e158804580e6)) (q (w 0x2dcc2e282950089 0x1e6424a8047033e 0x11600a801b0002 0xc243a183b309e5) (w 0x273c01f404780f6 0xdb46b48bc10a82 0x1b041e889eb080e 0x6c0228047032a))))))) (q (q (q (q (q (q (w 0xba01fc037002a 0x41cf899d0096 0xc1402b8748808b 0x6e407b828503b2) (w 0x17bc4f0807904fa 0x15041f382950166 0x1ec184803d033e 0x114292865f0c9e)) (q (w 0x1406e8132807b 0x26a403688ff08ca 0xf601e8045076a 0x6541b5891106d9) (w 0x1545fd85ee808f 0x15041f3819f052a 0x193c017804700b2 0xfc01e80450a4a))) (q (q (w 0xde01b80150036 0x67c0138555106d 0x203c41983af0106 0x3c00983550f1e) (w 0x401b83590012 0x124c3214015802a 0xde127819e804f 0x67a01ec2ad033d)) (q (w 0xa4c0cf403f8562 0x11e13b80a6808b 0x67a025c289033d 0xa1c0cf40558556) (w 0x1665a7819e80af 0x67a02dc24d033d 0x1a1c0cf40619772 0x1b612b819e80d3)))) (q (q (q (w 0x67a038c26b033d 0x8240cf40759632 0x1ee5d7819e80ef 0x67a041c371033d) (w 0x10640cf4085868a 0xd601a819e8133 0x67a04dcbe1033d 0x9dc05e40a18f56)) (q (w 0x2ae472819e814f 0x67a057c4d9033d 0xe40cf40b79a6e 0x2ee6c9819e8073) (w 0x67a05eca75033d 0x88c0cf40c181b6 0x3462b4819e819f 0x6200dc00d0035))) (q (q (w 0x6600d82bf0fee 0x1c9200ac00d0029 0x202c01a839d053a 0x124c1f8864309de) (w 0x15dc27b84fb0dae 0xbc1e987f70232 0x64000878b0fe6 0x200440488050a52)) (q (w 0x9c4054001802a 0x1fdc08c83a309ee 0x201c00a801907a6 0x600a88090002) (w 0x220200ac4930ded 0x18dc29c401981c2 0x9e2af892e8037 0x194a01ac3130001))))) (q (q (q (q (w 0x34e00085610eb2 0x44f5832b016d 0x376195800081b7 0x292c1f280e50d31) (w 0x386194800081bf 0x38e44281851135 0x37a055c1c10155 0x143440587a30fa6)) (q (w 0x1a5c0c2862114ee 0x18b412c86a709fe 0x1f426088cf0a4a 0x2a6054888680fb) (w 0xf7c072407d80fa 0x6409d858b0c42 0x1f1c438879d112a 0x964353807d100a))) (q (q (w 0x224a03ec5250c5a 0x2ac5a040df81c6 0x19406f807d0157 0x8c410981cd01c2) (w 0x2942fd40df8002 0x1e40d582f9018a 0x8414a826100d6 0x29dc6ab8add03f2)) (q (w 0x1b5c27f85290d92 0x233c292862d04b2 0x1f405480350982 0x1ae05580008043) (w 0xb244f68451004d 0x49c5298b8115ce 0x225400c8cf317ce 0x1a9c01088051102)))) (q (q (q (w 0x130446782590dfe 0x1ac675839f133a 0x84c0e680e100ca 0x37406f82590d4e) (w 0x2e441dd401981b6 0x4589832300b2 0x9e0c287a28043 0x2035c3250001)) (q (w 0x94c000407d8496 0xde01b80008153 0x2055c16f0001 0x5d400040db82f2) (w 0x3960b3800081bf 0x2073c1710001 0x30c00040e98646 0x3ae19380008187))) (q (q (w 0x2076c3210001 0x158400040ef92a6 0x16602c800081e3 0x207ac035177d) (w 0x1a24000406980d2 0x1b6036800081f3 0x203dc07b0001 0x21400040fb9a92)) (q (w 0x26604c8000810b 0x204dc09b0001 0x281400040a7814e 0x3fe588800081fb) (w 0x2057c0af0001 0x2c4c00040b7816e 0x42601a82408203 0x205dc0bb0001)))))) (q (q (q (q (q (w 0x30400040bd817a 0x33e06780008183 0x1c5a000c04d0001 0xd4019404d806a) (w 0x32430885aa8067 0xba01ac103018e 0x2fac2d240198032 0x2212063c6111016)) (q (w 0x26400c40c98ac6 0xfe01f807a8207 0x6600c8103019d 0x40e40081851015) (w 0x1a2087c9f100d1 0x552034c10f00b2 0xfdc2f88a4b0d0a 0x96435385250c5a))) (q (q (w 0x130436582ef0d1a 0x43e12c86d7025e 0x132034c9eb00d1 0x1361d584ff0eb6) (w 0x50c07d860101dd 0x66060801881df 0x2f207dc3bd05f1 0x1182088c0371516)) (q (w 0x107c2578b5500aa 0x108c07e8011013e 0x41e7809b010a 0x44401080f10202) (w 0x64f5801900b2 0x8625980b1091d 0x156041805b00ed 0x1545f7807901f5)))) (q (q (q (w 0x64031806b000e 0x108401080c70186 0xe7c4ce84150032 0x3c401b83bb088a) (w 0x16e000800500b2 0xe8402580570061 0xd9c2bf8a3f0732 0x112402d816d04aa)) (q (w 0x84061844b088a 0x16401b83bb0842 0x64000800501e2 0x1ac02a4001805e) (w 0x9c3cd40218186 0x61442740278f32 0x18a2018c84d10ae 0x384020806514be))) (q (q (w 0xbbc30380d1015e 0x2f40248031004e 0x64034823101ba 0x1ac03840378002) (w 0xf4c3144037806e 0x2bc1de876880ab 0x12c0d6860d0146 0x181c01b80791a12)) (q (w 0x124018802705de 0x1a411880dd017a 0x1a406780010032 0xc442840378002) (w 0x2bc1de80548063 0x1e40258097035a 0xbbc30380630042 0x8603482310062))))) (q (q (q (q (w 0x1e643cd8d550f21 0xdc06780208063 0x64000806901ba 0x28403083488003) (w 0x8403680f08043 0x202a000c02f0002 0xf4c40187691532 0x40c40240218ff2)) (q (w 0x9c3ce40379006 0x32740c08080804f 0x12623280a3059a 0x62025c0ed0001) (w 0x132c27a405580fe 0x15405b80390b2a 0x155404d807b090a 0x359a01cc9eb0032))) (q (q (w 0x144402acbef00d6 0x15e0d583bd08ca 0x200c405814d1009 0x32c02b40599012) (w 0x5ec0d5807900b2 0xbbc30381430032 0x406e804b0072 0xe406e801900c6)) (q (w 0x401f80010096 0x3ac02a40398096 0x3dc1de84650092 0x64010817b0356) (w 0x1a7430380010286 0x37401c806905de 0x1a400c80dd00c6 0xed40c040218072)))) (q (q (q (w 0x2f0c01e83bd0416 0x1e403a80450236 0x50c00c817b0356 0x146201ec2ef0c0e) (w 0x4240288d7b07e2 0x105c20d855704c6 0x11fc2a184930792 0x1bcc0188d5312ea)) (q (w 0x1e543cc879b0f22 0x1a743658021007a 0xe403482ef0982 0x40a180190096) (w 0x6060800d005e 0x223200cc5590c09 0x264067402181c6 0x29ec09a8a348063))) (q (q (w 0x2dcc05982810db2 0x215201cc4c11162 0x24c5e2403d9406 0x1a3402f83a5017e) (w 0x262c05f403f85de 0x27ac01f854d04ea 0x2a406e82bb0076 0x27dc070807d05b6)) (q (w 0x8c406e80390152 0x534443403b8002 0x23c01085e510fe 0xec01b80270bd6) (w 0x8606e82310002 0x2c023870f1789 0x1f400882bb000a 0x8407082310072))))))))) (q (q (q (q (q (q (w 0x6444340058002 0x17ac04785e510fe 0x1401b8027014e 0x37411880010042) (w 0x3744f58b86800b 0x60c427400b800a 0x24439c4011829a 0x333a00cc7a1110a)) (q (w 0x86443888f0c2a 0x8440540118022 0x6600880188043 0x366c42886d30e69) (w 0x16403280190f3a 0x233c177860701c2 0x4401e40198982 0x36422a805919e6))) (q (q (w 0x89c05382c501aa 0x38407580f101d2 0x233c177860701ba 0x461cf899d0982) (w 0x37407880a70031 0x14000800b0022 0xbe401981aa800b 0x404785e48017)) (q (w 0x754047800a8023 0x181c29f80010022 0xe9c610401185de 0x130445882f90502) (w 0x9e04780008033 0x8c4019c7070a9d 0x309c2d780270032 0x1bfc0088885110e)))) (q (q (q (w 0x27ac14c800104b2 0x16741f8814a8023 0x6629f85270a3a 0x41c07081470ed1) (w 0x1ea424b84890246 0x2adc69c4027818a 0x146c28e80190b12 0x1ea410280270a5a)) (q (w 0x1bbc177868d0ffa 0x6ac14080c504b2 0x202c5f5880905f2 0x130445882ef0c0e) (w 0x1bfc01982311946 0x2a8c4058beb04b2 0x37400080111002 0x1ca008c00513d6))) (q (q (w 0x2cbc012879314b6 0xcc11885e516e6 0x26cc5d382590dfe 0x1e643c586e70f46) (w 0xa6406e80010022 0x2a008c00513d6 0x22c417786070216 0xc0417a400b8982)) (q (w 0x142c0f140198592 0x13fc66784f115ce 0xd4082823d046a 0xbe408585e50016) (w 0x267426088cf1162 0xe7c48982030032 0x1b12005c001011e 0x41410b823d0a06))))) (q (q (q (q (w 0xbe42e285e5006a 0x80c290839f133a 0x223404784c1119e 0x160c00587cf0192) (w 0x17d420e400b8002 0x14dc35f86c309a6 0x125c2d484290716 0x7ec17882f306c6)) (q (w 0x4142d782590dde 0xc0c10b8496804b 0x640cd828105f6 0x6ac01a8105004a) (w 0x1bbc177860705f2 0x244c26088b104b2 0x21a43df839f133a 0x221c04785af10fe))) (q (q (w 0x160c000800b110a 0x157c02987448017 0x179434b8621003a 0x741bb82fa803b) (w 0x272c2d3801905a6 0x1e8c4ba820315ce 0x1e6437387a10f36 0x233c00587850f2a)) (q (w 0xe7c4ce89130982 0xf24536400b8002 0x161a00ec64309b6 0x29400e8205003e) (w 0xbbc30382f90356 0x130446784590dfe 0x200c65182590dde 0x202c308880917d6)))) (q (q (q (w 0x1ff4400878b018e 0xe7c4ce800b0f52 0x37400280010022 0x85c11a801a800b) (w 0x12005c5c50bca 0x1e2a002c06b001a 0x1cbc002401185ae 0x3b4019401b8002)) (q (w 0x1bfc00d87a30dce 0x764f5800504b2 0x1e4c1eb8a6f0169 0x7606e801c803f) (w 0x2b9c2d382d305f5 0x16d42f2800b0b5e 0x161c1c2839f133a 0x13044678ccf0406))) (q (q (w 0x80c36487a08017 0x1304467879b0f3a 0x400d8799003a 0x3842c58760804b) (w 0x2c5b983e1003e 0xddc3ca87850b06 0x9400082030b0e 0x743cd87a312ea)) (q (w 0x4406e801b0f32 0x3400080050286 0x460ee80f0800b 0x6dc0da80290fb1) (w 0x7604a81b68037 0x248c33a83b11249 0x269c008401f923e 0x1407c800501e2)))))) (q (q (q (q (q (w 0xc00e801a8023 0xe00280010022 0x1f540778b290085 0x7a40f381e101ba) (w 0x37c07a81dd03ca 0x1400180db01ce 0x37c0768b288023 0x1400180db13d6)) (q (w 0x8c263813e8037 0x113c2e988fd01d6 0x1b541db81510d26 0x2434460801b01ba) (w 0x50c08a82ef0d3a 0x1400180db01ca 0x248a008c00d0022 0x39c06f867b01de))) (q (q (w 0x860108894803b 0x8424e806f0171 0x1c08e820f00ce 0x19403580eb089e) (w 0x187c00b869f063e 0x1bbc292864f05de 0x1e1cf86bb04b2 0x15fc38181f50f69)) (q (w 0x42c00380eb032a 0x4540dc8079005a 0x149432780411182 0x37434f801b003a) (w 0x36c07281430002 0x600280030022 0x3cc09b80eb098d 0x6e4011847b08d2)))) (q (q (q (w 0x37400d801d021a 0x394008800100d6 0xbc002800301ce 0x2001c0090003) (w 0xd84000400586ae 0x260078000800f 0x2007c0130001 0x1ec4000401186aa)) (q (w 0x5e41680008027 0x24001800f075d 0x20a4266808c8037 0xc00284910156) (w 0x440008009001e 0x860158000803b 0x7e2c6805d003d 0xd245e2822903ed))) (q (q (w 0xa5407580e1139e 0x404885c514ce 0x11c3fb80030012 0x1e3c41986750862) (w 0x3c00180090002 0x746c488248047 0x76000882907ee 0x2ac24984cd0b19)) (q (w 0xc4148491126a 0x440008009001e 0x1a0406b4025800a 0x43c0d480890ada) (w 0x342f8858d0bda 0x22c01288250756 0x1a34486801d010e 0x20a41fb82ef0c0e))))) (q (q (q (q (w 0x2ec41b878f0cea 0x400b80130046 0x7600780030012 0xb3c49a8015108d) (w 0x5600080bb106e 0x4006804f05f1 0x224026802e804b 0xbbc346878f001a)) (q (w 0x20dc1d583cd1336 0x9404380010176 0x43c78015104a 0x19d4011801d0fee) (w 0x2400780011066 0x3fc00f40158006 0xbbc486882907ee 0xc0048675002a))) (q (q (w 0x440028001001e 0x67457c401d801a 0xd2407080dd05fa 0x44002800701fe) (w 0x17141f086aa800f 0x210c2918007052a 0x1aec00e80150cea 0x44198203073e)) (q (w 0x1fdc00780090006 0x1e00a80c10002 0x34177860701a5 0xc004801b001e) (w 0x1c01880010862 0x11f406682fe802b 0x20cc608838108f2 0xfd434e800d013a)))) (q (q (q (w 0x135c5338d8907e6 0x20941d582ef0d1a 0x8441b801501fe 0x2400980171052) (w 0x14000800f0006 0x304453c400d8022 0x1e40db814301ca 0x5407f8825001a)) (q (w 0x8441b82ef0d3a 0x400780030012 0x13a2006c011000a 0x14bc0058543077e) (w 0x160c05684ff0032 0xe7c35d85250cbe 0x210c6c483cd1336 0x20941d583ef06ee))) (q (q (w 0x80c177868d01fe 0x24fc41985e5046a 0x1c0108837002a 0x2400080170026) (w 0x440028003001e 0x124c660400b805e 0x1e44358c8d036e 0xbbc34e800d0016)) (q (w 0x5407f88250756 0x240038021106e 0x14000800f0006 0x1c01080cf0022) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4044 u91 91) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,Z2031,Z3331⟩,⟨⟨Z308,(R Z4154 u115 115),Z308,Z308⟩,(R Z1153 u55 55),Z2307,Z3665⟩,⟨Z520,Z1398,Z2511,Z3874⟩,⟨Z666,(R u34 Z1800 34),Z2805,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4063 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R u107 Z2091 107),Z3458⟩,⟨(R Z349 u103 103),Z1201,Z2342,Z3745⟩,⟨Z574,(R u94 Z1481 94),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨Z724,(R u98 Z1841 98),Z2920,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z184,(R Z4099 u124 124),Z184,Z184⟩,Z1044,(R u98 Z2158 98),Z3521⟩,⟨Z406,(R u96 Z1228 96),Z2369,Z3794⟩,⟨(R Z617 u80 80),(R u63 Z1571 63),Z2707,Z3920⟩,⟨Z781,(R u34 Z1910 34),Z3086,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4137,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),(R u107 Z2253 107),Z3582⟩,⟨Z455,(R u18 Z1297 18),Z2435,Z3831⟩,⟨Z643,(R u98 Z1732 98),Z2763,Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1965 39),(R u63 Z3236 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4048 u91 91) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z949,Z2055,Z3339⟩,⟨⟨(R u39 Z316 39),Z4158,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1158,(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨Z539,Z1414,(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨Z671,(R u34 Z1811 34),(R Z2880 u55 55),Z3963⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u34 Z2119 34),Z3464⟩,⟨Z353,(R u96 Z1213 96),Z2348,Z3759⟩,⟨Z593,(R u96 (R u94 Z1529 94) 96),Z2652,Z3905⟩,⟨Z747,(R u39 Z1855 39),(R (R Z2935 u59 59) u61 61),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R u123 (R u107 Z2210 107) 123),Z3538⟩,⟨(R u1 Z421 1),Z1239,Z2375,Z3803⟩,⟨Z621,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z788,(R u34 Z1922 34),(R Z3094 u59 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4141 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2262,Z3594⟩,⟨(R Z483 u2 2),(R u94 (R u82 Z1325 82) 94),Z2453,Z3837⟩,⟨Z648,(R u98 Z1739 98),Z2778,(R Z3944 u91 91)⟩,⟨(R u82 Z903 82),(R u39 Z1980 39),(R u63 Z3266 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R Z2061 u103 103),Z3397⟩,⟨⟨Z328,(R Z4162 u121 121),Z328,Z328⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨(R u107 Z547 107),(R (R Z1444 u91 91) u124 124),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R Z695 u30 30),(R u98 Z1827 98),Z2897,Z3971⟩⟩,⟨⟨⟨Z139,(R Z4091 u115 115),Z139,Z139⟩,Z1023,(R u34 Z2134 34),Z3488⟩,⟨Z385,(R u96 Z1217 96),Z2357,Z3763⟩,⟨Z601,(R u96 (R u94 Z1539 94) 96),Z2664,(R Z3912 u115 115)⟩,⟨Z761,Z1877,Z2968,Z3990⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1065,Z2235,Z3545⟩,⟨(R u65 Z434 65),Z1248,Z2380,Z3816⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3932⟩,⟨(R Z802 u32 32),(R u98 Z1938 98),(R Z3198 u61 61),(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z261,Z4145,Z261,Z261⟩,(R u94 (R u82 Z1119 82) 94),Z2277,Z3620⟩,⟨(R Z509 u66 66),Z1349,Z2460,Z3859⟩,⟨Z656,Z1746,Z2783,Z3951⟩,⟨(R u82 Z910 82),Z2011,(R u63 Z3272 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4059 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z2074,Z3434⟩,⟨⟨Z334,(R Z4166 u121 121),Z334,Z334⟩,Z1188,Z2332,Z3735⟩,⟨Z565,(R (R Z1470 u30 30) u61 61),Z2597,Z3895⟩,⟨(R u94 Z714 94),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,Z1037,(R u98 Z2151 98),Z3495⟩,⟨(R Z401 u80 80),Z1224,Z2363,Z3784⟩,⟨(R Z613 u80 80),(R u94 Z1551 94),Z2673,(R Z3916 u124 124)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z1900 u103 103),Z2978,Z4000⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4133,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,Z2241,Z3575⟩,⟨(R u65 Z446 65),(R (R Z1283 u91 91) u121 121),(R u63 Z2392 63),Z3827⟩,⟨Z633,(R u98 (R u65 Z1695 65) 98),Z2755,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R u94 Z3221 94),Z4018⟩⟩,⟨⟨⟨Z300,(R Z4149 u124 124),Z300,Z300⟩,Z1130,(R Z2297 u61 61),Z3637⟩,⟨Z513,(R Z1366 u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3864⟩,⟨Z660,(R Z1770 u43 43),Z2794,(R Z3955 u115 115)⟩,⟨Z917,(R u39 Z2020 39),Z3321,(R Z4040 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4045 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,Z2051,Z3333⟩,⟨⟨(R u39 Z309 39),(R (R Z4155 u115 115) u121 121),(R u39 Z309 39),(R u39 Z309 39)⟩,(R Z1154 u55 55),Z2309,Z3670⟩,⟨Z524,Z1403,Z2512,Z3875⟩,⟨Z667,(R u34 Z1801 34),Z2859,Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R u107 Z2103 107),Z3460⟩,⟨(R Z350 u103 103),(R Z1208 u32 32),Z2343,Z3749⟩,⟨Z575,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨Z725,Z1850,Z2922,Z3980⟩⟩,⟨⟨⟨Z185,(R Z4100 u124 124),Z185,Z185⟩,Z1046,(R u98 Z2161 98),Z3522⟩,⟨(R u1 Z415 1),Z1231,Z2370,Z3799⟩,⟨Z618,(R u63 Z1572 63),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z782,(R u34 Z1911 34),Z3087,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4138 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),(R u107 Z2254 107),Z3589⟩,⟨Z459,(R u18 Z1303 18),Z2446,Z3832⟩,⟨Z645,(R u98 Z1735 98),Z2767,Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1969 39),(R u63 Z3246 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4049 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z967 u91 91) u115 115),Z2057,Z3341⟩,⟨⟨(R u39 Z318 39),(R Z4159 u121 121),(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1176 u95 95),(R Z2324 u111 111),Z3684⟩,⟨(R u107 Z542 107),(R Z1415 u32 32),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z678,(R u34 Z1813 34),(R Z2881 u55 55),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u34 Z2122 34),Z3465⟩,⟨Z377,Z1214,Z2351,Z3760⟩,⟨Z594,(R u96 (R u94 Z1530 94) 96),Z2654,Z3908⟩,⟨Z748,(R u39 Z1866 39),(R (R Z2938 u59 59) u61 61),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4126,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1058,(R u123 (R u107 Z2212 107) 123),Z3539⟩,⟨(R u1 Z423 1),Z1242,Z2377,Z3806⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),Z2736,Z3927⟩,⟨Z790,(R u98 Z1932 98),(R Z3096 u59 59),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4142 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2267,Z3595⟩,⟨Z486,(R u82 Z1328 82),Z2456,Z3848⟩,⟨Z652,(R u98 Z1740 98),Z2779,Z3945⟩,⟨(R u82 Z906 82),(R (R u39 Z1982 39) u55 55),(R u63 Z3267 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),(R Z2062 u103 103),Z3399⟩,⟨⟨Z329,(R Z4163 u124 124),Z329,Z329⟩,(R (R Z1181 u95 95) u119 119),Z2329,Z3703⟩,⟨(R u107 Z551 107),Z1447,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u94 Z703 94),(R u98 Z1828 98),Z2898,Z3972⟩⟩,⟨⟨⟨Z146,(R Z4092 u115 115),Z146,Z146⟩,Z1025,(R u34 Z2137 34),Z3489⟩,⟨Z386,Z1218,Z2358,Z3764⟩,⟨Z607,(R u96 (R u94 Z1540 94) 96),Z2665,Z3913⟩,⟨(R (R Z771 u80 80) u95 95),Z1886,Z2969,Z3992⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4130 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1069,Z2236,Z3566⟩,⟨(R u65 Z437 65),Z1251,Z2381,Z3817⟩,⟨Z630,(R u98 (R u65 Z1689 65) 98),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R (R Z3199 u30 30) u61 61),Z4015⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4146,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u94 (R u82 Z1120 82) 94),Z2283,Z3632⟩,⟨(R Z510 u66 66),Z1355,Z2472,Z3860⟩,⟨Z657,(R u39 Z1752 39),Z2787,Z3952⟩,⟨(R u82 Z912 82),(R u39 Z2013 39),Z3317,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4060,(R u1 Z100 1),(R u1 Z100 1)⟩,Z995,Z2083,Z3437⟩,⟨⟨Z340,(R Z4167 u124 124),Z340,Z340⟩,Z1189,Z2333,Z3738⟩,⟨Z571,(R (R Z1471 u30 30) u61 61),Z2598,Z3896⟩,⟨(R u94 Z716 94),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z3976⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,Z1038,(R u98 Z2152 98),Z3496⟩,⟨(R Z403 u80 80),(R u96 Z1225 96),Z2365,Z3787⟩,⟨(R Z614 u80 80),(R u63 Z1566 63),Z2692,Z3917⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1901 u103 103),Z2990,Z4002⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1074,Z2242,Z3577⟩,⟨(R u65 Z447 65),(R (R Z1285 u91 91) u121 121),(R u63 (R u39 Z2396 39) 63),Z3828⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2756,(R Z3937 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R u94 Z3223 94),Z4020⟩⟩,⟨⟨⟨Z303,(R Z4150 u124 124),Z303,Z303⟩,Z1135,(R Z2299 u61 61),Z3639⟩,⟨Z515,(R Z1367 u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866⟩,⟨Z663,(R u107 Z1781 107),Z2799,Z3956⟩,⟨Z922,(R u39 Z2021 39),Z3325,(R Z4041 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z2052,Z3335⟩,⟨⟨(R u39 Z310 39),(R (R Z4156 u115 115) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1155 u55 55),Z2311,Z3680⟩,⟨Z529,Z1404,(R (R Z2538 u115 115) u121 121),Z3876⟩,⟨Z668,(R u34 Z1802 34),Z2871,Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R Z2115 u121 121),Z3462⟩,⟨(R Z351 u103 103),(R u96 Z1210 96),Z2344,Z3756⟩,⟨Z588,(R u96 (R u94 Z1527 94) 96),(R (R Z2620 u55 55) u59 59),(R Z3901 u91 91)⟩,⟨Z726,Z1852,(R (R Z2933 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1048,(R u123 (R u107 Z2199 107) 123),Z3524⟩,⟨(R u1 Z417 1),Z1235,Z2371,Z3800⟩,⟨Z619,(R u63 Z1573 63),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z784,(R u34 Z1916 34),(R Z3092 u59 59),Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4139 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),(R u107 Z2256 107),Z3591⟩,⟨Z460,(R Z1311 u30 30),Z2448,Z3833⟩,⟨Z646,(R u98 Z1736 98),Z2768,Z3942⟩,⟨(R u82 Z901 82),(R u39 Z1971 39),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z969 u91 91) u115 115),(R Z2059 u103 103),Z3372⟩,⟨⟨(R u39 Z319 39),(R Z4160 u124 124),(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z543,(R u96 Z1432 96),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z680,(R u34 Z1815 34),(R Z2883 u55 55),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4089,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u34 Z2125 34),Z3467⟩,⟨Z378,Z1215,Z2354,Z3761⟩,⟨Z595,(R u94 Z1533 94),Z2655,Z3909⟩,⟨Z749,(R u39 Z1867 39),Z2965,Z3985⟩⟩,⟨⟨⟨Z194,(R Z4127 u115 115),Z194,Z194⟩,Z1063,(R (R u107 Z2218 107) u111 111),Z3540⟩,⟨(R u1 Z424 1),Z1245,Z2378,Z3810⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z792,(R u98 Z1936 98),Z3177,(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z244,Z4143,Z244,Z244⟩,(R u94 (R u82 Z1113 82) 94),(R Z2275 u124 124),Z3596⟩,⟨Z497,(R u94 (R u82 Z1331 82) 94),Z2458,Z3854⟩,⟨Z653,(R u98 Z1742 98),Z2781,Z3947⟩,⟨(R u82 Z907 82),(R (R u39 Z1983 39) u55 55),(R u63 Z3269 63),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4057,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),Z2064,Z3417⟩,⟨⟨Z331,Z4164,Z331,Z331⟩,Z1182,Z2330,Z3706⟩,⟨(R u107 Z556 107),Z1464,(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z704,(R u98 Z1829 98),Z2901,Z3973⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z1027,(R u98 Z2145 98),Z3491⟩,⟨Z389,(R u96 Z1222 96),Z2359,Z3773⟩,⟨Z611,(R u96 (R u94 Z1541 94) 96),Z2666,Z3914⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1887,Z2972,Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4131 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1070,Z2239,Z3572⟩,⟨(R u65 Z440 65),Z1254,(R u63 Z2385 63),Z3823⟩,⟨Z631,(R u98 (R u65 Z1692 65) 98),(R (R Z2752 u119 119) u125 125),(R Z3934 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R (R Z3200 u30 30) u61 61),Z4016⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4147 u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),Z2285,Z3633⟩,⟨(R Z511 u66 66),(R Z1363 u59 59),(R (R Z2482 u111 111) u128 128),Z3861⟩,⟨Z658,(R u39 Z1753 39),Z2788,Z3953⟩,⟨(R u82 Z914 82),(R u39 Z2016 39),Z3318,(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R Z2086 u43 43),Z3445⟩,⟨Z343,Z1192,Z2339,Z3739⟩,⟨Z572,(R (R Z1472 u30 30) u61 61),Z2604,Z3897⟩,⟨(R u94 Z717 94),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨Z174,(R Z4097 u121 121),Z174,Z174⟩,Z1039,(R u98 Z2154 98),Z3505⟩,⟨(R Z404 u80 80),(R u96 Z1226 96),Z2367,Z3789⟩,⟨Z615,(R u63 Z1568 63),(R (R Z2697 u115 115) u124 124),Z3918⟩,⟨Z778,Z1903,(R (R Z3015 u121 121) u124 124),Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4135 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1075,Z2243,Z3578⟩,⟨(R u65 Z450 65),Z1288,(R u63 Z2398 63),Z3829⟩,⟨Z637,(R u98 Z1730 98),Z2757,(R Z3938 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1959 39),(R (R Z3224 u125 125) u128 128),Z4021⟩⟩,⟨⟨⟨Z306,Z4152,Z306,Z306⟩,Z1141,(R Z2300 u61 61),Z3641⟩,⟨Z517,Z1394,Z2488,Z3868⟩,⟨Z664,(R (R Z1795 u103 103) u115 115),Z2802,Z3957⟩,⟨Z924,Z2028,Z3327,(R Z4042 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4047 u91 91) u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z2054,Z3337⟩,⟨⟨(R u39 Z315 39),(R Z4157 u115 115),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1156,Z2320,Z3682⟩,⟨(R Z536 u43 43),Z1410,Z2541,Z3877⟩,⟨Z669,(R u34 Z1810 34),Z2872,Z3962⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),Z2117,Z3463⟩,⟨(R Z352 u103 103),Z1212,Z2345,Z3758⟩,⟨Z590,(R u96 (R u94 Z1528 94) 96),Z2647,Z3902⟩,⟨Z735,(R u39 Z1854 39),(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,Z1051,(R u123 (R u107 Z2206 107) 123),Z3536⟩,⟨(R u1 Z420 1),Z1236,Z2374,Z3801⟩,⟨Z620,(R u96 (R u94 Z1643 94) 96),(R (R Z2724 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨Z786,(R u34 Z1917 34),(R Z3093 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4140,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R u107 Z2258 107),Z3593⟩,⟨Z471,(R u94 (R u82 Z1319 82) 94),Z2450,Z3835⟩,⟨Z647,(R u98 Z1737 98),Z2776,Z3943⟩,⟨(R u82 Z902 82),(R (R u39 Z1979 39) u55 55),(R u63 Z3265 63),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R Z2060 u103 103),Z3392⟩,⟨⟨(R u39 Z320 39),Z4161,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨(R u107 Z545 107),(R u96 Z1437 96),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨(R Z694 u30 30),(R u98 Z1826 98),(R Z2884 u55 55),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u34 Z2128 34),Z3473⟩,⟨Z383,(R u96 Z1216 96),Z2356,Z3762⟩,⟨Z599,(R u96 (R u94 Z1538 94) 96),Z2656,Z3911⟩,⟨Z750,(R u39 Z1868 39),Z2966,Z3986⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,Z2223,Z3543⟩,⟨(R u1 Z426 1),Z1247,Z2379,Z3813⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨Z795,(R u98 Z1937 98),Z3194,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z249,Z4144,Z249,Z249⟩,(R u82 Z1115 82),Z2276,Z3613⟩,⟨Z498,(R u94 (R u82 Z1332 82) 94),Z2459,Z3858⟩,⟨Z654,(R u98 (R Z1745 u66 66) 98),Z2782,Z3948⟩,⟨(R u82 Z909 82),(R (R u39 Z1984 39) u55 55),(R u63 Z3270 63),(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R u18 Z983 18),Z2070,Z3424⟩,⟨⟨Z332,(R (R Z4165 u121 121) u124 124),Z332,Z332⟩,Z1185,Z2331,Z3733⟩,⟨(R Z559 u91 91),(R (R Z1469 u30 30) u61 61),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u94 Z705 94),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z1032,(R u98 Z2148 98),Z3493⟩,⟨(R Z400 u80 80),(R u96 Z1223 96),Z2361,Z3774⟩,⟨(R Z612 u80 80),(R u96 (R u94 Z1542 94) 96),Z2670,(R Z3915 u121 121)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1898,Z2977,Z3999⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1071,Z2240,Z3574⟩,⟨(R u65 Z443 65),Z1267,(R u63 (R u39 Z2390 39) 63),Z3826⟩,⟨Z632,(R u98 (R u65 Z1694 65) 98),Z2753,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R (R Z3201 u30 30) u61 61),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4148 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2287,Z3635⟩,⟨Z512,(R Z1364 u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3862⟩,⟨Z659,(R u39 Z1765 39),Z2793,Z3954⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2019 39),Z3319,(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4062 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R Z2088 u43 43),Z3456⟩,⟨(R Z348 u103 103),Z1198,Z2341,Z3741⟩,⟨Z573,(R Z1473 u61 61),(R (R Z2615 u55 55) u59 59),Z3898⟩,⟨(R Z719 u80 80),(R u98 Z1840 98),(R Z2911 u128 128),(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z175,(R Z4098 u121 121),Z175,Z175⟩,Z1043,(R u98 Z2157 98),Z3515⟩,⟨(R Z405 u80 80),Z1227,Z2368,Z3793⟩,⟨(R Z616 u80 80),(R u63 Z1569 63),Z2700,Z3919⟩,⟨Z779,(R u34 Z1906 34),Z3085,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4136,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u107 Z2250 107),Z3579⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u63 (R u39 Z2402 39) 63),Z3830⟩,⟨Z638,(R u98 Z1731 98),Z2762,Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1962 39),(R u63 Z3235 63),Z4024⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4153 u115 115),(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1151 u55 55),(R Z2302 u61 61),Z3644⟩,⟨Z518,Z1397,Z2499,Z3873⟩,⟨Z665,Z1799,Z2804,(R Z3958 u121 121)⟩,⟨Z926,Z2030,Z3328,(R Z4043 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
