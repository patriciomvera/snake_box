import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2537776 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101167352135830) (lf 128108608643271) (lf 3375485)) (node (lf 3422773267) (lf 1035945575865450695) (lf 1695919) (lf 3422773267)) (node (lf 12081004712) (lf 13893197967) (lf 2072701) (lf 12081004712)) (node (lf 11142112670088899674150) (lf 5973401673) (lf 3522875) (lf 11142112670088899674150))) (node (node (lf 13356032135) (lf 11584834534455804051482) (lf 136905372803273) (lf 133052584837166)) (node (lf 14228553877) (lf 15638143177) (lf 1990771) (lf 14228553877)) (node (lf 1035927981128999046) (lf 63227757764691) (lf 1056831) (lf 1035927981128999046)) (node (lf 7583703087) (lf 12765570287955624935450) (lf 3424599) (lf 7583703087))) (node (node (lf 11476787339) (lf 139100906021045) (lf 15906726059) (lf 1753174)) (node (lf 5972877321) (lf 129207314800843) (lf 66528306159669) (lf 5972877321)) (node (lf 58827831877675) (lf 1089990970954121427) (lf 3547567) (lf 58827831877675)) (node (lf 102816619602099) (lf 8389369933) (lf 3457383) (lf 102816619602099))) (node (node (lf 5301723143) (lf 47834058006599) (lf 139104396091565) (lf 128657491050586)) (node (lf 120409073868947) (lf 14832738507) (lf 2039929) (lf 120409073868947)) (node (lf 1053944579064422538) (lf 1761367) (lf 3457327) (lf 1053944579064422538)) (node (lf 12685090997) (lf 1859683) (lf 3359091) (lf 12685090997)))) (node (node (node (lf 9799024774) (lf 8120639543) (lf 15503777959) (lf 3359103)) (node (lf 14161191059) (lf 1035945575865442438) (lf 62129722695729) (lf 14161191059)) (node (lf 56628540203047) (lf 5436465229) (lf 14020102025498824769596) (lf 56628540203047)) (node (lf 11879702699) (lf 14564384981) (lf 3178821) (lf 11879702699))) (node (node (lf 11275411590) (lf 103916399648939) (lf 1080992019110232232) (lf 117659958689846)) (node (lf 5838921751) (lf 1663051) (lf 1666395641519816786) (lf 5838921751)) (node (lf 12416524455) (lf 63227757748243) (lf 8658067569) (lf 12416524455)) (node (lf 131953275027628) (lf 121510733373595) (lf 3359067) (lf 131953275027628))) (node (node (lf 13624500363) (lf 138551150198956) (lf 15772246187) (lf 1966192)) (node (lf 1261056277933637640) (lf 1053962173398221003) (lf 139104933028083) (lf 1261056277933637640)) (node (lf 58827831861259) (lf 1089990970954113170) (lf 3375385) (lf 58827831861259)) (node (lf 102816619585683) (lf 139103053766869) (lf 3391851) (lf 102816619585683))) (node (node (lf 13892706443) (lf 56630151012359) (lf 1080994218401956012) (lf 133056342933606)) (node (lf 1279072873453092876) (lf 14832738445) (lf 13872528070710125068344) (lf 1279072873453092876)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3326259) (lf 11879686315)) (node (lf 1499191) (lf 15705358563) (lf 3506547) (lf 1499191)))) (node (node (node (lf 4765048839) (lf 136901614297257) (lf 62129454243913) (lf 3473791)) (node (lf 12013756563) (lf 7047094345) (lf 13577380161132188991536) (lf 12013756563)) (node (lf 100616656707719) (lf 14027448525) (lf 139104664395965) (lf 100616656707719)) (node (lf 96218744414351) (lf 136903762043081) (lf 3408207) (lf 96218744414351))) (node (node (lf 1812062219) (lf 103366643826858) (lf 59930565173291) (lf 133053121708086)) (node (lf 14429642899) (lf 58829979639883) (lf 134706483585203) (lf 14429642899)) (node (lf 11879653513) (lf 133605092925651) (lf 3195139) (lf 11879653513)) (node (lf 63225610018867) (lf 120960977617050) (lf 3490139) (lf 63225610018867))) (node (node (lf 112711552835723) (lf 4228309039) (lf 62129722712141) (lf 117661569302606)) (node (lf 3959644171) (lf 1053962173398212746) (lf 139104664576181) (lf 3959644171)) (node (lf 102815948431499) (lf 14564368595) (lf 3178789) (lf 102815948431499)) (node (lf 837769598330101906) (lf 1135028616763703500) (lf 3342701) (lf 837769598330101906))) (node (node (lf 927837190347636870) (lf 113812943986823) (lf 1974503) (lf 133057014022256)) (node (lf 1269903) (lf 12322848423588720623686) (lf 136905641238713) (lf 1269903)) (node (lf 11879686285) (lf 118211661586583) (lf 3424567) (lf 11879686285)) (node (lf 11437233557518980268054) (lf 57731273482279) (lf 3408249) (lf 11437233557518980268054)))) (node (node (node (lf 11208351879) (lf 136351858458792) (lf 13282196222757367775272) (lf 117659421818926)) (node (lf 172051) (lf 15638012103) (lf 16175177937) (lf 172051)) (node (lf 127005338427527) (lf 16174948553) (lf 139104597278908) (lf 127005338427527)) (node (lf 792729753094504590) (lf 1794139) (lf 3539279) (lf 792729753094504590))) (node (node (lf 10403029131) (lf 1548349) (lf 1630362445917274154) (lf 126456320278586)) (node (lf 14429905047) (lf 129206509478091) (lf 134156727763122) (lf 14429905047)) (node (lf 15637749897) (lf 133605361377491) (lf 3416479) (lf 15637749897)) (node (lf 63225878470707) (lf 6241869909) (lf 3342691) (lf 63225878470707))) (node (node (lf 1171471) (lf 1745097) (lf 139104396091627) (lf 131955220676686)) (node (lf 14698111123) (lf 7315497035) (lf 1135043461982863540) (lf 14698111123)) (node (lf 129205167022219) (lf 16443449557) (lf 3309867) (lf 129205167022219)) (node (lf 93091568025198314593337364) (lf 1810649) (lf 3457393) (lf 93091568025198314593337364))) (node (node (lf 1225023080049508360) (lf 127008023109831) (lf 1925327) (lf 1225023080049508360)) (node (lf 160532187676712) (lf 114912858300615) (lf 136905574121656) (lf 160532187676712)) (node (lf 8707709976289488486540) (lf 118761685827734) (lf 3359035) (lf 8707709976289488486540)) (node (lf 101717107957911) (lf 1612345848116297766) (lf 3506553) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 15638257863) (lf 3391869)) (node (lf 5570256915) (lf 963883583378350214) (lf 1080992568866095278) (lf 5570256915)) (node (lf 1368103) (lf 13893165199) (lf 70926889492573) (lf 1368103)) (node (lf 11142112670088899674126) (lf 8120901719) (lf 3162431) (lf 11142112670088899674126))) (node (node (lf 7305658333200028598407) (lf 11584834534455803985946) (lf 136905372803241) (lf 102266795671606)) (node (lf 1237015) (lf 14564270217) (lf 64329148555315) (lf 1237015)) (node (lf 1035927981531652230) (lf 63228026200147) (lf 778303) (lf 1035927981531652230)) (node (lf 7583703085) (lf 12765570287405265141786) (lf 3473751) (lf 7583703085))) (node (node (lf 13624270987) (lf 139100906021037) (lf 130307900334251) (lf 1785946)) (node (lf 5973155849) (lf 120410416439435) (lf 68727329415253) (lf 5973155849)) (node (lf 32438747488267) (lf 981902380739747986) (lf 3383707) (lf 32438747488267)) (node (lf 100617462112403) (lf 14832853205) (lf 3506535) (lf 100617462112403))) (node (node (lf 5301985295) (lf 56630151028807) (lf 132507057627309) (lf 131956025983066)) (node (lf 120409073868939) (lf 15906480331) (lf 70926621024313) (lf 120409073868939)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3506479) (lf 1417261)) (node (lf 12416622741) (lf 63229100089443) (lf 3391859) (lf 12416622741)))) (node (node (node (lf 1105927) (lf 8120639541) (lf 1044962122311188646) (lf 3383707)) (node (lf 10403111059) (lf 1646665) (lf 70926084186193) (lf 10403111059)) (node (lf 56628003266567) (lf 5436465225) (lf 14020102025498287898684) (lf 56628003266567)) (node (lf 97318524477583) (lf 136903762043093) (lf 3293509) (lf 97318524477583))) (node (node (lf 13422895238) (lf 103916399648923) (lf 1117020816129196200) (lf 119858981978166)) (node (lf 47832446984211) (lf 50033081294923) (lf 1666395641519816754) (lf 47832446984211)) (node (lf 11342766217) (lf 63228026183699) (lf 8658034801) (lf 11342766217)) (node (lf 131953275027624) (lf 120410684874907) (lf 3391835) (lf 131953275027624))) (node (node (lf 7453250302387237781643) (lf 138551150149804) (lf 1062978719843958954) (lf 1982578)) (node (lf 1269787) (lf 981897982156300426) (lf 136905641320661) (lf 1269787)) (node (lf 10994520702001000833034) (lf 6241820755) (lf 3522841) (lf 10994520702001000833034)) (node (lf 133603213631667) (lf 139103053766861) (lf 3441003) (lf 133603213631667))) (node (node (lf 11745222791) (lf 56630687883271) (lf 1135037413930401964) (lf 131957099724906)) (node (lf 1279072875734843412) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 1279072875734843412)) (node (lf 12684992683) (lf 119311441748167) (lf 3424565) (lf 12684992683)) (node (lf 34638307680295) (lf 16242229475) (lf 3539315) (lf 34638307680295)))) (node (node (node (lf 9597689991) (lf 101717040857256) (lf 62129454243881) (lf 3506559)) (node (lf 14161240211) (lf 7047028745) (lf 13577312604388730732592) (lf 14161240211)) (node (lf 127005875314855) (lf 14027448521) (lf 139104127525053) (lf 127005875314855)) (node (lf 11745452199) (lf 16711885013) (lf 3440975) (lf 11745452199))) (node (node (lf 5033287691) (lf 103366643826842) (lf 59930564976683) (lf 136351656640566)) (node (lf 118209782145171) (lf 50033081278475) (lf 133605898215603) (lf 118209782145171)) (node (lf 15637815465) (lf 118211795902611) (lf 3293443) (lf 15637815465)) (node (lf 32439150206995) (lf 120960977551514) (lf 3539291) (lf 32439150206995))) (node (node (lf 11543879818) (lf 1432179320012849198) (lf 62129722712109) (lf 119860592590926)) (node (lf 6107127819) (lf 1679437) (lf 139104933028053) (lf 6107127819)) (node (lf 129205167038635) (lf 14832804051) (lf 3309861) (lf 129205167038635)) (node (lf 1089971177462849682) (lf 6376087639) (lf 3375473) (lf 1089971177462849682))) (node (node (lf 5435940877) (lf 127008023060679) (lf 1974479) (lf 5435940877)) (node (lf 1237135) (lf 12322848423588720623630) (lf 136905641107641) (lf 1237135)) (node (lf 15906250925) (lf 118761685926086) (lf 3473719) (lf 15906250925)) (node (lf 11437260579666835849238) (lf 57731273252903) (lf 3424633) (lf 11437260579666835849238)))) (node (node (node (lf 13355835527) (lf 1531963) (lf 136905372803303) (lf 119858445107246)) (node (lf 3556941843) (lf 14564335817) (lf 16175145169) (lf 3556941843)) (node (lf 127005875298439) (lf 1080978823360118984) (lf 139104060407996) (lf 127005875298439)) (node (lf 1450033) (lf 51133398212635) (lf 3342675) (lf 1450033))) (node (node (lf 11476770955) (lf 4094124085) (lf 1630361895557480490) (lf 128655343566906)) (node (lf 118209782145159) (lf 113813212455051) (lf 133605831098546) (lf 118209782145159)) (node (lf 8560118009301034123400) (lf 120410953375891) (lf 3449251) (lf 8560118009301034123400)) (node (lf 63225610002451) (lf 6241869901) (lf 3359079) (lf 63225610002451))) (node (node (lf 3154239499) (lf 1745101) (lf 139104127639757) (lf 133054732320846)) (node (lf 12550627467) (lf 6241787981) (lf 1117027414004367540) (lf 12550627467)) (node (lf 837765199746654346) (lf 14564368533) (lf 3359023) (lf 837765199746654346)) (node (lf 12416622771) (lf 1810641) (lf 3482023) (lf 12416622771))) (node (node (lf 1225023082331226120) (lf 118211393151111) (lf 1925295) (lf 1225023082331226120)) (node (lf 1417385) (lf 14027448523) (lf 136905573990584) (lf 1417385)) (node (lf 1433647) (lf 118211594469526) (lf 3391803) (lf 1433647)) (node (lf 101717107859607) (lf 1612345848116068390) (lf 3539321) (lf 101717107859607))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 15504007367) (lf 3416479)) (node (lf 82814444134824463330082835) (lf 1035941177416278150) (lf 1974385) (lf 82814444134824463330082835)) (node (lf 56628003282983) (lf 936862535504150670) (lf 14020102025498824900700) (lf 56628003282983)) (node (lf 11142112670088899641358) (lf 8120901717) (lf 3350935) (lf 11142112670088899641358))) (node (node (lf 1122313) (lf 11584825526706189451290) (lf 132506789159081) (lf 1490998)) (node (lf 5838659603) (lf 15638012041) (lf 64329148424243) (lf 5838659603)) (node (lf 1384489) (lf 63228026216531) (lf 210015311609918) (lf 1384489)) (node (lf 7583703081) (lf 121510733439179) (lf 3490135) (lf 7583703081))) (node (node (lf 11476885643) (lf 103916332548268) (lf 130307900137643) (lf 1884262)) (node (lf 1261038683465875464) (lf 129206509461643) (lf 68727329415221) (lf 1261038683465875464)) (node (lf 58827831894059) (lf 1089988771796639890) (lf 3522833) (lf 58827831894059)) (node (lf 133602945179827) (lf 14832853197) (lf 3309929) (lf 133602945179827))) (node (node (lf 43433863536651) (lf 56630687899719) (lf 139104127393965) (lf 133055537627226)) (node (lf 981886983751221386) (lf 15906513101) (lf 13872528070710125199448) (lf 981886983751221386)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3522863) (lf 7315234859)) (node (lf 16443187381) (lf 194621209395299) (lf 3424627) (lf 16443187381)))) (node (node (node (lf 1543626759) (lf 8120639529) (lf 1908841) (lf 3408255)) (node (lf 12013723795) (lf 5436416071) (lf 70926084153393) (lf 12013723795)) (node (lf 10847144912192706764806) (lf 7583965263) (lf 139104664527069) (lf 10847144912192706764806)) (node (lf 11879702695) (lf 14564384969) (lf 3342661) (lf 11879702695))) (node (node (lf 13423149193) (lf 102816351084699) (lf 1925227) (lf 126456051843126)) (node (lf 47832446984199) (lf 58829174317131) (lf 1666395641519685682) (lf 47832446984199)) (node (lf 15637749927) (lf 12470512453668838203410) (lf 3162371) (lf 15637749927)) (node (lf 131953275011240) (lf 120960977617098) (lf 3440987) (lf 131953275011240))) (node (node (lf 106507) (lf 4228341815) (lf 1941613) (lf 2031736)) (node (lf 3959644179) (lf 1053955576194228362) (lf 136905641320629) (lf 3959644179)) (node (lf 102816082665643) (lf 7852433491) (lf 3490077) (lf 102816082665643)) (node (lf 133602945163411) (lf 16980353237) (lf 3457387) (lf 133602945163411))) (node (node (lf 13892706439) (lf 118211393167559) (lf 1135039063399170220) (lf 133056611369066)) (node (lf 1279072875734843404) (lf 1695823) (lf 13872528070709319761976) (lf 1279072875734843404)) (node (lf 15906218155) (lf 119311441748119) (lf 3359031) (lf 15906218155)) (node (lf 11437260579666835947558) (lf 16242262243) (lf 3342709) (lf 11437260579666835947558)))) (node (node (node (lf 10134560903) (lf 136351858475188) (lf 66527500755017) (lf 3539327)) (node (lf 14161436819) (lf 14027399367) (lf 13577380161132188794928) (lf 14161436819)) (node (lf 100617059360903) (lf 16174948559) (lf 139104597410012) (lf 100617059360903)) (node (lf 11745452175) (lf 16711885001) (lf 3457359) (lf 11745452175))) (node (node (lf 2885902347) (lf 103366643761306) (lf 1630362445917470794) (lf 1523770)) (node (lf 12282159239) (lf 58829174300683) (lf 134156727894226) (lf 12282159239)) (node (lf 12416524425) (lf 133605361361107) (lf 3326211) (lf 12416524425)) (node (lf 63225475784723) (lf 120410617757850) (lf 3318163) (lf 63225475784723))) (node (node (lf 13691363466) (lf 178126521466952) (lf 68726792478765) (lf 126457662455886)) (node (lf 6107389979) (lf 5436448843) (lf 139104933028021) (lf 6107389979)) (node (lf 102816082649227) (lf 16443416787) (lf 3326245) (lf 102816082649227)) (node (lf 1089973376486105234) (lf 6376087631) (lf 3408241) (lf 1089973376486105234))) (node (node (lf 3288457225) (lf 118210990497927) (lf 1974447) (lf 3288457225)) (node (lf 10403111055) (lf 12322848423588720590862) (lf 136904835801273) (lf 10403111055)) (node (lf 12684992653) (lf 972895731106496662) (lf 3506487) (lf 12684992653)) (node (lf 11437260579116744491030) (lf 56631493189671) (lf 3449251) (lf 11437260579116744491030)))) (node (node (node (lf 11208417415) (lf 32439015923739) (lf 136904835915977) (lf 126455514972206)) (node (lf 434197) (lf 15638077641) (lf 132507057856721) (lf 434197)) (node (lf 819750800968704134) (lf 1728595) (lf 1139544861982818492) (lf 819750800968704134)) (node (lf 3288719405) (lf 12765570287955625001034) (lf 3359063) (lf 3288719405))) (node (node (lf 13624254603) (lf 4094124077) (lf 15906726115) (lf 131953878499386)) (node (lf 963870385950048390) (lf 129207314784459) (lf 2007157) (lf 963870385950048390)) (node (lf 1400875) (lf 133605092909203) (lf 3482023) (lf 1400875)) (node (lf 11289668611578937106450) (lf 8389369947) (lf 3408231) (lf 11289668611578937106450))) (node (node (lf 5301723147) (lf 14228750536) (lf 139104127639725) (lf 119861129461846)) (node (lf 14698111115) (lf 7315529805) (lf 1135041812513849524) (lf 14698111115)) (node (lf 1053937981860438154) (lf 16443482325) (lf 3408175) (lf 1053937981860438154)) (node (lf 12685058227) (lf 1777873) (lf 3506545) (lf 12685058227))) (node (node (lf 1204243) (lf 127007486173319) (lf 1892559) (lf 1204243)) (node (lf 1482921) (lf 14027448519) (lf 1121530463204868280) (lf 1482921)) (node (lf 34637770743847) (lf 1777753) (lf 3473723) (lf 34637770743847)) (node (lf 100617327796375) (lf 1612345298024710182) (lf 3187075) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 1515577) (lf 15504007335) (lf 3441021)) (node (lf 12013707411) (lf 1035945575462789254) (lf 70926084186217) (lf 12013707411)) (node (lf 56628540153895) (lf 1712209) (lf 14020102025498824900668) (lf 56628540153895)) (node (lf 11142112669538808283150) (lf 8120901705) (lf 3547567) (lf 11142112669538808283150))) (node (node (lf 73735) (lf 11584834533905444192282) (lf 136904835670185) (lf 113261912113206)) (node (lf 5838659591) (lf 8560262142083443769480) (lf 63228563054643) (lf 5838659591)) (node (lf 11879653543) (lf 50033618214931) (lf 8658067577) (lf 11879653543)) (node (lf 97318457409704) (lf 121510733439131) (lf 3539287) (lf 97318457409704))) (node (node (lf 13624369291) (lf 138551150198964) (lf 15772442795) (lf 1917034)) (node (lf 1261056275651919880) (lf 129207314768011) (lf 13724918087124272185396) (lf 1261056275651919880)) (node (lf 58827026554891) (lf 1089990970819895442) (lf 3522835) (lf 58827026554891)) (node (lf 133603213615283) (lf 16980353243) (lf 3359083) (lf 133603213615283))) (node (node (lf 11745222795) (lf 56630687948871) (lf 1135039063399415980) (lf 131956831289446)) (node (lf 6241345549) (lf 15906611405) (lf 13872528070710125199416) (lf 6241345549)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 3162419) (lf 7315365933)) (node (lf 16443220149) (lf 133606435250403) (lf 3473779) (lf 16443220149)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 66528037642343) (lf 3441023)) (node (lf 14161207443) (lf 4899528713) (lf 13577380161132188991568) (lf 14161207443)) (node (lf 100617059377319) (lf 7583965261) (lf 139104664527037) (lf 100617059377319)) (node (lf 11879702671) (lf 16711885015) (lf 3359055) (lf 11879702671))) (node (node (lf 1138699) (lf 846779546229620890) (lf 59930565173323) (lf 131953610063926)) (node (lf 12282159251) (lf 58829979623499) (lf 1666395090623021106) (lf 12282159251)) (node (lf 12416589993) (lf 120410953392339) (lf 3187075) (lf 12416589993)) (node (lf 1466419) (lf 990912328639266970) (lf 3473755) (lf 1466419))) (node (node (lf 368653) (lf 4228341807) (lf 68727060930667) (lf 2064508)) (node (lf 6107127827) (lf 1053962173263995018) (lf 139104664576213) (lf 6107127827)) (node (lf 96218878664843) (lf 7852499029) (lf 3522845) (lf 96218878664843)) (node (lf 133603213598867) (lf 16980353229) (lf 3506539) (lf 133603213598867))) (node (node (lf 13892968591) (lf 127007486189767) (lf 1974507) (lf 138554169589866)) (node (lf 1269911) (lf 52232104534087) (lf 136905641238745) (lf 1269911)) (node (lf 12685025453) (lf 119311441649815) (lf 3408183) (lf 12685025453)) (node (lf 11437260579666835947542) (lf 1892455) (lf 3375481) (lf 11437260579666835947542)))) (node (node (node (lf 10134610055) (lf 136351858475176) (lf 66527500754985) (lf 1425454)) (node (lf 7748434236364146507923) (lf 14564270279) (lf 13577380161131920359472) (lf 7748434236364146507923)) (node (lf 127005875364007) (lf 16174948557) (lf 139104597409980) (lf 127005875364007)) (node (lf 11745419407) (lf 1117012018962530504) (lf 3490127) (lf 11745419407))) (node (node (lf 9597722763) (lf 102816283967642) (lf 1630362445917470762) (lf 113262180548666)) (node (lf 14429642887) (lf 120410416455883) (lf 134156727894194) (lf 14429642887)) (node (lf 15637881001) (lf 120410819158163) (lf 3350935) (lf 15637881001)) (node (lf 32439284424723) (lf 1810525) (lf 3514795) (lf 32439284424723))) (node (node (lf 13691617421) (lf 1679561) (lf 13429788193594314162220) (lf 128656685744206)) (node (lf 12550627475) (lf 6241755211) (lf 136905641074869) (lf 12550627475)) (node (lf 129205167055019) (lf 14832836821) (lf 3211559) (lf 129205167055019)) (node (lf 7852171315) (lf 6376054863) (lf 3441009) (lf 7852171315))) (node (node (lf 5436219401) (lf 127007083520135) (lf 1925351) (lf 5436219401)) (node (lf 10335993998) (lf 12322848423038629232654) (lf 136905574121688) (lf 10335993998)) (node (lf 15906349229) (lf 118761685926038) (lf 3522871) (lf 15906349229)) (node (lf 101717107957927) (lf 1612345848116297798) (lf 3473785) (lf 101717107957927)))) (node (node (node (lf 13355901063) (lf 11584834534455804051498) (lf 136904835915945) (lf 128654538260526)) (node (lf 12080816274) (lf 14027399305) (lf 1085497268139327664) (lf 12080816274)) (node (lf 1035923583082487942) (lf 50033618231379) (lf 1056863) (lf 1035923583082487942)) (node (lf 3288719401) (lf 12765570287955625000986) (lf 3408215) (lf 3288719401))) (node (node (lf 10403045515) (lf 8389107771) (lf 15906726091) (lf 1687630)) (node (lf 5972877333) (lf 120410282221707) (lf 68727597867123) (lf 5972877333)) (node (lf 58827026571307) (lf 133605361344659) (lf 3514795) (lf 58827026571307)) (node (lf 11289920813158069854226) (lf 8389369941) (lf 3424615) (lf 11289920813158069854226))) (node (node (lf 3154239495) (lf 1630279) (lf 139104396091597) (lf 126458467762266)) (node (lf 14698373275) (lf 14027432139) (lf 1135043461982617780) (lf 14698373275)) (node (lf 1053944578930204810) (lf 9003002018649834406036) (lf 3440943) (lf 1053944578930204810)) (node (lf 16443154611) (lf 14765719760) (lf 3539313) (lf 16443154611))) (node (node (lf 5570224147) (lf 127008023044231) (lf 1892527) (lf 5570224147)) (node (lf 1482925) (lf 13893198023) (lf 136904768684216) (lf 1482925)) (node (lf 34637770711055) (lf 5973401685) (lf 3506491) (lf 34637770711055)) (node (lf 101167352135846) (lf 15638257891) (lf 3219847) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185a339c33906e5 0x97c1fb46758342 0x19e612f83728cef 0x16ea33dc675092d) (w 0x17d42af467d8c16 0x8ca340c5bf0cff 0x17d42f946838116 0x17cc2fa85d68d0b)) (q (w 0x1a26305855a8d0f 0x1492345c40f09c9 0x182429246138c26 0x1a3e2f7868d8a86) (w 0x17ba348c60b0bdd 0x182c2bc46938cfa 0x162c2da85528d2b 0x13a234bc25501f2))) (q (q (w 0x14f42e046998d1e 0x80234ec3fd0d37 0x1a3c345469f8252 0x1a46348856c8d43) (w 0x174a351c3390759 0x182630486a58c16 0x8d2353c1090301 0x1a242e946a9827a)) (q (w 0x1aae0e582308d13 0x19ea356c24f0c2d 0x5140c1467b881e 0x1ac60e780088d5f) (w 0x3da2b3c5fd0acd 0x79426f46b38172 0xa5414d83788d6b 0x84139811e8d6f)))) (q (q (q (w 0x1aee35285ba8d73 0x113c20783fb091e 0x1a1c24846bd8a4e 0x149c227840f09da) (w 0x1b0620483788d7f 0x145a361c1db03a1 0x193a362c16b02da 0x12e2363c643078e)) (q (w 0x150c30046c98992 0x1b362ed85948d97 0x158c2cbc5b70b2d 0x1b3e29d85708ac7) (w 0x15fa368c60b0b51 0x18142bd453f8a7e 0x14fe29f85b08da7 0x1492368c6d10c01))) (q (q (w 0xf3412e460f8c1e 0x14f42b046d5879e 0x1b6624086168daf 0x11c1d646db8c7e) (w 0x1b7e188825c8dbb 0x37400446e18c7e 0x1974372c0d90dc7 0x15b2373c3d507ae)) (q (w 0x17d42d046e98c16 0x1676305859c8b43 0x1bae24b85410bbd 0x14942b085db0c21) (w 0x1592376c1850ac3 0x169c0c286ef8a82 0x1bce2d085928de3 0x97237ac2f506ce))))) (q (q (q (q (w 0x181430146f78796 0x1bee2c482548df3 0x14de07c85370aa9 0x8da2aac4c909f5) (w 0x37c07b46fd8082 0x1c0619d83768dff 0x22381c0690011 0x1c1e06d870581ae)) (q (w 0x36c384c06701ed 0x1c0e381863e8e17 0x3da386c2510c2d 0x1b4c2b7470f80de) (w 0x1c460fa82210da7 0x8ca389c4c9096d 0x182c2c74715835e 0x16ae30285aa8e2f))) (q (q (w 0x1c6e1cf87198b3e 0xf7a38ec5270c99 0x108436a825d062e 0x13ec27f871f89a6) (w 0x1c8e26484f68e43 0x168a392c52b0c99 0x1ca61fd87278d36 0x61433fc67f0ae1)) (q (w 0x17d42c9472b83e6 0x1cbe16183ac8e5b 0x1cc633483250cbd 0x190c399c3250c95) (w 0x1cde20783fa8e6b 0x190406c83d30c85 0x18fa373c6e70e06 0xdda39cc6410dea)))) (q (q (q (w 0x14f42ec473b8666 0x1cf630585c68bb3 0x123c39fc68709d9 0x8fc0a282228e83) (w 0x85c07e82148e87 0x85e2fa85e4842b 0x92a305c60b0bc1 0x9ec011474583c2)) (q (w 0x1d2630585d28e8f 0x1d2e2f186050add 0x1b2e28486cb0bc1 0x147c0dc823f0956) (w 0x2dc05880088e9b 0x113c20787408e9f 0x78411947418a3e 0x1be42f8475183b6))) (q (q (w 0x19fc0f645f18a0a 0x148c0dc8145030e 0x8dc0b5815c8ea7 0x1b438387558466) (w 0x17f4296475780d2 0x3e400085510eb3 0x51e09f81470eb7 0x178a3aec2390465)) (q (w 0x182c2f7475f8c0a 0x12ac3a581ee8c17 0x5140c347618a46 0x1d5e0e487568ec7) (w 0x148c255874b03e9 0x178c30285bc8ecb 0x14bc29680008b7b 0x2d405780088a5b)))))) (q (q (q (q (q (w 0x178e37c85d48a5f 0x157c0648075030d 0x15c42a1853b0a92 0x8241c181f30ada) (w 0x13b22a4c0a90a46 0x1572348c1f30d22 0x1da62bd87678c0a 0x1aa23b5c0df0761)) (q (w 0x4240f946a98472 0x15062a085808edb 0xff22c0c4bf0a11 0x1a54300476f8212) (w 0x1a2634481848d2b 0x163a3b8c40f09d9 0x12f428a458f8d4a 0x1cfe39f84968d4b))) (q (q (w 0xed237bc3c90ded 0xd6426d47738dca 0x1dde0ef85188eeb 0x1de6254844d0d49) (w 0xec23bdc3a70469 0x176c2e6477d81c2 0x14523c0c57d0eff 0x136a3c1c51b03ce)) (q (w 0x1e1628d851503ce 0x10e23c3c1b90441 0x1e041114789828a 0x17223c5c1450872) (w 0x12f428b478d8c0a 0x88c3c084368f1f 0x1e461aa83448f03 0x17962f285f50b95)))) (q (q (q (w 0x10ea3c9c4a9086a 0x87a2f2c4a90bca 0x1d9c2e447958a82 0x1e5e06f82368ecf) (w 0x146a3ccc10903d9 0x12f4274479b86ba 0x1e7e18a83de8f3b 0x1dc23d0c06f0c2d)) (q (w 0x113c28547a38a3e 0xedc363823f0f4b 0x24c37147a78a3e 0x18fa371c3ad0766) (w 0x19041eb87a988f2 0x254047869e8f57 0x11f41da8123023e 0xc1403786e70e06))) (q (q (w 0xf0c1e2825d0626 0x190c1eb863f0dc6 0x13da373c64107a6 0x19ec24b864d081a) (w 0x156c2a185d30f5b 0x18d41aa81450302 0xf6c06f8675075a 0x1924322825d07ba)) (q (w 0xc1c189831101ee 0x11cc240847d0db6 0x1b9c036801d060a 0x18fc08185230a3e) (w 0x19041e9864307ae 0xc0c373c7ab0c8e 0x1ebe32083d70c7e 0x13fc3d8c4df096d))))) (q (q (q (q (w 0x7f40fd80fd068a 0x3dc091811f011e 0xf1c1da87af0902 0x9bc1f482970532) (w 0xecc1e183c504ba 0xf4c32180210dca 0x1b9c32083d70c7e 0x113c32746e78f56)) (q (w 0x1ece104864c8f5f 0x8fc226851b0c9d 0x1ed611184390472 0x157429c857b0b92) (w 0x192433a81450302 0x18d423984810db6 0x3dc06583a901be 0xf5c31f81030a46))) (q (q (w 0x191c32083d30c86 0x7437382a90f56 0x120423e81228f57 0x2407b80af0f6f) (w 0x1b9c16187ab0dca 0xf4c32183d70c7e 0xf5c31f83010c82 0x3da373c6e70c82)) (q (w 0x2823d5c06d003a 0x28604b81e306b6 0xddc136838904b9 0xbfc1bd41e386f6) (w 0x3dc02380090126 0xd6e37380b90602 0xddc3dcc2970509 0xcec08b87bb86f6)))) (q (q (q (w 0x3dc021800900e2 0xf5432180b90dca 0xd6e1ad86e70c7e 0x1ef61c6826d06f1) (w 0xd4c1ef82f906f1 0x1ef40f1825d06a2 0x12dc0f2821883c7 0x1eac07281cb0402)) (q (w 0xadc15c834707d2 0x44408d80050006 0xd441c6825d071e 0x1b9c010837906f6) (w 0x3da17cc35b003a 0xf5432187bf8756 0x1f0417c863e8f83 0x6400e802106f6))) (q (q (w 0x1b8217cc6e706b6 0xbe417683050d6e 0xde41bd83510032 0xd6e00e86e70042) (w 0x16fc21d82ef07f9 0x157c29c853b0b92 0xf8c0a281870aba 0x1a2433d42ef8a46)) (q (w 0x11bc324830d0cea 0x18d403182ef0c8e 0xce406f864d0c96 0xf5432180f7071e) (w 0x191430b835b0c7e 0x46c08a837906f6 0x147c00c801d0042 0xd6e37381030a46))))))) (q (q (q (q (q (q (w 0x10407d846d0895 0xfac0cb846f0d72 0x9741bc86c10012 0xf141ec833b0672) (w 0x1b8c1da83c706a6 0xed2344c6e501ee 0xf6436046b98672 0x113c24a47c18dc6)) (q (w 0xbbc3e086448f87 0x3dc02c81030c2e 0x192c05c86890c8e 0x190c1ad86e50d72) (w 0xbbe37382f907aa 0xebc344c3d906ed 0x47c07d824a8f8b 0x1b8c3e081c1078e))) (q (q (w 0xbbc31a8237046a 0xcec004804100ce 0x2e437280f70f8a 0xbe437383d50c86) (w 0x17d42df42ef86b6 0xdec18180f685f3 0x1b9c05c82ef0c7e 0x1a7e34f811e8f83)) (q (w 0x5140c0868107f5 0x19243238675081e 0x11cc24084790db6 0x19343e087070c6a) (w 0x97c13c838f0c8a 0x40c291837b06ee 0x2e4177863f06b6 0x1da411346818dce)))) (q (q (q (w 0x191c33a81450302 0x6bc23984790c92 0x185c08f81290402 0x32c31f81030a46) (w 0xbbc1ad87070c6a 0x18fc24086e70172 0xbbc31f847d05de 0x4a423e811e8f83)) (q (w 0x1c0c03780950402 0x2e434087c101ee 0xbbc31f835b0dce 0x18fc18986e085df) (w 0x1a061e283b286b7 0xeb2370c3c504b9 0x120409147c1878a 0xe241b982790f8b))) (q (q (w 0x1b9c17782ed06b6 0x7401083748f8f 0x1b9c1ad83890f8e 0x841bd47c785da) (w 0xd5c12e47c9803a 0x1f361f183fc8f97 0x1f3e23e82ef0f89 0x1f4600c80210609)) (q (w 0xeb23e3c7c70f9e 0x74010837507b2 0x18fc1ea86430ee6 0x1c0a3b9c6e70f8e) (w 0xde2381c63f00da 0x1edc00e87c78042 0xe2432183d50c7e 0x1dcc17786e7065e))))) (q (q (q (q (w 0x11f43e887c48f9f 0x1f3c177863f06b6 0x48407d80568f8b 0x19c0c9847f0096) (w 0x1caa0c9c3c50dca 0x1924104867500c6 0x28c27e83190c9a 0x4ac1bc84dd054e)) (q (w 0x9cc07e8129025a 0x64c30b8123023a 0xf141e3825d071a 0x40c29186e30012) (w 0xcec3e782ef0c4a 0x1f141ea86430672 0x193a095c6e70ee6 0x12f425f82390a32))) (q (q (w 0x17bc2bd84e90442 0x15b42b785430a72 0x37c31a81b903da 0x8241e283b30196) (w 0xe3c1c6864d04ba 0x40c291851f06fa 0x192c3e782ef0c4a 0x1f141ea86430672)) (q (w 0x841bc86e70ee6 0x4ae373812b003a 0x19320c9c6890761 0x15be25e84bf09ee) (w 0xf7c363830d0d79 0x191c32484ff0c9a 0x11ec23a812907aa 0x18fc14b82950532)))) (q (q (q (w 0x191414281230242 0xbbc081840905fe 0x48e010825f0256 0xec2344c29706ed) (w 0x2c41bd46bd85c2 0x1cae09186e70676 0xf543b9c7b70c7d 0x24177872b0c86)) (q (w 0x1ede09580430e57 0x1d4a3e2c0d901ed 0x8dc32686350412 0x3f409481d309fe) (w 0x40c30b811d00c6 0x12400382ef0c4a 0x1cac1638647008e 0xdcc19c864b0256))) (q (q (w 0x1b9c1ea86430246 0x193c25f8764823b 0x18d4122851d0372 0x13fc11b864d09b6) (w 0x3f4094846903a6 0x191409083e301f6 0xa7418c811d08fe 0xe9419c864b07be)) (q (w 0x191c07b80a306e6 0xf54321838d058e 0x1c09186250206 0x12412c8257008e) (w 0xbbc3db812b0e56 0x47617787730dce 0xdca0d6c0ff0359 0xafc12e832f0712)))))) (q (q (q (q (q (w 0x48c37383d50c86 0x1dcc095872b023a 0x10c4248411d85de 0x175c218c18107f2) (w 0x150c29d855b0b76 0x1e8c2f785f30a3b 0x1934104840f0cea 0x1924323837d071e)) (q (w 0x11cc23c83790c8a 0xbb423e86db0902 0x1b9c08185230a3e 0x7409182ef0c4a) (w 0x1efc3e44123823a 0x7400c812b0dce 0x18fc1ea8643023a 0x171c3da411d8246))) (q (q (w 0x972091c5230af2 0xf7a095c3590546 0x1b94011812b05f6 0x88c11c851905fe) (w 0x17341d4853d0afa 0xb8c21c82cd059e 0xaa408e8523089a 0xbbe32380470196)) (q (w 0x11c16f82fb0599 0x4ac01186e48dcf 0x4ae023811d059e 0xf4c049837b0c81) (w 0x1452395c64301ca 0xea437383df0256 0x19041eb863f056e 0x11c39583ab06f6)))) (q (q (q (w 0x11c17f82cc8257 0x5bc24f86488dcf 0x914322868b081a 0xdf432685ef09ca) (w 0x150c25e81e704fe 0x146c37283df071e 0xf5c32081230a2a 0xb7c17f863f05a2)) (q (w 0xbbc09586e705c2 0x32c154851f0c8e 0x190a095c635008e 0xae415e863f07aa) (w 0xe241c6825c8573 0xeac320837705df 0x11c31f82cb07ae 0xf4c0f186408dcf))) (q (q (w 0xae437382c10c86 0x11c24082cc83c7 0x5bc12246e783c6 0x145428d81e70332) (w 0x185c37382e105c6 0x474095813d028a 0x4ae31a81e30c8e 0x81c10482030c49)) (q (w 0x1d0618687408ea7 0x13b40c383f10875 0x14f42f7855d0b9a 0x15ec2be85430a72) (w 0x18c0a282230246 0x1d0432484750c2e 0xdf432686450ea6 0xf7c1bd838f04fe))))) (q (q (q (q (w 0xf5c1d586410dca 0x148c28f863f05a2 0x11c06582a9023a 0xb8411f81e30c8e) (w 0xbfc395474185be 0x18d40238741056e 0x192217fc12b0c9e 0x10e4227872b88e6)) (q (w 0x88c2be853d0b9a 0xb343738617028a 0x4ac327823f05fe 0x11c06582a90a46) (w 0x4ae31a81e30c8e 0xb4217fc27b06f5 0x1472373c04701be 0x18942f785f30212))) (q (q (w 0x80c20787a30cea 0x11cc09a86450c92 0x1d4c23e86db0902 0xe3c3a3864d005a) (w 0x19041ef870706fa 0xf4c12b82e105be 0xbb406f8643059e 0x78c323812b0dce)) (q (w 0x11c08e85230a3e 0xb7c14a825c8257 0x3da0f1c3df06f2 0x19fc0c0412b8256) (w 0x148c104854903e6 0xe5412e451d8152 0x4aa33fc3510a93 0x42428e43018602)))) (q (q (q (w 0xc3433a873e8a3b 0x11c42058649081a 0x862373c11d0a3e 0x80c125873f81f6) (w 0x7743ba81d30a2a 0x51431a8237046a 0x14543274741827a 0x1d042f284bd097e)) (q (w 0x1d4c373864507c6 0x1ac32383ed0c2e 0x2417182b90c9a 0xdf4177838f0c96) (w 0xce41d5833b074a 0x4741bd8379063a 0x190c09580430552 0x18fc1eb864107aa))) (q (q (w 0x1af417742b98602 0x1b94004833b06ee 0x4ac02182b90036 0xf5c32083d50c86) (w 0xde2095c3010c7e 0x182c25642b985de 0x193c0dc84bf09d2 0x1dd410185190c4a)) (q (w 0x3ec07e8135048a 0x8c3a98635005a 0x147c1d986e301be 0xdf4325812b023a) (w 0xc0612b831d0c9a 0x179609580f10765 0xc02305c1450c69 0xae41bc838f0bca)))))))) (q (q (q (q (q (q (q (w 0xc0609583ad0672 0x80c326851d0c49 0xd5409a813909fa 0xf74189835b005a) (w 0x8c31a8305028a 0x191432380df00da 0x1b6c23c83b30dc6 0xf5c31f83ad08fa)) (q (w 0x4ac08e83010c82 0xc1418882b88273 0x1e8c34983f88603 0x19341048109081e) (w 0xdf41c7862507c6 0xf7c10286490c8e 0x11f4322847308f2 0xccc19e835b0c96))) (q (q (w 0x185c381811d012a 0xf4c320830100de 0x190c1ea863f0256 0xf4c320837b0272) (w 0x1afa09cc1390c86 0x193432787530cea 0xdf4177838f079e 0x11e41bc86490c8e)) (q (w 0x11f4322848108e6 0xc0609c811d0c7e 0xf5432183c50571 0x51a15cc1390602) (w 0xff420984c504d6 0x16fc2488505086e 0x14ec2e986010b92 0x15742af85430a72)))) (q (q (q (w 0xf8c08481850ab6 0xcfc102864b0c4a 0xed42278675012a 0x36432286490c8e) (w 0x11f4239847900fa 0x120402c87a10e06 0x1b1c1e1835b060a 0xf5c1e9863f0c86)) (q (w 0x4e41db82b90c82 0x4ac08e85230a3e 0x13fc0f284dc80fb 0x104004413989ee) (w 0x8cc11a801b012a 0x18d406f83b501ee 0x1c0a15cc239047e 0xcfc07b864107ae))) (q (q (w 0x18fa180c3a70672 0x1b94320827107ae 0xa5c09583b506ee 0x1bf4004433380fa) (w 0x19040dc833b0c6a 0x12b40d782050c4a 0xf5c30085430bc2 0xc0c2b7863f0a12)) (q (w 0xc0407b864b0036 0xae4199831d074e 0xf1412e82970532 0x147c1db86c70786) (w 0x190c03e812b023a 0x6041f884368573 0x15742e683018922 0x150c29c853d0ba6))))) (q (q (q (q (w 0x88c2bc857b0afa 0x148c28f823f089e 0x7741224333828a 0x145428c84b708ca) (w 0x19d4199864f0992 0x1914324864707d2 0x18d4240847308f2 0x18fc36d839704fa)) (q (w 0xd141eb86e301be 0xd441b5825d0c82 0xeb40658093052e 0x4ac15c83b307be) (w 0xeb213ec64300fa 0xf0c37042b98256 0x18fc181807c89fb 0x10bc248451d87aa))) (q (q (w 0x16ec09185d707ee 0x17bc2f985430a76 0x103c3d18675028a 0x1c1c32486470c6a) (w 0x3dc23984790196 0xe3c32687530a3a 0x47428f83df06fa 0x185c03e827b04be)) (q (w 0x18fc23e86450902 0x9f41e9864107aa 0xf54181863e8247 0xcca28ec07d04fa) (w 0x191c31a83338cea 0x11e406587070c92 0x193c28e80f708e6 0x185c32281230daa)))) (q (q (q (w 0x120423e87bd04f6 0xf541e9863f0c82 0x13a2091c07d04fa 0x147625f827d8706) (w 0x6a2199c3330c2d 0x1eb20d4c1ab01f6 0x4ea0d5c6750a3e 0xbf403e4579881a)) (q (w 0x1e022e4c63f0246 0x10342b745e58a46 0x16ec2f083f70952 0x66c24a85d30a86) (w 0x113c2f2813d0332 0xf8c08e851f047e 0x5bc0b581988bcb 0x145428d81e7048a))) (q (q (w 0x191c24185e50c9e 0x19243228635023a 0x150c2e981aa8bcb 0x146c2ad84dd0357) (w 0x18c07f816b0306 0x185c33a813d02b6 0x19242f2847b0896 0xfac12e82e5062e)) (q (w 0xce41b5832f0c96 0x9fc32282b9063a 0x37437280df0036 0x97c09585230196) (w 0x1f40918295060e 0x19041ea864305da 0x190c1d985c907ae 0xf6c09585c907aa)))))) (q (q (q (q (q (w 0x1c0c182407d8246 0x9b41b9808f074a 0x97403e82ed0626 0x48e1e282ef0786) (w 0x4ae31a81af046d 0x1f4051874d0ec2 0xae61f1864682b7 0x3cc03e45c98c8a)) (q (w 0x8fc36584ac8bcb 0x19222f9c51f0372 0x113c322869388e2 0x8d40ac864707c6) (w 0x147c28485050472 0x19140d086928d7f 0x185c1f180630306 0x4f40ac81550c8e))) (q (q (w 0x178425681af046e 0x1afc30085430ab6 0x1a4e29185f30c6a 0x191c2b6847b0355) (w 0x81c1f1830d03de 0x108427d86450c92 0x15bc251864d083a 0x148c34984bd097e)) (q (w 0x7ba0d5c07d0146 0x6e411f821f0da6 0x8cc0258635027a 0x3fc0f081db00ae) (w 0x13ec21382070426 0x12f425f856f0c9a 0x189403e80a30a46 0x82427d864c8947)))) (q (q (q (w 0x74c3b081df03b6 0x142411c8233035e 0x18d42f085430c02 0x6ac25185f30952) (w 0x189403e80a30a3e 0xe9419c85e50c96 0xe6436383b7063a 0xf1417783c304ba)) (q (w 0x1d3c06e80b90162 0x48e03e81230c7e 0x12416382b902b5 0x4e43268209076a) (w 0x1b1c1db864b0ade 0x3741e383c30732 0x92c07d821282b7 0x74426f823509fe))) (q (q (w 0xfa425d84b503be 0x56c35c8049058e 0xdcc14c82730c8a 0x2c431280dd0246) (w 0x97417780b90e9e 0x1f41e183c7078a 0xec4023874e8247 0x48c03e8339075a)) (q (w 0x6ae3a7807c82b7 0x6ac36e81230761 0x1d2424a41ab8246 0x147c2b7844f0952) (w 0x128e09782128573 0x193428a84ff09aa 0x125c24a840f089a 0x10d22f2c19b0a3e))))) (q (q (q (q (w 0x150c2e385e10ef2 0xae432785e50ba6 0x47424181990336 0x19141f18649060e) (w 0xa7418c840b0c8e 0xfb405c83df023a 0x12402182c704ba 0xecc15482c3057e)) (q (w 0x56c325812301ba 0x1f41b68371063a 0x1f43a781ab065e 0x7cc37485d28247) (w 0x12f427b415b8922 0x124428281ab881a 0xae628f85d30c02 0xfec103840d09fd))) (q (q (w 0x150c2b685bb03e6 0x56a2ddc5230572 0x16ec3268209081e 0x19243238675089e) (w 0x120423984790212 0x191436a864f0db6 0x147c12f827904da 0x2e431280a30a46)) (q (w 0x18fc03e83df076e 0x56e091864307aa 0x174c2af85c10861 0x15cc2a1853b0a7a) (w 0x103c0f9856d0ae2 0x424291851f0412 0x14ee0ed82128863 0x13dc27d84b7084e)))) (q (q (q (w 0x19d4218864d0992 0x191c1f486450c92 0x11cc1a383d104ba 0xb1436d847d0902) (w 0xdcc182835305c2 0x18fc05183df02b6 0x2c41ea87030e9e 0x48c32180b90c4a)) (q (w 0xaec182415b80fa 0x18fc0ad836f05de 0x2c41ea87030e9e 0x56e03e81230c86) (w 0x13dc27d81370851 0x191c218864d0577 0x11f423c81a10c8a 0x28c1b983550db6))) (q (q (w 0xc4c03e80b90c4a 0xc54324835b0712 0x190c1ea863f02b6 0x18fc0ad82fd0246) (w 0x48e091864307aa 0x4aa0adc0ef00f9 0x6040fa813d028a 0xae42a1855b0ada)) (q (w 0x113c33a84310c9a 0x191432483d90212 0x1b6c23e848108e6 0xb0432380a30a46) (w 0x18fc161852f0c4a 0x56c03e864307ae 0x19041e986c7076e 0x190c0ad83b10246))))))) (q (q (q (q (q (q (w 0x4ae091864107a6 0x19320adc77f0871 0x192433f86750862 0x120423983df0c8a) (w 0x28c17d86db08fa 0x18941608647056e 0xf5c31f82c30a5e 0x190c09583a500fa)) (q (w 0x4ae091864107a6 0x190c36380ef0765 0x192419986468573 0x11cc23c86350c8a) (w 0x32c06f847d0902 0xae4321863f0766 0x19041eb83d30256 0xc02160c07d0246))) (q (q (w 0x14e42ad85c70baa 0x51430086030a86 0x185c291851f0f4e 0xf5c31f83d30902) (w 0x1d12162c1230c82 0x8dc11981ff02a2 0x2f416286350396 0x1924323844f0cea)) (q (w 0x11cc23c80090c8a 0x1c0c182801f04de 0x47404783a7068a 0x97403e82b90a02) (w 0xf0c1ad8481078a 0x18fc1e986430582 0x4ac091864107ae 0x3d400f8304823b)))) (q (q (q (w 0x4741da40f58dca 0xb041e1835b01ea 0x190c1eb863f00fa 0x4ac091864107a6) (w 0x3d618986de80fb 0x47a08ec6eb0ac9 0x1a7c10241238252 0x150c300850a8257)) (q (w 0x43ac85888573 0x11ec1f442c184aa 0x137a17ec47f058b 0x972180c51103ce) (w 0x72c10243338632 0x10c60e582368787 0x145228fc2390a35 0x109c27b453986b2))) (q (q (w 0x14440f3824a8a7b 0x156e04780bc8a87 0xa0a2b2c3b50d72 0x4a4080456d852e) (w 0xf2c15e83b28ae3 0x16ee1ae84b48b13 0x13da2e0c3c70a31 0x13ea2e3c4270722)) (q (w 0xdea2f0c4f7026e 0x1af41da45e58d12 0x19fe0e584ba8be7 0x1832344c4bf0d31) (w 0x14941ce86938b56 0xaac15982c08d7b 0x1b2e1c783768d7f 0xec41d680470599))))) (q (q (q (q (w 0x77c25884da8da7 0x1b7e173846a8dbb 0x12ba370c0df0465 0x16a210ec43b043a) (w 0x10d215cc39d0572 0xc7c16045a9889e 0xe4c2a4431f864e 0xc5e18b8332864f)) (q (w 0xcce2e685db0b5d 0xac42a4c43b073a 0x77c0f382308b9b 0x1b9e13c837a8dc7) (w 0x16c425485b70bd1 0x1d060e584b68dd7 0x14923a2c1590861 0x181430647478c1a))) (q (q (w 0x1414301c5250c06 0x16362c682548c1b 0x3da3a6c30707bd 0x1844292475980d2) (w 0xfda2edc5db0c23 0x16dc2d246bb8d76 0x1d8618d83de8b4b 0x149411385410c29)) (q (w 0x15de2c385768ecb 0x1dce29281ef0c2a 0x1de61b9801f06ed 0x1e063bc828506e5) (w 0xf7a3d0c38f0575 0x7408f47a3871e 0x1eb60ff82010f4f 0x7fc10080fd0f4d)))) (q (q (q (w 0xb9c17283de8f4f 0x1ede186848e8f6b 0xfda304c6090a49 0x23c10047bf881e) (w 0x1f4e206848e8f9f 0x15ee2bd86050e8d 0x79c11946058446 0x1f5e20d84f68fab)) (q (w 0x14523ecc35509ed 0x13cc10047db8992 0x1f0615e87c08fbb 0x14123efc12d0851) (w 0x162c12a47e1897a 0x12ec0ef84de84ab 0xe3c3c0458b896a 0x16c62db85b08fc7))) (q (q (w 0x16523f2c0e30769 0x96c18d45958bb6 0x1f9e1e685148bb7 0x1e022bdc57b0441) (w 0x1cb42df47e98712 0x1cb626787e68b7f 0x1a4e2928693073d 0x1b5428a47eb81aa)) (q (w 0x1fbe13382f08fdb 0x3da3f8c27906e5 0x44410247f380e2 0xc061ae83008feb) (w 0x1c42345c52b0d15 0x1f439c4711849a 0x14ce29980008e73 0x229ac5350001)))))) (q (q (q (q (q (w 0x151c04240018a62 0x14c62a880f8810b 0x76207cc55301f1 0x160c12941d98ad6) (w 0x149630a852484a7 0x15320ecc5f503b1 0x161c2a245478b6e 0x152e2c3854a8a8b)) (q (w 0x2122a6c5870a9d 0x17f412940858b0e 0x62ff800084a7 0x952299c5b50a65) (w 0x16142b442558b6a 0x14d62c285348a9f 0x1d0a2a8c3550db9 0x14ac33d4553849e))) (q (q (w 0x15ae03787568ad3 0x1fba2c1c2e107bd 0x126c27b45858562 0x16d62d585908b0f) (w 0x141a2dbc3e90969 0x6c14245f58d2a 0x17fe00c82048bfb 0x1af230ac0d5073d)) (q (w 0x25425b467b8562 0x105c34b46958686 0x1140ae46bd882a 0x14047812a8dbb) (w 0x1d5e0b5824a8e87 0x1fbe00380930ea9 0xeca3fbc6090929 0x1fee06f87f9857e)))) (q (q (q (w 0xbda3fec68509d9 0xd4c2dd47ff8de6 0x12dc1aa84ba8b77 0x200e38c83a29003) (w 0x11a2402c4710635 0x202628c880782ee 0x1b441d0480b8fce 0xef406a850b0da3)) (q (w 0x1824247480d847e 0x20460478342901f 0x5722cac59505e5 0x178c28348138082) (w 0xc7425c4815892a 0x1fde22787f6902f 0xec240cc12703fd 0x1d5240dc0cb063a))) (q (q (w 0xb7c1d6481d8396 0x207e1e287a30672 0x164a410c27f06f5 0xbd2411c4a9042e) (w 0xe72412c06104d2 0x1c641b248278b6a 0x16c41cf4829873e 0x16c42ee482b8bd2)) (q (w 0xae22eec48f073a 0x170a416c44f0562 0x99c1fb839d0b62 0x10bc282482f8562) (w 0x20c637c839d0952 0xbc2419c6cd05ed 0x171241ac48f0b1e 0x11c43c045c584aa))))) (q (q (q (q (w 0x10d43bf85a2906f 0xac413383e306c6 0x37c1d94839864a 0x20f604580089077) (w 0x1b4c41fc49b0fb1 0x202640485149083 0x2543a1484389a6 0x1c5606587148e87)) (q (w 0xe72422c2170b59 0x6c1bd46eb8dd6 0x174629b85d0908f 0x14e63c283570a71) (w 0x1412424c6f90a09 0xc741b9484b889e 0xd1a426c39d04be 0x213e1bc8373011e))) (q (q (w 0x214626783310969 0xbc2268c4d1096d 0x14d216bc2db05ae 0xbd41788033001a) (w 0xd9c03f832d0b36 0xb8c166400d86c6 0x2ec41040338086 0xb6e12f837880ff)) (q (w 0x212a196c27306e5 0xb1c1d9459b897e 0x8dc121815c9043 0x137c35a87a690a7) (w 0x215613f83788f4f 0x8d442bc1dd03a5 0x7ba42dc23710b3 0x24c1a2485d835e)))) (q (q (q (w 0xaf43e0885f8766 0xd8a430c25b078a 0x2543f7486384ce 0x213a432c3450fdf) (w 0x213a433c259052a 0xf42434c25904e6 0x12b2435c25704b2 0x117c3c2486d863a)) (q (w 0x21c616683b290df 0x1b4c1a280070126 0x21d60e581fe90e7 0x215243bc30d0ad1) (w 0x9d41bc4879816e 0x10662e2841890f7 0x14522e2c58f0929 0x76c0ea487d88be))) (q (q (w 0x46c43fc2050406 0xdf427d4881816a 0x972442c2071107 0x21521c5c3910716) (w 0xd7409c48878176 0x96421081389113 0x217e42f83ac9117 0x223622e82430a35)) (q (w 0x223e26a82410a31 0x8c411a809103a5 0x224e23b83ea9123 0x225630782170951) (w 0x13ea44bc1c90409 0x79c26e4899841e 0x227610884fe9137 0x3f426e489f883e))))))))) (q (q (q (q (q (q (q (q (w 0xc9443148a18852 0x228e1dc82c090c7 0x22623eec7dd096d 0x54c1184899899a) (w 0xcfc25d48a58396 0x22a637b87da914f 0xeb2455c1770a31 0x1f6a456c2e705c6)) (q (w 0x22b41c548af8796 0x72c11948b18672 0xe2c45888ae9167 0x22c606f8234915f) (w 0x12d245ac4610a2d 0x72c3d646958d2a 0x22e615b885e916f 0x22ee12c84d30575))) (q (q (w 0x1e12421c84304b9 0x213a45ec25d08b6 0xfe245fc25904da 0x1f2a083c417020e) (w 0x16c41d0441785c2 0x113c3f048c18c26 0xcf405983768fc3 0x231619e83769187)) (q (w 0x13da463c1cf046d 0xcdc1d848c9883a 0x5260a4843a866f 0x1fc2465c351068d) (w 0x9e613c8379011e 0x21ba3f8c5a50bd1 0xb94403486f84b6 0x11a2172c5190a2a)))) (q (q (q (w 0xc941b2480784b6 0x233e1928362919b 0xda2468c40f092d 0x88a469c39d0e32) (w 0xf1445c453f8a7e 0xe3c1e2885e9173 0x1b5445e48d5864e 0x235e28684f6917b)) (q (w 0x13ea347c68f09d9 0x209c2c248d989aa 0x165c2e748db8562 0x237e2bb81f291bb) (w 0x1372470c311064d 0x79c27c48e386b2 0x2056290881491cb 0x8da473c27b06f1))) (q (q (w 0x37c1da48e982b2 0x8d40ee823691d7 0xd641a884b491db 0x23be1a8834286b3) (w 0x1c6e46783250e35 0x23c61d980930759 0x218a408c3511021 0x218a3ffc2670ffe)) (q (w 0xd8a401c3251006 0x1ff238cc3a30e32 0x161400647fd881e 0x23ce2ce871707ae) (w 0x23d60b781730a35 0x23de0e384cd096d 0x23e611a80910461 0xec247dc1350059))))) (q (q (q (q (w 0x222427b46f78dee 0x4e445082ba9113 0x12a43a581f29143 0x13dc27f84bd040e) (w 0x23f637781828e97 0x1f1208ec11d0309 0x77412547c58162 0x8da480c16f11ff)) (q (w 0x232c1bc490383fa 0x241e0468008920b 0x12ec25a81df03a1 0x242e19d87ba9213) (w 0x40c24b819b0331 0xce425d490d861a 0x12d40ef84ba921f 0x74425d49118672))) (q (q (w 0x216a489c3391222 0x1da4111491582aa 0xbfc1a88378922f 0xb9c236491984f6) (w 0x246e3b4821e88db 0xff23b3c7670871 0x9cc12e491d84be 0x4a40ea8200923f)) (q (w 0x248643f811f01fa 0x41608581050eb5 0x13da491c1b90959 0x1d7c256492586fa) (w 0x602494c1b9124f 0x6e40f641818dde 0xa8414c83789257 0x11c423783e8925b)))) (q (q (q (w 0x17840f08212925f 0x144444d493189f6 0xddc00d87b89137 0xb9c22547b986f6) (w 0x61a499c2bd0766 0xdf416d491b9236 0x36404780f685b7 0x24de26484b4926b)) (q (w 0xeca429c8530465 0x1f9449cc34506a6 0xc00380bc9277 0x24fe29780f6927b) (w 0x80c0ff80b5120d 0x250e232851a9283 0x25160a283e3086d 0x4324a3c299050d))) (q (q (w 0xa1a000c0010aae 0x13c3ad410d852e 0x13243a0404d809a 0x112c11481d0809f) (w 0x145428b82e103ba 0x8a4225455788b6 0x1d6e28a8517074a 0xeca3bdc5130ef5)) (q (w 0x11043bd85190456 0x13e4361875b087e 0x9741c582a10d2a 0x12dc25a80950aae) (w 0x145a21fc3590992 0x76c080845d0486 0x10fc27d85e10d86 0x132425b84b5012a)))))) (q (q (q (q (q (w 0x110613382f4887f 0x61a2abc30d092d 0x1c3431245618ac2 0x1bb608486ec8e1b) (w 0x1a023adc0db0011 0x1e6430b42bd857a 0x1dee294848e8d03 0x12dc2f0853b09f5)) (q (w 0x199c13382f68f33 0x1e5429249498cb2 0x52c29985588f2b 0x66423f81208297) (w 0x15662da82f28243 0xd1a4a5c0db0469 0xbca4a6c3a706a6 0xc3415887c30b1e))) (q (q (w 0x145c1ae84da929f 0x1b443d249518a36 0x1b4629185210562 0x253e2918521129d) (w 0x1ad625b88010d69 0x8124a9c06b0011 0x19c4a949558122 0x12b41de882a92a7)) (q (w 0xf0c06f864b0c86 0x18d2415c0cb0a46 0x46c30b8707049e 0x1c1c31a4957822e) (w 0x1c343128119049a 0x1ab431a411992ae 0x1914133864092af 0x256e0f0823092b3)))) (q (q (q (w 0xd0a4aec69d0b5d 0x1bc166495f86a6 0x136a4b0c3b50be6 0x10407b479b8f36) (w 0x22ae455851492c7 0x259611b81530fdd 0x6624adc1db12b5 0x13624b3c12f0252)) (q (w 0xe3c10c44d98f36 0x45c24082848f37 0xddc14b8091040a 0x2e4004809306f6) (w 0x25a4204812a92d3 0x24c1bd8091040a 0x1c2204c0b90012 0x25ae3dc8969822e))) (q (q (w 0x25b605c81190255 0x7944b7c2fd096d 0xf424b9c79b12e3 0x8624bac7a30e46) (w 0x24b41a3897512e2 0xa1412b8259052a 0x1eec094800706f2 0x2e40fb896d022e)) (q (w 0xd1a4b8c40901ba 0x1eec4b8835112e6 0x2e420480dd000e 0x7dc4b681170252) (w 0x25b60fb896d0902 0x1e6c3d0892d09ed 0x1eec25889718432 0x259c23f84750902))))) (q (q (q (q (w 0x81443f81db12ae 0x1c01f804512da 0x81201fc0b90812 0x11fc3dc8095032e) (w 0x24359806f0172 0x255c01f86b300ce 0x4540ed8204807f 0x57a204c9570432)) (q (w 0x255c035819908f6 0xc07d812f0252 0x25b405c840892db 0x13cc25a4973807e) (w 0xce4072497586ee 0x21fc07b82fd12ea 0x25cc4ab811500d6 0x2e401f8003000a))) (q (q (w 0x9361268624807f 0x11fc3dd49738c6a 0x25e615882f092ef 0x8ba4b9c03f12e5) (w 0x259c10981db03c2 0x1f240108904845f 0x286050837692f7 0x25f61da85f30599)) (q (w 0x25fe05b806b01ed 0x2419d89610f89 0x55c0aa80df12fe 0x2c40ca80f68f8b) (w 0x25cc0aa897f0012 0xc34227883492c3 0x190c32786490562 0x16ba41ac5230a42)))) (q (q (q (w 0xe7412f88339066 0x16bc36682f09303 0x8124c1c3a3061a 0xac44c14985822a) (w 0xc7412f89838c92 0xde432184750db6 0x854323838f06ee 0x5ec2918705130a)) (q (w 0x32c3e2815702aa 0x25cc4b0822d01de 0x23ee15188fa8e0b 0x8ba4b0c3790046) (w 0x8be06d80670d66 0x254c4b3895b0425 0xd1a4c3c9730e0a 0x9d41bb84290fb2))) (q (q (w 0x1e6c10c847f08ea 0x259c06f81cb12c2 0x25fc4c2811512b6 0x261c05c800900d6) (w 0x1f664b98705045e 0x225a4c3c0f10469 0x8524b5c00512d6 0x8bc1bb896b071e)) (q (w 0x35c07b806f0e0a 0x8563ec80b112e6 0x854117c095046d 0x25cc38287d901ae) (w 0x841c78378842b 0x86406d80d70012 0x4a40fb895b046e 0x85438680b912e6))))))) (q (q (q (q (q (q (w 0xa1440283de8e0b 0xde400d800900d2 0x96412d835106a6 0x3dc44b83c3068e) (w 0x2e410289730456 0x1e123ecc2150e1a 0x11f423b83b30066 0x86407d824b078e)) (q (w 0x90c20181388067 0x8441c7810106f2 0x8ac0ed83c30066 0x17f2019c70d040a) (w 0x90c09c83030532 0x8441c7810106f2 0x1c3410281db0786 0x201617182ee8bfb))) (q (q (w 0xf1c1d9878503c6 0x17f410c80fb0496 0x8ac0ed83c30066 0x1f64197870d040a) (w 0x2e4102822b01ee 0xce10a870d12e6 0x68418685c505ed 0x1c0c30b86490562)) (q (w 0x1e1422686430c8e 0x11c407d84770496 0xe241c783d90f36 0x10c03487e5050a) (w 0x97c14b801b0012 0x164019837706f6 0x148c290822b01ee 0x76c4b988970786)))) (q (q (q (w 0x85438680b9040a 0x25cc38289870067 0x20ac24d856e83c7 0x14641ef864f0636) (w 0xdac12d83550c96 0x6bc18e894d068e 0x9d413d820501be 0xf0c44b80db0012)) (q (w 0x13a22b7c70d0172 0x193c25f83bd0be2 0x1484321864b0c9a 0x19242ec88768b8b) (w 0x1134274849f0bee 0x193432785c5097e 0x4dc31f864b0c8a 0x1e6c3ba8519025e))) (q (q (w 0x1f8c1be83dd07b2 0x9d413f856f06ee 0x37c004896104f6 0x14840f186b301b6) (w 0x25cc44b83c3040e 0x1c3405c820503b6 0xce3828033042a 0x78e020801b0011)) (q (w 0x8b400487c90409 0xdec0f186b301b6 0x724050427b8172 0x28605c827b01ae) (w 0x259413dc7510201 0x225c094870d0392 0xcc05080b901ae 0x15be4b982150e1a))))) (q (q (q (q (w 0x3ec0ae82bd05dd 0x8141a381db0f36 0xde400c83510786 0x3dc02081e30012) (w 0x1c3401980a10172 0x78e2b78973042a 0x7940ae8447096d 0xfa22e2c21901fe)) (q (w 0x83c3ee810102a6 0xde41a883470b8a 0x81408d81290042 0x36c06f822d0012) (w 0xcc050856f03c6 0x8544b9870d0172 0x28648387f28067 0x78e291882705ed))) (q (q (w 0x145a10ac5231051 0x18c37a456f8992 0x17162918267061a 0x17c629188330741) (w 0xaae15982ab063d 0x8c2159c2e708d1 0x12f440b42e78482 0x192c19288da8bfb)) (q (w 0x1bd629186410c86 0xace28b82b30a31 0x13e427d82a10fbd 0x1f6620784908e0b) (w 0x1f761b186f305e1 0x16523f2c421093d 0x10aa2cac3d50562 0x12ba413c49f08e2)))) (q (q (q (w 0xc5c1ef4829842e 0x20ce15883a09057 0xa1243bc5bf07ed 0x25861a3884f000a) (w 0x203e294844f101d 0x6124b2c145086d 0x159c298496b8ac6 0x91c07f82488a63)) (q (w 0xf8c34e8610848f 0x93c06a88c08493 0x1a761c186328acf 0x1ac05a81150045) (w 0x12c404a81d49183 0x1b44323497383be 0x1b6c32483bd047e 0x11d4321864f08f6))) (q (q (w 0x3dc06e84c90196 0x86c4a9800903aa 0x3da368c1df049e 0x4543688091032e) (w 0x20524c3c2010406 0x193c186844f047e 0x192432386db0336 0x11d423d81990992)) (q (w 0x93c10d81fd03aa 0x2bc004814f097a 0xa743ef4989816a 0x1b6a3efc3df1056) (w 0x180433e83fb04ce 0x1f7e3ef83b70a12 0x1324265864f047e 0x103425e824f0a42)))))) (q (q (q (q (q (w 0x191a4c5c6450206 0x11ec36d830d0dea 0x137439083c70c92 0x10a24c6c4fb06ba) (w 0x26324c7c29d08ea 0x262c4c783df076e 0x26240ff81170c8a 0x261c079824f0202)) (q (w 0x261e32084fb09fe 0x40c08b87df0c89 0x135c32781ff047e 0x14844c384d503be) (w 0x13ec25e8641049e 0x20d226bc4ff081a 0x13241338049076a 0x75432386db0332))) (q (q (w 0x2bc07980ef12e6 0x7fc4a0847b0c8a 0x227c21181330406 0x103426b80fd021e) (w 0x93c10d84fb09fe 0xf8c35d41338c82 0x99c186864b092e 0x191c36d896f0336)) (q (w 0x53c23d86490332 0x2d40fc800908ea 0x8441078101015e 0x16da0a7c4f1081a) (w 0x2406e847b0686 0x96414c82a51182 0x24423a887f0852 0x19040a7820501ee)))) (q (q (q (w 0x53e32284f10422 0xc941fb85bd095d 0x25f4323864307c6 0x192c31f826708f6) (w 0x8140d781cd012a 0x254c03780f301e2 0x86c322814f00ce 0x4cc320824f0a42)) (q (w 0x176a0a7c47f081a 0x4e41ef84d784b2 0x208c2c245b79112 0x16f61f18523064a) (w 0xf6c42f82df10e5 0x176c36383de8bb7 0x140426985bd0c86 0x1b6c324830d0b6e))) (q (q (w 0x11ec323848108ea 0x191425e824f0c96 0x16f632084f708fe 0x14dc0d9809b03b1) (w 0xab437d858d0a5a 0xbd4178882500ba 0x69430086070e2e 0xc3422788150a0e)) (q (w 0x1b6c323864904ce 0x148c290847b08ea 0x1324327823f049e 0x12f423f86450b7a) (w 0x81c320814f09ee 0x844107810102c6 0xc7425d409b8266 0x148c37a88db029f))))) (q (q (q (q (w 0x192a0d9c6430c82 0x193c19281d98e26 0x6cc2d583bd0746 0x190c15885850b22) (w 0x3dc18680cb0dca 0x1b6c0cb86470c92 0x191417e847b08ea 0x45c0fd81f7022a)) (q (w 0xe0432681330136 0xdf4320838306fe 0x26e126824f0a46 0x11d436d89830c8d) (w 0x32c321813388f6 0x254c00486b301ba 0x97c18e8095022a 0xde41bb82010406))) (q (q (w 0xdf404d80b9007e 0x93412785230436 0x26e0ef81fe807f 0x6ce1e282bf075d) (w 0x7ee1b982990f01 0x80c0ff808d03a9 0x86c01f8956875f 0x23343f884ae807f)) (q (w 0x1c1c359452d864a 0xdcc14c84fe8a6f 0xf8c4ae83a28b1b 0x1b6a2dec5230562) (w 0x55448345db82f6 0x1062303c233046a 0xdb4408441984c2 0x1bd61ae889a8d77)))) (q (q (q (w 0x1f0a3efc0931299 0x149c2c047c38a52 0x1e9629487a48b03 0x1c323f8c3d31199) (w 0x2ec4c2481192a6 0x16161ea8584902b 0x218a41ac29b10cd 0xe442c6486387aa)) (q (w 0x219e00288808b1b 0x1a8220cc2670831 0x149c34446a18a56 0x17361ea85cc8d13) (w 0x1c62401c3d51005 0xf4c469471987a6 0x1f761eb87dc9103 0x20ba44dc39311a9))) (q (q (w 0x5ec099482f87ae 0x23361e988ce8267 0x25da45fc391117d 0x14ac2cd48cf8902) (w 0x234e00389148b37 0x1c6a33dc3d50cf5 0xf5c3ff471b87a6 0x23561eb88da8fff)) (q (w 0x4ca41cc3d71071 0xea4167413380fa 0x20043d843a9808e 0x211e00b88468f63) (w 0xfe246dc11510fd 0xac4406491587c6 0x253623a8956901b 0x1ffa4aec26707f5)))))))) (q (q (q (q (q (q (q (w 0x18fc4be86430562 0x191c07b805900de 0x253610d894c80df 0x1eea4bbc1dd0401) (w 0x2440ea4983812a 0x754002811e930b 0x26261428378930f 0x1c124c5c0170405)) (q (w 0x77c4c2498d822e 0x192a0efc0f70402 0x190c26482b11006 0x3dc06586e5048e) (w 0x11fc3228197022a 0x192a123c47b0c8e 0x734037c09100de 0x5ac0cc895300ce))) (q (q (w 0x81410889730202 0x191423d82470406 0x233a123c1e708fe 0x8041018973022a) (w 0xfc12386410066 0x1b6c10d8957049a 0x26341014247849e 0x190c19285bc930b)) (q (w 0x12dc06586e50c96 0x65c08a81f701ee 0x191c17e824d0206 0xcc320826708f6) (w 0x86c4ab847f0c8a 0x1ba4c7c24f0db6 0x254c03381cd012a 0x263c102819900df)))) (q (q (q (w 0x844320810102d6 0x91c4c28033041e 0x11ec126894d007e 0x86c4ab847f0c8a) (w 0x150411f8224848f 0x12d418e83630b4e 0x4f436281d50c9e 0x3dc0cc80cb0122)) (q (w 0x81413381af00de 0x8444c786410202 0x148c4c28033041e 0x1b6c4a6824d007e) (w 0x11fc32282fd049e 0x263e10d895708f6 0x8fc29085f50449 0x7542b7864f089e))) (q (q (w 0x32c048813d02da 0x40403780f70332 0x83c10881af0c82 0xfc10182050066) (w 0x19144a68649049a 0x255c23d864708fe 0x263c25e82470436 0x45404886d083ab)) (q (w 0x89610d8957049a 0x200c38c814f0c95 0x804019864104ce 0x1b9432182b1044a) (w 0x65c08a80f70196 0x93401f898f03aa 0x191417e824f0db6 0x255c23d864708fe))))) (q (q (q (q (w 0xc34178414f8436 0x12da0eac2670a46 0xd4c1a286c70fc2 0x190c1da83b3076e) (w 0xf6427d42258a42 0xed41d981f912e6 0xaa41588643044a 0x1b3437c80ef03aa)) (q (w 0x99c1b385a30b3e 0x28c05c80af0c82 0xbf43228647029e 0x255c36d847f08f6) (w 0x93c10d85230c92 0x53e4a6824d007e 0x1a6c1fb842f0f6d 0xc741b185a30bb2))) (q (q (w 0xfc2918521076a 0x11fc3228267081e 0x191c15886430552 0x1b6c10d895708f6) (w 0x25b42044225849e 0x2408a80b51282 0x894123c0dd01b2 0x193412682b10c86)) (q (w 0x11ec323824f0db6 0x932112c21b12ae 0x91e10d8957048e 0x1a2c2f7871703a9) (w 0x192c18e84b5097a 0x91c32188030e32 0xbf4326803f0196 0x255c23f864504ce)))) (q (q (q (w 0x89412786db0436 0x168c36681d48813 0xfc29180a306ce 0x255c23f864504ce) (w 0x17d612786db0436 0x3dc0cb806f0409 0xfc11284090bea 0x11fc322847b049a)) (q (w 0x1452037c21b12ae 0x113c1bc864f07b2 0x4cc247825f089a 0xe8c2d785d9061a) (w 0xc744b986430562 0x3dc46780cb048e 0x8041018197022a 0x1bc32080330172))) (q (q (w 0x11ec3228647081e 0x148c29086db08fe 0x86c4ab824d049e 0x2534324806f8c9a) (w 0x10bc3df414f829e 0x96c1a98760844b 0x101c25b424784b2 0x996132831e8813)) (q (w 0x10be4a081150011 0x1b46127830d0db5 0x14123b0c2450a31 0x1be41b1834d0696) (w 0x174c2ea859d11e6 0x191c32787c3089e 0x11ec250856f04ce 0x45405a887f0db6)))))) (q (q (q (q (q (w 0x86c29185210012 0x66c126803f049e 0x53c0b9816f0da2 0x11ec323434b8d5a) (w 0x8fc1de87a50a0b 0x175437c80dd0c86 0x12c15485f48f6f 0x1f86019864101ee)) (q (w 0x15bc32588630db5 0x3743db86430c9e 0x93c2e9859d0fc2 0x5cc0b8816f007e) (w 0x254c23f86450696 0x83c08086ad02d2 0x19040a7812f049a 0x15bc3d7424f8066))) (q (q (w 0x63423d887f0c8e 0x5cc0b786ad0436 0x4bc126820f0202 0x66c368824f092a) (w 0x1f82127c521029e 0x19141a5824f01de 0x1904356895308fe 0x4040b881690066)) (q (w 0x53c097824d041e 0x6344aa80f6849f 0x93c0c7c0af031e 0x1ab40a7824d0c9a) (w 0xd2e2ed86ac849f 0x28c32784c91309 0x174c32583670f86 0x164c38b83250b42)))) (q (q (q (w 0x148c13385850fba 0x53c0cd824d007e 0xac436884850d5a 0x1eec4b9898c807f) (w 0x2e41008203022a 0x1214356824d0436 0x190401f85048a47 0xfbc1a582ed0a46)) (q (w 0x191201fc6430d5a 0x1ab401f834b88fe 0x148e05780f6807f 0x2504004818b0dca) (w 0x62c002842e8317 0x5c417480568317 0x17d4154804b0766 0x190407b814f0312))) (q (q (w 0x19c12680dd0d66 0x193401f818b0d5a 0x93c356814f049a 0x15e15883a2807f) (w 0xfe01f84e100dd 0x802037c2b10875 0x11d4324414f8066 0xfe01f86ad02e3)) (q (w 0x8ca0c4c1f70461 0x83434b418b8dba 0x9360e586b4841b 0x93e23084d91169) (w 0x102a26cc40f0aad 0x49c43a45f5881a 0x1540bc46ad916e 0x6260c481988da3))))) (q (q (q (q (w 0x137236ec1c10201 0xc3432d47af86aa 0x1f8623f83e88f6f 0x2282314c69d0c51) (w 0x103c273469d86ba 0x22d604984ba9143 0x3ac04c809d0099 0xce425a404d81da)) (q (w 0x3b619c877881d7 0x1e942f1c5e30f85 0x112e449844a916f 0x802045c08b046d) (w 0x224e0e58875003a 0x7408886dd0401 0xdec14b87ca803b 0xc343e1429786ee))) (q (q (w 0x23ce1c187f08f97 0xacc4a8880709b5 0x253600c898a900f 0xa6e14e829b09fd) (w 0x25560e581c109b9 0x12aa4b6c30d116d 0xc9441749738ebe 0x960128578905f)) (q (w 0x1b722bcc0b30401 0x262e10082030226 0x180e29386030b01 0x18041cf85fd0a11) (w 0x17f6309868d0b62 0x324c6c0bb0405 0x238c27f400d84ce 0x2a4348498f89f2)))) (q (q (q (w 0x402348c2090706 0x1de24c8c20f0422 0x137647184dd06aa 0x1d024c9c2410465) (w 0x165c17b47d58faa 0x3cc18249958c26 0x26663f784b8932f 0x266e32a81090c4d)) (q (w 0xfc0a287670d5d 0x267626484f88ecf 0x188a3c5c03f0f15 0x1b424cfc03f04a2) (w 0xfc495416182c2 0x60c2b182f28da3 0x6060c085249257 0x19ca4d0c3390325))) (q (q (w 0x7ea4d1c2990542 0x100404680090586 0x16ec07686730972 0x268c12e841706ba) (w 0xec42f989a10d72 0x14a430840ed8672 0xfc2bd4417807e 0x1ae60db81f48af7)) (q (w 0x17b2491c3251245 0x75c0df84c70a9e 0x131e25e8882837f 0x12e22a7c6750c91) (w 0x111c0ae45ed8396 0x3fc39f444785fa 0x14a418687f68e7f 0x14fe29f83a09107))))))) (q (q (q (q (q (w 0x6f24d1c10907f1 0x1dfc21b41bd8a62 0x269601f868c8a63 0x105a4d3c41b09f1) (w 0x3da20bc44f0a62 0x20041a149a98196 0x10cc1d049ab8976 0x96c45c49ad8a16)) (q (w 0x26be07a83de9173 0x1dda4d8c45f064d 0x12f4436477783ba 0x1e1e01f878690db) (w 0x22824d9c4c90a31 0x5143ca49b58a56 0x2540e84795807e 0x11dc1f6840a936f))) (q (q (w 0x249620689249373 0x145a10fc145043d 0x12ba4ddc1e503c2 0x77415949bd87c6) (w 0x13424dfc0ff09aa 0x174422b41c5838a 0x1746154830488af 0xf8c3a3878d0875)) (q (w 0x7740f081fe9383 0x229e0e688a683bb 0xeba3c4c2b10f11 0x28c10149c3821e) (w 0x245c35749c58206 0x5bc1254917828a 0x8cc3ab8236938f 0x272618e85ec8eaf)))) (q (q (q (w 0x13fa3b7c2670edd 0x131c25649cb884e 0x8d40bb88fe898f 0x25561ae8954939b) (w 0x1a524e7c6f509f5 0x62c11849d18992 0x147e1db851e8317 0x6144e9c0630c7d)) (q (w 0x275e10384fe93ab 0x25ae084896b0881 0x1d724ecc1af0af5 0x106c27f475d835e) (w 0x40436e89928837 0x276e26984fa9327 0x27761f4811b0011 0x1b0a4aec10912b9))) (q (q (w 0x277e25a84b7012a 0xd9a4f0c3210581 0x402132c36504ca 0x42448a49e382d2) (w 0x27960f384b6922b 0x125a48dc1451235 0x18c32944198832 0x27a60ee83ae93cf)) (q (w 0x80c1bd80210f75 0x27b61ac858a93d7 0x1d0c43f80211241 0x155435d84b493df) (w 0x103c34746bb8992 0x7c1b7856c8d1f 0x684304855693e3 0x27ce010811e8c13))))) (q (q (q (q (w 0xebe3d68987075d 0x392306c44f0c19 0x46c4a049878006 0x3744d049f58012) (w 0x27e6021807093ef 0x53a1d4c2e10751 0x176c386414f8172 0x153e0bd854e8bb7)) (q (w 0x88a110c03f0441 0xfc1134223807e 0x94e01f8252844f 0x1102357c03f0d5d) (w 0xf544bc444187ae 0x1a0e046868292f3 0x1f623eac1c10fa9 0xfc48b47d98a56))) (q (q (w 0x202e1e6880a922f 0x93a4bbc1e112ed 0xd44123424f81fe 0x14fe01f853e848f) (w 0x1bb24ccc1cf1331 0xfc3b246ed84a2 0x181601f86048ecb 0x9924cac3d51329)) (q (w 0xf54419426587a6 0x87e01f821e87ab 0x14b2405c4cf1015 0x14a43fb43d387a6) (w 0x1fde128896a8a5b 0x24ea006c3d70019 0x96c43843d78086 0x20ce4be834506a6)))) (q (q (w 0x3c406f897b0a6d 0x6c48248718172 0x15041104847908e 0x25ae00383d6920b) (w 0x20c62d5875f1061 0x66c183840d093d 0x10dc0be83f892f7 0x19f439e868d07c6)) (w 0x19f622787d90ba6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30829600828698431366184966),(6,56831271426894235342291427456484769871),(14,6899911046515666509959),(18,6789194545579405680649),(25,14429921343),(31,516155),(38,10478164998020776804358),(39,9335174031210079281335),(43,104576031423285595711594522),(55,13355924648408021327914),(62,95),(63,1040449725516931207),(66,130869245464505973024653331),(69,842270998262898835),(77,1103483076057931942),(80,7600864798369482096774),(117,1099011914909573335),(118,1094502817254269082),(122,14228791503),(124,222104838832168),(130,31131758528153741401669642),(131,13208413748962376736809),(134,1035947225669755014),(140,127004801458239),(142,2596428235151315378489095767769102),(144,55012618834602977764950150),(145,1035929630799093894),(149,8486326530506415587462),(153,788179968072400922),(156,9298280542513307254996),(163,32340684347767820887670790),(164,13355924648406880313355),(165,17531121683048928624328710),(167,118209782366271),(173,1914089222441615402),(176,4787228084062333391904306187575434),(184,1433712),(192,38689094494803559316799526),(196,465521978879489530049099808910),(197,8633923006042299809964),(199,100617193644179),(201,986406529988247702),(212,16107577518),(213,136903694131305),(214,131953543487656),(217,986403780873633931),(222,17531416866987304787705874),(223,36272091640008663909163026),(226,1139544311555612853),(234,100949475365900790123806783),(236,1139547610090455154),(238,103916131229862),(239,74055635513298410416554126),(241,227808473316528056540720521230),(253,8597218685024632193230),(262,36573105438660073663922220),(266,227808473537925018619830550550),(267,3449203),(270,7505387856700126030729720984199195),(271,11585037196439035723823),(272,1414163272303001626),(273,1414163272302936090),(274,886401642303830731208834768966),(275,1414162721943142426),(279,950362337122140307),(291,131955691249870),(292,316947410622438425180156444710),(294,76171477315281164759933111),(295,9335169527061702738093),(297,213859239903278),(298,222656742391880),(306,6936839127603273488371326264623110),(316,1040450275608486035),(317,842274846687953050),(318,13872528070710125060152),(331,995413729243398294),(333,136903225057464),(341,27506272503543844001349638),(345,9335151511563211866284),(348,2596457946921700691196017059119164),(349,9187577558973267247304),(350,129207314784410),(352,3099395317538511470598),(354,15436898479),(363,12322848430735546228806),(365,118207567044679),(370,9335151511563212128465),(371,1139513522210095274),(375,14564384972),(380,3449191),(382,1859759),(383,968389382498336903),(384,136355885326525),(395,16174973137),(399,27506272503542194532073478),(403,16711885004),(406,1040450275608510665),(409,2974043),(411,990912328840200339),(421,1433702),(428,133605831155925),(429,14228791374),(453,136903762043084),(468,128657693171867),(471,599232499111769452597506064552),(481,1094477526070509718),(489,34760233285634986286137366),(490,12765628834750780792858),(491,599229175598796675348692066443),(516,1099011915244781735),(523,37783101309056862575353898),(524,4103511361042210243021773371984268521439100968),(525,1121528813870317752),(535,828762948495360138),(536,1094477526070542490),(543,9335174031210683580598),(544,12322888959833724805134),(547,124806113878154),(549,1090000867967975594),(555,37480832969660159670714408),(566,1135039063399309484),(593,101717040857265),(611,111834825621627465345155122),(616,1139544311555596466),(619,131955691233486),(620,111225898316026437949841456),(622,9298262528113656627335),(638,14832853192),(642,1433706),(654,113643749973274493660618808),(655,139104059367485),(657,100615649910926),(658,237503102304318),(662,37783101309054662612598832),(663,12282159242),(664,1914089222441812010),(665,222652312666118),(666,224851335921670),(667,968376736503939206),(668,9335169527061367455961),(669,101717040849064),(670,1121530462131003561),(671,232760536037143348928926007322),(672,3547451),(673,134705007009964),(674,3547409),(675,3514653),(676,264948790558054204299589271594),(677,3547417),(678,3547421),(679,16106528815),(680,136355885244595),(681,11585118287070851620890),(682,1139547611231617208),(683,13577380161131920351280),(684,12802463769505168965646),(685,963886330949066886),(688,38689094494803009225408526),(689,2744623),(690,73450324125320197769977990),(691,38689094629935189449990191),(692,13577587331113430081616),(693,8634008574435555172495),(694,977398780709625990),(695,1139547611231781052),(696,101716906573991),(699,3547447),(700,968375087236792467),(701,4722789854223926706202),(704,14020088512500852293692),(705,118761216123083),(706,100949254004974105169363023),(707,1121530463808848081),(708,1139539913039519898),(709,9298276039463033012434),(710,1121514518809747640),(711,3023183),(714,38689574240771459292577806),(715,3514703),(717,114852565094406983399596124),(718,3383639),(720,3449175),(722,3514711),(724,13356005721448725102666),(725,3416411),(728,3514715),(730,2842959),(731,76171514204273412153213134),(733,133605831188693),(734,19109822912278910582534009236425588762),(735,2941263),(736,139104597270716),(738,279805581965369832403850616854),(739,1121530462063894697),(740,128658296430691),(742,32342381650910976496230442),(744,936862535235256395),(748,3481969),(749,12214452287),(750,21269940112270350630573205797030461514),(752,136905573990569),(753,14056981996249687916592),(754,118211594494102),(758,1099011913835569335),(760,227808473205825071900833038350),(761,120410617782426),(762,1040455772025438313),(766,40378910957826702094111176657683841050),(767,824256598411174023),(769,37783396492988639789695036),(770,4722789854223926640666),(771,6936818041062713122950),(772,38689795660254835544408111),(773,102261762416683),(774,316950433269073898224575283262),(775,230906032537662),(776,233105055793214),(777,235304079048766),(778,12765570287955625001019),(788,1117010367546597430),(825,1094495120471548102),(826,11677868081),(827,1612398074985767010),(828,118761685925959),(829,38689574245281106435366974),(830,174245343505410955010752155527266842312751),(831,1094498968359362743),(832,93698170950976262201860146),(833,103366643605651),(834,3449209),(835,3088753),(836,37783396492988639521259576),(837,13872496542763753201752),(838,227057741840446),(839,316949224232528776009641082936),(840,38690090808156165465628710),(841,38689094629935189986885658),(842,9003105606939157643476),(843,3099395317540793450536),(844,38690090862203211029659704),(845,3481959),(846,5111783788315420822729688700616904),(847,69519986937908557633470598),(848,36574286196931022201487422),(849,1094495670428688586),(850,139104060407925),(851,91277699689437103546294314),(852,102814672461867),(853,1094478076094898346),(854,73450729886136926427553966),(855,11142315338119512449038),(856,1094477525801844870),(857,118209782169742),(858,9298276039463032791218),(859,118211527385238),(860,93694038682141518159069203),(861,76473745663672971553079447),(862,36573880323514957748928556),(863,27506161805062804009533446),(864,1040450275608158358),(865,837771247731761298),(866,139104596893867),(867,14832074842),(868,1139547611231568050),(869,136903627784342),(870,3481935),(871,3449143),(872,11437499272096421175334),(873,8634067138824709456076),(874,16980353224),(875,3481903),(876,1695790),(877,639022),(878,842273747646120104),(879,1135037413930541228),(880,120409141239986),(881,134702725243050),(882,14698111110),(883,1040449725517127830),(884,3383607),(885,287236849347507371761057022026),(886,38689426680315922522431502),(887,3547439),(888,12654745684133082873870),(889,2810191),(890,134706416558269),(891,1139531116342476954),(892,3416445),(893,213310893555784),(894,842270997189091467),(895,120409073827982),(896,986407080079573139),(897,9799065678),(898,9187577558973266985127),(899,12550627462),(900,96217603424395),(901,102816082477195),(902,12215238719),(903,113811198787734),(904,18136064257745605194104854),(905,1139547611231699122),(906,103366642786331),(907,3383631),(908,27506309415048039130251290),(909,34760011924706101771681818),(910,16644055165),(911,9335174032310597918936),(912,1139547611097399480),(913,1139547611231748312),(914,16644055153),(915,2941271),(916,1544791853705510950),(917,1695856),(918,139104530301141),(919,990912328639307915),(920,8929260079443331440723),(921,133047014580307),(922,133055537406035),(923,13208413754460270542886),(924,64685131804301781553561614),(925,972895731307430035),(926,3383659),(927,16644513965),(928,1099011914909311159),(929,1035943925054292115),(930,8966176068551893532811),(931,228707009282110),(932,3039601),(933,41376927422658410936198717563786805270),(934,14765719633),(935,14429642890),(936,102816753819802),(937,91269532426297),(938,8633918497494601515146),(939,1135009922515615898),(940,113809789468811),(941,102814740267142),(942,102814672461875),(943,3416435),(944,9335151500564874297516),(945,91277847263391892178780174),(946,4722789853673566847002),(947,32644945066125572801159182),(948,2580783),(949,120960977617083),(950,93695551328666912121282582),(951,108202661326189092844003375),(952,113643749955255696299327544),(953,38689094494807957900247062),(954,1117027414004408500),(955,139102986346675),(956,118761685926023),(957,13577366650333306880080),(958,990912328639144083),(959,3481963),(960,8486475169637500305608),(961,139104060407989),(962,9335169527061367455956),(963,11585073225236054728730),(964,109411771653779054783848495),(965,32644945066126123295170586),(966,3416427),(967,139104060145781),(968,1103514963975757970),(969,35063092006408789468790858),(970,38689574254271261716135983),(971,120409074057386),(972,9187577560622266253494),(973,977399329055998120),(974,13873054995715153657912),(975,132505916866767),(976,9187577558973267239112),(977,136903963369680),(978,14020088508102268911676),(979,623996742240588306150480822446),(980,1925198),(981,113810661916807),(982,8486331036855090659496),(983,1135041812513841332),(984,9298276039463032750258),(985,16643465271),(986,15906570445),(987,1089984367172657233),(988,8486470663288824971407),(989,8486470663288824971398),(990,118211393167510),(991,13208413754460270772294),(992,129207314825421),(993,13577366650333239574576),(994,986406528444915883),(995,972895728220422279),(996,118211594215559),(997,13577366650333239566384),(998,13208386729563971436582),(999,950360688727310483),(1000,936862535503896711),(1001,13577853047339735679056),(1002,8966135536155247419546),(1003,1121530463808970968),(1004,13577348635934797389872),(1005,1139547611231781084),(1006,26599578134329822517215302),(1007,133055739748507),(1008,15705333935),(1009,9187514494833246453960),(1010,9187564045973885362352),(1011,139104597410005),(1012,8486470664938361307336),(1013,38689094629935189986885691),(1014,139104597409992),(1015,1053958323832209555),(1016,12618090910408166268950),(1017,7600842269375960531078),(1018,824256599686299783),(1019,2089320948200596116642836349575182),(1020,990912328303329419),(1021,990912328303599755),(1022,127244165425920274514772024),(1023,284757342233196325944452268046),(1024,133605831123122),(1025,284757342233196325944452268058),(1026,130306692276427),(1027,626472622208523650349258932396),(1028,9335151511563212128460),(1029,9335147007963584700620),(1030,316950432973898964300431220795),(1031,37783101309060161110409278),(1032,100065357193279),(1033,1053937981860438159),(1034,968374537145409671),(1035,134156727500883),(1036,828762948696940713),(1037,120960976576539),(1038,73450877460088965743984778),(1039,1121529912576630989),(1040,1058466873409224843),(1041,1508769654561849426),(1042,12322888963682015502343),(1043,74962293209714411527602344),(1044,1896078671618916402),(1045,132505916866772),(1046,21270183513565901537836806884918157372),(1047,2332742055024220950795652145274959),(1048,69288605738238080202272175032671887442),(1049,599233709255209296722970951818),(1050,1089990971021205705),(1051,8892303539259110441160),(1052,284758853980834210783664201807),(1053,120960977551547),(1054,85222285721734),(1055,9187564034979104710865),(1056,41377110008942423982986738212496064716),(1057,76473745650166570851860680),(1058,3039579),(1059,73148055835457595490033799),(1060,15385161086953331720284),(1061,114852675792886373922201692),(1062,856719797112265680849350508615),(1063,8929206035155875692742),(1064,1139544311555875029),(1065,76473192009122789901680778),(1066,1040450275608019079),(1067,1089975025887764626),(1068,73146911988722182323912850),(1069,8929066404872709161106),(1070,11437787504121840328726),(1071,8929215044004330766538),(1072,1090000317138518221),(1073,103367400792108542938767439),(1074,73148646126798443791212718),(1075,1089998115900416135),(1076,8929264583050610270409),(1077,138553297944777),(1078,1666466566462398514),(1079,9335169527061703000269),(1080,73147945028910507017592978),(1081,599233709292125307270466224332),(1082,1094477526137757862),(1083,1508763056686776390),(1084,127008090284167),(1085,972895730502123655),(1086,1139544862318362829),(1087,8929061901822569136274),(1088,27808651550416138681237526),(1089,37783101309054662545489968),(1090,136905572950073),(1091,1040450275608289415),(1092,9298280542513307295960),(1093,9298280542513911234761),(1094,1139539913106481325),(1095,1139547609687875765),(1096,8929070911221921120426),(1097,1094477526137757831),(1098,38689906390261073732845630),(1099,842273746773524627),(1100,1121529912375042229),(1101,1121529362820833482),(1102,1121523865061089449),(1103,1121523315305275561),(1104,113643749955257346237980728),(1105,28110882955774698757111814),(1106,8966176069101918019757),(1107,1094498968963309715),(1108,9335174031210750632136),(1109,139104597278893),(1110,130306826453197),(1111,9335174031209609765079),(1112,120409141239978),(1113,1094478076094898330),(1114,1094498966211616915),(1115,37783101309053563100954672),(1116,1089991520709894349),(1117,9335174029561080512725),(1118,9335169527061300281544),(1119,9187568539678377894089),(1120,891813343278465159),(1121,1094493471136735379),(1122,1094493471136465043),(1123,1094477525197996179),(1124,1121530463137759433),(1125,1089990971155439762),(1126,12618090910408166268998),(1127,968389380350853254),(1128,111225898316026437949849648),(1129,8929066404873044705419),(1130,264950301641537240492568870991),(1131,9335174027911947329752),(1132,1139547609419415733),(1133,73146875099735434166681735),(1134,2974031),(1135,15975159621799385546774),(1136,136903761993935),(1137,1135041812513890484),(1138,1121523863249158325),(1139,972895730904776839),(1140,1058448728715903115),(1141,120410617757883),(1142,102816485294234),(1143,981904030141407378),(1144,120960977551507),(1145,12618117945200271351830),(1146,139102986313901),(1147,1121529913046163637),(1148,103366643761299),(1149,14564139145),(1150,15975159617400802197518),(1151,138551150141612),(1152,138551150141617),(1153,6899906535768877908119),(1154,1950091627960090650),(1155,98416425255046),(1156,8966135548799832473746),(1157,69521315270132641979064454),(1158,7464360064542151384570358294765607),(1159,1094498968963571890),(1160,1094498968963571893),(1161,73450582456316567458594962),(1162,108203104088588605979025455),(1163,32340979549718945017839630),(1164,968391031765778567),(1165,264937908971150434294726705166),(1166,1612398074918617126),(1167,1040449725651321031),(1168,599232499111764944048062873734),(1169,111829918476942290041921591),(1170,136905573081177),(1171,1878064824006098994),(1172,15385107038257963032631),(1173,1906744597028558015456429025345550),(1174,128107534688406),(1175,1974499),(1176,1121530462130905270),(1177,8670987648569556943002),(1178,120410684416142),(1179,1139547611231699154),(1180,73148092724475682144600210),(1181,599229175598864247485581377675),(1182,117659959222411),(1183,100615649869962),(1184,101167352037514),(1185,1139531665762648237),(1186,109412029912708484048576559),(1187,1049465171377447046),(1188,6774919088359350094984720541106190),(1189,103366643761291),(1190,101167351849095),(1191,309519165923762284773838815246),(1192,9335169527061367193780),(1193,11745247375),(1194,9298262516566905512115),(1195,12483674175),(1196,126458199138375),(1197,102816753819818),(1198,108202698242195238399959087),(1199,995415378779332754),(1200,4908912642396202648349303235002568),(1201,94018580168843),(1202,13355929156955920621615),(1203,833262149740863630),(1204,69823066965553753801965702),(1205,73148092724462484783751307),(1206,37783101309053563033845808),(1207,134156727500975),(1208,604187283206913101444439933078),(1209,1878064824006230066),(1210,75264598406562216347639958),(1211,103916131229846),(1212,12322906976431257542726),(1213,1085497259615461425),(1214,8634062630277010899082),(1215,118209245298823),(1216,492728548786953075409384194062),(1217,69521167655632812249342086),(1218,75264635363083714307678358),(1219,981886983751221383),(1220,69521204589668203077222534),(1221,8523238036351483216022),(1222,968375087236694151),(1223,9298280542513306992820),(1224,136901614297260),(1225,9334894775044209442970),(1226,38688983890914605919617038),(1227,936862535504150679),(1228,9003105611335123452051),(1229,8486430115490425069607),(1230,1139547611231748280),(1231,102266795712559),(1232,1094495120403939478),(1233,13208337187768711438383),(1234,227057741840443),(1235,1121530463808970936),(1236,10067492891),(1237,8966135553199758000274),(1238,517286689427102108695301729244003095109658),(1239,120960776306895),(1240,1139547611097571545),(1241,1139547611231649980),(1242,13872496542763753201720),(1243,950361788171845811),(1244,1089998668676251814),(1245,139104060121269),(1246,13651108587333000773682),(1247,9335174029561348661427),(1248,316947410622438425180424880170),(1249,73146875104243433854066857),(1250,101167350997015),(1251,138551150149809),(1252,1099011912292032595),(1253,1121515067961442473),(1254,9298226469077651898522),(1255,9187568541327712297144),(1256,76473745663672971553325268),(1257,13824811023),(1258,11142761196131889569830),(1259,136904768684089),(1260,6604510890821396422682),(1261,1139547609419653304),(1262,8634098644228005576842),(1263,9003105606937009922230),(1264,284752506234715910802440798214),(1265,98967926169768),(1266,1094498966950027442),(1267,981897974504611855),(1268,8929075414271926919334),(1269,69521167673662056447795350),(1270,9298276039463033053394),(1271,599232500034174211926862971030),(1272,119310837670039),(1273,1035937327380496551),(1274,1040432681274458250),(1275,1094495120403906699),(1276,927853135346655366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537776,get4 s2537776 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537776 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f24fdc3e307a5 0x178c2cd467d881e 0x112c23c82ca8b37 0x1fc4133865e8bc7) (w 0xc3422049fd86ce 0x280606a865e93ff 0x1a1e3ec86870d15 0x12b2345c1c90011)) (q (w 0x13923a4c5570e92 0x1a1403d84e70186 0x155c2ef85d70a8a 0x19c29b40c3861a) (w 0x724101842f022a 0x175e05c814f0066 0xce43e082ef0f01 0x1f6607e89c28bbf))) (q (q (w 0x80a196c32d04b9 0x20643d649c38172 0x14602882ea9033 0x1aba343c44d0d0d) (w 0x7242bc4a0380c6 0x1e2e11c878a940b 0xeca380c0b30e01 0xf0a503c2c301ba)) (q (w 0x120a34fc1cb0d3e 0x4aa504c2c70586 0x21fa505c1c90166 0xeca506c205012a) (w 0x1243a089ab0a22 0x1d14119823707d2 0x8d41218992941f 0x283e0e58a0e9423)))) (q (q (q (w 0x264a509c44b0c8d 0x283a4c9ca1102a2 0x1a2c1194a0f800e 0x285605988969423) (w 0x18fa50bc1c9046d 0x15e323864300ae 0x196a50cc0670d65 0xd444c44a1b84ce)) (q (w 0x26f24c4c34704b2 0x92432349bd864a 0x19a250ec6450c96 0x286e3f883671436) (w 0x1aca4c4c9890f75 0x1d0c25d4a1f8e06 0x11bc3234a21839a 0x124003893a9447))) (q (q (w 0x24ea512c8b11422 0x1aca513c007058e 0x2543e74a298082 0x1c2438782cc8f9f) (w 0x28b64ac863e9457 0x191431a89450c95 0x24445a49458c8e 0x7243f78096916b)) (q (w 0x18fc1f1806e812f 0x289451488b0945f 0xca619489e09453 0x13241e388ab0ec1) (w 0x278612383448ec3 0x146428d84bd0d0d 0x93612688928d0f 0x1ac43f80df0d65))))) (q (q (q (q (w 0x28c605d8005022a 0xbfa519c1110201 0x24660028919068e 0x1fb2423c005108d) (w 0x1d6251ac25708b6 0x55411b4a3781ba 0x28ee36a83de9473 0x28f60e6833d0975)) (q (w 0xde251fc47907d1 0x7244294a4187ba 0x29163c888089487 0x24ee00380e31275) (w 0xa9a49cc9390769 0xafc1d640298052 0xcde06c8336948f 0x292612d82e310bd))) (q (q (w 0x2832525c0430011 0x3dc1d88197112e 0x1fe20cbc0d9015e 0x2cc48547f981ba) (w 0x150c20481dc9217 0x10c411981510496 0x11dc23f81cb103a 0xcec3be481d81be)) (q (w 0x291e52386d28efb 0x27e623f89f90765 0x25a635989690409 0x14dc0e580db0df9) (w 0x1bf6161893a8a6f 0x1b52526c3a50609 0x1a7415d4a4f84da 0xbbc19c87c08d3b)))) (q (q (q (w 0x1b4a3e0c389117a 0x231219ac25b066a 0x11f41f448bd8162 0x208606e8820918b) (w 0x8da48fc91f0ce5 0x24c44d94a51832a 0xa541b94a538992 0x295e03680f694ab)) (q (w 0xb2252cc7b30c49 0x5c1bc4a5b85c2 0x14a44064a5d8036 0x191c31f864f089e) (w 0x203603e86490c86 0x1acc1bc8a5d0509 0x8fc29f4a5f8172 0xac4530c07d01aa))) (q (q (w 0x2996031892a94c7 0x17f2533c0b7120d 0x35403e803f13b2 0x191c0a28a6293b3) (w 0x185c31f83b70c86 0x29a6237864f08ea 0x158603e81090ac1 0x20b2535c4231139)) (q (w 0x261c142482d80fa 0x2e41bc886b14be 0x276611f89d8930f 0x14a43244a5f876e) (w 0x297e5348a5f14db 0x100627b84010969 0xd761a9835d06e6 0x297e3278a5f0c85)))))) (q (q (q (q (q (w 0x1852534c0630dd9 0x2e44844a6f80fa 0x1faa484c8bd06ee 0xc74321807d007e) (w 0x29c61f489090fd7 0x86c53887eb0659 0x297c1e683cf076e 0x10ec1fa81868fd7)) (q (w 0x1dfc0a282b105ee 0x16bc32386ef0d9a 0x191430a80630b66 0xfd603e8617007e) (w 0xfa41fa831d1211 0x86c1db847508e2 0x1c9639286488437 0x1fac31f86430436))) (q (q (w 0x1fae03e89a48437 0x1f452c87730c49 0xc7433c87369213 0x192431286150212) (w 0x16ac03e86450c9a 0xfc30782f90e8e 0xc7430a467980fa 0x11bc33c80b906ee)) (q (w 0x11ec30b87470b56 0x86c23b803f076e 0x11bc392461580fa 0x86e321821b0c2a) (w 0x1e6230ac0bb10f5 0x24b41f484b703f2 0x13dc2aa86d5083a 0x297c10d86798992)))) (q (q (q (w 0x84c21e89ba90f7 0x10f649680b9087e 0x13242f084f70daa 0x297c10d887b0aaa) (w 0x21ee1c686d48437 0x191a10dca5f0436 0x2696386863f0cf6 0x19ea38ec71d0c9d)) (q (w 0x1e0418e847512ae 0xedc31b863b08e2 0x72c3d3463b8e3a 0xc7423a89a50e82) (w 0xedc238878107d2 0x86c435863b0e3a 0x18ec1a988368c77 0x220a31dc3d910d6))) (q (q (w 0x18fc32486470a9e 0x1e9e03e870d0c9e 0x221c41bc5370011 0x11fc30b87a71186) (w 0x18ec1ec821b0c6a 0x103c18685dc8f4f 0x191c32282b1089e 0x193c31f864d0c92)) (q (w 0xc7403e871d076e 0x18ec3d383e90b16 0xdcc20287808b17 0x162c1a985bb0712) (w 0x86c31a458b90d6 0x18ee1a987e88bbb 0x193432484d90c89 0x1c3434685d30c7e))))) (q (q (q (q (w 0x1f1c34f44d980fa 0x13643d3c0b90786 0x11ec30b871d0a9e 0x11dc2ee846f07b2) (w 0xbda26cc6430b16 0x18fc32382b100c6 0x1f1e366858b80fa 0xe7c1bc85af04be)) (q (w 0x12c43ab80cb01de 0x23dc18e838f0f32 0x185c32187a700fa 0x86c1db863508ea) (w 0xe3c23887e307d2 0x29923ccc4d910d6 0x191c32482b1061a 0x18fc3f4c07d0a9e))) (q (q (w 0x12ec050804b027a 0xddc20280f301de 0x20b2202c87906e6 0x1c1c32487e90d52) (w 0x18fc18e8a6d0c8e 0x1c343278879080a 0x22f443c8635106e 0x11fc30b847f071e)) (q (w 0x1e6452d821b076e 0xe3c1ae83d105d2 0x4ca174c64309b2 0x32c077837904be) (w 0xc741c786350eae 0x12c426684830fc6 0x190c3f1838f0576 0x1364435821b05d2)))) (q (q (q (w 0x86e23781338f32 0x1f43228a690c49 0xba6536854f0c7e 0x193a1aec7a7130d) (w 0x11ec30b835d05d2 0x11dc3f1833d0436 0x21ac26c838f0266 0x71c0a681008267)) (q (w 0x260210dc2350466 0x1f41bb8379063a 0x12ec3bc86b085d3 0x264408981fe86bb) (w 0x29b432744058396 0x199c084862e89b3 0x171c21e84f68d53 0x1f4307443d8aaa))) (q (q (w 0x16c4426858a8b8f 0x7cc2b985750d9a 0x42403182e90146 0x1f432386450562) (w 0x185c31f86430f66 0x11d4386847110f6 0x15d63128133076e 0x1c94323867b0c85)) (q (w 0xcb418e847f0e1a 0xf341e783b710f6 0xcb609985750c7e 0x12ec2bb80a310b9) (w 0x19ec18e8525052e 0x181a307c07d076e 0x1de41ae830101b6 0x191a3ccc297096a))))))) (q (q (q (q (q (q (w 0xf3c3d986430c1e 0x15d409983e90e4a 0x183e312832d0c7e 0x3e4051809d0189) (w 0x97c1c2825506f2 0x6940d1845100ea 0x123c17982f109da 0x176436686850aae)) (q (w 0x16cc2d785ad0a96 0xc34145831d073a 0x192436a8799081e 0xf3c1db87b30c9a) (w 0x189403e82b10e4a 0x190c386864507b2 0xcb41f4860f0c8e 0x1774099863f0aea))) (q (q (w 0xc34031811c80eb 0x103c04ec6490a9e 0x191432686490212 0x11ec30b863f0e4a) (w 0x189403a847708de 0x1d603a847b0e1a 0x1a4a062c07d0d19 0xe3c33c411d80fa)) (q (w 0x1b520d1c13300ea 0x68c264838f087a 0xe720d1c13300ea 0x95603e82b10ab2) (w 0xcb645980450d55 0x21ec4618615106d 0x68c2ee81330daa 0x10f612188a48347)))) (q (q (q (w 0x68c3c0863b12c1 0xd8e03e83628ab3 0xe7a1d0c07d0741 0x1f41ce439f80fa) (w 0xd9e03e8366873b 0xd921b4c07d06d1 0x1f41d1436580fa 0xbce03e82f28747)) (q (w 0xbc217ac07d05e9 0x1f417b42f180fa 0xae603e82b885ef 0x1dca2bac07d0d11) (w 0x1f434c45dd80fa 0x149603e85248c1f 0x184a31dc07d0e8d 0x1f4308461380fa))) (q (q (w 0x1a2603e86ea8c23 0x2092346c07d0ec9 0x1f416b469380fa 0x152603e854885af) (w 0x159a34cc07d1291 0x1f4407456780fa 0x92603e82488dd7 0x1a823a3c07d1129)) (q (w 0x1f449546a180fa 0x180e03e86028ecb 0x14fa2bdc07d0af5 0x1f42fe453f80fa) (w 0x1dce03e88828bfb 0x26b220bc07d082d 0x1f43ca479980fa 0x14b603e852c8f2b))))) (q (q (q (q (w 0x6023d3c07d1381 0x1f4376418180fa 0x1ece03e87f68ddb 0x19f2302c07d0c09) (w 0x1f4347467d80fa 0x183603e860c8d1f 0x27f2304c07d0c11 0x1f441847f780fa)) (q (w 0x209603e8a1c901f 0x286a02bc07d00ad 0x16c4309407d80fa 0x174030831e9063) (w 0xac42c282f70612 0x13f42ac405d84ce 0x15664d8849e863f 0x97241bc3171056))) (q (q (w 0xd9a426c7db08be 0x24bc25a485d8b4a 0x127c171883a90f3 0xc5c1938213025e) (w 0x13d627a81db0d86 0x424516872906c5 0x103432086250c8a 0xe3c1be84f509f2)) (q (w 0x8fc10f44f588e6 0xd8c2d385410d87 0x193c51686470c6a 0x185c27a87410c82) (w 0x11c4239846f08ea 0x12dc34a81af012a 0xdf443c831d125e 0x13d61ca884d071e)))) (q (q (q (w 0x1d9a394c3bd14c1 0x1bc41b347678562 0x1bc629080a90212 0x32c06f85530c69) (w 0x1b342c586430766 0x191c2d385a30a82 0xac40a2872890f3 0x22b433f86430c6a)) (q (w 0xd8c054831d0c4a 0x191c171887906ce 0x1da410f47298c7e 0x18d40d7823f0d5e) (w 0x1bc431286ad1032 0x28b4394849f0336 0x191432083e90c8e 0xc5c4e9837d0c9e))) (q (q (w 0x11cc23a8617064e 0xe54426838f08e2 0x11bc27a84f309de 0xe4c1ef421f9056) (w 0xe4c2658587043e 0x162a10fc64b043e 0x25742e184f58b2e 0x128c24f458784ce)) (q (w 0x18942c3840d09fe 0x13d432144a38c7e 0x191c361863489eb 0x13d42bf85878c9e) (w 0xd0c4d5867f035e 0x185c32184a31442 0x1904322863f04ce 0x87c2dd8695099a)))))) (q (q (q (q (q (w 0x16ec12e87b50c96 0x11bc497847108ea 0x21ac10f864b08e6 0x128e10f83d9043e) (w 0x87c25184730265 0x4ce10f83db0c96 0x3ec09786df093d 0xa614480288947)) (q (w 0x13227ac0b9016a 0x245c2bf819f0a8e 0xa9a026c23f0aa6 0x18d22a3c01b0026) (w 0x1b1c026c647009a 0x151c07b80cb01be 0x154e1cc83b70016 0x154c00489f70051))) (q (q (w 0x84c45384f513a6 0x11c423a86170946 0x1334239846f125e 0xc6421084f709fe) (w 0x192c09984fd072a 0x24bc34a4029843e 0x4ce26483cd078e 0xe3c27b84210da9)) (q (w 0x169a099c4c90266 0x4cc01444a391be 0x210210fc64b043e 0x11cc41583df04b6) (w 0x273c1ef44cd88de 0x15fe00b88468aa7 0x185a361c1e50425 0x5143b246df88fe)))) (q (q (q (w 0x26c27d47298562 0x15b4205409b841e 0x15e22b6c41f113e 0x2cc39d41c38386) (w 0x1cee05d88e68af3 0x662028c46300a1 0x118e0aa80e31206 0x1eea214c92d0851)) (q (w 0x23a23b4c0050e86 0x1be431d484181b6 0x21360a2868c908f 0xc2c03080cf1145) (w 0xbdc16b80570062 0x167c36685ab12f2 0xbb41b488810b46 0x99c1cc842d0562))) (q (q (w 0x1b342c5825280c3 0x2a41c085af0df6 0x3dc06580570e32 0x1e2129c0a30732) (w 0xdf41ef83070182 0x168402b836301ce 0x16442c985450b56 0x94c02c82f70b32)) (q (w 0xedc17683bb0772 0x99c21682b10732 0xdfc12942d780c2 0x1642d083630612) (w 0xe740f188d50b5a 0x10b4158806105ae 0xbc2030c26705da 0x1afc07481e300e6))))) (q (q (q (q (w 0x16841b480a5017e 0x16bc2d6854d0d9a 0xe041bf839f0b66 0x16642a2807a80e7) (w 0x185c2a782f113a6 0xf7c23d846f060e 0x29405380c10d7e 0xe041bf837d05da)) (q (w 0x3063a682f0817f 0x18c074c47b0c2d 0x168c366874d05ea 0xdf41db80bf06d2) (w 0xaac067807283c7 0x94e1c0837f0d7e 0x1d2216bc1af07a5 0x12f431f86490a9e))) (q (q (w 0x13ec23c846f081a 0xdf41c1864d09fe 0x185c0fc81af0a42 0x190c192884108f6) (w 0x192c05c8641144e 0x2d400487070e8a 0x17143224309815e 0x11bc23b863f0c92)) (q (w 0x2e432080a308f2 0xc26184847b0c2e 0x21c22a6c5ff0255 0x1cc43145b39126) (w 0xc941cf85ad0b42 0xd8c18582aa8b8b 0x170c2cb85a50882 0x72c4d583e107fa)))) (q (q (q (w 0x17142f8864b04a6 0x19143218641145a 0xcc2d942538c7e 0x185c23c89d304a6) (w 0x32c08181150232 0x1c1c00580df01ae 0x191451685c48557 0x1c6a2e1c6410c7e)) (q (w 0x102a039c32500e6 0x227c1f6802d054a 0x11fc38642a588ee 0xdf41c1864d054a) (w 0x70415282188b8b 0x27d410288fb026a 0x171410a80a90c4a 0x464039825f0046))) (q (q (w 0x18d431f800b0b86 0x3c407780cb007e 0x192c19280050006 0x1922039c6430c82) (w 0x190a10ac64513fe 0x72404542a58fe2 0x384047897c8117 0x17c619280608b8b)) (q (w 0xef445b45ff8696 0x1bee17e84ba8d7f 0x18fc19280610a09 0x17bc2ce83668a0b) (w 0x191424085048e33 0x17123a2c6430e1a 0x1c11b81570902 0x2bc386808d01ae)))))))) (q (q (q (q (q (q (q (w 0x1d120abc03f0c6a 0x1bec386864b08fe 0x23404781570e1a 0x17fc3234157815e) (w 0x1bee030834a8b8b 0x75422788490b21 0x12d425e84750c92 0x1bec18e82b10a42)) (q (w 0x1c3423f8645077a 0x191c2e2864b0fc2 0x1c34240863f0c86 0xe0c38c84e88b8b) (w 0x12f4264864d14b2 0x148423f8959096a 0x120431f80a306c2 0x13a62e2864f0e1a))) (q (q (w 0x191c38685ff0c95 0x191418e80608b8b 0x1714323847f09d2 0x190c38684810c7e) (w 0x1c32274c70d0fc2 0x113c3e945c58902 0xf6c27e86c7054e 0x75415483b307b2)) (q (w 0xc342d185d90d9a 0x1914516864906d2 0x25f418e847f08ea 0x7c00a85c50c7e) (w 0x28c1b085210012 0x191c077870d02ae 0xd8449e84e90732 0x92a00ac70d08f6)))) (q (q (q (w 0x190a274c8b3141e 0x241b085f11276 0xc243238157016a 0x192c01f8635002a) (w 0x23cc20c83688b8b 0x174c09283b90776 0x164c38b89930b42 0x253c12a82f30c9e)) (q (w 0x11c4324854f061a 0x190c32282b1064a 0x1c0c1eb86170b8a 0x148402c80670086) (w 0x55c00480a306c2 0x10c432583090c8e 0x18d400a80b50e0e 0xc341794419807e))) (q (q (w 0x1b3437dc9d30bff 0x15b432688f30b46 0x192431f82b10e33 0x11fc238847d0c2e) (w 0xfb432586470146 0x190c11b81fd0612 0x241b084311276 0x5405a870702ae)) (q (w 0x154a3a2c03f0c6a 0x11cc32688bb06b6 0xf4c31f837d0706 0x1d1432283e30be2) (w 0xd8449d86430496 0x191c0ab80090146 0x10c432582350612 0x8dc0e081f9035e))))) (q (q (q (q (w 0x18d400a80b50e0e 0x154a3a2c0fb007e 0xbec32183d306fa 0x2405183610dfa) (w 0x10c4325823502ae 0x1c1c11b81f9035e 0x5401f8635016a 0x1e4437a86d285f7)) (q (w 0x1bd61b0837d0bc2 0x5fc3a4c4750c2d 0x75417b83fd0c92 0xd9c2d186cd0d36) (w 0x17c432182bf0dea 0xd8417d863f145a 0x8d40ab80090146 0x19141f187450552))) (q (q (w 0x2d438384310c96 0x18d400a83090c8e 0x12641ef417f807e 0xd4417dc51503ab) (w 0x291c4398791048e 0x92c16182bf078e 0x19341c183d30c86 0xd8432283e302fe)) (q (w 0x191c0ab80090146 0x10c432582350612 0x1c1c11b81c1035e 0xfc31a8015016a) (w 0x291a0bfc74501f6 0x1bd612583c7148a 0x174c03d8025092d 0xbcc2cc87170a8a)))) (q (q (q (w 0x6a42a789d3061a 0x11f430b86490c7e 0xaa40bf847f08e2 0x7f40fc85210e8a) (w 0x5405a8707046e 0xbca012c03f0c6a 0xc343e1817f8b1e 0x192431f854f13a6)) (q (w 0x191c3a2c4710b1f 0x66430b864f0612 0xaa40fe89931202 0x9436e81750096) (w 0x1c1c20c8235046e 0x2d4004803f0c6a 0xff23a6c157002a 0x1e3417c843b02fa))) (q (q (w 0x274c17b85910b26 0x1d343228a2d07c6 0xc2432383610c7e 0x66430b84310c96) (w 0xaa40fe89931202 0x9436e81750096 0x1c1c20c8235046e 0x2d4004803f0c6a)) (q (w 0xae20bec157002a 0x190c2278325077a 0x5f423986fd0c92 0x193c0ba804b0552) (w 0x106401289930dba 0x8dc11a864b0472 0x1c1c1b085210862 0x191c0ab80b50012)))))) (q (q (q (q (q (w 0xfc31a80150612 0xfa43ea84e8804b 0x12bc3ae850a8097 0x172c39e82170c02) (w 0x14842278437077a 0x17820bac03f0c6a 0x12a4326837d097a 0x168410b88f30fe2)) (q (w 0x5d432789930146 0xf8c49d8643064a 0x11f4025864b0c8a 0x19241b0804902a2) (w 0x191c012813d08e6 0x1c1c0ab80090612 0xfc31a8015016a 0x12a40eb81bc82fb))) (q (q (w 0xb020dec03f095e 0xda41bf838104d6 0x6f42f485a50fe2 0xe7c06781bd864a) (w 0x7a40518549055e 0x193c4c98125005e 0x24ec321832502ea 0x172c21b84530b5a)) (q (w 0x12c32583e302fa 0x1c1c004804902a2 0x19141b08157016a 0x1924012813d08fa) (w 0x54184864708e6 0x1a5a15cc03f0c6a 0x2143f881b50702 0x17a404c83b90b4a)))) (q (q (q (w 0x145425e84a90bd6 0x11441db839b037a 0x113422982b90876 0x4940be85cb086e) (w 0xc940ba864f1326 0x192c49d83e30c86 0x11f432486450096 0x7a4051836108e6)) (q (w 0x4f401783090c8e 0x2401281510092 0x5405a870702ae 0x1c62042c03f0c6a) (w 0x55430b80a30226 0x24ec32182b107da 0x18d4184864706c2 0x19142388649007e))) (q (q (w 0x9402484a10b8a 0x55c00a80b50012 0x20b20bac0850c7e 0x193c11983bd0472) (w 0x19240ba89930dba 0x190c322832508e2 0x1484250893b0b8a 0x124184864706c2)) (q (w 0x55c004802502a2 0x18d400a80b50e0e 0x5d6042863f007e 0x9f41b284bd1391) (w 0x1a142d0864d0706 0x21d42e582071322 0x26ac1f0840700de 0x191c05185210732))))) (q (q (q (q (w 0x72c042863f027a 0x5440ba864b0096 0x2d43838009004a 0xd840ab80150612) (w 0x2072042c03f0c6a 0x21432183b3078e 0x5440ba864b0096 0x1c1c00480250092)) (q (w 0x55c00a80b50612 0x561b0803f0c6a 0x44c4bb816b0201 0x961e184311166) (w 0xbb4025c4771065 0x44c44b870307ae 0xd844c587510202 0x5406f80f7004a))) (q (q (w 0x12a042c03f0c6a 0x37c001800500da 0x55e1eb80088097 0x28940b582370392) (w 0x94042804b02eb 0x18d406f80f706c2 0x5d2025c015007e 0x10342db408581be)) (q (w 0x174c39f8497064e 0xc344ff87170406 0x8d4324854f0486 0x185c0a9846f1266) (w 0x6403587031066 0x214001800500da 0x3dc02c83610a42 0xfc31a80df002a)))) (q (q (q (w 0x21602583eb0c8a 0x11bc1e389e10ed5 0x21411b81c10496 0x5407b806d1066) (w 0xfc31a80df0006 0x8120bac361000a 0x3dc00c81750452 0xfc31a80df002a)) (q (w 0x17043c8876a82eb 0x112441d417d878e 0x30a0dac03f0c6a 0x19242a7864d097e) (w 0xa9c2068425084e 0x6d41ec83db09fa 0x8cc36e817d0c9e 0x20cc30b81751162))) (q (q (w 0x1ac00d80130e06 0x1484001800500da 0x5407b805906c2 0x192c01f863501be) (w 0x8441004013810a 0xb8c51580968187 0xcdc0448785088a 0x92c1e3883b0ed6)) (q (w 0x8dc4bb81010186 0x4c51281570392 0x5407b8361010a 0x4e01f863501be) (w 0xf0c21881910a99 0x3dc02580130396 0x5401f863501be 0x4c528870c8027))))))) (q (q (q (q (q (q (w 0xfc31a80df01ee 0x11ec4be404b802a 0x19c408804b012a 0x4c386870f01ee) (w 0xfc31a80df002a 0xa3c16040138c86 0x23cc03c87dd014e 0x33c1dd83b90706)) (q (w 0xe741d180d301ce 0x164c2a285ab0b42 0xc9417985990b22 0x29c160404b8026) (w 0x1fc41dc80d3019e 0x16ac2d0839d0746 0x1e619285910b26 0x1ffc042c4710c89))) (q (q (w 0xc3432483df06fa 0x12e009804b060e 0xc34044c46f0c91 0x25e00982b10c8e) (w 0x33e22086f310c5 0x33c069c4770c89 0x191c009838301cf 0x12c04b80130562)) (q (w 0x4c28286448097 0x185c23f82ed012f 0x12e176804b13a6 0x90411587f50201) (w 0x19f432786870486 0x1484383854f0706 0x11e43238617002a 0x11f4322803f0c6a)))) (q (q (q (w 0x11cc32484810e1a 0x15320abc04b0c7e 0x55c07b87030392 0x5401f863508fa) (w 0x12c31f84810e1a 0xd8417680728097 0x25a039c0130732 0x193a0abc47f0902)) (q (w 0x85c2d484a90d4a 0xe8c2d785ad0efe 0x193a0bac2a905c6 0x1c6c28c817d877a) (w 0x81412f84f30456 0x5d43e883050406 0xc9418883df06fa 0x3dc38380cb0026))) (q (q (w 0x18d423c8647002a 0x19340ab870d007e 0x5d623986490096 0xef43e1880f0ba9) (w 0x22ec15d864f097a 0xf7c18380f50626 0x153c1f18175064e 0x11e423986470c92)) (q (w 0x185c00983250a42 0x12c32681570c8a 0x6d618680ce82eb 0x191c51181e30c92) (w 0x274c51685c300c2 0x1c1c00581750c7e 0xfc31a80f70196 0x4c192801506c2))))) (q (q (q (q (w 0x5d632281570c2e 0x10c02089cd0895 0xfc31a87070012 0x168405f8368837b) (w 0x27fc1868593019e 0x184323846f0c92 0x15340e4870312b2 0x18d4322817500b2)) (q (w 0xc9400a8361007e 0x2fe0ab870d0026 0x1924186817f092d 0x11c42a782b1081a) (w 0x6400d87030816 0x33e02c8521000a 0x193a0bac1130ad9 0x1c40ba89930e8a))) (q (q (w 0x1c1c1b082ed0562 0x1c3423b8647019e 0xfc31a80130c2e 0x5d623e863e819f) (w 0x2fc23b83ed019e 0x12840ab804b0c9a 0x1b342ff86488097 0x15c15885af08e2)) (q (w 0x32c23e863f13a6 0x11dc323804b01ee 0xc940ab8617017e 0x12e0098399002a) (w 0xfa4129843d02f9 0x4644d5800b13a6 0x3dc06580d70e0e 0x40c009839906c2)))) (q (q (q (w 0xfc31a81cb0786 0x464012400b802a 0x1c341e181cb0a9a 0x2c012c03f0c6a) (w 0x804061820f0202 0x5430b870d0396 0x212a005c03f0c6a 0x132437c864f077a)) (q (w 0x161425a8591097a 0x1924030830d063a 0x11d432283e90c8e 0x1484005847f08f6) (w 0xbb4025864b0026 0x17414984ec8017 0x152c36685ef0192 0xd9c2d385a30b3a))) (q (q (w 0x4c290826700c2 0x2964054834b0706 0x2fe32686250e1a 0x36c383811502b9) (w 0x4a410c875112b6 0x72c1e182010e7e 0x5405f803f0c6a 0x1cb432740bf885a)) (q (w 0x12dc1de83430886 0x256c06b82ab0bda 0x4a410c875103ca 0xd840e583c30402) (w 0xfc31a80130732 0x11ec38640c3802a 0x2c05f86470186 0x176c005c04b0c96)))))) (q (q (q (q (q (w 0x26ac08c8a3e817f 0x35c05f81cb0786 0x18d4009839906c2 0x192c005863f007e) (w 0x3da05fc0150096 0x18fc05f870f004a 0x54025864b0016 0x5ac0f085708017)) (q (w 0x10c445980258402 0x18d4025c1cb0786 0x9411940bf807e 0x9601f8635046e) (w 0x19143d585f10c7d 0x54432389f50012 0x4c01f863502a6 0x30e00a80bf0c96))) (q (q (w 0x30c00e89631421 0xfc31a81c90452 0x30e00a802503ee 0x92c03085131425) (w 0x2407b87030086 0x3ec08981110c8a 0x2fc32583250016 0x18d411a8013002a)) (q (w 0xc342cd4157807e 0x1934324854f0c8e 0x154c4138617037a 0xf6c4a987030032) (w 0x193c43580f707b2 0x1b740bb824302de 0x7dc061823502ae 0x18d401281c10392)))) (q (q (q (w 0xedc0098399007e 0x5405f864b0016 0x17c40678644804b 0x192c009864707da) (w 0x11dc237869c8187 0x90c43583d90186 0xfc31a86dd0432 0x2c0ed80130732)) (q (w 0x11dc12a8646819f 0xa9c3248289061a 0x1b541ed8547093e 0x4d412583d90a26) (w 0x33c07d812f026e 0xc9400583b706c2 0x1640ed80130c96 0x6d432240cf85da))) (q (q (w 0x11bc20583830c92 0x4dc40984470c9a 0x10402c80fb0422 0x8640a980c282af) (w 0x2400d81570202 0x1c0c06782350082 0x192c00980f712a6 0xfc31a8897017e)) (q (w 0x94101820503b6 0x11fc04b4025802a 0x1c3400a870f0c96 0x6544634097804a) (w 0x25c012870d1022 0x5407b803f0c6a 0x1c3415583c2804b 0x5401f863508f6))))) (q (q (q (q (w 0x25e012800b076e 0xf0c4d5811907d1 0xe6400a83610396 0x18d401280d70026) (w 0x17200ac097007e 0x16bc36685850616 0xedc00983d500c2 0x191c01280cb0016)) (q (w 0x542ed405d812e 0x18402e834a80c3 0x1ca00ac0150e1a 0x94383800b076e) (w 0x17600a803f0c6a 0x18618284790751 0xe0c32684730d39 0x97c13888cd0daa))) (q (q (w 0xf641ed847d00c2 0x168402e863f0e06 0x192c192839f0b5a 0x32c06b8707002a) (w 0x4c00583b7004a 0x80a005c03f0c6a 0x120438680138b66 0x18fc05b80d70066)) (q (w 0x190401f86350e0e 0x2dc52040158016 0x190401f86350e0e 0x1ff42d640258016) (w 0x11fc23d80570c8a 0x11d41be831d0c92 0x193452c837906f6 0x37c06585210f46)))) (q (q (q (w 0x1c1c05b801505da 0xfc31a800b0c82 0xdd2012c70d004a 0x1760d183d90fbe) (w 0x4e05b80d70025 0x2dc06f805d0049 0x1c1c009801505da 0x18d400586410066)) (q (w 0x7ac4144025807e 0x32c02b85bd0b5a 0xfc31a80df0c86 0x17632383e305da) (w 0xc343df85bf12f1 0xc743f1864d02e2 0xbb432583e300ba 0x191413a825f0c4a))) (q (q (w 0x9423d864704fe 0xcc38380130e1a 0x37c321800b0c82 0x17600a803f0c6a) (w 0xdf43268a590f39 0xc741ae87e3096a 0x164c2d5868500ae 0x192418689790b22)) (q (w 0x36c065852108ea 0x5417680df0c86 0xfa4323827504be 0xcc009870d08f6) (w 0x18d4383802504fe 0x1740058641007e 0xbbc1ee80508027 0xac42c782e907b2))))))))) (q (q (q (q (q (q (q (q (w 0x262c02180590c2e 0x44c4c9864f077a 0x2e410180bf1312 0xbb42eb894d00e2) (w 0x1acc0198a05143e 0x2c32086430026 0x191a00ac03f0c6a 0x44c4c98015037a)) (q (w 0x2fc101814f1312 0x175c4a680710172 0xcc5028a1f05da 0x2c32080130d66) (w 0x27ca00ac03f0c6a 0xde436088ff01f6 0x28a41d983d9078e 0x25340388043002a))) (q (q (w 0x1acc10180bf05da 0x2e40a78a05143e 0x190400980330bae 0x5601f86350016) (w 0x12d417784ff0601 0xce417e82bf0762 0x1c24469856501da 0x963e288b10006)) (q (w 0x3dc0c980951021 0x8dc019802514ce 0x4c00a870d0f8a 0xfc31a800b0c82) (w 0x2c3a78640804b 0x1c340098a5080a3 0x3dc00a803f0c6a 0x28e4028405d8026)))) (q (q (q (w 0x54386801300ba 0x1ee2028c03f0c6a 0x4c07b870f08fe 0x54386800b0c82) (w 0x240407d812080bb 0x24340f8407391fe 0x17ec2fb85770bb2 0x193452c840f09ce)) (q (w 0x12d425e80730992 0x176c23f82fd0c8a 0x11d430388d30c92 0x2dc0798a6702aa) (w 0x4c290805d0146 0xfc31a800b0c82 0x6bc00a870d0c4a 0xb941ef405d80a2))) (q (q (w 0x11ec2aa848100ea 0x181c46980730962 0x299c1b6815508ea 0x25440880f7016e) (w 0x1c34012805100ba 0x19040198013002a 0x2e01f86350016 0x4e35d88af0aa9)) (q (w 0x136200ac3250239 0x21943b5402588e6 0x14623784d88067 0x17615884730c7d) (w 0xd8c23984711459 0xe3c320832506fa 0x1d638e84d90052 0x167c2d5805d0739))))) (q (q (q (q (w 0x193c32383bd00ea 0xe3c320832500a2 0x17638e84d90052 0x1d2203ac9350689) (w 0x13204bc4d913a6 0xec43b586170196 0x11d4281831d014e 0x168421a836306ce)) (q (w 0xbdc2c885930f1a 0x25c44d86470552 0x12843228a2d07c6 0xe3c320837d0052) (w 0x13f432780510c8e 0x1c741ca805d0c86 0x1364238863f09b2 0xc9c02e86431172))) (q (q (w 0x136401484a1071e 0xb84165404d8e3a 0x1760c2861680a3 0xc1c192882312f1) (w 0x13341ef84bd0c86 0x134250888909ee 0x1904012863f04ce 0x191c238864507c6)) (q (w 0x1c7426c802908de 0x13f44178642812f 0x103424d83df076e 0x191432383e3012e) (w 0x18fc238846f1116 0xa42508641004a 0x96026871d09b2 0xc7c415883f07bd)))) (q (q (q (w 0x25e23984710f02 0x75c13481050295 0x87401a81650102 0x12a425783f707f2) (w 0xbe41d1806f086a 0x164c2d5878d0ebe 0x2fe15883e30b22 0xa4250888b012d)) (q (w 0x136438e804d004a 0x11e433c884e804b 0x1c9407a83df078e 0x3d41ef8a4f004a) (w 0x22ea014c02508e6 0x136392802508fa 0xa61c7802908e6 0xa4061c4730e49))) (q (q (w 0x120423981a88053 0xd6c1e68842819f 0xbb401283130622 0x1b1a08cc0c308e6) (w 0x942808641064a 0x121c33b83048243 0x1dfc0c1843700b2 0x17ac2f386ef0d36)) (q (w 0x784080414f8a42 0x1b1415984fb02af 0x53c25484bd0a7a 0x1b541f185490552) (w 0x191c32486450d8e 0xedc09e80250a02 0x484240861707be 0x2744325417187be)))))) (q (q (q (q (q (w 0x185c2a7817102fb 0xf7c1e683e90902 0xa4061811908e6 0x46623c847d004a) (w 0xdc01e89470609 0x5e40b0847d0006 0x13ec2a984ff0a1a 0xde2aa83df079e)) (q (w 0x14340bc803900a9 0xdc121823509f6 0xf3c08c80290352 0x94061847307be) (w 0x29ba01bc4790902 0x1b520b0c923108a 0x30c01b81011396 0x30c46c83df004a))) (q (q (w 0x15dc3b64037804a 0xda424085a70c2e 0x9bc32586450242 0xa9c39180a904be) (w 0x30c2908135026e 0xa43208037040e 0x4d61ef80250daa 0x13540f084790565)) (q (w 0x30c31281350202 0x26442398025006e 0x29ba01bc0370186 0x4d631a89450666) (w 0x23e411a870300c1 0x11343258121026a 0x120430b85170d2a 0x13dc20e829907d2)))) (q (q (q (w 0x190c1e683b705da 0x186012847907be 0xe40a782350c15 0xf8c02a84a9007a) (w 0x1b6c322867502f2 0x11f42408121019e 0x12f4264850d0c96 0x46401482ed00c2)) (q (w 0xdc36a8649079e 0x11cc1ef84790c8e 0x174201ec0c3004a 0x51448b853f00b2) (w 0xa6436d867501aa 0x90c27b84810c6a 0x191c01e82390a22 0xedc06182ed08f2))) (q (q (w 0x9436a86430c92 0xde23983df006e 0xbb401b804d06b5 0x22ac0ab403788e6) (w 0xf2428c85e109f6 0x26ba01ec02509a6 0xdc012803d078e 0xe5439240378186)) (q (w 0x13601b8473007b 0xadc23983270e49 0x1ddc25b4061806e 0x119441d88c5048a) (w 0x22a426489b3146a 0xf1c1c9885f04ba 0x13401b80290e4a 0x1862398061004a))))) (q (q (q (q (w 0x42405484a306c9 0x78408082110c4a 0x30e3928521040e 0x2a41fc872706c9) (w 0x28c16b41198212 0x464312820303fe 0x30c38284f9081a 0x1c9428c851508ca)) (q (w 0xc943228025079e 0x1c0c0348a428187 0x97c312830501e2 0x1fc446686350152) (w 0x17a40a785a5028a 0xf8c06184bd0952 0x19d44e8864b064a 0x120436d864707d2))) (q (q (w 0xdf417684790c8a 0xe4c12e802501ea 0x190c0148641009a 0x11cc392803700c2) (w 0x1a6239864908fa 0x18941fc89c50fe1 0x17a408c869b0b4a 0x1e4c25484870bce)) (q (w 0x1914323832507c6 0x13cc32086490c86 0xb8c1708515097a 0xe4c4e8825d0c96) (w 0x11e430b872507d2 0xa4012848108e6 0x184026803706fa 0x10d2014c0690552)))) (q (q (q (w 0xa201bc3f7090e 0x2744399402988fa 0x13632080250c86 0x18fa030c5b107a9) (w 0x24bc1ac40698052 0x46605486248187 0x14e422688390109 0x192c323806906fa)) (q (w 0x190c1c486410186 0x96c1a8846f0da6 0xe4c012802906ae 0x59c0b282228187) (w 0x4d61e388728243 0x16ac29c83b70739 0x20e4192859f089a 0x4d432182b110c6))) (q (q (w 0x9417786450c82 0x191c014863f06fa 0x59e1e7886e829f 0x59c2378471029d) (w 0x53e32580c3004a 0xf8c5114171864e 0x167c3af84a90c8a 0x2a410186268327)) (q (w 0x6d60518101024e 0x49c05482030c59 0x28c0da88630202 0xa4192819300fa) (w 0x25cc2cf407d8c82 0x197433087f707c6 0x8ac05185f30ca6 0x49c4f4820310ca))))))) (q (q (q (q (q (q (w 0x5bc40c81af0202 0x1c04880a08327 0x2860148857000a 0x6d64f386f10c55) (w 0x6d4019c0330489 0x1f40c9819b0c2e 0x13cc277883702de 0x146c23a887d097a)) (q (w 0x11c422f83cf0f06 0x53c1c78171004a 0xa41be80c30c96 0xe3c320806904ce) (w 0xcc32f4193829e 0x20dc0b7807d0326 0x11d425e84ef09e6 0x117c43e87830a36))) (q (q (w 0x940b88471079e 0xe3c32580c306fa 0x1932019c46f029e 0x1ba42f7807d89d6) (w 0x145425e837d0d02 0x189452c8521004a 0x53e01984a1043e 0x8dc01d804905d5)) (q (w 0xc741d180cb0eaa 0x16c40a781af0976 0xac41f4825d081a 0x4dc43a80290c7e) (w 0x30c23a8245025a 0xa841f7842b01f6 0x128410f86470f06 0x94019851b07ba)))) (q (q (q (w 0xec2fc807c8077 0xdf4122887514b2 0x146c28a84bd0f06 0x4b409b80fb081a) (w 0x87c15083ef0856 0xee01280330942 0x243c076822b0489 0x30c1cb803b0c86)) (q (w 0xfa4012851b0f06 0x87c1f7842b01f6 0x21415080330942 0x1d544b182368077) (w 0xc7402b82450196 0x6bc05184bb121e 0x16ac367868103e6 0x4240c2855d0abe))) (q (q (w 0x19144978a590c4a 0x146c0b7802913a6 0x11d430b80250f06 0x11c424f819b0a42) (w 0x128410f83dd0076 0x4bc09389c30066 0x1e0c28d816f0202 0xf7401d849f004a)) (q (w 0x1894356824480fb 0x1f43208a2d0de2 0x66c1be802913a6 0x11d430b84710c8a) (w 0x146c0b78101025e 0x127c01280330f06 0x1bc201dc3dd0076 0x18fc1be808504ce))))) (q (q (q (q (w 0xbbc32086250052 0x128410f864c80fb 0x20ec32140c38066 0xbdc31a82a90562) (w 0x168c37786cd0d5e 0x3b6014863f0b4e 0x1b4c31a87670c85 0x3b41b1831d0cfe)) (q (w 0xdf4238892f145a 0x113432380290c7e 0x185c03e82ef0c82 0xcc012803b08be) (w 0xad408283fa80fb 0xbdc271820b0132 0x1b3434d80c9018e 0x169c2d180770a96))) (q (q (w 0xa451683670e72 0x23743c44077833a 0x154436986430b16 0xf0c31a82450a32) (w 0xa431f8025040a 0x8ec07c40998c8e 0x6bc31a85331236 0x24100869f005e)) (q (w 0x26408181290222 0x940e28a210202 0x46429086170c8e 0x1dc05180a7014a) (w 0x1914516819f033a 0x274c03e8471125e 0x18fc1be86170186 0x118422686470052)))) (q (q (q (w 0xec22f82ef0c82 0xcc250821f004a 0xce1ec846f08ea 0xe4c1c787e113a1) (w 0x10b401280330e4a 0x28b43ee403b8732 0xe3c320837d0052 0x1de15880330e4a)) (q (w 0x59400780810295 0xc41e9843b043a 0xf8c133883907fa 0x1a6c36686670d32) (w 0xe8c3af85a30efe 0xc941b2859f0b56 0x20e4322400f8562 0x11fc03b800f0916))) (q (q (w 0xc940bd837d0052 0xe3c320803b0c96 0x26a2007c0330e4a 0xd2c3ff880300b2) (w 0xec325800f0146 0x1c941c7864106fa 0x1e2007c2b10066 0xc3417987dd04c2)) (q (w 0xdf4014864913a6 0x3c30b82b105a6 0x9741c78641064a 0xcc3928393007a) (w 0x1bec01986488063 0xf8421a85cf0b2e 0x192c3ed89d1089a 0xf3c1c780290062)))))) (q (q (q (q (q (w 0xf4392839304ba 0xac41cc80250066 0xbc2007c00f0c2e 0x40c366802304be) (w 0x1e1c01687110afa 0x46431280fb0372 0x18d41228009061a 0x3c43b580d903be)) (q (w 0x192c324864101de 0x1e0c42f82bf0552 0x32c11c851509e6 0xe3c524851b0be6) (w 0x1c941c9825d079e 0x190c0128033007a 0x27e403a4031801e 0x1418687dd145a))) (q (q (w 0xc418e83ab068a 0xdf4014885f0552 0x9741e7838f0c82 0x190c01e87250726) (w 0xcc3248025001e 0x13e41ff83e88063 0x1d843bb81e10e26 0xb8c1d984c901be)) (q (w 0x9741e789b30fb6 0xcc01e87250726 0x3c3218031004a 0xc34073400f885a) (w 0xa423d861713a6 0x192c324864106fa 0x116c3ed88610c86 0x9741c78025079e)))) (q (q (q (w 0x191c01e87250726 0x3e0198069001e 0x18d2018c6f306d1 0x14844ea40338372) (w 0x6e40fa403b8052 0x185c46086250232 0xbe41fd848d0076 0x16642c986ef0aee)) (q (w 0x40c3228a2d0182 0xdd401184770c82 0xeac0048635059a 0x36406f80dd01de) (w 0xaa4324852101e2 0x1c8c3258295053e 0xa416f831b053a 0x1c9400783c707be))) (q (q (w 0x1244b3403d804a 0x135405c82cd0426 0x13dc1bc847b12a6 0x3c014833b0536) (w 0xa5414e82df004a 0x46401882f280ef 0x11dc0cb8059145a 0x1904439834500ea)) (q (w 0xaa426b830700ee 0xb7c18d829d0e46 0x1c9400783df0052 0xf1c01e83b1063a) (w 0x1c403a4077804a 0x21cc1a282c7000a 0xc6c14e872309ae 0xa439283df05be))))) (q (q (q (q (w 0x1d60078025078e 0x74c11b80330c49 0x12f426a80b9095a 0x1d419d84f706f2) (w 0xbcc09e85910ebe 0x185c33a89d30eca 0xf41d8831d00ee 0xa7414a87230c96)) (q (w 0x148415482df0636 0xc1c32487250052 0x3c01283c707be 0x12f449485908067) (w 0x27bc15d82f50c4a 0xde435b864b04be 0xc1c39286a310aa 0x3bc1d6831d07be))) (q (q (w 0x374004883b0c6a 0x274c01988f10766 0x941e380290c2e 0x22643b0403d801e) (w 0x941e3872514a6 0x24142f54075801e 0x6e428d84a90472 0x18943da84bd07c6)) (q (w 0x28c412e82bb0c8e 0xf435b847b0c8a 0x1d4325885f10aa 0x37407786350012) (w 0x23c441d831d0196 0x135c01983ad0766 0xa401283c707be 0x191a019c725001e)))) (q (q (q (w 0x15f422586cd12f2 0x8e4122822102d6 0x6e401287830a36 0xc1c321863501aa) (w 0x1ed4427825f0c96 0x135c019883504ba 0xf600783df0052 0x28c20189d703dd)) (q (w 0x12b418e83770f02 0x16642c885770ebe 0x191c4e980e880eb 0x1de014897905ea) (w 0x19d409e89d30305 0x148423d844b0c2e 0x9c03d40798052 0x19d44e987e9028e))) (q (q (w 0x192401485210c2e 0x9e32380330c86 0x1f8c1428005068d 0x6c403c802708fe) (w 0x1d437785450376 0x40409280770b32 0x145428d84bd0486 0x97c3da803d111e)) (q (w 0x192c41a884f04ba 0xf7c1838a5309ae 0x3c01480250a42 0x1c9401986430c92) (w 0xf8c01b40278c4a 0xbe403c86470562 0x16442c986ef0f1a 0x13dc28680770b32)))))))) (q (q (q (q (w 0x191412f8299061a 0x68c434864b109e 0xa401286d5079a 0xcc3218649001e) (w 0x25a414240378e4a 0x1400380950126 0x9743da87db068e 0x135c1bc86b706ee)) (q (w 0xdc1ef80270172 0x1c940078029004a 0x8ac28d40278066 0x8443380f7040a) (w 0xa0c14080b50036 0x90c4f44037852a 0x40428a851b09e2 0x3c44f840b0136))) (q (q (w 0xf6012847707da 0x274c01d856305e5 0x40c08b86170cea 0x11dc32382b1007a) (w 0x208a01ec30d0052 0x1d6192858507c6 0xc3403c856300ed 0x1d40d580be80f3)) (q (w 0x28b403c86470b0a 0x1c9400780290c8a 0x192c1928649061a 0xcc32180270c82) (w 0xf7c01b803c80f3 0x1c940078029004a 0xde01986430c92 0xf612a89d30dbd)))) (q (w 0x11dc3238037076e 0xc94324830d0052 0xcc32186410c96 0x11dc01e8646806f) (w 0x2114491403d8052 0xc341db803c80f7 0xcc32183250c92 0x7b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30829600828698431366184966),(5,63),(6,56831271426894235342291427456484769871),(7,1777793),(9,76473745663672971351752855),(10,38689869393186286123597850),(14,6899911046515666509959),(18,2064513),(19,1080982121625952335),(20,1695873),(24,1508753709428424726),(25,131956093231183),(27,599235523271204582766515593295),(29,1360158009187491878),(30,72544072568006248162320463),(31,516155),(37,1094477526070411414),(38,75263971181234363581866067),(39,9335174031210079281335),(40,995415378242396298),(43,12766200861180406939674),(46,11142617080943813640206),(48,15827788350986566361114),(52,1056846),(55,13355924648408021327914),(57,623978908260229533159916683398),(58,287236849679589296934451019855),(59,12323006055623059693638),(60,73148867586816415108177999),(61,104878595014158172287361079),(63,1040449725516931207),(66,1974374),(68,1925232),(69,842273747041968275),(75,1121528812863676616),(78,72540272011778416244547622),(80,8929075412072568045697),(96,12323415951908559994950),(98,27717009470),(103,1695921),(105,1925222),(116,1925166),(117,1099011914909573335),(122,14228791503),(131,13208413748962376736809),(134,1035947225669755014),(140,12214525975),(142,4722780864068645797914),(144,1414190210337841178),(145,1035929630799093894),(149,8486326530506415587462),(153,1139547611231822045),(154,626470808524551736640463814860),(156,9298280542513307254996),(163,32340684347767820887670790),(164,13355924648406880313355),(171,103916265373864),(173,1914089222441615402),(176,287236849126132929328277053495),(179,1139547061408899277),(186,1892430),(190,76473745587107379573063794),(191,1661872248267030542),(192,4722645732437975711782),(196,465521978879489530049099808910),(197,8633923006042299809964),(199,100617193644179),(209,1094496220117393614),(212,16107577518),(214,131953543487656),(217,986403780873633931),(223,36272091640008663909163026),(225,968375087236817043),(226,1139544311555612853),(234,132507057750232),(236,1139547610090455154),(238,103916131229862),(253,8597218685024632193230),(262,36573105438660073663922220),(266,12323506031598225711118),(267,3449203),(269,8965964399368870363290),(271,136905371951218),(273,1414163272302936090),(274,886401642303830731208834768966),(275,1414162721943142426),(279,950362337122140307),(291,131955691249870),(292,38689869460746876463071270),(294,76171477315281164759916679),(295,9335169527061702738093),(306,6936839127603273488371326264623110),(316,1040450275608486035),(317,842274846687953050),(331,995413729243398294),(333,136903225057464),(338,12618554794363924963350),(345,9335151511563211866284),(349,9187577558973267247304),(350,129207314784410),(352,3099395317538511470598),(354,15436898479),(365,118207567044679),(371,1139513522210095274),(372,534855082268526168386226962446),(375,14564384972),(376,1504246261309063238),(377,1504246261309063182),(378,1504246261309030414),(379,1504245711217672206),(380,3449191),(381,1139544862318362840),(382,1859759),(383,968389382498336903),(395,16174973137),(399,8486497688185728516296),(403,16711885004),(404,34759827421229969580310534),(406,1094478076094898315),(410,8966171583096624423118),(433,1540279456911474758),(434,1540279456911474710),(435,1540279456911376406),(436,1540278906820018198),(453,136903762043084),(462,1558296054712647754),(463,1558296054712647706),(464,1558296054712582170),(465,1558295504352788506),(471,599232499111769452597506064552),(481,1094477526070509718),(490,12765628834750780792858),(491,599229175598796675348692066443),(506,579425458040067128680260427835),(512,75264635376620353927921863),(514,75264598429064819509657769),(516,1099011915244781735),(523,4612194984015730008106),(525,1121528813870317752),(532,8855486620552029077654),(535,828762948495360138),(536,1094477526070542490),(542,9335147005211651268781),(543,9335174031210683580598),(544,12322888959833724805134),(547,124806113878154),(549,1090000867967975594),(555,37480832969660159670714408),(561,542274261241364605049249054859),(566,1135039063399309484),(611,111834825621627465345155122),(616,1139544311555596466),(619,131955691233486),(622,9298262528113656627335),(628,4929195050789858443869563278016651),(634,4706088545754927845858890942316695),(638,14832853192),(654,113643749973274493660618808),(655,139104059367485),(657,100615649910926),(658,28992077886),(662,4612194984014522073136),(663,12282159242),(664,1914089222441812010),(666,224851335921670),(667,8966085996559346000006),(668,9335169527061367455961),(669,101717040849064),(672,3547451),(673,134705007009964),(678,8486326530506415587471),(679,16106528815),(680,136355885244595),(682,1139547611231617208),(683,13577380161131920351280),(684,76473745654669070766309552),(685,963886330949066886),(688,38689426536200734379425806),(691,4722780864068108902447),(692,13577587331113430081616),(693,8634008574435555172495),(694,5050891987919620723782104919621766),(695,1139547611231781052),(698,4612231017210124419128),(699,3547447),(700,972895731307700371),(701,576493741612089370),(703,1089990971020664967),(704,14020088512500852293692),(705,118761216123083),(706,100949254004974105169363023),(707,11585690314051038887983),(708,1139539913039519898),(709,12323478996806590316591),(710,1121514518809747640),(714,38689574240771459292577806),(715,3514703),(720,3449175),(722,3514711),(724,13356005721448725102666),(725,3416411),(728,3514715),(730,2842959),(733,133605831188693),(736,139104597270716),(739,28186771518),(740,128658296430691),(742,32342381650910976496230442),(744,936862535235256395),(748,3481969),(750,4722645736836559159318),(751,73450914547251691101208776),(752,136905573990569),(753,73148720008353628869181578),(754,118211594494102),(762,1040455772025438313),(766,4929066279031579836464804787617818),(769,4612231017210392854588),(770,576493741612023834),(772,4722875446807444832303),(773,102261762416683),(774,38690238436166247341850686),(775,4722911482202137542712),(776,28455206974),(777,28723642430),(778,972895730502393991),(788,1117010367546597430),(797,27918336062),(825,1094495120471548102),(826,11677868081),(829,38689574245281106435366974),(831,1094498968359362743),(833,103366643605651),(836,35063091961364546388115530),(837,842273747645841542),(838,576493191252230170),(839,38690090848697359949873208),(840,38690090808156165465628710),(841,1504258905759932423),(842,9003105606939157643476),(843,3099395317540793450536),(845,3481959),(847,73450729886136376067539078),(848,4464634545523806371902),(851,91277699689437103546294314),(852,8855473083357954695207),(853,1094478076094898346),(855,11142315338119512449038),(856,1094477525801844870),(857,118209782169742),(858,9298276039463032791218),(859,118211527385238),(860,93694038682141518159069203),(862,36573880323514957748928556),(863,37783101309053013345140784),(865,134702591033512),(866,139104596893867),(867,14832074842),(868,1139547611231568050),(869,136903627784342),(870,3481935),(872,11437499272096421175334),(873,8634067138824709456076),(874,16980353224),(875,3481903),(876,1695790),(877,639022),(878,842273747646120104),(879,1892398),(880,120409141239986),(881,134702725243050),(882,14698111110),(883,1040449725517127830),(885,4612194984016132833342),(886,4722830383871055749134),(887,3547439),(890,2698716878978810755363339769848559630921384075),(891,1139531116342476954),(894,8929210537655454359691),(895,120409073827982),(896,986407080079843475),(897,9799065678),(899,12550627462),(900,96217603424395),(901,102816082477195),(903,113811198787734),(906,103366642786331),(907,3383631),(911,9335174032310597918936),(912,1139547611097399480),(913,1139547611231748312),(914,16644964481),(916,2170443156859309931684232843091982),(917,1695856),(918,139104530301141),(919,990912328639307915),(920,8929260079443331440723),(922,133055537406035),(923,13208413754460270542886),(925,972895730905047175),(927,16644513965),(928,1099011914909311159),(929,1035943925054292115),(931,4722888963654916128830),(932,1974318),(933,41376927422658410936198717563786805270),(935,14429642890),(937,91269532426297),(938,8633918497494601515146),(939,1135009922515615898),(940,113809789468811),(941,102814740267142),(943,3416435),(945,91277847263391892178780174),(948,69521167655635012883234963),(949,120960977617083),(950,93695551328666912121282582),(951,108202661326189092844003375),(952,113643749955255696299327544),(953,4612194984014454964272),(954,1117027414004408500),(955,139102986346675),(956,118761685926023),(957,13577366650333306880080),(958,990912328974688403),(959,3481963),(960,8486475169637500305608),(962,9335169527061367455956),(965,57125729955436995786694682),(966,3416427),(967,139104060145781),(968,1103514963975757970),(970,4722848401019082522671),(971,120409074057386),(972,63145347830456800377835441619514777626),(973,977399329055998120),(975,132505916866767),(976,9187577558973267239112),(977,136903963369680),(978,14020088508102268911676),(979,38689869460746876731506730),(980,1925198),(982,8486331036855090659496),(983,1135041812513841332),(984,9298276039463032750258),(985,255041945181199821217651351566),(986,15906570445),(987,1089984367172657233),(988,8486470663288824971407),(989,8486470663288824971398),(990,118211393167510),(991,13208413754460270772294),(992,76473708734152178757460168),(993,13577366650333239574576),(994,986406528444915883),(995,15680786418221728710703),(996,118211594215559),(997,13577366650333239566384),(998,13208386729563971436582),(999,116010826260627),(1000,936862535503896711),(1002,8966135536155247419546),(1003,1121530463808970968),(1004,8929061902373466005673),(1005,1139547611231781084),(1007,133055739748507),(1010,9187564045973885362352),(1011,139104597410005),(1012,72544182662975247513673770),(1013,27717009467),(1014,139104597409992),(1015,1053958323832209555),(1016,12618090910408166268950),(1017,7600842269375960531078),(1020,120960977576075),(1021,990912328303599755),(1024,133605831123122),(1026,130306692276427),(1027,626472622208523650349258932396),(1028,9335151511563212128460),(1029,9335147007963584700620),(1030,9298240005717674803259),(1033,1053937981860438159),(1034,968374537145409671),(1035,134156727500883),(1036,8486331036855090684078),(1037,120960976576539),(1039,1121529912576630989),(1040,129207382007947),(1042,73148646198809848877400102),(1045,132505916866772),(1048,23287824446),(1049,599233709255209296722970951818),(1050,1089990971021205705),(1053,120960977551547),(1054,85222285721734),(1056,129205167079563),(1057,76473745650166570851860680),(1059,25569525822),(1062,4722848400468722704410),(1063,8929206035155875692742),(1064,1139544311555875029),(1065,76473192009122789901680778),(1068,73146911988722182323912850),(1069,8929066404872709161106),(1070,1932092624492609558),(1076,8929264583050610270409),(1077,138553297944777),(1078,1666466566462398514),(1079,9335169527061703000269),(1082,1094477526137757862),(1083,1508763056686776390),(1085,139103053750487),(1086,1139544862318362829),(1087,8929061901822569136274),(1088,27808651550416138681237526),(1090,136905572950073),(1092,9298280542513307295960),(1094,1139539913106481325),(1096,8929070911221921120426),(1097,1094477526137757831),(1099,842273746773524627),(1102,1121523865061089449),(1104,113643749955257346237980728),(1106,8966176069101918019757),(1107,1094498968963309715),(1109,139104597278893),(1110,130306826453197),(1111,9335174031209609765079),(1112,120409141239978),(1114,133605830647955),(1117,9335174029561080512725),(1118,133605160050835),(1119,9187568539678377894089),(1124,1121530463137759433),(1125,1089990971155439762),(1127,968389380350853254),(1128,111225898316026437949849648),(1129,8929066404873044705419),(1130,264950301641537240492568870991),(1131,9335174027911947329752),(1133,73146875099735434166681735),(1135,15975159621799385546774),(1136,136903761993935),(1137,1135041812513890484),(1138,1121523863249158325),(1141,120410617757883),(1142,102816485294234),(1143,981904030141407378),(1145,12618117945200271351830),(1146,139102986313901),(1147,1121529913046163637),(1148,103366643761299),(1150,15975159617400802197518),(1151,138551150141612),(1155,98416425255046),(1156,9150404786065024368662),(1157,69521315270132644193656966),(1159,1094498968963571890),(1160,1094498968963571893),(1161,73450582456316567458594962),(1162,108203104088588605979025455),(1164,8929206034605582499975),(1166,1612398074918617126),(1167,73450766923757856256327884),(1168,599232499111764944048062873734),(1170,136905573081177),(1171,1878064824006098994),(1174,128107534688406),(1175,1974499),(1176,1121530462130905270),(1178,120410684416142),(1179,1139547611231699154),(1180,8929210537655118545042),(1181,8929210537655118815371),(1182,117659959222411),(1183,100615649869962),(1184,101167352037514),(1185,1139531665762648237),(1189,103366643761291),(1190,101167351849095),(1192,9335169527061367193780),(1193,11745247375),(1194,9298262516566905512115),(1196,126458199138375),(1198,108202698242195238399959087),(1199,995415378779332754),(1200,4908912642396202648349303235002568),(1202,13355929156955920621615),(1203,833262149740863630),(1205,73148092724462484783751307),(1206,37783101309053563033845808),(1207,134156727500975),(1208,604187283206913101444439933078),(1210,75264598406562216347639958),(1213,1085497259615461425),(1214,8634062630277010899082),(1215,118209245298823),(1217,69521167655632812249342086),(1218,75264635363083714307678358),(1220,599232500292500697545736077446),(1221,8523238036351483216022),(1222,968375087236694151),(1223,9298280542513306992820),(1224,136901614297260),(1225,9334894775043940892811),(1226,38688983890914605919617038),(1227,936862535504150679),(1228,9003105611335123452051),(1229,8486430115490425069607),(1230,1139547611231748280),(1231,102266795712559),(1232,1094495120403939478),(1233,13208337187768711438383),(1235,1121530463808970936),(1237,8966135553199758000274),(1241,1139547611231649980),(1242,13872496542763753201720),(1243,950361788171845811),(1244,1089998668676251814),(1246,111829881547431942942285874),(1247,9335174029561348661427),(1251,138551150149809),(1256,76473745663672971553325268),(1257,13824811023),(1260,8965694149300797005883),(1261,1139547609419653304),(1262,8634098644228005576842),(1263,9003105606937009922230),(1265,98967926169768),(1266,1094498966950027442),(1269,69521167673662056447795350),(1270,9298276039463033053394),(1272,119310837670039),(1274,1040432681274458250),(1275,1094495120403906699),(1277,284758551601751309691830812694),(1279,12322934004626561294350),(1280,1035947767908229147),(1281,11142315349115366932527),(1282,968376736571383955),(1283,120960977592459),(1284,8855473103705027756171),(1285,69521167570066619963170950),(1286,8929174493463661822102),(1290,968376736504135827),(1291,842273747041992851),(1292,968374536943911051),(1297,1974378),(1298,599229175598801197092744413318),(1299,73148683042805687247913099),(1300,599229174639565999459250823302),(1302,126458200178759),(1303,109415387251655096578826282),(1305,824257699399393415),(1306,139104597401805),(1307,120410416005259),(1309,139102718132424),(1310,1094498968694874259),(1313,626468388938756412872705859722),(1315,8634067138824709456011),(1317,111610229284998),(1318,66801232157986431163744398),(1321,9335174031209676865718),(1322,972895731106586825),(1323,113809789468807),(1324,16644489273),(1325,1053963823470985419),(1326,118761685377159),(1329,37782879880570134352846890),(1333,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537776 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac11b80cb00ad 0x1ca409e85910c6a 0x2844e987e905e6 0x146c23f86170cea) (w 0x192418680290a42 0x9423b86470562 0xf419280330c86 0xdc01986430c96)) (q (w 0xde013864100f2 0xf607d847708d1 0x7dc31a87070465 0x274c20587290236) (w 0x185c33a864707da 0x84c080847f08ba 0x13dc26a850f007a 0xc6c20e82950536))) (q (q (w 0xa4012852107be 0xc3401986430e4a 0xf600787b50c92 0xf436a850d1191) (w 0xf6392800f004a 0xec25483f10925 0x1d7c2e986170cea 0x164438b847b0dde)) (q (w 0x1d403b86470b32 0x1134192830d097a 0x174c33a84928077 0x1dc323871708f6) (w 0xa741ef83b711aa 0x97401d84f7081a 0xf445d8645145a 0xc9401b844d0f6a)))) (q (q (q (w 0x3c01480250c96 0x190401986430e4a 0xde324830d004e 0x274403b83e110ed) (w 0xa445d8645145a 0x192418680330c86 0x1c940078723081a 0x1ed43f6403b804a)) (q (w 0x11dc20e86d51086 0xdc39184c90076 0x9c392800f004a 0xbc42da839c804f) (w 0x166201bc267064a 0x185c178810911be 0x97c0518625040e 0x1eec359858d08f6))) (q (q (w 0xd1c01b8641109e 0x190c39285210942 0xaa4324800f061a 0x296c1e686d5076e) (w 0x10c0038003004a 0xa40198051008e 0xea01ec3ef004e 0xfbc01e864b0346)) (q (w 0x296c06980330052 0xee01380330052 0x168407b80a306d1 0x28b402680c10b26) (w 0x10c15488350c82 0xb2c23b83eb008e 0xa7439180330592 0x135c01382df04ba))))) (q (q (q (q (w 0x3c01d83df0052 0x1f32013c0250e4a 0x164c32282f90212 0x11bc511858b08e2) (w 0x189423a86170052 0xdcc1bb825f0172 0xc74013800f0c82 0x7ec27b4033864a)) (q (w 0x162a01ec7d70077 0xa406a83a10b6a 0x11e32382b10c2e 0x4640f787c70ae5) (w 0x18d433f862514b2 0xfa425d81af008e 0x148423a861708de 0x11c43228267076e))) (q (q (w 0x1cb441581a30c82 0xe64013800f004a 0xcc10f864b0052 0x27a023c027063a) (w 0xd7c25c80870eee 0x1a52026c3cd099e 0xd841cc83ef07d2 0x134415850d010a)) (q (w 0x11c007864b08b2 0x9c18e8033004a 0x19040d181d4809b 0xcc3258047009a) (w 0x9c00780290732 0xb7c23786d28067 0x190c1e383ad07be 0x11e0078029004a)))) (q (q (q (w 0xce013831d0066 0x9a026c9610681 0x127451d405188e2 0x235c0ea40758842) (w 0x94007802700ea 0x20ac26987e680eb 0x190c158868880ef 0x9c10f803307c6)) (q (w 0x9425e83c7076e 0x1dc23786470c8a 0x94007802700ea 0x9c238800f09ee) (w 0x108438f87ec80ef 0x3c012807500ee 0xb7401b4075804e 0xa5c092864108ae))) (q (q (w 0x9043ef80ef0202 0x75c28b82370486 0x4f409f844d035e 0x12a42e68435095e) (w 0xfd430b83e30c6a 0x140423884750c8a 0x9c2508167090a 0x85c2d7877f004a)) (q (w 0x191c158839d0b5a 0x11bc1db803300ea 0x145201bc643004e 0xdc17d40758932) (w 0xde012800f004e 0xd542c287810c81 0x20ac36683070632 0x12a41db85e707be)))))) (q (q (q (q (q (w 0x191c15883e30d12 0x12f4238846f0c8a 0x3c0148643006e 0x1d201bc033004e) (w 0x11c1ef882b06aa 0x9c01b8399078e 0x1e2a01bc025001e 0x113428c80d50562)) (q (w 0xcd439684cf0c86 0x192c0128029079a 0x190a023c647006e 0x20ac1db83c707ea) (w 0xcc0138617008e 0x11d40288025001e 0xc2023c0270c6a 0x19042c2811904ce))) (q (q (w 0x133c42886430e82 0xf7c4158307066a 0x3c01380330052 0x191401b864b004a) (w 0x11c02883e90c8e 0x11d43f78342801f 0x99c44081190cfe 0x190c0d182b10c82)) (q (w 0x3c1db83c7079a 0xa432383e9008e 0x192c01280270066 0x11bc0288645006e) (w 0xc1c179400f804e 0x4ac04880f6804b 0x2bc003800500e2 0x3e0078068804f)))) (q (q (q (w 0xe7a014c0db1325 0x2d443f4031864a 0x85c2e34033800a 0x176430840378956) (w 0x1461de89d8808f 0x141a034c5a506d1 0x90c4a14075908e 0x1e6493863a80ef)) (q (w 0x1b34308407d864a 0x21e0ad86108103 0x13fa04cc1e111c9 0x184204dc4f70d86) (w 0x14a403a409f8efe 0x2540e94075889e 0x146426980f48143 0x82430740a587be))) (q (q (w 0x269c471841a817f 0x21e15880868183 0x11bc49789e50315 0x15a061c1c701fe) (w 0x1efc32240c78e6a 0x34e43d85388193 0xcbc16682e30f09 0x3661e3897d0766)) (q (w 0x18cc29587710c59 0x3b6040858481cf 0x3e6133885d0c25 0x4e2082c38d0f81) (w 0xc7a09fc92d1342 0x10ea0a5c7a3071e 0x56442c409f813e 0x3c31d414f9082))))) (q (q (q (q (w 0x5960dc868c82b7 0x25f20b8c17f0929 0x38600380e10fde 0x220bfc1591295) (w 0x6161bb8a5d0676 0x194201bc3e3006d 0x196c32b8655137a 0xd4427d41938ca6)) (q (w 0x22ea0cbc7af068a 0x19020cec0f511c2 0x210a0cfc64b054a 0x107408086d500ee) (w 0x1da0d5c9b9083e 0x11c24b4077879e 0x4ec151802a808f 0x18744fd861a8057))) (q (q (w 0x4ee31086190c3e 0x190407c873106c9 0x171c2d082170326 0x6cc23980f98016) (w 0xe4c1be800f04ba 0x65c06d80a3035e 0x11bc05c84210392 0x704060898f0a5e)) (q (w 0xf7a060c1cb03f2 0x30427d89550936 0x7e40e081cb131e 0x1dac00780f88183) (w 0x11cc4f889b908de 0x2e405182350a86 0x11cc0c940f986fa 0x85c377818300c6)))) (q (q (q (w 0x4ec00585c70a4a 0x8a40ac8471144a 0x1e440cd80f9027a 0x3c27c837d0056) (w 0xa407d842314d6 0x11d405c80db0182 0x28c0e481cb035e 0x14bc00181fd03f2)) (q (w 0x3c00586128057 0x67a07cc85d0183 0x171c2d28217098e 0x190432183250182) (w 0x6bc007864b0016 0x2e40fc80a30396 0x107427e876a8277 0x15b4014898f032e))) (q (q (w 0x7e40e081c91412 0xfb4015800303fa 0x1bf449d80db144e 0x14bc09d81cb0172) (w 0x118c0b786f48327 0x24ec37e82bf0326 0x4ec5138a2507ae 0x7240e580b901b6)) (q (w 0xac29780030382 0x4ee1aa83468057 0x276a0c9c15102f1 0xc3417a41978726) (w 0x6ce094827a833f 0x4320dac0a906cd 0xac101410d86de 0x127c278873e837b))))))) (q (q (q (q (q (q (w 0x12dc355816d13c6 0x71e0e580fb0f5a 0x5bc24f84f10f61 0x1eb40e381770486) (w 0x71e0e584b701f6 0x4dc3d8850f093d 0x4be25b812f0422 0x4b424f850f0495)) (q (w 0x40409788751032 0x30c23781c70316 0xc5c25b847508e2 0x4b60e5892f1002) (w 0x4be010801f0785 0x4de045816b0d05 0x19fa0b5c6830011 0x22c0478137088e))) (q (q (w 0x101c34f408b800e 0x81402588b505fa 0x22e0e580050116 0x81420387a907d1) (w 0x37c4d541378396 0x93427983790317 0x4bc025808b0486 0x4a425b81e50202)) (q (w 0x4be0e582050402 0x8620c5c1cb0315 0x120c0c5873b09e6 0x46c080812f114a) (w 0x814094804b0116 0x72c10084b703ca 0x12c045812d0eb6 0x4543ad411b826e)))) (q (q (q (w 0x72c102804b0236 0x2d4004411b8116 0x3fc121875701b6 0x47a094c08b0396) (w 0x79c0ee896f0812 0x13a4004412d81fa 0x2e409681750eb6 0x4a404581cb016a)) (q (w 0x2d40b541298236 0x46e08d8129065a 0x602094c83d0255 0x2d410281030a9e) (w 0x18fc239847d0252 0x8cc118813d008a 0x1160058617001e 0x190432589bd0c85))) (q (q (w 0x85c094c6470c8a 0x3dc06f812d8b8e 0x11f423c800f00da 0x46c01581af0016) (w 0x191401b864a825f 0x4d201bc00f0c8e 0x4de1e38327014a 0x20aa0b5c3cb10dd)) (q (w 0x8da0bac3c705de 0x1fec02488090aa2 0x38c1e383b10766 0x6f60de81fe8317) (w 0x71e12c832f0ded 0x37c03580b501ed 0x75e10881bc83ab 0x11d406141dd8222))))) (q (q (q (q (w 0x77e12d880a8187 0x1fe20f0c0051415 0x1448541e3878a 0x7ae12886a683cf) (w 0x14da0f7c72f148d 0xef453141f18006 0x84e293851c83fb 0x209210ec0071485)) (q (w 0x2c292421f8016 0x8a6294860c8443 0x53a119c0db1451 0x2c01b414f800e) (w 0x8ee0078908806f 0x4fa04ec00b0139 0x27c444e413f8722 0x11f410882030816))) (q (q (w 0x432125c41f0226 0x14ac347410d803e 0x87e007821e849b 0x25aa128c2510ac1) (w 0xe3c082425381c6 0x2ce0598768820b 0xd9211dc00b0475 0x2212ac4bd102e)) (q (w 0xeca130c04114ba 0x34e1e380d3100a 0x1ba0bac32f02e9 0x27fa137c3a3094e) (w 0x132c20040818102 0xcf40e784ba84e3 0x26cc0bb87da839f 0x9f6133836284f7)))) (q (q (q (w 0xe141c3820b0419 0x2964051876c841b 0x2c35980f70c4a 0xa0e30a80088503) (w 0x1aaa142c32709fd 0x1a7a144c32d02ba 0x18a4073428f9126 0x18c0d087b281cf)) (q (w 0x1914450864c8527 0x3c06285ef0c92 0x1914468864c853b 0x23d2150c00f0c92) (w 0x1d1a151c41d0daa 0x3c00583250f1e 0x18e2152c16f02e6 0x540658a01046a))) (q (q (w 0x2c15283e3001e 0xf1c1db816902de 0xa9632382a311ea 0x12042e985570ca5) (w 0x66c00781a9018a 0x1b542108663081a 0x2c47a83c7054a 0xa9e0078610854b)) (q (w 0xa9c36687b70b09 0xf1c332867105da 0x12040d442ab91ea 0x19a433682ab0cb6) (w 0x2c0b781730ade 0xa8c36a8421054a 0x213c32041a991ea 0xf3436a82990352)))))) (q (q (q (q (q (w 0xf1c0b781730ade 0xc940b041a991ea 0x58632986370c4e 0x188c151c00f0acd) (w 0x1a6c15342a58c56 0x1ec1ce42ab92ba 0xaac32f87310c72 0x1ee4cf8161054a)) (q (w 0x19a432d82ab0c61 0x190430b899f00f6 0x11e4427817f075e 0x107414c847b0bc6) (w 0xaa425e84f10daa 0x10340d4844b0a2e 0xedc0b480fb01fe 0x5cc2b783cf079a))) (q (q (w 0x1ee47a83c702de 0x5bc0b9856f0c95 0xedc06a801482c3 0x5840078643007e) (w 0x190a01fc8f5078e 0xa9647a81a9878e 0x47406582350c69 0xa94192800f0016)) (q (w 0x5bc47a83b702d2 0xfe3208161007e 0xa5c4c4818f0e85 0x9b413a809b09ea) (w 0x213c36a829504e6 0x3ec2b7807b007e 0xf3c1e6816f02e6 0x145a01fc8f5078e)))) (q (q (q (w 0xc34150407b89b6 0x1ea04dc6490c7e 0x5bc47a83cd007e 0x68a03dc0ff02e6) (w 0x23d41e3807b019e 0x184436682f680f7 0x47615882f2819f 0x58613383e30f7d)) (q (w 0x1b520b4c44f0ef5 0x13242f0416f883a 0x3c41880c6831f 0x9b60a28604818f) (w 0x9ce324824d0c89 0x1944329807d0cb5 0x18443bf843480fb 0x3c32186470562))) (q (q (w 0x1f419380a4854b 0x7dc011407d8016 0xa6c14a829f0012 0xc9c1ef80f10636) (w 0x1b2c014807d05da 0x1dc00780fb0276 0x23e423088ab097a 0x8c40158235035e)) (q (w 0x1f6121851b02da 0x4dc42183270505 0x1dc269807d01c6 0x23e4230888d1156) (w 0x90c28d816d046a 0xdc23e84d680fb 0x5b411881af097a 0x90c28d8461111a))))) (q (q (q (q (w 0x1f43ba83df09b6 0x4b203ec0ff1156 0x90c11881af001e 0x1f41e3847d02da) (w 0x2e414b40a58016 0xf341a38077014a 0xf1c0b6824311f2 0x6bc01b40a580fa)) (q (w 0x120425e82ed008a 0x11f412180a50a2e 0x5fc2f1404588f2 0x90c03b845d02a6) (w 0x64a052c07d078e 0x1dc01c8327007e 0x13cc0de40398486 0x1540bc803f031a))) (q (q (w 0x120c0a682350072 0x1dc07f89510a2e 0xe602280a50486 0x120c4c289530311) (w 0x3c647c82310056 0x3c4241873f085d 0x5cc0b6802911f2 0x90c07d80390a1a)) (q (w 0xe602280a500fa 0x1e2022c2ef10d1 0x2c19280150e2a 0x12f400783b70486) (w 0x1cfa078c64100fa 0x240fb82770356 0x8c447c802913ea 0x3ec07f80f10d8a)))) (q (q (q (w 0x1b5405280390486 0x1404363864b00fa 0x11436a40a580fa 0xf1c03b8039014a) (w 0xc5c3f2403980fa 0xc9c01f83cd0daa 0x1f401c824f08c2 0x224a01cc24300ee)) (q (w 0x5b4004856f0e7e 0xe4355832d0116 0x153c3e540398486 0x194128403f8c92) (w 0x2ac35c40458286 0xb5416e843480cb 0x15540c7815680fb 0x277c27d40a59366))) (q (q (w 0x26cc02782448157 0x7aa027c1c504f6 0x4141ef40f1828a 0x4161cc864f0d8e) (w 0x2541bd83030f75 0x3dc1cc857f046e 0x1d644c440958942 0x12842bf80950012)) (q (w 0xbda04ac0f70732 0x1c42d412d8b2e 0x1fcc11786e6826f 0x15fc04a81370012) (w 0x25607b83990942 0x254c11b847f1305 0x12842bf80950e1e 0x1fca04ac0f70732)))))))) (q (q (q (q (q (q (q (w 0x944322813788fa 0x4f402081950c2e 0x3c312857f012a 0x3dc02c83990942) (w 0x4ee0a981b2812b 0x28540c881370245 0x15fc0208009140a 0x3dc1cc84a1012a)) (q (w 0xdec12f8994812b 0xac41de82e91196 0x191c005800f0c86 0x19242a7896c8247) (w 0x8cc1db823908e2 0x47c32781231076 0x12c02c80fb1326 0x2402186470172))) (q (q (w 0x254c30b87030032 0x23fa08fc6b3142e 0x20ec11982370352 0x6405c804b0732) (w 0x193a09bc6b30086 0x262409181131326 0x1c0c3ac811f026e 0x12c00c8a170012)) (q (w 0x47e35980590172 0x11c4324830d0b29 0x3c321857f1312 0x2c32380590172) (w 0x62a091c70305da 0xf1c06c80d31056 0x71c12186dd0422 0x3ec47f40d98c9e)))) (q (q (q (w 0x4fc27e41438a02 0x20ec1db86030c9a 0x297419780090086 0x14040a1879b06ee) (w 0x48c458823901b2 0x80c38181c105da 0x2c08f8897040a 0x2e4025864b0d66)) (q (w 0x112c52e8a4a81b3 0x54c11a81770f36 0x61208fc1c10dba 0x50c0bf857506fa) (w 0x19340058207040a 0x48e05c82030422 0x71c12e86b70209 0x47c091864f0b12))) (q (q (w 0x80c102804b0c96 0x41635980b9112e 0x4142bf84771311 0x1acc44b870305da) (w 0x262a082c0b90096 0x10c4c4844b02ee 0x7dc381800905da 0x25411b82350392)) (q (w 0x2e4025864b0c86 0x47e35981050032 0x4dc0bf81770895 0x12c35980410086) (w 0x47e08f81050172 0x28140e4813b046d 0x41400c811f0012 0x1e6c4a641058d66))))) (q (q (q (q (w 0x70407d800904c2 0x1f143aa88130392 0x36402080950c86 0x1acc025864b020a) (w 0x256406740958172 0x222067c00b001e 0x2c320800f0102 0x366237854e8113)) (q (w 0x191400780590dda 0x416035861708ee 0x11bc139838f0c99 0x2504103837d0016) (w 0xc1bc81050c4a 0x6400d8477002e 0x1402c87030112 0x292044c4770c8a))) (q (q (w 0xac406740a584f6 0xb02082c6430c8e 0xc8c037803504d2 0xbdc03e828d0656) (w 0x47433d83e307aa 0x18443bf86cd0562 0x153a01ac6130b62 0x103c48a406f862a)) (q (w 0x21fc097820480fb 0x32c52b411f85da 0x2d410281af109a 0x19242a787c28247) (w 0x6040818122825f 0x2c0a284730a9e 0x1b6c3238635001e 0x295a091c00905da)))) (q (q (q (w 0x11e40914137816a 0x2406f81368247 0x47c1cb413b8246 0x96c18887b50fa2) (w 0x11cc404851504ae 0xedc1de82a90c9e 0x4dc06580150746 0xc94007800b016a)) (q (w 0x46c32586410c86 0xc943a384bd05da 0x19141f1813b0c86 0x192c06085b108fa) (w 0x3c176800b0236 0x191c32081230012 0xc002801588f2 0x48e05a8204823f))) (q (q (w 0x236a09bc5a506c9 0xe3c39d413b800a 0x3c110413f823e 0x54e05d82fe8287) (w 0x26ac049808f0095 0x6b20abc1cb0cfe 0x27b43bc40fd81fa 0x5ce031811c82db)) (q (w 0xdca0bfca550f01 0x6161c5825d04e2 0x6d20c4c20903e5 0x43c0eb418d8706) (w 0x8c437186dd100e 0x1c1c04a41938566 0x6a61e383b2812b 0x30430785a504a9)))))) (q (q (q (q (q (w 0x3c05c86410706 0x476186811c8357 0x2c10381f90355 0x20d5c64d0146) (w 0xd940c380110106 0x14942d286ef06ce 0x191c0a2884d0182 0x3c0f4847713a6)) (q (w 0x49436f83ef0016 0x28c23e86410c6a 0x2e43208383005e 0x21d44a081ff035e) (w 0x6089864d0356 0xf8423884170c91 0x84420f899d0c9e 0x92c1f38647028a))) (q (q (w 0x3ec00084050c6a 0xe0c07c40018dbe 0x190c4e9811c8023 0x1924323863f0316) (w 0xfc32780290496 0x3042cb863f08e2 0x2c36f80c50ba6 0x20e32383ed001e)) (q (w 0x274c07dc54f0d5d 0x1bbc041863508e2 0x1b7c005800f0a4a 0x8fc30140838c8e) (w 0x20ac198817e823b 0x782092c79f07be 0x2974004807104f2 0x2940b787228317)))) (q (q (q (w 0x6ae21f864a82df 0x1e20d6c90f0c95 0x5960dc81651036 0xec20d9c25f0ba1) (w 0x12ec32541b5878e 0xc741f084a7038b 0x75e18e8136838f 0x19020f5c6c90c95)) (q (w 0x7de1be838f0fe2 0x192a110c7b10c95 0x2ac3254231896e 0x8ce18682928157) (w 0x15dc122c00f0a49 0x93e40686348497 0x1922023c00f008d 0x18c4cd40c98192))) (q (q (w 0x96e031865884ab 0x192a130c3390c95 0x12e43254269896a 0x9ce358864a84e3) (w 0x74a13bc4b30c95 0x12841a341d38942 0x9ee264864a84f3 0xd12141c00f09c9)) (q (w 0x12841a4428d8942 0xa5e19f864a8527 0x125214dc4b10c95 0x3c247429f801e) (w 0xace007850a8557 0x141a15bc00f0921 0x3c28442b9801e 0x72e0e5864a857f))))) (q (q (q (q (w 0x4e20e6c1cd0c95 0x19fc32541398942 0xb2e00785dc8593 0x192a166c3c30c95) (w 0x207c32541df83be 0xb56250884e85a7 0x31216bc8510c95 0x3c30740c5801e)) (q (w 0xb7e00785c685bb 0x192a172c00f0c25 0x200432542e98b76 0xbde339864a85eb) (w 0x20d217dc8af0c95 0x1a5432542ff8942 0xc0e00787ea8603 0x192a184c4a1117d))) (q (q (w 0x1284490430b9226 0xc7e488864a8623 0x192a191c4a110fd 0x1284469432b91ee) (w 0xcc62508888865b 0x1652199c9750c95 0x3c1244337801e 0xce635a864a8493)) (q (w 0x192a19dc96f0c95 0x21d432540eb81d6 0xcfe268864a867b 0x13721a0c00f0d21) (w 0x128440343438942 0xd1e007857a868b 0xd2600785fd0c95 0x192a1a5c7d50c95)))) (q (q (q (w 0x26843254357914a 0xd6e4cc864a86b3 0x1e621aec4a10895 0x3c3ca435f801e) (w 0xd8e4d9864a86c3 0x6021b4c00f0f4d 0x3c3764181801e 0xdd6007860486df)) (q (w 0x18221bfc4a11121 0x177c3254381801e 0xe1e4fb864a870b 0x94a1c4c4a10fb1) (w 0x128410f42538942 0xe4634f864a843f 0x192a1c9ca3d0c95 0x12840b54397914e))) (q (q (w 0xe6e2508a0c82d7 0x26221cfc4a11231 0x7c432543a18942 0xe8e25086fc83e3) (w 0x192a1d4c8b50c95 0x3c12841a38346 0xcd619a864a84a3 0x192a04ec00f0139)) (q (w 0x10f4325421b8436 0xeb648f864a8757 0x192a1d7ca530c95 0x3c02843b1917a) (w 0x128401940518c96 0x59e25081668067 0x192a1dcc4a11371 0x128441943c38862))))))) (q (q (q (q (q (q (w 0x4d62508134878b 0x192a026c4a10099 0x1c8c32543c9926e 0x4e009864a8797) (w 0x5c2099c1330c95 0x3c04f4171801e 0x21e0078086813f 0x53a061c0c30c95)) (q (w 0x3c076414f8942 0x46e08d864a81db 0xda094c4a10251 0x128406940378942) (w 0x12e025864a81a7 0x232a1e6c4a110b5 0x22c32543cf8942 0x1e600780788117))) (q (q (w 0x24e2040c00f0101 0x128406343d38942 0xa26144864a818f 0x2fa1ebc00f1099) (w 0x63c32540bf801e 0x73e0e7864a831f 0x112147c28f0c95 0x3c1364045801e)) (q (w 0xd6007803484db 0x4ea0c2c1850c95 0x294325413b8942 0x28625080a0814b) (w 0x192a0b6c16d0c95 0x55c325404f809e 0x64e250819282af 0x20a000c0010c95)))) (q (q (q (w 0x49432540838942 0x5be0b7864a824b 0x172007c00f02c9 0x16c402b405d8cea) (w 0xc7400582e502cb 0x11ec24080cb0f92 0xa721edc97f01be 0xcec14ec4bd0016)) (q (w 0xb40988199045a 0xe341b58a590046 0x8e23f8475071e 0xc6c3da829d0a29) (w 0xebc1ef827514b2 0x9e40d1802306f2 0x11fc23a8005048e 0xf6c4bf80df0902))) (q (q (w 0x1932011c06b016e 0x2c3228649049a 0x1de4365837d14b2 0x2dc23f84750046) (w 0x8ac11681928047 0x8c16688150072 0x11ec23a80b712fe 0x259c4b8402387b6)) (q (w 0x20540ed822d0686 0x11d44bf8203059a 0x1ac05b83db08fe 0x271c1bf402d8046) (w 0x9e207ec19901fa 0xbac1774131848e 0x4c43bc83d907ba 0x3f40a6805308ce))))) (q (q (q (q (w 0x12041688475000a 0xb41ed847b0006 0x25fc06f802300d6 0xb9418e8164805b) (w 0x3f6005816d00a7 0xb407e80530d95 0x2dc06580230016 0x37c23d848105fa)) (q (w 0x28bc321402392fe 0xac4137402d8c8a 0x3f6062860080a7 0x2c1de806105c9) (w 0x596011800880c3 0x233a0c9c0d701b6 0x2c407b8195045e 0x596011819302ca))) (q (q (w 0x8d411b806700e5 0x64c0b28a1902aa 0x4c11d40238046 0x28c17e810112ce) (w 0x8dc0d788ed065a 0x90c50c870b00ce 0x5940aa82350046 0xd7c11140238326)) (q (w 0x19e06a83bd047e 0x22039c4bd057d 0x14c20b2c97f0e12 0x18fa0c9c2a707c6) (w 0xa9a0ccc64703fa 0x6e401b41fd8dae 0x245431240378c4a 0xf5a101c6450c8e)))) (q (q (q (w 0x168416f42238372 0x5c2117c7f1045b 0x6bc138423b8562 0x9be4d186448487) (w 0x2aa06ac0d50c85 0x274c08240ab86fa 0xee432241058c7e 0x103402e819f07e6)) (q (w 0xb9402386ef0b2e 0x12142a7800b048a 0x164166830d0c2e 0x254c00c801b002e) (w 0x17d402340178e06 0x37c4be875504ee 0x6c00182ed0016 0x224381830d0032))) (q (q (w 0x164312836f0c8a 0x254c30b84850a9e 0x9d419b864284eb 0x16400580890c8e) (w 0xee2044c703061a 0x19140448047081a 0x164005862506de 0x12142a780190036)) (q (w 0x1c0c18689530c2e 0x11341ae4017802e 0x19142e98083053e 0xf0c3208081018a) (w 0x1c1c176800b012a 0x11dc3234047861a 0x60c14f82f30866 0xb9437785d30b2e)))))) (q (q (q (q (q (w 0x153c0058245018a 0x254c1868617090a 0x1912041c0590e06 0x11c312808306de) (w 0x2402180410a9e 0x254c3818617002e 0xd6200bc059090a 0xc2c0d683a9011a)) (q (w 0x11e25e82428087 0xb92041c0db0659 0x8fc327406980d2 0xc61de80308113) (w 0x64a046c0fd0f49 0xdf414140fd889e 0x4ee05d813a847f 0xa4a05dc0bb073d))) (q (q (w 0x90e176811b0746 0xf7a116c22d06c9 0x22431a4275949a 0xcbc07a82748113) (w 0xc142c182ce84eb 0x3142e982a0853b 0xc4c183847d0576 0x2c30b806f06aa)) (q (w 0x3d418a848106a2 0x15dc1408644853f 0x2c30b847d048a 0x63c29d80128503) (w 0xb841e8828103b2 0xc1413a83e904f2 0x11f424080ef06a6 0xdb41b883df01e6)))) (q (q (q (w 0xa72009c29f011e 0x3ce18283df074a 0x7c079837d0459 0x19042ad800300da) (w 0xc74051800b0026 0x1b1a009c479053e 0x2243238649011a 0x11e41e3811b08e6)) (q (w 0xd4c4af828d0732 0xbb400583df076e 0x7e00980b9011e 0x4344cb82c30011) (w 0x23c00f88ef08fa 0x7e00980b9016a 0x193a008c0110c99 0x190c0ef80890d7e))) (q (q (w 0x281c32486470526 0x185c03780090486 0x3d41a98315060e 0x2e400f84790902) (w 0x4e0478013016a 0x68a00fc77703a1 0x95447e406d84f2 0x622037c181048a)) (q (w 0x740de408f8152 0xe2a00ec0ff041e 0x3ce13d80a510fa 0x221207ac50d07bd) (w 0x1e4165822f097a 0x2c2e4809e80f3 0x147c136409f885a 0x11341cc80d50546))))) (q (q (q (q (w 0xac40a2800b010e 0x3ce0d180f2810f 0xbb404381990c9d 0x402043c145085a) (w 0x31c320410d83ba 0x626197825c818f 0x3e2086c01d0219 0x77c0be40f984ce)) (q (w 0x6bc25e823082fb 0x666005824a831f 0xb9a062c00b0189 0xb2a0e8c1010dba) (w 0x7f435741dd8016 0x7f600586170cd6 0x8b60ec833f0431 0x23e0058109011d))) (q (q (w 0x61a0c1c00b0305 0x2c0f941878016 0x7b600581ec83e7 0x15d20fac00b03e9) (w 0x2c16e422f8016 0x91600582de8487 0xa9a0adc00b02b5 0x2c3a5424b8016)) (q (w 0x97600586ea84ab 0x1a82124c00b0491 0x2c1a042758016 0xa06005834884f3) (w 0x14b2149c00b0ee5 0x2c1b4429d8016 0x6060058180853f 0x8a2126c00b0499)))) (q (q (q (w 0x2c1c042298016 0x1d600580748543 0x202076c00b01d9 0x2c15240818016) (w 0x2fe00580be8547 0xd2032c00b00c9 0x2c00740358016 0x176005805c801f)) (q (w 0x3f2037c00b00dd 0x2c08e40fd8016 0x1a60058068823b 0x64a046c00b0119) (w 0x2c3b141938016 0x1e60058078854b 0x7ca005c00b018d 0x185c35481430aee))) (q (q (w 0x8e414040c78c5e 0x90c02381dc8503 0x1b6036895e808f 0xed20cec3150339) (w 0xb0c06e8a370026 0xaee3778142854f 0x1cda0e7c1cf0085 0x1fa161c24d05b6)) (q (w 0x4da03fc3e904ee 0x2fc0ee80c1094a 0xa3205fc2090152 0xce40ff4137848e) (w 0x52615a814883bb 0x7d20ffc60b0c8d 0x4b406042098146 0x14c113412d84ce))))))))) (q (q (q (q (q (q (q (q (w 0x886497822080a7 0x76e0f281db04e1 0x42416180a303e5 0xde41e7837a83cb) (w 0x193408e864e83e7 0xafc33742278c6a 0x8e41db84bd0a22 0x61412c83ac848f)) (q (w 0x53430b41858716 0x7d40d781c6829b 0x11a0e3c1090ede 0x16e2023c0c103ae) (w 0x16020ebc3e50a6a 0xedc1e386c70112 0xf8411842718732 0x40c10382c284ef))) (q (q (w 0x1eec1d0839b0f9e 0x115421b428d8276 0x103411f41418282 0x202211fc49f07be) (w 0x54c00442b585c6 0x54e1cb82a704c2 0xe12039c3b700e5 0x32215fc2610bca)) (q (w 0x83c0e142c38b92 0xb2e10883888387 0xf2162c2c50791 0xf6130827b05f6) (w 0xc7440488ad0a29 0xb3e25584af097a 0x61613082d30309 0x51a168c1091239)))) (q (q (q (w 0xf4a0a3c1bb0362 0x37600380dd058e 0x23e2d38577011d 0x75c05681c700d1) (w 0x99c3b7804500ca 0x50c2bb842d0212 0xf22022c24505f2 0x792032c1d9136e)) (q (w 0x50c122857705f2 0x2fe1c180be815b 0x3b20d8c40f04f1 0x43c30b41bb861a) (w 0x45608a8616821f 0x1c2035c06b0c2d 0x5ec0ae407182f6 0x69e0bd81a682bb))) (q (q (w 0x185a0aac1550c2d 0x65430b4117822e 0x6460c88616832b 0x15a20ebc17b0905) (w 0xbf430b41e582f6 0x9e60bd87ee84cf 0x4aa16dc17b0621 0xcb430b412b82f6)) (q (w 0xb7e0bd885285bb 0x185a170c9670c2d 0x1c3c30b42e5902a 0xbae0bd835a85cf) (w 0x782179c17b0721 0x1c2c30b41e182f6 0x86e10d861685f7 0x153217ec17b0ea9))))) (q (q (q (q (w 0x5ec059430b82f6 0x9e0bd80268167 0x38210ec17b0439 0x75430b40e182f6) (w 0xa260bd828883ab 0x62a147c17b051d 0x5ec02e418b82f6 0x5960b2861680bb)) (q (w 0x185a011c0230c2d 0x5ec0fe40838106 0x31e0bd80c683fb 0x185a0bdc2cb0c2d) (w 0xb1430b428d851a 0x4ee09d8616858b 0x5ca03cc32500f1 0x63c0f64173861a))) (q (q (w 0x17bc4da86d1031f 0xf840a18577018a 0xbe4207810907f2 0x19143248a59048a) (w 0x18d423781ed83d2 0x28b40c642cb81d2 0x7b60f68634831b 0x7ea165c2cb0c99)) (q (w 0xc4627f84fb10da 0x18d432280450c7d 0xc461c78310808b 0x81c18881190c81) (w 0x191408486d103ea 0x85c0a1857703d2 0x11e431a81b9048a 0x9ba103c2cb01d2)))) (q (q (q (w 0xf8419383cb081a 0x81c13d81ab146a 0x7a4074824505f2 0x104434b41ab8596) (w 0xbdc1f082d084df 0x114320838f0086 0x91417c81e90c8a 0x81c07484790596)) (q (w 0x193c0288642808b 0x6ac1038635008a 0x15dc0c7404588ee 0xb3a028c1430486) (w 0x91410b83c70b92 0x63e31a81b9008a 0xab412e81a504dd 0x1314261830d0526))) (q (q (w 0x172401b81410b52 0x193c324863f0c8e 0x1b640ad878d0c8a 0x1140f48635031e) (w 0xee1c7803a8283 0x41c26082630d2d 0xd3401d864d0f7e 0x12f42298451063a)) (q (w 0xdc1518129095e 0x192431f86470b92 0x6e417c81e90c8a 0x5040228245042e) (w 0x259201bc6d90c6a 0x172410180f10912 0x7a432286490c8e 0xbe40a186ef0c6a)))))) (q (q (q (q (q (w 0x1140ad878d048a 0x3a01bc6df006e 0x3541e385c1097a 0x51411183610472) (w 0x6e402280370c8e 0x15042c3400f8c6a 0x6e402280370286 0x192007c00f0c6a)) (q (w 0x1140f481d9137e 0xee1338037801e 0x7a032c1a11405 0x10c1d882310346) (w 0xdf41c186410db2 0x29644da824d097a 0x193436f83e90c8a 0x17bc007864903d2))) (q (q (w 0x7e01d8045018a 0x190402180670c85 0x191452c824d0706 0x192431a800f07d2) (w 0x1804326864f0c8e 0x16c40a18541018a 0x1b7c02281e90182 0x12f4055403b803e)) (q (w 0x28b403a811906ce 0x193c02180890c82 0x7a41f486d9101a 0x7c32386490c6a) (w 0x3042d2803b001e 0x18fa00fc6df008a 0x19340f6847d00ca 0x7c31a86490c8e)))) (q (q (q (w 0xee0a186ef008a 0x1fb422689650c8d 0xf841f4816f072a 0x3c31a803704f6) (w 0x7c01d815b0f1a 0x344160400f808a 0xadc148830f00be 0xacc0db83bf0d5e)) (q (w 0x161c2a7812f04da 0x31430085d30112 0x18d40a185410dde 0x191c007864f089e) (w 0x3e022801f0c92 0xf1c0b581750da5 0xde3a4800e803f 0xfa4322810900a1))) (q (q (w 0x10e238800e8077 0xd844b281af04ed 0x146428a8239089a 0xf601e80f280a3) (w 0x514128847313a5 0x11400786470c8a 0x3e02180370c6a 0xe3c184819d1475)) (q (w 0x10e0078624806f 0x1acc095809105b5 0xc1c0d940458172 0xc1418381e480bf) (w 0xa7c06482a904be 0x191432685c9028a 0x11e431a86490c8e 0x91417c80c50ba6))))) (q (q (q (q (w 0x7fc0c140678db2 0x11e403380590a9e 0x19e36c81430dde 0x4ac06581af07ad) (w 0x2ae05c86b30123 0x10e2048c09101ed 0x190c1328451055e 0x9ac01782a70706)) (q (w 0x28c05780110012 0x18d405586410122 0x193432286470c92 0x3042d2847903fe) (w 0x10c36c815b0f1a 0x2ae02c80fa805f 0x295c00a815301c9 0xbc0018005016a))) (q (q (w 0x191c0a186ef0156 0x11e41f486d90c6a 0x11f423980670086 0x73414b81ea805f) (w 0x19e09f82a70012 0xc0400987bd0f41 0x9ec0ef83e90792 0x19e033847d0193)) (q (w 0x16c034828b0651 0xa1c32080a30216 0x2440c086af04be 0x2ac2a78305008a) (w 0xb6432786ef033a 0x3f40c981430552 0x7fc322813f013e 0x18d432486250c8e)))) (q (q (q (w 0x11e436c802f001e 0xd3c06681be808b 0x1d4046826d06c2 0x1924323864f0112) (w 0x138436c800f0c6a 0x10c0178067005e 0x11f4239804508f2 0x79c3728164805f)) (q (w 0xc8c08b83a10172 0x116017813b0172 0x1cfc10c815f05c1 0x3a403f82e480b7) (w 0x9844f587bb0666 0xbc0f3804480cf 0x246074864680ff 0x1934125869b02c2))) (q (q (w 0x1904017863f0c8a 0x2ae021807f013f 0xbc322828d0c99 0x92c34d80430172) (w 0x27e324809f0156 0x2ae007807f0c49 0x3dc19480a300d1 0x1a4c1788059055a)) (q (w 0x1044372830d0102 0x40c0a483f70066 0x28b4323821f0b92 0x1b34320802f0c7e) (w 0x3a4125877f0d36 0x191405586350086 0x15412381788067 0x1e8c07a82490322))))))) (q (q (q (q (q (q (w 0x1ec08186b304ae 0x13dc12f829501d2 0x4e41cd8093009a 0x15e4365842906f2) (w 0x2e400381c30202 0x314300838f008a 0x242022c17b005e 0x18fc321830d01da)) (q (w 0x10c0228641005e 0x19243228033013e 0x7ec0fc82848067 0x19c13082d3035a) (w 0x13a022c267071e 0x76c02d4055878e 0x27ac3dc82bf070e 0x3c31282610172))) (q (q (w 0x894178400f805e 0x1764366869b0556 0xc3407486470496 0x19143268a2d081e) (w 0xcc007802f0c7e 0x2494006400f8c92 0xc3425e834f02d2 0x191c3278075011a)) (q (w 0x3a41cc863f0c8a 0x22401780450c82 0x1b342ec826700aa 0x192406085a50496) (w 0x36019800f0086 0x9d44da823d0419 0x9a40d784bd068e 0xf5418e83bb038a)))) (q (q (q (w 0x190c32380d500ae 0x192431f86450c9a 0x3142f783e90c6a 0x3a401780c10b62) (w 0x1b2007c033001a 0x77c027817d0726 0x93c07483e9058a 0x10c006803301d2)) (q (w 0x67a006c00f005e 0x274c150805d07e6 0xe840108322801f 0xbc05c80b303e6) (w 0x18fc00786448043 0x1b5c366802f0c92 0x1b7c006c00d0496 0x96c23b81fc801f))) (q (q (w 0x18f4017800d0a9e 0x11dc03286468067 0x1b5c00686350c7e 0xcc017800f0496) (w 0x3e3a4800d801e 0x52c1e384210661 0xbc19783171056 0x412019c38f001a)) (q (w 0x5ac3694045805e 0x13e006802f08de 0x1af419480d10241 0xae41e0820b082a) (w 0x12fc08e822f0506 0xc84027864f0112 0x3e413e80a7063a 0x1fc32286410706))))) (q (q (q (q (w 0x17bc017863f0dbe 0x3042d281430a82 0x18d4181860104e2 0xe0c13e405b8c9a) (w 0x13c00f831d0c82 0x18fc238864508de 0x13e006864d005e 0xc8c08182a51445)) (q (w 0x19631a800d0172 0x127c0888163034d 0x1d4c16d840d0d7a 0x28c14183070416) (w 0x441c184410426 0x9c0328641145a 0xc0c2f7800d0c8a 0x1b340a186ef0c6a))) (q (q (w 0xbc31f80630496 0x1134238864d097e 0x12fc1e083bf0572 0x13c32782270112) (w 0x18042d2827100b6 0x18d432683030182 0x112008c00d0086 0x86010800d08de)) (q (w 0x9e0088043001e 0x191a022c8f30c85 0x35423b81ff00a6 0xbc31a863f0c86) (w 0x15043bf85b1004e 0x3c0a1824b0182 0xcc36540118022 0x4602180110172)))) (q (q (q (w 0x11040c1844d12f5 0x274c516819307ee 0x19140ff85c90c8e 0x50c377800d0c7e) (w 0xbc125869b0d9a 0x3423780110c82 0x10c0078021001e 0x2592008c00d08e2)) (q (w 0xdf4141844d07e2 0xc5c41584bd047e 0xbc1e3833500a2 0x772010c00d0022) (w 0x66c0108587035e 0x191c0c381830206 0x18d432289d303fe 0x3142f7892f005e))) (q (q (w 0x1934125877f0a82 0x1d2423781430dde 0x860218011001a 0x190c32380870e91) (w 0x11bc01786350c7e 0x11c4010800d004f 0xccc4f54021801a 0x8c2019c0b904c2)) (q (w 0x6bc30083b300e6 0xd8406280cb0552 0x7fc4e98375025a 0x18fc323864f0c8a) (w 0x154044800f08de 0x11c449780330c82 0x440108043001a 0x340138635005e)))))) (q (q (q (q (q (w 0xb74050897c801b 0x3e00688ed046e 0x32008c1c10019 0x56400640218482) (w 0xbe139800c804f 0x32019c0e30019 0x36c006404381be 0x146115800c809f)) (q (w 0x32029c0d70019 0x8dc0064055846a 0x18e0e5800c80b7 0x32032c14d0019) (w 0x724006406782aa 0x1d60a8800c80e7 0x3203dc7070019 0xb24006407f8ad6))) (q (q (w 0x21e166800c8103 0x32044c2790019 0xb7c006408d8656 0x24e44b800c8123) (w 0x3204fc33d0019 0xd5c00640a18696 0x2ae175800c814f 0x32059c2530019)) (q (w 0x78400640cd85e6 0x35617d800c81a3 0x3206bc21b0019 0xbf400640db8eae) (w 0x38e1e1800c81bf 0x32072c8410019 0x87400640ed9076 0xa6014800c81e3)))) (q (q (q (w 0x32070c0e10019 0x53c00640c38186 0x1de03b800c81e7 0x3207ac77d0019) (w 0x46c00640f991d6 0x41e0ea800c81f7 0x32085c1bd0019 0x12c006402b8056)) (q (w 0x45e1e6800c8097 0x3208dc6e10019 0xe4006408b8116 0x476144800c8073) (w 0x32090c28f0019 0x7c4006412982ae 0x25604a800c8257 0x32096c3ab0019))) (q (q (w 0x62c006412f8f2e 0x8e011800c8273 0x32041c0830019 0x740064017802e) (w 0x4ee345800c803b 0x32086c10d0019 0x744006413f8dfe 0x73c0b68008801b)) (q (w 0xe9c1b1414184c2 0xba40f7414580a2 0x3ac130814109be 0x43c08540eb863e) (w 0x83c085410f8422 0x43c03281910202 0x2d403580f680cb 0x194297813e821f))))) (q (q (q (q (w 0x35409d414180ce 0x50409781498056 0x19449f4107820e 0xad41d9406580ce) (w 0x4be1e387490a2a 0xb0a016c02d0c8d 0x5141e44141945a 0x1340bf414583b2)) (q (w 0xd543d0404d85fe 0xe3c17f817f009a 0xcc414c82d4809b 0x1340a587a304b2) (w 0x514097404d871e 0x4be13380e904f6 0x25f41e281951269 0x10c01186d9001e))) (q (q (w 0x114326400f8106 0x20e31280a9008b 0x1932054c0e70c5d 0x296405480e7831a) (w 0x30406285a50bde 0x1d2436c80230c82 0x178449880d68153 0x4fc051836506fa)) (q (w 0xbc18e829b00d6 0xbe011864112fa 0x1ae011893d01a9 0x234097802f01b5) (w 0x1ac1f480a9001e 0x3a436c80c10b4a 0x18fc0dd8642801f 0x3c32286470c92)))) (q (q (q (w 0x8c32080e90db2 0x32c005400f8e92 0x3c021802f8db2 0x193a035c02301d2) (w 0x191c31f864300c2 0x1ac3a4817d00c3 0x10c05483e90db2 0x8c074800f0196)) (q (w 0x1ae08a8008801f 0xd12046c1410c99 0x12a008c01100a2 0x19c29782e7011a) (w 0x3c074824b0d36 0x1b6404640518046 0x92c34d805101c6 0x146011800f01d2))) (q (q (w 0x8c07486d90015 0x22033c0430196 0x1ac03380630246 0x3c028804f00a6) (w 0x52400740518e92 0x43c032805b00a2 0x4a4017800f00a2 0x14408380e907d2)) (q (w 0x3e36f800f0046 0x192431f82930c9d 0xc432140238c8e 0x4640fa402f8c9e) (w 0x1f432340318c4a 0x146322864d0c4a 0x104c0fa826b028d 0x80c08480fd0492)))))))) (q (q (q (q (q (q (q (w 0x196322864f0c8e 0x19e12586d70305 0x1ae163802706b9 0x1ac02a817708d9) (w 0x9e4108033004e 0xce10881130215 0x7430a83430f41 0x1fe40c4401d871e)) (q (w 0xf7a035c4fd03de 0xf4c1a882a9004a 0x7c0da83c7026a 0x4ec06f401f82ce) (w 0x7ca012c00f054e 0x274c033407d84fe 0x1c448380f680cf 0x3fc0ae408d801e))) (q (q (w 0x2a606f811703a6 0x1c400480b101ed 0x37a06ac0f3001e 0x192206bc00f011a) (w 0x2dc1cf4017802e 0x2423e80d081c7 0x34600780b90eb2 0x142067c0cf0c7d)) (q (w 0x2ec08f405188fa 0x42420682548177 0x189432285c90406 0x3ce079800881d3) (w 0x15207ec0b90741 0x10c03e405582ba 0xf1203ec0b700a6 0x45a059c0e10166)))) (q (q (q (w 0x22020c0a90082 0x2205bc0f51042 0x354380846f004e 0xaf417780b7078e) (w 0x2de0388934804f 0x3e4046844900b5 0x37400780f3016e 0x1c407b408d804e)) (q (w 0x374046852f016f 0x3f2013c00f004e 0x1acc038800708ee 0x1ba038c00f01aa) (w 0x4f4007847701b2 0x19044e98214811b 0x35606085970c7e 0x1c4007846f08ee))) (q (q (w 0x1c05780b680e3 0x9e0138070816f 0x9a038c0bf0c99 0x11c4016402788f2) (w 0x56c3c680670a9e 0x45c09e80490352 0xb600780270012 0x18fc024c03f0c9d)) (q (w 0x103410140678c8e 0x1bc235819b093e 0x1ac09e80750632 0x2a408b847103c6) (w 0x1ae007824505f2 0x190c1de80350109 0x18fc32789d30c8e 0x3142e9806700d6))))) (q (q (q (q (w 0xb6016800f004e 0xb405e804101ed 0x35a016c00f004e 0xb6013802d000e) (w 0x108c09383170ab1 0x75c08581970e42 0xce00780330422 0x191c32481730c85)) (q (w 0x165c09b81b50c7e 0x7c08240358182 0x3042cb863f13a6 0xa4019803508e2) (w 0x153c011401f801e 0x41415483d28047 0xce23889d3019e 0x254004801f0046))) (q (q (w 0x2dc0078027005a 0x87a00fc00f005a 0x97c31286450212 0x3c23e838f06e6) (w 0xb600f8013004e 0x29642398051018d 0xbe43ac80a3005a 0x3c23e82450012)) (q (w 0x22016c01f004e 0x7c01680bd0eb2 0xd60288648805b 0x1caa020c0890d95) (w 0x91417c804100a2 0x7c013800f0162 0x1e43214041805a 0x6bc32086250232)))) (q (q (q (w 0x2240da80070122 0x190406085a50106 0x9c0078089036a 0x1922003c041005a) (w 0x3c23e847300ca 0x91417c81430aee 0x7c32081190c4a 0x1e0208027000e)) (q (w 0x602016c0710c49 0x153c02d8103027a 0x844239802b0216 0x3c400480290eb2) (w 0x17c1ce4029801e 0xa7405185b100d2 0x1d640608325077a 0x5c32386430c92))) (q (q (w 0x153c00a864f0c82 0xaec02e402b88e6 0xc2c08184710c92 0x148c057809300b2) (w 0x3c014802b00e6 0x1143204029804a 0x3c400487590146 0x3042d28025001e)) (q (w 0x7c00380d10052 0x940154029804e 0x7c00380d10052 0x148a012c00f004e) (w 0x7c003802500fe 0xe3c52e4007804e 0x140468116803f 0x3c0548479000e)))))) (q (q (q (q (q (w 0x9600380050006 0x9e07b846f002d 0x2cc01184710209 0x43400f8039004e) (w 0x2d407b8a57000a 0x2d40028026803f 0x152011c007004a 0x814069873f11fe)) (q (w 0xc09c81f3131a 0x3dc00c801b000a 0xcc00b4003816a 0x3dc00f80230006) (w 0x1401280b514ae 0x1ec001c00f000e 0x19141198648800f 0x5e32086250c7e))) (q (q (w 0xe4086401988ee 0x11bc09886cb0032 0x11bc02680168033 0x7406a401788ee) (w 0x3bc00c801708de 0x10c029800f08ee 0x191200bc003000e 0x274c1b7864100fa)) (q (w 0x662a78625005a 0x153c06285d30135 0x5c007847708de 0x2c1c78778802f) (w 0x16c40048057063a 0x14c02780cb0182 0x6e00180170086 0x1d3c177831d06ed)))) (q (q (q (w 0x13c065800b00ae 0x59c005c0030086 0x3042d8807b0032 0xc00d800f002e) (w 0xe400882048033 0x3042d8800a8023 0x34088801102ce 0xe40ae8007016a)) (q (w 0x3c00b804f0032 0x5c03080030036 0x2e00180430196 0x2a006c02f0c81) (w 0x7dc074401188f2 0x19043218119064a 0xbe406085a5006e 0x3c005847d048a))) (q (q (w 0x5e00880030086 0x5a00cc4730015 0x13c23e8037002a 0x2c001804300a6) (w 0x91417c8034802b 0x54008800b001e 0x4405d80068023 0x2c00180430032)) (q (w 0x16c4071800c800f 0x10c065807b0182 0xe003800b0006 0x1e322808f01cd) (w 0x4040898001010d 0x28cc06640018042 0xdb41108077010e 0xc5c09287a305de))))) (q (q (q (q (w 0x2040d682f500da 0x22c238892f0186 0x2e0018063001e 0x6b41ac81af0411) (w 0x274c1b7400d8086 0x1914237800f0a9e 0x5c2008c62508ee 0x113c183854f13a6)) (q (w 0x190c32787a30562 0x75c0c2816f0346 0x191c31f800f0c92 0x3200ac003071e) (w 0x191443581090332 0x11c44978097024a 0x3c1c78015007a 0x8ec32140178006))) (q (q (w 0x153c4e980ed061a 0x1b543f6844d05c6 0x9ec0b78395064e 0x75c32486470c7e) (w 0xfa00cc00f0006 0x6e32780c50ba6 0x191c31f800f0032 0x21f419380a4803b)) (q (w 0x7e001827b0266 0x1a42bb82f9038d 0x19145168143048a 0x190408c801d08e2) (w 0x3c31f8011002e 0x1c32040178c4a 0x10c13081b4800f 0x3042cb8172803b)))) (q (q (q (w 0xc007801d0c86 0x191c007801b0c8e 0xe0c023401b8c92 0xc00d86410232) (w 0x193452c86250c7e 0xea00dc011002e 0xc5c0d183df06fa 0xfa400782d7003a)) (q (w 0x49200ec00308e2 0x3ac0d1803b06fa 0x1934312800f003a 0x1c001847107d2) (w 0x1934008801b08e2 0x3c312801714b2 0x26442978120800f 0x394007812d08ee))) (q (q (w 0x12a008c00300c6 0x5e00180430a5e 0x4444ee822d0671 0x2540438201000a) (w 0x16031812b0172 0x29c1de80cb0501 0x190c05a810d0096 0x4400b80090c9e)) (q (w 0xc045806301ca 0x2400580148013 0x2641ff80a08017 0x18c021811b01b6) (w 0x83c03d80da8023 0x101c043809f016a 0x640eb80110252 0x240018063001e))))))) (q (q (q (w 0x10c06d40098016 0x7c49780c30252 0xc031800b0012 0x21c081809c8013) (w 0x11dc322840f0a5e 0x3c23780e50c92 0x193400180630c7e 0x408e400b8012)) (q (w 0xc007803903ae 0x18fc02480070016 0x2c06285d30c8e 0x202000c00f000e) (w 0x19141f4827d063a 0x3042d2800108e2 0x2c00286410706 0x18fc00380090c9a))) (w 0x1623c80018006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,206),(1,115),(2,235),(6,93700089934861601302044710),(7,46),(9,14161666199),(24,1396215945881862182),(33,1794203),(85,1099006961804787759),(86,64984227425315542352191535),(98,413),(100,626472924366164553916940410994),(111,1053940179675463727),(125,12281856078),(159,14698070158),(204,311),(216,4464621029226292109350),(276,563013732679901276),(308,134155586912370),(317,139104933027954),(339,14698537099),(347,1657386792527921200),(484,1139547610090717298),(679,16106528815),(897,9799065678),(1143,981904030141407378),(1324,16644489273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537776 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x191432681090361 0x2003c6250c92 0x4fc064400988fa 0x11cc05580130e06) (w 0xbb4007827b0792 0xc2005c3e90006 0x3406f8641035e 0x18940078043054e)) (q (w 0xc00082ed01f6 0x9a41c788ee801b 0x103425e84f70156 0x153c1de82b70452) (w 0x174c1f48649089e 0x191c005864f018a 0x2e321800f0006 0x2c08481990019))) (q (q (w 0xbb407d86250c8a 0x2400283e9001e 0x16001800108e6 0x1c32480ad0c81) (w 0xbb407d862514b2 0x1432680030002 0x11cc00780090c8a 0x2)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h32 h55 h59 h61 h79 h80 h95 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2537776 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1390 u95 95) u123 123),Z2623,Z3873⟩,⟨(R u1 Z423 1),(R Z1793 u97 97),(R u127 (R u119 Z2852 119) 127),(R u1 Z423 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u119 Z2000 119),Z3177,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1151 u55 55),(R u12 Z2232 12),Z3596,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1470 u61 61),Z2690,Z4031⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u98 Z1839 98),Z2912,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z967 u81 81),Z2067,(R u63 Z3236 63),(R Z967 u81 81)⟩,⟨(R u8 Z1192 8),(R Z2300 u61 61),Z3719,(R u8 Z1192 8)⟩⟩,⟨⟨(R u65 Z232 65),Z1533,(R u119 Z2730 119),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u12 Z574 12),Z1892,Z2969,(R u12 Z574 12)⟩,⟨Z1032,(R Z2111 u97 97),Z3339,Z1032⟩,⟨Z1262,(R u14 Z2349 14),Z3789,Z1262⟩⟩,⟨⟨(R u8 Z307 8),Z1751,Z2794,Z4128⟩,⟨Z663,(R u98 Z1936 98),Z3071,Z663⟩,⟨(R Z1075 u81 81),Z2170,Z3540,(R Z1075 u81 81)⟩,⟨(R u82 Z1325 82),Z2488,Z3833,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u12 Z1404 12),(R u119 Z2639 119),Z3880⟩,⟨(R u65 Z441 65),(R Z1798 u97 97),Z2872,(R u65 Z441 65)⟩,⟨Z935,(R u8 Z2015 8),(R Z3200 u61 61),Z935⟩,⟨(R u119 Z1159 119),(R u112 Z2250 112),Z3632,(R u119 Z1159 119)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1478,(R Z2696 u114 114),Z4039⟩,⟨(R u12 Z522 12),Z1852,(R (R Z2933 u59 59) u61 61),(R u12 Z522 12)⟩,⟨(R u82 Z998 82),Z2080,(R u63 Z3266 63),(R u82 Z998 82)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2311,Z3733,(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1550 u78 78) u96 96),(R u119 Z2742 119),(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R u12 Z590 12) u16 16),(R Z1899 u97 97),Z2992,(R (R u12 Z590 12) u16 16)⟩,⟨Z1043,(R Z2116 u97 97),Z3432,Z1043⟩,⟨Z1273,Z2361,Z3803,Z1273⟩⟩,⟨⟨(R u79 Z341 79),Z1765,(R Z2802 u114 114),Z4155⟩,⟨(R (R u14 Z693 14) u16 16),(R u98 Z1949 98),(R Z3094 u59 59),(R (R u14 Z693 14) u16 16)⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3561,(R u82 Z1103 82)⟩,⟨Z1341,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3840,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1429,Z2653,Z3884⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),(R Z2881 u55 55),(R u65 Z449 65)⟩,⟨Z951,(R u112 Z2039 112),Z3222,Z951⟩,⟨Z1167,Z2257,Z3682,Z1167⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),Z2707,Z4047⟩,⟨(R u79 Z551 79),Z1866,Z2948,(R u79 Z551 79)⟩,⟨(R u82 Z1008 82),Z2093,Z3319,(R u82 Z1008 82)⟩,⟨Z1239,(R (R Z2325 u111 111) u125 125),Z3739,Z1239⟩⟩,⟨⟨Z283,(R u63 Z1571 63),Z2756,Z4103⟩,⟨(R u14 Z626 14),(R Z1904 u97 97),Z2998,(R u14 Z626 14)⟩,⟨Z1057,(R u98 Z2145 98),Z3488,Z1057⟩,⟨(R Z1282 u81 81),(R Z2380 u78 78),Z3817,(R Z1282 u81 81)⟩⟩,⟨⟨(R Z349 u72 72),Z1779,(R u127 (R u119 Z2837 119) 127),Z4162⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1979 u55 55),Z3112,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1114 82),Z2211,Z3575,(R u82 Z1114 82)⟩,⟨(R Z1365 u59 59),Z2598,Z3859,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1446 u76 76) u96 96),(R Z2671 u50 50),Z4023⟩,⟨(R u14 (R u12 Z460 12) 14),(R u98 Z1828 98),(R u119 Z2888 119),(R u14 (R u12 Z460 12) 14)⟩,⟨Z962,(R u112 Z2054 112),(R (R Z3226 u125 125) u128 128),Z962⟩,⟨(R Z1176 u95 95),Z2276,Z3688,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R (R Z2724 u55 55) u61 61),Z4059⟩,⟨(R u79 Z557 79),Z1881,(R (R Z2961 u123 123) u125 125),(R u79 Z557 79)⟩,⟨(R u82 Z1012 82),Z2102,Z3331,(R u82 Z1012 82)⟩,⟨Z1248,(R u14 Z2336 14),Z3774,Z1248⟩⟩,⟨⟨Z300,(R u98 Z1736 98),Z2781,Z4110⟩,⟨(R u79 Z657 79),(R u34 Z1911 34),(R Z3013 u114 114),(R u79 Z657 79)⟩,⟨Z1069,(R u98 Z2157 98),Z3524,Z1069⟩,⟨Z1311,(R u112 (R u80 Z2474 80) 112),Z3829,Z1311⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z1789,(R u127 (R u119 Z2846 119) 127),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1985,(R (R Z3119 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1126,(R (R Z2221 u111 111) u123 123),Z3589,Z1126⟩,⟨Z1370,(R (R Z2616 u55 55) u59 59),Z3863,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),(R u119 Z2626 119),Z3874⟩,⟨(R u1 Z424 1),(R Z1794 u97 97),(R u119 Z2855 119),(R u1 Z424 1)⟩,⟨Z917,(R u119 Z2003 119),Z3191,Z917⟩,⟨(R Z1153 u55 55),(R u12 Z2233 12),Z3606,(R Z1153 u55 55)⟩⟩,⟨⟨Z139,(R Z1471 u61 61),Z2691,Z4034⟩,⟨Z512,(R u98 Z1840 98),Z2921,Z512⟩,⟨(R Z969 u81 81),Z2070,(R u63 Z3246 63),(R Z969 u81 81)⟩,⟨(R u8 Z1198 8),(R Z2302 u61 61),Z3721,(R u8 Z1198 8)⟩⟩,⟨⟨(R u65 Z233 65),Z1535,Z2733,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u12 Z585 12),Z1893,Z2971,(R u12 Z585 12)⟩,⟨Z1037,(R Z2112 u97 97),Z3341,Z1037⟩,⟨Z1264,(R u112 Z2356 112),Z3791,Z1264⟩⟩,⟨⟨(R u8 Z310 8),Z1752,Z2795,Z4129⟩,⟨Z664,(R u98 Z1937 98),Z3089,Z664⟩,⟨Z1076,(R Z2191 u59 59),Z3542,Z1076⟩,⟨(R u82 Z1328 82),Z2499,Z3835,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z88,(R u12 Z1410 12),(R Z2644 u123 123),Z3881⟩,⟨(R u65 Z443 65),Z1799,Z2873,(R u65 Z443 65)⟩,⟨Z936,(R u8 Z2018 8),(R Z3201 u61 61),Z936⟩,⟨Z1161,Z2252,Z3639,Z1161⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1479,(R Z2697 u114 114),Z4040⟩,⟨Z528,Z1854,(R (R Z2934 u59 59) u61 61),Z528⟩,⟨(R u82 Z999 82),Z2083,(R u63 Z3269 63),(R u82 Z999 82)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2320,Z3735,(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨Z244,(R (R Z1552 u78 78) u96 96),(R Z2751 u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨Z618,(R Z1900 u97 97),Z2994,Z618⟩,⟨(R Z1044 u17 17),(R u34 Z2122 34),Z3439,(R Z1044 u17 17)⟩,⟨Z1274,Z2363,Z3805,Z1274⟩⟩,⟨⟨(R u79 Z343 79),Z1766,(R Z2804 u114 114),Z4158⟩,⟨(R (R u14 Z694 14) u16 16),Z1955,(R Z3095 u59 59),(R (R u14 Z694 14) u16 16)⟩,⟨(R u82 Z1107 82),Z2198,Z3566,(R u82 Z1107 82)⟩,⟨Z1352,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3841,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1441 u76 76) u96 96),Z2654,Z3885⟩,⟨(R u65 Z450 65),(R u34 Z1815 34),(R Z2882 u55 55),(R u65 Z450 65)⟩,⟨Z952,(R u112 Z2042 112),Z3223,Z952⟩,⟨(R u119 Z1168 119),(R u112 Z2261 112),Z3683,(R u119 Z1168 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1496 u95 95) u125 125),Z2710,Z4048⟩,⟨Z554,Z1867,Z2958,Z554⟩,⟨(R u82 Z1009 82),Z2094,Z3325,(R u82 Z1009 82)⟩,⟨Z1241,(R (R Z2326 u111 111) u125 125),Z3741,Z1241⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z1574 u15 15) u32 32),Z2757,Z4104⟩,⟨(R u14 Z627 14),Z1905,Z3003,(R u14 Z627 14)⟩,⟨Z1058,(R u98 Z2148 98),Z3495,Z1058⟩,⟨(R Z1285 u81 81),(R u63 Z2394 63),Z3826,(R Z1285 u81 81)⟩⟩,⟨⟨(R u8 Z357 8),Z1780,(R u127 (R u119 Z2840 119) 127),(R u8 Z357 8)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1982 u55 55),Z3113,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3577,(R u82 Z1115 82)⟩,⟨(R Z1366 u59 59),Z2604,Z3860,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1447,Z2678,Z4024⟩,⟨(R u12 Z462 12),(R u98 Z1836 98),(R u119 Z2891 119),(R u12 Z462 12)⟩,⟨Z963,(R Z2060 u72 72),(R (R Z3227 u125 125) u128 128),Z963⟩,⟨Z1182,Z2285,Z3706,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R u14 Z1506 14),(R (R Z2726 u55 55) u61 61),Z4060⟩,⟨Z558,Z1882,(R (R Z2964 u123 123) u125 125),Z558⟩,⟨Z1021,Z2103,Z3333,Z1021⟩,⟨Z1251,(R u14 Z2338 14),Z3784,Z1251⟩⟩,⟨⟨(R u8 Z303 8),(R u98 Z1739 98),Z2787,Z4111⟩,⟨(R u79 Z658 79),(R u34 Z1916 34),(R Z3015 u114 114),(R u79 Z658 79)⟩,⟨(R Z1070 u81 81),(R u98 Z2158 98),Z3536,(R Z1070 u81 81)⟩,⟨(R u82 Z1316 82),(R u112 (R u80 Z2476 80) 112),Z3830,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z1790,(R u127 (R u119 Z2847 119) 127),(R (R u8 Z378 8) u16 16)⟩,⟨(R u82 Z906 82),(R u119 Z1987 119),(R (R Z3120 u123 123) u128 128),(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3591,Z1129⟩,⟨Z1375,(R (R Z2619 u55 55) u59 59),Z3864,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),(R u119 Z2632 119),Z3875⟩,⟨Z429,(R Z1795 u97 97),Z2859,Z429⟩,⟨Z924,(R Z2006 u111 111),(R Z3198 u61 61),Z924⟩,⟨(R Z1154 u55 55),(R u12 Z2239 12),Z3613,(R Z1154 u55 55)⟩⟩,⟨⟨Z141,(R Z1472 u61 61),Z2692,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u12 Z516 12),(R u98 Z1841 98),Z2922,(R u12 Z516 12)⟩,⟨Z970,Z2076,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z970⟩,⟨(R u8 Z1201 8),Z2307,Z3722,(R u8 Z1201 8)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1547 u78 78) u96 96),Z2736,(R (R Z4073 u32 32) u96 96)⟩,⟨(R (R u12 Z586 12) u16 16),Z1894,Z2972,(R (R u12 Z586 12) u16 16)⟩,⟨Z1038,(R Z2114 u97 97),Z3399,Z1038⟩,⟨Z1265,(R u112 Z2357 112),Z3799,Z1265⟩⟩,⟨⟨Z316,Z1754,Z2799,Z4130⟩,⟨(R Z669 u78 78),(R u98 Z1943 98),(R Z3092 u59 59),(R Z669 u78 78)⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3543,(R u18 Z1083 18)⟩,⟨(R u82 Z1329 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3837,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u12 Z1414 12),Z2647,Z3882⟩,⟨(R u65 Z446 65),(R u34 Z1800 34),Z2877,(R u65 Z446 65)⟩,⟨(R Z941 u17 17),(R u8 Z2021 8),Z3220,(R Z941 u17 17)⟩,⟨(R u119 Z1162 119),(R u112 Z2254 112),Z3641,(R u119 Z1162 119)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1490,Z2700,Z4044⟩,⟨Z532,Z1855,(R (R Z2935 u59 59) u61 61),Z532⟩,⟨(R u82 Z1000 82),(R Z2089 u33 33),Z3317,(R u82 Z1000 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2323 u111 111) u125 125),Z3737,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R u63 Z1566 63),Z2753,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u14 Z624 14),(R Z1901 u97 97),Z2995,(R u14 Z624 14)⟩,⟨Z1051,(R u34 Z2125 34),Z3456,Z1051⟩,⟨Z1277,(R u112 Z2367 112),Z3806,Z1277⟩⟩,⟨⟨(R u79 Z344 79),Z1777,(R Z2805 u114 114),Z4159⟩,⟨(R (R u14 Z695 14) u16 16),Z1958,(R Z3096 u59 59),(R (R u14 Z695 14) u16 16)⟩,⟨(R u82 Z1109 82),Z2200,Z3572,(R u82 Z1109 82)⟩,⟨(R Z1363 u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3849,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1443 u76 76) u96 96),Z2655,Z3886⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),(R Z2883 u55 55),(R u65 Z452 65)⟩,⟨Z960,(R u112 Z2045 112),(R (R Z3224 u125 125) u128 128),Z960⟩,⟨(R u119 Z1171 119),(R u112 Z2266 112),Z3684,(R u119 Z1171 119)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u79 Z555 79),Z1868,(R (R Z2959 u123 123) u125 125),(R u79 Z555 79)⟩,⟨(R u82 Z1010 82),Z2096,Z3327,(R u82 Z1010 82)⟩,⟨Z1245,(R (R Z2328 u111 111) u125 125),Z3756,Z1245⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2762,Z4108⟩,⟨(R u14 Z628 14),(R u34 Z1906 34),Z3004,(R u14 Z628 14)⟩,⟨Z1063,(R u98 Z2151 98),Z3496,Z1063⟩,⟨(R Z1286 u81 81),(R u63 Z2396 63),Z3827,(R Z1286 u81 81)⟩⟩,⟨⟨(R u8 Z359 8),Z1781,(R u127 (R u119 Z2841 119) 127),(R u8 Z359 8)⟩,⟨(R u79 Z761 79),(R Z1983 u55 55),Z3117,(R u79 Z761 79)⟩,⟨(R u82 Z1119 82),(R Z2218 u111 111),Z3578,(R u82 Z1119 82)⟩,⟨(R Z1367 u59 59),Z2610,Z3861,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1464,Z2681,Z4028⟩,⟨(R u14 (R u12 Z471 12) 14),(R u98 Z1837 98),Z2897,(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z964 u81 81),Z2064,(R Z3229 u128 128),(R Z964 u81 81)⟩,⟨(R u8 Z1185 8),(R Z2297 u61 61),Z3716,(R u8 Z1185 8)⟩⟩,⟨⟨(R u65 Z227 65),(R u14 Z1508 14),(R u119 Z2727 119),Z4061⟩,⟨(R Z562 u76 76),Z1886,Z2965,(R Z562 u76 76)⟩,⟨Z1023,Z2106,Z3335,Z1023⟩,⟨(R Z1256 u17 17),(R u14 Z2339 14),Z3786,(R Z1256 u17 17)⟩⟩,⟨⟨(R u8 Z304 8),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z4114⟩,⟨(R u79 Z659 79),(R u34 Z1917 34),(R Z3016 u114 114),(R u79 Z659 79)⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),Z3538,(R Z1072 u81 81)⟩,⟨(R u82 Z1319 82),(R u112 (R u80 Z2479 80) 112),Z3831,(R u82 Z1319 82)⟩⟩,⟨⟨Z406,Z1791,(R u127 (R u119 Z2849 119) 127),Z406⟩,⟨(R u82 Z907 82),(R u119 Z1990 119),(R Z3121 u123 123),(R u82 Z907 82)⟩,⟨Z1140,Z2223,Z3594,Z1140⟩,⟨Z1381,(R (R Z2620 u55 55) u59 59),Z3866,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1394,(R u119 Z2633 119),Z3876⟩,⟨(R u65 Z440 65),(R Z1796 u97 97),Z2870,(R u65 Z440 65)⟩,⟨Z926,Z2011,(R Z3199 u61 61),Z926⟩,⟨(R Z1155 u55 55),(R u12 Z2243 12),Z3620,(R Z1155 u55 55)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R Z1473 u61 61),Z2693,Z4038⟩,⟨(R u12 Z521 12),Z1850,Z2932,(R u12 Z521 12)⟩,⟨(R u82 Z997 82),Z2077,(R u63 Z3265 63),(R u82 Z997 82)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2309,Z3724,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1549 u78 78) u96 96),(R u119 Z2739 119),(R (R Z4074 u32 32) u96 96)⟩,⟨(R (R u12 Z587 12) u16 16),Z1898,(R Z2989 u50 50),(R (R u12 Z587 12) u16 16)⟩,⟨Z1039,(R Z2115 u97 97),Z3410,Z1039⟩,⟨Z1268,(R u112 Z2358 112),Z3801,Z1268⟩⟩,⟨⟨(R u79 Z340 79),Z1763,(R Z2801 u114 114),Z4154⟩,⟨(R u14 Z680 14),(R u98 Z1948 98),(R Z3093 u59 59),(R u14 Z680 14)⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),Z3553,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2525,Z3839,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,Z2652,Z3883⟩,⟨(R u65 Z447 65),(R u34 Z1803 34),(R Z2880 u55 55),(R u65 Z447 65)⟩,⟨Z948,(R u8 Z2027 8),Z3221,Z948⟩,⟨(R u119 Z1165 119),(R u112 Z2255 112),Z3680,(R u119 Z1165 119)⟩⟩,⟨⟨Z194,(R Z1494 u95 95),Z2706,Z4046⟩,⟨(R u79 Z550 79),Z1860,(R (R Z2938 u59 59) u61 61),(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),Z2091,Z3318,(R u82 Z1007 82)⟩,⟨Z1235,(R Z2324 u111 111),Z3738,Z1235⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u63 Z1568 63),Z2755,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u14 Z625 14),(R Z1903 u97 97),Z2997,(R u14 Z625 14)⟩,⟨Z1052,(R u34 Z2134 34),Z3458,Z1052⟩,⟨Z1280,(R u112 Z2369 112),Z3808,Z1280⟩⟩,⟨⟨(R u79 Z346 79),Z1778,(R u127 (R u119 Z2834 119) 127),Z4161⟩,⟨(R u80 (R u79 Z751 79) 80),Z1969,Z3111,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1113 82),Z2205,Z3574,(R u82 Z1113 82)⟩,⟨(R Z1364 u59 59),Z2594,Z3858,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1445 u76 76) u96 96),Z2656,(R (R Z4019 u32 32) u96 96)⟩,⟨Z455,(R u98 Z1827 98),(R Z2884 u55 55),Z455⟩,⟨Z961,(R u112 Z2051 112),(R (R Z3225 u125 125) u128 128),Z961⟩,⟨(R u119 Z1174 119),(R Z2273 u76 76),Z3686,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z4053⟩,⟨(R u79 Z556 79),Z1880,(R (R Z2960 u123 123) u125 125),(R u79 Z556 79)⟩,⟨(R u82 Z1011 82),Z2097,Z3328,(R u82 Z1011 82)⟩,⟨Z1247,Z2329,Z3763,Z1247⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u98 Z1735 98),(R Z2779 u50 50),Z4109⟩,⟨(R u79 Z656 79),(R u34 Z1910 34),Z3007,(R u79 Z656 79)⟩,⟨Z1064,(R u98 Z2154 98),Z3500,Z1064⟩,⟨(R u18 Z1297 18),(R u63 Z2399 63),Z3828,(R u18 Z1297 18)⟩⟩,⟨⟨(R u8 Z372 8),Z1782,(R u127 (R u119 Z2843 119) 127),(R u8 Z372 8)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1984 u55 55),(R (R Z3118 u123 123) u128 128),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3579,(R u82 Z1120 82)⟩,⟨Z1369,(R (R Z2615 u55 55) u59 59),Z3862,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1469 u61 61),Z2682,Z4029⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1838 98),(R Z2911 u128 128),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R Z966 u81 81),Z2065,(R u63 Z3235 63),(R Z966 u81 81)⟩,⟨(R u8 Z1188 8),(R Z2299 u61 61),Z3718,(R u8 Z1188 8)⟩⟩,⟨⟨(R u65 Z231 65),(R u14 Z1510 14),(R u119 Z2729 119),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u12 Z569 12),Z1887,Z2966,(R u12 Z569 12)⟩,⟨Z1027,Z2109,Z3337,Z1027⟩,⟨(R Z1259 u17 17),(R u14 Z2348 14),Z3787,(R Z1259 u17 17)⟩⟩,⟨⟨(R u8 Z306 8),Z1746,Z2793,Z4127⟩,⟨(R u79 Z660 79),(R u98 Z1932 98),(R Z3017 u114 114),(R u79 Z660 79)⟩,⟨(R Z1074 u81 81),Z2166,Z3539,(R Z1074 u81 81)⟩,⟨(R u82 Z1323 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3832,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1792,(R u127 (R u119 Z2850 119) 127),(R u1 Z421 1)⟩,⟨(R u82 Z910 82),(R u119 Z1996 119),(R (R Z3122 u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1146,(R u12 Z2227 12),Z3595,Z1146⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2621 119),Z3868,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
