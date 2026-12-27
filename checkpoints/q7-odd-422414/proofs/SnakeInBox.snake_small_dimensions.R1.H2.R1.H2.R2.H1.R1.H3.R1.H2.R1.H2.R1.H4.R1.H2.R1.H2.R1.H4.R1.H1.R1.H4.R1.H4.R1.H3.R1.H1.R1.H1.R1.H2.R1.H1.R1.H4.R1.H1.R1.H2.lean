import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2566906 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3178821)) (node (lf 792713258540826760) (lf 35738222026805) (lf 1859683) (lf 12214255651)) (node (lf 12550643867) (lf 127007083520135) (lf 7584210991) (lf 14362001475)) (node (lf 819747502366670982) (lf 132505178595529) (lf 576527280542384184) (lf 819747502366670982))) (node (node (lf 11208351879) (lf 16443187381) (lf 14832787659) (lf 3219847)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 495452590436827174) (lf 12214255662)) (node (lf 121508719730829) (lf 14564270217) (lf 132506722107568) (lf 14362124374)) (node (lf 32438747504683) (lf 8855446076609906933904) (lf 2072701) (lf 32438747504683))) (node (node (lf 10403045515) (lf 66524816023605) (lf 15101305045) (lf 136349106503696)) (node (lf 14429659287) (lf 4228341807) (lf 136905372803241) (lf 12214362166)) (node (lf 35736342732817) (lf 14027432139) (lf 16309182643) (lf 16241279077)) (node (lf 61026184060967) (lf 14832804051) (lf 1139544861982818492) (lf 61026184060967))) (node (node (lf 43433863536647) (lf 33539064487979) (lf 9298167940976408625308) (lf 138548666662936)) (node (lf 828746454143238280) (lf 811075) (lf 1941613) (lf 126456320278586)) (node (lf 1417379) (lf 114363102478534) (lf 9150688575524852891828) (lf 1417379)) (node (lf 62126769446953) (lf 119311441748119) (lf 8658034801) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 119311441666201) (lf 3342661)) (node (lf 936845489248239752) (lf 68723570860061) (lf 1089997568963535010) (lf 13825761358)) (node (lf 1269899) (lf 963883583378350214) (lf 1974385) (lf 16241279043)) (node (lf 7046897705) (lf 132505178595473) (lf 16712114393) (lf 7046897705))) (node (node (lf 92918464454791) (lf 1499191) (lf 14765670602) (lf 9664053264)) (node (lf 99516339626131) (lf 139101174472877) (lf 1044962122311188646) (lf 13825065006)) (node (lf 990895282651873420) (lf 1486229663507824650) (lf 67627683438675) (lf 133055269191766)) (node (lf 12550758539) (lf 14430150867) (lf 4722929499901061333084) (lf 12550758539))) (node (node (lf 13624369291) (lf 106115288719513) (lf 16980353237) (lf 10200924184)) (node (lf 12282159251) (lf 4722659250934311747632) (lf 8855486620552901755048) (lf 15369420854)) (node (lf 53328528744465) (lf 14832771277) (lf 68727597867123) (lf 16913309820)) (node (lf 4058562945784431820814) (lf 16443449557) (lf 1056831) (lf 4058562945784431820814))) (node (node (lf 113809185431687) (lf 4501284810151336230938) (lf 1843297) (lf 102265050841116)) (node (lf 972878684850667656) (lf 1876169) (lf 16980517101) (lf 138550948364346)) (node (lf 1876137) (lf 113813011087502) (lf 2040039) (lf 1876137)) (node (lf 132503030833297) (lf 14430134423) (lf 8657969217) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 8929043885775664726162) (lf 136903762026649) (lf 3260771)) (node (lf 10403094675) (lf 106115557187765) (lf 1876195) (lf 1876131)) (node (lf 1286173) (lf 7047159881) (lf 4722875450107657584688) (lf 123159127523406)) (node (lf 12416589993) (lf 132506252353737) (lf 16711884985) (lf 12416589993))) (node (node (lf 110512261177481) (lf 279253416822489110) (lf 120960373571738) (lf 9664225296)) (node (lf 954862087519248530) (lf 7084401006900703232156) (lf 66528037642313) (lf 1876014)) (node (lf 10335993998) (lf 13758980235) (lf 549502383035138098) (lf 126458870415456)) (node (lf 11879686315) (lf 16309215443) (lf 139104664527069) (lf 11879686315))) (node (node (lf 86321394720907) (lf 136901614280857) (lf 16980353181) (lf 113259898847256)) (node (lf 14429905047) (lf 106115557171377) (lf 15906660523) (lf 136351656640566)) (node (lf 417827) (lf 14832738445) (lf 139104933028083) (lf 138553901154406)) (node (lf 26941189365777) (lf 1761367) (lf 909407) (lf 26941189365777))) (node (node (lf 927820697673220230) (lf 103916399583387) (lf 4722803383716721393696) (lf 123155772080156)) (node (lf 10537361555) (lf 125358554317000) (lf 16980484269) (lf 123158187999296)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 1990871) (lf 1026919682631073954)) (node (lf 132504104607889) (lf 53332287348821) (lf 3293443) (lf 132504104607889)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 136903761928345) (lf 3244397)) (node (lf 14161207443) (lf 103916399665309) (lf 1892455) (lf 16241279011)) (node (lf 103914386186389) (lf 14564335817) (lf 132506789224625) (lf 133054732320846)) (node (lf 15637881001) (lf 8855446076609906966728) (lf 1121530463204868280) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 35737953558553) (lf 53332555767837) (lf 15369109520)) (node (lf 100615582834835) (lf 4362592315) (lf 132506789404873) (lf 16643981358)) (node (lf 10335993998) (lf 1663115) (lf 134706483716307) (lf 138553498501216)) (node (lf 11879686285) (lf 1744981) (lf 139104597410012) (lf 11879686285))) (node (node (lf 1171471) (lf 136901614182553) (lf 123709890863261) (lf 126454038577176)) (node (lf 84122774184073) (lf 12953518256) (lf 15839543466) (lf 113262180548666)) (node (lf 1466531) (lf 4058707078566841499662) (lf 139104933028021) (lf 136355683172466)) (node (lf 35737416622097) (lf 423386749323493398) (lf 8658067577) (lf 35737416622097))) (node (node (lf 97316511015049) (lf 103366643826842) (lf 123709823844560) (lf 133051376877596)) (node (lf 102814874558611) (lf 118211393167559) (lf 132507057627309) (lf 133053792796736)) (node (lf 30239724199943) (lf 123709085573325) (lf 1761463) (lf 30239724199943)) (node (lf 1466419) (lf 66526426882073) (lf 3309861) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 123709622509769) (lf 3195205)) (node (lf 936828446616682632) (lf 35738222026797) (lf 13060754226330580041762) (lf 12215148598)) (node (lf 12550627475) (lf 127008023109831) (lf 7449927759) (lf 15033172035)) (node (lf 1035920284480454790) (lf 114912858284177) (lf 576527280542253112) (lf 1035920284480454790))) (node (node (lf 13355835527) (lf 12685058197) (lf 14832787611) (lf 83572547584016)) (node (lf 15944596496403) (lf 106115557138589) (lf 15638257891) (lf 12482723886)) (node (lf 846763051944411276) (lf 15638012041) (lf 1085497268139327664) (lf 15369683030)) (node (lf 32438747488267) (lf 8855446076609772716176) (lf 68727732084829) (lf 32438747488267))) (node (node (lf 11476787339) (lf 66524816023577) (lf 15101305037) (lf 138548129792016)) (node (lf 100615582834823) (lf 4228309039) (lf 132506789159081) (lf 113261912113206)) (node (lf 53328528777233) (lf 14832738507) (lf 133605898215603) (lf 16242221170)) (node (lf 61026049810471) (lf 16443416787) (lf 1056891) (lf 61026049810471))) (node (node (lf 9731956875) (lf 67624059232307) (lf 6510338135) (lf 10940022812)) (node (lf 972861642219094152) (lf 11953940565911115726914) (lf 68727060930637) (lf 131953878499386)) (node (lf 1482915) (lf 936862535504150670) (lf 9298262528114529304756) (lf 1482915)) (node (lf 62126769446929) (lf 14564384967) (lf 8658034785) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 133603213631667) (lf 136903762043033) (lf 3162443)) (node (lf 3422740499) (lf 35738221977629) (lf 827491) (lf 14362001443)) (node (lf 1532059) (lf 1035941177416278150) (lf 4722875450107926216784) (lf 16643981379)) (node (lf 11879653543) (lf 132506252353741) (lf 16712114361) (lf 11879653543))) (node (node (lf 92919001325703) (lf 279253966913945638) (lf 120960373571738) (lf 100065222246416)) (node (lf 99516339658901) (lf 139101174472861) (lf 1908841) (lf 14362001454)) (node (lf 990895282651824268) (lf 13893214411) (lf 549502933931933778) (lf 136353804124246)) (node (lf 837764100167843978) (lf 118211795902611) (lf 4722929499901061333052) (lf 837764100167843978))) (node (node (lf 13624500363) (lf 136902151184567) (lf 14832803997) (lf 100065759117336)) (node (lf 14429642899) (lf 4722659250934311747616) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 53330676293657) (lf 15906513101) (lf 66528306159669) (lf 131956831289446)) (node (lf 4058562945234340462606) (lf 14564368533) (lf 1007727) (lf 4058562945234340462606))) (node (node (lf 13892722831) (lf 4501284810151336165402) (lf 53332555800657) (lf 105563585773596)) (node (lf 972878684850651272) (lf 1745101) (lf 16175177933) (lf 12885450816)) (node (lf 1482925) (lf 1712209) (lf 2040023) (lf 1482925)) (node (lf 106114751733905) (lf 14430036119) (lf 8657838145) (lf 106114751733905)))) (node (node (node (lf 1543626759) (lf 8929061900174174208146) (lf 136904298930377) (lf 3309923)) (node (lf 14161191059) (lf 106115557187757) (lf 1908965) (lf 15436374118)) (node (lf 3394471143134332141588) (lf 14027399367) (lf 132507057856721) (lf 15369617486)) (node (lf 11879653513) (lf 123709085524113) (lf 136905641238745) (lf 11879653513))) (node (node (lf 110512261243017) (lf 828762948696850582) (lf 14094516378) (lf 113259361976336)) (node (lf 1237015) (lf 9298023808194401697964) (lf 66528037642281) (lf 15435874350)) (node (lf 1261718) (lf 1695947) (lf 16443662563) (lf 131956428636256)) (node (lf 12684992683) (lf 14430134419) (lf 139104664527037) (lf 12684992683))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 139103322218709) (lf 117657945423896)) (node (lf 118209782145159) (lf 106115490054320) (lf 15906463915) (lf 138550679928886)) (node (lf 811043) (lf 1695823) (lf 139104664576213) (lf 133057014022256)) (node (lf 62125695688749) (lf 52232641470487) (lf 909375) (lf 62125695688749))) (node (node (lf 1187857) (lf 102816351084699) (lf 4722803383716721328160) (lf 15369207836)) (node (lf 10537361547) (lf 1630279) (lf 15906480301) (lf 15369502784)) (node (lf 1368103) (lf 53331750412305) (lf 1990839) (lf 1368103)) (node (lf 864788446778294416) (lf 53332287348809) (lf 3326211) (lf 864788446778294416)))) (node (node (node (lf 10134560903) (lf 16443154611) (lf 9150593986187843240136) (lf 3285391)) (node (lf 12013756563) (lf 139100906021045) (lf 495453140528414790) (lf 16241680498)) (node (lf 121506572230805) (lf 15638077641) (lf 132506990739664) (lf 136353267253326)) (node (lf 15637749897) (lf 8265082710607389065360) (lf 8389615731) (lf 15637749897))) (node (node (lf 5033287691) (lf 66524816023607) (lf 68725987057741) (lf 126453501706256)) (node (lf 118207768879251) (lf 4362592311) (lf 132506789404841) (lf 16912449582)) (node (lf 18143888220177) (lf 6241755211) (lf 134706483585203) (lf 15436914790)) (node (lf 15906250925) (lf 6241820755) (lf 139104597409980) (lf 15906250925))) (node (node (lf 25839664226311) (lf 9150449853405433594024) (lf 139103322218653) (lf 131951596797976)) (node (lf 101715094462613) (lf 581699) (lf 15839346858) (lf 117660227125306)) (node (lf 1859747) (lf 4058707078566841466894) (lf 139104664330421) (lf 138554706460786)) (node (lf 62126769446959) (lf 423386199232135190) (lf 8658067569) (lf 62126769446959))) (node (node (lf 114908697059465) (lf 103366643761306) (lf 15101296856) (lf 136349911810076)) (node (lf 10537361555) (lf 127007486189767) (lf 9298240007367613317292) (lf 136352327729216)) (node (lf 56628540203047) (lf 132505178595533) (lf 1117025763931635894) (lf 56628540203047)) (node (lf 32439284441139) (lf 66526963769417) (lf 3326245) (lf 32439284441139))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 136904298930391) (lf 3227973)) (node (lf 936845489248256140) (lf 35738222026781) (lf 13060808269526108487714) (lf 12483584058)) (node (lf 1269907) (lf 118211393151111) (lf 7449927727) (lf 15435874371)) (node (lf 1035927981061849222) (lf 132506252353743) (lf 576527279736946744) (lf 1035927981061849222))) (node (node (lf 13355901063) (lf 16443220149) (lf 14832722075) (lf 85771570872336)) (node (lf 29139004497941) (lf 139101174472885) (lf 128108608643271) (lf 12885426222)) (node (lf 990878240020267148) (lf 8560262142083443769480) (lf 1990771) (lf 126458199326806)) (node (lf 12550774955) (lf 1728595) (lf 68727732084797) (lf 12550774955))) (node (node (lf 13624270987) (lf 106115288719541) (lf 16980386013) (lf 85772107743256)) (node (lf 118207768879239) (lf 1581121) (lf 136904835670185) (lf 117659958689846)) (node (lf 53330676293661) (lf 15906480331) (lf 1099011914909499570) (lf 16643981413)) (node (lf 4058562945784431853606) (lf 14295916693) (lf 1056879) (lf 4058562945784431853606))) (node (node (lf 113809185431691) (lf 67623924949035) (lf 6510338127) (lf 10469359644)) (node (lf 972878684850667668) (lf 1679561) (lf 68727060930605) (lf 133053390143546)) (node (lf 1417385) (lf 114363102478478) (lf 9298276040562678857908) (lf 1417385)) (node (lf 106114751766673) (lf 14564384919) (lf 8658034753) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 133603213598867) (lf 136904298930389) (lf 3318163)) (node (lf 5570224147) (lf 68723839311925) (lf 860261) (lf 14362632278)) (node (lf 12550627475) (lf 1035945575462789254) (lf 4722875450107926216752) (lf 16912449603)) (node (lf 12416524455) (lf 123709085556881) (lf 16712016089) (lf 12416524455))) (node (node (lf 110511187370119) (lf 279253966913945622) (lf 14765670554) (lf 102264245534736)) (node (lf 117108525703317) (lf 139100905971869) (lf 66528037642343) (lf 15033172014)) (node (lf 10403111055) (lf 13893214411) (lf 549502933931933746) (lf 138552827412566)) (node (lf 7315267629) (lf 16309199059) (lf 4722929499901061201980) (lf 7315267629))) (node (node (lf 15944059559947) (lf 106115288703129) (lf 16980353229) (lf 102264782405656)) (node (lf 12282159239) (lf 4722659250934311682080) (lf 9150666052578913616040) (lf 131953610063926)) (node (lf 53330676293649) (lf 14027432077) (lf 68727597867093) (lf 133056342933606)) (node (lf 1450033) (lf 16443482325) (lf 1007711) (lf 1450033))) (node (node (lf 13892706443) (lf 4501284809600976371738) (lf 4722803383716721393744) (lf 113260167282716)) (node (lf 1269787) (lf 1876173) (lf 16175177901) (lf 113262583201856)) (node (lf 1876141) (lf 53331750412365) (lf 2039991) (lf 1876141)) (node (lf 132504104607913) (lf 972895731106496662) (lf 3162371) (lf 132504104607913)))) (node (node (node (lf 4764852231) (lf 1482805) (lf 123709622395033) (lf 3342691)) (node (lf 10403111059) (lf 106115557187741) (lf 1941733) (lf 16107044899)) (node (lf 3394471143134332141580) (lf 14564270279) (lf 132507057856689) (lf 126457662455886)) (node (lf 15637815465) (lf 132505178546321) (lf 136905641107641) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 1515577) (lf 1810525) (lf 117657408552976)) (node (lf 47832447000599) (lf 9298010295745849426076) (lf 108807456308923179341512744) (lf 16107044910)) (node (lf 1261710) (lf 13893197963) (lf 16443662547) (lf 133055940280416)) (node (lf 15906218155) (lf 16309182611) (lf 139104664395965) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 136902151184553) (lf 123709890928797) (lf 123155503644696)) (node (lf 7896026202252887867526) (lf 12953551032) (lf 15235375275) (lf 105565599039546)) (node (lf 1368227) (lf 61028331806791) (lf 139104664576181) (lf 136355548954736)) (node (lf 35737416622121) (lf 423386749323591750) (lf 778303) (lf 35737416622121))) (node (node (lf 97316511015053) (lf 846779546229620890) (lf 4722803383716452892704) (lf 126454307012636)) (node (lf 12550643867) (lf 47834058006599) (lf 139104396091597) (lf 126456722931776)) (node (lf 30239724216359) (lf 62127843434513) (lf 1892567) (lf 30239724216359)) (node (lf 1080969475564863656) (lf 66526963769431) (lf 3350935) (lf 1080969475564863656)))) (node (node (node (lf 11208302727) (lf 12685090997) (lf 8265118743802991411352) (lf 3252619)) (node (lf 14161240211) (lf 103916399599773) (lf 495453140528414758) (lf 16644333688)) (node (lf 103914386186381) (lf 14027399305) (lf 132506990739632) (lf 138552290541646)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 8389615675) (lf 8560118009301034123400))) (node (node (lf 9597722763) (lf 66524279136297) (lf 53332555702301) (lf 131951059927056)) (node (lf 10268893319) (lf 4362592303) (lf 136904835915977) (lf 102266795671606)) (node (lf 35736342732825) (lf 6241787981) (lf 16309313747) (lf 16107044965)) (node (lf 12684992653) (lf 6241853525) (lf 139104597278908) (lf 12684992653))) (node (node (lf 43433863553039) (lf 9150418326558640242840) (lf 139103053717661) (lf 133051108442136)) (node (lf 119307280507029) (lf 614467) (lf 129757540335786) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 4058707078016750108686) (lf 9298276040563618513108) (lf 138555109113976)) (node (lf 62125695688721) (lf 119311441748167) (lf 8658067553) (lf 62125695688721))) (node (node (lf 114910844559503) (lf 102816283967642) (lf 15101296848) (lf 138548935098396)) (node (lf 102814874558603) (lf 113812943986823) (lf 7584211047) (lf 138551351017536)) (node (lf 100616656707719) (lf 114912858316945) (lf 2039929) (lf 100616656707719)) (node (lf 32439284424723) (lf 66526963769369) (lf 3277107) (lf 32439284424723))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 123709622509721) (lf 3293509)) (node (lf 936845489248256136) (lf 68723839311931) (lf 16309346531) (lf 12886237248)) (node (lf 12550627467) (lf 127007486173319) (lf 7449731119) (lf 16107044931)) (node (lf 1384489) (lf 123709085573265) (lf 16712114409) (lf 1384489))) (node (node (lf 84122371432583) (lf 16443154581) (lf 14161633435) (lf 10939924496)) (node (lf 86321931657363) (lf 106115557073053) (lf 15504007367) (lf 548910)) (node (lf 990895282651873428) (lf 1663051) (lf 67627817787443) (lf 131955757547606)) (node (lf 11611234443) (lf 63227757764691) (lf 68727731888189) (lf 11611234443))) (node (node (lf 11476885643) (lf 106115288719529) (lf 15101304989) (lf 10939990040)) (node (lf 118209782161559) (lf 2398355985748246003744) (lf 9150666052579048063144) (lf 123157516910646)) (node (lf 35736342700049) (lf 13758980237) (lf 2007157) (lf 16644874360)) (node (lf 4058562945784431853582) (lf 14832836821) (lf 1056863) (lf 4058562945784431853582))) (node (node (lf 9731956871) (lf 4501284810151336230954) (lf 6376054863) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 1745097) (lf 13429788191944442740780) (lf 136351925076026)) (node (lf 1482921) (lf 114363102445710) (lf 2040051) (lf 1482921)) (node (lf 132504104607917) (lf 14430134471) (lf 8657969249) (lf 132504104607917)))) (node (node (node (lf 89070240874630) (lf 6863008549520194945170) (lf 123709622493337) (lf 3162467)) (node (lf 10134659219) (lf 68723839311901) (lf 893029) (lf 15033720928)) (node (lf 12550627467) (lf 1646665) (lf 4722875450107926020144) (lf 117661569302606)) (node (lf 11342766217) (lf 132505178579089) (lf 16712016057) (lf 11342766217))) (node (node (lf 92919001391241) (lf 279253966913847318) (lf 14765605018) (lf 105562780467216)) (node (lf 954862087250813074) (lf 139100905906333) (lf 66527500754985) (lf 827438)) (node (lf 10335993998) (lf 1679563) (lf 549502933931802674) (lf 15369764960)) (node (lf 7315365933) (lf 14295916691) (lf 4722929499900524331068) (lf 7315365933))) (node (node (lf 24740957921293) (lf 136902151184565) (lf 14832738461) (lf 105563317338136)) (node (lf 14429642887) (lf 4722659250934043246624) (lf 15906660555) (lf 133053121708086)) (node (lf 319523) (lf 15906611405) (lf 68727597867061) (lf 136354877866086)) (node (lf 35737416622125) (lf 14832803989) (lf 1007679) (lf 35737416622125))) (node (node (lf 13892706439) (lf 103916399648939) (lf 3579091739248066953248) (lf 117658213859356)) (node (lf 32437539397651) (lf 1876181) (lf 16980484301) (lf 117660629778496)) (node (lf 1876149) (lf 53331750412361) (lf 1990887) (lf 1876149)) (node (lf 132503030800529) (lf 1777753) (lf 3187075) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 12416622771) (lf 136904298930329) (lf 3211625)) (node (lf 12013723795) (lf 139101174472891) (lf 2007269) (lf 16107462768)) (node (lf 86322065875085) (lf 15638012103) (lf 132507057660081) (lf 131955220676686)) (node (lf 12416524425) (lf 132506252353681) (lf 136904835801273) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 66524279136309) (lf 68725987057749) (lf 123154966773776)) (node (lf 10268893331) (lf 9298023808193998979228) (lf 136905372803303) (lf 16241279022)) (node (lf 1228942) (lf 13893197963) (lf 16443662515) (lf 136354475212896)) (node (lf 12685025453) (lf 1089988771796639890) (lf 139104127525053) (lf 12685025453))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 139103322218701) (lf 15369175064)) (node (lf 1253401) (lf 12953551024) (lf 15839543498) (lf 12482797626)) (node (lf 1400995) (lf 4058707078566841499718) (lf 139104933028053) (lf 138554572243056)) (node (lf 26941189333009) (lf 423386749323591702) (lf 576527829895462974) (lf 26941189333009))) (node (node (lf 114908697059469) (lf 103366643826858) (lf 123709890961617) (lf 131951865233436)) (node (lf 1286299) (lf 56630687948871) (lf 139104396091565) (lf 131954281152576)) (node (lf 56628540153895) (lf 62128917192721) (lf 1892535) (lf 56628540153895)) (node (lf 1080961228892078224) (lf 53332287348761) (lf 3178789) (lf 1080961228892078224)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 9150562459341049888920) (lf 3187075)) (node (lf 14161436819) (lf 139100906021037) (lf 495453140528185382) (lf 16912769148)) (node (lf 121508719730837) (lf 15638143177) (lf 132506990543024) (lf 123159664394326)) (node (lf 1400875) (lf 8855446076609906966672) (lf 8255332411) (lf 1400875))) (node (node (lf 13624254603) (lf 66524279136281) (lf 68725987057693) (lf 133050571571216)) (node (lf 12282175639) (lf 4228341815) (lf 136905372803273) (lf 105565330604086)) (node (lf 53328528777241) (lf 7315628109) (lf 16309313715) (lf 16108003440)) (node (lf 15906349229) (lf 14564368595) (lf 139104060407996) (lf 15906349229))) (node (node (lf 43433863536651) (lf 1531963) (lf 139103053652125) (lf 136349643374616)) (node (lf 119309428007061) (lf 680003) (lf 15168258218) (lf 15369453626)) (node (lf 1384611) (lf 113813078204559) (lf 9298276040563618513076) (lf 1384611)) (node (lf 62126769446957) (lf 14564384979) (lf 8658067521) (lf 62126769446957))) (node (node (lf 114910844559497) (lf 1548349) (lf 15101264080) (lf 1335342)) (node (lf 10537361547) (lf 118210990497927) (lf 7584211023) (lf 13825065027)) (node (lf 127004935774343) (lf 123709085573321) (lf 576527280542384216) (lf 127004935774343)) (node (lf 63225878470707) (lf 123709622509781) (lf 3350935) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7e0ee81e30d49 0x1d7c31481db0c5d 0x13fc23283568ebf 0x13fc38a476186e2) (w 0xc64178476389fa 0xda418983648ecb 0x1d2c28086b28ecf 0x13f428286b48ed3)) (q (w 0x76416747698ed2 0x1db60bd84a08ed7 0x1dbe39884ad0e6d 0x196a3b8c3fd0cb1) (w 0x1dce3aa873307fa 0x1cc23bac37d06c9 0xb3a3b8c74f0ee2 0x1024178477783c6))) (q (q (w 0x1de6256857e8813 0x1dee15e82bb0d41 0x175a3bec243059d 0x8ec115477f89fa) (w 0xccc21447818576 0x7c022800e8f07 0x1e1e1a087648f0b 0xdf61be838305e1)) (q (w 0x18623c4c2f307a9 0xb8c27386050c3a 0x18160bd81c489cf 0x135a30cc36b08e9) (w 0x76c167461d8a72 0x1e3607881348f17 0x4d23c7c2850ced 0x4da3c8c137012a)))) (q (q (q (w 0x52423a4793817a 0xb04352479586ee 0xaf415c86a28f2f 0x1e6e1fa84748f33) (w 0x1e760ac820d001d 0x7123cfc2870591 0x12b42c247a183b6 0x6cc0da85ba8f47)) (q (w 0x1e9e14382ca8f4b 0x1ea637884450df9 0x146a3d5c4e90a35 0xaac09447ad870a) (w 0x11f41df87868f5f 0x1ec6217842d08f6 0x1ece37e82950dd1 0x3aa3dac24d02e1))) (q (q (w 0x105423f47b7882e 0xaac15086d48f73 0xe1423f47b38f66 0x1ef606081368f77) (w 0x1aac3dfc0c10265 0x2fc06086c48f83 0x1a3400747c38266 0x101c06080e28f8b)) (q (w 0x1f2615c82cc8f8f 0x11fa3e5c1ed05b1 0x3fc00747cd8722 0xa8439c47cf81f6) (w 0x177c39c47d18dba 0x1f3e34287ce8fa7 0x1a7c00747d58202 0x1f66343800e8faf))))) (q (q (q (q (w 0x3a3edc68f001d 0x6dc15a46858d0a 0x1f7e16a82d90fbb 0x17ec17185f50c11) (w 0x1f861bf82f08c13 0x11ec23f845708a6 0x1f9618183608fc7 0x3a3f0c4430fc1)) (q (w 0xde423e47e78766 0x105420782f108ae 0x114c17847e98fc6 0x6ec16b47eb88ae) (w 0x1fbe15485bf0fdb 0x10223dac2530f69 0x11143d844018802 0x1f6c03687108813))) (q (q (w 0x1c3c036800e8fe3 0x1fce3f884630d1a 0x1fd623284670e3d 0x1f9c21947f38fe6) (w 0x1fde11a822e8fcf 0x1fe637884630ddd 0x1bb43fdc37905e1 0x1a4400747fd8de6)) (q (w 0x3a3ffc2f10d23 0x200e08288018212 0x16e2402c4670d1a 0x1e1c403c495092e) (w 0x2026222847d0852 0xbc42b0834b0b71 0x2036341800e9017 0x203e12480bf01c1)))) (q (q (q (w 0x1bbc362823b0e55 0x204e22682f09023 0x1b1c36283f50da1 0x205e22082f0902b) (w 0x41c40cc06d0269 0x1b0c3f486d29037 0x1a7c3da481d8d92 0x207e14982970e92)) (q (w 0x1b2434182930f69 0xb0c35146838d7a 0x166c2d648218d7a 0x1c8c34681709047) (w 0x180630082e2904b 0x209e0ab815904ed 0x20a624a84970b75 0x5c23dac8270f6a))) (q (q (w 0x1ed434fc7490d3e 0x17ea3dac24d04a6 0x10ba2fac15d0bea 0x2dc09945fb866a) (w 0x9ea415c103104f 0x6c413b482d821e 0x9e2417c29305a6 0xa5c16a4831852e)) (q (w 0x20d608581389067 0x20de36e84630db5 0xecc41cc06d0fb1 0x20e4376483b8dda) (w 0x20f616186a49073 0x4ca41fc48709b1 0x4140074841820a 0x211623184729087)))))) (q (q (q (q (q (w 0x211e2ef85d90df5 0x1bea3dbc2570f6d 0x1cda424c5e10bd2 0x1cda425c5dd0bb2) (w 0x1bea426c5e10bce 0x1cda427c6f10bc6 0x213e42785eb0bca 0x214636385e30da1)) (q (w 0xaa4429c1e705ad 0xf3c08f80b090ab 0xd0c17848578446 0x215a42cc47d06c2) (w 0x3a423d885b811e 0x464058485d81d6 0xf2c111885f8122 0x2fc407885d0266))) (q (q (w 0x19f242ec24905aa 0x1b92430c287050a 0x1aea431c679050a 0x1bb2432c665051e) (w 0x21a635288678a0e 0x20e2435c67f001d 0x2c2402c805020a 0x46e04883cf0236)) (q (w 0x21b638785030e49 0x1d3a437c689001d 0x60a438c7310bc6 0xc6c265418382aa) (w 0x1d52439c51f0a3a 0x213642687330bc6 0x21d617482ef0835 0x21de18c831f0a41)))) (q (q (q (w 0x1ae243cc04909b5 0x136a43dc6ab07ea 0x13ea43ec1b3037e 0xe8a43fc4950696) (w 0x8ba440c2e705d6 0x15242c14883816a 0x221e1838366910b 0x972444c28f0595)) (q (w 0x9a2445c16502d6 0xff42c1488d83fe 0x22460ff852c911f 0x4ca449c30506d1) (w 0x87415a489581e2 0x33c065800e912f 0x15d42b8874c9133 0x1c942b787289137))) (q (q (w 0xa24135489b9136 0x2540678800913b 0x9e2400c137026a 0x4d244fc217043a) (w 0xa242d748a18216 0x22960ff82309147 0x42fb861f0bd9 0x12ac2c048a782ba)) (q (w 0x22ae2e6852c9153 0x173429783d30459 0x15a439543d38baa 0x1cb439285490a5f) (w 0xf2c05848ad9136 0x22c61908036915f 0x22ce3a785750e55 0x22cc2b4856b0e49))))) (q (q (q (q (w 0x159c2b587289167 0x1d642b8872a916b 0x15cc39448b7916a 0x15c436748b98d8a) (w 0x208a45cc8b90af2 0x17b400048bb8512 0xc4c18645ed8bde 0xda41b285770bdf)) (q (w 0xc004833501aa 0x22fe07b8134917b 0x8c411f81ff116d 0x8fc44748c1845e) (w 0x42445e8138911f 0x230e08287da917b 0xd92462c23f045d 0xcd42f7c3690bde))) (q (q (w 0x232640882ca918f 0x1e9a465c3c108c1 0xb2a3d3c5d50b8e 0x73416748cd84fe) (w 0x8e411d865e919f 0x234e15a82d291a3 0x8ec35248d583da 0x119438c48d78d42)) (q (w 0x119436148d98e6a 0x119438d48db8d8e 0x119439c48dd8e6e 0x42c21648df8e3a) (w 0x238e025843291c3 0x16b2472c23f0b05 0xe0417848e7887e 0xd3c1b084fb11d3)))) (q (q (q (w 0x10cc21783e70752 0x17340ff826c91d7 0x5ec0e548ed8baa 0x23c621a85a891df) (w 0x10fc479c2890b59 0x1f9a47ac5cd0b8e 0x21ba3f3c33300de 0x1f9c099801f0196)) (q (w 0x23de0ab84650086 0x238e1f488e3001d 0x23dc09c80cf0196 0x2641db48f782ae) (w 0x10bc1e088f98266 0x1c3c19988fb8866 0x119447680ed11ee 0x23b6292819f08c6))) (q (q (w 0x23ea47bc0990265 0x1c3c36d83330216 0x4ca47dc46308ca 0x23b447d88fd8196) (w 0x23bc35448ff8a4a 0x16402187e70e2a 0x11942ea85d10272 0x23b447d8575033e)) (q (w 0x238a3f3c1570a4a 0x23ec47f87e7019e 0x1f9e0ab852511da 0x3c199806f1125) (w 0x42c02381050db2 0x23b447d84650fce 0x6aa3f3c1570a4a 0x23ac0858893808e))))))) (q (q (q (q (q (q (w 0x122419984d7036a 0x15d436486c311c7 0x224a476c1570af2 0x135c0da88fb04be) (w 0x55c36285770912 0x23b438783330e46 0x1f9c23184650a4a 0xedc00481aa9127)) (q (w 0x224c219842f0782 0x15dc24484d7036a 0x23ec362833304be 0x1f9c47687230e1e) (w 0x55c23184650a4a 0xd9403787f28fcf 0xd3c27d82f10702 0xeb429e84d7036a))) (q (q (w 0xccc219842f076a 0x20dc44e866e9127 0x224c076810b01ee 0x1c8c396870f0e52) (w 0x67c23285d50b9a 0x238a44ec4630fce 0x22742b887190e86 0x226c24c815708ca)) (q (w 0x137a3f3c4630fce 0x1d0c34d83330912 0x228c337489d8e32 0x42c07b8435106e) (w 0x14f427084330852 0x1c3c19984df09b6 0x126444e85710e5a 0x11942e685c71136)))) (q (q (q (w 0x1b1241bc7e708c6 0x12642bb88ad1122 0xccc26f84810912 0x1c8c346870f11f6) (w 0x1f9c23184650b9a 0x1222346c8370a4a 0x10b2448c15b0922 0x17342e383b311e2)) (q (w 0x1c6c2a484d909c2 0xccc46f84650ad6 0x1a342ba889109be 0x227641b87e70a4a) (w 0x1a2444e87850265 0x224426f833308ca 0x1f9c292868d0aea 0x1a2444c8139106e))) (q (q (w 0x137c19c84650666 0x20dc29285751122 0x19b23c2c68d0fce 0x42c07b86d911ea) (w 0x237c38d85490f0a 0x15d444884df0666 0x1f9c232868d0ad6 0x4da346c8370a4a)) (q (w 0x12426f478580de 0x173444647e7808e 0x1e1438848378baa 0x20dc39a85710fea) (w 0x6d40d548378d1a 0x1c4419984df09ae 0x15dc2bc88910fea 0x2276346868f0ae6))))) (q (q (q (q (w 0x1c44451c33306d1 0x4b406780250fea 0x1a3408281090fb6 0x237e27085ae915b) (w 0x227436388ad106d 0x1b7433887db0512 0x42c08280f70212 0x20de076868d0e72)) (q (w 0x137c26b81b511d5 0x15d42b888910666 0x147c18d839a913b 0x226409948ad8a3a) (w 0x20dc475c68f11c7 0x11426f48ed8d1a 0x224447688f18086 0xf4a476c5750ae2))) (q (q (w 0x23dc21943d38a92 0x1bc19987f311eb 0x1a3447687f50e22 0x224c38848ed906e) (w 0xfa404c87f5076e 0x23b4346872f0272 0x20dc219842f0782 0x137c29e83b69127)) (q (w 0xf0444983e90132 0x23b409c8433085e 0x1fd43884893906e 0x224c19c83331132) (w 0x1a3c41b88ed0272 0x118c387468d8d1a 0x1fd419988378e22 0x23b611d82ce9127)))) (q (q (q (w 0xce4232868911c5 0x1362471c8930666 0x5ec11548fb89d2 0x24062ea86ad11ff) (w 0x23aa481c5470a59 0x238e449833911c6 0xfb411f84010ca9 0x1cdc39780231202)) (q (w 0x22642ba87310ad6 0x1f6c213832f0d1e 0x1b740ff8049020a 0x15e436388e30216) (w 0x200444985710e6a 0xb2a347c8930d1e 0x23ae2ea85c7050a 0x3a2480c1db0a1d))) (q (q (w 0x3c32880190802 0x1c4c1978105047e 0x4dc19988db11ba 0x224c2b585791132) (w 0x1a3c23288e30092 0xccc34448dd846a 0x24160ff822a8d13 0x1b640ff88ff0d51)) (q (w 0x236c46c87150216 0x15e42ea88dd0666 0x119434485750ae2 0x1a2644988e30d1e) (w 0x16e2347c3770a21 0x15ac362489389d2 0x16dc26b48d98ada 0x4cc08581aa91b7)))))) (q (q (q (q (q (w 0x13c440080431132 0x224426f84d702ae 0x14c246ec5710aea 0x10c09a453183fe) (w 0x159c24448e3808e 0x15dc24449078ad2 0x112440949098ae6 0x10ca485c4291027)) (q (w 0xf9c17f890d9006 0x108c1f4813887cf 0x1fd63fa8836921f 0x20de08683b30865) (w 0x24462ea85d111dd 0x943e284630fb5 0x23743fa491387d6 0x41448983690feb))) (q (q (w 0x1a3409a81370212 0x1fd434649138d12 0x41447a47f58d12 0x1fd403788dd0fe6) (w 0x1a2648986890d1a 0x722346c3c90ac1 0x2ec1f647f382f6 0x7fc11640bb8802)) (q (w 0x237610d85bc8feb 0x10b247ac0b3045d 0x8942dc4913821a 0xeb421449158b7e) (w 0x86410749178892 0x24662b985bd0a8a 0xd9a48dc3c3076d 0x12e428d491d8702)))) (q (q (q (w 0x63e0c784a8923f 0xb32490c1f90455 0x42c13e492384fe 0x249e1e685be924b) (w 0x1c72305c61f0c15 0x11043f049298a92 0x24ae23d847f0fc3 0x21aa496c38508f1)) (q (w 0x414354892f80de 0x24c609b81330082 0x1e4a499c3330865 0x414342493580de) (w 0x24e61908088926f 0x1dde2ea85c70eed 0x1bda49dc2970b79 0x24f60ee84ab0a42))) (q (q (w 0x76c35a81d90c79 0x25062e387a2927f 0x10bc04e81090fb1 0x8fc37d49438852) (w 0x251e19582f0928b 0x10ca4a4c8030265 0x20ec219494b8762 0x1ff241dc8030272)) (q (w 0xbc23fec6ed06fe 0x110c214494d8886 0x2546144866a929f 0x20e24a9c3c705e1) (w 0x200241cc6ed00de 0x152447948018d0e 0x147c0ca84ca91e7 0xccc37649558a36))))) (q (q (q (q (w 0x20044abc6ef08ce 0x25661e482f09003 0x256e1ff840305e1 0xbc24aec1b70561) (w 0xc54178495f8826 0x14ae2a4852a92c3 0x10b24b1c95b07d9 0x13842d449658686)) (q (w 0x8c4a449678a36 0x258a400c8010d0e 0x11f24a4c3430842 0x25a64a489630682) (w 0x25244b483df08f5 0x119c37886ef1002 0x1bcc19986ed08ca 0x1bcc4ad847a9003))) (q (q (w 0x22441a584d69293 0xec42ba83df08f2 0x200421488011292 0x1bb43c289429293) (w 0x20044a486ef08ce 0x258a4b4c6891293 0xd2437987fd0782 0x1bb41b089690d12)) (q (w 0x2444352496b9002 0x1bd402c84df033e 0x15d448788910d7e 0x110c4b183b10af2) (w 0x1bcc4b584650de2 0xd82487c9691002 0x119c37684410ffa 0x25a448786ef0ff2)))) (q (q (q (w 0x11044a6490f9002 0x127c0e6893c9223 0x24f62ea85d10392 0x119c37783e71221) (w 0x243c40086870de6 0x1afc0bd893c87cf 0xbcc18185790dea 0x24f44028132927b)) (q (w 0x16403586a50c5e 0xf9c37683650046 0x250a1f3c90f1002 0x119c37683650046) (w 0xf9c23c83e30dde 0x205a1f1c90f1002 0xf8c18989490692 0x20ea1f1c90f0de6))) (q (q (w 0x1bb44008687060a 0x1fe448786f108ca 0x42440c430587c6 0xf9e0d4827a87c7) (w 0x424400c3390865 0x20ee3438898900b 0x424487c339085d 0x1436256850c927b)) (q (w 0x226406788031001 0x252618283e90d0e 0x255a4b4c33306c1 0xefc3fe49579292) (w 0x9400f836308f6 0x255c37689430852 0x25243fc86ef08ce 0x20e41b24943860a)))))))) (q (q (q (q (q (q (q (w 0x11043fe83050132 0x119c37687f91286 0x25ae4ab89490dde 0x200c096802506c5) (w 0xd8c4b5843286c7 0x1a1c4a184410ffa 0x119c37687f9060a 0xc164ab89490dde)) (q (w 0x1fb21b1c37f0ff5 0x3a343c87f037e 0x87416b46478c8e 0x5ac0fb87ed85b2) (w 0x7f445347f982ce 0x8942b241fb83f6 0x57c00747fb8b6a 0xb540c8825c82bf))) (q (q (w 0xe4417847fd85ae 0x250e031813490ff 0x252623f834908f5 0x255e17282eb083e) (w 0x25ae31a81dd0391 0x25b639184670e25 0x25be43784670f89 0x5724b8c20b04f9)) (q (w 0x6dc16a46098c12 0xc6423d497385b2 0x25de222897588fa 0x10a24bcc3c90b71) (w 0x119c319497b877e 0x119c355497d8c6a 0x119c38b497f8d52 0x15442dc49818e4e)))) (q (q (q (w 0x5a401882f09307 0x261e04c80d4930b 0x1bf24c4c4331296 0x11d24c5c5dd0bd6) (w 0xcbc217498d86ee 0xa143e4498f889a 0x173c2e182ca9323 0x170c1fb84709327)) (q (w 0x11142de49958b9a 0x25964b28432932f 0x175a4ccc38d08f9 0x15d4244499b8bba) (w 0x177c44444898ae2 0x86c29d85609113 0x26762f282ca8a77 0x175a4cfc10b04f1))) (q (q (w 0x135413e49a18bd2 0x269608584331347 0xd624d3c1ed0a39 0xbc24d4c4ff06e2) (w 0x257a4d5c415081e 0xe2c43f495f881a 0x86c112827690ff 0x12b41fe8584935b)) (q (w 0x21400c8038935f 0x1041b240398112 0x141c2eb49b18092 0x26d612185849367) (w 0x135a4dbc7690bad 0x1ac1b349b989de 0x26f61b8850a9377 0x19244dfc0b507b1))))) (q (q (q (q (w 0x270e031812e9383 0xd624e2c0b307b1 0x13a435d49c786e6 0x27262f085d90d6a) (w 0x272e09f80f30cc9 0x11d24e6c1a912e1 0xff423849cf86de 0x274e0f582d893a3)) (q (w 0x60a4eac43508e1 0xaac16a49d78316 0x276e21f847093b3 0x1acc4eec5030bad) (w 0x278614a82d493bf 0x137a4f1c59d0bad 0x12b424d49e58902 0x27a635a876913cf))) (q (q (w 0x2792063c0c70c91 0x27a435949e5836a 0x27ae036813893d3 0x26f24f6c14b0595) (w 0x27a24f7c503095a 0x19fc48649f18902 0x27ce17b8356921b 0xe144fac6a90a06)) (q (w 0x27be4f786a893ef 0x278a401c67f1005 0x1e744fcc6a3057e 0x1ab24fdc3cd0a8a) (w 0x27f61f7887b08f6 0x25fc4fd88030859 0x10b404d854493f7 0x27ec35d84490aa6)))) (q (q (q (w 0xce4354800f0a06 0x15cc2b886a10666 0x1acc33f890d099e 0x27a417b86a8921b) (w 0xd94011836093f7 0x28061b5846c93ff 0x1a41b482f30935 0x27bc25689ff0746)) (q (w 0x1a8a4f7c6ad0d6a 0xfe44724a0393c6 0x281e08589f8940b 0x25fc35985030d76) (w 0x10a421683330d52 0x15cc3508553079a 0x2f40994a098ae2 0x283611a82d89417))) (q (q (w 0x1484507c19905b1 0xe144ff4a1183da 0x27bc4f284fa9427 0x1acc27086b10ed2) (w 0x137c13981aa93cb 0x9dc35142738a7e 0x1a8a4f7c27f0512 0x27bc2d7859d134a)) (q (w 0x13b4139854509a2 0x110435d866513ca 0x10a448b84350896 0xbac270867f0866) (w 0x28242b386b90006 0xfbc23d4273921a 0x24640b584fa93cb 0x1104216810b041e)))))) (q (q (q (q (q (w 0x19fc35a87610d5a 0x15142b982eb0d62 0x15c435586a905ee 0x42c50589c09233) (w 0x1a8443d89f90d42 0x281c21649ef8d56 0x27bc35689f98882 0xbdc48c84e90d76)) (q (w 0xccc354897f0a06 0x28241398327099e 0x15c42b386a10d56 0x1acc48680050ae6) (w 0x159c35c42738ade 0x18a2139c2731392 0x27fc186490d80d6 0xdc4287491986c2))) (q (q (w 0xd3c1a284289393 0x9ce358827305e2 0xf524dec5e71379 0x42c3514a0785ee) (w 0x282e2a387789413 0x11c250ac3ad05e1 0xdc42364a1790f6 0x25fc4fe8a069433)) (q (w 0xd3c1a589190d52 0x285435586b3068a 0x15bc13983a50d62 0x11b2139c5670ae2) (w 0x19fc44c49fd886a 0x287615f8a089437 0xd8c50fc32d1231 0xcbc4a74a2185e2)))) (q (q (q (w 0x181e30382e2929f 0x1ae2511c2430c91 0x280448c49e993d2 0x12b42f0857e944b) (w 0x6b60d684e6944f 0x3a486c14d1219 0x226409b80f100ce 0x1f04332862901e6)) (q (w 0xf4433f8145029a 0x28a62ef85d69133 0x1d82515c10f0865 0xccc3548a2d85ee) (w 0x27c426b4a2f864e 0x28c615f86a293e3 0x11c2519c4490b71 0x90c0634a358286))) (q (q (w 0x1e62063c6a511ae 0x11043564a378216 0x28e635584630f06 0x154c51dc4530b71) (w 0x178c35d86ad147b 0xc9c26b4a3f8bb2 0x15cc4fc86a09483 0x140c1398a3b0d76)) (q (w 0x11fa4fcc6b30d52 0x1e0a521c47d078e 0x27e64fc8a458882 0x12c3d2826f0355) (w 0x16ec26c84d70a8a 0x291e14a827884df 0x28bc2194a4981ea 0xbdc2b389e8945f))))) (q (q (q (q (w 0x27a635985710d56 0x26c35d89ef001d 0x12042a2826f0fce 0x1da433f82f713d2) (w 0x1aac2b386b5145e 0x9be2b986b30ae2 0x1e0c19984351449 0x21ec139826f0d52)) (q (w 0x15c42b389f90d5a 0x28744fe842c84df 0x14fc4d28a0293d3 0x15c42b3887b13d2) (w 0x14fe28185730d42 0x27a604d80970265 0x151402589ef001e 0x19fc29f84d909ae))) (q (q (w 0xbdc28185670ae6 0x14fe35985710d56 0x14fc35489fd0f05 0x25541b58a330d76) (w 0x27e4356887b04de 0x15c42b382730d62 0x27941a189f084df 0x14fe35986a905ee)) (q (w 0x255233fc7eb0b71 0x24644fd49e590fe 0x135c21484810692 0x27be35586b3065e) (w 0x25541a083490851 0x1ac413782f113de 0x159c35c857104e6 0x25fc51c8a2084df)))) (q (q (q (w 0x11ea4f7c6b10d12 0x1de24f8c3c9079a 0x27c41788a210a7e 0x1aac35986b10d6a) (w 0x9bc2a385670d72 0x14fe139857113de 0x14fc4aa836b13ed 0x159c35586b30d62)) (q (w 0x9bc29984d7064e 0x14fe139857113de 0xdac199832713e9 0x21ec50586b512aa) (w 0x14cc26b853f0d5a 0x1acc13986b104de 0x27bc2b386b90d56 0x2794356426f8ae2))) (q (q (w 0x17842f18a3f0d6a 0x1ac42b386b904de 0x175a137c56f04e6 0x28dc352453f8bb6) (w 0x279650e86a10496 0x84a4f7c239059d 0x5540c0421382b2 0x5560aa81848303)) (q (w 0x15820c2c4970ab9 0x125c2b1455d892e 0x8460ac82108ac3 0x157a0d5c1570355) (w 0x564107455f892e 0x158e24b8564841f 0x1322263c493098d 0x124c26644c98926))))))) (q (q (q (q (q (q (w 0x13ee24a84fa899b 0x24ba265c4930995 0x125c346456580da 0x241e0ad89068d1b) (w 0x14ea484c15b1211 0xf343fd453b892e 0x12260ad84888ff7 0x12d2497c2c31439)) (q (w 0xb7419444b5891a 0x8060a882008653 0x1212241c1530905 0x924341415382a6) (w 0x1a0e2f1888e890b 0x1e7a3cac5e70f29 0x207c3da479f8572 0x207e12488208f6b))) (q (q (w 0x22f2421c69d1085 0x179c4c6488f80da 0x230615f88c0917b 0x8c24c6c45508f5) (w 0x118c1ec4231857e 0x27d62f5847093e3 0x142a4fbc5e70a15 0x178c4d749f989fa)) (q (w 0x27ee1fb89be935f 0x2405c8071015 0x17cc00045f18be2 0x17ce2fb815c8003) (w 0xb8a0aec5f902b9 0x187c30742e38c06 0xb8e31082e28bef 0x17c22fcc61b0c21)))) (q (q (q (w 0x183430345f18c1a 0x62ff80008c07 0x3a0b1c163001d 0x55c007415b82b6) (w 0x5660ac800e82af 0x3a0b0c161001d 0x1a6c00745ff8d26 0x183634b800e8c0f)) (q (w 0x3a307c663001d 0x189c00746118d3a 0x1e0038170801f 0x5c2005c00b02e1) (w 0xb84241400d801a 0x54e170815282e3 0x54a0b8c48b02e1 0xf0c29d41538916))) (q (q (w 0x122e24b87fa8907 0x26a229dc5df0f3d 0x11c43c461b88ca 0x9bc3588a148c3f) (w 0x189e19784d68c43 0x9bc13986210a7a 0x1a9412586a084e7 0x1c0ac4663857e)) (q (w 0x7c06a46938016 0x1a6e14387c88d2f 0x255234ec0b507ad 0x24bc3d8479f89ea) (w 0xb2a3fdc6a10d62 0x3d413c48798486 0x1d7c43282cc9353 0x4d401e81249407))))) (q (q (q (q (w 0xa9c16b4a0b81e6 0x23c11180ae942b 0x287609981250252 0x147a512c4591331) (w 0x1c4354a3f919e 0x79c525c00b001a 0xb5416b8253049a 0xa5c2df4a4d8d62)) (q (w 0x294608086a2949f 0x22241658665050e 0x295607b866494a7 0x90c5298a57827a) (w 0x73413f82d694a7 0x93c12a8a4a94b3 0x7345064a5b8d62 0x1a8c3cc866294bb))) (q (q (w 0x205e35888168cc7 0x21aa52fc4e10a15 0x16f2530c0cd0192 0x6d427d4a638786) (w 0x135c533c4df14cb 0x29ae27f85d694d3 0x11ea536c333085d 0x19c09b4a6f902e)) (q (w 0x2914066839d14e3 0x12423e810510d6 0x10b449786a10852 0x1ac41788a6f077e) (w 0x15245134a73902e 0x29de1d283d494eb 0xdac1c289f30d51 0x15dc35985d308fa)))) (q (q (q (w 0x1aac21483270ff6 0x29cc23d83ff077e 0x1fee40b86b105e2 0x109c4d889ff10d5) (w 0x29ce2cd85d6884f 0x1a8c53cc59f0bad 0x29cc35d8997052e 0xb2a539c6b509fe)) (q (w 0x1aec4cb827f14ae 0x1a92529c24314a6 0x10b43548a5314e6 0x23943504a538f06) (w 0x175c28186b30aee 0x224c35d859b0a92 0xe1423e4a578d52 0xf243248a5314ae))) (q (q (w 0x29bc1f783bf081e 0x205c35882f10ff6 0x1fee13986b70d72 0x2ee05d80c510d5) (w 0x25fa062c0cd026d 0x11ec1ff83bf1472 0x205c35882f10ff6 0x16405981368ff7)) (q (w 0x13942718608902f 0xb540db81f689c7 0x205c1ec44e585b2 0x29ac35a460986b6) (w 0x79c14982d6902f 0x1fec2068a6e9473 0x26da529c6b105e2 0x155c2dc4a6f8ad2)))))) (q (q (q (q (q (w 0x29a61998a6894e7 0x16fa53dc2710355 0x8942ae4a7d844a 0x2a0612482d494ff) (w 0x2a0e09980dd0249 0xb640db819303ed 0x2a1642e824905aa 0x29fe2dc8a7f0b7d)) (q (w 0x27d2525c6b11495 0xdcc2374a87828a 0x2a2650c86b488df 0xbc20c4c1890969) (w 0x292a22fc45d08be 0x12d615282d904a6 0x25e2545c1b70b7d 0x7a45254979878e))) (q (q (w 0x25e453f4a8d83de 0x2a4644c8648951f 0x226644c8a4d0d49 0xaac549c1f105ad) (w 0x4fc35286290cca 0x2a4254ac14b0292 0x9345254a918296 0x146a54cc253152f)) (q (w 0x147254dc3170626 0x148254ec51f0636 0x121c26b4a9f83e2 0xcf419d83569543) (w 0x1474546839a867b 0x29fc17382eb0a36 0x151c112857f0956 0x2a3635c85bf0b72)))) (q (q (q (w 0x18a40f884b51499 0x19240a281430d4a 0x3dc21644b5952a 0x1aec2748a8c9547) (w 0x10d42348353151b 0x6242c14aa590f6 0x62617186170afe 0x10ec28486a70d5e)) (q (w 0xe9455142e38a92 0xbd443d86ab07aa 0x21ec355843505c6 0x10fc33286b90d6e) (w 0x2774359856f154a 0x19c04c886a85c7 0x10b42178133008a 0x15bc53f443b826a))) (q (q (w 0xee421b86bb09d2 0x10d44ee86b305c6 0xa940f58a4a85c7 0x1fbc16a82d9086f) (w 0x5140a186a50c52 0xb8e17188168c2f 0x189a0c4c5490311 0x15d4359462789d6)) (q (w 0xb8e1718aa58a06 0xd6c1ab803b0651 0x1a9454c86488077 0xca60a2813f0c2e) (w 0x175a171c2e30bad 0xcfc0d64617954a 0x6b6256850b0a22 0x6cc19c8a7b0859))))) (q (q (q (q (w 0x16fc26b84d90786 0x1ad4274889314fe 0x1ae435386af035a 0x126444886bb086a) (w 0x6241d383d4835b 0x140c1aa836f06da 0x1abc546818988da 0x11a435c83530d4e)) (q (w 0x1aac2eb85250d6a 0x1eaa1aac2e314d6 0x1aec40984b91402 0x1ac428181890d66) (w 0x1aac35c86a70d5e 0xd541718a6b0d6a 0x15bc35941898bae 0x62435b850305c7))) (q (q (w 0x12e440941898bae 0x6221aac8930f56 0x185c43d41898c2e 0x6cc0d541898312) (w 0xdb621685bf04e2 0x2a6c05dc0bb07d9 0xdbe358836d1026 0xdbc1d4842114fd)) (q (w 0x135c26c832f0672 0xdbe27485751122 0x23821d3c0ff1295 0x43c40046af886a) (w 0x29ee2cf86a31003 0x243a546c10b0265 0x156c53f490f821e 0x12ec0f488131496)))) (q (q (q (w 0x86c2ae4aa58972 0x1eac552851e954f 0x1ad431484e906aa 0x1ac41b5837106e6) (w 0x4cc00f886a86ab 0x2a96085882b026a 0x239435285471275 0x11d455286490296)) (q (w 0x1a841aa89fd121e 0x1aec43d86b90aee 0x1adc2cf86a30b36 0x109413c43558312) (w 0x29fc1018aa58536 0x7a426b82e71496 0x13a44aa851f03de 0xdc41b986b50c52))) (q (q (w 0x2aa644886b106d6 0x136453f83c306d9 0x281a555c4e91126 0x21ec23686af074a) (w 0x15ec55486ab0d66 0x1aec2cf86a306aa 0xd560c486b70b36 0xdc423a46af8ade)) (q (w 0x2aa614b827a940f 0x1362556c7610d69 0x13a4449836d0a66 0xc9c55684290672) (w 0x1a8c2ce86bb0852 0x158a1b6c6b305ee 0x23841b64aad85ce 0x62435583550d5e))))))))) (q (q (q (q (q (q (q (q (w 0xbdc4e2813286db 0x1aac43d86af0d66 0xb9417384610202 0x11a41b6835504de) (w 0x62435d859d0d46 0x155415285ba955f 0x1a940f381ed1496 0x19942748a9d150e)) (q (w 0x1ac4557881308a2 0xdb421a8a190d6a 0x158a1aac87b06aa 0x1874449436d844a) (w 0x29dc1aa456389d2 0x1aac35786b305ee 0x1224555435590f6 0x297c53f46af8d62))) (q (q (w 0x1ad435984ad06e2 0x23841d485750d72 0x1a8c48786af0b96 0x1adc2cd86bb0b3e) (w 0x842357c18906aa 0x9f413d8a198432 0xd542b886ae9557 0x167c2b886b68d5f)) (q (w 0x31c25a8a3e955f 0x7c40f483ed0d4a 0xdcc3d58629063e 0x13a454d8a9d06d6) (w 0xc6418f87aa818f 0x1aec063846c896b 0x2242063c6b70b36 0x31c21084d70aea)))) (q (q (q (w 0x114433286b9086a 0x1ac4357881309d2 0x62435b859b0d76 0xdbc32483fd06aa) (w 0x204c1aa86b9096a 0x62435b859b0d76 0x2ea063c6b10d5e 0xc9c3b040bb8d62)) (q (w 0xbfc435810d0866 0xff432480bb05e6 0x1ad453d8a8907de 0x1ad41b889fc8177) (w 0xff43e0864885ff 0x31c05d842305fe 0x166c35d8813089a 0x10d41e886b10d6e))) (q (q (w 0xd543578aaf0d46 0x26ba05dc6b90312 0x15c405d40c7847e 0x3f413d40bb86aa) (w 0x29c05041898352 0x10bc04e83b685ff 0x110c197894f06ab 0x295c32446af85d6)) (q (w 0x21fc23c83ef082a 0x205c3b0c2e70d62 0x1ab43fd86b906a6 0x22ec33249fd8176) (w 0x1ae42a48435088e 0x6144fe80bb0d5a 0x1ab435787fb05ce 0x1fee35d86b70176))))) (q (q (q (q (w 0x1a8a45dc87f08f9 0x15bc4ef47fb8ff6 0x294a3fdc7fb13bf 0x27f605d86ad0d5e) (w 0x1ab435c83530ec1 0x259a3b0c6b70176 0x15ea4b3c3910972 0x109413c8a4b0406)) (q (w 0x135c54e81e703da 0x9fc43284e10d4a 0x259c44888230b52 0x1ab43b08435088e) (w 0x1ae435b85490176 0x1aec4fe82e7030a 0xbdc4df47618ff6 0x1d864ef87608ff7))) (q (q (w 0x1a923fdc7fb0d65 0x15bc3fd48659406 0x21923fdc5730d42 0x18a433286a50282) (w 0x1d863b0881690cb 0x11fc1f784151381 0x15cc35082730722 0x1aac2b786b305ee)) (q (w 0x1aec3b0859b0d6e 0x161240bc0bb0d5a 0xe4c432496787de 0x1054511896690cb) (w 0x1acc256886508fe 0x1ae44ba84470ade 0x1adc35286b504e6 0x1ab435d87610b36)))) (q (q (q (w 0x3aa40bc8170176 0x216e16a80e910b6 0x219614981a504f5 0x18224b3ca9910b5) (w 0x21944b3864907f2 0x11fc1b5831d0216 0x2ec35689750d72 0x10543fd86488c13)) (q (w 0x1acc17b860907de 0x172c35588170ade 0x1adc139859d0d46 0x1ab435d87610b36) (w 0xffc23d46098176 0x185c30447619176 0x15c435d86b70b36 0xbac53f46098c12))) (q (q (w 0x25d423e8a530696 0x1fee25a87cc8c2f 0x1ab430484450c2d 0x13bc53f46178176) (w 0x9cc4bb8608902f 0x2ee05d86ad0c2e 0x3a4075808f0161 0x27742b486b28c13)) (q (w 0x112c17846178176 0x7c416c444b889e 0x137c1a78a64889f 0xdc4239496789ae) (w 0x18c0a48628937f 0x1f0409a8a1b0c92 0x18024e0c6ab0266 0x1eaa01dc03b0c16)))))) (q (q (q (q (q (w 0xdc435a860b897e 0x3dc21d49dd86d6 0x277e1e188928877 0xdc44ee86b505e2) (w 0x27cc35549fd8d62 0x10bc19389fd0ad6 0x1acc085898f085a 0x28ba4f9c0bb0ad2)) (q (w 0x9ea4fec2f714ee 0x2dc1db4a038b6e 0x16421986490272 0x27f41ad832707ee) (w 0x27f635582f7145a 0x1ad41ab84e91481 0x15ac35589fd05ee 0x2244359810b0b96))) (q (q (w 0x11242cf86a30ad2 0x1aec358881313ba 0x1a8c4f986b70b36 0x172c2cd859f0d76) (w 0x1ab435b80bb0c2e 0x27ce27584d693bb 0x6aa4fec4bf05e1 0x135c26f84f3008e)) (q (w 0x106420882f0808f 0x288e12b82d889e7 0x1d961e383490ec9 0x292a517c4eb0a35) (w 0xd542144a418322 0x13c443e85be86ab 0x299607d842c94af 0x16fa53bc32f1371)))) (q (q (q (w 0x84253dc4f1053e 0x2a2613b827b0136 0x1aec54cc44508f5 0x1adc30b859b155f) (w 0x1014357461793ba 0x1ac44ee861712be 0x8942b046178176 0x13c415785be93bb)) (q (w 0x2ace0a684729563 0x15645254ab58d4a 0x2ae60d881f2956f 0x2aee17382eb14a5) (w 0x28ba55ec87f0f55 0x6fc2de4a2f90fe 0x27de27089f6957f 0x4d2560c34905e1))) (q (q (w 0x13b45204ac38202 0x16ea520c51b0a42 0x13d44c14ac589ee 0xeb44098ac785e2) (w 0x2ec2b386169593 0x185e209847e8177 0xd52565c06b0269 0x2b36534896705d6)) (q (w 0x2b3e3c183bf06a9 0x11c409f8a551381 0xfbc1e8840b0c92 0x2b4627582f094ab) (w 0x272c0358a1b026d 0x27060a489c10c52 0x18a44e5c0f71595 0x286e09f81490cca))))) (q (q (q (q (w 0x2b4e1b083151231 0xbc456ac3bf0f05 0xccc56983190eca 0x241c2eb87690c4e) (w 0x1aec2cd85690ad6 0x1adc05d86a90d62 0x27061e889c095af 0xbc456cc32b06a9)) (q (w 0x104620c84111026 0x2ec3548a1b08e1 0x2954208864907de 0x1ab405d86a90d62) (w 0x6d40d5441195ae 0x1a4032886a94ab 0x2b6e2ab82f095af 0x1e0a56ec4f10b75))) (q (q (w 0x1a7256fc3cd0786 0xbac56c469d87ee 0x204c53982f095c3 0x2b361998acc94e7) (w 0xa6452085610b31 0x9e42db8a6908c2 0x6ac0868433013e 0xc5c021886b06aa)) (q (w 0xd944ff82e505ce 0x135c0da891906c2 0x20ca2b0c33309be 0x9c42de4a4194b6) (w 0x204c178842f0aae 0xe0c559862895c7 0x1a8c52086a515c6 0x1adc5668a6f0b3e)))) (q (q (q (w 0xdac26f81b50ad6 0x1aa419984d70696 0x290635889070176 0x2ad2537c44b085d) (w 0xbc456f859914b6 0xe241c085130c52 0x15841b5834b1482 0xccc26b84df036a)) (q (w 0x15ac2b480bb0d52 0x1ab420886b1120e 0x10ee228843a8823 0xbc22b0c0b70ac9) (w 0x10c1b24817902e 0x106a520c33709be 0x106e27484b512f2 0x27ca559c3c715a9))) (q (q (w 0xecc2b249f3865a 0x20dc4354ab58f06 0x6d452089ff0356 0x2b5619984d709be) (w 0x1e0c217809d084d 0x152441144278666 0x2b961528a4a95c7 0xb6416a81e5086d)) (q (w 0x135c1b589f6886f 0x1da4256833315aa 0x1acc05d86a90d6a 0x2b961548ae493ef) (w 0x9fc5728ae30d75 0x192435288991422 0x1ab423889c11522 0x15d44fb8a010d72))))))) (q (q (q (q (q (q (w 0x1ab435b84110d72 0x2ec35486b10912 0x77c0f085f49133 0x135c1b58a5e83bf) (w 0x1da4256833315aa 0x122405d86a90d6a 0x7862ba86b30d62 0x13844e0c33309ad)) (q (w 0x1aec35c85490b52 0x1ac424480bb0d52 0xff432483ef06de 0x104435c889903c2) (w 0x1aea2d4c6ad0d6e 0x7842d4859b06de 0x22641f783fd0c92 0x104435c86b70d5a))) (q (q (w 0x12bc0bb849c83c3 0xdbe14b827682ef 0xbcc1ec80b31261 0xdac354833306c2) (w 0x21ec35580bb08da 0x786356841103c2 0x104611a843711ad 0x2b9221bcae50b79)) (q (w 0xb52257ca4d1422 0xd0c4a945a98496 0x18a41da8ad69133 0xdac1bb843306ca) (w 0x1674351846d0216 0x2ec3548333136e 0x7943da48d78d6a 0x1ed614b82d505ae)))) (q (q (q (w 0xd924a9c31706c1 0x43421949f7866e 0xcb43ba4a01876a 0x2a461a2851a8eeb) (w 0x5242b280b70c91 0x2b9e196836095ab 0x287a474c37b11d1 0x25e41784a1f85ca)) (q (w 0x4d2574c4e9096a 0x83a024c3690092 0x3c43324aeb8432 0x2bbe25d89a695db) (w 0x1882578c20d04f9 0x1aa4137853d13e6 0x21ec35d88d70176 0x9be2b785710ace))) (q (q (w 0x285e2b88567142d 0x4ca579c6ad03c2 0x2a740f8862915aa 0x2bb256ac90d0d4a) (w 0x7c431485650286 0x24343528a9d15aa 0x19941518a4c95ab 0x18a40a481430c92)) (q (w 0x2b542768a4b00d6 0xe0448686a51422 0xcdc3c8886a921b 0x24341b3836505fa) (w 0x1aa4137838115e6 0x21ec35d88d70176 0x7842b785710ace 0x10442c2426f8d5a))))) (q (q (q (q (w 0x21ec2b983770c52 0x1acc35a84ad0ae2 0x11b42b386b90ade 0x10462b3857110f6) (w 0x1a9433282ab1499 0x2a54324814d0286 0x51421d86648f23 0x18a41c484af0d4a)) (q (w 0x285c54a86490f22 0x1aa40f0826f0822 0x2a5a0f0c6ad0176 0x1e401b426f83ca) (w 0x10d430c84268823 0x2ec35486ad03c2 0x22440238a688877 0xccc21781010aea))) (q (q (w 0x1aec21f8665086a 0x2ec35486ad03c2 0x2b5c1838368808f 0x27407f888110d6) (w 0x2b3421783551122 0x11c21387830666 0x199421a80bb0d52 0x1aec35681e1087e)) (q (w 0x137c27681aa808f 0x21ec2b4889109ae 0x40407f83a90876 0xdec1c0842f05e2) (w 0x1ac421387830666 0x78421f8665086a 0x12be05d86a90d5a 0x10b22bfc5490afd)))) (q (q (q (w 0x12bc0234791875e 0xec455140478d76 0x11c21f8665086a 0x12be35681e10d76) (w 0x1aa2440c3b514c9 0x188246bc0bb14da 0x1da4213837b0702 0x235c08086a313c6)) (q (w 0x12bc21d887b0ad2 0x1aec21f8665008e 0x10d435680bb0d52 0x13d453f404783c2) (w 0x2ad41b444af85d6 0xc0c0f084350666 0x159246bc0bb0d52 0x18641b3490d820a))) (q (q (w 0x1ab44868803060e 0x78421a83a5085a 0x4ca401c0bb0d52 0x1aa448683d70166) (w 0x28460c5818087af 0x2ec35483d706cd 0x1e2440188d70d56 0x186440188d70d56)) (q (w 0x15a443d43d78d5a 0xf5e35688d707ae 0xbc42b5830f0359 0x9c42de8adf1236) (w 0x27427481ab0ed2 0x10bc26f84d70fce 0x1e0c1998a7714ae 0x1aa42d084350d62)))))) (q (q (q (q (q (w 0x224435980470176 0xef4356846b07ae 0x1a82023c1e10876 0xec43c141ad8ada) (w 0x1aa402381e1086a 0x159c43d43d78176 0x1ab402383d70876 0x22fc2b08132808f)) (q (w 0xf5e50d864901ee 0x199402380bb0d52 0x1ab40f086bb087e 0x9be13786488877) (w 0x1a92235c0f10261 0xca60a283290fde 0x1aa419483d70cc9 0x78421a86ad0176))) (q (q (w 0x11f2023c43b008e 0x32409941e1888e 0xf74486842a8653 0x110c195836106ca) (w 0x11c55d836312b6 0xf5e35880bb0d52 0x294c1eec31512d1 0x1586357895e8877)) (q (w 0x10ec29286af008d 0x1aa40238abb06c6 0x11fc1eb86b10176 0x1aa40238abb06c6) (w 0xf721ebc6b10176 0x2ec3548abb06c6 0xf5c35b82730d62 0x2aec1b1847f008e)))) (q (q (q (w 0x11c05d86a90d62 0x10142218354808f 0x1fac40b40bb92be 0x10ee57282d487af) (w 0x13042c98ae50b75 0x10da30cc7ab09d2 0x16f221bc4c10b26 0x7b45258ae50ab2)) (q (w 0x10dc28d852109ee 0x2b941a785ba886f 0xc7c260859305e2 0x2b6a3c4c3c70d62) (w 0x2b942df85bd09ea 0x200e35884bf0982 0x296c52585590b31 0x146c29084f703da))) (q (q (w 0x16ec0f38ab6902f 0xb4a46bcae50a3e 0x235c27b851514b6 0x205e40b84c115ca) (w 0x235e2df89a715c9 0xd242dd83cd05e1 0x144c260880315ca 0x16ea401c6b10636)) (q (w 0x79c5728a4b0ab2 0x1a8a486c51d134e 0x104c3f54a178522 0x16e250dc47f08fa) (w 0x296c2cc4a4d8b12 0x15542de4a578b62 0x29b62aa85ba94cb 0x2a5e178834f0a35))))) (q (q (q (q (w 0x18a255ac0b30459 0x1a941f78a9f08de 0x10643248a950bd6 0x177435d85e30d72) (w 0x204c3c485e70d6a 0x1a943588437086a 0x1ad42f186b90bd6 0x10662ee86bb0bce)) (q (w 0x106440184e91219 0x1a9435c86b50d76 0x17ac2f185e70bba 0x22ea20cc6a9008e) (w 0x10de4af840d0886 0x176c2ec86b50d72 0x9cc357446f8d62 0x1e26209895f080a))) (q (q (w 0x2a5620c86ad0d62 0x111413984e9151d 0x1ae42f086b5096a 0x1ab423786bb152a) (w 0x1ab220cc0470832 0x11be35885dd0f12 0x179c35286190d69 0x2b6230cc6bb0bd6)) (q (w 0x1014206844504e6 0x1864356841312be 0x11c358846f0d76 0xde44af446f8832) (w 0x1aec1bd8ae88c33 0x1ab42f385dd0d6a 0x11c358846f0c32 0xe14213446f8832)))) (q (q (q (w 0x1ab435d86b5088a 0x1ae42f185d90bc2 0x1066023841908de 0x1ae435a88170d75) (w 0x178c2f385dd0d4a 0x11fc35644278bd6 0x109e20c8047084e 0x21fc237c44108f5)) (q (w 0x17742ed86ad0d6a 0x106402386b10d76 0x13a446b4789884e 0x13dc52b48179006) (w 0x1ad44018817121a 0x1ab42f585e70d4a 0x1e242138419008e 0x106454c8788884f))) (q (q (w 0x155c4494427884e 0x10642ec8aae8f13 0x109c35c85e30d5a 0x11144964047808e) (w 0x16e42c9851a8833 0x88416a442789ea 0x205e11085ba9007 0x18c46bc1090269)) (q (w 0x1a8c15f81ac921b 0x28d252bc291035b 0x6b414a8665087e 0x199251ac1eb0c52) (w 0x2abe45e8a958286 0xb640db8a351495 0x295c1f786bb0b92 0x28d635682d5008e)))))))) (q (q (q (q (q (q (q (w 0xb5c0f287950c51 0x296c12b82930c92 0x1ad40238a350cc6 0x4da51ac3ef0d5a) (w 0x2ade3508a57817e 0x2b56332843f1045 0x1a842bb87790d65 0x172414a86a3057e)) (q (w 0x11c2e4854915aa 0x1a3c314477984fe 0x1a8c1488a4b03d6 0x1acc35084ad057e) (w 0x1de435b856f0ae6 0x73402385d30b92 0xb541f782d9036e 0x12722e9c6b90d5a))) (q (q (w 0x174c35a468f8902 0x10d406f812a8ba7 0xddc3ca846d0c92 0x292c0f281b90c52) (w 0x2b562e488848ef3 0x1a8415f8a490d45 0x17243bc8245042e 0x11c16b819107de)) (q (w 0x11c2e48584842f 0x18a23bcc23507de 0x11c40a1813f04de 0x64410b8665087e) (w 0xfbc02385c905ae 0xafc12386a0842f 0xa5415386a31496 0x1724571426f843a)))) (q (q (q (w 0x1de425682e295af 0x199421f8ad70d6e 0x11c10b827f04de 0x1ad451a86b90ba6) (w 0x138a10bc6ad0d76 0x152171c54f0a9a 0x2adc3244347868e 0x292c15f8a168a9b)) (q (w 0x16642b681950d42 0x153e16a82d9036e 0xafc035813f0a99 0xa4415186a30cca) (w 0x1aa431481eb1496 0x11c4236837106ee 0xb5416c81b70b92 0xf14215454d808e))) (q (q (w 0x21ac5058045015e 0x4cc19480bf003e 0xafc45f80f70d42 0x199414a82a30d46) (w 0x2a522e9c435087e 0xddc0d68473052a 0x89452581eb0c52 0xb640db85c90a9e)) (q (w 0x13920d6c04705aa 0x3a409b819300f2 0xff432480c10a9f 0x15340d686b910f6) (w 0x11c16c82d50ba6 0x172423841ad8d6a 0x1ab40d686ba8a9b 0x294433241ad842e))))) (q (q (q (q (w 0x1924350813f057e 0x4d4525824d048a 0x1aa4314806b03ca 0x11c4236837106ee) (w 0x11c2e482d70322 0x198c1498a5a8ef3 0x292c0de80848cc7 0x1924354825300d6)) (q (w 0x4fc1b583710c52 0x1994238846d0286 0x1de4168821d04de 0x4a2137c0470b92) (w 0x1de652d89e50372 0x4a40dc807503ed 0xb5c0c880f7117e 0x10d421f85d30cca))) (q (q (w 0x9be35a804704de 0x18a41bb814908e5 0x296c12b81e50c92 0x2c22e9c0470b92) (w 0x641f680e3078a 0x3d4083886b0046 0x3043e0882b026e 0x92435082bf0d46)) (q (w 0xff41fa8649049a 0x19923e0c6b910f6 0x174c21a843f0ef2 0x9bc3e0866305ae) (w 0x1aec0d686b5008e 0x10ba0d6c2170d5a 0x3c4406421793aa 0x167408586bc84df)))) (q (q (q (w 0x1de60cf81c68ba7 0x1b423e0c43f13e9 0x121c26f49e58486 0x12c425984e2942f) (w 0x9be079826e8963 0x12ce1fb846308e9 0x1af2271c1a904f9 0x76c1664a358b3a)) (q (w 0x116422a82f094a3 0x73c0ea815c952b 0x7560858432839f 0x2ade13d821904f9) (w 0x1b24006800b1019 0x2b6e22985be95b3 0x9ea576c5070d41 0x845084af38202))) (q (q (w 0x2bb44b486c29423 0x2bde18a831915eb 0x1b0a56cc00715b1 0x2acc1784af98a06) (w 0x1b3428086a095f7 0x2bdc55982f106f6 0x2bb436186c915ea 0x13ac483895495db)) (q (w 0x13f436689f306f6 0x146a57ac6c90d96 0x27cc1bd84eb094a 0x2bf625384d686f7) (w 0xd3c181848715c1 0x2bfc2b78acc95ff 0xc0c1968afd09de 0x2bb457b8af506f6)))))) (q (q (q (q (q (w 0xc0e57b86c915f6 0x25321bdc333159d 0x274214494d878e 0x8c09b4acf885e) (w 0x2bdc2ba8309004a 0xc0c36185030d96 0xefc216430395da 0x1b2456c4aed878e)) (q (w 0x2bd61c3847c95b3 0x7ac57bc25305b1 0x2bf612682d495f7 0x79450a4aff8546) (w 0xd9c1a18960942b 0xa8c16a496186ca 0x2c0e2f585d69603 0x2c1615382a315b1))) (q (q (w 0x2c1e09480910255 0x2240cd83230071 0x6dc0dd85be8337 0x941f580d49613) (w 0x2a842438a6687d7 0xa4c1488ad894cf 0x2c360db851e9617 0x49409381bd00a9)) (q (w 0x9341298ad8961f 0x2c4e409842c9623 0x56258ac38106c1 0xe6a58bc097003e) (w 0x86415b4b198682 0x2c7606787da9637 0x2b0258fc09702b1 0x2b06219842f0782)))) (q (q (q (w 0x32c4204b218626 0x12603680489647 0x7644c8c1411321 0x230e08488c2964b) (w 0x842062c06f0189 0x2c9e13d827d0522 0x295626f8a5509ad 0x2ca632980cb0c8d)) (q (w 0xd92595c811059d 0x137a590c3691642 0x76c4f74b2d8666 0x2cbe0bd849e93df) (w 0xf9a598c05d0391 0x2772599c2110432 0x64c07349dd8b6a 0x41404c8138966b))) (q (q (w 0x3dc228842e966f 0x33406487c49673 0xedc1e0842e9677 0x2406a4b3d9456) (w 0x7fc1e94b3f8006 0x2d061e083b687a7 0x1f6a5a1c17b0e61 0xbf448e4b45817a)) (q (w 0xbc41d68b1285fb 0x11245318b12923b 0x11541b14a6385ce 0x2d2602c81c8968f) (w 0x221a462c0b51189 0x7641664b4b80de 0x2d3e30c8a1a969b 0x2b4628f887715a1))))) (q (q (q (q (w 0x4d25a8c2190425 0x171c3be4b5381e6 0x13c453477d8baa 0x12fc28d404d809a) (w 0x13641a284de809f 0x278e2ed89e2914f 0x1afa5aac3750a21 0x1dee3bd883d907a)) (q (w 0x281a5a1cb430d8d 0x110c2174b578bce 0x3d40994b59865e 0x26f627f89bc96b7) (w 0x1d5a5aec4ed09b1 0xbdc1ae4b5f8bd2 0x9ea5b0c7170e96 0x1c3034b638216))) (q (q (w 0x1a125b2c7430016 0x2d9e36f800b000e 0x28c25b4c105104d 0xb043504a318586) (w 0x924518848516d7 0xa4c1618a4a890b 0x93412482d71616 0x121416b4b6d84a6)) (q (w 0x345b3448596da 0x2dbe15f8b6a96db 0x6c45b14b718492 0x2c425baca4b16e7) (w 0x207c5ba82c316e6 0x92424282d116e2 0x1572242c253049a 0x16fc40fc5bb079a)))) (q (q (q (w 0x2dce086827c96e3 0x1c005800d0fb1 0x41c3ec4b758de6 0xdcc2394b778206) (w 0x1e5e3cb86d496f3 0x1a941608a8d0da9 0xbdc3774b7b890a 0x15bc2b88b7d8dea)) (q (w 0x2dec05f877a96ff 0x207c53d4485890a 0x2a2240fc29f09e2 0x249c2ae4a7b853e) (w 0x2afe55f85b8924f 0xaf409980bf0d41 0x157a5bdc4850576 0xddc38b455f924e))) (q (q (w 0x40c3ed492786e6 0x21ca5c0c6dd020e 0x12125c1c16d09da 0x1922242cb7b146e) (w 0x1e5a51bc665027e 0x21fc29047978f32 0x1ab44d786b48f33 0x26be35c86490d66)) (q (w 0x2d9e5b382bf15b1 0x3456c82bf0dbd 0x1e561fe879496f7 0x2daa5c2c4e90a39) (w 0x2b8a5b5c2bf0af2 0x8744cb4b87887e 0x15e45b588209713 0x2dae07888fc9043))))))) (q (q (q (q (q (q (w 0x4aa5c5c1090d09 0x2e3622c847d069a 0x1a47ec10311f9 0x4ca5c7c24f04aa) (w 0xaf45254b91820e 0xb0c52d4b9396ea 0x954127824b15b2 0x2e56011813894b7)) (q (w 0x2e5e58f80710271 0x55a5cac0cf1729 0xb0c4064b998096 0x10fc4e84b9b90d6) (w 0x24a6494871893a3 0x2e7632185490c7d 0x2a3256ac3fd15a9 0x15e45cd4b9f819e))) (q (q (w 0xf9e08383e69743 0x8425cfcb9f1041 0x121444f827d1312 0x34409a8043008a) (w 0x2e7c5d081070266 0x1aaa410c82111fa 0x9e24c4c6c50586 0x42c58bc135162e)) (q (w 0x2e7e4108485167e 0xd6a5d0c5510b75 0x17542a64ba380ba 0x21c1a680568a9b) (w 0x15143674ba58102 0x10d424584d515ae 0x1b44489843304fa 0x2c7c3698a5b0132)))) (q (q (q (w 0x9fc14b829301aa 0x4d459f8b9f003e 0x20843bd810b0266 0x24be4978a5b890a) (w 0x122c56b85450d6d 0x26448989a5086a 0x35458f86b90d76 0x7c13f8663052e)) (q (w 0x4cc09a8b3f173e 0x208452d82c3125e 0x2c9a331c77b090a 0x24be3bd8b9b0086) (w 0x10cc19989d300e1 0x198c49780090132 0x292c0998135003e 0x296e3bd82910526))) (q (q (w 0x18842a285671559 0x2804578896509aa 0x18860998099041a 0x11413e85411455) (w 0x296c3108b9b0086 0x4d400f877b0522 0xf9c58b45418266 0x28ac2a188f08c43)) (q (w 0x10c022892f04fa 0x4cc09a801f0012 0x1c404c8932925f 0xb640f5892f101a) (w 0xa5c2a082c31616 0x4cc09a801f0c42 0x18aa2a0c6630ef6 0x42c2a0466380ba))))) (q (q (q (q (w 0x3a445780e08a83 0xb52015c0bd0056 0x64c07048af8522 0x28ae0ac827c925f) (w 0x48c093835100a9 0x153621a854c94b7 0x27c2556c0b513e1 0x162420f4b0b87ee)) (q (w 0x11ec4ba85b912f2 0x2e6e12a82d8962f 0x27462ea85c913a1 0x2e7e1c6839305e1) (w 0x10ba5d3c8130b7d 0x14425d4c33901fe 0xb941d04bab8a02 0xbac1cd439f873e))) (q (q (w 0x14140ed850c8743 0x2ebe1508af2975b 0x224a5d8c29705a5 0x147253ec4e914fa) (w 0xa6c2dd4bb3896e 0x21fc23c4bb58ab2 0x27b62f589ec976f 0x16ea5dcc789176d)) (q (w 0x144c2dc4bbb89d2 0x2efe1ca82f0977b 0x13325e0c1010859 0x13362cb8199063e) (w 0x1d722cbc33306c9 0x212e42587390bc6 0x1f4e4c587d30de1 0x39243dc87b0d59)))) (q (q (q (w 0xfe4355498b890a 0x19242b685790d72 0xafc1608bc38d42 0x2f1e0828328978b) (w 0x2f261fa83f90ca9 0x2f2432f83f70e6d 0x1c7c1fe86529797 0x2f3e12382d8979b)) (q (w 0xe72411c4351045 0x16aa5e8c2e705d6 0x2f343954bd389c2 0xfdc3874bcb9796) (w 0xcc42154bd58ca2 0xfdc39a43318886 0x64c5254bd78cba 0xb5416c81b70446))) (q (q (w 0x1a8405f898b01d2 0x97c24283ef0f2e 0xafe5e282bf0582 0x1f324c5c31d006d) (w 0xb525e2c2e51356 0xbdc4f84bd984ae 0x1b1415d86ee97b7 0x2f7e21a842c97bb)) (q (w 0x2f860f681e715b1 0x2f8e36683710d85 0x2b625f2c5e71755 0x1ec25f3c1e503d6) (w 0x256c23f4be9888e 0x21fc5cf81f697d7 0xa140a282cc97db 0x2fc6201894c97df)))))) (q (q (q (q (q (w 0x1a2436484670d8a 0x2dc05e880c97e7 0x241e248890697eb 0x1222484c4911211) (w 0xf344ee44898922 0xfe01f834693bb 0x2c421a3c0d11675 0x2f245e64b118492)) (q (w 0x2f2605f8bf49677 0x1a6a519c5531465 0x34349469b8bbe 0x2f361c0804e8d27) (w 0x29c2571c5d915c5 0x2dec5b34bf5817a 0x6b634481ac96cf 0x207a4dfc5e7137d))) (q (q (w 0x13fc5aa481f82d6 0x2dee2f08bac96ab 0x22124fdc46313f5 0xf1c4b048858bb2) (w 0x27be15d89ee92c3 0x1f02531c2ef14c5 0x5945c147c1828a 0xae0b3802a9707)) (q (w 0x29aa5d6c5d90bad 0x177c2d64a6b8bce 0x21e62f1887897ef 0xb8a258c48d0961) (w 0xaf40e342e3891e 0x2fee23383d497f3 0x2ea5fec5e308e9 0xaf43c540bb881a)))) (q (q (q (w 0x1a76231869c97ff 0x2d5a4dfc465137d 0x1d944b04b5788ca 0x27be2f489ee92c3) (w 0x2eb2015c0050055 0x11945354bad8b36 0x21e60a5887894d7 0x2e8a5ffc5e917fd)) (q (w 0x2e8e23182f706e6 0x2db2553c537154d 0xa3c5fb4b6d8dbe 0x279a601c6e91803) (w 0x3c452d49e789fa 0x2a600482a30152 0x1b2a40bc81705a9 0xccc5904a5b8ad2))) (q (q (w 0x11fc4b0847c980b 0x147c0df8a4a980f 0xb5c3f682471813 0xdac5b782c105b2) (w 0x92c2c286b89817 0x190a606c5c9046a 0x19b2607c71d06e6 0x2b8a608c62506e6)) (q (w 0x15fc37c4c138512 0x2dbc15f85c90ae6 0xdac28f84e90dfa 0x1bec2558c0b0572) (w 0x14822bfc2b91816 0x15b42bf4c0b86d6 0x54a2bfcb6f1816 0x12ac24e4c0b8c2a))))) (q (q (q (q (w 0x305e12f8796982b 0x306612382451495 0xb642428a3708e9 0x15fc15f85d50b92) (w 0x15fe35682c1182e 0xb6416b82a71831 0x124c24a851c9837 0x2fee17b8bfa983b)) (q (w 0x307e38e82f70ea1 0x30244ab839114a5 0x121441082470496 0x172416c82d70fda) (w 0x302660b8b6f0582 0x30860b385770305 0xb0460d8c090afd 0x2d422bfcc1716de))) (q (q (w 0x1400f82330ae6 0x30262b68b6e96a3 0x27c260dc0f10651 0x17544e24c238166) (w 0x309609f866a938b 0x55a613c57716dd 0x17243d14c298192 0xe7423c47a3857e)) (q (w 0x30ae17382eb0782 0x1ad2616c0bf0265 0x302435c857f0f46 0x6b460b47a38582) (w 0x15fe16085a10afe 0x10d456b856f0d6d 0x9fc4ab8a5312ea 0xb6416b84851042)))) (q (q (q (w 0x17243d186b30afe 0xb0460486b9182e 0xb5c1548c188aff 0x2dbc2bf86bb05b2) (w 0x6aa2bfc2c1182e 0x1e8e26c84d70096 0x15fe60b8a0d0afd 0x2a8402581b10355)) (q (w 0xb442dd4821907e 0x294e60c82d4941b 0x2b5e0f581e515ca 0x1a945b782bf1819) (w 0x22ea572c2c10572 0x15242d686b1086a 0x15cc2b686b70d72 0x10ec16a86bb04fe))) (w 0x7b42e785c91576 0x2dbc2bf81e71832 0x10ee16082b90d4a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(21,828755250638954631),(28,62871522110316104501043340),(29,18278913415761076199168018648052318274),(31,111611974123661),(35,6308741166),(36,13893157003),(38,16616688715103144019930474951534026758),(39,1121528814205796553),(84,7121258458552978268304),(93,9187568545176607203530),(98,13893034119),(99,4464621029226963197977),(141,121508115734677),(169,23757471843),(170,126456052375686),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,23757373539),(187,4464607518428148195369),(192,100066833784966),(193,126455112851590),(194,1135043461982863572),(196,103366643654795),(199,8560329705973257412745),(205,8597119583838369095820),(213,102266125508746),(214,1135039062526664750),(231,122105197422654854925770786),(234,14094516411),(239,123616834470152191827386402),(240,15101198493),(253,16616688732438838669006218255830958086),(256,11289920815357093109778),(263,837769598330101906),(264,1089971177462849682),(265,1089973376486105234),(267,61056436064227560790884384),(280,265742617940377622),(311,819741454247182390),(313,16309092398),(351,5973205051),(369,2535600817311215543840439949131810),(382,1085481323139809415),(383,63475173277808086433841299),(385,119309226336310),(386,12885680192),(404,12282183827),(408,1013425378637856907),(414,4058707085713667104838),(419,100615448510550),(426,1089992070465749194),(433,1026944424327389391),(438,1135043461982617789),(439,1139516821147631786),(445,1089992070667092175),(446,1026937277300465809),(463,1080987069898670224),(464,8265100726655300206736),(467,1094492920508293259),(489,309521584070567438007828676663),(491,76473708765682324488224968),(494,119310971953353),(497,1695883),(499,12617998475),(501,896316391606640786),(512,1026940026482163865),(516,139103523578010),(520,7379494858986439647366),(524,1139543211977146575),(525,9335169526510806311126),(531,76473745654662473696542925),(539,1121528813669064921),(541,132506251157563),(549,125359158263965),(551,132504104665233),(559,1139536064882999453),(565,86321730314382),(567,15101264085),(577,136355885244595),(578,12416393279),(580,1859799),(581,136355885326525),(599,9335169527061703000269),(600,2535600816102142132265419658395682),(601,4722803379867624931353),(602,139104395927753),(611,1117024664621465768),(612,1080992019110232232),(613,1117020816129196200),(614,131957033476281),(625,102816283836555),(626,1080970025790406800),(627,307042076661085965716877230124),(633,1121521666105114777),(637,1135039063399170220),(646,38690090848701209583083568),(661,4612235524110098907218),(663,127007955288150),(664,4501523521823851372599),(669,562985691509096496),(671,4612235519711716819006),(672,12550848575),(678,995348849868922912),(679,72543519039613488040452246),(686,1117027414004367540),(687,9150688575525389566132),(688,9187568545176607203542),(689,9335147008512400974026),(690,113809252540462),(703,11811676219),(715,13960339598),(724,136902151209143),(745,819740352722198582),(758,14351864145614343323654),(759,8486466158039661658246),(760,14942159955973048975366),(761,14315123789751604543522),(762,15089887040847405711394),(763,3187043),(764,3285347),(765,120960171851915),(767,1035908187906162790),(768,14315123807345938333762),(769,14942313105852063088706),(770,33249260347934903160397866),(771,1089951383434608754),(772,65289816507438526236926088),(773,1139547611097333961),(774,1080944184179867760),(775,702641815480746012),(776,1116972981198831736),(779,136904298856649),(780,9187505493132019638479),(781,508960089509019662),(782,1103515515207966922),(783,15838961803),(784,103366643630231),(787,16175087821),(803,684627416971264024),(817,6715263404610951700495),(831,9335151509363786260680),(833,544999333096251417),(834,837749804301860922),(835,1135039063399211201),(836,1835103),(838,1117027414004408500),(839,1022377595532795942),(840,125903880405126),(841,1026919683100868776),(843,7896026202252887867535),(845,562985691509030944),(846,436896998114123801),(847,1135006073687965820),(855,133056008208589),(943,105562780868657),(944,1085492869623152855),(945,126457662546031),(946,125359158403281),(947,113813011112078),(948,16108011631),(949,38688024583651682209234961),(950,4058747620858488348719),(951,9150621011627119288416),(952,9150621011629736509529),(953,9150666047626010296409),(954,113813211979918),(955,4169392038360845123601),(956,6309281903255759478798),(957,12886392895),(958,4464539943539661078553),(959,4722915984153504366654),(960,544971292731129894),(961,14765670607),(962,13892763783),(963,1026940026280878283),(964,1139547611097432277),(965,38689795484596856347287584),(966,10537296014),(967,8855139778499468304443),(968,120960574505107),(969,10268819591),(970,4464621025928226742289),(971,12886425663),(972,8892375604000980631728),(973,38690090776634818042658848),(974,1094477525801844870),(975,626472622171585122908373622984),(976,34156212980577554080808998),(977,129757540204716),(978,139104596893867),(979,4612113896130075885600),(980,995401079087431744),(981,139104396050640),(982,1085497268139466959),(983,9335043399328464060556),(984,125359426863258),(985,851266649557827642),(986,9334921798839721664636),(987,9187491964736656015496),(988,123709018415257),(989,132506252411087),(990,14429659278),(991,14429667481),(992,4612122919274195460125),(993,84672663699510),(994,963850593868234838),(995,1013428123927216264),(996,4722659249834732945440),(997,132504104665257),(998,132506252411081),(999,837755852756664378),(1000,8264992611671437213754),(1001,138553499058305),(1002,86322065752122),(1003,1134987379708313724),(1004,864771402066083904),(1005,1008886590141939808),(1006,9298010295745849467036),(1007,9298028310144627409052),(1008,1026944424931369167),(1009,1139536065151566031),(1010,1040449725382910154),(1011,15167873163),(1012,1139536065151492249),(1013,1139536065151606984),(1014,12953493680),(1015,139102986444973),(1016,8264798949191549976654),(1017,33249260347934903160397838),(1018,4243030392569445408790),(1019,833200019615301654),(1020,131954348826768),(1021,139104395993289),(1022,9150454358654328406168),(1023,7822338331537795268742),(1024,14094393483),(1025,134703127953589),(1026,1720459),(1027,16980418780),(1028,1139534415347220690),(1029,626472622208433566263493066932),(1030,819735405792378934),(1031,869295343665315976),(1032,9150548936445525671993),(1033,139103523545288),(1034,9150593984536427307062),(1035,1139540461050364085),(1036,13892796555),(1037,13893066891),(1038,8301854572422441320502),(1039,1139547061408456877),(1040,1094504467326779569),(1041,8154037410059187544124),(1042,963869287847886934),(1043,10336018579),(1044,16980418748),(1045,12550611091),(1046,103366643761291),(1047,869297544769192109),(1048,1139516821147631770),(1049,139101174456504),(1050,12550586510),(1051,118211057508499),(1052,864771402401169472),(1053,968379483135492160),(1054,105565330604095),(1055,133606502359210),(1056,1228947),(1057,1116977929001156728),(1058,4722803382616874156064),(1059,136352327803005),(1060,136352327802993),(1061,138555109933185),(1062,136355549806721),(1063,136354475802753),(1064,1117015865105063990),(1065,132504104698029),(1066,139104395731117),(1067,121508719665298),(1068,68917073707744516361486534),(1069,8154433764214355206280),(1070,1013416031312617608),(1071,954867036932235413),(1072,1134992872366907451),(1073,8929061886975671803965),(1074,106115422855322),(1075,927847083804196911),(1076,113262583472192),(1077,80273610948654),(1078,1035945575864721494),(1079,927821796849270862),(1080,1117019166458519654),(1081,74962293209726508034556072),(1082,1117018616703426774),(1083,132505715417264),(1084,4464548950739855573017),(1085,1117015867252219950),(1086,13557538989),(1087,1085492869623087313),(1088,133605428011155),(1089,3210012722792375828505),(1090,563016481593032760),(1091,1040445877024571527),(1092,4611978786491785805853),(1093,1116994424628682904),(1094,36876480528639309231087642),(1095,117661636952203),(1096,16242229475),(1097,139104597450972),(1098,10537320595),(1099,9298010295746184970396),(1100,1026942225639629000),(1101,7651246166),(1102,1135032464853033114),(1103,102816753819802),(1104,1532046),(1105,13893157006),(1106,4243030392569378160662),(1107,15168282794),(1108,1049409090042626104),(1109,522480785271021618),(1110,72846488503903778604712080),(1111,106115422945461),(1112,977373487780929670),(1113,8053899350),(1114,16711041110),(1115,8053997654),(1116,7651115062),(1117,1085492869623152852),(1118,4169401061505165950993),(1119,1286286),(1120,3173105723295177842710),(1121,123155705282656),(1122,4464503913093844484121),(1123,8486466158035635101830),(1124,41210408780411559450621062945066942496),(1125,9298167940976341516444),(1126,6973445756352803045408),(1127,6530723898583773806624),(1128,1116976274834137143),(1129,623980117333645621126086623388),(1130,5111763965556690314089785361506460),(1131,1163403),(1132,16710811702),(1133,1139534965371388093),(1134,1139531664621740211),(1135,8744333220418295660604),(1136,14765670587),(1137,1400971),(1138,4722911482202137485337),(1139,38690238463189493702164509),(1140,1085492868750647503),(1141,3505174140419945267229),(1142,38690090632502035633012768),(1143,33249260347934903093248014),(1144,15167774859),(1145,316950433490470860304020889629),(1146,680077632351952934),(1147,14161232019),(1148,1089988771796639898),(1149,139104396001450),(1150,14429937811),(1151,3800308533151081578543),(1152,38689795687284129957158959),(1153,1103448986633388082),(1154,4243030392569445408806),(1155,2040035),(1156,1859767),(1157,1139536064144818376),(1158,1187979),(1159,14765482123),(1160,125359426871496),(1161,120960373448851),(1162,139104060407989),(1163,139104530112714),(1164,8486466158589753508040),(1165,1103514963975757970),(1166,9335147001364501561498),(1167,1085497268072218825),(1168,806178421918326822),(1169,6973445756352802979872),(1170,12550815914),(1171,1080977166776803345),(1172,9298248997517256466510),(1173,125359426830543),(1174,1085491220020134095),(1175,6789199049178161004692),(1176,10066968622),(1177,14094557338),(1178,13892788359),(1179,837754752104185914),(1180,8006823787225169404044),(1181,1139544860908855483),(1182,1802379),(1183,1080943079768596527),(1184,4464621029226829250616),(1185,10335953035),(1186,9150449786876590481433),(1187,1026937277166215368),(1188,15101264077),(1189,133605092835482),(1190,1026944424931434696),(1191,15101214925),(1192,7084252354570109820987),(1193,1049453076279804105),(1194,74962293209726508034818248),(1195,1117016417008984216),(1196,1103507267595632840),(1197,1026944424662982860),(1198,7084401006900703273116),(1199,1121521666642092236),(1200,1026942225639661710),(1201,68917073721256414553882774),(1202,14094540954),(1203,1135039062661112010),(1204,13960339654),(1205,4340792216068984735397028978540558),(1206,125908444364895),(1207,7896134285344537362527),(1208,1094477526070542490),(1209,12953518253),(1210,15101296841),(1211,16980385993),(1212,139104060383445),(1213,120960843423946),(1214,963883579619401744),(1215,117661569376302),(1216,1080981572138434655),(1217,1139547611231781084),(1218,954875282531164297),(1219,7896156823134823178374),(1220,117659958689855),(1221,941344690761965702),(1222,123709555384477),(1223,16980222106),(1224,4722659249284238778385),(1225,553978492321464352),(1226,4538335941879778246681),(1227,139104597319868),(1228,123709823754385),(1229,4612235518061576962110),(1230,4464404833902378024992),(1231,12617998514),(1232,4501514521222471753790),(1233,1022428728394137754),(1234,124808664146098),(1235,1085497268139204777),(1236,103366643826845),(1237,1026944424662892697),(1238,134702725243050),(1239,74962256289213459215089710),(1240,114363102093451),(1241,4722915973706533027887),(1242,4722911475605067800601),(1243,8855473053671812218942),(1244,139103389196490),(1245,114363102445713),(1246,508966138500882511),(1247,508960090381475872),(1248,15839543503),(1249,84672462856331),(1250,680091928083611711),(1251,33249039131134402605752334),(1252,38689795687284131098124336),(1253,13892821137),(1254,1094477526070411403),(1255,38689205319405182030258208),(1256,37783396411906800039993369),(1257,106115221495953),(1258,8154037394664548139040),(1259,126455716831366),(1260,139101174431901),(1261,38690238350587407785787421),(1262,134706416558269),(1263,1139543211641577683),(1264,106115422945437),(1265,4612194985664729038907),(1266,9150404751430072582169),(1267,544997684231815238),(1268,1466515),(1269,113809789468811),(1270,3578961118364319547417),(1271,4169256924873861890073),(1272,436897548205604886),(1273,132506319446221),(1274,3579091739248066830368),(1275,114363101986955),(1276,4722875449008146145360),(1277,436896997308817433),(1278,9187564044325960188108),(1279,114363102478471),(1280,133604220297363),(1281,9335119975917305544858),(1282,4722911482202070376473),(1283,38689795628729638756933664),(1284,10402349102),(1285,120956816359563),(1286,9335151509361437122737),(1287,128106058088617),(1288,100067437764751),(1289,1085491219147604103),(1290,106114483200145),(1291,133606166577322),(1292,1089975025887764626),(1293,1139547610225058000),(1294,8117522241875204046988),(1295,1035945575999725773),(1296,69521647356566367232450760),(1297,136902151110809),(1298,123708816728209),(1299,544999334170386520),(1300,4612235518061375397950),(1301,6899847980176219652230),(1302,4169428084752130891850),(1303,8892375604000980631757),(1304,12482764855),(1305,139104530301141),(1306,837769594638655542),(1307,702645111263445025),(1308,132504104689837),(1309,1139544861982859477),(1310,1139544312227045589),(1311,596758433233332586776451547168),(1312,124258774278283),(1313,15101239504),(1314,123709354033359),(1315,869297544366366874),(1316,106115422896285),(1317,98967590600750),(1318,1139547610761887961),(1319,1139540462862344379),(1320,38689795484596856615723040),(1321,869298094457847854),(1322,124258371453066),(1323,12282175630),(1324,12952510513),(1325,136901412306998),(1326,12952477745),(1327,8744333213820420685904),(1328,100615448510510),(1329,139102516641946),(1330,1139544311153000629),(1331,9298253519815964197066),(1332,1135039062660997324),(1333,549501283456376894),(1334,1139544312226742453),(1335,1026931779137937562),(1336,10067517575),(1337,9335174027361922941128),(1338,4612231017211802476632),(1339,16980394189),(1340,4722884457306241089595),(1341,76473487157030168680571050),(1342,139104395952309),(1343,9335169527061367455956),(1344,106115490046105),(1345,8117544759873340907660),(1346,8855450571411897393296),(1347,3579091739248066830365),(1348,8929070911221921120426),(1349,1139540462862213293),(1350,1532054),(1351,9335169527061367455961),(1352,1085495067505434827),(1353,132504104698001),(1354,1026944424931295389),(1355,72846340947973834312122568),(1356,16980386008),(1357,132506990485703),(1358,132506990485680),(1359,1085495067505336465),(1360,133606502359242),(1361,14765670557),(1362,9335047908427663057074),(1363,136355885252787),(1364,1139516821147566234),(1365,8929066404872709161106),(1366,3579064714900315496473),(1367,47152276366032042979606545),(1368,139102986281117),(1369,14564368591),(1370,680077632351952946),(1371,102816485294234),(1372,864788446711185552),(1373,123709353361454),(1374,9335137996365880893652),(1375,139104597278893),(1376,1026935627563204762),(1377,12550643854),(1378,1139544862318100653),(1379,626472924476876542457211945160),(1380,76473745663681218561597640),(1381,13892796561),(1382,9298249016216001364175),(1383,14765605011),(1384,8892357583554284748976),(1385,8486479672687237652682),(1386,37783396492990287110930457),(1387,9334921796642309021742),(1388,819754099772031030),(1389,1139540463198052540),(1390,139104597016749),(1391,16443416783),(1392,1089992070465708237),(1393,563016481593065532),(1394,101711805407291),(1395,114363102503110),(1396,1139543212178481356),(1397,851282596369686674),(1398,14564368538),(1399,1085497268072095913),(1400,1094477525197996179),(1401,103366643761309),(1402,123709823770769),(1403,106114684625049),(1404,927841586246377526),(1405,106114214731921),(1406,106115490029721),(1407,106115020071065),(1408,106115221594269),(1409,4501501003276764061758),(1410,7121294492848293650486),(1411,990895282651816076),(1412,139102986313901),(1413,436896997308571670),(1414,1085497266528559277),(1415,66498447057536491931697290),(1416,869296444452053046),(1417,1139536064144801946),(1418,1085481323207401670),(1419,9335115474518916382872),(1420,8265082710607321956496),(1421,9298023808193931870364),(1422,8265109701964690702432),(1423,98416425255046),(1424,1026934528051200142),(1425,1761427),(1426,4722659249284171669521),(1427,73147133372170714242826386),(1428,5608490317826732245016),(1429,41210408780411559450621062945066844192),(1430,15168299178),(1431,4058752127206894788655),(1432,33248374904215516744040465),(1433,73146911988722181250105483),(1434,65288783458239153595138196),(1435,14161174670),(1436,16980197533),(1437,1008923974476701785),(1438,73147908202978552159813771),(1439,963870386017198219),(1440,1089992620221554834),(1441,8486511180284925698087),(1442,8264830478787793731680),(1443,8412728729037776216221),(1444,5276264235128024588326),(1445,127007553347719),(1446,38688024583653881232490513),(1447,9335174022963675209935),(1448,57128607994349596349423751),(1449,10537255051),(1450,4722875446807444717585),(1451,508960090113040416),(1452,15101173914),(1453,12550643862),(1454,132506319167658),(1455,1135039056150757441),(1456,4868347819558284452947349239054350),(1457,12617998506),(1458,8929034874177625145458),(1459,6863008549519725232191),(1460,1253523),(1461,14429692051),(1462,837768498281513018),(1463,12214329403),(1464,9335169527061367193780),(1465,102816283967635),(1466,864790096045736000),(1467,864793943195304000),(1468,38689205319407381053177873),(1469,4464621031976145002543),(1470,8486466149785069477952),(1471,1094480267869478976),(1472,1008891537675518010),(1473,1117025214175510701),(1474,139104396050608),(1475,38690238458685344318980125),(1476,1139544861244334261),(1477,837754752641056826),(1478,1013422628717961364),(1479,9187505475537685807239),(1480,12550586507),(1481,864790096045735999),(1482,118210855911559),(1483,7600864787373694730374),(1484,111611907031174),(1485,136902151110825),(1486,9298248963432396005392),(1487,1026944424327389329),(1488,1139547611231781052),(1489,33249260505578484384784401),(1490,53199082445646305766228104),(1491,1139540463399272636),(1492,14765236363),(1493,4722875446807511826479),(1494,4612231017211601076286),(1495,139100771664029),(1496,1139516821147680944),(1497,1121528814205984944),(1498,1139547610761617589),(1499,8892357587952868196564),(1500,76473745654666872280023256),(1501,139104597450940),(1502,9335151512112900833489),(1503,8892357580805304320145),(1504,120960373448861),(1505,83568856842286),(1506,1085492869622997145),(1507,1499283),(1508,84122774093878),(1509,1117015867252736089),(1510,1121528814205788361),(1511,106115154444457),(1512,1080981022584717456),(1513,8744333220418295857212),(1514,7896134288640320413774),(1515,8929233021562488823895),(1516,136902151209113),(1517,3800466176732373311510),(1518,963875885588070463),(1519,14094123101),(1520,8892199938323725557814),(1521,8855364996965891448886),(1522,4169432588351288246319),(1523,7121262966551994310710),(1524,125359426347162),(1525,1026944424528707788),(1526,68917073707745064103805096),(1527,38689205188786497842970653),(1528,1026944424931434711),(1529,8154438261760695328822),(1530,10268844167),(1531,4612235521359776063548),(1532,4058576456583313965070),(1533,463919145969926223),(1534,4464548966684519170080),(1535,508942495779250208),(1536,4612235521359776063517),(1537,623977999351971760929585446941),(1538,125358218363022),(1539,1026944424058937486),(1541,27381350499),(1543,9298086833846011830353),(1544,7600761199081552486428),(1545,4612231017210392829981),(1546,1049399193229869094),(1548,869296445190406190),(1549,12282208403),(1550,16175112368),(1551,9298194954321929101383),(1552,100617462014086),(1553,680096875953184838),(1554,7084252339176946802713),(1555,15502663739),(1556,824252750187544710),(1557,72543851184605551442641040),(1558,12282183833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566906,get4 s2566906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab40a182bf0a99 0x292c58086650876 0x2dbc0f38c1903da 0x1a942bf81f10c52) (w 0x292a2a6c2c10572 0x15fc0f381ed14fa 0x153416082b90d4a 0x15344ed86ba8a9b)) (q (w 0x50c15f85d50b92 0x2c04332843b0d5a 0x79c60c81ed1496 0x1a940f8862916de) (w 0x10ee160857f0572 0x92c35c84ad15c9 0x121412589ae8a9b 0xae43528b6f046a))) (q (q (w 0x2aba572cc270582 0x2b5c3148ae513b2 0xafc2ea86ad035a 0xae4352857f16de) (w 0xafe160843b0d6a 0x9cc405840506a9 0x11f44ba847b0f0e 0x9ce3588445054a)) (q (w 0x15945a8803d00e1 0x22fc42e8329143a 0x64c0c5844701ee 0x6dc52582b503d6) (w 0x18a621a8ae28acb 0x2fb42b9847d0d6e 0x15b435c856502ce 0x9fc0db82730d76)))) (q (q (q (w 0x2aec2a686b105aa 0x172421d86b5057e 0x1a9412f857f16de 0xb0461386b30572) (w 0x18dc1ba871084e7 0xafe15282d48573 0xb0626c88a709f5 0x10ee3a684ad0eb1)) (q (w 0x8ca27dc2b10b79 0x34308409b8136 0x15363a380070016 0x27c22b2c003118d) (w 0x1524396457f85e6 0x2cc09c48c78e52 0x2b5e12282d4955f 0x265a572c4510b79))) (q (q (w 0x204c2de4b6f8442 0x303604a82789813 0x305e2748445149d 0x2b1260cc4e9149d) (w 0x16fa613c4f70abe 0x15243a44c2f888a 0x2d92618c7470e86 0x3430887d70a92)) (q (w 0x30ce61880070016 0x1c005800d02b5 0x80c3494c358922 0x1d5c2a487528407) (w 0x30e62a486d0986f 0x166423c831b0991 0x132418d89529877 0x28c052804c92a7))))) (q (q (q (q (w 0x10ba026c1150226 0x82c13b40a38202 0xa5407c8274814b 0x4565e584708227) (w 0xa4c0d280a5103d 0x207e04a827c814b 0x2d525b9c20916e5 0xfe44424b5583ba)) (q (w 0x30fe1fc8a26987b 0x216a620c3331231 0x310e16c847b0326 0x1932622c29b04f1) (w 0x1942623c2730a82 0x3126329846712d2 0x3122625c47f0d11 0x11041788c4b062a))) (q (q (w 0x312634484430cae 0xbc462482f912d1 0x1a2432b84410886 0xbe634486570fc2) (w 0x258c06788051651 0x4ca4b1c6530cae 0xc4c4b1842307d2 0x195c221844105e2)) (q (w 0x194423386530d12 0x110c4ad8c4b05f2 0x119c32986890cae 0x2ca217cc2f90ca2) (w 0x191a1f4c3d1019e 0x19224b1c0c9019a 0x343234b298a02 0x195c00386570016)))) (q (q (q (w 0x3400381569893 0x2c003886e989b 0x1b0a627c713001a 0x9aa628c71502f6) (w 0x9cc3514c5384e6 0x55c47d4c55808e 0x315e15282a9186a 0x11dc1cd89350839)) (q (w 0x201c2cc851b03e2 0xbbc2498495183a 0x1c174849705da 0xb5415482a50ad6) (w 0x11dc024839a98b3 0xc342cc851b03e2 0x124c24a8c1d100e 0x2c174849705da))) (q (q (w 0xa942b5856918ae 0xc3662c82d50552 0x146c23b8b690839 0x124c24a88070b32) (w 0x34174849705de 0xa94154856b061a 0x1e1c1aa430d85aa 0x9cc16186bc883b)) (q (w 0x22362cf888c98af 0x2e1262cc38f05e1 0xc342608c5b83da 0x13a4506851c861b) (w 0xc36186858f0b16 0x1c622c7c2970b75 0x178c2eb4a0d80ba 0x3400387da98bb)))))) (q (q (q (q (q (w 0x50c0074c5f8016 0x4fc3114c618c1e 0x9cc4824c638286 0x3196005800e920b) (w 0xd6262fc72f18bd 0x1c2ff4c6780ba 0x31a639d800b001a 0x175a5b2c00d16c9)) (q (w 0xe242904c6b8d12 0x278e13989e298db 0x9da637c27304d1 0x67c0e249219242) (w 0x31ce0bd88c498e3 0x127263ac01f0265 0x213a63bc61502a6 0x175a63cc7d30ab2))) (q (q (w 0x23a43d54c7b8a0a 0x12945734c7d830a 0x13a448f82f113e6 0x6160c288e918fa) (w 0x27ce3968ae50cdd 0x1ee18e807b006d 0x1d7e49f875f0ded 0x2b9e2f485e50ea9)) (q (w 0x1c8c33784591355 0x14043f94c7f880e 0x320e1e4841e9903 0xd6a642c1e505ad) (w 0x1602643c2f70a06 0x3cc3e24c89918e 0x18840994c8b826a 0x273a646c0f50c43)))) (q (q (q (w 0x5ac16043fb87f6 0x323e1028278939f 0x8de11e82370be9 0x1f122fac0f51595) (w 0x3c44134c9181f2 0x221e03488869927 0x2b3a19fc33f09cd 0x3cc4a144e78666)) (q (w 0x325e19989fe992b 0x14b264cc2951919 0x13542194c9b918e 0x1a6a64ec3b50a8a) (w 0xccc5094c9f839a 0x1cac408899c9943 0x177c13982ca9947 0xe5c28f4ca5850e))) (q (q (w 0x32a613985d6994f 0xcb426d4cab8b3a 0xcbc26d4cad89d6 0x9cc6354caf89d6) (w 0x32c61c3847e98d7 0x32ce23d8455173d 0x28944d58cb588fe 0x32e62ef82ca996f)) (q (w 0x11aa65dc5671021 0x8ec652446b816e 0x32f61538824994b 0xb6415382531049) (w 0x287a65fcaff05ae 0xa8c65e4cc186f2 0x330e2b78724997b 0x26aa662c3130a41))))) (q (q (q (q (w 0x16745144cc786f2 0x332625d8b849453 0x226a665c9ab08f5 0x13bc6654ccd895a) (w 0x38400e88b0999f 0x7610e822301ca 0x334641285551775 0x147a669ca9d1025)) (q (w 0x1c8c6674cd589d2 0x335e5c28726999f 0x2fba66cc34b1355 0x167c6544bef8bd6) (w 0x22ec206847a99b7 0x337e2cf8c6a99bb 0x2e7a446c2731119 0x338623d847d081e))) (q (q (w 0x4d4216801f130d 0x1bba4c3c0ed0266 0x167c3bf4ce39192 0x339e11a82d499cb) (w 0x2e12674c2210b79 0x167c3944ceb8332 0x33be2b4872499db 0x1662678c2a91049)) (q (w 0x16d44128255098a 0x1fac20982a50552 0x76c34d45b58e46 0x1aac28288b28d37) (w 0x23c45904cf38afa 0xccc52a8b218212 0x1cb41438cb899eb 0x1f1265cc6db04e6)))) (q (q (q (w 0x1ac1b2833708d6 0x194c31a8389110e 0x5140a5814d0cde 0x1c9c392870f1972) (w 0x1aac28085050a0e 0x20442eb8cb98e3e 0x1bbc2ef859d04e6 0x33de344872d0db6)) (q (w 0x33cc1398a290e59 0x1bbc36d868919ee 0x231c411847c9453 0x1cb437785df0e56) (w 0x15bc2b48729070a 0x141c39387250e1e 0x208e35585010a0a 0xe5c5218ad108fd))) (q (q (w 0x76c0ec87270c6a 0x14ec568c723039a 0x1cb43778a290d56 0xbc2679c8110db6) (w 0x21de28f8877069e 0x21fa67bc2730389 0x11fc3918cf98882 0x273c3044cfb88f6)) (q (w 0x1104178831d120e 0x33dc0cf8cfb088e 0x105c4a4847f08f6 0x14ec11a82390ca6) (w 0x2b44396872302f6 0x14ee2be86c51166 0xd444e7c19b0a45 0x11f44af8417069e))))))) (q (q (q (q (q (q (w 0x1c9c31a839708fe 0x1c8c0e681db03b2 0x208c29d8cf286a3 0x1aac37782871452) (w 0x8aa29dc6db0e5a 0x2414394482384e6 0x2b460e089049453 0x31b2133c27304cd)) (q (w 0x75c31a4cf383e2 0x33de221895e83af 0x330a67dc2891119 0x75c0fd4cfd8a0a) (w 0x4143e2801100ce 0x1c0409981370082 0x194a008c68b0e42 0x8bc3e2823f017a))) (q (q (w 0x4d405980950212 0x33f42eb41d7826e 0x1b6c2ce86ab04e6 0x1cb438f85dd0d12) (w 0x2dc341865299ff 0x4d400f806d0f8a 0x8d44824d018266 0x9fc0e182d51a07)) (q (w 0x3404076888d04da 0x167413985070e1e 0x231c39481ff0e3e 0x33fc2eb872d0e56) (w 0x167435586c504e6 0x1774344853b0db6 0xb520e1c72d0e3e 0x31ec3924cff849e)))) (q (q (q (w 0x1c7c2ee82730ad2 0x1b6c0e1859d0d12 0x1c9a0e1c72d0d56 0x194c11e8bc505c6) (w 0x1c8c38088c1045e 0x16b418782730d16 0x5ec2ec859d0b5e 0x110417885251136)) (q (w 0x2cc3d884350886 0x1cac39180ed0266 0x72452e822e847b 0x4d409980590166) (w 0x1b6c13988f485c7 0x1aac362872502f6 0x14ec0e682d9046a 0x1cb42ce8c6f0022))) (q (q (w 0x4635586c50db6 0x7ec0008c0b02ed 0x9cc0eb400183fa 0x68c0d080111692) (w 0x15bc392817b18a6 0x1cac67e859d04e6 0x1aac39681c3047a 0x8aa008c6db0d8a)) (q (w 0x1c940bd81c504c2 0x1aac67e82730ade 0xb5c0e686c519ce 0x14ec36d801104fe) (w 0x5de4af87cc8023 0x257a0fec95f08fd 0x8f623e847f08b2 0x32a2008c5670021))))) (q (q (q (q (w 0x12642bd430f8a0a 0xe14314847c8b5f 0x140428387270e1e 0x9cc2eb872d0e52) (w 0x230639685d90b3a 0x31bc2e880ed05c5 0x1cb42ce82731182 0x19ba171c72903fe)) (q (w 0x3b439180ef17d2 0x184c0b888aa81df 0x99c0d180ef0be2 0x184e0ff868b0e02) (w 0x2304394859d111a 0x1b142d782e302f2 0xb8e39588c70e5a 0x2ad42d7c0f70265))) (q (q (w 0x9fc1448ce70cde 0x7fc396827305c6 0x1a1a171c6c50e52 0x257c23d847f19f2) (w 0x67c39184d9114e 0x2244396859d04ce 0x1b1439481ff0932 0x1b6c355801105c6)) (q (w 0xb8c677853b0386 0x1b6c29d81c30022 0x5ec67744998d56 0x9fc16a8235120a) (w 0x4439482e30932 0x1b1436d853b0386 0x17ac65440118d56 0x263c48e41c38a0a)))) (q (q (q (w 0x19bc27480f7153a 0x7340ed81450e4e 0x17ac39182c90596 0x70c171c59f0e52) (w 0x1c7c34482731022 0x17ac63544998dde 0x229e282853b8e3e 0x22ae2cf85670e51)) (q (w 0x1aac36d8499114e 0x28a224cc6ef0022 0x230636286db0ade 0x175c13981c10591) (w 0x1aac36d82731182 0x1c9438f85eb0d12 0x1bbc408849905c6 0x9cc35580110e3e))) (q (q (w 0x155c47441c18db6 0x126467781c085c7 0x1bbc0e18cc28383 0x1b6c35586890e3e) (w 0x117c25c8c7c8933 0x13a42df85bb08ba 0x140428387270e1e 0x1c9424c85d70e46)) (q (w 0x4435582730386 0x9fc38f85eb0d12 0x1b6c0e082850cde 0x2dec44d41c38dde) (w 0x16fc27084e90e4e 0x1cac0e1859f08a2 0x19bc13f80110d56 0x1bbc36d81c1050a)))))) (q (q (q (q (q (w 0x12664538cee8387 0x167c4f985510e51 0x9fc14281c30932 0x1aac36d86ef0382) (w 0x2aba0e0c0110b42 0x20920e1c05901da 0xb4c15282a915ee 0x8bc11a823f0ca6)) (q (w 0x7140e581cd0386 0x5ec282827304d6 0x12ac2568cd68387 0x5c0e4849f039a) (w 0x2e12009c5050026 0x5439381c9039a 0x127425084ab095a 0x8bc11b861502a6))) (q (q (w 0x68c0d080010026 0x1a2c39087010386 0x60bd850504e6 0x612009c2a519e1) (w 0x4c2df85bb079a 0x1c9c38784e915de 0x1c8c28085070ade 0x175c0e080110d56)) (q (w 0x1b6c139830f0e4a 0x1cac2f186890d56 0x28cc62c40158e3e 0x18d4274851f153a) (w 0x1c8c0e981d10e4e 0x1640eb4017839a 0x5ec39582730396 0x12b462d8726830b)))) (q (q (q (w 0x4c66841c38956 0x70e25681c30e4e 0x70c39381e71709 0x6120e1c4ab095a) (w 0x1b6c35585cb04ca 0x5ec41141858d8a 0x61436d86ab0d8a 0x8dc63b4185802a)) (q (w 0x1c840e2801703a3 0x5ec39482730d16 0x5c0d081d0802f 0x1c840bd81c3030a) (w 0x4435586c50d16 0x1ca42e5872b0382 0x226c36d80150b3e 0x5600a86db0b3e))) (q (q (w 0x14043448ca90db5 0xc3439385e70d56 0x1c7c0e08011002a 0x5636d80151156) (w 0x1c9c31a839719a9 0x5e0e681db03b2 0x6162f282730592 0x1c8c0ed88bb0e4d)) (q (w 0x1ca42de8553038a 0x141413981ff04c2 0x19bc22d827f02f6 0x11f20e0c185050a) (w 0x7043c041c3872e 0x9cc16441c182f6 0x1bbc408818483a3 0x1aac00880150e56))))) (q (q (q (q (w 0x70466141858db6 0x1bbc355872b1022 0x1b140ff8729002a 0x1ca20e9c0110db6) (w 0x17dc0b8856f0a5a 0x1c843c081750be6 0x16f42a387250d16 0x19bc0e9845b0382)) (q (w 0x9fc14182850502 0x1b6c3778811030a 0x5400886ab0d8a 0x33f435541718e56) (w 0x335451e887e830b 0x5ec66141c189d2 0x20920ebc72903a7 0x79c0f6801314da))) (q (q (w 0x70639184e90382 0x7fc44d81ff0001 0xf1c43b40018d8a 0x9960e682d6846f) (w 0x1b1413981d7038a 0x79c39341d784fe 0x413081d684d7 0x61439586c503fe)) (q (w 0x1b1436d81ff0e52 0x60b880110d56 0x9cc2b788ff0e49 0x320466141858d8a) (w 0x7ac393863500ba 0xb6400981cd03da 0x1c3c11a827319ce 0x1c8c11f86530fd2)))) (q (q (q (w 0x1aac36d86c5030a 0x5c439580150022 0x120448141858002 0x67c27488fb0b76) (w 0x2c5a0ebc27304da 0x13a43fd87e90fd6 0x140428387270e1e 0x11144c342618e46)) (q (w 0xa0641186c484db 0x11f423d8cd9151d 0xc3e3918283888a 0x57224cc3850a41) (w 0x3bc30985f10a96 0x99c0d181a1111a 0x1a2c39087011952 0x984394872b0d8a))) (q (q (w 0x6445b7882481df 0x9fc16a82d71116 0x5e40ba830f01de 0x1aac362828102f6) (w 0x3b455a813281df 0x1b14139826904e6 0x2bf413681d682bb 0xb5c0c881e7104a)) (q (w 0x1c9c0ae827f05aa 0x1ca439580ef0bc2 0x8fc141865281df 0x5c4000818501de) (w 0x1b1436d87230e56 0x18d2000c0150022 0x1c8c0a38a1b072e 0x156405740ef858e)))))))) (q (q (q (q (q (q (q (w 0xd341a58b070b82 0x257c20b840d171a 0x19bc22d823d08f6 0x576391827f050a) (w 0x2f140b8c7eb08f5 0x3bc3294185882e 0x7442f48727030a 0x1aac1a882730e46)) (q (w 0x105c54c40ef82ba 0x1bbc07782390ca6 0x5400886c50db6 0x13bc33f40ef8002) (w 0x6162b3800082bb 0x105c5ec85b508f5 0x24140bd88b283af 0x98639486c50afa))) (q (q (w 0xb54136827f1119 0x1ca40eb8261046a 0x1b6c00080ef030a 0x5400886ab0d8a) (w 0x5c2e181d08003 0x1aac0e986c4802f 0x1b6c000859f0e52 0x616131878081df)) (q (w 0x1cac40880ef002e 0x1b6c00086ef0d8a 0x22d43558011002a 0x5e36d80010b3e) (w 0x1c9c2e18ccd0b09 0x167c39480170382 0x4400a86db0002 0x202200bc47b07de)))) (q (q (q (w 0x28f433f87870c3a 0x333c23d897508fa 0x11142cf87290e46 0x1cac11f801681df) (w 0x3bc32984450d8a 0x1b6c00880150002 0x42cf87290ace 0x1a6c39340018db6)) (q (w 0x1b6c2ce853a8023 0x5e2ce8b02802b 0x563968cb90029 0x200bc273002d) (w 0xa1c57140ef8ae6 0x228c00c80e68383 0x3fc3e283070186 0x10bc5678ab3015a))) (q (q (w 0x10fc337833306aa 0x1c943878ae3086a 0x5c35585050a0e 0xa1c38f86890002) (w 0x3bc394872b0db6 0x5411a82430ca6 0x136a00ac72d0e56 0x27f200bc1b10376)) (q (w 0x2b628f852109f2 0x2b4061c38f177d 0x7bc0f48824815b 0x42b6801481ff) (w 0x13a44e040158dde 0x42bb890910da 0x88410e85ba83a3 0x74453c88b883a7))))) (q (q (q (q (w 0x1a2411486db04e6 0x1c9c000871f0bd6 0x29ca00ac0150dde 0x339439241d18c4e) (w 0x1b6c13985771172 0x1c7c2f586890452 0x5600a86ef0002 0x29ca0ebc395123d)) (q (w 0x12b45d54261871e 0x99e139877e84c7 0x2e0a134c5770001 0x2f4c3d184d90362) (w 0x1b6c14385df0b3a 0x1cb400888910dde 0x231c35586ef0db6 0x46134872b01de))) (q (q (w 0x42077c5770e49 0xbc2008c0010ada 0x2a3c23d42698986 0x540008573088a) (w 0x44274826d8022 0x45bd80ee8023 0x1c9c13684e10e56 0x15b435586ef0022)) (q (w 0x257c23d40118002 0x11fa136c38d01df 0x11f2140c47d19ee 0xe4c3f5426d84da) (w 0x2fe2163ca1b04da 0x3dc3d8430f80ba 0x18d40a3865286a3 0x11ec391826d082e)))) (q (q (q (w 0x18d45cf87b8893f 0xbc409e81410ca6 0x111c22084430cde 0x3dc33744f98e46) (w 0x33843e186350282 0xd1c2d7453b8e46 0x4f41e5866f1416 0x19ba2a5c653083e)) (q (w 0x8a429d45b58282 0x437780150022 0x25d423d849f0a96 0x4437780150002) (w 0x44377801509f2 0x59c00e82328023 0x4c64240158432 0x441228247104a))) (q (q (w 0x7ac009401d8002 0x4400e82d505b2 0x19e42a4867c803b 0x1c6c1b98844893f) (w 0x23b227cc47107ea 0x12ec636453b83b2 0x9f40d982b68a97 0xbdc3b645c184f2)) (q (w 0xbd41f989f08be3 0x17ce283871085eb 0x13e423883f50c81 0x19ec608879a89f3) (w 0x1d74607879a8bef 0x13e627c85f7087e 0x249c31983710c79 0x184e28287148bef)))))) (q (q (q (q (q (w 0x176c399461d8a0e 0x175c4d986128cff 0x13040f785208c27 0x2794325468b8712) (w 0x2514327472191a2 0x6945ae476d91a2 0x193c15e86488f37 0x21160058c4c9047)) (q (w 0x1fca436c94709ad 0x7bc34947f38a0a 0x8ec3c5487783d2 0x229e3a18b648f17) (w 0x11d2455c1db1391 0x76418748b38bee 0x141c2808716861f 0x120c26984309173))) (q (q (w 0x4042de82790b7e 0x18ba218c4510542 0x3322241c6ed00ba 0x22e4627871503de) (w 0x1f62460c5070a0a 0x1ca2435c86b057a 0x17ac37748d18b36 0xbdc59748f58e3e)) (q (w 0x240e54e8b1891ff 0x3242493c19f17f1 0x14c09440fd81fa 0x1c0068c6480a7) (w 0x251e10d8692928b 0x261e3ab859d0dc5 0x14a4d9c59f0e31 0x1640404053855e)))) (q (q (q (w 0x2ac15681269393 0x279614286248157 0x152a3c5c5e50f15 0x12c45d5454b83de) (w 0x5140a686248963 0x8ec1fa858493e7 0x19c09749fd8bd6 0x1834514c0bd025f)) (q (w 0x2abe3b2812494bb 0x1c6a55ac2991049 0x183a581c6c30476 0x2c1e0058007001a) (w 0xabe15782ad16d9 0x270a58bc2bd0599 0x3430649c381e6 0x19b2005c00b000e))) (q (q (w 0x1ecc3354b65828a 0xbc4277886c96f7 0x2e0e0df851c90db 0x21125dfc59f0da9) (w 0xaa46134c0b8362 0x31660f58b6c989b 0x27c617b83f513e1 0x316e15482a51869)) (q (w 0x17743ab4c6583da 0xa9457e4c6b8bce 0x59c0b581f698db 0x1c5c0ee863298ef) (w 0x150462b8c549903 0x324624a87a298af 0x32e65b6859d0d3d 0x33362cf859d0eb5))))) (q (q (q (q (w 0x3334374859b0dc9 0x333e4488626999b 0x1832668c33902bd 0xa4c6424cd78a02) (w 0x33962748aee99b3 0x1d2a005c73f0015 0xff438d4ce785ee 0xff43734cef8ca2)) (q (w 0x33de422836e99e3 0x33f632981490c69 0x18924a2c6391289 0x318e63186450292) (w 0x3406624813f160d 0x1932682c2a91909 0x10fc33d4cf199e2 0x19841fb872c9a0f))) (q (q (w 0x341e683875c9a13 0x1dca685c1eb1735 0x11c42398cef06e2 0x91c3e5477388d2) (w 0x194409f866c8f97 0x196c09f867699df 0x312409f86729a1b 0xf3c0574d019a02)) (q (w 0x31321e7c1230252 0x13a43d14c4d82d6 0x15dc62688911a1f 0x344e47885649a23) (w 0x345638c83730c7d 0x345e3ab8bad0ea5 0x34660058a07189d 0x237268bcd170ea9)))) (q (q (q (w 0xaa456e48dd854a 0x237646e821295bb 0xaa4278855f15b9 0x346e0dd81f68abf) (w 0x143a68ecccd0bad 0x1e8a258c5010962 0x7b434f8c3317a6 0x143e16c827f054e)) (q (w 0x234a5e9c33314a9 0x234e0b3816503d6 0xccc2bc856514a9 0x33b436d4c338aee) (w 0x243c5a088009a3f 0x348e0ab84de9a43 0x229c692c59b0d3d 0x2c1e3398b069a4f))) (q (q (w 0x10ca694c29105a5 0xd52465c42f1196 0x34ae175832f12ce 0x1b9a46ac16511a9) (w 0x1934374866913a2 0x143c16a49d184e6 0x143e4488ccd1602 0x184c696c88f17a5)) (q (w 0x2744697c891199a 0x15e42b6850f18c6 0x3042287c5730aee 0x2db24e8cc0f087e) (w 0x1e543714c119952 0x9cc326862d0dce 0x196c1fb87268f2b 0x34ce07988189a63))))))) (q (q (q (q (q (q (w 0x347269ac8e30355 0x15dc2b687950ed2 0x29c2287c5730a1e 0x29d42ff4795819a) (w 0x15b42bb86111796 0x181c30687d70af2 0x11a42278c1b192a 0x29d62b9850f0f2a)) (q (w 0x183c308843f15c5 0x183c14486070fae 0x33ba69bc6850fae 0x34da69ccd0d14d6) (w 0x86411980c9121a 0xb640c181e5056a 0x234c2b6857705aa 0x143c3ca857314ea))) (q (q (w 0x8cc01089d68a1f 0x15dc57f82d90426 0x29d605f81371836 0xb5416c80150fb9) (w 0x5605f857314ea 0x15dc0c1809b1a6d 0x15cc53a88d30ada 0x4dc020801517ea)) (q (w 0x5628780bf0266 0x26e0f38b8305ad 0x1a143eb82731759 0x1b9a0c1c6070c22) (w 0x193437486e515aa 0xa9c429450f84e6 0x60e66b818290a7 0x15cc28785771a5d)))) (q (q (q (w 0x5411a82490496 0x17438d40158af2 0x283431f450f8c82 0x1ee00c807a91a7) (w 0x258a1f4c0c107d1 0xa841574963817e 0x28362338c86855f 0x157a53ac30d1899)) (q (w 0xbb4517455f82d6 0x860108b50945f 0x2e8a56ac0971819 0x5ac0544b518a0e) (w 0x2e0e1298c428153 0x14321fdc46507f5 0xaf43b544658bc2 0x17c628185f08a1b))) (q (q (w 0x21ca3b5c0091a41 0x5ac6134873983a 0x30361df8c2a9747 0x22aa19fc48f067d) (w 0xaf429d48ab8a0e 0x1fce16187f28a77 0x23fa187c507061d 0xb0c3c548ff8a06)) (q (w 0x309e2f185828f17 0x31f2615c507038d 0xaf41644c43892e 0x23b615d88ec989b) (w 0x2b20a8c15103f5 0xb0c0e540ad82da 0x118e23184f883f7 0x132258c5d90961))))) (q (q (q (q (w 0x166c29f404d8276 0x14fe2ea8c5689f3 0x1fd25e2c2e91789 0x178c1fd47f584e6) (w 0x119627e846487f7 0x22aa62bc76b1999 0x179429d48ab8bd2 0x2fbe1398bee8a77)) (q (w 0x8da476c5e511d9 0x7a40564237983a 0x31f63138d2a815b 0xe82643c0451679) (w 0xd2429143a185ce 0x3346144cd7869e 0x7c6438a2b1853 0x42c09a81330652))) (q (q (w 0x321e2b980151457 0x3486307813f0c8d 0x321c0688a8d0029 0x6d60da8844802b) (w 0x294349c69319ed 0xb542d48247048a 0x29600a82971052 0x10d421783331165)) (q (w 0x22ce00a8d1108e2 0x8cc0be8cd109bd 0x5f60b389090426 0xfbc5e580bf0a9d) (w 0x46c46e454f85b2 0x2fc09982330122 0x62c0c98c63101e 0xa9416c89d903d6)))) (q (q (q (w 0x3340be48dd85aa 0x1f9c52a810519a2 0x5f648481eb1166 0x3464459c06b1865) (w 0x34d40be84e518b6 0x153c16c80a50abe 0x5416a82a508d2 0x30ce2808cda82fb)) (q (w 0x321e0058b6d114e 0xb54152817d11ba 0x5f600a855f014a 0x5f41238245190d) (w 0x344405280150abe 0x562b680a5002a 0x2965e582490a9d 0xafa0bec1eb179d))) (q (q (w 0x15cc00a42bf848a 0xbdc36c40158af2 0x167c316454f8dc2 0x167c32648dd8c7e) (w 0x283267bc65d179f 0x15dc3b44d1980ba 0x1cdc0528a269a57 0x1cd439c85490e66)) (q (w 0x15dc39840a58e6e 0x1f6a052c015014a 0x9144574d2f992a 0x1f2c51c8c5f1a6f) (w 0x1cc42828cda9a77 0x1cd400a8d3b0dba 0x2960528577002a 0x34ee23f8a43083d)))))) (q (q (q (q (q (w 0x57a69ec957073a 0x25d420f83cb1416 0x8cc066844708f6 0x62c15a8c1b0426) (w 0xb6427281b718ee 0x28ac0528a8505aa 0xca400f81608317 0x109419c81350266)) (q (w 0x7dc68d81b109b6 0x6cc0df84d88427 0x111c10982d7112e 0x2a145668d3d12ea) (w 0x91c4488a2b014a 0xb620c5c5770316 0x92442e813700f2 0x2f1c0c14079817e))) (q (q (w 0x62c5158795121a 0x62e6668c108307 0x4dc00c8079006d 0x1f2c05f8bc510ba) (w 0x864610823280f3 0x139601081368427 0x282c0384a85819a 0x25d41c2841f0796)) (q (w 0x22fc223847d08f6 0xedc40281629823 0x1142154c219486 0x58c215c109026a) (w 0x33e423d841f077e 0xad40b78c210722 0x2a140db81f11822 0x2f1c03c82d505b2)))) (q (q (q (w 0x141c6968c4e9823 0x21ca0c5c18b186a 0x79c16b81bf0aee 0x28ac60882450316) (w 0x2940c187cb00f2 0xa4c148854c814b 0xa4c14888a68307 0x107620e847c8317)) (q (w 0x26ac23f4c11929a 0x11ec20788ba9843 0x2962b680a49a5b 0x1cd43998c330db9) (w 0x2acc69e4c33802a 0x111423d8975083a 0xa5c0be81691866 0x64c42e80a505aa))) (q (q (w 0xb5414b8c3305b2 0xa5c1548c87014a 0x30ce05282bf05aa 0x13c40da820306dd) (w 0x337a101c82916e2 0x1cd439986dd0a02 0x11ec34685bc990f 0x80c6438cdf888a)) (q (w 0xafc00a8c33048e 0x336c5b64c87814a 0x321c14b82a9114e 0xafc61982471a56) (w 0x337c62f4c33814a 0xafc3e58855002a 0x5414b8d10802b 0x562b680a51866))))) (q (q (q (q (w 0xe2052c3751419 0xb0201cc47f1272 0x11143f74939837e 0x321e222847c9867) (w 0x5266fc445100d 0x8240ac40158ae6 0x1b6c1fa86dc9a23 0x1d2c28187168db7)) (q (w 0x99c3a747638ec6 0x34fe373875504cf 0x1acc3248549187d 0x1ad435c86bb0d56) (w 0x152433046bb8d6e 0xa441498a4a987f 0x140c38e4a4b98aa 0x350e56786069a83))) (q (q (w 0x1aea0d6c0150359 0x304235dc577002a 0x2aec5258b83082a 0xb540d680150d62) (w 0x3aa0d6c6bb0492 0x294a358c47f1316 0x315235dc7cb1496 0x540d686bb1472)) (q (w 0x166c3ab41ad8ae6 0x262e2cd875c8d77 0x42c3104a4b8eb2 0x18a6144862894a7) (w 0x10a20d6c5790359 0x9145804abb8762 0x59c12388d49823 0x35066a0875091ab)))) (q (q (q (w 0x34dc16a82470405 0x80e2b981ad052e 0x80c62a85790029 0x1b8c27e86e0802b) (w 0x15341fa8c5e8407 0x167c4534d37904a 0x167c3704d4596da 0x1cd26a4c74d1a8f)) (q (w 0x1e0a6a5c6dd0b3e 0x16dc2174d4d886a 0x35462cf86e29a9f 0xfd43994d538ea6) (w 0x1b9a6aac7550e4e 0x35663ac8d578b3e 0x35641fa8ced0db5 0x1b6c3734ced9a96))) (q (q (w 0x1d5427e874e9ab7 0x357e0ab82c09abb 0x191c6b0c24317fd 0x18ba6b1c7d90c1a) (w 0x359615e86f7117a 0x35943528243135d 0x18ba4d7c82308d2 0x4242174d658292)) (q (w 0x1e5c68e4d67866a 0x35a600a8a2b0ed2 0x35ae36a814b0c99 0x35a62bc85731ad1) (w 0x2fc5c8882b10d5 0x35b649182789723 0x35be1998967159d 0x35c61fa85790021))))))))) (q (q (q (q (q (q (q (q (w 0x21aa6b9c43513e9 0x1bb2435c62f00c6 0x3245ed8d63111e 0x15e437786f50166) (w 0x1ac50386ec97b7 0x1a944d78bdb0272 0xca443549af802a 0x208c4d78149026a)) (q (w 0x2ddc616801516ee 0x15e4377486b802a 0x21ae00a886b07ea 0x12b400a89b51045) (w 0x2e4443582bd0d66 0x15e443d4823802a 0x11a443582bd1046 0x1ad2411c0150f2e))) (q (q (w 0x5441186f7057a 0x12e02582168d6b 0xce4411ca0309b5 0xff43ec804b121e) (w 0x12e3ec810f0c9e 0x9e419988db159d 0x82450386ed021a 0xff42b988910096)) (q (w 0xa84310404b8c9e 0x12c09f866b16ee 0x2ddc616404b8c9e 0x12e6b480150096) (w 0x12c4fa8435121d 0x358c1048d6c90d7 0x12c0ed801510d6 0x358a435c6b5008e)))) (q (q (q (w 0x54435810f021a 0x2f2a435c6b5008e 0x21ae234886b0af2 0x191443dc2a11919) (w 0x35a443581450296 0xce459e486b8096 0x26d64e689af8012 0x26be2b98579135d)) (q (w 0x9ec13c820902ad 0x76c4d7892313eb 0x42c35a80470096 0x21ae616886a9407) (w 0x2e4608180f50c1d 0x280c0a2886b020e 0x20ac32d404b8096 0x18344fa827f10f2))) (q (q (w 0x5437b86b5135e 0x434306486b8096 0x12e025886b021e 0x11c437684350bf5) (w 0x1944fb45fb940e 0x15c453c86f880cb 0x1b542fd83f50022 0x21ae19a82168bf7)) (q (w 0x10d42288a870cd9 0xdc44358339085e 0x21ae25681db1756 0x21aa4d7c9b30db1) (w 0x1c52435c0471ae2 0x10bc19a89b396ae 0x17ec4358d711ae6 0x1ad43b48d69002a))))) (q (q (q (q (w 0x250c31145fb8096 0x21ae0a6814b185a 0x250c4fbcd650c9d 0x17ec4358a03985a) (w 0xca43ec45fb802a 0x2372435c5fb002a 0x258c0994a078ae6 0x17ec0238bff0486)) (q (w 0x191a4b1c6b510d6 0x52c1948a79985a 0x17ee2fd886b12c6 0x175c2cf85730df1) (w 0x4fc327486b8daa 0x3cc09b866b017e 0x1da443549638082 0x2f6e08287d890d7))) (q (q (w 0x26da6b2c1090bf5 0x22cc43749b78d6a 0xdc40828a0702b6 0x76c25688bd1756) (w 0x2743c189b29167 0x11c45985ff1ae6 0x21ac6b289b71ae2 0x5435a804b0bf6)) (q (w 0x3cc05f86449167 0x26de02081371367 0x26dc07b81050c1d 0x21ac45981450296) (w 0x12c35a80150bf6 0x167c2b987528bf7 0x1ad43b486e30bae 0x9f2025c5fb0096)))) (q (q (q (w 0x1b622fdc15902ae 0x114421646b58b3e 0x1f640a58a7890d7 0x39445880e09167) (w 0x1e0e4ea87829163 0x1d5435c82bd0efd 0x12c3a780150df6 0x2fbc0ed86b8936f)) (q (w 0x1d7421784510cf6 0x26d4373859d0672 0x294435c4a078df6 0x281c2e789f504fe) (w 0x1d5400a86fb136e 0x26fc38d46b98096 0x10b421984350666 0x184435c8d59076a))) (q (q (w 0x540258755140e 0x43c35cc579136e 0x26dc13386e6936f 0x1842133c04b0eaa) (w 0x1ae402582670206 0x99c0258d3e84cf 0x40c083861084cf 0x356235cc6b90096)) (q (w 0x12c13386b90ae6 0x306c64a861084cf 0x5140a6867b0c82 0x5402586fb04ce) (w 0x99e17b87188097 0x1d32109c89f0425 0x1e7c178426784ce 0x23ec0d98ba28d73)))))) (q (q (q (q (q (w 0x6cc687479f9a1e 0x15e451549b791f6 0x29e663d85fe940f 0x29525f7c5b719a5) (w 0x1c5463dc3331a26 0x22442eb85050a0e 0x29e2669c79718aa 0x10b421783b30672)) (q (w 0x1e5c62a8cd313aa 0x281c6b88015140e 0x140c36c49d5802a 0x2df43764a798dc2) (w 0x27562b989d498ab 0x2a744eb81910465 0x134c693816905e2 0xebc13e82130366))) (q (q (w 0x27d42fd82090132 0x3334216842f121e 0xada119c8910c4e 0x6cc0508213023e) (w 0x452050c20904fa 0x15e42fd80a10172 0x10d4666880113ea 0x11a402589d50466)) (q (w 0x166c13340a1802a 0xf541798b15183e 0x456468872c8173 0x15e408a83f50171) (w 0x135c230849514de 0x2841d284210782 0x275431384690466 0x1e7a050c8910096)))) (q (q (q (w 0x284448804b140e 0x307c2ce854e8143 0x2862b980a08173 0x8ce37e843f0cd5) (w 0x2e1a133c273126d 0x181c3eb87d9051e 0x1f9c080810d0c1e 0xbce44880a1002a)) (q (w 0x140c43783331a45 0x224434285ff1952 0x8cc47943c1999a 0x1b5437c86fd0cd6) (w 0xa3c4734233999a 0x19b46a685ac8a9f 0x19d4334850310c2 0x276c24f454f8a9e))) (q (q (w 0x1c7224fcccd0a9e 0x127c3a885030f06 0x27407d8d1d0466 0x22443f382670782) (w 0x28400a82f31ae2 0x23ec3f38156813b 0x27444880a1021a 0x224404e879f0096)) (q (w 0x10d4214409d8096 0x167438e40a1874a 0x2762b9809c81f7 0x8ce0a6814b0c45) (w 0x22cc50180bf1286 0x2e42133c3290266 0xbce5bb8107028a 0x4dc0a2814b1365))))) (q (q (q (q (w 0x1921e0c04112c6 0x51430740658712 0xf043ec80f7093f 0x27400a8bc704ce) (w 0x19ac0a1862e813b 0xe242cb426793e6 0x13ee55f84fa8783 0x4ca2a7c92b0d11)) (q (w 0x2b044b445ad819a 0x171c59245fb8666 0x119c36c866d12fe 0x1e544be83050022) (w 0x200628b87ec8f07 0x132c04d87a3000e 0x25d469e879f11aa 0xc52a842508fa))) (q (q (w 0x24244b687950ada 0x33409b801910ba 0x15dc07b87830d12 0x1e0e06681330ae6) (w 0x1e0a459c2430a19 0x3343c285731456 0x295418388908f07 0x234600183331146)) (q (w 0x235657a89611961 0x19f2069c0d30f09 0x1e0a473c6e911d6 0xb940ae47838af2) (w 0x12440b68c9082bb 0x1734601866891d7 0x24de1f1869091e7 0x2fda4b0c10913d5)))) (q (q (q (w 0x18b2479c8f310c2 0x1dde165877713ca 0x258e004810f1679 0x10cc2178441076d) (w 0x173447949b38d12 0x1a24222837a91e7 0x1e46082879086f7 0x201c2b9837b0a9d)) (q (w 0xdee2bc8689088a 0xd16175834506a9 0x2b3c4d9810912dd 0x1df63be86508a9f) (w 0x153c19c8bc712dd 0x15cc344844506f6 0x119c38d437b8f06 0x15e41bd454f8e56))) (q (q (w 0x15e42b98891159a 0x119c3be871a86f7 0x2f1c46b896e8efb 0x26ca46bc37b0f06) (w 0x25bc08488d7008a 0xdec2b98783178e 0x171c3bb437b8af2 0x100c35c47778baa)) (q (w 0x235e1c2840507fe 0x321a4d9c1cd17f1 0xccc56949d5870a 0x1a244ebc3850f76) (w 0x146a4f2c57906f6 0x1a22501c493092a 0xedc4024a0788fa 0x281c2208bc712de))))))) (q (q (q (q (q (q (w 0x279434485730f06 0x2f1c215896e9457 0x1a242208783077e 0x28ac43f844108f6) (w 0x2794344837b12da 0xc5c185437b8af2 0xcd44d8842e8f07 0xdee2bb837a9363)) (q (w 0x2c5a4f2c3b31225 0xd2c5474a2b83b2 0x11ec55fc40512b6 0x256c1ef894e9583) (w 0x2cf619a8962964b 0xbe25c3c5691121 0x171c1f789ab11ca 0x4f44ce48e58d12))) (q (q (w 0xa3c52986e89723 0x188a5fbc27f10c2 0x33c5384bf98282 0x2e461478b9094e3) (w 0xf5c4ad83b1129d 0x1b0a601c3ff100e 0x19ca5f9c37b17e6 0x2e462ea87491722)) (q (w 0x42c084842514a9 0x281c24483e50266 0x108c09943e59896 0x1df60f1877c940f) (w 0x25b452ac91108f9 0x32c61f286891923 0x1942669c4670e39 0x51c3124d1387f2)))) (q (q (q (w 0x2fe43224d1d827a 0x18f40a3865a97f3 0x34fe0b08d5e9a4f 0x312c344894d08f9) (w 0x2da449a89369a9b 0x312c6a682ef083e 0x21121f2c3e51962 0x130c13c8c45053e)) (q (w 0xba43d5879f11f6 0x233e4678520926f 0x11fa658c15b1a7d 0x34fe1f286890806) (w 0x148419281930069 0x23c429e8432806b 0x334c3964d4d8672 0x19bc233866c99a7))) (q (q (w 0x35960dc80569abf 0x35a639484670e31 0xba417288e517e5 0x2bc664e8af091cb) (w 0x7c64ec0d5163e 0x4d4099848b167e 0x35b61bd810b0c42 0x17342e388df0a35)) (q (w 0x25044c045c7886a 0x1c5436c82890b8e 0x15bc6b6800108ce 0x8fc18f83ef06f6) (w 0x312c5f987b905f2 0x25d42238d5f0a9e 0x171e69f868907ca 0x171c6b4854911c9))))) (q (q (q (q (w 0xf943448c4b12ea 0x25dc69f8cd30a9e 0xb3a2e3c3e50d12 0x51c00748df8e42) (w 0xf941ee8c4a91cb 0x119c36143e58b8e 0x194a2e3c37b0d8a 0x14324bbc65108ce)) (q (w 0x10146484bf38472 0x1a241f2847f0826 0x312c2b48c409897 0xf9423f84050826) (w 0x173460043e58d12 0x3940cb807a8b9b 0x11dc06087bd0f8e 0xfb23e3c3e50d12))) (q (q (w 0xf943448477140e 0x1a24203847a940f 0x324623d86889897 0x34fe1c889110ec1) (w 0x10d422385cd0ced 0x222c44b45cd8d12 0xbc26afc2d905ae 0xf4c36c4d6d8e7e)) (q (w 0x34743be800087a7 0x2e7c2b8898112fa 0xbe41f2837b10fe 0x1df634484470882) (w 0x1df63be857112d9 0x1d543ab8c370b99 0xf94344844110fe 0x25f60678b988b9b)))) (q (q (q (w 0x2e7c2e68d1d0eed 0xdec39082f907ca 0x17363448441088e 0x17343a48c3111e5) (w 0x1a2422384350efa 0x26044a087148b9b 0x21fc233823f07f2 0x171c4b680010a9e)) (q (w 0xdec34485710ade 0x25f44b3477787ca 0x2c8c2448a0709b2 0x119c11f83d28efb) (w 0x334c000854f1ad2 0x1df21e9c37b0b8e 0x244443f83130d0e 0xc4e344844107ca))) (q (q (w 0x5bc0b4825d0fbd 0x1ddc1e983130efb 0x110422385cd060a 0xbe617c868906f6) (w 0x4d4189c01f00e1 0x109419c85cd8266 0x21fc5cf890712ce 0xbe4220856b12da)) (q (w 0x231217cc3e50d12 0xdec2ea897f18a2 0x153c2b784670b8e 0x25dc1bd85710002) (w 0x2fdc4ce47778ae2 0x17543d386e70cd2 0xffc5cf8d1d11ce 0x1a243d8847b01ee)))))) (q (q (q (q (q (w 0x1ddc1e982f907ca 0x2ba3d3c37b0e42 0x49c21687df8126 0x1d1c1598b9101ee) (w 0x1e9c0b7816d05de 0xbe41bd82c50e42 0xf7c551877c8567 0xacc1828c91164a)) (q (w 0xbe41bd868907a6 0x2c9464842b38eee 0x1a2415989770cae 0x101423d42b385f2) (w 0x159c15943058d12 0xf7e35780ee87a7 0x25b2182c689060a 0xf4c18287778ad6))) (q (q (w 0x250a159c2f90566 0x2cfc64e42f9820e 0x4d4245801f0ae2 0x42c1bd8a530266) (w 0xeb43c38c90860b 0x15c4216842f12da 0xacc1f2810b060a 0xf4e4788134860b)) (q (w 0x286413e81a902ad 0x2e7c038477d86f6 0x1df400480cb12da 0x294c0998135003e) (w 0x42c1f286890882 0x11ec1f081328f4f 0xf86085842d0d12 0x1e9c1f0896d0f61)))) (q (q (q (w 0xacc34483050216 0x1ec21f0c567060b 0x1ddc1f0810b0f4e 0xace34482b3060a) (w 0x124451083ad1489 0x15c41998a6914ce 0xacc1bf838506f2 0x4e2182c3e50d12)) (q (w 0x1dde06783e180de 0x1bc3d3c3071145 0x24446b38acf1962 0xccc53484911122) (w 0xdfc1c28379060a 0xace1f286890566 0x8c0b143059896 0x108c3e383ed0236))) (q (q (w 0x2da409b81330082 0xc1434484070182 0x244466543058566 0xf941bfc3910716) (w 0x353409a47c78d12 0x31445a448e78212 0x2f449881371902 0x15bc473886f17ea)) (q (w 0x2da41bd85d10baa 0x46a2e8c96d0f8e 0x4cc07180e9043e 0xc74402886f017a) (w 0x11ec2208911076e 0x2da42e886af1356 0x25b434482b307ca 0xdec182800108ce))))) (q (q (q (q (w 0x3a410f80b08ba3 0x239c4b745d581c6 0x20ac09980bd0efa 0xc142e8810b14a6) (w 0x24d465843058566 0x12443f08d67159e 0xde41c2833314d2 0xf9434482b3060a)) (q (w 0x1a2456083e48567 0x154c43f43058566 0x111440383e51126 0x15121bcc6890566) (w 0x245c267899715d6 0x107c51e8553075a 0x1ec408581050ace 0xdec2b8897508f6))) (q (q (w 0x1a241598445100e 0x111440383048ba3 0xc162e886890566 0x119c05a87f50db1) (w 0x42c2a78001047e 0x1abc23d87b112be 0xc142e389771ad2 0xacc222880706f6)) (q (w 0x26e2182c5d10d12 0x20243c3815d0a72 0x25d423d8bd1073a 0xf941bc85d119c2) (w 0x1a241598445100e 0x312c1ef828286f3 0x11144038379060a 0x11ea182c2b30d12)))) (q (q (q (w 0x111440383631566 0x1a241f282b3060a 0xc1668e8bf88567 0xde6326813d0cd1) (w 0x1afa1bdc2b30bad 0x17643ab43df8eda 0x176c3aa43e58bc2 0x53431944678bb2)) (q (w 0x33fa2a7c7110dda 0xacc4f145c78546 0x11c615984708ba3 0x2c7a2ebc1eb0111) (w 0xacc5bc4689819e 0x19540a386368edb 0x52c3ed42338466 0x1f1e64f851e8efb))) (q (q (w 0x190a402c1ed1735 0xacc38e8c0f18ce 0x239e1598ca89013 0x23c637685030de9) (w 0x23ce1a4834f12a9 0x11fa48bc2b31335 0x6cc69a49318726 0x176c2ef86f69283)) (q (w 0xf961f2875c92cf 0x3a4b6c1ab09b5 0x1743f9496f80ba 0x1bb42f2871a92ef) (w 0x212457386f692fb 0x25fe0e68c1c9093 0x2a723b9c2b30ee5 0x17ac37b498189d2)))))))) (q (q (q (q (q (q (q (w 0x27dc378499b8bce 0x178438b49b98466 0x178c38d49e38e36 0x178c2a649f78e22) (w 0x7b40f38a0798be 0x1d3c2f0874a9443 0x17841ba8640948b 0x2b0620187ea94cf)) (q (w 0x1bda573cb650dd9 0x179437e478f8f1e 0x188a423c8470eba 0x4f40a0864705f2) (w 0x41c4a18d1c95d7 0x2bae57586450c1e 0x33c09b80670609 0x2942575c8fd15d6))) (q (q (w 0x119c1f24a51857a 0x18ec0bd862a87cb 0x7a40f78b6c88cf 0x2d260cb8080964b) (w 0x1c725b2c0f50f7d 0x30aa5bcc7110bba 0x1c846264b91833e 0x2fde64a86469733)) (q (w 0x1b0c328814b13dd 0x27be38886ed0e2e 0x1bf2239c2b308e5 0x184a4b3c96716be) (w 0x73463846138566 0x1d2c0bd86cc96bf 0x31ac33f873897f3 0x303e1598c5c8cff)))) (q (q (q (w 0x2cc6317875f1661 0x1cca573cae70e21 0x1cca618c677028a 0x1fe43fe4c4b8f16) (w 0x31762748ba68ff3 0x5144df4c679052 0x24a6494871a98d7 0x11d21eac2b307a9)) (q (w 0xacc23644758566 0xf6615983d888db 0xd621edc2b307b5 0xacc1ad43598566) (w 0xd5e159835686b7 0x22f21aec2b306b9 0xacc5d648bd8566 0xcf6159833c975b))) (q (q (w 0x336a01dc2b30075 0xacc0234c818566 0x2d861598b60808f 0x2ff23e0c2b30f81) (w 0xacc5434bfd8566 0x13e615984f8950f 0x2682648c2b31955 0xacc3bf49a18566)) (q (w 0x32761598d168eff 0x276a4e3c2b3138d 0xacc00a49db8566 0x6b615981ac802b) (w 0x12a04ec2b30139 0xacc10b404b8566 0x1d4c186875a842f 0x185a159c5e70bba))))) (q (q (q (q (w 0x1d0c4884617870a 0x257c2c68a90993f 0x327c4964a91870a 0x15a430b89191522) (w 0x185e1c287430ad6 0xa02548cc9f08f9 0x17402342818e86 0x15f42e488b7141a)) (q (w 0x15a43a6836b0e32 0xa041cb863f0c2e 0x185e4038ac68503 0x2b1e3a485df0de5) (w 0xa0264fc0b507b1 0xc9c1ab42818ace 0x8c00c83249953 0xd661938358864b))) (q (q (w 0x6cc5ae4cab8852 0x277428c85989963 0xb5416c8cdd08fe 0x10de21b82810a4a) (w 0x164466e87cd1221 0x34643894437886e 0xdac1c28639008e 0x3074501872303e2)) (q (w 0x15ac2b484370e76 0xbdc64f44378b92 0x334e17b83d88b23 0x1a7a66dc0591419) (w 0x11ca67fc00b0bb6 0x244423d4d17886a 0x3536223847a9a3b 0x229a6b3c4470cf1)))) (q (q (q (w 0x5f42d482d9036e 0x2ffc35b4d698496 0x26464c886789ae3 0x2c326b9c23708fd) (w 0x10fc6004b0d89ee 0x35d668a84749803 0x2fd409980f10c0d 0x18c3034d779386)) (q (w 0xdac2364d7980ce 0x35f6280837a9af7 0x19e40a68d770c7d 0x35de0a5865d028a) (w 0x35fe66683391671 0x181a6c0c50706f5 0x35dc05b80bd192a 0x53432e86790c7e))) (q (q (w 0x1d326bbc14b028a 0x7343f98d838ad2 0x361660787591446 0x1b3c6c28c991afd) (w 0x197428380bf0a7e 0x1b40a486b70e32 0x32545a9863f00b2 0x181a6bfcd770df2)) (q (w 0x22fa6c2c0bd016e 0x19740a4863f1af2 0xb5a6c3cd7f1b0a 0x245a6c4c12300ea) (w 0xa54155875b199a 0x1adc28382c31b12 0x1b3c09a8acb0e32 0x361c04780c9012a)))))) (q (q (q (q (q (w 0x361432e81490c7e 0x35de6bb86f91afe 0x36126bfc5e71af9 0x50c32e863f121a) (w 0x35de6bb8679027e 0x229a6c3c1eb114d 0x4ca6c4c253049a 0x4146bc4d8b9aee)) (q (w 0x3dc33c81430c7e 0x35de6bb8d8b026e 0x4dc09980f11af1 0x2c046c382d89b17) (w 0xb440914d87942a 0x4840444d8d80ea 0x1b92090c3970386 0x48414a87530ba2))) (q (q (w 0xaac453875b032e 0x141c6c682d70fda 0x35e435b8719011e 0x361c50a812d00d6) (w 0x4862f0837a811f 0x1cd46c5808f117d 0x78439a408f9aee 0x2f0466641e19aee)) (q (w 0x362e47386e49b0f 0xffc1a680f71439 0x1d946bb873512b6 0x2c3a6c6c74303c2) (w 0x107c1e58a0b01ee 0x1d946bb873512ae 0x23c0f083190e86 0x34d426d408f9b1a)))) (q (q (q (w 0x3d40578b8d054e 0xd2c1a68a1d01e2 0x171c4af840d0682 0x7843b28d770e6a) (w 0x8da047c08f0e86 0x111c39a40af83da 0x1cd4047847b1aee 0x1504372408f9aee)) (q (w 0x2e7a0f0c37b04e6 0x19e409d863f08de 0x35dc39a865d011e 0x540f0446f8e86) (w 0x36344708ccc9b1b 0x11bc3b2840d077e 0x35dc39a8743173e 0x23c33c813b0c7e))) (q (q (w 0x168438c84ff0cba 0x15c2eb818a88df 0x243422183210c42 0x333466c894d0216) (w 0x19e409d863f0e86 0x11f423f808f0cba 0x36322ebcd770e6a 0xa446c5494d89fe)) (q (w 0x362e27f824f05aa 0x25346c58d6903c1 0x18fc2d0846f0bae 0x23c32e86790276) (w 0x36320f0c71909fe 0x35dc39a87431436 0x11ec2068d8c88df 0x1d0c2378b9f08a6))))) (q (q (q (q (w 0x4ec31f8d770e6a 0x13fc32e808f0cf2 0x35e45a4446f8eb6 0x24343c882d900ae) (w 0xa9414b8d4503d6 0x114c23d83c90b7a 0x1cd43a18b9f071a 0x4ec31f8d051aee)) (q (w 0x321c047865d0cf2 0x1cd40f0875b08de 0x1d6a0f0c7191aee 0x17842ed8759058e) (w 0xe366bb87350e86 0xe340f0806b11a9 0x18fc6bb87350e86 0x197404786790276))) (q (q (w 0x229c0de803883c3 0x2a4c3f6847f015e 0x1d4c0f883970386 0x19e409d863f03c2) (w 0x35dc39a865d011e 0x1cd45e28a90811f 0x1ac20f0c08f1aee 0x7821c6c0e5017a)) (q (w 0x35dc39a874306fe 0x4843ac41e1811e 0xdfe27f837a8243 0x11be23d811b01c5) (w 0x175e20386af1355 0x5ac3a1807b08de 0x4dc047813302ca 0x2952358cd770e6a)))) (q (q (q (w 0x1cd43a186b10f72 0x11a358c08f1aee 0xa0c62b47b98a02 0x23c6bb87350e86) (w 0x3046c287b906f6 0x95c3ac85e10d62 0x7843a9808f090a 0x41c271448592e6)) (q (w 0x37422c8a0a89c7 0x31dc5c182b51356 0x138c084894303ee 0x2dc50c82d90e86) (w 0x1cd42428d8905aa 0x36140f080bf1aee 0x1cd43a18283011e 0xe3205fc08f1aee))) (q (q (w 0x2e0c42d885700fe 0x2fc20b847b08fe 0x362416a82d9016e 0x35dc39a808f090a) (w 0x2e0c03d885a817f 0x10420f0c47b08fe 0x229c11180e10032 0x64c42f80e0871b)) (q (w 0x1054207838d02ce 0x2fc09b813303c2 0x12146c482d905aa 0x23e0478d770e6a) (w 0x35dc39a81411acd 0x2fe31f808f0df2 0x210430341e1921a 0x2fd40f0838d9b0a))))))) (q (q (q (q (q (w 0x1d0c67040bf817e 0x78605f8d770e6a 0x50433c834d1505 0x1d0c4d581e10c7e) (w 0x35dc39a80bf08f6 0x1cd423e808f0df2 0x19e407b80bf1aee 0x1be40f0863f0282)) (q (w 0x2646bc40bf811e 0x104615e86b683c3 0x23c37c85df06f6 0x141c4dd8718890b) (w 0x2e7c4988315090a 0x1cd43a18455152a 0x19e40a3863f1aee 0x1be405f865d027a))) (q (q (w 0x14042424455811e 0x1cd422a81c30ea6 0x19740a3863f1aee 0x115604786f9017e) (w 0x70c3a985e91af9 0x104422a875b08b6 0x51c31f8d770e6a 0x2fc32e813d0cf2)) (q (w 0x1044023808f0df2 0x359a208c08f0df2 0x1be405f865d027a 0x11566bb8735011e) (w 0x12166c380f710d5 0x11f45cf83bf0822 0x18fc33c8cb508aa 0x2fc32e8147027a)))) (q (q (q (w 0x35dc39a808f0df2 0x2d5c39a408f8e86 0x10461df8484817f 0x3d45ad81e10269) (w 0x11562e18d7483c3 0x115439a89ab1439 0xccc19781e1007e 0x32341508d87085e)) (q (w 0x3d41f7808f0e86 0xa74646403f8822 0x11f405f403f807e 0x1e1c38c8ae90ea6) (w 0x333459c8333065e 0xfbc0478743007e 0xaf44d0403f8822 0xfb42ba830a817f))) (q (q (w 0xdc423c87348823 0xa3c528445586d6 0x177e2b681ac890b 0xf7205fc501017d) (w 0xacc3ac43dd8632 0x42c21742b38bc6 0x2ddc4da87d88d63 0x1ee606880c9019a)) (q (w 0x1bea104c209103d 0xeb4470481f813a 0x217e02289629083 0x20f2453c52512c5) (w 0x4cc13986d50f72 0x1ee613986d50216 0x98241ec9c70de1 0x12ec35c4261872a))))) (q (q (q (q (w 0xb94175838b145e 0x25361348abc91ab 0x1aba4b1c21d0b79 0x101414089a18a4a) (w 0x259c563884712be 0x2cdc1db48478fa6 0x211c23f87d2936b 0x1f4c563896719f2)) (q (w 0x26ee654842892cf 0x1f4c423896708f5 0x2dd42f58c5e8fa7 0x1ccc2f486f0908f) (w 0x5b442349679336 0x10624cdc16f02d2 0x21241c28a0311ae 0x1f4c2ba856b109e))) (q (q (w 0x213c20c884891af 0x17ac37a49c78fa6 0x9444224a1b8e62 0xe144cd4a2f84b2) (w 0x6442904a559406 0x2c344234a918982 0x2b1e3e985bf122a 0x259a50cc0971431)) (q (w 0x271a5a4c7d31532 0x1e263e98b490f12 0x31e663c82510b31 0x31e44238a911669) (w 0xd7c4da4a918a42 0x1404c8a91006a 0x23a421683b70126 0xbc45e684f7097e)))) (q (q (q (w 0x235c2b383550656 0x271c20c878914aa 0xbf201acb490fa6 0x57c42342fd864a) (w 0xd408282fd02c6 0xbc45e684bf09ee 0xd54474832b066a 0x29544e385670f12)) (q (w 0x235c3e98b490832 0x204c2748bcc806b 0x271c5a48a55006a 0x104c4b340358fa6) (w 0x17945ba42fd9092 0xf7401a43258a9a 0xbc42a8815c8657 0x1114206880706aa))) (q (w 0xd446b884912ce 0xd7e19987d30656 0x2b3c1df8ac9076d 0xd446b88131216) (w 0x295419987d30656 0x3586be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,1026919682631073927),(5,1080962878159519856),(6,1026919682631073939),(7,657604719695413264),(8,117660630597718),(9,9335016377732847435862),(10,136352395354240),(11,13557440685),(14,1139528365952344150),(16,6973707030560253272199),(21,828755250638954631),(26,1121510119554809985),(28,68009751991583457846370444),(29,2231312669799934869474340499931202),(31,8929215042900993204338),(35,507950),(36,13893157003),(37,74962256289190918019350625),(38,136128234229114510654125435729395507666950),(39,1121528814205796553),(41,9335043388333347782801),(50,132505043869835),(60,1085491218207924377),(61,114910240563337),(71,16241279009),(77,132506721984685),(78,74961887142613322904313953),(80,13556752467),(81,120959836577949),(82,4169428079254035374094),(84,869294244422115472),(85,9335043392731394293913),(86,1121528812594897041),(87,8892326058356624597161),(92,76170813065839330475040839),(93,9187568545176607203530),(95,67077793128495),(97,1085492868750647441),(98,13893034119),(99,4464621029226963197977),(105,118211393020039),(119,1121521666642116812),(125,1135020364050055227),(126,7896048723000072126550),(127,8892294512816187121750),(137,7121285483450149871763),(138,1135040161366630486),(141,121508115734677),(144,74962329589740518540951614),(151,84672462856327),(168,2028404386284037923462673126735878),(169,23757471843),(170,126456052375686),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,1139544861445988557),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,1139536065151566024),(187,9187564041576979726537),(190,106115154387089),(192,100066833784966),(193,9150454359204419666040),(194,37178933357983199677308966),(196,103366643654795),(197,8929093430319905046642),(199,8560329705973257412745),(205,8597119583838369095820),(213,102266125508746),(214,1135043458492719232),(218,1067478468093370536),(224,4612231017210392879163),(225,132506252443793),(231,122105197422654854925770786),(232,76473745654671270527910088),(233,139104060121269),(234,14094516411),(235,1085497268072161425),(239,123616834470152191827386402),(240,8929174494011672633458),(253,4058531420036948869134),(254,1121521666642018508),(256,11289920815357093109778),(257,1080990366889271354),(260,842273747041968275),(263,837769598330101906),(264,1089971177462849682),(265,57128644883333043824279686),(267,7453178230496528367648),(280,265742617940377622),(281,1008889889078911009),(283,1085489020795486384),(286,1121521666642018461),(304,76473745654671270527770769),(305,38690090848697359412887599),(306,12953550897),(307,864776900026572833),(308,8892380107599735521449),(309,7896075755594160406614),(310,1121521666642116753),(311,819741454247182390),(313,516155),(320,1121528813466951794),(321,9335169527060830625945),(343,1139514620849135674),(345,1089977221353717857),(348,8265069165717538734161),(351,139101174423733),(352,1135039062660710570),(355,1139547610225057937),(369,76473745672688417816322255),(377,7084391982655930638369),(378,436896997912944662),(380,12550545547),(382,1080983221070987393),(383,63475173277808086433841299),(385,119309226336310),(386,702645114417717281),(390,139104932995265),(391,355820107844632593),(393,927824546031067274),(402,9150449850655983337601),(404,12282183827),(408,1013425378637856907),(414,495447091603677254),(415,37480722217142522764345388),(418,1090001416717254861),(419,100615448510550),(424,125359426863261),(426,1089992070465749194),(427,495439944778072134),(428,914291202865094670),(429,495439944778039310),(430,495439394686681102),(431,1080977722908475521),(433,1026944424327389391),(438,1135043461982617789),(439,1139516821147631786),(444,6862891440529069260833),(445,70376932360254),(446,1026937277300465809),(447,576527830096666686),(454,1089955231725305970),(463,1080987069898670224),(464,1008923428546789520),(467,1094492920508293259),(480,132505043869838),(487,56826155056903920744022156),(489,15167864971),(490,48384350765126),(491,76473708765682324488224968),(492,48384350666774),(493,47834259308566),(494,14564319433),(495,9150449851754151936057),(496,113809789468807),(497,1695883),(498,138555110064257),(499,12617998475),(500,118207634554904),(501,896316391606640786),(509,544988886527975456),(512,1026940026482163865),(516,139103523578010),(520,65289927305010855409795206),(525,9335169526510806311126),(526,73148424815413553627054292),(531,76473745654662473696542925),(533,14765670539),(536,1139547057717338269),(539,1121528813467476097),(541,9150675058121249792105),(549,125359158263965),(551,132504104665233),(554,73148129626917696531210319),(559,1139536064882999453),(561,5111781300645142238344178762965024),(562,544997684567400496),(563,8486322008206566809616),(565,86321931640974),(566,576514084792107088),(567,68010047157495888950247560),(568,576514084792107040),(569,576514084792041504),(570,576514084523606048),(577,7600923328665922953231),(578,38690238422629056153649181),(580,1859799),(581,136355885326525),(588,1085495068646301872),(591,47153494035810483368894497),(599,9335169527061703000269),(600,20771641885501191638727450233615540258),(601,4722803379867624931353),(602,139104395927753),(611,1117024664621465768),(612,1080992019110232232),(613,1117020816129196200),(614,131957033476281),(625,12550815883),(626,6973707030560253329543),(627,14765645971),(633,1121521666105114777),(636,563013182924111934),(637,76473561092630749182853276),(646,4722659247634904252433),(647,9150512881256066572303),(661,4612235524110098907218),(663,127007955288150),(664,4501523521823851372599),(669,4464404830053214715921),(671,1491007),(672,12550848575),(677,1085494517682217105),(678,1116991675178483832),(679,8265069192107898028065),(686,1117027414004367540),(687,1139547061408506029),(688,9187568545176607203542),(689,9335147008512400974026),(690,1035945575932084363),(703,896269658066968598),(711,1139544861982597307),(712,3800425643785434095641),(715,13960339598),(724,136902151209143),(726,12282183815),(727,1286294),(730,7895909072372920229905),(736,76169411027718040785748122),(739,136902151151773),(742,113260033605770),(744,68727060938811),(745,819740352722198582),(746,65289816381322892860866696),(747,1089996469250498713),(751,138551418609792),(758,14351864145614343323654),(759,8486466158039661658246),(760,3800470679781707800623),(761,1008919573678522415),(762,113812004118673),(763,1080977169931051089),(764,3285347),(765,1026934527917342874),(767,1035908187906162790),(768,14315123807345938333762),(769,14942313105852063088706),(770,33249260347934903160397866),(771,1089951383434608754),(772,65289816507438526236926088),(773,1139547611097333961),(774,1080944184179867760),(775,702641815480746012),(776,1116972981198831736),(777,8486430085806564032559),(779,76473745663681218024734920),(780,9187505493132019638479),(781,508960089509019662),(782,126457662529583),(783,15838961803),(784,12617998490),(787,16175087821),(788,8154023897061214609437),(803,684627416971264024),(817,6715263404610951700495),(831,138554573062273),(833,544999333096251417),(834,837749804301860922),(835,1135039063399211201),(836,118209513709706),(837,1121528812259319953),(838,1117027414004408500),(839,1022377595532795942),(840,125903880405126),(841,76472970675220451356410024),(843,7896026202252887867535),(845,4612194960923368480800),(846,436896998114123801),(847,1135006073687965820),(855,133056008208589),(856,14765605051),(858,927843786075037774),(860,626472622171585122908642083016),(861,1135039055748030576),(877,8265105217604838694970),(912,1116992773347090489),(943,1080969473349263407),(944,1085492869623152855),(945,131956832059503),(946,125359158403281),(947,113813011112078),(948,16108011631),(949,133055269789835),(950,4722803382616336891921),(951,9150621011627119288416),(952,9150621011629736509529),(953,614090802635468669987398058016),(954,113813211979918),(955,118211392782471),(956,6309281903255759478798),(957,12886392895),(958,67705232969259177191153689),(959,576527830096863294),(960,544971292731129894),(961,1049465170840576134),(962,13892763783),(963,1026940026280878283),(965,4464621008333423632416),(966,10537296014),(967,8855301932278463569979),(968,14765695123),(969,10268819591),(970,12282110087),(971,12886425663),(972,8892375604000980631728),(973,132506319282349),(974,1094477525801844870),(975,9335169527061703049402),(976,34156212980577554080808998),(977,129757540204716),(978,139104596893867),(979,127007485706375),(980,995401079087431744),(981,139104396050640),(982,1085497268139466959),(983,9335043399328464060556),(984,125359426863258),(985,851266649557827642),(986,9334921798839721664636),(987,9187491964736656015496),(988,12885426239),(989,132506252411087),(990,14429659278),(991,14429667481),(992,563003285641371677),(993,84672663699510),(994,963850593868234838),(995,72846488431801645016768544),(996,4722659249834732945440),(997,132504104657065),(998,132506252411081),(999,837755852756664378),(1000,8264992611671437213754),(1001,16913006721),(1002,86322065752122),(1003,1134987379708313724),(1004,864771402066083904),(1005,1008886590141939808),(1006,9298010295745849467036),(1007,954879131560116373),(1008,1026944424931369167),(1009,1139536065151566031),(1010,1040449725382910154),(1011,15167873163),(1012,1139536065151492249),(1013,1139536065151606984),(1014,12953493680),(1015,139102986444973),(1016,8264798949191549976654),(1017,463901001410535438),(1018,517946396499173398),(1019,833200019615301654),(1020,74962256122560483807133840),(1021,139104395993289),(1022,9150454358654328406168),(1023,7822338331537795268742),(1024,1085497816351514805),(1025,134703127953589),(1026,136905372475561),(1027,16980418780),(1028,623984044792762612013450477615),(1029,626472622208433566263493066932),(1030,819735405792378934),(1031,869295343665315976),(1032,9150548936445525671993),(1033,139103523545288),(1034,9150593984536427307062),(1035,1139540461050364085),(1036,13892796555),(1037,13893066891),(1038,8301854572422441320502),(1039,614087779804550414239657631808),(1040,1094504467326779569),(1041,9335047907877907153050),(1042,963869287847886934),(1043,10336018579),(1044,16980418748),(1045,12550611091),(1046,103366643761291),(1047,869297544769192109),(1048,1139516821147631770),(1049,139101174456504),(1050,12550586510),(1051,118211057508499),(1052,864771402401169472),(1053,968379483135492160),(1054,554655170097831386628082507790),(1055,133606502359210),(1056,133605428469947),(1057,1116977929001156728),(1058,1026919682631098536),(1060,136355549544577),(1061,138555109933185),(1062,136355549806721),(1063,136354475802753),(1064,1117015865105063990),(1065,132504104575133),(1066,139104395731117),(1067,121508719665298),(1068,68917073707744516361486534),(1069,8154433764214355206280),(1070,1013416031312617608),(1071,1089988770118361227),(1072,1134992872366907451),(1073,8929061886975671803965),(1074,106115422855322),(1075,927847083804196911),(1076,113262583472192),(1077,139102315061402),(1078,9335079446271116304584),(1079,927821796849270862),(1080,1117019166458519654),(1081,9150670557827942449320),(1082,1117018616703426774),(1083,8892357563211104788625),(1084,4464548950739855573017),(1085,16980074653),(1086,13557538989),(1087,1085492869623087313),(1088,133605428011155),(1089,3210012722792375828505),(1090,563016481593032760),(1091,1040445877024596103),(1092,4611978786491785805853),(1093,1116994424628682904),(1094,517946946456313882),(1095,117661636952203),(1096,16242229475),(1097,139104597450972),(1098,10537320595),(1099,9298010295746184970396),(1100,1026942225639629000),(1101,7651246166),(1102,1135032464853033114),(1103,102816753819802),(1104,1532046),(1105,13893157006),(1106,4243030392569378160662),(1107,963881383482187891),(1108,1049409090042626104),(1109,4169450602749730758703),(1110,72846488503903778604712080),(1111,106115422945461),(1112,55616786497414924738887814),(1113,38690090632493787752112145),(1114,16711041110),(1115,8053997654),(1116,131955220668463),(1117,1085492869623152852),(1118,508960090112655377),(1119,1286286),(1120,76472158959926164293804079),(1121,123155705282656),(1122,4464503913093844484121),(1123,9298249001915302977622),(1124,41210408780411559450621062945066942496),(1125,9298167931629888307354),(1126,6973445756352803045408),(1127,596757224307512972147276840992),(1128,1089984921760546951),(1129,8929151952371149299727),(1130,76473708761178724860797097),(1132,16710811702),(1133,1139534965371388093),(1134,1089973374069727248),(1135,614073271218727776875710906400),(1136,14765670587),(1137,1400971),(1138,44131105699797613446176793),(1139,70376932360251),(1140,1085492868750647503),(1141,1876154),(1142,544971292731113504),(1143,33249260347934903093248014),(1144,1035941176878686272),(1145,74962293182703810289180872),(1146,1008923977161121878),(1147,14161232019),(1148,1089988771796639898),(1149,139104396001450),(1150,14429937811),(1151,3837386685927263756335),(1152,38689795687284129957158959),(1153,596758433823993266230007300240),(1154,517946396499173414),(1155,2040035),(1156,1859767),(1157,1139536064144818376),(1158,1187979),(1159,14765482123),(1160,125359426871496),(1161,120960373448851),(1162,139104060407989),(1163,563017031013376062),(1164,8486466158589753508040),(1165,1103514963975757970),(1166,9335147001364501561498),(1167,1085497268072218825),(1168,56826413369817163855487014),(1169,6973445756352802979872),(1170,12550815914),(1171,6309281904905026920462),(1172,9298276038911934242894),(1173,125359426830543),(1174,1085491220020134095),(1175,6789199049178161004692),(1176,123709555286161),(1177,14094557338),(1178,13892788359),(1179,5132063721132262601131476099940506),(1180,9298240007367478976682),(1181,1139544860908855483),(1182,1802379),(1183,1080943079768596527),(1184,12685099179),(1185,10335953035),(1186,810742502202146832),(1187,1103507265045233832),(1188,15101264077),(1189,133605092835482),(1190,76473450448213247631392937),(1191,15101214925),(1192,7084252354570109820987),(1193,8855486620551492485288),(1194,74962293209726508034818248),(1195,1117016417008984216),(1196,1103507267595632840),(1197,1026944424662982860),(1198,7084401006900703273116),(1199,1121521666642092236),(1200,13892763787),(1201,1139544860908789941),(1202,14094540954),(1203,131956429291649),(1204,13960339654),(1205,4340792216068984735397028978540558),(1206,1062960575217500298),(1207,44131105699797614385815567),(1208,1094477526070542490),(1209,12953518253),(1210,15101296841),(1211,3800385093794521276433),(1212,139104060383445),(1213,120960843423946),(1214,1117005970171502670),(1215,16175112241),(1216,139104395796656),(1217,1139547611231781084),(1218,954875282531164297),(1219,1135039059975954544),(1220,117659958689855),(1221,1135043453794582643),(1222,123709555384477),(1223,16980222106),(1224,599210131843968952554242834449),(1225,553978492321464352),(1226,4538335941879778246681),(1227,139104597319868),(1228,123709823754385),(1229,125909115338881),(1230,4464404833902378024992),(1231,12617998514),(1232,123709421101171),(1233,1022428728394137754),(1234,124808664146098),(1235,1085497268139204777),(1236,103366643826845),(1237,1026944424662892697),(1238,134702725243050),(1239,1089984372004577358),(1240,120960239394955),(1241,6530642833789474390030),(1243,1139543212044034234),(1244,1008911879848984609),(1245,8117513208832459399238),(1246,508966138500882511),(1247,508960090381475872),(1248,15839543503),(1249,86321730297995),(1250,680091928083611711),(1252,792713258406576143),(1253,13892821137),(1254,1094477526070411403),(1255,72846488431829688402452620),(1256,76169927396920719559073873),(1257,106115221495953),(1258,139104395993295),(1259,1085493969134731471),(1260,139101174431901),(1261,4722929486155286315037),(1262,134706416558269),(1263,1139543211641577683),(1264,106115422945437),(1265,1117024662808698958),(1266,120960708993171),(1267,544997684231815238),(1268,1466515),(1269,113809789468811),(1270,3578961118364319547417),(1271,594278926303804300747912888367),(1272,4464575989931483717654),(1273,702640713217089569),(1274,6936818045460759527558),(1275,1117015866715676750),(1276,4722875449008146145360),(1277,436896997308817433),(1278,4464580493531110973495),(1279,114363102478471),(1280,133604220297363),(1281,16175112400),(1282,4722911482202070376473),(1283,9150593965844059193473),(1284,10402349102),(1285,120956816359563),(1286,463918595744325646),(1287,128106058088617),(1288,100067437764751),(1289,1085491219147604103),(1290,106114483200145),(1291,133606166577322),(1292,1089975025887764631),(1293,1035951072483483750),(1294,8117522241875204046988),(1295,1035945575999725773),(1296,74962293155662968319778945),(1297,136902151110809),(1298,123708816728209),(1299,544999334170386520),(1300,84672664182919),(1301,4722659249833927507985),(1302,4169428084752130891850),(1303,9187505471138766872729),(1304,12482764855),(1305,139104530301141),(1306,837769594638655542),(1307,702645111263445025),(1308,132504104689837),(1309,1139544861982859477),(1310,1139544312227045589),(1311,596758433233332586776451547168),(1312,124258774278283),(1313,15101239504),(1314,1117024664419311718),(1315,869297544366366874),(1316,106115422896285),(1317,1135043461780562040),(1318,1139547610761887961),(1319,1139540462862344379),(1320,4722875425365692899360),(1321,1540283),(1323,12282175630),(1324,12952510513),(1325,136901412306998),(1326,72541231463183470092697712),(1327,8744333213820420685904),(1328,100615448510510),(1329,139102516641946),(1330,1139544311153000629),(1331,9150233649832362909775),(1332,1135039062660997324),(1333,549501283456376894),(1334,1139544312226742453),(1335,1026931779137937562),(1336,14429593735),(1337,9335174027361922941128),(1338,1139543762806513837),(1339,16980394189),(1340,1035941176476033082),(1341,76473487157030168680571050),(1342,139104395952309),(1343,9335169527061367455956),(1344,106115490046105),(1345,8117544759873340907660),(1346,851282596503937159),(1347,436899747295928349),(1348,8929070911221921120426),(1349,1139540462862213293),(1350,1532054),(1351,9335169527061367455961),(1353,132504104698001),(1354,1026944424931295389),(1355,72846340947973834312122568),(1356,16980386008),(1357,132506990485703),(1358,132506990485680),(1359,1085495067505336465),(1360,133606502359242),(1361,14765670557),(1362,9335047908427663057074),(1363,136355885252787),(1364,1139516821147566234),(1365,8929066404872709161106),(1366,3579064714900315496473),(1367,68916778546300497022845068),(1368,139102986281117),(1369,14564368591),(1370,64684505060910222651138134),(1371,102816485294234),(1372,864788446711185552),(1373,133605428486346),(1374,9335137996365880893652),(1375,626470808303217832652583919825),(1376,9335079445721964552407),(1377,12550643854),(1378,1139544862318100653),(1379,596758433824042806924681740417),(1380,76473745663681218561597640),(1381,13892796561),(1382,9298249016216001364175),(1383,14765605011),(1384,34760712756848120325087279),(1385,8486479672687237652682),(1386,103366643605651),(1387,106115490046133),(1388,819754099772031030),(1389,1139540463198052540),(1390,139104597057709),(1391,16443416783),(1392,1089992070465708237),(1393,563016481593065532),(1394,139104597016733),(1395,8265069192108703334433),(1396,1139543212178481356),(1397,7932942210597533524001),(1398,14564368538),(1399,1085497268072095913),(1400,9003105585495996055699),(1401,103366643761309),(1402,123709823770769),(1403,106114684625049),(1404,927841586246377526),(1405,106114214731921),(1406,106115490029721),(1407,106115020071065),(1408,106115221594269),(1409,9150512902143969075257),(1410,7121294492848293650486),(1411,810742502202245148),(1412,139102986313901),(1413,436896997308571670),(1414,1139543210836074669),(1415,66498447057536491931697290),(1416,869296444452053046),(1417,1139536064144801946),(1418,1085481323207401670),(1419,4722659249833994739744),(1420,8265082710607321956496),(1421,9298023808193931870364),(1422,8265109701964690702432),(1423,98416425255046),(1424,1026944973747601547),(1425,1761427),(1426,8892168412026620747834),(1427,73147133372170714242826386),(1428,83570467921944),(1429,41210408780411559450621062945066844192),(1430,15168299178),(1431,4058752127206894788655),(1432,4868253717376874633415327058616358),(1433,73146911988722181250105483),(1435,14161174670),(1436,16980197533),(1437,1008923974476701785),(1438,1089988771460898955),(1439,963870386017198219),(1440,1089992620221554834),(1441,8486511180284925698087),(1442,8264830478787793731680),(1443,8412728729037776216221),(1445,127007553347719),(1446,38688024583653881232490513),(1447,9335174022963675209935),(1448,3800466176182080364561),(1449,10537255051),(1450,4722875446807444709393),(1451,508960090113040416),(1452,15101173914),(1453,12550643862),(1454,132506319167658),(1455,6530917578106762289190),(1456,594280739692173395134704599054),(1457,12617998506),(1458,118210050629785),(1459,6863008549519725232191),(1460,1253523),(1461,14429692051),(1462,837768498281513018),(1463,1139534413400842421),(1464,9335169527061367193780),(1465,102816619511955),(1466,864790096045736000),(1467,864793943195304000),(1468,1135030265225158734),(1469,7084400972808057208860),(1470,8486466149785069477952),(1471,1094480267869478976),(1472,1008891537675518010),(1473,1013428676367556761),(1474,139104396050608),(1475,16712089827),(1476,1139544861244334261),(1477,837754752641056826),(1478,1013422628717961364),(1479,9187505475537685807239),(1480,6309142291667310993422),(1481,864790096045735999),(1482,118210855911559),(1483,7600864787373694730374),(1484,614073271218727776875576688687),(1485,136902151110825),(1486,9298248963432396005392),(1487,1026944424327389329),(1488,1139547611231781052),(1489,9335169527061702738093),(1490,53199082445646305766228104),(1491,1139540463399272636),(1492,14765236363),(1493,4722875446807511826479),(1494,563016481593212990),(1495,139100771664029),(1496,1139516821147680944),(1497,1121528814205984944),(1498,1139547610761617589),(1499,8892357587952868196564),(1500,76473745654666872280023256),(1501,139104597450940),(1502,9335151512112900833489),(1503,864793391291850816),(1504,120960373448861),(1505,83568856842286),(1506,132506252288153),(1507,1499283),(1508,84122774093878),(1509,1117015867252736089),(1510,1121528814205788361),(1511,837753101829955608),(1512,1080981022584717456),(1513,124258706997386),(1514,7896134288640320413774),(1515,8929233021562488823895),(1516,136902151209113),(1517,864776349868408896),(1518,963875885588070463),(1519,14094123101),(1520,8892199938323725557814),(1521,8855364996965891448886),(1522,4169432588351288246319),(1523,7121262966551994310710),(1524,125359426347162),(1525,1026944424528707788),(1526,68917073707745064103805096),(1527,9335137994166387581104),(1528,1026944424931434711),(1529,38688024552121536008626193),(1530,10268844167),(1531,5792962266562240233496),(1532,8855473083357954695207),(1533,463919145969926223),(1534,544988887132012576),(1535,508942495779250208),(1536,4612235521360111607837),(1537,76473708689116732239569096),(1538,125358218363022),(1539,1026944424058937486),(1540,1139544861445783740),(1541,1026919682966642856),(1542,8855450582408893153424),(1543,549505682375450686),(1544,106115154485405),(1545,4612231017210392829981),(1546,1049399193229869094),(1547,1139543211976958139),(1548,1139543211641413819),(1549,12282208403),(1550,16175112368),(1551,9298194954321929101383),(1552,1026944424058912921),(1553,680096875953184838),(1554,7084252339176946802713),(1555,544999333096521784),(1556,100616790794378),(1557,2914864813214439653390),(1558,12282183833),(1559,139104060448956),(1560,8855446047466539458593),(1561,139103321989293),(1562,124806650757288),(1563,9298249016208954138736),(1564,9150404784419448447030),(1565,5050924178592472893719550153392296),(1566,4612231017210057261081),(1567,9297843626821280489496),(1568,1035945575999725768),(1569,74962440810706743057875151),(1570,1139513522210095258),(1571,100065759191064),(1572,810742502202212376),(1573,594278923167425398325121507360),(1574,4722659249834531618863),(1575,927840490828922958),(1576,8486430115490425069607),(1577,549472143847800858),(1578,8486466157489234174016),(1579,1135040161366761595),(1580,58337533795946528882434106),(1581,1139535513248047272),(1582,1139543212178342076),(1583,1008905284121591904),(1584,47153494062834282639663137),(1585,702645114417979425),(1586,9335137993614752719025),(1587,139104395788476),(1588,1035926881885814886),(1589,4169401060405050613789),(1590,139101174407321),(1591,549472143847866394),(1592,6309281903255759478822),(1593,36573806464468972835561497),(1594,10335936647),(1595,131953543487632),(1597,1035952173472145594),(1598,1135040162172682445),(1599,8302030247994227081244),(1600,70376462598203),(1601,9150688561780017922200),(1602,106115489964177),(1603,16980386000),(1604,623994927707701334441653354552),(1605,7895913608963064643670),(1606,12617998493),(1607,846779546430816403),(1608,70377133686843),(1609,10537345171),(1610,10537279627),(1611,13960339591),(1612,12953542813),(1613,5111766447781267970823187885375538),(1614,76171477310785256680177726),(1615,396364600662482969),(1616,132506252337287),(1617,5030567478077582751586912049791008),(1618,4612230989720387510304),(1619,1085497267669303441),(1621,8117513208832459399182),(1622,132505044361386),(1623,16174915754),(1624,132506319298733),(1625,8412728726288996737169),(1626,1026944424595398801),(1627,1026944420635943057),(1628,9297996781647895527547),(1629,8966081495708430155833),(1630,7896075762190894997590),(1631,7896075755043331186774),(1632,1035951623716331725),(1633,133605024907350),(1634,1085495067035623600),(1635,8412728726838752960665),(1636,1139543212379472041),(1637,1026944424864219289),(1638,138554706968699),(1639,133057082081485),(1640,111611772813446),(1641,463919145969901590),(1642,139104395854000),(1643,1085495068377850032),(1644,106115422855313),(1645,644071377401937999),(1646,1121528813669064924),(1647,16980418785),(1648,1026944424863801489),(1649,5030567478077582940749641271443488),(1650,1139543212379611305),(1651,8855473044873370263623),(1652,1139531664621772981),(1653,1139543209292464297),(1654,74962330049162661013184601),(1655,7600761203479598972961),(1656,9150422813660022513722),(1657,1085495067438227601),(1658,125359493865658),(1659,1089973374606598168),(1660,1085492869623161041),(1661,4612203964823819755546),(1662,7895891089862395871265),(1663,9298239976027773534337),(1664,54408008319310178454085665),(1665,833229156942012454),(1666,139101174341777),(1667,9298275991627162722397),(1668,9298122867041077305433),(1669,136902151053457),(1670,8855139800492855271457),(1671,1139543212044009644),(1672,842273747645841542),(1673,7600743172038122463310),(1674,8929151952371149709393),(1675,995365892903272480),(1676,3800421136337515962385),(1677,1080994214576455824),(1678,125359426830536),(1679,1089988770051088470),(1680,47153715432770366409023521),(1681,1017924576259162246),(1682,9297969755651815989363),(1683,8855121781696299016225),(1684,869297544769216688),(1685,16107626607),(1686,1085492869623152793),(1687,8264848490437457002592),(1688,8855401009271242760281),(1689,13892821131),(1690,12483657899),(1691,74961665921321318558793817),(1692,594273484292761450571536777249),(1693,9150598488137800417432),(1694,614090803336724210853124178064),(1695,1085492869623111889),(1696,1135033563760001135),(1697,8929215034653381017714),(1698,8929061900173704495227),(1699,1035930177131929702),(1700,1089997566144110694),(1701,1089994267609227360),(1702,15101264029),(1703,1139541011410165914),(1704,1080966173405634672),(1705,1090003063702249584),(1706,9150666047630171045977),(1707,1116994970424639603),(1708,1117025760978100344),(1709,9150593984536695742522),(1710,1117024664419237999),(1711,623996740321928747607938793624),(1712,4464621008332886638617),(1713,4868253719796054703968757376999456),(1714,918831641232777354),(1717,7084387477404552478753),(1718,1080980472493310064),(1719,1135039062660997267),(1720,8928737604159712722976),(1721,1085491220087177392),(1725,941322697374924888),(1726,576527830096527407),(1727,549501283456237615),(1728,576527827814826031),(1729,136905438937190),(1730,1089955232597753970),(1732,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5840af81630649 0x111450989b1159e 0xd7c01a884f070a 0xbc201ac7d30666) (w 0xcae6b685e90de6 0x2b1a1afc2eb15d1 0x259c34587d309d2 0x106623e884f006a)) (q (w 0xd41c4838712cd 0x1f4c3058812806b 0x259c4cd884f006a 0x106422280350832) (w 0x1c4201ac0350fa6 0x106601a86ed0bd6 0x213c3e9858d0f55 0x17ac31b45e592ce))) (q (q (w 0x106401a805d0906 0x1d9428b8a4c8907 0x213c4b387d31336 0xe3c574460b8bca) (w 0x266c2f289670fa6 0xd4313839a871f 0xd2c5d9889112ce 0xe3c1d0839b0c2e)) (q (w 0x213c01a87d30c16 0xc644cd876512ce 0x25e445d438f8bca 0x1f4c1778ae88bcb) (w 0xe3a305c38f0716 0x201c3e9461790fe 0x1a2c30586168d17 0x1afa305c38f08ee)))) (q (q (q (w 0xd7a30bc64f016a 0xf7a1afc7d305de 0xa1444643df8e42 0x5a40b683248d17) (w 0x115c257432582de 0x1f4c1928ae90e43 0x1fac4494789871e 0x1f4c3d584930b26)) (q (w 0xe3c3c484130c16 0x16fc0db88448b27 0x335441f8a7d0976 0x12d435c84e90f56) (w 0xc943e9835f0c16 0xe3c2c985250502 0xd7e1c787d3088a 0x1c5a2c9cb9f08f9))) (q (q (w 0x182e01a86ed0bd2 0x101427789830d5d 0x2124206832b08ae 0xd7c3e9838f05fa) (w 0xcae22d847a85fb 0x259c17e8a990fa5 0xe3e498817086bf 0x38a206c5591711)) (q (w 0x1f340b840b18162 0x2e14251887282e3 0x6cc0b28b0911f6 0x13a453e8adb0562) (w 0xcac22288e1176e 0xbf43e9884f064a 0x6dc05689028d5f 0x16fc2ab82b1161a))))) (q (q (q (q (w 0xd43e985b9122a 0x10b447080f709d2 0x2832056c7d30852 0x15a447a8a1b0906) (w 0x1724241c0470ad6 0x1e260d28b628d73 0x1eac1b583950d71 0x266c0568813097e)) (q (w 0x2b63e9884f06be 0x1ae63e984e906bd 0x12dc5398ac9199d 0x1f4c4cd884f097e) (w 0x211e48384d68f9b 0x146c1b580c30905 0x155c4cd835f0b92 0x1f3442787d30b72))) (q (q (w 0x120e35c835f015a 0x1ae42418421108d 0x28ea056c84f015a 0x125c5db44838aae) (w 0x1f4c22284830b72 0x1ae41af80ad05fa 0x1ae622285b88907 0x111435789df176d)) (q (w 0xbf41af8483064a 0x742056c0ad0fa6 0x2ef42cc41d189d2 0x156423c85bd043a) (w 0x1c4c5dc897c864b 0x2b43058419006a 0x106201ac7d305fa 0x1f4c0568035088a)))) (q (q (q (w 0x1e42056c37b006b 0x29ca17ec2f11026 0x15ac50f84e9179a 0xb8a1afc5691406) (w 0x53423942e3892e 0x201c3978639086a 0x11ca20cc0350de6 0xe044094483806a)) (q (w 0xdac1c483850832 0x182e3bd80468833 0xd7c20c82e31125 0xd7e38981d085c7) (w 0x1b0c37682bb06f5 0x106601a82e30ada 0xb8c20c861d0d51 0x31440e244198ad2))) (q (q (w 0x67c4c081cd0d52 0x1b0c15d88fb06be 0x15b448385cb0dda 0xb8e20c856905c6) (w 0x24421afc5db0e39 0xe4c48844198e46 0x32ea357c7230c73 0x514239477b8ae6)) (q (w 0x10d4391844b0cde 0x1bba3c8c5eb05ce 0x16d614882990b6a 0x4ec3778afd0ca5) (w 0x17640d647cd8282 0x1cb416c824b0e56 0x44000801d03e2 0x70c057847e835b)))))) (q (q (q (q (q (w 0x194c09f871f072e 0xa54412866f04a6 0x336454987ed05b2 0x70a057c1ad03e2) (w 0x1c7c125c3971ae6 0x1f4e05786ef0296 0x2fd464a882b0f89 0x2fd417c87c4908f)) (q (w 0x194c0d682f99056 0x32323e9c7d31093 0x6b43e980ff0532 0x52c423865281ff) (w 0x4f442441ad8e3e 0x2bc37780ff0cde 0x176c46c8014815f 0x7407fc2290e5a))) (q (q (w 0x7605787270002 0x743e9c29114a5 0x26435789129093 0x19c02b87c50112) (w 0x65c09a81331286 0x4fc38f8b9b12ae 0x194c16b82950cde 0x20940f582d904a6)) (q (w 0x1abe00e8cd91092 0x15c3e280670101 0x255c35781070206 0x19bc329813f0e3e) (w 0xb6414a8253032e 0x20940f58b9b05ae 0x7600e8cd91092 0x4409e82f90ca5)))) (q (q (q (w 0x2e62040c01d0dde 0x1f1456a86ab04fe 0x19c1a3895f03b6 0x2d6c5128cb50d56) (w 0x1c8c65b8ac31286 0x4401a80af0e4e 0x204337801d0dde 0x44040866f01ea)) (q (w 0x20433781ad003a 0x7600e80110dde 0x50c337846b1915 0x7438f8cfd0c6a) (w 0x2be14a827a8103 0x1040218c2d0002 0x19bc64980810f8a 0x18d40a686ef0286))) (q (q (w 0x20600e871f19fa 0x440781191501 0x4cc09b80f50032 0x1bbc3378081017a) (w 0x1c7c0a6814319fa 0x2040c01d0c6a 0x6407a801110ba 0x20405e81370266)) (q (w 0x6b66c0870e8233 0x6442e810b0001 0x1bbc05e81370266 0x18d408c866f0282) (w 0x2b0a08cc081003a 0x9aa17cc0f518ea 0x1cac00a88250bc2 0xb542d4824704d7))))) (q (q (q (q (w 0xbe40008c1105ae 0x4ec33781470dde 0x7431a81190ca6 0x32f412380208d5f) (w 0x41a381370d5e 0x4ec377866f05f2 0xc08c8653028e 0x52010c01d0c6a)) (q (w 0xaac07f41198ada 0x2174329813b0cde 0x1c9c040801d0c6a 0x91c16c81930f96) (w 0x15b41f285de81ff 0x19bc09d865300f2 0x18d407f8cbd0026 0x9aa009c081003a))) (q (q (w 0xb542d48247048a 0x19ba009c01305ae 0x194c605813b15e6 0x18d43918257049e) (w 0x6440098001003a 0x1f1203cc2d705aa 0x4010882b105a 0x4c39187fd1816)) (q (w 0x1e416b82d50322 0x4cc05480d480f3 0x9343e6866f01fa 0x7431a82d500f2) (w 0x1e600980010042 0x1f144d5810716b1 0x4ec329882b1706 0x16d4149866f104a)))) (q (q (q (w 0x4c0008079052a 0x20400e86350e46 0x2a5469640138042 0x3745054079978a) (w 0x4cc3e28d4d18fe 0x194c33780fd1056 0x4437781470282 0x18d404080210026)) (q (w 0x540004013803a 0x3d4541401d8022 0x11f42f0834d003a 0x105c4d58c7f0e56) (w 0x1c8c03c87271a9a 0x30b4000401d8222 0x20621a86b08043 0x20405780130905))) (q (q (w 0x10c022870f06e6 0x18d405e87c500da 0x20ac4238133026a 0x7600e871f0042) (w 0xd1c540824909c9 0x3c400880010f8a 0x7600e80f501e6 0x862ca822104b5)) (q (w 0x2aba040c29d1569 0x12ec29040fd80ee 0x446053812481ff 0x11ca092c03508e1) (w 0xc6405842478026 0x7432940b185ce 0x59c0b581f48493 0x9ae1bb847283eb))))))) (q (q (q (q (q (q (w 0x209214ec0230611 0x264a17cc2910526 0x2caa18cc62104fe 0xbe416a43478026) (w 0x2284000448383d6 0x4c5ff44e580b2 0x120e24182d88b53 0x1fca2dac2970e59)) (q (w 0x1aac36286ef03b6 0x120e27280010906 0xd42ed85b505a9 0x1394241896a8b6b) (w 0x14044c486c502f6 0x166c1bd44838d56 0x1aac280898909cb 0x120c392856f0e52))) (q (q (w 0x10222dac0010b6a 0x16d439685df8216 0x1aaa2dac0010e46 0x204418c46af9afe) (w 0xb14357810b0ad2 0x439289890026 0xc6441986ee8633 0x16d438f80010906)) (q (w 0x1abe08a837a8633 0x16d438f85e70632 0x1aac28089890ade 0x92218cc4830e4a) (w 0x842124c66f0472 0x10544984483813e 0x1f3667087eb0b6b 0xc6411a85a90d55)))) (q (q (q (w 0x203e14b8a528b53 0x16a600085a90dde 0x5ec392856f0d5d 0x1aac28089890d8a) (w 0x1abe2d4872d0bb6 0x1aac28089890389 0x248436241c58d5e 0x418c82351312)) (q (w 0x9940e2819f0d5e 0x8bc0598a8c838b 0x411a89890d8a 0x2eb439442658632) (w 0x9940bd87250ade 0xb4417c8b9b0e56 0x26243628001038a 0x1cb418c86ab0a02))) (q (q (w 0x2ffc37741c58b52 0x1aac18c8235038a 0x241c26c41c58026 0xa6c4d685ba84cb) (w 0x1bbc40888888633 0x1bba2d4c57d0026 0x9fc0e68035059a 0x20945448cc915de)) (q (w 0x2624009831914f6 0x1c9c27480011122 0x7cc4c04319838a 0x204451f8ba70186) (w 0x1c8c00988250ab2 0xf3437780351312 0x1c9c27485bb0b7e 0x15a45b846af838a))))) (q (q (q (q (w 0x248c448816709d2 0x73437780350026 0x209414d86ae9057 0x20ac66446af8002) (w 0x71439389890d5e 0x418c81a51122 0x20ae251851a8633 0x86c62284231349)) (q (w 0xa5c527858f16e2 0x42748319061a 0x1c9a18cc1c50e4e 0x108e44881c51056) (w 0x15a40fc8c9b0e55 0x120439484d104ee 0x418c81151122 0x20ae11f8c268e53))) (q (q (w 0x19bc57f86531796 0x194e2be871f087e 0x11ca416c3850359 0x1764416871f0ca6) (w 0x4543968013118e 0x1ca4211852f06d6 0x1c9c35589890d8a 0x108e18c8891038a)) (q (w 0x6942688aef1049 0x71439384231512 0x16aa211c0011122 0x138439588c70bb2) (w 0x9fc17c8aef0ad2 0x71439380010846 0xc6408a872d1122 0x14be11d899c8847)))) (q (q (q (w 0x2cea329c53b0c69 0x8ec38f8c27003a 0x231c21186ef0d8a 0x18d200ec66f0632) (w 0x1ca600983970a1a 0x1ca438f8c010039 0x1cb435581c50e4e 0x1b1411d8035022a)) (q (w 0xc6446384230dde 0x233c01a88a8803b 0x1cac40888c7003a 0x71439389890026) (w 0x108c37780350632 0xb3c1478248803b 0x72124c013059a 0x6b200ec8910ad2))) (q (q (w 0x19ba0d6c6ab1312 0x28e21a843f0146 0xe1438f836b048d 0x91e0e28727035a) (w 0x1cb218cc3330359 0x135c27482470146 0x6b41c2871f0632 0x740e287270002)) (q (w 0x18d41308ca28147 0x16fc377827f061e 0x1c8c00980011832 0x1c9c27486ab1312) (w 0x18d20d6c19f038a 0x1114061871f0eda 0x1c3c0d684350892 0x23ec27484d70666)))))) (q (q (q (q (q (w 0x1c8c00980a3022a 0x28e00e81c50e4e 0x204c212821b126d 0x1abc48a8bb50b1e) (w 0x69426b8195104a 0x23ec2748cd50f56 0x7143938723022a 0x4561bd8001003a)) (q (w 0x141c0d6c0a31312 0xd9a123c6ab0e1e 0x9e218cc4a91422 0xc1c3e282050206) (w 0x209417c8a410632 0x146c0dd801d03da 0x40e287270a42 0x1bbc4c483468207))) (q (q (w 0x141439281030ad2 0x1c9c29081cd035a 0x91c05186ab038a 0x6b60098a3e8207) (w 0x20440d684e91911 0x12ac05189890dde 0x1c9c08184b70e56 0x12ac64441ad838a)) (q (w 0xb4c11a84b70e56 0x1c9c08184bb05f2 0x147c2748001038a 0x6ee05181c50e4e) (w 0x6b40dd85151381 0x1c9c00e82470206 0x2d7c47d401d838a 0x141408a410399aa)))) (q (q (q (w 0x2624051801d0e4a 0x10dc38f401d8d56 0xd42ec85dd0e56 0xb5427481d28147) (w 0x28c3968297022b 0xd40e287270002 0x13a45b841ad803a 0x1cb41868297035a)) (q (w 0x400e80350146 0xb4a00ec1c50e4e 0x7b4000829719d6 0x6b641281c50e4e) (w 0x7143938a390001 0x1554274858e8377 0x71439381bb035a 0x23320d6c001003a))) (q (q (w 0x30c32941bb8026 0x74e3918013147e 0x18d40e680c30a41 0x130c102c53b059e) (w 0x20440e984f505e2 0x4c2a885530e56 0x71439387230d8a 0x1bbc5ee8035003a)) (q (w 0x812123c6ab035a 0xbc426187230026 0x16ec2de834f0e46 0x8ec2de84490d56) (w 0x1bbc0dd8525116e 0x740d6803517ba 0x32ec36281c50e4e 0x6b400e8825048e))))) (q (q (q (q (w 0x6ec0b386ae8377 0x20440e941bb835a 0x2e842a986ab0e56 0x6ec14f84f7158a) (w 0x740e287270d8a 0x1bbc5ee80350002 0x130446441ad835a 0x6b439680a30026)) (q (w 0x6ee37781c50e4e 0x8040a985f90bf9 0x8ac117849d0116 0x4c444408b82f6) (w 0x20433786ef0e5a 0x6b400e81bb0ef6 0x283a040c27f0002 0x71439381bb83da))) (q (q (w 0x1504000808105f2 0x16a433740818002 0x28c0098ce283a7 0x71439381ad0e5a) (w 0x81604082d68403 0x413c80f503a5 0x262404081ad0e5a 0x81c3c4882483a7)) (q (w 0x204000801d03a6 0x81610281d38e56 0x1cb4051850506f5 0x26240e28727035a) (w 0x1c9c25d87250d56 0x22a115c205038a 0x172c3558201051a 0xb4c37788110456)))) (q (q (q (w 0x81425d81990e4a 0x74292825f0d8a 0x71439381ad0e5a 0x262404084ab0002) (w 0x8062b3801c8117 0x1414302408b8116 0x9dc0cf8cc3040b 0x74c0f38825040e)) (q (w 0x714393801d0d8a 0x7344c480810002 0x11c100808b032a 0x81444d40819312) (w 0x20941038277033e 0x1b140f681e705f2 0x714393801d0a4a 0x1aac4c481cd0002))) (q (q (w 0x22c12486ee8117 0x28c36281cd1312 0x71439381ad0e5a 0xb0c05182488117) (w 0x71439381ad0e5a 0x1e4442041d38d8a 0xdac06183970e3e 0x80631a87230a42)) (q (w 0x1c9c00081d303b2 0x22c040801d038a 0x1c8c420887e83a7 0x71439383910832) (w 0x1c9c2908001003a 0x81e0458081038a 0xb4c5e58b8f0f39 0x19bc14a8cbf0312)))))))) (q (q (q (q (q (q (q (w 0x13b42398475087e 0x1c7c290836b0a3a 0x4c0e986ef040e 0x1cb4051801d0e46) (w 0x40e28727035a 0x28aa0c4c08b0102 0x291c37782010026 0x169c21f866f0202)) (q (w 0xdec290836b08e6 0x1cb4051801d0026 0x40e28727035a 0x1414161808b0102) (w 0x17465540018d8a 0xe4420c870f075a 0x148424c879906d6 0xe5c54f40a38e46))) (q (q (w 0x1482051c0a30c6a 0x624000871f072e 0x71439380810116 0x12644bb870e835b) (w 0x1bbc0d6863503b2 0x624000871f0146 0x2040e28727003a 0x636285050116)) (q (w 0x7400085251135 0x150435e40018d56 0x644605401d84e6 0x276a040c2d705aa) (w 0x140c1bd408b8bba 0x6262748a7e8147 0xf920d6c26f0265 0x1cfc22289110826)))) (q (q (q (w 0xd20e2c47d08fe 0xdac0e241d392e6 0x100c60141c58e66 0x1b9c11d86d48403) (w 0x8ae59984e2840f 0x14d413c848b0859 0x21ca123c5670a6e 0x12a2124c16509ee)) (q (w 0x176c3bf428d8602 0xc061fc8c9e85f3 0x11c2183c4510311 0x1114666431987ea) (w 0xe46448879e868f 0x17643a982810eb1 0x2b7c44942818bb6 0xe061c088e91026))) (q (q (w 0x21c044803d00ad 0x8c567815e87f3 0x25a42cb83331362 0x10661998b208047) (w 0x108e3a1898f05e1 0xf1462b81e1161d 0x2f04537832f05e2 0x108c3a1844b199a)) (q (w 0x108e1fa8b5683c3 0x11ce3a1845f0859 0xaac37c8a510d6d 0x224c3a9812704fe) (w 0xf0c1e2808f0b86 0x1d0c22f847303c2 0x115421d850a83c3 0x29fc18384e10ea6))))) (q (q (q (q (w 0x172c2e185750ad6 0xccc38c8451007e 0x2ce407b886b0752 0x78417388f8807f) (w 0x26ea01fc03f10d6 0x3dc01f41e185ee 0x29f45928cd4807f 0x290c6a583710dc6)) (q (w 0x11e2183c36b08a2 0xdd46a586e315d2 0xbc418388dd06e6 0xc1e1b586df08a2) (w 0xcbc53b848906a9 0xabc2de443b85d6 0xc1c36c8adf0046 0x1b7c21d82f106d6))) (q (q (w 0x1a4468430788a2 0x1f544ff847b0746 0x2b7c559842f1126 0x1b7c21d82f10666) (w 0xd441cc406988a2 0x114436f843b1126 0x2724655435180d2 0xe641cd8b250052)) (q (w 0xc1c2e5811d08f6 0x1f541e480690db2 0xbc41a883c3085a 0x59c22886df0876) (w 0x11564c683988053 0x156c62e80291a89 0x2ac41a883c908aa 0x114436f843b05e2)))) (q (q (q (w 0x6543d5402980d2 0x2404023406999aa 0x173c2e184e1032b 0x1b8c2d087b30b96) (w 0xfc2cf82af00d2 0x16e41e18aa286a3 0x10ec178830706a2 0xfc2cf80290dbe)) (q (w 0x3dc531402988a2 0x114421d82f10052 0xa601f859f0dbe 0xedc04c809301cd) (w 0xcc27982590ad6 0x29fc049c2e705ca 0xeda183c2e70dbe 0x27ea1a8c2e70ad6))) (q (q (w 0x1b8435e8d4b05ee 0x16242b4856d0656 0x29fc1a883b31a3e 0xccc36c82e70b72) (w 0x21ac1838cf7085e 0x167c01482af01ee 0x49a157c451007e 0xabc2df430781ee)) (q (w 0x114418342af88a2 0x157411382af0b66 0x1d9a113c02905ce 0x11444ba43518666) (w 0xccc2b5835488ab 0x1f7c435445f85ce 0xa417380f7060e 0x156415785b308a2)))))) (q (q (q (q (q (w 0x78468f4307844e 0x24c2b4856b0dc2 0x117c36c8371060e 0x15646a284551a96) (w 0x2ac436f85cb044e 0x13a437184510052 0x2b9401f859f055e 0x352c455804683c3)) (q (w 0x1b640f087b312ea 0x13a43718b390666 0x167c01482af09c2 0x16842e78451007e) (w 0x103c20a83d68053 0x78615089a8807f 0x89e2e185271409 0xb3a157c4ad165d))) (q (q (w 0x1982183c5cf0b86 0x1ce433e813f16d2 0x8de3b28236882b 0x188a22ac76906f5) (w 0x166c32e445f87ee 0x33468844738cc2 0x2a5451280ee8933 0x12765a787e281df)) (q (w 0xdec25bc2bd0f71 0x34c439944bb806a 0x82c068876a89eb 0x76c37e420b8932) (w 0xae439944998eae 0x140439942b98bee 0x149e51b86ac8a43 0x14d6370859d0ea1)))) (q (q (q (w 0x14de4fb830d16f1 0x8a413985410d45 0x9cc50445538586 0x162653081328ab7) (w 0x9cc35185251679 0x169e3508a6101a2 0x29842d389cd0d6d 0x4cc35082730d46)) (q (w 0x156e2a986a90ab6 0x7425b85c90231 0xdec2a9c5530ab6 0x2c2f0854c8ab7) (w 0x5f415f8d050b4f 0xd7c38b417d87ca 0x2acc1b18c8686bf 0x5a41f2884d0fc6))) (q (q (w 0x16a608c856d13c6 0x1fbc1f284451099 0xafc2a645b387ca 0x16ce1f285e10b66) (w 0x30cc1f282bf0015 0x46442683e50b66 0x1a7a2d4c56d0b52 0x15362a685b38bb2)) (q (w 0x212a140c2810eb5 0x15b42bb811913ae 0x5208cc5a90af2 0x178c32045f79096) (w 0xafc50345f98c6e 0x17f618687cb10aa 0xc342b989090f3d 0x313a08cc5a90232))))) (q (q (q (q (w 0x16a43e58855057e 0x176438d46058232 0x1c742b680150c6b 0x60a08cc1190c0a) (w 0x280a2d9c2910b66 0x16cc56b4605870a 0x275462745b38a9a 0x28e42d982bf0bfa)) (q (w 0x16a408c80150f96 0xfd423a41198ada 0x194e6b0871a8b53 0x181a134c2690f31) (w 0x1a8e086866f821e 0x1aa617383a91625 0x1efa357c42107d9 0x2afc20e46c58216))) (q (q (w 0xf2623d8c870792 0x309a0dac4950369 0xacc01a441d87ea 0xb8e18682e28567) (w 0xd221bc4370069 0x5f401a45378a6e 0x1c7e22684ae82fb 0x812391c5e914a1)) (q (w 0x179c13542058586 0x17f62fe803484d7 0x57204ec5e30139 0xd3c1a2415d85da) (w 0xd3e2f48484868b 0x8da15ec2bd0f41 0xbbc3544237983a 0x17a65018954890b)))) (q (q (q (w 0x31f2354c76316c1 0x167c637472994ee 0x1d5e28288ee8e57 0x25323b5c2e511e5) (w 0xbb446a477b82d2 0x1e4601a881e8f13 0x24a058c31d0161 0x105c01f409382d2)) (q (w 0x16ce2d98034807f 0x98a3ccc5e10b09 0x30420842638bc2 0x1e862f189da8823) (w 0x2cc2115c0090455 0xd416647b38f72 0x15f404e47c5858a 0xaf628082bc813b))) (q (q (w 0x1d5a2bec5e10efd 0xbb43b547578586 0x80620282008ed7 0x2b23bfc477157d) (w 0x141c3d940ad8f72 0x94c12680068f67 0x1f7e12385448fab 0x20ba3f1caff0101)) (q (w 0x17f442648119116 0x15322fbc5f7002a 0xb5416b824503ce 0x130c291424587ca) (w 0x10942d687d68987 0x34d45e384df0672 0x1f2c11b81e70b66 0x17643a4887f08fe))))))) (q (q (q (q (q (q (w 0x15cc2bb88910882 0x17dc00a844507ca 0x10942d686108b67 0x34d45e384df0672) (w 0x91411b818303ce 0x15cc448847f0f96 0x16cc3a3844110fe 0x5422283e50aee)) (q (w 0x225c54244258bee 0x10ac04d80f71086 0xefc4ba84cb15da 0x11ec3e582450306) (w 0x109400a83e51176 0x60e2bb85f70e8e 0x1a7c3f685170f45 0x132c2b9809b1122))) (q (q (w 0x109423e87cb12ea 0x540c185d907ca 0x1ec2122c5770bee 0x1d2412285b38216) (w 0x17dc00a81830bb2 0x299c0e24183884a 0x19042f0863c838b 0x201c1c58ae8848b)) (q (w 0x15cc40545fd990e 0x25d42fe817d17a2 0xd4c643847b057e 0x17dc0c180150232) (w 0x17643204015884a 0xa9453241198c86 0x6f40df89ce82fb 0x1b9c2ec86e88307)))) (q (q (q (w 0xa5c4148692837b 0xf3e01e83ce857f 0x109637185e10dcd 0x18f200ac56d0029) (w 0x17405245f780ba 0x11d448b8d088d27 0x1ce42ce86dc8e93 0x11d44e884708f97)) (q (w 0x207e6b586dc9017 0x20b632682430dcd 0x1d52103c2070d79 0x20be36686f70476) (w 0x1d52419cbff0e65 0x210638d873716ae 0x194e38b86530ca1 0x2184334828f0dd1))) (q (q (w 0x1c6c281874e908f 0x4341068af09093 0x213e27088aa821b 0x21762178b410865) (w 0x6d626b81b509bd 0x21862f4840308f1 0x1bcc37887a90b25 0x225e0848bda9113)) (q (w 0x226e37b84fd0de9 0x33da450cce70e2d 0xfbc27983d9016a 0x351412a82b087b3) (w 0x167c36748a9843a 0x1ca41ec48ab8d7a 0xbdc455890707b3 0x15ac0008333135e))))) (q (q (q (q (w 0x231e2b48d490ada 0x5bc0b4816d1a89 0x23241ec88aa9193 0x15ac00082f7120e) (w 0xf662b48d490ada 0x2acc569876506a9 0x2324463856b0ad2 0x231c1ec89ae918f)) (q (w 0xa60148ccc87b3 0x10ee666844d0875 0x51467b8c6d0da9 0x23c2cf8669027e) (w 0x26ba463c029199a 0xc6c18b89bf12d2 0x9444ca8cf6919b 0x10d46a988cd0b32))) (q (q (w 0x23242de8c091776 0x15ac68f83d90ab2 0x254a128cccd118e 0x33344d782e30666) (w 0x742466c56902ce 0x77c16641d1897e 0x170c24d81530c2a 0x1be417b85cb0b9e)) (q (w 0x126a0a9c6990e82 0x39c05983db0a52 0xc8c0a989fb19ee 0xbdc0e88d530992) (w 0x8742cc84ab119a 0x94413f82a50446 0x59c46485cb118e 0x15b44558559042a)))) (q (q (q (w 0x352448383d9199a 0x39e2b58d1f0ad2 0xd1c20683251875 0x15642b480e71a96) (w 0x39e1ec8ccd02ce 0xdac18d8a5f14e5 0x172c2e1834708f2 0x10ec1ec88c9199a)) (q (w 0xe620a9c4ab1aa6 0x26f44d741d198f6 0x241c2b581d10046 0x13842788d450ad2) (w 0x2324666881314e6 0x12ac6a980e70876 0x1362011c1531a96 0x351427885870f4a))) (q (q (w 0x8c25e84c51122 0x1b52011c0e7199a 0x29420a9c66918d6 0x74604786f910c6) (w 0x170c0e8859f02a5 0x11146a584350052 0x26bc6a982d7199a 0x173c02388c91816)) (q (w 0x351427881b30b7e 0x2f4a0a9cccd01ce 0x35140d38153170e 0xd1c23c415381ce) (w 0x28b41ab8d4b06d6 0x26bc17b83270b96 0x167c37c41a78666 0x54c13241d18daa)))))) (q (q (q (q (q (w 0x39c6668d4509e2 0x23c2cf837882a7 0x162c2de41df8052 0x333401481651152) (w 0x265468f421d82a6 0x10d42228d4b0ad6 0x33dc0e881df043a 0x33340a9825904aa)) (q (w 0xce019860882a7 0x33342d881a709ad 0x77c0d3835483bf 0x15ac2ab8d491a3e) (w 0x54c2cc8569120e 0xf646668d530046 0x257468b85be8047 0xdac0618d4b13e6))) (q (q (w 0x12fc0278a9d157a 0x13a40e88a7305ce 0xa40738023061a 0x170c66688c90876) (w 0x13e51a86d28047 0x2a5a073c59d0df9 0x20a9c3c70eca 0xac2008c011002a)) (q (w 0x50431b41a788a2 0x77e13386710de2 0x876330859d0c99 0x94637b83710dd9) (w 0x1b6212cc339074d 0x6409b40fb81f6 0x16743214267817a 0x167433e42cd8c5a)))) (q (q (q (w 0x58c65c431b8cd2 0xc9601380e28647 0xd5c19d82dd0075 0xb760b083228077) (w 0x1d2a011c5670045 0x1e62191c717141a 0x15c4008433b895a 0x4045f4435787ea)) (q (w 0x33842da8910874f 0x8f41c980ee87b3 0x2fac4ad8cb281df 0x13f439d423d944a) (w 0x26ac01987ea87b7 0x116c0b3816904a6 0x18ca019c45708a6 0x23fa206c63b141a))) (q (q (w 0x15742dd445b895a 0x87c071449b8ae2 0x26141fc40e981d2 0x7b407f43f983d6) (w 0x5415587fc81ff 0x13a451e877a897b 0x13c600a85408993 0x1cda294c22112c5)) (q (w 0x51432f86410f9a 0x155e3a3813d0282 0x156639b814d0c81 0x2a622c5c24f115d) (w 0xc4419f45b19356 0x19540a2864e8623 0x4f4338433f8c8a 0x1ea410084788b6b))))) (q (q (q (q (w 0x294a23cc6f10dfa 0x167c5ab813f16f6 0x1be43dc857d03a2 0x173e37a864f0df6) (w 0xf7655983dd05e1 0x4ca304ca9508f9 0x1a40f9461581a2 0x414499469999aa)) (q (w 0x1bb441c8741876a 0x315427481d68ef7 0xd4c30d835d0dee 0x1645bf835a8f33) (w 0x1bc431783730b96 0x1e744d287de8f4b 0x204c2b887988f53 0x1ea436a859d0dfa))) (q (q (w 0x225c1da8433064e 0x1e9403380630fb2 0x1bc402c86f30b96 0x15bc5be835c8f33) (w 0x1e96193877b00b2 0xd4c3d2856f11e1 0x1d5c35f47a58ef6 0x16426f819f0ae6)) (q (w 0x15bc37a87b9008e 0x17c435f47a58f4a 0x1ee402386f50ae6 0x1e62431c0051072) (w 0x121c43148a9888a 0x218e37787a50902 0x1e92457c56f0de9 0x23c405647a5890e)))) (q (q (q (w 0x1e963bd83530f4a 0x150c58d81bf09b9 0x167436a84e307ce 0x1e6445484470dfa) (w 0x10c0228433085e 0x150e2b887a50ef6 0x22a4073c0e70da9 0x1f641da842d0f52)) (q (w 0x1e943bd88630a86 0x2ba469e45438ae2 0x20f42d8897508f6 0xd4c3798327065e) (w 0x283445747998c5e 0x10a42b186f706ea 0x167437e88a90f32 0x19c36a80230c5e))) (q (q (w 0x172c2a188970216 0x1dec2b886ef0f4a 0x1414056454380b2 0x141425045638dea) (w 0x15d42b144a182f6 0x1bdc36285ce8ef7 0x74423c86fd0206 0x12243dc877b0b36)) (q (w 0x14142b886f90ad6 0x1afc2ba86f502f6 0x20d2081c6ed0af2 0x72c23cc0591076) (w 0x13640e5c19f0352 0x1ee401a850b09c2 0x1bd40bd85050912 0x7442bc86bf0aea))))))))) (q (q (q (q (q (q (q (q (w 0x72c47d450b8ae2 0x12243dc850b0dee 0x15d437a817b0a0a 0x40c1b585790d7e) (w 0x1be42cd86fd03a2 0x11e461541038ae2 0x2e140cf81a9039a 0x12ac25686f711f6)) (q (w 0x166c0e886fd0206 0x15ac37d84890f72 0x15c437c85750dea 0x42c60241038dda) (w 0x23f441c41cb8de6 0x22220e5c3530396 0x1b14242864f07fa 0x74408186fd0216))) (q (q (w 0x1bec3d9877b0b36 0x5ec2b886f90ad6 0x15e435f85750dea 0x2a6c35741038dda) (w 0x121441d82f10312 0x13a408584d70352 0x1bcc3cf8ae911f6 0x122431385710ad6)) (q (w 0x1dec2cd86fd0206 0x1b52081c5710df2 0x141408181cb1902 0x1be42ba86f5006a) (w 0x16a437d41038ae2 0xd42d44189806a 0x11e61fe84748397 0x22fa0e5c1cb0ddd)))) (q (q (q (w 0x2ff2242c0f718ea 0xefc071450b87ea 0x132c18f87ba8b9f 0x16a4398431f898e) (w 0x173a263c7250e9e 0x21f44b644cb878a 0x173e0ed8be48b53 0x56a357c5791679)) (q (w 0x55a104c4df0412 0x82413884330132 0x15cc19980c50d5e 0x3140ab82088d8b) (w 0xf9c3628ad50666 0x2dcc0ad42098d8a 0x166c39a43e789be 0x15dc223809d0e72))) (q (q (w 0x135c2db82b71496 0x27d4109856d1212 0xf9c0d28015085e 0x31419982090d5e) (w 0x25a2104c10b0ae6 0x15d417d8ced1af6 0xd1c4098d4b013a 0xccc0ab8acf086a)) (q (w 0xd466688c91ab2 0x82401180c5002a 0xf9e06281570e82 0x2242357c15b1659) (w 0x15cc19984df0aee 0x15d442e43e787ce 0xcd400483510082 0x13840ca8d5286a3))))) (q (q (q (q (w 0x26c430f836b0702 0x22441a88813085e 0x333446481d10832 0x5401a83530aa6) (w 0xf9c19a82090b96 0x25449941958ae6 0x141c25d40958132 0x826486860e83a3)) (q (w 0x199219ac4ad13f9 0x13621a8c4f90a02 0x331c23d43e79272 0x28c400e44df88fa) (w 0x1954462873689f3 0x168c238461f8d8e 0x168e04782b30eb6 0x199631f85c30ed9))) (q (q (w 0x1b163b08cf917d5 0x15414a81010251 0x10d421f890f0cf2 0x168a02ac08f0cca) (w 0x94c239868307fa 0x2a4c0f8818b05b2 0x1d0c362873500aa 0x333400a86cf0eb6)) (q (w 0x2dc410d8aa480ab 0x13a414b858f1832 0x23ec26b83390356 0xb5a080c55f09d2) (w 0x1a8c13889ff0a2e 0xccc44e8b2d09ae 0x33343cd80550e32 0x22dc2b587430202)))) (q (q (q (w 0x156244862707a2 0x1c6435b8d190c7d 0x257c3a68acd1262 0x15a445a856b120e) (w 0x1d0c48884430a12 0x4d4067866e8203 0xa041bd4129826e 0x7c11586068437)) (q (w 0x23f40948a8d025a 0x133c2544129802a 0x12e417d891f06c2 0xd8665682f104e3) (w 0xb0c25b80150d9d 0x168e1bd84d78d6e 0x543108a190265 0x27c49946658216))) (q (q (w 0xa543f180ae8cdf 0x1a8e1fa808a8d07 0x9d614a87e304e9 0x4d46c280c110bd) (w 0xfe2377c10b0266 0x181c04a8071173e 0x4d40c58441003e 0x42c4cf85b30266)) (q (w 0x1d0c524881109c6 0x4a44ab8665002a 0x22c3ad46f38dde 0x292408586791062) (w 0x1d64379873507fa 0x1bce377865d0cca 0x10fc13589d30c7d 0x20c40c5875b04aa)))))) (q (q (q (q (q (w 0x2924085899f0cf2 0x1d0c2ef81008e4b 0x11fc1b5847b0ea6 0x1c9439a81290ac2) (w 0x1d4c33287430de6 0x87c0914101811e 0x62e0c5899e8253 0x19745eb83fd116d)) (q (w 0x134c57745618e6a 0x10fc60c875a8de7 0x1cd42b08471086a 0x1586377808f0202) (w 0x19940c581ed04d1 0x11043a184430202 0x19e20c5c7430b66 0x62c3328a490ac2))) (q (q (w 0x1cd460b82808317 0x406080818b0566 0x36020c5c4171705 0x9a615986b709ae) (w 0x34543ac82b308f1 0x4246a7428186a6 0xac668860709b6 0x362416a82a51a8a)) (q (w 0x8c2af802916d2 0x23c5ab42b3999a 0x128c2bd447987fa 0x7c402a879f170a) (w 0x197414084790ea6 0x1d642af8d350566 0x23c1348ccd0046 0x34b202ac101002a)))) (q (q (q (w 0x2e92134cbc51222 0x65c0c684a9053a 0x7ac16c857b099a 0x10a42158d45099e) (w 0xe744ad83bf054a 0x11ec4cb88930b72 0xf24643897507ae 0xd1c014843b0fde)) (q (w 0x63600a8ccd0046 0xd143a9895f0241 0x11ec2dc85fd0efe 0x1d0c22283c9190e) (w 0x634283821b09ae 0x4041a980550e6a 0x15626b86b70e86 0x337422181771221))) (q (q (w 0x5de04a81328243 0x1bc303821b820a 0x1224253888f1146 0x4043a18cf51122) (w 0x40606b80550e32 0x24d45b483e30c0d 0x1c64080865d0503 0x52c6b8405580aa)) (q (w 0x40602a86f90486 0x10d41998c971a85 0xd41c4806508e2 0xff402a86f90296) (w 0x168a14ec1010ea6 0x2eec3ad42b3806a 0x21e42a3827f0b4a 0x1c6428382b3184e))))) (q (q (q (q (w 0xff40808753053a 0x197435b84d70486 0x492080c0550df2 0x49602a86f90296) (w 0x11a40928bd71169 0x49608087590cba 0x135c1bd85051b05 0x1d6402a80350d6e)) (q (w 0x1a7445b429d8202 0x8c21a88e1074a 0x49414e856d0d9e 0x40632e81010eb2) (w 0x22ca092c56d0d9d 0x52c5f9429d8296 0x1adc02a80350df2 0x18fc14e8759024a))) (q (q (w 0x1adc02a80350df2 0x1432080c65d0202 0x1adc02a86f9006a 0x1b3c2b68758824b) (w 0x49414ec2390486 0x1be432e863f028e 0x135c167412580aa 0x15437c808f006a)) (q (w 0xd166b9847c8567 0xacc0e681010e6a 0x4940808735072e 0x4045ff87528203) (w 0x15437c808f0d6e 0x15437c865d053a 0x4043a182688203 0x111c1a78678824b)))) (q (q (q (w 0x1be40928753011e 0x11ec3ad86b700aa 0x2a643a181010bae 0x4963a181010bae) (w 0x1a6214ec3590865 0xace2748cd51516 0xd3e34c8b0d1745 0x4045fa890d0719)) (q (w 0xa7406083b6871b 0x1b9214ecb690266 0xa7408580f71322 0x1c6446983a10a0e) (w 0x40409280350502 0xe3431f81d906d6 0x40635b80550df2 0xa3c3728c8d0cf1))) (q (q (w 0x15437c827f050e 0xe345a6863e8503 0x23c01a86b709ae 0xa0414ec0550df2) (w 0x204c25f834e8503 0xc421d0c2b30f56 0x24045d583bd035e 0x14040ec826b117a)) (q (w 0x1c241d0875306ee 0x23c39a80350e86 0x1d6c14e8101024a 0x1be41c6863f0502) (w 0x24ca02ac6b700aa 0x2fbc449408f81da 0x4961c28c068203 0x2c520d7c98118b9))))))) (q (q (q (q (q (q (w 0x111453e426b85f6 0x1c8457481708503 0x2ddc30a429d8ad2 0xf3c09a42fb802a) (w 0xf5c61f8a268623 0x15c432f865700aa 0x19641ff840307de 0x13ac4304377880a)) (q (w 0xddc32d887f0ed6 0xffc32b895b080a 0x13c432743778aea 0xe36139864d0576) (w 0x17642b8847306f5 0x192c1c6865f0cc2 0x141402343a18af2 0x192c1c683a1077b))) (q (q (w 0x15d42b586590af2 0xe3432b8170871b 0x252c02a438d86ee 0xf264a58aaa8743) (w 0x34721e7c3e90265 0xff61bb86571262 0x196432481dd04c5 0xdac1c6865b0aea)) (q (w 0x197c1fe862308fe 0x107a1bbc56b06ee 0xe3627484b512f2 0x221c32380f11595) (w 0x1964328838900ca 0x140428285070cb6 0x15bc02a43fd8c92 0x29c45b586468857)))) (q (q (q (w 0x2cfc4e14479992a 0x1e5460d8bf6896b 0x13362b38054897f 0x8cc16289cb067d) (w 0x196423980a289af 0x194462385690ace 0x196410e80a28ac3 0x2eb402a856f0f52)) (q (w 0xff42f585610cbe 0x198426b8651188e 0x1214323809910d6 0x4cc11984bf096a) (w 0xb1419f865501ee 0xb14119833f08f2 0xb1622887ae8467 0x196a19fc57100a9))) (q (q (w 0x178c2f3865f061a 0x1984239891687fb 0x1924162894b0a0e 0x1b401e80450ca2) (w 0x2c8c45f80f70c8e 0x546238655090a 0x191a162c2330c9e 0x318c4868a711646)) (q (w 0x1982162c655058a 0x196a1fec5dd07fa 0x15223cca931652 0x179c36344b5911a) (w 0xff432a44bf8d9a 0x18dc68c871087fb 0x135e15c86ad0e62 0x187a2b0c0150ff1))))) (q (q (q (q (w 0x19bc0ac45a39686 0x42c4cf896107c2 0x196c05a86cc82b3 0x17ae269858e8baf) (w 0x17f60b884450bf9 0x4cc09a8b3f0625 0x5a42a64313802a 0x186423e460782de)) (q (w 0x174191461f86be 0x1c72191c3530c7a 0x176c31e46358c6a 0x176c366463f8c86) (w 0x192601a80150da6 0x193662f85dd0d3d 0x5436685e10da1 0x17743a8465d806a))) (q (q (w 0x176432f46658e62 0x177431b466f8cc2 0xa4432646798c86 0xd234cc0350526) (w 0x177436943fd87fa 0x1a7601a80150d8e 0x251a356c2d50069 0x176436846b7892e)) (q (w 0x176c33046cf8da6 0x1d442ed874a8dcb 0xd400a86ce8bb7 0x1bbe222842c8d9f) (w 0x178e36e85e30dcd 0x177636e85dd0dd1 0x81237cc8830001 0x17643a74205839a)))) (q (q (q (w 0x283400045d98ea2 0xaa41528a068e13 0xb5c01a4719806a 0x1c940f885f88e4b) (w 0x1b722fcc03500ba 0x1b9239ac6e30bce 0xd400a85d7016a 0x179c62f46498c92)) (q (w 0x3b420446e58016 0x200c2d34409909a 0x7ac3724741806a 0x1d2a3a1c03503ca) (w 0x169a3a6c7310bce 0x1d4e0b7816902da 0xd415482a50b4d 0x5a40b68cfe8b4f))) (q (q (w 0x125c24a86b902de 0x2f443c380ba8d73 0x321c163849d08f6 0x2ee35c8567088a) (w 0x11ec30f83ef19a5 0xd8c68c835e8c3f 0x24c40fe863f06d6 0x244422184410826)) (q (w 0x15ac00086490c3e 0x15a435c80bb0bb6 0x2ee21b8035002a 0x16402e81250c69) (w 0x7340f881190392 0xd42e485c50fda 0x49605d83e502de 0xd21afcd290069)))))) (q (q (q (q (q (w 0xd41528b6f05a6 0x176e2f0865a886f 0x1fac448887f123d 0x13a453e8a6d15b6) (w 0x1784407865b1a1e 0x5bc0b580bb0cbe 0x4922f0c035054a 0x1fdc16a461f8502)) (q (w 0x405a80350b92 0x115c2298bed17d6 0xa940b7816b002a 0x187c05d865d0bc2) (w 0x114e01a8125086e 0x25d42de895b1905 0x2ec229847b1332 0x187c63b82a502de))) (q (q (w 0x49601a8125086e 0x290c48f8575083d 0x5bc67c80bb08fe 0x2ec367817b0bb2) (w 0x10de0b785b2883f 0x2d421b87f50379 0xd400a87610002 0x19bc367823f02de)) (q (w 0x15bc20f80550176 0x2ec367817b0bb2 0xd40f88ca6883f 0x144c28a8344886f) (w 0x11fc18a8d3a88a7 0x12a42ba87ed0a2e 0xa4413b4315806a 0xd40fc81ff037a)))) (q (q (q (w 0x405a822d0d9e 0xd400a85c917d6 0x19bc0dec6cf02de 0xd213bc0550176) (w 0x134413b84a99002 0x13ac2b78453062a 0x19bc0b9823f083e 0x494367817b0bb2)) (q (w 0x6f213bc2810176 0x25ec23d41bd8952 0x3b4026441f9176 0xb5433d827f0626) (w 0x2a7c1b081191602 0xd41e3847712b6 0x1d14385866f02de 0x11fa026c4350176))) (q (q (w 0x8d420f804d1002 0xd418a84cf037a 0x19bc0a7817302de 0x5ec2ec817902ea) (w 0xa0413b81250d9e 0x13622984eb0176 0x13426884530629 0x1b3c0bd85d902e6)) (q (w 0x10ac14080bb024a 0x494367817b0bb2 0x34ea026c2810176 0x12e42ba87ed0a32) (w 0x2ec367817b0bb2 0x2e4426c4119806a 0x17242e28778829f 0xd6426d4173839a))))) (q (q (q (q (w 0xe1431a850f02e6 0x46428e851b06d6 0xa0413b804d086e 0x13609280bb0b8a) (w 0x265a08cc80f0069 0xf942d3816b0e82 0x1ff2026c0bb009a 0x5405d804d0b4e)) (q (w 0xafc6874125806a 0x49442a8035186a 0x1532092c04d006a 0x13412e812503a6) (w 0x13605d8035002a 0x1be2092cd3f0689 0x19bc36780150b92 0xd40f682d9046a))) (q (q (w 0x49405d83e5009a 0x2ec1f281ed02d2 0xad2092c035009a 0x59c18980f70216) (w 0x92c1a2838502ca 0xf94026803503da 0x5ec2ec85750176 0x1c9405d86cf024a)) (q (w 0xf94026803503da 0x176c32f41258176 0x1c940f5856082e7 0xd4026812519ca) (w 0x102425a41758176 0x46421281690ade 0x2ec0ba827f0cba 0xd4026812519ca)))) (q (q (q (w 0x91402d81c882eb 0x1d140e681eb02a2 0x8d411f82d90e16 0xd42e485c5045e) (w 0x68c32e817b030e 0x170c1188c530342 0x19740ba8a4502f6 0xa5c212840904fe)) (q (w 0x59c01a80150ffa 0x49405d804d02d2 0x42b884b480b7 0x1094204805b016a) (w 0x543fe827f052e 0x49432e8169006a 0x16e05d804d02ce 0x6bc26482970721))) (q (q (w 0x5460b481ed0f12 0x5d40a8805b02e5 0xd405d804d024a 0x11ec2038708809b) (w 0x91402e80150066 0xd43f489e3038a 0x1343a983e50f9a 0x1c9202dca4508d2)) (q (w 0x30ba05dc3e50b4e 0x16c2d382d71a36 0x1d4c1f287cd006a 0x20842af405b809a) (w 0xd405d81f71a36 0x46402687530f9a 0x2a8205dc3e500b6 0xbc401f878709de)))))))) (q (q (q (q (q (q (w 0x11f44ba847b17a2 0x1fa402d80bb0066 0x1341f287530f9a 0x17940b84033806a) (w 0x4645e288eb0fd6 0x16e019804d09d2 0xce02682690065 0x2bda05dc16d0c0d)) (q (w 0x2ec019412583da 0x215c072403380b6 0xc7401b80050036 0x11ec23f885b00fe) (w 0x105c5ec8a231706 0xd4026803304ae 0xce12786e48037 0x16402e85970a6d))) (q (q (w 0x6c2e485c50392 0x16e04d8034809b 0xc3411288050c99 0x193203fc0350036) (w 0x2ee01a8255049e 0x19e40e685170099 0x6c01a830d03e2 0x1344cf87a2809b)) (q (w 0x241c16981ed0d6e 0x2ec2b4866502f6 0xc3434e858700b6 0x16c03f801b006a) (w 0x22942ee404d8b0e 0x1fe34e817b0b92 0x269c3d186990d59 0xd418680bb120e)))) (q (q (q (w 0xf7429b41518036 0x125427983fd0b22 0x241c000872902a2 0x16641f7856b0ace) (w 0x2ec2b48665002a 0xd4186869d009a 0x5462c6804d8036 0x2d411180e507f9)) (q (w 0x5ce34e80b30d5a 0x99203fc01b00fd 0xd7c0e6851518e2 0x154000817300fe) (w 0x19340a885670ad6 0x19940bd804d0982 0x17242e280bb0ad2 0xd4186869d002a))) (q (q (w 0x32c4169404d8036 0x1a3c01a804d03ce 0x5ec02d84ab0b8a 0x13b40f38bb30cca) (w 0xd4186869d009a 0x1714347407f8036 0x177448280548177 0x8d405d879b0ace)) (q (w 0x12ac332817b00fe 0x79c276805b1766 0xd4186869d009a 0x954019404d8036) (w 0xc8c38b4033806a 0x16e15c84d70bce 0x4026801b03ca 0x1fe01a80150ad6))))) (q (q (q (q (w 0x33d403f8d0305a5 0x12fc3a6889102f6 0x5b44078735002a 0xaa456e855100aa) (w 0x13400d867f006a 0x33d402d407f8ad2 0xa94372874302d2 0x5400082d505b2)) (q (w 0xd433f856b101e 0x6c026807f0066 0xce2b485671122 0x2134672871918cd) (w 0x6c019884b006a 0x7fc08c85e2809b 0x5442885c30a5a 0x29b402a8bbb0a8e))) (q (q (w 0x20a40d781e7140e 0x13a401a8ce50e32 0x6c019884d1096 0x16c240814e80b7) (w 0x12e462185370bf2 0xf345038a6d009a 0x6bc5dd81cd03ce 0x339438c88290b7e)) (q (w 0x212c27480350b92 0x13600d8033109a 0x21444148205035d 0x1344388035002a) (w 0x212c42688fb033e 0x26da02dc01b0066 0x213401a805b052e 0x16e00d80331096)))) (q (q (q (w 0x171462d8c15134d 0x5ec426884b09d2 0x6c019885110e2 0x16c2408035002a) (w 0x29b4510407f809a 0x1244448807f035e 0x212c274804d00b6 0xd400d8033109a)) (q (w 0xce60e81ae8037 0x6e2e4801b008d 0x198a01ac53300a9 0x13600a86c317ce) (w 0x1cea02dc2d114a5 0xba469d85690fe6 0x19c02c80d5001a 0x4d45f381eb00fa))) (q (q (w 0x73408583130266 0xa4c00a8541008e 0x1f4c06b805b05aa 0x1fe00d837a80b7) (w 0x193a05dc01b1b01 0x13fc28841198466 0x6c1bf414f8036 0x5ce00d88e682a3)) (q (w 0x2db402e81eb0c59 0x5d614b82a90db2 0xb540c88c0b16c5 0x18b46428c5882f3) (w 0x5e40ba86d900ba 0x21ba0bac1751052 0x34d4160417992de 0x7c402c81350216)))))) (q (q (q (q (q (w 0x25140f581e5186a 0x97c0ba8c4f00ba 0x61e2fb871682eb 0x32020d0c83f00a9) (w 0x6c27241a38036 0x6f600d855a835f 0x309a0e2c01b0c25 0xec402a41c99252)) (q (w 0x7962b9805483a7 0x1520fbc55500a9 0x121c02a42058a8a 0x8c6292855c844b) (w 0x152122c79d00a9 0x14e402a424b8a7a 0x99600d82ce849f 0x84213bc01b0591))) (q (q (w 0x6c23a42118a4a 0xa5e00d84708527 0x1612160c01b0b05 0x6c2c042c98036) (w 0xb461d68054859f 0x152169c525076d 0x6c2d54315876a 0xd7e00d846c8647)) (q (w 0x1521b0c5250af5 0x6c165420d841a 0xdee00d87c88597 0x22421bfc5251235) (w 0x149434643918a4a 0xec600d89f8875b 0x29fa1daca3d00a9 0x6c50243b78a4a)))) (q (q (q (w 0xff6519805487cb 0xd52204caa100a9 0x280402a43558a4a 0xf5e29283d6883f) (w 0x12ba212c525151d 0x149456644378a4a 0x11b6440805488a7 0x2c9a238c91d00a9)) (q (w 0x14944ee44758a4a 0x12a600d8c4c890f 0x2e8a257c5251739 0x149461b44b58a4a) (w 0x13465d08054897f 0x3242141c5250505 0x285c02a44e58036 0x143600d850c89db))) (q (q (w 0x1dca231c01b08c5 0x6c58b45118036 0x14562928c9c8a27 0x157a28bc01b16a9) (w 0x149466645338a4a 0x14e62928a748a6f 0x217a29ec5250e51 0x14946a545418a4a)) (q (w 0x12e00d804a8a8b 0x1e7a2a3c5251a89 0x6c10b454d8a4a 0x1546292871e842f) (w 0x33b22aac52511a1 0x6c3b6455b8a4a 0x157e00d88de8abb 0x24a22b3cabb00a9))))) (q (q (q (q (w 0x1494390456f8a4a 0x15ce4b880548ae3 0x12ca1a3c525068d 0x91c02a44b38036) (w 0x28e00d80a2848f 0x2b82115c5250455 0x1494049457b8a4a 0xc6600d83188127)) (q (w 0x2aaa2c0c01b0e91 0x149401f45838a4a 0x11ce2928472807f 0x1522c2c01b1015) (w 0x149442e45878fbe 0x10ee292843a8b1b 0x152264c4c900a9 0x1494455417d82fa))) (q (q (w 0xa629280288b23 0x1521abc35700a9 0x43402a425984b2 0x1562a18054821b) (w 0x35f2263c01b098d 0x6c22a45438036 0xd3e292834e8037 0x63222ac5250905)) (q (w 0x149414e418d8a4a 0x72629281c8853b 0xcb46b683db05e1 0x77a196c763036a) (w 0x4dc099806b01e2 0x119623286cc87b7 0x1fc15dc2bb0f71 0x14963b1807e8907)))) (q (q (q (w 0xfb418587831989 0xb3e2a482ce8617 0x34ba2cbc435052d 0xc0c03f45a794e2) (w 0x6b65e481ac8b57 0x1b4a2e1c13f052d 0x170c36345c5975a 0x10d420584050c96)) (q (w 0x165a205c66707de 0x1b2456086c707de 0x1afc3da862a8b87 0x4fc0a281430c96) (w 0x168456086c70b86 0x4fc04545c38d92 0x1b442e185c48b93 0x102e33383030816))) (q (w 0x2eb22e1c4e10645 0x1766368801d0606 0x100c1ff83d70b89 0x1b4400e83030d92) (w 0x5c58ad6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1080962878159519856),(6,1026919682631073939),(7,657604719695413264),(8,14362820694),(9,14362001441),(10,1581239),(11,13557440685),(13,131956831371326),(14,12214329398),(16,9039881982802352586920),(17,16711630971),(20,102265118482547),(21,828755250638954631),(25,139104395690160),(26,16443531378),(28,68009751991583457846370444),(29,272377035219746770271618007110),(31,9335079445721695592563),(35,507950),(36,13893157003),(37,9150666050926625734753),(38,62266800964111097714302991),(39,1135009372893569078),(41,9335043388333347782801),(42,105562713768000),(45,68009973487634077426524185),(50,132505043869835),(52,139104395853993),(60,1085492869622636697),(61,114910240563337),(63,8188182590),(64,1026926830530494635),(69,563003285641101341),(71,14094557211),(73,9187428918740993122419),(74,13892771987),(77,132506721984685),(78,1035928528602734689),(80,13556752467),(81,67077122154558),(82,4169428079254035374094),(84,869294244422115472),(85,9335043392731394293913),(86,105561304449088),(87,869297543829495962),(88,63173790476715710720688274),(92,76170813065839330475040839),(93,67075511402543),(95,67077793128495),(97,1085492868750647441),(98,13893034119),(99,4464621029226963197977),(105,118211393020039),(115,1135012671696887872),(116,972877035583225992),(119,1121521666641600657),(125,1135020368278282318),(126,564566249851293671611146838159),(127,1085494517749522601),(128,9335151512112565035184),(129,118210385412143),(134,134152969150578),(136,8117274542246364078220),(137,7121285483450149871763),(138,1139543209829433525),(140,1008911879848075288),(141,121508115734677),(144,136905372762337),(146,132504104542361),(148,6936809037162194616460),(151,84672462856327),(167,508963937866866736),(168,67077793243198),(169,8892375604000712237256),(170,126456052375686),(171,94018043199622),(172,113812071473302),(173,124804368777350),(174,139104597319885),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,1139543212178546904),(185,8188182587),(186,4178654279731331956201397502205967),(187,13892796563),(188,62265066808017147323080719),(190,1139531664957284466),(192,100066833784966),(193,72845455328593169156866193),(194,37178933357983199677308966),(195,8855364976076176875535),(196,74960484802728311279583264),(197,1121520015226773657),(198,68917073680714670850138227),(199,8560329705973257412745),(202,13893034107),(205,8597119583838369095820),(208,129757875617906),(209,7718420539),(211,76472712416300919709663404),(213,102266125508746),(214,6715321992093675601974),(215,68727195156542),(218,124258371403944),(221,132506789093545),(222,8188182606),(224,4612231017210392879163),(225,132506252443793),(226,1035941172180664367),(228,5111781300643850835637586866323512),(229,64684615444095851909611552),(231,122105197422654854925770786),(232,105561304195119),(233,14430134386),(234,14094516411),(235,1085497268072161425),(239,1008911880117420065),(240,139100771729565),(242,1499250),(250,131954281717937),(251,139104664068210),(253,4058531420036948869134),(254,1121521666642018508),(256,1139534415548588247),(257,1080990366889271354),(258,1099002567986659442),(259,9150449853955188408377),(260,702641815950508060),(261,102816619585687),(262,102816350888050),(263,837769598330101906),(264,819754100241612915),(265,57128644883333043824279686),(267,909811793634459680),(269,1695891),(270,1135009370880303128),(274,15504007282),(275,37178933583177474428526617),(277,842273196212314227),(280,1117027411990839411),(281,1008889883777048600),(283,132505983983792),(286,1026944424528289937),(290,842271545871089778),(291,134702725021810),(292,9335169526511208628397),(293,15235440754),(295,134705409843314),(296,8855365002463449587776),(300,118208037216370),(304,76473745654671270527770769),(305,4464621029225822289967),(306,292768064398032928),(307,10268778631),(308,132506453811353),(309,1085494517682487497),(310,1121521666642116753),(311,819741454247182390),(312,8892371089405028933798),(313,516155),(314,68915893003517312235683993),(315,292768064666533936),(320,139104395993269),(321,9335169519364047315059),(326,8560329705973458714759),(329,53332220182560),(331,53332488683552),(334,9335137995816125079667),(343,36574175502955779451183151),(345,9335137989767468679312),(348,1080987069696835665),(349,12885418039),(350,508942495175229478),(351,9334921798841533825192),(352,66528238829624),(354,1008924524231794712),(355,1139547610225057937),(356,66527433523256),(357,292768064666533920),(358,1135009370343432208),(359,563016481593163832),(360,14295916658),(361,963886882650996851),(366,76169189581202068968882299),(369,139104932995150),(377,7084391982655930638369),(378,436896997912944662),(380,563017031214751806),(381,968376736503873600),(382,1139536063742148755),(383,63475173277808086433841299),(384,544983388365709337),(385,119309226336310),(386,702645114417717281),(387,553978492052963360),(389,4888630232188051152108594956255366),(390,139104932995265),(391,355820107844632593),(392,56826155056903920744022155),(393,7896134311184134504592),(394,14161174642),(396,544988887400505376),(397,1135009371148738588),(399,9150634525732053311656),(401,563017031416119356),(402,7969682573058819367047),(404,12282183827),(405,139103322177693),(406,594280740430493567530088857711),(408,1013425378637856907),(410,36574175471427284665638967),(413,544997684231733304),(414,495447091603677254),(415,1761394),(418,132506252345520),(419,1013431424676487283),(423,76473708761167727529427059),(424,5755947164180303822876),(426,990909579994415219),(427,837736058795597913),(428,914291202865094670),(429,495439944778039310),(430,495439394686681102),(431,53332488683600),(432,1117019165787865203),(433,1026944424327389391),(438,1135043461982617789),(439,1139516821147631786),(443,123709487775768),(444,6862891440529069260833),(445,292766965087731744),(446,1026937277300465809),(447,1103499570611110003),(448,1139543212178415823),(454,9335169526510336524440),(455,1139536065151565969),(456,15436898419),(463,1080987069898670224),(464,118211057238130),(467,125359426592925),(470,1117027412326383731),(472,508966138500931664),(474,1139540463198052466),(475,9335169523761758765171),(478,7449927742),(480,132505043869838),(484,64987216131165294085488786),(487,118207835881496),(489,15167864971),(490,48384350765126),(491,76473708702630279565082739),(492,125359426314385),(493,8265073695707928616993),(494,125358889885900),(495,1116998272919207993),(496,113809789468807),(497,1695883),(498,544999332425162777),(499,1135039062660849834),(500,118207634554904),(501,896316391606640786),(508,524949448326762068645235622033),(509,544988886527975456),(510,139104060350578),(512,1026940026482163865),(516,129757875880050),(517,4482949853370731725042436073308214),(518,69520835334965726346870798),(520,65289927305010855409819782),(522,9298167905237917990945),(524,125359493865611),(525,9335169526510806311126),(526,544999333096513592),(527,111063224967282),(529,4464621025927757422624),(530,9335169523761758806131),(531,76473745654662473696542925),(533,1892466),(536,1139547057717338269),(539,9335169526510537777267),(541,112712425103475),(549,125359158263965),(551,132504104665233),(553,9298240001319359864947),(554,950359589014364275),(557,36574175471421786570547247),(559,5608458770086332391440),(561,623996740801408964639542927392),(562,72542264336715516211544112),(563,8486322008206566809616),(565,86321931640974),(566,120956816351346),(567,68010047157495888950247560),(568,9335079434175682658418),(569,1134990677236408344),(570,58337570698438026057629811),(572,7121289972754447982616),(577,105561304449079),(578,1286279),(579,134705007009907),(580,1859799),(581,136355885326525),(588,9298239982621621100591),(589,76473708738653579025809588),(590,1139547610225057999),(591,47153494035810483368894497),(592,463924642386993199),(596,292766964886405167),(599,9297807598024261525520),(600,20771641885501191638727450233615540258),(601,436896997979717657),(602,9335169526508390031475),(603,12885418031),(605,105561304449071),(606,9335169500119573962904),(607,9298239943588489093232),(609,8892393607402762928297),(611,74961887327304886346448928),(612,9335137992515979124850),(613,959382729375531144),(614,2039922),(616,1139547610761625714),(619,72544035688071232769228887),(623,1026944424864243865),(625,12550815883),(626,8389509179),(627,14765645971),(630,127007150391410),(632,12953542719),(633,1121521666105114777),(634,8855446079355061403737),(636,12483739711),(637,76473561092630749182853276),(645,544988887064903712),(646,292764765259038737),(647,9150512881256066572303),(648,74962256181087482048905248),(649,292766964349526048),(650,76171477301709337948700734),(651,508963937799495697),(656,1080987063321100335),(658,1080990368231538750),(659,1008892088638881825),(660,139102986379445),(661,4612235524110098907218),(663,4464404833902378016800),(664,4501523521823851372599),(665,1139547058120007795),(666,1135033562417815654),(667,138550948356211),(668,1139543209829310579),(669,4464404830053214715921),(670,124259176915059),(671,1491007),(672,963873134192189555),(673,67077793103919),(674,1008908579367706720),(675,6862999537922155176051),(677,1085494517682217105),(678,9335169526510940274803),(679,8265069192107898028065),(680,1139547061341495411),(681,639039),(682,932347386977640563),(683,9335169459979681013789),(684,9150593946049359388705),(685,74961665921324613804908633),(686,436899746691678225),(687,74960116115532720757932064),(688,9150666030585996312720),(689,1035933475599286319),(690,1035945575932084363),(691,120960709116018),(695,9298276019114752237646),(696,9335169526510873321587),(697,842273747041992818),(701,990909579658895475),(702,549505682576826430),(703,896269658066968598),(704,5111697104400717735951548612591648),(705,6899902032168378056819),(706,76169927396920719559032864),(707,8338874180054748971122),(708,100615649837102),(709,136902151200949),(710,963881381267652723),(711,1139544861982597307),(712,837769594504372278),(713,1026944424864284817),(715,121502545149984),(721,5030607101830246737927361733836847),(723,8265109705263225643104),(724,1062960575418941578),(725,977381182885314614),(726,12282183815),(727,1286294),(728,1139536065151467673),(729,125359426863291),(730,8264843959344669401113),(736,76169411027718040785748122),(737,1067421839351775292),(738,8302012232498152366134),(739,136902151151773),(740,563003285641076761),(742,113260033605770),(743,4169432588351288385583),(744,68727060938811),(745,819740352722198582),(746,65289816381322892860866696),(747,8855256894083166822423),(748,9150562441743024676918),(751,139103523578043),(756,9150670557827942711496),(757,9335151491219495280811),(758,14351864145614343323654),(759,8486466158039661658246),(760,3800470679781707800623),(761,1008919573678522415),(762,113812004118673),(765,1026934527917342874),(766,139104396017889),(767,1035908187906162790),(768,14315123807345938333762),(769,14942313105852063088706),(770,132506520920271),(772,1026944424058880157),(773,12886392878),(774,1080944184179867760),(775,702641815480746012),(776,1116972981198831736),(778,14429905050),(779,7084369463005371957271),(780,9187505493132019638479),(781,508960089509019662),(782,126457662529583),(784,12617998490),(787,16175087821),(788,8154023897061214609437),(796,1026944424931369105),(803,684627416971264024),(809,614090802635468642497459511328),(833,8412584595154512593049),(834,837749804301860922),(835,1135039063399211201),(836,118209513709706),(837,4243043903368260198426),(839,1022377595532795942),(840,125903880405126),(841,4169428079254035619857),(843,7896026202252887867535),(845,4612194960923368480800),(847,1135006073687965820),(849,4612231007314452414493),(852,72544035606954758604668942),(855,932338591153078406),(856,14765605051),(858,927843786075037774),(861,1135039055748030576),(866,1085492869623111884),(877,8265105217604838694970),(887,139103322128538),(889,8892371086655310094505),(913,508942496047685664),(917,517946946456272922),(939,463901001343385614),(943,1080969473349263407),(944,1085492869623152855),(945,131956832059503),(946,125359158403281),(947,113813011112078),(948,16108011631),(949,1117025214175879373),(951,9150621011627119288416),(952,9150621011629736509529),(954,113813211979918),(955,118211392782471),(958,67705232969259177191153689),(960,544971292731129894),(962,13892763783),(963,1026940026280878283),(964,9335169526510873321641),(965,4464621008333423632416),(966,10537296014),(967,8855301932278463569979),(968,74961887183172657987985472),(969,10268819591),(970,12282110087),(971,12886425663),(973,132506319282349),(976,4612231007314519523357),(979,127007485706375),(981,139104396050640),(982,1085497268139466959),(984,125359426863258),(985,72542633375163836296192038),(986,9334921798839721664636),(987,9187491964736656015496),(988,12885426239),(989,132506252411087),(990,14429659278),(991,14429667481),(992,563003285641371677),(993,84672663699510),(994,292768064666468384),(995,72846488431801645016768544),(997,1135030263882932320),(998,1139536065151049873),(999,837755852756664378),(1000,8264992611671437213754),(1002,8412584594056007590023),(1003,1134987379708313724),(1004,864771402066083904),(1005,1008886590141939808),(1006,9298010295745849467036),(1008,1026944424931369167),(1010,1040449725382910154),(1011,15167873163),(1012,1139536065151492249),(1014,12953493680),(1015,139102986444973),(1016,8264798949191549976654),(1017,463901001410535438),(1018,517946396499173398),(1021,139104395993289),(1022,9150454358654328406168),(1023,7822338331537795268742),(1027,16980418780),(1028,623984044792762612013450477615),(1030,819735405792378934),(1031,16980123835),(1033,139103523545288),(1034,9150593984536427307062),(1035,1139540461050364085),(1036,13892796555),(1037,13893066891),(1038,8301854572422441320502),(1039,8265006138415116664865),(1041,9335047907877907153050),(1042,963869287847886934),(1043,10336018579),(1045,4464634536726706446361),(1046,9150422813657874776121),(1047,9150666030035837517881),(1048,1139516821147631770),(1049,72543813750604074475446304),(1050,12550586510),(1051,118211057508499),(1052,864771402401169472),(1056,74962256262181963698995232),(1057,1116977929001156728),(1058,1026919682631098536),(1059,1135009371148263485),(1060,1117019165250486383),(1063,8744265651027836411951),(1065,132504104575133),(1066,139104395731117),(1068,68917073707744516361486534),(1069,8154433764214355206280),(1074,106115422855322),(1075,927847083804196911),(1076,113262583472192),(1077,139102315061402),(1078,9335079446271116304584),(1079,927821796849270862),(1081,9150670557827942449320),(1082,1117018616703426774),(1083,8892357563211104788625),(1084,4464548950739855573017),(1085,16980074653),(1087,1085492869623087313),(1090,563016481593032760),(1093,1116994424628682904),(1094,517946946456313882),(1097,139104597450972),(1098,10537320595),(1099,105563519238208),(1100,1026942225639629000),(1101,1080990367291924544),(1103,102816753819802),(1104,8855473096552094556231),(1105,13893157006),(1107,963881383482187891),(1110,72846488503903778604712080),(1112,55616786497414924738887814),(1116,131955220668463),(1118,508960090112655377),(1119,1286286),(1120,76472158959926164293804079),(1121,123155705282656),(1122,4464503913093844484121),(1125,9298167931629888307354),(1133,1139534965371388093),(1136,14765670587),(1137,1400971),(1138,44131105699797613446176793),(1141,1876154),(1142,544971292731113504),(1144,1035941176878686272),(1147,14161232019),(1149,139104396001450),(1150,14429937811),(1151,3837386685927263756335),(1155,2040035),(1157,1139536064144818376),(1158,1187979),(1159,14765482123),(1160,125359426871496),(1161,120960373448851),(1162,139104060407989),(1164,8486466158589753508040),(1167,1085497268072218825),(1170,12550815914),(1171,6309281904905026920462),(1173,125359426830543),(1174,1085491220020134095),(1175,6789199049178161004692),(1176,123709555286161),(1177,14094557338),(1178,13892788359),(1181,1139544860908855483),(1182,1802379),(1183,1080943079768596527),(1184,12685099179),(1185,10335953035),(1186,810742502202146832),(1188,15101264077),(1191,15101214925),(1192,7084252354570109820987),(1195,1117016417008984216),(1196,1103507267595632840),(1197,1026944424662982860),(1198,7084401006900703273116),(1199,1121521666642092236),(1202,14094540954),(1204,13960339654),(1210,15101296841),(1212,139104060383445),(1215,16175112241),(1216,139104395796656),(1219,1135039059975954544),(1221,1135043453794582643),(1223,16980222106),(1226,4538335941879778246681),(1230,4464404833902378024992),(1231,12617998514),(1232,123709421101171),(1233,1022428728394137754),(1234,124808664146098),(1237,1026944424662892697),(1241,6530642833789474390030),(1243,1139543212044034234),(1244,1008911879848984609),(1246,508966138500882511),(1247,508960090381475872),(1249,86321730297995),(1250,680091928083611711),(1253,13892821137),(1258,139104395993295),(1260,139101174431901),(1264,106115422945437),(1266,120960708993171),(1267,544997684231815238),(1268,1466515),(1269,113809789468811),(1270,3578961118364319547417),(1271,594278926303804300747912888367),(1272,4464575989931483717654),(1274,6936818045460759527558),(1277,436896997308817433),(1278,4464580493531110973495),(1281,16175112400),(1285,120956816359563),(1286,463918595744325646),(1290,106114483200145),(1294,8117522241875204046988),(1299,544999334170386520),(1300,84672664182919),(1303,9187505471138766872729),(1308,132504104689837),(1313,15101239504),(1316,106115422896285),(1319,1139540462862344379),(1321,1540283),(1323,12282175630),(1324,12952510513),(1325,136901412306998),(1326,72541231463183470092697712),(1332,1135039062660997324),(1333,549501283456376894),(1335,1026931779137937562),(1336,14429593735),(1337,9335174027361922941128),(1339,16980394189),(1340,1035941176476033082),(1342,139104395952309),(1347,436899747295928349),(1350,1532054),(1353,132504104698001),(1356,16980386008),(1357,132506990485703),(1358,132506990485680),(1363,136355885252787),(1364,1139516821147566234),(1366,3579064714900315496473),(1371,102816485294234),(1372,864788446711185552),(1376,9335079445721964552407),(1381,13892796561),(1383,14765605011),(1384,34760712756848120325087279),(1386,103366643605651),(1388,819754099772031030),(1393,563016481593065532),(1395,8265069192108703334433),(1396,1139543212178481356),(1397,7932942210597533524001),(1399,1085497268072095913),(1402,123709823770769),(1403,106114684625049),(1404,927841586246377526),(1405,106114214731921),(1407,106115020071065),(1408,106115221594269),(1409,9150512902143969075257),(1410,7121294492848293650486),(1411,810742502202245148),(1413,436896997308571670),(1415,66498447057536491931697290),(1416,869296444452053046),(1417,1139536064144801946),(1418,1085481323207401670),(1420,8265082710607321956496),(1422,8265109701964690702432),(1423,98416425255046),(1425,1761427),(1435,14161174670),(1436,16980197533),(1439,963870386017198219),(1441,8486511180284925698087),(1442,8264830478787793731680),(1443,8412728729037776216221),(1445,127007553347719),(1448,3800466176182080364561),(1449,10537255051),(1451,508960090113040416),(1452,15101173914),(1453,12550643862),(1454,132506319167658),(1457,12617998506),(1458,118210050629785),(1459,6863008549519725232191),(1460,1253523),(1461,14429692051),(1462,837768498281513018),(1466,864790096045736000),(1467,864793943195304000),(1472,1008891537675518010),(1473,1013428676367556761),(1474,139104396050608),(1477,837754752641056826),(1478,1013422628717961364),(1480,6309142291667310993422),(1481,864790096045735999),(1482,118210855911559),(1483,7600864787373694730374),(1485,136902151110825),(1487,1026944424327389329),(1492,14765236363),(1494,563016481593212990),(1495,139100771664029),(1496,1139516821147680944),(1498,1139547610761617589),(1499,8892357587952868196564),(1501,139104597450940),(1503,864793391291850816),(1505,83568856842286),(1506,132506252288153),(1507,1499283),(1508,84122774093878),(1509,1117015867252736089),(1511,837753101829955608),(1512,1080981022584717456),(1514,7896134288640320413774),(1519,14094123101),(1520,8892199938323725557814),(1521,8855364996965891448886),(1522,4169432588351288246319),(1523,7121262966551994310710),(1524,125359426347162),(1525,1026944424528707788),(1526,68917073707745064103805096),(1528,1026944424931434711),(1530,10268844167),(1532,8855473083357954695207),(1533,463919145969926223),(1534,544988887132012576),(1535,508942495779250208),(1538,125358218363022),(1541,1026919682966642856),(1542,8855450582408893153424),(1543,549505682375450686),(1545,4612231017210392829981),(1549,12282208403),(1550,16175112368),(1551,9298194954321929101383),(1552,1026944424058912921),(1553,680096875953184838),(1554,7084252339176946802713),(1555,544999333096521784),(1556,100616790794378),(1557,2914864813214439653390),(1558,12282183833),(1560,8855446047466539458593),(1562,124806650757288),(1564,9150404784419448447030),(1566,4612231017210057261081),(1568,1035945575999725768),(1570,1139513522210095258),(1571,100065759191064),(1572,810742502202212376),(1573,594278923167425398325121507360),(1575,927840490828922958),(1576,8486430115490425069607),(1578,8486466157489234174016),(1581,1139535513248047272),(1583,1008905284121591904),(1584,47153494062834282639663137),(1585,702645114417979425),(1586,9335137993614752719025),(1587,139104395788476),(1588,1035926881885814886),(1590,139101174407321),(1591,549472143847866394),(1593,36573806464468972835561497),(1595,131953543487632),(1601,9150688561780017922200),(1607,846779546430816403),(1609,10537345171),(1610,10537279627),(1611,13960339591),(1612,12953542813),(1616,132506252337287),(1618,4612230989720387510304),(1623,16174915754),(1628,9297996781647895527547),(1632,1035951623716331725),(1636,1139543212379472041),(1637,1026944424864219289),(1642,139104395854000),(1643,1085495068377850032),(1644,106115422855313),(1645,644071377401937999),(1647,16980418785),(1650,1139543212379611305),(1652,1139531664621772981),(1655,7600761203479598972961),(1656,9150422813660022513722),(1657,1085495067438227601),(1658,125359493865658),(1661,4612203964823819755546),(1664,54408008319310178454085665),(1666,139101174341777),(1667,9298275991627162722397),(1668,9298122867041077305433),(1669,136902151053457),(1670,8855139800492855271457),(1671,1139543212044009644),(1672,842273747645841542),(1673,7600743172038122463310),(1677,1080994214576455824),(1680,47153715432770366409023521),(1681,1017924576259162246),(1682,9297969755651815989363),(1683,8855121781696299016225),(1685,16107626607),(1689,13892821131),(1690,12483657899),(1691,74961665921321318558793817),(1692,594273484292761450571536777249),(1693,9150598488137800417432),(1696,1135033563760001135),(1699,1035930177131929702),(1702,15101264029),(1704,1080966173405634672),(1706,9150666047630171045977),(1707,1116994970424639603),(1709,9150593984536695742522),(1710,1117024664419237999),(1711,623996740321928747607938793624),(1712,4464621008332886638617),(1713,4868253719796054703968757376999456),(1714,918831641232777354),(1719,1135039062660997267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3413f8a930c55 0x1e845138ae30286 0x199c1f78c39087e 0x2ba423245db8da2) (w 0x8842778bb1039a 0x24ec52783ad09c2 0x1b4436485db0da6 0x358457486cc875b)) (q (w 0x1b4436484010c96 0x21b436144018d7e 0x76c2568be506e2 0xb9417584370d9a) (w 0x5142ec86d30802 0x171436383ad0d7e 0x1b442ba86cb0722 0x1b2420580470ad6))) (q (q (w 0x5ca1d6c01d0cce 0xf5a200c6bd0b22 0xf5e17582e5080a 0x1644205c01d0b55) (w 0x10fc60943ad875a 0x11a41d6841a886f 0x106c2138ae88837 0xfbc149836b0d9a)) (q (w 0xf7220dc6c9086a 0x106c5ab86c30af6 0x10d41d683ef0d92 0x2da4486880c8837) (w 0x192c315842797ea 0x106c232c13f0286 0x119414b441b8cce 0x106e20d866707de)))) (q (q (q (w 0xd522bdc7cd0c55 0x24922d5c429077e 0xefc169809f09a6 0x26844af88e1084a) (w 0x16ac364840b0b22 0xeb420d86c7088a 0xa2452986bc875b 0x6bc369428984fe)) (q (w 0x106e181801d075a 0x2872212c01d00fd 0x2c3a1a6c2f1069a 0xffc1e58b3f01fa) (w 0x4d4099834d05d6 0x3dc223897508fa 0x102c1d3802881fb 0xb5a1d3c41b0d92))) (q (q (w 0x52c35f8d0b160a 0x102e22886668797 0x111436345ab827e 0x16ae32585ab0b8b) (w 0xb6416a82a517cd 0x17122eccd051622 0x16ac2ec862b0286 0x5042bd86c68b8b)) (q (w 0x1afa2bdc6c9028a 0x102c2d5857b0b8a 0x20c0288bc88817 0x44440645ab8262) (w 0x1dc031806704de 0x2fd41374077826a 0x644010407780ee 0x2f2419280e10b7a))))) (q (q (q (q (w 0x1441378117023a 0x176404380830b56 0x19c0d6402180ee 0x2b62010c02100c6) (w 0xbc13780530156 0x862058021004e 0x199c2bd85d90d7d 0x12b41d840218042)) (q (w 0xed4270842b0d96 0x1b34368836b075a 0xb1c23e838f0b26 0x199c09f86c70386) (w 0x84325840b0d92 0xb5c6748be6804f 0xcaa028c2ab13b2 0x1afc0a586c701fa))) (q (q (w 0x192c20586c900a2 0x12f2010c0270042 0x2e342ca822101be 0x9e155847b0b7a) (w 0x14632587ef1621 0x1440a480270d8d 0x2764010862b0816 0x11ec4ac85bc804f)) (q (w 0x142029c2ab12ea 0x9c02986c70292 0x18ac20586c913b2 0x1e1c59c40278042) (w 0x192c23e832b081e 0x1afc0a681470d8e 0x18ac20586c9004e 0x10ac36540278042)))) (q (q (q (w 0x1a840268a0d00a3 0x43f78b1105b2 0xdac1d6840718da 0x137c40e847d08f6) (w 0x50432586c70d7e 0x9c333813b0286 0x168420580210c56 0x1ac402740218d92)) (q (w 0x11f4181834100fe 0x9e010801d1292 0x9c026c4650d8d 0x23846af40278cce) (w 0x11ec2c983bf0042 0x4fc36386c904da 0x14e33384270c96 0x2f9c10a84b10d41))) (q (q (w 0xdac3688053039a 0x11f413683b90d9a 0x4fc36385930386 0x1b0434084270c96) (w 0x199c01086d30d92 0x192c66586c680a7 0x14c315813b0286 0x9e01386670d92)) (q (w 0xf62026c04d0ccd 0x9a029c04d0d92 0x7f203bc04d0886 0x13401386c90c72) (w 0xe4c1fc408780ee 0x222c12e89110882 0x1b2416c87ed010e 0x1dc029804d004e)))))) (q (q (q (q (q (w 0x16c2e886bc810f 0x8436986cd0a02 0xc84201808300d6 0x243449883931aca) (w 0x13401386c91222 0x7c403b80530c96 0x1e4a029c0870d42 0x216c18e803700f6)) (q (w 0x62c20b825708fe 0x4d40848bc8806f 0x18ac09d864b026e 0x308202dc66700a6) (w 0x4ec32586c90886 0x9c02680530c56 0x102436540778cce 0x2b8c0228a0d0107))) (q (q (w 0x1b0c34380b11792 0x1f84134828916d2 0x8436980011222 0x16401b86d1086a) (w 0x1ec42d824d06d6 0x1d9402d804d1706 0x192c364802700ee 0x199c029862b0276)) (q (w 0x30423787c2806f 0x216c126803707a2 0x1dc3b28b8300f6 0x18ac09d864b00b6) (w 0x199c01386c900a6 0xf643254027809a 0x1b1c0a0862b027a 0x199c01386bf028a)))) (q (q (q (w 0x2f2407040278d92 0x2c1457b8a0b0326 0xb5a01bc02705aa 0x2c44153812b0372) (w 0x20a01bc027006e 0xd2c368814f095a 0x105c1b586c303c6 0xe9c4d5840f0f0e)) (q (w 0x11ec23e84df0d9a 0x1afc0a686c700f2 0x18ac01386c9006e 0x111c3634037884e) (w 0x18ac01386bf029a 0x10aa026c037084e 0x77413186cb175a 0xc743db86d10d42))) (q (q (w 0x1b341cf839d09fe 0x13401086d3003a 0xd241b584270c56 0x2c42029c6c3006e) (w 0xe6c18e80eb10a6 0x109c013805300f2 0xd243648765009a 0x2f8457b4053806e)) (q (w 0x9c57f885315b2 0x22fc0368bc880b7 0x9c1d1831d01c6 0x1b243b2805b0692) (w 0x9c3648053168e 0x14e0268037084e 0x203202dc4591841 0x1de49a826f1032))))) (q (q (q (q (w 0x296a03dc0271926 0x303c36686d1014a 0xa5457b804f03da 0xf42838123160a) (w 0x2d4c35087c300b2 0x1b0c010801d01e6 0x14c02d86c700f6 0x1b240138037009a)) (q (w 0x16ba01bc4270c56 0x9c01b804d9792 0x1360268026806f 0x10c02281a309d9) (w 0x9ec35e80a50d96 0x1e423d86cd023e 0x174364814d0d8e 0x1a8428384270c56))) (q (q (w 0xdc09980dd0f86 0x9c07981350086 0x1afc42d8ba880a7 0x36406e80db00a6) (w 0x9c02680f30266 0x29c03b86c3006e 0x3f401bc027006e 0x9c6a680270d92)) (q (w 0x742a186a0809b 0xf2c3fe8295009e 0x1afc0a4862b17ce 0x192c02686c70296) (w 0x14e0108027006e 0xa5402dc04f0849 0x2f9c1e587fd0042 0x1afc01381490c56)))) (q (q (q (w 0x192c02686c70296 0x140c0284077806e 0x1b3467986c300ee 0x2c1416c819900a6) (w 0x18ac5f383cb0ffa 0x52c35f80270292 0xdc325804d0d8e 0x1de283804680a3)) (q (w 0x33cc3618051175a 0x2c140cc80530d9a 0xf2c3fe82d90da2 0x52435f862b17ce) (w 0x7402686c70296 0x192c01380210da6 0x1fb435f401d806e 0x7401b864b0296))) (q (q (w 0x22fc03a812280a3 0xa8c580821f01ee 0x52402886bf0c56 0x192c01386c70296) (w 0x2fa200ec01d006e 0x13400e402781ee 0xde1a981bc803b 0x16ea026c6c9004d)) (q (w 0x13dc54e81b7006a 0x23ea028c16d1026 0x5b40b2816b1816 0x1440b688131302) (w 0x16fc0db824880a3 0x6cc0d084f700a2 0x133427b80510b7e 0x14429c848280a3))))))) (q (q (q (q (q (q (w 0x14c3cd802280a7 0x14e2b480510722 0x14c305850705c5 0x14e02885390452) (w 0x12d414f83910a99 0x136203ac05100a6 0x13dc28e81b30946 0x14c25a81b700ea)) (q (w 0x155c33d405380a2 0x156437d40758df6 0x20e0a0800e80f7 0x1b5433481450db9) (w 0x2966788296810f 0x343a055c2c300fd 0x2c65c28bbb18ca 0x1f6206cc2a51525))) (q (q (w 0x3765b58c9514e2 0x16d206fc0cb1639 0x309437840e38296 0x1114071c11901c6) (w 0x150c29340eb88a2 0x44606c8d0d01e7 0xfe41be80c31a71 0x9cc2cf81111a02)) (q (w 0x4fc339880f0cd2 0x111468282e705ca 0x19cc40980eb08a2 0x1cca088c451027e) (w 0xe0c1ca871102a2 0x3cc399411787f2 0x113408b8c5f01b2 0x151413984491026)))) (q (q (q (w 0x3ac682880f0dba 0x114422281110e5e 0x243459187da81b3 0x11e403f40f394e2) (w 0x303a088c015188e 0x197c1c185271182 0x34040f58b9b07f2 0x204c2268111054a)) (q (w 0x311c4078bcf0892 0x341406c86570caa 0x3ac2288445002a 0x195409d867081b3) (w 0x364075cc630c6e 0x2d1206cc451088a 0x16340998135008a 0x45e076811196d2))) (q (q (w 0x14cc13f87d505a9 0xb42ea84f318de 0x2da408888c3017a 0x1cbc2248813089a) (w 0x203c36e81ff0a8a 0x5401080d9022e 0x9342998c5e8043 0x24ba016c25304ae)) (q (w 0xaa41528c5f0236 0x4cc01682d505b2 0x8606c80210182 0xb64a28143160d) (w 0x38405b810918c1 0xae41af40e18236 0x4d405b8c6100da 0x216c1f780e10266))))) (q (q (q (q (w 0xb4015819303da 0xb5416c82a9054a 0x77c01080d9086a 0x19a40a1862c81c3) (w 0x934299802c8223 0x84070825304ae 0x8622280d903be 0x19d2070c5a10f69)) (q (w 0x45e39886f5028a 0x42c30a83590b19 0x1a94283805903ca 0x20e4033862f06ea) (w 0x1ee45c885828237 0x1d7c02c80550216 0x20e403386a50a12 0x229c2b9411b8236))) (q (q (w 0x13b208fcb7705f6 0x2ddc02180450b06 0x1f640228043023e 0x1fcc37a41238236) (w 0x1d7c08f86bf0246 0x1f6403180450086 0x16428486a50236 0x47e27f86cc8237)) (q (w 0x1f62091c49f0fb1 0x4ae00787db029a 0x18da0a0cbd50e21 0x90c286414f88be) (w 0x22e1fb808a82a3 0x1bf20c5c1051715 0x1c4a0c8c84712a2 0x1244281832d0f5a)))) (q (q (q (w 0x125424982ef05d2 0x5bc0b4816d18d2 0x1334692856900fe 0x64e0b6816902de) (w 0x5bc15d84f116cd 0x666364816d02d2 0x15b40cc8cdf0325 0x6b6692807e8327)) (q (w 0x30aa0dbc97f0e7d 0xe5c0e68ab902ea 0xba40b785e9183a 0x64c24a816d02d2) (w 0x5d63898047033e 0x6e630280770e25 0x124427f8a690e25 0x6b20dec50905da))) (q (q (w 0x6f40b6816902de 0x11c47f871283fb 0x31a400084ad14d2 0x8a40fe842b067e) (w 0x64c3a382ed0922 0x14240b7816d02d2 0x1b240d681e48327 0x5b40b481bd0326)) (q (w 0x5d426c419382de 0x124465c859b0856 0x5b40b4869f092a 0x64c39f860502de) (w 0x1cfc0dc807e82eb 0x2e4a0bac1750326 0x5d40c9c199002a 0x337c0b6816902de)))))) (q (q (q (q (q (w 0x24345fa869082eb 0x5bc680802d16d2 0xaac397816d02d2 0x5d424a84970b76) (w 0x5b41de8c688333 0xa5a0dcc16f02d2 0x5bc266833f1a6e 0x5d4397816d02d2)) (q (w 0x1d1c18c8824837b 0x68c0dc85690aea 0x5a40b78199037a 0x10d40ba872f02da) (w 0x5bc0d386df100e 0x125424b85bb02da 0x6dc2894199900e 0x51421a827f137e))) (q (q (w 0xafc5ba872f0ce6 0xccc389804702da 0x12440b4816f036a 0x125c2dd81990542) (w 0x6664038175092a 0x133469281b900fd 0x5a40b685690332 0x6640d641a782de)) (q (w 0x6d60b6816902de 0xba40da833f1881 0x280c39f83710e26 0x6de0ba872f06d6) (w 0x6dc0dec1ad0855 0x5bc0b681690332 0xcfc2858824836f 0x5d439781b7036a)))) (q (q (q (w 0x1d1c0b7816d02d2 0x114c38941b5834e 0xcb427f842b0aea 0xbbc17484910e7e) (w 0x2ff20dbc16f02d2 0x5a40b6816f1a6e 0x124c0db851b06d6 0x5d43978747092a)) (q (w 0x8560dc81b483fb 0x6d410a857503f9 0x23aa0d3c199034e 0x5bc0f8802d1932) (w 0x5d4397816d02d2 0x11ac34841b5983a 0x251403e8bf5192a 0x52c0a686730cae))) (q (q (w 0x30740da8b750f82 0x124c0db8d370a36 0x1a7c0ba872f092a 0x5bc0b681690332) (w 0x6e42b48575034e 0x5a40cc81bc80fb 0x6de03e816f02da 0x1fa0dac1b5034d)) (q (w 0x5b40b4816f1972 0xb220dcc07d0332 0x34dc0dc89e1046a 0x6d439f84ad02ea) (w 0x5a40b681b718d2 0x1ffa0dac74702de 0xb45b48bf5121a 0xba40b781b51a02))))) (q (q (q (q (w 0xbbc176816d02d2 0x6d60d381750e5e 0x96c05380b701c9 0x32545fa809d0d22) (w 0x5343398657128a 0x6d45ba81450296 0x5b40b4816f10ea 0x1d1c0d381750e5e)) (q (w 0x1f40d640a7836e 0x5bc0cc80a7067e 0x1332053c16902da 0x5bc0cc80a7035a) (w 0x64c03e816d02d2 0x1f60b6816902de 0x55c0ad827d19e9 0x26400f806d163e))) (q (q (w 0x65401b40a780fa 0x5a61fa857e806f 0x5b628283370bfd 0x5be0c888470da9) (w 0x29c0bac07d1809 0x29c09688a2814f 0x940ad8cf4825b 0x29c0858109025a)) (q (w 0x1a0a053c07d0132 0x1f411e412d80fa 0x64e014807e8323 0x666175832f06a9) (w 0x1e1a0d3c07d05e1 0x1f43d841ad80fa 0x6de03e8858836b 0x204a0dcc07d1255)))) (q (q (q (w 0x1f41b141bd80fa 0x85603e895a83fb 0x26aa10fc07d10fd 0x1f4006422180fa) (w 0x1e03e8006801b 0x2ba211ec07d14e5 0x1f43b0426380fa 0x9ce03e844a84df)) (q (w 0x11c2144c07d0c31 0x1f4485429780fa 0xa8603e8b12853f 0x2eda151c07d173d) (w 0x1f444c42a580fa 0xafe03e8bec854f 0x2112141c07d0505 0x1f453742c780fa))) (q (q (w 0xbae03e85fa85d3 0x21da176c07d1581 0x1f448842ef80fa 0x98603e826085e3) (w 0x30a17dc07d145d 0x1f41c740c380fa 0xc7603e85928607 0xbf20b8c07d02e1)) (q (w 0x1f403c42fd80fa 0xc8603e8bea80f3 0x177a192c07d0fd1 0x1f4040432d80fa) (w 0xcde03e87cc8103 0xdf21a0c07d1815 0x1f41c0434980fa 0xd5603e84188697)))))))) (q (q (q (q (q (q (q (w 0xfa1acc07d0939 0x1f42d9403f80fa 0xd8e03e87d486bf 0x54a1bac07d0b61) (w 0x1f4077415380fa 0x9d603e827481df 0x9a21bec07d0c11 0x1f467a426980fa)) (q (w 0x40603e81008703 0x4820c6c07d0319 0x1f41ee412180fa 0xe3e03e86c48707) (w 0xf62136c07d04d9 0x1f42fe439d80fa 0xa7603e829c873f 0xd321d1c07d07ad))) (q (q (w 0x1f407e434d80fa 0x9e03e802681fb 0x14aa03ec07d17e1 0xe9e2cd82df05c2) (w 0x14bc0e6827f0065 0x14c21d6c23b04ca 0xec616f82e10b3e 0xf541fa829d0e05)) (q (w 0x15a438582df05b6 0xa7621585750e02 0x1c2c14e83a70e19 0x1a9a14ec42b0ad2) (w 0x1c1417082db0942 0xb6c250429d853a 0x279c38543a785c2 0xb6c21584cd0e0a)))) (q (q (q (w 0x140405543b985c2 0x294c13f82768157 0x76c161870b0476 0x1c1213bc29d0e0e) (w 0x1bac13b8569074e 0xb6c4f342778d4e 0x2ac35342e185c2 0x1c1a055c29d0e0e)) (q (w 0xb0c0d7829d0772 0x1c3414e87070a02 0x9de13b86a7101e 0x9dc36b83b1067d) (w 0xfd454c8702853b 0xb7c16d83d507de 0x1674385870d0e02 0x1b5c14e80ab0046))) (q (q (w 0x8941c040ab84ee 0xa76142837a84ef 0xb0e16f82db07a9 0xb6e05581e50d81) (w 0xb0c1fa856d0e15 0x1c02161c0ab0d82 0x2ac36082c30af2 0x15dc36042c38e06)) (q (w 0xbc449642df8156 0x15b4170870a86f7 0x2ac36082df0e0a 0xe5c187863085c3) (w 0x1fec47d85e9033e 0x1bac0ca86ff09d2 0x6bc38683910586 0x1c1428282db0ada))))) (q (q (q (q (w 0x5435384b705be 0xb8438380ab0d82 0xb7c382850500fe 0x1b0400a86a7096e) (w 0xa6464740ab8156 0xa66061851e835f 0x2e5a161c10b0a6d 0xb0c30a42db85de)) (q (w 0xb6c11b830a85bf 0x115400289e50aea 0x9f455b8583012e 0xccc19c82df0a6e) (w 0x8dc24483e6846f 0x14dc5b185370216 0xb7c1618582846f 0x8de29b8237106e))) (q (q (w 0x14da097c0cf025d 0x32c3eb42c3951a 0x8dc0d482c3019e 0x354211bc59b0a6e) (w 0x16409b42c397fe 0x42c0ab858285b7 0xb7e16d80d10196 0xb7c2cf80cb0d09)) (q (w 0xb7e16d80cf05b6 0xd1c06c80a50a89 0xb6c060893d086a 0xb7c11b859f0046) (w 0x43c411890e814b 0xb7c19c80a50352 0x2a9c2c740a5846e 0x2fe40fd41a99062)))) (q (q (q (w 0x40c18381db0d9a 0x15e42ba856b0352 0x53447641a98b96 0x1d5437b86cd0c7a) (w 0x18402f85ec83f7 0x1524415405f8156 0x5427884f880c3 0x20d216fc79705b7)) (q (w 0x1aaa170c2df0a82 0xb8416d84b7138a 0xb6c25b86ab05ee 0x41c6168bc30aa6) (w 0x1acc2bc82df0576 0xb6c25b81e50aee 0x42c16d84b70b12 0x134c1db42bb85be))) (q (q (w 0xaee15d853e85b7 0xaec03f42df8146 0x16141b9814e85c3 0x85a0a7c2bb0b02) (w 0xbbe39983d109ea 0xb82116c2bb0459 0x354403f43078a0a 0x10ac3b1430b8576)) (q (w 0x414011807f1266 0xc62187c2bb062a 0xc54082842d086a 0xcfc39987550e4e) (w 0x10ac3a5430f861e 0x24cc15d87170146 0x1cca051c315020a 0x261c43584451a1a)))))) (q (q (q (q (q (w 0x4142168b690146 0x261c0514347862a 0x4141a3830f0dde 0x268c2c340a3862a) (w 0x10cc0518005048a 0x28e0048105062a 0x1d8a187c2bb0a49 0xaec28a43478aee)) (q (w 0xe9e2f58aa8872f 0x67417d89fb0cb5 0x22840aa8513039a 0x15b42b484c50d9a) (w 0x55615d8727008e 0x14bc36685770139 0xc40aa8755033b 0x31140d2827f0016))) (q (q (w 0xa84002827d04f2 0x1ccc2ae863d0dee 0x244c21a86bb0dde 0x28c08289330e2e) (w 0x134c0d440318576 0x15ac417827d033e 0x11240188579014a 0x1aec4898433074e)) (q (w 0x4144f480470146 0xaec0ce40318576 0x1d5404982ee82ab 0x11a413f842102aa) (w 0x10bc26985b88127 0x28c002809302ab 0xebc0d383b30e4e 0x552049c105131e)))) (q (q (q (w 0x24c3994155888a 0x31140d2800b02aa 0x1bdc4f4827d04f2 0x1aec0828031101e) (w 0x30c437b400b8146 0x9f441881e102aa 0x1aec4f481050016 0xaec03b400b8146)) (q (w 0x4144f482788063 0x1c5c018807e80ef 0x10b2049c2bb0436 0x28c049800b090e) (w 0x1aa2049c10500ee 0x1ac42b48059064e 0xecc393821b166e 0xebc0058231090e))) (q (q (w 0x28c35d829b0126 0x1c5c018807f00ee 0xc2c005c2bb0436 0xebc0d340778146) (w 0x1fe139842d0332 0x1d8c2eb85750e4d 0x1da049c21b00ee 0x1fd20aac21b068e)) (q (w 0x28c32d8093047e 0x1d54366800b0dc6 0x1dc3b181550ad2 0x2e08288270436) (w 0x196a03bc06b0261 0xaec63940938966 0x55615d852e8147 0x666190845708f9))))) (q (q (q (q (w 0x9920cec2bb038d 0xaec3e241a98576 0x78615d822e838f 0x2672117c2bb0595) (w 0xaec5d642318576 0x9ce15d8a6a84cb 0x180214dc0ab0c05 0xaec43c40ab8156)) (q (w 0x11e15d80468597 0x2312177c2bb13d9 0xaec61542fb8576 0xe9e15d857c8617) (w 0xbe21d7c2bb0abd 0xaec2a142f98576 0xd4615d83508763 0x168a05dc2bb0175))) (q (q (w 0xaec0e243b38576 0x64e15d8192838b 0x6a1d6c2bb0759 0x33c099401b8576) (w 0xede0fc822c8577 0x11d21dcc5970859 0x1f410043bd802a 0xabe27e82ae8403)) (q (w 0xd6a1e5c56b0935 0x546af43d789fe 0xc46004831087b3 0x348a1eec3910701) (w 0xf8c0ad83e309ce 0x8c17043e7959e 0xfe60e9842c87ef 0x10263968b51008d)))) (q (q (q (w 0xb82205cb151231 0x29e4170440f9a82 0xb4e60682d2882f 0x106631d81490cb1) (w 0x1942210c42b0c39 0xf9a11fc71b047e 0xc8a212cc970666 0x10ac270871d0ade)) (q (w 0x35c12e8aef0a96 0x9fc1558569002a 0x7c4549844f0fda 0x9744e5871684bb) (w 0x11c28085070b96 0xe2408e808484bb 0x7c4549806b1596 0x141c12e87690e2a))) (q (q (w 0x15a08ec0470a0a 0x1943ba80850306 0x1ac1c481f11526 0x35c08e8cef1a1a) (w 0x21602385010a0e 0x1945a5878d0fb1 0x1bdc37a806b0712 0x35c042886901c6)) (q (w 0x11c28285010296 0x22fc631406588d2 0x12bc1f2408581ae 0x7b45cd8cc90c82) (w 0x2dac0548001128a 0x10ac042806f001e 0x5400e8d3310a6 0x318c319863d0832))))))) (q (q (q (q (q (q (w 0x140428280651372 0x35c0a480470a0e 0x3c40bb406588d2 0x21669980650c8e) (w 0x324c0ad812d0701 0x121404280f71a66 0x35e0188650810b 0x214c57f8125189d)) (q (w 0x35c02385071172 0x14b2042c065010a 0x120411281ff095e 0x21543208b5d0b96) (w 0x35e0f382d70366 0x19ec33e82cf0341 0x6cc43980d70286 0xb5c2558111037e))) (q (q (w 0x21540f3809b1472 0x8d41268257005a 0x318c0928015003a 0x5a4024409b810a) (w 0x2dc0608c610002 0x15a4458867b0166 0x318c3368675126a 0x1cac053808e8093)) (q (w 0x10ac49a81ff1162 0x1240a1863b0c66 0xb414882230222 0x79c13f85070a0a) (w 0x26c16c82d5008e 0x318c00a801d024a 0x1404023402d810a 0x23e016863d0093)))) (q (q (q (w 0x23c0a180490ced 0x1bda016c085005a 0x2dc1ed40858092 0x77c6998935001e) (w 0x46402385070c66 0x23e234802d00ca 0x21a204dc5af03bd 0x2f405b87d91a66)) (q (w 0x77c047814d0136 0x194234802d0232 0x141c44a866c805b 0x21ba047c0b7008e) (w 0x325433640d78062 0x23c06b80470a0e 0x21a40a28bf50232 0xb423480650232))) (q (q (w 0x3c645c8046811f 0x183208ec06b16a5 0x1404005811d0f4e 0x30c208ec06b008e) (w 0x11a4042811d0092 0x1ac1e0808f005a 0xb7a024c02d011e 0x2ec437408f8b36)) (q (w 0x4b62cd82e0823b 0x5a632d88a10601 0x8220bec44502f9 0x318c0c1ca711646) (w 0x276429484bc8343 0xb820dfc0d90367 0x1940df81e7846e 0x68609f81a1067e))))) (q (q (q (q (w 0x19a466c858b1a01 0x3d405741bf9a16 0x171c50a82c716da 0x684685813f037e) (w 0x82612f8192837f 0x60c0df8065067e 0x29241fb4183827e 0x171c5b5833f0422)) (q (w 0x19400a818318c6 0x60e23482c50342 0x169a0d0c3770ca9 0x1e143ed41bf96d6) (w 0x88e5b58d3301be 0x37c01e81290621 0xaac4ec8133026a 0x4a63e582e0807b))) (q (q (w 0x3dc0238507007a 0x2bc0c182230e22 0x4cc09a80df0086 0x1f6a01ec18301ee) (w 0x97c47e8b811286 0x3cc31b40af94e2 0x68401e86710276 0x22e4170403d8306)) (q (w 0x167c1c0811c81bf 0x2c8c0c5815b067e 0x68c19f40f394e2 0x1ac342886f0a0e) (w 0x3cc09981350196 0x1a2409940cb94e2 0x3ce0ab810b124a 0x24340658a7111fa)))) (q (q (q (w 0x18b409d86688197 0x7b43f2831e8447 0x100c2028153054e 0xe143dd826f068a) (w 0x18f409d8676844b 0x19041d3863a849b 0xb341a184050fca 0x664190847d08fe)) (q (w 0x7f41ff81b884af 0x19d212bc25703fb 0x10143f2867b074e 0x11f423f831b0686) (w 0x4ec0fe81990642 0x684112824d04ae 0x7f6065803d0306 0x896190844308f9))) (q (q (w 0x1fcc1a8842b0ce9 0x77602e81dd0cfa 0x77412bc3a30acd 0x189410a8477035a) (w 0x14241128bd10cda 0xcfc01081dc844b 0x1894336822508f6 0x32c01e8015003a)) (q (w 0x304c32041dd83fa 0xcfc010856b0c86 0x1f720fec47b086a 0x8962b083d918ee) (w 0xbb40cc81ad04ad 0xffc2028215044a 0x14240ee813b03fa 0x6840658223007a)))))) (q (q (q (q (q (w 0x25241c741998306 0x664126826f00fa 0x32c01e81830342 0x353400a80fc8197) (w 0x19f201ec03d0196 0x3ca065c6430276 0xe82079c10b0576 0x3cc0218045077a)) (q (w 0xf447e810b026a 0x19ec09d8640807b 0xf601e804681e7 0x68a0c1c0b303c1) (w 0x33941c841998a02 0x296444641a19a1e 0xdbc2ff86850fe6 0x540ab82110aea))) (q (q (w 0x94c49741ad808e 0x246048800d15ee 0x10402c89350359 0x6b63df80ed0f7a) (w 0xd8c00389d90055 0x30404881ad00e2 0xae3df87bd0082 0x346c1e541ad8fde)) (q (w 0xaa442a845d05ae 0x6b4015802102ca 0xf46368015003a 0x1fcc2ff4165867e) (w 0x9fc16b8575039a 0x244342833f111a 0x29c40708d05008e 0x5400e8c6d02ca)))) (q (q (q (w 0x1ef402080590182 0x24601e87bf01da 0x183c0858cfb0315 0xcfc3eb85af01da) (w 0x2c8c00a801d0122 0x3043df87bd0082 0x15d40e24041807a 0x101c23740e1846e)) (q (w 0x6b64a0808082cb 0x11c060878501c1 0xf4048833f0082 0x77c06785ae807b) (w 0x26a020c03d00ce 0x64033803d02ca 0x102048c0cf0266 0x33c04880e9080e))) (q (q (w 0x53439840198032 0x4da020c6f50c76 0x11ea00cc0cf0032 0x8dc06c80918402) (w 0x187401e89b905c2 0x64033804700de 0xcfc06781370aea 0x111c07e847a8033)) (q (w 0x32c57180f28137 0x110419f82a30ad6 0xddc23d847f086a 0xcc418287d88197) (w 0xffc10a807d063a 0x1bbc59180190196 0x4cc06080d10136 0x34404d816f007a))))) (q (q (q (q (w 0xf437781330182 0x74345833e80fb 0x15e444b818b0c1e 0x1f4076810901ee) (w 0x1f65918019007a 0x62c307868b0039 0x42407b8579112e 0x2c8c00c803d01da)) (q (w 0xf3a04dc07d03a6 0x2c8c00c860f027a 0x1efc48683048197 0x243431740cb8196) (w 0x1f643df83770276 0x6401e80cb0cd6 0xd341be40cb9646 0x32c3df844712ea))) (q (q (w 0x1f603e83a90136 0xfa403b811d008d 0x1f640a6814b001e 0x2c8c00c803d0fb6) (w 0x2ec2a7407780fa 0xf8c01e80c11386 0x1942f9409b808e 0x11c08c820900cb)) (q (w 0x26c40f825907c6 0x1de03e803d00ee 0x4c403181230fb5 0x1dc07181df0182) (w 0x1f45918019007a 0x3dc09188c280c7 0x2c8c03e80630212 0xd92031c019007a)))) (q (q (q (w 0xc1c02340778692 0x15e40b1825a8137 0x132c1d580e5005e 0xe4c1518411078a) (w 0x15ac00c803d070e 0x101c23f80c1080e 0x32e27e82e0805f 0x21a070c4a509b9)) (q (w 0xf419f80290b3e 0xf22031c07d00c6 0x18c09980d111fa 0x41c09a80450086) (w 0x1ef4624404380c6 0x58c0af8161028e 0x23f43ec800f00e2 0x3e00c803d00c6))) (q (q (w 0x1f64017819115d5 0x6401e806311fa 0xfa2007c043001e 0x1f645ad85f511ca) (w 0x18c47e800f1036 0x20a021c019007a 0x10c575860f005e 0xf4007881b0fb2)) (q (w 0x3e03188fd0032 0x30405782f30265 0x6401e80e303be 0x37200cc00f00c6) (w 0x4644dc81bf0296 0x18c007801916ca 0x55c357400f807a 0xbe11c81e08033))))))))) (q (q (q (q (q (q (q (q (w 0x8b201ec4ab0591 0x15246134043816a 0xb2c2d2841c808b 0x1ad2031c2e10486) (w 0x3e40d7407d96ae 0x2be57c86ca8107 0x1b2a060c20305c1 0x2eea06ec6cd09fa)) (q (w 0x71a072c1f7055a 0xc6438d40e984fe 0x10d448a40ed937e 0x1b0c652871c81e7) (w 0x3e637686d90e36 0x152414385c30f8d 0x41e2ba8d5a81fb 0x6a208ec50b0021))) (q (q (w 0xc04327412383c6 0x4041e182a08263 0x15440198981034e 0x4ee0de8a7c8203) (w 0xb8205dc59f0175 0x6f421241478a6e 0x5bc0aa41638696 0x47e08f86c282cb)) (q (w 0x9ac1bd416f85c2 0x2ee05d80468317 0x3b618c80ed0ea9 0x646246848f1379) (w 0x1d520d7cca50e71 0xeb437341bf8762 0x74e6ab82e0838f 0x190a0eec1a30db9)))) (q (q (q (w 0x357417041e38812 0x257412482b083ef 0x7f63fd828118ce 0x3020e0c4350381) (w 0x1e2426440c18b36 0x263c4c082968403 0x16fc12789b68407 0x18b2104c4e91126)) (q (w 0xc5c2f441238246 0x10a2111c4e90f56 0x6f410f8b190412 0xff44c08cd50532) (w 0x2845fd41bd89d2 0x1092050c3570632 0xc64285843506d6 0x309c2d281548413))) (q (q (w 0x8961da82a4843f 0x58c1a58a9b0815 0x8b6199833f09d2 0xe9400883f517f5) (w 0x90e228886b07f2 0x13a403483fd0185 0x5741278a768187 0x1b9c2ce875c82bb)) (q (w 0x5760ae894e8493 0xca126c5d10df9 0x26dc47d8d0f0362 0x13a41308cd48067) (w 0x11ec49882f08363 0x1c4427f8732849f 0x95e689871a84a7 0x11f212cc44704dd))))) (q (q (q (q (w 0x96e0dc82f10512 0x93c136841305e1 0x8fc12b82c0849f 0x484134871b0ade) (w 0xc1c365423f873e 0x976116804e84af 0x892102c4cf0409 0x89622284e9071a)) (q (w 0x6e4136ccc10705 0x1b64349862c84df 0xfac45142818dc2 0x56c49a878500de) (w 0xf8c00a83810436 0xa1e5b4861082b7 0x58c2748a9b12d1 0xc342a641638696))) (q (q (w 0xbdc0c8803a8513 0xfcc1f88371137e 0x6460ad830e8077 0x11c140802b0021) (w 0x2f3c636854715f6 0x35446ab8533018e 0x644011859f1a8e 0x56c3b181dd02b6)) (q (w 0xae0ad8763028e 0x18741c88289028d 0xae0ad802b008e 0x31e0d6816b1a69) (w 0x2d5a0b5c7e707a5 0xb8435a8d510ab6 0xac07885750ad2 0x94c17040f182b6)))) (q (q (q (w 0x56c07881ad8a8a 0x316c08a8c3481e3 0x4560298ce50512 0x7765e583f5050d) (w 0x118c0f88bf507b1 0xce42c64253890a 0x1b62140c0090212 0x2641dc42878062)) (q (w 0x77406b81050266 0x19b20eec01102b6 0x141c38e871b086e 0xa1c0ee8485008e) (w 0x15a40ad8281028e 0xac07881150aea 0x1c4401882e083bb 0x3c408a853703ba))) (q (q (w 0x2eea015c02b02b6 0x6f401a81ed18b6 0x313a018c0511a1e 0x19446828afb18da) (w 0x314445e82fb0c66 0xcfc00883f5008e 0x5438b871b01f6 0x3c6084821680a3)) (q (w 0x24343068bf502d1 0x108c00582930572 0x14419f801107ea 0x7760ad802b05c2) (w 0x19046828afb1a6d 0x2f2c63680470d26 0xdc419f80110526 0x1440ee874f0eaa)))))) (q (q (q (q (q (w 0x7760ad802b05c2 0x261c1b8833f0239 0x56c02881dd0492 0x317a028c2e10056) (w 0x31b426b8d0515f6 0x4741808654823b 0x1cdc19f801105ee 0x1443e587310e22)) (q (w 0xfdc015815b05c2 0x872028c02b0856 0x3c208ec125155a 0x94c16e40f18672) (w 0x28c10e41dd96d2 0x11c07881dd03db 0x92405c83f5023a 0x133421582e10a6a))) (q (q (w 0x144018833f0022 0xc4094815b0056 0x1460ad802b00a2 0x56c0288421008d) (w 0x2a4c4a2402b8056 0x540b74051856a 0x56c01580150b22 0xa4c266881481e3)) (q (w 0x3c400a86c7067e 0xac0ad86c717c6 0x205c56c40f1802a 0xc42a681a118b6) (w 0x54186885509d2 0x5405d86bc8063 0x1b2a05dc0150d86 0x13c05d842b05be)))) (q (q (q (w 0x56c36180f10062 0x502015c0150056 0x9b2018c585029e 0x111404840bb867e) (w 0x3c600a83610123 0x25e41df82050851 0x83c11081a71906 0x25d40da810502ba)) (q (w 0x54222817d08f6 0x3c4048c091023b 0xd6418741418056 0x53e01581410046) (w 0x5be0ad8763028d 0xbec166839d0439 0x3ec023817b0d26 0x5f629a8249130e))) (q (q (w 0x56c19f80110322 0x53e015814f02de 0x5be05184ad0cb5 0xc3c13784050371) (w 0x104c12d41918046 0x6440a741a18372 0xe2c2f4414f8056 0x13a40b887fb04c6)) (q (w 0x9a40f680108323 0x26c29b8249067e 0x14d417041b5808e 0x56c023861d036a) (w 0x5040a7802b036b 0x506015814f0242 0x63406fc0df008d 0x4a0a7c42b02b6))))) (q (q (q (q (w 0x1a3c1c04013801e 0x1b60368564831b 0x3ac0d9c4510365 0x184422d860c8373) (w 0x31b45fa8afb189e 0x776682890d16d2 0x7b60828c230265 0x34840338c23026d)) (q (w 0x6cc67782f703da 0x2f2c1d9890d0026 0x4c007801503ba 0x121433641dd8056) (w 0x83e319886f0286 0x5e60bc83d70c19 0x5e405e8cdb026d 0x2da4009820f05ee))) (q (q (w 0x10340a1866c82f3 0x2ce409a8059141a 0x4c0bc83390212 0x77415c84d70372) (w 0x11c0ad802b0026 0x2da45fa85fe82f3 0x6cc33a41b9921a 0x49a0d9c659027e)) (q (w 0x16bc22882ab01b6 0x50c33a80f713b2 0x1cc40d981b90c76 0x1c5206dc02b02f2) (w 0x1674139412784e6 0x1f6c437860d0d0a 0x24345b48bf50fae 0x92417d821c82f3)))) (q (q (q (w 0x11c0bd8179061e 0x36c0ad802b0026 0x3ec34982cc82f3 0x5e4023830f130e) (w 0x36c0ad802b0026 0x14d4093874a81f7 0x36c0ad80fb0e62 0x2c40dd8c5a81b7)) (q (w 0xd8401980351776 0xac007801500a6 0x584028403581b6 0x19c08280f702be) (w 0x243403981370266 0x8d40c181f10fda 0xb72028c1f105b2 0x87418d8125090a))) (q (q (w 0xfd40a4814303da 0xb8405c8249059a 0x10ca039c61d0026 0xce4084816b0496) (w 0x14409480730163 0xd84023861d02f6 0x36c015800f002a 0x11a028c15b006a)) (q (w 0xd429a8073838a 0x1ca01ac05102b6 0xd4028c02302b6 0x2da45fa80d6806b) (w 0x1943888651005a 0x2fd434240658a0e 0x19a409f8bcf16d2 0x167c01485450222))))))) (q (q (q (q (q (q (w 0x56c140806505c2 0x10ac023802b001e 0x1a5c09a4035806a 0xaa032c00f0266) (w 0xae01a8015003a 0x1b2c01ac505008d 0x3c408e40d7802a 0x36e0a0800f0056)) (q (w 0xac06d817d05c1 0x36e0a0801302b6 0xac06d81910369 0x10ac08a814681b7) (w 0xfdc01580db029e 0x3c60ad876281b7 0x36c078814f0055 0x11c0ad861c81e3))) (q (q (w 0x13ac07040fb81b6 0x8840a982a7036e 0x290c23e87bb178a 0x9c469d40e1870a) (w 0x3fc063818101c2 0x542ba83851696 0x8fc00040c78056 0x11c28380150aea)) (q (w 0x3c406d80fb018e 0x10ac07d40c78056 0xac0788121018e 0x68c048802a818f) (w 0x31c00a86bd01ba 0x1b4c02782f88123 0x31c36586cd0122 0x18a4369404f802a)))) (q (q (q (w 0x1af420d817108f6 0x31c015804d0cce 0xafc4394091802a 0x8043fd83b50bd2) (w 0x141402d885509d2 0xac0278091008e 0x5406386d10d96 0x106c54c404f80a2)) (q (w 0x14600a804d0856 0x1af40288c130da5 0x106c23d84350cce 0x31c026804f0856) (w 0x54368802b002a 0xae0278569018e 0x13e01581a30da9 0x2ffc02340518ec6))) (q (q (w 0x32c01480870123 0x8ec01586e10dc6 0xf743b181a300a2 0x1461ee876303a6) (w 0x5ca063c00f0759 0xac36a8bbf11e2 0xd8400781c68197 0x1441ee80cb0452)) (q (w 0x8a4063836081b7 0x14602883dd0196 0x167c028884902e5 0x2028c3dd01b6) (w 0x1b52063c33f0412 0xac114820717fe 0x32c4fe80128197 0x1b9c36a84ad008e))))) (q (q (q (q (w 0xac36e86e10dc6 0x9426580768197 0x17bc0ef8267053e 0x15459c876706d2) (w 0x4c17d864f0666 0x11c0bd80c7001e 0xac37a86fb0de2 0x31a012c0510452)) (q (w 0x94625822900a2 0xcec08b4055808e 0x8ec01583331672 0x30c41998b3880ef) (w 0x1de00983f500ee 0x1ccc5a1876f0319 0x1da402a80770e62 0x1560128229008e))) (q (q (w 0x2ce433d82850a25 0x1de3aa81db0666 0x11ac30880f71451 0x52c036806b0466) (w 0x1dc007807b00ea 0x9402a8737008e 0x2012c02b0196 0x72a01dc33f0076)) (q (w 0xac3788251067e 0x2fd40b7874a80ab 0x414982c90572 0x8ec3068357067e) (w 0x55203bc2290016 0x1dc49e84510f1e 0x8ec01580910dc6 0x11c012805100aa)))) (q (q (q (w 0x14402a823b1066 0xaba02ac047004a 0xac37a86f718aa 0x11b451485fe80ef) (w 0x45c22880f7127a 0x2972048c02b0082 0x18f422880f7127a 0x24419a800b1862)) (q (w 0x1dc0a6814b0466 0x11c02a800f0026 0x23fa03bc051004a 0x1cc439987110ede) (w 0x9402a801300ee 0xec5ab4055808e 0x1d3c38d87630452 0x28a4308403b8eaa))) (q (q (w 0x11ac22880f7127a 0x52c506823300b2 0xec009807b00ea 0x1c6c3aa874f06e2) (w 0x9402a86fb0e6e 0x2012c0510056 0x1bb4081803b8be2 0x8a401586f5045a)) (q (w 0x11c019848100a2 0x17c43884055804a 0xeb401240758e62 0xcfc01d407780aa) (w 0x1dc3a7822d0e36 0xcc24080510452 0xd9a01dc025008e 0x1de1c4806b0446)))))) (q (q (q (q (q (w 0x32e01280510459 0x153c07281ef189d 0x4c02985f115ce 0x14c01e8b8480a7) (w 0x52c1fa82330122 0x1204009823b0056 0x14406580750066 0x9402380330902)) (q (w 0xf602a803b0026 0x1ec03b85f10e35 0xec009803d0e9e 0x9402380330902) (w 0x226c12640258056 0xee01586d50dee 0x11c00d8bff130d 0xf6012803b0476))) (q (q (w 0x53418d89cb0599 0xec00d87cb028a 0x1461878025007a 0x1f2c4c383350a69) (w 0xf4009803b00a2 0x9240fb403b804a 0x1bf201dc0250076 0xac36a802509ca)) (q (w 0xd601586f5006a 0x1b8201ec3070ea1 0x11c01e8ca5060e 0x87a01ec035004a) (w 0x8ec374833f0db6 0x14dc06340518a6e 0xf60128229007a 0x105c6528025081e)))) (q (q (q (w 0xd201ec035007a 0x146012803d00a2 0x11c0bd818502a9 0x9401e853500a2) (w 0x6bc36e403d806a 0xf60128035007a 0xd94235893502d9 0x187408b838900d6)) (q (w 0x8cc170802d0a0a 0xf401a80470296 0xbfa016c02b0076 0x270c3eb803b862a) (w 0x1e040f081f90166 0x1a12028c0f70476 0x2cc2ce89c30076 0x1e040f0805103f2))) (q (q (w 0xb340bd80f71452 0xb429b85350636 0x5340a58233008e 0x9401a823b028a) (w 0x1f2c04d402d807a 0xb6012802d0e62 0x92401ac09b0e9d 0xe32012c025005a)) (q (w 0x7f4195825900f2 0xcdc3d986ec805b 0xe14159403b864a 0x11143b4861d0386) (w 0x94015804705c2 0x14662a8130807b 0x1eec23e876b0705 0x32943a84053870a))))) (q (q (q (q (w 0x11c28286e10dea 0x156015803d05c2 0x193a03ac1230dc5 0xcfc00082fb0076) (w 0xac37a8bbf02f6 0xf7405d403b8452 0xc0c3af88ec80ef 0x1de01d802b00ee)) (q (w 0xcdc19f81690001 0xb0c47681db127e 0x1dc01d823b0452 0xb40128055008e) (w 0x39a03bc0250056 0x9c0b240798056 0x15403b80790056 0xdd41bc4055804a))) (q (q (w 0xa621d859f0052 0x13ec21482190409 0x320c1df83b50b7a 0x25d40ae8375034e) (w 0xac222802708f6 0xec014800f00ef 0x9402a803d008e 0xaba01dc0250322)) (q (w 0x5ec256818d0172 0x1da400d8535130e 0x11c01d80550026 0xb84029861c807b) (w 0x1ee012803d008e 0x9c10e813d0635 0xf403d807904d2 0xee01280550076)))) (q (q (q (w 0xcfc03b403d83ee 0x9401e8d570492 0xec01a403d8076 0xd40168248806b) (w 0xac012803b007a 0x941ee84cc804b 0x96012802300e6 0x1bb2016c239045d)) (q (w 0x1bec37886f70846 0xee1138042806b 0xcaa01ec0850345 0x8423d4043807e) (w 0x1b8a010c03f066e 0x11c37386d50f16 0xac01e403f8056 0x1d7c0fd4055807e))) (q (q (w 0x6a4568817280ef 0x1e6023823b0b3e 0x11c0df8055007e 0x8201fc03f0b3e) (w 0xf436a40218086 0x14040c9403d8056 0x11c01586e3010e 0x1242904043807e)) (q (w 0x9402380430346 0x1b8a021c03f0056 0x14da02ac0470762 0x36457a40298052) (w 0x1632010c0211a4e 0x12041c0407b8666 0x8425f80858a5a 0x7fc0d185011172)))))))) (q (q (q (q (q (q (w 0x11c021802900aa 0x1d52010c03d007e 0x11c01086e70332 0x3dc13582e88043) (w 0x1bf421b866b0666 0x1bc4027886702c6 0x1bec36a8021008e 0x62a01ec02b004a)) (q (w 0x15d44d083330706 0x13c021c867007f 0x11c0158025007a 0xeb40a3403d8042) (w 0xf401081a30dce 0x2460b186d880ab 0x41c04880450dd1 0xac37382070dba))) (q (q (w 0xeb40b1871a808b 0x8402a8507007a 0xac07c4091808e 0xba204dc5070452) (w 0x1bc2aa40b981ee 0x335c00b81aa8177 0xbac46584a5195e 0x2e405d83e71086)) (q (w 0xf8c199838104d6 0x11404880790e36 0xf401080250452 0x5e02380550a0e) (w 0x941d6803f0135 0x15401e8021008e 0xfc38d403d802e 0x141c00b803d008b)))) (q (q (q (w 0x84023802500aa 0x21c0248192802f 0x1c4201ec02b0dba 0x68c283804902c6) (w 0x8400b803d008e 0x21202ac0250056 0x12438887390a92 0x68c283859f03fe)) (q (w 0x5c023803d00aa 0x1cda02ac02b004a 0xf40d180550092 0xf600b802b004a) (w 0x1b54014c02905c1 0x15601e80170056 0x1eec37483ef1109 0x15428386d913aa))) (q (q (w 0xac11486e7040e 0x68c010803d008e 0x15c4131817080ab 0x194461e871c80f3) (w 0x10c11d8269007e 0x11403c85070026 0x5c01e80550a0e 0x11c01580250042)) (q (w 0x16a200bc0250856 0x113419785bf127a 0x15a400b402189de 0x213c2684017804a) (w 0xeba012c72304fe 0xb44216403d839a 0x10e00b8400807f 0x1b4400e80c70d8d))))) (q (q (q (q (w 0xdd43254045802e 0x10c0108d61008a 0x1b34368869b0da6 0x5c35f86bd003a) (w 0x8602387690056 0x6e01081950035 0x86023801704ad 0x8400b859104b9)) (q (w 0xac2b140218036 0x10e0108195008e 0x1d42022c0370041 0xe140f289d501fa) (w 0x1b843a7809d0e62 0x6c02380450a0a 0x10e0218021032a 0x1414069836b098d))) (q (q (w 0x846508047008a 0x10c64b801b0086 0x184460d867a8043 0x10e3c8809d028a) (w 0x3143ed80c907b5 0x1b4062804300a6 0x74007801b0056 0x2fa00dc0170042)) (q (w 0x5c01586bf0b22 0x5c366804704ee 0x15dc00d40218036 0x1b4a010c0210087) (w 0xccc0b183e70382 0x1af401586bf0176 0x6c13b80170da2 0x30b200dc0430042)))) (q (q (q (w 0xac40f80870f9e 0x1b4a010c017003a 0x15a412b40438d36 0x6c00b8023008e) (w 0x1f5a00dc01b0ada 0x10c36640458d36 0x1832021c0170d7a 0x76c14e4045808a)) (q (w 0x1af4366804d0cce 0x14e00b802b0d7e 0x6c00b811f0801 0xb842ad807c80ab) (w 0xd1c02a85790036 0xc3a03cc0550036 0x15403c8d510aee 0x6b402a856d0036))) (q (q (w 0x1e619f80558036 0xa4c02180251029 0xac35f86c317c6 0x11c02a801b002e) (w 0x9440c4402580f2 0x173a021c01b0056 0x1c542568bf50572 0x143a03ec71b0ca6)) (q (w 0xa4c1fa8bcb17ea 0x131c1b882f706b6 0x12c021807d06e2 0x4400d80471172) (w 0xec2012c02500f2 0x9602380250046 0x9601280550855 0x2aa021c05503c9)))))) (q (q (q (q (q (w 0x2341dd835d00be 0x3b41ea8327067a 0x355445080a113e2 0x1d2c1fd85790022) (w 0x1b3438b873d0d2a 0x11c45c8055002e 0x10ac01287550036 0x6c06f401180aa)) (q (w 0x1b1a008c0110046 0x4600880170086 0x1d437482831059 0x8e0d180110182) (w 0x9602380530021 0x2f1c48687950fb1 0x10c28b862e8087 0x1bb437a86fb095a))) (q (q (w 0x10e00d802b0dee 0x1a1402283371ac5 0x2f1c48687950c22 0x11c01280430056) (w 0x6c3b180230022 0x79402380250086 0x6c3b183f7004a 0x442bb80248023)) (q (w 0x7940d180208023 0x5c008801d0f2a 0x295a010c01b0ec6 0x26e402082b919b6) (w 0x4c00d802b0a9e 0x8400b8011003a 0x1d8c014804e8027 0x79400880130036)))) (q (q (q (w 0x15dc0088017003a 0x4600b8011003a 0x4e00d8017015d 0x12ea010c09d0fb5) (w 0x4401580330a6e 0x11c00d861d0722 0x9614d81ce8047 0xac361859103a1)) (q (w 0xa6023801b002e 0x8e01485770045 0x4643ca8c950ef9 0x3dc12140299372) (w 0x8c00b801b0d86 0x5c36886c700b6 0x30d40798a868083 0x13a401980c303d2))) (q (q (w 0xa4c1b9862b037a 0x1b0c008833f102a 0x10433386c70036 0x8c00b802b0d7e) (w 0x16a00dc01700b6 0x6c026801103fa 0x5c01586cb0026 0x4401181e48023)) (q (w 0x44011842a8023 0x440f2801c8023 0x8c2668023002e 0x4e0f187508023) (w 0x4200bc25f0021 0x10c4008401b901e 0xae14880108047 0x42019c1a50021))))) (q (q (w 0x43c0084041848a 0x11608580108087 0x42025c0f50021 0x9ec008404f852a) (w 0x15613c801080a7 0x4202dc27d0021 0x5c3e8405f841a 0x1d64d28010802f)) (q (w 0x4203cc41f0021 0x1884008407d90ca 0x21e5da8010810b 0x42046cbaf0021) (w 0x2b540084091913e 0x27608980108137 0x42050cc450021 0xab99b2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(5,16107331696),(6,98967590600851),(7,1761313),(8,186),(9,76170813101845037817012303),(10,1581239),(11,1008910230916923488),(12,113809252499590),(13,2072769),(14,12214255649),(16,69521499593425204844478585),(17,139104865312925),(18,2028448957264014182868043046445090),(19,1843357),(20,554655172791407345047068745761),(21,12953559221),(22,292766964819165209),(23,292764214899187734),(24,2810198823576647126604852281681918950040592416),(25,1417387),(26,614090803299794686204520693792),(27,13893034094),(28,68009751991583457846370444),(29,37178933583177474495668249),(30,9150404813009099169824),(31,120960574505074),(32,98415552807026),(33,1269899),(34,155),(35,46),(36,1040437074488729633),(37,1286299),(38,123707273224246),(39,12953559197),(40,4665484109443462284756901238931511),(41,12617859226),(42,12617924762),(45,11946770586),(47,12013690994),(48,37783396492990288788643865),(49,37783396470472290584764441),(50,819739804778512417),(52,139104395853993),(54,126458200187019),(57,15436726394),(58,15235432626),(59,614090802119094952709451423791),(60,13557194866),(61,963884130046722163),(62,12953428122),(63,7896107269795160940659),(64,106115490021547),(65,102816485187731),(66,1540250),(67,139104932954293),(69,4612122915422146371609),(70,16979935389),(71,68727195099215),(72,12416622746),(73,72541157491532648604631072),(74,13892771987),(77,12617703571),(78,869292596027170963),(80,139100369076378),(81,4464575984431777832985),(82,118205755318287),(83,14161666199),(84,869294244422115472),(85,12953428113),(86,105561304449088),(88,1138802),(95,67077793128495),(107,126456790114358),(113,1008911880117485601),(116,103908211294240),(117,1008892088639684641),(119,136904298438801),(128,9335169526507584569459),(129,118210385412143),(134,134152969150578),(140,1008911879848075288),(141,7084391977708732424256),(149,67706930105748257946779681),(150,8389550190),(151,118207835938951),(157,139104395788469),(168,4464404825654161514513),(171,94018043199622),(172,113812071473302),(181,1851531),(186,13892796558),(187,13892796563),(195,8855364976076176875535),(199,8560329705973257412745),(202,13893034107),(205,8597119583838369095820),(206,495422350444281870),(208,16711950543),(216,1139547611097071761),(226,126457662619695),(228,5111781300643850835637586866323512),(234,14094516411),(235,1085497268072161425),(239,1008911880117420065),(242,1499250),(243,138552894447726),(250,131954281717937),(257,1139543208688304242),(260,932311649829445664),(261,102816619585687),(264,819754100241612915),(265,57128644883333043824279686),(266,123709622509772),(267,909811793634459680),(269,1695891),(271,2535605770279708114586368878239776),(274,76473708761177074854723698),(277,842273196212314227),(279,35738154893344),(280,544971293066723360),(283,138552894513267),(286,1139547610761756872),(291,134702725021810),(295,16711950481),(296,8855365002463449587776),(304,9335174030111238922385),(306,68727597850734),(311,126458938441935),(314,7121285483449277431961),(320,14362435699),(326,8560329705973458714759),(337,123709286916241),(350,508942495175229478),(355,98967590625448),(361,594279228830492691171216851059),(365,76473708666594335116320883),(367,8188125263),(368,999534),(369,139104932995150),(373,113812876869786),(375,436884902009831449),(376,15101305032),(377,7084391982655930638369),(378,436896997912944662),(381,544983387358937113),(382,139101912760467),(389,355810761995796494),(393,7896134311184134504592),(404,12282183827),(406,16980385979),(415,1761394),(416,98967926169768),(423,76473708761167727529427059),(426,15168299147),(431,15101296827),(432,1117019165787865203),(438,1135043461982617789),(447,1103499570611110003),(456,15436898419),(459,9298276037806315667566),(470,9335137935332045414432),(471,9150404799259365212192),(473,614087780985137541250898649135),(475,98410049232918),(495,1116998272919207993),(496,113809789468807),(497,1695883),(522,9298167905237917990945),(533,1892466),(563,8486322008206566809616),(569,1134990677236408344),(581,136355885326525),(588,9298239982621621100591),(596,292766964886405167),(609,8892393607402762928297),(614,2039922),(619,72544035688071232769228887),(625,12550815883),(627,14765645971),(645,544988887064903712),(648,74962256181087482048905248),(669,4464404830053214715921),(670,124259176915059),(672,963873134192189555),(686,436899746691678225),(705,6899902032168378056819),(707,8338874180054748971122),(709,136902151200949),(710,963881381267652723),(726,12282183815),(727,1286294),(736,76169411027718040785748122),(740,563003285641076761),(742,113260033605770),(745,819740352722198582),(747,8855256894083166822423),(767,1035908187906162790),(774,1080944184179867760),(776,1116972981198831736),(779,7084369463005371957271),(781,508960089509019662),(782,126457662529583),(787,16175087821),(849,4612231007314452414493),(887,139103322128538),(889,8892371086655310094505),(913,508942496047685664),(939,463901001343385614),(943,1080969473349263407),(948,16108011631),(952,9150621011629736509529),(955,118211392782471),(968,74961887183172657987985472),(973,132506319282349),(991,14429667481),(1016,8264798949191549976654),(1028,623984044792762612013450477615),(1056,74962256262181963698995232),(1075,927847083804196911),(1085,16980074653),(1110,72846488503903778604712080),(1116,131955220668463),(1121,123155705282656),(1125,9298167931629888307354),(1133,1139534965371388093),(1136,14765670587),(1137,1400971),(1147,14161232019),(1149,139104396001450),(1155,2040035),(1167,1085497268072218825),(1170,12550815914),(1171,6309281904905026920462),(1177,14094557338),(1182,1802379),(1185,10335953035),(1195,1117016417008984216),(1202,14094540954),(1216,139104395796656),(1221,1135043453794582643),(1223,16980222106),(1226,4538335941879778246681),(1231,12617998514),(1241,6530642833789474390030),(1244,1008911879848984609),(1258,139104395993295),(1269,113809789468811),(1271,594278926303804300747912888367),(1274,6936818045460759527558),(1321,1540283),(1366,3579064714900315496473),(1381,13892796561),(1388,819754099772031030),(1393,563016481593065532),(1409,9150512902143969075257),(1413,436896997308571670),(1423,98416425255046),(1425,1761427),(1435,14161174670),(1439,963870386017198219),(1441,8486511180284925698087),(1445,127007553347719),(1452,15101173914),(1460,1253523),(1482,118210855911559),(1483,7600864787373694730374),(1509,1117015867252736089),(1519,14094123101),(1530,10268844167),(1532,8855473083357954695207),(1535,508942495779250208),(1549,12282208403),(1551,9298194954321929101383),(1556,100616790794378),(1558,12282183833),(1578,8486466157489234174016),(1584,47153494062834282639663137),(1609,10537345171),(1612,12953542813),(1667,9298275991627162722397),(1668,9298122867041077305433),(1669,136902151053457),(1672,842273747645841542),(1685,16107626607),(1713,4868253719796054703968757376999456),(1719,1135039062660997267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566906 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x42057c5410021 0x27d400840b98426 0x3062e080108177 0x42061cc990021) (w 0x238400840c589c6 0x32e5298010818f 0x42069c32d0021 0x8ac00840d9848e)) (q (w 0x3760ea801081b7 0x4206fc20b0021 0x1e6c00840e18b06 0x39e4cf801081cb) (w 0x42076c35f0021 0x43400840f18b0e 0x3d613a801081e7 0x4207bc58b0021))) (q (q (w 0x249400840f990f6 0x3f6179801081f7 0x4207fc1590021 0x344400841058236) (w 0x460418010820f 0x4e39c80130e39 0x230a010c0210c21 0xa4071408381fa)) (q (w 0x3f661481388053 0x42622282db085d 0x1bea01fc441007d 0x142c000405180a2) (w 0x436178842c8217 0x40a087c28f0461 0x4040cf83611366 0x4461c8804711f6)))) (q (q (q (w 0x67c4c081cd0615 0x23ec27482e3047a 0x24416a4113808e 0x238c26d40918056) (w 0x8c04641158672 0x4542db80528047 0x10e471893d0086 0x14e120828b045d)) (q (w 0x1bc2046c61d0259 0x148a08ac0150f22 0x55c070411783de 0x15b42b580008237) (w 0x193c30b8b0a823b 0xf4408fc6f118aa 0x76c074809a8243 0x249c07d40e9808e))) (q (q (w 0x48407481328247 0x47408d800b16d2 0x1b32074c0db0ad2 0x9fc391865b005a) (w 0x134c043821100aa 0x2fd4070858d0242 0xf4402380e9000a 0x3a60228569023a)) (q (w 0x11407480db0b99 0x342455640e98ada 0x1ce408ecc1f0da6 0x496000859b08e6) (w 0x79c0008121017e 0xb8205fc00b16d2 0x46c5fa812f024a 0x3a402380db017e))))) (q (q (q (q (w 0x23400940bf8ad2 0x2fc2b480e903ce 0x1bda009c045008e 0x15b4009408d820a) (w 0x27c02c81228027 0x2fe06d811a813f 0xccc27388db01fd 0x4c05f8d6f012a)) (q (w 0x24ca04ac5690722 0x3a61f080a7814e 0x15b40228013012a 0x4c2b487688027) (w 0x250c5b4811a8027 0x7c07c81df01c6 0x2b204ac133026a 0x12a2056c6fd0b36))) (q (q (w 0x46405681db0472 0x46c13f800b16d2 0x3c02380af0196 0x4cc09a801f003a) (w 0x4aa056c013012a 0xf8c03589b9016e 0x1142b680ac81f3 0x1da40248732815b)) (q (w 0x4c05680498a02 0xd601a8013808e 0xd4056c1db075d 0x11c5b4800b0026) (w 0xd45918000806b 0x33c0854035817e 0x94437d81050272 0x3fe00286f70de2)))) (q (q (q (w 0x2f409c80590339 0x11c07f81db015a 0x14070819f0026 0x4bc03b40ad806a) (w 0x1ccc0098035008e 0x14c0124077815a 0x265421e8439075e 0x175c32d82f505c2)) (q (w 0x963aa86950e7a 0x2fd43af81870615 0xe5c0118677004a 0x1c5c39980770002) (w 0x11c070819f015a 0x4c01a80ff000a 0xd60818046804b 0xd400082090049))) (q (q (w 0xd637880130df6 0x11c499809f02e9 0xf8c08d800b03b6 0x3a40128035008e) (w 0x452012c045004a 0xd601280130aee 0x29402181070245 0x3f2029c047046e)) (q (w 0x41c09180fb00b2 0x14e02380530502 0x126400580430c19 0x11c2cd805303b6) (w 0x16b4012803505c2 0x15dc0104025804a 0x9602280248043 0xf841b580bd0125)))))) (q (q (q (q (q (w 0x15d40ab80011696 0x1ccc2bb80e101b6 0x22e40058769008a 0x2e02380250a02) (w 0x186c39b8ae3002d 0x31c193843513de 0x2da404c80e301ba 0x32c057827f0236)) (q (w 0x1640078013008e 0x1140998135003e 0x4c04a83970016 0x232009c00b008a) (w 0x4d41948c2d0052 0x5c07c8012802f 0x1140998135003e 0x11c00580490016))) (q (q (w 0x4e08f80008017 0x6c405081ef0681 0x11cc01686d2802f 0x26c07d827f002e) (w 0x4cc2cd8009163e 0x2c00485cd16d2 0x21c0348340802f 0x6c427488fb04c2)) (q (w 0x4c00b82e0804b 0x2fc5918b690ad2 0x263c0eb82fc8027 0x2400585cd09d2) (w 0x11cc01d86d28013 0xb841ef859b1316 0x2c8c0008009002f 0xd8405f8b690026)))) (q (q (q (w 0x2605f80131646 0x4e48380250b99 0x42cd811d08e5 0x15a4001801305c2) (w 0x4e004800b0ad6 0x59c08982110181 0x22b409c81f300b2 0x4c5fa80bd0b5e)) (q (w 0xcc2c6862709a6 0x15ac004800501c2 0x442009c00b120e 0x79c09c80590aea) (w 0x4ec0034029819e 0xa32003c1ef03ae 0x7cc28c839b02fe 0x4041b08007069e))) (q (q (w 0x135419780330016 0x14070858d09a6 0x45fa8016800f 0x5c0968808802f) (w 0x1c002858d064e 0x2c00480470052 0x14ec39b40138026 0x11c097856b0c6e)) (q (w 0x44a00bc6c70de2 0x11c012863700ba 0x940478738804b 0x1ce2012c5690e62) (w 0x9439b800704ca 0x5c2c6832f09aa 0x38400987110016 0x15e4003c009000a))))) (q (q (q (q (w 0x15b419480208013 0x2414085ad0027 0x15e41404007800e 0x5dc05f40098026) (w 0x1c07480070027 0x842bb806c802f 0x962b680d10192 0x11400b8037000d)) (q (w 0x2c0c1d681c8800f 0x15dc2b4871b0d86 0x219c2ba870f07ea 0x187400585690e36) (w 0x11c00385070e22 0x8200bc013000f 0x942b689eb02ee 0x1c0748017000e))) (q (q (w 0x45c1634007808a 0x1fc00883950972 0x38c06e803309a6 0x2c7c5b4809901f6) (w 0x2414080bf0b9a 0x4d400f800f0016 0x130a004c0070266 0x37403f84d3072a)) (q (w 0x38c00882c703de 0x16c0ab8b690132 0x3940b585cd163e 0x3c00580090722) (w 0x1c0998135003e 0x324c0954009808a 0x7c03581df1372 0x2e1f18133026a)))) (q (q (q (w 0x77c0718bf50105 0x1c004800b0096 0x2659180be800f 0x63c044400b802a) (w 0xb9c18483990336 0x3402b846103d6 0xac4b280c700ea 0x4cc0428099012e)) (q (w 0x6c5b480c300fa 0x5e40487388023 0xc9c00b8ae31081 0x2cdc13f8bdf01ba) (w 0x445cb807100aa 0x2f2c00d80db1172 0x5405f8b690016 0x460038569008e))) (q (q (w 0x3406e86f300b5 0x4cc0488099012e 0x5405f801100fa 0x14441d94011800e) (w 0xac5ef800d1a16 0x5409980850132 0xc426b4017808e 0x6c0618125002e)) (q (w 0x187400380150002 0x9542cc4017808e 0x11841e383cd0982 0x26401580c7001a) (w 0x1f431381330136 0xe4400b83610186 0x2da400580110036 0x1c00a80bf00fa))))))) (q (q (q (q (q (q (w 0x4603381348017 0x2c001c0030b9a 0x18432c400b808a 0x1cc43a8874f0ee2) (w 0x15d40f3850501ae 0x1efc023856b0036 0xe4200bc045000e 0xb9429e82eb094e)) (q (w 0x5c00d83331196 0x11400380c30016 0x19ec2e4865e8017 0x2f2c20a8ae30e6e) (w 0xac5ef800d1a16 0x17345b4809904fe 0x1f405f80c3010a 0x3c00d801501b6))) (q (q (w 0x1c0998135003e 0x20404e40178016 0x194075804f0152 0x31843f84021802a) (w 0x2c7c01080b701ea 0x5c1a983e31596 0x1c0998135003e 0x22003c0450016)) (q (w 0x7d401c40098af2 0x2e1b08167123e 0x30401984d300ae 0xa8c0998b1f00b6) (w 0xb9c3778b59049e 0x2fc47b80dd021a 0x173400380090502 0x4ca00bc0090502)))) (q (q (q (w 0x86083805b1852 0x260048281002e 0x16a00bc9430041 0x96083802182ae) (w 0x260048027000d 0x15dc1c840138026 0x34ac170402986aa 0x32405c80c113aa)) (q (w 0x41c05d80251836 0x2400981950052 0x4240f34009800e 0x2d6410a83ed0752) (w 0x15ac00280e1172a 0x1872009c007019e 0x11c3bb80130aea 0xb4c37740138012))) (q (q (w 0x16e41bf86ee804b 0x9601284e9088a 0x1403d80030011 0x190a001c0130012) (w 0x262c23986fd02a2 0x15dc0e240138b36 0x142bc80250026 0x15b406683e10022)) (q (w 0x11c00380090006 0x4cc05e80be8007 0xc002cc2d16d2 0x2241c9810c8007) (w 0xb644ab819700ae 0x30c06d81eb1a16 0x214015800d0132 0x7c05f8b2300fa))))) (q (q (q (q (w 0x540038133026a 0x2410d83128013 0x7c00a80bf1646 0x2fa004c133026a) (w 0x4d400f800916d2 0x19d2004c0150266 0x1d5c37a8659027a 0x16402380ef0ad2)) (q (w 0x67c00b801d000a 0x1c4a18b1f00b6 0xc0998135003e 0x34c003400d8012) (w 0x134c1c9800a8027 0x10cc0868057056e 0x2140078b59004e 0x250c58f805b0066))) (q (q (w 0x340328099000e 0x4cc09a801f002e 0x4c00480050006 0x36c06f80c48007) (w 0x4cc09a801f00e2 0x11409980a70006 0x1842002c33f0007 0xc21540079ac6)) (q (w 0x2e00184cc8013 0x4005842b00a1 0x3635f8003000a 0x34007c00303c9) (w 0x4e3918046801b 0x4c00bc14b0231 0x4e073827f001a 0x67c0098b430579)))) (q (q (q (w 0x4e006804701f6 0x4c020801f0269 0x4e59f80450006 0x1b3432d8bf9005d) (w 0x3402380b30026 0x4c02281328027 0xf2009c0050012 0xc011820301c6)) (q (w 0x114009800b001a 0x9fc1db80e68027 0x197a00fc0b505de 0x7e00f8661043e) (w 0x195439b80a30e61 0x5c00f4023808e 0x41ef800d0046 0x2c00280091796))) (q (q (w 0x18c36940178026 0x5c32586c70da2 0x1874000800d0026 0x11c00580050012) (w 0x11c004861d05c2 0x343af83ae8027 0xdb40794017808e 0x34c0658007003f)) (q (w 0x11c00b89430022 0x2c0018045007e 0x35409940078026 0x119c17d40178022) (w 0xebc02381d90c82 0xa3c0ec84a8804b 0x9433086450c46 0x9c06c80f3002e)))))) (q (q (q (q (w 0x40048007044a 0xc0238045067e 0x2c1ef8013001a 0xfc00f8064800f) (w 0xc02280d30196 0x1e0058013000e 0x1b34112810f0da5 0x74023833f17fe)) (q (w 0xc02686670da2 0x3400583df000e 0x62003c00f0026 0xccc0ba807900de) (w 0x140368003008a 0x1e003800d8012 0x10fc008855d0c75 0x1c5433a87510bfe))) (q (q (w 0x11c0518d06801f 0x364079800f132a 0xc06182170672 0x54000801b0012) (w 0x2c0028bcb000e 0x1a8c322400f808a 0x30c00786610cbe 0x1c00a80010036)) (q (w 0x24011800b000a 0x1400380150002 0x5a007c00d0016 0x32c189848b01e6) (w 0x5402280ed04de 0x4600380030856 0x2e007800b000a 0x2c004800d00e5)))) (q (q (q (w 0x2ac6858ad88017 0x22c369400f802a 0x1b1c002801b0002 0x30c00586670c96) (w 0xb7a000c007002a 0x3dc00783130ba6 0x6c36980090d96 0x1c00a86c3000a)) (q (w 0x1400080110016 0x240d080008013 0x2400880008013 0x1d40784001800a) (w 0x194099805f0132 0x1c00a8001008a 0x10401040018006 0x2fd400180451286))) (w 0x1732000c00116d2 0x400180450162 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h87 h95 h97 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2566906 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,Z2253,Z3632⟩,⟨(R Z400 u80 80),Z1501,Z2488,Z3983⟩,⟨(R u109 Z654 109),Z1782,(R u63 Z2815 63),Z4081⟩,⟨(R Z964 u87 87),Z2043,(R (R Z3093 u59 59) u188 188),(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R u109 Z2307 109),Z3868⟩,⟨Z455,Z1536,(R (R Z2620 u59 59) u179 179),(R Z4017 u87 87)⟩,⟨Z717,(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z4116⟩,⟨Z1025,Z2062,Z3177,Z1025⟩⟩,⟨⟨(R u65 Z231 65),Z1407,(R u109 Z2356 109),Z3916⟩,⟨(R u79 Z545 79),(R u63 Z1568 63),Z2691,Z4036⟩,⟨Z791,(R u98 Z1932 98),(R u123 Z2954 123),Z4147⟩,⟨Z1136,(R u98 Z2148 98),(R Z3229 u128 128),Z1136⟩⟩,⟨⟨Z319,Z1452,Z2381,Z3939⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1669 1) 34),Z2753,Z4059⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),Z3015,(R u82 Z902 82)⟩,⟨Z1200,Z2200,(R u63 Z3269 63),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,Z2258,Z3641⟩,⟨(R Z405 u80 80),Z1510,(R Z2538 u97 97),Z3994⟩,⟨(R u109 (R u79 Z659 79) 109),(R Z1794 u97 97),Z2859,Z4097⟩,⟨(R u18 Z985 18),Z2047,(R u123 Z3100 123),(R u18 Z985 18)⟩⟩,⟨⟨Z173,Z1341,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3900 u87 87)⟩,⟨Z491,Z1541,(R Z2643 u119 119),(R Z4022 u87 87)⟩,⟨(R Z721 u80 80),(R (R Z1877 u45 45) u53 53),Z2929,Z4121⟩,⟨(R u117 Z1069 117),(R u109 Z2091 109),(R Z3198 u190 190),(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1426,(R u109 Z2361 109),(R Z3922 u87 87)⟩,⟨(R u79 Z550 79),(R Z1628 u160 160),Z2696,Z4043⟩,⟨Z795,(R u98 Z1942 98),Z2966,Z4152⟩,⟨(R Z1154 u151 151),(R u98 Z2157 98),(R u63 Z3236 63),(R Z1154 u151 151)⟩⟩,⟨⟨Z333,(R Z1470 u157 157),Z2435,Z3945⟩,⟨(R Z616 u80 80),(R u98 Z1737 98),(R u117 Z2781 117),Z4064⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),(R u82 Z909 82)⟩,⟨Z1224,(R u123 Z2212 123),(R u63 Z3273 63),Z1224⟩⟩⟩,⟨⟨⟨Z88,Z1285,Z2265,Z3771⟩,⟨(R u65 Z437 65),Z1527,(R u98 (R u82 Z2577 82) 98),Z4004⟩,⟨Z671,(R u34 Z1813 34),(R Z2884 u184 184),Z4105⟩,⟨(R u82 Z1007 82),Z2054,(R u123 Z3107 123),(R u82 Z1007 82)⟩⟩,⟨⟨Z186,(R (R Z1367 u59 59) u155 155),(R (R u109 Z2327 109) u125 125),Z3904⟩,⟨(R Z510 u66 66),Z1547,Z2664,(R Z4027 u87 87)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u109 Z1887 109),(R (R Z2938 u59 59) u185 185),Z4135⟩,⟨(R u82 Z1103 82),(R u109 Z2102 109),Z3220,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1436,(R u109 Z2365 109),Z3928⟩,⟨(R u79 Z557 79),Z1643,(R u117 Z2733 117),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),Z2992,Z4157⟩,⟨Z1185,Z2170,(R u63 Z3244 63),Z1185⟩⟩,⟨⟨(R Z349 u87 87),Z1481,(R Z2458 u176 176),Z3952⟩,⟨(R u79 Z645 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2788 117),Z4070⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,(R u127 (R u123 Z3056 123) 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1228,Z2224,Z3325,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),Z2269,Z3813⟩,⟨(R u65 Z447 65),Z1532,Z2594,Z4011⟩,⟨Z703,(R u98 Z1836 98),Z2904,Z4111⟩,⟨(R u82 Z1011 82),Z2058,(R Z3123 u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1400,Z2342,Z3911⟩,⟨Z541,(R u63 Z1557 63),Z2679,(R Z4032 u87 87)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u117 (R u109 Z1898 109) 117),Z2946,Z4140⟩,⟨(R u82 Z1114 82),Z2117,(R (R Z3224 u125 125) u128 128),(R u82 Z1114 82)⟩⟩,⟨⟨Z300,Z1440,Z2370,Z3934⟩,⟨Z593,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4053⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u167 167),Z3004,Z4165⟩,⟨Z1190,(R (R Z2195 u59 59) u171 171),(R u63 Z3265 63),Z1190⟩⟩,⟨⟨Z385,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3958⟩,⟨Z650,Z1777,Z2795,Z4076⟩,⟨Z934,Z2039,(R u127 (R u123 Z3063 123) 127),Z934⟩,⟨Z1235,Z2233,Z3495,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,Z2254,Z3633⟩,⟨(R Z401 u80 80),Z1502,(R Z2511 u53 53),Z3984⟩,⟨(R u79 Z656 79),Z1789,(R u63 Z2823 63),Z4085⟩,⟨(R Z966 u87 87),Z2044,(R (R Z3094 u59 59) u188 188),(R Z966 u87 87)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1331 82),(R u109 Z2309 109),Z3895⟩,⟨Z460,Z1538,(R u123 Z2622 123),(R Z4018 u87 87)⟩,⟨(R Z718 u80 80),(R u98 Z1841 98),(R Z2911 u128 128),Z4117⟩,⟨Z1037,Z2063,Z3183,Z1037⟩⟩,⟨⟨(R u65 Z232 65),Z1413,(R u109 Z2357 109),Z3917⟩,⟨Z546,(R u63 Z1571 63),Z2692,Z4038⟩,⟨Z792,(R u98 Z1936 98),Z2958,Z4148⟩,⟨Z1142,(R u98 Z2151 98),(R u63 Z3232 63),Z1142⟩⟩,⟨⟨(R u79 Z328 79),Z1454,(R u63 Z2388 63),Z3942⟩,⟨(R Z613 u80 80),(R u34 (R Z1729 u2 2) 34),Z2767,Z4061⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),Z3016,(R u82 Z903 82)⟩,⟨Z1202,(R u123 Z2204 123),(R u63 Z3270 63),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1274,Z2259,Z3661⟩,⟨(R u1 Z420 1),Z1512,(R u34 (R u18 Z2551 18) 34),Z3995⟩,⟨(R u109 (R u79 Z660 79) 109),(R Z1795 u97 97),(R Z2880 u184 184),Z4099⟩,⟨(R u82 Z997 82),Z2051,(R u123 Z3101 123),(R u82 Z997 82)⟩⟩,⟨⟨Z175,(R (R Z1363 u59 59) u155 155),(R (R u109 Z2324 109) u111 111),Z3901⟩,⟨Z497,Z1542,Z2647,(R Z4023 u87 87)⟩,⟨(R Z723 u80 80),(R u109 Z1880 109),(R (R Z2933 u59 59) u185 185),Z4122⟩,⟨(R Z1070 u87 87),Z2094,(R Z3199 u190 190),(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1427,(R u109 Z2362 109),Z3923⟩,⟨(R u79 Z551 79),(R Z1629 u160 160),Z2697,Z4044⟩,⟨Z796,(R u98 Z1943 98),Z2969,Z4154⟩,⟨(R Z1155 u151 151),(R u98 Z2158 98),(R u63 Z3238 63),(R Z1155 u151 151)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1471 u157 157),Z2446,Z3946⟩,⟨(R Z617 u80 80),(R u98 Z1739 98),(R u117 Z2782 117),Z4065⟩,⟨(R u82 Z910 82),Z2011,(R u127 (R u123 Z3050 123) 127),(R u82 Z910 82)⟩,⟨Z1225,(R u123 Z2216 123),(R u63 Z3274 63),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1286,Z2266,Z3773⟩,⟨(R u65 Z441 65),Z1528,(R u98 (R u82 Z2583 82) 98),Z4006⟩,⟨(R Z694 u142 142),(R u98 Z1826 98),Z2897,Z4107⟩,⟨(R u82 Z1008 82),Z2055,Z3111,(R u82 Z1008 82)⟩⟩,⟨⟨Z187,(R Z1388 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3906⟩,⟨Z512,Z1548,Z2665,(R Z4028 u87 87)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u117 (R u109 Z1892 109) 117),(R u123 Z2940 123),Z4137⟩,⟨(R u82 Z1107 82),(R u109 Z2103 109),Z3221,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1437,Z2367,Z3929⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),(R u117 Z2736 117),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z2997,Z4162⟩,⟨Z1186,Z2183,(R u63 Z3245 63),Z1186⟩⟩,⟨⟨Z353,Z1490,(R Z2459 u176 176),Z3954⟩,⟨(R u79 Z646 79),Z1746,(R u117 Z2789 117),Z4072⟩,⟨Z917,Z2020,(R u127 (R u123 Z3057 123) 127),Z917⟩,⟨(R Z1229 u87 87),Z2228,Z3327,(R Z1229 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1323 82),Z2270,Z3823⟩,⟨(R u65 Z449 65),Z1533,(R (R Z2615 u59 59) u179 179),Z4012⟩,⟨Z704,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z4112⟩,⟨(R u82 Z1012 82),Z2059,(R u63 Z3125 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1401,Z2343,Z3912⟩,⟨Z542,(R u63 Z1560 63),Z2680,(R Z4033 u87 87)⟩,⟨Z788,(R u34 Z1910 34),Z2948,Z4142⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z306,Z1442,Z2371,Z3936⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4054⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u167 167),Z3010,Z4166⟩,⟨Z1191,(R (R Z2196 u59 59) u171 171),(R u63 Z3266 63),Z1191⟩⟩,⟨⟨Z386,(R (R Z1497 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3959⟩,⟨(R u109 Z651 109),Z1778,Z2805,Z4077⟩,⟨Z935,Z2040,(R u123 Z3068 123),Z935⟩,⟨Z1236,Z2240,Z3496,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,Z2255,Z3635⟩,⟨(R Z403 u80 80),Z1503,(R Z2513 u53 53),Z3986⟩,⟨(R u109 (R u79 Z657 79) 109),Z1790,(R u63 Z2824 63),Z4091⟩,⟨(R Z969 u87 87),Z2045,(R (R Z3096 u59 59) u188 188),(R Z969 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R u109 Z2311 109),Z3896⟩,⟨Z471,Z1539,Z2623,(R Z4019 u87 87)⟩,⟨(R Z719 u80 80),Z1850,Z2912,Z4118⟩,⟨(R u117 Z1058 117),Z2064,Z3184,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R u109 Z2358 109),Z3918⟩,⟨Z547,Z1606,Z2693,Z4039⟩,⟨Z793,(R u98 Z1937 98),(R Z2963 u125 125),Z4149⟩,⟨(R Z1151 u151 151),(R u98 Z2152 98),(R u63 Z3234 63),(R Z1151 u151 151)⟩⟩,⟨⟨Z330,Z1465,(R u63 Z2390 63),(R Z3943 u87 87)⟩,⟨(R Z614 u80 80),(R u98 Z1735 98),Z2768,Z4062⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z3017,(R u82 Z906 82)⟩,⟨Z1222,(R u123 Z2206 123),(R u63 Z3271 63),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1280,Z2261,Z3756⟩,⟨(R u1 Z421 1),Z1513,(R u34 (R u18 Z2557 18) 34),Z3996⟩,⟨(R u109 Z663 109),(R Z1796 u97 97),(R Z2881 u184 184),Z4101⟩,⟨(R u82 Z998 82),Z2052,(R u123 Z3105 123),(R u82 Z998 82)⟩⟩,⟨⟨Z176,(R (R Z1364 u59 59) u155 155),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3902⟩,⟨Z498,Z1545,Z2652,(R Z4025 u87 87)⟩,⟨(R u79 Z761 79),(R u117 Z1881 117),(R (R Z2934 u59 59) u185 185),Z4123⟩,⟨(R u18 Z1089 18),(R u109 Z2096 109),(R Z3200 u190 190),(R u18 Z1089 18)⟩⟩,⟨⟨Z249,Z1432,(R u109 Z2363 109),Z3924⟩,⟨(R u79 Z555 79),(R Z1630 u160 160),Z2699,Z4046⟩,⟨Z797,(R u98 Z1944 98),Z2977,Z4155⟩,⟨Z1182,(R u98 Z2160 98),(R u63 Z3239 63),Z1182⟩⟩,⟨⟨(R u79 Z341 79),(R Z1473 u157 157),(R Z2456 u176 176),Z3949⟩,⟨Z618,(R u98 Z1740 98),(R u117 Z2783 117),Z4067⟩,⟨(R u82 Z912 82),Z2013,(R u127 (R u123 Z3051 123) 127),(R u82 Z912 82)⟩,⟨Z1226,(R Z2218 u111 111),Z3317,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1288,Z2267,Z3774⟩,⟨(R u65 Z443 65),Z1529,(R u98 (R u82 Z2586 82) 98),Z4009⟩,⟨(R Z695 u142 142),(R u98 Z1827 98),Z2898,Z4108⟩,⟨(R u82 Z1009 82),Z2056,Z3113,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1394,Z2329,Z3907⟩,⟨Z522,Z1551,Z2670,(R Z4030 u87 87)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u109 Z1893 109),(R u123 Z2941 123),Z4138⟩,⟨(R u82 Z1109 82),(R u109 Z2109 109),Z3222,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1438,Z2368,Z3931⟩,⟨Z562,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u117 Z2745 117),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),Z1964,Z2998,Z4163⟩,⟨Z1187,(R (R Z2191 u59 59) u171 171),(R u63 Z3246 63),Z1187⟩⟩,⟨⟨Z382,(R Z1494 u95 95),(R Z2460 u176 176),Z3955⟩,⟨(R u79 Z647 79),Z1751,Z2793,Z4073⟩,⟨Z922,Z2021,(R u127 (R u123 Z3061 123) 127),Z922⟩,⟨(R Z1230 u87 87),Z2229,Z3328,(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1325 82),Z2271,Z3854⟩,⟨(R u65 Z450 65),Z1534,(R (R Z2616 u59 59) u179 179),Z4014⟩,⟨Z705,(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z4113⟩,⟨Z1021,Z2060,(R u63 Z3128 63),Z1021⟩⟩,⟨⟨(R u65 Z221 65),Z1403,Z2344,Z3914⟩,⟨(R u79 Z543 79),(R u63 Z1562 63),Z2681,Z4034⟩,⟨Z789,(R u34 Z1916 34),(R u123 Z2952 123),Z4145⟩,⟨(R u82 Z1119 82),(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1119 82)⟩⟩,⟨⟨Z310,Z1444,Z2374,Z3937⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),(R (R u117 Z2751 117) u125 125),Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u167 167),Z3012,Z4167⟩,⟨Z1192,Z2198,(R u63 Z3267 63),Z1192⟩⟩,⟨⟨Z389,(R (R Z1499 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3960⟩,⟨Z652,Z1779,(R u63 Z2811 63),Z4078⟩,⟨Z951,Z2041,Z3071,Z951⟩,⟨Z1247,Z2242,Z3559,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,Z2256,Z3639⟩,⟨(R Z404 u80 80),Z1504,(R u117 Z2525 117),Z3988⟩,⟨(R u79 Z658 79),Z1791,(R u63 Z2826 63),Z4095⟩,⟨Z970,Z2046,(R u123 Z3099 123),Z970⟩⟩,⟨⟨Z172,(R u82 Z1334 82),(R u109 Z2320 109),Z3899⟩,⟨Z486,Z1540,(R u123 Z2634 123),(R Z4020 u87 87)⟩,⟨(R Z720 u80 80),Z1852,Z2919,Z4120⟩,⟨(R u117 Z1059 117),Z2067,Z3187,(R u117 Z1059 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1425,(R u109 Z2359 109),Z3921⟩,⟨Z548,(R Z1627 u160 160),Z2695,Z4041⟩,⟨Z794,(R u98 Z1938 98),Z2965,Z4150⟩,⟨(R Z1153 u151 151),(R u98 Z2154 98),(R u63 Z3235 63),(R Z1153 u151 151)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1469 u157 157),(R u63 Z2399 63),Z3944⟩,⟨Z615,(R u98 Z1736 98),(R Z2778 u53 53),Z4063⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),(R u82 Z907 82)⟩,⟨Z1223,(R u123 Z2210 123),(R u63 Z3272 63),Z1223⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1282,Z2262,Z3765⟩,⟨(R u65 Z434 65),Z1516,(R u34 (R u18 Z2560 18) 34),Z4000⟩,⟨(R u109 Z664 109),Z1799,(R Z2883 u184 184),Z4103⟩,⟨(R u82 Z999 82),Z2053,(R u123 Z3106 123),(R u82 Z999 82)⟩⟩,⟨⟨Z184,(R (R Z1366 u59 59) u155 155),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3903⟩,⟨(R Z509 u66 66),Z1546,Z2656,(R Z4026 u87 87)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u117 (R u109 Z1886 109) 117),(R (R Z2935 u59 59) u185 185),Z4134⟩,⟨(R u18 Z1094 18),(R u109 Z2097 109),(R Z3201 u190 190),(R u18 Z1094 18)⟩⟩,⟨⟨Z261,Z1433,(R u109 Z2364 109),Z3925⟩,⟨(R u79 Z556 79),(R Z1631 u160 160),(R u117 Z2732 117),Z4047⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z2978,Z4156⟩,⟨Z1184,(R u98 Z2161 98),(R u63 Z3240 63),Z1184⟩⟩,⟨⟨(R u79 Z344 79),Z1478,(R Z2457 u176 176),Z3950⟩,⟨Z624,(R u98 Z1742 98),(R u117 Z2787 117),Z4068⟩,⟨(R u82 Z914 82),Z2016,(R u127 (R u123 Z3055 123) 127),(R u82 Z914 82)⟩,⟨Z1227,Z2223,Z3318,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1316 82),Z2268,Z3794⟩,⟨(R u65 Z446 65),Z1530,(R u98 (R u82 Z2587 82) 98),Z4010⟩,⟨Z702,(R u98 Z1828 98),Z2901,Z4110⟩,⟨(R u82 Z1010 82),Z2057,Z3117,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1398,Z2341,Z3909⟩,⟨(R u79 Z539 79),Z1552,Z2678,(R Z4031 u87 87)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u117 Z1894 117),(R u123 Z2942 123),Z4139⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),Z3223,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1439,Z2369,Z3933⟩,⟨Z565,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u167 167),Z3003,Z4164⟩,⟨Z1188,(R (R Z2193 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1188⟩⟩,⟨⟨Z383,(R (R Z1495 u95 95) u125 125),Z2472,Z3957⟩,⟨(R u109 (R u79 Z648 79) 109),Z1763,Z2794,Z4075⟩,⟨Z926,Z2031,(R u127 (R u123 Z3062 123) 127),Z926⟩,⟨(R Z1231 u87 87),Z2230,Z3488,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),Z2273,Z3866⟩,⟨(R u65 Z452 65),Z1535,(R (R Z2619 u59 59) u179 179),Z4016⟩,⟨Z716,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z4115⟩,⟨Z1023,Z2061,(R u63 Z3137 63),Z1023⟩⟩,⟨⟨(R u65 Z227 65),Z1404,Z2345,Z3915⟩,⟨(R u79 Z544 79),(R u63 Z1566 63),Z2690,Z4035⟩,⟨Z790,(R u34 Z1922 34),(R u123 Z2953 123),Z4146⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨Z316,Z1447,Z2375,Z3938⟩,⟨Z607,(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4058⟩,⟨(R u82 Z901 82),Z1997,Z3013,(R u82 Z901 82)⟩,⟨Z1197,(R u123 Z2199 123),(R u63 Z3268 63),Z1197⟩⟩,⟨⟨Z398,Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3982 u87 87)⟩,⟨(R u109 Z653 109),Z1781,(R u63 Z2814 63),Z4079⟩,⟨Z953,Z2042,(R (R Z3092 u59 59) u188 188),Z953⟩,⟨Z1248,Z2250,Z3613,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
