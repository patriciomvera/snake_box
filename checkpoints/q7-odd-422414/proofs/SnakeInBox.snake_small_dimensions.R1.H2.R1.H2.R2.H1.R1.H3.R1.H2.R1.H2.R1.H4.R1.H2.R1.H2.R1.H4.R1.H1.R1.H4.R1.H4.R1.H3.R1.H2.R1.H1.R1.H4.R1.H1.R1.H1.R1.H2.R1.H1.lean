import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155659) (lf 136901614297241) (lf 57731273252903) (lf 155659)) (node (lf 119309428007061) (lf 127007486189767) (lf 16712016089) (lf 119309428007061)) (node (lf 127005875314855) (lf 123709085573325) (lf 85772107743256) (lf 127005875314855)) (node (lf 106114751783085) (lf 123709622493337) (lf 1917034) (lf 106114751783085))) (node (node (lf 13490135177) (lf 103366643761306) (lf 128108541313192) (lf 13490135177)) (node (lf 103914386186389) (lf 13490512009) (lf 1843393) (lf 103914386186389)) (node (lf 12416524425) (lf 133055269994707) (lf 123156980039726) (lf 12416524425)) (node (lf 102266796671155) (lf 120410684874907) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 13892722831) (lf 4362592315) (lf 15906472108) (lf 13892722831)) (node (lf 6509830173) (lf 128657491853515) (lf 3227973) (lf 6509830173)) (node (lf 4094042157) (lf 1761367) (lf 123157785346106) (lf 4094042157)) (node (lf 279253966913945638) (lf 123709890863261) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 116560313385109) (lf 12953526449) (lf 134156727763122) (lf 116560313385109)) (node (lf 123705863905425) (lf 1695823) (lf 3252619) (lf 123705863905425)) (node (lf 279249568330498062) (lf 66526963769431) (lf 126457662455886) (lf 279249568330498062)) (node (lf 35737953558569) (lf 436900847076114464) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1630345) (lf 136901614182553) (lf 56631426072614) (lf 1630345)) (node (lf 7969822186296669536392) (lf 15503794375) (lf 8255332459) (lf 7969822186296669536392)) (node (lf 15503581351) (lf 123709085573265) (lf 113259898847256) (lf 15503581351)) (node (lf 106114751783057) (lf 136904298930329) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 5033287691) (lf 35738221977629) (lf 130307900137643) (lf 5033287691)) (node (lf 103914386137229) (lf 15638143177) (lf 3178785) (lf 103914386137229)) (node (lf 1400875) (lf 6241853525) (lf 113261912113206) (lf 1400875)) (node (lf 12416622771) (lf 120410617757850) (lf 12416622771) (lf 12416622771))) (node (node (lf 114910844559501) (lf 516155) (lf 7248412720) (lf 114910844559501)) (node (lf 4362346513) (lf 6241787981) (lf 3211591) (lf 4362346513)) (node (lf 12684992683) (lf 423386199232135190) (lf 1523770) (lf 12684992683)) (node (lf 101717107957927) (lf 995415378645057692) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5838675991) (lf 696393) (lf 136905641320661) (lf 5838675991)) (node (lf 1482921) (lf 423381800648753166) (lf 83572547584016) (lf 1482921)) (node (lf 97318524477583) (lf 53332287234073) (lf 136353804124246) (lf 97318524477583)) (node (lf 66524279136297) (lf 15101304993) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 1368215) (lf 67624059232299) (lf 127008761233574) (lf 1368215)) (node (lf 120409073885339) (lf 15503909063) (lf 8255266875) (lf 120409073885339)) (node (lf 3825606697) (lf 1008921229187940496) (lf 136349643374616) (lf 3825606697)) (node (lf 797232803100295312) (lf 9150593986187708924056) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 112711552966797) (lf 106115557187741) (lf 129758144315562) (lf 112711552966797)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 3260709) (lf 8117288054694580748428)) (node (lf 129205167038635) (lf 16443416787) (lf 126456051843126) (lf 129205167038635)) (node (lf 12685090997) (lf 53332555702301) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638256168252850316) (lf 1581121) (lf 67627683438643) (lf 7674638256168252850316)) (node (lf 53330676293657) (lf 15906480331) (lf 3244381) (lf 53330676293657)) (node (lf 11879686285) (lf 118761685926086) (lf 123158187999296) (lf 11879686285)) (node (lf 101167352135846) (lf 794719) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 14429659287) (lf 1745101) (lf 2039929) (lf 14429659287)) (node (lf 30239724216359) (lf 114363102478478) (lf 102264245534736) (lf 30239724216359)) (node (lf 96768768655502) (lf 119311441764505) (lf 136354072559706) (lf 96768768655502)) (node (lf 106115288719541) (lf 1013430876934635680) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 10268844169) (lf 103916399583387) (lf 136904835915977) (lf 10268844169)) (node (lf 1286173) (lf 7047159881) (lf 1007679) (lf 1286173)) (node (lf 15637749927) (lf 133605092925651) (lf 136349911810076) (lf 15637749927)) (node (lf 102816619602099) (lf 4501428942933745877066) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 3154255887) (lf 106115557073053) (lf 1639370194860736556) (lf 3154255887)) (node (lf 1318945) (lf 129207314784459) (lf 3244331) (lf 1318945)) (node (lf 128655344107691) (lf 16443482325) (lf 105565599039546) (lf 128655344107691)) (node (lf 16443220149) (lf 123709890977949) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570224147) (lf 292768064666468384) (lf 134706483585203) (lf 5570224147)) (node (lf 123705863938201) (lf 14027432077) (lf 3244397) (lf 123705863938201)) (node (lf 15906218125) (lf 118211594469526) (lf 1572928) (lf 15906218125)) (node (lf 1515577) (lf 778327) (lf 1515577) (lf 1515577))) (node (node (lf 1253401) (lf 56630151028807) (lf 66528238829624) (lf 1253401)) (node (lf 100617059377319) (lf 6510223439) (lf 126453501706256) (lf 100617059377319)) (node (lf 4362477615) (lf 136903762043081) (lf 136354475212896) (lf 4362477615)) (node (lf 106115288719513) (lf 15705358563) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1171593) (lf 106115288703129) (lf 57181517660230) (lf 1171593)) (node (lf 119309428007049) (lf 13893181639) (lf 16712016057) (lf 119309428007049)) (node (lf 15503532199) (lf 114912858316945) (lf 100065759117336) (lf 15503532199)) (node (lf 97318524526737) (lf 136903762026649) (lf 1982578) (lf 97318524526737))) (node (node (lf 92919001391241) (lf 102816283967642) (lf 136355079848104) (lf 92919001391241)) (node (lf 121506572230805) (lf 14564335817) (lf 16644833472) (lf 121506572230805)) (node (lf 15637881001) (lf 133055538430163) (lf 1425454) (lf 15637881001)) (node (lf 133053122248883) (lf 120960977617098) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 113811198713999) (lf 4362592311) (lf 7047094321) (lf 113811198713999)) (node (lf 2214797329) (lf 128657491869899) (lf 3260741) (lf 2214797329)) (node (lf 7315267629) (lf 423386749323591750) (lf 126456320278586) (lf 7315267629)) (node (lf 279253966913945622) (lf 1008927827197329612) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 116560313417877) (lf 12953526433) (lf 133605831098546) (lf 116560313417877)) (node (lf 1008911880453062800) (lf 423382350740144198) (lf 3187075) (lf 1008911880453062800)) (node (lf 279249568330465294) (lf 53332287348761) (lf 136353267253326) (lf 279249568330465294)) (node (lf 35737953558553) (lf 436900846807679008) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1237135) (lf 9150449853405433594024) (lf 127558852821190) (lf 1237135)) (node (lf 7969822190145161576584) (lf 127008023109831) (lf 8255332443) (lf 7969822190145161576584)) (node (lf 15503646887) (lf 123709085556881) (lf 117657945423896) (lf 15503646887)) (node (lf 106114751766673) (lf 136903761928345) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5033517067) (lf 35738221912093) (lf 129207851638955) (lf 5033517067)) (node (lf 121506572181645) (lf 15638012041) (lf 3178789) (lf 121506572181645)) (node (lf 10994736881380184383498) (lf 7852466261) (lf 117659958689846) (lf 10994736881380184383498)) (node (lf 12685058227) (lf 1810525) (lf 12685058227) (lf 12685058227))) (node (node (lf 114910844690577) (lf 4228309039) (lf 6979977264) (lf 114910844690577)) (node (lf 6509830161) (lf 7315529805) (lf 3162443) (lf 6509830161)) (node (lf 11611234445) (lf 119311441748167) (lf 113262583201856) (lf 11611234445)) (node (lf 101717107957911) (lf 1008927826794610844) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 47832447000599) (lf 178126521466952) (lf 136905641320629) (lf 47832447000599)) (node (lf 1482925) (lf 114912858300615) (lf 85771570872336) (lf 1482925)) (node (lf 96218744414351) (lf 66526963769369) (lf 1753174) (lf 96218744414351)) (node (lf 66524279136281) (lf 15101272273) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1630359) (lf 67623924949035) (lf 1908841) (lf 1630359)) (node (lf 12483526811) (lf 5436416071) (lf 8255135803) (lf 12483526811)) (node (lf 7046897705) (lf 1728595) (lf 1245208) (lf 7046897705)) (node (lf 864788446778294416) (lf 1794139) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 112161729937549) (lf 103916399665309) (lf 1062978719843958954) (lf 112161729937549)) (node (lf 8117414157133615939732) (lf 12175328519691929477130) (lf 3326245) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 14295916693) (lf 128655075131446) (lf 129205167055019)) (node (lf 12416622741) (lf 12839352759550854397980) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252850312) (lf 35737953509409) (lf 67627683307571) (lf 7674638256168252850312)) (node (lf 87046201075363972785569808) (lf 13758980237) (lf 3162467) (lf 87046201075363972785569808)) (node (lf 15906250925) (lf 972895731106496662) (lf 126456722931776) (lf 15906250925)) (node (lf 101167352135830) (lf 6376087631) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 118209782161559) (lf 14228750536) (lf 66527500640313) (lf 118209782161559)) (node (lf 56628540203047) (lf 114363102445710) (lf 105562780467216) (lf 56628540203047)) (node (lf 96218677297294) (lf 123709622509769) (lf 1785946) (lf 96218677297294)) (node (lf 101717107974297) (lf 1859683) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 11342585993) (lf 102816351084699) (lf 136904835915945) (lf 11342585993)) (node (lf 88521223397525) (lf 14027399367) (lf 8188051518) (lf 88521223397525)) (node (lf 12416589993) (lf 133605361361107) (lf 1277980) (lf 12416589993)) (node (lf 133602945179827) (lf 4501428942933745877018) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5301739535) (lf 864795044787683500) (lf 130307900154029) (lf 5301739535)) (node (lf 2214830105) (lf 129207314800843) (lf 3277107) (lf 2214830105)) (node (lf 3288703019) (lf 14832803989) (lf 113262180548666) (lf 3288703019)) (node (lf 16443154581) (lf 121510733455517) (lf 16443154581) (lf 16443154581))) (node (node (lf 5570453523) (lf 292768064398032928) (lf 133605898215603) (lf 5570453523)) (node (lf 106113677893777) (lf 15906611405) (lf 3342701) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 1777753) (lf 117661569302606) (lf 8707709976289488486540)) (node (lf 35737953558581) (lf 778319) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 3246879176145877778452) (lf 56630687948871) (lf 66527433523256) (lf 3246879176145877778452)) (node (lf 11745435815) (lf 53331750412305) (lf 128652524994576) (lf 11745435815)) (node (lf 3288719377) (lf 119311441666201) (lf 1835104) (lf 3288719377)) (node (lf 136902151184567) (lf 16242229475) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1237129) (lf 136901614280857) (lf 57181517660198) (lf 1237129)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 16711884985) (lf 6789122479188201341064)) (node (lf 12282355879) (lf 123709085573321) (lf 102264782405656) (lf 12282355879)) (node (lf 106114751783081) (lf 136904298930377) (lf 2031736) (lf 106114751783081))) (node (node (lf 110511187435657) (lf 1548349) (lf 1925227) (lf 110511187435657)) (node (lf 103914386186381) (lf 15638077641) (lf 3285391) (lf 103914386186381)) (node (lf 15637749897) (lf 133055538446547) (lf 102266795671606) (lf 15637749897)) (node (lf 133053390684339) (lf 120960977617050) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 13892968591) (lf 4362592303) (lf 7248609360) (lf 13892968591)) (node (lf 4362346521) (lf 1679437) (lf 3342661) (lf 4362346521)) (node (lf 7315365933) (lf 423386749323591702) (lf 128655343566906) (lf 7315365933)) (node (lf 279253966913847318) (lf 1008927827197329564) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 1237015) (lf 12953460897) (lf 2007157) (lf 1237015)) (node (lf 160532187676712) (lf 423382350740144142) (lf 3219847) (lf 160532187676712)) (node (lf 279249018239107086) (lf 66526426882073) (lf 1687630) (lf 279249018239107086)) (node (lf 66524816023607) (lf 15101305049) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 1368207) (lf 1531963) (lf 127558852821158) (lf 1368207)) (node (lf 7969822190145161560200) (lf 14430101703) (lf 8255332411) (lf 7969822190145161560200)) (node (lf 3288670247) (lf 123709085524113) (lf 123155503644696) (lf 3288670247)) (node (lf 106114751733905) (lf 9150593986187843240136) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 129758144512202) (lf 95118293082253)) (node (lf 121508719730837) (lf 8560262142083443769480) (lf 3195173) (lf 121508719730837)) (node (lf 102816082665643) (lf 14564368595) (lf 119858981978166) (lf 102816082665643)) (node (lf 12148170901) (lf 53332555816989) (lf 12148170901) (lf 12148170901))) (node (node (lf 6493974569610265067656) (lf 516151) (lf 1990771) (lf 6493974569610265067656)) (node (lf 6510092321) (lf 14027432139) (lf 3244363) (lf 6510092321)) (node (lf 15906218155) (lf 119311441748119) (lf 117660629778496) (lf 15906218155)) (node (lf 101717107859607) (lf 6510338135) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 5838921751) (lf 1679561) (lf 134706483601589) (lf 5838921751)) (node (lf 12081004712) (lf 114363102478534) (lf 95667175669776) (lf 12081004712)) (node (lf 96768768688294) (lf 123709622509781) (lf 123159932829786) (lf 96768768688294)) (node (lf 66524816023605) (lf 15101272225) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 1630375) (lf 103916399648939) (lf 8121032807) (lf 1630375)) (node (lf 14631010459) (lf 7047028807) (lf 13946292525157864652858) (lf 14631010459)) (node (lf 11879653543) (lf 12470512453668838203410) (lf 105563585773596) (lf 11879653543)) (node (lf 1466419) (lf 67626206978131) (lf 1466419) (lf 1466419))) (node (node (lf 112161730035853) (lf 103916399599773) (lf 129207784521898) (lf 112161730035853)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 3211559) (lf 8117414157133615939724)) (node (lf 102266259734699) (lf 14832836821) (lf 136351656640566) (lf 102266259734699)) (node (lf 16443187381) (lf 123709890978005) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674638256168252833928) (lf 292768064666533936) (lf 63228563054643) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 14832771277) (lf 3211625) (lf 88521223381137)) (node (lf 12684992653) (lf 118761685926038) (lf 128655746220096) (lf 12684992653)) (node (lf 101167352037526) (lf 778331) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14429905047) (lf 1630279) (lf 66528238960728) (lf 14429905047)) (node (lf 1324114368627277863) (lf 113813011087502) (lf 113259361976336) (lf 1324114368627277863)) (node (lf 1450033) (lf 136904298930391) (lf 126458870415456) (lf 1450033)) (node (lf 136901614297269) (lf 194621209395299) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 13490069641) (lf 103366643826858) (lf 136355080093896) (lf 13490069641)) (node (lf 103914654638235) (lf 14564270279) (lf 2040033) (lf 103914654638235)) (node (lf 11879653513) (lf 133605361377491) (lf 100067235512366) (lf 11879653513)) (node (lf 133603213615283) (lf 4501428942933745811482) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5301985295) (lf 851282596235411612) (lf 15906717900) (lf 5301985295)) (node (lf 2214830097) (lf 119860593524939) (lf 3178821) (lf 2214830097)) (node (lf 4094009387) (lf 16443416725) (lf 117660227125306) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 121510733389981) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 99516339658901) (lf 12953559225) (lf 134156727894226) (lf 99516339658901)) (node (lf 123705863938193) (lf 14832738445) (lf 3285391) (lf 123705863938193)) (node (lf 1433647) (lf 53332287348821) (lf 119860592590926) (lf 1433647)) (node (lf 31339772813337) (lf 1843297) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 101715094446217) (lf 1468229558850879559) (lf 16712114361) (lf 101715094446217)) (node (lf 127005338443943) (lf 5436465169) (lf 136349106503696) (lf 127005338443943)) (node (lf 4362477609) (lf 136903762043033) (lf 1884262) (lf 4362477609)) (node (lf 101717107875993) (lf 16242262243) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1368201) (lf 106115288604825) (lf 57181517430822) (lf 1368201)) (node (lf 7969714099905612644488) (lf 14430052551) (lf 1121530463204868280) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 114912858284177) (lf 105563317338136) (lf 127005875364007)) (node (lf 97318524493969) (lf 123709622395033) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2885804043) (lf 35738222026781) (lf 67627280850987) (lf 2885804043)) (node (lf 121508719730843) (lf 14027399305) (lf 3350935) (lf 121508719730843)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 105565330604086) (lf 8560118009301034123400)) (node (lf 4094107701) (lf 120960977551514) (lf 4094107701) (lf 4094107701))) (node (node (lf 114908697043081) (lf 532543) (lf 7248609328) (lf 114908697043081)) (node (lf 6509830169) (lf 6241755211) (lf 3162439) (lf 6509830169)) (node (lf 11879686315) (lf 423386749323493398) (lf 136351925076026) (lf 11879686315)) (node (lf 279253416822489110) (lf 1008927827197264028) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 3691192343) (lf 869298094524989600) (lf 1675403390463148084) (lf 3691192343)) (node (lf 1417385) (lf 423382350740111374) (lf 3277179) (lf 1417385)) (node (lf 97318524510375) (lf 53332287332377) (lf 123159664394326) (lf 97318524510375)) (node (lf 31339772715033) (lf 15101305041) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 1630351) (lf 67624059232307) (lf 127558852591782) (lf 1630351)) (node (lf 1269787) (lf 15503843527) (lf 8255266907) (lf 1269787)) (node (lf 3825541159) (lf 1008921229322191048) (lf 126454038577176) (lf 3825541159)) (node (lf 864788446912544936) (lf 8265118743802991411352) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 112710479126669) (lf 106115557187757) (lf 129758144512170) (lf 112710479126669)) (node (lf 6936696433977169445004) (lf 1663051) (lf 3227941) (lf 6936696433977169445004)) (node (lf 129204361732267) (lf 14832804051) (lf 123157516910646) (lf 129204361732267)) (node (lf 16443154611) (lf 53332555767837) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674566190327676371080) (lf 516143) (lf 67627817787443) (lf 7674566190327676371080)) (node (lf 53330676293661) (lf 14832738507) (lf 3277139) (lf 53330676293661)) (node (lf 12685025453) (lf 118211661586583) (lf 119859653066816) (lf 12685025453)) (node (lf 100617327796375) (lf 6510338127) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12282175639) (lf 1745097) (lf 136355885252788) (lf 12282175639)) (node (lf 1368103) (lf 936862535504150670) (lf 100065222246416) (lf 1368103)) (node (lf 96768768688270) (lf 136903762043093) (lf 128657491050586) (lf 96768768688270)) (node (lf 66524816023577) (lf 15101206689) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 891803995751956616) (lf 103916399648923) (lf 13282196222757367775272) (lf 891803995751956616)) (node (lf 14631256219) (lf 7047094345) (lf 1007711) (lf 14631256219)) (node (lf 12416524455) (lf 120410953392339) (lf 123155772080156) (lf 12416524455)) (node (lf 11289920815357093109778) (lf 67626206978123) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 1171471) (lf 106115557138589) (lf 1941613) (lf 1171471)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 3162411) (lf 8117414157133615890572)) (node (lf 128654538801323) (lf 16443449557) (lf 1490998) (lf 128654538801323)) (node (lf 12685058197) (lf 123709890977997) (lf 12685058197) (lf 12685058197))) (node (node (lf 3422724115) (lf 292768064666533920) (lf 134706483716307) (lf 3422724115)) (node (lf 106113677893785) (lf 15906513101) (lf 3342697) (lf 106113677893785)) (node (lf 15906349229) (lf 118761685827734) (lf 136352327729216) (lf 15906349229)) (node (lf 100617260679318) (lf 6376054863) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 117659959230615) (lf 47834058006599) (lf 66528238960696) (lf 117659959230615)) (node (lf 1324114369164148775) (lf 1712209) (lf 123154966773776) (lf 1324114369164148775)) (node (lf 35737416622097) (lf 123709622509721) (lf 128657893703776) (lf 35737416622097)) (node (lf 106115288719529) (lf 133606435250403) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 11342651529) (lf 103366643826842) (lf 136355080093864) (lf 11342651529)) (node (lf 121506840682651) (lf 15638012103) (lf 2040001) (lf 121506840682651)) (node (lf 15637815465) (lf 119861130461395) (lf 105564793733166) (lf 15637815465)) (node (lf 133603213631667) (lf 121510733439131) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11745239183) (lf 864795044384964764) (lf 15906717868) (lf 11745239183)) (node (lf 4362346525) (lf 128656686547147) (lf 3195205) (lf 4362346525)) (node (lf 7315234859) (lf 9003002018649834406036) (lf 119859250413626) (lf 7315234859)) (node (lf 1499191) (lf 123709890928797) (lf 1499191) (lf 1499191))) (node (node (lf 117108525703317) (lf 12953559217) (lf 134156727894194) (lf 117108525703317)) (node (lf 106113677861009) (lf 8707854109071898132620) (lf 3277173) (lf 106113677861009)) (node (lf 279249568330498086) (lf 53332287348809) (lf 123159127523406) (lf 279249568330498086)) (node (lf 66524279136309) (lf 436900847076180000) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 119307280490633) (lf 1468229559387750471) (lf 136905641107641) (lf 119307280490633)) (node (lf 12282306727) (lf 6510223377) (lf 1179664) (lf 12282306727)) (node (lf 4362477585) (lf 136904298930389) (lf 136355146301546) (lf 4362477585)) (node (lf 136901614297257) (lf 1892455) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14822c3c31d06a1 0x147a290c4f702f6 0x13ca2c4c17b02fe 0x13b62c484ed02f2) (w 0x162617c83cf05c5 0xbc22c5c2a304e5 0xd5a2c6c2f50536 0xe40b0458f80e2)) (q (w 0x164e07984088b23 0x10c2cac30305e1 0x16661fb840a8b2f 0xbcc2cdc00b06ad) (w 0x167e03883588b3b 0x14722d0c37b04e5 0xf8a2d1c2450486 0x169e06685a587a2))) (q (q (w 0x7022d4c4930935 0xbd20e0c24303ca 0xaec1d145ab8016 0x16be08c84228b5b) (w 0x16c617982cd0b15 0x16ce181830704e5 0x5ca2dac00f05e1 0x16e608285b78266)) (q (w 0x74a2ddc0f302bd 0x4140ea45bd833e 0x17060bc825a8b7f 0x14fa2e1c24d0a4d) (w 0xbd229fc48f0922 0x48c0e845b18b62 0x13da080c101081e 0xf8a2e2c0cd0192)))) (q (q (q (w 0x11cc22545c786c2 0x1726084840e88e7 0x11ba2e5c30905e5 0x5e40af45cd836a) (w 0x174620a847a8b9f 0x9622e9c1070819 0x80c07645d5848e 0x17660fe80848baf)) (q (w 0xf82120c24104b1 0xc1413945db87a2 0x81c2eb45dd876e 0x16861b885a08baf) (w 0x15aa2efc30104e5 0xd8429a45e187b2 0x15e22f1c52f0a56 0x1796297855103ca))) (q (q (w 0x148c2f3c18101d9 0x65c25284ba8bd3 0x61429144a58962 0x9aa2f4c5e90bd7) (w 0x129c25944bd897a 0x92c28f44a781ca 0x17b609984308967 0x18a2f7c3f7085d)) (q (w 0x2b60db833b015a 0x14fc2a284930add 0x15be083840e8a7f 0x147a113c2270a35) (w 0x96a28fc247049e 0x6b403145f1848e 0x17d61de80b08be7 0x8722fbc24f02c5))))) (q (q (q (q (w 0xc422fcc22d0332 0xbcc17a82a3059a 0x5240ab84308bf7 0x9bc13883108bfb) (w 0x180614782f28bff 0xab2301c28d05e9 0x5ec22446058246 0xbdc179460785fe)) (q (w 0x6a40d8821e8c13 0x183609481648c17 0x15562bf81e50aa9 0x712307c01305e5) (w 0x51c09c461183c6 0xf2e19783ca8273 0x184e10f822504ad 0x18560f181e50a21))) (q (q (w 0x59230bc1eb08f1 0xaec17a461981e6 0x187600a81708c37 0x58230fc13302dd) (w 0x19c0e1462182f6 0x5ba312c1eb0c47 0x5ba313c149029e 0xc6c1d14629822a)) (q (w 0x18b623284788c57 0x1772265c4e30995 0xaec1d445dd876a 0x18c6209847a8c5f) (w 0xbca319c46508ed 0x7ac2ab43ef87de 0x18de1db83a68c6b 0xe8a31cc3b704e5)))) (q (q (q (w 0x541ac463b876e 0xd5a31fc0110c7b 0xa741aa4641802a 0x191607581928c87) (w 0x9ca323c36d06ad 0xd62324c36d06e6 0xe14139464b851a 0x193616783a4870b)) (q (w 0x18e2327c32f04e5 0x64c0b84651876a 0xbae17583508ca7 0x11ba182c3050bbd) (w 0xfcc22f41b98372 0x19560cf81d68bbf 0x88a32bc4150895 0x8bc1104659833e))) (q (q (w 0xf1413883c68cb7 0xf1e18e8354878b 0x11722c7c5a10b1d 0xc6c1d2865d8672) (w 0x198615d82ec8cbf 0x190c1ac4663860a 0x129625280e48c87 0xea2332c4970689)) (q (w 0x67c231464d8c9a 0xa9414d840e8ccf 0x19ae17c82e48cd3 0xe061c3838104e5) (w 0x11ea1c2c37f0709 0x1421c3c41506d6 0xd62336c0550006 0x18a40b9466f8516)))))) (q (q (q (q (q (w 0x16d62da82ec8c53 0x1112338c19f08bd 0x894110467385f2 0x19de03683468ceb) (w 0x19e607f81fd03a9 0x212262c4c504d5 0x93428e467b8032 0x102c00a840c8a3b)) (q (w 0x19fe20a84028cfb 0xd52311c24d0c45 0x16aa340c3510026 0x100a2d5c64b051a) (w 0x4c0ea468384ea 0x440e94685802a 0x1304135468783a2 0x102c2d784108983))) (q (q (w 0xe6e047839a8b5f 0x13a23fc47f03a5 0xadc2da46898032 0x1a3613983050d17) (w 0x74a31dc2b90c75 0xe8a347c20100de 0x6bc23746918572 0xb92349c45d08c6)) (q (w 0xec17346958076 0x1a6613d85888d2f 0x1a0219fc05f067d 0xaf4216469b86da) (w 0x16ae15d85aa8d3b 0x16b234fc3350d01 0x8c410f46a1876a 0x1a9614583508d47)))) (q (q (q (w 0x6e2353c1e304b5 0x1bc33c41b98672 0x1aa612686248cf3 0xd1a355c24d0385) (w 0xf3c1f146ad879a 0x1a5e1ed86968d5f 0x392255c4ab01c9 0x12bc07244ad895a)) (q (w 0x39625880e4895f 0x9aa258c4bf04d5 0x139c24a426b8986 0x12fe27184d2892b) (w 0x12da261c4e3098d 0x139425644b789c6 0x12c627284b0895b 0x1302257c4e1095d))) (q (q (w 0x137407244c189c2 0x9ae26e826a81cb 0x19da263c3cf0cd5 0xa4418f44d387b2) (w 0x1386247849a89bb 0x88c10f8149026d 0x1396036834489c7 0x1972273c2b50b69)) (q (w 0xcc4231465d865e 0x1b4355433188be 0x19de17e86948cd7 0x108a34ac10b03a9) (w 0x6542ef46b18246 0x1ace14883588bbf 0x1102222c4370889 0x1ade21a86b5829a))))) (q (q (q (q (w 0x4c17a46b9885a 0x1af615d86b88d77 0xd6235fc061016d 0xc4c1cc46c1801e) (w 0x1b0e0f981d28733 0x10b2362c3f70d25 0xa1420746c787ee 0xd1c02c83148d93)) (q (w 0x13441d940598686 0xa442cf43b38982 0xb8c01482b289a3 0xb4c027402985ce) (w 0x1b2e03a86b28b3f 0x135a366c31d0d01 0xa2420844d7894e 0x1b3e17c83e28513))) (q (q (w 0x1a72318c631081d 0x1b461fb86c7059e 0x68a369c29106ad 0x1b5611182210356) (w 0x70a36bc28704e5 0xabc2c446d9889e 0x1b760f583868db7 0x1b7e13883210c75)) (q (w 0x11021ccc2af0731 0x1b8621a842d0262 0x1b8e11781310441 0x9ca372c19f03a1) (w 0x1ad2373c3bd0776 0x1ba6216843505b6 0x12f2375c2f907c1 0xd5a014c0290996)))) (q (q (q (w 0x6a40d244cb850e 0x9ca0d2c1d703aa 0x4d21b7c37906de 0x1bb621684350876) (w 0x1b4a377c4190815 0xe0c13946f180ea 0xb542c5438b8716 0xc841d1458b866a)) (q (w 0x1bd60d1821c8de7 0x19f237bc0230115 0x11fc22f46f987ee 0xb6c16883a288ff) (w 0x1bf61ad85a48df7 0x9ca34ac06f0d29 0x67c10f46ff85aa 0x11ac0ce84608e03))) (q (q (w 0x1c16016804c8e07 0x1bca383c19f0d0d 0x1c2635e86e904e2 0x16b2385c28b0815) (w 0x53409a470d865a 0x1676146859c8e1f 0x1c461ab80110821 0xe9a384c2bb0e11)) (q (w 0xcd438647138dce 0x1c5615d85b48e1b 0xbca38bc2a90b5d 0x1c6e14787198082) (w 0x117238ec28d06ad 0xa0c179471f88d2 0x1c8e02083070e43 0xbb22cac2b70b29))))))) (q (q (q (q (q (q (w 0x9c41c6434b8696 0xb3c327472584da 0x182613a86088c9f 0x1c9e085828f081d) (w 0x102a394c32d0645 0x441ab47178e2e 0x1bbe14086ee8e57 0x1992396c2d704e5)) (q (w 0xedc379472f80da 0x10121bac38506ea 0x47c211438587e6 0x104c22546f38552) (w 0x1cce1fb85ae8e63 0xd5a39ac12902c1 0x7bc29a473786ee 0x1ce6099822283df))) (q (q (w 0x10d239dc01102e1 0xc0c160473d87ee 0xcb42d8430385ea 0x16c6325828d06ae) (w 0x1cfe1b183cd07c5 0x9ca3a0c17904b1 0x165a3a1c3c1077e 0x6ac11142b7856e)) (q (w 0x24411047458442 0xcdc196845c8e8f 0x1d2601f8170866f 0x10d23a5c1330441) (w 0xfdc19b474d87f6 0x1d46196831e8e9f 0x18e23a9c01502e5 0x4e40b94639866a)))) (q (q (q (w 0x3c0b8413982e2 0x1d5e16682c08eab 0xaf23acc19d0439 0x10d415ec42f05a2) (w 0x1d76004804e8eb7 0x8de11c823701d9 0x1ade36383f70d6d 0x1d3c33e82a904e5)) (q (w 0x11ac22f474f87ee 0x3f40b6475f833a 0x5bc006816c8ec3 0xe76158839c8ec7) (w 0xd5a3b2c28104e5 0x1432242c1d5090a 0x1d9e0f185e506fa 0xbbe146804105dd))) (q (q (w 0x112a38cc28d0e31 0xf442bd476982fe 0x1dae02282f487a3 0xd5a3b6c1ab047d) (w 0xcbc37f47298e52 0xa6c37fc3a9074e 0x11740d781a08edf 0x1d5c179477188c6)) (q (w 0x1dce18e84628eaf 0xc7422e81af08c5 0x6bc0d08462835f 0x41c0ea41af863a) (w 0x1d9e3b3852e8eeb 0xa34325832d06ad 0x88c11681a28eef 0x1c3c21647798442))))) (q (q (q (q (w 0xaa4207470f886a 0x1df614584108ef7 0xbc2204c2750811 0x9ca3b7c2f50ede) (w 0x12dc255477f850a 0x12de0bc86a68957 0xd5a203c0f3080d 0x10ca3c0c2a9053e)) (q (w 0x10ce15c83a705b6 0x10423c1c1570881 0x10223c2c00d001e 0x4c208440981e6) (w 0x1e2619783208f0f 0x75a3c5c0f30ae9 0xb4421a478d8436 0xbf43b442d1885e))) (q (q (w 0x13c417e86968ed3 0xe427a46978a76 0x12cc293478f807a 0x1e2c29744b38b46) (w 0x168e0bc85f08a5f 0x13ca3c5c02f00a9 0x18da3c8c5510196 0x1e0c11046378572)) (q (w 0x121a3c1c2d1085e 0x152a3c9c2a3054a 0x6142f34795807a 0x1476127851c8bcf) (w 0xc8a2e1c2470b85 0x4b40764797865e 0x117c19885cc8f33 0xf8617d83e08b9b)))) (q (q (q (w 0x15323cdc3f70821 0x10322a6c55304f6 0x6c410e479d87ee 0x46c08b816c8f3f) (w 0x1e8e197831e8f43 0x4e23d2c021010d 0x8823d3c173025e 0x1e7a313c12d0c4e)) (q (w 0xeb428d479f8352 0x1ea60828172875b 0xafa3d5c1a903ad 0x75a15fc3a90c9a) (w 0x1ca436047ad820a 0xeb42b94729801e 0x1ebe13d8528875b 0x13402982d90069))) (q (q (w 0x1ec6126853685b3 0x15ea3adc1330eb5 0x4240b843ad875a 0x1ed620a84048f67) (w 0x9ca3dbc0fb0e91 0x1cea3dcc30b061a 0x125c1f1473b8016 0x1eee3c78160892f)) (q (w 0x16623dec0910749 0x10323dfc2a9053a 0x120c0ea47c18836 0x1f1615284228f87) (w 0x1f1e1b083650a19 0x1f1c28883630af1 0x159c1b5850a8a23 0x16022b3c5110ad2)))))) (q (q (q (q (q (w 0x4640b842b18562 0x9ec3564569823e 0xfe407e80ec8f8f 0x1f2e16b84308f93) (w 0x18e23e6c03d0a51 0xd343a8437386e6 0x17162e28790869b 0x1eb21ecc3d909c9)) (q (w 0x9443b344e580ea 0x12de12184b68c73 0x19da360c00b0d81 0x90c353467787b6) (w 0x1d9e1eb83428d4f 0x1baa1bac37f06e9 0xf3c367437f879e 0xf3e1e7849a8dd7))) (q (q (w 0x146a270c3d309c1 0x1eb62bd87918182 0x11be198846f08bd 0x1dba3e7c3ab0749) (w 0xbec27f47d18576 0x7c407647d38aca 0x4140b847d583ee 0x1d9e13d87668faf)) (q (w 0x1f662b2827b0af9 0x1f6e20682890845 0x16123eec00b03a9 0x10ba3efc57d082a) (w 0x135c20b47e1826a 0x13dc17e855e89af 0x10bc16884408fc7 0x1f9e32b85568fcb)))) (q (q (q (w 0x4dc2fc47e98aa6 0x1cc0e945f981d6 0x1fb60cf85cc8fd7 0x8723f7c3c10c91) (w 0x66407647f18252 0x1fd602281708fe7 0xe9a3fbc1330ec5 0x19040ea47f98122)) (q (w 0x8d43f947fb80e6 0x5ca3fec2230442 0x67c10e47ff807e 0x3fc3f981d29003) (w 0x1140b948038022 0x654112821c900b 0x2026148840e900f 0x343ee480b87f2))) (q (q (w 0x1f940a9842e8fbb 0x1f9608281d0885f 0x1f3a406c10703a1 0x6143b047cf8626) (w 0x1e7c3d080ec901f 0x7d40ff80ec9023 0x20560fb80ec9027 0x149240bc0390bed)) (q (w 0x142a40cc2490496 0x14aa285c06d00ce 0x142e285850300d2 0x14ae06180c709ed) (w 0x161a40dc0f30bed 0x161a14fc29f0552 0xba240ec29b0546 0xf4174481f87b6))))) (q (q (q (q (w 0x1b40e242e984f6 0x101423285de9043 0x19c20e0c4770382 0x200223ec7ed08fa) (w 0x7c440a85df8262 0x18fc2db467184ba 0x17da3f6c31d0d82 0x31412b481582f2)) (q (w 0xf42af482383c6 0x209e01e85f6904b 0x2cc057802f0785 0x20ae0bb85f09053) (w 0x63a416c11b031d 0x20be028804f023a 0x5b2287c0c50a1d 0xb9a0e4c21d0392))) (q (q (w 0x54c028483184f6 0x159c1f1415982b2 0x20d607d81709067 0x20de0cf85cd0d0d) (w 0x20e6099842f0ec5 0x57c0b180270255 0x48c39d8774804f 0x174c08387db023e)) (q (w 0x10342b487da82bf 0x7a40ef84a6881b 0x7a6084874883bf 0x1af421682d70b69) (w 0xbe422545d38576 0x1dd617b85b48e93 0x1f5a41dc0450271 0x3f43e047d78fba)))) (q (q (q (w 0x126a41ec3f70f83 0xcc418f483f8492 0xc04273433188c6 0x16a612485a889cf) (w 0x5921fac3f50809 0xe43104841807a 0x51c0a984308c43 0x11ec195846682a7)) (q (w 0x6c40e8432b88ee 0x79412b41ab8356 0x88c0a4823e8363 0xc4c1ec4467843e) (w 0x21160bb85d49087 0x19923d9c0450f65 0x10c21cac3df072a 0x9ec2c946658876))) (q (q (w 0x1ffe09987fe8b27 0x9de13b835f0d59 0x171a332c1310cc9 0x211e2c285c78fa6) (w 0x21262b9848b0b05 0x5ba425c41b081d 0x140a426c12d0306 0x141a0f7c61503de)) (q (w 0x5c2281c6150c6a 0x170230ac18701f2 0x123c2bb45c183ca 0x18d639a821c8aef) (w 0x13ba39ac7d307c5 0x1312277c4fd03ca 0x101a1d7c3b1075e 0x7640ea440784f6)))))))) (q (q (q (q (q (q (q (w 0x3342f844fd81de 0x214601680b4909f 0x2c2429c22502b5 0x1740424855805e) (w 0x2166249857290af 0x1bda1fac4bf07e9 0x66c3f544bf83fa 0xb7402746f783e6)) (q (w 0x216e08583f88fd7 0x21762b9848f0b01 0x217e19a833b010d 0x158a430c19d043d) (w 0x962431c52903ca 0xbe432b4865848a 0x219e06085148caf 0x16020a3c14701d9))) (q (q (w 0xd8435648698912 0x12442bf46ad84f6 0x32c275486b8a8e 0x123c2b8486d8182) (w 0x44043457f8afe 0x21c6248854890df 0x14ce29284910a65 0x1522439c03d0a75)) (q (w 0x12342c1485990b2 0x9418748758a92 0xc3e028804d059a 0x21de06680c70a0d) (w 0x21e629684930a49 0x1a424d83630729 0xe56247839c80d3 0xe7639e814d0d8d)))) (q (q (q (w 0xdae289836b0b09 0x123e28983630ad5 0x21ee06580c709d1 0x2bc05a833b00c1) (w 0xcee0c58266815f 0xaec387487d81b6 0x2206127849a90ff 0x1592441c18b0e09)) (q (w 0x1602367c0c70d9e 0xbdc24d88710e2a 0x93c36780c707c6 0x221e42c849a910b) (w 0xd8c4428889849e 0x222e1b186ce910b 0x1952338c6710e0d 0x42c300888d8016))) (q (q (w 0x11bc1fc85a505ee 0x31c44586710bf2 0x221424f819f06c6 0x21a42c145f982ba) (w 0x1692442c49b0ce3 0x22143bac2bb0eea 0xd8c063824f1116 0x212424d48858bf2)) (q (w 0x17e612785f9110a 0xe9c1d4845b0dd1 0x21c64388580910b 0x18f40ea488b8936) (w 0xcde19b86928c7b 0x20a211cc23910f9 0x1c5c1ab4829812e 0x223e02085b090fb))))) (q (q (q (q (w 0x224603a810b0ca9 0xbca43ec28b10f9 0x443ed48938f8a 0x1b8c1d086e0912b) (w 0xbfc38c84fe8dc7 0x1b3c2b583e305ee 0x99a1f1c5f9018e 0xd5a06dc23101b6)) (q (w 0x127c1b5428b8516 0x150a1f1c3e300f2 0x144a1c3c547070e 0x8f413345f987c6) (w 0x1b3e34a85f8847b 0x15f231ec0730c79 0xaec2c285650cae 0x6440a9849b10b2))) (q (q (w 0x57411b826702ea 0x17e4127867901ae 0x1cd20c8c6cf093e 0x24c442465790da) (w 0x1a1c24d88590576 0x6460c88657049e 0x16141b087fb0ad5 0x127c2fc819106b6)) (q (w 0x195e43a849a8323 0x3b20c8c24f0322 0x19e4367c6870336 0x63411e47358472) (w 0xc3a11ec0e901ce 0x5542fe82bb0fba 0x1b3c0c582671112 0x37c1ee8735047a)))) (q (q (q (w 0x93c32b81910bf2 0x644127888a8323 0x6440fc85128323 0x7e434a419187c6) (w 0xc3e0fc8706847b 0x17e21f1c49f0b09 0x35c133423d847a 0x18f42b545fd8462)) (q (w 0xb4435e86e30b8e 0x1a1c0cc80ed0262 0x19c442483fb03f2 0x17e411e830f1102) (w 0xcea11ec19107c6 0x37c076830f845e 0x19e4343823d0332 0x6662fc81f90322))) (q (q (w 0x8f60cc80cb09fd 0x2e418787f30d0d 0x66411e86790322 0x1f4a0c8c5f903f2) (w 0x5620ccc2f705e6 0x56621f843d05ae 0x1b0211ec3870a09 0x574276433b863a)) (q (w 0x10f61eb8830870f 0x208a174c3d705d1 0x32442242438486 0x10fe064882a87af) (w 0x126a276c24b0b81 0x92c0e345c187b6 0xf361e688468b8f 0xe522fcc24d1041)))))) (q (q (q (q (q (w 0x93c2e0439587a6 0x17060a680ec87a7 0x13c231ec0910d45 0x24c1d24657891a) (w 0x1a1e0bd85f68cf3 0x1d1a351c0bb0a35 0xbf421e46cf8462 0x1b8e11787d485fb)) (q (w 0x150239ac1070fb5 0x15aa29ec53d06c2 0x15223a3c57b06c2 0x192434047fb8492) (w 0x2252410c31d0c76 0x1c2c3be887d0232 0x1c2e18e83a28233 0x1df629181910af5))) (q (q (w 0x3de25684b501ed 0x1df229ec53d0a8d 0x98c3eb477d8942 0x59c10e426584ca) (w 0x1e640e4416783a2 0x7c413081f704ba 0x6143f981668393 0x1f5a0b3c2670302)) (q (w 0x724132816704be 0x1fec24d41678efa 0x179a0e4c16710ea 0x1df40e487e50336) (w 0x15ea0e4c77d0fae 0xbe421e41f18942 0x97e43d883284bb 0x97c360831d110d)))) (q (q (q (w 0x1f4c39d81a50942 0xfc11e8249008a 0x1df4130810502e2 0x7240fc81d902ce) (w 0x1b2c2b3847a82cf 0x75c2b7845b0826 0x764250873b001e 0x4bc1fe817103f2)) (q (w 0x984083816d0faa 0x7dc3be81670e6a 0x12842bd85850392 0x14e4249854e82cf) (w 0x726246853a834b 0x152a0fbc0cd10cd 0x3342a941f9819a 0x97e2a6854a847b))) (q (q (w 0x126c12482470a71 0x153601e856484cb 0x20fa2b3c65d0785 0x1bfc330456f90b2) (w 0x67c08046cb8576 0x1df632483d08e6b 0x15923eac1051075 0x12842ac43db87b6)) (q (w 0x5cc08d87988faf 0xae437647e582e2 0xf561ea85728ff7 0x21a175c2eb0745) (w 0xc5c18248238666 0x20c639582889057 0xad43244833850a 0x211615a877c9077))))) (q (q (q (q (w 0xf6c422834b0745 0xd2e2f083db0b3a 0xc043be882b05d5 0x17841e883db0696) (w 0xf942ce42eb87aa 0xc0617583db07a2 0xc041e883e705d5 0x193c37442eb8bc2)) (q (w 0x96a180c65d0d26 0x1dfc2c3434b83de 0xf56147861a87a3 0x21c04581b300c5) (w 0x1786175849a87b7 0x166a327c5030a4d 0x2fc275459b801e 0x14ac28644eb8192))) (q (q (w 0x7e42af452b90f6 0x153e066854e83f3 0x197628a80bb0a0d 0x20fa280c0c50a01) (w 0xbac1ef477d85d6 0x20ae066837e8eff 0x20fe136826f0785 0x15921f0c2eb07c1)) (q (w 0x153c2b6484589c2 0xfdc16d85668a9f 0x8342b745678da2 0xe5427d456f85d6) (w 0x1b141cc86b6872b 0x5ec40d439985d6 0x1b46063837e89f7 0x1602344c59b0d11)))) (q (q (q (w 0x14021ccc4e10732 0x21dc1ef4501817e 0x219e17c855c908f 0x13d62a580c909e9) (w 0x145a43dc2870b1d 0x7de0fb8551017e 0x132a28bc2eb0b51 0xfdc41944cb80ea)) (q (w 0x1406280865c8b53 0x1bc432ec7b10bc1 0x20ce1e283e510ba 0x20de1fc88370cb9) (w 0x15bc2a4885d1066 0xfa61f483c49067 0x99234dc32f0d35 0x1952132c85905d6))) (q (q (w 0xe1c0b046418c82 0x4a42cd882f0f1e 0xb7416a84310cca 0x17b428f83e90a46) (w 0xf2416d82cf04ca 0xf9441983c50d36 0x2fc2ac4265878a 0x9143a043c98a36)) (q (w 0xf14250826487d3 0x147e422858084cb 0x9961e2849d04c9 0x88410f819d0f31) (w 0x1a6e0cf84e4878b 0x126a1cac3e10729 0x150224dc2eb048a 0x149a3a0c539019a))))))) (q (q (q (q (q (q (w 0x1e663ca85531036 0x15921a6c34d08fd 0xefc1d583998732 0x1ec41cc447f8782) (w 0xf041df83ab0d36 0x2244259847e8733 0x21742a484a30732 0x3b21ccc56f04ca)) (q (w 0x4b4241841b037a 0x87414885c90146 0x6f622b845b043e 0x3b4084841b1015) (w 0x1a040de8233046a 0xa442e441bd8a92 0x212a0dec1bd0902 0x42420840fd81fa))) (q (q (w 0x6f434dc29108ff 0x6f613283990ade 0x1424068c0d1096d 0x12de2af854b0a52) (w 0x2bc05c83df0af5 0x17141ca857a87bf 0xeac047809f009e 0x1429184b707be)) (q (w 0xa4444886c106b2 0xdf41b7858b05ba 0x1524381868106b6 0x9941cc849d037a) (w 0x23e17583ab0ade 0x87c17583ab0735 0x2174047831308b6 0x103a047c56f0a92)))) (q (q (q (w 0x3b420d82910206 0x15240478233046a 0x23e13283990ade 0x168a081c2910e21) (w 0x143406285510c72 0xbac1ad88470aa2 0x12741d588910a46 0xd34333439586fa)) (q (w 0xe54081434d833e 0xe640de808f0a92 0x1382047c5730ade 0x14ec2a285231032) (w 0x87c22d86c08207 0x15a40918267013e 0x1a6c2078423030a 0x152411882910212))) (q (q (w 0x148c0c88102813f 0xe42081c2eb0a82 0x1a041ac833500e2 0xeac42e839a8247) (w 0x20fc14881230626 0x116c2d7419185d6 0x40c1188191043e 0x20fc14881230ade)) (q (w 0x994250883f013e 0x127c2b9856f011e 0x81c2fe408f811e 0x15bc41b8548813f) (w 0x14e2081c08f10ba 0x150429d83ab1056 0x6f624e849f0323 0x19021cac5c30a3d))))) (q (q (q (q (w 0x6f41ca834d00ea 0x23c1fc856f0206 0x23e2b98103093e 0x1d8a081c56f0a91) (w 0x116c3ad41bd82ea 0xd36099821d0d02 0x1e0c111845b0d01 0xf04324834d014e)) (q (w 0x29e047813304ca 0xd3616d82cf0bd9 0xf0c1cac32f0d3d 0x40c04780a7069a) (w 0xc043f785a8814f 0x7940e0434d87ee 0x16143ef80f30383 0x148c2ac857d0a6e))) (q (q (w 0x99404780a7069a 0x132c3a1434d8942 0xd36132834d0fde 0x14dc07988410ac9) (w 0xb3c21881290afa 0x148c1ca83c305b6 0xe662b380a70966 0x1eea1cdc08f069a)) (q (w 0x35c04f804f02ea 0x1b0409183910012 0x4a422d80ed0d02 0xe5418086650862) (w 0xb3c16e82db05aa 0x183410e4123833a 0x14dc0798123007a 0xe541e185650afa)))) (q (q (q (w 0x23c1a68567107e 0xe6c28e85230462 0x29e05382650206 0xe4407f86f701d9) (w 0x199403a86410caa 0x20fc1ca83c3059e 0x40c1a680a7011e 0x23a091c49d014f)) (q (w 0x29c24f81230732 0x48c2b7819084cb 0x204c03a85bc8323 0xf0c16781910cca) (w 0x23c09180a7072a 0x23e053849f04ca 0x17c2053c0cb07c1 0x6f412d412382fe))) (q (q (w 0x6f606685788323 0x59a067c0cf06fd 0xbac1a1416785d6 0xb76175834684cb) (w 0xd12180c2eb0691 0xbac172434385d6 0xb9e17582e685cb 0x162171c2eb05c5)) (q (w 0xbac014405985d6 0x1a617580688053 0x73e0e7800b02e5 0x992175c00b0f51) (w 0x1ac16e43458626 0xd1e0b8852280d7 0xd262ad866b0a51 0x135a1a6c03b0879)))))) (q (q (q (q (q (w 0x5162258449028a 0x1ca21c8c2f70bb5 0xeac2ed43958016 0xe6e0bf85d48733) (w 0x1da21e1c22507d1 0x1d438e43df8826 0x12ce04887fc87c3 0x135a270c2f70b49)) (q (w 0x13f40b141138226 0x13f642485e089af 0x1782024c049016d 0x1b7c424451d848e) (w 0x1fc02a451f8ce2 0xa74330407f8162 0x93c31040b18546 0xee01d82fc8a8b))) (q (q (w 0x1d5c17a455b89e6 0x159e13a83008abf 0x15be104820501d9 0x21a2bcc1ef0c9d) (w 0x91c2ac45a980c6 0x16f606286a6848f 0x107a0c8c1330321 0x218c2a5441f823e)) (q (w 0x11ce239825a8b87 0x2152310c2470bc1 0xeac3bf43c18782 0x7c03785d88c73) (w 0x96c22185a48bb3 0xa8c2d4444388f6 0x3ac0c742a384de 0x6043b145a981d2)))) (q (q (q (w 0x109c2a24641825a 0x193e0bd85e10892 0x1d32333c1790b79 0xad43b2469b889a) (w 0x1a7e2d982f105e6 0x872353c1091009 0x19fc2a946f7826e 0xd741af84c48e07)) (q (w 0x7ee0fd8166898b 0x91c0b3c49f02cd 0x1c461c083f0848f 0x14e62a381e50a71) (w 0x104184875d05e5 0xd2169c38105a6 0x13c14181510e86 0xc24020801905e6))) (q (q (w 0xc2416983f1059e 0xd418485b4806b 0xb3e43b8550806b 0x1aa169c0371035) (w 0xe427d406b86ca 0x1ca61b0877e86cb 0xe8c17a83130acd 0x1d3603683008acf)) (q (w 0xf40b082110481 0x90603386108423 0x84612481790421 0x1b42124c2cd0b3d) (w 0x84044459f8756 0x1b4600c80868c23 0xb923abc2bb0b19 0x4542db475d872e))))) (q (q (q (q (w 0x188a3b2c13302de 0x126431a462383c6 0x18021e1c1790786 0x12c024463585ee) (w 0x12e24c82408093 0x9060ba8179068d 0xd1e2bd84c70ac9 0xf2e1d383cb0751)) (q (w 0xe6a3b4c2250735 0x314167439b8192 0xd0a167c8770a1a 0x1592286c77f0f9e) (w 0x144c1b187a98dd6 0x21dc2f086710c36 0x1f740cf849f0ad6 0x4c03a806f0396))) (q (q (w 0x14320e5c57b049e 0x86c2bd8877091e 0x59c291856b05d6 0x1d403780650396) (w 0x72c42486208397 0x15920e5c167033e 0x72a286c4ff0cee 0xb343e541cb893a)) (q (w 0x178412285588f77 0x1f3e0bc85588f97 0x13e23e9c7d30fc5 0x44a1ebc55307ae) (w 0xcc214bc447052e 0x9342f047e3833e 0x20661d685da9017 0x1a3618287210d19)))) (q (q (q (w 0x1784123c2470f61 0xbd416682f28f63 0x148629085f69067 0x19520e5c1cb03a9) (w 0x169241bc0150026 0x21062b5883f86c2 0x103c33484830845 0xfe423e41018202)) (q (w 0x128a423c707108b 0x88c04a82351026 0x186c198842b1002 0xbcc17a8101108e) (w 0x67c00880750016 0x252409c8370e0e 0x1e7c425c0ed046a 0x1c1c21588010446))) (q (q (w 0x75c006861b01fe 0x211c23e8837033e 0x75c006810b05ea 0x20dc383819f1026) (w 0x75c07f884a9027 0xe1c12a484b833e 0xe1c1eb87e70a46 0x89442582eb0a46)) (q (w 0x10ac40082230f3e 0x20dc0cf861b07ee 0x40212ac70703b2 0xbdc12a88470216) (w 0x67c17982f50b96 0x204c23e849d106e 0x3444641018e0e 0xbae2d1852284ab))))))))) (q (q (q (q (q (q (q (q (w 0x59c12a81010ac9 0xe2c3084101848e 0x8643b143d78402 0x11f601e83c28433) (w 0x7fc0e5c1cb03a1 0x1c1c338461181fe 0x204e0a780ec8fcf 0x1562423c09110b9)) (q (w 0x144c05d82570dc6 0x1f9c0ec84990a36 0x19640378847044a 0x3b205dc6711002) (w 0x1b8e12a8137106a 0x5d4371812d05d5 0x76424c855904b6 0xbae28986a30ce2))) (q (q (w 0x3ac0ba8171026d 0x7ec2ac82eb04b6 0x217428980910d46 0x1f9c0e681d90932) (w 0x1bc33882550176 0x182c3f284e28177 0x73433882550176 0x42c42240bb8fce)) (q (w 0x19c405d86550fce 0xd6c1a140bb90e2 0x11841ad862c839b 0x634103826683f7) (w 0x145405e84f285d7 0x15dc2b640bd89d6 0x87c04887ac89d7 0x1456250887110ba)))) (q (q (q (w 0x128428a82310f59 0x61c0f4451590e2 0x127423784e307f2 0x334064857b09fe) (w 0x244119823501da 0x19c42ac80bf0a36 0x15de28a885d10e2 0x1564316c0cd0af5)) (q (w 0xbae06f82ea8dc7 0xf022ddc24b0b75 0x9b443d43c181ba 0xd607080348fcf) (w 0x582122c2450b9d 0x93c0b24161849e 0x93612681c48b9f 0xa8a127c24f0b21))) (q (q (w 0x86c0e742a3854e 0x1a60638068839f 0x48a125c24b0c31 0x1bc1eb41238192) (w 0x21c42bb821e854f 0xf5c04883c887af 0xf5e438851510ba 0x159a28ac37d0d99)) (q (w 0x1f3c2918567808a 0xe841cf83010fb2 0x19c41fc84630626 0x2ec29b806d10ba) (w 0x7a40bf84fe8aef 0x1f3c291417f82ea 0x5fe2ac857702fe 0xdc01e86010ac9))))) (q (q (q (q (w 0x111c17b842702c2 0xa6402c45778896 0x16620b8269052a 0x1314134c49d0af5) (w 0x71c0cb805b07b2 0x111c2bb82cb01ea 0x11341ff80590896 0x11c41c9820d0ce2)) (q (w 0x133c25d84a700da 0x12b426a84b501ca 0x146c12c822b0452 0x78442e88710122) (w 0x1662ac849904b6 0x159c29187f10b75 0xe841cf83010fb2 0xfe42be84630626))) (q (q (w 0x1b442e88710ce2 0x89402c80bb0a6e 0x14542b5817f04b2 0x14dc2ac83d70932) (w 0x19c442e80bb0b02 0xd6c02b807a80b3 0x15ac25d86cd032e 0x8a4086817f01ca)) (q (w 0x19c0e1825b0282 0x144c0f182430096 0x19c4226849900b2 0x146c2ac820d07ae) (w 0x21c405d85370122 0x7ec366404b90ba 0x5e407a4057863a 0xcac02d83010802)))) (q (q (q (w 0x12ec26f84b5032e 0x19ac08680e5095a 0x15c2b5806d0bf2 0x96c12b81410452) (w 0x14dc025858503ca 0x2ec24c85590a36 0x8341eb8671089a 0x12e42e88710122)) (q (w 0x16141a084a10e8d 0x1004375827c80af 0x130c18a805b038e 0xc9c13584bd099e) (w 0x7c414a877f0762 0xc4c230846508ea 0x161402b834305ba 0xf5c338844d0932))) (q (q (w 0x146c036804b0726 0x127c42e88710122 0x6e41d240578096 0x7943094059843e) (w 0x164230405b8ab2 0x16642e88710ce2 0x1d1c250849900b5 0x164189834107b2)) (q (w 0x15c43883d70b0a 0x22a02cc0bb0a6e 0x13fc06a80230e76 0xfa43b481750a46) (w 0x3b4233822504b2 0x127c243855908d6 0xf5c24c848f0ade 0xd6c33880590682)))))) (q (q (q (q (q (w 0x15c111821f0292 0x9a443880bb0a6e 0x7a4271405b80b2 0x2ec29b805710e2) (w 0x1f243aa80fc80f7 0x151429140e58f82 0x39609480ed01ca 0x394116839b0ab1)) (q (w 0x89402c807b09fe 0x15c111821f0292 0x1ee43880bb0a6e 0x126411682590ab1) (w 0x3960ba822510e2 0x61c2ac839b09fd 0x15c27140f5830a 0x43643880bb0a6e))) (q (q (w 0x89407280f501d9 0xf5c03d810d0292 0x14dc02b8223043e 0x15a203dc8710176) (w 0xf643ec805b008a 0xc4c076810d0602 0x1ec1fc84630ebe 0x524338805900da)) (q (w 0x14dc02b8223043e 0x93a02bc8710176 0x11441a405982ee 0x1614281847880b7) (w 0xf441ad85a106de 0x12c32683a50672 0x11943b983f90a6e 0x15ac42e831d08c2)))) (q (q (q (w 0x12e33880bb00ae 0x1c4289861707c5 0x1b34148835b06b2 0x11841fc84650096) (w 0x15c2b5831d0ee6 0x2ec29b885d0ce2 0x47c02288928097 0x15e14785c90f66)) (q (w 0x1d3203dc09b00c5 0xc7435940e58626 0x26e04d808881eb 0xbc2086c5b30e31) (w 0x173a0a0c58d0e5a 0x67c29f41778252 0xd8c35740bb8176 0x5be217816e82ff))) (q (q (w 0x6161c3878f02c1 0x9320cbc12f0ec5 0x15ca0dcc0f300ce 0x7ee2b283470562) (w 0x14920dec1bd0aad 0x4a40b0424f8a72 0x152213ec43104d3 0x3cc29b4227844e)) (q (w 0x25c05942958afa 0xe9c3c483a88533 0xc142ee862a8563 0x10d2178c6610576) (w 0x16da18ac42d0b82 0x1b4298432b802a 0xd1e3ec82648673 0xfcc1fb84030af9))))) (q (q (q (q (w 0xbe42a5439b90e2 0x15ac1bc858687af 0x21d413a85990fb2 0x15621f1c87110b2) (w 0x12742bd83ab1056 0x176a200c565093e 0x16d439182f70b8a 0x15ec20082bb093e)) (q (w 0x21c442c83ab093a 0x1b9c04983ca8803 0xb5434543cb8576 0x100443888590796) (w 0x127c06785588797 0x21641d586e70a36 0xf2c2b2857b0802 0x15941bf857a819f))) (q (q (w 0x1f642c3856a8797 0x33a200c85904ea 0x1cbc29b40cf893a 0x8e427f44038402) (w 0x33406585590f5a 0xc404942398af6 0x8e424b82f705be 0xc4c21d857b0806)) (q (w 0xae406783a70746 0x15ac1ad885910e2 0xc61c5838906fa 0x99211cc7670ac9) (w 0xd1c02282f504ea 0x33c15c83a30626 0x21c443a883d10b2 0x8e21c4c0ed0ad6)))) (q (q (q (w 0x4d439e857d0d16 0x216443882b90ad6 0xae41d1831310ea 0x8e642c80cf10e2) (w 0x4d609a843110e1 0xc41c4823905ae 0xe2c15c837d06b6 0x194a018c85910e2)) (q (w 0x165c17a8015093e 0xe8c1898347008a 0x21d436380e9019e 0xae407582d7026a) (w 0xe6a09ac87110b2 0x1d9c2be42398826 0x21c415c83a30626 0xb5e2b28859019e))) (q (q (w 0x21d416b84810df1 0xe2c1ad837d0ad6 0xc409a85b510e2 0xdf41c5856b0572) (w 0xc61ad887110b2 0x1ea209ac313068d 0x127c2bd887706b6 0xe3a16bc031093a)) (q (w 0x127416b80b10e1a 0xd04018887110b2 0x1c2c15c836e8063 0x33c43a80310ad6) (w 0x15ea018c87110b2 0x1ec04540b18d32 0x127405840218042 0x159415786cd0ad6))))))) (q (q (q (q (q (q (w 0xc415d83f70afa 0x1ee42c887110ea 0x2c6289887702fd 0xabc24e85890af5) (w 0x216443882bb0aca 0xaec058856482ff 0x2c62bd885910e2 0xa9c03782010041)) (q (w 0x1f6420c83e28043 0x216401886cd0ad6 0xbe405842a790ea 0x59c010849d0af6) (w 0x11743b8827308d6 0x1b342b5807b0e3e 0x159415c88750062 0x33c1d288710576))) (q (q (w 0xa9c0bf402190b2 0x21d4010831b04e6 0x216443882bb0572 0x841a283a28043) (w 0x1b342b5857b06c6 0x21d406788590062 0x1bb203dc49d0a26 0x2c61fb86b708fe)) (q (w 0xbdc2d9852b0b49 0xc6c05884010cc2 0xd8c13a80210746 0x15ac03d849d0af6) (w 0x216443880310d9a 0x1ee2898875019e 0x181c0bd843704f9 0x5ee02284ff0a46)))) (q (q (q (w 0x198417a85b3006e 0xe8c18d80b10802 0xc413a849d0af6 0x21d4067885910e2) (w 0x5ec2bd417f8042 0xbd417885b3006e 0x5ee43888590cc2 0x75c13ec74d0a6d)) (q (w 0x4c0a0842d08b6 0x5fc2b5800f002a 0xc4366817b0626 0x21641d1831b10e2) (w 0x50643a8021019e 0x3b423581ad08bd 0x1f0400480130112 0xe74058870f0ade))) (q (q (w 0xc4438887507ee 0x121a058c02100f6 0x21d4076842108d6 0x26c04542a78062) (w 0x24c18080650137 0x15bc13682a7003e 0x15ac216814d0d6a 0x21d443880310d9a)) (q (w 0xc4c1d3817f00f6 0x216406780210746 0x8e4243401f8162 0xe8c22b817f0062) (w 0x21d442c80cf0042 0x4bc2c98522829b 0x534100856f0a6e 0x1b342b5801f07e6))))) (q (q (q (q (w 0x1ec43a88710062 0x15f40a0856510b2 0xb1c014401f8162 0x54c3b1412f85c6) (w 0x3b429b85930a46 0x15ac0a682050402 0x1ec43880310d9a 0x2c42be81410aca)) (q (w 0x21d442c802107e6 0x10c417c84448163 0x1274243857b0826 0x21d422b80b10412) (w 0xe8c03d803110e2 0x159442c80cf0042 0x21c400f84350282 0x1ebc19c401f8042))) (q (q (w 0x861a1826507b2 0xb9a018c6710bc1 0x6cc043407b8f1e 0x7c2f040b18116) (w 0x5061008694819f 0x5360aa814b1001 0x176c2d3835f075d 0x19c40ce804a82ab)) (q (w 0xc641b8835482ff 0xa143df8830840b 0xbec1a6420987ee 0x99600a855e8473) (w 0xd0a142c44d0729 0x8b443042a786c2 0xb8e116875885af 0xbee20584810e2d)))) (q (q (q (w 0x2d219cc01910dd 0x59c1674345836e 0x24c37385ac868f 0xd3613787d10636) (w 0x1ec21b8c1670ab1 0x40427e41a5834a 0x16e21c4c2e1048e 0x404018438f808a)) (q (w 0xe3c33887b0872b 0xe521c7c2e10202 0x13fa1cac2e1048e 0xfec21a812900b2) (w 0x1f0c35840598a46 0x19a430d800b0fba 0x16d4085828f0e4e 0xaec02c439b8576))) (q (q (w 0xdc41c783950736 0x10d202cc2e10202 0xfec00a80130f1a 0xaec1cd861b0562) (w 0xe5402082e10202 0xcb61968086871f 0x72a02cc38f00b1 0x1641c4438f8906)) (q (w 0xe260b385c480b3 0x33a05dc0bb1091 0xe5602c80cf848e 0x214a1cdc00b0c1d) (w 0xe7612d825702ea 0x17ea1d7c075111d 0xebc24e83e1051a 0xebc0068484875f)))))) (q (q (q (q (q (w 0xe561ca8075051a 0x163c2d9824905dd 0x2e400c8041051a 0x215a177c06f0eee) (w 0xcd402443af83e6 0x13c2d9805f010e 0xcd6382802d029e 0x5c02f82830719)) (q (w 0x3b407f85d9097e 0xbbc0fb83af066a 0x2e41c480410032 0xbbe037839502ce) (w 0x21c2196c3330659 0xcd6338804b033e 0x128a177c2ef068d 0x1ddc08083230cc6))) (q (q (w 0x16403a828d0c96 0xd1e1ca816705c2 0x3c17885ff02f5 0x1c5415d88750082) (w 0x1a34251417b90b2 0xd1c0b3839502f6 0x1a84251417b866a 0x21d442c817b0636)) (q (w 0xcd41ca8167068e 0x9cc004832c82f7 0x2f439b830d0616 0xddc05c807306aa) (w 0xbc60b3850103ee 0x1cc328879706a9 0x14041bb82f107e2 0xc2e0b381f70172)))) (q (q (q (w 0x1944185859d011d 0x14041bb82f107e2 0xc2e0b381f70172 0xcbc18582a107b5) (w 0x1cdc1bb83f106aa 0x7dc05c82f100e6 0x14a039c1670a02 0xc240208019006a)) (q (w 0x1ce43b6874a8543 0xc2e074864485e3 0x89e1128221044d 0x1a02186c2750e99) (w 0x443c34337866e 0x1e14084840c868f 0xaac09284228713 0x5bc17183fa824b))) (q (q (w 0x5be099861f0bce 0x1fa155c0f30499 0xe641d1407f81aa 0x16da1c6c2e5055e) (w 0x1daa1cac0110016 0x16921d7c2bb051a 0x103a1f0c2dd0c12 0x1ffa08ac11f022a)) (q (w 0x53c408411f8212 0x41c0b6880d043a 0x4de0ae813687c7 0x1a02200c85d0f61) (w 0x1e6c2c144038646 0xeec1b783d0881b 0x1dcc2c14417877a 0x13dc01c85208843))))) (q (q (q (q (w 0x4440b1442f8a5e 0x144a078c0f10bf2 0x13ec2be411180ce 0x19ac2b541638072) (w 0x11542318582886b 0x1942222c31307e6 0x207a14fc08f053e 0x10f42be444784ea)) (q (w 0x13e4064855288ab 0x5440a786be88af 0x32406284e882a3 0x16143ec867e88c7) (w 0x3b2232c57d0ad6 0x17bc2c144678466 0xc7618e858288d7 0x160a0cdc19b0b05))) (q (q (w 0x11b42c1419d833a 0x117e22f858288db 0x160a22ec45d0b05 0xfdc2c1446188c2) (w 0xff622683fc87ef 0x68a22dc45b0b05 0x113419141a3889a 0xc6618c85828647)) (q (w 0xc8218dc31b0b05 0x11341924321889a 0x116622c8582864b 0x160a0cfc19f0b05) (w 0x11341fd446988d2 0x11d632f858287f7 0x160a23cc6930b05 0x1b142c1447f8caa)))) (q (q (q (w 0x121e2cc8582890b 0x1b7a247c7070b05 0x1ccc2c14497889a 0xdd62268374895b) (w 0x160a25ac44d0e11 0x1adc2c141af835e 0x12f63af85828977 0x160a25fc44d0ef1)) (q (w 0x17342c144c38e9e 0x11be2378582898b 0x160a267c6f90b05 0x20042c144d58d9a) (w 0x13a6372858289bf 0x160a27bc7710b05 0x177c2c144f98fda 0xf1e1e3858289f7))) (q (q (w 0x160a27ec81d0b05 0x1cf42c143318662 0x148622688748a07 0x160a29cc8210b05) (w 0x22442c1408f811e 0x15a638585828acf 0x160a1e2c3c50b05 0x7042c143d187a2)) (q (w 0x147e226851e8383 0x1bd22b7c6590b05 0x1e742c14577889a 0x162638085828b0f) (w 0x1b52080c1010b05 0x1134424458f889a 0x145628a85828b23 0x160a12ac2550b05)))))))) (q (q (q (q (q (q (q (w 0x1c7c2c14597906e 0xac622682b08b33 0x160a2d3c7350b05 0x8242c1414d829a) (w 0xb5e16b85828413 0x160a171c2e30b05 0x8142c140f581ea 0xcde19b8582840b)) (q (w 0x160a2dcc7e30b05 0xcec2c1434d869a 0xc622680308677 0x160a201c44d0805) (w 0xa7c2c14417882e 0x113627784f2853f 0x15ea277c45b0439 0xc7415f436b86d6))) (q (q (w 0x15b41b085708b07 0xa5e14b84488b83 0x2ac224c7b907e1 0x11c38845cd80be) (w 0x11e0128743005e 0xbc1c085cd010d 0x176615c87f88b9b 0x2322eec3f71071)) (q (w 0x1dea2efc5d70032 0x6ec031429d853a 0x6b40d14063867a 0x4aa059c21f0166) (w 0xee43de41bb827e 0xcf60bd87b0843f 0xff4334831b04e5 0x104430d839b1066)))) (q (q (q (w 0x3841f845e78016 0xc418d45ef8612 0x186c123839b060a 0xc22fdc00b0026) (w 0x2c30d8031848e 0x58c27f45ff8026 0x1e4a0b1c5230a6e 0x21c40bf84590fca)) (q (w 0x16cc0b185e10096 0x91c2ff831b04e6 0xe6c419861b0022 0x116619e800b0026) (w 0x15ea2ffc7470b09 0x1942c2834306c2 0x11642fd856b0626 0x116600980110bce))) (q (q (w 0xe542918295102d 0x44206885909fe 0x1fd429145e78026 0x442f38175070e) (w 0x9c416085e10942 0xc7c009800b05ea 0x91c19e8459064a 0xb04188839a8583)) (q (w 0x116418f827104de 0x1942ff83428583 0x35440c43258ad6 0x90442781d9011a) (w 0x140088559019a 0xe6c17b849f0016 0xccc18983250af6 0x1d443d185ef063e))))) (q (q (q (q (w 0xcf403b84590582 0x1dc18c810c80ef 0xd3c008840d02c6 0x40a06ac077067a) (w 0x1ec206ac0d5072a 0x35606a81638b22 0x186a160c0c70a09 0x1dc1a780d50016)) (q (w 0x354018831c81ab 0x2c2af432580ee 0x1dc06a8325069e 0x356191808e80ef) (w 0x352191c5210bc1 0x21c2192c271077a 0x200c0e5417f82fe 0xa2a1a7c0eb03ea))) (q (q (w 0xcda145c6a500ee 0x104c3194337863a 0xe6e09482d0870f 0x16c222cc3f710fd) (w 0x1fec1394505808a 0x17861d583908abf 0x18822d5c31d0b55 0x184407645e782ce)) (q (w 0x12121a7c34f0bdf 0x12b4395826f063e 0x10341fb849d05f6 0x39c00a87da8bf7) (w 0x11ac303c3f70882 0x12741fb85fb05a2 0x127426e848485a3 0xa3c34e44858bf6)))) (q (q (q (w 0x17ec1fb848504e2 0x10a413884ba89bb 0xb4624282d109ba 0x63a214c4670789) (w 0x1562233c66d029e 0x15429b81750b7a 0x244142800304aa 0x3a4073823b105e)) (q (w 0x144c017815d08ce 0x16a4336446781ba 0x57406e84670d7e 0x128a233c02f04e2) (w 0x59c05d8131069e 0xfac0298184890b 0xd5c416800707da 0x67c0bd807503ae))) (q (q (w 0x165c24782550252 0x4cc29181310b22 0x11920c2c1670176 0xfcc05d82d102f6) (w 0x12140c285910b72 0x61605d8131069e 0x148c27f843f0ab1 0x46c090804d03b2)) (q (w 0x3b412a848f0eca 0x2740528233046a 0x164405d818509be 0x179c04ec1670122) (w 0xfec41c8868814b 0x9640e786748243 0x96c0ec81d103aa 0xdc4099816d02ea)))))) (q (q (q (q (q (w 0xf7c2074185820e 0x1a5c0e4865704ea 0x12341b88107030a 0x14820c2c86902f6) (w 0x4143ff81850242 0x11da090c52110d2 0x16140f586a9089e 0x9fc01441858a26)) (q (w 0xda41b384b10992 0x61424e857b05f2 0xd04244848b058a 0xd6c145856507fe) (w 0x11da014c4130a26 0xfc20c2c4990db2 0x7ac0c241c98772 0xa413984190b0a))) (q (q (w 0x1c420785130826 0xc5c008853700ca 0x1a0414886f10da6 0x144a014c35b0b22) (w 0x1c41d3857b0b3e 0xc5c13982b90c6e 0xd440c2c8690b22 0x164400986cb0aca)) (q (w 0x12fa0ebc86906b6 0xf4333855902ee 0x14dc29080710a26 0x75c13686bd0aca) (w 0x20e429180f30b22 0x15f4290886907f6 0xd520bbc5370052 0x183421941d786b6)))) (q (q (q (w 0xf41ab828704e6 0x3cc0eb831706b6 0x21a41fd88390a46 0xa42be84990a42) (w 0x15920ebc5910a6e 0xd6c0bb81d70e3a 0x12641cd816482ef 0x15f407983fb10d2)) (q (w 0x159401e86e10052 0x20e429185910ba6 0x1484434802907f6 0xe84223835283af) (w 0xf41ad81d7055e 0x20e429185d30aca 0x1484434802907f6 0x127c3ef41d78b22))) (q (q (w 0x114433384050ab2 0x19403881c70a26 0x148c079817703ae 0x148443484991072) (w 0x14dc014857d07f6 0x17bc0fe836a8053 0xae431b866501da 0xc5c34282730c16)) (q (w 0x1d4265868106ae 0xd6c014852110d2 0x1f3c12d41778b22 0xd5c291868503b2) (w 0x146c05f80750242 0x59c2ac8177013a 0x148424c835b0052 0x1f3c26b85a28053))))) (q (q (q (q (w 0x148c01e81670ab2 0x146c05f80750242 0x15642908499013a 0x2760bd856502ce) (w 0x2192090c1311005 0x59c2ac82270f9e 0x76403a81d50242 0x5de290809d10d2)) (q (w 0x4840bb80ff0965 0x16440ec807503aa 0x156207fc52110d2 0x3fe07f81670b46) (w 0x87c1dc83170891 0x144c27f857b06ee 0x1cc06280c9019a 0x14842c880ff0172))) (q (q (w 0x64a039c1670ab2 0x16fc0b687a1029e 0x1d2c03a81050ffe 0x27403985230266) (w 0x1ce290886902ce 0x276039858f0a41 0x15ec07fc7ad0dd5 0xa434086490243)) (q (w 0x164415d85650572 0x27404883a110d2 0x185a04ec5910a42 0x201c3114177889e) (w 0x8bc2bb41d78486 0x75c2ac844101d6 0xc5c13987e70a26 0x10c403985370d02)))) (q (q (q (w 0x1644290809d10d2 0x12640bb862483af 0xdbc2898585044f 0x14dc01481d70b42) (w 0x1b4c34d41d780e6 0x89c289837700e2 0x1594090849d0b0a 0x1eec16d85d90e2a)) (q (w 0x10c403985370052 0x1644290809d10d2 0x5dc355409d83ae 0x144c033802903d6) (w 0xea418b82730fce 0x48603985370b22 0x156425b882b0af5 0x127c2cd858d093a))) (q (q (w 0x1f9c090858506f2 0xe9c18b83ab04e6 0x4cc29180730752 0x27443485210b22) (w 0xfec14585648243 0x15641e486e108fa 0x4cc291836f093e 0x86c2c8809110d2)) (q (w 0x48604e85210242 0x1f9c340831704e5 0x161411385130b42 0x1cc29b80290242) (w 0x7c42ac41218b22 0x1a8c23e86eb02ef 0x148c01480710a26 0x27443485210266))))))) (q (q (q (q (q (q (w 0x1b4c30c857c83af 0x1cc29b803d03ae 0x126409985230252 0x86c04e88690a42) (w 0x166c30185650122 0xe9c04e85210b22 0xfec21641d78b22 0x159413681850da6)) (q (w 0x1a041cf859b0c06 0x75c16d88690b22 0x3442ac41858242 0x148c0398537093e) (w 0x15ec43485210266 0xdf4289859106ea 0x136a068c09d030a 0x112c0a1843903be))) (q (q (w 0x13fa0a1c2f90ce6 0x1592086c10d0a8a 0x68c31e810d01fe 0x1284211857b01d2) (w 0x3cc2be8291081e 0x1cc29b802901de 0x164409985230252 0x9c4136809d10d2)) (q (w 0x3a629080d10242 0x59401b86030a99 0x4cc291812901d2 0x27443485210932) (w 0xf424c816481d3 0x27409985230252 0x18c207fc8690a42 0x3bc079857d0522)))) (q (q (q (w 0x4cc291802901fe 0x79404e88690a42 0x1cc29b80e90ab2 0x1592014c0d10b0a) (w 0x4841388029021a 0x27409985230252 0x15f2014c8690a42 0x173c07780f30822)) (q (w 0x1cc29b881f04ea 0xf421582af0252 0x148404e81330a46 0x164401482bb0aca) (w 0x3143eb402990d2 0x24e04983a680e7 0x1d94313874501d9 0x30c279409d8266))) (q (q (w 0x5da061c4630a0e 0x2172068c0c7018a 0xe1c22f40e985a2 0x3bc02583f70b0e) (w 0x3fe0e181c5032a 0x12b2086c0f510b9 0xa4410484870902 0x116c1ac41218da6)) (q (w 0x596369829105f6 0x16e423f83f710b5 0xfdc1c4417780de 0x68e3c086c8830b) (w 0x48400882910819 0x8d409885768387 0x75e1868660838b 0x6c20efc0470b99))))) (q (q (q (q (w 0x11c02841b1848e 0xd6184803500a6 0x71a023c24704ad 0x91c1e74051848e) (w 0x9e1238026838f 0xd2a034c24700d1 0x91c3274209848e 0x90e1238472844f)) (q (w 0x110a0c8c2470321 0x91c1ce4257848e 0x3c612380f084b3 0x3fa12dc2470645) (w 0x2942b740ff848e 0x91e16a87ea814b 0x135213fc1950d55 0x1ec216ac3a506e6))) (q (q (w 0x3543d142db81fe 0x546075815081ab 0x71217dc0c70e7d 0x10bc29141c581d6) (w 0x13fc065857a8613 0x75e1c881d6861b 0x922191c31d0749 0x13fc2b482498032)) (q (w 0x15ec3d680cb0dce 0xf1c32185a106ee 0x144c05c831d0676 0x175c42b434181a2) (w 0x1340c6818b01da 0x13fc2ac8019005e 0x15ec3d680cb019a 0x1ee427f434b8172)))) (q (q (q (w 0x3542ac83f10192 0x1cdc340828d0942 0x1f9c139834b06ee 0x34428982050172) (w 0x50c2e8428d8682 0x10940e1857d0fbe 0x59c2b2853703f6 0x33427f85590082)) (q (w 0xb142bd85850196 0xd6c2d0837706fa 0xd0414680370b36 0x13fa0a1c0d10a26) (w 0xf2406487430892 0x144c1bb84a10ab2 0x9c413680b901a2 0x31c1a5851283f7))) (q (q (w 0x71c2bd426d8af6 0x15940a1802903f6 0x13fc020826c8287 0x50c0fd857b0196) (w 0x71e02f86d68287 0x71e0e38009010d 0x168405c87ad06ae 0x1cda0fdc4a10286)) (q (w 0xf24066857b038e 0x168405c81fb0ab2 0x3360a180d10a26 0x1b42068c0c90fad) (w 0x128405c83c900be 0x34427f41438702 0x40a0a1c14301a3 0x46c0a3820b0ffa)))))) (q (q (q (q (q (w 0x22c0ef80a300aa 0x12741f880870162 0x1ee401283c90392 0x2e413980d10942) (w 0x144a051c1430702 0x1ec2039c0a300e6 0x59c2ac819f0786 0x28e2a48101007a)) (q (w 0x1624048856702ed 0x3b4098814907f2 0x8040f981fd08de 0xf2428980a5091e) (w 0x59c2ac819f018a 0x50e02587b081a3 0x8620a4c549033e 0x87439c8811029e))) (q (q (w 0x67c05185230266 0x83424781490a92 0x8e42b540a381a2 0x5262ad855281a3) (w 0x1f740ec812309fd 0x48e01f81670ab2 0x5c40ea811b01d9 0x75408287a70f56)) (q (w 0x5de08281230b6e 0x41409185b704b5 0xcc11d80ae838f 0x20cc1f780970616) (w 0x13fa019c61b0b96 0x18542b2857d0076 0x15ac08287a701da 0x66c26281d0815f)))) (q (q (q (w 0x2be24e8105015e 0xc4c02481cd07e1 0x6cc08184610772 0x66c06e81d1036a) (w 0xe8a024c1670616 0x1ec422d88590772 0x4140b8811b03a2 0x3b40d5804881bb)) (q (w 0xcc057842b01ba 0x1e9c0b8817302ce 0x16dc2b5806f00ca 0x4c0e3840d0246) (w 0xce0bb8075020a 0xf9c1f282ad0ca1 0x1ec421588590126 0x140b985b7015e))) (q (q (w 0x48c0b8841f00ea 0x414009840d093a 0xcf40e381770066 0x12603a85b08067) (w 0x14203ac3f709ed 0xbe41c6409380da 0x6240f440af807a 0x41624086f281bb)) (q (w 0x48e03880190161 0x11820bbc0c70a25 0x148a0d4c1b50352 0x5dc0f8405780ae) (w 0x6ae01487b082ef 0x168416686ff0205 0x2b4054807f06f6 0x1c404280a10116))))) (q (q (q (q (w 0xbac0118207013e 0x8e05c8177031a 0xb405b80810b35 0x2a6011823680ff) (w 0x99c101802301d9 0x2b60bb80b90152 0x1f9c38286e700fd 0x5dc05681b38032)) (q (w 0x2a605c80a904ce 0xa641aa832f1051 0x20c2c5878a815b 0x20e14c80ad0b42) (w 0x2ac06a85b300a9 0x25c42880ec815b 0x20403e8355015a 0x99c101808300be))) (q (q (w 0x2e40bb84a100e2 0x8c11b80a90046 0x64142870480fb 0x1c14047807e8103) (w 0x2040388019111e 0x3b40d982310bfa 0x1f42fe82310406 0x1f601180b902ee)) (q (w 0x80c02e80710cf5 0x62c01180b901da 0xd52011c17700fa 0x1eb203ec3db1046) (w 0x7c2011c4a10046 0x1c43d2407f8f22 0x8c186408186f6 0x48408640238942)))) (q (q (q (w 0x119c09c85228107 0xddc32485390186 0xc8c31f833b09aa 0xc7401183c90f7a) (w 0x171412485a08153 0x2e42b480a9059e 0x2a619d84d50046 0x1fbc373837b059d)) (q (w 0x8c1e484d50152 0x7dc3f386e68153 0x1cda056c023059e 0x1944280828700e2) (w 0x2b601180ad0772 0x148c03084670be9 0x13c02a803f0b52 0x30c324802f06da))) (q (q (w 0x2b41f883770a02 0xf0206ac0230172 0x1522086c02f068a 0x43404880290efa) (w 0x6c336815101da 0x1404061802f01aa 0xfc41bb836d0c92 0x2b405480230172)) (q (w 0xb3c03880cc8153 0x2a60548023015b 0x15405a811b1025 0x3b41438604816b) (w 0xb6017802d04e6 0x1a22066c59b009d 0x1f9c3a140d58172 0x2e406a85c507e2)))))))))) (q (q (q (q (w 0x7406640d58046 0xb3c06183f10e86 0x33601180b901aa 0xab42ce8403053d) (w 0xefc3a18287003a 0x2e416780c307e2 0x20200ec0a90046 0x2061f887430156)) (q (w 0x22c043805f0059 0x2042e280190246 0x2e4066801d00e2 0x6403e401d8046) (w 0x7428080bd00e2 0x15d200ec0230172 0x2d43ee402d847a 0x1542d48255012e))) (q (q (w 0xbc05c804f007e 0x1ec2040c5c503ee 0x14dc169802d0106 0x1b0414283250102) (w 0x1540ba80710152 0x13c020803f0a46 0x168401780b90032 0xddc01185c503ee)) (q (w 0x1841e04081803a 0xfc29185a908ce 0x1fbc1b6804f00aa 0x7432480c3005e) (w 0x20428080b9059e 0x56416f404f8046 0x43404b85b70586 0x19b40a8818f01da)))) (q (w 0x13c00d80070006 0x19243f7802f0e32 0xb3c28080c306da 0x2e4054801d0102) (w 0x1cdc2e2401b8046 0x1400480230186 0x3b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(13,14430109729),(14,118207164784673),(15,16711630971),(16,8486430115491096485970),(17,14429986849),(19,90068884532268669761585190),(20,14429413491),(22,1035951072483262497),(24,1917043),(25,129207717257391),(26,68009715026031669142495374),(29,56630687948817),(35,35738154893344),(36,118211393020046),(37,15704932475),(40,30239925518358),(43,136354945687598),(44,117661637238967),(45,113811266068649),(49,16442949781),(52,53332421566489),(53,544983388365709337),(57,123708749561889),(58,8671010161618616500338),(59,14161666199),(61,7600707120700443901999),(62,65289927079803383096459400),(63,12953288737),(65,1040449721489907826),(71,995415378846400626),(73,47832447205414),(77,65288783368159464466333832),(78,1058448728514576526),(79,7121285482350571135129),(81,12550856818),(82,842273747042017394),(83,53332488609809),(86,123159732289569),(87,8080619713538147344416),(88,7969808679346279465096),(89,544750443698991235197847158899),(93,128657491681403),(94,105563586428961),(97,105563317993505),(103,2039994),(104,963826951616323601),(109,7121285486749087408273),(110,127006546452625),(114,116004315775031),(116,1040455223611449458),(120,391843407305449486),(122,1040451924875460722),(123,3763379014006881976359),(126,1121523314097250473),(127,69820004526785198222139414),(128,102816619053134),(129,1786042),(130,15638143153),(136,10200997911),(137,36271648864101102483046444),(138,127006882013353),(140,1117019716349255887),(143,1058472918575866001),(144,1058472920454709362),(146,16644907145),(151,262471399174598938029111967814),(154,1035943926597091415),(155,128654404575279),(160,136904701304985),(161,1917106),(162,297136439988694783525038456872),(163,98967926169768),(164,8486367044205525196864),(166,842273747243212914),(169,129206173704365),(170,123314012660899627881725981),(175,1117019716348993711),(176,26391433527310),(177,1785971),(178,1040449723436286066),(179,1581239),(183,8671005648673207345294),(189,13893034107),(191,15704957051),(194,1117021915707727986),(200,8670811983985437507616),(203,129204428857517),(204,891791900586811473),(205,100617462112370),(206,102816485367922),(207,102816619585650),(209,1040449724912812182),(210,119859653853248),(212,115461137539186),(213,1761395),(215,8338914727845095194738),(216,544971293066715168),(220,463901551636111385),(221,10994750418568285085706),(222,1117015865776078881),(224,36574212369422328770519078),(225,129208120172658),(226,8670811987840976789619),(228,8302021240248908120221),(229,1121499123901980838),(231,6899906540717217112215),(235,4766908537160839793974369289953312),(247,1116992773347090489),(248,1581152),(251,123158188490785),(252,1008919579114192929),(258,968391028141899890),(260,9150404799259365212192),(264,4538254862241199677472),(271,1013430326775996573),(275,58829241180177),(288,91268995096625),(289,4464512930189375045664),(290,35737282363430),(291,8154384206473894936712),(293,463901001343385614),(294,30790016876566),(295,9150449853955188408377),(298,102816619290738),(299,4464548963384440586272),(300,71333006696401531641987104),(301,1523827),(302,463924093772226574),(303,8486466157489234174016),(306,1053962173465026702),(308,94011465785358),(309,220457719136328),(315,436896997912944662),(318,100061397270598),(319,98410049232918),(324,127008761258150),(325,127008090284239),(330,126456051392551),(331,36271759544557298067570732),(334,127008157278374),(336,1013423726350508177),(337,63173790476717909945294998),(339,544988887064920086),(341,463901551636111382),(344,986405979695562867),(347,1058459725644292241),(350,8670987648019868508330),(351,1053962723422486682),(352,837753100084658209),(359,123158188458017),(360,1058472921126355058),(361,644071375254192175),(362,8302021239699286474866),(363,869297544567668850),(364,53199082463666751791022216),(365,8522940760284646006806),(366,48384350666774),(369,869297544567799922),(370,43985767317518),(371,43985767284750),(372,463918595677175855),(373,869298093518168209),(375,123159195344929),(376,71031476294353117611524250),(381,53332153073689),(382,463918595676708878),(384,47834259308566),(385,70730204169238078947467406),(386,123709286916303),(388,8486511180290160984160),(389,105565264421008),(390,15033565217),(391,7121285486748886106257),(394,1058470170803470504),(396,118211795902578),(397,120410819158130),(398,120410953375858),(400,117661972979827),(401,990912328974418034),(405,1058455326389821582),(406,7859263322892843270280),(408,1017933376915914866),(410,15704973435),(411,1117016967100424306),(412,7969745628951496261777),(413,120410952818802),(414,1695927),(415,73752592536779443454320793),(417,48384350765078),(419,15503999127),(420,7896134305131719491634),(422,71032472535644281364398194),(434,56628540203025),(440,1499200),(441,1013431426891849943),(447,53332488609824),(448,123709622419609),(450,124801549918246),(452,136354945843375),(453,136903761952921),(455,1121524412870746278),(458,129205167054999),(460,121502545084448),(470,123159933321309),(471,1058466323385409711),(473,3431499767861029175324),(482,6936818041063652671602),(483,986407080079573106),(484,12886179873),(485,123159127490592),(486,9150512881254523396128),(488,69823546729544850863652978),(489,8187928623),(490,1058472920723611790),(491,927847082864812096),(492,48384350765111),(496,62567150477271541508997142),(497,8523238035801391882410),(500,35738154819616),(506,14352080357984647831590),(507,129208120270962),(509,15436898419),(510,15705333875),(512,1917146),(515,3837386685927263756335),(516,896272957272678447),(518,1058472919313989746),(523,75264155662188648540119154),(528,1017933926738837618),(532,56523739202121217682391154),(538,117651502719026),(542,463918595744325646),(546,97863179329587),(548,8302025743848803926161),(550,9150449851753615007760),(554,1035875748420378638),(555,1035933477075992609),(556,71032915284523648158122098),(557,124808731189362),(558,134155586912370),(559,134155586650226),(564,136905641074802),(565,1062978720179241074),(566,134704470073458),(570,1017933926604423282),(572,1117016966630621298),(575,842273746773524594),(579,1058473471284658290),(583,102816686727282),(586,14757949264401084923962),(587,8670983144970533838963),(589,8187813935),(594,34456525915544702910005266),(595,224853617901608),(597,164380478373928),(598,9150643533479386071154),(599,218256548134952),(602,8670987648570161225843),(606,1121520564580032626),(608,218258695880776),(609,1058472920589369458),(610,1117016964818419826),(611,53331616153614),(615,129208187412594),(616,127008023134361),(617,48384350666807),(618,120411020517490),(624,114905475383328),(625,1053945129088696474),(626,118209782366383),(627,123709756661965),(628,842274297670320242),(629,1053965472737747040),(630,544971292731105312),(631,8375772172352155369586),(634,927847086018904097),(636,8670956121171934175346),(637,8670816494190054449266),(638,986406529921523826),(640,105563586494497),(641,1058472919582457970),(642,118211392954518),(645,117659959230487),(646,13825605706),(647,1035911484024561697),(648,1117015863091470423),(650,1121516718168154226),(651,745531),(654,999489),(655,1013427577660858483),(656,12483256435),(661,123155504037921),(663,8486511180284925698087),(665,1053944579600900150),(670,9150593984536695742522),(671,128657491705979),(678,13824811023),(679,1008926176184057889),(682,9150639008432972570679),(687,71032730817085660781297838),(692,990912328974811250),(695,842273747041992818),(699,6936818044912748806259),(700,1116998272919207993),(703,1117021365079072888),(705,8634062633025789968498),(711,842273197286178931),(712,14630740083),(713,3800470679781707800623),(714,1058459725644046478),(715,109413957820530),(716,1121520566325100658),(717,14497276047),(720,119311441690777),(721,35737886384160),(722,53332220182560),(723,8523287577596651708530),(725,1058466323385409650),(726,1058466873409683663),(727,1117019716349132998),(729,116562259992721),(730,13960339658),(731,1058448728514674830),(733,463901001410535466),(736,9150593986729276547159),(737,9150512907648506642489),(738,123158188392481),(739,247725470450499606),(740,127558852591791),(743,25841342136334),(744,66527366414392),(745,129207784661199),(746,35738154827808),(747,106115288629401),(748,8670960626971792859293),(749,53332488618016),(750,1058472918575865970),(751,65289115477109534427873425),(752,121510061416480),(753,9150593984536427307062),(754,9150593972441799458873),(756,106114953125934),(757,106114751733806),(758,1062978718233223343),(760,35737886392352),(761,116560246309013),(763,26391433494542),(764,47832514355238),(767,136354475982937),(768,127007553347726),(771,74962145631270866876162162),(773,102816753819802),(781,1058466322848465038),(782,109413219557518),(785,35737819299865),(787,842269349196808334),(788,96218677321870),(790,15032918049),(791,1058466323049865370),(794,127007485706321),(796,121502545149984),(797,1058469622188753101),(798,986394433817034909),(800,106115422871725),(803,1013428127954157718),(813,869297544030929050),(814,1491066),(816,1058466322915647686),(819,35737819275289),(821,47832514355250),(823,1040449725517127830),(827,5302206481),(828,990912328639135900),(830,15571149026),(831,66527366496326),(832,14497276114),(833,109408387129442),(835,25841073528846),(839,136901480038553),(840,1058466873409683661),(844,463924093772226634),(847,8523382166934332252302),(851,127007485976746),(853,30790016974870),(854,4464575989931483717654),(860,129207784538314),(861,113813010702478),(864,14430126223),(865,824258249557745814),(871,986394433816969373),(877,111606940426310),(878,544992186270670873),(881,15033958433),(883,121510733349021),(884,129207784677578),(885,53332220174368),(887,1121523315976560841),(888,127008090284215),(891,8633923006042299809964),(893,130306826453197),(894,119303521828896),(897,8486367031561879601216),(898,53199119357155448965939336),(903,1058470170803519662),(905,986399382491603098),(906,129207314809039),(909,127007553347729),(912,114363102470286),(914,1117015867454570701),(916,544988887400505376),(920,15637020720),(923,1013428126947156118),(924,1058448728716075162),(925,11812593815),(928,1008911882129981473),(930,102816485294234),(932,57181114851376),(933,1058449279075868826),(934,47834259308599),(937,109413152407694),(939,1058466322848489614),(941,8670987648019868377263),(942,4538317926931043573774),(944,1040428282691272873),(945,11812593834),(951,986402131404865678),(954,8670956116767847153696),(961,1058470169796755610),(962,15503999119),(967,113259361722383),(970,927847080649941007),(972,69520835551190734189494319),(975,102816753819818),(980,113256207941664),(982,15033663521),(984,122),(986,66527366496294),(987,96768768680081),(988,123709286916241),(990,990912328639144093),(992,1121523315976298665),(994,136355079921832),(995,3800466176732373311510),(997,12885901359),(998,927841582420713487),(999,12885303343),(1001,123159127916625),(1002,1053956124741918895),(1003,1843264),(1004,126457662332999),(1005,1117019716348870822),(1006,12349530255),(1008,8707921672960638042284),(1011,14430052505),(1012,9150620994032718315568),(1017,842273747646120104),(1019,129205167063215),(1020,990912328102273181),(1023,1058448728514674833),(1026,113811198918822),(1028,127558852731046),(1029,999479),(1031,1040437628540108969),(1032,842274846889312426),(1033,103915929870504),(1034,35737282330638),(1037,463901001410535438),(1042,1008919572671488015),(1043,43433930907686),(1045,53332488609857),(1049,113813212414094),(1050,96768768680078),(1052,129207784399023),(1053,8302021240799134081227),(1055,544988887064903712),(1056,963836847220981792),(1057,116004383023159),(1062,842269349196734606),(1063,53330676482096),(1068,14631256187),(1070,15705260155),(1071,8154420235271450837128),(1075,981897974974726225),(1076,15704481907),(1077,1117021362931589240),(1078,85771571437601),(1080,15704998011),(1081,927843781712404495),(1084,981886985562972214),(1087,8670987648569691291822),(1089,58337054090517622958440584),(1095,118211392749713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6416786470f71 0x8c0048005003a 0x58c18c40058036 0x1ee41b68681062e) (w 0x2600d80230186 0x5c40b9811b028d 0x7403d8522803b 0x1cdc2cd8275002a)) (q (w 0x13d4058808b05ee 0x21c02f87b9060a 0x1405c837700e2 0x1f401180090036) (w 0x2e4004807106ee 0x1601180ad000a 0x148a004c53f0f61 0x324226401b8086))) (q (q (w 0x1c6c14783028047 0x1560388082809f 0x12a030c8710f61 0xb241d9407b84fe) (w 0x206320852280fb 0x148a041c12d0a45 0x3f429140978c4e 0x1440ca84448153)) (q (w 0x148a055c0f30b26 0x64429140ad8712 0x27604e8522816b 0x33621482350789) (w 0x148a06ac0c50ab1 0xc6c2cc40fd8bba 0x46e0c08196821b 0x65a074c0e90f61)))) (q (q (q (w 0x1b429b41238306 0x4e61b084d2825b 0x15620a8c2530bf1 0x15aa0acc4ff0192) (w 0x486032806d0242 0x14f20b8c5170a75 0x148a0bbc35b0516 0xfdc0af41818066)) (q (w 0x21cc3ae882a831f 0x1ec429f818f0a46 0x5c428b854105f2 0xd6c378856a82e3) (w 0x15c42ae86eb107e 0x5c60b8856d10ce 0x14fc090c12101fd 0x149412781918f62))) (q (q (w 0x5c428b81630a8e 0x7940c8419782c6 0x5c40cb85710a5a 0xb44004417182c6) (w 0x5c60b181710323 0x63c0cbc49b0a45 0x1f540cb41b382f6 0x5c40bd81630366)) (q (w 0x93c09087b0832f 0x58c0cb85470a4a 0x95a090c0090a2e 0x15b408c856b0b82) (w 0x15c40f282d107ee 0x65c090852d0012 0x260d2816302e2 0x240b181910e81))))) (q (q (q (q (w 0x6442a741198a2e 0x2600481630232 0x1dd2035c06b0a0d 0x4862b5811986c2) (w 0x1f6c30380e70fc1 0x1c3c15c810b081a 0x96c004818f07ee 0x63e18d807482e3)) (q (w 0x161429b81e505b5 0xfdc0d7856b025a 0x1564004825b02e2 0xa0418382ec8013) (w 0x1dc00c832c825b 0x151c394854082e3 0x169419d86348323 0x6420cbc28b06b6))) (q (q (w 0xd0c18986790756 0x6ce31c8568834b 0xf42004c00900c1 0x1861da83b706e6) (w 0xa2c030883b0ad1 0xc4c03682a680c3 0x34606884fe836b 0x84429180330945)) (q (w 0x66e0cd86c28067 0x1aaa0e3c5050a45 0x15920e6c047041e 0x5ec2a488710066) (w 0xd6c26a40338f62 0x79421a417b8dd6 0x12c29981af032a 0x6ca0e8c3f910d6)))) (q (q (q (w 0xddc2d0857b0572 0x15ac28983c706b6 0x734032806d00ce 0x15242c2853703ca) (w 0x40c3d8803303a2 0x148a019c25b0012 0xebc090403f807e 0x12602280488243)) (q (w 0x18b4019c0330ab1 0xe0409a863a8367 0x4d643881c906b6 0x7429b84070a45) (w 0x234236806f0016 0x17c19f8339010e 0x4d41f587b90636 0x159400c8585082a))) (q (q (w 0x15ac05c84ff0a26 0x14841e483b9000a 0x1ec408181b30afa 0x2401980c9018a) (w 0x144c15084fe8013 0x32405c81b30012 0x262ac8033018a 0x14ea019c17d0be1)) (q (w 0x784019405f85f2 0xb9c13c84c08067 0x21e26382b3099a 0xe9a046c10b1011) (w 0x19407a40c58dd2 0x1b42b5825b0206 0x3d60c288708193 0x4d62e7821300a1)))))) (q (q (q (q (q (w 0x4d407782890abd 0x12442c083f7031e 0x21c20bec52302ce 0x6160b381af07ee) (w 0x6142b5805f107d 0xf40be85470a82 0x12843d880f50a46 0x1594064810304b6)) (q (w 0x3260b38537093e 0x21e429980f508b1 0x96c06487b102ce 0x11642c0417d893e) (w 0x96c06487b10922 0x96c07a87b0830b 0xc9c149807c81eb 0xf6416e8191107e))) (q (q (w 0x15ac03683930132 0x69203ec54707ba 0x5dc03e83dd00da 0x3241ee80f5030a) (w 0x12842bd817d0ad6 0x1ec4248858080fb 0x1840cb857a81eb 0x40c12d80c900fa)) (q (w 0x1c942614061893e 0x326038866e80fb 0x9340ec80110115 0x9cc144802501de) (w 0x961fb82b90986 0x14dc2ff884308f1 0x184002856b02ce 0x63c3d8801f04b6)))) (q (q (q (w 0x59c12d80f507ee 0x68402541778206 0x14dc405817d82fe 0x94062418582ce) (w 0x1d2012c3f700da 0x63c012870f0742 0x14dc002856b0172 0xb0406584f102ce)) (q (w 0x6141fb80610a82 0x374081817704b6 0x5dc2a080cb09e2 0xbd2012c4a100c2) (w 0x1a0c1ac40618ea6 0x16b2032c31d00ca 0x9d42b286610bc2 0x15f42c2867f02f6))) (q (q (w 0x59c0d7831d07e6 0x159203ac01f004a 0x15f42c286ad0232 0x1b4012856b003e) (w 0x15ec42c80750ad6 0x59c3d8848d0a6e 0x59c32e407581ea 0x10c30e861a818b)) (q (w 0x40e00f858481bb 0x3741b087d905b9 0xc340c481030ae6 0x14dc002856b00da) (w 0x3762bd802502ce 0x15f2081c30d00e9 0xd341394177804a 0x16540c2c8590eae))))) (q (q (q (q (w 0x3cc09a80370a9a 0x15ac036810302ee 0x148c0b38537000a 0x314246849301ba) (w 0x75a03ac0f500ea 0x192062c3130756 0x19642c81af07e6 0x151c2a0812110b1)) (q (w 0x37603a87b1003e 0x1b42b5825b00c9 0x150c20a81670a4a 0x1ec400f8547004a) (w 0x5ec42c406580ea 0x1ec406e853b0a82 0x14f43e340f580ea 0x19412d80f50ad6))) (q (q (w 0x150c2a080dd0a76 0x1d43d8801f004a 0x21fa032c7b110e2 0x148c0798859070a) (w 0x21a07ac54301bb 0xca4163802b072e 0xdfc37585cf098e 0x3d429d805f10e6)) (q (w 0x151c20a8541084a 0x148c07987b1003e 0x150c0b3852500ca 0x1ec4438802500ea) (w 0x10c15b818480bf 0x150429080cb09e2 0x105406e87b100ea 0x7c2a380250a86)))) (q (q (q (w 0x1d402f81670a4a 0x1ab429d40438f62 0x151c01285430086 0x142b5806d003e) (w 0x150402f81670a4a 0x59c0be87b100ea 0x4ba00fc4a10f62 0xd7417c837f04f6)) (q (w 0x624291402586be 0x17e07c85228087 0x148a032c1330a45 0x4242914045808a) (w 0x21e07d852280eb 0x148a06ec5c90a45 0x5cc29140f582da 0x3ee083852281f3))) (q (q (w 0x148a081c16b0a45 0x61c291410782d2 0x4860c185228213 0x148a097c6290a45) (w 0x1d8429141338bda 0x5a63b18522826b 0x148a0b5c75b0a45 0x1394291416d8b6e)) (q (w 0x5de39d852282e7 0x148a0bec8350a45 0x2044291418389f2 0x57e0af8522830b) (w 0x148a0c3c8050a45 0x213429141898ffe 0x6461e28522831f 0x138a0cbc7c10a45))))))) (q (q (q (q (q (q (w 0x1d2c29141a182ba 0x6be39c8522834b 0x148a0d9c15d0ded 0x73c29141cd8fee) (w 0x7463538522839f 0x148a02dc05b0a45 0xcac29141d78f6e 0x7a641c852283bf)) (q (w 0x148a0b7c16f0a45 0xe5429141fb85e2 0x47e08f85228407 0x148a107c3e30a45) (w 0x57418440cd819a 0x7600e852282bb 0x148a108c80f0a45 0x184291411b8236))) (q (q (w 0x48e091852280c3 0x15aa024c0490a45 0xfd42544213800a 0x2600f80088433) (w 0x2200fc25f00d5 0x3141d34009819e 0xac2035c2bb0c5e 0xaf428140c58576)) (q (w 0xfdc092867c819f 0x45e08b80ec824b 0xa2a11bc437052d 0xc6c19f423986fa) (w 0x1a7c23483bb0706 0x8f61c580888477 0x22068c0d10af9 0xfec0f4420d841a)))) (q (q (q (w 0x21c07a42498012 0x20417180ed0bd6 0x1564127c00900ca 0x11403042578492) (w 0x18600480650576 0x95e12b82510945 0x13ba030c0610ac9 0x11042ea86fb044a)) (q (w 0x7a4032813302a6 0x15f212dc00902ea 0x15ec12d82af0d32 0x1840b481830ad6) (w 0x95c24f855900ca 0x272030c0090492 0xf242e28091007e 0x2412b849f00c2))) (q (q (w 0x2212bc03100c3 0x163c004425b8d9e 0x6760ce800884db 0x22116c22d0011) (w 0x4c400442338466 0x19603280088263 0x22048c0910011 0x85c004421b8436)) (q (w 0x8c61188008842f 0x2210ec21d0011 0x88c00442218442 0x4ae106812a8447) (w 0x220cfc19f0011 0x8bc00440838106 0x85610a8008845f 0x2211ac2350011))))) (q (q (q (q (w 0x83424a427188fe 0x9e6247800884eb 0x22099c1330011 0x12f400442858f06) (w 0xa2e32d8008850f 0x220b5c16b0011 0x25c004416d82da 0xa363de8008812f)) (q (w 0x22149c60b0011 0x1fcc00442998f3e 0xa9e2748008853f 0x22013c20d004d) (w 0x13ec00441838306 0x6160c28008855b 0x220c4c1890011 0x36c004418f831e))) (q (q (w 0xac6187800881b7 0x220c8c1910011 0x684004409f813e 0xace3fc80088343) (w 0x2215bc56f0011 0x69400442b98aee 0x6be0d78008834b 0x220d9c1b30011)) (q (w 0x2d400441cd839a 0x2060408008816b 0x220e7c1cf0011 0x72c00441018202) (w 0xaf610684a48397 0x2212ac2550011 0x169c00442c18b2e 0x5360a680088587)))) (q (q (q (w 0x220efc1df0011 0xb8c00442c585ae 0x7a60f48008858f 0x220b7c16f0011) (w 0x7ec00442c98c7a 0xb361c7800883f7 0x2202cc0590011 0x47c00442038406)) (q (w 0x83e1078008823f 0x2216bc7450011 0x8340dd40b38166 0x83610f80088377) (w 0x2210fc5d90011 0x33400440fd81fa 0x2960528008819b 0x2204ec09d0011))) (q (q (w 0x28c00441c5838a 0xabc1d582b28013 0x4be09780ec8147 0x17a402d42dd812e) (w 0x24411882c50322 0x3b42f5805a85bf 0x1562171c083058a 0xb8c25142e783ca)) (q (w 0x1843d8804b0436 0xe641d242e384ae 0xa0c00b819900ee 0x86c3b782b504e6) (w 0x4243d8857b0096 0x11402d8087023a 0xb8c143810d01da 0x20c12b806107f2)))))) (q (q (q (q (q (w 0x108410d8582802f 0x21e08481d680b7 0x15ec2c287d90271 0xafa08ec537021b) (w 0x12c3ec821b01ca 0x16c2b587b10a6e 0x95c03083f9002e 0x144c1b183e0802f)) (q (w 0x38c2b582a300da 0x204188809109fa 0x20cc1798097031e 0x11400a8011025e) (w 0x5fc29b857b030e 0x5c12b80610f62 0x5e0bd85648023 0x16e00882570af6))) (q (q (w 0xc4c1d586db0745 0x1f6417c874d0bb6 0x15ac29b857b0aca 0x21b2008c01100b6) (w 0xb7c040812f0036 0xb8c2bd86e3058e 0x146200dc01104ae 0x17ac2888361013e)) (q (w 0xb1418980ed0042 0x862bd8083057e 0x8402dc0910a35 0x1842bd80c10426) (w 0x1b8c12b80110036 0x96c3d6401b8022 0x6e008801b0dc6 0x6c010c49f0dc5)))) (q (q (q (w 0x12402c40118022 0x12619a87b08037 0x72a008c0610022 0x159202fc1ff00be) (w 0x1002030c57b01a2 0xb7204bc01100ca 0x146a068c2d7008a 0x27e07685eb013e)) (q (w 0xc2071c083058a 0x90c3f440e58492 0x114132412f8b4a 0x1140b74139830e) (w 0xbdc097417b90ba 0x11400a817505e6 0x25c2c2818702d2 0x5600887b102f6))) (q (q (w 0x5b401680ef0f69 0x7a41f9804502de 0x4bc0088138825f 0x5604b8585002a) (w 0x161204bc01102c5 0x93c2ac80b503ca 0x4420080970a6e 0xd8413d84d2812f)) (q (w 0x84c0de802d03f2 0xb1c04f8512805b 0x2174032811b018e 0x30401687b10b22) (w 0x4400a80970a6e 0xa6404240158af6 0x26a016c0650406 0xf8404a800706b6))))) (q (q (q (q (w 0x2d40ec804502da 0x14dc2ac851300da 0x71c2b5857300d2 0x4403280d10406) (w 0x442008015093e 0x166c0ef835680d3 0xbe437e8203012f 0x1baa04dc0690aca)) (q (w 0x1a62012c55d004a 0x942b2837f072e 0x26c2b587b10afa 0x100421280690022) (w 0x8400a40258022 0x6c00ac57b004a 0x6e00883fb02d6 0x6c15b80a50129))) (q (q (w 0x6e00a801100ca 0x4400d80bb0f61 0x7d40e54011802a 0x17c041810301da) (w 0x6e0328030802b 0x17a40be402184da 0x1c84139402581da 0xc6c1d2405f860a)) (q (w 0x11402f4069876a 0x116008806909ce 0x17e008831d05a9 0x7ec0f4845b0419) (w 0x3407a85e9029e 0x2740d781a505ae 0xb7204dc01100ca 0x1f6413e409f85ae)))) (q (q (q (w 0x961628024816b 0x26c15f83130169 0x84022805f0ad6 0x1002022c1630043) (w 0x26e032805f8042 0x2d604480d90be5 0x26c04e800d01e9 0x6c40a485c28177)) (q (w 0x424360856b0cd6 0x41c07681870a6e 0x116c25080bb029e 0x1614008809d03d2) (w 0x894111819505ae 0x1004022809b0442 0xc2c11f40218042 0x10140778186808b))) (q (q (w 0x1942c2857d082a 0x50a04dc1e907e6 0x26c01080bb8436 0x40e10b814281b3) (w 0x61c07780930a6d 0x15ac081821d032a 0xfe40728021066e 0x26c200809b01b2)) (q (w 0x11c12685268137 0xb2023c50b0af2 0x3bc003804701c2 0x8fc18581b70312) (w 0x3b2023c225029e 0x113206cc1230212 0x17c4070c5c30cee 0x11040998559055e)))))))) (q (q (q (q (q (q (q (w 0x155c12f8702820f 0x384335411b8baa 0x41c0a982af0a6e 0x67422d863b01b2) (w 0x194023821d032a 0x60c2b581e902ea 0x440488169049e 0x26c03280e50042)) (q (w 0xddc1048558808f 0x7340ba8203012e 0x4204bc0110942 0xec2e140e18942) (w 0x67406c866b09fe 0x46c112821d032a 0x5d42b580650afa 0x25c07081cd0a6e))) (q (q (w 0x394023816b07e6 0x1c0b6403b8136 0xec05d40078006 0xb9c33540478042) (w 0x8740ca85850a6e 0x11c070856b0206 0x39401d83f9066e 0x8601d84010042)) (q (w 0x36427a82fd09fd 0x15f402880ef01ea 0x65403285370426 0x34401b84a100da) (w 0x4404e81af05ae 0x19401085370426 0x21408480c28077 0x28411a818501da)))) (q (q (q (w 0x562023c0b90466 0x11c10e819d01b2 0xf24101800702d2 0x194124803b0942) (w 0x3b201dc0210022 0x17a04bc083010e 0x244200405f8076 0xec02f80e10792)) (q (w 0x86008849d0042 0x4200fc01f0aad 0xa7a008c0210302 0x8201dc1090242) (w 0x50a008c0110092 0x1b044204021835e 0x15ec3e9845b0b0a 0x15c0568025012e))) (q (q (w 0x4400d819d0942 0x42012c0210106 0x21c295405f815a 0x17c1fe80cd01c6) (w 0x12842bd80c10a36 0x5da012c065004a 0x17e0b28291022a 0x1ec4275883f0afd)) (q (w 0x44074856b0fa6 0x21c07485c4810f 0x25c22d82bf00be 0x6740c88057015a) (w 0x19410a80250036 0x9b4012c0210022 0x53c03a80f480af 0x17e00880250442))))) (q (q (q (q (w 0x27c09a800f0229 0x840ce805f01da 0x86012801100ae 0xf22012c0650176) (w 0x4202bc09100fe 0x21e012805f83a2 0x68c06e81150845 0x17a204bc20300ea)) (q (w 0x1160a78045045a 0x143204dc3cd0af5 0x125c2208431055e 0x11415c80eb0136) (w 0x3e400780970ad6 0x2440b4811f00ea 0x21c01280210022 0x20411680ec808b))) (q (q (w 0xc40228162810f 0x14ac003802c808b 0x87402181ad0942 0x3b40c2808704ce) (w 0x2e400882110102 0xc2c02382b8805b 0x5a408f8203000e 0xb41e4802d0022)) (q (w 0xc402280250042 0xb1c04080ec800f 0x14da010c0110422 0xb62bc850b0d56) (w 0x128c01680b50115 0x166c137821d032a 0x82c0828423029e 0xc2c08a840f01da)))) (q (q (q (w 0xfc005800f0006 0x8403a816901f2 0xe0088007004a 0x8840a781850fb9) (w 0xff40b6806501ea 0x4400180fb02be 0x7642e285f0800f 0x1c0e781d50302)) (q (w 0x3d410781750076 0xdc40b383fd00ca 0x44001815f01f6 0xa4c12a801c800f) (w 0x17c2010c0fb054e 0x108c137831f00ae 0x904161840f0352 0x8412a82c1003a))) (q (q (w 0x67c15381d902e6 0xc07d8371000e 0x53c15c40038022 0x2a424f81930616) (w 0x3e407a803f001e 0x44001801b00ea 0xafc22d8142800f 0x65c054828f0802)) (q (w 0x3f4001808301da 0x204a00dc011000e 0x1d400780f50152 0xc00d8221013e) (w 0x3f405d401b8022 0x6e00d8011000e 0x1f4c398402180be 0x5d4007803f01ba)))))) (q (q (q (q (q (w 0x8403a816901f2 0x44001849d0036 0x3f40bf87b0801f 0x1e003800f0022) (w 0x59c2f8849d059d 0x5d410081d906e2 0x7d400e801501ea 0x1c07d80030396)) (q (w 0x174c0b140038022 0x1ea2003c03107f6 0x16142b5857b06c2 0xf4125857c801f) (w 0x4a400185370aca 0xfec1424007800e 0xb92003c031000e 0x12ac01340118056))) (q (q (w 0x12ac0dd4015827a 0x114c028401b827e 0x3cc036801d8e9a 0x12d42be85370fb2) (w 0x1ec42c880290ad6 0xc02010c3fb0006 0x541f440258156 0x560bc8033048a)) (q (w 0x3da010c0210061 0x58408781ed027a 0x9e41385f10baa 0x42015c49f0ab1) (w 0x136400d84390596 0x76c09e84af052e 0x1f3c2d183e902c2 0x4612880f10aca)))) (q (q (q (w 0xac00881ab0ad5 0xc21283ff08e2 0x1564250800e8023 0x3e01080110356) (w 0x3c00dc4ed0b09 0x3e01080030022 0xc4007854d0005 0x4f411b8430801f)) (q (w 0x5840f281db0252 0x15643e783e90b46 0x161408c81f08023 0xffc0018011093e) (w 0x15ac43485910576 0xdc1ea40118052 0x1ec42c888690022 0x1612007c021001e))) (q (q (w 0x3c29b40118232 0x42c166808c801f 0xbec0a085128043 0x3c2bd856505f2) (w 0x59c25180210ad6 0xdc40074021801e 0x159401e80268053 0x5e41ff81bf0b0a)) (q (w 0x8424e80290006 0xf412e4021801e 0x15f42b2857b0ad6 0x9e0d580210006) (w 0x159417482af0d71 0xc2b5851f0afa 0x6ac01387b107f6 0x3c19e80310042))))) (q (q (q (q (w 0x3bc14e85de801f 0x3b42e386e700ba 0xbac0e281950166 0x144c16482310122) (w 0x32c2ac851b09fe 0x2e42bd80c70182 0x3c109853700da 0x860b187d70006)) (q (w 0x1f3c01e826904d9 0x146c04880030aca 0x3c01080bf04a2 0x72010c03102c6) (w 0x154c12f880b01e6 0x24403f401d80da 0x58c0078021000e 0x2fc02d8162804f))) (q (q (w 0x84c29b8005003a 0x840038003001e 0x1bc039401d804e 0x8600285130a3e) (w 0x82013c1670dc5 0x9c3d8816701aa 0x1c4a00ec01d001e 0xa32010c091025a)) (q (w 0x2e4373827302e2 0x9e16781f70b8a 0xff401386ef0945 0x7401082bb056a) (w 0x8600781f70b8a 0x24401082ef000d 0x8600e800f03ee 0x2e428082a10179)))) (q (q (q (w 0x9e00e800f0042 0xc84137828f0b5d 0xee415982bb07fa 0x14013849d041a) (w 0x86010801d001e 0x9c0488059000d 0x7400780050042 0x863d6800e800f)) (q (w 0x24400780050189 0x343e28600804f 0x4dc144840b01ce 0x1b9c140802707fa) (w 0x24412d82310166 0x3c05c80030042 0x1c00e849f02ce 0xc2003c0070942))) (q (q (w 0x7400383fb0ba6 0x3e020804e800f 0x168a003c00702c5 0x6e42a9401d8bca) (w 0xa010c5070a4e 0xf5c17d40278b46 0x11aa014c5510a0e 0x4a409e81a7046e)) (q (w 0x1c01e81610baa 0xae001817907fe 0xb628481e30a51 0xc01485a30056) (w 0xb3c00381c30ad6 0x168c014403188e2 0x155a014c2cf0ad6 0xce003852705b6))))))) (q (q (q (q (q (q (w 0xc01885790051 0xca014c0070386 0x130c2244027804e 0x2441dc821f08ea) (w 0xfdc05c83c90186 0x15e4013800705a2 0x70c2858029093a 0x168c0104027800e)) (q (w 0xb3c014c003004e 0xc14a88268063 0x1564016800302f2 0x4aa016c0270062) (w 0x14425c82bd0002 0x1e642e7813b095e 0x79c08881dd01e6 0x141c3ca85530042))) (q (q (w 0x600180070a4e 0x4014849d03dd 0x60168425004e 0x15e400f82ab0a1d) (w 0x84c29b850b093a 0x9c0168001000a 0x1c00440018006 0x1c13c40018002)) (q (w 0x144c0ca86228013 0x15941e985370096 0x1242ac80010006 0x1c0e140018002) (w 0x3b420d84ce803f 0x33c1fb82870262 0x1ec24d402187ee 0x199c28940278006)))) (q (q (q (w 0x4042ac85370006 0x6003800105c2 0x16aa014c0ff0b09 0x2bc2ba402d800e) (w 0x2018c0030ac2 0xa941794033893e 0xa3c3c28487095a 0xee003849f07ee)) (q (w 0x144c0f5806701fd 0x424f87b10b0a 0x40b38537000e 0x161436e8512807f) (w 0xfc019857b0afa 0x59c29b80010942 0x209440a40018002 0x87a019c5510a5e))) (q (q (w 0x1454000403f877a 0x97c0124043800e 0x1b4001854b0aa6 0x11600384d4804b) (w 0xfcc038840906b1 0xac2b24047866e 0x11c400185590b46 0x12609e81128057)) (q (w 0x1d242ea8161087a 0x1b401e82f904ee 0x213c2b281db02f2 0xc012803302f2) (w 0x10c29b856b08e2 0x9d2012c4a30056 0xd7c1ae83b104d6 0x1ec42d285db0a36))))) (q (q (q (q (w 0x1094003806b0122 0x15ac29b857b0726 0xaec2da82f7005a 0x1a3c0004025804a) (w 0xae2518007033e 0xa3c2064025804a 0x5e400385f701de 0x120c11e40338006)) (q (w 0xccc1478019090e 0x1654139859900ee 0xcc01b803909fe 0x8437780010006) (w 0x942ac800707ee 0x213c0ed80148043 0xc2bd829502f2 0x8421285590a6e))) (q (q (w 0x8600d8002802b 0xac29b80150ab2 0x96086856a802b 0x1564010849d0029) (w 0x9642ac40158a6e 0x53409882ad02ae 0x7640fe81f301da 0x5400380010012)) (q (w 0x200ac6e30013 0x66c08b402180de 0x4c4010827103a6 0x4003819f014a) (w 0xae24e80148043 0x13d401e843d08ad 0xa6c17b87b9090e 0xaec13981c9054a)))) (q (q (q (w 0xfc15980690702 0x2e400183b90122 0xf2400080150426 0x34a019c0070012) (w 0xd9407984150432 0x1c00185530aae 0x15f201fc00100f2 0x54019804f85a2)) (q (w 0x54440d4057800e 0x1660798213007a 0x1642b184150381 0xc01f805701e6) (w 0xf74015803305a2 0x2640108537002a 0x109400480070792 0x13e003804e80af))) (q (q (w 0x8c12982d30069 0x15c02780f30bf2 0xc01982d1007e 0x84c29b8099084a) (w 0x2e4010801507ba 0x400380090792 0x105c19140098056 0xa00ac091000e)) (q (w 0x8e400b4021815e 0x12200bc001000e 0x17540b0844b03b6 0xd7c01e82f90cd6) (w 0x12c0ca87a90aca 0x109c14b402382f2 0x17540b081db027a 0x552015c1790cd6)))))) (q (q (q (q (q (w 0x8ac2f881e1094e 0x180417b85d50452 0x160428d802b006e 0x12c0ca81790046) (w 0x1ec400183ff08e2 0x5e2bd80170ad6 0xf41bf80a3098d 0xe411d84fe8047)) (q (w 0x1c2c0802b006e 0xc1ff84710002 0x8c2b2804b032a 0x15ec001849b0006) (w 0x5600b80150ad6 0x3cc02180930ad5 0xc025857d032a 0x242ac87b1002a))) (q (q (w 0x217428e40158a6e 0x5400bc5590012 0x40038054802b 0xbfc02084f28047) (w 0x152c03685a507c2 0x8c2b583610dd6 0xce2a887b10aae 0x7942e1803d0055)) (q (w 0x6540bc85f10aaa 0xd600183ff0096 0x16942ea835f0289 0x5e401b860105ee) (w 0x7840ed81e50056 0x1b401a80270aaa 0xc1ff80230ad6 0xc00e804b032a)))) (q (q (q (w 0x54019851d0066 0x161200ec5370012 0x12c13f802385ce 0xc2ac849b00da) (w 0x1c19b856b0a6e 0x5400e800907f2 0xcd43e54015802e 0xc00a80178012)) (q (w 0x127400d40158dc6 0x156429b80150006 0x5624e80148037 0x1ec400380230051) (w 0x84c03680150a6e 0x14200ac01b0a6e 0x12c2be819501e6 0x14dc03680090006))) (q (q (w 0x1ec400a801b0426 0x14a004c003002e 0x81c13084cf0f8a 0x49400080df0116) (w 0xd2200ac009000e 0xc540ca82af05ca 0x2c40ec8207098a 0x59c09280010116)) (q (w 0xd1c3c280150f1e 0xc004800707ee 0x117418d85f2802f 0x98c044806308be) (w 0x24000800701ae 0x1e1400a87d3002e 0x127c03e8125068e 0x1c00483f7003e))))) (q (q (q (q (w 0x7624f80088037 0x4003831d09a1 0x16140da80208047 0x742b2857b0a6e) (w 0x8c00481670ad6 0x52c3c2804c8043 0x68415f828b08b6 0x6406f8003000e)) (q (w 0x9e004818b0002 0x1e140c6825b05b1 0x9c22d80ed026e 0xc16281a1057e) (w 0x6400480df000e 0x1eb401040278002 0x6e00d80270122 0x8c186809b0ad5))) (q (q (w 0x1a4200dc01b003a 0xcec00c85a1048e 0x37c003831d008a 0x1072010c0010012) (w 0x2c093808b0552 0xb62005c001001a 0x3b40c6800b01b6 0x2406f80190bae)) (q (w 0x178c2e8400b8002 0x65433585350a62 0xac4098821d03b2 0x15ac00080df045e) (w 0x1582006c00902ce 0x58401e87cd0b76 0xb1c133812902ea 0x1c2eb800b045a)))) (q (q (q (w 0x59c00080df0006 0x74010800d0012 0x59c08e400d8036 0x7419b856b0012) (w 0x34003801b07f2 0xc740238030801b 0x400380050a6e 0x59c00d801d0006)) (q (w 0x6c00680610012 0xd1c3c28014800b 0xfdc24f801f00fa 0xf2a006c009000e) (w 0x56a00ac005075a 0x2c0c581310876 0x9cc01780b700ba 0x8c403887e7040a))) (q (q (w 0x37c003808f002a 0x14006801d0002 0x7429b80250012 0x560048167001a) (w 0xf42bd82f908a9 0x542b282130006 0x29c27f400d801a 0x35c1d6857b0aca)) (q (w 0x1f4c0028001002e 0x1c00f807d001a 0x1a1a00ac009093e 0x59c00184ff052a) (w 0x343c780178012 0x142008003002a 0xcdc06483f8800b 0x1c18e802d003a))))))))) (q (q (q (q (w 0x56002800d8002 0x16141b084e10e35 0x7400a856b000a 0x217c2d6401b8af6) (w 0x16cc30d831b0026 0x1c38a80190082 0x14000800901be 0x11ec0ec82b08027)) (q (w 0x5fc20a83610016 0x2406f857d0b0a 0x742b587b10002 0x15ec00d8013002a) (w 0x640208704802b 0xbac0ce8137028e 0xc11882c904b6 0x400480df000e))) (q (q (w 0x1400980150f5a 0x1401d800e8027 0x223a007c0130012 0x56000800500e2) (w 0x15f414a87b50b09 0x3c00481670006 0x52c026401b803a 0x254005818b0516)) (q (w 0xcc40ce80190082 0x14003801b07e6 0x7400a800101be 0x6e009800f0012) (w 0x6cc21586bb0109 0x674163805d0662 0x104441800b0bae 0x5400d82310032)))) (q (q (w 0x140038003001e 0x74000800901be 0xbfc11340018026 0x4001857b09fe) (w 0x2401d80078b02 0x74008400b800a 0x15ac001800b02ba 0x240b38005001a)) (q (w 0x1002003c0070002 0x1c00280090076 0x13fc01c8016800b 0xc3400280010006) (w 0x484a10002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h62 h67 h79 h95 h120 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1430,Z2604,(R u1 Z12 1)⟩,⟨Z607,Z1778,(R u128 Z3114 128),Z607⟩,⟨Z952,Z2039,Z3918,Z952⟩,⟨Z1210,Z2262,(R (R Z4161 u62 62) u126 126),Z1210⟩⟩,⟨⟨(R u67 Z176 67),(R (R Z1497 u95 95) u125 125),(R (R Z2696 u114 114) u120 120),(R u67 Z176 67)⟩,⟨Z703,(R u98 Z1829 98),(R u128 (R u127 Z3300 127) 128),Z703⟩,⟨(R u82 Z1010 82),(R (R Z2114 u73 73) u97 97),Z4025,(R u82 Z1010 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2320,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z333 67),(R u63 Z1557 63),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u67 Z333 67)⟩,⟨(R u15 Z781 15),(R (R Z1903 u69 69) u97 97),Z3635,(R u15 Z781 15)⟩,⟨(R u18 Z1087 18),Z2170,Z4056,(R u18 Z1087 18)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2370,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u128 Z1650 128),(R (R Z2961 u123 123) u125 125),(R (R Z509 u66 66) u73 73)⟩,⟨Z821,Z1958,Z3854,Z821⟩,⟨(R (R Z1153 u55 55) u151 151),Z2229,Z4108,(R (R Z1153 u55 55) u151 151)⟩,⟨Z1399,(R (R Z2459 u64 64) u176 176),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1440,(R (R (R Z2620 u55 55) u59 59) u179 179),(R u67 (R u65 Z118 65) 67)⟩,⟨Z615,(R u67 Z1782 67),(R u63 Z3135 63),Z615⟩,⟨(R u67 Z962 67),Z2046,Z3928,(R u67 Z962 67)⟩,⟨Z1216,Z2268,Z1216,Z1216⟩⟩,⟨⟨(R u1 Z207 1),Z1512,Z2736,(R u1 Z207 1)⟩,⟨Z714,(R u98 Z1839 98),Z3469,Z714⟩,⟨Z1023,(R u34 Z2128 34),Z4038,Z1023⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z395,(R u63 (R u15 Z1569 15) 63),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z395⟩,⟨(R u15 Z785 15),(R u34 Z1916 34),Z3644,(R u15 Z785 15)⟩,⟨(R u82 Z1107 82),(R (R Z2196 u59 59) u171 171),(R (R Z4064 u62 62) u126 126),(R u82 Z1107 82)⟩,⟨Z1369,(R Z2380 u126 126),Z1369,Z1369⟩⟩,⟨⟨(R u15 Z519 15),(R u34 Z1720 34),Z2994,(R u15 Z519 15)⟩,⟨(R u82 Z907 82),(R (R Z1984 u55 55) u167 167),Z3895,(R u82 Z907 82)⟩,⟨Z1161,Z2241,Z4122,Z1161⟩,⟨Z1403,(R u128 Z2477 128),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1456,(R (R Z2646 u119 119) u123 123),(R u67 (R u65 Z128 65) 67)⟩,⟨Z654,(R u67 Z1792 67),(R u63 Z3139 63),Z654⟩,⟨(R u18 Z981 18),(R Z2063 u120 120),Z3938,(R u18 Z981 18)⟩,⟨(R Z1231 u120 120),Z2275,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z293,Z1529,(R (R Z2750 u119 119) u125 125),Z293⟩,⟨Z719,Z1866,Z3493,Z719⟩,⟨Z1058,(R u98 Z2151 98),Z4044,Z1058⟩,⟨(R u82 Z1325 82),Z2344,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z403,Z1606,Z2930,Z403⟩,⟨Z796,(R u98 Z1937 98),Z3745,Z796⟩,⟨(R u82 Z1114 82),(R (R Z2217 u111 111) u123 123),Z4070,(R u82 Z1114 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u15 Z2392 15) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z1739 98),Z3071,(R u67 Z547 67)⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),Z3902,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),Z2253,Z4131,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1421,(R Z2483 u111 111),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1481,Z2681,(R u67 Z172 67)⟩,⟨Z671,(R u34 Z1813 34),(R u63 Z3240 63),Z671⟩,⟨(R u82 Z1000 82),Z2093,Z3959,(R u82 Z1000 82)⟩,⟨Z1262,(R Z2297 u173 173),Z1262,Z1262⟩⟩,⟨⟨(R u15 Z308 15),Z1540,(R (R Z2778 u50 50) u62 62),(R u15 Z308 15)⟩,⟨Z777,Z1886,Z3521,Z777⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2160 98),Z4050,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),Z2359,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1630 u64 64) u160 160),Z2948,(R u1 Z421 1)⟩,⟨Z816,(R u98 Z1944 98),Z3813,Z816⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),(R (R Z4078 u62 62) u126 126),(R u82 Z1121 82)⟩,⟨Z1394,(R u63 (R u15 Z2401 15) 63),Z1394,Z1394⟩⟩,⟨⟨Z565,Z1752,(R (R (R Z3094 u59 59) u64 64) u188 188),Z565⟩,⟨Z948,(R u56 Z2019 56),Z3912,Z948⟩,⟨(R u56 Z1191 56),Z2257,Z4139,(R u56 Z1191 56)⟩,⟨Z1426,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1432,(R (R (R Z2615 u55 55) u59 59) u179 179),(R u67 (R u65 Z115 65) 67)⟩,⟨Z611,(R u67 Z1779 67),(R u128 Z3115 128),Z611⟩,⟨(R u67 Z953 67),Z2041,Z3923,(R u67 Z953 67)⟩,⟨Z1211,Z2265,(R (R Z4166 u62 62) u126 126),Z1211⟩⟩,⟨⟨Z184,(R (R Z1499 u95 95) u125 125),(R (R Z2699 u114 114) u120 120),Z184⟩,⟨Z704,(R u98 Z1836 98),(R u128 (R (R Z3316 u120 120) u126 126) 128),Z704⟩,⟨(R u82 Z1011 82),(R (R Z2115 u73 73) u97 97),(R (R Z4033 u62 62) u126 126),(R u82 Z1011 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z336,(R u63 Z1560 63),(R u56 Z2878 56),Z336⟩,⟨(R u15 Z782 15),(R (R Z1904 u69 69) u97 97),Z3637,(R u15 Z782 15)⟩,⟨(R u18 Z1089 18),(R (R Z2191 u59 59) u171 171),Z4059,(R u18 Z1089 18)⟩,⟨(R (R Z1364 u59 59) u155 155),(R Z2376 u126 126),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u128 Z1651 128),(R (R Z2964 u123 123) u125 125),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z827 u79 79),(R (R Z1979 u55 55) u167 167),Z3866,(R Z827 u79 79)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2230,Z4112,(R (R Z1154 u55 55) u151 151)⟩,⟨Z1400,(R (R Z2460 u64 64) u176 176),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1442,(R (R Z2641 u119 119) u123 123),(R u67 (R u65 Z125 65) 67)⟩,⟨Z616,Z1789,(R u63 Z3136 63),Z616⟩,⟨(R u67 Z963 67),Z2052,Z3929,(R u67 Z963 67)⟩,⟨Z1222,Z2269,Z1222,Z1222⟩⟩,⟨⟨(R u1 Z213 1),Z1514,Z2745,(R u1 Z213 1)⟩,⟨Z715,(R u98 Z1841 98),Z3488,Z715⟩,⟨(R Z1048 u17 17),(R u34 Z2131 34),Z4039,(R Z1048 u17 17)⟩,⟨(R u82 Z1319 82),Z2329,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z399,(R u63 Z1571 63),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z399⟩,⟨(R u15 Z786 15),(R u34 Z1917 34),Z3661,(R u15 Z786 15)⟩,⟨(R u82 Z1108 82),Z2198,Z4067,(R u82 Z1108 82)⟩,⟨Z1370,(R Z2381 u126 126),Z1370,Z1370⟩⟩,⟨⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2995,Z522⟩,⟨(R u82 Z910 82),Z1985,Z3896,(R u82 Z910 82)⟩,⟨Z1167,Z2242,(R (R Z4123 u62 62) u126 126),Z1167⟩,⟨Z1404,(R u128 Z2478 128),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1465,Z2647,(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u34 Z1800 34),(R u63 Z3140 63),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z985 18),Z2064,(R (R Z3939 u62 62) u126 126),(R u18 Z985 18)⟩,⟨(R Z1234 u120 120),Z2276,(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1532,(R Z2751 u125 125),(R (R Z296 u66 66) u69 69)⟩,⟨Z720,(R Z1877 u33 33),Z3496,Z720⟩,⟨Z1064,(R u98 Z2152 98),Z4045,Z1064⟩,⟨(R u82 Z1328 82),(R Z2354 u62 62),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z404,Z1623,Z2931,Z404⟩,⟨Z803,(R u98 Z1938 98),Z3765,Z803⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z4073,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3091,Z548⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),Z3903,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2254,(R (R Z4132 u62 62) u126 126),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1423,Z2488,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1490,Z2682,(R u67 Z173 67)⟩,⟨Z698,(R u98 Z1826 98),(R (R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64) u191 191),Z698⟩,⟨(R u82 Z1007 82),Z2096,(R (R Z3960 u62 62) u126 126),(R u82 Z1007 82)⟩,⟨Z1265,(R Z2299 u173 173),Z1265,Z1265⟩⟩,⟨⟨(R u15 Z309 15),(R Z1548 u126 126),Z2789,(R u15 Z309 15)⟩,⟨(R u15 Z778 15),Z1892,Z3559,(R u15 Z778 15)⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z4053,(R u18 Z1077 18)⟩,⟨(R u82 Z1334 82),Z2362,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1631 u64 64) u160 160),Z2958,(R u1 Z426 1)⟩,⟨Z817,(R u98 Z1948 98),Z3817,Z817⟩,⟨Z1126,Z2223,Z4103,Z1126⟩,⟨Z1395,(R u63 (R u15 Z2402 15) 63),Z1395,Z1395⟩⟩,⟨⟨(R Z588 u140 140),Z1763,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z588 u140 140)⟩,⟨(R u67 Z949 67),Z2020,Z3913,(R u67 Z949 67)⟩,⟨(R u56 Z1192 56),Z2258,(R (R Z4140 u62 62) u126 126),(R u56 Z1192 56)⟩,⟨Z1427,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1436,(R (R (R Z2616 u55 55) u59 59) u179 179),(R u67 (R u65 Z116 65) 67)⟩,⟨Z612,Z1780,(R u128 Z3116 128),Z612⟩,⟨(R u67 Z960 67),Z2042,Z3924,(R u67 Z960 67)⟩,⟨Z1213,Z2266,(R (R Z4167 u62 62) u126 126),Z1213⟩⟩,⟨⟨Z185,Z1500,Z2700,Z185⟩,⟨Z705,(R u98 Z1837 98),Z3324,Z705⟩,⟨(R u82 Z1012 82),(R (R Z2116 u73 73) u97 97),Z4034,(R u82 Z1012 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z345 67),(R u63 Z1562 63),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R u67 Z345 67)⟩,⟨(R u15 Z783 15),Z1905,Z3641,(R u15 Z783 15)⟩,⟨(R u18 Z1094 18),(R (R Z2193 u59 59) u171 171),Z4060,(R u18 Z1094 18)⟩,⟨(R (R Z1366 u59 59) u155 155),(R Z2378 u126 126),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨Z512,(R u128 Z1652 128),Z2965,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1982 u55 55) u167 167),Z3868,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2233,(R (R Z4113 u62 62) u126 126),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1401,(R u128 Z2473 128),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1447,(R (R Z2642 u119 119) u123 123),(R u67 (R u65 Z126 65) 67)⟩,⟨Z617,(R u67 Z1790 67),(R u63 Z3137 63),Z617⟩,⟨(R u18 Z971 18),Z2055,Z3931,(R u18 Z971 18)⟩,⟨Z1225,Z2270,Z1225,Z1225⟩⟩,⟨⟨Z287,Z1527,(R (R Z2747 u119 119) u125 125),Z287⟩,⟨Z716,Z1850,Z3489,Z716⟩,⟨Z1051,(R u98 Z2145 98),Z4040,Z1051⟩,⟨(R u82 Z1322 82),Z2333,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z400,(R u63 (R u15 Z1572 15) 63),Z2912,Z400⟩,⟨(R u15 Z787 15),(R u98 Z1932 98),Z3665,(R u15 Z787 15)⟩,⟨(R u82 Z1109 82),Z2200,Z4068,(R u82 Z1109 82)⟩,⟨Z1375,(R u63 Z2388 63),Z1375,Z1375⟩⟩,⟨⟨(R u15 Z531 15),(R u98 Z1735 98),Z3001,(R u15 Z531 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2005 u111 111) u119 119),Z3900,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2250,Z4124,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1407,(R u128 Z2480 128),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1478,(R u56 Z2652 56),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u34 Z1802 34),(R Z3149 u62 62),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z997 82),(R Z2089 u33 33),Z3946,(R u82 Z997 82)⟩,⟨Z1235,Z2282,Z1235,Z1235⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1534,(R (R Z2752 u119 119) u125 125),(R (R Z298 u66 66) u69 69)⟩,⟨Z721,Z1880,Z3500,Z721⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2154 98),Z4048,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2356,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z405,(R (R Z1628 u64 64) u160 160),Z2932,Z405⟩,⟨Z814,(R u98 Z1942 98),Z3794,Z814⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z4074,(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u15 Z2398 15) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z558 67),Z1746,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u67 Z558 67)⟩,⟨(R (R Z940 u3 3) u17 17),(R (R Z2010 u111 111) u119 119),Z3906,(R (R Z940 u3 3) u17 17)⟩,⟨Z1182,Z2255,Z4135,Z1182⟩,⟨Z1424,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z1495 u95 95) u125 125),(R (R Z2694 u114 114) u120 120),(R u67 Z174 67)⟩,⟨Z700,(R u98 Z1827 98),(R u128 (R u127 Z3296 127) 128),Z700⟩,⟨(R u82 Z1008 82),Z2102,Z4017,(R u82 Z1008 82)⟩,⟨Z1268,(R Z2300 u173 173),Z1268,Z1268⟩⟩,⟨⟨(R u15 Z320 15),(R Z1551 u126 126),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u15 Z320 15)⟩,⟨(R u15 Z779 15),(R (R Z1900 u69 69) u97 97),Z3632,(R u15 Z779 15)⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z4054,(R u18 Z1081 18)⟩,⟨Z1337,Z2364,Z1337,Z1337⟩⟩,⟨⟨Z497,(R u128 Z1645 128),(R (R Z2959 u123 123) u125 125),Z497⟩,⟨Z818,(R u98 Z1949 98),Z3823,Z818⟩,⟨Z1129,Z2224,Z4104,Z1129⟩,⟨Z1397,Z2435,Z1397,Z1397⟩⟩,⟨⟨Z605,(R (R Z1769 u3 3) u33 33),(R u128 Z3110 128),Z605⟩,⟨Z950,(R u56 Z2021 56),Z3916,Z950⟩,⟨(R u56 Z1200 56),Z2259,(R (R Z4157 u62 62) u126 126),(R u56 Z1200 56)⟩,⟨Z1428,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1437,(R (R (R Z2619 u55 55) u59 59) u179 179),(R u67 (R u65 Z117 65) 67)⟩,⟨Z613,(R u67 Z1781 67),(R Z3121 u123 123),Z613⟩,⟨Z961,Z2044,Z3925,Z961⟩,⟨Z1214,Z2267,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z206 1),Z1503,Z2709,(R u1 Z206 1)⟩,⟨Z707,(R u98 Z1838 98),Z3328,Z707⟩,⟨Z1021,(R u34 Z2122 34),Z4035,Z1021⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z392,(R u63 (R u15 Z1563 15) 63),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z392⟩,⟨(R u15 Z784 15),(R u34 Z1910 34),Z3642,(R u15 Z784 15)⟩,⟨(R u82 Z1103 82),(R (R Z2195 u59 59) u171 171),Z4063,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2379 u126 126),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z518 15),(R Z1653 u95 95),(R (R Z2990 u50 50) u62 62),(R u15 Z518 15)⟩,⟨(R u82 Z906 82),(R (R Z1983 u55 55) u167 167),Z3870,(R u82 Z906 82)⟩,⟨Z1156,Z2236,Z4115,Z1156⟩,⟨Z1402,(R u128 Z2475 128),Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1454,(R (R Z2645 u119 119) u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨Z618,(R u67 Z1791 67),(R u63 Z3138 63),Z618⟩,⟨(R u18 Z972 18),(R Z2058 u120 120),Z3934,(R u18 Z972 18)⟩,⟨(R Z1230 u120 120),Z2271,(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨Z288,Z1528,(R (R Z2748 u119 119) u125 125),Z288⟩,⟨Z718,Z1852,Z3491,Z718⟩,⟨Z1053,(R u98 Z2148 98),Z4041,Z1053⟩,⟨(R u82 Z1323 82),Z2342,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z401,(R u63 (R u15 Z1573 15) 63),Z2919,Z401⟩,⟨Z793,(R u98 Z1936 98),Z3703,Z793⟩,⟨(R u82 Z1113 82),Z2211,Z4069,(R u82 Z1113 82)⟩,⟨Z1381,(R u63 Z2390 63),Z1381,Z1381⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z1736 98),(R (R Z3017 u114 114) u126 126),(R u67 Z546 67)⟩,⟨Z917,(R Z2006 u111 111),Z3901,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2252,Z4128,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1413,(R u128 Z2481 128),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1479,(R Z2671 u50 50),(R u67 Z139 67)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 Z1811 34),(R u63 Z3239 63),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z998 82),Z2091,Z3952,(R u82 Z998 82)⟩,⟨(R Z1260 u17 17),Z2284,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z300,Z1538,Z2753,Z300⟩,⟨Z723,Z1881,Z3517,Z723⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2157 98),(R (R Z4049 u62 62) u126 126),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1331 82),Z2357,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1629 u64 64) u160 160),Z2946,(R u1 Z414 1)⟩,⟨Z815,(R u98 Z1943 98),Z3800,Z815⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z4077,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z1751,(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z561 u73 73) u79 79)⟩,⟨(R (R Z941 u3 3) u17 17),Z2011,Z3909,(R (R Z941 u3 3) u17 17)⟩,⟨Z1190,Z2256,Z4136,Z1190⟩,⟨Z1425,Z2525,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1496 u95 95) u125 125),(R (R Z2695 u114 114) u120 120),(R u67 Z175 67)⟩,⟨Z701,(R u98 Z1828 98),(R u128 (R u127 Z3297 127) 128),Z701⟩,⟨(R u82 Z1009 82),(R (R Z2112 u73 73) u97 97),Z4019,(R u82 Z1009 82)⟩,⟨Z1274,Z2309,Z1274,Z1274⟩⟩,⟨⟨(R u67 Z332 67),(R Z1552 u126 126),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u67 Z332 67)⟩,⟨(R u15 Z780 15),(R (R Z1901 u69 69) u97 97),Z3633,(R u15 Z780 15)⟩,⟨(R u18 Z1083 18),Z2166,Z4055,(R u18 Z1083 18)⟩,⟨Z1341,Z2368,Z1341,Z1341⟩⟩,⟨⟨Z498,(R u128 Z1647 128),(R (R Z2960 u123 123) u125 125),Z498⟩,⟨Z820,Z1955,Z3847,Z820⟩,⟨(R (R Z1151 u55 55) u151 151),Z2228,Z4105,(R (R Z1151 u55 55) u151 151)⟩,⟨Z1398,(R (R Z2458 u64 64) u176 176),Z1398,Z1398⟩⟩,⟨⟨Z606,(R (R Z1770 u3 3) u33 33),Z3113,Z606⟩,⟨(R u67 Z951 67),(R u56 Z2031 56),(R (R Z3917 u62 62) u126 126),(R u67 Z951 67)⟩,⟨(R u56 Z1202 56),Z2261,Z4160,(R u56 Z1202 56)⟩,⟨Z1429,Z2594,Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
