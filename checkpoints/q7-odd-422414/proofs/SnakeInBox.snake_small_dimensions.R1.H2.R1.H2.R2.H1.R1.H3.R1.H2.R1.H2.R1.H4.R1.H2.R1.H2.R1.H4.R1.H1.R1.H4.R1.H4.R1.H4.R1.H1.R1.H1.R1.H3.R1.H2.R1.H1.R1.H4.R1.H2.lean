import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 548871) (lf 8633913990596238000266) (lf 1761367) (lf 3473755)) (node (lf 122887) (lf 8929061900174174208146) (lf 999920078052524192) (lf 128653061865496)) (node (lf 119307280507029) (lf 12953493661) (lf 8855504637150434525356) (lf 133053121708086)) (node (lf 12953329809) (lf 129206375243915) (lf 1958111) (lf 133057014022256))) (node (node (lf 4765048839) (lf 97318524510375) (lf 119311441764505) (lf 3342701)) (node (lf 6493974569610265067656) (lf 3825655859) (lf 2007269) (lf 128653330300956)) (node (lf 102814874558611) (lf 12953526449) (lf 132507192074449) (lf 117660629778496)) (node (lf 1876137) (lf 14832771277) (lf 3375389) (lf 1876137))) (node (node (lf 110511187370119) (lf 106114751783085) (lf 1810525) (lf 3473789)) (node (lf 14161207443) (lf 35737953542169) (lf 13282196222757233557544) (lf 15704809578)) (node (lf 121506572230805) (lf 1679561) (lf 133605831098546) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 14027432081) (lf 3457327) (lf 6715398561535624495238))) (node (node (lf 13624369291) (lf 8855301943827497320616) (lf 14832738461) (lf 131951059927056)) (node (lf 5838659591) (lf 172627285393450) (lf 1071986469458493610) (lf 15369355310)) (node (lf 4362346525) (lf 14564270279) (lf 942135) (lf 128657491050586)) (node (lf 32438747504683) (lf 120410953375891) (lf 3506497) (lf 32438747504683)))) (node (node (node (lf 1335431) (lf 1417387) (lf 119311441748167) (lf 3514795)) (node (lf 79174434898054) (lf 7852204085) (lf 120960776274080) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 16980123805) (lf 1974511) (lf 12482797626)) (node (lf 811043) (lf 1053954476615417994) (lf 3293443) (lf 138554706460786))) (node (node (lf 13355786375) (lf 1071953480082866318) (lf 14564368537) (lf 3457393)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 16040878279) (lf 138548935098396)) (node (lf 120409073885339) (lf 581699) (lf 1085498367919587536) (lf 131954281152576)) (node (lf 1026919682631073954) (lf 15906480269) (lf 3473695) (lf 1026919682631073954))) (node (node (lf 110512261243017) (lf 97318524493969) (lf 14832853205) (lf 85771570872336)) (node (lf 86321931657363) (lf 66524816023577) (lf 132506789159081) (lf 16241680498)) (node (lf 121506572181645) (lf 1876173) (lf 68727597867093) (lf 1597560)) (node (lf 11879653543) (lf 132505178546321) (lf 3309875) (lf 11879653543))) (node (node (lf 86321394720907) (lf 8855301943827363070096) (lf 1827031) (lf 85772107743256)) (node (lf 100615582834823) (lf 12550824107) (lf 62129722712109) (lf 11677925422)) (node (lf 18143888220177) (lf 15638077641) (lf 8121131065) (lf 138553095848026)) (node (lf 58827831861259) (lf 8929206032956583854226) (lf 3195205) (lf 58827831861259)))) (node (node (node (lf 1597579) (lf 15906250925) (lf 118211661586583) (lf 3211625)) (node (lf 1187857) (lf 16443154611) (lf 8929278099347788546210) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 1135012671697354924) (lf 1958063) (lf 15369453626)) (node (lf 1859747) (lf 7315497035) (lf 3514795) (lf 1859747))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1558296054712647754) (lf 3277175)) (node (lf 1812127763) (lf 101167352135830) (lf 130857454813382) (lf 12215148598)) (node (lf 981870491076804746) (lf 1630403) (lf 1085497268139327664) (lf 14362001475)) (node (lf 11745435815) (lf 183623811121166) (lf 3195173) (lf 11745435815))) (node (node (lf 2885902347) (lf 132503030849681) (lf 139103053766869) (lf 102264245534736)) (node (lf 954862087250813074) (lf 106115288719529) (lf 1630362445917470794) (lf 100067235512366)) (node (lf 1288047087359016974) (lf 12027664485213765386246) (lf 139104664576181) (lf 14362124374)) (node (lf 12416589993) (lf 50033618231379) (lf 3473723) (lf 12416589993))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 14967087265) (lf 100065759117336)) (node (lf 118209782145159) (lf 12953542829) (lf 139104396091627) (lf 12214362166)) (node (lf 88521223381137) (lf 15638012041) (lf 1711436585663037532) (lf 16242221170)) (node (lf 129205167038635) (lf 14832804051) (lf 3359055) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 1433647) (lf 999917878962077846) (lf 3506539)) (node (lf 114908697059465) (lf 1482901) (lf 958565) (lf 117658213859356)) (node (lf 6107144219) (lf 175926222979120) (lf 1657386792527921232) (lf 12483231802)) (node (lf 1417379) (lf 14027432139) (lf 3457297) (lf 1417379))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 999920078253867210) (lf 3219847)) (node (lf 12013707411) (lf 1515577) (lf 130857051930790) (lf 1597603)) (node (lf 10478164982626875818004) (lf 11953940565911115726914) (lf 133605898215603) (lf 1876163)) (node (lf 100617059360903) (lf 7583965257) (lf 3162407) (lf 100617059360903))) (node (node (lf 10403045515) (lf 106114751733905) (lf 139103053766813) (lf 117657408552976)) (node (lf 1677910023) (lf 106115288604825) (lf 130307900334283) (lf 13087653934)) (node (lf 157231907782670) (lf 963880284776317062) (lf 991347) (lf 133055269191766)) (node (lf 15637881001) (lf 133605092925651) (lf 3375425) (lf 15637881001))) (node (node (lf 3154255887) (lf 133603213631667) (lf 14832836769) (lf 13087473688)) (node (lf 1253401) (lf 16980074677) (lf 139104127639725) (lf 12214640694)) (node (lf 10805813393) (lf 7181393995) (lf 139104664527069) (lf 131957099724906)) (node (lf 129204361715851) (lf 16443449557) (lf 3539279) (lf 129204361715851))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288703019) (lf 5839151175) (lf 3490139)) (node (lf 385039) (lf 1482805) (lf 122060556402848) (lf 131951596797976)) (node (lf 119307280507017) (lf 16980123829) (lf 9298226494919463764140) (lf 12214796342)) (node (lf 864779649611399312) (lf 129207314768011) (lf 1949918) (lf 16107110512))) (node (node (lf 9597689991) (lf 97318524477583) (lf 14564384969) (lf 3285391)) (node (lf 7674566190327676371080) (lf 3825655847) (lf 16040927459) (lf 131951865233436)) (node (lf 120407060603027) (lf 12953526433) (lf 132507057856721) (lf 119859653066816)) (node (lf 1482925) (lf 15906513101) (lf 3359007) (lf 1482925))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 51133398294557) (lf 3539325)) (node (lf 12013756563) (lf 66524816023605) (lf 16175145161) (lf 16107044899)) (node (lf 10537361549) (lf 1745097) (lf 2007157) (lf 16241279043)) (node (lf 1384489) (lf 132505178579089) (lf 3506479) (lf 1384489))) (node (node (lf 13624500363) (lf 8855234388183685070992) (lf 16980353181) (lf 133050571571216)) (node (lf 5838921751) (lf 172627285393434) (lf 1071985919098699946) (lf 128654538260526)) (node (lf 2214797329) (lf 15638012103) (lf 712759) (lf 131956025983066)) (node (lf 58827831877675) (lf 133605092909203) (lf 3522881) (lf 58827831877675)))) (node (node (node (lf 1597575) (lf 15906218155) (lf 119311441748119) (lf 3309923)) (node (lf 95667176464522) (lf 12416622771) (lf 1859683) (lf 10469269532)) (node (lf 7969714099905612644488) (lf 16980025501) (lf 16175194287) (lf 13087752250)) (node (lf 1368227) (lf 1053962173196812426) (lf 3326211) (lf 16912449656))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 14564270233) (lf 3482023)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 16040878247) (lf 11677319203)) (node (lf 120409073868947) (lf 614467) (lf 1085498367919587504) (lf 133053792796736)) (node (lf 1368103) (lf 8707854109071898132620) (lf 3490079) (lf 1368103))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 14832853197) (lf 10939924496)) (node (lf 99516071190675) (lf 94300641405253634983526424) (lf 1080992018976014504) (lf 983075)) (node (lf 14832345237) (lf 1876181) (lf 68727597867061) (lf 16912449603)) (node (lf 12416524455) (lf 16174948497) (lf 3211577) (lf 12416524455))) (node (node (lf 112710479093899) (lf 1466419) (lf 14967070935) (lf 10200834072)) (node (lf 118207768879239) (lf 12550824091) (lf 68726792478765) (lf 138550143057966)) (node (lf 35736342732825) (lf 14027399305) (lf 8121032761) (lf 15705350250)) (node (lf 102816082665643) (lf 6241820755) (lf 3293509) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 1417357) (lf 999917878962176198) (lf 3359083)) (node (lf 44533509398537) (lf 1515701) (lf 827491) (lf 102265050841116)) (node (lf 1269787) (lf 1135009372759752860) (lf 1974385) (lf 128655343566906)) (node (lf 434217) (lf 7315529805) (lf 3547567) (lf 434217))) (node (node (lf 13355901063) (lf 35737416622121) (lf 1558296054712647706) (lf 3424633)) (node (lf 5570224147) (lf 828762948696850582) (lf 130857454813350) (lf 12483584058)) (node (lf 1286173) (lf 1663171) (lf 1990771) (lf 14362894422)) (node (lf 100616656707719) (lf 183623408467982) (lf 3260709) (lf 100616656707719))) (node (node (lf 9597722763) (lf 106114751766673) (lf 121510733455517) (lf 105562780467216)) (node (lf 954862087519248530) (lf 106115288719513) (lf 1630362445917470762) (lf 102266258800686)) (node (lf 157232310468630) (lf 14430052551) (lf 134706483601589) (lf 15369683030)) (node (lf 11879653513) (lf 63228026216531) (lf 3506491) (lf 11879653513))) (node (node (lf 1171471) (lf 133602945179827) (lf 14967054545) (lf 102264782405656)) (node (lf 819738705199775878) (lf 12953542813) (lf 132507057873101) (lf 13087719478)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 208915598835820) (lf 983141)) (node (lf 129204227498123) (lf 16443416787) (lf 3408207) (lf 129204227498123)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 999917328870719638) (lf 3539307)) (node (lf 114910844559503) (lf 2007221) (lf 1876195) (lf 119857237147676)) (node (lf 32437539397651) (lf 175926222979104) (lf 1657386792527921200) (lf 138550948364346)) (node (lf 1482915) (lf 14832738507) (lf 3522833) (lf 1482915))) (node (node (lf 92918464454791) (lf 35737416605713) (lf 999920078253867162) (lf 3375485)) (node (lf 14161191059) (lf 35737953558553) (lf 1908841) (lf 14362001443)) (node (lf 10805813403) (lf 1646787) (lf 134156727894226) (lf 15704342595)) (node (lf 12282355879) (lf 5436416017) (lf 3309863) (lf 12282355879))) (node (node (lf 11476787339) (lf 132504104607913) (lf 16980353237) (lf 119856431841296)) (node (lf 3691192343) (lf 864792845495992488) (lf 130307900137643) (lf 117659421818926)) (node (lf 1318945) (lf 1646665) (lf 991319) (lf 14362280022)) (node (lf 15637749897) (lf 118211795902611) (lf 3408193) (lf 15637749897))) (node (node (lf 3154239499) (lf 133602945163411) (lf 14832771233) (lf 117657945423896)) (node (lf 84628054252200188107210772) (lf 12550774941) (lf 139104396091597) (lf 15369420854)) (node (lf 12953329821) (lf 6107521035) (lf 16980549869) (lf 133056611369066)) (node (lf 129205167022219) (lf 16443482325) (lf 3342675) (lf 129205167022219))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 5839151127) (lf 3539291)) (node (lf 96216999387275) (lf 3825639475) (lf 122060556337312) (lf 133051108442136)) (node (lf 119307280490633) (lf 12953428125) (lf 9298240007367613317292) (lf 138550679928886)) (node (lf 319523) (lf 1053962173263995074) (lf 3162371) (lf 138554572243056))) (node (node (lf 10134560903) (lf 792729753094504590) (lf 14564384921) (lf 3375473)) (node (lf 7674638247921714299016) (lf 3825655831) (lf 15638225095) (lf 133051376877596)) (node (lf 102814874558603) (lf 106115221553312) (lf 132507057856689) (lf 15369502784)) (node (lf 1876141) (lf 14027432077) (lf 3408159) (lf 1876141))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 51133398229021) (lf 3383707)) (node (lf 14161240211) (lf 35737953443865) (lf 16175145129) (lf 16107462768)) (node (lf 121506572230797) (lf 1876169) (lf 68727597867123) (lf 16241942642)) (node (lf 7046766631) (lf 16174948553) (lf 3522863) (lf 7046766631))) (node (node (lf 7453250302387237781643) (lf 8855301943827497320592) (lf 9298154428528259072156) (lf 9664659472)) (node (lf 100615582834835) (lf 172627285327898) (lf 1941613) (lf 131953073193006)) (node (lf 4362346521) (lf 13490512009) (lf 1684412238985347126) (lf 133055537627226)) (node (lf 58827831894059) (lf 133605361344659) (lf 3547567) (lf 58827831894059)))) (node (node (node (lf 1204363) (lf 1450157) (lf 119311441649815) (lf 3342691)) (node (lf 95667176464518) (lf 1482931) (lf 13060808269526108487714) (lf 10940022812)) (node (lf 7969822190145161576596) (lf 16979959965) (lf 1958123) (lf 117660227125306)) (node (lf 1400995) (lf 1679437) (lf 3350935) (lf 1400995))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 977398781112287384) (lf 3539313)) (node (lf 1204243) (lf 100617327796375) (lf 15235342503) (lf 11678277678)) (node (lf 120409073868939) (lf 680003) (lf 1085498367919390896) (lf 12885884992)) (node (lf 10846928731713944436742) (lf 183623811153990) (lf 3522847) (lf 10846928731713944436742))) (node (node (lf 900812294652502150) (lf 106114751783057) (lf 16980353243) (lf 95667175669776)) (node (lf 99516339658901) (lf 106115288719541) (lf 1925227) (lf 1335416)) (node (lf 14832345229) (lf 1026937276964864194) (lf 112434528969722038816768052) (lf 16913031292)) (node (lf 11342766217) (lf 1080978823225868432) (lf 3359035) (lf 11342766217))) (node (node (lf 95118293082253) (lf 92487031301390908245950482) (lf 14967087321) (lf 10939990040)) (node (lf 118209782161559) (lf 102816283967642) (lf 110016824868412175078228012) (lf 102266795671606)) (node (lf 35736342732817) (lf 15638143177) (lf 13872496542763149099064) (lf 16107044965)) (node (lf 96218878664843) (lf 7852433429) (lf 3342661) (lf 96218878664843)))) (node (node (node (lf 1597587) (lf 1941677) (lf 8191327264458147414166) (lf 3391851)) (node (lf 82209907429036952849072140) (lf 12416622741) (lf 860261) (lf 105563585773596)) (node (lf 1946378251) (lf 1135012671294636188) (lf 62129722695761) (lf 131953878499386)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 3383707) (lf 10773348927599370633250))) (node (node (lf 13356032135) (lf 35737416622097) (lf 1558296054712582170) (lf 3449251)) (node (lf 3422773267) (lf 101167352037526) (lf 127558517047462) (lf 12886237248)) (node (lf 51129237069837) (lf 1728707) (lf 134706483716275) (lf 14630469699)) (node (lf 12282306727) (lf 1712209) (lf 3309861) (lf 12282306727))) (node (node (lf 10403029131) (lf 132504104607917) (lf 139103053766861) (lf 9664225296)) (node (lf 1237015) (lf 101717107875993) (lf 1630362445917274154) (lf 105564793733166)) (node (lf 157232310468622) (lf 118210990497927) (lf 1103514964915290292) (lf 128657222615126)) (node (lf 15637815465) (lf 50033618214931) (lf 3522875) (lf 15637815465))) (node (node (lf 3154255887) (lf 133603213615283) (lf 14966988961) (lf 105563317338136)) (node (lf 963853893275631750) (lf 16980123835) (lf 132507057873069) (lf 117659958689846)) (node (lf 10805813401) (lf 1663051) (lf 208915598835804) (lf 1876088)) (node (lf 102816082649227) (lf 14295916693) (lf 3457359) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 1360113478899417102) (lf 1777753) (lf 3178861)) (node (lf 114908697043081) (lf 16443154581) (lf 1908965) (lf 10469810204)) (node (lf 50031738724379) (lf 175926222913568) (lf 1657386792527724592) (lf 12885450816)) (node (lf 1417385) (lf 15906480331) (lf 3375385) (lf 1417385))) (node (node (lf 110510650499207) (lf 35737416572945) (lf 999920078253801626) (lf 3391869)) (node (lf 10403111059) (lf 66524816023607) (lf 66528037642313) (lf 14362632278)) (node (lf 86322065875085) (lf 1679555) (lf 134156727894194) (lf 15705071722)) (node (lf 11745419399) (lf 7583965201) (lf 3359023) (lf 11745419399))) (node (node (lf 13624270987) (lf 132503030800529) (lf 14832803997) (lf 15369109520)) (node (lf 5838675991) (lf 864792845361676440) (lf 1071986469458690250) (lf 119858445107246)) (node (lf 2214830105) (lf 5436416071) (lf 991287) (lf 138552827412566)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 3440961) (lf 8560118009301034123400))) (node (node (lf 122891) (lf 133603213598867) (lf 14564335777) (lf 119856968712216)) (node (lf 84628054252200188107210760) (lf 16980074669) (lf 139104396091565) (lf 128655075131446)) (node (lf 10805780625) (lf 129207314784459) (lf 16980549853) (lf 15704457322)) (node (lf 6862972516324592599178) (lf 14832803989) (lf 3359067) (lf 6862972516324592599178))))) (node (node (node (node (lf 1204359) (lf 11879686315) (lf 5839052823) (lf 3318163)) (node (lf 96216999387271) (lf 3825639445) (lf 122060287901856) (lf 10201530392)) (node (lf 119309428007049) (lf 16980123821) (lf 16175194347) (lf 105565599039546)) (node (lf 417827) (lf 981896882577490058) (lf 3187075) (lf 16241328242))) (node (node (lf 11208302727) (lf 1071953480082866342) (lf 119311441666201) (lf 3408241)) (node (lf 7674638256168252850316) (lf 3691307031) (lf 15637995687) (lf 10469965852)) (node (lf 120407060603019) (lf 1597507) (lf 132507057660081) (lf 128655746220096)) (node (lf 1876149) (lf 15906611405) (lf 3440927) (lf 1876149))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 68725718605853) (lf 83572547584016)) (node (lf 14161436819) (lf 66524816023593) (lf 15638012073) (lf 16241279011)) (node (lf 14832378013) (lf 1745101) (lf 68727329415253) (lf 983107)) (node (lf 3825606697) (lf 14027399313) (lf 3162419) (lf 3825606697))) (node (node (lf 9887797121270329483274) (lf 8855301943827497287824) (lf 1827035) (lf 138548129792016)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 68727060930667) (lf 133052584837166)) (node (lf 4362346513) (lf 14564335817) (lf 8121131113) (lf 14630715482)) (node (lf 58827026554891) (lf 8043744303020015894674) (lf 3178821) (lf 58827026554891)))) (node (node (node (lf 1335435) (lf 11879686285) (lf 122609976631495) (lf 3178857)) (node (lf 95667109314694) (lf 12148170901) (lf 16309379299) (lf 95667980976156)) (node (lf 7969822190145161576584) (lf 864793395117523100) (lf 16040943791) (lf 119859250413626)) (node (lf 1466531) (lf 6241755211) (lf 3482023) (lf 1466531))) (node (node (lf 13355835527) (lf 1450033) (lf 1794139) (lf 3342709)) (node (lf 5570207763) (lf 101167352135846) (lf 16040648871) (lf 12214255651)) (node (lf 837755303000948874) (lf 811075) (lf 1085498367650955440) (lf 138551351017536)) (node (lf 100617059377319) (lf 183623811153934) (lf 3178789) (lf 100617059377319))) (node (node (lf 1812062219) (lf 132504104607919) (lf 14832853149) (lf 100065222246416)) (node (lf 117108525703317) (lf 101717107974297) (lf 59930564976683) (lf 16912769148)) (node (lf 8117288054694580748428) (lf 1630279) (lf 139104664576213) (lf 119861129461846)) (node (lf 15637749927) (lf 1728595) (lf 3391803) (lf 15637749927))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 14967087313) (lf 95667712540696)) (node (lf 118209782145171) (lf 12953542837) (lf 110016824881924623227781164) (lf 105565330604086)) (node (lf 35736342700049) (lf 14564270217) (lf 2072701) (lf 16108003440)) (node (lf 129204361732267) (lf 14564368595) (lf 3342663) (lf 129204361732267)))) (node (node (node (lf 873787397950750854) (lf 15906218125) (lf 999917878962176150) (lf 3457387)) (node (lf 82209907429036952849072136) (lf 16443187381) (lf 893029) (lf 13087506460)) (node (lf 3959660571) (lf 1581121) (lf 62129722499121) (lf 133053390143546)) (node (lf 1384611) (lf 6241755149) (lf 3178765) (lf 1384611))) (node (node (lf 1122313) (lf 62126769446959) (lf 1558295504352788506) (lf 3187075)) (node (lf 10134659219) (lf 100617260679318) (lf 130857454583974) (lf 1335363)) (node (lf 10477894764999764770828) (lf 1859779) (lf 134706483585203) (lf 14631329882)) (node (lf 11342766215) (lf 7583965261) (lf 3326245) (lf 11342766215))) (node (node (lf 11476770955) (lf 132503030833297) (lf 121510733389981) (lf 13087408144)) (node (lf 1677910035) (lf 106115288703129) (lf 1630361895557480490) (lf 11677491246)) (node (lf 157232310435854) (lf 14430036103) (lf 1135041811574325428) (lf 131955757547606)) (node (lf 12416524425) (lf 102158438002440724053245970) (lf 3350935) (lf 12416524425))) (node (node (lf 139279) (lf 133602810945683) (lf 14832836817) (lf 10201096216)) (node (lf 963870385950048390) (lf 12550840477) (lf 139104127639757) (lf 119858981978166)) (node (lf 106113677893777) (lf 6107537483) (lf 208915598770268) (lf 16913309820)) (node (lf 129205167055019) (lf 14832836821) (lf 3490127) (lf 129205167055019)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 14564384981) (lf 3309933)) (node (lf 114910844559497) (lf 1499191) (lf 1941733) (lf 15369207836)) (node (lf 6107389979) (lf 1441187618644951072) (lf 1657386792259289136) (lf 13087801408)) (node (lf 1482921) (lf 13758980237) (lf 3424537) (lf 1482921))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 999919527894007962) (lf 3416479)) (node (lf 12013723795) (lf 66524279136281) (lf 66528037642281) (lf 14631067738)) (node (lf 10537361557) (lf 1745091) (lf 134156727763122) (lf 16107044931)) (node (lf 12282290311) (lf 16174948557) (lf 3408175) (lf 12282290311))) (node (node (lf 11476885643) (lf 132504104607889) (lf 16980353229) (lf 128652524994576)) (node (lf 5838659603) (lf 1531963) (lf 1071986469458690218) (lf 11677769774)) (node (lf 2214830097) (lf 14027399367) (lf 942167) (lf 15369715802)) (node (lf 1400875) (lf 133605361377491) (lf 3473729) (lf 1400875))) (node (node (lf 3154239495) (lf 6863008549520194945170) (lf 122060556402896) (lf 15369175064)) (node (lf 101715094462613) (lf 16980074653) (lf 9298240007368016167084) (lf 131953610063926)) (node (lf 12953329817) (lf 120410282221707) (lf 139104597410012) (lf 138554169589866)) (node (lf 8633859947400709554314) (lf 16443416725) (lf 3391835) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13b23c6c3df0825 0x8fc36a44ed892e 0x8dc329478f8472 0xd323c8c78f0c9a) (w 0x19142d1479386ce 0x17623cac5d90b47 0x1e5418e47978c8a 0x1e6e08f81528f33)) (q (w 0x17822f1c5930bc5 0x1e762d5831f0b22 0x1774319c6350c65 0x1e8624784b08f3f) (w 0x16f23d1c4270699 0x19142e647a58c8a 0xadc0e582b08b9b 0x16f63cb85bc8f4f))) (q (q (w 0x132a3d4c2b90561 0xf7c21c47ab839e 0x1ebe1cc87928f5b 0x16b23d8c6450c49) (w 0x47c0aa85ad8b26 0x1ed60fb822c8f67 0xc7a3dbc7a50c49 0x18ac2d447b9846e)) (q (w 0x35415847bb8b82 0xccc19b84dc8f7b 0x1f0607584188f7f 0x1b6a3e1c11f02a9) (w 0x1c0a3e2c6e90ab6 0x1bd23e3c55b0ac6 0x1f263e3875b0aba 0x8723e5c1b50dfd)))) (q (q (q (w 0x9f400b47cd83ca 0x18dc2e347cf831e 0x16be0ca826d0b5e 0x15ca2e3c2970aad) (w 0xd9c20c47d18a96 0x1eec0aa47d386be 0x1f5e145827e8fab 0x14a23ecc5cd0bb1)) (q (w 0xfbc3d747db89e2 0x10f421d8483090a 0x6ec25947dd88ce 0xc743ca81568fbf) (w 0x1ccc35e80168fc3 0x1f9616a81088fc7 0xc922fac62b0be9 0xf14243425b84b6))) (q (q (w 0x17de30485f68fcf 0x18fc2ed47e98b86 0x19142fe47eb8c7a 0x1fbe2c885d28fdb) (w 0x16943f8c63f0b9d 0x1fbe3f786028fe7 0x1afe39b86bf002d 0x5a39bc7ed0c75)) (q (w 0x5a35ac71f0d6a 0xc4a359c70b0d66 0x17b23fac325041a 0x1fde2db83390b1a) (w 0x1fe622f845b0699 0x89a3d1c4210f45 0x163c2e047fb8376 0x1ff62ef821f0b83))))) (q (q (q (q (w 0x1ffe0d281a7061d 0x20060088015025d 0x200e19983350871 0x201624f84a10afd) (w 0x113424284390f5e 0x156c3c5480788ce 0x158c37748098eba 0x1ac400b480b8e42)) (q (w 0x164c2e246b18de6 0x20360dd82b68b8b 0x18f222ac4550699 0x16442d5463d8c7e) (w 0x172c31c85b08b23 0x9040d445ab832a 0x1d4c35e81a88b63 0x1ddc36781a88b97))) (q (q (w 0x1c342ad87188d7b 0x203e21287c88d9f 0x16360ca858d0b6d 0x14f22d8c2470b61) (w 0xf8420b45b78942 0x62c0c782b69023 0x20560fb82269027 0x205e19883350835)) (q (w 0x2066377855d0e59 0x206e390855f0e55 0xc7240ec48f09bd 0x6ec115481f8ffa) (w 0x208e32285f09043 0x10ca412c63f0bfd 0x17d42d443d387a6 0x12da414c3b1104f)))) (q (q (q (w 0xaba415c1b1098a 0x34a416c18b031e 0xff614c83fd0296 0xff2417c28d055d) (w 0x20bc2d84831816e 0x1d4a2d8c82d0376 0x12da416c7750ab6 0x8b2417c1bb0a22)) (q (w 0xcdc25c48338376 0x1e740ab48358662 0x1dcc2d582ca906f 0x1ab436c80168597) (w 0x205c40980168b57 0xa3e14780d29027 0x20e624d84a10a75 0x20ee10f87bb02ad))) (q (q (w 0x10841edc3db082d 0xd9c1b6852e907b 0x21062c78628907f 0x210e104821509c1) (w 0xb92322c6450c25 0x8d418f484583ca 0x21263fe831e908f 0x212e02b805b0141)) (q (w 0x184e18d87970c25 0x140a426c2930625 0x1f641714503893e 0x18dc2c2484f8636) (w 0x214e117852c90a3 0xc7242ac36f0095 0xa2dec21d0b7a 0x189a2c2c5870b0a)))))) (q (q (q (q (q (w 0x81c10045878c7a 0x215e31f85be8c4f 0xaf434345cf8b9e 0x1f6417248598576) (w 0x1c640f286e88fb3 0x1b4415e86d490b7 0x164e2c985d4857b 0x137a2eac5cd0c75)) (q (w 0x174271485d89ca 0x13c426f485f80b6 0x17c63d885f090c3 0x163e314858f0bbd) (w 0x1152314c51d063e 0x1ec621c845588a2 0x185a431c12b0875 0x219e2e888658c56))) (q (q (w 0x8a2434c29b0afd 0x1352435c209041a 0x219c172486d83ca 0x1852437c4d510cf) (w 0x1edc10e48718c7e 0x185642b86148f6f 0x215e1998335087d 0x1982439c36f0155)) (q (w 0x86411b86e5046a 0x21de273857690eb 0x10fa15fc2bf0e59 0x139c28e487987be) (w 0x21f6225834c90f7 0xd3243fc3f70699 0xc3a440c41f0846 0x13944294883841a)))) (q (q (q (w 0x22160ce82dc90a7 0x992443c44910f9 0x5a132c267033a 0xc92133c6790cda) (w 0x18ec2bb466d8526 0x21442f345958b2a 0x155a2f3c3390006 0x120a428c57d0536)) (q (w 0x5a444c41707e2 0xf141a64197832e 0x223613c82b69117 0x223e24383a10905) (w 0x652448c27905d9 0xd9c24147f78fee 0x47434c4893890a 0xd841ac48958e9e))) (q (q (w 0x22661ef8416912f 0x14ea3d1c7a30f81 0x1d432747c187f6 0x2076286881c9137) (w 0x227621f839b0875 0x227e06182eb025d 0x1502450c0dd02a5 0x9c415848a384f2)) (q (w 0x18fe31f85a4914b 0x59c17187f302a9 0x6041e08484914f 0xda41af84b69153) (w 0x22b6247853a9157 0x2284457c7f305c9 0x1841c448b1822e 0x1552459c43b0872))))) (q (q (q (q (w 0xf3229bc2910a6e 0xd0c23f848302f2 0x16542fe4555868e 0x134245ac4310b2b) (w 0xd9402648b789ce 0x18fc2ff43658052 0x47c21a879b0bff 0xf541e885e68c7f)) (q (w 0x10ac214834c87ab 0x222e1df888a9173 0x22ee1bc81190869 0x185e30b862b0c01) (w 0x19a245ec11702a5 0x13245fc64702be 0x230605580a70046 0x1412461c2790a79))) (q (q (w 0x6740e4852f0af6 0x155a462c5810382 0x6d4463c1a909f2 0x14ec2a08291118a) (w 0xd8c1af83e70966 0x160426f83590686 0x13d426548c5891e 0x232e2a988c98352)) (q (w 0x232c29e82731191 0xf9a464c1cf069a 0x231a466c6d908d2 0x233429d85410522) (w 0x73c0e088c90686 0x1b8435684b10972 0x231e24785810db2 0xe0446384691189)))) (q (q (q (w 0x1ab427184df0706 0x123c2c086d90dc2 0x154c13f48c5801a 0x231429d854103f6) (w 0x7ee00686ad091e 0x231e1d7882702ad 0x6d4464c4c50965 0x154c2a781a90a0a)) (q (w 0x123c462853b03e6 0x16041a386e10d5a 0x82c0fe41f383f6 0x16042a084e30f9e) (w 0x1ab436c81f3091e 0x9ec2ae86d083f7 0x150437486ad002e 0x7cc0fd86d909b2))) (q (q (w 0x7ee17f868e83e7 0x6cc26cc2d50569 0x17b62f68338918b 0x6a428281b71191) (w 0x232601a84b2836f 0x6dc0ce88cb0962 0x123c29d85530a9e 0x1ab42c081f3068e)) (q (w 0x3b433741f38dc2 0x1fae3f585769197 0x23362098033082d 0x7ce28681f30b05) (w 0x155a467c0330569 0x234629d85410522 0xd3427b88d3891e 0x7ce36c86e103e6))))))) (q (q (q (q (q (q (w 0x19ba46ac0e302a5 0xb4415748d782fa 0x236e06082b091b3 0x138a46ec50d0b05) (w 0x6d425948df83fa 0x12cc01a835891c3 0x1eac25c48e38962 0x103c3e247ab8962)) (q (w 0x14343d581f311ba 0x1f12207c6e1091e 0x15a42b948e587be 0x237e1c388de91cf) (w 0x141ac81c10971 0x6a4139827511be 0x143424788e3098a 0xf741ec83f30a7a))) (q (q (w 0x103c27a84f3069a 0x7cc36c86e10d5a 0x47c17341f3891e 0xdf4225843884eb) (w 0x12140bc864c85cf 0x10d2207c3b5077a 0x17ac19c48df823e 0x23a6245853a8bd7)) (q (w 0x23ae164816b0635 0x47c08c81fb0da5 0x180e304860283f7 0x15fa2fec7970bf9) (w 0x18c1c3445188a2 0x232a304c4df09ba 0xaf636a82bd0592 0x153c3cbc45b0afd)))) (q (q (q (w 0x23be3fc857e91db 0x18c174820903f9 0x1374356881d0a82 0x1ab628681f3091e) (w 0xaba478c07702a9 0x552479c2b10062 0x193247ac0771052 0x2e414748f780ee)) (q (w 0xa060c782808173 0xf9a0e0c18b0381 0x644248428f866a 0xd66198835887cf) (w 0x7f21f4c33507d1 0x63410041fd831a 0x7fe0c681fe8403 0x9fa1c3c333070d))) (q (q (w 0x12842e3427f831e 0x155e25085568923 0xe22280c49f0a01 0xccc1c243898666) (w 0xe2e199838a870b 0x132a2e3c3330f5d 0x127c28244cb893a 0x13fe24f84fe8a0b)) (q (w 0x21e23d7c18f0fad 0x63431347d788d6 0x21e619888968c4f 0x214229bc4a10a6d) (w 0xca41a8485187f6 0x130624a84c086a3 0x9b224cc4990a99 0x125c277426d830e))))) (q (q (q (q (w 0xf5e19683d6892f 0x12320c2c1850359 0x39c41e41898312 0x123607488c4835b) (w 0x16c20c3c1870b5d 0x1b2c16544ef8642 0x153622e85548597 0x6da1eac32d07a9)) (q (w 0x162400141b78012 0xe2c580028aab 0x6522c4c5b30329 0x17a419c41958b6a) (w 0x159631885648673 0x16622c5c6350b3d 0x17942cd45998c56 0x167e31b85b88b37))) (q (q (w 0x162219cc6390671 0x181c2aa45898c46 0x16be30385ea8aab 0x5a001c5d70005) (w 0x66c00b418b8316 0x6460c880168337 0x5a0c6c18d002d 0x66400b418f831e)) (q (w 0x16c635b80168333 0x5a2d9c6c9002d 0x1a3400b45b58d8a 0x175e36680168b73) (w 0x5a2f2c6c1002d 0x240d440178c96 0x3e00781a88013 0x6a2009c0130351)))) (q (q (q (w 0xcbc0c441a98d72 0x126c1f341898926 0x124e1f9853687cf 0x64229bc4a110a1) (w 0xc9c2d84191866e 0x6a639c81a88b63 0x16d22d9c7450b65 0x1a5c2dc45b58e82)) (q (w 0x175e3a485d68b73 0x5a2f2c73d0bc9 0x57445840178cae 0x6de24f81b68bd3) (w 0x31c0c78357051d 0xa5c10480128bd7 0x12e40e781c10562 0x30406383590a7a))) (q (q (w 0xe1c1a3828f000e 0x2374234846711c6 0x207428684dd00c6 0x1b640f986ad091e) (w 0x20942f942978dc2 0x188e15487ae8c0f 0x18ae0078009031d 0x18fa318c379086d)) (q (w 0xb2418f463586f2 0xbb410481fe8c6f 0x18fe00680c50c73 0x23da325c5ff02a9) (w 0x1f02346c68f02f2 0xfcc2a046b787e2 0x209c0aa43f38a7a 0x1f12360c3b30d73)))))) (q (q (q (q (q (w 0x14242c146c58802 0x160a366c6e50d93 0x1b6c39cc4130952 0xfc435b87418d8a) (w 0x107c3e247af87ee 0x1b64370834d0e82 0x14bc10885028e83 0x1e6c36947c18a52)) (q (w 0x16b42ae86d104f2 0xd3c06a83ad0bf2 0x156c36d8413082e 0x1ba445986dd06f2) (w 0x120c0ad847f076a 0x14ec1f987af07f2 0x1b64370834d0e82 0x10da3a0c2970dc6))) (q (q (w 0xf643e247af8bfe 0x1b64370834d0e82 0x20f610a85008e83 0x15c0a747978f2e) (w 0x38607083d490a3 0x10d21eac7910639 0x111c08e85770e6e 0x12fc25e87f6912f)) (q (w 0x22c6164831a8fef 0x1d04462c4690f89 0x23de22388ba8e83 0x10dc26883cf11d1) (w 0x139c2ca88ba91d3 0x118434784410b2b 0x5ec3c748f98d9a 0x189447b851d0d1e)))) (q (q (q (w 0xebc2f98823104a 0x193437284e700ee 0x11fc1da83c1077e 0x1e3e1bc888f11f2) (w 0x1e4416483bd0c51 0x5d40bc866f0c9a 0x1d02314c15b0daa 0x231414b86e30f1e)) (q (w 0x23e6063828e8f1f 0x183247dc1bf0569 0x1f406b81890006 0x5540a988b70102) (w 0x181430085ad10ca 0x111c08c88bb02ba 0x2244368408186f2 0x13542ae811303be))) (q (q (w 0x17cc2d6887102aa 0x1dc0b183af0bf2 0xf040bc848491fb 0x1ecc2fc48ff88c2) (w 0x58c47e83af0da6 0x103c47f864d00ee 0x19bc040868f08c2 0x1b5c37487c5084a)) (q (w 0x1b9427385330d56 0x7fa040c6e306f2 0x161c2b9440f80b6 0x1e3c04087408da7) (w 0x20636488c5052e 0x9ac3c7c3cf0a7d 0x20646280808f67 0x1dc35cc6b9075d))))) (q (q (q (q (w 0x56c480c1fb11fb 0x2402481c64d111e 0x1934184868f02d2 0x1b540b7890082d3) (w 0x240c212866f02d2 0xed41e0864d06f2 0x1bac3e282970dc6 0x1ae20b4c7410102)) (q (w 0x1b34480c077077a 0x5ec326868f0232 0x12140ad83791152 0x12f42f3490388be) (w 0x1f400d80d707d6 0x54c21a84370ada 0x168c3f6863302aa 0x7ec18d85d90bba))) (q (q (w 0x1b8436c88ef0a86 0xe3435586d70dbe 0xb243a080810dd6 0x1fb432288e88037) (w 0x13942bd831b0bb2 0x1394314868f0232 0x56c20e83790036 0x240c36a82c9090a)) (q (w 0x109433786e90dc6 0x1d0422f816908fe 0x1b943e280810dd6 0x1e7c2b6401b852e) (w 0x14a42a184bb0636 0x6c28484fb11de 0x19bc48186d50592 0x121420e842502b6)))) (q (q (q (w 0x1b64374816908fe 0x117c14b86e30dc2 0x1f143a080810dd6 0x58c480401b918a) (w 0x139c1bc889680fb 0x5a613587a88103 0x10e20fdc4e7112d 0x112c233839911ca)) (q (w 0xe363a0801b0dba 0x44c1ba807d0d99 0x10b41ef889d0872 0x22a40bf864d0cde) (w 0x112c23f8485068e 0x184c45b44bd88ce 0x16aa2f3c6d502b6 0x129420d80ef01e2))) (q (q (w 0x179c37285090a52 0x2344245855d0da2 0x1ba437186e10dd6 0xd3c28a83ac8bcf) (w 0x354245841b09a2 0x44c44f81530a82 0x1b9428485288a2b 0x18cc2b684bb0a2a)) (q (w 0x17742d188230c8a 0x150c09d831b0bb2 0xdfc1ce85e711de 0x227421c82c906ea) (w 0x1f1421283df0cde 0x56c20e84bd0daa 0x1b8436c848508fe 0x119c1a382970dc6)))))))) (q (q (q (q (q (q (q (w 0x1d0400d86dd0896 0x106a00dc38d0dd2 0xd5c20d429787c6 0x1b9c2ac86e8871b) (w 0x22d228ac01b097b 0x10ca2b6c4e706f2 0x17d41d945dd8bfe 0x18ce3ca831a8bcf)) (q (w 0x82c28246ab82a6 0x35420c46cd89c6 0x1b7e13587bc8db3 0x10ec05e80610b55) (w 0x16ae20b88cd0872 0x98a3a0c1631141 0x1462131c325041a 0x20f42bf451989ce))) (q (q (w 0x46422384328f3f 0x1e4431b866e8f53 0x56c0bd81750daa 0xf3c218463782f2) (w 0x13660da84d88f7b 0x106420980c107d1 0x142426184b0907b 0x231624788b586a6)) (q (w 0x13723d0c50d0f41 0x23a628688e5891e 0x23be2a783d90a75 0x154613985510a79) (w 0xe323edc5070fb5 0xe3c268438d81e2 0xf7c2d5438f872a 0x164051439588d6)))) (q (q (q (w 0x240e1a984128b57 0x1b8446983430d59 0x82c1a085048d5b 0x123c47284e303e6) (w 0xd8c25941f38a1a 0xa6c2ab46e18972 0x23941cd8608920b 0xd5c20c4609891e)) (q (w 0x24264458484920f 0x7cc35683750f79 0x18fe063863e83e7 0x1a3a1eac3d50da9) (w 0x5b41ea46ad91d6 0xf56326868f0daa 0x1b541ea86ad11ad 0x1e8427386e287ab))) (q (q (w 0xda41af87910a3a 0x1ab600d83b5078e 0x4421eac63707a9 0x120a31bc10f1062) (w 0x1ef62348909083e 0x145623f83c50a29 0x20c61a1835f1079 0x20f61a183531079)) (q (w 0x15740b788cb0da1 0x1e4415e85e3063e 0xf1c3e9862d0c9a 0x6c36a84690d5a) (w 0x1ea4346815682df 0x104c20c83cf01aa 0x17642d187ed06a6 0x5bc240815b07aa))))) (q (q (q (q (w 0xe5428a86dd0dca 0x108c23486eb0dd2 0xaf63e284bd0036 0x1f9c372816f090d) (w 0x108c23486eb0dd2 0x5be3e284bd0036 0x1f02240c3df1205 0x23141a085090986)) (q (w 0x11ec3e284bd0036 0x1b8a28ac2bd02de 0x119431484e703e6 0x17643f684810dba) (w 0x5bc28a86e507aa 0xd0c21182bd0882 0x1ba425e801b0682 0x5be3e284690dd6))) (q (q (w 0x18042fa8077075d 0x1e8437183790862 0x104c1e783df0dba 0xda41e3835f0c9a) (w 0x120c2438441076a 0x12f400d842308d2 0x20943d441f38f8a 0x104c47883cf0b4a)) (q (w 0x11fc36e835f0232 0x6c2118469072a 0xaf42408464857b 0x5ec0c0868f0c9a) (w 0xd0c21181f302b6 0x5bc25e801b0682 0x5be37587c508d2 0xaba15ec4c30fb5)))) (q (q (q (w 0x2dc06943d584f2 0x1f1205bc10f0222 0xe543e244818846 0x12f400d8481097a) (w 0x145641383ae872b 0x1b8c03b8379118d 0xf1c06a87a10c9a 0x11fc20c83b506d2)) (q (w 0x6c3e2846906a6 0x1b740f9815b097a 0x12f400d8481072a 0x4642ee8152872b) (w 0x104c20c83cf01aa 0x6c36286db06a6 0x11c4220815b097a 0x118c34781f308f2))) (q (q (w 0x5bc1ca844d0dba 0x7ce2c6862e82df 0xd321cac2b90635 0x1062229c45708a6) (w 0x17c428e445786aa 0xd40e04479875e 0xa02240c4b30962 0x12f615b82b50516)) (q (w 0x17761fb83a10f25 0x10ea314c4f30a51 0xaac0e0462f8246 0x106425a80310396) (w 0x1a3644587da8c9b 0x18a2347c46911b9 0xf942a046299116 0xd841b687a08d5b)))))) (q (q (q (q (q (w 0xe9c1ce84388d8b 0x1b9607488fa8dc7 0x1bae29d88f90a79 0x5623c9c20b03f9) (w 0xa140c347c1823e 0x1f161cd887e850b 0x126243fc4bb096d 0x3bc20b41f383e6)) (q (w 0x9c025449987c6 0x18be1f2862e918b 0x55a3f7c7ef05c9 0x9ac15748c781ba) (w 0x235e2fb86189197 0x23ae1b681d50995 0x1eaa47cc11d0865 0x3040c548fb891e))) (q (q (w 0x1564381490b8062 0x243e2128418921b 0x138a488c2c90e05 0xde421a4913891e) (w 0x245e2c7887a922b 0x15d248cc2c30635 0xc72144c31b0512 0x11741a6491b8fb2)) (q (w 0xe4c24b491d88c2 0x8c411981948727 0x4c00786b0832b 0x14ea48fc0090df6) (w 0x8aa1f7c3f907de 0x9441144921810e 0x249624783ee9247 0x21f2493c2450451)))) (q (q (q (w 0x189c116487d87ee 0x94411546278456 0x24ae0d884b29253 0x227421f81f70711) (w 0x135a496c0c105da 0xe741c3492f86f2 0x247a498c4e309be 0xb64192491f8df6)) (q (w 0xc14180891e9267 0x76c1b888c0926b 0x123c36649378156 0x1f3c35646cd91ca) (w 0x89a356c6f30d62 0x83429647cf8362 0x24e608e884491cb 0xb5e16b82d9123d))) (q (q (w 0x21da49dc11902a9 0x10ea2eac8450baa 0x6ac10f493d88aa 0x104c4858418927f) (w 0x219e43384d69217 0x1ede43d81e50f6d 0x25061a683f70875 0x9fa4a1c0bf031d)) (q (w 0x25162a0853b0522 0x15024a3c3df0a81 0x25261ef853b0522 0xf7c4a4827f0a81) (w 0x250644e89409297 0x7024a6c1bb0569 0x253e25884b9039e 0x13724a8c16d0639))))) (q (q (q (q (w 0x13523c9c4e30f26 0xd4c1a649538c2a 0x255e11c865092ab 0x1412369c6d30a35) (w 0xbc25c4959842a 0xd4c4a0495b805a 0x257640b841b082e 0x105a4afc3530831)) (q (w 0xcc25c4961818e 0x137c1ce84e292c7 0x259e1de851e92cb 0x1a8a4b4c237106d) (w 0x137a4b5c715022e 0x137a27ac50709ea 0x16ca4acc96512b2 0x25b63b8800f0012))) (q (q (w 0x25be11382090401 0x1c4400780090d65 0x25c628882288d67 0x89a303c607075d) (w 0x3c004818d0316 0x4c35949738352 0x25ce00989728d67 0xde443d85f1075d)) (q (w 0x1ad24bac3bd0be3 0x1c94004800f0026 0x14f41f9849092ef 0x25ee285822692f3) (w 0x14ac29783a30a05 0x25fe370835892fb 0x12ca4c0c48f0971 0x72c1134983891e)))) (q (q (q (w 0xfc4147498583a2 0x10fc44e8388930f 0x106020810a8713 0x143c0f784f909bd) (w 0x7440e582249313 0x262e445852e844b 0x18362c6860d0311 0xeba1d6c3790759)) (q (w 0x6e415b498d86f2 0x263e28684b68373 0x138a3dac50f0f69 0x150c3c7499183ee) (w 0xd041a184648f1f 0x25f60fb897c9327 0x26562338469051d 0x265e20b88cd01e5))) (q (q (w 0x26661e083c70699 0x266e01580310455 0xad415789430b02 0x267e0f784f4933b) (w 0x2686115805b0401 0x7440e5819d130a 0x26962ec831c9347 0x14b2487c469121d)) (q (w 0x119c45949a78a12 0x4be030812e9353 0x26ae0ec836d0995 0x17240c2819304d9) (w 0x7405a85550b76 0x86c10e82e105ca 0xc642ec87a50b9a 0x13c172401d83ca))))))) (q (q (q (q (q (q (w 0x17643d285cd043a 0x760f28319003a 0x2572027c1e509a5 0x1c147419388d6) (w 0x25e4158426d86b2 0x13cc261834c8b93 0x14f41f98556935b 0x26c61b484ca935f)) (q (w 0x91c4d9c2d10649 0xd0c1a383cc936b 0x204e40987e2936f 0x89a419c5111065) (w 0x2fc14049b980b6 0x1fea140c2b5055e 0xdac02549bb8412 0x26e64dc822a937b))) (q (q (w 0x1f9e1a088b90fcd 0x26fe0ea81cf0455 0x270624d81b112e5 0x6124e1c5110b05) (w 0x18442cf83390002 0x12540e284c10c1e 0x7160ef84e08003 0x121a19cc44f0fb9)) (q (w 0x33408844959102 0x183e04181568983 0x21f2308c08302a9 0xcdc1f347dd8846) (w 0x1e36235878c87cf 0x1f1216bc2d305ad 0x153c22847c58666 0x20ae284882a88a3)))) (q (q (q (w 0x1f3a315c0130c55 0x3c40dc47cf8a22 0x17ae19a85ea8373 0x26b2418c3671061) (w 0x2c3d1487d893e 0x22ce40188b28f47 0x18a2468c83911a1 0x215c4a046298a0e)) (q (w 0x22c002808c9283 0x137c03183868117 0x119c173408d89ba 0x18ae0d4862a85cf) (w 0x1822366c50d0d99 0x143447d46098a1a 0x1ace38886b291f7 0x1e8424788c906b1))) (q (q (w 0x26e410582009193 0xa3415849ad844e 0xd2424f808c938b 0x14aa4e4c49b138f) (w 0x26ea4e5c49d093e 0xac15a49cd8a16 0x12cc37084ca939f 0x137403181fc93a3)) (q (w 0x81c0fe49d389be 0x275640e88e900c6 0xaba4ebc4ab0a79 0x4c2eb49d98376) (w 0x175e3ba8009001e 0x14524bfc97f0971 0x5460a8851586f2 0x25ca4edc4670879))))) (q (q (q (q (w 0xac24eec2f105de 0x11a42c149df81da 0x278e13c897893c3 0xf5230bc61709ad) (w 0x11ac2c149e5836a 0x27a6230888093cf 0x6424f5c3bd10f5 0x126c004800f0026)) (q (w 0x9be137862a93db 0x198a4f7c0130315 0x111c3b349f1877a 0xf7c29d49f38d4e) (w 0x27de1ef88cc93eb 0x21ea4fcc1290879 0x248a2c3c8770b0e 0xbec13749238a16))) (q (q (w 0xc415849fb85da 0x27aa4fec27907aa 0xb44e749ff9082 0x280610689b8939f) (w 0x217a501c0bd0561 0x9ba502c7b50a1e 0x281e15882b5036a 0x15d2504c1b512fd)) (q (w 0x25fa3c7c4330f1e 0x26144f64a0b8376 0x18c3eb4a0d8526 0x1ff418c4a0f80be) (w 0x3c00982668ffb 0x284633f80090cfe 0x4c00780090bc9 0x240c645e58ed6)))) (q (q (q (w 0x27b44d74a138026 0x45c34d4a1585a2 0x28660aa87c3142f 0x254e0f289530f99) (w 0xb8c0f281170d41 0x28642d287f105c2 0x21be0f2886e9437 0x218250bc11f142d)) (q (w 0x272c4b948618a0e 0x38c06d867a943b 0x28862b08702943f 0x15743804a238f0e) (w 0x1a12511ca230ab2 0x15643b34a258ab2 0x28a608c8692944f 0x28ae33980dd0e19))) (q (q (w 0x287c33880dd0de9 0x28b64c686fc8deb 0x28be10e87bb0f85 0x25b2518c00f002d) (w 0x1fa41d7496d8026 0x156438c47e9843a 0x28d603a8a2e9467 0x28de3bd85590ef9)) (q (w 0x257623583df12b9 0xdb61b1836d0f19 0xd9e1af83670f19 0x1f1435b84a50f19) (w 0x215c3eb836d069a 0xf7c235843b113a 0x1f1604183b2894b 0x141251cc2370639)))))) (q (q (q (q (q (w 0x20c41d4a3b8752 0x28fe0b08968947b 0x290611a8075106d 0x290e1b580990095) (w 0x1e4643a87910e51 0x9823f5c7eb0631 0x1ccc45c4a4583a2 0x10943a9869908c2)) (q (w 0x2926006827e948f 0x29c05181d304c1 0xcd419f88d084c3 0x9e429f433f866e) (w 0x293605f84169497 0x10d2442c1a31109 0x168c2ce4a4f8fde 0x6740d589d08b3b))) (q (q (w 0x18c0ef81fd0436 0x123c28688e9103a 0x1d40aa421b8432 0x28d2529c11f14a3) (w 0x9242e54a5583ca 0x152c3064a578486 0x238a2a2c5730a8a 0x1fda2a5c4b106be)) (q (w 0x1f4428d81e30a92 0x2104269838f0ae6 0x176c2ef86450c7a 0x139c18c87eb0bb2) (w 0xe3e09087e283c7 0x134e2b585690da5 0x54a2a4c6e10699 0x123c3ac460d81aa)))) (q (q (q (w 0x218a369c75b0ab2 0x134c0f147d187ca 0x256c1ac41e389ce 0x1d3a25cc6e10972) (w 0x291c08644d3823e 0x4ce0998175029e 0x1a623f5c87d0a59 0x214c18e47f7822e)) (q (w 0xf2c29648538aee 0x266243ec65910c7 0x22e4243848308ba 0x196434c8a5991fe) (w 0x1d4c0ad816702c2 0x296e0b2867b0e66 0x1f8a52ec23f12cd 0xfcc147405f80be))) (q (q (w 0x266c02f4a5f8a82 0x1e3a02fc0bd0452 0x172a3c7c63d104a 0xb642e54a61860a) (w 0x160a531c325060a 0xc045314a658a16 0x26843e7417382e6 0x91c12085ca8f9f)) (q (w 0x2982120c1730602 0x1fcc0ac4a618602 0xc342e54a6385ca 0x9c42a4a678616) (w 0xa4c14c810d0212 0x21562ff88ba804f 0xc742ec85a311e1 0x168c0aa4a69847e))))) (q (q (q (q (w 0x29b608b82e294d7 0x120a537c4670875 0x10a44cc4a71901e 0xb8a539c483090a) (w 0x172a150c31b0542 0xde44374a75860e 0xd3253bc4e710df 0x20fe296883f074e)) (q (w 0x29d249bc9370a61 0x141c2964a758606 0x1d5c32c83cb09e2 0x29e61178237046a) (w 0x1434247854f0a91 0xfde1fb883e8a93 0x293a3ddc7bb0439 0x15643ac483f86f2))) (q (q (w 0x25fe247897e94f7 0x29f63ac85590eb5 0x846103821109c1 0x172a53fc1e505c1) (w 0xa1212ec25d04ae 0x2d617282e1016a 0xa1603981df1065 0x250a540c06d014d)) (q (w 0x253415789b91336 0x21742b9499b8376 0x1f0c14282e490bb 0x1b7c1714285823e) (w 0x17642d185cd0f36 0x172a36fc11f063a 0x26e44ce4a838526 0x1ccc4cd87c8933b)))) (q (q (q (w 0x2a1e36987de950b 0x23824b7c9b912dd 0x123c2a848e183b2 0x152627b85489513) (w 0x13c26b8391092d 0xb1c2e680b48723 0x79418e801d0bb2 0xb9408d8186816b)) (q (w 0x21941c8411b85c2 0x1a64310811b0ba2 0x1544185858d0916 0xa7c35d87510506) (w 0x1c340f2856f0f92 0x178c1ca411b8a66 0x13c01d861b03ba 0x139445583590916))) (q (q (w 0x14ac29784b3096e 0x14ba01dc4c5036a 0x172a141c4c30792 0x1f24386803b0236) (w 0x110441f403b8a26 0x11442bf874f112a 0xf0c186834d0a9e 0x1d4c01d84fd0a5a)) (q (w 0xa0c38681e50e66 0x46e2b5851a8077 0x210405a801d09d2 0x8dc18e85df0ab2) (w 0xe4604187cc803b 0xe561468293055d 0x266a1e1c4670d91 0xc7418d822f0572))))))))) (q (q (q (q (q (q (q (q (w 0x119c142874e8793 0x17342c187c90e1a 0x1ccc1e485d90b46 0xa1636d87c90e42) (w 0xc6c0ef856910b9 0x1fc431e85d905ca 0x20c0aa85a50b46 0x1c341e1874f023e)) (q (w 0x146a1e1c48f0e42 0x13942b983c98ace 0x1e9431e88410436 0xc742ec85db0bbe) (w 0x1c841e18757046e 0x119c26943c38eb6 0x8bc11a887c88a3 0x1cc427284eb016a))) (q (q (w 0x1f2414f86bb0ea2 0x160a05ac7210e1a 0x13a24bc70d08a2 0x8c4432863b0a8a) (w 0x246c2e885cd0466 0x2d424b81e505ca 0xf0c3aa801d0eae 0x1aec3a887310a66)) (q (w 0x1c8438687c9053e 0x29ec3ae82850eb6 0x20c3e140b58eb6 0xf0e0418a2e850b) (w 0x295a24bc4c90699 0x253411582b70516 0x35432c86db0376 0x1e6c47880730106)))) (q (q (q (w 0x1d3c3e485a30f86 0xec3ac44c38e1a 0x15643aa87570cb2 0x29e411b82350462) (w 0xae41638a850db6 0x2d418e831b045e 0x1c843ad84c30bb2 0x160c233870d08a2)) (q (w 0x2d60ef89228077 0x1d52261c37910d9 0x144428686db003a 0xa7c35d87510e62) (w 0x14243ab870d0f92 0x763ad87210076 0x266a01dc17d14e5 0x132612880ab020e))) (q (q (w 0x13cc29689d514f5 0x173c17244d38eb6 0x1d5426bc1e50f9a 0x1b6c04184d309d3) (w 0x1d4c45c806f0992 0x11440ad87c90e66 0x19ec0b086990e1a 0x59c32c83cb02ca)) (q (w 0x1302269c01d0e42 0x97414144c1859e 0x11841a680450982 0xf2c269848908ba) (w 0x59434c86590cf6 0x1d4c2c1816102ce 0x740ad87c90e66 0x119c52d44d38e42))))) (q (q (q (q (w 0x1d5443786da89d7 0x22e403784f30992 0x1f2438687330ea6 0x74275874f02b6) (w 0xf2c29684e50e42 0x1184141834c8993 0xf2c264848908ba 0x59434c86590cf6)) (q (w 0x296c228816102ce 0x1ccc3a984d3045e 0x1c8400e815b0e1a 0xac408180a28507) (w 0xb3c1ca828d0446 0x30c3f144c994ae 0x41404282b10266 0x29c08380390206))) (q (q (w 0x22e403784c90156 0x132639987530912 0x27e52b809f0981 0x1f2416a89b1150d) (w 0x27402f814e89a7 0x17e08681110132 0x134c18c89170ea9 0x33c04f805f0572)) (q (w 0x13241da84731332 0x56c3e487330ea6 0x1a6414187570eba 0x19ec0b3865902c2) (w 0x1c8400e858302ca 0x2761068a448133 0x53c10880cd0621 0x273c047805900ba)))) (q (q (q (w 0x27c1068260813f 0x164099409d813a 0xe40818105011e 0x27405580a7020e) (w 0x27624488b900de 0x27e4d886d311c5 0x19ec3e4873305aa 0x1d3c53b875502ca)) (q (w 0x1d5c3ae845108ce 0x19641e3870d0506 0x74390858302ce 0x444021809e820b) (w 0xf1c4cc80cf020a 0x29dc3aa809d08e6 0x1ccc3a980990db6 0x11443ae815b0f92))) (q (q (w 0x1d5c233874f0e1a 0x19640b086990506 0x160c0b2867b02ce 0x42a04cc721003a) (w 0x21c52182270556 0xb3c2e5886b0412 0x2664067805f05aa 0x8dc36d84c908e6)) (q (w 0x1ccc3a98099045e 0xa0c3ab815b0f92 0x59c32c81610d32 0x742c181650cf6) (w 0x78c3aa405f8e42 0x1d64375848f0916 0x1cc43ad85570ab2 0x1c343ae86bb0ea2)))))) (q (q (q (q (q (w 0x1304141875708ce 0x118422e834d008a 0x59c32c87330ea6 0x59433d805f08da) (w 0x1c842c181610d32 0x2663e4801d02b6 0x5242e582d50221 0x26411780ab00da)) (q (w 0x11841a680450982 0x17c236846f08ba 0x59434c86590cf6 0x1d4c2c1816102ce) (w 0x56c39087c90e66 0xe04047405f803a 0x98453383ab091a 0x13a4037830d09ee))) (q (q (w 0x132445c86db0106 0x1f2439987530912 0x58434c870d02b6 0x59433d81670cb2) (w 0x299a04cc721003a 0x10c533409d85aa 0x2664067809d0222 0x276399875308e6)) (q (w 0x132436d82370131 0x1a6432c867b013a 0x11440b0816702ca 0x1c843e4870d0b06) (w 0xa0c3ab801d02b6 0x58434c409980be 0x17c04c8463013b 0x296a02fc01d0e42)))) (q (q (q (w 0x74390805f0b02 0x741688a60803b 0x964530405f8f92 0x17e00e805f064a) (w 0x1f2400e82d114e9 0xc9412c8a748133 0x1e1a04cc01d0132 0xc7204fc55b0abe)) (q (w 0x4ce11a81058bc6 0x1cb20f1c55b0ecd 0x82418a42118ab6 0x1e3c2d2426185da) (w 0xc5603a883a8507 0xc7a1c0c79502a9 0x1d43f0423d847a 0x7441154451846a))) (q (q (w 0x132604189688983 0x134e42c89110ce1 0xafe42c82bf0ce9 0x8aa274c0dd0c1d) (w 0x1a1a275c249035e 0x3c5094545944a 0x3c09845cf8352 0x13c43be461b8026)) (q (w 0x1dc44b646218f06 0x1b4e03c86628d77 0x1d6611a80790b79 0x3c0c5c18b055d) (w 0xa9c10f483b8012 0x1d8a153c5d90f4a 0xbb242cc6a30232 0x1bda42ec62b0b9e))))) (q (q (q (q (w 0x1c12436c7670aba 0x24ea43ec78b0aba 0x186c176489590aa 0x157435349118b9e) (w 0x248e2d6893a922f 0x25a62ec811314d5 0xa023c4c5590f11 0x156c3be496d836a)) (q (w 0x6ac15c82b493ab 0x1a42509c21f063e 0x24640ca4917922e 0x1d3c07186f6832b) (w 0xcdc19884b09233 0x290e420851a944b 0x297a533c2571501 0x29ae13c89fd0322))) (q (q (w 0x24421c7c125071d 0x156433249118c56 0x28c253bc66314e7 0x2172518c0090026) (w 0x18aa42ec2f905fa 0x1bc0a74a798522 0x2a0602280aa94f7 0x62a41dc62b1075)) (q (w 0x73415a418b831e 0x2a1642d877c839b 0xa8e15182a51479 0xc7c152c2a7106d) (w 0x176415042a78546 0xa862d285a30fe2 0x2a1e167827313bd 0x1b02545c55d0dd9)))) (q (q (q (w 0x2822546c3290656 0x12ca504c581091e 0x2a3e2c081d90396 0x12e22fec5fd0861) (w 0x160449844b98b02 0x2a4604f8a7c9263 0x16e2549c2f70b95 0x2a5600780090026)) (q (w 0x2a5e186830b0d65 0x3c00480130b69 0x137c10489d28b6b 0x7340874a998b02) (w 0xd0447d41cd85aa 0x9d60f282749537 0x1cb454ec55b0e41 0x79430b88de953f))) (q (q (w 0x81e10385ce8c2f 0x552510c5591441 0x248c3024aa1822e 0xde408c89009247) (w 0x1c4c529865e9547 0x2a9e3158a5e954b 0x2aa6146829b0a79 0x1c6435381171089)) (q (w 0x1c540f287789557 0x248e49188f6955b 0x20ea557c0830439 0x1c5241dc1a90026) (w 0x123c554495792ae 0x2ace0ef82e49563 0x2ad6376855d0e31 0x160449889c70b9d))))))) (q (q (q (q (q (q (w 0x123c54849c793da 0x194408b8648956f 0x1c3255cc96b0472 0x2a943b047f78fee) (w 0x1bfc2ae8782954b 0x4c4f68aa69577 0x3c00486be954f 0x3743434abd8026)) (q (w 0x1dbc2da4abf8ab6 0x1b3c42d85e88b6b 0x156c343485b8ab6 0x2b0e2ad87829583) (w 0x172a562c7f70c21 0x1c62563c5d70ab6 0x2af2564c767023e 0x21fc28f4abd8ebe))) (q (q (w 0x19942ad86588a3f 0x78e0f1874e90ff 0x28c2565c07910fd 0x13a43434a318cba) (w 0x97c2da4acd8ab6 0x294432c4acf84a6 0x2b4e2ac86ba95a3 0x2b5635480831275)) (q (w 0x1a6212dc2d104b5 0x1d5a56bc6a70ab6 0xe541404ac39586 0x5542ff89148503) (w 0xc141808abc95b3 0x141c27889d295b7 0x2b7e015888c95bb 0x15024b6c19f12d9)))) (q (q (q (w 0x12bc20d4ae18956 0x2b8415744af856a 0x2b8e1f788d095c3 0x12a424883f90f19) (w 0x25e61ef89790a7e 0x12441a383fb1165 0x17e0bb805e95cb 0x23620bbc4ad0835)) (q (w 0xb3450a4ae7836a 0x26bc17889ec942b 0x278a574c27905de 0x9e4158888d0956) (w 0x3bc078819095d7 0x9e45738ae895db 0x2ba656985d695cf 0x292555caab0ef9))) (q (q (w 0x15643c0436586ca 0xadc063819295df 0x7943bf4193897a 0x6fc4094af18e36) (w 0xb444b64af3897a 0xb341788ae895eb 0x2bbe577878295ef 0x27ba57cc5590f05)) (q (w 0x27be00781a90012 0x135a57dc11f05c5 0x1de44b5866100ea 0xc142da4afd8e2a) (w 0xcc206887895ff 0x1fde3fb8ad090f3 0x16b4568c0d50c1d 0x1a4c08c870e9603))))) (q (q (q (q (w 0x229607288a49607 0x2c162d287f11089 0x105c08683f50171 0x18aa583c0ed13be) (w 0x277c54382b5036a 0x47c41f4b0981da 0x22f43cd869a9617 0xb4c1838b08961b)) (q (w 0xbbc25589ae961f 0x2c4613c83d50b06 0x2c4e0da81d50965 0x2a523eac7d50439) (w 0x8e43ea4a958d3e 0x2c5e2ad8754962b 0x1a8258cc8770ec5 0x13258dc69b0986))) (q (q (w 0x2c7605080a706d6 0x28ea58fc0790cc9 0x11ac4fb4217842e 0x1e4610c879093ef) (w 0x244a252c49d0949 0x96456749138a1a 0x2a5e17f8a969477 0x1f7a02fc05f0039)) (q (w 0xd2431447df8a22 0x232628688c88c53 0x283219dc33b0fcd 0x14444cd47e78a22) (w 0x9e0cf80269337 0x27124cec5811339 0x14444e049c58526 0x152625085489383)))) (q (q (q (w 0x11420b8c17114b1 0x59c520445182ce 0x29060af8aa2941b 0x18a2257c581095d) (w 0xd1419d4629867a 0x1e5e2a787968677 0x172a1fbc9cb07ed 0x173a4e5c6bb0abe)) (q (w 0x2c5c3be4a598416 0x9ac3678a7f1547 0x2b3e1a7837294ff 0x1d5c590c2390f99) (w 0x2c843be4b238eaa 0x21fc591855b0f06 0x26ca565c6cf1596 0x8e44f5425984b2))) (q (q (w 0x210436487831367 0x2afc3be81570b52 0x27ae03a88dd0ab6 0x1d5436489b30ead) (w 0x16a442089b391ba 0x3545754b239012 0x2c8c3fb81570b06 0x202443f807513d6)) (q (w 0x2a440bd818102fe 0x113437549eb82b6 0x10e413d812e95d7 0x1fda591c5410876) (w 0x2b2c2e18591159a 0x6040bf82f50d92 0x56c4f588dd02f6 0x27ae19a853a8fef)))))) (q (q (q (q (q (w 0x27fe0ab89ff0b51 0x79455682390cbd 0x2b362d287f105ca 0x1aa2592c87b0e25) (w 0x111c3494b27823a 0x58c3244b298e1e 0x2cb608f84d69657 0x2cbe17882ef0bad)) (q (w 0x2cc618283010bad 0x22e42434b338d4e 0x22fc0ae8b2a966b 0x120c2148908917f) (w 0x2cae36987cc8853 0x160a3dbc3bd0f6d 0x156c5424b3793ae 0x1fc431282e11366))) (q (q (w 0x9ac56585bf0f4a 0x9640e4887f11b2 0xe52170c6cf0432 0x1896139829b166e) (w 0x1fdc40482e1158e 0x2a441908b11041a 0xbc450a42e191ba 0x45c3ea432184f2)) (q (w 0x1df442d86a69367 0x2b1242dc55b0d0e 0x1a640ae8117160a 0x1b3c169867b0eaa) (w 0x864563830510b6 0xc8416982d10cda 0x2a443fb82e1064a 0x121c43988c085c3)))) (q (q (q (w 0x1b2446e82e08643 0x16fc3f88a7e85c3 0xbd40e488d91596 0x1fdc1688259064a) (w 0xc1c56345bf85c2 0x237417083030b7e 0x16fe226848485c3 0x12841a58aeb1009)) (q (w 0x160c28482e08697 0x160c288816e85c3 0x6bc28788148fef 0x6ec28889d0902b) (w 0x144441a899a90b7 0x126c27748738376 0x137a277c24710b6 0x19b450e48c18a1e))) (q (q (w 0x96c0b7824f0a16 0x285617087f6849f 0x13bc0dd851112dd 0x25be0b1866489df) (w 0x1b620a8c11902a1 0xf3424346d9869e 0xb8c3d988f8943b 0x25722e6c5cd0fda)) (q (w 0x8e44ff47b38226 0x20c2ac8a770ef6 0xbbc1788ad291f3 0x23e406a82b5036a) (w 0x5bc46e815b0302 0x23e657783230f12 0x20d41688b131335 0x23e40dd885b0a22))))) (q (q (q (q (w 0x1eda47cc8dd07ce 0x1dec38b87b78472 0x1e24041855914ee 0x5bc0c088dd0f13) (w 0x23e657789c311f2 0xf7c3168b01095d 0x29041de870f10f6 0x1a4c38989570ca2)) (q (w 0x1d84223878e93ff 0x45c50d884504d6 0x29fe50c85a50fe2 0x29fc35084e71635) (w 0x29fe50c85a510e2 0x29b43508b210c91 0x16942d487f10b82 0x2b8406a826b0c1e))) (q (q (w 0x27fc53f83df095e 0x12be46e85830106 0x18f442083c90ae1 0x1d449d85a50b52) (w 0x1944594870f09ce 0xf26349871312ae 0x5bc0ad8181095d 0x12be50a88f915ce)) (q (w 0x174c330859114a1 0x1de44b588450302 0x56c25785718e2a 0x23e446e8ae702de) (w 0x211603a87d4895f 0x45c0c086670472 0x1e1438d86a915e2 0x23740ad84af12d7)))) (q (q (q (w 0x12be47c8ae702de 0x16b415487b311e1 0x21ec1e4862d12f2 0x1c4c3888583077a) (w 0x56c328895711ba 0x12a420d47b382de 0x25e457282a90a76 0x20c53f897987be)) (q (w 0x6043d988dd0b06 0x2b9c0b784af02b6 0x56c2b88a1511f2 0x23e4573816f11ba) (w 0x23740ad816f12d6 0x12be4e188f915ce 0xd4c206888f1439 0x6d40ea8a07096a))) (q (q (w 0xc9410682630342 0x15c412c8ad28ae3 0x12bc1778325041a 0x1ece50a88dd07ce) (w 0x23e6342815d0d49 0x3540b78a3d0ab2 0x6ac14689c513be 0x8343d982810626)) (q (w 0x12bc50a8325045e 0x1ecc1688af68f67 0x1e263c48aee92d7 0x1acc08b808309ad) (w 0x8bc1298a950bca 0x2664440888884a7 0x1d92444c3c1102e 0x1dec35288f902a2)))))))) (q (q (q (q (q (q (q (w 0x17402c843f0ab2 0x2c742088073011e 0x35415580f1096a 0xc841da89b11112) (w 0x94c4268213034a 0x5bc16882d3059a 0x1ecc257878907ce 0x23744b5816f142a)) (q (w 0x8343128312887f 0x29fc1e44625864a 0x28621e4cafd0106 0x1e264ab8ab9159a) (w 0xf2604188bf0792 0x1aa43338a410ed1 0xf261e487850efe 0x1ece46e897913cd))) (q (q (w 0x19cc387815d02a1 0x56247cc6930e26 0x23e4414896b942e 0x22041ec8413069e) (w 0x1cc04780111332 0x222406a80f1163a 0x69419083b50782 0xb34129884d0426)) (q (w 0x94e0b782d105a6 0x189416987b30792 0x10fc46e8ae702de 0xc864e184af142a) (w 0x5ec19043c985e6 0x2bd41808ad2887f 0x12be19083050792 0x1034208854d11a1)))) (q (q (q (w 0xb8c592440d896a 0x16942d487f11082 0x53c1da811302b2 0x344230806b090a) (w 0x14e4209841f1102 0x354135840d0952 0x58c517406b867e 0x1a243338769081b)) (q (w 0x1d8a414c71b15e2 0x2ab43418661081a 0x1ae414806b0e2a 0xf7c093844f0875) (w 0x160c0c5808300d6 0xad413d80f1067e 0x6d446c81d51612 0xc14180822f0342))) (q (q (w 0x5bc46e832504c6 0x19444ba870e80d7 0x2cb42f2440d8e26 0xd32330c30515b6) (w 0x223c4aa48d99206 0x103247cc8170832 0x1ecc04182cd0cc2 0x237450a806b05a2)) (q (w 0x47c437440d82de 0x197c32d886f89ce 0x1ecc20689570472 0x5bc46e8a1500d6) (w 0x199c11c8828881b 0x1ecc04182d3081a 0x5bc46e8a1500d6 0x1ac16682d115fe))))) (q (q (q (q (w 0x44c4ed406b942a 0x135c1ba844f081b 0x139c04189530cc2 0x28ec35986bd0bca) (w 0xc141928301045e 0x17944378abc8cc3 0x1ecc35985b50d7a 0x9641828661059a)) (q (w 0x10fc25788dd00d6 0xc8450a83c902de 0x4d42c3406b9386 0x16b42cd88f1012a) (w 0x8e41de887b0c5a 0x60435380830cca 0x2cba04ac15b02f6 0x1df404a857105a2))) (q (q (w 0x4d6374878311ba 0x25409a8259165d 0x1e0c46e83e70efa 0x237454240958dd2) (w 0x45c11c80750faa 0x5ec0c086a70cca 0x25438c878302b6 0x1ac50a878b0dd2)) (q (w 0x3544448484826b 0x45c2ea8a630882 0x20c3db86651666 0x1e0c3ba877d150a) (w 0x25438c8af50dd2 0x109458340958f16 0x237404a432185a6 0x2560358a15026a)))) (q (q (q (w 0x94a09ac0750f6d 0x19940c086250f66 0x23743be8719026a 0x1ac374878b0f06) (w 0x2cc450a809515ce 0x4d4332818104b2 0x2374573877d0e32 0x1e0c3c586e9012a)) (q (w 0x24fa035c9c300d6 0xeec1a84095845e 0xb4c19242538bde 0x194403a893a8793) (w 0x2c1221fc70f0d26 0x1b2403544af823e 0x15c62268b2280d7 0x19942cdc1171089))) (q (q (w 0x18960b78a850d4e 0x15c213ac26b04e9 0x8e4312457187be 0x18960b787830cca) (w 0xc92330c9a1044d 0xbd403546e9848e 0x1ede25782848f67 0x26ca414c3070d65)) (q (w 0x156453b86a50472 0x20c0f2862515de 0x2bd44148a3702de 0xc0c0bd815b11ba) (w 0x18963d9806b0302 0x10e4089837500f9 0x1c3c1ef844d0876 0x1a4c33986511482)))))) (q (q (q (q (q (w 0x196a422c7150e26 0x106a437ca17162a 0x10e4254806115da 0xf7c22685710876) (w 0x1edc43787628ae3 0x20c0bd815b03ca 0x167c30e486f8302 0x8427684bf030a)) (q (w 0xddc4b3851d043e 0x21042e088f503c2 0xef451a802180fa 0x197c08f85a90472) (w 0x2a943bc877d0d02 0x21142b8886f0ec2 0xb8431285830106 0x5fc0c087b302de))) (q (q (w 0x15bc14f815b02f6 0x2ba20f0c06b11ba 0xbd41818af5060e 0x96441444bf80d6) (w 0x1c445878309108a 0x1f52276c30311ba 0x20c0f28789142e 0x28d401085a88b3f)) (q (w 0x2a943c48a17077a 0x1df4340865f0ec2 0x15c445f859f0ef2 0x13b42b7829f0642) (w 0x5bc17085830106 0x12fc46e81e105ea 0x12bc50c402180d6 0x284455e808302ba)))) (q (q (q (w 0x96418385e5152a 0xc2419085710042 0xb8425f858309da 0x78418182f502de) (w 0x1b244e1806b11ba 0x7860f585ce8043 0x204a170c0ef1021 0x278c0c5432181da)) (q (w 0xf5225fc33f0322 0x16430d81af044a 0xbb417c82fd025a 0x16f2112c27903ea) (w 0x14fa276c2ed03be 0xc84133457187b2 0x66c07c82dc8643 0xc86190818b032e))) (q (q (w 0x167e39386310e45 0x8f230dca8505c9 0xe6c1c3423d858e 0x21841048adc858f) (w 0x31e06388da8c3b 0x1502312c39b0119 0xb8a3c4c0c3018a 0x17842e9831b02d2)) (q (w 0x174e05c810a82d3 0x8ac11681d103c1 0x17860fa82ec83c3 0x10e22b8c54f0ae1) (w 0xfd408547b386fe 0xcd419884129023 0x127424f85289027 0xdfc096843c9053))))) (q (q (q (q (w 0x6445768296908b 0x1ecc459429787ce 0x146e11b851a8f67 0x1c3a430c8e112d9) (w 0x22ca437c7610baa 0x1d621eec34707ba 0xd5420a48db83ca 0x23d61078070882b)) (q (w 0x240e3c6881312a9 0x24fe3278a5d0dfd 0x1c6a26ac4e709a9 0x255e389871510ee) (w 0x25122c7c58f0631 0x259e19b8335002a 0x42c087829501a5 0x25e6278808c92eb))) (q (q (w 0x1a4a4d0c83302dd 0x1bba4d9c67302d6 0x17543c142bf857e 0x1da24efc77d0f16) (w 0x1da24f3c77f122a 0xe6c1c249ff964e 0xe6e58c8760870b 0xe6a0b6c16d0cd1)) (q (w 0x18f441289e70866 0x26b64d6852c940f 0x2856017802b0831 0x7942d182850ec1) (w 0x246e18e891b0bb2 0x1c8c39380810e5d 0x214a040c7290d2a 0x168c2ec85a50c7a)))) (q (q (q (w 0x59c0b0864890a7 0x28be2ae8774943b 0x10ca51bc55d0ef9 0x1e6c2ff8a3b823e) (w 0x2c7c2ae864e8bff 0x18142e287cd00f2 0x1bf23e6c3790862 0x1f344364a37946e)) (q (w 0x20dc39147cd946e 0x5bc1288652947b 0xc7434a893911e2 0x16b42c9811f045e) (w 0x47c48a86050bc6 0x5bc128865a9273 0x285c429891b11e2 0x294611787690e46))) (q (q (w 0x23c40b782510cbd 0x1dfc39388531236 0x8bc528811f1272 0x108c41483f7123a) (w 0x2aea32fc44108ee 0x1fb431d885390ee 0x2c2c0b0869a9237 0x1a540ae86749273)) (q (w 0x24e60f2893894a3 0x294449c81610d41 0x247445f825102de 0x1094211882907ee) (w 0x19a21fbc44108ee 0x474527447782ca 0x21f2536c3791273 0x1e43f44a7f8042))))))) (q (q (q (q (q (q (w 0x2ae60108a36955b 0x1ac2562c1650e3d 0x11a43644acb8aba 0xe9c35b8464959b) (w 0x196a232c609091e 0x236e3b0872311b6 0xa0a569c1e51615 0x58450d828504d6)) (q (w 0x47c56986a10106 0x2b6e5698ab89437 0x20fe3be8a85107d 0x28ea570c08302dd) (w 0x24523f7c11f0fde 0x20e446c4ae59236 0x1174230895491b3 0xf3c48b88390826))) (q (q (w 0xde4273856d112e 0x110455d8a3712ab 0xf3c46c4ae988d2 0x2bae22e84610ada) (w 0x110450dca1b0fed 0x20c4d04af588d2 0x106406a815900e6 0x14f424d891d06a6)) (q (w 0xb8c2ba826b0a86 0x77c2d285930c76 0x1fbc50386050fda 0x118446c83cf1476) (w 0x2b342208af508ba 0x1c9a3f7c469023e 0x1fbc040872915d6 0x11a4566844115d2)))) (q (q (q (w 0x3540dd82b28fdf 0x22f4135816f0572 0xb8c43781610636 0x21be16f8a170d36) (w 0x3b433e81651161 0x21bc48e83530832 0x178c2d6859310da 0x1c8c1cd87670c86)) (q (w 0x11043f7875f0ec6 0x2aea3f7c469159a 0x11a40108ab912aa 0x21be3f78acd0882) (w 0x11a4458c02110d9 0x121a3f7c7ef10de 0x126c4d7486f878e 0x1a3c3f748bd834e))) (q (q (w 0x188e05f86228fdf 0x1cde43b87371229 0x122c2c982750a79 0xde448a86170c0a) (w 0x3540ac4275823e 0x6ec41982b700e6 0xb8c0b7826b10fa 0x16b42c981df15e2)) (q (w 0x279c1bc8605149e 0x110423289ff0efe 0x185e3f7876905be 0x3b434481650bfd) (w 0xf3c20c887d01aa 0x118448e88d906a6 0x1ddc220861708ba 0x1fbc39787ef0ed2))))) (q (q (q (q (w 0x1fbc53f461788d2 0x197a30bc4690c2e 0x2021fbc50907ee 0x119422083f71436) (w 0x1b241cd40818c2e 0x5ac18d85db0c7a 0x19f4391869b0592 0x110423280810ece)) (q (w 0x1dba040c617084a 0x1dac2b684b10a12 0x20e430483cf0812 0x126c24e849f0ebe) (w 0x185c220808113d2 0xfde0b084768103 0x22c44e18adb02dd 0x11de040844108ca))) (q (q (w 0x12c61f1802104fd 0x197e0d38839117a 0x20432f89e908ed 0x130a040c61705be) (w 0xb64374447789ce 0x185c23680808cbf 0x1ba61bc88b68103 0x17643f6846513cd)) (q (w 0x1104164816b0636 0x1cba0b5c9ff0d52 0x1e2c344816b14fe 0x185c234842513d2) (w 0x1f32040c0810eee 0x5ae1e787f70f22 0x185e4368635146d 0x1c8c3b182c90991)))) (q (q (q (w 0x5bc2ff87670cfa 0xf3c20c80d51386 0x22fa264c8d906a6 0x1326264815b10de) (w 0x106406a80ed0c2d 0x5f4243461786a6 0x3b40b54777878e 0x121c1af87d30826)) (q (w 0x13243bb861702b6 0x116c22f84410d92 0xb7c23187ff0ff2 0xd543d1416b8102) (w 0x185e0dd89288993 0x1e8e06480e70215 0x11a446e846902d5 0x115e078845682d7))) (q (q (w 0x9d643682751571 0x126c41c84b10a79 0x9d2258c7f9034e 0x5ac3fb80210882) (w 0x12843fc808084eb 0x145c1d747cd84ea 0x7942618083043a 0x2aec1bc89c302de)) (q (w 0x17142fa88651572 0x47c21986050c02 0x57c00b44c390da 0x23641e784c28a2f) (w 0x1b243e680210682 0x9d42a7816b0882 0x12841a6416b8102 0x9d622d845f0962)))))) (q (q (q (q (q (w 0x253a0b5c8dd02d5 0xd4c37084190062 0x5aa258c50d091e 0x108c3fc416b88d2) (w 0x25322a7c7ff0987 0xb7c2a747cd81da 0x204231816b0102 0x1fbe417816e8fa7)) (q (w 0x9d23ffc4d3063d 0x5ac3e984690846 0x1732040c2df0102 0x266c0b7416b823a) (w 0x14ec2be833e84eb 0x2060408337066a 0x1914468848b0dd1 0x255c2b6863b079e))) (q (q (w 0x14ee389871b0e2a 0x18f443e8853146d 0x2064269831b0bb6 0x1e3c2ed45cd8882) (w 0x1a0c42c82c90636 0x20c27646458f06 0xc742ed878f0226 0x2b52276c645046e)) (q (w 0x176e354877f10aa 0x1ca439385950d29 0x173413c85db09da 0x20429d89c30036) (w 0x2b344c984690882 0xfde1fb8a5089db 0x2b9451b44ed89da 0x46448b459590fa)))) (q (q (q (w 0x17222cac4410b2a 0x3b415b8419095a 0x1094234859504f2 0x2b34040853b09da) (w 0x107c39c44ed8882 0x11a427683f10d6e 0xae44cd44ed88ca 0xc7418d886d045e)) (q (w 0x178c4c98a390036 0x1c8c3b4839b0c86 0x2b340b087630882 0x119427687230d36) (w 0x1c640358a8a8737 0x13b61cd84690102 0x2ae448b891b1175 0x11a42208ae710fa))) (q (q (w 0x13b61cd84ed159a 0x11a4276806b10d9 0x2ab21cdc4650736 0x1ca43298379077a) (w 0x1ee2232c7910e4e 0x290432844ed8bfa 0x14ee38986930e2a 0x241a2caca4d132d)) (q (w 0x7d43f345cd81d6 0x3b44f184bf110a 0x6e415b83d501de 0x24822edc2790376) (w 0x176c43645fd837a 0x6fc078888c8bb7 0x11844f488d88c8b 0xf3c354c46908ba))))) (q (q (q (q (w 0x1c4c38d87150ada 0x1ba239cc4410e22 0x10c455d860110ca 0x122c43e8a3706f2) (w 0x1dba3bfc3cf0882 0x270a2b6c76b0ada 0xc64232478f88d2 0x20c10e87a50bb2)) (q (w 0x29140eb884b0f22 0x3c0ef89e50572 0xbec0a3816f05da 0x191414b812505ee) (w 0x1aa41a985390efe 0x1e3c234849b123a 0x206426987fc852f 0xba4032811100e6))) (q (q (w 0x67c4d7814d0296 0x242c01881250382 0x1e4425a864d0356 0x121c4cc836906d6) (w 0x11743c7816f028e 0x24741a98419052e 0x21f42b6846913d2 0xa5c46883cf0882)) (q (w 0x14dc461406588ba 0x19614b8065028f 0x1ce20a6c1210321 0xe141cd808100ca) (w 0x4940a64065959a 0x196c0238372829b 0x2af41da83bd098e 0x8dc17b82fb0b0e)))) (q (q (q (w 0x24741a985db0dba 0x1da43af844113d2 0x1c3c3b187610e46 0x2b341cd808100ca) (w 0x19651786fa808f 0x11a401082f31569 0x11e023839b0102 0x11a0e0c1f50319)) (q (w 0xfec52540478d1e 0x20455a429787e2 0xda636284b085d3 0xe1634a88950e4d) (w 0xe6e3508a3f0ef1 0x20c0b082a3106d 0x1a9c3968783046e 0xd4c20c80d50aba))) (q (q (w 0x2b3451787f90986 0x11c23489c302de 0x16b40b0860e87f7 0xf3c06a84310c0a) (w 0x130c1a988d90832 0x1bf437783790ff2 0xfec37b86fb0d22 0x11a422089c302de)) (q (w 0xfee023845b08be 0x119603b823f106d 0x127c4e183690699 0x1824477846908be) (w 0xda61fd8047091e 0x11c1b482ff05d1 0xba602382e905ea 0x23640b783cf09d9)))))))))) (w 0x26cc33982c91386 0x1c4c38c870706f2 0xda6566871508d2 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,133604085973038),(14,117660630597718),(16,14899749047),(19,6678473543791827665040),(29,8412715217688131215505),(32,65289410570967669760229511),(35,9298253509369731408066),(39,13355929156955920621615),(47,963872585375948886),(50,1876150),(53,138553364848823),(62,508947441568129041),(64,1094496220117393467),(69,11678122127),(70,8781713157805590659276),(74,1360184405452513294),(76,9335016373882610393174),(78,963856087936147489),(79,1982551),(90,1085463727195668523),(91,534854176828936409132123234440),(92,116560246309013),(99,116010826260627),(112,2028466291749516060052333485285386),(130,238048629882912),(141,13577348635934797013040),(151,914332989407846546),(153,1950094375933706257),(154,4612194984013112664081),(163,1094498969097560247),(166,1022419930287661190),(168,32342123342418309883805710),(180,129361814882671981582614554),(181,124830593980743725642899485),(182,5756068733877083111441),(183,1425454),(184,8412715203391997026449),(185,7896075755043331186774),(187,8375821726793006899350),(194,1324087979945549830),(195,282280554095039643588122443794),(196,23757471843),(197,7158165463545855164550),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,4908907690938239937623378380406934),(202,8194885798074113179568816372596768),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,999917329071677587),(219,623993719630873345601433862279),(220,968374537145409671),(224,7158178969948368552070),(226,1071986469458493483),(230,7969817691493806317718),(240,589328374371474593181169139854),(241,14631485530),(249,2434178864865468816020628893401122),(253,37783101309053012942479389),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(259,1026919682966642856),(264,12885614656),(267,138554573168781),(269,747789234827411408859177549871),(274,626471110534501579180253347979),(286,11806461178465904492561),(288,7896075754493575372886),(295,8892199938872944361518),(297,15052930518249933774854),(300,869295344739156113),(301,1085473625350676640),(302,8892294512816187121750),(304,76169411027718040785748122),(305,72542670448848202592682128),(306,1080969475564880016),(307,684627416971264024),(310,8043744303020015943879),(311,8412557571359201657000),(314,873799495061995566),(319,837769598330101906),(320,1089973376754573478),(321,86749393476678925450698778),(322,1288079525166833696),(324,114859759342597481028821024),(327,981902380739747986),(331,1094496219781619895),(336,10588723864724345978906),(337,256735418551492640),(338,794777152332065934835735330830),(339,2398324453953180532750),(350,1139543212648169673),(351,864791194214334521),(355,121510666264714),(357,36269877760486248263516184),(363,869296444452053046),(368,8191340775807120760979),(371,129207314825421),(372,8966113035201688387766),(394,1771099121151471960081),(400,4503227304867550172907321269731414),(412,8412701692593316274330),(413,1085489569477165209),(415,16913424579),(421,1139544311757291734),(424,1468220762355195910),(428,117661167575174),(434,515043206896254624415253381260),(435,1094495120404390089),(436,181855564580380741431947667640529737098951063407124538),(438,1094502817254269129),(448,176473763954702),(450,579413972580698003048348516366),(451,119860459298954),(452,8634076146023963771018),(453,128657491845258),(454,999917328870596743),(455,7896048723000072126550),(456,1360145915297792047),(457,13429788193594314203180),(458,12282405030),(461,4868357707966804427194922596220942),(470,1504261105521393734),(481,3357573160184586780704),(484,869295345208918169),(489,12765664863547799822362),(490,1094477526137757862),(491,12470512451469814947858),(493,8191327264458348347539),(494,8966171584196203208917),(499,16242262243),(500,1089990970819895442),(503,133605831155925),(505,133605831123122),(507,105563586494497),(510,14832279698),(518,120960977551387),(519,1053937981860438159),(522,67103352950441143818174599),(532,72846193346999095907319961),(543,708167595791297950662873440288),(552,35737282199569),(553,8412710713539151020189),(554,9335079443522806939842),(555,8191327264457543311495),(562,4169256925422610989073),(571,109412398870107955571154991),(572,4169450593403546238990),(576,8781695138456325701800),(582,100616656593031),(584,138554908508345),(585,16443400371),(586,68916963040790872784912544),(587,72846377841457033391915177),(588,8966117537701804040339),(594,1094502817254269082),(599,1292591923034808367),(604,1017936125694886031),(606,8929061901822569136274),(607,76171292595615206279823494),(608,8781483441235420299406),(609,9335079443522672844994),(612,68916963040788673559994503),(613,131957033337000),(617,100065759207481),(618,13356005721448724906026),(619,3947868970543292301326),(620,100616656593046),(628,1288077325338148889),(629,8781474434036165386382),(631,8855491103808745300143),(634,1085496717980573866),(639,1135039063399415980),(640,1080994218401956012),(641,1135037413930401964),(642,1135039063399170220),(650,1292591923034980366),(651,5387097863744825597981),(652,13577366650333239771216),(653,13577312604388730609711),(655,111229956946528963087958064),(667,2007261),(669,72544183090859548814827578),(674,16241590296),(676,76473598089726430331551910),(677,8781695138458473472194),(678,1080985970856861853),(679,626464461036791435936203751580),(680,1139544311555612853),(682,14942159955973048975366),(683,138554908508340),(690,1801505829296980022),(696,1139544310817661106),(706,14351864145614343323654),(708,14794739135668052885538),(709,3449113),(710,15089887040847405711394),(711,202864257859632),(712,3514655),(713,3547451),(714,67103352950441142543343768),(716,3481873),(717,17833426938439130822189073),(718,2351385),(719,104580717454782197068726298),(721,3383583),(725,62870046276201970373058696),(726,3547423),(727,14942313105852063088706),(728,80273610948675),(729,1089951383434608754),(730,1080962878159519856),(731,133606032556210),(732,702641815480746012),(734,2398292928205697581070),(735,1139532766213963936),(736,3481903),(738,3547439),(739,1026940026280878283),(740,9298253512116161364118),(741,963869287847886934),(742,999917878961709191),(743,1026919682631098536),(745,534854176644378894203255701640),(746,37783101309053561691562010),(747,98967590600824),(750,1026942225639678146),(752,842270998598467723),(753,3547457),(754,1053941280395296874),(755,233651187531790),(756,391845605993062425),(757,8043735295270199910538),(758,15052993570294320398402),(760,37783101309053013345042446),(762,3481935),(763,3514703),(766,1071953480082661511),(767,3394610782212584636438),(769,3514715),(771,190770636734478),(772,8966180598542350631106),(774,157240296472602),(775,157233317150742),(776,157233317150746),(777,199565722976288),(778,2973999),(779,8892402600856377237646),(781,94909310753740082540666906),(782,9335137998015013798062),(784,1139541005906608234),(785,102266997989527),(786,71939794188743398882230475),(787,71939720181062681064751242),(788,1085496718383546573),(789,1026919683100868776),(791,8966117539901095518355),(792,1558304301049856026),(793,157784281120800),(794,3948017612971300880406),(795,8154433759264942268552),(796,8633918497494601515146),(798,3416445),(799,1053958323832209555),(802,1094492919501873287),(805,190767415115790),(815,869290946692645017),(816,71939720181063231424790694),(822,106115020226720),(838,76473450479742294387491010),(839,1925335),(853,292764764252356630),(854,601707171482019217629267410998),(856,819735405792378934),(857,837768498281513018),(858,864771402066083904),(859,133605831188693),(860,360328654267564046),(861,1089970077414260850),(862,1135006073687965820),(863,981864992377716826),(864,333304857480085518),(866,133606435135689),(868,1974494),(870,9298253519816232632522),(871,14362820666),(873,1089950282311655439),(876,999917878961037335),(879,55617339620467223910809632),(880,130857051955366),(881,1067475172176052429),(882,101167351931015),(884,13356005721448725102683),(885,9003105606939157643476),(890,117659959230487),(923,4612194984015327617050),(928,1288077323928805393),(940,292759817121169425),(955,999917878022185105),(964,133605830647955),(966,1094495120471548102),(967,1761455),(968,1080969473349263407),(969,71939757254709658328088714),(970,2629919),(971,9335147007963584700620),(972,157784281055264),(973,1288079525166710806),(974,1292568830941724704),(975,9335151511563212128460),(976,133606435258566),(977,65289927079803932852248712),(978,3383599),(979,100617260703894),(980,1558314196654506013),(981,8855509137451392762054),(982,8966117539901095993546),(983,1292583126337929242),(984,626466576841461225469628711106),(985,8634076146574324023435),(986,1058448728514674830),(987,481935191867514912),(988,11806425149669892284448),(989,1292559484488859662),(990,8892357585203753402528),(991,130857723322563),(992,1288079525166628878),(993,1288079525166710798),(994,183623408468015),(995,1491031),(996,1753270),(997,1080956830509563958),(998,968375087236767897),(999,589330187723269991831885389990),(1000,8966117539901095764115),(1002,1771099123350495248398),(1003,1094495120404332698),(1004,176475576025114),(1005,1139543212648366288),(1006,8412710713540292042946),(1007,127558516924591),(1008,292760366205812750),(1009,963850593868234838),(1010,55314591967526261657600136),(1011,1022418831984132266),(1012,2951812344557387202574),(1013,596759038692839532856132255920),(1014,3383643),(1015,127556637876270),(1016,3416379),(1017,2580767),(1018,76169447916704787734986908),(1019,1818670),(1020,1139536064882999490),(1021,1071957328440713386),(1023,11806735945873540644896),(1024,107214867234971),(1025,122060556427459),(1026,16980418780),(1027,76472638741927261550166176),(1028,16913186940),(1029,117660630564928),(1030,100617260753046),(1031,14564114585),(1032,65289853522512868277403784),(1033,122060287959235),(1034,8670811988390934077609),(1035,122060220686486),(1036,12886392896),(1037,133055269830720),(1038,133606502391978),(1039,2398292928205429145614),(1040,1071957328440713358),(1041,3383631),(1042,3416411),(1043,2744607),(1044,132507124932816),(1045,132504440135849),(1046,1876182),(1048,8929224050653896777929),(1049,100617059385486),(1050,15973507238),(1051,2398328957551801188366),(1053,8412544060560386654376),(1054,8929224050653963935945),(1055,579412159856177469099264663578),(1056,3481969),(1057,130857655943341),(1058,8191345281055344517259),(1059,11806208971939372072977),(1060,19647110820272602746191886),(1061,6494024117452704669832),(1062,1135009373095297180),(1063,2398342472749937852442),(1064,66497229585940075653529739),(1067,122060489121946),(1069,1080988167665213608),(1070,1139536062601035930),(1071,1071985919098216587),(1072,8929296112644034846889),(1073,1085498367919128721),(1074,3481963),(1075,3948044625223216349210),(1076,139104060407989),(1077,130853629173902),(1078,14631223386),(1080,3416427),(1081,101167352119471),(1082,1080943079768596527),(1083,1711436585461702748),(1084,14564253847),(1085,13577366650333239574576),(1086,16912924796),(1087,14362476560),(1088,1026940026482163906),(1089,864793395117564060),(1090,105565532823704),(1091,1026942225773822146),(1092,68916963040791419587575953),(1093,1085492868750647490),(1094,1094477526070509718),(1095,122060287877280),(1096,1094477526070542490),(1097,122060556279968),(1098,3948017612969488916494),(1099,4612172457219889520669),(1100,8966117539351138853014),(1101,819734300642893839),(1102,999919527894032538),(1103,98416760938634),(1104,1288077324331466777),(1105,1094498968359362743),(1106,828762948898070675),(1107,2398342469449792233486),(1108,999920077314203793),(1109,130855911104678),(1110,134156727967954),(1111,157783878352922),(1113,8634076146574324023500),(1114,132506319511753),(1115,13356005721448725102666),(1116,1026940025743884441),(1117,1558304301117038621),(1119,85772108693537),(1120,1062978719843737770),(1121,1099011914909311159),(1122,900812295659192457),(1123,1288077324331458574),(1124,1094503917638303944),(1125,101167352037427),(1126,999917878962176135),(1127,896317493198766215),(1128,1135040711928479954),(1129,9298253517066983866578),(1130,1288077325875019802),(1131,2974031),(1132,601705962445645255844908597442),(1133,579421831926925258075603853344),(1134,1925342),(1135,1558296054712582203),(1136,1071980968544755881),(1137,8781695138458473398466),(1138,1085498367919390893),(1139,1711436585998581817),(1140,133606502392010),(1141,131957033476273),(1142,139104530301141),(1144,157232310468625),(1145,101167352135815),(1146,918831641232777354),(1147,1558314197728321565),(1148,68916963045298321239572630),(1149,8966198612941329727686),(1150,360328654267564049),(1151,122059549286545),(1152,508947441970790417),(1153,601707776055753623271053623500),(1154,16913440980),(1155,999917878961684615),(1156,72846193346999097115558048),(1158,12214755382),(1159,118210788794518),(1160,68916815340722098231640220),(1161,133606435012778),(1163,12215091228),(1164,981902378725490711),(1166,1026942224498704541),(1167,819754099772031030),(1169,4612167953617443332110),(1170,133606435135701),(1171,8892402596458196713614),(1172,8892402596457726746766),(1173,1071984269831037097),(1174,4503237206271727726765457439613066),(1175,1630361895557619754),(1176,8670987650769452613770),(1177,869291496448458905),(1178,869294794916208694),(1179,596758433233548811791408177292),(1180,3394610777814538207261),(1181,1288079523354746894),(1182,626466576841461225469494444186),(1183,111230030661435568656228406),(1184,68916963058810219499421850),(1185,873796744135131270),(1186,8966135548799832473746),(1187,1094498968963571890),(1188,1094498968963571893),(1189,73450582456316567458594962),(1190,101167352111254),(1191,8781668101465398689926),(1192,1441187618107924497),(1193,32644945066125572801159182),(1196,9298240007917839073450),(1197,130857051480199),(1198,8966144560948835467414),(1199,999917878962102422),(1200,8191327264456066646163),(1201,1071980967269425287),(1202,1071985919098724522),(1203,133603750527158),(1204,176482018394126),(1205,10552519480646496862222),(1206,1089973376754573481),(1207,79172890533913),(1208,96768768688270),(1209,71939498793112749145948328),(1210,534854175943384603354314457224),(1211,864790096045736000),(1212,76473450493254742402875596),(1213,1085464278964977830),(1214,5111763979158802898717744915906731),(1215,8966189605741135184006),(1216,1094505567106941094),(1217,1094505567107219622),(1218,1071958427885191337),(1219,995415378779332754),(1220,1139539913509036205),(1221,72846562326920965626806448),(1222,1504261105521393678),(1223,129208187142310),(1224,8781708649256550097071),(1226,122609775304850),(1227,67103352950441142543122578),(1228,1026937277300359313),(1229,873799495061995695),(1230,67404772608979124358602918),(1231,1085496717980590253),(1233,8781704123665549222057),(1234,226503757791264),(1235,132506990543024),(1236,8634067138824709439682),(1237,131957033476281),(1238,596759038655833440422230089894),(1239,1135040711928217778),(1240,131957033410728),(1242,869295345141883040),(1243,131955691233424),(1244,1071953480082833547),(1245,1071957328440713389),(1246,941344690761965702),(1247,1071984816164249742),(1248,8375632554165831827623),(1249,1818799),(1250,12282405014),(1251,71032620132100024831377546),(1252,130857656164570),(1253,1089988769648836776),(1254,1085468127322824877),(1255,101167351849095),(1256,1080994767620604070),(1257,71939794188743396533059756),(1258,15704342615),(1259,1099011915781652647),(1260,101167352135855),(1261,120960977551514),(1262,71939498851665591682850984),(1263,623994323982625245332490280986),(1264,1949911),(1265,9298253512116429856951),(1266,1094477526137757865),(1268,8412710712440646025373),(1269,134156727894211),(1270,124806650757288),(1271,1026919682631073959),(1272,1089950282312196177),(1273,981870489063325789),(1274,1099011914909573335),(1275,1094495120471548039),(1276,8191345281055143190685),(1277,68915671624569631903293594),(1278,1094477526137757831),(1280,1071952930192801931),(1281,828762948696760467),(1282,8670987630975357599883),(1284,73450914515723742782759046),(1285,8781668110261558829190),(1286,292764765258956817),(1287,1094495120404078731),(1288,810742502202212376),(1289,6491118844266153468700924303376398),(1290,999917878961627271),(1291,119857236893723),(1292,10552519480646496944142),(1294,85771571175457),(1295,117657945169943),(1296,1491059),(1297,1982646),(1298,15973810371),(1299,14630674522),(1300,837755298705260571),(1301,963872585039691799),(1302,100953939833753197487767566),(1304,810742502202146832),(1305,12483190842),(1306,27505239328232134907527185),(1307,15704965226),(1308,1441214007527989280),(1309,1558296054712647739),(1310,539799888888433463293682827278),(1312,508965587872096273),(1313,1914091971288039472),(1314,8855301948225745174700),(1315,995414824928854044),(1316,837769598330101899),(1317,1099011913835569335),(1319,3394610777814538207258),(1321,10551947470166701637649),(1322,32342123247851515010088977),(1323,7896017208799139078230),(1324,1067478468093370536),(1325,999916770792316961),(1326,1657386792259166225),(1327,8966135553199758000274),(1328,963876434404941910),(1329,265735469504053262),(1330,16175055023),(1331,72845455256526777952116878),(1332,508942494168465425),(1333,601704753445912548736354107530),(1334,3948017612971300962333),(1335,120960977617050),(1336,999920075770429593),(1337,9664618512),(1338,1139528366422294614),(1339,16241524752),(1340,1103507265045233832),(1341,66498483964537087903039633),(1342,16242098262),(1344,62871559003799853940744332),(1345,963872036626956374),(1346,1053944579064004651),(1347,1094492919233421465),(1348,1139544312159592629),(1350,36835787227150),(1351,124259780731049),(1352,1982678),(1353,7896048731247281938518),(1354,810742502202245148),(1355,139099496489018),(1356,8707921672963121168558),(1357,8966198612941329768646),(1358,117660630065216),(1359,14362869824),(1360,1288061931168702478),(1361,15705227370),(1362,708172432675303137889025908768),(1363,73450656238788712510881960),(1364,16309305525),(1365,11585609222867454459951),(1367,166029477404714),(1368,16309379253),(1369,172634801659930),(1370,12483739706),(1371,15772442838),(1373,16107618416),(1374,981883686357368922),(1375,10201260055),(1376,10201260056),(1377,16107880560),(1378,107215268880409),(1379,117659825176744),(1380,119859250659355),(1381,819735405792379001),(1382,1974487),(1383,8560262142083443261511),(1384,157240296595488),(1385,481935743770910767),(1387,14362574876),(1388,3948017612969488891918),(1390,76473450479738993033724076),(1391,8965959893569615552647),(1392,1425423),(1393,1135040711928520914),(1398,1022435325195247754),(1399,16242311280),(1401,599230081260125701595305427030),(1404,16107069552),(1405,172629432950834),(1409,981886983817609243),(1414,10552519480646496944150),(1419,128657222738026),(1429,747788929053632133517843759151),(1434,68916963009263475698696345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda423487770a75 0x116c2a787f9159a 0x11c388844108be 0x11c23180810e1e) (w 0xde4303843086d3 0xe6e1cd872687f7 0x1e441cd83fb1479 0xdcc1da89990106)) (q (w 0xfdc17c89ed03ae 0x35407682b9110a 0x10641e783d502de 0xd4c46c84ab0946) (w 0x144428487f90986 0x110422f81470936 0xba42c18297008e 0xda417f846906d2))) (q (q (w 0x11e23488dd008e 0xba402384690041 0x544518aca808f 0xcdc19a800b0022) (w 0x204023870b0e92 0x15742b08786808f 0x24744f4883c8103 0x6e4077818c828f)) (q (w 0x9ac427418d856e 0x6ec4a682b70572 0xa5e08e84d68373 0x222a174c33713d5) (w 0x24e21b4c3370936 0x2254349439b888e 0x215a1fdc70f0e26 0x148c04644319002)))) (q (q (q (w 0x1e6c51444a3877e 0x1dc0ab44b182a6 0x1dec11c8b2a896b 0x144428687810dce) (w 0x1dea048c0910a12 0x1e02261c4cf131e 0xa943dc44cf8d92 0x20c11b82a3046e)) (q (w 0xa9636c83b08547 0x1f821f8c3f111f1 0x51a276c077047e 0x1d143b88147889e) (w 0x8bc13a453b88d2 0xc7451c831b0572 0x153e06a84b484eb 0x16cc0c680ef12c1))) (q (q (w 0x1c043a289b9044e 0x1b4c10f456d8102 0x1c040d581bb0dce 0xd3c26145878102) (w 0x1b4c10e83b1075e 0x297428e84bb0b0e 0x177c3d288231082 0x198c11f89f10bb2)) (q (w 0x612261c6c90f02 0x16ec442826f0386 0x6ac2aa82b5056e 0x55410f821d00a2) (w 0x35c06c85a30f4a 0xc7c50685d901aa 0x161e0b38075046a 0x744470881507cd))))) (q (q (q (q (w 0x253415b888504de 0x20da2edc1bb0a22 0x7d4117883300e6 0x3c407785b31372) (w 0x14440dd85db01aa 0x1a14164858702de 0x1e1c36387430ee2 0x11a4010872b02ce)) (q (w 0x161e04087011522 0xb3c16a820d0d75 0x14440dd894d0ada 0x3b42348425120e) (w 0x16ce54880810e02 0x1b9c11a84c30639 0x29dc0b385870b66 0x2a4423480210e56))) (q (q (w 0x5a2261c0810e02 0x1a9408b88f10b22 0x1cac0b3817501da 0x1c0454884690042) (w 0x19822d9c7170102 0x266c0dd88dd110a 0xc7c423822f02de 0x168c2e085d90122)) (q (w 0x1c5c0b387450b52 0x8439586850592 0x2043808a9108d2 0x22426040918f0e) (w 0xa2c003800d05ba 0x6ec4a682b7097a 0x6ac0c944c18a22 0x176408987a5043e)))) (q (q (q (w 0x294c42381550eca 0x13043738075046a 0xb2438b81670ee2 0x11a4010872b0d0a) (w 0x1e1c04087011522 0x2442a78a770122 0x59c26185b30123 0x11a4010872b14ee)) (q (w 0x64e04087011522 0xe0608b838112a1 0x109424183f1082d 0x2421f8c46901da) (w 0x1cac53b81670b0e 0x1c0454884690042 0x1dc40c983f10102 0x24604087011522))) (q (q (w 0x2a443b8817d07e1 0x64e04880810e02 0x843958237099d 0x20438081bb0dce) (w 0x21221f8ca9108d2 0xb240b283f10106 0x8439581930d0a 0x6ac3c38a9108d2)) (q (w 0x20438081bb0dce 0x13065668a9087e3 0x2440bc853b0909 0x257a261ca9108d2) (w 0x3543b288870846 0x1d143b881571276 0x1fda267ca9108d2 0x1cac16481650f72)))))) (q (q (q (q (q (w 0x1c0454884690042 0xd4229dc7870102 0xebc1d983518772 0xc21e85ef06ea) (w 0x2c408a80d90eca 0x55c49d84cf0226 0x17642d1882302aa 0x1d0c26186a50a76)) (q (w 0x1a140b2809f0d8e 0x11a4010872b0326 0x1e0404087011522 0xa940ab41158982) (w 0x15b221ec5a31046 0x17643dc816f0a22 0x26c20f8a15087a 0x1e0408a83b51332))) (q (q (w 0x1d143b880730982 0x1a1416481650122 0x11a4010872b0326 0x1e1c04087011522) (w 0x1444115409b87e2 0xc7c3dc822f02de 0x266420f843d0bb2 0x130408a8781076a)) (q (w 0x59404887450ee2 0x1cac0c986850592 0x1c0454884690042 0x26c1f887870102) (w 0x2bcc138818c822b 0xf9c3da81f915da 0x94412189d10d76 0x144427588330456)))) (q (q (q (w 0x26c08a808302de 0x204380874507e2 0x2445488469013e 0x24607783da8103) (w 0x249a04dc0830761 0x4a44fd41158a16 0x9c63dd81568327 0xf6e002800d01e9)) (q (w 0x2c400f80510005 0x183c0aa821f043a 0x14604185a30f4a 0x284a1f8c4fd11c9) (w 0x53a21ec5e30b8a 0x40608081030b56 0x40e0be88b90911 0x10da260c1630ce9))) (q (q (w 0x3449644c3904a 0xd1c2628628899f 0x125e24b868c8a77 0x153e10682130155) (w 0x13a215fc4d3057d 0x204c39944e982ca 0x161e00683868adb 0x1ae211dc23b0b19)) (q (w 0x10e449e83750226 0xdd408986c08b1b 0x16ae4018439127a 0x16ce08f87af0f85) (w 0x11fc2edc3b5075d 0x2b642d484410bea 0x1c3a303c37902aa 0x1222314cb0d0962))))) (q (q (q (q (w 0x2ac0228107123a 0x15e4375410780da 0x11a4233860908b6 0x12445254609891e) (w 0x2aa40d8800e8c9b 0x24c402e8a0510d6 0x119c2c0848f1226 0x26fc259466383ee)) (q (w 0x12e62c089d10972 0x29aa342c1651141 0x54a352c2791406 0x119c0f14405880a) (w 0x11a454846a988d2 0xa6c146853e8d8f 0xbcc41689108da7 0x1aea36cc46908ce))) (q (q (w 0x172c55386bb8abe 0xd1424e88e28dbb 0x6a64f681a90dba 0x192433480dd0969) (w 0x1b760ad818102fe 0x5bc041828302b1 0xac406a811913b2 0xc0434c844704e6)) (q (w 0x29d43ae4283859a 0x5ba141c19f0506 0xa0c53e42cd8376 0xbcc0e482808507) (w 0x5ec18283250b96 0x1b9e49989dc8503 0x25ec1d481f70a05 0x172c02181cf0156)))) (q (q (q (w 0x58434c82f705fe 0x1d4c10a86e70e42 0x944297852d02b6 0xf243e445038a16) (w 0xf2c28143c9803a 0xf26128815b0792 0xc944c281d912f9 0x1c844ee82f105ea)) (q (w 0x142c0ad875302ca 0xf261e4867b04a2 0x743e489bb049d 0x86428582510792) (w 0x57433d43c982b6 0x1a6419282d30a07 0x743e4805f04be 0xb6428146e782b6))) (q (q (w 0xc9417985cb0d32 0x56c12f82f10cda 0x59439042d98dce 0x764541450385b2) (w 0x16041e581070a5e 0x56c3a9873314b6 0x140c33d82d90e42 0x27616c8721013a)) (q (w 0xb64083c1610e41 0x2ac0218a928e03 0x2474081471780d2 0x29c05483a9008a) (w 0x23c10a87168e73 0x1d0e39987530e72 0x2ac08783a91171 0x1ce43a180390056))))))) (q (q (q (q (q (q (w 0x296c2c083cb0a5a 0x19ec04e87010d32 0x56c3a987330a06 0xb6439086e70792) (w 0x27417b825c813b 0x1c0434c409d8dce 0xa0c3a7409d813a 0x1ac16984670fea)) (q (w 0x1f240ad815d0cf6 0x56c02f80990d32 0x96417785ca80bf 0x1f240ad805f05e2) (w 0x1f22035c10700bf 0x10c04cc11105aa 0x740ad82f70b96 0x41e035869900be))) (q (q (w 0x9762368a7b1171 0x1f8c06482fb020d 0x1ac34c81650cf6 0x41e02f801d0e42) (w 0x24742378a571501 0x1d4c399814f05ee 0x1d4c12e81068507 0x1f8c0648a5b0e66)) (q (w 0x17c39081650cf6 0x41e0ad806b0d32 0x11438b8a450221 0x53c141891d08de) (w 0x56c3a9873304ba 0x1a40b2867b013a 0x74035869905f6 0xa0e02f872114b6)))) (q (q (q (w 0x122408082b50f91 0x7241248a450296 0x3344cc85cb0e2e 0x1a417d8283019e) (w 0x56c3a98733020e 0x1ac34c801d013a 0x17c39081650cf6 0x40647584b6819b)) (q (w 0x296c2c0809d0912 0x28c055802d005e 0x19ec06789990072 0x1a6402f872102ca) (w 0x56c3a9873300d6 0x33400383fd019a 0x1bc0a48102820f 0x1ccc0678999020e))) (q (q (w 0x19ec03586990ea6 0x41e02f872102ca 0x172c141c1d9096d 0x42c14980310066) (w 0x41c17d825d0222 0x160433d80cd0072 0x1d4c3998a5b02ca 0x17c390801d02b6)) (q (w 0x147a066c06b0d32 0x20c0ac85a91082 0xbdc0f04107846e 0xcc015810702de) (w 0x44408580d50062 0x56c3a983b508e6 0x2742c081130eae 0x59433d803914b6))))) (q (q (q (q (w 0x1a64066838f0e42 0x41e02f801d00d6 0xac17d8a450211 0x1bc05180ab010e) (w 0x1d4c39981070206 0x19ec01c809d02b6 0x3341c7872102ca 0x17c00e806b0d32)) (q (w 0x42c01580a2820f 0x41c523846f028a 0x19ec01c8a5b02b6 0x3341c7872102ca) (w 0x17c00e806b0d32 0xbc0168100820f 0x266405180ab0912 0x41c067813d0282))) (q (q (w 0x5942c0867b0072 0x1ccc066838f14b6 0x7404e815b0ea6 0x1ac34c805f0e42) (w 0x1ae01087c880bf 0x1c843e4848d14c1 0x27602f865902ce 0x196404e815f0d31)) (q (w 0x58c33d409d80be 0x27602f8659013a 0xa0426b8a090ea9 0x1f2408f82d314c2) (w 0x1b6c11782f30e1a 0x19ec120830102e6 0x57c0b180770d32 0x196403584670e9e)))) (q (q (q (w 0x10a2035c09d00be 0x1c8204ec33b123a 0x17c32c806b02ce 0xfc07487e480bf) (w 0x1ae0178358807f 0x1fe4066c42b0eed 0x224c1a641018076 0x41e0c088a907ba)) (q (w 0x1aa04ec1750139 0x2704415822b1156 0x24fc377410992e6 0x50608b8a62827b) (w 0x7120a2c8870905 0x5ce2bb82e509ca 0x2bc0a9859d01f5 0x24c2057c3d70166))) (q (q (w 0x4bc21d40b3891e 0x58418d40fb8872 0xbe417e85b4825f 0x261410685b4838b) (w 0x9062888293044e 0x9760dd888d15dd 0xa0616782d50b69 0x1cc16cc63302ad)) (q (w 0x3543b7851103c2 0x1ca434181650572 0x16d412e82ab05a2 0x902140c2930502) (w 0x974155828103d6 0x2bba120c1bb055e 0xf52120c24104f2 0x237c349425d8376)))))) (q (q (q (q (q (w 0x58435342818d36 0xe3e2ad833b8e5a 0x12121e4c3cf086d 0xe221ebc5f50bb6) (w 0x4ae006812b0c7e 0x18aa1c4c16709d9 0x143c4c843fd848a 0x10ae3c88aae8853)) (q (w 0x1cba276c23710f5 0x1f12281c785046e 0x1c8228fc60f104e 0x7dc460459d88d2) (w 0x26743df82008b6b 0x6bc16889b9044e 0x2082123c581048e 0xe6a2edc24d00e6))) (q (q (w 0x137c26e81df06ea 0x10143d4439b8b02 0x10163f685a30232 0xfb40f944df8bb2) (w 0x4e42ba82890462 0x266c2d0863b02de 0x1b2c3a48119080a 0x157c2b187030ee6)) (q (w 0x8bc15c84470ab6 0x1cb418d831d038e 0x18320f9c55b09be 0xbec35342898b46) (w 0xec21f6c1f30ab6 0x1dc32743b1877a 0xf5414981e0880b 0x137e24d85110376)))) (q (q (q (w 0x297c1f98491018d 0x15d613c88c31146 0x27a26fc4df013d 0xbdc353460d891e) (w 0x2a9a31fc1b50b9e 0x22341ca83db05aa 0x18e4448863f07aa 0x27c13c855b0802)) (q (w 0xae406a86aa8c73 0x1b6e1ea888d0d37 0x1b9e0df814d0d4d 0x183431c81130db6) (w 0x27c2ad807309be 0x156c37344df8936 0x100404f856f0aea 0x183604f81130db6))) (q (q (w 0x223415c80d505b1 0xa4c2e742d987aa 0x18fc16c46398396 0x126c26f860d1122) (w 0x10041f687c70aea 0x15bc217855b013e 0x22da16cc21103e6 0x14d415b43ed86ea)) (q (w 0x156c16c8718885f 0x137e40e877c85b3 0x6be4b981af0cc1 0xc563288a2b0629) (w 0x19a434c8075118d 0x72413145358c92 0x2a8429a460d864a 0x14d610f85c30b22))))) (q (q (q (q (w 0x18fe32c8a550ea9 0xce01a80331119 0x16da330c02d15bd 0x2244104863913da) (w 0xadc14981cb04f2 0xbb22dbc2790562 0x2114031879f0926 0x4b42268a6f13b6)) (q (w 0x18462d186108927 0x3d231cc49f14b1 0x5da1f2c3e507be 0x194a0bbc94707be) (w 0x1b6e50e869502be 0x1eb2170c46b05c1 0x14344c146e788d6 0x7c60f884f48e03))) (q (q (w 0x229238bc3470f2d 0x14442fe4739859e 0x16fe23385be8bfb 0xd2a3a1c5111255) (w 0x111c536434b8936 0x13261a084c88e8b 0x91a2dac2150b69 0x68424b4247833a)) (q (w 0x152e512854a892f 0xe0224ac4690929 0x11a4444438182c2 0x1d9628589ac8ebb) (w 0x18fa251c5210945 0x22fc29a452180be 0x115622a858c8a6b 0x1192264c3450991)))) (q (q (q (w 0x141c4bc446582ce 0x163623589028a0f 0x552083c467020d 0x18fe03a82350f32) (w 0x17823bbc4671385 0x5ec24145e1825a 0x1dfe23380208ef7 0x11a40bd86dd0d31)) (q (w 0x1b3a36ec15b1276 0x2a4424781731146 0x10d41e783751546 0x111c08c88f70f52) (w 0x209431e880915ae 0x1dc36e85a50fe2 0x5ec3bf81e310fe 0x8423485810302))) (q (q (w 0x1d9c47b877c82e7 0x16ba21ac78b0d4e 0xe4a221c4450886 0x110a102c4d1040a) (w 0xde456c88fd0776 0x123c4b643938232 0xc8c41d824713a6 0x20142c082f5060e)) (q (w 0x91e010817308e2 0x282424789630569 0x1dfc55382d1036a 0x11c440284690b02) (w 0x5cc12384f90042 0xc0c01084691522 0x814497424782e6 0x182c30f88710312)))))))) (q (q (q (q (q (q (q (w 0xde41c985a511fa 0x1a643aa86dd0232 0x1cc43a786590ea2 0x5ec0ad877f0ab6) (w 0x11a40b9856f0302 0x144c29982470042 0x1b0420184c282e7 0x46449d83790b4a)) (q (w 0x1a9c3b3875b0efa 0x156c52087548313 0x78c561887f15ae 0x5ec23481890302) (w 0x91c0c4817302b6 0x56c0bd802108d2 0x842348a910efe 0x626234887e82e7))) (q (q (w 0x5cc102c0770042 0x1dc51841738302 0x842c085da848f 0xada102cae1040a) (w 0x27bc004862b01ea 0x160423488290026 0x19b41e5825b0042 0x5cc12f832505a6)) (q (w 0x84c10a893681eb 0x97c19282d301ea 0x269a07ac1730796 0x2732109c255042a) (w 0x210c551425584aa 0x10fa12fc37506f2 0xc8e2fc85ad1432 0xc8c1d7825f03c5)))) (q (q (q (w 0x5bc2c08469117e 0x84c1da82550042 0xc1c17887f505a6 0x8143bf81a3060a) (w 0xc52109c0f502e6 0xe5411781ab0a6a 0x8144268313064a 0x11a40b98213049e)) (q (w 0x95607a8021117e 0xbbc4f685751395 0x5cc12d877f04aa 0x95601084690426) (w 0x1b3a12fc2ef0db1 0x87c2e1859112d6 0xe5401381ab01aa 0xc94117825f0626))) (q (q (w 0x84234825505a6 0x3d412d82050efe 0x9e0b98213049e 0x8bc35982970bc9) (w 0x86419282f50c3a 0x7942f440f593da 0x8643598add0bca 0x11041eb425593da)) (q (w 0x11a417289390ba2 0x17942e5837903ca 0x1acc56e8255023a 0x3d41698a1105ea) (w 0xc0c55e89ed152a 0x96c102877f004e 0x5cc109824f0432 0x3d62348ac6804f))))) (q (q (q (q (w 0x9c180811d8042 0x9e109817304b6 0x84e4e389c9001d 0x18341ea86c70041) (w 0x4741688259136a 0x9c0b982ef05e2 0x1474272821a823b 0xef411c84770efa)) (q (w 0x156c43888410b82 0x16a4561887f0d9e 0x86e30781e30b4a 0x37410d816310fd) (w 0xdd4489421b9582 0x28d4127c90103be 0x17c11c811f0a42 0x1d3c32c87570e1a))) (q (q (w 0x18dc455848884ab 0x160425b887906b2 0x74c24682b508d2 0xc94131860d03aa) (w 0x5cc12a821b05a6 0x1dfc08e802708d2 0x6a210dc6c70432 0x16043bf8301060a)) (q (w 0x5cc4da81a988d2 0x13bc247885a84b7 0x5cc4da811d004e 0x2a4410d816f04bf) (w 0x26ec189421b88d2 0x1604126825b0cda 0x5cc10d811d0ade 0x86c12c81a8849b)))) (q (q (q (w 0x2541ca41a982e6 0x25610281730cda 0x155a102cb1713bd 0x5ac3668095068e) (w 0x190c31d83750b8a 0xe6c2728577112e 0x111c5698205091e 0x78c3678ad7142e)) (q (w 0x1dfc2b7802708d2 0x6a408e824d02de 0x84a04ac4691522 0xc0c404416b8b02) (w 0x2a9a0d4c09508d2 0x5cc3bf8259060e 0x1df20b9c4690696 0x95443f855b1482))) (q (q (w 0x78c5618ad702e6 0x9c3bf81a91012 0x1b1c04a8469023a 0x57c127859a8353) (w 0x5cc50b887f0472 0x2b0c3678ad71512 0x474013877f1012 0x6a4363809508d2)) (q (w 0x5bc12f86c6804f 0xc244044027804e 0x84013809508d2 0x23840e5842e8043) (w 0xa3431540278b02 0x5ac2628742812b 0x29244d7411d933e 0x7bc2da89890166)))))) (q (q (q (q (q (w 0x123c08e816b10b6 0x5ce3258432823b 0x1c620d4c5050119 0x1df2102c6730592) (w 0x157433842138f6e 0xeaa11cc6870437 0x47c318424d8716 0x95610a881c849f)) (q (w 0x552059c1ef0165 0x15020f7ca191606 0x8b212cc3e304fa 0x7b62c0862703da) (w 0x96e003800d0111 0xeba12fca2d0ded 0x14a2131c4d111ae 0x9f62c0852d03aa))) (q (q (w 0xa3606a81130b6d 0x6742c089c10f9d 0x92e12583fc852f 0xb4626e863909c5) (w 0x1604244862509b9 0x12405b42d3890e 0x7401087c885df 0x2f40c88540803b)) (q (w 0xe0c20b843b1286 0x11a437383df119a 0xbd417f83f68603 0x4a609483388607) (w 0x9361e0806f0499 0x178c420811b0631 0x153208dc6430c82 0x125444089990796)))) (q (q (q (w 0x145c2dc430791fe 0xc4e0058011002a 0x2a9a18ac0471445 0xdc56742ef85de) (w 0x297404b83b10976 0xef442085990bea 0xa540854037847e 0x3840ac4097821e)) (q (w 0x47c1bd837706b6 0x1a4c14087f91476 0x1a74345869f0d2e 0x168c231844108ce) (w 0x386234801d0fda 0x1caa140c71f0c11 0x22ec393828107a6 0x11a434a87210232))) (q (q (w 0xa0635484630882 0xc8e231846915ad 0x25d410781d10025 0x28c054810f012e) (w 0x24ec0a9807301aa 0xc8c009c11902c2 0x118c234809f0696 0x11b4238846f08b6)) (q (w 0x1fb414085a30d52 0x1d4c0098698864b 0x118c2348281064a 0x11b4238846f08b6) (w 0x4e3f685a30d52 0xa0648881d105dd 0x118c029854f00e1 0x14e238846f08be))))) (q (q (q (q (w 0x1a52177c6230ba5 0xc6611782b90632 0x2a7c192c161063d 0x14c055822f0632) (w 0x11c4237846308d2 0xdee15c80130bb2 0x3c4ba82cf01ed 0x83c47a8005001a)) (q (w 0xdec05180a903a2 0x117c22d846308d2 0xd14236847108de 0x83e29f809e801f) (w 0xdee0888299016d 0x11c422d8463001e 0x88c055400f88da 0xabc0088071011e))) (q (q (w 0x68c0d380f70ff2 0x2dc05c80cb0056 0x118c2348111021e 0x11c4237845f08b6) (w 0xc9438f407188da 0x176423187f90632 0x3c03882b90026 0xc94392410f845e)) (q (w 0x118c117810f0d3e 0x1c415c80130bb2 0x14c0554013801e 0x4e238846f0026) (w 0xd2c3b8855f0ea5 0x2a447a80110ff2 0x11a400780130146 0x11c4237845f08c6)))) (q (q (q (w 0x6944148268801f 0x141c13240138342 0x2b64385873d0852 0x1c7c00b80770702) (w 0x2c00880150666 0x14e08c822f066e 0x21fa038c7991275 0x8bc234807100ee)) (q (w 0x3c35484630db6 0x157c304872a80e3 0x194c03b80a9870a 0x14c23480710e42) (w 0x1aa400784630db6 0x14e233844108be 0x194c03b82bd0709 0x118c36d846f0882))) (q (q (w 0x35404b40718ff2 0x38425a820d0502 0x116c23385a3013e 0x1b6c354846d08e2) (w 0x1a5c3fc84690d32 0x1dc2c0846f0026 0x2694231800f0c92 0x118c36d80530d2a)) (q (w 0x83a009c00f045e 0xa7405c80cb051e 0x116c2338111016e 0x74231846d08e2) (w 0x203416d405388d2 0x3fc2c0822b0396 0x13841c240cb852a 0x1e44215831f03be))))))) (q (q (q (q (q (q (w 0x11bc22085810a5a 0x38604184630db6 0x17640708579041d 0x7bc2d485a30b82) (w 0x118c36d84670106 0x5ba070c469003a 0x3416380e10196 0x119c14a80d30176)) (q (w 0xae4354845b08c6 0x158c18d86ee8177 0xec2065c2b90556 0x1c1c39485ff0806) (w 0x1c7c392865300e2 0x8ac0b780830636 0x168c2fa85d90196 0x42c06a84b10b52))) (q (q (w 0x14c15c82ef0176 0x11042348581003a 0x1aa4236847108b6 0x4c231800f0db6) (w 0x1c7c054872080a7 0x118c36d844108d2 0x2442038c16f0106 0x14bc27e829303b2)) (q (w 0x211c43a865d0a5a 0xae436d8581063e 0x16dc34840a982de 0x3540718113013e) (w 0x24ec0ab81550d32 0x1c405485d90b46 0x119c234816f0106 0x1c623186db08de)))) (q (q (q (w 0x54c06a8097048d 0x168c19181191276 0x7ac11581cb0db6 0xdec03885810452) (w 0x118c22d847108da 0x1aa4007801300a6 0xa4c18d8976812f 0x72c0f580970bb2)) (q (w 0xae4038822b0452 0x1604009805306f6 0x1aa4236847108b6 0x4e231800f0db6) (w 0x14e1bd82a905d9 0x2dc14e80b9041d 0x14c00e828f0222 0x3dc044805900b6))) (q (q (w 0x4c12d89750056 0x116c238846d001e 0x14e234846708c6 0x89c1178837153d) (w 0x16c02982b90556 0x35401580f70112 0x1cc045825b12ea 0x160400786db0026)) (q (w 0x11c422d846308d2 0x1a3438a400f88da 0x1dc2d483fb006e 0x27c00e401391e2) (w 0x11a43e4405388d2 0x1c7c39287f880b7 0x1a7c34b87f880e3 0x1c2c3fc409788c6))))) (q (q (q (q (w 0x4c32840a98e22 0x2a408c8371008a 0x1c4438586930e0e 0x116c231844108ce) (w 0x3c354846d08de 0x8f4161823a8027 0x1e0c18d83810bda 0x2a6351876d0d86)) (q (w 0x1f6c11783810d41 0x237c1bb80a90a5e 0xdc2ec832d07a2 0x168c56c8173104a) (w 0x23c403b85a50b52 0x11a42c0887f06b6 0x47c236846f0882 0x1141b884630d52))) (q (q (w 0x4c234801d001e 0x1cc05a816e806f 0xde456c8ad3149e 0xcdc08f85070e7a) (w 0x1fe4005804b0996 0x1104233849d03b6 0xd2c3b840a988be 0x16042af8a250ff2)) (q (w 0xdc0548469003a 0x844009800f0d52 0x25a009c469003a 0x1b6c022807102c2) (w 0x1aec3a9403788c6 0x11a40d381a50696 0x54098885c808b 0x10c02287f90022)))) (q (q (q (w 0xdc009846308ce 0x76c5124071801e 0x12e2c0800b0096 0x12c3fc81a10089) (w 0x2442022c00f00e2 0x1ce43e4404b85fa 0x119c17c804a80e3 0x1141a284630092)) (q (w 0x3e00780370026 0x3c009c02100b5 0xde50b8b02801f 0xd2c23382fd154d) (w 0x1df2022c4690d8e 0x78c55f86cf0c6a 0x1104024c01d0ab6 0x11a4007801307ee))) (q (q (w 0x1162338463008a 0x11427c848f05a5 0x2a9c236847108de 0x119c23486c70696) (w 0x119c2348048808b 0x3c00983f70882 0x304446400f88c6 0x1f2452581b5051e)) (q (w 0x11a422d84670093 0x15f43638045001e 0x18240da8834801f 0x3c02286c70b02) (w 0x1f22007c4690f92 0xa4c369828f018e 0x3c22d846708d2 0x2b40c5400f8d8e)))))) (q (q (q (q (q (w 0xf6c135818711e6 0x5a418e8afb0406 0x1d243b386a70bd2 0x164415f82050ee6) (w 0x168c2ec85a50fe2 0xfdc01b801d1142 0xb1416082bb0572 0x11623384690592)) (q (w 0x1142ad812f0d4d 0x7445085a30bb2 0xfdc233803708d2 0x844234801d0abe) (w 0x72022c469003a 0x11623480451582 0x2ac4187820904a9 0xcec109404b80a6))) (q (q (w 0x740f186cf0ab6 0x89c0dd87c8812f 0x220c104809702de 0x119c2348581061e) (w 0x1c414740a98096 0x11423480a90da6 0x12c029871708ce 0x12e0b0871e808b)) (q (w 0x1a5a038c9990205 0x156c3a4404b8096 0x67c0ce830e8153 0x2d61e58102815b) (w 0x25c0b789d90f91 0x13f455380950526 0x11a4007880509e2 0x2b4022805308ce)))) (q (q (q (w 0x259c04b82cc812b 0x222c1b484a3106a 0x23b4441852d0a56 0x14c022809510d2) (w 0x201423384690b02 0x222c13e4045801e 0x274c0d884b8812b 0x11204bc581091e)) (q (w 0xc2c55e40458026 0x196c03984eb061a 0x13a425a815702de 0x1bdc010872302ca) (w 0x742338581023e 0x247a056c04508d2 0x2de18589770042 0x20c32984eb02dd))) (q (q (w 0x2da05cc0730dde 0x1d0418480b9061a 0x374056868502b2 0x114234801d0b02) (w 0x6d401382b4815b 0x6d446582e2804f 0xae43e481e3023e 0x1764186831b154e)) (q (w 0x5942d285a30fe2 0xc24108830b015a 0x201400e8053008a 0x1a1c2348467001e) (w 0x14e234801d0ab6 0x2b627888ed092d 0x11a400e856300a5 0x112029c4690d9e))))) (q (q (q (q (w 0x1ac25b40b78612 0x28c05581d50392 0x1ae1a083a30752 0xba403580b50a01) (w 0x201423485810af6 0x1141868175001e 0xeaa035c0530086 0x1bc12680a300ba)) (q (w 0x23b405480711332 0x3c402846700d6 0x1140ba8469003a 0x25a02ec0530086) (w 0x1ae234853b09ee 0x1c445c80cf0131 0x2014021805d00d6 0xc340298175001e))) (q (q (w 0x11a400e80a9008a 0x38c26c86ec8087 0x176383838901aa 0xe2406a84d91231) (w 0x59c534406b8e46 0x1ac08f821100e3 0x2b0c43f801d00ba 0x2dc029846708d2)) (q (w 0x9f427d88b880bb 0x5d400788050912 0x2a92029c04500a6 0x17dc4c6872702ce) (w 0x1882035c0770b22 0x1864367855b009e 0x236a027c4e5003a 0x1ac387872302ce)))) (q (q (q (w 0x122c084816f009e 0x149c1da85130a96 0x23b4056887f0a46 0x174029888b077e) (w 0x160455380a90086 0x74007880508ce 0x11418680b708d2 0x1bbc0b3864e8087)) (q (w 0x74021809e809f 0xc2c022404388d2 0x2a5c48840438086 0x1b6a022c2df100a) (w 0x1cca029c3f7016a 0x1a6c157405d8152 0x9e40da81190f4e 0x2a7c56b87c903c6))) (q (q (w 0x2014234805d00a6 0xbe402282ff0d8e 0x10c17a8467001e 0xcf427d809480a7) (w 0x1144028053068e 0x119c007804305f2 0x46414485d880a7 0x2b0c0b08275004e)) (q (w 0x9e56b87c903c6 0xf52019c03306b1 0x9a035c1b50506 0x11417f86c708d2) (w 0x14c021846705f2 0x2a7c007857f067a 0x25602182f508d2 0xd1c04a857b0091))))))))) (q (q (q (q (q (q (q (q (w 0xbe402286c708d2 0x1260218467001e 0x14043e4848f1185 0x1b1c029857b0092) (w 0x1472024c4690086 0x17401340958b1e 0x1b1c23480490afe 0x3c17c804505fe)) (q (w 0x2a7c029804308ce 0xbf4021846905ea 0x8dc28e400f8086 0x10e440883c804f) (w 0x8439681170371 0x54c06a86a70e32 0x1163538719022e 0x1c0c46a84690039))) (q (q (w 0x1a9c38c8117008a 0x1a9c38c8aa115c2 0x1263ec812e808b 0x1842029c1670c7d) (w 0x1760b786cf022e 0x4e42cb839700cd 0x37c1438585026e 0x54c165807f00f6)) (q (w 0x1b2c3a3868502aa 0x18842b9878a80cf 0x77c26f407b89ca 0x123c29e854300f6) (w 0xb8c0f28a8504d6 0x19c2d287f105ca 0xc6c51c82330462 0x17642d0863b063a)))) (q (q (q (w 0x2a4408b805300ba 0x1f24010872d053e 0x176367816f0eb6 0x11a41ec8421082d) (w 0x1ee2ac872c80cf 0x221a03fc50d1301 0x2742604097819a 0x266392871f0ca6)) (q (w 0x191c32b865d0139 0x26604c816502ce 0x27e49286c50699 0x2a6006829901a1) (w 0x1a1a056c11f086d 0x1e543cd40b582ca 0x3042db40b78636 0x9e44518a5f018a))) (q (q (w 0x1c940b0869e8173 0x56c243875d0177 0xfdc21284690db6 0x2042ac833a818b) (w 0xf1c1e0834d00ce 0x11a407686db102e 0x31e01080bb07ee 0x121a065c5590101)) (q (w 0x56c0638469084a 0x16e2069c02107ee 0x51206fc6b502c2 0x402066c467019a) (w 0x2b8c46640e1801e 0x12cc0ec89d081c7 0xdc40ed84ca81ef 0x4062ac86a681ff))))) (q (q (q (q (w 0x11a421d853713e9 0x20fc38c410387be 0xa7c56687c88213 0xef403c898c821f) (w 0x4de06d879a8263 0xc1a09cc27314bd 0x143c4ac414582f2 0x142c494416983ee)) (q (w 0xc401587b482e7 0x61e3f98aa08063 0x1f9a0c5c28b1019 0x5fc59a41d5841a) (w 0x7ae227848283b7 0x1dd44f983dd1331 0x15a40f7c7490882 0x146431685e30636))) (q (q (w 0x56c2738573099a 0x7de43b84410906 0x15cc0fb856703dd 0x7be27384cd10ee) (w 0x266423d83dd0869 0x1f220fbc7490eea 0x120c443804710e6 0x15bc18d82b903ee)) (q (w 0x1dd43a487ed078e 0x15ac09741f782c2 0x146400d822f03ee 0x178c420802710f6) (w 0x7bc321863b0c82 0x6e27384cd078e 0x15ac3a4827509a5 0x178c420831b0a32)))) (q (q (q (w 0x5f443b86430c82 0x11fc243844102b6 0x7544ec401b8036 0x9e28881bb044e) (w 0x22120eac1630969 0x84100819901ca 0x21cc139824a83df 0x278439041f793b2)) (q (w 0x1b54288872d0ab6 0x145430742018042 0x2a7450780830e46 0x212c052815b076a) (w 0x15c10080d50042 0x9c4566879080af 0x80406a808302c6 0x15c54e80210ca6))) (q (q (w 0x8640ef81ff081e 0x1c9c0eb819d0cea 0x840da81d90e02 0xef44c640578402) (w 0x12dc39185090e52 0x1c04393841107be 0x1f436487288407 0x1c1c448811306f2)) (q (w 0x1f61008021095e 0x1f439185370f65 0x16a42fa82030a7e 0x194c0b1807502ae) (w 0x6d4380872701aa 0x14fa03ec0210402 0x141f287b30a6e 0x80e25787c082af)))))) (q (q (q (q (q (w 0x1a541fb83b502a1 0x1640928055014a 0x80410187071122 0x1f40ab87230042) (w 0x3c407780830d6a 0x15c2ad87210b3a 0x7640eb87010e4e 0x19d406a82010552)) (q (w 0x156010872d036a 0x1c7c22981410d29 0xdbc2c640578e4a 0x1ecc02b83410686) (w 0x794101872307ca 0x1c9438081dd0e4e 0x6d41ea870701aa 0x3bc35a82010b3a))) (q (q (w 0x15e010872101e2 0x110439385d50e5d 0x18407d89130f62 0x283c1f28113024e) (w 0x1c1c392871f094a 0x85c052407d8d6a 0x22b432983b50a92 0x10442fa83b10136)) (q (w 0x16a44e9885f069e 0x564286848f00fe 0x1c8c101811f0e4e 0x3fc263872900fa) (w 0x3bc35a8057098a 0x1c7c390859d01e2 0x67406a82010432 0x6d402a83d50e0e)))) (q (q (q (w 0x84396855b0042 0x25fa02ac2010106 0x11c06540578a1a 0x26e010821a80fb) (w 0x5b418e40a58d0e 0xebc2fc85e305fe 0x3fe11b83bd00f2 0x168c0a0c5d91471)) (q (w 0x19a41fb80831276 0xde407f864711fe 0x1440a040ff8cea 0x16aa0a0c2370bde) (w 0x32c1ef845506a2 0x19ac1fb80830282 0x100433c867f0cee 0x99c00c82ff0cea))) (q (q (w 0x3fc33e812b0926 0x19bc34086870ff2 0x160c28480a50d06 0x19e4440868f1386) (w 0x6623484230cfe 0x292c4eb840b1119 0x15640408279120a 0x160c00c855d0ce2)) (q (w 0x66343841f08d2 0x44c24581e510cd 0xdd44a088d10cde 0x20437383df1386) (w 0x107c234856f0ab2 0x6433986810d0e 0x19fc33c88870d1e 0x6741b240cb8846))))) (q (q (q (q (w 0x220c20d808f0306 0x99c05e813b061e 0xe344a0880710d2 0xdfc1cc839f073a) (w 0x19c437383df1386 0x11a42ac855d0102 0x64343841f1102 0x108c33f8679110e)) (q (w 0x23e0658689062e 0x1a1c047809b0ce9 0x1fa403c8646811f 0x19e433f83b51332) (w 0x12140ad83c28137 0x19bc0f282370136 0x19cc20f84691386 0x23c33e83790032))) (q (q (w 0x19e43fc868f0d02 0x29433a84230cfe 0xfc42628a108137 0x222c27d88690a52) (w 0x1fe404d86830a12 0x19fc33c88810846 0x514323409b883e 0x7943a287590cd2)) (q (w 0x1a0423486790cfe 0x19cc23487f70d1e 0x1a24047867d0032 0x1e449140cb8136) (w 0x270c32386690cde 0x32c33a88a902f6 0x19fc33c888108d2 0x23c33e868f0d02)))) (q (q (q (w 0x1ef40ad809b0d12 0x1a1c03e867f0cf2 0x239c04a4079811e 0x19c4100823f0236) (w 0x191c09a83bd0aba 0x139c44b8669028a 0x26c34480790d06 0x19cc047867d06f2)) (q (w 0x11a433c867f0032 0x6634786810d0e 0x15cc2ef85671485 0x1f613589d880f3) (w 0x23e0238367110d 0x120a04ac8dd0d01 0x19e40a2409b88c6 0x11a40b386470cfe))) (q (q (w 0x2262065c67507ee 0xa14307867d01aa 0x8dc18e85d90b46 0x19cc33a878f0cde) (w 0x2b3434185450196 0x252065c4690032 0x2b3434184690e6e 0x256344867d0882)) (q (w 0x1a04079803102dd 0x176443b82751472 0x54c2d285a30c7a 0x106420980d50182) (w 0x113c44383f706a6 0x11a433c867f012a 0x19d456686830032 0xc634484410196))))))) (q (q (q (q (q (q (w 0x99a04ac44f008d 0x27dc24c82790bc2 0x265c2ca84ce8183 0xdd428f816f0182) (w 0x22643eb834f01aa 0x46433e878d07be 0x44c065866907ee 0x151404a84690032)) (q (w 0xfa44cb40318062 0x11a422f8042812b 0x113433f86790ff2 0xc422680470062) (w 0x266417f81828063 0x19fc11c82790ae2 0x120c23f80cb0cf2 0x151423480310032))) (q (q (w 0x51400d86688087 0x2b3434186790cfe 0xed402186890cea 0x64234803108fe) (w 0x19f200dc68f0d02 0x11e41ba837913f2 0x191c0c1823f00ee 0x1a3c34084e70036)) (q (w 0x32c33a8acd0d06 0x11fc1da84830d12 0x64018804308d2 0x46c03c40198a8a) (w 0x29400c401b863a 0x1dc15284b48063 0x1e603f80808087 0xc203fc9470101)))) (q (q (q (w 0x30637a80a581b6 0x221a065c4a114f1 0x287a06dc04706da 0x34c37740a5814a) (w 0x3fe29985611036 0xb7c069838f0039 0x506023803a8237 0x203c40580cd08d2)) (q (w 0x56c07f80810236 0x1c7c1fb86db0176 0x1094066814081ff 0xe3c02f40cd88d2) (w 0x11a42b680cc8237 0x46c20084250283 0xfdc36d80bb02b6 0x46e20081408177))) (q (q (w 0x3c39181f30e5d 0x2ec234872108ce 0x185c32c41418d2a 0x20c03b875702de) (w 0x1d5456c873700e6 0x4640f984470f92 0x3c23485811012 0x2ec234846703c6)) (q (w 0x2b5a0a8c46915ae 0x8bc15c887300ba 0x168c2ec831d0636 0x7405d855b008a) (w 0x54424780b90282 0x25c2022c46708d2 0x217c3d5808d0a4a 0x66c1a1834703f2))))) (q (q (q (q (w 0x47414882770dd6 0x6c424785811392 0x15e2348057094e 0x16044e48a9b0351) (w 0x1314553405d891e 0x123c2348aa903e2 0x11a402287c8823b 0x3fe07f8706808b)) (q (w 0x1120a0c5810ff5 0x14520abc2fb05e2 0x1c20acc1d500ee 0x594323416d823e) (w 0xae44ec418382ce 0x9ac0b785d90636 0x23c4453863f0b46 0x47c0f141a980ee))) (q (q (w 0x8400e82110352 0x6a40b382108353 0xada0d4c021003a 0x6c60e6810b118a) (w 0x119c23481a910fd 0x11a43e484690d9e 0x53442888908353 0x6c407480e50322)) (q (w 0x11bc1e2888b019e 0x3c19f847508e6 0x126c13c8021008a 0x11a40d484670172) (w 0x265452541b180b6 0x3c2db80e5120a 0x1a944ca864c81cb 0x26dc0728121024a)))) (q (q (q (w 0x3c23380450362 0x16c01081a908d2 0x2a7a072c4691522 0xa3447e41b18042) (w 0x19ec3aa837902b2 0x202405c82d9091e 0x62401082df1522 0x16c0d881830352)) (q (w 0x119c0078469076a 0x11a423381e301ca 0x7405c87c881cb 0xd6454788ce8313) (w 0x152c3d584cb094e 0x11a42c087c9105a 0x6a607283c70796 0x1fba0d8c469156e))) (q (q (w 0x1ac13189b10106 0x1d54019837909ce 0x743e4874f0eae 0x3941e5848b078e) (w 0x16042338469076a 0x7360d481b107ce 0x1ac0ab82f713d9 0x16040108033008a)) (q (w 0xf9c07283c708d2 0x100c1d640338352 0x47c2fb8603086e 0x1ba41bc86cf0c32) (w 0x122c02d803313aa 0x6a40d88469076a 0x119c23481e3039a 0x11a407283cb1586)))))) (q (q (q (q (q (w 0xce00784691012 0x1ae46985531159 0x202072c81d0101 0x9cc04041a987be) (w 0x73613b80808363 0x2020eac53d0101 0x123c04041d98a7e 0x7c629983e683bb)) (q (w 0xfa20f9c5390101 0xf6404041f98a66 0x85e1f18080841f 0x20210dc2790101) (w 0x228c040422384f6 0x8a64688080844f 0x202119c88d0101 0x234c04042398e2e))) (q (q (w 0x8f63d080808477 0x20211fc6b70101 0x23a4040424787e6 0x9363c680808497) (w 0x20212ac5331061 0x23ec040425b8dd6 0x9961f7808084c7 0x202133c62f0101)) (q (w 0x252404042699296 0x9ce29984bc84d7 0x20213bc6cd0101 0x278c04042798d5a) (w 0x9f64d7808084f7 0x202140c8c90101 0x27d4040428793ee 0xa364fe80808513)))) (q (q (q (w 0x20214ac8c30101 0x2794040429987aa 0xa9619f8080853b 0x202154ca4b0101) (w 0xd9c04042ab928a 0xaee4ae8080856b 0x20215ec5510101 0x244c04042c394be)) (q (w 0xb1e2e48080858b 0x202165c7d10101 0x14cc54842cd950e 0xb6e4eb808085a7) (w 0x202171c4bf0101 0x14cc4304225844a 0xba63c4808085cb 0x202023c0470101))) (q (q (w 0xf7404042ed8c8a 0xbc6373808085df 0x202183c58d0101 0x2244040431792ce) (w 0xc7e55380808633 0x202191c6630101 0x9740404107820e 0xc962db808084bb)) (q (w 0x2020bbc1770101 0x2cc04043338cc2 0xc0618080808167 0x20212cc2590101) (w 0x27c04041398272 0xcee44c8080813f 0x202033c0670101 0x2e404040e381c6))))) (q (q (q (q (w 0x40e08180808173 0x2020a3c533028d 0x15404041f783ee 0x256299809480ab) (w 0x202047c08f0101 0x33404040db81b6 0x2ee05d8080819b 0x20208dc11b0101)) (q (w 0x15c040415182a2 0x17602e808080af 0x20208ec11d0101 0x55c0404045808a) (w 0x6260c4808082af 0xea035c06b0101 0x16c241403b812e 0x25e1e7859e8103))) (q (q (w 0xc0219fc24b0df9 0xe64459834d083e 0xad617882b50352 0x1bba1a2c15d0d21) (w 0x1bec070434b8612 0xd1433843518de6 0x5941a5434586a2 0xd161a88671068a)) (q (w 0xc261a28309009d 0x193c184815f0d21 0x24340664309868a 0x1f240ad86f30df6) (w 0x574338815f0c9e 0x30c0ec40cd8d22 0x334379817082bf 0x56c53843458df6)))) (q (q (q (w 0xd461a2804e8697 0xdac088830505ad 0xd44066815b079a 0x1bec37985dd068a) (w 0x33404e834b0742 0x76a088c6fb0de6 0xd2c1a8811108c2 0x44606686f30df6)) (q (w 0x4440ad814b0101 0x4d419f414b819a 0xe8c2e3865f0da2 0xbcc24289350dda) (w 0x52c51088b908c2 0x1bec027809d0dfe 0xc24382815b0de6 0x44406783450c9e))) (q (q (w 0x1f22027c05b019a 0x1bcc37d8111828a 0x13c33881630c9e 0xc6a027c05b019a) (w 0x442066c6ef057e 0x44637d86f300b6 0x97a09ac04f0199 0xe74279809305e2)) (q (w 0x14441df852d01fa 0x1bfc117858b0bea 0x20dc2d385a902de 0x101425a8a0d08ca) (w 0x193c02786ef057e 0x288420e86710222 0x1bec37989e91102 0x1bda049c0d50f92)))))))) (q (q (q (q (q (q (w 0x98c17886fd02b2 0x12143de83b50b8e 0x106c06a809302f6 0x288433881110c9e) (w 0x1bec37989e908d2 0x24e3e4841f0846 0x1bb40a782f701a1 0xde435c85b30226)) (q (w 0x11f41d282630dfa 0x288402783b5077e 0x1bec37989e91102 0x3463e4841f0846) (w 0x14451682530765 0x4cc2ec80d90bf2 0x1b4411a8847141a 0x1abc37e83791386))) (q (q (w 0xafc46e804f0de2 0x344242817b0dde 0x19c4088864f080a 0x1bcc4f484690f8e) (w 0x1bdc10b83cf0df6 0x1f2451080930352 0x4cc17986ee80a3 0x1f0c37689c30da2)) (q (w 0x13c1d985f90b5a 0xd3c23481110c9e 0x24e1bc87c900a2 0x1bdc13387b30d61) (w 0x27a451086fd0126 0x1dc20486fb0de6 0x1f24234805106ae 0x11a446e81110c9e)))) (q (q (q (w 0xc543e440518f92 0x10a049c44f00ef 0x11a021c5a31046 0x44420240d1889e) (w 0x3f6376804f0f86 0x44c47881110c9d 0x13c3e481a90876 0x1bdc5108467089e)) (q (w 0x109424140fd81fa 0x1f2423480d10297 0x168c2ec813502ea 0x14207eca2101fa) (w 0x11a4068877b084a 0x3f607e87c91442 0x4a403b880f0101 0x4d607e86fb0de6))) (q (q (w 0x20602880770101 0x2020acc1690901 0x1bcc37d8129026a 0x10c2ec408181fa) (w 0x11fc36883b5108e 0x1f2402784691386 0x193c02882bf0126 0x5d40bd86ef0222)) (q (w 0x3c4e140438102 0x95c03680aa80a3 0xba405f82ba80db 0x2272040c26900fe) (w 0x6a4234888105d6 0x4b413c828700fe 0x40c37d80810de6 0x22dc36486fe8127))))) (q (q (q (q (w 0x1c1417a80cc8157 0x168c43885d90156 0x3ac02781530b4a 0x1bf41ab841b01aa) (w 0xdd4049848b06fa 0x11a421d811305e2 0x77445940ab8352 0x2ac0d484690126)) (q (w 0x2ac02180fa8157 0x2ae23481a9000e 0x1cc04186270da1 0xdf40bb86c10952) (w 0xd3c1b083f9069a 0x30c20d833b03b2 0x2ac35882cb017a 0x10ec1ba811300c2))) (q (q (w 0x1bec379804f05e2 0x18604981a908d2 0x18437986fb0fb9 0x9341a988868127) (w 0x1bcc03086fb0126 0x24e1bc876680c3 0xa52055c44d1009 0xf2c51840bd8ab2)) (q (w 0x69c11782350a62 0x127c24e81a50342 0x23205fc2370ede 0x47c26b876b0a1a) (w 0x156414a87110106 0xd24250849b0eea 0x5bc05f875f093e 0x25dc24e849b0fbe)))) (q (q (q (w 0x1940d381a50342 0x1dd405e8310817f 0x69405584a10936 0x2ae03280bf034e) (w 0x196055802100c9 0x2ae400844f1005 0x1b3a05ec17903d5 0x7e402340bf8c36)) (q (w 0x3360108a208187 0xd3207ec0650289 0x194440410380ca 0x4d6032823a8223) (w 0x1ef2004c0650011 0x194484414580ca 0x5ee032826282d3 0x262a0d0c0651331))) (q (q (w 0x19413741a580ca 0x5c60328170834f 0x7820ecc0650b9d 0x19418341db80ca) (w 0x7ae032888683c3 0x24720fcc06513d1 0x19418f423b80ca 0x64e032819284a7)) (q (w 0xc8a04ec0650139 0x19424a425780ca 0x41e032810684bf 0x81a070c06501c1) (w 0x1940d7420780ca 0x98e03289ee835f 0x4a2134c0650671 0x19404f412980ca)))))) (q (q (q (q (w 0xee032803a813f 0x47206dc06501b5 0x19408d411d80ca 0x51e03281468237) (w 0x1aa047c065011d 0x194112406b80ca 0x7de03281f6844b 0x202137c0650569)) (q (w 0x1943ee408180ca 0xd0411d816880cb 0x1d1a0b4c33d068e 0xcac05642798ab2) (w 0x15743a340ad865a 0x20c0698a8c850f 0x1ecc08985b10246 0x44403282e7113a))) (q (q (w 0x1b5c0d48467064e 0x1eca091c2870de2 0xd4c2d881eb0602 0x1ddc091824d05c2) (w 0x1bc419381a9071a 0x1d1a091c467050e 0x48c398824d8ab6 0xa562ad87308247)) (q (w 0xa5215ac0330b05 0x9ea15dc747159a 0x77439d42cb8fce 0x10dc3008865116e) (w 0xcac19282c70226 0xaec39f832d065e 0x1d2c14386f10436 0x20ca163c1230e6a)))) (q (q (w 0x195436b80850382 0x16c40b283890a3e 0x3b407880ef0cee 0x93439882c701aa) (w 0x1c74193832b0652 0x1cfc14386f10042 0x147c36b40858576 0x16c417f8303044a)) (w 0xca407680f101de 0x21414386f10656 0x7063a3829501aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,15089733908562725388294),(4,98967590600839),(7,2072799),(9,1827009),(11,657604719695413264),(12,118210386133016),(13,37783396483989135304294432),(14,14362820694),(16,1581239),(19,1022417732673855658),(24,14429650968),(25,1827025),(27,119859250954267),(29,999919526819864721),(31,6752269527285920596103),(32,65289410570967669760229511),(33,12215099446),(34,122608432676978),(35,121510666362994),(36,2398342472749400956954),(37,107215269888033),(39,12214255649),(40,2072751),(41,35737282232337),(42,55314850262475140548673600),(43,4766943204322107634564166644187250),(45,1826998),(46,623994324019982673520090251378),(47,14362001441),(48,986406528108871734),(50,995415928736506050),(51,968391028141899890),(53,1135036312807972978),(54,72845455256526777952116872),(56,62126769258513),(59,14832844982),(60,129205905178738),(61,12885844032),(62,101167352111155),(63,1017933926738837618),(64,8338914727845095194738),(66,138551015391299),(69,11678122127),(70,8781713157805590659276),(71,995413729176207474),(72,8191327264458348617875),(73,119854821367883),(74,4503234739157726573921003107401843),(75,104580717454792649811165210),(76,8892330548208933666849),(77,1139532766012244125),(78,1085489569007378585),(79,1058465223135477874),(82,10200997911),(84,116558434312331),(85,999919526887243931),(86,190221619060795),(87,56162195234510953839389655133742907417),(89,71032620132097276119171186),(90,83570937307169),(91,3357600187830268854294),(92,8338910223695779127410),(93,105563586183201),(94,999919528296292497),(95,94909310879847472801185818),(96,100065759125527),(97,8154442783510117376146),(98,968379483471134753),(99,968388831131959329),(101,134702188298408),(102,1581171),(104,121510464561266),(105,118209782186017),(109,1049460223642189938),(111,7084252366119948566561),(112,139101241286801),(113,76170665563960283594023026),(114,129758144053362),(122,122607627501736),(123,1080994767620743334),(125,67103500542408130997485714),(126,999917327796641937),(127,864793393506025505),(128,10469924892),(129,116561924391106),(130,238048629882912),(131,70730278001243222898253938),(132,70729023419943538708406298),(135,1974327),(136,119311441690818),(138,1085463729074946190),(141,7969961801733610020978),(142,72846451650957374620393586),(145,14697775171),(148,986394983572701341),(149,8634076146022420430995),(151,175926222979101),(152,12322934006825852723217),(153,1950094375933706257),(154,1135036312942428274),(155,10551947470167238508569),(156,68312352552513623454531698),(158,111230030706492458335535158),(160,1004403334030155946),(162,1085488470905340064),(163,8191349782455210188915),(165,999920077985022105),(166,1022419930287661190),(168,1053964921237373042),(171,122608097271922),(172,5111761503278835211111109202722984),(175,1098993768202395762),(180,1085489569745600669),(181,8670974137219241312424),(182,508956790034489361),(183,1425454),(184,999905780441489553),(185,1085463728604979342),(187,67103463630887991607738482),(189,1080993116608577650),(193,83572547919905),(194,1324087979945549830),(195,1418666320362446862),(196,1017933376915390550),(197,833266548525621398),(198,532372856547274895651708911754),(199,873796743799586950),(200,124804368777350),(201,8080516178031825715357),(202,8194885798074113179568816372596768),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,116562259886225),(210,8892402627796895547568),(211,842273747646120104),(212,120410953375858),(214,999917329071677587),(215,589330187723301519778324537516),(216,100617462112370),(219,623993719630873345601433862279),(220,55314813283370765279035418),(224,102814471569475),(226,1139542659670802544),(230,99517816004722),(234,134155586650226),(236,98967590625448),(237,71937986182618902122774670),(238,15772442738),(240,8080646800016024371314),(241,14631485530),(245,121510733349058),(246,70730388533078430749868174),(247,4746564224211610338390597006606470),(248,15705333875),(249,124808731189362),(251,1085468677548400754),(252,995414829090488477),(253,37783101309053012942479389),(254,837765199746654346),(255,1053937981860438154),(256,12281446446),(257,3948013091778682077198),(258,837753097937174585),(259,98967926169768),(263,118211795902578),(264,12885614656),(265,8633616708483093487648),(267,118211661160562),(269,102816619585650),(273,100617327632498),(275,1017928977057505394),(276,1135031365140103282),(281,842273746773524594),(284,1139542662825287794),(285,121509458231453),(286,129208187142258),(287,124259646742642),(288,1080966727188471920),(291,124259109585010),(293,129758144315506),(295,1558304301049856059),(297,8043744285425212391538),(298,8191336271657335070835),(299,1058468520529354866),(300,1017931725836279922),(301,9003029041347177382002),(302,842274297670393970),(303,968388282785743008),(304,76169411027718040785748122),(305,98967590600871),(306,124259378307186),(307,8191345281052122964082),(308,986394981760737434),(309,1017933926738862194),(310,8043744303020015943879),(311,67103500542410881320370290),(312,1771099123350495215630),(313,6863013045421294633075),(314,11806790006114720686112),(315,9298240006266491060338),(316,942147),(317,9298176929482153582706),(318,1135031362992357490),(319,837769598330101906),(320,1058473470143823986),(321,1071965575381852326),(322,1288079525166833696),(323,548919),(324,1099002568590942322),(326,842274297670066290),(327,981902380739747986),(330,14362288195),(331,579424553153906724231464738985),(332,842274297670320242),(334,842274297670344818),(336,10588723864724345978906),(337,508942495712141344),(338,16913031282),(339,2398324453953180532750),(340,1098993770350174322),(341,8338874179505261527154),(346,1949905),(350,1139534962821079154),(351,105565331324985),(353,8338910223695174844530),(354,129206173646962),(357,623978303908018204686230569074),(358,968374537346556018),(360,8781708649256550039720),(361,1753203),(364,7084112724291507142688),(365,1099009712664666226),(369,76169226542244210798542962),(370,8781668094868395991155),(374,968376736503881842),(375,8634076146574324047986),(393,107212853870625),(395,107214867447922),(396,842273747041992818),(400,4503227304867550172907321269731414),(402,842273745968218226),(409,842273745229897842),(413,8191340775807120490610),(428,117661167575174),(451,119860459298954),(453,128657491845258),(454,999917328870596743),(456,1360145915297792047),(458,12282405030),(484,1558361475654434842),(502,13356357008817132494946),(507,105563586494497),(518,120960977551387),(522,67103352950441143818174599),(536,999919526887243932),(542,1072111387911702669827462397966),(545,122407429003680743806222365),(552,35737282199569),(555,8191327264457543311495),(562,508942495779045393),(576,8781695138456325701800),(582,100616656593031),(584,138554908508345),(612,999917328266371207),(613,131957033337000),(617,100065759207481),(618,13356005721448724906026),(619,3947868970543292301326),(630,111225787599529898595065903),(634,1085496717980573866),(639,1135039063399415980),(641,9298239982621621100591),(642,1135039063399170220),(653,13577312604388730609711),(655,333304858486767638),(682,14942159955973048975366),(683,138554908508340),(690,1801505829296980022),(694,122060287795286),(707,119860459298963),(708,14794739135668052885538),(713,3547451),(721,3383583),(726,3547423),(734,2398292928205697581070),(735,139102919458976),(736,3481903),(742,999917878961709191),(747,98967590600824),(755,233651187531790),(757,8043735295270199910538),(760,37783101309053013345042446),(762,3481935),(766,96768768483463),(771,67103352463986951777894414),(775,157233317150742),(777,199565722976288),(778,2973999),(787,71939720181062681064751242),(788,10552519497145680920598),(793,157784281120800),(794,3948017612971300880406),(796,130304208887976),(799,292759816450031633),(839,1925335),(853,292764764252356630),(858,864771402066083904),(860,360328654267564046),(862,1135006073687965820),(863,981864992377716826),(864,333304857480085518),(868,1974494),(871,14362820666),(877,105563586428961),(879,55617339620467223910809632),(880,130857051955366),(881,1067475172176052429),(882,101167351931015),(884,13356005721448725102683),(940,292759817121169425),(946,72846414644858892733243558),(968,1080969473349263407),(969,71939757254709658328088714),(973,1288079525166710806),(974,1292568830941724704),(977,65289927079803932852248712),(978,3383599),(985,8634076146574324023435),(987,481935191867514912),(988,11806425149669892284448),(993,1288079525166710798),(994,183623408468015),(995,1491031),(996,1753270),(997,1080956830509563958),(998,968375087236767897),(1002,1771099123350495248398),(1008,292760366205812750),(1013,596759038692839532856132255920),(1014,3383643),(1016,3416379),(1017,2580767),(1019,1818670),(1023,11806735945873540644896),(1025,122060556427459),(1028,16913186940),(1030,100617260753046),(1031,14564114585),(1032,65289853522512868277403784),(1033,122060287959235),(1035,122060220686486),(1036,12886392896),(1039,2398292928205429145614),(1042,3416411),(1049,100617059385486),(1050,15973507238),(1051,2398328957551801188366),(1067,122060489121946),(1069,1080988167665213608),(1073,1085498367919128721),(1076,139104060407989),(1078,14631223386),(1080,3416427),(1086,16912924796),(1087,14362476560),(1090,105565532823704),(1095,122060287877280),(1097,122060556279968),(1101,819734300642893839),(1103,98416760938634),(1108,999920077314203793),(1111,157783878352922),(1114,132506319511753),(1126,999917878962176135),(1134,1925342),(1135,1558296054712582203),(1152,508947441970790417),(1154,16913440980),(1155,999917878961684615),(1159,118210788794518),(1163,12215091228),(1169,4612167953617443332110),(1175,1630361895557619754),(1176,8670987650769452613770),(1181,1288079523354746894),(1190,101167352111254),(1191,8781668101465398689926),(1193,32644945066125572801159182),(1196,9298240007917839073450),(1197,130857051480199),(1202,1071985919098724522),(1204,176482018394126),(1207,79172890533913),(1210,534854175943384603354314457224),(1211,864790096045736000),(1219,995415378779332754),(1227,67103352950441142543122578),(1230,67404772608979124358602918),(1233,8781704123665549222057),(1236,8634067138824709439682),(1237,131957033476281),(1244,1071953480082833547),(1246,941344690761965702),(1249,1818799),(1250,12282405014),(1255,101167351849095),(1256,1080994767620604070),(1264,1949911),(1270,124806650757288),(1280,1071952930192801931),(1285,8781668110261558829190),(1290,999917878961627271),(1296,1491059),(1299,14630674522),(1305,12483190842),(1307,15704965226),(1308,1441214007527989280),(1330,16175055023),(1331,72845455256526777952116878),(1335,120960977617050),(1337,9664618512),(1346,1053944579064004651),(1356,8707921672963121168558),(1359,14362869824),(1360,1288061931168702478),(1365,11585609222867454459951),(1369,172634801659930),(1370,12483739706),(1373,16107618416),(1375,10201260055),(1376,10201260056),(1377,16107880560),(1378,107215268880409),(1379,117659825176744),(1380,119859250659355),(1382,1974487),(1384,157240296595488),(1388,3948017612969488891918),(1398,1022435325195247754),(1404,16107069552),(1405,172629432950834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x89611984ab13c1 0x89415e82fd04c5 0x86c15881cb010a 0xa1c37881c10466) (w 0x20ca042c747052a 0x18142c9811f1566 0x18042fa87c50dae 0x1c240918735015a)) (q (w 0x1bc41958329010a 0x209405641c1850e 0x70403983b30be6 0x48c39a80850e12) (w 0x21613c832b0652 0xa44065815704fd 0xe1c08e8792815b 0x96c1a1834702f6))) (q (q (w 0x160c23482c3015a 0x8f40e781dd0a1a 0x1c03c81bd037e 0x3c46e40ad800a) (w 0x7744e1894e8247 0x11a40abc0ad0a1a 0x77402b82c282f7 0x1fac02e4057862e)) (q (w 0x5ac11081cd048e 0x15c00680b31262 0xcc0078257062e 0x14344a7817b02ae) (w 0x1e411e81cf03ba 0x136c54c4057815a 0x11a405c87931262 0x18c27a895880bb)))) (q (q (q (w 0x3409c82d104c6 0x1434234800f00ba 0x6ec11e81cf03ba 0x15e46e807900ae) (w 0x4d4007857908fd 0xe1c12d800d051e 0x394081835f06a6 0x14344b2809f058a)) (q (w 0x17602b833103ba 0x14140ce84cb0501 0xe1c002835880f3 0x14344b282c5041e) (w 0x77402e834300ae 0x6dc5668358815b 0x14344b280e509ea 0x77402e834300ae))) (q (q (w 0xaaa035c0ad00d6 0x274426582ad02b2 0x1e40ce8469082e 0x27c072806b0a0a) (w 0x15c198850d12ca 0x77402e82470686 0x25941628587015a 0x17609181dd0a1a)) (q (w 0x15c09a840904d9 0x85c0cd406b8246 0x17ac136827d06ae 0x14340468341026a) (w 0x48c02b833103ba 0x18e02e824b00c6 0x143403183470119 0x8ac3c9406383ba))))) (q (q (q (q (w 0x256c01a8525023a 0x11a41ac8281000a 0xd0c02b850d08fe 0x136c091834704ee) (w 0x99411f805d00c6 0xd628682b503ba 0x4d4136846908fd 0x40c1d383a300d6)) (q (w 0x18c09180570662 0x340fe406b806a 0x32c24082c30172 0x69412d81c90442) (w 0x1b841b1835304ee 0xcc40ee850d0682 0x82c26d812300ae 0x1ac01a805d00c6))) (q (q (w 0x15e23480fc806b 0x484171405d867a 0x114443f4063824a 0x28417680d500aa) (w 0x7440eb816f0466 0x2416581b305aa 0xbec0318333051a 0xbfc09d814305ee)) (q (w 0x1ae3ce815480c7 0x60a03cc1a10911 0x54a046c3f701fa 0x158c027409f915e) (w 0x58c32940a18042 0x19e2056c1830cea 0x158c02140b3958a 0x22a408840b9808a)))) (q (q (q (w 0x45431c852c8197 0x94a072c581048a 0x3f623482f705f6 0x432081c55b0039) (w 0x10940ba87a303ae 0x119c01d40c98192 0x4360108aba8077 0x105a08ac08f0905)) (q (w 0x117c242411d884a 0x105a090c00f04be 0x2142aa412381ce 0xe0428002826b) (w 0xc62042c0850885 0x18cc307406380c6 0x25a4192413981aa 0x121a09dc1390636))) (q (q (w 0xb7208ac425022a 0xadc15887cb138a 0x43455d855d0436 0x55e21281438f06) (w 0x1f2c25681c504f9 0xa7c10d82cd056e 0x11a40ab84191576 0x16242b241438286)) (q (w 0x71c11882c10592 0x20c0b287e10276 0x904076816f0d06 0x50c06a8abb053e) (w 0x1b0c3b6810d0e52 0x3c449410d8802 0x50e235833a8277 0xa5a061c0c3130d)))))) (q (q (q (q (q (w 0x11a40a34157833e 0x5662358176828f 0x1b6a0b1c1bf04e5 0x18fc33340998132) (w 0x6a421d416b8e5e 0x5ee12c808082ef 0xbec17b829d0d79 0xb5410486bc8307)) (q (w 0x1a240318183059e 0x8439781650176 0x67e02285828307 0x840df84ab029a) (w 0x53638d83250466 0x22140a680ed1011 0x53638d827b0042 0x7d40dd818d1011))) (q (q (w 0x9e10d874d004e 0x1af40e581390465 0x534013816f0526 0x9ec15c80210e5e) (w 0x142443140278e36 0x168c2ec831d0a06 0x9c15880d502a6 0x834130811302d6)) (q (w 0x86c0d182fb042a 0xb7c0b780210e5e 0xbdc16d819e8273 0xa640da86bd0536) (w 0x4e4013821b0042 0xb7c013825d05be 0x47c08440278306 0x21c367855b03c6)))) (q (q (q (w 0x1b3c0b681e28213 0x8641008ac310fe 0x122422081090116 0x7401984671356) (w 0xbc2c084b708d2 0xadc14582dd02ea 0x9cc02289cf033a 0x84003802b005a)) (q (w 0x22c12287648213 0xb740ba810900da 0xadc14580230066 0xb41398045139e) (w 0x67401080070056 0xb41398467006a 0x94a011c0070056 0x9cc14580230506))) (q (q (w 0xbc01589cf056e 0x119c2c08007005a 0x84108402388d2 0x254a015c469003a) (w 0xde427382370106 0xd4313877d02de 0xb4c404855b1586 0x74233800f0b02)) (q (w 0x6fc011800508d2 0x78c23486cf0056 0x2d2016c46708d2 0xbe234801d0ab6) (w 0xd404f86271509 0xbc169855b157e 0x742338581000a 0x47c0df802308d2))))) (q (q (q (q (w 0x299c0298664805f 0x156c072817502de 0xb3c0b18ac7008a 0xbc24686e501d2) (w 0xcc0038021023e 0xb40118469003a 0x8e23486cf0056 0x78a015c0d50fc1)) (q (w 0x8e23484670046 0x76a016c46905a5 0xa641998581072a 0xbe0168023037e) (w 0x3a4017888503fd 0xa64022803500c6 0x840df802d0466 0x160118467000a))) (q (q (w 0x1212011c08702e5 0x1094079402f88ce 0x11a440b88130067 0x119c055885680a7) (w 0x200c22c843080db 0x22e0c5894c810f 0x8404fc561009d 0x39623488128157)) (q (w 0x2c029c01500a5 0x245a074c02100ae 0x3a4018802102ba 0x11a4065848281d3) (w 0x3a42ae896e8197 0xc6010804f0062 0x34611d825501a1 0x1094241844f090e)))) (q (q (q (w 0x11a4212881308d2 0x3ce234811481d3 0xc407483130156 0x158408d40ab82b6) (w 0x56c01884250156 0x105a018c021009e 0x13e23489751022 0x10621380eb0081)) (q (w 0x9f2055c21702bd 0x121a074c191031e 0x2c0ad846900ca 0x2c02e81108213) (w 0x10941fb805d815a 0xc40ad81090912 0x45650a80a28213 0x11a424484c90475))) (q (q (w 0x45208dc00b02b6 0x2b4244823b007a 0xc40ad84690236 0x25406d41158016) (w 0x115c1aa803d06e6 0x2b4244845d0476 0x1c018815b08d2 0x10201ec1090016)) (q (w 0x2c244823b0292 0xf60ad8115007a 0x1b6c0758039009d 0xc40ad803d07ee) (w 0xf62128039800e 0xf41fb805d0071 0x8ec24140398062 0x11a405686db084a))))))) (q (q (q (q (q (q (w 0xdac005803102b6 0x107c20c403d8072 0xa4012803d0342 0x9601c800b08d2) (w 0x2882014c469120d 0x2334107802901e2 0x11a405681a1083e 0xa601c800b0062)) (q (w 0x8ac11681d1040d 0x8ec06184148073 0x11a40678483089e 0x3ac085800b000e) (w 0x940ad8029084a 0xa40758425009e 0x1e012800702b6 0x5c00c84250179))) (q (q (w 0x11a435a816702ca 0x52a012c0070062 0xa6234844f02b6 0x4401480570159) (w 0xea012c031004a 0xc41fb86db0022 0x1c018802501be 0xfdc2128122804b)) (q (w 0xa61f0803108d2 0x15c24184250159 0x9400a8029089e 0x96018815b08d2) (w 0x28c05381d30099 0xee06884828053 0xfda01ec4690222 0x4402b404180ae)))) (q (q (q (w 0x13e063809e809b 0xc4026805d8176 0x176018805c812b 0x68408880910641) (w 0x1c01884690802 0x109440940918782 0xc423480910166 0x1c02980568123)) (q (w 0x14e04a805d0122 0x39c3d180c91379 0x176212800702b6 0x5e00b81670d69) (w 0x1094012815b0075 0x1c02e80170022 0x14c23480ad0db6 0x11a420d403b8062))) (q (q (w 0x3fc0b0810080a7 0x25605a872c8123 0x10605980410159 0x242051c0a9029d) (w 0x56c2448047028e 0x15b401d80250062 0x1094048c4690802 0x16602c80a2814f)) (q (w 0xe2c1d5821509fd 0xa402c8559006a 0x108c0fc806f02d2 0x2440888095083e) (w 0x2cc1fb80ad0242 0x11a4012803b014e 0x96003803102b6 0x39c062402985ee))))) (q (q (q (q (w 0xc4014804b0336 0x6842434029800e 0x10042b6815b035a 0x9f201dc42508d2) (w 0x6440c785d70ab2 0x15b4070803b0332 0x109400384690802 0xec0cb40298052)) (q (w 0x11a420080290ada 0x121a014c425000e 0xa436d801700ba 0xc40ad8469084a) (w 0x1e0188041000e 0x4420f81f90145 0xfd40d0402980d2 0x30a01dc489029e))) (q (q (w 0xee01d844f08ba 0xec20983530475 0x3409280690052 0x44056802502b6) (w 0xc407c83f7000e 0x1ec154404188d2 0x12240a781a107fe 0xa401d89970082)) (q (w 0xfdc056812500d2 0x940ad846901f2 0xc4003800d0022 0xa60268006801b) (w 0xa405d80d3013d 0x4a401e40298062 0x1094243888f0077 0x6401486db08d2)))) (q (q (q (w 0x940038011001a 0x23a006c03102b6 0x10942438483009e 0x11a4018800d011a) (w 0xec003801102b6 0x2342128487111e 0x94018815b08d2 0x1e00680070022)) (q (w 0x19ea006c021146d 0x843e340119582 0x119c01680348033 0x77c309892e804b) (w 0x6240a880630916 0x8439082c90ab2 0x1d6c00e874f0eaa 0x119c234805f0f92))) (q (q (w 0xc6012855f0053 0x5bc11781bb1339 0x3f201dc7b70dbe 0xa9401d8719053a) (w 0xee381877d0ece 0xec15c80b705b1 0x3c3c584670ece 0x158c0a8872d01ba)) (q (w 0x940148031012a 0x156c01280290032 0x11a400880250052 0x6609a85ba8023) (w 0x282a012c2e510b5 0xa62348581000a 0x6ec16781b1055d 0x2532018c02d0022)))))) (q (q (q (q (q (w 0x1f1c00e40398072 0x88c406403d88d2 0x504020c19903de 0x94401181af1372) (w 0x6ec41a802d03ee 0x17f402040238b02 0x90c4dc899d0282 0x20d4011885b13da)) (q (w 0x8e01685810376 0x3d416a855b0075 0x3c234801d0022 0xa7c0168467006a) (w 0x3e01882190402 0x3c0f68a010111 0x119c01a80450b02 0x160dd8005005a))) (q (q (w 0x3e011824902ad 0xd40148031000a 0x1601e802d08ce 0x156c0f182130d9d) (w 0x119c01a8469003a 0x4c002816f005a 0x3f416a829c800b 0x4601684670022)) (q (w 0x11400284690f92 0x3a002c013005a 0xa40168467006a 0x59c234887f0062) (w 0x3e00282190402 0x2fc20385e70ba1 0x1df408f83790406 0x17c2ad81e30d9e)))) (q (q (q (w 0x20c2338469000a 0xb4233803502de 0x2e2007c05b001e 0xb4022800f0022) (w 0x284234800500be 0x16234800500be 0x3e0dd808b0071 0x1b22008c00514c9)) (q (w 0x1a3c00e4013800a 0xa600382d28047 0x18a4016c0d50371 0xae403e4031806e) (w 0x16943f880b715f6 0xb608f802d0f36 0x199201cc0370d55 0x5ba01dc11f00e2))) (q (q (w 0x17642d182850062 0xec02b874904ea 0x15643a4878305a6 0x289c51080131466) (w 0x5ba018c07b0052 0x1de455d87b7005a 0x4c38a8763006a 0x144e1402d8062)) (q (w 0x3a020c16f007b 0x1446e400f8a22 0xde02b8036808b 0x12e15c87cd0409) (w 0x119432880570071 0xe6385802d0096 0xd3c10280ed121d 0x20c11b851f106e))))) (q (q (q (q (w 0xde4016803902de 0xe601880350e26 0x268c0f9811d05b9 0x2534045880d01ee) (w 0x12e00285110376 0x194420d80370791 0xebc3e283bd069e 0x8dc08285f90c0a)) (q (w 0x354025816f0106 0x1b3c38983790072 0xd4009802d0e16 0x9d201bc0050062) (w 0xb428881bb106a 0xe451c816e8073 0xe601685a30bb2 0x5bc03980d5001d))) (q (q (w 0xe414287c30f36 0x8bc00d400f806e 0x1da435f84e71372 0x12c02880ef01e2) (w 0x1d843b385110376 0x7942de401b806a 0x6c0b782370106 0x3c387876103c6)) (q (w 0xc401a8013005a 0x6e1508702801f 0x203c0be806700f1 0x4dc3cd868701aa) (w 0x1d24381803b0036 0x21f201bc11f0f92 0x1aac22384d301c2 0x2ba01cc11f0c6a)))) (q (q (q (w 0x17ec12788df07d6 0x17640f480030fda 0x12406b80d9083a 0xafc338847f025e) (w 0xde411c80e10342 0x1a4435786f3023e 0x1c12001c0050086 0x1a4401c800303f6)) (q (w 0x157437980430c9e 0xde408f8901006e 0x21b43e38077156a 0xb401a800f146e) (w 0x1c9a001c0310026 0x8043db855b0046 0x1cb440c87070e46 0x5c404a40038006))) (q (q (w 0x17c2ad887f0e92 0x140b380bb000e 0xe42007c0030062 0x842011c16f046e) (w 0xc003805f001e 0x2641e5802e8007 0x1f22007c00502b6 0x1444012402d800e)) (q (w 0x20c11b85bc804b 0x1fcc05f402f950a 0xc638c81171542 0x99c3d981910451) (w 0x1fa01bc00505de 0x99c3d9818f0322 0xe600281a908b2 0xee3e4855d00c1)))))))) (q (q (q (q (q (q (w 0x12600280870549 0x2aaa025c0610f91 0x29cc0bc86a7030e 0x5bc54280830eb2) (w 0x22d40f581450022 0x1c643a482d303e2 0xbc0b740118ab2 0x15640088783004a)) (q (w 0x1ec022800303e2 0x56444282b28023 0x3ec44f830f01de 0x11fc01c8869084a) (w 0x26a41c687b30dc6 0x1240d4826f02ee 0x9a2012c005089a 0x1a9c55f811302ea))) (q (q (w 0x2a1401882710faa 0x2b0c2ad8083046e 0xf40b78025003a 0xc0088049008a) (w 0x1940f0402f8026 0xaca018c4490896 0x88c05581590922 0xdc11480fb15da)) (q (w 0xc417781770f66 0x1402481a9071a 0x1e9401e8022806f 0x156c3be82750bb2) (w 0xdc00e86cf1586 0x1240228013005e 0xda00ec0030022 0x743968103004a)))) (q (q (q (w 0x4602280030022 0xfc004401d8052 0x49c00b830d027e 0xc2c13481a1085a) (w 0x56c2df813b0136 0x2ec2278267000e 0xdd42064009800a 0x20c11b895309ae)) (q (w 0x1df401e84e702de 0x156c40486cf1586 0x3c003805f089e 0x2ec22782ef0012) (w 0xc008801d0092 0x17c1088005008a 0x2884004c011000e 0x2944078142801f))) (q (q (w 0x44c00d815301aa 0xec030803102ee 0x12400487c9156a 0x20640028003001e) (w 0xe004802d0012 0x240433281810195 0x21b41bc87491592 0x43c51b855d1576)) (q (w 0x33401a8021008e 0x1fda004c0210f92 0x1bdc37686fd0f6e 0x8406680350012) (w 0x24043324009800a 0x7740898375020e 0x2040188a6f0872 0xec3e48abb0352))))) (q (q (q (q (w 0x3340368021021e 0x33402580050012 0x8401680210012 0x3e00285cc8013) (w 0x10e2008c00508fd 0x1420b4017800a 0x7600287b28037 0x272011c0050c0d)) (q (w 0x140954025800a 0xd600280e2805f 0x5da01bc00504dd 0x8640174005800a) (w 0xe6003805e805f 0x51201ec5630e65 0x24001403f808e 0xa004c2f90007))) (q (q (w 0x4b4001404985ee 0x13610d80028097 0xa027c2f50005 0x89c001405185f6) (w 0x16e119800280b3 0xa02ec1a70005 0xa74001405f8532 0x19e176800280cb)) (q (w 0xa034c1930005 0xc94001402f805e 0x1be17e800280db 0xa038c2ff0005) (w 0x9c001406380c6 0xe0868002804f 0x1ce3be84d50f15 0x5ec135803501d1)))) (q (q (q (w 0x8fc00e40358352 0xa240d480350aae 0x24c3be403584d6 0x1440ec407380e6) (w 0x752024c0690092 0x1bda028c247120a 0x6201dc03b1246 0x8403d40198162)) (q (w 0x16b4568843c80d3 0x1e611b881e80ef 0x8dc041802b056d 0x174004897704c6) (w 0x15ca015c02100de 0xee41db80010a8e 0x139c27680790a36 0x1760348a208003))) (q (q (w 0x168c0c2801902a9 0x1f842ec81e7003e 0x70c18e85bd103e 0x1df4041829f0056) (w 0x6611b85590d96 0x1df400c80010f15 0x1dc2ac862d0c86 0x17411b829f0106)) (q (w 0x2be402280411442 0x1b2000c0290026 0x183c0aa80d50226 0x10404180010082) (w 0xa8c56680028033 0x1ffa00fc0010082 0x17640428703032a 0x1b0456c85a306ba)))))) (q (q (q (q (q (w 0xde408c893b0d72 0x18402186f70d22 0x7c35786f90dfa 0x206402080010106) (w 0x7e01687c9008a 0x87c15c81ab00bd 0x402082370f72 0xae0098ac28053)) (q (w 0x16c02f81d100a9 0x1bc0048977036a 0x740c840098002 0xc40d4807f005e) (w 0x14200ec0010082 0x1ca2017c6e90916 0x74391802f0026 0x1c9c004802700ce))) (q (q (w 0x16944388001009a 0x11400f80070032 0x17042ec80288013 0x6404185a90b46) (w 0xc004801d8082 0x7c00080070026 0xaa013ca9f0013 0x156c04a4029803a)) (q (w 0x7c00480290072 0xc40024009804e 0x13c00440058002 0x122c1f68016803f) (w 0x401a80310352 0x245c02b8664802f 0x5c3b389230262 0xc006887d0aba)))) (q (q (q (w 0x21c404180010026 0x183c2d485f50b4a 0x2401080c10082 0x7c00480210f92) (w 0xec348400d808a 0x1c0c38286fd0086 0x7c010800d0106 0x40048041008a)) (q (w 0x260048021005a 0x2410b80e70035 0x56402d400d8002 0x4026800901da) (w 0x416a8064802f 0xdc008401f8012 0x11340048001084a 0x46401140118f92))) (q (q (w 0x1f243918075084a 0x10439386530d2a 0x1c400480e1008a 0x1e4415340238022) (w 0x1045668083004f 0x1f24011800901c2 0x15ac566813c8053 0x464316806b0f92)) (q (w 0x1c0c37b82350266 0xa4327889b0d22 0x38402080110046 0x642008c0710012) (w 0x3c00680050096 0x240008425006a 0x1600880450f92 0x21b443e80830be1))))) (q (q (q (q (w 0xc1da8237146e 0x1040be803f0912 0x11c40c8011008a 0x40028009084a) (w 0x10c0128026801b 0x21b443e8923122e 0x1040068083146e 0x1400880450012)) (q (w 0x1601687c91032 0x1454f801d1585 0x740898096801b 0x5c001806d0036) (w 0x2094006842501da 0x11400480190b4a 0x872001c001000a 0x156c11b80730c2a))) (q (q (w 0x77c0248a9f1586 0x2ec0388063003e 0x4c00180070072 0x140208083008a) (w 0x3cc3e440038002 0xc0bf80210002 0x1619b80038012 0xa003c00b0005)) (q (w 0xcc40014009866a 0x3600a80028017 0x34029803301c9 0x2c0048003000e) (w 0x1e001829f007a 0x1c379800100b1 0x480050006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h39 h59 h79 h94 h95 h112 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1074,Z2170,Z3738⟩,⟨(R u39 (R u15 Z318 15) 39),Z1286,(R u112 Z2483 112),Z3935⟩,⟨Z595,(R u94 Z1538 94),Z2802,Z4047⟩,⟨(R u112 Z823 112),Z1888,(R u127 Z3260 127),Z4162⟩⟩,⟨⟨(R u1 Z104 1),Z1156,Z2253,Z3817⟩,⟨Z400,(R u59 Z1345 59),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨Z650,(R u94 Z1643 94),Z2891,Z4068⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3451,(R u82 Z909 82)⟩⟩,⟨⟨Z176,Z1210,Z2329,Z3877⟩,⟨(R u65 Z447 65),Z1406,(R Z2671 u51 51),Z4008⟩,⟨Z704,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4096⟩,⟨Z964,(R u112 Z2052 112),Z3540,Z964⟩⟩,⟨⟨(R u65 Z238 65),Z1230,(R u112 Z2370 112),Z3914⟩,⟨(R u15 Z530 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2750 u125 125),Z4027⟩,⟨(R u15 Z780 15),(R u98 Z1827 98),(R u63 (R u59 Z3031 59) 63),Z4128⟩,⟨Z1025,Z2103,Z3618,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 (R u82 Z1107 82) 94),Z2198,Z3763⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1303 18),(R (R u112 Z2487 112) u128 128),Z3939⟩,⟨Z612,(R u94 Z1542 94),(R u127 (R u115 Z2837 115) 127),Z4051⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u103 103),Z3325,Z4166⟩⟩,⟨⟨(R u65 Z118 65),(R Z1179 u95 95),(R u112 Z2262 112),Z3829⟩,⟨Z404,Z1370,(R u115 Z2632 115),Z3960⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R Z2906 u128 128),Z4075⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3464,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z187,Z1214,(R u112 Z2356 112),Z3896⟩,⟨Z486,Z1413,Z2692,Z4012⟩,⟨Z715,(R u98 Z1740 98),Z2977,(R Z4100 u124 124)⟩,⟨(R u82 Z997 82),Z2056,Z3560,(R u82 Z997 82)⟩⟩,⟨⟨Z275,Z1234,(R u127 (R u112 Z2414 112) 127),Z3918⟩,⟨Z546,(R u94 Z1478 94),Z2757,(R Z4032 u124 124)⟩,⟨Z788,(R u98 Z1837 98),(R u59 Z3075 59),Z4132⟩,⟨Z1043,Z2115,Z3633,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1115 82),Z2211,Z3794⟩,⟨Z353,(R u82 Z1323 82),Z2539,Z3944⟩,⟨Z617,(R u94 Z1548 94),(R u127 (R u115 Z2850 115) 127),Z4058⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),Z3337,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R (R Z2297 u47 47) u61 61),Z3855⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R (R u115 Z2641 115) u123 123),Z3984⟩,⟨(R Z666 u79 79),(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),Z4081⟩,⟨(R u115 Z950 115),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3489,(R u115 Z950 115)⟩⟩,⟨⟨(R u1 Z211 1),Z1218,Z2361,Z3902⟩,⟨(R Z509 u66 66),Z1425,(R (R Z2721 u55 55) u61 61),Z4017⟩,⟨(R (R u15 Z746 15) u47 47),(R Z1770 u51 51),Z2998,Z4116⟩,⟨(R u82 Z1007 82),Z2065,Z3594,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1264,(R u112 Z2465 112),Z3923⟩,⟨Z558,(R u94 Z1528 94),Z2781,Z4036⟩,⟨Z814,(R u98 Z1841 98),(R (R Z3198 u61 61) u64 64),Z4148⟩,⟨Z1058,(R u98 Z2148 98),Z3680,Z1058⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R Z2221 u123 123),Z3808⟩,⟨Z386,(R u94 (R u82 Z1331 82) 94),(R u34 (R u18 Z2561 18) 34),Z3950⟩,⟨(R u15 Z622 15),(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z4063 u124 124)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3395,(R u82 Z902 82)⟩⟩,⟨⟨Z172,Z1192,(R Z2323 u125 125),Z3868⟩,⟨(R u65 Z440 65),Z1394,(R (R u115 Z2646 115) u123 123),Z3992⟩,⟨(R Z694 u30 30),(R u34 (R Z1729 u2 2) 34),Z2958,Z4090⟩,⟨Z960,(R u39 Z2017 39),Z3498,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1225,Z2365,Z3907⟩,⟨(R u15 Z517 15),Z1437,Z2732,Z4021⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1794 u103 103),(R u63 (R u59 Z3019 59) 63),Z4121⟩,⟨(R u82 Z1011 82),Z2093,Z3614,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1274,(R u112 Z2474 112),Z3927⟩,⟨Z565,(R u94 Z1533 94),Z2788,Z4042⟩,⟨(R u112 Z818 112),(R u39 Z1866 39),Z3220,Z4158⟩,⟨Z1065,(R u98 Z2157 98),Z3688,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1077 18),(R u59 Z2184 59),Z3739⟩,⟨(R u39 (R u15 Z320 15) 39),Z1288,(R (R u112 Z2484 112) u128 128),Z3936⟩,⟨Z600,(R u94 Z1539 94),Z2804,(R Z4048 u124 124)⟩,⟨(R Z824 u79 79),Z1898,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z115 65),Z1161,(R u112 Z2254 112),Z3823⟩,⟨Z401,(R u59 Z1350 59),(R u115 Z2621 115),Z3957⟩,⟨Z651,(R u94 Z1644 94),Z2897,Z4069⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3460,(R u82 Z910 82)⟩⟩,⟨⟨Z184,Z1211,Z2336,Z3879⟩,⟨(R u65 Z449 65),Z1407,(R u115 Z2679 115),Z4009⟩,⟨(R u94 Z705 94),(R u98 Z1736 98),Z2965,Z4097⟩,⟨Z970,Z2053,Z3542,Z970⟩⟩,⟨⟨(R u65 Z239 65),Z1231,(R u112 Z2371 112),Z3915⟩,⟨(R u15 Z531 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2752 u125 125),Z4029⟩,⟨(R u15 Z782 15),(R u98 Z1828 98),(R u63 (R u59 Z3037 59) 63),Z4129⟩,⟨Z1032,Z2106,Z3619,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1109 82),Z2200,Z3773⟩,⟨(R (R Z350 u79 79) u103 103),(R u82 Z1316 82),Z2488,Z3941⟩,⟨Z613,(R u94 Z1545 94),(R u127 Z2841 127),Z4052⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1904 u103 103),Z3327,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),(R u112 Z2267 112),Z3830⟩,⟨Z405,Z1375,(R u115 Z2633 115),Z3981⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R Z2907 u128 128),Z4076⟩,⟨Z917,Z1955,Z3465,Z917⟩⟩,⟨⟨(R Z190 u66 66),Z1215,(R u112 Z2357 112),Z3899⟩,⟨Z488,Z1418,(R Z2699 u124 124),(R Z4013 u124 124)⟩,⟨(R u94 Z716 94),(R u98 Z1742 98),Z2978,Z4101⟩,⟨(R u82 Z998 82),(R u112 Z2057 112),Z3582,(R u82 Z998 82)⟩⟩,⟨⟨Z282,Z1235,(R u127 Z2420 127),Z3920⟩,⟨Z547,(R u94 Z1479 94),Z2762,Z4033⟩,⟨Z789,(R u98 Z1838 98),(R u59 Z3080 59),Z4144⟩,⟨Z1051,(R u34 Z2122 34),Z3639,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 (R u82 Z1119 82) 94),(R Z2217 u123 123),Z3801⟩,⟨Z372,(R u94 (R u82 Z1325 82) 94),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z618,(R u94 Z1551 94),Z2859,Z4060⟩,⟨(R u18 Z891 18),(R u34 Z1917 34),Z3339,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R (R Z2299 u47 47) u61 61),Z3860⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),(R (R u115 Z2642 115) u123 123),Z3986⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2912,Z4082⟩,⟨Z951,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3493,Z951⟩⟩,⟨⟨(R u65 Z221 65),Z1222,Z2362,Z3903⟩,⟨(R Z510 u66 66),Z1426,(R (R Z2722 u55 55) u61 61),Z4018⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u115 Z1780 115),Z3001,Z4117⟩,⟨(R u82 Z1008 82),Z2076,Z3595,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,Z1265,(R u112 Z2466 112),Z3924⟩,⟨(R Z559 u79 79),(R u94 Z1529 94),Z2782,Z4037⟩,⟨Z815,Z1850,(R (R (R Z3199 u30 30) u61 61) u64 64),(R Z4149 u124 124)⟩,⟨Z1059,(R u98 Z2151 98),Z3682,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R Z2222 u123 123),Z3809⟩,⟨Z389,(R u94 (R u82 Z1332 82) 94),(R u98 (R u82 Z2577 82) 98),Z3951⟩,⟨Z624,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4064⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3399,(R u82 Z903 82)⟩⟩,⟨⟨Z173,Z1196,(R Z2325 u125 125),Z3873⟩,⟨(R u65 Z441 65),Z1400,Z2647,Z3995⟩,⟨(R u94 Z700 94),(R u98 Z1730 98),(R (R Z2959 u123 123) u125 125),Z4093⟩,⟨(R u115 Z961 115),(R u39 Z2018 39),Z3505,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z232 65),Z1226,(R u112 Z2367 112),Z3908⟩,⟨(R u15 Z518 15),(R Z1442 u124 124),Z2736,Z4023⟩,⟨Z777,Z1799,(R u63 (R u59 Z3024 59) 63),(R Z4122 u124 124)⟩,⟨(R u82 Z1012 82),Z2094,Z3615,(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1277,(R u112 Z2476 112),Z3929⟩,⟨Z588,(R u94 Z1534 94),Z2793,Z4043⟩,⟨(R u112 Z819 112),(R u39 Z1867 39),(R u94 Z3221 94),Z4159⟩,⟨Z1069,(R u98 Z2160 98),Z3706,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R u59 Z2186 59),Z3741⟩,⟨Z329,(R u18 Z1290 18),(R (R u112 Z2485 112) u128 128),Z3937⟩,⟨Z606,(R u94 Z1540 94),Z2805,Z4049⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1899 u103 103),Z3317,Z4164⟩⟩,⟨⟨(R u65 Z116 65),(R Z1176 u95 95),(R u112 Z2256 112),Z3826⟩,⟨Z402,(R u59 Z1351 59),(R u115 Z2623 115),Z3958⟩,⟨Z652,(R (R Z1657 u95 95) u128 128),Z2898,Z4072⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3462,(R u82 Z912 82)⟩⟩,⟨⟨Z185,Z1212,Z2338,Z3881⟩,⟨(R u65 Z450 65),Z1411,(R u115 Z2680 115),Z4010⟩,⟨Z706,(R u98 Z1737 98),Z2966,Z4098⟩,⟨(R u18 Z974 18),(R u112 Z2054 112),Z3543,(R u18 Z974 18)⟩⟩,⟨⟨Z244,Z1232,Z2380,(R Z3916 u124 124)⟩,⟨Z541,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2753,Z4030⟩,⟨(R u15 Z783 15),(R u98 Z1829 98),(R u59 (R Z3042 u51 51) 59),Z4130⟩,⟨Z1038,Z2109,Z3620,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 (R u82 Z1113 82) 94),Z2205,Z3774⟩,⟨(R (R Z351 u79 79) u103 103),(R u94 (R u82 Z1319 82) 94),(R Z2512 u51 51),Z3942⟩,⟨Z614,(R u94 Z1546 94),(R u127 (R u115 Z2843 115) 127),Z4054⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,Z3328,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1181 u95 95),(R Z2273 u124 124),Z3832⟩,⟨Z406,Z1381,(R u115 Z2636 115),Z3982⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R Z2909 u128 128),(R Z4077 u124 124)⟩,⟨(R Z941 u51 51),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3467,(R Z941 u51 51)⟩⟩,⟨⟨(R Z191 u66 66),Z1216,(R u112 Z2358 112),Z3900⟩,⟨Z497,Z1421,Z2700,(R Z4014 u124 124)⟩,⟨(R u94 Z717 94),(R u98 (R Z1745 u66 66) 98),Z2989,Z4102⟩,⟨(R u82 Z999 82),(R Z2060 u103 103),Z3589,(R u82 Z999 82)⟩⟩,⟨⟨Z287,Z1259,(R u112 Z2462 112),Z3921⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),Z2778,Z4034⟩,⟨Z791,(R u98 Z1839 98),(R Z3097 u64 64),Z4145⟩,⟨Z1052,(R u34 Z2137 34),Z3641,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 (R u82 Z1120 82) 94),Z2218,Z3803⟩,⟨Z377,(R u82 Z1328 82),(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨(R u15 Z620 15),(R u94 Z1552 94),Z2871,Z4061⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3341,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R (R Z2300 u47 47) u61 61),Z3861⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R (R u115 Z2644 115) u123 123),Z3988⟩,⟨Z680,(R u98 (R u65 Z1694 65) 98),Z2947,Z4083⟩,⟨(R u115 Z952 115),Z2011,Z3495,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z225 65),Z1223,Z2363,Z3904⟩,⟨Z512,Z1428,(R (R Z2724 u55 55) u61 61),Z4019⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1781,(R Z3015 u124 124),Z4119⟩,⟨(R u82 Z1009 82),Z2077,Z3596,(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1268,(R u112 Z2470 112),Z3925⟩,⟨(R Z560 u79 79),(R u94 Z1530 94),Z2783,Z4039⟩,⟨(R u112 Z816 112),Z1852,(R (R (R Z3200 u30 30) u61 61) u64 64),(R Z4150 u124 124)⟩,⟨Z1063,(R u98 Z2152 98),Z3684,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1153 u31 31) u55 55),Z2223,Z3810⟩,⟨Z392,(R u82 Z1334 82),(R u98 (R u82 Z2583 82) 98),Z3953⟩,⟨Z628,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z4065⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3432,(R u82 Z906 82)⟩⟩,⟨⟨Z174,Z1199,(R Z2326 u125 125),Z3874⟩,⟨(R u65 Z443 65),Z1401,Z2664,Z3996⟩,⟨Z702,(R u98 Z1731 98),(R (R Z2960 u123 123) u125 125),Z4094⟩,⟨(R u115 Z962 115),(R u39 Z2021 39),Z3536,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R u112 Z2368 112),Z3911⟩,⟨(R u15 Z519 15),(R Z1446 u124 124),(R Z2747 u125 125),Z4024⟩,⟨(R u15 Z778 15),(R u34 Z1800 34),(R u63 (R u59 Z3025 59) 63),Z4123⟩,⟨Z1021,Z2096,Z3616,Z1021⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1280,(R u112 Z2479 112),Z3930⟩,⟨Z590,(R u94 Z1535 94),Z2794,Z4045⟩,⟨(R u112 Z821 112),Z1886,(R u94 Z3222 94),(R Z4160 u124 124)⟩,⟨Z1070,(R u98 Z2161 98),Z3733,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),(R u59 Z2190 59),Z3756⟩,⟨Z332,(R u18 Z1302 18),(R (R u112 Z2486 112) u128 128),(R Z3938 u124 124)⟩,⟨Z611,(R u94 Z1541 94),(R u127 Z2834 127),Z4050⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u103 103),Z3318,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1177 u95 95),Z2258,Z3827⟩,⟨Z403,(R u59 Z1361 59),(R u115 Z2630 115),(R Z3959 u124 124)⟩,⟨Z653,Z1659,Z2901,Z4074⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3463,(R u82 Z914 82)⟩⟩,⟨⟨Z186,Z1213,Z2339,Z3895⟩,⟨(R u65 Z452 65),Z1412,(R u115 Z2683 115),Z4011⟩,⟨(R u94 Z713 94),(R u98 Z1739 98),Z2971,(R Z4099 u124 124)⟩,⟨(R u18 Z981 18),(R u112 Z2055 112),Z3553,(R u18 Z981 18)⟩⟩,⟨⟨(R Z270 u2 2),Z1233,(R u127 (R u112 Z2411 112) 127),Z3917⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),Z2755,Z4031⟩,⟨(R u15 Z785 15),(R u98 Z1836 98),(R u59 Z3073 59),(R Z4131 u124 124)⟩,⟨Z1039,Z2112,Z3632,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1114 82),Z2207,Z3793⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1322 82),(R u115 Z2525 115),Z3943⟩,⟨Z616,(R u94 Z1547 94),(R u127 Z2847 127),Z4055⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z3335,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2276,Z3849⟩,⟨(R u1 Z415 1),(R (R Z1389 u95 95) u123 123),(R u115 Z2639 115),Z3983⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1669 1) 34),(R Z2910 u128 128),Z4078⟩,⟨Z948,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,Z948⟩⟩,⟨⟨(R u1 Z205 1),Z1217,(R u112 Z2359 112),Z3901⟩,⟨Z498,Z1423,Z2710,Z4016⟩,⟨Z719,Z1746,Z2997,Z4114⟩,⟨(R u82 Z1000 82),Z2064,Z3591,(R u82 Z1000 82)⟩⟩,⟨⟨Z288,Z1262,(R u112 Z2463 112),Z3922⟩,⟨Z554,(R u94 Z1527 94),Z2779,Z4035⟩,⟨Z794,(R u98 Z1840 98),Z3177,Z4146⟩,⟨Z1053,(R u98 Z2145 98),Z3651,Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1121 82),(R Z2219 u123 123),Z3806⟩,⟨Z378,(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨(R u15 Z621 15),Z1606,Z2875,Z4062⟩,⟨(R u82 Z901 82),(R u34 Z1923 34),Z3372,(R u82 Z901 82)⟩⟩,⟨⟨Z141,Z1191,(R (R Z2302 u47 47) u61 61),Z3866⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),(R (R u115 Z2645 115) u123 123),Z3991⟩,⟨(R Z692 u30 30),(R u98 (R u65 Z1695 65) 98),Z2948,Z4084⟩,⟨(R u115 Z953 115),(R u39 Z2014 39),Z3496,(R u115 Z953 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1224,Z2364,Z3905⟩,⟨(R u15 Z513 15),Z1432,(R (R Z2726 u55 55) u61 61),Z4020⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u115 Z1792 115),(R Z3017 u124 124),Z4120⟩,⟨(R u82 Z1010 82),Z2088,Z3613,(R u82 Z1010 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1271,(R u112 Z2472 112),Z3926⟩,⟨(R Z564 u79 79),(R u94 Z1532 94),Z2787,Z4040⟩,⟨Z817,(R u39 Z1854 39),(R (R (R Z3201 u30 30) u61 61) u64 64),Z4152⟩,⟨Z1064,(R u98 Z2154 98),Z3686,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),(R u112 Z2250 112),Z3816⟩,⟨Z398,Z1341,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R u15 Z634 15),(R (R Z1631 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4066⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3434,(R u82 Z907 82)⟩⟩,⟨⟨Z175,Z1202,(R Z2328 u125 125),Z3875⟩,⟨(R u65 Z446 65),Z1404,Z2665,Z3998⟩,⟨(R u94 Z703 94),(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z4095⟩,⟨(R u115 Z963 115),(R u112 Z2051 112),Z3538,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1228,(R u112 Z2369 112),Z3913⟩,⟨(R u15 Z525 15),Z1447,(R Z2748 u125 125),Z4026⟩,⟨(R u15 Z779 15),(R u98 Z1826 98),(R u63 (R u59 Z3030 59) 63),Z4126⟩,⟨Z1023,Z2102,Z3617,Z1023⟩⟩,⟨⟨(R u15 Z317 15),Z1282,(R (R u112 Z2482 112) u128 128),Z3933⟩,⟨Z594,(R u94 Z1536 94),Z2801,Z4046⟩,⟨(R u112 Z822 112),Z1887,(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨Z1072,(R u98 Z2163 98),Z3735,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
