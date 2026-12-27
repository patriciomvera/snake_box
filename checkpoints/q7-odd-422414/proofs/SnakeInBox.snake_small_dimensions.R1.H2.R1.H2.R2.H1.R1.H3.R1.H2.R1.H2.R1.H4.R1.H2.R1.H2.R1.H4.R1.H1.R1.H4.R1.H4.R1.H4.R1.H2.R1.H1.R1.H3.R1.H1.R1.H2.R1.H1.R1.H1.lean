import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 15906218155) (lf 50033618231379) (lf 3244303)) (node (lf 10537345173) (lf 1482805) (lf 136904298930391) (lf 3342675)) (node (lf 121506572230797) (lf 11584834534455804051498) (lf 63229100089443) (lf 102264245534736)) (node (lf 12081004712) (lf 126458200129735) (lf 62129722695729) (lf 136351656640566))) (node (node (lf 5033385995) (lf 97318524477583) (lf 1744981) (lf 3162407)) (node (lf 12282175639) (lf 16443220149) (lf 12765570287955625001034) (lf 3514795)) (node (lf 17044242358287) (lf 4094009373) (lf 128108608413863) (lf 117657945423896)) (node (lf 100067236446375) (lf 58829979607051) (lf 134156727894194) (lf 128656685744206))) (node (node (lf 25840603750407) (lf 7583703085) (lf 1761367) (lf 3408183)) (node (lf 119309428072601) (lf 101167352037526) (lf 12839366271999003951132) (lf 3309933)) (node (lf 2214846493) (lf 4228243487) (lf 132506789404841) (lf 131951865233436)) (node (lf 15637815465) (lf 893005) (lf 66528306077785) (lf 133055537627226))) (node (node (lf 720655664502898824) (lf 63225610018867) (lf 118211594469526) (lf 3547567)) (node (lf 10404369013426366930954) (lf 136901614297269) (lf 6510338079) (lf 3539321)) (node (lf 88521357598865) (lf 1630279) (lf 129758144315562) (lf 100067235512366)) (node (lf 129204361732267) (lf 13893157006) (lf 2040033) (lf 1917034)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 1522279351986061395) (lf 3359007)) (node (lf 99516339658901) (lf 4094107701) (lf 136903762043033) (lf 3490135)) (node (lf 121506572181645) (lf 103916399648939) (lf 133606435250403) (lf 123154966773776)) (node (lf 56628540153895) (lf 729161) (lf 16175145137) (lf 119859250413626))) (node (node (lf 112711552868493) (lf 792729753094504590) (lf 7852466261) (lf 3244331)) (node (lf 118209782161559) (lf 31339772796951) (lf 121510733439179) (lf 3309923)) (node (lf 86441664369572064459407374) (lf 103916332548268) (lf 127558852591782) (lf 128653061865496)) (node (lf 3288670247) (lf 120410416455883) (lf 2007157) (lf 1687630))) (node (node (lf 81605370723237347941498886) (lf 91882494582086001678942224) (lf 12617996333166656897094) (lf 3522871)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 121510733455517) (lf 3457393)) (node (lf 2214846481) (lf 3825606689) (lf 1117020816129196200) (lf 100066161770526)) (node (lf 1400875) (lf 13758980237) (lf 1693419988130136120) (lf 128657893703776))) (node (node (lf 792721505079361672) (lf 1378164161762459699) (lf 53332287348809) (lf 3293509)) (node (lf 12550643867) (lf 136901614280857) (lf 6376054863) (lf 3359103)) (node (lf 123705863938201) (lf 47834057990151) (lf 62129722712109) (lf 123156980039726)) (node (lf 128654538801323) (lf 6510207049) (lf 3187075) (lf 136355683172466)))) (node (node (node (lf 92919001391241) (lf 26941189349391) (lf 14430150867) (lf 3490079)) (node (lf 30238650343447) (lf 7852236853) (lf 136904298930329) (lf 3490139)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 1892455) (lf 136349106503696)) (node (lf 56628540137479) (lf 13490512009) (lf 63228563054643) (lf 131953878499386))) (node (node (lf 17043571204107) (lf 1450033) (lf 14832804051) (lf 3506479)) (node (lf 118209782210711) (lf 11437260579666835947542) (lf 120960977617050) (lf 3457383)) (node (lf 87421577519247) (lf 516155) (lf 62129454243881) (lf 86871887822876)) (node (lf 7046832169) (lf 119860593524939) (lf 1675405039931916340) (lf 128657222615126))) (node (node (lf 113811198828687) (lf 132503030849705) (lf 119311441748167) (lf 3522875)) (node (lf 1269787) (lf 66524279136297) (lf 1008927827197329612) (lf 3178869)) (node (lf 2214830097) (lf 1441185969377509408) (lf 1630362445917470794) (lf 119857371365406)) (node (lf 32438747488267) (lf 5302214671) (lf 16712016089) (lf 1835104))) (node (node (lf 1728661) (lf 133602945179827) (lf 66526426882073) (lf 3342663)) (node (lf 14698143899) (lf 1116994424628641944) (lf 6510288929) (lf 3473791)) (node (lf 1008894837821505680) (lf 12027736546106405347334) (lf 132507057873069) (lf 102266795671606)) (node (lf 4094009387) (lf 7583948817) (lf 3293443) (lf 4094009387)))) (node (node (node (lf 1812062219) (lf 11142112670088899674126) (lf 133605361377491) (lf 3227941)) (node (lf 47830836371463) (lf 12685090997) (lf 1794139) (lf 3318163)) (node (lf 1302559) (lf 1548349) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 100617059377319) (lf 50033081294923) (lf 1666395090623021106) (lf 117661569302606))) (node (node (lf 43433863553039) (lf 3288719377) (lf 14564368533) (lf 3277107)) (node (lf 119307280507017) (lf 101717107859607) (lf 53332555817045) (lf 3391851)) (node (lf 87971601760398) (lf 4228341807) (lf 13282160193960348811304) (lf 119857237147676)) (node (lf 11342766217) (lf 630859) (lf 136905641074869) (lf 123159932829786))) (node (node (lf 3288473615) (lf 1080961229026328744) (lf 972895731106496662) (lf 3440961)) (node (lf 32437673615371) (lf 3825541145) (lf 1008927826794610844) (lf 3252619)) (node (lf 6509830161) (lf 1679561) (lf 129207851638955) (lf 131951999451166)) (node (lf 10994520702001000833034) (lf 113813078204559) (lf 1121530463204868280) (lf 136354877866086))) (node (node (lf 1466523) (lf 12550856883) (lf 123709622509781) (lf 3490127)) (node (lf 1286173) (lf 33539064487963) (lf 15101304993) (lf 85771570872336)) (node (lf 160532187676712) (lf 127008023060679) (lf 130307833036972) (lf 123157516910646)) (node (lf 7315267629) (lf 6510157841) (lf 3482023) (lf 7315267629))))) (node (node (node (node (lf 1006706695) (lf 12685025453) (lf 63227757764691) (lf 3375385)) (node (lf 12147957909) (lf 3825639475) (lf 123709622509721) (lf 3359063)) (node (lf 121508719730843) (lf 11584834534455804051482) (lf 194620672491619) (lf 113259361976336)) (node (lf 1368103) (lf 598087) (lf 7584161841) (lf 1490998))) (node (node (lf 5033517067) (lf 96218744414351) (lf 5973385299) (lf 3211559)) (node (lf 14429659287) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3539297)) (node (lf 86441664369572614550798358) (lf 11658617006051033448476) (lf 127008828350631) (lf 119856968712216)) (node (lf 126455515512999) (lf 12175256455500821782538) (lf 134156727763122) (lf 131955220676686))) (node (node (lf 43432789794823) (lf 3288670225) (lf 48934106587159) (lf 3424567)) (node (lf 119309428007049) (lf 100617260679318) (lf 123709890978005) (lf 3342701)) (node (lf 53328528793629) (lf 4094107697) (lf 136904835915977) (lf 136349911810076)) (node (lf 12416524425) (lf 630797) (lf 66528306077753) (lf 136354072559706))) (node (node (lf 792713258540826760) (lf 63225878454323) (lf 1777753) (lf 3178821)) (node (lf 10671595675) (lf 101717107875993) (lf 6376087639) (lf 3187075)) (node (lf 123705863954585) (lf 47834058006599) (lf 129207784521898) (lf 102266258800686)) (node (lf 129205167038635) (lf 113813011087502) (lf 1974497) (lf 133057014022256)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 1522279352254496851) (lf 3408159)) (node (lf 117108525703317) (lf 3825639445) (lf 123709622493337) (lf 3539287)) (node (lf 121508719730837) (lf 103916399648923) (lf 15705358563) (lf 126453501706256)) (node (lf 30239724199943) (lf 860233) (lf 132506990739632) (lf 123157785346106))) (node (node (lf 112161729937549) (lf 96768768688270) (lf 5973385237) (lf 3309867)) (node (lf 12282224791) (lf 31339772698647) (lf 121510733373595) (lf 3342691)) (node (lf 88521357615255) (lf 103916332548252) (lf 127008761233574) (lf 131951596797976)) (node (lf 3825541159) (lf 129206509478091) (lf 66528306159701) (lf 119861129461846))) (node (node (lf 96217938927759) (lf 97318524526737) (lf 12617996333166656897046) (lf 3359035)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 121510733389981) (lf 3482023)) (node (lf 6509830175) (lf 1441185969646010416) (lf 1117024664621220008) (lf 102265185058846)) (node (lf 32438747504683) (lf 15906611405) (lf 1693419987324829752) (lf 131956428636256))) (node (node (lf 1237141) (lf 1378164162030895155) (lf 66526963769431) (lf 3342661)) (node (lf 14698127515) (lf 136901614182553) (lf 6376054815) (lf 3383707)) (node (lf 123705863938193) (lf 56630151012359) (lf 1639370194860736556) (lf 131953073193006)) (node (lf 128655344107691) (lf 7583948873) (lf 3195139) (lf 1982578)))) (node (node (node (lf 110511187435657) (lf 26941189316623) (lf 133605361361107) (lf 3522847)) (node (lf 47830836387863) (lf 12416622771) (lf 136903761928345) (lf 3539291)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 56631493189671) (lf 1179664)) (node (lf 10846928735012546469894) (lf 15638143177) (lf 1666395641519816786) (lf 133053390143546))) (node (node (lf 17043571204103) (lf 3288719405) (lf 16443416787) (lf 3522863)) (node (lf 84628054252200188107210772) (lf 11437260579666835849238) (lf 120960977551514) (lf 3211625)) (node (lf 720663361889681550) (lf 516151) (lf 66527500755017) (lf 100066027552796)) (node (lf 7046897705) (lf 128656686547147) (lf 136905641320661) (lf 131955757547606))) (node (node (lf 113260302041231) (lf 132503030849681) (lf 119311441649815) (lf 3277117)) (node (lf 32437673631771) (lf 66524279136281) (lf 1008927827197329564) (lf 3277173)) (node (lf 6509830173) (lf 630857) (lf 1630362445917470762) (lf 123155906297886)) (node (lf 58827831894059) (lf 5302181903) (lf 16712016057) (lf 128658296356966))) (node (node (lf 1269911) (lf 12550840499) (lf 66526963769429) (lf 3293515)) (node (lf 120409073901723) (lf 1116994424494424216) (lf 12986944728738600517664) (lf 3506559)) (node (lf 1008894837687255184) (lf 12027736550504451858438) (lf 130307900154029) (lf 113261912113206)) (node (lf 7315234859) (lf 7584096333) (lf 3326211) (lf 7315234859)))) (node (node (node (lf 2885804043) (lf 11142112670088899641358) (lf 14698602707) (lf 3260709)) (node (lf 47832447049751) (lf 12416622741) (lf 51133398278219) (lf 3375457)) (node (lf 18144022454295) (lf 4094124085) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 127005338443943) (lf 58829979639883) (lf 134706483716307) (lf 119860592590926))) (node (node (lf 25840603750411) (lf 7583703087) (lf 16443482325) (lf 3309875)) (node (lf 119307817394325) (lf 828762948696850582) (lf 53332555817037) (lf 3457387)) (node (lf 87421510402190) (lf 4228341791) (lf 13282196222757367775272) (lf 123155772080156)) (node (lf 15637749927) (lf 6241755211) (lf 134706416484532) (lf 126458467762266))) (node (node (lf 97316511015053) (lf 1080961228892078224) (lf 118761685926038) (lf 3473729)) (node (lf 50029859659787) (lf 8120639529) (lf 6510338139) (lf 3375481)) (node (lf 88521357631641) (lf 1745097) (lf 129758144512202) (lf 133051511095326)) (node (lf 10994736874783114616842) (lf 13893189830) (lf 778303) (lf 1884262))) (node (node (lf 1728667) (lf 133603213631667) (lf 136903762043093) (lf 3244369)) (node (lf 51131384602653) (lf 33539064422427) (lf 15101272225) (lf 86871082516496)) (node (lf 1417385) (lf 127008023109831) (lf 131957301805228) (lf 126456051843126)) (node (lf 7315365933) (lf 7584096273) (lf 3514795) (lf 7315365933))))) (node (node (node (node (lf 1543626759) (lf 11879686285) (lf 63228026216531) (lf 3244315)) (node (lf 14295441557) (lf 4094074931) (lf 136903762043081) (lf 3408215)) (node (lf 103914654638229) (lf 11584834534455803985946) (lf 194621209362531) (lf 117657408552976)) (node (lf 30239724216359) (lf 5973286983) (lf 1657386792527921200) (lf 113262180548666))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 6241820755) (lf 3309863)) (node (lf 100615985504407) (lf 1499191) (lf 12765570287955624935450) (lf 3162467)) (node (lf 86441664369572614550798350) (lf 103916399665309) (lf 127558852821190) (lf 123155503644696)) (node (lf 126456052383911) (lf 12175328513094859710474) (lf 1099011914909499570) (lf 133054732320846))) (node (node (lf 43433863536647) (lf 7583703081) (lf 48934106488855) (lf 3473719)) (node (lf 6789122479188201341064) (lf 1515577) (lf 123709890977997) (lf 3285391)) (node (lf 2214846489) (lf 4094107681) (lf 136904835915945) (lf 1277980)) (node (lf 15637881001) (lf 14832738507) (lf 1693419988130267224) (lf 1785946))) (node (node (lf 792721505079378060) (lf 63225878470707) (lf 53332287348821) (lf 3195205)) (node (lf 102815008792731) (lf 136901614297257) (lf 6376087631) (lf 3219847)) (node (lf 123705863954577) (lf 56630687899719) (lf 1941613) (lf 117659421818926)) (node (lf 129205167055019) (lf 6510207053) (lf 16644964576) (lf 136355548954736)))) (node (node (node (lf 4764917767) (lf 1433647) (lf 120410953392339) (lf 3440927)) (node (lf 954862087519273109) (lf 7852204085) (lf 136903762026649) (lf 3359067)) (node (lf 121508719730829) (lf 103916399583387) (lf 16242229475) (lf 128652524994576)) (node (lf 56628540203047) (lf 14564270279) (lf 1990771) (lf 126456320278586))) (node (node (lf 112161730035853) (lf 96768768655502) (lf 7852499029) (lf 3359023)) (node (lf 14429708439) (lf 30239992635415) (lf 120960977617098) (lf 3359079)) (node (lf 88521357615247) (lf 103916332482716) (lf 1908841) (lf 136349643374616)) (node (lf 3825606697) (lf 129207314784459) (lf 66528306159669) (lf 123159664394326))) (node (node (lf 113810124972175) (lf 132503030849709) (lf 12617996333166656798742) (lf 3391803)) (node (lf 7969822190145161576584) (lf 3825655833) (lf 123709890928797) (lf 3391859)) (node (lf 2214830105) (lf 1441185969646010400) (lf 1925227) (lf 113260301500446)) (node (lf 58827026571307) (lf 1062970472097464460) (lf 16712114393) (lf 133055940280416))) (node (node (lf 1269909) (lf 102816619602099) (lf 53332287348761) (lf 3162439)) (node (lf 120409073885339) (lf 1116994424628740264) (lf 6375989279) (lf 3408255)) (node (lf 123705863905425) (lf 56630687883271) (lf 1639371844329504812) (lf 136351119769646)) (node (lf 1417261) (lf 7584096335) (lf 3227907) (lf 2031736)))) (node (node (node (lf 109962438246537) (lf 25841409253391) (lf 14698586323) (lf 3178789)) (node (lf 47832447000599) (lf 12685058227) (lf 9150562459341049888920) (lf 3178845)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 1666395641519816754) (lf 136351925076026))) (node (node (lf 25840603766799) (lf 3288719401) (lf 14832836821) (lf 3211569)) (node (lf 84628054252200188107210760) (lf 11437260579116744491030) (lf 120410617757850) (lf 3309929)) (node (lf 87971601793174) (lf 516143) (lf 66527500754985) (lf 102265050841116)) (node (lf 11879653543) (lf 128657491853515) (lf 136905641320629) (lf 136353804124246))) (node (node (lf 113261375783055) (lf 132503030833297) (lf 118211661586583) (lf 3350935)) (node (lf 50029859676187) (lf 3825639449) (lf 1008927827197264028) (lf 3309941)) (node (lf 2214797329) (lf 696393) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 58827026554891) (lf 43435743043599) (lf 16711884985) (lf 131956831289446))) (node (node (lf 1466519) (lf 133603213615283) (lf 66526963769417) (lf 3342667)) (node (lf 14698373275) (lf 1531963) (lf 15101305049) (lf 3539327)) (node (lf 368681) (lf 118211393167559) (lf 132507057627309) (lf 117659958689846)) (node (lf 4094042157) (lf 6510190609) (lf 3350935) (lf 4094042157)))) (node (node (node (lf 5033287691) (lf 11142112669538808283150) (lf 16309215443) (lf 3309861)) (node (lf 47832446984199) (lf 16443187381) (lf 51133398278171) (lf 3440993)) (node (lf 18144022454287) (lf 4094124077) (lf 128108608643271) (lf 102264782405656)) (node (lf 127005875314855) (lf 50033081278475) (lf 133605898215603) (lf 123159127523406))) (node (node (lf 43432789794827) (lf 62125695688721) (lf 14832803989) (lf 3326259)) (node (lf 119307280490633) (lf 101167352135846) (lf 53332555816989) (lf 3178861)) (node (lf 1318945) (lf 4228309039) (lf 13282196226605859799080) (lf 126454307012636)) (node (lf 12416589993) (lf 7315497035) (lf 136355885252788) (lf 128657491050586))) (node (node (lf 88520417992841) (lf 1466419) (lf 972895731106496662) (lf 3506497)) (node (lf 50031738740763) (lf 8120639513) (lf 6510338135) (lf 3424633)) (node (lf 88521357631633) (lf 1745101) (lf 129758144512170) (lf 136350046027806)) (node (lf 10994736881380184383498) (lf 113813011087502) (lf 25636356158) (lf 131957099724906))) (node (node (lf 1728691) (lf 16308953267) (lf 119311441764505) (lf 3342673)) (node (lf 85837127663781805736280084) (lf 32439015923739) (lf 123709823844512) (lf 95667175669776)) (node (lf 1482921) (lf 117661570236615) (lf 1974385) (lf 128655075131446)) (node (lf 11879686315) (lf 12396644405983100600336) (lf 3547567) (lf 11879686315))))) (node (node (node (node (lf 2617368583) (lf 15906250925) (lf 1522266157846528083) (lf 3490077)) (node (lf 12147990677) (lf 7852171315) (lf 119311441666201) (lf 3424599)) (node (lf 121508719763613) (lf 11584834533905444192282) (lf 194621209395299) (lf 119856431841296)) (node (lf 56628003282983) (lf 7047028807) (lf 16175177905) (lf 117660227125306))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 7852433491) (lf 3162411)) (node (lf 118208171548823) (lf 31339772796967) (lf 12765570287405265141786) (lf 3260771)) (node (lf 86441664369572614550765582) (lf 103916399599773) (lf 127558852821158) (lf 126454038577176)) (node (lf 1384489) (lf 12175328519691929477130) (lf 133605831098546) (lf 136353267253326))) (node (node (lf 43433863667727) (lf 7583703057) (lf 47834326425623) (lf 3506487)) (node (lf 7969714099905612644488) (lf 3825655861) (lf 123709890977949) (lf 3375473)) (node (lf 53328528793625) (lf 4094042145) (lf 132506789159081) (lf 95668115193886)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 1693419988130267192) (lf 126458870415456))) (node (node (lf 792721505079378056) (lf 1378133375436881971) (lf 66526426882133) (lf 3227973)) (node (lf 120407194837147) (lf 136901614297241) (lf 6376087583) (lf 3416479)) (node (lf 88521223381137) (lf 56630687948871) (lf 62129722712141) (lf 119858445107246)) (node (lf 102266259734699) (lf 7583948877) (lf 3162371) (lf 1966192)))) (node (node (node (lf 4765048839) (lf 26941189349415) (lf 133605092925651) (lf 3473695)) (node (lf 1237015) (lf 4094074901) (lf 123709622395033) (lf 3391835)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 16242262243) (lf 131951059927056)) (node (lf 56628003266567) (lf 15638012103) (lf 64329148424243) (lf 128655343566906))) (node (node (lf 1171471) (lf 96218677297294) (lf 14564368595) (lf 3457327)) (node (lf 14429905047) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3424615)) (node (lf 88521357582479) (lf 103915929829532) (lf 66528037642343) (lf 1245208)) (node (lf 3288670217) (lf 129207314800843) (lf 1675403390463148084) (lf 126458199326806))) (node (node (lf 113811198713999) (lf 97318524493969) (lf 12617996332616565440534) (lf 3506491)) (node (lf 7969822190145161560200) (lf 8120639543) (lf 123709890863261) (lf 3424627)) (node (lf 53328528777241) (lf 1441185969645944864) (lf 58830516477995) (lf 117658348077086)) (node (lf 58827831877675) (lf 1695823) (lf 16712114361) (lf 136354475212896))) (node (node (lf 1466517) (lf 12282405043) (lf 66526426882121) (lf 3211591)) (node (lf 12550660251) (lf 1116994424628740248) (lf 1843297) (lf 3441023)) (node (lf 1008894837821505688) (lf 12027664488512367419398) (lf 132507057873101) (lf 1425454)) (node (lf 3288703019) (lf 6510206993) (lf 3285391) (lf 3288703019)))) (node (node (node (lf 109962438312073) (lf 11142112670088899674150) (lf 16309199059) (lf 3195173)) (node (lf 30238650327047) (lf 16443154611) (lf 9150593986187708924056) (lf 3244381)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 1612345848116297766) (lf 86871619387416)) (node (lf 10847144912192706764806) (lf 1663051) (lf 1666395641519685682) (lf 1523770))) (node (node (lf 43432789811215) (lf 62125695688745) (lf 16443449557) (lf 3162419)) (node (lf 101715094462601) (lf 101717107957927) (lf 1810525) (lf 3342697)) (node (lf 87971601793166) (lf 516127) (lf 66528037642281) (lf 113260167282716)) (node (lf 12416524455) (lf 128657491869899) (lf 134706483601589) (lf 1753174))) (node (node (lf 1187857) (lf 132503030800529) (lf 118761685926086) (lf 3375425)) (node (lf 50031738724379) (lf 8120639541) (lf 995415378645057692) (lf 3342709)) (node (lf 6509830169) (lf 178126521466952) (lf 130307900137643) (lf 128653464518686)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 136904835801273) (lf 133056342933606))) (node (node (lf 1728663) (lf 16308936883) (lf 66526963769369) (lf 3457359)) (node (lf 981886983952629915) (lf 33539064487979) (lf 123709890961569) (lf 83572547584016)) (node (lf 434217) (lf 127007486189767) (lf 131957302050988) (lf 119858981978166)) (node (lf 3288702989) (lf 7584096329) (lf 3449251) (lf 3288702989)))) (node (node (node (lf 2885902347) (lf 97318524510375) (lf 16309248211) (lf 3326245)) (node (lf 10671562903) (lf 12685058197) (lf 51133398212635) (lf 3490145)) (node (lf 18144022421519) (lf 4094124061) (lf 128108608643239) (lf 113259898847256)) (node (lf 127005875364007) (lf 58829174300683) (lf 134156727894226) (lf 126457662455886))) (node (node (lf 43433863536651) (lf 3288702993) (lf 9003002018649834406036) (lf 3359031)) (node (lf 119309428007061) (lf 101167352135830) (lf 12839352759550854397980) (lf 3244397)) (node (lf 18144022470681) (lf 4228309023) (lf 132506789404873) (lf 128653330300956)) (node (lf 11879653513) (lf 761933) (lf 2039929) (lf 131956025983066))) (node (node (lf 97316511015049) (lf 32439284441139) (lf 118761685827734) (lf 3522881)) (node (lf 50031738707979) (lf 101717107974297) (lf 6510338127) (lf 3449251)) (node (lf 123705863954589) (lf 14228750536) (lf 1062978719843958954) (lf 1294366)) (node (lf 102816082665643) (lf 13893189774) (lf 2040049) (lf 136355146301546))) (node (node (lf 945853788618670228) (lf 16308986035) (lf 123709622509769) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 94902964506261946789871642) (lf 1859683) (lf 100065222246416)) (node (lf 1482925) (lf 126457663258823) (lf 7584194665) (lf 131953610063926)) (node (lf 12684992683) (lf 1728595) (lf 3383707) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf23f7c41908ad 0x1e9a37ec2470476 0x1fc63f287cf07da 0x1ab23f9c0350431) (w 0x1bac30446ad8dd6 0x48c3fac6570c13 0x1f1c29787ce8fef 0x1fee37586568ff3)) (q (w 0x1ff619b80dd0245 0xf7a3ffc0730625 0x17f432f4801809e 0x1abc36f860c8cbf) (w 0xd442fd865c9007 0x34418948058c22 0x202636f86dc900f 0x91c1a8480b8cb2))) (q (q (w 0x203e06e878a901b 0xd7a408c5090a49 0x1bac3164813890e 0xcd41998760902b) (w 0x1b7436f869c902f 0x206629785c48dbb 0x17ec40dc6f30bb9 0x49c40fc611103b)) (q (w 0x208e37485dc9043 0x209e36d88258bfe 0xf7a414c6eb0db5 0x1bac374482b805e) (w 0x1b6a416c5dd0d36 0x1bac325482f8d5a 0x19a434c861c8c97 0x20ce1ab883182f2)))) (q (q (q (w 0x1ac241ac8270b91 0x20e628d88378bf2 0x18b2413c8271031 0x20a431f462d8ff6) (w 0x20ee1d784ac9053 0xf6a41ec2c5057d 0x6ec2a5483f86f6 0x210e20c84ac9083)) (q (w 0x2116050827d057d 0x9f42d385230585 0x17fc1988822908f 0x208e1d583de8bff) (w 0x1afa309c5fd0c25 0x1afe2b586190db2 0x85a424c1e5045d 0x9ec15f484b831a))) (q (q (w 0x213e13d8310909b 0x1d02428c23b06a1 0x183a429c7bf097a 0x1d0242ac62f0d96) (w 0xd841f04857863e 0x4e4039813690b3 0xd3418f873890b7 0x9fc077831290bb)) (q (w 0x218605082be90bf 0xb0a431c08f057d 0x219e28d88658306 0x21a626d84dd0f55) (w 0x1ee2435c0f10961 0x21a643487ad09c6 0xaf2436c0dd0249 0x21be0ce8529038a))))) (q (q (q (q (w 0x21c626d84e10ea1 0x21c43dc84e70ea5 0x21d60e9821890e7 0x21de0a581490e11) (w 0x21e619a83310ec5 0x18da43dc1650271 0x5e413486150dc6 0x21f6058813a8c6f)) (q (w 0x152243fc2cf055d 0x16f2440c38f0a42 0x14dc2c24883853a 0xc644034237846e) (w 0x51c0488126900f 0x192c32b4885867e 0x222636c8666910f 0x49a445c19f0a4d))) (q (q (w 0x223619b834f0fea 0x4da447c0a70269 0x1443b9489180a2 0xcc41a748938ec2) (w 0x1a7e350869e912b 0x1b2c33b465d8cba 0x19e635086788cef 0x1a32321c5f70c85)) (q (w 0x225e34d868d8dd6 0x1932327c5fb0c9d 0x226e30588998dce 0x1e22327c64f0d21) (w 0x21a244ec0e901d6 0x138c3db488f911e 0x1bbc2ee489f8f8a 0x204e23e88128ddf)))) (q (q (q (w 0x1d9e3b380510f35 0x86c450c5f90c5d 0x13a43d6465b8cb6 0x1443b448a389be) (w 0x1443b248a58f3a 0x229645284dd0f32 0x229e3af84eb0f6d 0x22a63e884db0f89)) (q (w 0x172231fc6eb0c7d 0x18fc32b48ab9016 0x191a457c2b3115b 0x184415988b18bf6) (w 0x1a1e36f86869167 0x22de22688b58c1a 0x1832341c6eb0d05 0x1b2c37846eb8c86))) (q (q (w 0x86c317c5dd0c5e 0x18ce2fe86329173 0x1e0245dc19f0585 0x22f63bc877508d6) (w 0x1f3a2fdc5fb0c21 0x8aa308c779059e 0x17bc31c48bf80a2 0xd5a2f7c61b04d6)) (q (w 0x17d430f46398cc6 0xa2c41845f582f2 0x1e4188428b86ae 0x20c60ef861f862a) (w 0x4d2460c3330e91 0x231607788c3813e 0x231e27584dd0ea5 0x4ea464c65d069d)))))) (q (q (q (q (q (w 0x106c22d48cb81e6 0xcd41998892919b 0x23460f28560919f 0x4ea469c3330ef1) (w 0x1afc0bc48d580a2 0x235e284855c8d7f 0x1a3a46cc0f10269 0x1a1634288db8dce)) (q (w 0xf8246ec5090b4d 0xdd41f048df86f6 0x17dc357851891c3 0x66c2a085288bef) (w 0x23960cf822e91c7 0x1ba2473c31f0e89 0x1ba62ee834f0ff6 0x1fee3c6831f0e79))) (q (q (w 0x1d1e19b83350e8d 0x49a474c52f0a31 0x1d3a475c337100a 0x231e46387ad09c2) (w 0x1f22476c5010ead 0x3543dc48ef8a02 0x215409348f18e76 0x157a479c3410436)) (q (w 0x157e1d581e10ae6 0x116a2bac5750b15 0x23de23e88f58822 0xafa379c6a10de5) (w 0x23ee05088f984f2 0x1db2364c5f90d91 0xbba3b2c76508d6 0xd42177c2f102fa)))) (q (q (q (w 0x196c1a842f18472 0x12d247ec5db0472 0x1b7c36748ff87fe 0x29c0ad81348d9f) (w 0x5ec0bf82ec9203 0x63447e87069207 0x136c3cd8767009a 0x1eea3b3c02f09be)) (q (w 0x23f2482c777031a 0x1b9c32048fd831a 0x38c09a49078d9a 0x242e36d85ca9213) (w 0xc4a486c64b0db5 0x1e1a487c2930532 0x13943dc4911862e 0x1b8c2f349138f3a))) (q (q (w 0x5e40008615122b 0x24660e681d5122f 0x1c0248dc5ab0b91 0x24763c2874b009a) (w 0x1b3248fc4770b91 0x74c10e46cd8dce 0xe561ca80149243 0xd3a491c2cf0fbd)) (q (w 0xaea492c2190c5a 0x179c000492784ba 0x7f40f545e78bd2 0xb34167872c8bd3) (w 0x24ae44383049253 0x24b63ca81d30ed9 0x24be3d484df0fa1 0x244c26d84df0f35))))) (q (q (q (q (w 0x244e1b0845889bf 0x24c62ed8265060d 0x247a2fec5fd0ca1 0x63428d465185a6) (w 0x17e62fc8644923f 0x1e62322c3af07bd 0xd42499c79d09ba 0xfec3d14935859e)) (q (w 0x24e629785ca926f 0x1d6249dc1e50455 0x4b41ef493d87f6 0x250607884b4927f) (w 0x12d2499c8a31265 0x4d24a1c0f50836 0x22b4158494580ee 0x28c22c4947869a))) (q (q (w 0x3d425844599026 0x1aee36586ba9293 0x1b2e0ff82030455 0x1ac24a5c1b50455) (w 0x99418145f98bf2 0x1ae637386b88d63 0xc024a6c5010aa9 0x136c3c5494f8bfa)) (q (w 0x254607880ef0f12 0x254e3e384db0f75 0x19fe33186e30cfd 0x1f0a4aac5a90b91) (w 0xebc25a495781e2 0x20362ed880c92b3 0x256e1c8838f038d 0x25763b582390e1d)))) (q (q (q (w 0x25724afc4710b95 0x25724b0c20d0476 0x10e404646fd8dfa 0xd7a4aec07f0536) (w 0x118422d837508f2 0x11fc1ba845e92c7 0x259e20c84b492cb 0x1aba27bc4f708b5)) (q (w 0x13ec09a46af8dbe 0x68c0db82be8dbf 0x25ae262835e92d3 0xd7a4b6c4c50959) (w 0x1441ef496f886a 0x13de27b84b092e3 0x4ea4b9c38d08b5 0x1cc258497581e2))) (q (q (w 0x11e423f835e92ef 0x25ee0bd82f292f3 0x25aa4bec43106bd 0x11c42e4497f8986) (w 0x14642fc82b29303 0x260e0d085268bf3 0xb0a4c2c1b70345 0x262603c898792d2)) (q (w 0x2636055898b826a 0xd5c00089150cc5 0x245612f89168cc7 0x16824c7c2a10b79) (w 0x9ec161499189fe 0x265616282bc9327 0x24e24cbc27b062d 0x13a4381490d921a))))))) (q (q (q (q (q (q (w 0x13a43d149998e0a 0xe341be499b8f66 0x232646484f2933b 0x134e269835d09a9) (w 0x167a26ac41908b5 0x104c258899f8876 0x268e0b188c49343 0x11824d2c3af07b5)) (q (w 0x22b41a8497392e6 0x17bc0bc49a78562 0x12d41e284b08bdf 0x13ac04981229353) (w 0x26b613d85a69357 0xafa4d7c5230a19 0x1b9c30549b184de 0x20b641684f29367))) (q (q (w 0x12844dac8db0dd9 0xe7433149b78bba 0xecc25649b98732 0x22ae455834c9377) (w 0x16624dec0f30625 0x5a4dfc55505fa 0x27060e180178722 0x19ea347c9b30d1d)) (q (w 0x19ee1fe83571112 0xd7a444c4010cc5 0x12924d9c48f0916 0xc424e1c39b01aa) (w 0x48a4e2c2970542 0xec24e3c33b01a6 0x11824e4c35f081a 0x252c11749cb86f6)))) (q (q (q (w 0x128c44b84f29297 0x17cc32a8674912f 0x172a1d2c001074a 0x58409c467585ba) (w 0x273e1d483de939b 0x4da4e8c27b0b41 0x22c434449d381ce 0x275637582b09163)) (q (w 0x48a1eec02f07b9 0x22de19f809b116e 0x275e0ce85410a4d 0x1a224ecc1b50345) (w 0x1134379c5dd0de6 0x207e40f87fc93b7 0xd5a376c6ed0bb9 0x2bc22d466b8cd6))) (q (q (w 0x207640e869093bb 0x17724efc07508b5 0xe041ed46f18de2 0x278e09e813493c3) (w 0x276a344c6a10d11 0x1bd24edc09b067e 0x27962ee83070bfa 0x1bd4324c6610c91)) (q (w 0xb4c330c5dd0562 0x55c41649e7812a 0x27ae0b684fc93d3 0x115a4f6c1630269) (w 0x26c09149ef86fe 0x19a434c86d493e3 0x14524f9c3570b5e 0x1dc15f49f58a5e))))) (q (q (q (q (w 0x27e60ce852693ef 0x14aa333c66706ad 0x1bb2420c5251082 0xc14326c64d0dce) (w 0x27ee15083128dcf 0x27824fec0dd060d 0xeb44b649ff8756 0x280606e84a492db)) (q (w 0x115c23080a9092d 0x19a633483569407 0x167c2d382970b79 0x19fe33f8356852f) (w 0xac2348c6a10d21 0x22c21f4a058136 0x10fe2ac89e08117 0x156a503c14b1059))) (q (q (w 0x19341814a098762 0x282e405834c8c9b 0x26d62ee89b50945 0x5ec506c54b1305) (w 0x28462f08296941f 0x492509c37b08ad 0xb341a84037806e 0x285e21d898e942b)) (q (w 0x231a442c4e11109 0x28c47b48a5914a 0x1ff627387fc918f 0x21ca43fc33310fd) (w 0xcfc4f84873911e 0x1d9e3b38870911f 0x2438c4db112d 0x17cc00045f18be2)))) (q (q (q (w 0x17ae2f580008be7 0x5e2000c5ed0001 0x185c0bc45ed8c2a 0x185e30c81788c2b) (w 0x5e230cc61b02f1 0x19941ab41798c3a 0x177637a85dc86af 0x1a92303c6a10c0d)) (q (w 0x1b8c336461b8dc6 0x188637186208c3b 0x17aa313c6e30c4d 0x1b9430a45eb8dca) (w 0xd5e37283568c2b 0x185a000c6d90001 0x1b6433346178db2 0x199e36286a68ccb))) (q (q (w 0x19ca30cc6c50c31 0x1a642f8466d8d32 0x19a634c86688be3 0x17ca31ec6550c79) (w 0x6ec44045f38caa 0x19ce45188a48cab 0x276a34cc4eb111d 0x119c33446a189d6)) (q (w 0x4841eb46a588de 0x1a1c33b84a7089e 0x1bb437786f111b6 0x1b1618f834c8d4f) (w 0x1b6629985351065 0x7a2371c077130d 0x1b9618b831303fe 0x209432b46f580f6)))))) (q (q (q (q (q (w 0x22062f8863a9067 0x267a447c3a913c1 0x10cc2d348978862 0xed41ed44338b42) (w 0x229604c85f29147 0x198a47bc39707bd 0xd421b1c36906c6 0x17cc35543699066)) (q (w 0xd4440585ca933f 0x276e2f986809017 0xafa4c8c25d1321 0x286613e89f18156) (w 0x2b450dc41d08c1 0x17ec0914a1d86f6 0x197c1a64a1f9036 0x288e419834c9443))) (q (q (w 0x158c512c2010af5 0x112a514c55b144f 0x1acc29c4a2b812a 0x140a516c6150d67) (w 0x19c41b84a2f933e 0xebc5144a318be6 0x28ce1ff845a9453 0x1d1a371c07d0dc5)) (q (w 0x19fc2044a3582be 0x26de1cd89b68cff 0x166251bc0a708b5 0xffc2504a3989fe) (w 0x28f62fa86c29477 0x115a51fc1570699 0x1492520c45f00ee 0x1492521c3790a7e)))) (q (q (q (w 0x14245214a4586f2 0x292616f82be948f 0x156a525c509052d 0xa342d74a4d8a12) (w 0x14a2146c5c50b96 0xaa413345c586f2 0x199434b84be949f 0x15bc1d6855a897f)) (q (w 0x1a5e1b0845e8ccb 0x115a528c5f50d6d 0x19742794a5386f2 0x295600881c68cbb) (w 0x295e295838f0a4d 0x142452683c51411 0x296e13f831694b3 0x1fa52ec65706a1))) (q (q (w 0x1ec2594a5f8102 0x13141d6896d14c3 0x298e03c82be92db 0x28ea532c8331129) (w 0xd9c2244a3b872e 0x1bd603e86f494cf 0x28ca534c48309f9 0xe5c2594a33811e)) (q (w 0x1ec1d984b294d7 0x9ec15e4a6d9376 0x33403580ce94df 0x132c264835e94e3) (w 0x158c1e58a2494e7 0x18a40ed4a258ab6 0x15bc2ad46178c2e 0x121423d835e8c53))))) (q (q (q (q (w 0x12162a1852488f7 0xd7a522c5431489 0x12b253ac493091a 0x3ac2584a7794c2) (w 0x18e016806294f3 0x29ee2f6862703b1 0x29f637786cf0b25 0x16ea53fc2790585)) (q (w 0x147c1604a818542 0x101453345d78bae 0x78c18846f38de6 0x107c2d34a6784f6) (w 0xf2c1e384ac9507 0x2a1613d8312895b 0x2a1e2da82750b45 0x2a262cf807d0b41))) (q (q (w 0xf6a545c61b0bd9 0x57409b4a8d8756 0x289453b4a8f809a 0x2a4e1bd85249523) (w 0x278254ac04d026d 0x20fa54bc3db071a 0xea453b4a998752 0x19c41a983709537)) (q (w 0x3401085f3074a 0x112c22484a10946 0x19c610081e686a7 0x2a7612486150c69) (w 0x2a42515c46d1455 0x29cc2594a9f875e 0x112400683709543 0x1dc22f4aa38896)))) (q (q (q (w 0xd4a552ca1306f6 0xdd45204353880a 0x2a9e1bb83da9483 0x18a2554c3af107d) (w 0x298441d46298756 0x1a0c2244a61875e 0x216042807e9557 0x116a36ec6dd09e5)) (q (w 0x9142fa4aad8146 0x62428b4aaf8482 0x26c09341898a6a 0x2ace1b085149563) (w 0x25ba55ac02f07c1 0x14b42944ab7878a 0x206c34884a49573 0x277620e89dc9577))) (q (q (w 0x12d255ec5b30b3d 0x116a55fc41f01ea 0xd644ff4ac1883a 0x2b0e1da883e93ff) (w 0x228a562c09b0ff9 0x25f2563c35906ea 0x1a341a9497d878a 0xd4e279869b0d06)) (q (w 0x2b2627f81c90aa9 0x12c2565c6690da9 0x75c2aa4acd882a 0x2b4620f8a78959f) (w 0x272a509c0771425 0x2102569c07b00e6 0x121256ac5250726 0x6d40d0448586ee)))))))) (q (q (q (q (q (q (q (w 0x172c2c1835095af 0x1bbc41288090cae 0x2b66202844a8b07 0xc4a56dc4050891) (w 0x2ac09a4add84fe 0x1284342844e95bf 0x2b8e1ba845695c3 0x99e133863d0cd5)) (q (w 0x4e231ec0a50271 0x7042a54ae5809a 0xfcc3354ae78726 0x2bae06b84a295d3) (w 0x2bb62de817f0af5 0x2bbe2f6862703b9 0xa2a578c3fb0dfd 0x6b40fb83c30856))) (q (q (w 0x86207ec0ff01fa 0x120c22f40ff8392 0x12d427c894483ef 0xc7c532428b8966) (w 0x1dfc1f687788787 0x12c1f786fe8857 0x12d2449c7611126 0x299620d846107b2)) (q (w 0xc5a579c2dd0f01 0x14242b14af583ca 0x2be649c877a95ef 0x2bc63bc8af10efd) (w 0x17b257dc5790b15 0x17c257ec233046a 0x13341af4aff81b6 0xf042b64b01899e)))) (q (q (q (w 0xc6c16a834c9607 0x8cc11a817885ab 0x2c1e1d58800960b 0x2c2618a8295062d) (w 0xf72110c22115ad 0x10bc2cf4ad7872e 0x79418a442f886e 0x2c36284842e9617)) (q (w 0x2c3e078809f0275 0x2c464a581a5045d 0x26ba589c01d0749 0x10d44b54b158b1a) (w 0x8b42f4822e92d7 0x2c5e0cd85268bd3 0x242a58cc05107c1 0x1a142244b1b8d06))) (q (q (w 0xf1c1d84685894e 0x2c7e2b18b1d8aba 0x206a565cacb0519 0x6fc00b4b21866e) (w 0x202a00bc06100ca 0x20bc28c480b8a5e 0x20be16e852f0b96 0x289a591c1bb0349)) (q (w 0x2a0a513ca4d0a12 0x16d42d04b2584fe 0x66c1134b2784ea 0x44c104802a9653) (w 0x139c0924b2b8222 0xddc1af4b2d81aa 0x18442448724965f 0x60c1174b31859a))))) (q (q (q (q (w 0xd7c21a84b09667 0x2cde3578516966b 0x24f637d893d0ea5 0x1f4259cc5a90bb1) (w 0x116a59dc75f09c2 0x277c2194b3d80e6 0x2b44ba442f885e 0x24ae495889492eb)) (q (w 0x8bc11881c9063e 0x2cfe09e85db045a 0x251e2ed82cd128d 0x80c5a0c295065d) (w 0x251e18f89469687 0xc4a4d3c2cd134d 0x2d1e09d8b4580ea 0x7aa457c8af06a1))) (q (q (w 0x17a458881a502f6 0x2d2e05688d89693 0x2d3649984df1676 0x118422d838d06fd) (w 0x1c225a7c41b06ff 0x10642d34b5187e2 0x2d560f8891696a7 0x2cd24d3c5db134d)) (q (w 0x118422d89a9071a 0x137c0788b3a96af 0x2cd64d48b3496b3 0x4ea5adc19f0581) (w 0x2d7e0288b5d8156 0x1f445b0c4dd0f6d 0x2cec497805112ea 0x20bc12987be96c7)))) (q (q (q (w 0x3044ab872302e6 0x2c4411582bf0baa 0xd84569895300f2 0x1ec22d846308c2) (w 0x1e2409c8b3f0306 0x1eac071873901de 0x1f4426d8b6309ba 0x24bc028813b01a2)) (q (w 0x5fc031482f9676 0x125c179817306ba 0x6642ea80c11382 0x24344984063857e) (w 0x255c3e087bf05a6 0x11ec2d3858b0e46 0xeac2ac85571026 0x18c3bb8b491646))) (q (q (w 0x2cfc41781c9043e 0x3bc3c480d10272 0x1ce4569895300f2 0x118c230837501c6) (w 0x14409d807b08b6 0x2d8c3d58b3b125e 0x25c43e884dd09b6 0x1eac0568b3b125e)) (q (w 0x136c5b18b3b09ba 0xb3445740638fa2 0x2b45698134905f 0x243643484df1676) (w 0x149429581bb0341 0x24c64cf8506925f 0x74c0e8800504ca 0x86c15982af0a36)))))) (q (q (q (q (q (w 0x205431f86ad042e 0x6342ed83510cae 0x28dc03d813292af 0x1c1c391804d014e) (w 0x116a4cfc15902ae 0x21cc24489c180f6 0xb3c39187c3014e 0x21ce4348b3b059a)) (q (w 0x1d9e3b380ad0271 0x267c383845315c9 0x1c8a4cfc76702b2 0x1d9e053876702ae) (w 0x4d4572c07b08c1 0x2cec439899f0ece 0x254c3dc886909be 0x2c44c54767921a))) (q (q (w 0x243443480631676 0x21cc3b3877690e7 0x21ce0e987c88ecf 0x60c0c682c30ef1) (w 0x225432b88150436 0x1cec11c8151063e 0x254407180790e12 0x4e409a802f009a)) (q (w 0x176c4868953015a 0x1da443484df1676 0x1d9e031876709b6 0x1de2434c0810191) (w 0x55440648959662 0x8e40aa8956901b 0x2b7c59d490d859a 0x25463b38b3b01e2)))) (q (q (q (w 0xc5c1d788730f15 0x205410c81c9096a 0xb340aa83510cae 0x27c03a80770e4a) (w 0x1de43b385db026a 0x1c2411c802f12a2 0x18c3b48b3b009a 0x21ce27f855480c7)) (q (w 0x18e59d8063026d 0x18c59d80f10ecd 0x2546056813480c7 0x2cec031893316b2) (w 0x158c338855a80c7 0x19c61c985288ab7 0x2b7a499c0ad0e41 0x14aa4a9cb3b0262))) (q (q (w 0x74c488495786f6 0x195c40a82190392 0x8e41d783510f62 0x1dc3398705096a) (w 0x176c0ab82cd015a 0x134017806309ba 0x1e0c3b3813100ea 0x4c659d8b4d12a6)) (q (w 0x1374098809f1265 0x1d9a031cb3b00c6 0x18e0318b3b11b2 0x4da098c37906bd) (w 0x1d9c59d806301e2 0x19ce1bd892e80c7 0x61e0c78187122d 0x63e59d80f11151))))) (q (q (q (q (w 0x17b2382c23d0e01 0x2b409d47678c4e 0x63e59d818f11b3 0x85a488c6cd0b2d) (w 0x99415749338c66 0x262e11d8a1492a7 0x85a4cfc45107c1 0xe5c2aa462d8c5a)) (q (w 0x2cc61bd8528942b 0x117a59fc45307c1 0x24ba1c7c393071e 0x4bc5a74b4d86f2) (w 0x137c0c780631676 0x2d8e105857a96b3 0x2cd234bc4630d2d 0x2cd6230845b06f2))) (q (q (w 0x137c5ac8b658836 0x2cec0c7812f025a 0x4b453244df80c6 0x63c26f8063025e) (w 0x116a031c8a91676 0xc5a096c411086a 0x195c12e881501fe 0x8ec2ed898b134e)) (q (w 0x1f440318b6081ff 0x63e03a82bc80c7 0x6343e344df8582 0x269e03b85a29153) (w 0x19c259dc4e30f89 0x9944a34b5986ee 0x2d861c68380928f 0x4ea5b3c5a91155)))) (q (q (q (w 0x11c44054b6981de 0x158a405c5db05ba 0x1c025b5c55d078e 0x1bea5b6c78507e2) (w 0x1c0a5b7c039008e 0x2dbe5b7874d006a 0x1de25b8c0471041 0x2dce1f688a99152)) (q (w 0x1d4a5bac09b0895 0x1dca5bbc74d07da 0x34c3a0442b8856 0x23aa5bcc7910eb2) (w 0x15c42ae4b7b8122 0x2dde5bb875896fb 0x2dac2ae8b630629 0x253e4a785dc96c7))) (q (q (w 0x7645bfc5f10c55 0x2e06079831683b3 0x1e425c1c0f11185 0x11ac4384b8587e2) (w 0x1e141f7870090e3 0x230619b88c0970f 0x2e262d084331105 0x2da25c5c3370ebd)) (q (w 0x30409c4b8d813e 0x1b742e44b8f946e 0x2e4602881a28dbb 0x7fc1894b938272) (w 0x1f425a4b95862e 0x233e1f788ce972f 0x2b7a5ccca5706f9 0x14aa5cdc2c300f2))))))) (q (q (q (q (q (q (w 0x14242934b9d8a12 0x2e8614c8310973f 0x89a5d1c07b0b45 0x14aa5d2c1bd036e) (w 0x10144384ba786c2 0x26a402883b290e3 0xfbc3c24ba9896a 0x1445d5c7010f16)) (q (w 0x4d409d816102c6 0x2eb643c83311716 0x2ebe11781e10bd1 0x2ec616182791759) (w 0x2ece18b81e30de9 0xb7c43c8b950301 0x2e565d882b705c6 0x2ed618b82231719))) (q (q (w 0x2eb2555c3671555 0x2ec415b8b95176a 0x1b2c18a4b959716 0x224c09d4bad83be) (w 0xccc5ca83351716 0x224c4f687789127 0x27c1998b8b172a 0xa4c5d048939716)) (q (w 0x2e861998782972b 0x1d1249bc3ef126d 0xfec3c54bb1897a 0x2e1a5dac7910e02) (w 0x3bc3c54b8781de 0x2ee60b18138976f 0x3bc3c883fb0e01 0x92c5dc8bb70662)))) (q (q (q (w 0x224c198822b049a 0x2eee5c58ba1014a 0x1440258331170d 0x1e142f18b84970f) (w 0x12c07787010662 0x2eec5c38bb700a2 0x2e165c583311126 0x21e25c3c0a5171d)) (q (w 0x224c5c28b8f81de 0xb8c16f81811716 0x25542d24b859742 0x142c34e87931012) (w 0x54c0cf84f310e2 0x2edc5d7846b097a 0x34416285db1772 0x7843c38795014a))) (q (q (w 0xb9c171818110f2 0x1ec03c8ba105be 0x3c43c480e30e6a 0xcc44498b8b170a) (w 0x169411182c28b4b 0x2e84052887900f2 0x3bc5c28b8b1126 0x2e1a2d2c8931716)) (q (w 0x1e403d82c30446 0x2e142d280ef10f2 0x2e2c4498ba1014a 0x21c619887968b4b) (w 0x224e1bf819f00a9 0x1efa4aac9cb1721 0x1c8a5c2c79b07da 0x15225c3c7c308ee))))) (q (q (q (q (w 0x2db43c84b91871e 0x2eee0718950975f 0x25425dec41d06fd 0xfb4387495181de) (w 0x2f061118316977f 0x116a5e1c2790586 0x26a41d9495d92ba 0xccc37f43b3896a)) (q (w 0x2b409d804b1786 0x25d25e2c87101de 0x794079841b1752 0x116c2ea82ee92eb) (w 0x2b42d2895d04f2 0xcbc1894ba990e2 0x2ea403e81df121e 0x2ea643880ef10e2))) (q (q (w 0x29fc467c8cf11a5 0x39446c812f0446 0x21c45e28ba902be 0x29fa097c87112a2) (w 0x120446748d39126 0x15c22d88d305de 0x3bc09d8051178a 0xbbe2d280ad10e2)) (q (w 0x3bc177807d062d 0xd7a097c871025e 0x3cc18a42ef8822 0x25540ae8892919f) (w 0x29fc4ae813b036e 0x2c4077895104f2 0x2366487818091a7 0x6dc40b82791766)))) (q (q (q (w 0x234c05880ef14fe 0x1694438812f102e 0x234e02a813a825f 0x1f6a4aacbb10f89) (w 0x2ea62d6895d8db2 0x1c7a5d8c3fb0ded 0x14b42934bb387e2 0x2c7e0f28b1e978b)) (q (w 0x1f2a5e3c1e50ac5 0x1c0a5a8c79d16a2 0x24de5a88937177e 0x135a5a8c9450765) (w 0x1f425dfc35906b6 0x2e8c56e4bc992aa 0x2f2e12681809747 0x7845be4bcd84a2))) (q (q (w 0x2f462978584979f 0x293a5e9c013018d 0xe6c2524a4f8506 0x2f5e0e9855297ab) (w 0xe4e1c9838d1021 0x28325ecc5450a4d 0x8b2506c17b03c2 0x2f6e0cd85270382)) (q (w 0xd7a5eec41f052d 0x16ba5efc56f0a7e 0x8344974be18dae 0xcac0bf832c97c7) (w 0x55c16683688657 0x140441c86f0865b 0x2b862028ae09073 0xce619c80d71575)))))) (q (q (q (q (q (w 0x1c723b2c7650ed1 0x1c6a55dc79508e2 0x1c925f2c78108e2 0x1f3a5f3c46b08e2) (w 0x2f9e5f3872d08da 0x2fa63d684770e41 0x1ed25cdc0ab1735 0x1f825f4cbe717d2)) (q (w 0x11b43cc4beb8736 0x11b43944bed8e3e 0x142c2d34bef8f92 0x7040dd822c97e3) (w 0x2fd61da83de97e7 0x2ac47c4bf786b2 0x12dc2588bc897f3 0x1bec0ac875297f7))) (q (q (w 0x224067487790ee 0x2ffe023877297fb 0x2a024b5c47f12d5 0x3c41454c018876) (w 0x28062738a008517 0x2b625bac4eb16e9 0x13944e14ad989c6 0xde27680369387)) (q (w 0xb52436c4e710d9 0x13ac55842d58662 0x2c862708b209563 0x262a379c4e50de5) (w 0x5344a3498b8666 0x2d460788b50928f 0x1a12447c359111d 0xcd4492468589c6)))) (q (q (q (w 0x20be199882e924b 0x2ea2196c3330659 0x13b43534ba98b56 0xd4e26d83528d4f) (w 0x21b226ec4dd1455 0x138c56d433b8676 0x28ae19f8ab090db 0x26da558c27f1745)) (q (w 0x138c57049b789ca 0x4300804889c7 0x180625583b48093 0x2b6e21985bd0b41) (w 0x2042570c4b70961 0x140428b4ba386fa 0x30162908b229807 0x301e3d483ef0e25))) (q (q (w 0x8b2604c3670a31 0xdfa605c02f0306 0x4bc606c2bf00fa 0x1ea41b387da981f) (w 0x304e14a82be9823 0xb0a60ac0e315bd 0xe0260bc0ab04fa 0x306658c8bf797ee)) (q (w 0x306e2938a570a95 0x30763d383f10e21 0x307e3ed852f0fd9 0x30860558a6315bd) (w 0x1572611c0a50269 0x188c0c94c2583ce 0x2946528853a984f 0x21ea614c3651111))))) (q (q (q (q (w 0x2dac2bd4c2b8096 0x2e642954c2d8aba 0x298e0558a629733 0x1552617c0ab11aa) (w 0x4bc15f4c318736 0x30ce0f08226825f 0xafa61ac3c70af1 0x9ec5c44c378152)) (q (w 0x30ee26789789873 0x194a61ec26d0301 0x2f943ba46198c32 0x2f9629785c68ca7) (w 0x2e5e07a8b970625 0x167a61fc1e50c3d 0x3b42594c418832 0x3116129822a9887))) (q (q (w 0xc5c18a83271879 0x31260398316988f 0x25ba625caaf0cd5 0x25be22d8461071a) (w 0xc42626c3e70cd5 0x81c2ae4c4f84f2 0x18546134c51985a 0x314e13c8312984f)) (q (w 0xafa62ac3970969 0x67c15e4c57815e 0x2b861ff8ae098b3 0x60262dc2650561) (w 0x6025d2cb95174a 0x274262ec2e105ca 0x178c03149fb93f6 0x206c33c83d698bf)))) (q (q (q (w 0x115c25483da98c3 0x22be2ed88ae98c7 0x1dca632c6f50b45 0xaf2633c79f031a) (w 0x2443904c6984de 0x6342fc47218136 0x31ae047845a8bf3 0x1e1a4a9c33112a5)) (q (w 0x31b638e874b0126 0x1c8438d80930ee9 0x63404887268e43 0x270e46d89c28eeb) (w 0x1f62499c9330bb9 0x2d5a637c781031a 0xefc3314b578832 0x31ce04d82b298e3))) (q (q (w 0x86c10b801b16a9 0x1936198864c98eb 0x21fc28b85a91321 0x202432186af0b8e) (w 0xc5c2ac89ac9323 0x31de07a8abf083e 0x31e661c85cf13a1 0x220a63dc5cf0b45)) (q (w 0x8ec1a74c7d886e 0x32061d6856098ff 0x320e16681450699 0x161e2ae858718a1) (w 0x321613e89a7057d 0x1e724d3c075134d 0x11c4794c87808e 0x322e1a0875e9913))))))))) (q (q (q (q (q (q (q (q (w 0x21d43be818d0fa5 0x6f412c4c8d8436 0x1840df8258991f 0x5143aa41bf80ca) (w 0xb3c1b44c918e4e 0x324e13d85a286d3 0x25ea4efc07d13bd 0xd4092497b82fe)) (q (w 0xb7451f4c9581ba 0x325e5a28134947f 0x2d6a64cc01b03b9 0x326e0cf818f831e) (w 0x326610b8c990435 0x65a64ec18510fd 0x327e10b8219000e 0xc4a650c541162d))) (q (q (w 0x652651c0e904e6 0x2fcc60d4ca58016 0xb242fa4ca78a4e 0x7140c74ca985a2) (w 0x63e445819f1836 0x32ae072815f192d 0x230a656c02f0c89 0x188464f4caf81c6)) (q (w 0x63428b4c9f8bda 0x107c4a44cb18a5e 0x67c02785e89967 0x28560e48a14996b) (w 0x2ba265bc04b026d 0x1aec2a94ae9955e 0x32e629183e08aa7 0x285618b8a150965)))) (q (q (q (w 0x168a65dc22316d1 0x3642f34cbd883e 0x2f660cd8bd8997f 0x52c5114cc18a12) (w 0xeac2b04cc389c2 0x15bc6404cc58ade 0x320602886448adf 0x2a6a663c02f0459)) (q (w 0x60c1124cc9898a 0x1e62665c02f044b 0x25c2f34ccd87e2 0x8a60e48228999f) (w 0x12f45754cd1805e 0x16c621385b095d7 0x1ac2669c6210bd9 0xebc2ad46b18662))) (q (q (w 0x146c1c3853c99ab 0x32fc2f6451b8a2e 0xcc40e9894e8a7b 0x335e32b834a929f) (w 0x16c62ca85b10b31 0x17d430d86d70a06 0x10b42d74cd98bda 0x140c2d6859499b7)) (q (w 0x17c266ec6a902f2 0x85a66fc0410076 0x742534ce18396 0x16141c5853a99c7) (w 0x1d3a29dc1f503f6 0x215410c4ce58e42 0x33a65c482be99cf 0x1582675c5091731))))) (q (q (q (q (w 0xc02676c1fd040e 0x23c3fe4cef83a6 0x33ce012806499e3 0x27e267ac5010b31) (w 0x4c06549f9838a 0x172c21485ae8197 0x28f42b64cf78b8e 0x1bb435c8554947b)) (q (w 0x1adc28d4cf98a02 0xa5414c82bc99f7 0x33fe66f8b0499fb 0x2a0a680c0a51771) (w 0x66426f4a8384fa 0x341616787329a07 0x602135c88104d5 0x24d2683c325064e))) (q (q (w 0x7fc1974d098472 0x382685c313062e 0x872000c0010c0a 0x1dba070c12710aa) (w 0x60c1098605845a 0xd4242ac231005e 0x275434c4d0d8486 0x186419149d58136)) (q (w 0x15ce2b985608647 0x247a30cc3ed0fb9 0xb1c2f64d0f86ce 0xf402180009a23) (w 0x34560f185729a27 0xfa41f284650cc5 0x34662a285289a2f 0x8aa68dc04115fd)))) (q (q (q (w 0x347e0ef8d1d8496 0x1f9c690c3ed0f51 0x2ffe5ff87489a47 0x2bce4948af30e35) (w 0x110439080950e2d 0x349e02381269a4b 0x34a612781990459 0xe92695c23b0dd1)) (q (w 0x63445c43a58776 0x1a2424e844a9173 0x127640d882d143e 0x34b638882cf0dfd) (w 0x34be1a7834d0472 0x1efa3b4c3350ed1 0x2c12698c74101aa 0x179a699c2d70cd2))) (q (q (w 0x137a022c045007e 0xc740bc4d35833a 0x34de33482d705b6 0xd440c182c50581) (w 0x26c3bb4d398436 0x17ec5964d3b8f56 0x95612a8cf2965b 0x236c679c3b90949)) (q (w 0x1dc269ec4bb0dda 0x9c0884d3f81ba 0x350e11880689a83 0xda2496c92d0fbd) (w 0x18840cb4d458476 0xb8c0c04d4795fa 0x352e0e582189a93 0x1be26a6c2650c99)))))) (q (q (q (q (q (w 0x1e426a7c15302b2 0x6346044d5187da 0xb3c23585ca9813 0x355619281809aa7) (w 0x1e9a682cd050e85 0x1e126abc773059e 0x54c39b4d519aa2 0x99420285989ab3)) (q (w 0x35760a983c29ab7 0x4420d1c1b90345 0x17c2104c3290412 0x100c33140df81be) (w 0x112c614844c9abf 0x19ac299828c9853 0x337c2f984b90daa 0xec614811f105a))) (q (q (w 0x209436d846b0082 0x33ca299c6ef0d0e 0x14cc25d882d023a 0x14ce23586ed11b6) (w 0x129a36ac1d313f9 0x6024fec0db0742 0x6346014c2983fa 0x3586069812499e7)) (q (w 0x1e343c88be50f29 0x1e540e987de9ac7 0x1e440e987dc9acb 0x1e5c19d875e9acf) (w 0x35ae05282c09ad3 0x35b63c280470e95 0x271a382c7050f21 0xfc438949c78286)))) (q (q (q (w 0x1c5a6b7c7a90fce 0x12726b8c14b02ae 0x1c5224ec46d0126 0x1cc20a1c1470286) (w 0x50e0a18717029e 0x1e520a3c3670fa9 0x11dc3f6414f88ee 0x53c38e4d738e5e)) (q (w 0x1cbc23687b6829f 0x35de23687269aeb 0x2b2a6bcc3fb0e25 0x34d42864acb885a) (w 0x35a66b487c49af7 0x1f126bec52308c1 0x117a6bfc79701ba 0x2f244164d8195aa))) (q (q (w 0x36161ae84969b07 0x36026c1c4ef1b05 0x74c3f04d8186f6 0x2b545094d878f2e) (w 0xdec22f4a1386f6 0x242e412890a9b13 0xfdc5654d8b8a5e 0x20b441386db07e6)) (q (w 0x26c2413c52f104a 0x11b43d949b18142 0x2fbc3d84acb8e56 0x2fbe0788ade8f63) (w 0x4ba300c3c50c01 0xc94651412f8162 0x36360ad8cae9947 0xc0a692c2a51a49))))) (q (q (q (q (w 0xcc418243038662 0xc1e1988306860b 0xc0217fc33105fd 0xcc443a43018662) (w 0x136e26d8aea90eb 0x27f2270c4e1138d 0x1d43ff49c789ce 0x27f62768c888fff)) (q (w 0x320a4fdc26d13f5 0x9fc63b4aeb8666 0xbc619a82f098ef 0x304a607c0b1181d) (w 0xcc41a54c138532 0x319613f8c649907 0x2752644c3411929 0x13ac45b49d5867e))) (q (q (w 0x22de19a8d0889d7 0x351245cc33d1171 0xcc44f24c95867a 0x32361988c8c93cb) (w 0xda22fcc33d0bf1 0x5d429d43698666 0x14ee2768b7082eb 0xf0a373c3310dcd)) (q (w 0x139463043c38662 0x3186284859e96e3 0x316a639c33f18e5 0xcd44284c5b8662) (w 0x281619f8a0490a3 0x33ba5eac4e517a9 0x139c6444cef8662 0x1b5619886d49913)))) (q (q (q (w 0x14ea661c3371985 0x7f40f4453b8682 0x2aee55d87869a13 0x242a6a2c0d70e89) (w 0xd9c3dd4d8f983e 0x1bda6c8c44d15b2 0x82c6164bb39766 0x1e1c235878a9b27)) (q (w 0x1ebc23887268f0f 0x1f6c60888389b2b 0x365e3f587b70fc2 0x1eda6c7cd8f0fcd) (w 0x366e3e88d9988d6 0x4ba09fc13f0e75 0xfc4386412f84f2 0x8ac0e483049b3b))) (q (q (w 0x284e5098d809b3f 0x21d26d0c0d30605 0x294c1af4da38c66 0x1d146b0875e94a7) (w 0x6a431b4d618f2e 0xc1410e81f5050a 0x22840e988750daa 0x374305860f1132)) (q (w 0x1ecc23587ca860b 0x1e1c3ca4da58fca 0x369e0c185e88f0f 0x6026d4c27918ad) (w 0x9f462b4dab83be 0x36be05788cc9b5b 0x1cba6d8c23b042d 0x55c38e4db385ba))))))) (q (q (q (q (q (q (w 0x27ee4fd8ada9b6b 0x36de13d89691325 0xf826dcc15d15bd 0x36f60278dbb97ee) (w 0x9e46dfc0af130d 0x23ec4c28a7e9b83 0x58446249858142 0x273602589cc9b87)) (q (w 0x17926e2c07d0585 0x25a453f4dc789de 0x1ab4559496984f2 0x72418c89249567) (w 0x372618b8313124b 0xd3a6e5c6e30961 0x59c062462d8c5a 0x116c3db4dcd8102))) (q (q (w 0x2e1a6e7c46308d6 0x2a438b814f0ffa 0x2bc53f40a9811e 0x374613c8316970f) (w 0x52c3984dd383ca 0x52c3a64dd582a6 0x37660a587549baf 0xe5606483950189)) (q (w 0x367a6edc0e91ba9 0xc7436c4d9f8bfa 0xb7451f82d51216 0xd4251fc8250cae) (w 0x1641fc86e91a6e 0x18202cc8250cae 0x29041af4d378026 0x37764638a419026)))) (q (q (q (w 0x312a6efc31918a5 0x19341fb84230506 0x136c1a6882d1a7a 0xc7c25e8d5d01ae) (w 0x206c34888250cae 0x2fc1794c4b8662 0xb0c03f81990536 0x9f420e8dad13ba)) (q (w 0x56c611429b815e 0x378e1b387a49bc3 0xbc619a883305e1 0x21b404c83650cc5) (w 0x2ac4b4436595b2 0x366441646638e8e 0x99a6ccc4ef1792 0x29f42cc83830b5a))) (q (q (w 0x1f6c28084050892 0x12ec3f087b70fd6 0x206c344882d0972 0x99e6cd86ef0d9e) (w 0xd3267ac40519e9 0xc641c186e91a66 0x1fac62984050892 0x20b425c84bb0f6e)) (q (w 0x209432b881b0d12 0x198c3b784ef1b36 0x12c60346639b82 0x1d7c055813b11aa) (w 0x2e2a699c663066e 0x13bc133412f825e 0xbd46e98d3304cf 0xd32331c663054a))))) (q (q (q (q (w 0x1fac5d4835103ea 0x242c41a86570976 0xd325d4c825105a 0x36a416288331bbe) (w 0x1d1a331cd330cc6 0x27ea419cdb70156 0x9ec18b81e50a16 0x1cbc24e875e93f7)) (q (w 0x20cc3db89850156 0x198c4fd8db71b82 0x378c3eb449d8f8a 0x1b9a331cad9089a) (w 0x155451e81fb093e 0xb5c16d850117ae 0x1fac5d487e10fb6 0x1bb435c87971b0e))) (q (q (w 0x2a224fc82d0976 0xb6c68640a98162 0x12e425d80588faf 0x17ec3cb87131ad2) (w 0x35a202cc81b105a 0x1cbc6f0875f0a66 0x13bc3cb8bc9147e 0x163425d84b908d6)) (q (w 0x21e440d882d0bf6 0x1f6c3b787b708d6 0x2a43718dce8a67 0x11ac23b87b70153) (w 0x17d40178d4a9067 0xf843358669160a 0xe0c60882d705b6 0x1e5c4368ba906c2)))) (q (q (q (w 0x18cc25c84bb0fd6 0x206c2ee882d0d12 0x373402c498588d6 0x2f241608de10346) (w 0x1e5c51f872f09de 0x1f6c41684b90976 0x2bc5d482c510f2 0x1dbc43c89850f6e)) (q (w 0x206c2fd80a893f7 0x1dbc43c89850f6e 0x2a624e89fb08ee 0x36fc054849d0a65) (w 0x162054c0a904fa 0x30441f08b5f009e 0x1a243f5886d06c2 0x1edc438846b1036))) (q (q (w 0x15d223bc49d0152 0x37740c08b9104a6 0x26c46068d0300b2 0x2ea439782c51bc2) (w 0x12ec5e487db147e 0x1e5c277882d0972 0x303a299c0af10e2 0x15d619b875f16be)) (q (w 0x2a423b85331b8d 0x15c42c54533893a 0x1e3c0c08985849a 0x53c2ba883905be) (w 0x53e1b0878d0f26 0x7d417c8d3d0db1 0x165c1318351069a 0x195c23985190b82)))))) (q (q (q (q (q (w 0x1bbc36786af104a 0x117c1b087db0662 0x1fac16280af08c6 0x60c0cc8655029e) (w 0xffc03e8dc518ae 0x14cc2318dcf08be 0x2a424e8477015e 0x9540c0414f9b8e)) (q (w 0xb7c1718167005e 0x378415f80591ad2 0x2f2451f872f0142 0x1f6c2fd84b90976) (w 0xcc4277881b105a 0x53c3cb8dc704fa 0xa6c3db846b093a 0x89a054c0a9029e))) (q (q (w 0x1f120a7c2510332 0x11c43a40a98152 0xa6e19a876e84c7 0x243c2d281b705e5) (w 0x2ac13c8bf90586 0x112223bc3370ebe 0x14ce3db849d9822 0x140425b86b91429)) (q (w 0x1f8441686ed04f2 0x2a423b87db0fd6 0xffc1d7849c88ef 0x12dc34484b10966) (w 0xa6c3db882d1036 0xa6e05484771ba6 0x106c258412f825e 0x2a4097882d096e)))) (q (q (q (w 0x36bc6cd412f8536 0x118c054829b89de 0x118c14d412f825e 0x11de03e89f68537) (w 0x73c1a682db1479 0x15542a885ad05ee 0xffc1cb8a7d0b32 0x12dc1df84b10966)) (q (w 0x140432b86cf0d72 0x209437786ed105a 0x1f6c3f587970fc2 0x14ca24ec57d10e2) (w 0x12cc1ff83af0836 0x20b434484b70962 0x4bc24e88711036 0x2a414d8dc70152))) (q (q (w 0x1a6c5558784825f 0x12dc25484f312e2 0x12c224ec3ff0f1a 0x14ce054812f083e) (w 0xc4c20f8a171925 0xa6c416457584f6 0x195629984b70152 0x4bc299857510f2)) (q (w 0x10ec44149f78152 0x27ee13e8a190b46 0x12743db4a159716 0x2e2c50a84190f0e) (w 0x2a42ba84ef0662 0x4bc29989f70caa 0x3a43a38d828153 0xcd46cc412f81de))))) (q (q (q (q (w 0x3704097876501d2 0x1f12097c0a909de 0x206c2fd8833093e 0x15f409788790ede) (w 0x3bc5c5412f9b8e 0x127413387c4893b 0x2e2c416426785ea 0x2a407780e912aa)) (q (w 0xa9459e8266893f 0x1ec24f84630152 0x36f46cb42678152 0x360c071887100b2) (w 0x2ea416282bb0306 0x1cc03c8871025e 0x315a02cc0a904ce 0x2ea402c812f858a))) (q (q (w 0x2a443880790f8a 0x1ec6e7405984ce 0x2a402c826780e6 0x239c6c386e680b3) (w 0x3c45c5449f8f2e 0x8ac0178d608a67 0x1ba437382310392 0x206c3cb85fb11ce)) (q (w 0x3c4075849f0ede 0x16407a80d10a66 0xf6411540598152 0x1ec2c3856308c2) (w 0x37040f28b1f00e6 0x366c0748d82893f 0x164277849f093a 0x2a407a80a90a1a)))) (q (q (q (w 0xd942028ce2893b 0x1f1425c87db0fd6 0xefc071875f024a 0x17ec34486911792) (w 0x344277881b105a 0x2a424e87b710e2 0x21c40978ba886cb 0x2a424e836500f2)) (q (w 0x4be05482670f8a 0x9243af8cdf1ac1 0xb6c30a81790c6a 0xd3402b81ef0506) (w 0x301c37386e90c9a 0x17ec25b883b11ce 0x206c41687970cae 0x1ec07880eb104a))) (q (q (w 0x4bc14d853301a2 0x371c2be8059093a 0x1ec2d340598152 0x2a4285812f80f2) (w 0x20f441a424980b2 0x1cc4b488791b9e 0x1e403d85a30b52 0x2612133c0590152)) (q (w 0x6641ad81810a92 0xb0c2d1829d1106 0x1e4039807b057e 0x9246e380a904ce) (w 0x55c37b405980b2 0x52c3af40a982b2 0x16409e8adf0493 0xa6e09e8ade84cf)))))))) (q (q (q (q (q (q (q (w 0x92413380ab1311 0x1404618436580b2 0x127e44b84d0893b 0x38c09c804b1a9d) (w 0xe02299c13d00e6 0x13c62245498026 0x99c29982488aeb 0x1fb402cc36500b2)) (q (w 0xd964d2850e84cf 0x33ba299c15f0271 0x195c161864b04ba 0x176c316834f0306) (w 0x1cba2c3c31f03a6 0x1c7a31ac7ed1016 0x4f427e4655828a 0x8bc0de8daa8ecb))) (q (q (w 0x139c3af4833845a 0x13943e244e78f8a 0x239c67744e58f52 0x1d7c27687a8907b) (w 0x21e622983da89db 0x1d0a4b4c4791105 0x161e3ca87df0b0e 0xbbe4b282ef12c5)) (q (w 0x13d453b49638752 0x106c6d7837f12c6 0x139c4538063015e 0x26160788acc92c7) (w 0x1c7a1e3c3c714ed 0x2d7c6e5480b9016 0x2fba4c4c96301e2 0x26244b189f789f2)))) (q (q (q (w 0x202c3d3498980c6 0x91c66684e90f3e 0x4f40b181651332 0x266c4b1806317de) (w 0x2c45a7480b9312 0x17844b189891016 0x262644f880b80c6 0x2d7c36f89df130d)) (q (w 0x6645c949998162 0x116c4c382c309f6 0x18c4cc807b00f2 0x161c3b649998162) (w 0x26244cc89628b0f 0x146434b893892c7 0x202432b86ad0a5e 0x258c27246ad8cb2))) (q (q (w 0x202e03185e31016 0x196e428823b0cb5 0x1c624b1c23b0435 0x2054404821b12be) (w 0xd4429686570cb2 0xb1429285870306 0xf6437a850f0586 0x107c03e8477005e)) (q (w 0x57c0b286fd075e 0x21ac09d813d02c6 0x3c45f78b5f14ee 0x176c2f087b70156) (w 0x178c40588a700c6 0x27dc031458780c6 0x161e44f88a70b0e 0x13a63db84e90f51))))) (q (q (q (q (w 0x2bc50d45878b0e 0x210240ac50f0e33 0x25e454688150bc6 0xdec552848108fe) (w 0x12062c3880b00c6 0x13b2405c41b1291 0xeb453b489f8902 0x262611d858492bf)) (q (w 0x2c403186df1b5d 0x139444f858701e2 0x1ec09a44818902 0x227e4fc8d348b0f) (w 0x25e24ccc97708b5 0x634457499b8752 0x25dc17748af859e 0x29dc1d480630836))) (q (q (w 0x25e24bbc8a709da 0x25dc27349798756 0x27de6928ce492ef 0x13d4631837506bd) (w 0x13b403184c3098a 0x2f72276c8a712ee 0x13b427348a78a16 0x225c20e829689cf)) (q (w 0x25f451244ed8a16 0x21fa4bbc897052e 0x3cc64b49f9831a 0x286e0a886f6942b) (w 0x139c03184fb1695 0x5946b74a3d89ca 0x12c251fc06309ce 0x178c51f412b8256)))) (q (q (q (w 0x25fc51e806309fa 0x4ac22d4a3d80c6 0x29c4e6412b89ce 0x29c2c38a36947f) (w 0x28f651e84e49557 0x26ee1ae84131375 0x1c7a51eca3d09d1 0x26141af4b3d88e2)) (q (w 0x5340aa86f8930b 0x22bc04786ac969f 0x1dfc4fc87d48d5b 0x23540778b48915f) (w 0x12040288b1908a6 0x1ab4428445389ce 0x1e0c2f1818d12c2 0x2b02356c0630902))) (q (q (w 0x2b0627389f9815a 0x195a5a4c06309f6 0x14044068b191566 0x1fac39787130ede) (w 0x139c3ed852f0d5a 0x1f8403185e30fce 0x2a945a487ed0d5b 0x58c0b284fb1252)) (q (w 0x139c3c18a3d027a 0x1b7a559c0630902 0x18c27380ad15a6 0x142c20e8a109693) (w 0x28f456084791692 0x2aac2734a1180c6 0xb3c5a786ac9557 0xf7a356c4810f06)))))) (q (q (q (q (q (w 0x2e4627381370c02 0x2e4402686ad0fd9 0x13f45808aab0e5e 0x28f45098ab309ce) (w 0x284428780630bc6 0x286e50d87148d5b 0x178c2e58c1f0fcd 0x5543954aab80c6)) (q (w 0x20343894b938e1e 0xd445c9872f101b 0x18c2f185db0dfa 0x139c59f81389727) (w 0x1b8432f8b92967f 0x143c2f18a131556 0x18c24087831252 0x1db40aa88fc9727))) (q (q (w 0x2e4c39687110fb2 0x24a459f802f009a 0x1ab4231848308a6 0x28f4508850f1426) (w 0x120427387830bc6 0xbba229cab300c6 0x25c41d582ef815a 0x1dba356c4e700c6)) (q (w 0x3bc37e813d1b92 0xbc02684fd13be 0xeac1ef855b144a 0x143403185e309ce) (w 0xbbc03148fd954a 0x2b0435688fd09ce 0x86c0c687fa85df 0x176c32f86330696)))) (q (q (q (w 0x1c4448687d88d5b 0x1b842e48d630e5a 0x1e42d185a90d5a 0x139c3b7895101c6) (w 0x25442ad46ad8dfa 0xd8422886ad0a1a 0xf6c017804d0dbe 0x25e459f897110f2)) (q (w 0x2d2427d84630bc6 0x114c17784831252 0x12042738783147a 0x106c095445180c6) (w 0x139c49f84b28257 0x1ab620f886a88a7 0x139c4bf8cc91309 0x1edc59d8a3d00c6))) (q (q (w 0xbbc451445188a2 0x18c3db847f06ea 0x139459d845106b2 0xbbc27c812a85df) (w 0x2d2c031845108fe 0xb2095c2ef09ce 0x4ac274447f840a 0x1f9c123863489cb)) (q (w 0x58c09e87130fb6 0x13a603184e702ca 0xbbc03184f90d59 0x2c64497463589ce) (w 0x1144273848106ee 0x143c274887989ca 0x13e422983af0c6a 0x139417785e30f6e))))) (q (q (q (q (w 0x1daa229c0630256 0x16a44d344e9915e 0x20243db81351302 0x1cbc5a783510cb2) (w 0x4ac24085db15e6 0x178c37e84c708a6 0x18c078841f0962 0xf8402682ef1632)) (q (w 0x1394273845106ee 0xbbc5c184e68bb7 0x176c3f6463588a6 0xd6c45345db8c6a) (w 0x176e2ed82ef08a2 0x18c2ed83af0515 0xa2e27282ef09ce 0x11441bb836510f1))) (q (q (w 0xd9614584e505de 0x197c026880d0fcd 0x2aac51486e11722 0x1edc23883650a1a) (w 0x1394228835909ce 0xa2c62f84530256 0x3fc3b6436585de 0x3cc09b802f00a2)) (q (w 0x2544a3814d0f2a 0x1e043f487e50e86 0x120457983650f6a 0x114c09584e509ce) (w 0x18c263828b18be 0x21aa07fc72f05de 0x139c07f80f1128a 0x3fe31a845305de)))) (q (q (q (w 0x3fa095c1310fdd 0xf8a031c0630bc2 0x2d3c50d40ff876a 0x1ea45ea87c48517) (w 0x35143e242ef8fc2 0x5240a086f886cb 0x18c06e84a287c7 0x114e60387d088a3)) (q (w 0x1e72240c0471171 0x52c3e444e59bae 0x176e0a2872489cf 0x1d5a31ac14b0ea1) (w 0xfb43f344e789ce 0x1dae69187d08cb3 0x1ce23f7c0d117a9 0x1ce2406c723029a))) (q (q (w 0x1c5243cc7510282 0x55c39448a7828a 0x36d4053890891fb 0xfb43c54909827a) (w 0xf2c44b84d6921b 0x1fda49fca590a12 0x1fde0318aeb0122 0x251e1ac835b09a1)) (q (w 0x1c224bcc3ff136d 0x2a6054872502aa 0x18c0c6862f0439 0x261631a87b89303) (w 0x296428483cb093d 0x28461e88a00893f 0x35a240ec81d05dd 0x1bb430988db1422))))))) (q (q (q (q (q (q (w 0x1f1417a83310bba 0x12dc0a580630ebe 0x1d7c3d485e30fa2 0x91c3864a1193f2) (w 0x28a614085bc9437 0x1ee251ecb850f71 0x28ec5134a5987da 0x27d251dc0631496)) (q (w 0x19fa555c36109fe 0x2ace21183e507d2 0x12dc49f83651039 0x1f8240ec0630662) (w 0x1bb44db88db1476 0xffc2f08a3b80c6 0x207426684cf14a6 0x1f143d48331096e))) (q (q (w 0xfb43e8481d9422 0x1f9c3d4881d1583 0x2aac22b481d9422 0xbbc1ff8397144a) (w 0x1d7c06e84511402 0x1bbc46d86af13f2 0xcc425b87ed0dda 0x18c3ed87e70f8a)) (q (w 0x2b0440e8a110bc2 0x114650887e70f52 0x114240ec141114d 0x25e414b48a789ea) (w 0x1d7a4bcc7e10a16 0x125c416814b1b1a 0x134c2318331096e 0x114421a89470fa2)))) (q (q (q (w 0x1962228c063114e 0x1f4422887a90bbe 0x23f43e44451914e 0x1cec0a087528cb3) (w 0x94c11648a79baa 0x20405180c691fb 0x2aae16b85ec9423 0x1ce259dc1510e0d)) (q (w 0x8ec1a54b3f82a6 0x2d362848b4c9693 0x1bb25a7caf306a1 0x2bcc51149c39386) (w 0x5343984a2380c6 0x1d7a40ec81d0e2e 0x1d1403187e11386 0x277425b8ba10f52))) (q (q (w 0x13e4228879712a2 0x1d7a4e1c4d309ea 0x27ba5c8c7450282 0x2efc49f8b93883a) (w 0x134e26984f51386 0x31fa49fc1410e89 0x134c3e249c3866a 0x1cac166877e89a7)) (q (w 0x2f5e02389809753 0x2f76385818d0dfd 0x18ba13ac2751b55 0x11443cb462f80c6) (w 0xc5413a8312981b 0x303e05782c284eb 0x114a622c27b033e 0x10742d14c5f8bc6))))) (q (q (q (q (w 0x285c0c08b290612 0x3a456e8327064a 0x303462f82530bbe 0x9fc3724c5f89a6) (w 0x244a63fc0e518c7 0x2acc279491387fe 0x182446d869b0942 0x19fa559c0630c16)) (q (w 0x20b4211847507ca 0x1f843e887ed136e 0x163425b84410f52 0x303463f87470bc6) (w 0x1d1e0318c5f09a6 0xc5a666c0e91509 0x3334081832703d2 0x177c3a34ce384f6))) (q (q (w 0x24243a547478f8a 0x28a2484c78b0296 0x115c2d1826b086a 0xacc1b0825d0316) (w 0x46c06d83d70cc2 0x2f5463f8753008e 0x236c321867707fe 0x1bb437786f1136e)) (q (w 0x1f243bc86110736 0x24242c684b70f3a 0x18c40b876f0bc6 0x134c62f8c7e9453) (w 0x178c4848a290492 0x134c62f874708a2 0x178c3a3890919c6 0x242622884d318be)))) (q (q (q (w 0x1e243dc8c7f0c69 0x1d1c2f185df1212 0x13b4269845118be 0x18d64bc87a889db) (w 0x1f1c3bc84810ea5 0x177c276448180c6 0x1d1e072890089db 0x13342678c3b14a5)) (q (w 0x242651d87a89203 0xffc26784cd096e 0x294c1ff890892f3 0x12dc62284f51742) (w 0x25e2514c4cf099a 0x24041bc8815102e 0x242240aca291602 0x28a426784b7102e))) (q (q (w 0x133440a829707fe 0x274450b8ccc9213 0x2b7240ac8151212 0x20542f2490981d2) (w 0x114426984ed0f2e 0x1e144868790902b 0xbc559812692f3 0xfbc387824f045a)) (q (w 0x11041f680630eb2 0xe6c30c4a298b1a 0x33a514ca290c33 0x21dc6b882eb0022) (w 0x41c0c087d11452 0x2424291810b064e 0x2a1c22d8457011e 0x23044fc85e1096e)))))) (q (q (q (q (q (w 0x25e420e89f90f52 0x9fc2d1410b8bc2 0x25e420e810b0b9a 0x173c537410b8bc2) (w 0x10740858c93033e 0x3462085c5e112f2 0x2f640c048c18336 0x42c5938909064e)) (q (w 0x1784276845112f2 0x262a085c4d3102a 0x1dcc38f81570cba 0x1976031879d0f46) (w 0x1866031861907ad 0x28a62f0890912f1 0x25e4514810318c5 0x11c5bd4a298bc2))) (q (q (w 0x22543a987250476 0x51403187790f96 0x28a251dc7530e4a 0x134c22888150216) (w 0x1074480410b89da 0x42c3cd87bf14b2 0x1e5a085c4ed09a6 0x205622884d31212)) (q (w 0x285c4e88ba10c69 0x20542858897096e 0x1f14228810b0f2e 0x42e276876b0bc2) (w 0x27ba02cc06300b1 0x296a228c431086a 0xc6430f44ed81ca 0x40c52d4635869a)))) (q (q (q (w 0x42c0f284d31212 0xf2c1e288d0902b 0x205640a8c0c912f 0x24062848b4d12ed) (w 0x1f94637804712c5 0xc424b1c7a70eba 0x8740e483170206 0x22bc0c6804704ba)) (q (w 0x40e3ea877f0eb2 0x52438580131421 0x13fc65887551922 0x134c64a83b1144a) (w 0x18c37786af0216 0x30343d481030f06 0x1dbc5808c3b099e 0x1bc445086ef0c86))) (q (q (w 0x42c40a85e31202 0x1dbc4b1806309a6 0x178c48086f11142 0x27e4031810b102a) (w 0x205c2698c3b09f2 0xb3c4c84103902a 0x40c61d89dc89f3 0x3764240410389a6)) (q (w 0x24cc1b48c67031a 0x242c296858b0462 0x1d72240c063059e 0x1e0c24087cf140e) (w 0x2e4c23184970e8e 0x7240318451096e 0x13441e583c50ac2 0x251c60684d308a2))))) (q (q (q (q (w 0x127c40a88170ede 0x1d52240c10b0206 0x1ea23a3c18d0eea 0x12042f248af9582) (w 0x127c6e044818206 0x205408184810216 0x12062f08103981a 0x4dc09d81070ffd)) (q (w 0x6343bf481581ca 0x86411d89018faa 0x72440a802f043a 0x1774319876f09da) (w 0x1d62276c81700c6 0x20563ea877f17ae 0x13b440a83ed1475 0x2e4c23184890cba))) (q (q (w 0x72440b876f096e 0x303444b85df0ac2 0xf141e5810309a6 0x42c24f845109a2) (w 0x2132269c481128e 0x303468a8c5d015e 0x40c22884d1078a 0x42c240849f128e)) (q (w 0x22cc693410389a6 0x54c39f410b80c6 0x1cc40a886fa88a3 0x127e6ac879c8903) (w 0x134e3e7814b0eb9 0x1202276c0631369 0x8c466543e387c6 0x19241a881270566)))) (q (q (q (w 0x1206031865f0c26 0x48a32ec0630db9 0x18c093412380c6 0x11260318448824f) (w 0x492279c06309e5 0x18c094412580c6 0x129603184a48253 0x1282251c0630945)) (q (w 0x18c22644a180c6 0x113e031844e889b 0x129a225c0630895 0x18c1eb44a780c6) (w 0x1b76031888c87af 0x23ca40bc0631041 0x18c475482180c6 0x20b6031882c909b))) (q (q (w 0x1982446c0631191 0x18c4f3466180c6 0x20960318824912f 0x177241ac0631069) (w 0x18c37745dd80c6 0x1bb603186ec8ddf 0x1bc240dc0631035 0x18c4f246f180c6)) (q (w 0x23260318a1e9167 0x2a8a2ffc0630bfd 0x18c19c48eb80c6 0x20e603188388673) (w 0x27a2479c06314f9 0x18c196494780c6 0xf0e03183c2865b 0xda2326c0630c99)))))))))) (q (q (q (q (q (q (w 0x18c4a7436980c6 0x1ba603186e8929f 0x24ca4b1c06319f1 0x18c45c493380c6) (w 0x25de0318d3c9173 0x3572373c0630dcd 0x18c64a499180c6 0x27960318d2a936b)) (q (w 0x209a4f3c0631a99 0x18c6c7482780c6 0x27be0318d8a93d3 0x3642070c06301c1) (w 0x18c4854a0780c6 0xbc603182f09217 0x160a331c0630cc5 0x18c40f458380c6))) (q (q (w 0x287e0318d26903f 0x99a512c0631895 0x2cb440d406380c6 0x28a6348881a84cf) (w 0x113251dc22b0edd 0x27dc3a44a538d12 0x16d40c047218e42 0x22d422749f79512)) (q (w 0x29665918226916b 0xb1453ecc9b0edd 0x2ace4e1834d1547 0x89c5cc81e10a1d) (w 0x9bc62b4ac18496 0x2c8e069812484df 0x49a596c0ed188d 0x6ac10b4b4d99ce)))) (q (q (q (w 0x2c0d58b5496f7 0x49410d8219003e 0xa243098633024e 0x2e4e20d89ca96ab) (w 0x6742a082e314a9 0x15ae0e9856a94ab 0x327a528c1b314a1 0x2d541a74b7b96f6)) (q (w 0x34e25aac65f06a2 0xd2a5ebc65f0c66 0x17c40bc82c70636 0x6140c581cb03a2) (w 0x197c319821b0432 0x17ec40d434b8666 0x4e261dc129181b 0x27c09c4c4580e6))) (q (q (w 0x31764128cd69897 0x22ca4f2c33513c9 0x26bc1f04c5f83a6 0x794027822f0aba) (w 0x322c11e87f2935f 0x9e4624423d8232 0x312646d84a68fe7 0x31fe07a80770765)) (q (w 0xafa64ac22307c1 0x67c2954cb185ca 0x2fcc2c48c1a9997 0x15c45b14cd78a4e) (w 0x101427645718aba 0x3396344886c99c7 0x1f7a673c405094d 0x1a3c2534cef8a02))))) (q (q (q (q (w 0xbac174818099f3 0x3436132879085d7 0x33e606e8cf90675 0x1dc252ec82514b9) (w 0x3236646878d1172 0x1e2268ac4050945 0x113a68cc79309c6 0x1b1439d4d25880a)) (q (w 0x23c43fb4d278f16 0x20ba3fbc7790e4a 0x2812417c091028a 0x79431a4d2b84ba) (w 0x11c4049844a9a67 0x34f612383689a73 0x113a68ec1e11a39 0x111c1eb4d458d12))) (q (q (w 0x1bb2223c6790252 0x11c09449119222 0x288651085dc9a97 0x48a267c4cf1a81) (w 0x20140924d4d8fea 0x35660de8068900b 0x962543c07b150d 0x1bc26aec17d02fe)) (q (w 0x6941134d618d76 0x360e11d882e9ac7 0x2cba6c5c6450a15 0x363e1ef83e10752) (w 0x17ba6c8c3771349 0xd3415785ef850a 0x914120865f0c92 0x28b26cbca5d0bba)))) (q (q (q (w 0xe6c2534a2d8362 0x1df46d5c4051b33 0x1d6a6dec7770ee6 0x1d343a887571b56) (w 0x32363198c8c8eb7 0xe8a6d5c3c507b5 0x11a433543a38772 0x2be43c04dbf88ca)) (q (w 0x31361f58c4c95f3 0x1ba26e4c07515e9 0x206a6e5c151063e 0x375e1b38a5394a6) (w 0xc0fa828f122d 0x2d41a880b3035e 0x90c5554003824e 0x2ce1a7834d047e))) (q (q (w 0x2d61fa83f90c71 0xf7c1f0838d156d 0x2e2c0a086c4835f 0xb7c6a442438232) (w 0xe001834c851f 0x26b21facd4d0699 0x29bc0cf80770a16 0x2e2c3764d4983ca)) (q (w 0x1fac27187c49a9b 0x1edc047829d134e 0x4c1ba80c717fa 0x13f425b8b01098e) (w 0x60404484cf1366 0xf841b08801072e 0xb40304ddd809e 0x1fa6efc3c50026)))))) (q (q (q (q (q (w 0xa8a6f1c0c90526 0xcac6f180b700ea 0x231c1c08c61135e 0x18402783e1076a) (w 0x10f40c0802d135f 0x25fc4be835f0876 0xf140d78ddf0af6 0x378e6ee804f1002)) (q (w 0x11246f2c6891035 0x9de13b87ea9bcf 0x379c1ff840500fe 0x21e403080bd0172) (w 0x1edc4e783c90302 0x13f423184831366 0x22445c58ddd1bc6 0x13c1f083611002))) (q (q (w 0x35866b08554939f 0x7944d98b950191 0x2b244e24b95960e 0x1fac3f085a30b4e) (w 0x1bc434286bb080a 0x13f423184830f6e 0x1b403d8b950c02 0x3dc039818100f2)) (q (w 0x20041cb8b8b10f2 0x34402783e106c2 0x27164d984fc8d0b 0x1d42255c4ab0752) (w 0x2b26436844d1a76 0x2b226eec2cf0f29 0x168c6f1c7eb1bca 0xa5415089b100f6)))) (q (q (q (w 0x9c03081170186 0x13d424189b30f6e 0x13c1f0836108c6 0x22440084ab1716) (w 0x40469b8b009bcf 0x6046f384fd0203 0x273c62584ab0d0a 0x2e52255c04f1002)) (q (w 0x40407b807300da 0x200427e86010302 0xda43ae4101809e 0x26c43c184eb0c03) (w 0x1843db80c30302 0x120c24889b30792 0x2004068810108c6 0x12ac02783e106c2))) (q (q (w 0x1e0c35086008203 0x30c0c089b10c03 0x26cc1e480610f6e 0x200423184830922) (w 0x12ac02783e106c2 0x273e5c58a5c8d0b 0x25f421d843d135d 0x13c6ef84d7005a)) (q (w 0xb1452e49af878a 0x26bc580801317fa 0x13f41e281810af6 0x12ac40081010d0a) (w 0x8c4127824b04a6 0x377c4bf41019716 0xea44d984fd098e 0x12ac62581008957))))) (q (q (w 0x406400804f0496 0x1802255c04d10b5 0x1cca300c49108c6 0x118c35086010282) (w 0x60c6c389328c03 0x187c3af86010582 0x2e406180bd022e 0x1841b081fd0406)) (w 0x1edc11883e1037e 0x2e65c5876f0906 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320675157441081589766),(1,435608955238943129185374137743920800645130),(11,7342524800849396482188),(27,86441110967250403264249873),(34,213860313587727),(36,2877899249878648832006),(44,1117019163706990689),(49,136354878382177),(66,7859258829188887683222),(69,73752592536779443454320793),(84,123155504037921),(89,117277610963795847858618385),(90,213311766036497),(92,179610698165800634421141333142638440563097809405984908),(101,65289410679054060817121425),(111,1824007880823758854),(112,153518771299465282552003215374),(126,47189460052423139313180927008348282906),(127,8634058125027982229646),(128,68009715102602758882271377),(129,1094496220117393614),(133,1602463880180344178788912194641942),(145,10551816850933027127318),(146,10551816850933027127310),(147,10551816850933027094542),(148,10551816850382935736334),(149,73450766923757856256327884),(150,121510465020054),(151,16309305499),(152,1040449725651321031),(159,8264843959342521901081),(161,711654513232846881),(163,8855473044873370263623),(167,1085468127255675049),(186,111234457600773039487164461),(188,222104838832168),(195,3800263492206267260938),(196,13208413748962376736809),(199,9150666051479267631279),(209,126455515504777),(215,121510599188622),(223,72541969418522507976229004),(236,2140029502325308604422),(251,1013428126947156118),(260,544750745893543643508466991252),(272,100067437764751),(274,792729753094307879),(276,792729752825872427),(283,13577348635934796931113),(286,11142342353119804121105),(289,1441184320109928477),(292,10603995169),(298,8892109854235006476430),(305,91277847339953085911261215),(307,3357586662186302021646),(309,4206118886174890213382),(311,118209849516213),(314,8965964399368870363290),(315,12148170866),(325,85772108693537),(326,113652751966364216383438932),(327,101717107900569),(331,1117026313418997970),(333,100615985512481),(362,1441184319908610073),(373,136901614207129),(375,12766200861180407021594),(376,30789479956497),(383,11584825526706189451290),(384,1414163272303001642),(385,1414163272303001626),(386,47688366808425346987982027124308697102),(387,1414162721943142426),(401,2250764014361208225820),(405,12685099164),(406,53330005327897),(412,3394610777814538248221),(413,10551947470165694996494),(421,15975146110450277933070),(425,19109802627395240610011181250073182240),(427,216059672625224),(433,3210111814629971255306),(434,119857236893723),(436,66524144861216),(447,1035946125889749142),(455,128107534688406),(457,1094503917571219657),(458,55616786528941771532173456),(465,1486237360290619402),(466,3911128621277757128710),(473,1053962723422486682),(481,32438814507037),(483,130306893635789),(491,1504245711217672206),(494,113813011087375),(497,86871888756769),(506,18740564065534770753519638),(533,1080987069697146934),(535,1094498968695120082),(537,133605831123122),(543,71032878427068147458179243),(547,71285652258539413023539938014699667470),(548,1540279456911474758),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(552,1053928081825996833),(553,15034073232),(556,968389382297403545),(571,14161477815),(573,136903762043084),(575,112162065580173),(576,8782716688776558158784072259985430),(578,1121523315976560841),(590,109412029908202684592807978),(591,1008919576698273825),(592,1558296054712647754),(593,1558296054712647706),(594,1558296054712582170),(595,1558295504352788506),(597,113810192195729),(598,130306826453197),(607,3431499767861029175324),(615,68009641239055374371422353),(617,1117015863494377505),(618,1094495120471548054),(621,12765583798204147130397),(622,12618009843415447429145),(623,12349530278),(624,10551974491763392094230),(625,34760011924705551143452694),(626,1008919576832491553),(627,1053965468711075873),(628,767595368392434672892147269682),(629,26599578080272879938953242),(630,414381199000584218),(633,1585320401323098144),(635,68010157995616555272192150),(636,127248408177052279909048358),(653,891425031574052344718489354278),(665,1013397337870090382),(669,355810211233259542),(670,17833574498879822037737478),(676,8486466153638326837385),(681,1914089222441812010),(685,1058470170803519662),(687,8670987641972487217325),(693,110016271317445334008168491),(695,1085496717511073962),(696,8670987630975223414938),(697,1058458625931321514),(698,1085481321395208337),(705,4464621020978277187616),(707,116009215451286),(722,12416393279),(728,112443752355270242096021554),(738,1044962121573015718),(747,75264229494205337832972438),(749,1008889885857423391),(750,3539006),(755,26105430022),(756,1053944579131490446),(757,26373865478),(758,213308745809960),(759,4206132400272307486760),(760,27179171846),(761,27447607302),(762,224853617901608),(763,1896072624640409638),(764,31435871654542306642878486),(765,3514655),(766,3547451),(767,3383355),(770,96768164479022),(771,3514653),(772,3383583),(776,1117015865104793657),(777,3547423),(778,216057524879400),(779,32038452888361113923944458),(780,827016490425324027076103684110),(781,3187043),(782,3187015),(783,12617998506),(784,3186983),(787,3186987),(788,1085496717980852429),(790,18740564029514220810059808),(791,2482238),(793,3547439),(794,11806758473767080886304),(795,4206100871776381009960),(796,213310893555784),(798,824246703410585742),(799,3383607),(801,3449143),(802,129207314800782),(804,3547447),(805,3383611),(806,32989308665882),(807,2842939),(808,13872496542762679066649),(809,9150548930945954291766),(810,927825091356794911),(812,1053965468308422689),(813,34154442052605834376249358),(814,36574286124867380446691360),(815,3547457),(816,279253966913945622),(817,846824135369716858559388114966),(818,1085496717980950733),(819,3285347),(820,222656742391880),(821,224306009833544),(822,3318091),(824,1040450824424702118),(825,8523413693780991590574),(826,1693419987324829721),(827,3481935),(828,3514703),(829,3542153207406987378704),(831,4206245004558790656072),(833,3383639),(835,3449175),(836,3514711),(838,3383643),(839,2842911),(840,3514715),(843,118207567044679),(844,10551929453568162258970),(847,3514721),(848,396364600662482975),(850,1824024375511933004),(851,225331384312137681361747558431),(854,133605428519071),(855,3449191),(856,11585073225236054728730),(857,14462751814677760114728),(860,3416427),(861,3481963),(863,4021867631414115401768),(866,11806195462790361382941),(868,3481969),(869,103915594293390),(870,3416435),(871,3449203),(874,94904624852840169098043423),(876,36573880323514957748928556),(878,2213825479221526577166),(879,1013429223841546390),(881,126457998663854),(882,1053945129088696474),(883,32989308600346),(884,34088887386144),(885,2547999),(886,3407934),(887,3440702),(888,3473470),(889,34760417753075723381891134),(890,128657021952174),(894,131953073455153),(898,8855274904080005603375),(908,133605092802743),(912,963870386419859479),(931,69519064483545852848431127),(941,7018312956572696246439134701535258),(946,123709823844385),(947,164380478373928),(948,123156980039743),(949,16107962574),(954,69518842685763405895426071),(963,9150593984536695742522),(984,8634085150470546735193),(1003,11806461176816637050897),(1015,12765845015779298992207),(1016,1117024664017289336),(1017,102816619511959),(1018,2629919),(1019,37222805897928568520544986850543271967),(1020,9150621011627119288416),(1021,1035930179346415677),(1022,10551947470165694996502),(1023,12617998487),(1024,113813010899089),(1025,2941215),(1026,18740416455553384058142734),(1027,102816283074587),(1028,3449209),(1029,120960977658043),(1030,981870490875019297),(1031,8264979067335235330075),(1032,1094503917638443206),(1033,119311441690777),(1034,4868347812306426644713306709155882),(1035,279240771163570190),(1036,13872496542763753201752),(1037,3506238),(1038,86871888822305),(1039,3357586677029776121878),(1040,14508844000472858901004302),(1041,129206509478030),(1042,3383358),(1043,299615948062349128209265049632),(1044,3088695),(1045,13893189647),(1046,436899747295903776),(1047,247724370334834713),(1048,103366643802285),(1049,6899915548466227757198),(1050,544999332492329016),(1051,3481959),(1052,4243233078742872473638),(1053,1058466873409683663),(1054,11585257898659300130863),(1055,127008023109834),(1056,9150666051479267770566),(1057,1094495670428688586),(1058,133603012305049),(1059,8966158066798841749654),(1060,1058448728514674830),(1061,91277699689437103546294314),(1062,2066251526631850164238),(1063,1094478076094898346),(1064,1441214006924009504),(1065,8855419025868775497821),(1066,3288653839),(1067,1080949679992578107),(1068,13892698183),(1070,792347517355601882278124781600),(1071,133603280773279),(1072,101167352135833),(1073,101167352135703),(1074,100617260548135),(1075,108205613165563492789141574),(1076,7969822190145430036630),(1077,120960977617055),(1078,12618090910408166268998),(1079,1040440377856114857),(1080,1523775),(1081,1630427866859126826),(1082,11142315338119512449038),(1083,123155906691105),(1084,981871590655082529),(1085,1013397337400287374),(1086,968374535870169230),(1087,1396182408629731366),(1088,20602503174),(1089,136355885252793),(1090,10551974489564368805902),(1091,2629947),(1092,27506272503542194532073478),(1093,1044962122311065775),(1094,29319845722915176140111904),(1095,1035948325181448397),(1096,932341340871843994),(1097,532377693099126095157727985807),(1098,8265118744350733107257),(1099,4464503913093844582425),(1100,3416379),(1101,2580767),(1102,86322065391674),(1103,127008761110697),(1104,3481903),(1105,1053962173465329862),(1106,1842020078430904330),(1107,123155906789409),(1108,8486511180284925698087),(1109,36574286084318489246892064),(1110,2629943),(1111,15034073201),(1112,2810167),(1113,32438948806682),(1114,1292580927314640918),(1115,11806461172968749006865),(1116,463901001410535438),(1117,1040432131183337622),(1118,9150593984536427307062),(1119,932341891634380959),(1120,1121523314097250473),(1121,87971601793177),(1122,102815075917977),(1123,14430150809),(1124,279240771163602966),(1125,986391133402873998),(1126,120411020517526),(1127,986391685037899935),(1128,1062978718233223343),(1129,7600842272125008134288),(1130,932341340804694166),(1131,1094504467595583658),(1132,842274846687953050),(1133,3416411),(1134,1094503917571162290),(1135,127008023109774),(1136,118211393167502),(1137,1085494517078286505),(1138,1040432130981970062),(1139,10469482555),(1140,13208413754460270542886),(1141,846849518089030855946956030024),(1142,8633787858466026315806),(1143,8634085096041432768608),(1144,8265123215508995563547),(1145,522480785270915134),(1146,118761685950614),(1147,13892698187),(1148,102816686727318),(1149,102816686727321),(1150,1085463728604979342),(1151,120410080493651),(1152,8855473083357954695207),(1153,136351858475181),(1154,8486484158686758821927),(1155,3039543),(1156,133603280773277),(1157,544992735422562360),(1158,1008908578696323130),(1159,102816753819802),(1160,522480784197009458),(1161,972895727079022663),(1162,17833685210871661313736710),(1163,234211372563513350),(1164,3947837444795876573190),(1165,13872496542212319518776),(1166,6862832853051513225232),(1167,13208332681418425950255),(1168,91277847263391892178780174),(1169,1117021357562339383),(1170,6973639401789924311054),(1171,828762947891413043),(1172,136349642858551),(1173,18740564079054366466899994),(1174,9150639005139001606187),(1175,1040455772025569454),(1176,513468638280368134),(1177,279249568330498086),(1178,11806461176817576706080),(1179,131956429406352),(1180,13872496541113814548536),(1181,1058448728581857422),(1182,1080987066475610142),(1183,10469253151),(1184,120410617757855),(1185,120410953302203),(1186,116009215451290),(1187,436899747295903769),(1188,120960977617083),(1189,96218677321870),(1190,13355960682153647882282),(1191,481918149437308975),(1192,118210050654367),(1193,11437499272096421175334),(1194,119857237205085),(1195,1040455773166624934),(1196,1058466323049865370),(1197,7416487435123968778406),(1198,69517699212831160720064556),(1199,129207382008013),(1200,131951059410991),(1201,4243233078743140909098),(1202,1013428127551529110),(1203,1094495120404332698),(1204,9150688566178265882809),(1205,1013431426891849943),(1206,129207717552333),(1207,995413729243398294),(1208,113813010899103),(1209,118211594494102),(1210,8080642281020750913695),(1211,436899196801892378),(1212,1080987069697179706),(1213,136351858401432),(1214,121510196502728),(1215,123709890977992),(1216,3800308532600788828174),(1217,8560329705972183711912),(1218,1008926173902356513),(1219,1035928531555958934),(1220,1657386792527921199),(1221,11806425144171730042905),(1222,1035928531287408799),(1223,136355885252797),(1224,436883252675215389),(1225,1094477526070509718),(1226,100617260679225),(1227,1094477526070542490),(1228,990912329042026706),(1229,8302021240799134081227),(1230,119311374598343),(1231,977399330801049742),(1232,1094498968963555482),(1233,123707608785049),(1234,129207314800838),(1235,16376553623),(1236,120410617782426),(1237,86441406115155582617075737),(1238,1094498968359362743),(1240,101167352160409),(1241,123709622419609),(1242,544997681010171936),(1243,3948017612972844769342),(1244,3357685767219580567558),(1245,8966171583096624423118),(1246,986391685037965471),(1247,7505387856700126030729720984199195),(1248,118761685475478),(1249,1441214007192444960),(1250,1013430876128936089),(1251,12765628834200420605963),(1252,7933050324479871901896),(1253,1040449725517127830),(1254,788217356233130129),(1255,86865177083936),(1256,1099011914909311159),(1257,986376289995956366),(1258,26296202859679909463449626),(1259,1085494518957400233),(1260,126455716888743),(1261,22749986822),(1262,133605160050871),(1263,14497276083),(1264,1035945575932575944),(1265,87421510402081),(1266,62126433886240),(1267,517946946456313882),(1268,74962256289156830071341112),(1269,1013430876934185105),(1270,1013397337668788374),(1271,4464621029226359275576),(1272,101167352135839),(1273,4317051569790144544820),(1274,13208413754460270772294),(1275,1121529913046040744),(1276,133605160050847),(1277,9150679556779517862047),(1278,23878056036510077672480790),(1279,1058472370632253645),(1280,12765561280205473407007),(1281,614085967264501865862003212471),(1282,11437373169657520209951),(1283,846820508149126327687409426454),(1284,8707921672962785788108),(1285,1697891148406128672),(1286,5030631863957386563715866889134251),(1287,614090803558139179633424580781),(1288,7969961801733878521992),(1289,9150666051479267893455),(1290,986391685037818015),(1291,136355885326525),(1292,133603012305055),(1293,1053921485226065969),(1294,1094501717474140319),(1295,86441110967258649668608022),(1296,34088887451680),(1297,9150404799259163983904),(1298,4169401059853952352285),(1299,8966198612941531087050),(1300,2842686),(1301,10551929453568162258958),(1302,33853797224871843798065196),(1303,477437642238148614),(1304,3763487111394866839558),(1305,118761684885527),(1306,1013405584475791423),(1307,972895731106177177),(1308,1666456664415027250),(1309,96768432914478),(1310,1080987070502649946),(1311,968370137823649937),(1312,968390482010407065),(1313,1085494518957662409),(1314,1121523315976626377),(1315,8966203116541158547657),(1316,824258249557745814),(1317,9150679564477508780242),(1318,1094504467595583690),(1319,1378133375638200343),(1320,36271648864101102483046444),(1321,396364600662540310),(1322,72846303851798961763590289),(1323,127008761258150),(1324,8597218666330316988586),(1325,133603213525146),(1326,34088618950688),(1327,7748434238013682426006),(1328,129207382008015),(1329,101167351980187),(1330,8080642292014457733263),(1331,8966176069101918019757),(1332,1013430876867133593),(1333,120960977158219),(1334,1053963273782280396),(1335,1094477526137757862),(1336,972878685320454280),(1337,121510733349021),(1338,136903761952921),(1339,14765744330),(1340,120960977617053),(1341,17531343052985563827470346),(1342,127005942538286),(1343,102816619479190),(1344,134706416484541),(1345,133605831172279),(1346,1094478076094898330),(1347,1121529910428868763),(1348,16376553698),(1349,195166803951656),(1350,129206509478086),(1351,932332544577454225),(1352,1080993118353580234),(1353,1044962122311327951),(1354,932333094467485841),(1355,1035947225669820618),(1356,1040451924875927757),(1357,120960977592525),(1358,33851841631294956146851856),(1359,1080993118353580239),(1360,986399382491603098),(1361,127005874397230),(1362,127008090284239),(1363,127007486197961),(1364,1058472920723677391),(1365,1747463179698798632),(1366,118761685926041),(1367,224857711607857),(1368,134156727582907),(1369,96722588789153246166351904),(1370,13893156879),(1371,121510599155912),(1372,127006881923177),(1373,9150548933144977547322),(1374,1121529913046376658),(1375,133605361270971),(1376,599232802376341099175820443793),(1377,8634116677871190270156),(1378,86441553801713007995387935),(1379,1053962174002225353),(1380,6937123890990246386647276030976070),(1381,8855401009271242760281),(1382,120960977641626),(1383,13355924648406880313355),(1384,133605428519069),(1385,127008023109787),(1386,9150666051479267909830),(1387,113812741644303),(1388,12618090910408166268950),(1389,1117026313418735794),(1390,133603280773274),(1391,100616052662426),(1392,120406858768467),(1393,972895731106570441),(1394,118210788810902),(1395,1117024664621359281),(1396,4169401056006534234161),(1397,1441184869798633497),(1398,9150688574425945243852),(1399,32038674276311596202786826),(1400,1080987068086222902),(1401,136351656902713),(1402,1058448728716075162),(1403,1094503917571096746),(1404,931005871429744064899861381174),(1405,8892384613397849047212),(1406,213308745850927),(1407,1824007878944710662),(1408,123709890822301),(1409,200118633340972),(1410,222104838873135),(1411,1058459725644292241),(1412,102816485294234),(1413,1058449279075868826),(1414,1094503917571219669),(1415,120407194804366),(1416,1035927981598785678),(1417,3911061066183834984454),(1418,124807925784691),(1419,1044962122311000233),(1420,113812742463647),(1421,1544801199621603384),(1422,8670987648019868508330),(1423,8670987648019868377263),(1424,28723388447),(1425,86440483764441098257408014),(1426,133605831172283),(1427,1121529913046163637),(1428,1040428282691272873),(1429,66498447071048940483936400),(1430,8080516178031825715357),(1431,1040448076048335047),(1432,1044962121573064870),(1433,96218677100583),(1434,8523382168583801094294),(1435,1896072624640639014),(1436,1121523865061097589),(1437,981863889644036125),(1438,7600743172038122463310),(1439,981870487184031777),(1440,103915862720668),(1441,103915862761628),(1442,103366643630231),(1443,846779544954421390),(1444,11806425148020893351983),(1445,120410952958111),(1446,153519073715405641344901890062),(1447,96723215973969593140379680),(1448,1053962723153674399),(1449,1094498968963571890),(1450,130868507585747370931118094),(1451,1094495120403939478),(1452,1040450824827379878),(1453,1040432681274695830),(1454,100615985512590),(1455,932345739924988058),(1456,126458401571015),(1457,8855495625550381531290),(1458,1040451924875493526),(1459,74051170959812730758299680),(1460,102815008735374),(1461,129207784546474),(1462,927843787484307514),(1463,927828394320977935),(1464,3357663246472329019406),(1465,69521499588903459315114023),(1466,12617969311018801094687),(1467,1080987069696950302),(1468,8855274911783164182555),(1469,50180425800181940729301195231133532202),(1470,1085496717980573866),(1471,20065632262),(1472,986391134678106271),(1473,120407261962393),(1474,1080983771161567322),(1475,118210050842790),(1476,1117026313418776754),(1477,1294399),(1478,102815008759950),(1479,95668183195711),(1480,10604478497),(1481,1040451924875927702),(1483,120410080772283),(1484,1040455773099507878),(1485,100616455323807),(1486,1094503917571063974),(1487,1094503917638443174),(1488,1491007),(1489,73450914556265487358607560),(1490,842274846889312426),(1491,127008760971335),(1492,1080963976328511545),(1493,1008919578712080442),(1494,842269349196808334),(1495,1080977172750008378),(1496,684626315781611544),(1497,927825095786635288),(1498,1080987068354658362),(1499,1008893738108059706),(1500,1013397337601654926),(1501,118208238706845),(1502,1094501167718318230),(1503,121510666248348),(1504,6899884020519520125071),(1505,6899906538516784529551),(1506,127008760971369),(1507,1058470170803527855),(1508,123159933321309),(1509,1085466478122492072),(1510,132503232192687),(1511,1085496717980590253),(1512,13577348635934797389872),(1513,65289410570967669760229521),(1514,12765628834750780792858),(1515,1072111387911689159028580286478),(1516,1121523315976298665),(1517,1040455770481959054),(1518,8486322008206566809616),(1519,8892398125847945208020),(1520,1837532977048485940),(1521,1040455772025569327),(1522,13872496542763753201720),(1523,1117015863091470423),(1524,1117015867252736089),(1525,128648968003659),(1526,7896134288640320413774),(1527,120408805474463),(1528,1094503367748239538),(1529,128104850071694),(1530,1053962173465329806),(1531,70730646931632093518160014),(1532,102816686727327),(1533,1008921775722152029),(1535,7600878300365559554063),(1536,134706416558269),(1537,13208386729564038815782),(1538,128106460790951),(1539,13825605729),(1540,108202698242195238399959087),(1541,96768767614991),(1542,2351166),(1543,118209782366374),(1544,126457662332999),(1545,103916131229846),(1546,100616052662429),(1547,133602945056927),(1548,579425459663930110099156361358),(1549,9150666051479267508390),(1550,1117005966950203505),(1551,136354877808745),(1552,101167351988383),(1553,824246703410593945),(1554,8707921672960638042284),(1555,16322417233370934451429382),(1556,98967926169768),(1557,1013406134097330321),(1558,1080993118353195178),(1559,932346290217803935),(1560,13355924648408021327914),(1561,1058442681200779430),(1562,130307833028780),(1563,968375087236792473),(1564,9150679559526753444023),(1565,279240221072211982),(1566,842273747646120104),(1567,129205234262191),(1568,1099011914909573335),(1569,990912328102273181),(1570,87971601801358),(1571,6899906535768945041562),(1572,1878051077896093722),(1574,224307956056143),(1575,103366643867818),(1576,1080993118353236138),(1577,103366643867802),(1578,120410617364555),(1579,118209849516210),(1580,1040432681274720431),(1581,11437499272096421175318),(1582,34088887451696),(1583,481917599077490714),(1584,1099011915513651410),(1585,1094503364862263450),(1586,1099011915446182062),(1587,8486430115490425069607),(1588,101167352160422),(1589,118761685925911),(1590,7896044219949998620695),(1591,9150620988537844391975),(1592,418880949665742854),(1593,11437373169657520111647),(1594,6125441223305713281891541409120262),(1595,1094503916765667511),(1596,1094498966815842487),(1597,1121529911972405426),(1598,136355885293753),(1599,1053962723153895575),(1600,1058466322848276639),(1601,1441184870067273776),(1602,134156727550135),(1603,8265069139324829949967),(1604,86441553675605619815735313),(1605,10603716655),(1606,1072126804667926817365226283022),(1607,1080965627274182828),(1608,1035914785915191329),(1609,1099011913835569335),(1610,932353986262294695),(1611,846779545021571226),(1612,6126025544605040431963892701560870),(1613,127005942538415),(1614,11437526291494759424041),(1615,50180425800181033961131493015947657256),(1616,1085494518957334697),(1617,12550840477),(1618,10847144907794660253719),(1619,74962256293718159898493070),(1620,1842038771873669164),(1621,1013413282802032797),(1622,129207314800655),(1623,87971601817753),(1624,1121496924475957398),(1625,133605428519099),(1626,70730683775565250262589585),(1627,788217906391629969),(1628,1040456322385240206),(1629,6899870507521614798998),(1630,134156727836850),(1631,1751932692720738310),(1632,9187573052624927580329),(1633,53330340937759),(1634,1085496716705767594),(1635,96768768655375),(1636,123709756661965),(1637,1040455772025577647),(1638,1094478076094898333),(1639,1751930493697449994),(1640,792729752825061391),(1641,162181455118376),(1642,8670987648569691291822),(1643,74961924229779896954830990),(1644,7504788693721075031186426613301288),(1645,1675403390463221812),(1646,8195009592078595304595239553302568),(1647,222654258995215),(1648,91276187042908412123127846),(1649,4243165518152533000218),(1650,15827824379233628250182),(1651,12765664862997775466522),(1652,9150679559526484951190),(1653,8966176092743230144678),(1654,129206173704365),(1655,9150638968851158327395),(1656,10552217703737335218207),(1657,108203104088588605979025455),(1658,111829881547431942942285874),(1659,113652751966364216383176756),(1660,27506087995559712257204238),(1661,1010267275345448851108805279782),(1662,103916131229862),(1663,234214121812516879),(1664,1013410532143865998),(1665,101167352111273),(1666,1116992773615460380),(1667,103916399558813),(1668,128654740144299),(1669,842272098311438490),(1670,8855274888140710928435),(1671,108202661326189092844003375),(1672,1747427995192492072),(1673,27203745788118625237032975),(1674,12765664863547799822362),(1675,3579069218500546478086),(1676,4908882922159277873238764220268566),(1677,14942272553111431372815),(1678,1058442131310518414),(1679,842269349196734606),(1680,13825351777),(1681,16107815009),(1682,12618090910408099020822),(1683,792349331851433204911765389344),(1684,824254950418817166),(1685,11437787517865735675935),(1686,1116992772810154000),(1687,792356585258722878209776803872),(1688,8855419025868774957083),(1689,96722736381154319212675104),(1690,127005942538409),(1692,12618117929806504124441),(1693,8043744286519219970071),(1694,544997681010049041),(1695,6863008500583537827867),(1696,66498483964537087903039633),(1697,720655664368648241),(1698,1932092074401251350),(1699,252556090431464459462022324230),(1700,73449143452635238231269527),(1701,86441110967258649601458198),(1702,3408030),(1703,85771571437601),(1704,1080977172749623354),(1705,13872496536165609562167),(1706,851283145454321821),(1707,1117005969499996217),(1708,6826056503580221866120),(1709,111829881506892948957519927),(1710,131953543487662),(1711,34759827421229969580310534),(1712,481939041164967978),(1713,8486322025807343861928),(1714,9150639005135377129515),(1715,8855491099955487432747),(1716,10552519497145815138318),(1717,828762947891486873),(1718,7600896314764337471503),(1719,16107815056),(1720,86871619936289),(1721,136349643186265),(1722,117657945514073),(1723,8486186877131357364311),(1724,9664602209),(1725,1089995916742942889),(1726,8523418197380820164758),(1727,119859249930267),(1728,74962256293718162583183510),(1729,4169211884478937686041),(1730,9150593986187239162008),(1731,128655343083563),(1732,1040450275608486038),(1733,1035952723563503758),(1734,10671595673),(1735,1040451924674601102),(1736,1058472920723611849),(1737,8855504637700055998634),(1738,8486466127797655748697),(1739,282284483399128320659574538272),(1740,12765628834200420999194),(1741,123159664599129),(1742,1053921485226065999),(1743,130872714015405558066536474),(1744,11584825526706189361181),(1745,15975362285431414972430),(1746,9150666047630171045977),(1747,1053944579131293735),(1748,118210050850999),(1749,121509928083654),(1750,133605092688055),(1751,120411020517559),(1752,11142342361366476963878),(1753,10201538617),(1754,837753100084658209),(1755,8966153550553756844182),(1756,824246153520562321),(1757,8634112174271495790734),(1758,7018293144695921571928420030791706),(1759,1837521980254511180),(1760,1035946124346056878),(1761,102815008759953),(1762,116010759012502),(1763,16644964449),(1764,1058448728514576535),(1765,279255615711453201),(1766,6789108968389319205000),(1767,945838393240854617),(1768,102816619511962),(1769,1058448729051619482),(1770,86871888371745),(1771,3800425643785434152982),(1772,1035914782559707169),(1773,842260002139545633),(1774,1116994966062047287),(1776,824246153520562329),(1777,4908882930625079344237707428151358),(1778,2809918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8842948c8d0bb9 0x2f601782310142 0x143c42089e90fd9 0x60c317821a8c03) (w 0x180413e862f8586 0x31416281bd05da 0x123c2318231017a 0xbc2488b8b15ce)) (q (w 0x17742958c8c818b 0xafc2d182210a1e 0x31403780bf00e2 0x2b9c118861f017a) (w 0x124424585bd1716 0x3a426740bd805e 0x80c194832f0102 0x342402f89b3017a))) (q (q (w 0x35743b780b907b2 0x2adc2f183ab0792 0x12ac080848f1366 0x346418f8c828173) (w 0x1ce45008734817b 0x12843e040bf8e62 0x21e442e40c58b32 0x1e4a110cb8b0f12)) (q (w 0x110c110886d0672 0x1fc12e80bd018a 0x1a2407b82c5016e 0x209432b86ef0d9e) (w 0x2e2c40d8691017e 0xce443c86e8816f 0x3240478d19063e 0x206c34880bf016e)))) (q (q (q (w 0x157430f84ff1716 0x18410381fd0406 0xe04630847f037e 0x10ec21e88c70f6e) (w 0x8c4580897d06be 0xf141da84b7072e 0x2de1b0876f09fa 0x1840678205191d)) (q (w 0x2dc5df80130102 0x178c255810107b2 0x240a05bc0b909fa 0x33c0638c8f0142) (w 0x10f404084d6817b 0x2dc1f0805f017a 0x178c27e85e1078a 0x18ba05bc1010172))) (q (q (w 0x1dbc05080bd00de 0xbc2d28c8f1206 0x11fc009806114e2 0x13f42f084c712fe) (w 0x2dc1d489b30bc6 0x12d2030c1010462 0x28437182c300f2 0xddc647890313b2)) (q (w 0x178427a897f14e2 0xf6c02f8a770bc6 0x2de030810107be 0x334647862f1205) (w 0x13d405e806b00de 0x1dbc2f185e10462 0x118c5c58de280df 0x149c2848d7b0906))))) (q (q (q (q (w 0x9646478577036a 0x1edc5b083cd040e 0x13f424189b315ce 0x16c1b08b8b00de) (w 0xf6c017804d00be 0x4042f185e107be 0x1e4202dc0b700c2 0x179a02fc7bf01ba)) (q (w 0x9944594061803a 0x2de1ff84a680df 0x5e205cc04f11bd 0x14f409240bd8636) (w 0x25c16382cb063a 0x205c52e86e90c26 0xc6c2f640bf8bba 0x3160908ccf0606))) (q (q (w 0x23243308cbf1a21 0x17742fe8915018a 0xb2c01e8043018b 0xd3c1a880bf063a) (w 0xd3205fc8250cae 0x6a40d682af05ee 0x40619f875e81ef 0x6fe07a86f50765)) (q (w 0x7f61988091103d 0x2132102c16717a5 0x2122103c2cd0122 0x8860f2822b036a) (w 0x13c594850d163d 0x96611081e5049e 0x602176c0e9021d 0x14bc2fc432985be)))) (q (q (q (w 0xe0602383d68673 0xf16118823b0c09 0xf3604d88b51455 0x89a21ecb370ddd) (w 0x53e136814f1796 0x1e843cf8cf50f31 0x1d4a136c79b0f4a 0x110e6b88725028a)) (q (w 0x1bda23fc8ef0f8d 0x2b84225448b88da 0x12463778687105a 0xb2255c3671a49) (w 0xcd440d402d8792 0x133e56587ca8793 0x13d669883ed11e1 0x1e8a2bbc23b0fcd))) (q (q (w 0x11c3aa45a58476 0x18be1bd87b68c03 0x133e26783ed17d9 0x1e5c3a28b230ebd) (w 0x1cc6606833a8d0b 0x1e4e2c2838b14a1 0x11dc4418cb113ed 0x27444d6843300ee)) (q (w 0x6dc46c47a584f6 0x4640808c3a8f83 0x210604a844c8203 0x216e0288c451121) (w 0x1d8242ecb8f0ebd 0x67453f48798156 0x32c43b68059116b 0x7fc51a81810ed2)))))) (q (q (q (q (q (w 0x9e460983171a16 0x1d8c43c813518a6 0x1d7c42e87610662 0x2da23b0c3350666) (w 0x2ac198879700a2 0x1d8e3b0875f1742 0x1d7c19880ef0f09 0x1da63af813b0ec6)) (q (w 0xcc43c28bc10ec1 0x3bc13c82c30ec6 0xcc43b187850ed2 0x2e840558ba10ebe) (w 0x4645c547618ebe 0x205c3af47618ec2 0x1da61ff84488ec7 0x27743db846b0fd9))) (q (q (w 0x1fb23b6c5df08c6 0x324c16285a90cba 0x1ec15f89551baa 0x1cc07a80e901de) (w 0x35c45b3485d84f6 0x29bc05089a7058a 0x9ec0cf88bb16be 0x1e9243cca850632)) (q (w 0x9ec43c86e50a12 0x1e964cb8a8503fe 0x1fb238cc37b0e31 0x1db42ef885d0f4a) (w 0x1db63e885df00c6 0x269c64287c10585 0x2a144cb81ff04f6 0x1ea23d2cc9300f6)))) (q (q (q (w 0x1db63b085e30eda 0x14bc63c84ff0879 0x1db43d187610f4e 0x173c3d2485d8f3e) (w 0x1bd242ec18310ba 0x22ec4e88c930a12 0x297243cc2b904f6 0x3bc39b874d0282)) (q (w 0x1dbc11d8c6301d2 0x1e8c3b0827b1176 0x82c46b48d98eda 0x60446c81e314ce) (w 0x6dc42e8879053a 0x1ffa42ec2c50572 0x1d3243cc7f303fe 0x2ac42286558caa))) (q (q (w 0x35243b7823b0c5a 0x1d8418c87f30392 0x217415f81830f46 0xafc3ff876d04f6) (w 0x22aa316c27b10ba 0x16a43cc814508e2 0x2ac3d280af0e9a 0x1e9c3ff83190ec2)) (q (w 0x60417182e50e3e 0x1ffc14c87f303fe 0x18b44c98a6f058a 0x265c0ff87c08533) (w 0x237429180fe8c5b 0x6042cd86cb1b6e 0x18b407a81b7053a 0x173c441835d0586))))) (q (q (q (q (w 0x3fe13d82bf0f4a 0x1d7a3ccc8dd1145 0xd3432b8609024a 0x3fc0178765108b) (w 0x3bc2f28883086e 0xc643168a1701a2 0xafc3d285cf058a 0x1e6207fc27b0586)) (q (w 0x148c2e7888306ba 0x2a1441880f51b6e 0xa742cd818101fe 0xb0c15f81b70f4a) (w 0x9ec15f8c7904f6 0xa7603b89ac81ff 0x1d7c093814b0bb5 0x27841ad85bd0bc2))) (q (q (w 0xbc10e86310bf6 0x1dbc0f4855907be 0x29bc6a48183033a 0x2ac05080af011e) (w 0x21e40c087f30392 0x1ffc14e87a50542 0x142421f459b81fe 0x4f43b1443f83d2)) (q (w 0x20cc027802f1656 0x16f41ad835d087e 0x166c15c85cf142e 0x1ac43c82a11a16) (w 0x1e943f980730156 0x23c3ff829d015e 0x9ec3b0829901fe 0x18b454240ff8eda)))) (q (q (q (w 0xa6613d82bf0586 0x142a14ec46b09e5 0x10fe5a984191afa 0x2df22cdc23b1acd) (w 0xb7c4d845cf83c6 0x18b61a08a1e8bb7 0x2952318c0e31b71 0xcf4425476384ae)) (q (w 0x1db61988b228ecb 0x16a1e3c3cb078d 0x514103405b82da 0xf2e19886c4840f) (w 0x2642362c3351b61 0xd0407047998662 0x1e96198881e81c3 0x372a1a0c3411699))) (q (q (w 0xcd432d481f8662 0x20ce0288c188cb7 0x34ba085c33f0215 0x1104564433f866a) (w 0xc1619883049097 0x12022b5c1f30ad5 0xcdc5aa44818666 0x217619a8bd6866f)) (q (w 0x16243cc1531449 0xcf44c040598b7e 0x15c60f285709107 0x27a240acc8b1029) (w 0x17843e848ab8b7e 0x82e105857891b3 0x1d222bcc1c50a51 0x8cc51648ef859e))))))) (q (q (q (q (q (q (w 0x240e42a8c7291e3 0x237a4bec231198d 0x16a441a4981805e 0x26be04987229323) (w 0x10f24d8c2390e11 0x10f63e387cd08fe 0x1c923e6cdb50f15 0x49209fc143027e)) (q (w 0x28220a1c4a30d1e 0x2443bb44a38af6 0x19443c1468f8e46 0x19463e887ed0e5e) (w 0x27463af8d7f05dd 0x1e52104c2090225 0x2ca24ecc71d05ba 0x1e124f0cb170382))) (q (q (w 0x1d363a6879b01ba 0x169a4f4c0dd1b31 0x1f12500c41d04fe 0xa0c1354a1797d6) (w 0x287e477875c8507 0x1f92512cddd0ee1 0x16f251ac77f059e 0x91c37d4437886e)) (q (w 0x28c6e64a518eb2 0x29c64098a1094ab 0x1e8a55bcc870ea5 0x1fa564c759008e) (w 0x239c3cb4acb8146 0x2b9e13f8cbc95c3 0x220a58bc3670891 0x97445d4b23805e)))) (q (q (q (w 0x163427f850d0b32 0xc1c13287ea966f 0x51e0a387a2860f 0x2d363bd809b0ea9) (w 0x1c225aac3ff0895 0x2d7e6a7873b02a2 0x26625b0c02f07ad 0x7bc30b49998832)) (q (w 0x185e1818301003e 0x2d9e38b82dd0eb9 0xb1415f8c370162 0x3f61c480fc96fb) (w 0xbb20f4c1e9109d 0x1c645f842ed8102 0x1ba238cc27d083a 0x193c358484f94a2))) (q (q (w 0x2e3e13f8af48c9f 0x1f7a57cc65315f1 0x2f523bec77d126a 0x14044fa49359452) (w 0x5041a84a2986ce 0x2efe0e987a0972b 0x1b9a223c5fb088d 0xb343914bc183a6)) (q (w 0x2f4e0a487069797 0x213a5ebcd3f0eed 0x15e4537484f9716 0x5043a04579833a) (w 0x111c6244beb8eb2 0x2e2c1cd8d4d0792 0x33d43ea4447808e 0x1ecc3f187bf0fba))))) (q (q (q (q (w 0x1eac51487ba8f67 0x1c5a3d5c7c30f7a 0x40a3ddc75d08e2 0x564388410392ce) (w 0xd9c41c47e38f9e 0x28643da81830fd2 0x2ac1628b7d0576 0xb7438a47b58eba)) (q (w 0x2bf467085ec8e2b 0x220a4b3c2c70596 0x154201fc1d1007e 0x145a1dcc3b90782) (w 0x22ea0d9c1b30356 0x4ba5bec27d00e6 0x11f422d4bed8a12 0x103c217447d881e))) (q (q (w 0x2fc60a6873a885f 0x2ff63c785010f19 0x1d9260cc0511621 0x27c4e64c3783a6) (w 0x311633c83d69877 0x2582624c62b03b9 0x30340924c4b8bc6 0x242c22282b29907)) (q (w 0x145c28386ab1952 0x177432486f1106e 0x32160a48712888b 0x2b52247c48f09f9) (w 0xd7a56ac5250ba2 0x29e21c9cb0d0726 0x2512586c41514e6 0x97462f4c8781c6)))) (q (q (q (w 0x3742534c8b81a2 0xd419b4c8d880a 0x339c3e24c8f8472 0x2f4e5e987509927) (w 0x32a63858cf50e19 0x1d543a88cf50ead 0x1c3c01a87588ea3 0xb0c0e28c3c8e1f)) (q (w 0x1bf452e41c58582 0x1cb40a2875c8dfb 0x5b402d80668eaf 0x32f61d5855a9963) (w 0x26aa647cc8f0bb9 0x26ae397875f1afe 0x26b403d80770531 0x331e07a8dd0935b))) (q (q (w 0x256245ac8b50a19 0x2772670c07700e6 0x1dba2eacdad0baa 0x2d0458548319062) (w 0x8ec51d4b4195ea 0x8ec52e4d098462 0xd8401783cc9a23 0x107c4d082969a33)) (q (w 0x4d44534297825e 0x240c5154d25827a 0x197c309864906a2 0x107442384609207) (w 0x342c48780c8908f 0x342a697c07b00e2 0x20e697807f0106 0x1572317c62f07c1)))))) (q (q (q (q (q (w 0x13446f4d2f9b26 0x34de2e68c609a63 0x125a69fc5e1126d 0x122451b44978bc6) (w 0x359e12387129abb 0x1f1a6b8c05111bd 0x67c5cc4d779aee 0x35f60af8c149af7)) (q (w 0x32da65dccbb062d 0x58c6114d9382ca 0x1f2449a879c9b33 0x36c6025822a926b) (w 0x224c41c83670f6d 0x1ed450c807d0fd2 0x1f640558a21058a 0x89c1158183033e))) (q (q (w 0xbec3ef83311b62 0x8c445f87a70f2a 0x1ed6496875d0392 0x2bcc1f789ed0f9d) (w 0x60c15782b5011e 0x22fc3d380d1044e 0x177432487810462 0x1f3a3f4c7950662)) (q (w 0x7246d8489387de 0x4f437449ed8eba 0x27b41188cb70662 0x1e5417d80d10e22) (w 0x1cb24f6c92d0eba 0x1ba44f18155013e 0xa6c3da43318662 0x1d744f683310fd2)))) (q (q (q (w 0xbf4068892d0392 0x65214dc79505f6 0x34bc61f4331801e 0x24431647b583ca) (w 0x8d416c8a5c8fd3 0x24b61e086be85b3 0x24446482f90561 0x28824f6c5dd0c92)) (q (w 0xb4c1594c3f859a 0x210623888409a5f 0xba604482e90545 0x22ea6d8c2e7057d) (w 0x2d6c02c42938526 0x36de1c58a2c9b6b 0x1626dcc19f14fd 0x30141f04dcb833e))) (q (q (w 0x6d42944c05845a 0x80c5d241b58382 0x288417c86609b9b 0x37341884dd19192) (w 0x37360cf822718b2 0x37560f580a112f5 0x21d26eec5fb0791 0x179c35e4ddf92c2)) (q (w 0x240fc85810ada 0x300c10e8933003a 0x1bc441b85dd0c66 0x7e62808d61077a) (w 0xef621d84310b45 0x1faa2b6c2470ded 0xd1c49946bd973a 0x12ec31c4b9d8dce))))) (q (q (q (q (w 0x9c00b4de38972 0x83c180401787c2 0x1faa107c26512a6 0xe4c4cc4b5396a6) (w 0x1cac04a877e9333 0x1c8c23887c29bcf 0x37a6226844f080a 0x61463981ad0435)) (q (w 0x183c450860d0c86 0x37b6048872e9bd7 0x162a2d3c5a70fd5 0x16442d345478a8e) (w 0x33622c8c3ff09fe 0x12c09d4def8d9e 0x8845d681809be3 0x224a6f9c1e51612))) (q (q (w 0x1e9c1f887e50bc6 0x224e025871100a2 0x1faa52dca5b0fd5 0x263c56e4bbd977a) (w 0x9fc09785a10866 0x287c52889ce9beb 0x215c5f586e8939f 0x17844534a518f22)) (q (w 0xf461e884a49bef 0x1ea4641c0471905 0x37ee04a872e9bf3 0x1bda6fec1490e15) (w 0x1c5a6ffc6fb028a 0x37fe6ff81550292 0xe7606d839d094d 0x16de52585b718c1)))) (q (q (q (w 0x6b413282c70c2d 0x30ce1268c3298c3 0x1faa46bc8d70fd5 0x9c43f544198832) (w 0x16d62da87ea84e3 0x1faa2d0c5a10fd5 0x168c3f5459f8b3e 0x142628487ea8b47)) (q (w 0x1faa2ddc58d0b75 0x1634287427f84fe 0x16762ce87ea8a1f 0x1faa207c40f0fd5) (w 0x105c3f544138826 0x107e20f87ea882f 0x1faa20ec41d0fd5 0x16cc3f5427b84f6))) (q (q (w 0x9f613e87ea8b67 0x143242fc85f0fd5 0x26843f5450d8b1a 0x264e4c987ea9343) (w 0x1faa525ca4b0fd5 0x20443f54a47948e 0x286650c87ea9023 0x1faa219c4330fd5)) (q (w 0x2a243f54a4d949a 0x27764ee87ea9513 0x1faa55fcabf0fd5 0x289c3f54ad195a2) (w 0x2c9e59387ea944f 0x1faa540c58d1501 0x16346004b25964a 0x2b7656e87ea9803)))))))) (q (q (q (q (q (q (q (w 0x1faa558cab10fd5 0x30e43f54b899712 0x2b6e56d87ea9873 0x1faa5d1cba30fd5) (w 0x29bc3f54c419882 0x299e53387ea94df 0x1faa26ac4d50fd5 0x31e43f54b5796ae)) (q (w 0x319663287ea98f3 0x1faa63bcc770fd5 0x2bdc3f549a7934e 0x33a667487ea95ef) (w 0x1faa659ccb30fd5 0x27ec3f54cc19982 0x198e2c6866293f7 0x1faa541ca830fd5))) (q (q (w 0x4bc3f54dad9b5a 0x242648487ea825f 0x1faa4ddc9bb0fd5 0x33343f548439086) (w 0x9d613a87ea999b 0x1faa095c12b0fd5 0x27e43f544f989f2 0x318e63187ea93f3)) (q (w 0x1faa356c6ad0fd5 0x31ec3f54997932e 0x27de4fb87ea98f7 0x1faa560c58d1581) (w 0x163412c4a87950e 0x237646e87ea84b3 0x1faa6a4cd490fd5 0x2a143f54b9f973e)))) (q (q (q (w 0x1d6e2c6875a950b 0x9b207fc0ff0fd5 0xa643f5426d8b1a 0x10f62c6843c8533) (w 0x1faa21fc43f0fd5 0x16343d94abd957a 0x15e62bc87ea8f67 0x1faa081c1030fd5)) (q (w 0x163418341e983d2 0x1c6638c87ea860f 0x1faa500ca010fd5 0x2fb43f54ae795ce) (w 0x211e42387ea97db 0x1faa1c9c3930fd5 0x163445a4a1d943a 0x22d65c787ea8b1b))) (q (q (w 0x1faa217c42f0fd5 0x2df43f5447d88fa 0x17562ea87ea96fb 0x1faa4d6c9ad0fd5) (w 0x34dc3f54297852e 0x305e60b87ea971f 0x1faa675cceb0fd5 0x26643f543bd877a)) (q (w 0x34de6fa87ea9333 0xd3a2dbc5b70fd5 0x17b418e82ff03de 0x197c16582c70552) (w 0x215c3c842ff8bfa 0x32e24980ca8fd7 0x134249c0e316bd 0x215e09e8139026a))))) (q (q (q (q (w 0xeca6facd730fa1 0x4b426c4e018832 0x202c08389a909ee 0x89c5e68936825b) (w 0x118422d8b150dbe 0x254446a812d163e 0x1f430f813b0096 0x2b40778b09062e)) (q (w 0x1f7c6ae8728825b 0x4b451082cf059a 0x187c18b831900fa 0x254409e80ef0666) (w 0xd8430c87c8825b 0x118422d84fb1942 0x19e43d0802f06fe 0x254446a83331036))) (q (q (w 0x143c07780ad0276 0x9cc0c089750f7a 0x13de09681e503be 0x1fc14f8105065d) (w 0x254427b831309f7 0x4b407780ad03be 0x1f7c2ef87dc89ef 0x288437482cf1436)) (q (w 0x1f418983190666 0x4f409681e509ee 0x2b409d804b12a2 0x77c27d412d81de) (w 0x296c13f8add083a 0x3bc0568951025a 0x41414f808c825b 0x116c03f80bb0872)))) (q (q (q (w 0x1fb42ef8d3e80ff 0xc4c18c8a21059e 0xc4a046c33300fa 0x177c49b40bb80fe) (w 0x18fc32b8634820b 0x414449887f059e 0x143c29381830446 0x1b7c05d825d04fe)) (q (w 0xccc046837f08b6 0x12c4a8813d11aa 0x2b409d812d0a9a 0x235404640bb81de) (w 0x4ec0258951027a 0x242a046c0ef015a 0x118c2e88893059e 0x14b409d833308b6))) (q (q (w 0x2b405d808d01de 0x2b7420e807e811b 0x1fe056895104fe 0x2b409d8bc30f05) (w 0x2d92046c0ef011a 0x5343a240bb81e2 0x8c46cf86a2825b 0x154a199c88d09e6)) (q (w 0x1f0a21cc6f10a02 0x45227bc7b908d6 0x22ec69d4087810e 0x14bc6014115811e) (w 0x154e1fb8ae889f7 0x198230cc1570e5d 0x99462f46df84ca 0x224e4c885a2911b)))))) (q (q (q (q (q (w 0x36124bac0430251 0x379456c499186b2 0x2ba600e8ce69437 0x378c2f380db024a) (w 0x286c04c882d0706 0x2d9640d86910bf6 0x66c127804b0459 0x1ec03c85a29787)) (q (w 0x361604080c69abb 0x13f2084c10909f9 0x9c4e244cd899a 0x31a6cfc0131602) (w 0x42601389b30212 0x167a6f2c25d0b45 0x3624390459f87fe 0xeb44214e03811e))) (q (q (w 0x29ae2638a6a9c0b 0x1ed2703c3ad1885 0x367c0324e098a12 0x162a658c05b1962) (w 0x13c1ef8c05186a 0xa6e14d8300980b 0x1e2a61ac02f1171 0x358a705c73502a6)) (q (w 0x349a6b1c17b03be 0x282c2e34e0d8c22 0x35464145c7859e 0x32941574a0b8282) (w 0xe343384ca58562 0x83e1a3820e871b 0x2fc2338c13d1775 0x24625f8c72f02ae)))) (q (q (q (w 0x1d45ab4e0f8316 0x3792708cb53025e 0x10b44794de58b52 0x10144754e138806) (w 0x385e1c584be9c2b 0xaba5f9cbf30301 0x1bc1a281c91666 0x226437786430d62)) (q (w 0x1e0a599c2650dda 0x133c416433d867a 0x25450d87c4899f 0x386e04a8c5a9c33) (w 0x336270ec8490a1d 0x193c26d4e1f863a 0x122e245870889b7 0x1f42327c08f10b9))) (q (q (w 0x1372267cbc9099e 0x88c5a34e21880a 0xd32711c0ef0c3e 0x2f2c3c14e25859e) (w 0x26f45e48a5d09c6 0x25c41cb86e90632 0x1d8412d8165151e 0x162409e8231079e)) (q (w 0x216c139813b011e 0x7041b080ef171a 0x8b4293852b17e6 0x294a12dc50f00a2) (w 0x243c15085d908c6 0x66c7118d071a16 0x351440d44e381de 0x23c03a84e28b13))))) (q (q (q (q (w 0x1d8402880ef0276 0x1fb42908361079e 0x2c2212dcb1904b6 0x884271c18101de) (w 0x14412d8b1983ca 0x2f2e0558db884b7 0x143c0288cd70459 0x18fc32b8e2497e7)) (q (w 0x1e0c5a382b30632 0xf3c3b08bf30306 0x4f42df8b8d15e6 0x4ec6e4808f10b6) (w 0x1edc12d805101de 0x143c5cc425b9796 0x17625f9c1e51797 0xdf42f2835b0b76))) (q (q (w 0x7040da815f133a 0x1d40c08bcd026a 0x2e9457a8b091682 0x96c5cc850f01de) (w 0x6d612d8bf3044e 0x6d40cd822309c5 0x7065c68af2836b 0x4dc09e8ba11442)) (q (w 0x138e18c822b061a 0x138c11881c118b9 0x21220e0cba10632 0x2e9c52944e39c46) (w 0x1edc5c68be90b77 0x2676271850f1742 0x9744de8ba71bd1 0x2bcc2dd86530cc2)))) (q (q (q (w 0x16ee3db86ef0d0e 0x16ec0b180ef026d 0x138c2878ba1133a 0x1ea41cd87c28b77) (w 0x36f43be83691926 0x4e406880f3027a 0x197c37688db0276 0x23c2dd477d8bba)) (q (w 0x138c5d087b70efa 0x138e711822d0462 0x138a2ddcbdb0301 0x7060da825b0382) (w 0x138e287825b1731 0xc9449b8161099d 0x4f45d08e230bc2 0x1dc09b83b30bbe))) (q (q (w 0x6042718b6901de 0x2c6412d850f17b2 0x35ea267c1b50382 0x6d4267819f1c3a) (w 0x7720dac76f04b6 0x23c4f1425b83e6 0x138e2418a36899f 0x160a3bec4c709f9)) (q (w 0x1e424cec2cf08d6 0x2ad440b4b199a22 0x1fb23b0c3cf0ec2 0x361c11e4b699b36) (w 0x287c688423d8fce 0x177c5794ba78eb2 0x2b8e03b8ae297b7 0x172a5f9c98f0b45))))))) (q (q (q (q (q (q (w 0x38643c14c9396d2 0x34ba19ec33d0e5e 0x276c2054cd7812a 0xd9c6eb85890846) (w 0x205c46480190086 0xd1469583128817 0x364453944238632 0x34ae1558a5c93b7)) (q (w 0xe4a697c47b1549 0x26626a2c5090c52 0x1994620835f0876 0x2bba4ccc509148e) (w 0x142466a4a4783e2 0x3106284867295df 0x235403b807511b9 0x3646128822c9af7))) (q (q (w 0x32da6e4c509031d 0xc7c6d04e1982ba 0x38765538aa09b43 0x1dc09180d112b1) (w 0x27242584e23811e 0x25f409349c9875a 0x25f632f861306a2 0x1572713c0f51ba5)) (q (w 0x2a241d88aed192a 0x152c1ac835b144e 0x20440dd85e30bc2 0x6ee284892f0d7a) (w 0x79c13e817f15b5 0x6ec0cf8509135a 0x10ca2aec5e10d7a 0x2bb454446bd84fa)))) (q (q (q (w 0x157446b8b6b17be 0x20440dd86bd0bc2 0xddc1d841bb8a12 0x14245b58af706be) (w 0x8ac507455d8376 0xf642f1857b18a2 0x2bdc46b827d0762 0x10cc1ad81bb16d6)) (q (w 0x8ae2f085090aba 0x15761bb83ab06bd 0x1784525841d06f9 0x157450483590d7b) (w 0x157652681bb0a12 0x9dc50685bb03cd 0xf6413f85e104fa 0xd742198a090bc6))) (q (q (w 0x1424526855d06b6 0x289a2aec22b0376 0x155c1ae85bb8bc6 0x6ea497c22b0aba) (w 0x16ea0ddc92f0d7a 0x8ac2ae855706b2 0x5f42f085bc8b77 0x88c65e89ad0342)) (q (w 0xf7c2848a8906be 0x15742ab85bb0376 0x16f20d0c92f0456 0x306a2dec17d0a8a) (w 0x2a2429385bd13ee 0xd7c0dd86290342 0x1574100892f0b76 0x4920d0c5090456))))) (q (q (q (q (w 0x36420ddc03d01b6 0x355413a42018336 0x91c0a48a5c8457 0x145448985988abb) (w 0x17242d68a2c8b77 0x118c22d46bd8b96 0x12a6254896e9227 0x212300c60118cd)) (q (w 0x10c44b740858822 0x64141441189a2 0x1a6451582b518e6 0x1f9a218c6130c92) (w 0xf4c22644d19af2 0x12ec25c89f2925f 0xdec35087b693e7 0x2bc5c94a0986c2))) (q (q (w 0x38c31888d2941b 0x5143af48d38156 0x289e0a683ca941f 0x2e12526c41d08b5) (w 0x292a544c82d097a 0x10be284841d085e 0x2e3a576c40f08b5 0x10be2178a4d083a)) (q (w 0x195c4e18a351441 0x3442526c335104a 0xcda5b5c7a31aae 0x1e0a5c7c5dd008e) (w 0x26d43f64b9386d2 0x1e4264ac78317bf 0x35560e482f70622 0xa1457e8045043a)))) (q (q (q (w 0x28d4157836904ba 0x32543bf89010fca 0x2284377864316d6 0x11652683190de2) (w 0x325612e83191aa9 0x59425288530f95 0x1fac46581390f7e 0x232e0ae813890a7)) (q (w 0x179c00e801910a6 0x13464a8883000a 0x1bb446d86fd0faa 0x240451a82b3011e) (w 0x190c274828515fa 0x8341b48a4d0dde 0x492429c7e50efe 0x333c66f821d003e))) (q (q (w 0x2bf45828853174e 0x17ec27482b3050a 0x29341b486431142 0x240437786f11036) (w 0x28d43f2877f041a 0x2a34287841c89d3 0x1cac6c4837b1026 0x2443db89cb1b02)) (q (w 0x1dfc40b8a2b011e 0x17b2429c81b0bf6 0xacc1578ccf050a 0x8d442982130076) (w 0x29341b486430466 0x28d43f2877f0dde 0x2a3440944e989d2 0x104109843090a7)))))) (q (q (q (q (q (w 0xcd440b85dd14ba 0x346c0914b058136 0x245184c95824e 0x23242c484690032) (w 0x28c62028a1b102e 0x2e2c4f8827910e1 0x2e2c077887093e3 0x2e2c0558a7e9a37)) (q (w 0x32ec5c54d5590e2 0x27c46aa82b9056e 0xcd43b78d1b10e2 0x16a42d042b79742) (w 0x64638433584ba 0x26e45b884a1094e 0xadc202846f08ce 0x1ebe6bb87ae8b43))) (q (q (w 0x378a438c2b71819 0x94457d49f1999e 0x3446f94afb82f6 0x2e2e5158699005e) (w 0xadc15886eb0245 0xe3e1c785c49743 0x171655284891425 0x5a450881c30191)) (q (w 0x187a0e1c0810906 0x14a606c32703c6 0x1db2110c22104b2 0x294437385fb0422) (w 0x1d043c887591036 0x84615b8beb0fd6 0x2ef212cc20d130d 0x1e40398b531b16)))) (q (q (q (w 0xadc1e98a528e83 0x1fae1638e0e8edb 0x113a4c3c14b0eb1 0x294615b8839055a) (w 0x332c0cf83d90bd1 0x191468c89a497d7 0x248467f893298e3 0x32ee15b86f11142)) (q (w 0x1f2a376c2b70dd9 0x28c4b74cff8bc2 0x30fe15b8c3e92df 0x42268cc5010fb9) (w 0x345c3b641099b3e 0x232440b80d90086 0x10541af476d856e 0x345e53984b112be))) (q (q (w 0x1386270889b1b41 0x2092107c349041d 0xadc4164825856e 0x226e15b8ce2905b) (w 0x10ba60bc19f182d 0x304c0434ce3815a 0x28e61ff8a38810f 0x9f42d185d518f9)) (q (w 0x31f620e89f91432 0x346e15b818d19ad 0x27746d689690b45 0x25a62f0827d083a) (w 0x7da41ac2b71069 0x28440e180150722 0x36c20fbc0a30387 0x27ca4eec0a104fa))))) (q (q (q (q (w 0x1a6c2e484f3050e 0x183430483831012 0xa1e34c84eb13aa 0x86210dc2b70435) (w 0xadc10b4219856e 0x87615b821c842f 0xd3a1a8c2b706a1 0xadc091434f856e)) (q (w 0x49e15b81268247 0x4a2092c2b70249 0xadc1584129856e 0xace15b82b28563) (w 0xaba1a6c2b70699 0xadc15a42af856e 0x13ae15b8816856b 0x225a330c2b70cc1))) (q (q (w 0xadc3534817856e 0x177615b85dc8d4f 0x206a377c2b70ddd 0xadc378481b856e) (w 0x225e15b89b68de3 0xda464c2b71191 0xadc3794037856e 0x20e615b88388de7)) (q (w 0x251a479c2b711e5 0xadc64c4947856e 0x284615b8c74936f 0x1ba25b8c2b716e1) (w 0xadc4b146e9856e 0x24ce15b893292c7 0x209a4bbc2b712ed 0xadc4554827856e)))) (q (q (q (w 0x27be15b89ee9157 0x242a63ac2b7193d 0xadc2c1490b856e 0x2d3e15b8b4e8b07) (w 0x13b231ac2b70c69 0xadc5bd44ed856e 0x2ace15b8ab296f7 0x349a52ec2b714b9)) (q (w 0xadc3fb4c99856e 0x327e15b8d968fef 0xa062c2b70189 0xadc3eb4003856e) (w 0x2ce15b80b28faf 0x2fa693c2b71bad 0xadc07b40bf856e 0x99e15b826681ef))) (q (q (w 0x34ca6aac2b71ac1 0xadc2484d33856e 0x294e15b8a528923 0x10f2342c2b70d09) (w 0xadc488443d856e 0x211615b88449223 0x28825cac2b71729 0xadc0a14a21856e)) (q (w 0x1cc615b87308287 0x26aa4b3c2b712cd 0xadc16c49ab856e 0x323e15b8c8e85b3) (w 0x344249ac2b71269 0xadc37e4d11856e 0x240e15b89028dfb 0x11124f6c2b713d9))))))))) (q (q (q (q (q (q (q (q (w 0xadc6fc4445856e 0x2e7615b8b9c9ac3 0x7e2495c2b71255 0xadc64141f9856e) (w 0xbfe15b82fe9907 0x3742511c2b71445 0xadc6f54d81856e 0x2d2615b8b489b13)) (q (w 0x26725d3c2b7174d 0xadc2e3499d856e 0x362e15b8e248b8f 0x1b7a2c4c2b70b11) (w 0xadc50d46df856e 0x2cce15b8b329437 0x25d26a5c2b71a95 0xadc21c4975856e))) (q (q (w 0x224e15b88928873 0xcca490c2b71241 0xadc62e4333856e 0x329615b8ca498bb) (w 0x282a5b2c2b716c9 0xadc7094a0b856e 0x2c6615b8b189b23 0x102a66bc2b719ad)) (q (w 0xadc695440b856e 0x365e15b8e229a57 0x6ea4bec2b712f9 0xadc1fa41bb856e) (w 0x157615b855c87eb 0x3832402c2b71009 0xadc2184d9f856e 0x2a2615b8a888863)))) (q (q (q (w 0x2e3a5b5c2b716d5 0xadc0224b8f856e 0x13a615b84e8808b 0x28c264ac2b71929) (w 0x192415942b7856e 0x1dfc3b789010bba 0x36b607489969463 0x8b26e8c08f0a75)) (q (w 0x272a6ebc76f0462 0x37943304deb883a 0x201c5104de5906a 0x4fe08c813e900f) (w 0x376a423c0af108d 0x3bc6f94ddb81de 0x4fe09f87f69bf3 0x8620e0c08d0381))) (q (q (w 0x1fde1a782fb85f6 0x17ec32f8633024a 0x1622706c3c90bba 0x5ec0d24e0f87fe) (w 0xd341238d2c834b 0x177432f8e138dd2 0x1bae37582b49c47 0x28b2712c6891035)) (q (w 0x29741f4829103ea 0x52c41a890b1986 0x38ae3c182cf1c53 0x1f42716c4190961) (w 0x133449f4e2f8296 0x13364d9875f027a 0x24fa718cc850ebd 0xd7c71880131b0a))))) (q (q (q (q (w 0x13344d9875f027a 0x36160a2872e899b 0x23a2266c75f099a 0x76234bc9ef0d2e) (w 0xe6c618855103e6 0x30c61ff8cf883b3 0x320a718c5e90edd 0x3fc6e8829901a2)) (q (w 0xcdc2ee4dd18f2e 0x6040ff8ccc866f 0x36b447d82df05c6 0x4640a28b910e5e) (w 0x33366e8876e83ff 0x24ec3b7804701fd 0x288249dc125005e 0xb140f4c1e90632))) (q (q (w 0x38d605588ba9c67 0x29471bc0ef0531 0x9ec71a8e3312f6 0x3732719cc390a16) (w 0x142c13d8ccd03be 0x1e5c719875f1872 0x23c4be85dc9c6b 0x142c13d819f1176)) (q (w 0x38cc3af8e3503d2 0x7a63cb8c39058a 0x344365802f1089 0xc4457a8ba50632) (w 0x4646e8876f03ca 0x7a4162879704f6 0x1d7c0558e3683d3 0x7a63cb81e9108b)))) (q (q (q (w 0x1d7a61cc0ef132d 0x195c3048c391276 0xc6410180d1069a 0x80e0f18a67132e) (w 0xafa49dc2f51999 0x1fca533c27b0ffe 0x24ec13d82bf1a92 0x1f1450b80b68fe7)) (q (w 0x22ec3db843f06fe 0x23c049868d1326 0x3441a683f50cae 0x80c18889970632) (w 0xb940c0872f03be 0xb140f482e105ce 0x9ec17a83cf0fe6 0x1d7a05bc0ff1276))) (q (q (w 0x1d7c05580b71c6e 0x7fc42240b7816e 0x163c15840b7816e 0x314a0f4c2cf0b92) (w 0xc843cb874501d2 0x23f20ffc319063a 0x2972101c19f009e 0xb14493427b8462)) (q (w 0x842190c34d0606 0x13fc433421196f2 0x167a1fac27d19d2 0x10fe40c8b170b52) (w 0x188a1cfc39f159d 0x167e0c9858f8bd6 0x1fce180801f0605 0xaa632682a91191)))))) (q (q (q (q (q (w 0x1e4413289d50c5d 0xb4c38f481980be 0x27c46548458f4e 0x232e0a5874a90cf) (w 0xc02493c5b30b45 0x190c2fe8c5b068a 0x24ee13286ef0bba 0x226a4c9c6490bb9)) (q (w 0x7e421c49d5896e 0x7ac0d285e883f3 0xd9c622881a834b 0x1cac0a3884083d7) (w 0x2ee05680ba959f 0x2d6a61ccd0d0efd 0x221c6c542938526 0xfa44f848878d62))) (q (q (w 0x4924f8c5fb0376 0x34ac42a82ab100e 0xf5a403c81b0bf6 0x2a721b5c04306d6) (w 0x21fc18d831d0352 0x21da622cd8b06d2 0x3ac4ac4ccd8496 0x16d42d14ce98836)) (q (w 0x74448b4d0d84ee 0xb4c4f74d498396 0x72c0e889149ba3 0x17742fe83030dce) (w 0x38d645482b29c67 0x260a71bccdf02f1 0x17ac33749838a12 0x38e60c182b48cdf)))) (q (q (q (w 0x1772702ca731c09 0x368e3e4878b1b46 0x38ee38981590fa1 0x1f1a1eac3d5094d) (w 0x232c3c54e3d9bb2 0x8bc0de8c289197 0x9243e841bd845a 0x29cc0098a70845b)) (q (w 0xa54104422f8996 0x106c565822f0226 0x229c221813d0102 0x44e45380eb10ee) (w 0x106c40e84831559 0x8be2638a788413 0x44e089841b0412 0x44e089813d1695))) (q (q (w 0x344104cae113cd 0x18cc6a1821a852b 0x30c0c080290bba 0x30844c68183033a) (w 0xa543c185db1736 0x27343b78e0b027a 0x28dc409802f014e 0xa65f88b5f00f6)) (q (w 0x19e41eb839b08a1 0x2fb423083611036 0x13424f8029177a 0x2fc40538b5f005e) (w 0x4e40898b3f00f6 0x1f445f880a7027a 0x2fc4053813d026a 0x30e2318aa48053))))) (q (q (q (q (w 0x138a014c6710051 0x29e09e80a70b0e 0x1cbc09e8bbb0259 0x2b447a40a7814e) (w 0xa605380288227 0x29e4f383450dbd 0x2592096c2450bd9 0x15d43b7429595c6)) (q (w 0x1146027876e87af 0x1cba24fc98f134d 0x28c5de44e3941e 0xd7c03d8d408aeb) (w 0x28c04088c708b6 0xa4580822c8b0f 0x121e24382048ce3 0x8b240ec9e70f05))) (q (q (w 0x121c33885870906 0x2040518029027a 0x21dc24181c2890f 0x28c014813d090e) (w 0x1dba0e1c0291722 0x70c271448784a6 0xc9408740298052 0xc9c17640898112)) (q (w 0x110c014813d004a 0x2952012c877114e 0x2240c080111ab2 0x110c014813d01d2) (w 0x2260128877114e 0xd7c0c082730109 0x28c04082050022 0x9c4098a7101d2)))) (q (q (q (w 0x229c43b80250112 0x46014813d0886 0x31c04180131601 0x1ec03e807109fa) (w 0xa409e80a308b6 0xf8a012c0110906 0x4f4241802503ee 0x287a008c4e30022)) (q (w 0x42012cd2d0292 0x4609e802912a2 0xaca014c15d1775 0x8ec19b4083859a) (w 0x117c4cf8460810b 0x11142fb86ee8113 0x54c657873e818f 0x4f427784e70cb2))) (q (q (w 0x70e42d876e821f 0x7de4648a3309d9 0xbb631c861d06e1 0xad21b8c0d10921) (w 0x13ac324802f1b4e 0x23c26a44458bba 0x17de32482b089c7 0x18e600380091071)) (q (w 0x8600f80211aa9 0x1dba32cc2650569 0x77c3b74671849a 0x216e1628a2083bf) (w 0x1dba463cbad0edd 0x9742c848c19182 0x16460c68d0f056a 0x1dea47acad90f85))))))) (q (q (q (q (q (q (w 0x25463b987770de6 0x1dba4b2c31d16f5 0x1a24497499f9716 0x1dba497c81b09d6) (w 0xc9c13a4a0f9be6 0x7a4225422b8456 0x7a640486430d0e 0x3392225ce090edd)) (q (w 0x492404cb2116ca 0x2bcc33040218042 0x28de699876e9467 0x378a52ac1830565) (w 0x21b41c18e150c3a 0x29c640d882d0d12 0x1e6a565c4b71059 0x2543438a1b140e))) (q (q (w 0x1dba4a8c9510dde 0xb1413d4ad9978e 0x6562c7819484f7 0x492407c80f0f71) (w 0x17ec4bb8ce71626 0x3182571c81b0d22 0x2d2e62d8b218686 0x23d23fac7f51a65)) (q (w 0x2e2a47ac68703d2 0x387c1a747f58fea 0x172c414895296cb 0x26c32c48298a5a) (w 0x287c2c187588cb3 0xfec0244b8b8eba 0x25dc4528dbe975b 0x358a452ca71056e)))) (q (q (q (w 0x30e43d9424d849a 0x1e5a3d9c6ed0d9a 0x2b163e28783158a 0x118c08d89d509f9) (w 0x1a2409e886d0b12 0x1cc2436c4051036 0x1dc45eb88a515d2 0x275640d86910ef2)) (q (w 0x26c34c82b7101d 0x1edc40d85fb13aa 0x2ba634c8dbc93ab 0x2d6a5dec231069d) (w 0x11ac4134b5b837a 0xa1e1678286978f 0xe525ebc35906f9 0x9f445d4c6182e2))) (q (q (w 0x297a699cdd519cb 0x107c13e80a101d6 0x350604d878294bf 0x86a669ccd31949) (w 0x31ca2cdc21d0b36 0xa4c5ad4d438692 0xb745134b5b833e 0x358e5708a209ab3)) (q (w 0x494047802f16b5 0x369e40d85fb1192 0x1f146d380dd0f2d 0x31161328c449b7b) (w 0x23241e889f10f05 0x1f4440d85fb024a 0x4646a688db1afe 0x345b843d19b7a))))) (q (q (q (q (w 0xc6c2e3819693e3 0x2bf431185390b56 0x179c2f586b70cd6 0x171e11a800b0be6) (w 0x17c41d3800d0701 0x87417e8cdd0cda 0x10bc03a8b88801b 0x332c52b837d0a12)) (q (w 0xe9e284819f1936 0xf443b780471ad1 0xf4608c881b0bf6 0xf4257bcb1d15ed) (w 0x178c3e28119045a 0x326c560832887a3 0x1eda194c19f0ec6 0x1d8e047809b085e))) (q (q (w 0x326c11383a71a65 0x26121d3c253033e 0x339a58ec1190bc6 0x237c3db889b074a) (w 0x1a44017803b0082 0xe9606e881b0e62 0x237c3db88f719cd 0x353439888db005e)) (q (w 0x1dba47bc0dd0232 0x1d345b8cda71ac2 0x1eda5c4c3d10232 0x23dc3cb40c38186) (w 0x26043984b899712 0x178c4ea4d338f2e 0x14445c487a91a66 0xc7405e4b8987a2)))) (q (q (q (w 0x179c2f880b30fae 0x2f62f187d08167 0x1cba699c02f0c5d 0x337c31d485390a6) (w 0x9aa134c28504d2 0x19840188033050a 0x228a135ca2109d6 0xf443d442859b56)) (q (w 0xddc29f881087a3 0x18a413e843306be 0x23c672463b8a12 0x280a408c19f12fa) (w 0xd741cb802f1862 0x2b0c41f83e106b2 0xf4431d85e306f6 0x1aca451c7971712))) (q (q (w 0xfe44f9835702ee 0x172c27984b90976 0x1fb45b487d10b92 0x1c4c35186e10bc6) (w 0x80c64d82c51022 0xcea0bbc57d0a22 0x9a45e04203860a 0xa9410180dd18be)) (q (w 0x228c0bb876f0fc2 0x2e241e8863b0f2e 0xffc05189ca82ef 0x26441cb802f19f2) (w 0x2a94561883f07c2 0x35143cb85e306f6 0x80e1e88b89154a 0x2da43e882870f05)))))) (q (q (q (q (q (w 0x178c06e82698fda 0x80c3cb81770f6e 0xbc49041779712 0x80e29583e10306) (w 0x20a20bbc1770f89 0x255c54984630306 0xe2c35e4287954a 0x4642f184e4860b)) (q (w 0xf462f1822c86af 0x30120bbc1770232 0x956027825304aa 0x1dba25dc0dd1b4d) (w 0x12ee06e84bb1906 0x172e6418da70edd 0x914351cccf0bd9 0x1e9418e831b0036))) (q (q (w 0x193445980bf0e62 0x3743c087e504ca 0x1af612280c48d67 0x1b863cb84bb0f51) (w 0xda2408c1770fcd 0x207418e87830d7a 0x2044398803d0086 0x1b843cb80dd0d66)) (q (w 0x1ace3e287a902ee 0x144427582b71a65 0x13c5ad46bd879e 0x23c09080850ede) (w 0x1af61fd87010d7a 0xec46f88a50f6d 0x49440ec76f005e 0x206c2fd86bd1b4e)))) (q (q (q (w 0x1e1a35ec3cf0a22 0x1e2a3c3c463154a 0x157235ec7910d7a 0x1e443808c8f1546) (w 0x228e2ac88e49053 0x20040c7804f0a1e 0x5b46588ae0914b 0x214688802f13b2)) (q (w 0x2acc41488a50ede 0x1af43c885dd0cbe 0x1af635981770f12 0x14443988da71039) (w 0x2d6a40ec0dd079e 0x195c017860919e2 0x20a606e8351100a 0xc74452c1d316f5))) (q (q (w 0x270c11d83a505ae 0x197c319876f10a2 0xf3c28885dd1b4e 0x1eda1d2c0dd054a) (w 0x2646231846b154a 0x1af43f383a50fd9 0xe963e281770d66 0x28d440c802f0e61)) (q (w 0x1acc0bb877f0f22 0x28942c146bd874a 0x1a2a40cc7870f2a 0x101404d844f1206) (w 0xf8446f83610f6e 0x1dbc2ae8701009e 0x1fb43b88a25136a 0x23dc35983a50d7a))))) (q (q (q (q (w 0x13021d2c7c50d66 0x1a5435585031b22 0x182359c5e70be6 0x162409486950012) (w 0x2cdc6c8808f0982 0x1774309818f09fe 0x206c34884a70776 0x1af606e889b080a)) (q (w 0xe14004846705d9 0x352c2c48a1b0252 0x129c1dd85dd0c26 0x226c202881b0d22) (w 0x21d401186b285db 0xbb408f80990432 0x1fb435e876f0476 0x1a4436684a70776))) (q (q (w 0x206c6a6889b0c66 0x52c0bb81190bba 0x1e5c06e84050282 0xe9400887b71022) (w 0x29a359c7c50a22 0x1edc04d879701ba 0xb3c36f46bd8022 0x1af43c487c311ef)) (q (w 0x1edc35987830136 0x18ba1d2c3a50022 0x1cc43d2802f0136 0x1af65ad876e8d67) (w 0x27ce3d384bb0f29 0x38da25dc4bb1219 0x280e16b82db063a 0x369c3b78d1113ca)))) (q (q (q (w 0x12ec3c2874d0e62 0x12ee51e811913e6 0x333c18e831b0259 0x18443bc8a2114ba) (w 0x1cc43d2803d07da 0x5dc40884bb121a 0x1e844e38048825b 0x143b1867f0d22)) (q (w 0x1e944bb881b0aba 0x11d423987850e62 0x2dac6ab899d0b06 0x1d343d3879d0ee6) (w 0x204425d8119025a 0x5dc51e8177074a 0x11d637087c4825b 0x198465280970b1d))) (q (q (w 0x26d412082450bde 0x1dc451283691b16 0x6ec324865f0f2a 0x102225dc5dd0c26) (w 0x10942f986811a82 0x10c3f089e917aa 0x12ec06e87310f4a 0x1a442ee86130376)) (q (w 0x11d43e287a91036 0x1444408812d0342 0x280c706412d874a 0x102668889e50476) (w 0x3743f68da70ede 0x1f140bb87e70f2e 0x12ee40c879088eb 0x281233fc8bd0b05)))))))) (q (q (q (q (q (q (q (w 0x13c46f87b70bde 0x192412082450e02 0xda4510855d0ede 0x28943c889b50bba) (w 0xe940bb87950ee2 0x1e0a370c475025a 0x11d409686e10d66 0x34ec05c87068d67)) (q (w 0x26d46c0855d0ede 0x1f0c3df8777059e 0x4b423a86b30f12 0x60c67540b982ee) (w 0x1774319821b025b 0x1f2c3b7823b008e 0x4640d08dc909ca 0x17a223ac14b0022))) (q (q (w 0x67c2f446b3805e 0x1d3613e82c28dc3 0x1b840178129011e 0x11d42ee8613033e) (w 0x2e41d2879701ba 0x111c3d446e182ee 0x11d4370876f0fc2 0x1edc0bb879701ba)) (q (w 0x2e41d281190022 0x9f405088ba88eb 0x1dbc11d82628dc3 0x1ef42ee86330dc2) (w 0x1efc4c287230342 0x5dc23a879b0f12 0x2e40a283a50232 0x19240968c7284c7)))) (q (q (q (w 0xe940d086110bba 0x2e400887b70f06 0x17cc2128c4c825b 0x1ea44e8803d13d2) (w 0x11d640d86910232 0x11d2370c0470f51 0x1fb41678c73000e 0x37408087e70fc2)) (q (w 0x1edc3c1809b0f2e 0x4b400885dd0c92 0x5dc05c814b04c6 0x684116412d8f8a) (w 0x98e05c83a50232 0x159c23784670cf5 0x18dc29b82371216 0x2f041a2831d0636))) (q (q (w 0x1b1c65a876f18be 0x1f2c40784e7104a 0x5dc46584d310ee 0xe9408c80110f6e) (w 0xf3c05c81490296 0x8de131812d054a 0x9f405088650435 0xbc3b786330476)) (q (w 0x1c746588cb50bba 0x5c5fa44758e02 0x1f8443a802f1962 0x1dbc11d85dd0c66) (w 0x1f9c23a8c85196a 0x4f40bb8263046e 0x5241d281191722 0x8de09680b9028a))))) (q (q (q (q (w 0xec0c2831d1229 0x1c359876f1692 0x197c3248c730306 0x184408085dd0cc2) (w 0x46446587cb101e 0x1edc3c1809b0296 0x5c1da43a58022 0x3214400804f1962)) (q (w 0xe9408c8b91027a 0x2e4096823704c6 0x38dc43a401782ee 0x1f8412f8185063a) (w 0xb3c3308c731692 0x1dbc11d87970fda 0x197c3198649002e 0x1edc3c1809b0bba))) (q (q (w 0x8dc13187e70022 0x2d6a00bc1770172 0xb1426f40b980a6 0x67c05c808f12fa) (w 0x3205cc5dd0232 0x206c33c80d90b8e 0x8d42ee863309d6 0xfa41f28c830466)) (q (w 0x1c243818711001b 0x1dbc5b78e0d0472 0x35343668bab0172 0x153424c85110232) (w 0x60205cc57d002e 0x23c54e8293034e 0xd344be81ff0636 0x326c61982c506a2)))) (q (q (q (w 0x15c2be820d033e 0x343d4412d8cbe 0x1774319865f0fee 0x2dc4006c6e10fa2) (w 0x1e5c3f6812d0ede 0x2e42ee8d4d0d9a 0x5c24c85110232 0x76a05cc57d0a9a)) (q (w 0x241c652412d96fe 0x320bbc62519ba 0x4646418d4d0d9a 0x76e4e48aa0801b) (w 0x3444028cd1060d 0x1d141c78a7303b6 0x36840c1808f0f6e 0x192c43f8c5b140a))) (q (q (w 0x9941a886570c7e 0x264c4a941db859e 0xc7418d8a9d0352 0x7fe16780570afa) (w 0x6a40f785f102ed 0x21fc62d83010016 0x362c32b863f0c96 0x153428880d903fe)) (q (w 0x4b20bbc2cf04ca 0x22640928307007a 0x254c32386410bf6 0xc6c04b8a9d0352) (w 0x5dc4438ba1063a 0x15c2be854d03b6 0xb3c132876f04a6 0x153424c800d0f06)))))) (q (q (q (q (q (w 0x2e422987970fda 0x1ea428880170afa 0x1dbc451818e80af 0x1bb205cc02f008e) (w 0x15c2f241778d9a 0x76e0c7876e80af 0xc7418d824519a5 0x8de2848a8283ff)) (q (w 0x8cc7148cbf1555 0x320c7068099046a 0x94e2358047125e 0x8de02b8237002d) (w 0x1edc11b8d410ed9 0x1e5c02b80171332 0x8de1f6825280af 0x31202bc0570bc9))) (q (q (w 0x904122803d0086 0x2882129c0bf09d6 0x15c3e842638c22 0xa4e023808480af) (w 0x1424217807516a5 0x15e02b87a8871f 0x22ec6e2807912b1 0x29cc53043a5833e)) (q (w 0x11ac5658a76876b 0x1f441d78aa90f6e 0x15e02b80170fda 0x31c21d2cce10749) (w 0x26c0f4442f87fe 0x14de2f1805688eb 0x1ea43a280d30b95 0x1e5c53b8017098e)))) (q (q (q (w 0x297231bc01700ae 0x9ec26f4641858a 0x63c0cf8559044e 0x191e2bb8e0c84f7) (w 0x14dc05c827b0ede 0x2e63d487970c6e 0x23c6f684831199 0x15c3c182cf0dbe)) (q (w 0x2e43f68797002e 0x13ac07c8d1284f7 0x289404d8d631192 0x14de24c87850ee2) (w 0x14dc3c1809b11ed 0x2e43f6827b0f6e 0x2fb44d040b9802e 0xb3c6c0427b8a12))) (q (q (w 0x9ec20f8a4a8a6f 0x2e600b80b90c6f 0xebc5308aa712fd 0x15e00b80570172) (w 0x26c36f40b99c5e 0xed2325c7830c22 0x15a33dc3af154e 0x131c4e246b39b0a)) (q (w 0x1d1409e86b30d9b 0x5c02b896d0282 0x131c56840578172 0x1ea402386848173) (w 0x17ec1628c9b0ede 0x2b8408c881b1442 0x34c35887828d67 0x177451085fd1a0a))))) (q (q (q (q (w 0x1ac6359879715c2 0x1ace3ca829d0f15 0x1e9c3ef80471241 0x1f2455b89208ec7) (w 0x18cc3598763053a 0x1dbc41285dd0d36 0x295c3db888b0306 0x143c08c8a430a7e)) (q (w 0x1d8e04d876c8d67 0x1f423b6c7810f9e 0x1a6c3d4876d053a 0x1acc3db8797104a) (w 0x1dac02b850f1486 0x12dc00b86b114e6 0x11546e246b19c5e 0x372c06884b108ab))) (q (q (w 0x1ace2878da71996 0x6a4005858f032d 0x14ec49080d910ea 0x144400685cb008e) (w 0x1ea42ee8633054a 0xe5c5b085e8801b 0xd8422a879d095e 0x332c0cf86b301a2)) (q (w 0x1fb4006876f1b4e 0x1ac4287857d0932 0x15c40d8679002e 0x1dbc1be8cca88ab) (w 0x126422a87ed001a 0x15c3cb850f0afa 0xd64536400d802e 0x1ac402b8017001a)))) (q (q (q (w 0x1d0c1328da0801b 0x1e0a22ac7950f02 0x3642e3458f988a 0x14ec4908c8307ca) (w 0xfa41f7858f008e 0x1bbc32188250cae 0x1f445c985dd0c66 0x1ea43f087ed0f2e)) (q (w 0x15c006857d0a22 0x1f742e38920801b 0x38341f280d90476 0x11c2e5853b07d2) (w 0x171e2ee86330a22 0x10262e384090f45 0x10243e58ab70109 0x63c3b787f112f2))) (q (q (w 0x3402b850f0232 0x32fc6418ca48813 0x25c0d485ed0c42 0x36044a9831d0636) (w 0x28d461c83691b16 0x209432b87a30efe 0xfb42e3c6ef0c86 0x9940ff46b18a22)) (q (w 0x1dcc5b58cc306a2 0x209432b86b11aae 0x14442e386ef0c86 0x7fe0ff8d8a8d63) (w 0x18444da836904ca 0x25e42e386b10ef2 0x1bbc32b86430fe2 0x14440068409104a))))))) (q (q (q (q (q (q (w 0x60c5e28c92801b 0x11c6d189210692 0x52c28783290ede 0x177431988250db6) (w 0x192c3db43298022 0x102600881191196 0x1dbc023823b1b45 0x102419487cb031e)) (q (w 0x21dc27384e50296 0x3422188cb09a6 0x3602b850f0232 0x337c5088625032d) (w 0xca670686e90082 0xd840688769095d 0x1a246658da717d6 0x351c65d44099036))) (q (q (w 0x74c16d82d70652 0xf2c70b8c928653 0x2642018329077e 0x80c1b08a530892) (w 0x12dc3f084090ede 0x1264288846b053a 0x1a6c2ee86330cbe 0x206c34488250db6)) (q (w 0x1edc3f68797054a 0x15c287800d141a 0x36da204c7d1002e 0x20d448581f50b5a) (w 0x1dc451283691b16 0xa1a257c5110f0e 0x1e0a143c783059e 0x1edc377846b08ea)))) (q (q (q (w 0x1edc325850f050e 0x197c20484af050e 0x143c2be87ed0bba 0x1122143c00d00ae) (w 0xf8425f83610806 0xa7423583f307ee 0x206c34488250d36 0x363c21085530f32)) (q (w 0x2143b743f78932 0x1bfc1fb802f009e 0x1dfc33f83fb05ae 0xfde377846b08ea) (w 0x1de430882651409 0x102425d87ed07ee 0x284c3db86ef0c86 0x15c2878017050e))) (q (q (w 0x204a006ce2f001a 0xaa412142879532 0x209432b80d3063e 0x12dc0688e2c8553) (w 0x272c047882d1192 0xfde552841908c6 0x301a201c00d108d 0x8dc3d443a7874e)) (q (w 0x3428883a70ede 0x1fb420187b70f2e 0x8ec49542378fa2 0x8b411b85e4874f) (w 0x28b448542378232 0x1ea41f484630807 0x7d4047831b09aa 0xb3c5c98d811986))))) (q (q (q (q (w 0x25c09344098f06 0x15f428884088843 0x11d604d85368893 0x8dc2888e2b0f51) (w 0x12be3f687b708d6 0x3400b87970892 0x11262be82370fda 0x1f4225fcb570f6d)) (q (w 0x118c27144498892 0x102416785831b02 0x267421544098f06 0x354420487b7095e) (w 0x1fb400680170a22 0xe7a204c449046e 0x5e470885f109fe 0x25c3db86b90636))) (q (q (w 0x35345108241048a 0x1f2c05f825308ea 0x1e2c3ce87790c22 0x46422484090f92) (w 0x1fb40068057002e 0x232205fce2f046e 0xca43f0423786e2 0x14441628c9b0ede)) (q (w 0x94e2ee8633054a 0x242c121842d1c2d 0x8dc04c8253106a 0x20944168657077e) (w 0x15c3cb846b0932 0x1f4400b8a0d0f6e 0x229a121c7ed017e 0x464121844314be)))) (q (q (q (w 0x3792121c017001a 0x118c16789cb011e 0x94e55287830832 0x1edc2358d41046d) (w 0x1fb400b800d04a6 0x1eda11bc243017e 0x1e2c3bc825308ea 0x1fb412180bf046e)) (q (w 0x4641168017001a 0x21205fc5e3001b 0x8de08c87911ada 0x206c2fd86e1024d) (w 0x4942bb87f68487 0x63c3b782370dc2 0x195c2fd8633017e 0x143c412881b0bba))) (q (q (w 0x25ac095432980ae 0x172a095c4c3098a 0x2b8455987a916f2 0x209432b8119098e) (w 0x22ec04784ea86e3 0x12c42f4859d005e 0x67c6d3818f01a2 0x8dc37086468813)) (q (w 0x178c1b884090ede 0x5c194800d00ae 0xca611d821a846f 0x2e721b8c7911ada) (w 0x166c08e8047177e 0x1774319811906e2 0x60c44f8c1a86e3 0x143c0c7876f06e2)))))) (q (q (q (w 0x8dc00680570bc6 0xdc405c8b9086e3 0x46400b800d046e 0xddc5868494846f) (w 0x2a6c27e8ad51366 0x1c4a1b8c4c71426 0x11262ee8633047a 0x2b84224816b06e1)) (q (w 0x5c3f3800d13ca 0x8dc287818f0ede 0xdc20c7c0bf00ae 0x143c2f1893f027a) (w 0x5c0068057031e 0x2de4092418f846e 0x206c32b85fb1566 0xf840178119104a))) (q (q (w 0x131c4bf8ae106ee 0x2fc00b8237001a 0x1dbc5598210846f 0x46441284090cae) (w 0x15c0c780bf046e 0x8dc5688ae1002e 0x24fa108c017031e 0x5c0c782110172)) (w 0x344c3c2418f801a 0x3e436f84eb1192 0x8de6c587828423 0x1b8cae108aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3320675157441081589766),(1,53174921293816299727917475598088454154),(6,1117019716214800415),(8,1761313),(11,1117019715812147231),(16,86442144147048117584379915),(18,9150404802563201769505),(20,118208171581585),(22,111611974221965),(27,10551893412126692425745),(31,3800385095994014294027),(34,74962256289203565623631904),(36,2877899249878648832006),(43,1117021915707818015),(44,126456119107681),(45,1013423727491358865),(47,8855419042361449373723),(48,213860044890118),(49,136354878382177),(55,517946396431958042),(63,968376734893424754),(65,1396146123604959254),(66,508932598563856398),(67,66497672402373436857565324),(68,968387732626915470),(69,73752592536779443454320793),(70,118210050777247),(83,4243016879569996300310),(84,123155504037921),(89,96718529946966143029821446),(90,213311766036497),(91,12550856818),(92,123709756252274),(93,127008291610783),(94,1974368),(95,1117025214242701343),(97,127007485272150),(98,1196798353319429846262175928238086),(99,2454453844411180794473893188698150),(101,75263048690874751508447377),(111,1824007880823758854),(112,14206428078128464511811598),(123,792375319070627035314632597536),(126,5760432135305116262818064030212122),(127,102816619053134),(128,247715023680618510),(129,8154429267762761384050),(130,136904231731344),(132,68007981018575742337949837),(133,195611453197918226425913270294),(135,128649974784033),(137,118761685950623),(138,571994192503022884788084400151),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,1288046537603203086),(149,8523409193480704680050),(150,3910916933401425559558),(151,15167873138),(152,1040449725651321031),(159,554663030772336848386302378015),(161,27808651527870649867649038),(163,8855473096552094556231),(167,72844680538322124993282214),(186,111234457600773039487164461),(187,371),(188,222104838832168),(195,3800263492206267260938),(196,13208413748962376736809),(199,1117019713664639007),(202,3763342978612457455622),(208,1058472921126355058),(209,126455515504777),(210,70730646787499311108546702),(215,121510599188622),(217,1612345298024603689),(218,69823362131476081516896302),(221,10551947481160811274251),(222,833264898855452814),(223,1053962723153895598),(224,614088081851533396103170089075),(225,113810192195630),(226,8597025012095827361942),(236,7342497225312352008643822783381510),(237,9150666051479267631150),(239,102815948431406),(244,127243907144467899847467030),(245,463918595677175822),(251,65289926773522866186215450),(252,34760565381062160053256230),(254,3357573164031870754841),(255,3568541202006747267430076460904894645477425184),(256,1085494515534733454),(257,747785607533313106172325617711),(258,65289410557456870878118033),(259,247724369865023502),(260,6862891420187701469210),(261,130307833036989),(263,777520040665255825968759955489),(264,34231393808395795211561377983625420822),(267,1360113478899417126),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(272,581897712522198554209873543283),(274,792729753094307879),(276,792729752825872427),(277,6899870505871676227698),(278,15033679905),(279,123709756686493),(283,1441251944437350432),(286,91282754872004453815541777),(289,927767363909312534),(292,10603995169),(294,8892366574258851537069),(297,69823546725036851175825522),(298,596757828733772546174040121489),(300,1035928531555762223),(301,10994750418568285085706),(305,9150593966938469662752),(307,409845160357371918),(308,41210611658976957179395730540025077786),(309,282267860447734166629275320337),(310,7505070978810781986970028349177906),(311,118209849516213),(312,100617462112370),(314,6936818041063652671602),(315,12148170866),(317,1058472920723660914),(318,12282388594),(319,12550824050),(321,4206118888923669282822),(322,1053963823470993606),(323,8523382169683648700569),(325,85772108693537),(326,113652751966364216383438932),(327,101717107900569),(329,508950191756541983),(330,1013428677844263113),(331,136354610241650),(332,842273745968218226),(333,52177229451551811489398441050619756571),(334,12987052816778924843040),(340,265742616732360733),(343,1396146674501828646),(344,1396146674501828630),(345,1396146674501730326),(346,1396146124410372118),(347,2332729673507765141262236626706454),(362,1441184319908610073),(364,25841274978329),(372,75264635128894884081279129),(373,136901614207129),(374,2454456319081853858194311482654742),(375,12766200861180407021594),(376,30789479956497),(381,91276150149420264703877134),(383,1072173342002614473207792746519),(384,1414163272303001642),(385,1414163272303001626),(386,62476170258213150711462573317539897388),(387,11585073224686030372890),(400,6491148554827686996450446789574682),(401,2250764014361208225820),(404,1360149213027287054),(405,12685099164),(406,53330005327897),(408,10847144921538958262311),(409,3549773284930045095102916887576602),(410,124252666609715),(411,216198622784774158),(412,299615645461810701747874029590),(413,10551947470165694996494),(414,65893172468450491483480111),(415,96723215973965194959642656),(416,14508844018487257410486286),(421,15975146110450277933070),(422,175925887434784),(423,175925887369248),(424,175925618933792),(425,19109802627395240610011181250073182240),(427,1085480765128712223),(433,3210111814629971255306),(434,119857236893723),(436,66524144861216),(437,12322888955435275247623),(440,6491148574473469579119087652700191),(447,1035946125889749142),(448,12322780866295170981919),(454,127008157278374),(455,1058472920723677298),(457,1058472920589369458),(458,55616786528941771532173456),(462,12765556771658379026443),(463,13355924648407215857675),(465,1486237360290619402),(466,8671010166567828119727),(467,34154368279140338688589850),(473,1053962723422486682),(474,1058466322848481437),(476,199018786078797),(478,121510330515570),(481,32438814507037),(482,91268995489841),(483,15906595021),(484,3506223),(485,1441184320109936669),(486,26297162157928485549760526),(488,16174530593),(490,104575441073425443669098511),(491,1085481321059459118),(494,113813011087375),(497,86871888756769),(506,108208011264811073905942598),(507,571994494771501847447356047391),(513,2454448891441507397899174631841836),(517,282281462117727569246406565910),(519,118211795902578),(520,8265136760400725508246),(521,120410819158130),(523,14295916658),(524,120410953375858),(526,14430134386),(527,14698569842),(528,10551785325735635435527),(529,767579347320991775760293568543),(533,1080987069697146934),(535,581898014938210922210647080991),(536,71946777681972486200700469567958466566),(537,124259109585010),(539,136355885293748),(540,517973337956999210),(542,70730646958599258543751206),(543,62480652945560966867165760774480781391),(545,123155906756641),(546,579412159892778200177200848918),(547,391221394537554136215129939994),(549,8855495628299160141870),(550,1540279456911376406),(551,1540278906820018198),(552,113809185431598),(553,15034073232),(556,968389382297403545),(570,4464503911444576993311),(571,14161477815),(573,136903762043084),(574,968391028141899890),(575,8634112177563386011744),(576,1072108970797892674968132771862),(578,1121523315976560841),(579,132503030603822),(581,8264825971336050040848),(583,1013430875927609497),(584,66194370657973198062354454),(585,1008893738108452897),(587,9150670547381374222488),(590,109412029908202684592807978),(591,1117009268505239666),(592,1558296054712647754),(593,72544220164525770350887084),(594,1558296054712582170),(595,1558295504352788506),(596,8154447287109207810198),(597,103367400792108542871592982),(598,130306826453197),(605,5030631862748202404108116278329376),(607,986372990856740950),(614,1013422076948824097),(615,87421509443607),(616,16107307105),(617,1117015863494377505),(618,986407080079573106),(621,2332717292293651395036583345496090),(622,12618009843415447429145),(623,12349530278),(624,3578934090167539179542),(626,1008919576832491553),(628,614090802672497257324189319199),(629,17594266599438),(630,50583642456090),(633,1585320401323098144),(634,72543814300093258337083419),(635,9150593986729276547159),(636,127243907139973097386860582),(637,108203325485551235583762470),(644,129208120270962),(646,15436898419),(647,15705333875),(653,891425031574052344718489354278),(665,1013397337870090382),(669,355810211233259542),(670,17833574498879822037737478),(675,1085497266058690729),(676,8486466153638326837385),(681,508960089844383793),(685,1058470170803519662),(686,62126165319697),(687,8670987641972487217325),(693,13429720619805338624043),(694,684626315781218328),(695,1085496717511073962),(696,8670987630975357657242),(697,1058458625931321514),(698,1035946125620879474),(699,16106528815),(700,8523287577596651708530),(707,544758907212827270523097653393),(708,47834259308566),(710,8375664083211111284851),(711,53175407829020515483161041205071183888),(712,7261870192064704909931283600498710),(717,91282754872004453815599118),(719,1992455547536340500486),(720,7018013339112960050922479338176518),(721,134154512908402),(722,1080977165501472815),(723,124258908258418),(728,112443752355270242096021554),(729,136905641074802),(730,136905640812658),(731,9150643533480057020530),(733,61484056442545548688442607980019204146),(734,1103510017314291881),(738,8855477611153751400601),(743,1085496717980688557),(746,136903627563122),(747,75264229494205337832972438),(749,12282405017),(750,432),(755,26105430022),(757,26373865478),(758,213308745809960),(759,4206132400272307486760),(760,27179171846),(761,27447607302),(762,224853617901608),(763,1950089428668399638),(764,31435871654542306642878486),(765,3514655),(766,3547451),(767,3383355),(768,569514684466311547505743290383),(770,96768164479022),(771,3514653),(772,3383583),(776,1117015865104793657),(777,3547423),(778,216057524879400),(779,6368939076971017257972522568499240),(780,10201341985),(781,3187043),(782,3187015),(783,12617998506),(784,3186983),(787,3186987),(788,1085496717980852429),(790,10551893420373096783894),(791,127007485706326),(792,100615985537169),(793,3547439),(794,1441254696504721440),(795,1117021915708088434),(796,517972787932028935),(797,8892389116447921987698),(798,824246703410585742),(799,3383607),(800,12415533088),(801,3449143),(802,129207314800782),(804,3547447),(806,32989308665882),(807,130872971697813208642543630),(808,13873068559294688067700),(809,9150548930945954291766),(810,927828394858102817),(812,93695994163116321102151711),(813,4169216388078565064718),(814,36574286124867380446691360),(815,3547457),(816,30790016974870),(817,846820507706404471567714803734),(818,1085496717980950733),(819,3285347),(820,222656742391880),(821,224306009833544),(822,3318091),(823,21944680454),(824,132503030833198),(825,8523413693780991590574),(826,1693419987324829721),(827,3481935),(828,3514703),(829,1058472920723611805),(833,3383639),(834,10552375366564442275854),(835,3449175),(836,3514711),(838,3383643),(839,8043600154838469697559),(840,3514715),(843,886430053425704782943010357286),(844,10551929453568162258970),(847,3514721),(848,396364600662482975),(849,16624648679265192862998538),(850,1824024375511933004),(851,27506272499040244306853919),(854,120960977199218),(855,3449191),(860,3416427),(861,3481963),(862,1040432129304018990),(863,4021867631414115401768),(866,1360149213027319846),(868,3481969),(869,103915594293390),(870,8302021233648617103513),(871,3449203),(874,94904624852840169098043423),(876,36573880323514957748928556),(878,2213825479221526577166),(879,517946396499173398),(880,113252852031503),(881,126457998663854),(882,1053945129088696474),(883,32989308600346),(884,4026925088),(885,1292563332980850710),(886,416),(887,420),(888,424),(889,4243215057748501389391),(890,128657021952174),(894,1080959577744670752),(898,8855274904080005603375),(903,8855148803294063091727),(906,702645112874147868),(908,1053960524197716082),(912,963870386419859479),(920,409860003831472142),(928,8486488680432690905202),(931,69519064483545852848431127),(934,100616455241842),(936,7505070978810781734718419558088734),(939,1116979579208007713),(941,7018293144695921463842028973703194),(944,932353976664580118),(945,29319661214940392795144223),(946,11142297321521979711530),(947,164380478373928),(949,16107962574),(954,69518842685763405895426071),(958,1013430327178428573),(969,7464223873909382567510261274902572),(972,53330273763357),(978,409860003831472150),(981,59487983428382150590640564383324520527),(983,8486511197880870289497),(984,8634085150470546735193),(985,4868357730336064831845895062315120),(986,1080993118353318063),(989,9150296712869919252510),(992,842274846687944858),(998,1008908581313396769),(1003,1441218403963764753),(1009,1117015862554853409),(1012,86441110935733452277014553),(1013,32340868851239554226913319),(1015,12765845015779298992207),(1016,1117024664017289336),(1017,1414163272303001611),(1018,581888342202947982872447025183),(1020,9150621011627119288416),(1021,1035930179346415677),(1022,10551947470165694996502),(1023,12617998487),(1025,2941215),(1027,56523849355593576647745559),(1028,34760196392146838866886687),(1029,120960977658043),(1030,981870490875019297),(1031,8265123232001669980187),(1033,119311441690777),(1034,594280738806936846278479700010),(1035,544983387359035417),(1037,428),(1038,4685749180932399450771056817864735),(1039,32438814482449),(1040,14508844000472858901004302),(1041,129206509478030),(1042,413),(1043,36574212409954727564607520),(1044,4685689757391776498417037220249631),(1045,13893189647),(1046,53332488683552),(1047,247724370334834713),(1048,103366643785774),(1049,70730646931632093517963423),(1050,66528238829624),(1051,3481959),(1052,517972787932479526),(1053,1058466873409683663),(1054,11585257898659300130863),(1055,127008023109834),(1056,12618117929805699014681),(1057,990912328974811250),(1058,9150512885651294593079),(1060,1058448728514674830),(1061,846816880043695580120248672326),(1062,2066251526631850164238),(1063,8855148803290573307934),(1064,1441214006924009504),(1065,8670947113974021799960),(1066,3288653839),(1067,1008920126656004129),(1068,13892698183),(1069,12415631392),(1070,130872972157180921396854798),(1071,103366643671154),(1072,101167352135833),(1073,101167352135703),(1075,716158662683533454),(1076,7969822190145430036630),(1077,120960977617055),(1078,68006320514335243818508319),(1079,1040440377856114857),(1080,287),(1081,1630427866859126826),(1082,11142315338119512449038),(1083,123155906691105),(1084,508960090314203165),(1085,1013397337400287374),(1086,968374535870169230),(1087,1396182408629731366),(1088,20602503174),(1089,463901001343385614),(1090,10551974489564368805902),(1092,27506272503542194532073478),(1094,4243233054552609906714),(1095,1035948325181448397),(1096,932341340871843994),(1097,7748434218219788238904),(1098,8265118744350733107257),(1099,481935743771099215),(1101,517964540790104090),(1102,86322065391674),(1104,3481903),(1106,50180527311265766704083018114509692972),(1107,123155906789409),(1108,8486511180284925698087),(1109,1080990362527006776),(1110,2629943),(1111,15034073201),(1112,2810167),(1113,32438948806682),(1114,1058448728514576498),(1115,11806461172968749006865),(1116,463901001410535438),(1117,1040432131183337622),(1118,9150593984536427307062),(1119,932341891634380959),(1120,1121523314097201198),(1121,87971601793177),(1122,102815075917977),(1123,842268248410013742),(1124,17594266632214),(1125,1008908581716049953),(1127,986391685037899935),(1128,1062978718233223343),(1129,927842140230508701),(1130,932341340804694166),(1131,1062978720179241074),(1132,2039904),(1133,3416411),(1134,1058472920119394418),(1135,127008023109774),(1136,118211393167502),(1137,1085494517078286505),(1138,1040432130981970062),(1139,10469482555),(1140,13208413754460270542886),(1141,846849518089030855946956030024),(1142,8633787858466026315806),(1143,819742001720664094),(1144,33853797224871843798065199),(1145,63779392733266),(1146,1042420474522404676952757035030),(1148,102816686727318),(1149,102816686727321),(1150,1085463728604979342),(1151,120410080493651),(1152,8855473083357954695207),(1153,15975272211790069760031),(1154,8486484158686758821927),(1156,103366643654770),(1157,66527433523256),(1159,102816753819802),(1160,63779392602162),(1161,118211594076249),(1162,17833685210871661313736710),(1163,234211372563513350),(1164,3947837444795876573190),(1165,13872496542212319518776),(1166,6862832853051513225232),(1167,13208332681418425950255),(1169,1117021357562339383),(1170,6973639401789924311054),(1171,1121513419297931378),(1172,136349642858551),(1174,490950636989677608),(1176,513468638280368134),(1177,26391433527334),(1178,70730425516595134570651674),(1179,131956429406352),(1180,13872496541113814548536),(1181,4243016879570600337430),(1182,1080987066475610142),(1183,10469253151),(1184,120410617757855),(1185,120410953302203),(1186,116009215451290),(1187,53332488683545),(1188,120960977617083),(1189,96218677321870),(1190,13355960682153647882282),(1191,481918149437308975),(1192,569518312129322200471960215577),(1193,11437499272096421175334),(1194,119857237205085),(1195,1040455773166624934),(1196,1058466323049865370),(1197,7416487435123968778406),(1198,69517699212831160720064556),(1199,129207382008013),(1200,131951059410991),(1201,517972787932512298),(1202,50180425797706665224329715836525076522),(1203,117276946601783268303298598),(1204,123709488029810),(1207,995413729243398297),(1208,113813010899103),(1209,118211594494102),(1210,10551893411576601034759),(1212,1080987069697179706),(1213,136351858401432),(1214,130872677081337733121826838),(1215,123709890977992),(1216,127008023109647),(1217,71032952232041246404968562),(1218,1008926173902356513),(1219,1080950779504500769),(1220,1657386792527921199),(1221,11806425144171730042905),(1222,1035928531287408799),(1223,136355885252797),(1224,1040445321497026649),(1225,311),(1226,100617260679225),(1227,842273747041992818),(1229,8302021240799134081227),(1231,708172733762614003680923615263),(1232,1017933926604423282),(1233,123707608785049),(1234,129207314800838),(1235,16375799922),(1236,120410617782426),(1237,86446239720618525666762784),(1238,124257364795506),(1239,8043465012764586795031),(1240,1008885487811043375),(1241,123709622419609),(1242,544997681010171936),(1243,747805852612901954708832616486),(1244,3357685767219580567558),(1245,8634067138824910782578),(1246,986391685037965471),(1247,7505387856700126030729720984199195),(1248,118761685475478),(1249,1441214007192444960),(1251,12765628834200420605963),(1253,1040449725517127830),(1254,788217356233130129),(1255,74962256073004392680521758),(1257,986376289995956366),(1258,304929226564942226107159912208006857883679),(1259,1085494518957400233),(1260,1116994972370288697),(1261,8671010167668145250461),(1262,136901479833714),(1263,14497276083),(1264,1040455770481967273),(1265,87421510402081),(1266,62126433886240),(1267,517946946456313882),(1269,1013430876934185105),(1270,18438295717155610491609113),(1271,544997684231733304),(1272,3357663246469174509575),(1274,13208413754460270772294),(1275,1121520563573293170),(1276,118761685508210),(1277,9150580471538589622386),(1278,23878056036510077672480790),(1279,1058472370632253645),(1280,124259243876466),(1282,11437373169657520209951),(1283,846820508149126327687409426454),(1284,8523328116583991533599),(1285,409870999954382877),(1287,1058448727105191982),(1288,747734221765796391423100370950),(1289,9150666051479267893455),(1290,986391685037818015),(1291,128657490829387),(1292,101167351980146),(1293,517963990832963606),(1294,1040449725315407986),(1295,1116992773749678110),(1296,4026990624),(1297,1116992773347049504),(1298,1116994974383554617),(1299,1441184320109912089),(1300,886401642377635721902182555727),(1301,10551929453568162258958),(1303,477437642238148614),(1304,72544035498902454085812246),(1305,9150404799258694139926),(1306,1117024661197946937),(1307,11806974655894640771104),(1308,1666456670857748530),(1309,96768432914478),(1311,968370137823649937),(1312,968390482010407065),(1314,1121523315976626377),(1315,32038784983802034270830602),(1316,824258249557745814),(1318,9150666024530091565088),(1319,1378133375638200343),(1320,6936868843000473018281953585455155),(1322,1396207697464320022),(1324,8597218666330316988586),(1325,102815746965618),(1326,3758489632),(1329,101167351980187),(1330,8080642292014457733263),(1331,846779546632380530),(1332,1013430876867133593),(1333,1013430323218956363),(1335,842274297670320242),(1336,284757040223115862520848039968),(1337,121510733349021),(1338,136903761952921),(1339,14765744330),(1340,120960977617053),(1341,17531343052985563827470346),(1342,127005942538286),(1343,102816619479190),(1344,134704403030131),(1345,124259512279154),(1346,846779546565034098),(1347,1121499123700424818),(1348,72543592885088743304986653),(1349,195166803951656),(1350,129206509478086),(1351,932332544577454225),(1352,1080993118353580234),(1353,1044962122311327951),(1354,932333094467485841),(1355,1035947225669820618),(1358,33851841631294956146851856),(1359,1080993118353580239),(1362,127008090284239),(1366,118761685926041),(1367,224857711607857),(1368,134153036587122),(1369,11806956639300933353504),(1370,13893156879),(1371,8265069173412978876431),(1372,127006881923177),(1373,9150548933144977547322),(1374,1121520566325100658),(1375,120410080764018),(1376,571992983282041853086264336499),(1378,86446239720631715443769375),(1379,1053962174002225353),(1380,8855364983772758269967),(1382,120960977641626),(1383,6937178365188563638535128731017271),(1385,127008023109787),(1386,1080990919330308294),(1387,113812741644303),(1388,1058470170803527726),(1389,1117016964482875506),(1390,103366643630194),(1391,100616052662426),(1392,12483526717),(1393,19109802615014026643901938234984448006),(1394,118210788810902),(1395,134155116961906),(1396,470998320466051795553780915749505871372314),(1397,1441184869798633497),(1398,972895731307430002),(1399,71032915284523648158122098),(1400,1080987068086222902),(1401,136351656902713),(1402,1058448728716075162),(1403,71032915316054894205812850),(1404,7626800098753644282063944331755574),(1405,8892384613397849039017),(1406,213308745850927),(1407,1824007878944710662),(1408,123709890822301),(1409,200118633340972),(1410,282276625233717865230715060255),(1411,1058459725644292241),(1412,102816485294234),(1413,1058449279075868826),(1414,120410819068061),(1415,120407194804366),(1416,1035927981598785678),(1417,3911061066183834984454),(1418,124807925784691),(1419,12618036865563303231567),(1420,8855274856800871374880),(1421,1544801199621603384),(1422,1085487363003785247),(1423,8670987648019868377263),(1424,777461105199508220569635397678),(1425,644071375254183978),(1426,124259512311922),(1427,1121520564580032626),(1428,1040428282691272873),(1429,66498447071048940483936400),(1430,8080516178031825715357),(1431,1040448076048335047),(1432,1044962121573064870),(1433,52895744001403356337938458),(1434,8523382168583801094294),(1436,1121523865061097589),(1437,981863889644036125),(1438,7600743172038122463310),(1439,981870487184031777),(1440,8670811983992618975386),(1441,103915862761628),(1442,103366643630231),(1443,846779544954421390),(1444,1441214007192518703),(1445,6369444173131509738296707431907350),(1446,8486322015906839584791),(1447,11807033199947459985440),(1448,1053962723153674399),(1450,1540347076943732758),(1451,986406526230118514),(1452,1040450824827379878),(1454,100615985512590),(1455,123155772473377),(1457,8855495625550381531290),(1458,4126073443098576758769617149444126071952048160),(1459,1116979579207491614),(1460,136354475982937),(1461,74962256181103973447884832),(1462,927843787484307514),(1465,69521499588903459315114023),(1466,12617969311018801094687),(1467,1080987069696950302),(1470,1040432130981847154),(1471,20065632262),(1472,986391134678106271),(1473,120407261962393),(1474,1080983771161567322),(1475,118210050842790),(1477,74962256073004388922425374),(1478,102815008759950),(1479,355810761995714591),(1480,10604478497),(1481,100063678693408),(1482,1441182670305615901),(1483,120410080772283),(1484,1040455773099507878),(1485,100616455323807),(1486,2176927492972508094490),(1487,1058473471284396146),(1489,71032952232058840738758770),(1490,842274846889312426),(1491,74962256073004386170961950),(1492,1080963976328511545),(1494,34155733423769634547515398),(1495,1080977172750008378),(1496,684626315781611544),(1497,927825095786635288),(1498,1080987068354658362),(1499,1008893738108059706),(1500,1013397337601654926),(1501,118208238706845),(1502,175933739204640),(1504,481918149437284378),(1505,1040427732532715665),(1507,36574212409954727564599328),(1508,123159933321309),(1509,8634116675671562698867),(1510,132503232192687),(1511,1085496717980590253),(1512,13577348635934797389872),(1513,981871589849776161),(1514,12765628834750780792858),(1515,117661570277575),(1516,1121523315976298665),(1517,132503366205497),(1518,8486322008206566809616),(1519,1116954833686224928),(1520,1837532977048485940),(1521,1040455772025569327),(1522,13872496542763753201720),(1523,1117015863091470423),(1524,1117015867252736089),(1526,129208119681138),(1527,120408805474463),(1528,123155772538913),(1529,9150539939142346096754),(1531,70730646931632093518160014),(1532,102816686727327),(1533,1008921775722152029),(1534,8634112156672665083962),(1535,7600878300365559554063),(1536,134705007009907),(1537,13208386729564038815782),(1538,596757828733772546724802691217),(1539,13825605729),(1540,108202698242195238399959087),(1541,96768767614991),(1542,129205167038621),(1543,118209782366374),(1544,126457662332999),(1545,103916131229846),(1546,100616052662429),(1547,1040432130981879922),(1548,8486434619096563007647),(1550,1117005966950203505),(1551,136354877808745),(1552,101167351988383),(1553,824246703410593945),(1554,8707921672960638042284),(1555,16322417233370934451429382),(1556,98967926169768),(1557,1013406134097330321),(1558,1080993118353195178),(1559,932346290217803935),(1562,644071375254192175),(1563,91277847448039477437923375),(1565,96217938993297),(1566,842273747646120104),(1567,32989040082969),(1568,71032915266509249380204658),(1569,990912328102273181),(1571,6899906535768945041562),(1572,14905446625006609326090),(1573,123704722202671),(1575,103366643867818),(1576,1080993118353236138),(1577,103366643867802),(1578,120410617364555),(1579,118209849516210),(1580,1040432681274720431),(1581,11437499272096421175318),(1582,4026990640),(1584,4543715363933145492492729298616464),(1585,1053945128820097138),(1586,1099006964489633906),(1587,8486430115490425069607),(1588,101167352160422),(1589,118761685925911),(1590,7896044219949998620695),(1591,9150620988537844391975),(1593,11437373169657520111647),(1594,6125540256393235927987932551790632),(1595,1058466321506164850),(1596,1017916332539568242),(1597,1121511768352768114),(1598,118209782210674),(1599,1053962723153895575),(1600,1058466322848276639),(1601,355810211233259546),(1603,116009215451293),(1604,86441553675605619815735313),(1605,806229552631603247),(1606,104576326557677776622018591),(1608,1035914785915191329),(1609,113648177637759674756169784),(1610,122414291183444772564230166),(1611,846779545021571226),(1612,96722330548270654896406560),(1614,11437526291494759424041),(1615,34458555084417158242156576),(1616,1085494518957334697),(1617,12550840477),(1618,767611684168065468537604784168),(1619,74962256293718159898493070),(1620,7505070978808051422927532427984912),(1621,1013413282802032797),(1622,129207314800655),(1623,87971601817753),(1624,68009715026031669142495374),(1625,120960977428594),(1626,70730683775565250262589585),(1627,788217906391629969),(1628,1040456322385240206),(1630,8670987641972487307438),(1631,1751932692720738310),(1632,9187537021625127215218),(1633,53330340937759),(1634,1085496716705767594),(1635,120409074098346),(1636,123709756661965),(1638,8264938578374802260001),(1639,1751930493697449994),(1641,6287799533827022899667315317899304),(1642,8670987648569691291822),(1643,11437526309087280939033),(1644,7504788693721075031186426613301288),(1645,1675403390463221812),(1646,8195009592078595304595239553302568),(1647,222654258995215),(1648,129207314800791),(1649,1058472920454783090),(1651,12765664862997775466522),(1652,1058466323385409693),(1653,8671010163818981802098),(1654,129206173704365),(1655,9150638968851158327395),(1657,108203104088588605979025455),(1658,111829881547431942942285874),(1659,113652751966364216383176756),(1661,1010267275345448851108805279782),(1662,103916131229862),(1663,136905304703072),(1664,1013410532143865998),(1665,101167352111273),(1666,1116992773615460380),(1667,103916399558813),(1668,93468018745393),(1669,842272098311438490),(1670,136903292002418),(1671,108202661326189092844003375),(1672,62126165450784),(1674,12765664863547799822362),(1675,1058466322378367130),(1676,8855491060922825105507),(1677,93696215596118192817561625),(1678,1058442131310518414),(1679,842269349196734606),(1680,13825351777),(1681,16107815009),(1682,1008892088773951521),(1683,463919145969901590),(1684,824254950418817166),(1685,247724370401951767),(1686,1116992772810154000),(1687,1121523315238363340),(1688,1040449725315408017),(1690,127005942538409),(1691,136354609979506),(1692,12618117929806504124441),(1693,8043744286519219970071),(1694,544997681010049041),(1695,136905305473168),(1696,100061396852759),(1697,93694961001327506592374815),(1700,2176950013719759618054),(1701,10551893420373029634070),(1702,3408030),(1703,85771571437601),(1704,1080977172749623354),(1705,13872496536165609562167),(1706,58830449360938),(1707,1117005969499996217),(1708,1441218405171699737),(1709,111829881506892948957519927),(1710,16375832690),(1711,34759827421229969580310534),(1712,927767363909312538),(1714,9150639005135377129515),(1715,9664602161),(1716,10552519497145815138318),(1717,828762947891486873),(1719,16107815056),(1720,1040449725315539103),(1721,136349643186265),(1722,117657945514073),(1723,8486511163792654278743),(1724,9664602209),(1725,71032915230462858631528562),(1726,123707340349597),(1727,119859249930267),(1728,2176968032515577339926),(1729,4169211884478937686041),(1730,10200817695),(1731,128655343083563),(1732,86743637538542289527496718),(1733,1441218405239021600),(1734,10671595673),(1735,1040451924674601102),(1736,517967839459205205),(1737,1013406134097363089),(1738,8486466127797655748697),(1739,86446867058562757462065183),(1740,1013410532143874201),(1741,123159664599129),(1742,1053921485226065999),(1743,792356586808438597562869219360),(1746,9150666047630171045977),(1748,118210050850999),(1750,842273747042017394),(1751,120411020517559),(1752,1121496924475826326),(1753,10201538617),(1754,6789226074074258546785),(1755,4132543606550396543020),(1756,1040434330542137494),(1757,8634112174271495790734),(1759,1837521980254511180),(1760,1035946124346056878),(1761,102815008759953),(1762,116010759012502),(1763,16644964449),(1765,824254950284402785),(1766,8523238035801391882410),(1767,945838393240854617),(1768,4464621029226359218201),(1769,1058448729051619482),(1771,91268994965550),(1772,1035914782559707169),(1773,102814739865633),(1774,2351151),(1775,91282754466637057448337422),(1776,824246153520562329),(1779,8855256894083166822423),(1780,846825948315481241548315213846),(1781,1040449725315334258),(1782,83566574952471),(1783,8539191583507310222807736428888104),(1784,788217356300238993),(1786,136354475475033),(1787,136899802136609),(1788,1058448728514617486),(1789,83568722632727),(1790,1035907085977788447),(1791,86871620321313),(1792,8634062633025789968498),(1793,69823436008529866393845783),(1794,71032472544650382047158386),(1795,8670960626971792859293),(1797,1008908581581832225),(1798,2176931999320511864846),(1799,116004315774998),(1800,124259512541298),(1801,96723215973965198516518944),(1804,788217356501598353),(1805,93695994163116321169399833),(1806,8523382164185217736858),(1807,61479228978963046655519744161149763624),(1808,103367400765086945107173401),(1809,9150404794864540024864),(1810,343),(1811,1058466321506164911),(1812,299615343193583924726896984095),(1814,990912328974418034),(1815,15032655903),(1816,1053944578527313966),(1817,18136064257743956060880902),(1818,6288116497256650051988519800659990),(1820,1396207697397170198),(1821,15033565217),(1822,1035951070201561121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b43db816914d1 0x1fb416782110136 0x17f41b884c70f06 0x126441285dd0cae) (w 0x8460c7800d002e 0x23c6f6848309a9 0xb3c23a8d810f6e 0x8443cb87830fda)) (q (w 0x8460c7800d002e 0x210a1b8c04f1b1d 0x63c3c144099336 0x115648185dc8893) (w 0x84450987b7144a 0x63c05f84490a1e 0xb3c3f6447580ae 0x26c23a8d81092b))) (q (q (w 0x2fc50987b70892 0x2fe02b82110a1e 0x4ae552812b0811 0x9ac00380190091) (w 0x327c58284eb1192 0x360404d83cf0f22 0x4ac3db809b092a 0x5c05f85e30892)) (q (w 0x1e5a05fc211001a 0x1edc04d84950dbe 0x2fc0c787830022 0x168c2de854a8423) (w 0x2dd41b083ff0a52 0x1df4231838d0d42 0x190c12e8c730306 0x206c37786610d12)))) (q (q (q (w 0x178c24a809b1376 0x84408c8b91098e 0x4f400887b70f06 0x63c00b800d017e) (w 0x1df45c8426b80ae 0x2fc006813d0232 0x5f421b4017802e 0x14a41ff854b0b46)) (q (w 0x60c5ac8a0916ea 0x1a24321825d18e6 0x26c40d86ef0cc2 0x9ac00b838d88c6) (w 0x1e0c10885e3092a 0x63c05f80110f6e 0x24d43dc400d801a 0x2fe11886e8802f))) (q (q (w 0x1bc01782290edd 0x99406e87310daa 0x1dba0c7c5dd0bfa 0xb1434b4211844a) (w 0xdfc6e284770306 0x215432082c0844b 0x2241b088e90306 0x8a601786ef0d5e)) (q (w 0x226c64683bb1625 0x14042dd426b800a 0x10de45287d28813 0xda416789b503fd) (w 0x195c3ea877b04ca 0x7fe3778643104a 0x2a742f68cbf006d 0xc740c881a9031a))))) (q (q (q (q (w 0x9946c5887f0636 0x1fb45c987db0f06 0x15f43cb80630f52 0x206c2fd88250cae) (w 0x1f4400686ef0c86 0x6c07b86a2806f 0x362c183831b063a 0x1e9402c8b930f06)) (q (w 0x4643e28d7f1ad2 0x206c2fd88250cae 0x17742fe86ef0c86 0xc6c04b853c81ef) (w 0x2d2c18387d7047e 0x7243c1858f1b16 0x16410685631726 0x1e5c07b8cd5075e))) (q (q (w 0x195c2a6850d0fda 0x17f43778643104a 0x15f43e8800d0bba 0xde3e88dc7006e) (w 0x17d40c78681080d 0xc6c18e8183084e 0x8c450285990b2a 0xb3c6c589530312)) (q (w 0x1643c18b9304ca 0x197c32486af0d9e 0x1f842ee85010dde 0xdc3cb87db0fda) (w 0x17c201bc7d1001a 0x4946aa8005003a 0x16c417c82f71192 0xc742fa81790dae)))) (q (q (q (w 0x1b3c40d85fb0636 0x37b462d401d8dde 0x63e2f1803681ef 0xd0c5e881fb1259) (w 0x1c9c0fdc2d705b6 0x89211fc2dd0e56 0x36bc0578d690452 0x3dc23887830f6e)) (q (w 0x206c2fd81190e5e 0x1e5c37786af0c86 0x45a07bc4630fb6 0x20408482051602) (w 0x492084c16b0142 0x254c0c88855197e 0x17b407b81090f06 0x157412284630e26))) (q (q (w 0xc740fd8a5d1156 0x1b1c18c8ae10636 0x190c40d85fb104a 0x1f9c3ed87970dde) (w 0x97443040f78a9a 0xb6c3c186170e5e 0x279416282d705ba 0x3dc51086e91b16)) (q (w 0x195c3f680370a9a 0x342ee85fd104a 0x3de0c787e70f2e 0x64c641823d07f9) (w 0x188c65f85670706 0x18542f68bd10cfa 0xb3c16d83430bea 0x177431988250d8e)))))) (q (q (q (q (q (w 0xc6c00787e10fce 0x19aa084c797063a 0x2f945578429070a 0xc6c0848a5d1156) (w 0x13ec3cb88250db6 0x1f6c3f0850113ea 0x4263f386ef0d5e 0xb5c16d8241184d)) (q (w 0x28843748d8b13ca 0x27d400783b90212 0x3dc3f0850109f6 0x1abc35c87db0fce) (w 0x20943778d4d0cae 0xdc277800d0232 0x1b0201bc18f0fda 0xe2458184730cd2))) (q (q (w 0x344207bc82d0772 0x1e9a084c9e503f6 0x178c3e3411787c2 0x63e04d8d8082d7) (w 0x12dc416896f1be9 0x13bc20c8e2d1352 0x26c02c8782840b 0x8143db8b690922)) (q (w 0x1fb405e80d109de 0x81600680371afe 0x2da46fa80a316ad 0x1f9c3ed84ef104e) (w 0x7ac090840a844b 0xea4247835e847b 0x1cbc0b4823d0f52 0x104c1cb87b71a72)))) (q (q (q (w 0x12c42598e2d07fe 0x1d1411287d1098e 0x206c34482050fb6 0x12643cb80d30fda) (w 0x34401b800d1afe 0x23c04d84be81a7 0x816470835e82d3 0x8962fa86d719ed)) (q (w 0xbfa11ec82306bd 0x17742ae8031199e 0xc405942f99192 0x36d46e581bc8167) (w 0xbfc13882c285ff 0x64c47442ff9b96 0x64e5f2836705b6 0x602138c2711491))) (q (q (w 0x2ad2183cd1d1a52 0x8121c2c02f17ee 0x1643e8438988fa 0xffc1ea43b98bc6) (w 0x206c348837f07ea 0x1cc43d486ef0d5e 0x1f6c464808f0f8a 0x23c3e287310452)) (q (w 0xee43f387db1192 0xdc06987970fda 0x336c5ea4229801a 0xc8428381930636) (w 0x60c35586d70c46 0x23a44fa85f30bd6 0x35843d48c11007a 0x64e15287db0f8a))))) (q (q (q (q (w 0x1ba437381c91a11 0x5b40c98cb115c2 0x2f1c05987d10e26 0x1f9c11487b71356) (w 0xbc01b81190772 0x1e5c3e28731000a 0x17ec41286db0cae 0x1bbc357881b0d22)) (q (w 0x232404785dd0bfa 0x34c3f6800d0fb6 0x9c009835e8327 0x11f40b3806500ce) (w 0x1d14059872f0e26 0xaa404882310f6e 0x64c3c18b93158a 0x1432b85fb011e))) (q (q (w 0x209440d88c9005e 0xdc3f687c50e62 0xdfa009c79701a6 0xbfc05e41938832) (w 0x8a62858a82817b 0x1dbc02387a90c8a 0x49401787ed017a 0x9c40de82c0817b)) (q (w 0x24c474872f0306 0x1dbc0c987b71822 0x1f6c37786af0dc2 0x64e3f3802f011e) (w 0x19a17fc74116ad 0x16c0b683e10a92 0x1cbc05987d10e26 0xbfc3db8093178e)))) (q (q (q (w 0x1405e87e70326 0x17ec0478125005e 0x209440d88c90cae 0x343cb87db0fda) (w 0x16e00980d3006e 0x25cc2858e051025 0x1cbc20c8e1109aa 0x26c04887450f6e)) (q (w 0x23c3cb87830552 0xdc006805b1192 0x8f2009c01301a6 0x23c1c4403788fa) (w 0x4646b48123005e 0xdd401b405b9afe 0x32b451540378112 0x12ac04c85a080cf))) (q (q (w 0x1a4434486f306ce 0x13c2ad40899036 0x4a2049c87707be 0x1a542f386390132) (w 0x11fc4e38d910982 0x22427280930f92 0x1a4467383970776 0x50440d889b0bf6)) (q (w 0x134c0068e3d0a1a 0x1edc202814b0232 0x261440780130022 0x24e009814b0232) (w 0x2ce3ec84ab0f85 0x1f0c3d3836710d9 0x2f600887b70fb2 0x1f12069c00d0fb5))))))) (q (q (q (q (q (q (w 0x443db80d30112 0x340098093017a 0x2a5c27e40bd8f52 0x12dc1cb8011027a) (w 0x443db889b19ce 0x35fc3e2881b0d22 0x24c009800d017a 0x349c23788888127)) (q (w 0x7ac08f8043007a 0x2f600887b7094e 0x10041cc86a50519 0x209436d84ed094a) (w 0x1b4c354881b0d22 0x126c58b41938cce 0x64c1df80bd0d4a 0x206c34886890d52))) (q (q (w 0x2f20c9c0110f6e 0x2f65ea839b077e 0x141a11ece2f0025 0x206c34880bd0326) (w 0x14bc3d48c1113ea 0x1abc00887b70fce 0x1fb46bf85e30dde 0x4c049823d01a6)) (q (w 0x27fc3f04093801a 0x23c11d8875099a 0xbc02781290ede 0x1e5c389872f1962) (w 0x5140a4813d0fce 0x206c2fd81191722 0x178c00885dd0c66 0x34009823d1afe)))) (q (q (q (w 0x357a027c7c50126 0x25d4227803d07ce 0x17ec00887b70252 0xf61f5881b0d12) (w 0x1ea449f8a6b03d5 0x34068811d0fb6 0x13c00980110f6e 0x257c04784cc8127)) (q (w 0x1f9c51487e1007a 0x24fc60885e3098e 0x4643f687db0f52 0x1bbc357804f0f6e) (w 0x24c00680130022 0x118c3be403d847a 0x30444fa84ff087e 0x1f9c3f687db0f52))) (q (q (w 0x46401e8b910bc6 0x1b6c02787b7027a 0x1abc40d8689104a 0x3400980110dde) (w 0x223c4d9403d847a 0x44389872f13d6 0x8f401e8745098e 0x5140a08149001a)) (q (w 0x177c009c04f0026 0x13e1228350807b 0x13a049c03d0ed5 0x10c210404f8596) (w 0xf601e8d2281a7 0x340a094c2e104dd 0xc74062419385ca 0x2144f280d90082))))) (q (q (q (q (w 0x209432b804f111a 0xa363b18d50847b 0x65217fc0191759 0x122439741958356) (w 0x117c20681308357 0x65415a413188b6 0x1d820cac26518b6 0xcec38e43219412)) (q (w 0x237c244802f0d1e 0x26c04887b7154a 0xdd61b087608677 0xe260c18ab91215) (w 0x206c27585fb0675 0xe6659e87a68677 0x169a1dcc8130261 0x37b21ddc07700ea))) (q (q (w 0x47417d43d58906 0x43e08787c885f7 0x16ec1488531122d 0x1b3c35783030b2a) (w 0x23c2ee85fd0dde 0x6ac0c487ec8607 0x333c14883030bda 0x14040f881d70b2a)) (q (w 0x1abc4f3826500de 0x24404b86ef0d9e 0x102c17f41ab9192 0x7c409640dd81ba) (w 0x144f3806f0036 0x13ac60582b4825b 0x20b20ebc6ef0c86 0x10bc4ac42ff884a)))) (q (q (q (w 0x25c337836e8607 0x98448c436f8136 0x190c27582b50082 0xa0c15943f58dde) (w 0x640c68041056a 0xff62f88c488507 0x220c45c801f03de 0x49a200c0970242)) (q (w 0x184c32481230506 0x21141cc89388507 0x101e3d1879f0f4e 0x1e343c484ab0f09) (w 0x1c746e887948817 0x356a206c78d0f22 0x168a20cc09d145e 0xa7406144218876))) (q (q (w 0x30e40d869f105a 0x2f443b281f3018d 0x7ce6ad87c4818f 0x1622213c41b1559) (w 0xfc498809d0b22 0x19242a683671a1e 0x10a637786af0bba 0x1f0c39182d31c35)) (q (w 0x10ee4b8876e885f 0x10fe3978e210f89 0x16641ff8c551aa9 0x16ea224c6ef0d9e) (w 0x23b41328c5b011e 0x1b3c35785dd0c92 0x2aec206446f8dde 0x1e142978c08881b)))))) (q (q (q (q (q (w 0x11d63c8878d0f2a 0x1e54382852f018d 0x1b1c2ee86330f22 0x1caa063c18d104a) (w 0x1682247cd1b0a5e 0x102c3798367013a 0x1a4434487890f0a 0x14bc567440b9036)) (q (w 0x6660cc876e8937 0x1dba0f0c1e10edd 0x83402a41e583ca 0x89e113876e80ab) (w 0x79a128c2510edd 0x67c3b741e7841a 0x12e025876e833f 0x1dba111c2230edd))) (q (q (w 0x66c3b7405180a2 0x93e127876e8337 0x1dba125c24b0edd 0x157c3b7421f843e) (w 0x12ce365876e895f 0x1bd225fc94b0edd 0x83437144c1841a 0x1356471876e898b)) (q (w 0x1dba271c8d10edd 0x2c443b744e7960e 0x13be106855a89db 0x1dba29bc20d0ce5) (w 0x2f343b7453d9652 0x152e58f876e8a93 0x1dba2adcbcf0edd 0x23543b7455f9092)))) (q (q (q (w 0x160e617876e8acf 0x1dba2c7c8e50edd 0x20cc3b745919856 0x16b65d2876e8b3b) (w 0x1dba2ddc20d18c9 0x83461245bd9942 0x172e660876e8b8f 0x1dba2f4cd290edd)) (q (w 0x340c3b745eb9a3e 0x185e1068dc08c2b 0x3352311c20d1319 0x374c3b74641841a) (w 0x68e10681a28c8f 0x1dba240c4810edd 0x2f643b7427584ea 0x199e10686e48c97))) (q (q (w 0x1dba335c20d18c5 0x32dc3b7467394b2 0x19fe585876e8cfb 0x1dba340caf50edd) (w 0x22fc3b745718ae2 0x1a5e560876e8d2b 0x1dba352c8910edd 0x8340df46b19176)) (q (w 0x1ace51f876e837f 0x1dba360cc590edd 0x27343b7414f829e 0x1b4e6fc876e8d97) (w 0x1bf236ac9e10edd 0x30643b746df841a 0x1b9661d876e8dc7 0x1dba37ac8fd0edd))))) (q (q (q (q (w 0x2df43b746fd916a 0x1d063da876e8e0b 0x1dba3b1c20d1979 0x364c3b747699682) (w 0x1dc66dc876e8edb 0x1dba3becdcd0edd 0x4543b747879be2 0x1e96599876e822b)) (q (w 0x1dba3dacca70edd 0x35c43b743338666 0x1fde5e1876e8f7b 0x1dba126c24d0edd) (w 0x2343b74801980a 0x7060e0876e811b 0x1dba402c20d1881 0x25f43b748119af6))) (q (q (w 0x209e713876e9033 0x1dba100c2010edd 0x834469422b8456 0x210e57d876e9067) (w 0x1dba110c2210edd 0x38643b74845982e 0x21261068a30908f 0x1dba0dec1bd0edd)) (q (w 0x6943b74445888a 0x2186666876e834b 0x1dba432c20d1305 0x32043b747f58fea) (w 0x8361068aee910f 0x1dba0ebc1d70edd 0x64c3b74307860e 0xe961d2876e8327)))) (q (q (q (w 0x1dba12ac2550edd 0x32d43b7437186e2 0x1dbe414876e9113 0x20ea414c0110f6d) (w 0x20ee4ed86411472 0x13bc5f18bd70761 0x222e68a87b68763 0xe22448c52107c1)) (q (w 0x3524180438986c2 0x227e009875e9133 0x254c52e81831bad 0x70a451c5dd0c92) (w 0x228c49488a582b6 0x4f40e148b580a2 0x90418d82249177 0xda451086db048a))) (q (q (w 0x2b3a112c2cf104a 0x9163ea848f1162 0x1bbc35789311a1d 0x1b946578d4e891f) (w 0x22c609e81570e5e 0x22fe0e482310d29 0x2902466c3190dd1 0x23461d5847d88fa)) (q (w 0x23c469c0e30acd 0x2b8430281830566 0x177451082310c92 0x227c02882cf06d2) (w 0x2f24231833291ab 0x38c07889f911ce 0x144056856701a2 0x1aac283891e8667)))))))) (q (q (q (q (q (q (q (w 0xf842fa895306c2 0x8d432486af0636 0x1bbc510804d0466 0x63438983690bba) (w 0xb3c3cb87db05e2 0x235644f854d11aa 0x2a72470c029180d 0x1edc1f78d530a6a)) (q (w 0x1b6c570831b11c2 0xda44128a2103ea 0x17942be87a90fb6 0x227c46a8797059e) (w 0x1edc04e891487df 0x63401482b310fe 0x1ea43ed8713007e 0x8cc11a864915c2))) (q (q (w 0xbc41b485dd1442 0xb3c44f879707de 0x4ca01fc7d111aa 0xbf606882fd1646) (w 0xbf45ce82f71c65 0x21fc159808f013a 0x177448586490a6a 0x4f43cb87db031a)) (q (w 0x11ac1f7c2cf1052 0x227c01f88b11052 0x14d66578b5e807f 0xfe3f6803f0fa1) (w 0x2e0a19ac335055d 0x38c3b648b182c6 0x12c45148d58e02 0x235460f8713044a)))) (q (q (q (w 0xda4510824715c2 0x227c01f87e7059e 0x23564da803f0bc6 0x23543f385e3007d) (w 0x21042388b1a91ab 0x205c397447186ce 0x4f45c1840d04ca 0x227c46a88290022)) (q (w 0x227c45d88d4881b 0x1ea42d087c491c3 0x316c4a98513013a 0x1774324840b03e6) (w 0x1bbc367881b0d22 0x103447088ab0fb6 0x7ce16788d51052 0xb3c24d84710e5d))) (q (q (w 0x3572205c81b0d12 0x27c5f281350b52 0x102c203440d8fce 0x2354414813d081a) (w 0x1b6c0f982cf113e 0x178c3ed88e1104a 0x6343ed41f3807e 0x19243cb8953080f)) (q (w 0xbdc10b440b8bba 0x18cc4b080c718ba 0x1774324818d055e 0x85e026887a818f) (w 0xbdc2478b490f45 0x11d417e8b9d03a2 0x23c04e80c7042e 0xfc0c682af0566))))) (q (q (q (q (w 0x209432b813d113e 0x1bbc35785dd0c92 0x7cc2a682cf0816 0x178c3ed88d51052) (w 0x1cc3b6403f807e 0x31e12387110b22 0x49201fc03f0fd9 0xfec02f41d1825a)) (q (w 0x1c3228049101e 0x28ac32c8019005e 0x17e3db83cf0d32 0x23c04a86cb0e39) (w 0x181438081830566 0x192452e8231048e 0x27450841f38bba 0x291a10bc18d056a))) (q (q (w 0x1e3445c87650036 0xc7410b8cd885fb 0x344414482fd04ca 0x195c11d89e5009e) (w 0x17743248633104a 0xff2205c6ef0d9e 0xacc00d800503e2 0x63445c876512a6)) (q (w 0xc6c0c28cd88037 0x1e34132831d12a6 0x6e11d8b490036 0x7cc123804b0e01) (w 0xb1c17e41f394ba 0x2c6411d89e5009e 0x18cc41286570f22 0x142f342fd8bba)))) (q (q (q (w 0x17b40c688b9056a 0x1fcc18081cb19b2 0x6c1a282cb058e 0x2ce200dc2650476) (w 0xffc28c89110a5a 0x23c22f845b06c2 0x1abc2ee8649056a 0x32fc0e843fd8dde)) (q (w 0x7d418d80970bda 0x184c6618a5d1b02 0x32fc46441d18bba 0xff42f682ab0322) (w 0x17c3748489063a 0xb341638b210e5e 0x24c02781d1058a 0x1d7c3e887db0fce))) (q (q (w 0x195c30986490bfa 0xfc2a688250bba 0x2b8202fc79704ca 0xb3439786e9114a) (w 0x74602888a31642 0x17742fe805f0a9a 0x31202fc76b0f2e 0x1d7c6b4803b0082)) (q (w 0x195c4e1804f063a 0x1f9c2ee8613104a 0x1edc24483fc881b 0x1f6c205872f031a) (w 0x16fc688898b058a 0x1f9c13288250cae 0xfc2a6805f05fa 0x211a1fec22d00bf)))))) (q (q (q (q (q (w 0x382c0ac870101c6 0x3443d2440b8f16 0x4f402886a508e3 0x1d14025886688eb) (w 0x123e0ab872f1c76 0x27c054449b82a6 0x1f42289c67d026a 0x17c1fe849b8936)) (q (w 0x22e401788668a33 0x1e440ac823b0e02 0x1e2c3c687cd1c16 0xff61fe851900be) (w 0x209432b801b0fcd 0x17742fe86490c66 0x14641fe86ef0d9e 0xfc2df854d00be))) (q (q (w 0x232200dc03f0bc2 0x1d7c6b48d7f025a 0x1eda02fc5dd0c26 0xaa43a28ce900ce) (w 0x4b62ee86130ebe 0x1edc04780370e5d 0x2b1401788c903fa 0x1d7c6b48d7f0f8a)) (q (w 0x1774309801b054a 0x2dda01bc797025a 0xdc3b5412d8126 0x1daa01bc03f0bc2) (w 0x13420fec037110e 0x21e43a281c302ba 0x1e5c3e887e70f8a 0xde3b581fd006e)))) (q (q (q (w 0x247c45c836107b9 0x1bbc35787db0aee 0x19041d784ff02bb 0x23c468815c83fb) (w 0x85c15a85070f6e 0xb1c39782f70c36 0x262c4f2804f12ce 0x15dc0c686c51a22)) (q (w 0x195c2a687db0fce 0x17743248633104a 0xdc3e882fd1a46 0xfc2f0801b0a9a) (w 0x274a0aec22d006f 0x2e0c0548bf10096 0x21e42474217827a 0xbf63e887e70f8a))) (q (q (w 0xdc0ae840b042e 0x25e40fec1fd07bb 0x1f6c21487a887fb 0xf740fe83fd0853) (w 0x7f600d80371052 0xff6380891d10cd 0x1e2c3e68e0b02b2 0xdc0ae83cf0232)) (q (w 0x18644338744891f 0x38ec3e28879009a 0xdc24787d10fce 0x25e40aec1fd02ba) (w 0x6c1ee815d0852 0xfc2f080371052 0xb3404888188037 0x17742fe81d0806f))))) (q (q (q (q (w 0x74623e872e82bb 0x17da0fec4510de9 0x1cbc34582cd012a 0xd9426d43dd887e) (w 0xf744528ae10e8a 0x9943e887c5080a 0x177c00d43658f2e 0xcb4397401b807e)) (q (w 0xb344f68aea807f 0x209432b875f0e5e 0x1cbc5708c3e87bb 0x1c4a214c16302be) (w 0x11ac5c542f185e2 0x2e2a247c75d0ea6 0x136e55284630f7a 0x367c59087991a09))) (q (q (w 0x195c2fe88b51146 0xa942a688250bba 0x12ec3db848f00a2 0x136c152801b00ae) (w 0x12ee00d8057054a 0x136e00d805716ed 0x228a28cc24714b9 0x24dc02586b315e6)) (q (w 0x12ec152897909b6 0x179e25d893689b7 0x1fc22fbc847126d 0x179c02588a3059e) (w 0x12ec1528979091e 0x136c3db801b00ae 0x6c02b875e8977 0x179e0af8bba89b7)))) (q (q (q (w 0x179c57084951441 0x1eda25dc4bb09b6 0x289426d84bb03e6 0x12c20f9c791054a) (w 0x57c26380e7190e 0xc6c0d48cd282bf 0x288452e8953063a 0x6a613285dd0c92)) (q (w 0xb2c1638b2116c9 0x17f436781a9059e 0x17fc2ee86ef0cae 0x15340f984bb84ca) (w 0x124a0f9c01b0a22 0x1cbc04784cf0d96 0x20a416788170cc2 0x11c433e449384ca))) (q (q (w 0x4f424987e30096 0x11c60f984db0816 0x1984249c0e3099d 0x37a30cc265059e) (w 0x29c15a8589001e 0x356c28186a90926 0x57c30c87c3080a 0x192441485110a9a)) (q (w 0x99437786cf0bba 0x344473864c801f 0x9941678661099e 0x7cc00d800f0fda) (w 0x3e3cb847109b6 0x14442a684bb0f2d 0x1b945f841f38036 0x126c0f9447196be))))))) (q (q (q (q (q (q (w 0x178c00741f389b6 0x544389400f83e6 0x2cec39c41f38e8a 0x17c400c806e8927) (w 0x32741a58179042a 0x27418e831b12a6 0x19844148c5d0c92 0x344411d82650bba)) (q (w 0x1d7447787590e96 0x26d43c844bb854a 0x1f9a26dc00f0f2a 0x37ba30cc00f136a) (w 0x1bbc16582c7063a 0x18643f28d1113ca 0x3c00d85110a9a 0xd2a26dc4db04ca))) (q (q (w 0x19340378347042a 0x23c4a989e301a2 0x9942ee86610c92 0x12ec1678797068f) (w 0x136c00d8057001e 0xad40c585f08697 0x3440e584cf02f2 0x17f432683010fe6)) (q (w 0xd1416582c70c92 0x1e5413283470bba 0x15c25d84db0696 0x178c0e5c00f0036) (w 0x2da41828c928697 0x2b843af87130052 0xda46c588b70466 0x15f40078511059e)))) (q (q (q (w 0x1e5c2ff86db0cae 0x72c3f6801b00ae 0x62c15a41cb8696 0xd1c3af4305813a) (w 0x1e5c3f682cf068f 0x72c007801b00ae 0x11341b08be2801f 0xc6c20141cb811e)) (q (w 0xda45108da50466 0x242a1a5c2cf1a22 0x34441a58da50716 0x1afc3c9434b859e) (w 0x88c57b438b863a 0x16dc5cc80770276 0x2fb414b81811022 0x14242ad85bd19c6))) (q (q (w 0x179414b81a08807 0x1e5a14bc5090806 0xa5c67185110696 0x6c02b800f0ebe) (w 0x36dc6a9434b8fda 0x8cc3cb831b0fa2 0xb3c1b486db1442 0x338c3db8511104a)) (q (w 0x15f402b875f052e 0x1fb400d800f0696 0xd2e31b81a080af 0x15e007801b00ae) (w 0x177441a86490669 0x60c2968b9e866b 0xcd628483351216 0xcd20dbc1b70301))))) (q (q (q (q (w 0xb3c3e8882908d6 0x1fb400d800f00ae 0x3e00d800f0696 0xa9404989810675) (w 0x20b202bc00f0036 0xfb464c433588c6 0xa8c41282c50cae 0x1f9c58687a90656)) (q (w 0x4c42dc807500d6 0x44522847b06be 0xa343c242a3953e 0x3362146c74b0f16) (w 0xc0418e81a90596 0x14442a6828d04ca 0x17742fe85bf0036 0xa3600786ef0d9e))) (q (q (w 0xc0406885f715c1 0xa344bc826500de 0x60414081c9153e 0x6c2ef8c2d0c96) (w 0x3c2ee85fd0f6e 0xc0610b822c851b 0x192c0c082a3051a 0x3c2ef857b0b8e)) (q (w 0xeb4548428d8036 0x23fa146c28d0cca 0x994037859901a2 0x1d2a151c6ef0d9e) (w 0x147422b432b8126 0xb142d483ff0bb2 0x99462d85950b32 0x1b3c2ee864909fe)))) (q (q (q (w 0xa344bc833b8dde 0x11ec098808f1a5e 0x19a098c01b001e 0x221c033c74b1196) (w 0xebc2b081c90546 0xa8a1a5c5dd0c26 0xa8e27f81c90ab2 0xd2e27f834b0ed5)) (q (w 0x79e1d781e70ac1 0xd1416382cb1131 0xd2c0f3876a8807 0x159a0f3c7b7051a) (w 0x19ec453434b81e2 0x15ec09881e688af 0x79a098c00f0bbe 0x6c09883ad107e))) (q (q (w 0x79c151897883cf 0x4c41d6828d0ac2 0x3c2ef8131078e 0x17e2a6805e8263) (w 0x8b20aec54d02ba 0x1e5c0ae813d0386 0x102c465415d8262 0x11ec635833a83cf)) (q (w 0x99427f859907fe 0x1f12146c6ef0d9e 0xa343db82a3880a 0x1b3c00d84ff0b32) (w 0x128c00782650dde 0x5760ae813112f2 0x2ed2146c40b0655 0x4c40ae84e700be)))))) (q (q (q (q (q (w 0xcac1d5843a8657 0x22945af432b82ba 0x139c19588770152 0xbf4116415d82ba) (w 0x5743b5428d851a 0x1d2c02b89d482bb 0x6c28882a50f12 0x1c7202bc3cf081a)) (q (w 0xb3457083fb07fa 0xf3c3c88d1113ca 0xb1c70f42fd8232 0x1f9c68889e5009e) (w 0x195c367832b84ca 0x153419dc8250dde 0x15c17e85bf0a22 0x15e007801b0fa2))) (q (q (w 0x17f41828403068d 0x99441485dd0c92 0x8b408c879705fb 0xcac4bc405780ae) (w 0x16fc00d85110a9a 0x1bbc36788250cae 0x25e2195c00f00ae 0xbf6116811905fa)) (q (w 0x4c40ae80570656 0x19a098c00f0bbe 0x13843a2406790e2 0x1d7c181809b01d6) (w 0x1edc03382650fa2 0x15cc6768d2f0d2a 0x784007801b075e 0x27543a540678262)))) (q (q (q (w 0x92c27386951a5e 0x14441528789176a 0x7841e7800f0036 0x34ba0aec0670262) (w 0x6c125c37b151a 0x19c02f4303801e 0xc0c3db836502ba 0xcec3cb405f80ce)) (q (w 0x16fc288854d00be 0x3c2ef801b001e 0x3c2ef87d11a46 0x52c48e864480bf) (w 0x19e1e7878b02b2 0x20ea0acc21708ad 0x278a0aec8a702ee 0x9940ae8ce101e2))) (q (q (w 0x6c02f815900ce 0x5662b2879280cf 0xb2c18287f3122d 0x19242fe8345058e) (w 0x52c18085dd068e 0x25e43e882651052 0x19c02f813103da 0x28ea033c00f0bbe)) (q (w 0x78443b886108a2 0x17c09881e708ea 0x4c42ef80568263 0x17a02bc067001e) (w 0xbf402b8067051a 0x3c2ef805700be 0x2af202bc00f0bc2 0x12bc1af405f882e))))) (q (q (q (q (w 0x12142e5805f13ee 0xc6c1c540678a12 0x2794688804f07e6 0x1b1c32b87e70aee) (w 0x19c3e88797104a 0x3c2df85110a9a 0x17843b580570036 0x1d8c1af4131801e)) (q (w 0x15ec2e3405f80be 0x121402f806682bb 0x8b409841778a12 0x79c5f6851283cf) (w 0x4c409e80570036 0x5720f3c00f0bc2 0xd7c2a1886502f6 0x142413d84ef075a))) (q (q (w 0x57428483b082bb 0x4c4008817703ce 0x15c152801b001e 0x11ba007c00f0bbe) (w 0x1d643db84630a5e 0x1d2c50f848f1716 0xa94009875d0eaa 0x1224213401b801e)) (q (w 0x15e00d879707ba 0x15a424082c714f5 0xe5c6aa85510392 0x1a64017801907be) (w 0x1d2c027809b1456 0x195c5fe878f0f22 0x1ae42ee8613104a 0x15c3db800f0dda)))) (q (q (q (w 0xe5c0e7894c8263 0x1c1ef80c5032a 0x1a6432c802f01b2 0x1924309809b1456) (w 0x1edc37686b90bba 0x1b4428085b0818b 0x32fc06c8195058e 0x184c04d8699140a)) (q (w 0x1b3c13285dd0c92 0x5763f0875f0dde 0xad40c884450ea9 0x4c4132815d013a) (w 0x177432480570f6e 0x1dac00d85bf001e 0x1f6c6bf81aa8037 0x1f843f3804f018a))) (q (q (w 0x6c00788250cae 0x8b4096875f0f2e 0x1440d286e28037 0x1f6202bc00f054a) (w 0xc6c48b409d83fe 0x297451081910482 0x13c2ee864912a6 0x3161cf88250cae)) (q (w 0x39e06880e70411 0x159c718808f1c71 0x6a098c00f00a2 0x6e3e88d2300ae) (w 0x4dc068808f014d 0x1f5202bc13d0272 0x178444f415d9a32 0x4c20c8c01b02ef))))))))) (q (q (q (q (q (q (q (q (w 0x1254062413181ce 0x140437686b90f52 0x69612386e8818b 0x6c0c884290385) (w 0x362c14d89e68323 0x17742fe88250cae 0x2720d5c265001e 0x6c2f082a5018a)) (q (w 0x1e5c00781910fc2 0xfc4654409d8fce 0x1eac3a880570096 0x4441486af0026) (w 0x99400786ef0d9e 0x4f40e18176818b 0x316c07384ce8323 0x4c24a875f01cf))) (q (q (w 0x2743cb85dd0c92 0x3120e7c01b0bc2 0x644132826d0bc2 0x1e5c37786cf0036) (w 0x73c00882a50f66 0x254a00dc00f013a 0x253c0c68c370686 0x1e5c3f087db04ca)) (q (w 0x177431986490036 0x1c0ca401b801e 0x26c515869901b2 0x36343a1409d8cb2) (w 0x6ac4948a1f063e 0x6a416782a5001a 0x11445d840c58a22 0x171446f88950e56)))) (q (q (q (w 0x14d405440d9954a 0x6560258191827a 0x4f42178caf0925 0x4f446141ab9052) (w 0x8c2a78418839f 0x1a4403780a719ce 0x1b3c4148d5b1036 0x73c51940238dde)) (q (w 0x6ac01180d1099e 0x9942ee8649054a 0x1edc04e875e8047 0x143c152812d01b2) (w 0x3c2ee86490c26 0x1e5c28881a9059a 0x1e5c06285e10036 0x3643b5406f8036))) (q (q (w 0x14440d482cd054a 0x1924098409d8a1e 0x22bc1b282650bba 0x6c04e87b70fce) (w 0x1be3cb806f001e 0x1e5c03785e10189 0x276116806f8036 0x178400d800d0ebd)) (q (w 0x65402b400d813a 0x39c011409d8816 0x192400d8511092a 0x3402b804b0bba) (w 0x2742f0879700de 0x1f82006c06f001a 0x1e5c3af87e7047a 0x72a011c00f001a))))) (q (q (q (q (w 0x171409987b71b7e 0xfcc01f87a902b6 0x143c15287d107da 0x8c40d86890036) (w 0x223406885fd107a 0x195c3f3804f0bea 0x253c18e831b104a 0x9942bb8875005e)) (q (w 0x177431987970fc2 0x125200dc00d001e 0x1f9c428801b0bc2 0x6e00688250cae) (w 0x1d7a011c00f0fc1 0x24ec06882fb099e 0x8c0e9888d129e 0x9942ee86330036))) (q (q (w 0x1e5c107800d0f2e 0x177432485fd0036 0x2954718400d801a 0x1644025801b811e) (w 0xefc21686d88047 0x1be2448aa480af 0x343f68c1f0449 0x4e204ec7970fce)) (q (w 0x4f400781950036 0x1234209808a8037 0x22e1b885b30992 0x1c4c25b81670b0d) (w 0x16c17c81f706b2 0x12246bf87c51ad2 0x142c00685e51c22 0x1d143f385dd0c26)))) (q (q (q (w 0x1e5c08c83dd0552 0x204065405b801e 0xd7c01983bb0e26 0x26841ef83a901ba) (w 0x2b1401782c501a2 0x28ac04d818f0d32 0x1794152805b0f6e 0x1774309850b001a)) (q (w 0xaa43a287e70fb6 0x3c3cb811907ba 0x3419940338126 0x16e019875f0f2e) (w 0x2b843898247069d 0x154a040c15b02c2 0x251c16a84dd084a 0x20401f872f1aea))) (q (q (w 0x70c02d803f8f6e 0x1a2441286570f2e 0xcc3af87e71036 0x35e2019c7e71a42) (w 0x1d143db8ac50116 0xf415483dd00de 0x1e5c00682a50232 0x177430980330bca)) (q (w 0x1ef401f403d8fce 0x1f9c01987970386 0x206c34488250cae 0x1f9c690803d0ebe) (w 0x30dc3ed40338fa2 0x18cc3f3823b0fc2 0x3c01987970bba 0x6406f83a2807b)))))) (q (q (q (q (q (w 0xa9c28288b30aaa 0x1b14336861b0316 0x361c43a81790bda 0xc6c18e82cb0fc2) (w 0x344431986b907da 0x342ee86ed13ca 0xf4288800f0f2e 0x81a019c0330476)) (q (w 0x1cbc3af83e1005e 0xf60378a1d06f6 0xce3e880330fcd 0x1cbc1168d8d0e89) (w 0xcc3e8815702a6 0xfe1c488408067 0x335c42086210661 0x13c39787b70bda))) (q (q (w 0x1f9c6c687ed0bce 0x1a2418d831d15c2 0x206c51086570c92 0x144401988250bba) (w 0x4c24a875f013a 0x16e01985e10f2e 0x16e02d8bdf0fcd 0x16e02d85e10065)) (q (w 0x20638681510e7d 0xca045c1770065 0x1774324808b0046 0x36340f94023801e) (w 0x125404580230127 0x554397408b80b6 0x22c011809d8e26 0xcc2f0805b092a)))) (q (q (q (w 0x14140308d548047 0x6142fa85ed0d56 0x30dc43a86c5000e 0x1f8418d831d1b0e) (w 0x1e5c006823b1692 0x177431988250cae 0x12543f38023001e 0x38c2003c0330bc2)) (q (w 0xc4010400d80a2 0x1a010c5dd0c26 0x24c04e40238bc6 0xce2ef889e8063) (w 0x15c416405b800e 0x36346b986511216 0x362c18e8ae10636 0x1f443ed87ed059e))) (q (q (w 0x209436d8657054a 0x1c2ef805b0f2e 0x1b943f140578046 0x6e00d82cf1252) (w 0x15c2ee8649045a 0x1fb45b483ee80b7 0x25142d340618022 0x184116408b827a)) (q (w 0x1c2ef805700b6 0x242a02bc0070bc6 0xc6c6c68d731b6e 0x362c5c9831d15c2) (w 0xa943e887ed059e 0x195c02b85110afa 0x1e5c44f8007104a 0x6a02dc0070bc6))))) (q (q (q (q (w 0x177402d86490bc6 0x24ca00dc89f000e 0xb440c2890b0362 0xb4c01f8cd680c3) (w 0x206c34485dd0c92 0x17d41aa8be0807f 0x317412f823311e2 0xd542d740a7929e)) (q (w 0x17d435b86d70a72 0x184053831d0636 0x1f445b48d530b92 0x74c16788250db6) (w 0x15f41678797068e 0x1c00980570a22 0x43c00d88290022 0x8c3f6805b001e))) (q (q (w 0x1d4a003c0070bbe 0x2882007c0131b8e 0xb143c580e311ce 0x2ac2b385831b8e) (w 0x3e003800f0f06 0x1af200dc0070f05 0x314451d40238156 0x15e094818103c2)) (q (w 0x16e01787310f89 0x1f1202bc50d00ad 0x1edc1ef8397191a 0x236c3cb805b00ae) (w 0x2a7c0c98d4d0ebe 0x15e00d800f0a1a 0x186170830702e5 0x4e4469858305ce)))) (q (q (q (w 0x15c028801b0156 0x743744057801e 0x762a885310b02 0x206c34889bf19cd) (w 0x1bb435c86ef0d9e 0x140400e40a7880a 0x60c3f087db1806 0x1abc2df87e71c62)) (q (w 0xe5c37686b90dde 0x3c02b879707be 0x31626887d0803b 0x763af801d08a2) (w 0x2b8437488bf0dcd 0x2c443e88d301a2 0x2ac1a540cb80a2 0x1e5c065859c81b3))) (q (q (w 0x6c00e80d900ae 0x177430989aa803b 0x1edc1ef83af13ba 0x6c007801d0baa) (w 0x6c00e871900af 0x184c1c28d688197 0x142c54180cb0bba 0x15e00e801b00ae)) (q (w 0x338420f8c7b057d 0x1e5a065c22904fa 0x6c065893d00b6 0x15c228800f003a) (w 0x70c469806080af 0x14405589dd0b06 0x16c63e859c80b7 0x7402b801b01b2))))))) (q (q (q (q (q (q (w 0xb8453e401d801e 0x64c2c786051852 0x37144e54057833e 0x91c426808f18da) (w 0x16e3c8874b0e02 0x255c59880af0bad 0x26ba030c19f154a 0x89c118884d0ede)) (q (w 0xbc0cf818103c2 0x1843db83a5127a 0xb1417382e100b6 0x15c017845114fa) (w 0x7400d819f0326 0x174c53e405b801e 0x16c030c50f0a4e 0x3c00e801b033e))) (q (q (w 0x14402b801a80b7 0x15e007801d00b6 0x6c0cf80671c61 0x16e0078057003a) (w 0xb1404788190bb9 0x24f413e86c10d62 0x67c02b805b08a2 0x19c006801d0036)) (q (w 0x7402b801b033e 0x176c183400d801e 0x3e43b844308a2 0x65400ec0ab0271) (w 0x1e0c09e800f00af 0x602007c007001a 0x72451d85db10c2 0x11441ef839712c6)))) (q (q (q (w 0x16e43b84431c7a 0x17a402d8a831b75 0x22ec285887708a2 0x1e0c008800f021e) (w 0x29f2007c007001a 0x110c228830705be 0x16e09e805710ee 0x1e0c02d888910ed)) (q (w 0x6547184067800e 0x3c0cf805b00ce 0x36003800d0f06 0x1462007c89f0bc2) (w 0x16e3c8870113b2 0x1cbc3a28d590fd9 0x16c29985dd0cbe 0x340558bb90b22))) (q (q (w 0x178400d800f00a2 0x14400e400f801a 0x3c09e878302ee 0x8a006c00d000e) (w 0x18c3e8400f80a2 0x19e2f1801b0047 0x2be00685df001a 0x227a065c417124d)) (q (w 0x177c057801b001e 0x1b1c0fd400d801a 0x2934007cd11104a 0x1d5400789e4815f) (w 0x3e00987590eba 0x1b1c3e581090f8d 0x342a68dc7104a 0x3746e387ce81bb))))) (q (q (q (q (w 0x21f403c825881bb 0x8fc68840798162 0x2ac3f38bb913ca 0x37e00688250d8e) (w 0x1f0c67380d116b9 0x1edc1ef839701be 0x1a44286864100f2 0x6c00780dd1036)) (q (w 0x217203cc00d0a9a 0xbc02689610156 0x6c00785dd00f2 0x96203cc00d0a9a) (w 0x153400780ab04fa 0x3e03c801b001a 0x3c09e8623113d 0x1f4a007c00d0036))) (q (q (w 0x209436387dd0212 0x1b7c1e1871480f3 0x2ee40b2805b12c2 0x344206ec1390a66) (w 0x322c12c40df9b66 0x1346ef40e78276 0x1e43ef4109805e 0x37405289d880f3)) (q (w 0x1e443ca878b1a22 0x29406f87e681bb 0x1e46e380dd01ce 0x6c44f800d001e) (w 0x29442e40dd8fda 0x134084896100b6 0x177431980dd005e 0x3c00d8079113e)))) (q (q (q (w 0x4f400e4079801a 0x13460a8080803b 0x1d7a040c13d003a 0x6c03c8013003a) (w 0x54460a8734803b 0x7402681090e02 0x1774319813d0102 0x3c00d80790ebe)) (q (w 0x13ca007c00d0026 0xf2c25e80d701fa 0x1a7c303831f0f32 0x4e41286571036) (w 0x862007c067001d 0x766b287110472 0x15aa033c0ab10ad 0x16542e189890782))) (q (q (w 0xbdc35586c30a06 0x18cc3678c750bea 0xc6c18e82db0d8e 0x344441285dd0dde) (w 0x259203cc23b13ca 0x279468886330636 0x21ca040c23b0bba 0xdec41f8203072e)) (q (w 0x148c6e240d783a6 0x2ac07889a512b2 0x227c007800d0c82 0xbcc015808681bb) (w 0x304208817312f6 0x1ec0ce8135151a 0x272c6988dc508ee 0x3c1bd8aa50162)))))) (q (q (q (q (q (w 0x23aa015c0dd113e 0x2d432b861d0d06 0x8e416e835107f2 0x18c46f087130e5e) (w 0x101425c8bc901c6 0x341e787c506a6 0x37444f854d0a22 0x3c4c8802b0f6e)) (q (w 0xae3f687d10036 0x6c015863b001d 0x8e4389402b8bca 0x2d74017804d10ba) (w 0x342ee80ab01e2 0x1f82043c01b113e 0x29c43e240b58056 0x1ae43cb80d70f6e))) (q (q (w 0x2d42ee86ed0c66 0x144400683cf1322 0x2d7205ac087001e 0x38c547801d005e) (w 0x4c2ee87430c66 0x21c05a87950f86 0x6c44f802b001a 0x27ec35640138fa2)) (q (w 0x74c040401d883e 0x6c00e889e8057 0xb14178401d8026 0x30c5e48a190c62) (w 0x227c00d800f001a 0x1f443f6801d0026 0x1e5c03c87e68027 0x1534288800d000e)))) (q (q (q (w 0x7600985e3001e 0x3400e820d0341 0x276200ec013001e 0x166c688802f1a02) (w 0x1e62ee86330f22 0x60c1628d6b13b1 0x1e63c880791a22 0x1e43f3802b0fc1)) (q (w 0x74288800d000e 0x227c00d8013001e 0x3e3f680130bc6 0x366462e82c514c5) (w 0x5343f3872f0476 0x30545708745001a 0x1e0c44f8067027a 0x19c2f18007001e))) (q (q (w 0x227c00780070f06 0x11ec262845a801f 0x23c13588230f6e 0x35fc3e2802f1192) (w 0x206c46d85fb1ad2 0x3c00d83cf1a9a 0x3428686410a9a 0xe9a009c7970ebe)) (q (w 0x136425685610392 0x256406880eb15c2 0x1f9c13e841f0196 0x3c00683af14ee) (w 0x11ec5768204803b 0x59c53a88688057 0x208c01587b71356 0x1c4c0478ae1058a))))) (q (q (q (q (w 0x1ff44e18851005e 0x35a43f387c51912 0x206c41285fb0cae 0x74006800f0ebe) (w 0x4e3cb801b0026 0xadc020812115c5 0x1d2c3c58789010a 0x7600683cf0f22)) (q (w 0xbc1bb83b50d09 0x206c2fd83df134a 0x1eda015c013075e 0x1534007801d0496) (w 0x7601580130a22 0x6c3e8881d0f89 0x1d7c00e802b0026 0x1424242805e803b))) (q (q (w 0x3c0068013003a 0x1784116800f0bc2 0x61c4994013801e 0xc7421b803b1b0e) (w 0x18cc14487971c1a 0x1c2ee89e51a22 0x4c3af800d0476 0x361c040401d8fce)) (q (w 0x3428880070fce 0x8b4009801d0f2e 0x3c2ef800f0bc2 0x7620e8d0c8027) (w 0xb140178a6316b9 0x177411d8d1110ba 0x6c00680ab0fce 0x3600785df0026)))) (q (q (q (w 0x1c3c185e100cd 0x360078013001a 0x294365400f9a42 0x3e00787e68027) (w 0x4c5f386750e49 0x1f3c1f887f90e12 0x3e00787d08057 0x1acc39d8d590e49)) (q (w 0xac38487b70c62 0x209432f86db07e2 0x1c3bc87cf0bba 0xae006879d0f16) (w 0x17e37481fb14b9 0x1d0a033c00d175d 0x1e60638711103e 0x1d143748d590ad9))) (q (q (w 0x195c00788b115c2 0x3c0af80790bfe 0x1642033c89f00ce 0x3c03380798156) (w 0x1be2033c89f0036 0x16c52e8a27048e 0x35f41628d990e5e 0xdfc2c8847700f6)) (q (w 0x227c00d800f0162 0x16e00685dd0cbe 0x17a040c00d16d9 0x168202fc6f10d92) (w 0x12ac37988e90016 0x91c381870706ce 0x1a44344854d00be 0x2e37888371036)))))))) (q (q (q (q (q (q (w 0x27d41d0836d0b3d 0x1f5c28084fb014e 0x1c38187a10f36 0x20dc2ee865f001a) (w 0x28a46ce405f8de2 0x20dc006800b00be 0x16440068c1d0de2 0x1fec6c687268017)) (q (w 0x91c52e86e905ba 0x20400587d90e16 0xe64331400b8b22 0x3654503405f8f36) (w 0x37a402f83670166 0x1edc005808f014a 0x19c40d868900b6 0x227c00d800d001e))) (q (q (w 0x1784007400b8fce 0x3c2f0800a80b7 0x2d9c3dd89ee8017 0x5dc00740678eba) (w 0x28841628a188103 0x3c6be808795c2 0x2e00580810036 0x6c04081650c45)) (q (w 0x35ba005c00f0016 0x2aca005c00b001a 0x35f457088250cae 0x3c44f801b0016) (w 0x3e0b18c208017 0x2e02d800b0fcd 0x4f46e386230055 0x1c0058783113e)))) (q (q (q (w 0x1c03c87828057 0x188a015c02b113e 0x1c0058783027a 0xa2a015c89f0056) (w 0xac018405b9afa 0xa2a015c00b113e 0x15431e40318126 0x2fc2049c13d001a)) (q (w 0x4c33e80a781c6 0x60c1944013827a 0x4f431e802f1736 0x1bc445080070f06) (w 0x18c40098bf10016 0x1c0058783113e 0x1cbc162800e8027 0x1d14570814d1692))) (q (q (w 0x1e431888250cae 0x2c3c1889f0026 0x30545af400f800e 0x2c3c1813d0027) (w 0x1e6007889f000e 0x24c09e819f1735 0x1c3c1889f0056 0x1e2015c00f0016)) (q (w 0x1c3c1889f00b6 0x1f9c015800f0016 0xae4c38cfe801f 0x308202dc2e709bd) (w 0x18c45f8407985ce 0x4f4009813d00f2 0x178400387830027 0x2e005800f0102))))) (q (q (q (q (w 0xcc005400f8bc6 0x1e600684528067 0x3082040c00d180d 0xb1416e872f02c2) (w 0xcc3188ae11442 0x5845f740938036 0x20404987ec8163 0x3441940818fa2)) (q (w 0x2c2f18080801b 0x1c60a87828103 0xca049c13d0066 0x178c049c09308e2) (w 0xca059c0810016 0x1c3c180b3001a 0x281c1b38d94801b 0x2cfa02fc05f1bd2))) (q (q (w 0x2c45e487d11136 0x308c0688b5f1052 0x1e0c09e803317e2 0x3c0068081000e) (w 0x1c8c2558726801b 0x131425a400f8e3e 0x2c2ef800c8103 0x1e43188032801b)) (q (w 0x3404380798036 0x2c2f180330036 0x2b845e0810e8037 0x308c068862317da) (w 0x24c03c8bf11c16 0x1e0c0068033027a 0x2c2f180070036 0x2afa005c2f5000f)))) (q (q (q (w 0x24da006c007075e 0x14343a0401b849e 0x2b64286800c8067 0x1a03cc007075e) (w 0x1bf400340338066 0x1c01980f5010f 0x258c14e87de8067 0x1f44a48397096e)) (q (w 0x28aa049c007172e 0x258c1cb87831056 0x1f41d940b18f6e 0x1f6a059c007062e) (w 0x2c62ee86130162 0x14043ed40b58ebe 0x7244a183971aaa 0x1d7c0e480b1000e))) (q (q (w 0x2c611680330fc2 0x1a060c273000d 0x78c00340c3864a 0x32e0f28006818f) (w 0x1a06bc27f000d 0x3b400340dd81ea 0x38e079800681bf 0x1a073c30f000d)) (q (w 0x39400340eb8616 0x3b6077800681cb 0x1a074c0e9000d 0xc5400340ef8622) (w 0x3ce189800681e3 0x77207ac317000d 0x77c00340fd8016 0x46613c80068213)))))) (q (q (q (q (w 0x1a096c309000d 0xc340034131864e 0x4e646280068267 0x1a0a8c00b1139) (w 0x268c003415391f6 0x56e260800682ab 0x1a0afc4e3000d 0x296c00341639292)) (q (w 0x5ce30f800682cf 0x1a0bbcb63000d 0x233c0034185964e 0x63e53f8006830f) (w 0x2eda0cacc97000d 0x2e3400341a98016 0x70e2a580068357 0x293a0e5cab1000d))) (q (q (w 0x157c00341cf8016 0x776463800683a7 0x1a0efc90f000d 0x30f400341e1968a) (w 0x796623800683c7 0x1a0f3c7ff000d 0x2e5c00341ed94de 0x7ee00589b683e7)) (q (w 0x1a0ffcc4f000d 0x31e400342039062 0x81e2d68006840b 0x1a104c5bb000d) (w 0x31dc003420d9946 0x85e5928006841f 0xc8a112ccb3000d 0x2c00042298016)))) (q (q (q (w 0x8f62f580068003 0x1a11fcd07000d 0x36a400342478c2e 0x97e62980068497) (w 0x1a132c647000d 0x2fe4003426b9b86 0x9ce484800684db 0x1a13cccab000d)) (q (w 0x9d4003427b8c6a 0x9fe685800684eb 0x1a146c667000d 0x310c003429b8cd6) (w 0xade5c380068553 0x1a168c997000d 0x19fc00342d391f2 0xb6e340800685ab))) (w 0x1a16ec571000d 0x2cb400342df98fe 0xbce543800685e3 0x17aca15000d))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,405339361438154758),(1,53174921293816299727917475598088454154),(3,186),(5,59),(6,129207314800754),(7,6937153602761000472082443011293206),(8,1761313),(9,1121519464799789089),(11,70730425570698803507068954),(13,8855446074958693081134),(14,136903627546738),(16,3948044602131592912907),(17,136354878718135),(18,9150404802563201769505),(20,118208171581585),(21,1121528259214704673),(22,111611974221965),(24,87421644570657),(25,1080993118622015534),(27,130872344540039350153633817),(30,75264155635160446927298608),(31,8522940745993075220505),(34,74962256289203565623631904),(36,2877899249878648832006),(37,87420906364974),(39,1441214006856851488),(40,113810124955694),(42,113259362508847),(43,8264965591725288833057),(44,126456119107681),(45,136901479940249),(47,465547488681207165792101196847952131973142),(48,75264266387669292573155374),(49,136354878382177),(51,74959230671843573730304030),(55,1121523315238363289),(60,1058472370967797806),(63,968376734893424754),(64,8486488673287744471087),(65,1396146123604959254),(66,508932598563856398),(67,129202951962670),(68,36574249258400280969076767),(69,8338730049471899385889),(70,118210050646062),(73,3925268753933736433797589526801683964957638688),(78,10201727009),(83,1008893738108518433),(84,123155504037921),(87,5030631847935060661167373980917792),(88,39881505382419649997557779445113053230),(89,1053962723153756314),(90,4665484109745324831797384912912416),(91,12550856818),(92,123709756252274),(93,127008291610783),(94,7018013336695551142553788138905626),(95,11878760480),(96,1482931),(97,12685058205),(98,16107962512),(99,15772000427),(101,15771983918),(105,10551893424771143294983),(107,1466482),(108,986402130129838126),(110,1794203),(111,14698127515),(112,14206428078128464511811598),(113,14698143899),(114,10671595675),(115,12013887643),(116,1286299),(117,12685041819),(118,1302683),(119,12617924778),(120,12617859226),(121,12617924762),(122,11946770586),(123,60150021258161001077572885187320447008),(126,1342130966025822218),(127,102816619053134),(128,247715023680618510),(129,8154429267762761384050),(130,136904231731344),(132,11611234350),(133,195611453197918226425913270294),(135,128657893703713),(137,118761685950623),(138,571994192503022838055887429655),(139,1117001568769474638),(140,1499315),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,136903627563189),(149,8523409192380924551282),(150,12685041835),(151,15167873138),(152,12684992669),(153,12684976283),(156,10738720921),(159,554663030772336848386302378015),(161,27808651527870649867649038),(163,8855473096552094556231),(167,72844680538322124657705006),(168,10537361498),(169,12349530265),(170,15100797081),(172,7464513553994379998260925821222956),(173,15705202735),(174,8855491124144945102947),(175,129758144315438),(177,14765744338),(179,11409768562),(180,8080367521303252688919),(181,132506587021408),(185,1540266),(186,111234457600773039487164461),(187,1080993118353178778),(188,222104838832168),(194,136904365744242),(195,120409141100703),(196,13208413748962376736809),(199,12282282134),(200,123155973799969),(201,136901479964718),(202,103364831731866),(204,100616656707630),(205,127004935774254),(207,127005875298350),(208,1058472921126355058),(209,126455045496879),(210,62126433763345),(212,123155973890144),(213,10671562894),(215,121510599188622),(217,1612345298024603689),(218,69823362131476081516896302),(219,101716906573991),(221,10551947481160811274251),(222,833264898251276334),(223,1053962723153895471),(224,614088081851533394453029871662),(225,1058470171877425198),(226,8597025012095827361942),(229,16376103026),(231,168229104672791),(232,7933032308978226184216),(233,129203757498414),(235,53194765430097064021450774),(236,7342497225312352008643822783381510),(237,9150666051479267631150),(238,95118091730990),(239,12416622746),(240,12617728151),(241,100617327837352),(242,824252201572737178),(243,1540247),(244,127243907144467899847467030),(245,463918595677175822),(246,101167352037490),(249,14698496188),(251,65289926773522866186215450),(252,34760565381062160053256230),(253,91284894117780385517895718),(254,1085481320791023662),(255,12617965738),(256,1085494515131858990),(257,12617883694),(258,124257230577778),(259,101716369686574),(260,134156122996783),(261,130307833036989),(262,1482909),(263,129207314604146),(264,792727002435403815),(267,15168397426),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(271,97318256042030),(272,581897712522198550910600110126),(273,94019452526638),(274,14765744242),(275,96768433111086),(276,274748167525040156),(277,6899838974626769027118),(278,15033679905),(279,123709756686493),(283,1441251944437350432),(286,95117487751214),(287,12684951709),(289,927767363909312534),(290,39881505337833555902650275569460502575),(291,126458267099183),(292,10603995169),(293,14429913271),(294,8892366574258851520558),(295,97318121644078),(296,132503030800430),(297,69823546725036851175825522),(298,596757828733772537927501488174),(300,1035928531555762223),(301,10994750418568285085706),(303,12617965722),(305,9150593966938469662752),(306,129204898447406),(307,409845160357371918),(308,41210611658976957179395730540025077786),(309,10671562897),(310,12349530271),(311,118209849516213),(312,824258247879999602),(313,12617752690),(314,846769099258085422),(315,12148170866),(316,123707675893917),(317,175933269409824),(318,12282388594),(319,98967993155738),(321,8782565639842110285384908540207126),(322,1053963823470993606),(323,8523382169683648700569),(325,85772108693537),(326,128654807089199),(327,101717107900569),(329,508950191756541983),(330,1013428677844263113),(331,9150643533476633919534),(332,842273745968218226),(333,128653196148783),(334,12987052816778924843040),(337,119854485659731),(340,120960977551517),(343,1396146674501828646),(344,1396146674501828630),(345,1396146674501730326),(346,1396146124410372118),(347,14429905062),(360,100616723710066),(361,12349530262),(362,129205233991726),(364,25841274978329),(365,129204562903086),(366,1058470168857100334),(367,128657558978711),(372,75264635128894884081279129),(373,136901614207129),(374,2454456319081853858194311482654742),(375,12766200861180407021594),(376,986388935117963421),(377,136901345632370),(378,120409141018783),(383,436897548071493664),(400,69823103431138356519755798),(406,53330005327897),(410,119303521927200),(411,216198622784774158),(412,299615645461810701747874029590),(414,65893172468450491483480111),(415,96723215973965194959642656),(416,14508844018487257410486286),(422,175925887434784),(423,175925887369248),(427,1085480765128712223),(433,3210111814629971255306),(436,66524144861216),(437,12322888955435275247623),(439,23576710133417695275835402),(440,8523382166934332252206),(442,932284157676216342),(447,1035946125889749142),(448,12322780866295170981919),(450,8634112174271495790607),(454,41210936219631158473945051550911488031),(455,1058472920723677298),(457,1058472920589369458),(458,55616786528941771532173456),(462,12765556771658379026443),(473,1053962723422486682),(476,8523382168583398432918),(477,15167840370),(478,121510330515570),(482,91268995489841),(484,3506223),(486,26297162157928485549760526),(488,16174530593),(490,8302012232489628852247),(491,1085481321059459118),(497,86871888756769),(506,19109822793423367188100046196108943382),(507,571994494771501847447356047391),(512,262474420308425731350280232983),(515,126447528566823),(516,61484056442545548688442609629353795634),(519,118211795902578),(521,120410819158130),(526,14430134386),(527,14698569842),(528,995412629731557490),(529,767579347320991775760293568543),(531,120411020517529),(533,1080987069697146934),(536,71946777681972486200700469567958466566),(537,124259109585010),(540,517973337956999210),(542,70730646958599258543751206),(543,103371201042077303591067703),(545,123155906756641),(547,391221394537554136215129939994),(548,66194370739048437453832234),(549,8855495628299160141870),(550,1540279456911376406),(551,1540278906820018198),(552,113809185431598),(553,15034073232),(554,391843957598060575),(556,968389382297403545),(571,14161477815),(573,136903762043084),(574,7933032308978427805810),(575,8634112177563386011744),(578,1121523315976560841),(579,132503030603822),(581,8264825971336050040848),(584,66194370657973198062354454),(586,16643465271),(587,9150670547381374222488),(589,123155972997153),(590,109412029908202684592807978),(591,1117009268505239666),(592,1558296054712647754),(593,72544220164525770350887084),(594,1558296054712582170),(595,1558295504352788506),(596,8154447287109207810198),(597,103367400792108542871592982),(601,103915459821614),(607,93469830922286),(610,126457998663727),(614,1013422076948824097),(616,16107307105),(617,1117015863494377505),(618,1085494517078237230),(623,12349530278),(626,1008919576832491553),(628,614090802672497257324189319199),(629,17594266599438),(630,1035927981263011886),(634,72543814300093258337083419),(635,9150593986729276547159),(636,127243907139973097386860582),(637,108203325485551235583762470),(644,129208120270962),(646,15436898419),(647,15705333875),(649,8264862008383767953441),(653,891425031574052344718489354278),(667,8523413693780991590447),(669,355810211233259542),(670,1040428282355720238),(675,1085497266058690729),(676,132503232192558),(686,62126165319697),(691,932332544376094766),(695,1085496717511073962),(698,1035946125620879474),(699,16106528815),(700,8523287577596651708530),(708,47834259308566),(710,8375664083211111284851),(711,1040432130646196270),(718,70730646931632093517832238),(721,134154512908402),(722,1080977165501472815),(723,124258908258418),(729,136905641074802),(730,136905640812658),(734,1085494518957285422),(743,1085496717980688557),(749,12282405017),(750,432),(756,824251650273296430),(758,213308745809960),(759,4206132400272307486760),(760,27179171846),(761,27447607302),(764,31435871654542306642878486),(765,3514655),(768,569514684466311547505743290383),(770,96768164479022),(772,3383583),(776,1117015865104793657),(777,3547423),(778,101167352061998),(784,3186983),(787,3186987),(788,1085496717980852429),(790,10551893420373096783894),(791,127007485706326),(793,3547439),(796,517972787932028935),(799,3383607),(801,3449143),(802,129207314800782),(804,3547447),(805,1121523315976249390),(807,130872971697813208642543630),(809,9150548930945954291766),(810,927828394858102817),(813,4169216388078565064718),(814,36574286124867380446691360),(815,3547457),(816,30790016974870),(818,1085496717980950733),(820,222656742391880),(823,21944680454),(824,132503030833198),(825,8597218666330316947502),(827,3481935),(828,3514703),(830,720663361889640494),(835,3449175),(836,3514711),(838,3383643),(839,8043600154838469697559),(840,3514715),(843,571992983282032842037309366318),(844,10551929453568162258970),(848,396364600662482975),(849,16624648679265192862998538),(850,932333094467485742),(851,27506272499040244306853919),(855,3449191),(861,3481963),(864,1040432681274720302),(866,1360149213027319846),(868,3481969),(870,8302021233648617103513),(871,3449203),(873,1058448727440736302),(874,1040455770146414638),(878,2213825479221526577166),(880,113252852031503),(882,87421443252270),(884,4026925088),(885,1292563332980850710),(887,420),(888,424),(889,4243215057748501389391),(898,1040432129639333934),(903,8855148803294063091727),(912,963870386419859479),(928,1080993118353317934),(931,69519064483545852848431127),(934,100616455241842),(939,1116979579208007713),(941,7018293144695921463842028973703194),(944,932353976664580118),(946,11142297321521979711530),(947,164380478373928),(948,8670811982342277775406),(949,16107962574),(950,1013397337668722734),(952,1040434330541932590),(954,69518842685763405895426071),(958,8523238035801391841326),(963,716157013214765102),(983,8486511197880870289497),(984,8634085150470546735193),(986,74962256293718159294316590),(989,9150296712869919252510),(992,842274846687944858),(1012,86441110935733452277014553),(1013,32340868851239554226913319),(1015,12765845015779298992207),(1018,581888338956181413760757661727),(1019,1040424433326628910),(1020,9150621011627119288416),(1024,596757828733772546724601143342),(1025,2941215),(1026,71032915266509249379713071),(1027,56523849355593576647745559),(1028,34760196392146838866886687),(1029,120960977658043),(1030,981870490875019297),(1033,119311441690777),(1034,594280738806936846278479700010),(1035,544983387359035417),(1037,428),(1040,14508844000472858901004302),(1041,129206509478030),(1042,413),(1043,1058466321506164782),(1044,704545),(1046,53332488683552),(1047,247724370334834713),(1049,927842139223859247),(1050,66528238829624),(1051,3481959),(1052,517972787932479526),(1057,8892384613397848989742),(1058,1040432129907769390),(1060,72544035498868365467181078),(1061,846816880043695580120248672326),(1062,2066251526631850164238),(1063,8855148803290573307934),(1064,1441214006924009504),(1065,8670947113974021799960),(1066,3288653839),(1068,13892698183),(1069,12415631392),(1071,103366643671154),(1073,101167352135703),(1077,120960977617055),(1078,68006320514335243818508319),(1079,1040440377856114857),(1080,287),(1083,123155906691105),(1087,1396182408629731366),(1088,20602503174),(1089,463901001343385614),(1090,10551974489564368805902),(1093,12766110732555360362522),(1095,1035948325181448397),(1096,1049465720663236750),(1097,7748434218219788238904),(1099,481935743771099215),(1101,517964540790104090),(1104,3481903),(1107,123155906789409),(1108,8486511180284925698087),(1109,1080990362527006776),(1110,2629943),(1116,463901001410535438),(1118,9150593984536427307062),(1120,1121523314097201198),(1124,17594266632214),(1126,12683968544),(1131,1062978720179241074),(1132,2039904),(1133,3416411),(1134,1058472920119394418),(1135,127008023109774),(1143,819742001720664094),(1145,63779392733266),(1146,1042420474522404676952757035030),(1152,8855473083357954695207),(1154,8486484158686758821927),(1157,66527433523256),(1161,118211594076249),(1164,3947837444795876573190),(1165,13872496542212319518776),(1167,13208332681418425950255),(1169,1117021357562339383),(1170,6973639401789924311054),(1172,136349642858551),(1179,131956429406352),(1182,1080987066475610142),(1183,10469253151),(1184,120410617757855),(1185,120410953302203),(1190,13355960682153647882282),(1192,569518312129322200471960215577),(1194,119857237205085),(1195,1040455773166624934),(1197,7416487435123968778406),(1198,69517699212831160720064556),(1200,131951059410991),(1201,517972787932512298),(1204,123709488029810),(1215,123709890977992),(1218,1008926173902356513),(1223,136355885252797),(1225,311),(1226,100617260679225),(1229,8302021240799134081227),(1231,708172733762614003680923615263),(1235,16375799922),(1236,120410617782426),(1238,124257364795506),(1240,1008885487811043375),(1241,123709622419609),(1242,544997681010171936),(1244,3357685767219580567558),(1246,986391685037965471),(1248,118761685475478),(1249,1441214007192444960),(1253,1040449725517127830),(1255,74962256073004392680521758),(1259,1085494518957400233),(1263,14497276083),(1266,62126433886240),(1269,1013430876934185105),(1272,3357663246469174509575),(1278,23878056036510077672480790),(1279,1058472370632253645),(1280,124259243876466),(1282,11437373169657520209951),(1285,409870999954382877),(1287,1058448727105191982),(1288,747734221765796391423100370950),(1289,9150666051479267893455),(1291,128657490829387),(1293,517963990832963606),(1296,4026990624),(1297,1116992773347049504),(1300,886401642377635721902182555727),(1301,10551929453568162258958),(1306,1117024661197946937),(1307,11806974655894640771104),(1309,96768432914478),(1318,9150666024530091565088),(1320,6936868843000473018281953585455155),(1326,3758489632),(1330,8080642292014457733263),(1331,846779546632380530),(1337,121510733349021),(1340,120960977617053),(1344,134704403030131),(1345,124259512279154),(1346,846779546565034098),(1348,72543592885088743304986653),(1349,195166803951656),(1353,1044962122311327951),(1354,932333094467485841),(1359,1080993118353580239),(1362,127008090284239),(1366,118761685926041),(1370,13893156879),(1371,8265069173412978876431),(1379,1053962174002225353),(1380,8855364983772758269967),(1382,120960977641626),(1385,127008023109787),(1386,1080990919330308294),(1387,113812741644303),(1389,1117016964482875506),(1390,103366643630194),(1391,100616052662426),(1394,118210788810902),(1395,134155116961906),(1396,470998320466051795553780915749505871372314),(1400,1080987068086222902),(1401,136351656902713),(1403,71032915316054894205812850),(1404,7626800098753644282063944331755574),(1406,213308745850927),(1407,1824007878944710662),(1408,123709890822301),(1410,282276625233717865230715060255),(1412,102816485294234),(1415,120407194804366),(1418,124807925784691),(1422,1085487363003785247),(1429,66498447071048940483936400),(1431,1040448076048335047),(1434,8523382168583801094294),(1441,103915862761628),(1443,846779544954421390),(1444,1441214007192518703),(1446,8486322015906839584791),(1447,11807033199947459985440),(1448,1053962723153674399),(1450,1540347076943732758),(1455,123155772473377),(1459,1116979579207491614),(1460,136354475982937),(1461,74962256181103973447884832),(1465,69521499588903459315114023),(1466,12617969311018801094687),(1467,1080987069696950302),(1471,20065632262),(1472,986391134678106271),(1474,1080983771161567322),(1479,355810761995714591),(1480,10604478497),(1482,1441182670305615901),(1484,1040455773099507878),(1489,71032952232058840738758770),(1491,74962256073004386170961950),(1492,1080963976328511545),(1494,34155733423769634547515398),(1497,927825095786635288),(1502,175933739204640),(1508,123159933321309),(1509,8634116675671562698867),(1513,981871589849776161),(1517,132503366205497),(1518,8486322008206566809616),(1519,1116954833686224928),(1521,1040455772025569327),(1524,1117015867252736089),(1528,123155772538913),(1529,9150539939142346096754),(1533,1008921775722152029),(1535,7600878300365559554063),(1536,134705007009907),(1539,13825605729),(1540,108202698242195238399959087),(1542,129205167038621),(1543,118209782366374),(1545,103916131229846),(1551,136354877808745),(1558,1080993118353195178),(1562,644071375254192175),(1567,32989040082969),(1573,123704722202671),(1579,118209849516210),(1582,4026990640),(1584,4543715363933145492492729298616464),(1587,8486430115490425069607),(1588,101167352160422),(1591,9150620988537844391975),(1593,11437373169657520111647),(1597,1121511768352768114),(1601,355810211233259546),(1608,1035914785915191329),(1610,122414291183444772564230166),(1618,767611684168065468537604784168),(1624,68009715026031669142495374),(1628,1040456322385240206),(1634,1085496716705767594),(1635,120409074098346),(1636,123709756661965),(1639,1751930493697449994),(1646,8195009592078595304595239553302568),(1647,222654258995215),(1649,1058472920454783090),(1653,8671010163818981802098),(1655,9150638968851158327395),(1657,108203104088588605979025455),(1658,111829881547431942942285874),(1661,1010267275345448851108805279782),(1662,103916131229862),(1670,136903292002418),(1672,62126165450784),(1674,12765664863547799822362),(1675,1058466322378367130),(1677,93696215596118192817561625),(1681,16107815009),(1682,1008892088773951521),(1685,247724370401951767),(1686,1116992772810154000),(1690,127005942538409),(1691,136354609979506),(1693,8043744286519219970071),(1694,544997681010049041),(1695,136905305473168),(1696,100061396852759),(1697,93694961001327506592374815),(1701,10551893420373029634070),(1702,3408030),(1706,58830449360938),(1707,1117005969499996217),(1712,927767363909312538),(1715,9664602161),(1721,136349643186265),(1723,8486511163792654278743),(1724,9664602209),(1729,4169211884478937686041),(1730,10200817695),(1732,86743637538542289527496718),(1733,1441218405239021600),(1734,10671595673),(1735,1040451924674601102),(1739,86446867058562757462065183),(1741,123159664599129),(1750,842273747042017394),(1752,1121496924475826326),(1753,10201538617),(1757,8634112174271495790734),(1763,16644964449),(1767,945838393240854617),(1771,91268994965550),(1772,1035914782559707169),(1773,102814739865633),(1774,2351151),(1779,8855256894083166822423),(1781,1040449725315334258),(1782,83566574952471),(1786,136354475475033),(1787,136899802136609),(1789,83568722632727),(1790,1035907085977788447),(1791,86871620321313),(1792,8634062633025789968498),(1793,69823436008529866393845783),(1795,8670960626971792859293),(1799,116004315774998),(1801,96723215973965198516518944),(1806,8523382164185217736858),(1809,9150404794864540024864),(1810,343),(1812,299615343193583924726896984095),(1818,6288116497256650051988519800659990),(1822,1035951070201561121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a17bca85000d 0x28dc00341bf837e 0xbee405800685f3 0x1a07fc0ff000d) (w 0x1f04003414f829e 0xc065a3800685fb 0x1a14cc299000d 0x26f400343038b9e)) (q (w 0xc1e2bc8006860b 0x1a184ca01000d 0x1b4c003430b95ce 0x7160e28006861b) (w 0x1a187c58d000d 0x1d040034311998e 0xc563b480068627 0x1a18bc9ad000d))) (q (q (w 0x34dc003431b8ee2 0xc7e3be8006863b 0x1a191cb09000d 0x376c00343259702) (w 0x96e005825a864f 0x1a126c24d000d 0x1fc003432995ba 0x236046800680ff)) (q (w 0x1a0e0c1c1000d 0x381c00341b5836a 0xcc621180068657 0x1a199c44b000d) (w 0x8ac003433b904e 0xd0e6d680068457 0x1a1a2c943000d 0x2c2184347941e)))) (q (q (q (w 0xd460058b048697 0x1a1a9c99f000d 0x8840034355981a 0x2de05b80068443) (w 0x1a0ecc00b03b1 0x217c003436594ce 0xe263fa800686db 0x1002003c807000d)) (q (w 0x2c2f7438b8016 0x2e00582828733 0x602058c0b10ed5 0x69437f4283897e) (w 0x694024439f8efe 0x69639084ea8093 0x13ac068808f14c9 0x184c276802f024a))) (q (q (w 0x77414143a18bba 0x34401781dd8646 0x1edc3c186991456 0x2c42ee86130742) (w 0x1bec22884ec8743 0xe843ac875307f6 0x2c6116876b0162 0xcc1d0c50b042d)) (q (w 0xbc10840b18162 0x184c04d8a2b056a 0x37c3a242118c92 0xb1403b82ba8747) (w 0xc641cb8a21096a 0x10f40798d550306 0x3743e487f908fe 0xf3c07f8dc70232))))) (q (q (q (q (w 0x11221d2c1c90fce 0x1eb4607825d01ce 0x11fc21e8a290306 0x20dc3e487c70392) (w 0x1e743fc8a830de2 0x142c1d28dc70f9e 0xce05887e70066 0xc421d2c0dd01e9)) (q (w 0x122a019c0b10066 0xb441683fb00ca 0x88c25a8bfb0f6e 0x11dc3e8816f043e) (w 0x8342ed812918d2 0x42406e818105c2 0x2c401981930fce 0xb60588119074a))) (q (q (w 0x1794019c2e702a5 0xb6058802d0886 0x1e0c032cd8b0fd9 0xc6441286570163) (w 0x1a643af412981e6 0x87e06e812882df 0x1a6c23580930fb1 0x58c25b8825105a)) (q (w 0x75a049c7b700fa 0x24c3bc87530136 0x26a42a484a90f6e 0x1f406081f302c6) (w 0x9740e4802d00ea 0x32c10f812d01ce 0x75e4b187de8127 0xe9e3e4847f0891)))) (q (q (q (w 0x35a1d5ccef0fb1 0x1a2049c21f0126 0x6e4197810d020e 0x15240c08163044e) (w 0xb54191805300fa 0xe9406e8069868e 0x1e4049802d049a 0x58e32f834e821b)) (q (w 0x6044d486731085 0xc8c07a807d0a92 0xc6405f41b9849a 0xb406e81b8817f) (w 0xb6a049c10d0126 0x1e445380df00d2 0x1a6016824d0196 0x383a086c4871001))) (q (q (w 0x43427283b306ce 0x38f406f875f0136 0x1e0c03488a710ee 0xb412680931052) (w 0x1a42ef802c80d3 0x184c0b7878280d3 0xbf412540938bba 0x264440416f856e)) (q (w 0x13ac51081cf0042 0x11fc1d387090f5a 0x1fb402c87530f92 0x3fc0fe8605005e) (w 0x1f42010c5df079e 0xb4c5f4808f0922 0x8417e87b702a6 0x5bc12f83190392)))))) (q (q (q (q (q (w 0x177c19d83110212 0x17a2010c069005a 0x229c43b823f08a2 0x86034825f0042) (w 0x8c424388770dd1 0x1a412f83190042 0x216c23b4021805a 0xcec1d9825f0632)) (q (w 0x5be46680f2805b 0x1a4010822d0059 0x1a618c80ee8043 0x36ea010c0dd0041) (w 0x73e008887708a2 0x20e20fec25d01e5 0x3ba003c00706c2 0x26c1cf421f81ae))) (q (q (w 0xe1451542b789d6 0x1a169c5dd0c26 0x1cbc244845f13be 0x13ac442808f0fc2) (w 0x143418985dd0c26 0x1f8431c8bac800f 0x143418983cf000e 0x1f6c3c187c501b6)) (q (w 0x15fc21c40078fce 0x14041b081c90a2a 0x1f9c3f083e109da 0x1c09287db005e) (w 0x1bc441b85dd0c26 0x1e0a003c50d0626 0x1c169c7b705a6 0x843af850d0626)))) (q (q (q (w 0xbc27640078bca 0x32c2ee8613024a 0x32c0b380d10ebe 0xc24169433b800e) (w 0x1c19d875f0a16 0xd1a003cd230042 0x48c09380d1005e 0x1f4412480068247)) (q (w 0x11741ec8346800f 0x128425283ff01a2 0x1f422c4249872e 0x3a41a382db07b2) (w 0x1cbc40982491792 0x1a34091808f0122 0xe2432b87b70c12 0x32c66282cf05f2))) (q (q (w 0x14342b187c50f06 0x1a3a124c0cb0fda 0x1824091808f08fa 0xbe41c486570f6e) (w 0x32c6628777059e 0x23c04881d08677 0xbe432b86090246 0x1eda091c7ed059e)) (q (w 0x344662812304d2 0x1fb4124833b02ce 0x1e0c01080070196 0x48e00385df0ebe) (w 0x1c09183d710ed 0x14340e141238196 0xb3c32f82f883a3 0x177c3c187ed0bba))))) (q (q (q (q (w 0x3a40434249800e 0x48c0e88249114e 0x2bfc09241238042 0x21fc312809710aa) (w 0x184c1678ca50562 0xa4411442498c92 0x1f40d38dcf106a 0x3a410680f30302)) (q (w 0xda40fa82cf01f2 0x197c6c5831903ce 0x3dc21c40f98bba 0x25543f087db0a02) (w 0x7d407c86f10d76 0x15f40e483691b16 0x3de12685dd0cbe 0x197c07b82cf04f5))) (q (q (w 0x48c00387ed0bba 0x1eda07bc7830042 0x9cc4aa8309053a 0x177432f8d8b0632) (w 0x142c3f688250d36 0x1e0c07b80210246 0x3e61ba883881ef 0x1f4400385df01ed)) (q (w 0x934086887701ef 0x762086c123000e 0x1aec3ed87e10a02 0x177430981bb0de2) (w 0x177c05e87ce83eb 0x7ac34884f1023a 0xd9c1cd881b0d42 0x38f44c284e50ebe)))) (q (q (q (w 0x3dc4148783021e 0x840038123021a 0x202205ec023000f 0x177c18940f788d6) (w 0x48e28687e1021b 0xafc0c1808f01f1 0x6040f182e109be 0x35e40c98451047a)) (q (w 0x3e63ed81230fce 0x1d7a091c4510479 0x4340e785df01f2 0x8400380bd0a1a) (w 0x60417084de81f3 0x73e0c981090446 0x348c07cc0f90fa1 0x14041b581d883c7))) (q (q (w 0x177c0f141d98736 0xe6c35341e3817a 0x13943af8367080a 0x20a40878e3d130a) (w 0x1aec0dd81d8849b 0x206c37885fb0cf2 0x1f1c3dc87c90f3a 0x3e412681e30ea6)) (q (w 0x2f4010850d021a 0xc52003c007016e 0x1d44358135020e 0xb7416d82d500fa) (w 0x75c3ec402181c6 0xa740f4869c817b 0x6e40e480bd08d6 0xe5c25884b70bca))))))) (q (q (q (q (q (q (w 0xf7c04780770f06 0x38c3db80510ace 0x1c286808d0042 0x1dc3c38c0681f3) (w 0x8407180f90766 0x258a07cc0070a1a 0x7cc0c383970392 0x1f1c3e482630632)) (q (w 0x1c286802101f2 0x4f43528b5081f3 0x1434071802101f2 0x1441864021800e) (w 0x12f444d40f983a2 0x8407c859c820f 0x10fa086c007011a 0x1f8444b8bc91b1a))) (q (q (w 0x1ea43e284050f06 0x3e437786870f6e 0x10145284187811a 0x1f243ce836719ea) (w 0x61c3bc87c70f72 0x43437786870d9e 0x23401080f90f6e 0xc640324021800e)) (q (w 0x209432b80210652 0x86003878301da 0x144a032c3270351 0x126c01040f9827a) (w 0x3640164021800e 0xb6010800701c6 0x23c0528be91435 0x1ee43d681a90ace)))) (q (q (q (w 0x2341e780ff00c6 0x14542e088f281b3 0x140441b84050de6 0x142c3e486f1062e) (w 0x1eb43e383670f72 0x4340d48264821b 0x36403187cf0f3a 0x84003808d005a)) (q (w 0xb409e8056805b 0x1eba010c0070042 0x124435d87b1129a 0x2c3c2d387b70de2) (w 0x23427680750392 0xe5c04780790a16 0x159c03b805107be 0x30b2016c00701c6))) (q (q (w 0x21c28682dd0bbe 0x1c07180210196 0x366082802080af 0x1c07182df0f0e) (w 0xeca016c02d00ae 0xb43e84057883e 0x1441a38dba805b 0x7440434105811a)) (q (w 0x41406c410d820a 0x1c09d804b005a 0x61e236895081b3 0x364047809f001d) (w 0x4140c3881b0d12 0x1c04687b7005a 0x4ec0258452801f 0x434285800f0776))))) (q (q (q (q (w 0x3b4003802d020a 0x1c07c87d1000e 0x9b2007c00701da 0x97a016ca21058a) (w 0x3c003802d0632 0x3c009800701da 0x25fa003c0070042 0xd1417d899b052a)) (q (w 0x2d43f0400f800e 0x3e03c81c9001e 0x1f9c18c84511c45 0x3c0dc817309da) (w 0x106c1d9400f80f2 0xc6405840138196 0x209403e865701e6 0x8600780cb0766))) (q (q (w 0xb74197807d045d 0x2cc191817301ea 0x3c28680070042 0x130c20984b0801f) (w 0xb615b89ce8043 0x3e00780870741 0x1e628685e30625 0x17ec09382670d1d)) (q (w 0xbc13340b19036 0x118c29784088167 0xda416788ab0492 0x69c3f087ed0f06) (w 0x97406080750302 0x1d7c3e282d30252 0x20dc2ee81090fce 0x1e437786cf0de2)))) (q (q (q (w 0x1c2f1800f000e 0x1f8424e87da816b 0x1aec0e487a90f8a 0x3c05a80790de2) (w 0xc6407840b5800e 0x195c3f6823701b3 0x2d605a80f9904a 0xb601784510059)) (q (w 0xc6418487b71b76 0x32c28580b50652 0x34c6ab400f801e 0x26c3248c730696) (w 0xbc0c1860481a7 0x1edc3c18a2b01a6 0x206c2fd800f0612 0x2d4065850b0bba))) (q (q (w 0x8c44668328801f 0x178c05a875f001e 0x3e05a8167000e 0x37b43db84831381) (w 0x1c4648699011e 0x1e0c40d85fb01a2 0x1a007c00f0ebe 0x26c37540b580f2)) (q (w 0x21e05a8086820b 0x3c05ac0e91721 0x1dc117410d810e 0x444478b91099a) (w 0xa9c2ae8712830f 0x1f9c6fe8cf509f6 0x113c1b083e108a2 0x101434488370d9e)))))) (q (q (q (q (q (w 0x1bc437787ed0136 0x1f843af87c51036 0x61c2f187831052 0x61e003800f021a) (w 0x69e086850b0639 0x28a43ed4187830e 0x1f843d487e70fda 0x3c41480070bc6)) (q (w 0x4340c386f1106e 0x12ac3ed400f834e 0x3c2086c7c50f52 0x178400741878392) (w 0x34f437b400f800e 0x2be46f380950e5a 0x209436d87b71bce 0x6a657c877e834f))) (q (q (w 0x97407983190699 0x2bcc0d381a90562 0x197c32486db02aa 0x1db404685dd104a) (w 0x1c2f1800f000e 0x69c076800e834f 0x3c0aa8006834f 0xb7c02f808a8353)) (q (w 0x142c40d86890352 0x23c3f6807505b6 0x2343db86a5026a 0x3b40d3813d001e) (w 0x3e00385e1001e 0x1c1e7807901fd 0x374043405f801e 0x70c28680b680f3)))) (q (q (q (w 0x17e02f800f00f2 0x66403b885b0575 0xc64003823f045e 0x1e6007811904be) (w 0x2f2043c5db001d 0x11dc25a83971b66 0x9fc0ef8a21010e 0x3d40e4825f0632)) (q (w 0x3c1e780ff0232 0x63a03cc05f00f2 0x8fc117819900ee 0x178403c875f127e) (w 0x1e6007800704be 0x288416286150301 0x97c18c80c30262 0x2cc6dd4087801e))) (q (q (w 0x9fc13787c50ebe 0x1d1451082c50232 0x1e402f825f0632 0x37fa043c087001e) (w 0x66422882bd05c6 0x4409681811b76 0x2ce08c80f48117 0x97c06181310116)) (q (w 0x1e4043875f127e 0xb0a03cc00f00be 0x46416f847705fa 0x17c1d98109001e) (w 0x21e00780b300f2 0x17c2045c9951441 0x1d140bc82670086 0x9040c0823f0502))))) (q (q (q (q (w 0x28843748199035a 0x4243f381bb0116 0x1f143d4881b0bf6 0x285c25340438632) (w 0x20a408684050236 0x1ea440d86910d12 0xc5c021808b8f8a 0x1d7c00780f30a16)) (q (w 0x46402f8079010e 0x178c00780b3001e 0x144644043800e 0x1640d85fb024a) (w 0x22aa03cc0dd0085 0xb1415c807b1226 0x39c0078c0f18ae 0xf8c09240878086))) (q (q (w 0x36ec017845101d2 0x2f602180d100be 0x1ea4045800503e9 0x1f143f68087017a) (w 0x1d7c40d85fb00f2 0x4bc02f804301a2 0x178c021805f0a16 0x218c464405f800e)) (q (w 0x197c1a682c50ebe 0x10c06880690bba 0x10a02fc00f00be 0x1d7c0a0874501d2) (w 0x1784007811900be 0x88c0c74007800e 0x1c00780ab0276 0x3b4007811901ea)))) (q (q (q (w 0x2ef43024007800e 0x10e1168128801f 0x22f4202809b0b11 0x1a243db884b09ee) (w 0x2caa02fc8591036 0x8bc20a807106e2 0x33245c88007098e 0x21b43af4069827a)) (q (w 0x14ac228836117a6 0x8340c0819b0f6a 0x2e442878109000e 0x10c09482db00d2) (w 0x143c0038a130f6e 0x197c007404385b6 0x2fca007c5dd005a 0x1a6552841d08f2))) (q (q (w 0xc640168cb9001d 0x3cc03487b7063a 0x93c0128c5c801f 0x3172016c605078a) (w 0xb422880251ace 0x3c5c8822b0336 0x3cc18c85e50fce 0x375a007c0070086)) (q (w 0x2e62016c6e9005e 0x1fb41678c730306 0x192428780070ebe 0x20a400882db0bba) (w 0x10e00781290f06 0x1a63bf8d8b0fc9 0x15c3f08a171aa9 0x2b6c27f82db0392)))))))) (q (q (q (q (q (q (q (w 0x1ea40798b910186 0x3d400780430252 0x1edc24189de801f 0xb3c3308a051bda) (w 0x17943f6875f0f06 0x3c12e85dd0c92 0x10e127853c801f 0xdec4ab822307c1)) (q (w 0x1e6448860480e3 0x21e3e280f70fa1 0x3040c0408b8ebe 0x1c007850f0b7a) (w 0x2f606581290212 0x229c2de820d0301 0x42428780bd0bc6 0x2f600780070196))) (q (q (w 0x3de3db80f70ef1 0x3c1e880bd01f1 0x436105858a817b 0x13fc58e839b1aa9) (w 0x95456d835700ae 0x43c43b80c30ebe 0x3cc094813d1722 0x178c0e480cb01ae)) (q (w 0x2f40b3800f017a 0x2f604987b6801f 0x32c28780071426 0x3a087c00f01a2) (w 0xf54464412981ba 0x1e0c544875f0fa2 0x1ec3a2845b08c6 0x3c068807301d2)))) (q (q (q (w 0x1d6a096c129021e 0x4a409687b715d2 0x43c40d85fb0d22 0x2d4065800f01a2) (w 0x41c3bc410f801e 0x232404d81150e66 0x345427b41078f6e 0x182c30688f511b6)) (q (w 0x1dda08ac6990136 0x2f2408a878101ee 0x3a42f1875f0f6e 0x3c068800700e2) (w 0x4a408780cb0a1e 0x116c19a801680e3 0x1cc074807b1792 0x32c00780d10bc6))) (q (q (w 0x1c60388129021e 0x1edc2f1808b0fd9 0x1c6087812900e2 0x178c045c0e9114d) (w 0x1c6007810f00e2 0x34407bcad30179 0x1e0a087c007001e 0x1cbc3af85dd006e)) (q (w 0x118429185e50906 0x4bc039807b08b6 0x2f40388007001e 0x9ca01bc00f01a2) (w 0x456038800f0266 0x1e0c00b82cf0cb9 0x16a423187ed1792 0x1cc03d81cb08b6))))) (q (q (q (q (w 0x3c09980d1022a 0xdc2f1810f0196 0x34405e812900e2 0x9cc5c84017801e) (w 0x3c0998071002e 0x2c540398ae4802f 0x1d1424a8b94806f 0x28ec11880e90f06)) (q (w 0x3c0688125005e 0x197c40d85fb002e 0x3a00bc75f0bba 0xc7a007c017016a) (w 0x76c28780cb0232 0x127a00bc007001e 0x604183837d06b6 0x7b43a682f703be))) (q (q (w 0x303c08480ff079e 0xc7c382819f04fa 0x3c00b807184fa 0x33f40f34017800e) (w 0x275c2938181038a 0x67c06581090a1e 0x2d6003800f002e 0x53c33882070d81)) (q (w 0x5c0cf80b5044e 0x3c0388007001e 0x88c03c400f800e 0x143c00385250a56) (w 0x6bc56640178196 0x14841d485d906be 0x1c6003860507be 0x17440678e0309d5)))) (q (q (q (w 0x149c00a8171109e 0x1c4017822308a2 0xc640ef820d0bc2 0x30407982a1053e) (w 0x1214084864b0302 0x212a038c007001e 0x2d63db84631c4a 0x5c442780cf0161)) (q (w 0x1e40178451002a 0xdec03880b50bb2 0x1784242801706c2 0xc64106874503be) (w 0x30407982a1053e 0x32c287864b0302 0x560848007001e 0x12200bca2b0855))) (q (q (w 0x2324004801907a6 0x17ec00b8d410b12 0xffc3db8b771036 0x17841d987e70026) (w 0x60406080f30632 0x1c007850f0c96 0x2606580150212 0x2e1423180d503ed)) (q (w 0x4e3af87d11512 0x41c00bc0d51709 0x2f243af87d10026 0x8343a280150012) (w 0x192c0c080c10bc2 0x1c00780cb0a1e 0x3040b740098212 0x8c4084864b0302)))))) (q (q (q (q (q (w 0x32c287800f0012 0x8344534009800e 0x143c32581810bc2 0x3c08480070196) (w 0x5606e80098012 0x4a00cc1070ebd 0x1d145e4801915a6 0x39c068801501d2)) (q (w 0x3c00380090bc2 0x3c00485e10116 0x114415b884e8013 0x216c2ec4013805e) (w 0x1a5c26c851f086a 0xc4c0218181047e 0x1edc00983b300a6 0x12c44d48b351802))) (q (q (w 0x178403a807d0632 0xc8c07a80f103ba 0x4e0048007001e 0x60400ac13101e1) (w 0x1a2a00cc37b1182 0x1764231884b02c6 0x57c2bd835d1502 0x14f41b083d90462)) (q (w 0x8fc10388c10a8a 0xd1c16a83550632 0x17741088af08093 0x1c611f80f080a7) (w 0x12403cc50f0daa 0x1c00780190f6e 0xd4a00cc0130012 0x3540a14049820a)))) (q (q (q (w 0x1260248777080a 0x89c3db8183127a 0x11445a18bc91396 0x97403e8075005e) (w 0xd1c16a85e10e8a 0x24003800f05b6 0x2b52045c0190026 0x143c0038aa506f6)) (q (w 0x9745a180528163 0x48c07a80f1127a 0x1b540c080b10f6e 0x178400480070a1e) (w 0xc8c00780190116 0x8840c040198012 0x24003807906aa 0x2dda029c0190026))) (q (q (w 0x2c5423087b70092 0x2d0c5e482270306 0x1d42f08745005e 0xd1c16a825d00fa) (w 0x24007831305b6 0x12602980190026 0x12cc01784f50249 0x206c2fd87a90302)) (q (w 0x14c078807996ee 0x24003850f0daa 0x4e00980190092 0xc8c00985e1001d) (w 0x3dc00340138012 0x74a00cc01301a2 0x17ec092802f006e 0x34ea01bc0d11036))))) (q (q (q (q (w 0x232401b88db1116 0xc4c0688b771a9a 0xbba01bc5e11792 0x178440d86911792) (w 0x374074803701a2 0x4e00780130032 0x21dc1aa80430301 0xb6c03a85e11a4a)) (q (w 0x48c22882828033 0x1b540388df6806f 0x2400980190a1e 0x37da00cc007001e) (w 0x4c00c804381d2 0x10c0048323001e 0x1812004c00f0026 0xada009c451049e))) (q (q (w 0x1edc3af8319005a 0x23040cd837b0026 0x44200cc007001e 0x9c0e3860500ba) (w 0xd7c0358937049e 0x31ec2e685b308b6 0x40c20e83790b46 0x15140cd88c10bc2)) (q (w 0x10aa013c007001e 0x31ec01783ff079a 0x17843db81c70c0a 0x178408481810036) (w 0x9c1be83910ebe 0xcbc00c8057076e 0x24199832901ae 0x23041b085450336)))) (q (q (q (w 0x1c00781090302 0x232200cc00902ce 0x173449e80c90e42 0x1b40e5817118f6) (w 0x4c139807300f6 0x4cc06885e106f6 0x230400480e70336 0x256a009c007001e)) (q (w 0x116c1be8937049e 0x1ec0e58c7b0b9a 0x39c09985e100e6 0x1c0cd800f1182) (w 0x4240c080090026 0x3a419740138032 0x9ca00dc0d701de 0x31840d240278262))) (q (q (w 0x1ec0368c7b127a 0x178407584b3005e 0x1cc004802702f6 0x80c003800f15a6) (w 0x6400480370036 0xcbc10f401b8026 0x37403c8172804f 0x1784074802702f6)) (q (w 0x6c0098019001e 0x3c2f0822d0012 0x12840b186928027 0xe5c30282310f8a) (w 0x11441f083df0a46 0x2f2413a831907fe 0x8ac2f08d0d083e 0x24009818502fa))))))) (q (q (q (q (q (q (w 0x4fa00cc007001e 0x5c41ca893d09a2 0x1f4400b80928037 0x1edc00d875f0032) (w 0x178400e841f00ee 0xa7c18c81df1a1a 0x5f4115874504ea 0xbcc004800f0026)) (q (w 0x5e004800f0026 0x2e4422180c305d1 0x4c13b85b5002e 0x177c00780090bc2) (w 0x7945a14009801e 0x89c03082db05aa 0x6f40e782d10326 0x3c0cf84df05c2))) (q (q (w 0xc6a007c009000e 0x1c004800f00e6 0x3e18c8a228013 0x4240e083291b1a) (w 0x272009c009000e 0xcbc00480131b1a 0x7040c087f70652 0x4e00480070212)) (q (w 0x5e02884b301e1 0xc200cc01301f1 0x5400c813d0cfa 0x1c009808d036a) (w 0x4e00981670012 0x1a200ac0770acd 0x269c09a40199c26 0x209432b8019027a)))) (q (q (q (w 0x179418c82a10eda 0x5f40bf81c104ea 0x4e00480070026 0x4a00cc0ed0011) (w 0x8f2009c00901da 0x34fc009401b8096 0x6c0848019002e 0x1c004808d036a)) (q (w 0x181405f81e0802f 0x66c00480510ace 0x36340548937000e 0x6043fb8329065e) (w 0x1c00b80130bc2 0x4ea00ec1090012 0x9e004804b134e 0x9e0138d670fcd))) (q (q (w 0xb609e867d16bd 0x8ac18c80270dd2 0x740be85b504ea 0x2400b80130bc2) (w 0x24076801702ce 0x6d408480f88027 0x4c41454017811a 0x5c09e813901e2)) (q (w 0x42400c801b0bbe 0x240468007036a 0x4341b640178026 0x1354028837d06b2) (w 0x604100854104a2 0x177c14b808d0212 0x4c0048007002e 0x6c07681668037))))) (q (q (q (q (w 0x301a00dc0170012 0x288457986110dca 0xa842d180150632 0x5f413a85e304ee) (w 0x2400b85df0036 0x9d4061802d0026 0x4c00480170bc6 0x24076801b02fa)) (q (w 0x9940288bca8027 0x6d408480190b1e 0x4c0cf8009011a 0x240098845000e) (w 0x14340bb4007800e 0x1f8460f8cf28013 0x1982009c7830fb6 0x1bbc32182af0e8e))) (q (q (w 0xb3c057877a802b 0x22843628d1118de 0x28d463940178de2 0x180200cc7591202) (w 0x8ec36282190eca 0x6c40a87a28037 0x2a7c37888a10f06 0x13a200dc0070a1a)) (q (w 0x5e5d38045002e 0x1d545a6811d05d9 0x8643b28c6f120a 0x1bc4450823b0d8a) (w 0x7600387831052 0x5c41487830032 0x153400d86ef0c86 0x1f9a00bc1c9000e)))) (q (q (q (w 0x1c37888370026 0xe2c0924017802e 0x364526401b89d6 0x4a013c017000e) (w 0x20a43c180190012 0x1bbc41b8643004e 0x2600380170de2 0x4e0f8876703f5)) (q (w 0x228411d87650fb5 0x279418c81870de2 0x189c07e40178f06 0x98416382ae804f) (w 0x1c00b87e6805b 0xc60e480f4802f 0xde00385e11151 0xad4362825d0061))) (q (q (w 0x20a404d814b006e 0x190c37888a10f06 0xac3af80070dde 0x2462004c009002e) (w 0x22e400d8097046a 0xb440d85fb09d6 0x2bf200bc6ef0c86 0xb4159803b199e)) (q (w 0x1fb416783690036 0x1bbc321881b0bf6 0x17ec00d4031831a 0x333c159401b9036) (w 0x355c016836915fa 0xec02386ef0c86 0x15340188006806f 0x7f443f40438fb6)))))) (q (q (q (q (q (w 0x288437783190c86 0x1d543ae88ef031a 0x10e3c180070086 0x12613082c9055d) (w 0x7540e686a307e9 0x140441c818903f2 0x12437888370fc2 0x1263778643031a)) (q (w 0x6c40ea85f319f5 0x13ac45c8883012e 0x1bc441b818d0a2e 0xbc02381168097) (w 0x1f7c48f804b06c2 0x20dc2be80490756 0x1c3ed80498de2 0x2402187830ebe))) (q (q (w 0x22e2021c0090bbe 0x191402f404b8692 0xbc02383570bc6 0x190c15980110096) (w 0x634414809b0dde 0x10c2ef8783000e 0x37640b540518012 0x10c004805100a7)) (q (w 0xb3c0d9851a80a3 0x177c2be89230a02 0xacc0258cdf0d6a 0x20a43c1809b031a) (w 0x1bbc32186f1106e 0x240288053000e 0x17b2004c75f0086 0x4c3624027804e)))) (q (q (q (w 0x8ec4f288510596 0x10e1c3836e8027 0x14c4149836f07e9 0x20dc679838703aa) (w 0x12e0c688390de2 0x7c4025803b004d 0x214416586c5002e 0x2284412865713ca)) (q (w 0x86200bc18d0de2 0x3f2013c6f11142 0x350a025c01f16fe 0x177c01840518c86) (w 0x1d7c3ed80070a9a 0x208c23d40578f06 0x1534018807b08b6 0x49401788c9011e))) (q (q (w 0xf242fd86990f6e 0x2842018c00701a2 0xb44e1823b009e 0x1f6c0c680311592) (w 0x240688005024a 0x209432b83c90bf6 0x1bbc32186f11142 0x1e0c3af800700ae)) (q (w 0x247c0218516800b 0x634378883702ba 0x1f6c2ef80488063 0x5a021c007000a) (w 0x6340218031005a 0x2324092803b0fb6 0x17ec00480d11906 0x1437786431036))))) (q (q (q (q (w 0x163c1875f000e 0x5e35a817502f1 0x177430986990c5d 0xdc1098368805b) (w 0xaca018c0470f4e 0x14dc00340378426 0x126695821a8087 0xb1c3638cdf002d)) (q (w 0x34444f288250596 0x1edc04d84ea809f 0x13e4da804e80af 0x13ac31985770091) (w 0x2e3a02ec0070bba 0x1743af405f8aee 0x8740f7804a80bb 0xab42cc404b8436))) (q (q (w 0x13fc0e483ff043a 0x18cc332856f1352 0x18637786cf0bba 0x1c03083b90e5d) (w 0x98466e4061811e 0x282c57f8d8b0452 0x1843d487c50fda 0x1240688233046a)) (q (w 0x197c31986cf024a 0x1bbc04880970bf6 0x1c275881b0bba 0x177c02b854d0a22) (w 0x1263af805d000a 0x1d7c02486e1000d 0x1c04287e68093 0x26a202ec0070dc2)))) (q (q (q (w 0x1cbc04783b90836 0x19bc1b940618122 0x1f141c081bb0706 0x14440308069942e) (w 0x25c0038a2b0cf2 0x17ec09280d109d6 0x246410e40619036 0x28ac03087b680d7)) (q (w 0xc43d4881b0bf6 0x1c002805d0bbe 0x12a018c75f0092 0x13fc1ff8599055a) (w 0x4943db80431396 0x1b3c047809b012e 0x1bbc27585fb0c66 0x1534003881b0bba))) (q (q (w 0x143c02180568093 0x237c01840438092 0x1a024c02f000a 0x144402187e7009e) (w 0x2a92021c0050062 0x26c3db837b10a6 0x1401884eb0122 0x1edc151844e8097)) (q (w 0x2ad4322804906c2 0x206c01686890242 0x12c01780050062 0x26c5b48320805b) (w 0x177c29b80498f6e 0x10c2f180070a1e 0x1d7c0028031005a 0xb9469a40058f06))))))))) (q (q (q (q (q (q (q (q (w 0x1774327853a805b 0x8ec3d48031808e 0x10e00287e7000e 0x77c0ce80c70301) (w 0x12e15f82c301ea 0x3444162815316cd 0x10c3ac8b770bc2 0x1aa021c007000a)) (q (w 0x8d457e8621032e 0x15e2ef8042809f 0x16ac23982ff0b2d 0xf941f48cdd0cd2) (w 0x1bbc36787d10fda 0x8cc11a804b04ba 0x320c018808f01a2 0x1c2a685110a76))) (q (q (w 0x1f144f8806880bb 0x14440df8047142e 0x14ec40d86790bf6 0x18602e8441000e) (w 0x38a404c82d7009d 0x1fb43f087b71b36 0x11c2ee86330fa2 0x17429d803100c2)) (q (w 0x144402b857d054a 0x178c00380050086 0x8a018c7a90086 0x15c02180050bc6) (w 0x7fa011c75f0062 0x137c0c186c50392 0x34444f282c50632 0xc62ee86330fce)))) (q (q (q (w 0x10e00280070bbe 0xa32018c031000d 0x1a027c0070232 0xc40024057848e) (w 0x464569804a8063 0x12e1bd8761011e 0xafc16180dd05f9 0x365c1888119018e)) (q (w 0x18604387ec80bb 0x17ec02587b700ba 0x92a025c5e31036 0x2a94231890b058a) (w 0x143c549852d0fda 0x374027405d8096 0x178c03087b680d7 0x174035c06b00c3))) (q (q (w 0xc402180050096 0x365c12c404b8046 0x17ec0308119000e 0x10c02580571036) (w 0x8e01880050046 0x1ac002804b00ad 0x10c00280310046 0x62c00040058ebe)) (q (w 0x352c013821b003e 0x17ec04d84e5156e 0x20a42ee86331036 0x5040a584990bc2) (w 0x1c002802b0476 0x14b412d85848003 0xd842f885290c56 0x36c2c481830316))))) (q (q (q (q (w 0x352c20280270436 0x26c2728985156e 0x1774319881b0bf6 0x178441488250d8e) (w 0xac0a5823b0002 0x153400380050f06 0x119c1f383628003 0x101450d8589073a)) (q (w 0x1f143f387ed0f52 0x1e9a00fc81b0d22 0x3172011c79b05da 0x15645f1402b8662) (w 0x16241b0807d01ea 0x8bc26383ff0552 0x26c3a280df0bca 0x400388290f06))) (q (q (w 0xaa018c0050282 0x1efc3e1823b059e 0x17743248829000e 0x4018801e8057) (w 0x1441487830136 0x2362000c007037e 0x400f80050296 0x1441487830136)) (q (w 0xc61e880048003 0x17846ab40018002 0x11c55b8c6718e6 0x52c2ee81010c92) (w 0x1441487830136 0x400480d1000e 0xbc401685e48003 0x2adc11d80270392)))) (q (q (q (w 0xb60a588a70f96 0x2b5428785590165 0x4f41c0836109fa 0x206c33c87a9072e) (w 0xb43a284c70552 0x400281410746 0x16c2f2402d800e 0x2adc11d821b0306)) (q (w 0x177431984430f96 0x1400085e10296 0x24fc0024043800e 0xb14233891a8097) (w 0x60c16084a71372 0x86c047811b0132 0x15dc00f840507d6 0x1a443e287e70fda))) (q (q (w 0x18cc41286db1036 0x10c00fc8290bba 0x140008007005a 0x47401140578f52) (w 0x10c02b8047023e 0x144148007005a 0x8e00283d10a22 0x11c0f583970101)) (q (w 0x38f445384e501be 0x1314117402d9052 0x4002802d0096 0x332016c0070046) (w 0x118c173805b0346 0x12ac37984d3011e 0x139422189850112 0x206c344813d1c7a)))))) (q (q (q (q (q (w 0x178400f40439052 0x8c0168043008e 0x1ea400380050002 0x2c744368042803f) (w 0x14c1ab8367005a 0x1c0008023003e 0x3872000c0051052 0x105453c401f81be)) (q (w 0x8e4538a7306be 0x143c01184850bc9 0x400f83af0752 0x13a00fc005114e) (w 0x7c2868009153e 0x400288a701be 0xaa41d7815a803f 0x1c025822f098e))) (q (q (w 0x60200fc01f0002 0xbac06185d90a8a 0x16642d4825d01e6 0xd545f184ff0b26) (w 0x16241b086ef0d9e 0x129a011c829080a 0x206c348810115ae 0x8c2878be2805b)) (q (w 0x118c1b0802d01a2 0x1e0c04d8b750b12 0x101422188a70002 0x1c40d8689130a) (w 0xcc00f80051052 0x8e2f280050886 0xf6a015c1510055 0x166412e80f50ab2)))) (q (q (q (w 0x143c37786cf09fe 0xd8401680d117c6 0x1c01584050b12 0x7c41487830136) (w 0x12c00280010bc2 0xa3c0a9402b8046 0x51412f87230262 0xd84436402d82a2)) (q (w 0x21ba019c0051052 0x13fc0c0859904ba 0x14ac0ce81808087 0x4c406180330086) (w 0x101437786cf04be 0x8c025802b005a 0x3a40028829003e 0x8b400240238096))) (q (q (w 0x24a46588d2c8057 0xbc01a821518e6 0x7404d80d10202 0x4f43c180090032) (w 0x1c01185dd0c92 0x42f0801f1052 0x26015804b000a 0xbc00cc23b004d)) (q (w 0x20a4436836107c2 0x46407480f50392 0x76003802d0fce 0x22011c28509f9) (w 0x4015804b003a 0x162a000c01f000a 0xc4000400584ae 0x15409b40018ebe))))) (q (q (q (q (w 0x7601780268013 0x7e192892501e5 0x3c418081c90039 0x8ec4f2801d8632) (w 0x7600e86e88057 0x43f3802b000d 0x1f42015c00101da 0x4f409c872f02ae)) (q (w 0x6aa015c02b0002 0xaa016c26b00aa 0x20c38f40318bbe 0x37d4416403398ce) (w 0x10e60380291792 0x44a025c7d10176 0xbec33284d9086a 0x56c1bf40438086))) (q (q (w 0x12c28680ad0086 0x1f4401680550052 0xc12021c0ad0276 0xd34435831900fa) (w 0x1774416865f096e 0xac0218be915e6 0x1c000802d0062 0x10c5f487b7067a)) (q (w 0x401680310056 0xcf2021c7d1000e 0x9fa025c7b717d2 0x97c05588331826) (w 0x10c00080070232 0x27c00781e68087 0x8e40268712801f 0xc4007801d0276)))) (q (q (q (w 0xc60218001000e 0x26c2029c0ab0001 0xc3c4eb802700c6 0x3d40e480c70302) (w 0x464017804d1826 0x177c029813b04be 0x13c0158001000e 0x407680310086)) (q (w 0x14fc0028180804f 0x31c2ab8d17041a 0x1dc1928bf11282 0x1c0048075005a) (w 0x9c09e81350056 0xb402540058002 0x177c0138011000e 0x2b7c002802b0002))) (q (q (w 0x160008027027a 0x250468b85570a8d 0x220c6bb403184ae 0x8340c0803112a2) (w 0xb403b8bf10e5e 0x3d40e480ab0f06 0x1434181800900ea 0x20a40158007000a)) (q (w 0x4f409a8137005e 0x12a002c001004e 0x4d401585df013e 0x4409e8005037e) (w 0x2b7c0038001004e 0x3b40008027027a 0x1340c840058002 0x194004c13d026e))))))) (q (q (q (q (q (q (w 0x160008027000a 0x4d4007c5e1001d 0x9e000800502ca 0x4ec002800f0001) (w 0x4003802700aa 0x40b28ade801f 0x15409d4027800a 0x1c00780270156)) (q (w 0x59454a400f8002 0x1c625801c804f 0x3c0008005004e 0x178c00c87e6801f) (w 0xbc00380f50392 0x4d409b800500ea 0x3b4000800f027a 0x142418440018002))) (q (q (w 0x34c5ff8126800b 0xd84226868b0c26 0x1d7c6758be30306 0x1edc00080070a12) (w 0x1fa46338d82801f 0x2ffc0238032803b 0x8ec32b884d0c7e 0x142418e402790a2)) (q (w 0x23c06882988057 0x3fc003862d024a 0x3fc00380470002 0xc6438802d8002) (w 0x1c8411d86e11099 0x56446b40438fce 0x7240f882890d92 0x18b41a086dd0c1e)))) (q (q (q (w 0x8ec2888001008e 0xb343b9404b800e 0x12c5d4404d8e3e 0x1d7c0038043009a) (w 0x110c00080050e42 0x3a021c5bf0bbe 0x1c84221804317d2 0x1a007c001000a)) (q (w 0x1d7c0038b6b0a76 0xcac1c984fc8087 0x68409e8b91098e 0x178c021404b8002) (w 0x1c8400785e10096 0x196a007c001000a 0x1dca029c04716e6 0x1824029871f003a))) (q (q (w 0x3c5bb88510cae 0x763f38443000e 0x136026805f000d 0x13438b82cd0e91) (w 0x42a00ec443003a 0x1c9a026c783080e 0x1e0c00380910036 0x1534003804d008e)) (q (w 0x13600585dc8037 0x1c7c3b9879f0122 0x1d7c00380010036 0x3c221801d17b6) (w 0x42c2f189008037 0x1e0a00ec0270f06 0x1c00e80279bda 0x20bc2f185a4803b))))) (q (q (q (q (w 0x7438f877318ce 0x1d7c007801b000e 0x742f08af2803b 0x178c122401d8036) (w 0x32441b385f90672 0x1c842f08af30eae 0x4441487830caa 0x1c007801b003a)) (q (w 0x23741028476801f 0x6e000827d0a12 0x1d642ef80590eb9 0x6c00080ff07da) (w 0x3c22180310ea6 0x1d646888006803b 0x17845b340538bc6 0x3c00e803100a6))) (q (q (w 0x51400c872a80ab 0x72400380ff008e 0x1d6200cc0010686 0x1784648801900ce) (w 0x178c02a88291722 0x3e007801b003a 0x1ea400380270a75 0x1f9a00cc75f0886)) (q (w 0xb34688801d8bc6 0x6439780070f06 0xb3402940279b0a 0x224a029c7490e2e) (w 0x206c12e868916aa 0x17843ab87bb102e 0x14c00888290e42 0x9c38b8749059a)))) (q (q (q (w 0x1d7a00cc0010032 0x6440d85fb005a 0xc641b240278886 0x37740164053858a) (w 0x640008968805b 0x17840134055804e 0x3fc6418006804f 0x111c39140578002)) (q (w 0x5140a083a30e52 0x3fc00380571052 0x6402780d10002 0x16a41044019801e) (w 0x1d745b387bb106a 0x15400c874f004e 0x3e0008007001e 0xa6a00cc00119c5))) (q (q (w 0x40038bf101ca 0x13e071807e804f 0x1560008509042d 0x6041ac85451745) (w 0x14240c280c70946 0xaa02bc50915ee 0xb34688402b8002 0x8ec0088a5c80b3)) (q (w 0xe64157405b800e 0x30fc11987db031a 0x1c166832d05b2 0x177432480110002) (w 0x17e2ef876a80bb 0x1e0c00c805d0e5d 0x38c70040198fa2 0x25546b9882c80bb)))))) (q (q (q (q (q (w 0x1f440088c070052 0x17c00c800100ba 0xa444ae4011801e 0xa7411983bf085a) (w 0x29743e888351216 0x209434d87ed1442 0x55c71a4019800e 0x2bcc00c872f1bf6)) (q (w 0x17743248be90f6e 0x1c02f80110056 0xfc39740298f06 0x9c3c180190fda) (w 0x443db8be90052 0x46007805f15e6 0x9745ee8039003d 0x1c15880330566))) (q (q (w 0x2545d9401981c6 0x1784008401f9bce 0x2d3c4568018804f 0x3c5798961003e) (w 0x263c1854019800e 0x640b282f5003f 0x13c3db80e30042 0x44013802b0002)) (q (w 0x6600885e3001e 0x400381a10089 0x6401380110bc6 0xbd4010801e8033) (w 0x7e09e800101c6 0x1cf439b83670671 0x9e4414814d012a 0x2d24159831918de)))) (q (q (q (w 0x177442486570c92 0x1c4148095104a 0x14bc3578c088043 0x1cb439587270dde) (w 0x2bcc00880210e3e 0x860038829001e 0x68401085e30021 0x3c0008019003e)) (q (w 0x663c180270022 0x65200fc007037e 0xc643d487e10fde 0xa668887e68043) (w 0xae0138af3000e 0x20343a280fb0041 0x1f9c5a4831904f2 0x209440d86570d22))) (q (q (w 0x44007802b027a 0x2bcc00f80070032 0x4600885e3004e 0x9f400380ed0519) (w 0x2ac12c40198002 0x4003827d0036 0x3e008800f0032 0x3fc579805b0fcd)) (q (w 0x46000800f079e 0x3fc1fb82530f9d 0x6600085df079e 0x3fc3c180010079) (w 0x1f9c11d8001079e 0x2a7a00dc00f000e 0xb341a8401f8a12 0x1d62010c0070002))))) (q (q (q (q (w 0x9e38b874900b2 0x9c3c180210e5d 0x3fc003801b0f6e 0x177c000800f079e) (w 0x16402687268037 0x863c18001000e 0x9e38b80590e91 0xa243ba82cb1421)) (q (w 0xcdc31980410f06 0x842ee8d1113ca 0x400783cf01fe 0x1f9c01380070476) (w 0x3c1e780ff000e 0x6e2ef801b0002 0x6c09580190021 0x1e0a008c001001e))) (q (q (w 0x2bcc00887b708aa 0x3c1e780ff0036 0x103c24b40118002 0x13ac04789cb158e) (w 0xdec68887e7156a 0x3fc0038805154a 0x2cba00cc001079e 0x1c06b8be30866)) (q (w 0x8600083cf01fe 0x180c309803b0005 0x13ac38d86530cae 0x1c841a888250bba) (w 0x1c00880190f6e 0xf3c07f801b15e6 0xe3af8001001e 0x400383990029)))) (q (q (q (w 0x288411982350f06 0xc579800714ba 0x3c1e780ff0036 0x405c40038002) (w 0x8c1bb8b008023 0x442f1838d09fa 0x2e44414813d0096 0x110c2f08af30f06)) (q (w 0x400783cf01fe 0x264c63940118006 0x1c0088c91031a 0x178457987831052) (w 0xf3c07f80030886 0x346a008c001001e 0x1eec01f8c911326 0x17843ab80110e2e))) (q (q (w 0xc41484430f06 0x3c1e780ff000e 0xb3401440038002 0x1e0c2ef872f000e) (w 0x400783cf01fe 0x5618c836c8023 0x3fc57980011442 0xc0088001079e)) (q (w 0x29c0044011801e 0xc00885e10013 0x3b40ca4019801e 0x6e0018011027a) (w 0x6c18c8b490039 0x6457988250cae 0x3fc00180110012 0x4003800f079e)))))))) (q (q (q (q (q (w 0x14ec005879e8007 0x2600380010bba 0x247a005c001071d 0x51c3ea8a2b1006) (w 0x2a2a007c7591592 0x42c28381ef058e 0x28ac6c480e113fa 0x1e8c480800f0136)) (q (w 0x1c00087591592 0x46265832a801f 0x228432b82c70025 0x1edc04d80088033) (w 0xc00085748013 0x6c00487828037 0x4006875f00aa 0x62004c001041e))) (q (q (w 0x20943788d11031a 0x1200cc7550eb2 0x19a400b40058002 0x1b1c1f9846908ca) (w 0x209419082cb058e 0x26c2888d1113ca 0x16fc00387e70037 0x1402b87b70ebe)) (q (w 0x243e887830002 0x241464a8016803b 0xb1c00982ab031a 0x195c36388a10596) (w 0x1bc468889e50bf6 0x16fc2a683c9104a 0x243c187e7000e 0x643a44009803a)))) (q (q (q (w 0x1534003801d0012 0x4e04d80428013 0x5e63789fd0f4d 0x11c31f8c670565) (w 0xb3c428884d0cae 0x1a00bc23b002e 0x243f3878317be 0xc0508db08013)) (q (w 0x242f2800104fa 0x90a00cc5df0013 0x1c00287b70136 0x18a401040058f06) (w 0x240008509000a 0x6341cc887e800b 0x190c11982350fb6 0xb3c37783691442))) (q (q (w 0x2600080070fda 0x1d7c00c80050f06 0x1784002c001016e 0x1c00b800e8033) (w 0x64009400f8136 0x1edc2f1801f0f06 0x2e00280010016 0x4e0018483084d)) (q (w 0x343c185e3001d 0x400580130f6e 0x2e00c80050a9a 0x68400385e30089) (w 0x6400280010016 0x20841678c6e801b 0x1074556400f909a 0xc24180010006))))) (q (q (q (w 0x5e4da87108027 0x135a00ec0130009 0x3c1de802f1962 0x26cc3f389eb0476) (w 0xc0b689ff01ae 0x43db809b0342 0x5c387401f800e 0x7c4b0800f006a)) (q (w 0x3400081a1000e 0x26c00280190016 0x142f1801d0f6e 0x2972005c75f0f06) (w 0x1d6411d86e900a6 0x1400585e30062 0x8b4002c001000e 0x3605080028017))) (q (q (w 0x1d3415f8271036d 0x9f41a180c7001a 0x2a007c0030002 0x4436640178bc2) (w 0x2e44001800b027a 0x3441984011800a 0x8ec321810118ba 0x1f5416786ef008e)) (q (w 0x20a404d87d90f3e 0x5c00881a1000e 0x3c3c1800b0bc6 0x6600280011722) (w 0x11c37780511171 0xec18d1052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,15771877408),(3,46),(4,136354877333536),(5,15772418206),(6,1499287),(7,15772082333),(8,15772377246),(9,1843415),(10,10671243325),(11,16712032414),(12,1058459172733763615),(13,38385657134217166887830758903544807455),(14,3800385093794454052895),(18,9150404802563201769505),(22,100608468320287),(27,93693817303194937204064271),(36,614088083216736590330086031391),(52,454664766853846717871925687598693403058182),(55,1121523315238363289),(91,1499250),(98,16107962512),(107,1466482),(116,1286299),(118,1302683),(127,12281856078),(128,247715023680618510),(156,10738720921),(170,15100797081),(180,8080367521303252688919),(208,1058472921126355058),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(274,14765744242),(278,15033679905),(309,10671562897),(323,8523382169683648700569),(332,100615649935474),(333,128653196148783),(408,93697433009155169958764575),(411,216198622784774158),(415,96723215973965194959642656),(417,100616723734642),(424,34457595844717575797997599),(436,66524144861216),(484,3506223),(527,14698569842),(528,995412629731557490),(586,16643465271),(629,17594266599438),(636,127243907139973097386860582),(669,355810211233259542),(765,3514655),(801,3449143),(827,3481935),(880,113252852031503),(887,420),(888,424),(934,100616455241842),(1013,32340868851239554226913319),(1042,413),(1044,704545),(1104,3481903),(1169,1117021357562339383),(1266,62126433886240),(1288,747734221765796391423100370950),(1362,127008090284239),(1444,1441214007192518703),(1480,10604478497),(1562,644071375254192175),(1582,4026990640),(1593,11437373169657520111647),(1624,68009715026031669142495374),(1672,62126165450784),(1681,16107815009),(1707,1117005969499996217),(1712,927767363909312538),(1735,1040451924674601102),(1781,1040449725315334258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1e8c29784f90ddd 0x640c6801d0f4e 0x2c2f18017000e 0x45c8800f0f06) (w 0x3a41984019800a 0x1bbc11d864318ba 0x1e0c3ec87d5059e 0x178c0d08829001e)) (q (w 0x32c200ec0070002 0x31cc0128349186a 0x740c686ef0c86 0x1e0c00380110032) (w 0x4f4007800b1052 0x5c00180051722 0x1bc69140058ebe 0x6c3d4400b8006))) (q (q (w 0x1edc04d853b0fce 0x1f4400385bf0016 0x634508400b8bbe 0xb1c45080410fb6) (w 0x279437883370596 0x1f9c003823b1a22 0x1d7c3c185df0016 0x3e0518dea8017)) (q (w 0x1e9c6ab803706d1 0x1bbc321853b09d6 0x5a40688d608023 0x1c00580010022) (w 0x5c1438aa4802f 0x4400340178006 0x107c21082248033 0x640008d8f01ae)))) (q (q (q (w 0x1edc04d84eb005e 0x5e3c1800b002e 0x1bc404b867700d1 0x17ec00884410f52) (w 0x144400580070792 0xc0078005002e 0x124008400f8002 0x1c00787b70136)) (q (w 0x2c00487830016 0x2da004c75f0f06 0x2611680090002 0x8740c1800d0e99) (w 0x22840e48001000e 0x1784004400b8de2 0x3e068829a801b 0x1c000849506a1))) (q (q (w 0x2400987b70f06 0x1faa008c75f001a 0x86410d89230596 0x195c3f3823b1692) (w 0x178c41286f11142 0x1e0c0068005000e 0x40406883310012 0x20a404d86ef0c86)) (q (w 0x1c37080110f06 0xbc0078100801b 0x14003800d1962 0x2e4441487830136) (w 0x240018011027a 0x440a487130002 0x1c01680058ebe 0xd0c00580048013))))) (q (q (w 0x1c02380091722 0x1d7c000800501fe 0x2609c8002800b 0xc00481610189) (w 0x9ac001400b800a 0x195c00a833e801b 0x340008007104a 0x1e002800b0bbe)) (q (w 0x14003813d0011 0x1e001800502aa 0x1c05280ed0531 0x18001000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h62 h67 h69 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u82 Z1109 82),Z2065,Z3385⟩,⟨(R u73 Z486 73),Z1288,Z2255,Z3706⟩,⟨Z706,(R Z1469 u61 61),Z2499,Z3902⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1796 u67 67) u97 97),Z2872,Z4048⟩⟩,⟨⟨(R u1 Z212 1),Z1161,Z2117,Z3498⟩,⟨(R u73 Z541 73),(R u82 Z1332 82),(R Z2297 u61 61),Z3763⟩,⟨Z735,(R u32 Z1514 32),Z2630,Z3929⟩,⟨(R (R Z964 u67 67) u81 81),Z1872,(R (R Z2960 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z317,(R u32 Z1197 32),Z2170,Z3574⟩,⟨Z610,(R (R Z1392 u95 95) u123 123),(R Z2355 u62 62),Z3816⟩,⟨(R u32 Z780 32),(R u63 Z1573 63),Z2680,Z3957⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1917 34) 40),Z3085,Z4130⟩⟩,⟨⟨(R Z401 u104 104),Z1239,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨(R Z643 u9 9),Z1424,(R u63 Z2392 63),Z3864⟩,⟨Z808,Z1746,(R (R Z2750 u119 119) u125 125),Z4017⟩,⟨Z1053,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),(R (R Z4161 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),(R (R Z2088 u9 9) u33 33),Z3460⟩,⟨Z497,(R u18 Z1299 18),Z2259,Z3722⟩,⟨Z715,Z1478,Z2525,Z3909⟩,⟨Z926,(R u40 (R u34 Z1810 34) 40),(R u128 Z2903 128),Z4055⟩⟩,⟨⟨Z289,(R Z1178 u119 119),(R u34 Z2131 34),Z3521⟩,⟨Z548,Z1344,Z2307,Z3773⟩,⟨Z750,(R (R Z1548 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨(R u18 Z971 18),Z1880,Z2965,(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨Z323,Z1205,(R Z2191 u59 59),Z3579⟩,⟨Z614,Z1398,Z2362,Z3829⟩,⟨(R u32 Z785 32),(R u32 Z1623 32),(R Z2697 u114 114),Z3964⟩,⟨Z1023,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1259 u9 9) u17 17),Z2228,Z3639⟩,⟨(R u73 Z650 73),Z1436,(R u63 Z2399 63),Z3880⟩,⟨Z816,Z1764,Z2757,Z4025⟩,⟨(R (R Z1072 u69 69) u81 81),(R u40 Z2016 40),Z3318,Z4165⟩⟩⟩,⟨⟨⟨Z184,Z1132,(R u73 Z2094 73),Z3465⟩,⟨Z518,(R u18 Z1306 18),Z2268,Z3739⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),Z2594,Z3916⟩,⟨Z937,(R u98 Z1829 98),Z2932,Z4061⟩⟩,⟨⟨Z302,Z1182,(R u98 Z2148 98),Z3542⟩,⟨Z557,(R Z1364 u59 59),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z761,(R u63 (R u32 Z1557 32) 63),Z2654,Z3940⟩,⟨(R u18 Z983 18),(R (R Z1900 u69 69) u97 97),(R (R Z2991 u50 50) u62 62),Z4119⟩⟩,⟨⟨Z346,Z1215,Z2198,Z3596⟩,⟨Z618,Z1403,(R Z2376 u126 126),Z3842⟩,⟨(R u32 Z791 32),(R (R u32 Z1631 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3971⟩,⟨Z1037,(R u40 Z1962 40),(R u128 Z3114 128),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1265,Z2233,Z3651⟩,⟨(R u73 Z657 73),(R Z1445 u96 96),(R u40 Z2453 40),Z3884⟩,⟨(R Z827 u96 96),(R Z1769 u33 33),Z2783,Z4034⟩,⟨(R u18 Z1081 18),(R u40 Z2021 40),Z3325,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1153 u55 55),Z2102,Z3491⟩,⟨Z530,(R u82 Z1325 82),Z2276,Z3756⟩,⟨Z724,Z1500,(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z948,Z1854,(R (R Z2938 u59 59) u61 61),Z4103⟩⟩,⟨⟨Z310,(R u32 Z1190 32),(R u98 Z2158 98),Z3559⟩,⟨Z600,Z1375,Z2330,Z3803⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1568 63),(R Z2670 u50 50),Z3951⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1906 34) 40),Z3007,Z4124⟩⟩,⟨⟨(R u40 Z363 40),(R Z1230 u96 96),(R Z2218 u111 111),Z3616⟩,⟨Z632,(R u32 Z1411 32),(R Z2381 u126 126),Z3854⟩,⟨(R u32 Z797 32),(R u98 Z1735 98),Z2745,Z3977⟩,⟨(R Z1044 u17 17),Z1997,(R Z3121 u123 123),Z4156⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u73 Z1273 73),Z2250,Z3686⟩,⟨Z671,Z1453,(R u128 Z2477 128),Z3896⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1780,(R (R Z2804 u114 114) u126 126),Z4041⟩,⟨(R u18 Z1089 18),(R u40 Z2029 40),Z3335,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1113 82),Z2067,Z3432⟩,⟨(R u73 Z488 73),(R u18 Z1290 18),Z2256,Z3716⟩,⟨Z707,(R Z1470 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3906⟩,⟨Z917,(R u40 (R u34 Z1800 34) 40),(R u40 Z2878 40),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z1167,(R u34 Z2119 34),Z3500⟩,⟨(R u73 Z542 73),Z1337,(R Z2299 u61 61),Z3764⟩,⟨Z747,(R Z1525 u62 62),Z2636,Z3930⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1874 u33 33),(R (R Z2961 u123 123) u125 125),Z4110⟩⟩,⟨⟨Z318,(R u32 Z1199 32),Z2174,Z3575⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),Z2356,Z3817⟩,⟨Z781,(R u32 Z1617 32),Z2681,Z3959⟩,⟨(R u82 Z1010 82),(R u40 (R u34 Z1918 34) 40),Z3086,Z4131⟩⟩,⟨⟨(R Z402 u104 104),Z1242,Z2223,Z3632⟩,⟨(R u73 Z645 73),Z1428,(R u63 Z2394 63),Z3866⟩,⟨Z810,Z1751,(R (R Z2752 u119 119) u125 125),Z4018⟩,⟨Z1058,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R (R Z2089 u9 9) u33 33),Z3462⟩,⟨Z498,(R u18 Z1302 18),Z2262,Z3724⟩,⟨Z716,Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3912⟩,⟨Z934,(R u40 (R u34 Z1811 34) 40),(R (R Z2908 u104 104) u119 119),Z4056⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3524⟩,⟨(R u73 Z550 73),Z1349,Z2311,Z3774⟩,⟨Z751,(R (R Z1549 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u18 Z972 18),Z1881,Z2968,Z4114⟩⟩,⟨⟨Z334,Z1211,(R Z2193 u59 59),Z3589⟩,⟨Z615,(R u32 Z1399 32),Z2364,Z3830⟩,⟨(R u32 Z787 32),(R (R u32 Z1628 32) u64 64),(R Z2699 u114 114),Z3965⟩,⟨Z1025,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4137⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1260 u9 9) u17 17),Z2229,Z3641⟩,⟨(R u73 Z651 73),Z1440,(R u63 Z2401 63),Z3881⟩,⟨Z818,Z1765,(R (R Z2778 u50 50) u62 62),Z4030⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 Z2017 40),Z3319,(R (R Z4166 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z185,Z1135,Z2096,Z3467⟩,⟨Z519,(R u82 Z1316 82),Z2269,Z3741⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),Z2610,(R (R Z3917 u62 62) u126 126)⟩,⟨(R Z938 u17 17),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4062⟩⟩,⟨⟨Z305,(R u32 Z1184 32),(R u98 Z2151 98),Z3543⟩,⟨Z588,(R Z1366 u59 59),(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨(R Z772 u111 111),(R u63 (R u32 Z1560 32) 63),Z2655,Z3944⟩,⟨(R u18 Z985 18),(R (R Z1901 u69 69) u97 97),Z2994,Z4120⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1218,Z2205,Z3602⟩,⟨Z621,Z1404,(R Z2378 u126 126),Z3847⟩,⟨(R u32 Z793 32),(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3972⟩,⟨Z1038,(R u40 Z1965 40),(R u128 Z3115 128),Z4153⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u73 Z1267 73),Z2235,Z3668⟩,⟨Z660,(R Z1446 u96 96),(R Z2458 u64 64),Z3885⟩,⟨(R Z829 u96 96),(R Z1770 u33 33),Z2789,Z4038⟩,⟨(R u18 Z1083 18),(R u40 Z2025 40),Z3327,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1154 u55 55),(R u73 Z2103 73),Z3493⟩,⟨Z531,(R u82 Z1328 82),Z2281,Z3758⟩,⟨Z725,(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z950,Z1866,Z2946,Z4104⟩⟩,⟨⟨Z314,(R u32 Z1191 32),(R u98 Z2160 98),Z3560⟩,⟨Z604,(R Z1388 u95 95),Z2331,Z3806⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1569 63),(R Z2671 u50 50),Z3952⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z3016 u114 114) u126 126),Z4127⟩⟩,⟨⟨Z382,(R Z1234 u96 96),(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z633,(R u32 Z1412 32),(R u63 Z2385 63),Z3858⟩,⟨Z804,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨(R Z1046 u17 17),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3246 63),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1274,Z2252,Z3691⟩,⟨Z687,Z1455,(R u128 Z2480 128),Z3897⟩,⟨(R u82 Z906 82),Z1789,(R (R Z2805 u114 114) u126 126),Z4044⟩,⟨(R u18 Z1094 18),(R u40 Z2031 40),Z3337,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),Z2076,Z3445⟩,⟨(R u73 Z489 73),(R u18 Z1293 18),Z2257,Z3718⟩,⟨Z709,(R Z1471 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3907⟩,⟨Z922,(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),Z4053⟩⟩,⟨⟨Z287,(R Z1176 u95 95),(R u34 Z2122 34),Z3505⟩,⟨Z544,Z1341,(R Z2300 u61 61),Z3765⟩,⟨Z748,Z1532,(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1875 u33 33),(R Z2962 u123 123),Z4111⟩⟩,⟨⟨Z319,(R u32 Z1200 32),Z2179,Z3577⟩,⟨Z612,Z1394,Z2357,Z3823⟩,⟨(R u32 Z783 32),(R u32 Z1618 32),Z2682,(R (R Z3960 u62 62) u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R Z403 u104 104),Z1248,Z2224,Z3633⟩,⟨Z647,Z1429,(R u63 Z2396 63),Z3868⟩,⟨Z812,Z1754,Z2753,Z4023⟩,⟨Z1064,(R u40 Z2013 40),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1129,Z2091,Z3463⟩,⟨(R Z511 u66 66),(R u18 Z1303 18),Z2265,Z3733⟩,⟨Z717,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3913⟩,⟨Z935,(R u98 Z1827 98),Z2912,Z4059⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3536⟩,⟨(R u73 Z551 73),Z1355,(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z752,(R (R Z1550 u96 96) u126 126),Z2647,Z3938⟩,⟨(R u18 Z981 18),Z1886,Z2969,Z4115⟩⟩,⟨⟨Z335,Z1212,(R Z2195 u59 59),Z3591⟩,⟨Z616,(R u32 Z1400 32),Z2368,Z3835⟩,⟨(R u32 Z789 32),(R (R u32 Z1629 32) u64 64),Z2700,Z3969⟩,⟨Z1027,(R Z1955 u104 104),(R u128 Z3109 128),Z4138⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1262,Z2230,Z3642⟩,⟨Z654,(R Z1442 u96 96),(R u63 Z2402 63),Z3882⟩,⟨Z821,Z1766,(R (R Z2779 u50 50) u62 62),Z4032⟩,⟨Z1076,(R u40 Z2019 40),Z3321,(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1141,(R u73 Z2097 73),Z3488⟩,⟨Z522,(R u82 Z1319 82),Z2273,Z3742⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4063⟩⟩,⟨⟨Z308,(R u32 Z1187 32),(R u98 Z2154 98),Z3546⟩,⟨Z590,(R Z1367 u59 59),(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),Z2656,Z3945⟩,⟨(R u82 Z997 82),(R (R Z1903 u69 69) u97 97),Z2995,Z4122⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1224,Z2211,Z3613⟩,⟨Z622,(R u32 Z1406 32),(R Z2379 u126 126),Z3848⟩,⟨(R u32 Z794 32),(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨Z1039,Z1971,(R u128 Z3116 128),Z4154⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1268,Z2240,Z3670⟩,⟨(R u73 Z663 73),Z1447,(R u128 Z2473 128),Z3886⟩,⟨(R u18 Z890 18),Z1777,Z2795,Z4039⟩,⟨(R u18 Z1087 18),(R u40 Z2026 40),Z3328,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1155 u55 55),(R u73 Z2106 73),Z3495⟩,⟨Z532,(R u82 Z1329 82),Z2283,Z3760⟩,⟨Z726,(R u32 Z1502 32),Z2623,Z3924⟩,⟨Z952,Z1867,Z2958,Z4105⟩⟩,⟨⟨Z315,Z1192,(R u98 Z2161 98),Z3561⟩,⟨Z606,(R (R Z1389 u95 95) u123 123),Z2333,Z3810⟩,⟨Z777,(R u63 Z1571 63),(R Z2673 u50 50),Z3955⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z3017 u114 114) u126 126),Z4128⟩⟩,⟨⟨Z384,Z1235,(R Z2220 u123 123),Z3618⟩,⟨Z634,(R u32 Z1413 32),(R u63 Z2388 63),Z3860⟩,⟨Z805,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨(R Z1048 u17 17),(R (R Z2007 u104 104) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4158⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u73 Z1277 73),Z2253,Z3696⟩,⟨Z694,Z1464,(R (R Z2483 u104 104) u111 111),Z3900⟩,⟨(R u82 Z907 82),(R (R Z1794 u67 67) u97 97),Z2859,Z4045⟩,⟨(R u82 Z1103 82),(R u40 Z2033 40),Z3339,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R (R Z2086 u9 9) u33 33),Z3456⟩,⟨(R u73 Z491 73),(R u18 Z1297 18),Z2258,Z3719⟩,⟨Z713,(R Z1473 u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3908⟩,⟨Z924,(R u34 Z1802 34),(R u128 Z2900 128),Z4054⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3517⟩,⟨Z545,Z1343,(R Z2302 u61 61),Z3771⟩,⟨Z749,Z1534,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨Z970,(R Z1877 u33 33),(R (R Z2964 u123 123) u125 125),Z4112⟩⟩,⟨⟨Z320,(R u32 Z1202 32),Z2185,Z3578⟩,⟨Z613,(R u32 Z1395 32),Z2359,Z3826⟩,⟨Z784,(R u32 Z1620 32),Z2692,Z3963⟩,⟨Z1021,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4135⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1256 u9 9) u17 17),Z2226,Z3635⟩,⟨Z648,Z1430,(R u63 Z2398 63),Z3875⟩,⟨Z814,Z1763,Z2756,Z4024⟩,⟨(R (R Z1070 u69 69) u81 81),(R u40 Z2014 40),Z3317,(R (R Z4164 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1130,Z2093,Z3464⟩,⟨Z512,(R u18 Z1305 18),Z2267,Z3735⟩,⟨Z718,Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3914⟩,⟨Z936,(R u98 Z1828 98),Z2922,Z4060⟩⟩,⟨⟨Z300,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3540⟩,⟨(R u73 Z554 73),(R Z1363 u59 59),(R Z2324 u111 111),Z3787⟩,⟨Z755,(R (R Z1552 u96 96) u126 126),Z2652,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u18 Z982 18),Z1892,(R (R Z2990 u50 50) u62 62),Z4118⟩⟩,⟨⟨Z336,Z1214,(R Z2196 u59 59),Z3595⟩,⟨Z617,(R u32 Z1401 32),Z2370,Z3837⟩,⟨Z790,(R (R u32 Z1630 32) u64 64),Z2719,Z3970⟩,⟨Z1032,Z1958,(R u128 Z3110 128),Z4139⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u73 Z1264 73),Z2231,Z3644⟩,⟨(R u73 Z656 73),(R Z1443 u96 96),Z2435,Z3883⟩,⟨(R Z826 u96 96),(R Z1768 u33 33),Z2782,(R (R Z4033 u62 62) u126 126)⟩,⟨(R u18 Z1077 18),(R u40 Z2020 40),Z3324,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1151 u55 55),(R u73 Z2100 73),Z3489⟩,⟨Z529,(R u82 Z1323 82),Z2275,Z3745⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3919⟩,⟨(R Z941 u17 17),Z1852,(R (R Z2935 u59 59) u61 61),(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨Z309,Z1189,(R u98 Z2157 98),Z3553⟩,⟨Z599,Z1369,Z2329,Z3800⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 (R u32 Z1563 32) 63),Z2665,Z3949⟩,⟨(R u82 Z998 82),(R (R Z1904 u69 69) u97 97),Z3001,(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z353,Z1227,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨Z628,(R u32 Z1407 32),(R Z2380 u126 126),Z3849⟩,⟨(R u32 Z796 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3976⟩,⟨Z1043,(R Z1984 u55 55),Z3117,Z4155⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u73 Z1271 73),Z2242,Z3684⟩,⟨(R Z668 u69 69),Z1452,Z2474,Z3895⟩,⟨(R u18 Z891 18),Z1778,(R (R Z2801 u114 114) u126 126),Z4040⟩,⟨(R u18 Z1088 18),(R u40 Z2028 40),Z3333,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1156,(R u73 Z2109 73),Z3496⟩,⟨(R u73 Z539 73),(R u82 Z1331 82),Z2285,Z3762⟩,⟨Z729,(R u32 Z1503 32),Z2624,Z3928⟩,⟨Z961,Z1868,(R (R Z2959 u123 123) u125 125),Z4108⟩⟩,⟨⟨Z316,(R u32 Z1196 32),Z2166,Z3572⟩,⟨Z607,(R (R Z1390 u95 95) u123 123),(R Z2354 u62 62),Z3813⟩,⟨Z778,(R u63 Z1572 63),Z2679,Z3956⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1916 34) 40),Z3071,Z4129⟩⟩,⟨⟨Z385,Z1236,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z638,Z1423,(R u63 Z2390 63),Z3861⟩,⟨Z807,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2749 u119 119),(R (R Z3980 u62 62) u126 126)⟩,⟨Z1051,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3295 127) 128),Z4160⟩⟩,⟨⟨(R u73 Z455 73),(R u73 Z1280 73),Z2254,Z3697⟩,⟨Z695,Z1468,Z2488,Z3901⟩,⟨(R u82 Z910 82),(R (R Z1795 u67 67) u97 97),(R u40 Z2871 40),Z4046⟩,⟨(R u82 Z1107 82),Z2064,Z3341,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
