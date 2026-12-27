import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2561603 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 83572547584016) (lf 90119) (lf 90119)) (lf 7046832169) (lf 118210990497927) (lf 130307900154029)) (node (node (lf 25840603750407) (lf 12215148598) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 663631) (lf 1121530463204868280)) (node (node (lf 118207768879251) (lf 16643981376) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 5973385241) (lf 3326247)) (node (lf 18144022437905) (lf 103366643826842) (lf 893029) (lf 3490135))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 15638012103) (lf 1666395641519816786)) (node (node (lf 97316511015053) (lf 16241680498) (lf 97316511015053) (lf 97316511015053)) (lf 3288719377) (lf 14295916691) (lf 139104664527069)) (node (node (lf 7969714099905612644488) (lf 16912449614) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 14161633435) (lf 3391797)) (node (lf 1335331) (lf 35738221912093) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 100066027552796) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 15772246155) (lf 66528306159669)) (node (node (lf 10134659219) (lf 136351119769646) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 14295916693) (lf 3449251)) (node (node (lf 10537361547) (lf 16912449637) (lf 10537361547) (lf 10537361547)) (lf 35737953542169) (lf 16980353229) (lf 3440961)) (node (lf 1876137) (lf 35738221944865) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 11476885643) (lf 12214255646) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 14027432077) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 119311441748119) (lf 3359007)) (node (lf 8117414157133615939732) (lf 1116994424628740264) (lf 1585318752055656528) (lf 3162443)) (node (lf 127005338443943) (lf 1876173) (lf 129758144512170) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (lf 11342766217) (lf 126457260597382) (lf 1135037413527748780)) (node (node (lf 81605370651179753903570950) (lf 1335360) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 792729753094504590) (lf 663625) (lf 68727329235005)) (node (node (lf 118209782145171) (lf 1876035) (lf 118209782145171) (lf 118209782145171)) (lf 9002857885867424759956) (lf 8120901657) (lf 3309867)) (node (lf 2214846481) (lf 1548349) (lf 1941733) (lf 3342685))) (node (node (node (lf 13355786375) (lf 10201186328) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 14027399305) (lf 134706483716307)) (node (node (lf 7674566190327676371080) (lf 16912769148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91880723694654925561987088) (lf 16309182611) (lf 3129438)) (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352135830) (lf 14765605018) (lf 3473719)) (node (lf 811043) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3178857))) (node (node (node (lf 1812062219) (lf 10469621788) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 6241755211) (lf 68727597867061)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 14832803989) (lf 3383707)) (node (node (lf 837755303000948874) (lf 136354877866086) (lf 837755303000948874) (lf 837755303000948874)) (lf 66524816023577) (lf 139103053652125) (lf 3547567)) (node (lf 1026919682631073954) (lf 1441187618913386528) (lf 1925227) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 639006) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 44535523139655) (lf 66528306077785)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 972895731106496662) (lf 3490079)) (node (lf 18144022454295) (lf 33539064487963) (lf 1859683) (lf 3359055)) (node (lf 100617059360903) (lf 47834058006599) (lf 1941613) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 117657408552976) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 7047028807) (lf 7047094321)) (node (node (lf 79174434898054) (lf 14362001443) (lf 79174434898054) (lf 79174434898054)) (lf 96218677297294) (lf 63227757764691) (lf 1711436585662906428)) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772698647) (lf 136903762043081) (lf 3440943)) (node (lf 4362346525) (lf 68723839311931) (lf 57731273482279) (lf 3440993))) (node (node (node (lf 11208417415) (lf 128653061865496) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 1663051) (lf 134156727894226)) (node (node (lf 7674638256168252833928) (lf 11677491246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318323159184) (lf 7852433491) (lf 3187075)) (node (node (lf 32437673631771) (lf 15435874405) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 8389369941) (lf 3277113)) (node (lf 1859747) (lf 139100906021037) (lf 7047274569) (lf 3359083))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 7315628109) (lf 112434676557187076642734132)) (node (node (lf 14161240211) (lf 15369420854) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 48934106587207) (lf 3457297)) (node (node (lf 85837127663781805736280084) (lf 138554169589866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 778271) (lf 3260741)) (node (lf 30239724199943) (lf 680003) (lf 1630362445917470794) (lf 3178869))) (node (node (node (lf 918828892453707914) (lf 15435874334) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189349415) (lf 12322848423588720623630) (lf 1693419988130267192)) (node (node (lf 47830836371475) (lf 548928) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 5973401685) (lf 3195173)) (node (lf 10551960966121102983190) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3539279)) (node (lf 6715398561535624495238) (lf 56630687948871) (lf 68726792478797) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 138548129792016) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 5973286921) (lf 202317119488048)) (node (node (lf 1187857) (lf 15435874339) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 14430150867) (lf 16980549821)) (node (node (lf 88520954929289) (lf 15435874382) (lf 88520954929289) (lf 88520954929289)) (lf 1396146674501730326) (lf 136903761928345) (lf 3211569)) (node (lf 87045020344130017658339344) (lf 68723570860077) (lf 1612345848116068390) (lf 3162467))) (node (node (node (lf 9740061028098951421958) (lf 10469228572) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 129204227498123) (lf 12175328511995280900106) (lf 133605831098546)) (node (node (lf 5570224147) (lf 15369355310) (lf 5570224147) (lf 5570224147)) (lf 32439150206995) (lf 7852499029) (lf 3285391)) (node (node (lf 10404224881745549475850) (lf 16241279077) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35737953558553) (lf 8389369885) (lf 3277117)) (node (lf 1417379) (lf 1135011022429913260) (lf 8121032777) (lf 3244397))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 15906480331) (lf 139104664576213)) (node (node (lf 86321931657363) (lf 136351656640566) (lf 86321931657363) (lf 86321931657363)) (lf 133602945163411) (lf 12617996333166656897046) (lf 3244315)) (node (lf 121508719763613) (lf 136901614297241) (lf 6241853521) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 1679561) (lf 130307900334283) (lf 3252619))) (node (node (node (lf 43433863553039) (lf 16912449566) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417126) (lf 5436465229) (lf 16712016089)) (node (node (lf 47832447049751) (lf 1876032) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 5973401625) (lf 3326245)) (node (lf 1318945) (lf 103916399583387) (lf 1089999767986790562) (lf 3342675)) (node (lf 3288670247) (lf 98530627489893313900199942) (lf 68726792233005) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 7046897705) (lf 127007083520135) (lf 1135037413930598604)) (node (node (lf 43432789794823) (lf 12482723875) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510351) (lf 5436465169) (lf 2072701)) (node (node (lf 100615582834823) (lf 16912449600) (lf 100615582834823) (lf 100615582834823)) (lf 12685058197) (lf 66526426865689) (lf 3162411)) (node (lf 35736342749209) (lf 103366643761306) (lf 958565) (lf 3539287))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 13490512009) (lf 1666395641519816754)) (node (node (lf 97317584773263) (lf 16643981347) (lf 97317584773263) (lf 97317584773263)) (lf 4362477613) (lf 16309215443) (lf 139104664395965)) (node (node (lf 7969822190145161576596) (lf 14362124374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 14765670602) (lf 3359031)) (node (lf 319523) (lf 68723839311917) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 128656552321162) (lf 68727329415253)) (node (node (lf 10403094675) (lf 138550143057966) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 14832836821) (lf 3482023)) (node (node (lf 12550643867) (lf 16913309820) (lf 12550643867) (lf 12550643867)) (lf 66524816023605) (lf 14832738461) (lf 3473729)) (node (lf 1482925) (lf 35737953509409) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 13624369291) (lf 12482723870) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 15906611405) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 12483076154) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 118211661586583) (lf 3408159)) (node (lf 8117414157133615939724) (lf 1116994424494424216) (lf 1585318752055656480) (lf 3195211)) (node (lf 100616656707719) (lf 1876181) (lf 129758144315562) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 1646665) (lf 7315726417)) (node (node (lf 81605370723237347941498886) (lf 1335363) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688294) (lf 663569) (lf 68726792364093)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 103972048106303450790821912) (lf 3326251)) (node (lf 4362346527) (lf 35738222026805) (lf 2007269) (lf 3318163))) (node (node (node (lf 10134610055) (lf 117657945423896) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 15638143177) (lf 134706483716275)) (node (node (lf 7674638247921714299016) (lf 100067235512366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 1089988771796639890) (lf 2072825)) (node (node (lf 1269787) (lf 133055269191766) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 120960373571738) (lf 3506487)) (node (lf 1368227) (lf 103916399665309) (lf 127008761233574) (lf 3211625))) (node (node (node (lf 2885804043) (lf 117658213859356) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 6241787981) (lf 66528305913909)) (node (node (lf 12013723795) (lf 12214452278) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 16443416725) (lf 3178761)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 1135028616360984732) (lf 3178821)) (node (lf 1368103) (lf 1441187618644951072) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 112709673787531) (lf 14362001438) (lf 112709673787531) (lf 112709673787531)) (lf 15906218125) (lf 44535523106831) (lf 66528305946681)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 4094107701) (lf 118761685827734) (lf 3522847)) (node (lf 18144022454287) (lf 33539064422427) (lf 63229100089443) (lf 3440975)) (node (lf 127005875364007) (lf 56630151028807) (lf 8389501035) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 5973352521) (lf 202317388120144)) (node (node (lf 95667176464522) (lf 14362632278) (lf 95667176464522) (lf 95667176464522)) (lf 1450033) (lf 63227757748243) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 14362001486) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 119311441666201) (lf 3457327)) (node (lf 2214797329) (lf 33539064504349) (lf 56631493189671) (lf 3490145))) (node (node (node (lf 13355901063) (lf 133051108442136) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 58829174317131) (lf 134156727894194)) (node (node (lf 1204243) (lf 11677581358) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6241853525) (lf 3195139)) (node (node (lf 32437673615379) (lf 15436914790) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 6241820701) (lf 3359035)) (node (lf 368681) (lf 139100906021021) (lf 7047274537) (lf 3391851))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 6241755149) (lf 139104933028083)) (node (node (lf 14161436819) (lf 126456051843126) (lf 14161436819) (lf 14161436819)) (lf 133602810945683) (lf 48934106488855) (lf 3490065)) (node (node (lf 85837127663781805736280076) (lf 136355683172466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 6376054863) (lf 3293509)) (node (lf 56628540203047) (lf 811075) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 1171471) (lf 15704342558) (lf 1171471) (lf 1171471)) (lf 26941189349391) (lf 12322848423588720590862) (lf 1693419988130136120)) (node (node (lf 47832446984211) (lf 639040) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337364) (lf 66526426882133) (lf 3227941)) (node (lf 10551960966121102983182) (lf 1414163272302936090) (lf 133606435250403) (lf 3162451)) (node (lf 8486285992611741450374) (lf 47834057990151) (lf 68726792478765) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 99135754527527676485877768) (lf 1990771)) (node (node (lf 26940249612303) (lf 15436374118) (lf 26940249612303) (lf 26940249612303)) (lf 3288719401) (lf 133605092925651) (lf 16980484317)) (node (node (lf 101715094462601) (lf 15704342606) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 1117012018962530504) (lf 3162419)) (node (lf 88521223381137) (lf 68723570860061) (lf 1612345298024710182) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 15772262603) (lf 2007157)) (node (node (lf 3422773267) (lf 126455514972206) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 14564368595) (lf 3293443)) (node (node (lf 102814874558611) (lf 16242221170) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 12839492372788570325020) (lf 3350935)) (node (lf 1482915) (lf 1135011022027194524) (lf 8121032745) (lf 3285391))) (node (node (node (lf 10403045515) (lf 286750) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 13758980237) (lf 139104664576181)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 133603213598867) (lf 12617996333166656798742) (lf 3277083)) (node (lf 121508719730837) (lf 136901614280857) (lf 6241853473) (lf 3293511)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417102) (lf 5436465229) (lf 16712016057)) (node (node (lf 47832446984199) (lf 15435874368) (lf 47832446984199) (lf 47832446984199)) (lf 16443154611) (lf 66526426882121) (lf 3162407)) (node (lf 18144022470681) (lf 102816351084699) (lf 1876069) (lf 3359063)) (node (lf 3825541159) (lf 98531217785703672605851654) (lf 110016824868412175078228012) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 9663922192) (lf 548871) (lf 548871)) (lf 11879653543) (lf 127008023044231) (lf 1135037413930598572)) (node (node (lf 43433863536647) (lf 12483584058) (lf 43433863536647) (lf 43433863536647)) (lf 97318524477583) (lf 5436465169) (lf 68727329366109)) (node (node (lf 118207768879239) (lf 639043) (lf 118207768879239) (lf 118207768879239)) (lf 16443220149) (lf 8120901705) (lf 3195179)) (node (lf 2214846489) (lf 846779546229620890) (lf 1876195) (lf 3211609))) (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 14564335817) (lf 1666395641519685682)) (node (node (lf 97316510998665) (lf 16644333688) (lf 97316510998665) (lf 97316510998665)) (lf 4362477609) (lf 14430134419) (lf 139104127525053)) (node (node (lf 7969822186296669536392) (lf 15369683030) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 120960373571738) (lf 3408183)) (node (lf 352291) (lf 68723839311901) (lf 127558852821190) (lf 3506535))) (node (node (node (lf 1138699) (lf 10469507100) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 1679437) (lf 68727329415221)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 92487031301390908245950482) (lf 16443449557) (lf 3514795)) (node (node (lf 12550627475) (lf 128658296356966) (lf 12550627475) (lf 12550627475)) (lf 35737953443865) (lf 16980353181) (lf 3506497)) (node (lf 1876141) (lf 1441187618913452080) (lf 1049465172316979368) (lf 3506545))) (node (node (node (lf 13624500363) (lf 524318) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 15906480269) (lf 9298276040562678857908)) (node (node (lf 17044108140563) (lf 15369453626) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 118761685926086) (lf 3440927)) (node (lf 8117414155484147122316) (lf 1531963) (lf 1585318752055590944) (lf 3244363)) (node (lf 127005875314855) (lf 125358554317000) (lf 1062978719843958954) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 9664200720) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 5436416071) (lf 7315726385)) (node (node (lf 96216999387275) (lf 639011) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 14027423944) (lf 1711436585663037532)) (node (node (lf 819738705199775878) (lf 15704342595) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772796967) (lf 136903762043093) (lf 3359023)) (node (lf 2214830105) (lf 35738222026797) (lf 1892455) (lf 3375457))) (node (node (node (lf 11208351879) (lf 15369175064) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 15638012041) (lf 134706483585203)) (node (node (lf 7674638256168252850316) (lf 102266258800686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 5973385299) (lf 2064632)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 101167352037526) (lf 14094516378) (lf 3522871)) (node (lf 1400995) (lf 139100906021045) (lf 1908841) (lf 3309929))) (node (node (node (lf 5033287691) (lf 10469810204) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 7315529805) (lf 112434528969722038816768052)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3211535)) (node (node (lf 33537051025421) (lf 133056611369066) (lf 33537051025421) (lf 33537051025421)) (lf 94300641405253634983526424) (lf 778327) (lf 3195205)) (node (lf 30239724216359) (lf 581699) (lf 59930564976683) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 827422) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 118211594469526) (lf 3293473)) (node (lf 18144022421519) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 127005338427527) (lf 56630687899719) (lf 7315742797) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 133050571571216) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 7047094345) (lf 202317388120112)) (node (node (lf 95667176464518) (lf 1876003) (lf 95667176464518) (lf 95667176464518)) (lf 35737416622125) (lf 12470386349580669698066) (lf 16980549869)) (node (node (lf 84122774184073) (lf 827470) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501828646) (lf 136903762043033) (lf 3506479)) (node (lf 4362346521) (lf 68723570860085) (lf 1612345848116297798) (lf 3514795))) (node (node (node (lf 13356032135) (lf 136349643374616) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 58829174300683) (lf 134156727763122)) (node (node (lf 1812127763) (lf 117659421818926) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 7852466261) (lf 3227907)) (node (node (lf 32437673615371) (lf 15704342629) (lf 32437673615371) (lf 32437673615371)) (lf 66524279136309) (lf 8389369933) (lf 3391803)) (node (lf 10773348927599370633250) (lf 139100905971869) (lf 66527500755017) (lf 3457387))) (node (node (node (lf 9597722763) (lf 133051376877596) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 14027432139) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 128655075131446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619585683) (lf 47834326425623) (lf 3522833)) (node (node (lf 103914386186389) (lf 138554706460786) (lf 103914386186389) (lf 103914386186389)) (lf 101717107875993) (lf 6376054815) (lf 3342661)) (node (lf 56628540137479) (lf 630857) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 25840603766799) (lf 16241279006) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 12322848423038629232654) (lf 1693419987324829752)) (node (node (lf 30238650327047) (lf 14362001472) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 5973401673) (lf 3260709)) (node (lf 10551960966121102950414) (lf 1414162721943142426) (lf 1053968771944571042) (lf 3277139)) (node (lf 8486322021408760414342) (lf 56630151012359) (lf 8389501005) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 10200793112) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 14027399367) (lf 64329148555315)) (node (node (lf 82209907429036952849072140) (lf 15704342563) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622097) (lf 118211795902611) (lf 16980484285)) (node (node (lf 119309428007061) (lf 16241279054) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957927) (lf 1117012018828214424) (lf 3277107)) (node (lf 10805805208) (lf 35738221977629) (lf 128108608643271) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 13758980235) (lf 68727597867123)) (node (node (lf 5570256915) (lf 128654538260526) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 14832804051) (lf 3326211)) (node (node (lf 10537361555) (lf 16643981413) (lf 10537361555) (lf 10537361555)) (lf 66524279136297) (lf 16980353237) (lf 3375425)) (node (lf 1417385) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3375473))) (node (node (node (lf 11476787339) (lf 1335326) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 14832771277) (lf 134706483601589)) (node (node (lf 99516339658901) (lf 12482773050) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 3326235)) (node (lf 6936696433977169445004) (lf 136901614182553) (lf 6241787937) (lf 3342663)) (node (lf 100617059377319) (lf 1876169) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 43432789794827) (lf 11678277678) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899384334) (lf 5436465225) (lf 16711884985)) (node (node (lf 84023517546404981246148614) (lf 15704342592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685090997) (lf 66526426882073) (lf 3211559)) (node (lf 35736342749213) (lf 846779546229620890) (lf 827491) (lf 3424599)) (node (lf 7046766631) (lf 98531217821732469624815622) (lf 139104127639757) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667175669776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524455) (lf 117661167575174) (lf 1067481769849749676)) (node (node (lf 43433863667727) (lf 524323) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 663629) (lf 68727329366077)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 16443154581) (lf 5973286937) (lf 3244331)) (node (lf 35736342749201) (lf 102816283967642) (lf 1908965) (lf 3244381))) (node (node (node (lf 11208302727) (lf 10201071640) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 15638077641) (lf 1666395090623021106)) (node (node (lf 6493974569610265067656) (lf 16912449571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4362477585) (lf 133605092909203) (lf 1139544861982818492)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352135846) (lf 14765670554) (lf 3424567)) (node (lf 417827) (lf 68723570810909) (lf 127558852821158) (lf 3539303))) (node (node (node (lf 1812045835) (lf 10469531676) (lf 1812045835) (lf 1812045835)) (lf 8633913990596238000266) (lf 5436448843) (lf 68727597867093)) (node (node (lf 14161191059) (lf 12214337590) (lf 14161191059) (lf 14161191059)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3547567)) (node (node (lf 12550627467) (lf 133056342933606) (lf 12550627467) (lf 12550627467)) (lf 66524816023593) (lf 139103053717661) (lf 3522881)) (node (lf 1876149) (lf 1441187618913452064) (lf 1117020815994978472) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 548894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 17044108140551) (lf 126456320278586) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 118761685926038) (lf 3473695)) (node (lf 8117414157133615890572) (lf 33539064487979) (lf 1585318751787155488) (lf 3342667)) (node (lf 127004935774343) (lf 1630279) (lf 129207784521898) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 9664315408) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 5973286983) (lf 7315529777)) (node (node (lf 96216999387271) (lf 1335374) (lf 96216999387271) (lf 96216999387271)) (lf 96768768655502) (lf 1728595) (lf 1711436585663037500)) (node (node (lf 963853893275631750) (lf 16241279043) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772796951) (lf 119311441764505) (lf 3408175)) (node (lf 2214830097) (lf 35738222026781) (lf 57731273482311) (lf 3408225))) (node (node (node (lf 13355835527) (lf 126454038577176) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 8560262142083443769480) (lf 133605898215603)) (node (node (lf 7674638256168252850312) (lf 11677466670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318457409704) (lf 6241820755) (lf 3162371)) (node (node (lf 17044376608779) (lf 138552827412566) (lf 17044376608779) (lf 17044376608779)) (lf 100617260679318) (lf 1810525) (lf 3211577)) (node (lf 1466531) (lf 103916399599773) (lf 8121032807) (lf 3342697))) (node (node (node (lf 2885902347) (lf 15369207836) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 5436448781) (lf 112434676543674628493180980)) (node (node (lf 12013756563) (lf 12214640694) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 1761367) (lf 3244303)) (node (node (lf 51129237069837) (lf 136355146301546) (lf 51129237069837) (lf 51129237069837)) (lf 94300641436780481642561560) (lf 778319) (lf 3227973)) (node (lf 56628540153895) (lf 614467) (lf 58830516477995) (lf 3506547))) (node (node (node (lf 112710479126669) (lf 1875998) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 12322848423588720623686) (lf 1693419988130267224)) (node (node (lf 30238650327059) (lf 138550948364346) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 1777753) (lf 3178789)) (node (lf 17044242358287) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 127005875298439) (lf 56629748359175) (lf 7315742765) (lf 3506557)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 7047159881) (lf 202317387923504)) (node (node (lf 95667109314694) (lf 1335397) (lf 95667109314694) (lf 95667109314694)) (lf 3288719405) (lf 12470512450370236071954) (lf 16980549853)) (node (node (lf 119307280507029) (lf 1876046) (lf 119307280507029) (lf 119307280507029)) (lf 1396146674501828630) (lf 136903762026649) (lf 3522863)) (node (lf 4362346513) (lf 33539064438813) (lf 1612345848116297766) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 12175202411205714526218) (lf 1099011914909499570)) (node (node (lf 3422740499) (lf 11677769774) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 5973385237) (lf 3260675)) (node (node (lf 10404098780955983101962) (lf 15705350250) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 35737953558569) (lf 6241755165) (lf 3522875)) (node (lf 1384611) (lf 139100905906333) (lf 66527500754985) (lf 3539307))) (node (node (node (lf 11476770955) (lf 136349911810076) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 14832738507) (lf 136905641320629)) (node (node (lf 46732801122323) (lf 133053121708086) (lf 46732801122323) (lf 46732801122323)) (lf 133603213631667) (lf 12617996333166656897094) (lf 3277079)) (node (node (lf 121506572230805) (lf 138555109113976) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297257) (lf 6375989279) (lf 3162439)) (node (lf 88858040197222780681601030) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 16643981342) (lf 43432789811215) (lf 43432789811215)) (lf 25841409253391) (lf 1712209) (lf 16712114361)) (node (node (lf 47830836371463) (lf 827456) (lf 47830836371463) (lf 47830836371463)) (lf 12685058227) (lf 8120901719) (lf 3309861)) (node (lf 10551960965571011592206) (lf 103916399648939) (lf 1089997568963535010) (lf 3293523)) (node (lf 1384489) (lf 56630687883271) (lf 8389500973) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 14564270279) (lf 63228563054643)) (node (node (lf 82209907429036952849072136) (lf 16241279011) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362477615) (lf 16309199059) (lf 16980353213)) (node (node (lf 6789122479188201341064) (lf 16643981390) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 14832787659) (lf 3309875)) (node (lf 10805805200) (lf 68723839311925) (lf 128108608643239) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 95667980976156) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 5570453523) (lf 133052584837166) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 16443416787) (lf 3350935)) (node (node (lf 102814874558603) (lf 16644874360) (lf 102814874558603) (lf 102814874558603)) (lf 66524279136281) (lf 14832803997) (lf 3408193)) (node (lf 1482921) (lf 35738222010401) (lf 136904835915977) (lf 3441009))) (node (node (node (lf 13624270987) (lf 11677319198) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 15906513101) (lf 136905641074869)) (node (node (lf 117108525703317) (lf 12482887738) (lf 117108525703317) (lf 117108525703317)) (lf 8929043885775664726162) (lf 119311441748167) (lf 3490077)) (node (lf 8117288054694580748428) (lf 833265998702641304) (lf 5973352481) (lf 3424585)) (node (lf 96218610196615) (lf 1745101) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 43433863536651) (lf 12214255651) (lf 43433863536651) (lf 43433863536651)) (lf 1360112928808026126) (lf 5436465225) (lf 136904835801273)) (node (node (lf 100615582834835) (lf 16241279040) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 8120901717) (lf 3309863)) (node (lf 2214846493) (lf 103366643826858) (lf 860261) (lf 3473751)) (node (lf 3825606697) (lf 127008023060679) (lf 139104127639725) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256615082a7115d 0x2564403829f1019 0x256e2a7846e92b3 0xf4c2ca495d8902) (w 0x6a42cb495f879a 0x10941f249618346 0x25963fa879e92c7 0x1fd437049678e7a)) (q (w 0x5c44b4c73d0dc3 0x1e843ef871092d7 0x25be284882e92db 0xf224b8c7f50e79) (w 0x1b1c3a3497392d2 0x25be4b789488e8f 0x1ba41e586c50e89 0x25de095838092eb))) (q (q (w 0x1d044bcc7df0fb9 0x1f743ef87be92f7 0x25f62b985a48f7f 0x1c324bfc51307c9) (w 0x1f7c3c849818fea 0x260e2b387dd8fba 0x26160c585510acd 0x1e324c3c5af0cdd)) (q (w 0x262e0ba89898dc2 0x263636487f30d51 0x1e324c7c7f50fb5 0x1fd43f949918fea) (w 0x2656354878d1327 0x25943ed49978ace 0x16bc4c385951333 0x1cce3fa87329337)))) (q (q (q (w 0x2012409c48b1025 0x1b0c3d1499d8916 0x1f6a4cfc59b0f47 0x268635489939326) (w 0x1c324d1c7db0ce1 0x263c391470d92e2 0x269e1988328934b 0x258a4d4c20b0b8d)) (q (w 0x1fd43de49ab88aa 0xca24d7c7f3135b 0xcba4d8c0ff05b2 0x26ce16c86390b46) (w 0x1ee24dac6c70dd5 0x17ec37987b98fb2 0x17ec3dc874e936f 0x1e5436945fb87ae))) (q (q (w 0x8f414846d38f8a 0x26e60e982788f73 0x1ef24ddc2190705 0xb5c1bf49bd9302) (w 0x270614f83ca937f 0x1ffa4e1c7fd0d51 0x271637586a90d8e 0x271e38987c30dcd)) (q (w 0x272642f823d10c5 0xcba4e5c0e30651 0x13aa4e6c59b0396 0x84c19349cf820a) (w 0x9ea4e8c1e50b52 0x13dc4cb49d38446 0x18624eac8e111da 0xf2c2b389d78cda))))) (q (q (q (q (w 0x276639e878d0f7a 0x524edc1ed0b51 0x1c6a4eec1af05b6 0x6d416286ef0fca) (w 0x277e19d83148e37 0x19924f0c3910789 0xe5434749e38602 0x16ec30a49e58c92)) (q (w 0x109427549e78536 0x26b43cf49e9883a 0x25de1c489768f3f 0x1cf24f5c2f505b9) (w 0x7ac2d349ed8e66 0xf244b4817493df 0x240c1d988dc93e3 0x27d61d9838093e7))) (q (q (w 0x1fa24fbc8930029 0x1e543c946c98d92 0x1db24fdc74513f3 0x1e543b749fd8f86) (w 0x1c9a4ffc7150edf 0x26242b246c18d82 0x1fac3f6873e8e4f 0x4f40a080149403)) (q (w 0x1cd63f687349407 0x22145014a058dc6 0x22a400a4a078286 0x222644480149413) (w 0x1d52442c8850029 0x282e37c83d70d7e 0x25fa3fcc7f90d51 0x128c272497f8a1e)))) (q (q (q (w 0x283e3618712941b 0x244a508c74304fa 0x284e2a788690aaa 0x19ca50ac7f50e45) (w 0x285439e4a1792f6 0x286e362872a9433 0x1b9450ec7df0ef9 0x1dea510c4db143f)) (q (w 0x286c18d4a238fea 0x220400a4a258dd2 0x1c4c3e187fa9103 0x289e13e87138d52) (w 0x1daa38bc6c70e2d 0x8c41464a29943a 0x233419d892c9457 0x7ac1974a2d91ea))) (q (q (w 0x28c62a083e4945f 0x28ce46684f711b1 0x1ba251ac7ed0fd5 0x1f9c37846e98d8a) (w 0x159251bc1b50e5e 0x1c72362c6c50f26 0x1ae637a82c70d72 0x224e49288930391)) (q (w 0x72251cc74b07ad 0x1be2454c9431152 0x1d5435fc1b50d7e 0xa42176c3d705da) (w 0x33c18e801500b6 0x1be6117838306fe 0x161451dc58b0c65 0xe04030837e947b)))))) (q (q (q (q (q (w 0x29064fd83c8947f 0x139a521c54d11c1 0x6bc1974a45894a 0x8f41454a478356) (w 0x292e11e85e29493 0x6d2526c0cf0029 0x15cc2f049b7936e 0x284650883c8949f)) (q (w 0x1da2528c54d0ac9 0x29563c68a538fea 0x27f43734a5788e6 0x13240ad80e094b3) (w 0x28840ba43038606 0x296e3ef876a9443 0x2976459855710bd 0xa4252fc1eb0b51))) (q (q (w 0xe3c42c4a6183d6 0x25c43f94a638722 0xe944b8c6a90792 0x239c1c7885094cb) (w 0x21541c788ea94cf 0x20fc1d288c294d3 0x29b62d7859894d7 0xd32537c97502e9)) (q (w 0x52538c93d146e 0x291c00a4a7390fa 0x13240ab80e0948f 0x223c00a40c38186) (w 0x223e2b5887282af 0x18c253ac2f901c1 0xa3253bc5850b16 0x271c0ba4a798476)))) (q (q (q (w 0x6ac0f94a7b84fa 0x29f63ca87fc83e7 0x146a53fc9c502e9 0xca21f1c3dd07c6) (w 0x1f02540c0ff05aa 0x2a1630c8a838d86 0x2a1e45a84f71181 0x2a2612d82690bc5)) (q (w 0x2a2e2c4845f0c11 0x14b23d8c7f50f61 0x26f430a4a8d891e 0x1f363ef87cc951f) (w 0x2a4602b805d014d 0x21a2549c7f50f91 0xf9254ac5510a9e 0x1fb43924a978932))) (q (q (w 0x1b243e44a998f96 0x1f26109842e8d93 0xe0254dc7db0ce9 0x1aba54ec2f505fa) (w 0x1c3778a9f8fca 0x8741128aa1836a 0x2a9631e88769547 0x9fa3e5c7ed0f95)) (q (w 0x72c2cd4aa78446 0x253c19d88fc9553 0x2a9655288789557 0x1abe35886af000d) (w 0x91a358c63d0c49 0x1fb43874aad84b2 0x2ac625e854a955f 0x2ace19c833b1069))))) (q (q (q (q (w 0x230255ac9ed06e5 0x26ea55bc8ed0446 0x1b1c39b49bb8712 0x1cde0e9859a8d8f) (w 0x15de0d885850aed 0x179a55cc7330fd1 0x179a55dc06100c6 0xf2a55ec05d00be)) (q (w 0x26b43b44abf8676 0x1d0a560c619135b 0x86414846c38d86 0x1b0e36187c09587) (w 0x28c23e0c33b10c9 0x2b162918a318a7a 0x149a217c5ad085d 0x1f0c3da4ac7828a))) (q (q (w 0x96c130828c8f6b 0x2b2e15f83709593 0xdba566c7ed0f65 0x26f413d4acf8d8e) (w 0x1ece55787b2937b 0x1d823b9c7e50ee5 0x18f449047618fca 0x2b462f58692955f)) (q (w 0x2402569ca230f79 0x128c2964ad5867e 0x2b662f5861695af 0x9f256dc7df0f41) (w 0xe6c4224a8f951e 0xc401a84ec95bb 0x2b8626183e495bf 0xac24c7c98f0ed1)))) (q (q (q (w 0x11642214ae38386 0x2b9e031844295cb 0x23f2574c1bd06c5 0x1752575c8fb0ad6) (w 0x26f430b4aed8f6a 0x2bbe10381f2937b 0x2bce1978af18652 0x1d2a40fc81f0029)) (q (w 0x1d2e1eb8007153e 0x2a7e15a82bd1541 0x2bd635183050cc9 0xcba0dbc1b70029) (w 0xb5c1c34af785ae 0x282e50581b495f3 0x2bee45583391041 0x101a2bac5850ae9))) (q (q (w 0x29042b14afd883e 0x2bfe24585669483 0x139a580c7950f89 0x10ec2944b038946) (w 0x25fc4e74b058a82 0x2c262638630960f 0x139a585c49f0a4e 0x6d2586c4ed083e)) (q (w 0x115c29346b98d72 0x3ac0b84b0f8a5a 0xb5c31c4b118aaa 0x2c562d185769627) (w 0x19ca58bc2cb0651 0x18f44c9c6a91326 0x26564ca85629633 0x2b9e2938ae70a45))))))) (q (q (q (q (q (q (w 0x198258dc3a5078d 0xf1a58ec2fb0c5a 0xdb43134a17942e 0x17ac2e84b1f8bae) (w 0xbec182837e9643 0x2c964c485669647 0x2c9e03b848302e6 0x10a594c13102e1)) (q (w 0x2cae05880ad004a 0x1e4a596c5fd0bbd 0xa9430a4b019602 0x1e2c37b81b50b66) (w 0xbc41d183d70ea6 0x1fa43468693096a 0xb5c3194b2f8f7a 0xe7c17783c69663))) (q (q (w 0x2cd61cf8b338d1e 0x2cde2d884890c25 0x29742b284811165 0x19542e34b398f1a) (w 0x2cf622085e69677 0x2cfe2b38a5508dd 0x5c250dca1b0f01 0x12043094b25964a)) (q (w 0x2d0e07c885e9683 0x2be25a2c06900cd 0x11f42b34b478482 0x2d2e10281f29693) (w 0x1e025a6c1851041 0x29f626d86a914fa 0x26525a7c7f70d51 0xd541964b518a72)))) (q (q (q (w 0x1fb43fb4b5383c6 0x1a343f5c6a90fd6 0x1d563aa83d68fef 0x169a5aac7e90d1d) (w 0x6f459d85a5006a 0x15cc31886590c12 0x26442b04b3b87be 0x1e7c2ca49918fe6)) (q (w 0x16bc240879f8c26 0x1e063ca878096af 0x277253ec0f914f9 0x1b1c3ff4b598482) (w 0x2d76354837516b7 0x1a4a5afc40909c9 0xe6c1b88ab99572 0x33c00a8147115a))) (q (q (w 0x280c41f812b0566 0x131c461863510fa 0x14b4291852f0a7a 0x29342934a038bd2) (w 0x18c431c84c70882 0x280e50185d910fa 0x16bc4c387bf0c25 0x1d1c58d47bf9176)) (q (w 0x1d243964b618f2e 0x1aa418b87ff0e5b 0x139401984e696c7 0x2d9e1ac868096cb) (w 0x1e4c3ca87ef0d25 0x29ac0c885630fdf 0x230c41f85e9115e 0x2d0c18b4b698a9a))))) (q (q (q (q (w 0xcc41ac87231156 0x171459c86810fea 0x182445781bd0322 0x2084159883f1172) (w 0x22d45b48a8709f2 0x130c2638b650c6a 0x148c297853f0a7a 0x1efa391ca0307be)) (q (w 0x19544608a870902 0x13145b285e90c76 0x1c8c2ec86311166 0x2c042b047239406) (w 0xdec12147bf8c26 0x2ce6396831a9407 0x2c2c29180631499 0x2cec3188639098e))) (q (q (w 0x22e443e87230ae6 0x29365b28b5e8e47 0x5e414980ad100d 0x22ba04dc0730136) (w 0x1ef42b08b37165e 0x1aa43f987f50f1a 0x22ec45b887b1162 0x2cee2408616965f)) (q (w 0x148a501c0611405 0xf945a1c46308b2 0x2cba391c8b90e46 0x2cbe2f488b30902) (w 0x2ae61c88ab906dd 0xfc43098ad309ad 0x26c2394ad38902 0x1ef43b585670c2e)))) (q (q (q (w 0x1df43fa87df0f1a 0x12042a684d70ef6 0x20fc29c8b2e8137 0x179c03082430286) (w 0x14a42a6887d0c52 0x1164222860108c6 0x127c1f285fd1186 0x1c8c25188b51172)) (q (w 0x1dee07c81708c53 0x1ffc3a486eb10be 0x22ac59786a90ab6 0x118c294812b0a9a) (w 0x111445983f10136 0x11942fe88c308b2 0x128c45a88bb08be 0x127c1f285e9091e))) (q (q (w 0x18a45b388b90e46 0x16b427c882109de 0x1e2c3cd85710f3e 0x13d427883d70ea6) (w 0x1724458848f0136 0xfc445b887b0c36 0x111423288b30902 0x22e424f83e508be)) (q (w 0x22ec39184a3116a 0x2b4c45946298bd2 0x18a44608a870b5e 0x17a425188b50a9a) (w 0x18a645d8723091e 0x1652375c9af0d51 0x834196477d8b5e 0x26be06683288f3f)))))) (q (q (q (q (q (w 0x195c1f286010391 0x7942d34ad3897e 0x18ca5afc5c1165f 0x14a25b3c657059a) (w 0x118c30085e71406 0x15cc24f83e508b2 0x1d3e3a783d69407 0x1842d381e70029)) (q (w 0x2b4c2f385290b82 0xf94319845908c6 0x21f424f84a91406 0x18a42b987231172) (w 0x169c01a84069407 0x16aa5b4c5a515a7 0x22ca4d4c5a51352 0xf9422f84650136))) (q (q (w 0x128c24f88b5150e 0xf9c391848f0bd2 0x18a42b98a031352 0x2d3442f409b9172) (w 0x21f400a81010c53 0x1ff452e86a88e47 0x13bc2b087930f2a 0x22cc52e8a4d0902)) (q (w 0xf9421d85230a5e 0x5fc42f47fd9172 0x1fcc3fa878d14a2 0x20fc45984810d52) (w 0x10ec291852f0a86 0x22d445c83e50a9a 0x82c2e247f38ffa 0x1d4e3a983d68ffb)))) (q (q (q (w 0x1bdc2ca878b07d6 0x7fc31881b50ad2 0x186431d86470c92 0x1e943e289870cea) (w 0x17dc3c987950fc2 0x12042d787bf0ac2 0x1f8621d85228f27 0xbec3324a038a5e)) (q (w 0x17ea528c6310c72 0x1f743374b4d84aa 0x26464c886a88fbb 0x159a5b5c18b10bd) (w 0x51c2964a5794ae 0x2dbe2868a4c96db 0x22b25adcb5b0d51 0x864095837b16ba))) (q (q (w 0x2dc615985e30a5a 0x1f0c5b9c7fb0d51 0x22cc1f8895d0eda 0x195431a8b710862) (w 0x26c5b788b50a9a 0xc5a5b7c7f31176 0x263c4c34b7181f2 0x17d43df498f92ba)) (q (w 0x2dd606f84cc8f7f 0xdc25b0cb610ac5 0x1df445d4b7796b6 0x1e4c24087be96f3) (w 0x1a144cd47938b5e 0x22cc1f8879316ae 0x22ec45b887b1162 0x22d454386310ad2))))) (q (q (q (q (w 0x2cfa3c9cb6f1182 0xfc4240883f0322 0x22bc21888b302aa 0x133429185270d4e) (w 0x26c3c988c30a7a 0x1fcc45a8a871176 0x2a1c4c7479396de 0x148c21888b307e2)) (q (w 0x1fcc3c9863b098e 0x22d445d8b6f1182 0x257452d87a08f27 0x22cc1f887a196f2) (w 0x18c429185690862 0x22d43c984c50986 0x2dbc46087f31176 0x217c0c28b248f27))) (q (q (w 0x1e841f384ed01c6 0x149c41084310256 0x13bc261897f0a46 0x22e44598a4d0902) (w 0x1e4c5b788c107be 0x1e8631885690fe6 0x1e4c3d084c51499 0x25723c9ca5d0fe6)) (q (w 0x16b433747a187e2 0x1efe4608b69150e 0x139c5b280cb0029 0x1da43fa87db0f7e) (w 0x10c443e88b312ba 0x19445c89a907ce 0x18c431d84c50caa 0x15cc2ef8a4f0c72)))) (q (q (q (w 0xf923b4c7930136 0x22e43b487bf8876 0x26c3c985730bbe 0x1e4e03b81728ed3) (w 0x13ac3b683e708e5 0x29fc3fd80e30f86 0x31453a476d8d52 0x15d60d885748fe7)) (q (w 0x7c2170c1af05c1 0x162c33041f18356 0x198e2c586628cc3 0xb7a2bcc1b10af1) (w 0x6b412142df835e 0x91e0d682468487 0x7d2122c1ad0489 0x6bc16e41f58356))) (q (q (w 0x1fd62c589e285bb 0x181a332c58b0cc9 0x161c2e246078b12 0x171e2c385c68b8b) (w 0x180a304c5890c11 0x162430246038b12 0x1fee0d789ea8c0b 0x2c7243ec1ad1559)) (q (w 0x131c57a498f8b16 0x8ae0d2822a9337 0xff2327c5830c9d 0xf3c21c43fd879a) (w 0x10de1e784368873 0x16f2116c1a50459 0x160c32845bd8afe 0x19362c1864c8ca3)))))))) (q (q (q (q (q (q (q (w 0xb12163c1a7058d 0x68c0eb42c5834e 0x125e1e8849683af 0x8a224ac3d10929) (w 0x68c0ed4229834a 0x7660d181d883b7 0xfe21fdc3cd07f5 0x6a42b743f9879a)) (q (w 0x15b60d4856c8adf 0x2d4a2b8c1a90ae1 0x69c38d49e38206 0x27ae4518a708e37) (w 0x2cfa52dc1a51545 0x155c5934a718a9e 0x2a8e2a88b2494eb 0x1a37cc1b90df1))) (q (q (w 0x1af400346bb8d76 0x1ace35980068d7b 0x1a35ac6b5000d 0x1bbc0da40078d6e) (w 0x1bbe37881b48d6f 0x6d2378c6f30369 0x1bdc0da46f38dea 0xbce39082f2836b)) (q (w 0xf5a37ac74d07ad 0x1d7c20d43d78ea2 0x1aa63ff86a88837 0x106a179c7ed05e5) (w 0x1f0c368441b8fbe 0x1b7e3ca86de8da3 0x1e6236ac7490da9 0x1f943ab46f78fca)))) (q (q (q (w 0x1bee3f286fa8e43 0x1c12381c7e50e05 0x1f9c3b147058fce 0x1ace3f386b28e93) (w 0x1bd2377c7e70ddd 0x1f6435a46f58fce 0x1bc63ec86f08d6b 0x1a3a6c7d90e9d)) (q (w 0x1eec37940078f76 0xf5e3dd83d68de7 0x1d6a376c78b0dd9 0x1e2c3bb474f8f16) (w 0x1aee3c586ba8ea3 0x1b723a9c78b0ea5 0x1cec38046dd8e76 0x1c2e39d870a8e03))) (q (q (w 0x5235ec73b0d79 0x6ec00a41ab8356 0x6c60d880148377 0x520d0c1a10029) (w 0x6bc00a41ad835a 0x6e60dc8014835f 0x5239dc88b0029 0x217400a4757912e)) (q (w 0x1d7e44d80148eb7 0x523b1c8a10029 0x229400a4777907a 0x3600681c8802b) (w 0x722008c0110391 0xf4c2b740138026 0x15b61e9856c8393 0x7222b7c3d30ae1))))) (q (q (q (q (w 0x15f42b641c98afa 0x15be2be856e8adb 0x263a2b8c5850af1 0x162c4cd4579897e) (w 0x1dee2aa877a8f17 0x29f23cac18914e9 0x290c4ea47998aaa 0x1f0e34286128f77)) (q (w 0x1fea3ecc1ef05b9 0xef433847df863e 0x28d43ed86150d1e 0x2dcc5a7898d1506) (w 0x9e01381f28fcb 0x1f9e008800d035d 0x282a3f6c38f078d 0x16dc50547ff8826))) (q (q (w 0x184122483d8b6a 0x2c0668af290bb 0xe0412d82449117 0x225e00780d1070e) (w 0x185a44dc98d0e79 0x1b0c30b48a18dd6 0x263e35d871e914b 0x18e24cdc4bd1611)) (q (w 0x5ca4eac633097e 0x29d623a8a4394b2 0x22f459087b516e5 0x3dc07886bc94fb) (w 0xe8c35f4aad82ea 0xfcc1f4874a95e7 0xe4436183c895eb 0x229645283c89613)))) (q (q (q (w 0x19d258ec89b0795 0x1de24bdc3cb12f6 0x72c2d44b258d7a 0x12145218470964f) (w 0x87c5054a4380ee 0x6060c08a42967f 0x22825a9c2b3134d 0x50c45648a18bd6)) (q (w 0x2c6c1e3883f0722 0x2d5e24785269637 0x2de626c8b6f8256 0x13b25bdc4b91415) (w 0x1ba40b84b7d880a 0x1d1c1e34b7f9386 0x226e44d83c69703 0x18225c1c17110bd))) (q (q (w 0x2e1e2f38b8584be 0x13625c4c0e309d5 0xb40d54b8b81da 0x272e15989ca971b) (w 0x29ca5c7c7530f59 0x2e462738b650192 0x149c064806314e5 0x2e4e2738b650a46)) (q (w 0x17d45054b958932 0x1bac3094b978bee 0x2e6e2f586129733 0x10c45cec12b0a51) (w 0x123c2188522973f 0x28743b784dd08de 0x139a5d0c7f91386 0x1b0c30c4ba3891e)))))) (q (q (q (q (q (w 0x34c4454ba58796 0x2e9e01784ec9117 0x26425d4c01d07f9 0x15241f249918902) (w 0x15a431345498a8e 0x196424d8b749757 0x11bc3ac8ba8975b 0x14142ac86f508e2)) (q (w 0x2ec60ca83c6975f 0x6d25d9c5eb0d19 0xffc2d24bb583f2 0x2ee63a8879a976f) (w 0x2ea62388ba908dd 0x22ba4e7c405139d 0x15cc5284bbb96d6 0x2efe2b985de977b))) (q (q (w 0x2f0633a82ef0c9d 0x2f0e32c849b0c61 0x13aa5e0cbc10cdd 0xffc2d44bc5820e) (w 0x2f2632d8632978f 0x2f2e225844908dd 0x11bc02680190d79 0x2e424b4bcd88e6)) (q (w 0x1de25e7c4d709b6 0x136c05c8497179a 0x261442f4bd189ae 0x11f41f48bd097a7) (w 0x1da420583d697ab 0x135c5e7848f0eea 0x2f5e45f88b1116e 0x22e41f2849f0ed1)))) (q (q (q (w 0x1d343c3853a97b3 0x27e45e988ae8f0f 0x2a1c5e9c4811386 0x188405f8494950f) (w 0x25fc5c84bdb8c46 0x148c29384410876 0x5045394bdd9172 0x2f7e2918529094a)) (q (w 0x10e25f0c10509d9 0x2f8e239846f009a 0x25fc5f2c45b0151 0x39401488210336) (w 0x1f407186bd09da 0x1d540b9817100e6 0x22e423b847d0aba 0x14d443d88b1116e))) (q (q (w 0x5c29c883f0a62 0xf9c5f0882097cf 0x2f9c2b3846f030a 0x29cc5c88795100e) (w 0x4ac031813d10be 0x128c29185270862 0x1e5629c883f0a5e 0x18a639181050c51)) (q (w 0x2c1a391c10b16f9 0x11041f28a7307fe 0x2f7a403c8b90876 0x22ec5d78431139e) (w 0x13fc26788b1116e 0x14bc27785091042 0x2c1c2528a7296fb 0x110421d88b917ba))))) (q (q (q (q (w 0x2e440828bde9723 0x22f45f183e709d6 0x1d942ac8b7d0ad6 0x13fc45888b70e9a) (w 0x13bc28488210a0a 0x14e441f85350a5e 0x270c3e6876f17b6 0x18f451c87730ff2)) (q (w 0x133c45888b70a6a 0xff25bec4ff0a0a 0x1d9421c8be30002 0x1bd43a68baf0eb2) (w 0x62ac84ff0a0a 0x20fc1f38b0717bd 0x422285371796 0x17245ee84a5100e))) (q (q (w 0x133c45888b71172 0x22ec5ca85091042 0x2e0a000c52f09de 0x173c5ae480781c6) (w 0x2dfc5e682c30c4e 0x29cc0a3885f115a 0x201c27583e7080a 0x14a424784a50256)) (q (w 0x1d545d784310a46 0x14bc43d88b1116e 0x13fc28284ef099e 0x1aa44da85590ab6) (w 0x270c3b787f90f9a 0xaec11448079176 0x92c3128705036a 0x16ec3ac874f0096)))) (q (q (q (w 0x2ea42ea848f0cd2 0x2b9c309861708e2 0x201c22284510892 0x21ec45b8001117a) (w 0x1f342ac8505099e 0x1dbc5a78acd0ff2 0x2f4c5b98a831386 0x62978a871182)) (q (w 0x184c30c84511699 0x22dc2e487058b5e 0x13aa403c8c11162 0x11242e848ad87ce) (w 0x17bc5da4b4d88a2 0x19a42cb86130c32 0x28e43b98bdb0c82 0x22f42b58b4d0ea6))) (q (q (w 0x2b345418001100e 0x2d3c5b98adb0f9a 0x22c445b8b7d0ff2 0x141454384cf10f6) (w 0x23045e9855909fe 0x201e2518b928003 0x13bc4038001117d 0x62978a8717a6)) (q (w 0x2f623d7c6bf0f5d 0x2fc5924a878876 0x2df6310862317b6 0x270c4fc8bbb0ac9) (w 0x2eca000c4810002 0x50456b4b838c7a 0x51c22085289727 0x1fce3f98124975f))))))) (q (q (q (q (q (q (w 0x26c12f83d90c11 0x2ed62b98bbf0bce 0x2eee2d584210b4d 0x2f4e31a86a30701) (w 0xe0234fc69f0701 0xc143324bdd8286 0x2f9e20284ea97c3 0xe0c5f4c2f705bd)) (q (w 0x12045384beb870e 0x1c9e393817094e3 0x9045f6c13f0705 0x14a406884aa97df) (w 0x324067832897e3 0x2fd61f385a497e7 0x1a425fbc39112e1 0x34c44b4bf98cd6))) (q (q (w 0x2fee4be88ba912f 0x2e8a5fec5f50c25 0x10c42944ba381c6 0x3006221852897ff) (w 0x1f5a601c2d7064d 0x14fc1f24c058d7e 0x118c5c24c078a86 0x8aa5c2c5df0bce)) (q (w 0x28e2378c6f10e0e 0x1124604cbe30ec2 0x12043d084f507e2 0xb0c3124c0b8966) (w 0x1b1636289c2981b 0x14d45c7cb8f0b79 0x159c10084170a62 0x27e430986170aca)))) (q (q (q (w 0x303e5b989c31506 0x1592608c9ad0c2d 0x1fbe29c839b0fde 0x169c2d2803503e1) (w 0xcb417a82e09827 0xcc41e54c15865e 0x30663558000982f 0x306e24980f109b9)) (q (w 0x1436288850d07c9 0x5b42b38c0b0ac9 0x17241f88ba108e6 0x270c4fc8b7313fa) (w 0xb043574ba18902 0x1a144558a390c4a 0x159c2b2810b0a02 0x123c252862914e6))) (q (q (w 0x2e4427284eb1042 0xf9c1fa83eb00fa 0x20840c2856687eb 0x90a314c51509de) (w 0x177c2f3860100c2 0x2f8c268862094e7 0x28e437b87610ada 0x159427884f50d0a)) (q (w 0x27f44fc85f5130a 0x2dcc4e18c0f0f9a 0x13460c584810ff2 0xf941f385bf0b49) (w 0x177c218843b12ba 0x2e442b48b7c9723 0x20c2b285310d0a 0x27f44fc85e900fa))))) (q (q (q (q (w 0x270c607876d0f9a 0x163433387f916e6 0x16fc5db46858902 0x2df60858be68edb) (w 0x22dc45c8b950d09 0x217c45f887b1162 0xf22342c8b50002 0x2f7c0da8a6b0546)) (q (w 0x39c03e81ef0d76 0xd1457d834101ca 0x2c6c0b881730b52 0x1d1c4da84df0256) (w 0x20843cb85230a52 0x143428a89850876 0x22d434284ef0cf2 0x22bc240818b09a2))) (q (q (w 0x21ec45888b71172 0x172442f88bf0cce 0x1346000858d1186 0x1a1629884f10ac1) (w 0x20862d2841f16d1 0x22e628c851707c9 0x29ae45888b71741 0x110423883f508dd)) (q (w 0x21ec45888b70862 0x16cc15186be87eb 0x2cd430986170eaa 0x21ec45888b7166e) (w 0x17a41fa85de95f7 0x1594298853515f6 0x1f3446188af0316 0x27f45a78a350ff2)))) (q (q (q (w 0x270c4fc8b731506 0x120445f86a90e8e 0x29ac45a84810c52 0x27e42bb885f0002) (w 0xfd626888bb1386 0x1346261845d12c5 0x1594314c18b115d 0x14bc24089c313f2)) (q (w 0x148a1fac85f07ea 0x17f41f2496397e2 0xfd660c83f494d7 0x22c445b8629181d) (w 0xf1a314c58d0cce 0x8045c74b1b8722 0x184c30b8417166b 0x2e5609e85269723))) (q (q (w 0x230c24085eb0c51 0xe441e446298002 0x18a631488bc9743 0x8a432282bb0c45) (w 0x21ec45b870b0d7e 0x14c4321868c976f 0x92c2d98bb70eaa 0x2cdc2e986130c2e)) (q (w 0x12042f584350866 0x15ac45888b714fa 0x1f344c687e90f7a 0x22f45a78acd0ff2) (w 0x22fc46186291176 0x435583f510be 0x18a621d8b2c87eb 0xdfc1c180cf05bd)))))) (q (q (q (q (q (w 0x2cb6307869294fb 0x1f404186bd0ecd 0xfc460d847317c6 0x1adc3818228976f) (w 0x1fe43e6862097bf 0x303e2d685a497e3 0x198a60cc2d5065d 0xf40934c1d860a)) (q (w 0x1862610c35d183f 0x15a42f04b099612 0x208426f87689847 0x30964be8573083e) (w 0x309e16b823706fd 0x2a1e2df8a871769 0x175a5dac4a90c71 0x3a40b84c2986d6))) (q (q (w 0x40c0f7832c9857 0x30be22e83e4985b 0xe025cec52f1739 0x1e544c84c3185ae) (w 0x270c3c686e90ede 0x1e561fa84ef131a 0x1e8c2ca85690bbd 0x22ec1f884d70efe)) (q (w 0x2f64247843b177e 0x2e6a04dc7690136 0x26343de87698902 0x16b4215809b117a) (w 0x1e5445a83f509de 0x1e042988bd08137 0xfc44e189910ede 0x21ec458877f8902)))) (q (q (q (w 0x309445d84ef0c36 0x1e5445a83f50136 0x195c16886348137 0x14d45ea8b3497b3) (w 0x1dfc4c886850c2e 0x1e3424085eb0ed2 0x1e043b7898d0f7a 0x26c45e8b359386)) (q (w 0x22dc4618795116a 0x186c333887b1162 0x1aac277800107ea 0x2dac2b2409b8002) (w 0x26343c688af0902 0xf9c1f88bfa8f2b 0x22ec605877e96d7 0x22dc3b488bd150e))) (q (q (w 0x230c30d887b1162 0x270c3b7898d0f7a 0x1e542978807116a 0x16b404d83f50002) (w 0x1d9427a874c8eff 0x17245b58be317ae 0x22ee30d88b1116e 0x2e442ad8afb115d)) (q (w 0x22ec45e85eb166a 0x21ec45888b70902 0x1ef439e861b0cce 0x1e043b7898d0fd2) (w 0x230c29a85311386 0x1e542978807116a 0x1dfc04d83f50002 0xfd603680a68137))))) (q (q (q (q (w 0x600086ab0135 0x1c6204dc25f0485 0xba432847198dde 0x2e2a174c6210c4e) (w 0xcc4340462189f2 0x2ab23cac63b0eff 0x14a2403c173025e 0xadc311487b980e)) (q (w 0x15e435348b18c8a 0x36e06d80d4916f 0x1afa45dc63d0d21 0x165a45ec2a3054a) (w 0x5d2461c5b7039e 0xb9438d4a8781f2 0x1d4c3ea864c95f7 0x115e22b8ae0966b))) (q (q (w 0x2dae17884b51669 0x139a5c5c147168d 0x18c25c8c4a70212 0x2dac3464bd58caa) (w 0x5142964b6b8d26 0x127c3184bd78952 0xf641ef851a97f7 0x302e17b82dc8a37)) (q (w 0x1f52612c2db070d 0x2c042b347d58ea6 0x89c2eb4c338c26 0x30de2548b94986b) (w 0x30e62d2842b1351 0x1f3a3eec7dd0acd 0xd0c35f47cf8f02 0x19d430883ca9877)))) (q (q (q (w 0x27e44bc873d0ace 0x30f64e187f9131a 0x2bfc61fcb010c31 0x16bc30c4aff8916) (w 0x310e4ee83809883 0xdca000c0011165 0x30fc2b348b38d8e 0x10ac10885c6987f)) (q (w 0x19243238b96988b 0x26a62b989a8988f 0x312601880cd0355 0x8f414781ed0ae9) (w 0x1adc381822c9897 0x210429c88da989b 0x314611d8382989f 0x94c22784b705d9))) (q (q (w 0x5460a9815103fe 0x2d820a9c18b10c1 0x14e452042538a72 0xd2446c42ed874a) (w 0x13bc1f38a56889f 0x12de2a784e709da 0x179a52bc23d070d 0xe6c3494b618ae6)) (q (w 0x16e42dd8b9698a7 0x315e3618ad898ab 0x1af262cc0871195 0xf1a62dc133026a) (w 0x1a4262ec343073e 0xe7c1e3869185de 0xa5414c86b698bf 0xe2c1a083c698c3))))))))) (q (q (q (q (q (q (q (q (w 0xa5414c81b498c7 0xe0c17b838698cb 0x4c008888098cf 0x50c1c14c6991a2) (w 0x31b609e81ba98d7 0x18c2634c00d18d1 0xa3a637c4c50976 0x8f41c14c71811e)) (q (w 0x31d62b98c6e98e7 0xa4258ac61b1629 0x148a43ec28f10fa 0x288263bc52901a2) (w 0x7842d34a2181d6 0x31ee297856298f3 0x11c24b3c9670b2d 0x1f545e04c7d94aa))) (q (q (w 0x2f064688c688fab 0x31a61d9813b02c1 0x25ee14f85af12f5 0x266633a89990b31) (w 0x2e1a63fc4811195 0xf925c3cbbf0ae6 0x15cc63a88210856 0xb4432b86329903)) (q (w 0x32160f0828a9907 0x321e1c180cf06fd 0x20e20c7c18f1071 0x2b6c2cb4c898736) (w 0x323615f86229917 0x323e2728c4909d5 0x32461f284c30a4d 0xeea55acab50791)))) (q (q (q (w 0x32561308c9385ee 0x30ba64bc0cb035d 0x30be2968529097a 0xb7264cc1bd048d) (w 0x326e31c863105f6 0x102264ec5f30d1d 0x13b42738c9f883e 0x18e2651c4a51943)) (q (w 0xbec31c4ca58946 0x2a82653c4a30c62 0xb7431c4ca9849a 0x2faa655c4a3194e) (w 0x2c3c6484cad8476 0xa9c62b8ba09923 0x32be0f5832c98af 0x32c60d681ab0521))) (q (q (w 0x16942d5820b03e1 0x32ce231860883e3 0x26e2f3809b0bbd 0xf9265ac42b0b51) (w 0xb841944cb787fe 0x30540f981bf040e 0x32ee38186b69973 0x9e265ec7cb0c49)) (q (w 0xafc18a4cbf8e2e 0x1c3638682789983 0xf4e1e9857d1541 0x330e215842109d5) (w 0x1a0260ec6a31839 0xbc64f45c58b8a 0x182264fc4ed09ce 0x13bc4564cc584d2))))) (q (q (q (q (w 0xb401785aa915b 0x332631e8670998f 0x13b427383ff1921 0x332e1ff84ea9923) (w 0x14a2666c2e71415 0xcc2d54ccf8a8a 0x12ac25e852899a3 0x12f42554cd396da)) (q (w 0x14b42318ab099ab 0x18d266bc5e30a52 0xe541b74cd9819a 0x15ac3114cdb856a) (w 0x337e3298b3099bb 0x33862f084590bcd 0x338e03c80871009 0x338c4348075101d))) (q (q (w 0x297652e800099cb 0x203a673c3f108e5 0x121430c4ce98902 0x30ce2408c3299d7) (w 0x159a676c08714fd 0x136263ec48118fa 0x6244064cef81f2 0x4c44244cf190ca)) (q (w 0x18c2679c8df10d2 0x12042384cf58946 0x33e614f88f299ef 0x33ee30986150902) (w 0x33f61bd85210bcd 0x33842f08cc50705 0x2b3e56786a8998b 0x21c4324cff8722)))) (q (q (q (w 0x33f46624d0191e6 0x33f635586330c62 0x10c42f48c1112b9 0x304624085e70bc2) (w 0x340e11486bb0e11 0x2394008800d1109 0x6b40d5828a9a0b 0x42683c011001a)) (q (w 0x21bc0064d0990de 0x342c684875a9a17 0x342e02d80909a13 0xa34145805b1719) (w 0x34160098d04971b 0x341a686cc871719 0x34341c14d078026 0x341c687c22f1a1b))) (q (q (w 0x5145c64d1190de 0x345613086f89a27 0x342643780131a11 0x3468bc0131111) (w 0x346647c822f0476 0x23e400680111a2d 0x7a4081832e9a2f 0x18cc4ea87f49a37)) (q (w 0x34765dd84068feb 0x23d268fc5730b55 0x169a690c8fb07e2 0xbf41bf4d238ae6) (w 0x834103828a9a4b 0x34a61f385aa9a4f 0x21f2695c3b114f9 0x1782696c2910466)))))) (q (q (q (q (q (w 0x34c61198d2f8bfe 0x34ce1178ac90705 0x206a692c2f51a49 0x72269ac8570a12) (w 0x129c6504d378f3a 0x14b458784429a73 0x34f60f4832e9a77 0x232a69fcaaf1239)) (q (w 0x15ac4694d4187e2 0x35161d6837e9a87 0x2da26a3c23d0bcd 0xe026a4c3dd0b0e) (w 0x352e0a2852d01a6 0xa3a6a6c5eb10e5 0x31c26a7ccc703da 0x6b46848d5183be))) (q (q (w 0x6aa6a9c22f0476 0xa34145808f011a 0x2343ad4d539aa6 0x23c1444d55811e) (w 0x356615681df1aaf 0x356e0158031051d 0x34426aec25f1a11 0x9a413281bd0386)) (q (w 0xbac22587fe9a23 0x1a34309825103fe 0x14a23ffc6150d1e 0x35862208d5f8282) (w 0x358e29785391072 0x35962f080650bbd 0x91a6b3c4810ac9 0x349c6b4c28f00ba)))) (q (q (q (w 0x35ae1068207037a 0xa7c6b6c5af0c29 0x35c601f81209adf 0x28a626b8a2908dd) (w 0x522635c3b318d5 0x1c5c3c14d7380c6 0x35d60a185268f07 0x171a5ccc5eb1731)) (q (w 0x19fc1098d778856 0x35ee11185d29af3 0x35f6215841f12f9 0x78416e800f0135) (w 0x195c5ac8d0903ca 0x35fe2b986310c72 0x101a6c0c5c10b4d 0x7845dd8d839922))) (q (q (w 0x15cc4378d090486 0x10846c14d8580ca 0x36140de82331826 0xb4c16c80cf0196) (w 0x15cc437800b01a6 0x361e109832c9b0b 0xdbc0b2c1651911 0x2d3c5ae87350256)) (q (w 0x361c684825d04b6 0x132c32c82dd10f2 0x266c24f86310cba 0x2da4509843b07ca) (w 0x101420180350066 0x21bc4318d850eb6 0xacc03282190ae6 0x10ec58583e48997))))) (q (q (q (q (w 0xdec201857310de 0x132e03284cb13ba 0x322620284a70eb5 0x1efc20184a90eb5) (w 0x194265863913aa 0x1d6a265c57310de 0x9f26c2c4a90882 0x1a545284d8793fe)) (q (w 0xf6c2018d850c62 0x15cc26585e110de 0x33c0658d828d2b 0x6f42e34d838016) (w 0x1d6c202860916d2 0x127c31886591b06 0xf944ea85e10882 0x21bc2658ce10d2a))) (q (q (w 0x2f0c5c344cb8ae6 0x294234ac57307be 0x21bc644869514d6 0x1a562658bbf0ae6) (w 0x127c31886590c11 0x13ec3a6465987be 0x2f8c26b876509e6 0x184c3de8a531446)) (q (w 0x123c0558805090a 0x17f42e38a510422 0xf94222846508be 0x16b466380290cb2) (w 0x21ac5098b69080e 0x1724436886710de 0x17a443b886907ce 0x132c2f38bbf04be)))) (q (q (q (w 0x18434a45fd8ae6 0x132c2f385fd15ae 0xa4c05545fd8ae6 0x196613f827919ca) (w 0x2014671848308e5 0x1c4c32c46958156 0x2af411f805710be 0x107426585e70432)) (q (w 0x72c1ff8a130846 0x1d362b985fd1776 0x294406786a10a55 0x1d6c25486310c72) (w 0x17f41ed84030e9a 0x15cc43784cb177e 0x100c6c28b868997 0x17046ae45fd87b2))) (q (q (w 0x1efc5b48ce1177e 0x21bc64485fd07ca 0x132c32b86550ae6 0x169c01a8d7e8bfb) (w 0x2efc12f8d090b82 0x90a350c4cb0ae6 0x169c01a81e116b2 0x132c2b98d090b82)) (q (w 0xd416c875a8e9b 0x1a82433c5a71826 0x21bc1f28ce10876 0x15cc26586570caa) (w 0x1a3c29781648d43 0x9ac13487e90d1a 0x8cc2f0898d0bd2 0x5962b981bd10ce))))))) (q (q (q (q (q (q (w 0x5943a686090bc1 0x277406780c510c6 0xffc2018a130eb6 0x18e435083d90b7e) (w 0x15cc31d86570bfa 0x20720b2c8790996 0x270c09287810c42 0xbd417c88610cf2)) (q (w 0x18c42478633059a 0x19ec19645fd8ae6 0x18cc06982dd0d43 0x1d362b98b690c62) (w 0x34243a6823719f9 0xcc5b485c10bfa 0x1d6c20180350052 0x3224069886b1426))) (q (q (w 0x15cc0b286310c66 0x8e459e41658996 0x15cc26586ab02ca 0x2d6455c88628bfb) (w 0x17a46708d630432 0x17f46b2860910ca 0x2443c85730566 0x17f626586ab02ca)) (q (w 0x82434a89ff0cb1 0x3424545885f040a 0x86412f823f00ae 0x179a32cc1cb10d2) (w 0x1aac0b280091b0a 0x15cc2fe86390996 0xf9c54a86588d2b 0x169c0328bbf157a)))) (q (q (q (w 0x1a5411c8d090b82 0x18cc32b86ab02ca 0x5962b984cb0bfa 0x196c2e383d9170d) (w 0xb3431986570997 0x8fc11c81f11a12 0x16ac105800900ca 0x8e60b2897d0ae6)) (q (w 0x90c06981ed0eb5 0x195c64186310c66 0x1d6c0f682428bfb 0x18c431980d305a2) (w 0x34242fe84cb0cb3 0x16ac105825f0bb6 0x8e40b2897d0ae6 0x90c29083808997))) (q (q (w 0x294418284cb177e 0xbec32d886f0cba 0x8e40e185fd0cb2 0x1a562b981650b56) (w 0x1a543a6c1ed1b09 0x196432e865b14a2 0x16ac43781c30bfa 0x2efc11c81650ae6)) (q (w 0x1f643ad45fd8996 0x1efa32ec0d30cb3 0x18cc4ea86650b7e 0x2efc11c886f0cba) (w 0x342434182370996 0x15cc2d5820b0bfa 0x7c2265c16512fa 0x16ac32c800b05b2))))) (q (q (q (q (w 0x8e41198bb50cb3 0x82c2fe8d09046e 0x5944be85730b56 0x1ef467588688cbb) (w 0x201415082791302 0x10b43ad8cc70156 0x194c2e3865d084e 0x18cc31c84cb10f2)) (q (w 0x8cc11b885f0cb2 0x17f4684825904ba 0x72c2d682190472 0x25f42b985ab0416) (w 0x1f5c327423982ca 0x19c414b86bf0a06 0x1f6c30a89e70cea 0xc543948a151506))) (q (q (w 0xc4092881d067e 0x21b442d826f03e2 0xcfe43085ab0396 0xbe419f874d10bd) (w 0x18cc15982cd05ea 0x10b4171865b0c62 0x21dc2e38c391a12 0x21bc34186ab0bfe)) (q (w 0x16ac10585ad0c36 0x17a42f3816512fa 0xcfe2b982390bc2 0x70c0f58d1105b9) (w 0x33941508a8e8997 0x196455e80ab100a 0x16ac0e5897d0b5a 0x8e42f085e902ca)))) (q (q (q (w 0x32ea281c85f0ae6 0x12c1168335067a 0x1cb413c827d062a 0xa8430a87c70e2e) (w 0x7c466380ab100a 0x140c1b282d710c2 0x18cc15984cb10be 0xf6c213842d0cca)) (q (w 0x21b442d88770b8e 0x82c0e585ad0b92 0x17a40b2897d0b56 0x9ac13282490386) (w 0x178419f8ce10c12 0x2fea19fc5730472 0xcfc2df83e50caa 0x33840b2897d10de))) (q (q (w 0x26a219fc5730472 0xf92265c3db0caa 0x17fc2658a510b7e 0x34c16986311a12) (w 0x25f42d5820b10de 0x8e467085e102ca 0x1992169c33f0ae6 0x182219fcd090bfe)) (q (w 0x16fc19f81c30cb6 0xb4c31989d507ca 0x82c11c85e119c2 0x15cc0b2897d0b56) (w 0xce458e416590de 0x267c5b94239832a 0x13e441a42d38ad6 0x1424415433f89ee)))))) (q (q (q (q (q (w 0x140e284881c8997 0xcfe19f84cb1259 0x132e41484f91225 0x1a3a2fec0d109cd) (w 0x108452646598d92 0x174145465d89ca 0xc9c06582e08d2b 0x41c43546c9865a)) (q (w 0x1a5634a828e8e9b 0xa3a3dfc16510e9 0x30aa105c2110416 0x8ec64b417b82f6) (w 0x149a3ecc3810706 0xfa45c7485f8a5e 0x76a433c57f079a 0x1eac37d86f5000a))) (q (q (w 0x15fc0fe85bd0f52 0x62c0cb8804800b 0x267e4d089868f53 0x4a24d0c05900e1) (w 0x22e41ad89a981ba 0x29ae2638c1c9447 0x33c23fec5870ff9 0x4c3f347a98f52)) (q (w 0x2a2e2aa8cee8fcf 0x2eb2547c10b1a79 0x155c3c94ab98a1e 0x1a162a686848f27) (w 0x2a1a5acc5551835 0x15444e14a878aaa 0x2eb62a78c32971f 0x29421e9c1a907a5)))) (q (q (q (w 0x160c59a4a5194ee 0x2fee0d28d02966b 0x219a176c19105d9 0x71c511486787e2) (w 0x290e2ab8a429447 0x31525cbc581172d 0x16046234c1b8afe 0x20f62bf883c983b)) (q (w 0x28a2510c5551441 0x15545564a298aa6 0x2ede2ab8bb6955b 0x24e04980090129) (w 0x188204ac5471571 0x153c67b454d8a9a 0x2ae62a78d668c43 0x32b2615c54f18f9))) (q (q (w 0x153c4c84c33801e 0x6062ab81809323 0x25c2623c5531319 0x1b3c0454c55871e) (w 0x2394682408b8d6a 0x275433286328d9f 0x2e9e0158ba693ab 0x52263ec1e91829)) (q (w 0x2b4a644c0090016 0x282a569c97d0ae6 0x15ac2cb4cad84ae 0x282e2f68a0a99c7) (w 0x2122677c02303ad 0x91a678c8030906 0x33de145869504be 0x252a67ec3f10b31))))) (q (q (q (q (w 0xca2681c92107e2 0xfc44344d0585ee 0x1e3c51a8ad09a23 0x345c11881b88f1f) (w 0x174a118c2cd05b2 0x2e3269ec9030bd6 0x2eec2e34d5d80c2 0xf9c52f4d638b4e)) (q (w 0x12042394d678b5a 0x360e24088689aff 0x36164a585af12ad 0x90a6c4c62f0aed) (w 0x362e2f085df00ca 0x325a3d7c7af0b79 0xb342b84d8d8066 0x178467086089b1f))) (q (q (w 0x251c2d789529b23 0x25142d7894e9b27 0x365e0098cb09b2b 0x3400880130029) (w 0x34742d54d99927e 0x15c4317852c9a3b 0x24ac31e892e9b37 0x367e11e8d0c9b3b)) (q (w 0xe026d0c1dd0649 0x21741c04da38192 0x3696083832890bb 0x1fd23a6c74d1039) (w 0x7942ba47f585ae 0x369e16b8c0313aa 0x6c204fc6d3013d 0x161400680110026)))) (q (q (q (w 0x36a616487e68da7 0x446d5c0130355 0x12fe25f86629b5b 0x36be029824d17bd) (w 0x1ce26d8c0771195 0x16bc33847398de6 0xaa638c82a89b67 0x2d9238cc1ed0aed)) (q (w 0x4b435e4db58946 0x1e3c55c412d825e 0x39e07386bc825f 0xe1a3c7c1430a51) (w 0x11045b64db7828e 0x36a41d783829b73 0x23c1484dbb870e 0x36fe06483869b7b))) (q (q (w 0xb5c60180310651 0x78c6d483289b83 0x22f43aa4dc38062 0x371e35588789b8b) (w 0x1d6a6e4c08f0eb5 0x372e01580c900b6 0x139c276841f15c1 0x37361c4837e95c3)) (q (w 0xcb26e7c4050b51 0x18926e8c02d0056 0xb2433147cf8f9e 0x16c564466385ae) (w 0x7a41484ac9870e 0x2b26564837e9ba7 0x20726eacabd0f71 0x9942f04dd7820e)))))))) (q (q (q (q (q (q (q (w 0xa844024dd99b22 0x377624288689bb7 0x358a4cec99d0c31 0x10c42964ddf8422) (w 0x378e08483289bc3 0x217a6f2c1eb064d 0x7946d44de7891e 0x22ea6f4c329065a)) (q (w 0x16bc2cb47eb8fd6 0x1fae54a87ea9177 0x2f426f5c10b0659 0x5944394bd187e2) (w 0x13ec337416590ea 0xc5a60dcb971836 0x19643114ded857e 0x349469386d28cb3))) (q (q (w 0xd4c1ab86d29bdf 0xe4415f86589be3 0x37a46c683268cb3 0x7942d385ab0426) (w 0x37ce1d683809b1b 0x37d6030806515ad 0x6b26fbc22f190d 0x55a6fcc013001a)) (q (w 0x245c0098011001a 0x24640e988ca9bf7 0x25b64b685969bfb 0x20aa6ffc2cb064d) (w 0x2332700c0f901d2 0x3806700882301d6 0x44009800d0ebd 0x27fc2384e039266)))) (q (q (q (w 0x32fc35449ff84f6 0x23640e989489c0b 0x2c3c57085269c0f 0x10ac5064e098946) (w 0x10945064e0b8842 0x167432e4e0d883a 0xf9422b899b141a 0x149c5878ad71c16)) (q (w 0x21c4c5465d8946 0x155c53a4e0b9572 0x383e07c831894eb 0x9f413c804b1951) (w 0x5ee098817a9c23 0xe1a709c0f91449 0x51c12085e71b12 0x259c1e24d8996da))) (q (q (w 0x38561688bc892cf 0x2c4a697c2371a5d 0x2f5c25483870bba 0x19dc5984e17828a) (w 0x2b7c3dc4e198fea 0xf2256fc4a3174e 0x60c1e34e1b853e 0xaf418d4e1d8672)) (q (w 0xdc4027822a9c3f 0x33641944e2186de 0x325c66c4e2385b2 0x1196232860899b3) (w 0x160c0fd82ef0369 0x40408281ac9c4b 0x29ee0438a7a9c4f 0x35ea714c20d055d))))) (q (q (q (q (w 0x83c1574e2b8bd6 0x2c72107c0ad0152 0xb5c31a42af8676 0x34c06584e6963b) (w 0x2ba60e18ae89c5b 0x38be13582650159 0x24a2718ca951319 0x15a42f485cb0bbe)) (q (w 0x12044894e338862 0x38de0c5886a9c6b 0x1a4a71cc5310ea5 0x38dc1e445f98bf2) (w 0x2bce1cf8af29c77 0x343271ec6830d59 0xe44470823d1bb2 0x186271fc6830712))) (q (q (w 0x2dcc5418e419c6a 0x24b42d78e43952a 0x391e71b83ca9c8b 0x2a543548e371701) (w 0x121c38285649c93 0x392e27f85050eaa 0x18fc24484870ea9 0x25e47258987132e)) (q (w 0x270c3fc8a8313f2 0x15bc71e8a9516e6 0xd0c1e188bd0f3a 0x224449189071c92) (w 0x1afa724ce45125a 0x19d43388e4b05e2 0x1fe454189f912f2 0x38fc54a8b731386)))) (q (q (q (w 0x241c72483c1077a 0x24a42b488911246 0xa94151892d0b5e 0x3926722829f116a) (w 0x8f42f0869d1a19 0x2ff62438bfc9c97 0x393627f85050ea5 0x3432724ce4911e9)) (q (w 0x17846c88dd904d2 0x38d45cc4e4f847a 0x16bc724892f152a 0x22f43eb4e51925a) (w 0x13fc178864f1ca7 0x39561e386750ce2 0x184c4cb85ed1c99 0x38d4726cb731506))) (q (q (w 0x38dc72a8343036a 0x25e472282a3054a 0x241c35487f90e8e 0x39242b588911246) (w 0x2a54341892d0b5e 0x2ed2722ce5111ea 0x38dc1e34e4985b6 0x395e54a86a89ca3)) (q (w 0x12c1164e598e8e 0x397671b8ba09cb7 0x30444894e5f925e 0x163c2c882790432) (w 0x39143558e4f116a 0x1aa438b8e430ad2 0x396472f88e1152a 0x24a472286ab11ea)))))) (q (q (q (q (q (w 0x1fa459686c49823 0xaec5cb4b2d931a 0x257410c840f19fe 0x241c2f48e330bc2) (w 0x27f447a85691122 0x1aac4978a9516e6 0x163c6044e339c8a 0x244c7198613166e)) (q (w 0x2a0c49189071256 0x38d454a8b7313fa 0xb947104e339252 0x15bc3ce870b117a) (w 0x38d44cb8e330c36 0x1b1c59685350a62 0x2a5444889230d52 0x393c47082a50546))) (q (q (w 0x38fc71b8e59078e 0x24bc608829f116a 0x24a472288f50d56 0x15745684c118ad2) (w 0x1cf41c88ba11c67 0x38fe3de8ad90fd2 0x26343de8e3515b1 0x3914355892f152a)) (q (w 0xbbc59a4e5f9822 0x1a3c1e385350a62 0x1d52730c5eb15a2 0x2cd2731c5350a62) (w 0x1fdc4ca8487096a 0xe7c45e8e630d8a 0x1ef43f48b371cc2 0x39862f5898d0e7a)))) (q (q (q (w 0x39961778e530c99 0x15ac72f8e371cc1 0x224449189071822 0x24bc47a8a950cce) (w 0x3642608ce450d56 0x396c13e4e458432 0x14145a44e5b84f2 0x38e629a8e389693)) (q (w 0x347272ece591cb9 0x397e2d5828f005e 0x27da72ece5d11c1 0x23344158a81185a) (w 0x1afc5f78337068a 0xe7c1d283a31096 0x391c19883c90712 0x396471b88911246))) (q (q (w 0x1e7449489271cba 0x22d272ecc110ada 0x39864708e4f053e 0xf1c1728b5b1c41) (w 0xa7c15188bd1c6e 0x1c2c4488923152a 0x397472c8b5b8722 0x3984608856d0f3a)) (q (w 0x397449486830ad2 0x398630d86c89cbb 0x38fa733c79b0391 0x265a71fce5d1c62) (w 0x398c2448b99082e 0x1a3c1e382ef117a 0x2a543f48e3715a2 0x224449189071c62))))) (q (q (q (q (w 0x1a5464c4e698bd6 0x38fa64ccd630516 0xe4472c8e5d1cd2 0x37945164e3f91c2) (w 0x39ae71b83c70662 0x39b671b8e690791 0x358c34a81bd1b19 0x1a544fb4d8d83d6)) (q (w 0x39be65781eb1ab6 0x39b672c8e6d1cb9 0x185424482030f5d 0x22444918e4715b2) (w 0x2ae44894e478bd6 0x39c4297878e9ce3 0x343410c85d50862 0x391c149829f116a))) (q (q (w 0x38dc2f58b730f6a 0x38c454a878d0f7a 0x7ac6ef4e478cce 0x1ab26c6cd8d13de) (w 0xe8c1d2884b1c8e 0x38fc7368389073e 0x39743418c111cb2 0x9ec00d81da9bbf)) (q (w 0xb3c1c04e3f84f2 0x32c1934e478276 0x8441098e6f195e 0x15a44f781eb1ac6) (w 0x39763558c11124e 0x28b472cce590795 0x24bc71b86ab1cba 0x7c0ec4e6d9bbe)))) (q (q (q (w 0x28544ef83171ce7 0xe2c15a83c70e7a 0x1c0473682a5117a 0x2244491856d0f3a) (w 0x38dc137892d1822 0x1aac72e8a2d119a 0x34da736cddf125e 0xe2c0e588bd1982)) (q (w 0x1cf414983c71932 0x1fe44c682af0d82 0x23345168e6d0b92 0x22444918e371cba) (w 0x2a5460889270ad2 0x377c49786ab125a 0x1cf471d4c9991c2 0x326445a829f1c62))) (q (q (w 0x1afc2dd8e429a6f 0x1e7469b838d0716 0x304444889230ada 0xa7c47086ab125a) (w 0x377c4978c99116a 0x169c2d68e409a6f 0x1ef438b82790396 0x34dc111898d0d52)) (q (w 0x238464c88b5053e 0x2a5460889270ad2 0x34de71a89d89933 0x1aac4968a951c62) (w 0x38ee6ef892f1c6e 0xa4c14f8e4b1169 0x24bc2b489291c76 0x39ca720cc991bbe))))))) (q (q (q (q (q (q (w 0x390e4ef83170df6 0x19c4178861d0d6e 0xa9414f82a31caa 0x13fc66689de9c97) (w 0x17544cb81cb0892 0x183430885a71ce2 0x1ed472585ad0b72 0x241c3548b730e5a)) (q (w 0x38dc54a88911246 0x233415282a31c82 0x343410c87db0f1a 0x38c439e8e510712) (w 0x249c6c68a2d125a 0x1aac49285691822 0xa7c45a8c990526 0x30466ef892f1c76))) (q (q (w 0x32662d3820b1ac5 0x333619e83350d7d 0x23d26c6c2191c09 0x5144fb4c119822) (w 0x377e1598381147e 0x2f7a71dc4ff0ea5 0x8ec564405380a6 0xc9c0178c969593)) (q (w 0x84c1058695195e 0x7ac2d58d630422 0x14c2e94e4193de 0x572029c5eb1642) (w 0x4ec1c04e4b80d2 0x2a5471b8d369cbb 0x38fa69bc6ab125a 0x323271fc6b70df6)))) (q (q (q (w 0x2f8a646c92b1b3a 0x2b1a736c913081e 0x1a2c2b24e758952 0x38dc1e48e350c2e) (w 0x1cf447a892f152a 0x34dc71887bd0f1a 0x265a69bce3111ea 0x1d543b38e351cda)) (q (w 0x1d1c29a853116b6 0x2dcc3548b2d13fa 0x2a5449189070722 0x34dc71b86ab125e) (w 0x14bc5964b5b91ea 0x344c1c380d3158e 0xe24016808d13ee 0x8f4686828b051a))) (q (q (w 0x24bc71b8b5b11c2 0x22d414986ab152a 0x34dc1538811053e 0x268a596c92911ea) (w 0x323432c8a930c1a 0x23d460888cd145a 0x24b46ce892b125e 0x1adc1598e428cb3)) (q (w 0x19c431d86490c66 0x165a4d1c9790d82 0x2a4e2d7877d19de 0x27da5adcb2d0d59) (w 0x323634a828f011e 0x30443be83eb1225 0x1adc37d81d899df 0x33041c5801f1b3b))))) (q (q (q (q (w 0x2d8c3a3872d078e 0x244a721c2bf0d52 0xf9c27f87551796 0x22f42d289970d8a) (w 0xe2c2d686110b72 0x27f44bc83c71caa 0x1aa45b987f90e8e 0x390c341892d120e)) (q (w 0x2cb472088cd145a 0x2a5445a8e370b1a 0xa8c14f82a516b6 0x248c44888f51a6e) (w 0x17ee22885fa9cdb 0x2af473bc23f0519 0x39ee27f85fa9cf3 0x12045a08ab9132e))) (q (q (w 0x1ef43d18cef1226 0x241c4c68b730f1a 0x2a5434182a31246 0x23d469b8b5b1c6e) (w 0x39f6596892d0b5e 0x19d43098e7b0ac9 0x25e454189f919de 0x1d043a1874512ca)) (q (w 0x16bc49189070e7a 0x39ee73e89268e83 0x11243104e6d9cda 0x13fc28289130eaa) (w 0xa3c4cb86c500e6 0xe2c0f58e35117a 0x241c72183c7119a 0xa8c14988911246)))) (q (q (q (w 0xa7c45a8e37054a 0x1d1c2c688f51a6e 0x24ac5b989fd0d52 0x3fc4154e358ae6) (w 0x28b41a48e6f195e 0x22d41498e350662 0x24b447a8d37053e 0x39f624083f89c6b)) (q (w 0x2a547368e351cf5 0x394271ac929165a 0x12044938a2d0e82 0x224c48981e103ba) (w 0xa2c1c483b1075a 0x38d4470823d1a1a 0x2d6c3418a951c6e 0xa8c1498b2d125a))) (q (q (w 0x23d469b829f116a 0x331c20347419252 0x36ba596cbbb0b56 0x2c842e9839f0722) (w 0x2dcc39e87b51cd2 0x2a5449785eb1c62 0x304444889230d56 0x23d469b82a5053e)) (q (w 0x36be71e8b5b8e82 0x1bfc3a78e7d1c99 0x33bc54985970046 0x2dcc71b87a30efa) (w 0x30444918907152a 0x16bc1858741054a 0xa7c45a8e41124e 0x2d6c49688f51a6e)))))) (q (q (q (q (q (w 0x16e42248b7a9527 0x2c8434989e50d1e 0x1fe43da8a351346 0xe442f58b73169e) (w 0x241c34186591426 0xa8c60888911246 0x23d469b829f054a 0x2a4c51688cd125a)) (q (w 0x174a32cc74116b6 0x277c72a83670c1a 0x1ed44bc8e43078e 0x1fe471b87470e5a) (w 0x196454a86a916e6 0x248c4938e5f0396 0xa8c1498c111122 0x34dc14f88b5054a))) (q (q (w 0x28b4466892d11ea 0xd9e3a08b5b1526 0x6d43aa84871c99 0xe2c32cc63f117a) (w 0xf1c6778e550ce2 0x38dc3a387a312f2 0x2a543548b730ff2 0x241c1b385af1b5e)) (q (w 0xa9415188911246 0x24b43a088f51a6e 0xd9e5ad8a93145a 0x14c1cf86490d1d) (w 0x2dcc5a787b5146a 0xe246ef40538bd6 0x1d1c3968e5113be 0x28b4466892d0d52)))) (q (q (q (w 0xd9c4708b5b1526 0xa4c72f81ed0396 0x34dc14f88b5152a 0x284c02948cd91ea) (w 0xa8c60888911246 0x23d469b829f054a 0x2d6c49683670e82 0x19c4320865880a7)) (q (w 0x1e8c4bc8cef1caa 0x1aa45b987f90e8e 0xa8c4488923120e 0x2a4c5168741054a) (w 0x24b446689270b5e 0x14c71b8a9516b6 0x38ea029c8f51a6e 0x6d47388997169a))) (q (q (w 0x39541c586110b72 0x22444918907078e 0x24b415282a31822 0x14c2b8861b16b6) (w 0x23d469b8e370b92 0x2dcc3da86a90e8e 0x270c4fc87f912f2 0xd9e3a08daf152a)) (q (w 0x28b473782d91cd5 0x1d1c1b38331077a 0x22d41498a950d52 0x2d6c47a8d37053e) (w 0x172402985750ae2 0x23453c43678e82 0x32340f689f68cb3 0x5145e98e74919b))))) (q (q (q (q (w 0x196446682db0952 0xd9c4708daf125e 0xa4c02985710aea 0xa9c408829f116a) (w 0x1d042e488f51a6e 0xd9e0468a2a80a7 0x398a3a0c7b50ba5 0x1d741fe48118d7a)) (q (w 0x2e5a45ac6bd0ebb 0x1882466c4ff0a0a 0x2a545fb49a38862 0x28ae2208d889427) (w 0x28b66e881e9051d 0x33fa53cc1350d5d 0x7846c04a93952a 0x2dca5bdc57316b7))) (q (q (w 0x1aa25e9c5eb0e82 0x62c44d48b39166 0x8645494c118aa2 0x33be0e58288991b) (w 0x1aba67fc31b00e6 0x20c3574d3781ea 0x37126c0c133026a 0x12c43284d89890e)) (q (w 0x36be37d86b68ca3 0x2fda6e2c9c50f25 0x73418a4ddf853e 0x5bc18d4e35867a) (w 0x4cc53c4e3784fe 0x73471dc6b714f3 0x336c71b839903a2 0x1cb438b8b5d06de)))) (q (q (w 0x34da354c6a90d8e 0x15bc2cb4d3781de 0x2b3e1118ace9c6f 0x189a71ec7510929) (w 0x15b4328c6230ca2 0x1afc37b8e438fae 0x19043114e4d8d6e 0x39463cd81b50ada)) (q (w 0x3956040807b0d75 0x390a72fc0d305b9 0x10542de4e438f3a 0x94412b86170c2a) (w 0x39ae700886a9cd3 0x142a4e3c9c704f5 0x736c6f50f0a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1116972981198831736),(19,1035923583082487945),(41,1753174),(69,1582191371073917348503010435743750),(73,11678122127),(74,9335146994218279608473),(77,8670987639222433071242),(79,111526358554691710335696904),(97,121508115734677),(109,64383048328715367900954771),(115,1012654900665982928595003260938),(150,123615100178952994481725446),(151,4612167954170353516576),(168,212523165492200682788326650029407069528578917757329434),(169,100059920646177),(171,80273610948686),(178,127001244287006),(189,86441664356074460052430873),(192,2914918847062709837841),(199,85764121804817),(208,80273610948643),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,194621209362531),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912192706764806),(248,8523413684433464967302),(249,1035923583082487942),(250,1035927981128999046),(261,128104850071694),(263,62870562861605474578579596),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(280,601694174053664785228046057536),(284,423374102792110105),(289,837765199746654346),(290,1053937981860438154),(291,1053944578930204810),(297,37782400247195524200136733),(340,2028399432408039214169089823227920),(343,4464535439940503601184),(354,11289920813158069854226),(355,11289920815357093109778),(361,4243233078744483151910),(366,837769598330101906),(367,1089971177462849682),(368,1089973376486105234),(372,921139219441970303187357958226),(374,4612109405175234822173),(377,126034796609696959604080660),(385,121508719665298),(415,136353804386393),(435,792729753295659147),(489,29922832695026112912244742),(491,14794739153262386675778),(497,136354811551958),(506,53199119357155448965939336),(508,12027664488512367419398),(509,12027736546106405347334),(510,12027736550504451858438),(525,127243279833567804797796360),(535,7969930299079226622057),(539,1486230763086635018),(540,1486246156249423882),(551,9150404751430072582169),(555,1026942225639629000),(562,138554371309709),(586,1522263958689046546),(587,1522279351851835410),(603,64987511112381206024683534),(607,1135041812513841332),(613,117657945448526),(616,125359158403281),(641,83571004612638),(646,1121521666105204940),(653,136354006221005),(676,1139536064882999453),(678,1540278906819895321),(694,194620672491619),(695,194621209395299),(696,16242262243),(698,15705358563),(699,16242229475),(700,136355885244595),(734,13282196222757367775272),(738,75264635318065311360942248),(739,136355079848104),(764,14020088496555383291949),(765,2515288693821595332952751874785324),(766,972895727415115923),(769,138554371817676),(770,138554371817644),(771,130307833036972),(772,138554371571884),(784,183623744045070),(788,139103993348301),(806,13724918087124272185396),(807,13724936101522781667380),(808,921139219441970303187357696050),(812,842269899086766219),(814,1094502817858248858),(816,1117027414004367540),(817,9298262511619103187123),(818,1135043461982617780),(834,1585335794150318160),(840,14020088496554242416693),(842,96768768655499),(847,1139532214310420634),(848,1121524412602171542),(852,170157800717126471842226497721177003540511),(855,14351864145614343323654),(856,13651153631026661179442),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442300355490579888528234397714),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,3023169),(866,51683221176352),(867,3547451),(868,8929061902373466046630),(871,837768498281513018),(872,3481873),(873,124806650757288),(874,3547409),(878,3350811),(879,3514653),(880,3383583),(884,3514655),(885,3022942),(886,3318049),(887,14499591230488700059682),(888,2150183021712667094620374800023562),(889,14794739135668052885538),(890,14499591248083033849922),(891,3187043),(892,56826413437437686706446470),(893,3186983),(896,3350823),(897,3186987),(898,500916249595990120877827675837286534676546),(901,3350827),(902,1445681871819456550),(905,2482270),(907,3547439),(908,1089995916138832007),(909,282280554095039643588122443794),(912,3187015),(913,1040449725516931207),(915,28413151322158912619364374),(918,3547447),(921,3383611),(922,3416379),(923,13208332681418425950255),(924,11695686131284848214050),(925,80273610948675),(928,1914089222441812010),(931,3547457),(932,3219787),(933,2028448957264014187361744988487686),(934,824241750708305944),(935,3318087),(936,3318099),(937,14942313105852063088706),(938,15052993570294320398402),(939,80273610948709),(941,80273610948638),(942,15053002578592818323462),(943,1035908187906162790),(944,3187019),(945,1089951383434608754),(948,1657393389530579023),(950,1121523315976626377),(951,3514703),(953,3187027),(955,702641815480746012),(957,10551929453568162258970),(958,1612355193965133894),(959,1121530463204868153),(960,3514711),(961,2810159),(963,307039356319737415769300418588),(965,136355885326525),(967,120959836577949),(969,10551893412126692425745),(970,1121523865060548665),(972,396364600662482975),(975,824256049930616982),(976,1504258906229694538),(977,3481959),(980,1179681),(983,2434149150677748454006948261855266),(984,3383659),(985,2973999),(986,3481963),(988,1058448728514674830),(989,9150548933140145455136),(991,129208119345182),(992,66524279136286),(993,13577366652532061610064),(996,65289669010057027776749704),(997,3416435),(998,3449203),(999,1544798451580682290),(1002,511805285337479959051515661745160391819330),(1004,6936818041062713122950),(1006,36574286156393677350109216),(1007,837771247530205330),(1008,129207381934285),(1010,37783396497499936804028481),(1011,1026919683100868776),(1013,563016481593065532),(1014,11806208973589243494429),(1015,37782916783059432370339869),(1017,534854176828931903333271257224),(1018,76171477315281164759933111),(1019,563013732344250460),(1020,3440734),(1021,837771247731761298),(1022,128108541313191),(1023,4237642504136466479389822913818292476390613026),(1027,67962582286409492337299852447543697422),(1032,2535548816574497813491397035114502),(1033,126453501706321),(1039,684627416971264024),(1040,1044962122311344342),(1054,2454431560583041301546289728946210),(1070,70729097265498520043225259),(1071,14094123101),(1075,297137346941367964621597106216),(1085,1026931779137937562),(1086,8633913992245169733770),(1088,819735405792378934),(1090,837749804301860922),(1092,80273610948672),(1093,1035943925054292115),(1095,1053905541636317214),(1097,963869287847886934),(1099,1053958323832209555),(1101,423374103127719968),(1104,563008783602286640),(1106,3984857043629607616544),(1108,1135006073687965820),(1110,118207567044679),(1112,13651153627726985224245),(1113,423371354281426970),(1114,2069018727022511956627962493747206),(1115,76473708738656327737770163),(1116,1121521666105114777),(1117,1612355193965133862),(1118,15089887047994768236578),(1121,13208413748962376736809),(1126,309521583849179475980207849506),(1196,11678122033),(1197,1504246261309063238),(1198,183623744045126),(1199,196819561537603),(1200,196819561537571),(1201,1089992070465749194),(1202,3383655),(1203,257522661627068779292225044518),(1204,2629919),(1205,11843233051280771596310),(1206,1364647868610920486),(1207,1117019161626460249),(1208,423374103127654432),(1209,1292568831210160160),(1210,1292568830941724704),(1211,102816283074587),(1212,3449209),(1213,36573806468974221797482528),(1214,1094503917638443206),(1215,1026940026482163865),(1216,3383599),(1217,1697908742471417888),(1218,1585315452715278367),(1219,1693419988130259032),(1220,2892063),(1221,13023824671998182866958),(1222,3383390),(1223,11326598117525976858630),(1224,6174736463),(1225,544999332895195192),(1226,51683221241888),(1227,51682952740896),(1228,36573843430029008950460454),(1229,133605831188693),(1230,1657403834689257502),(1231,544999333499224152),(1232,918845935957803149),(1233,183632065585166),(1234,3088695),(1235,100617260548153),(1236,65288783476248604570755208),(1237,1026940026280878283),(1238,3023183),(1239,950360688727310483),(1240,1094475876802961555),(1241,73450766883216111613165715),(1242,3547423),(1243,2515288693821595256373964144181282),(1244,11142297321521979711530),(1245,102814672461867),(1246,3984857034282886316046),(1247,1094478076094898346),(1248,1441187618644942880),(1249,3506270),(1250,2351198),(1251,1292559484488859662),(1252,1058439924568932382),(1253,101167351095319),(1254,108205613165563492789141574),(1255,1040450275608043655),(1256,1040440377856114857),(1257,11142315338119512449038),(1258,9298276039463032750258),(1259,13577348622738778431536),(1260,124523823955754992506634272),(1261,1044962120431952007),(1262,1094477525801844870),(1263,11437526296992653131814),(1264,11806479192865622130736),(1265,100616656593031),(1266,14020088512500382261301),(1267,1657391190573965353),(1268,118211527385238),(1269,614054529363309102598229131288),(1270,2629947),(1271,1044962122311065775),(1272,232752374644045708626650906638),(1273,851266649557827642),(1274,1139513522008596634),(1275,963850593868234838),(1276,3514721),(1277,2892097),(1278,3481935),(1279,232756908816962640674497576974),(1280,3121473),(1281,129206710804573),(1282,2580767),(1283,86322065752122),(1284,1134987379708313724),(1285,18112901908010467452966108524538298402),(1286,133605160050886),(1287,3481903),(1288,19647258394225192422604814),(1289,562985691509030944),(1290,3383607),(1291,36574286084320138514333728),(1292,2629943),(1293,2810167),(1294,3449175),(1295,2810143),(1296,26599578080260235488075790),(1297,75263159357832243644145800),(1298,1292563332980850710),(1299,423364756406321166),(1300,26599578134329822517215302),(1301,129208052834443),(1302,828762948562706567),(1303,1040432131183337622),(1304,139103523545288),(1305,1117010367546597430),(1306,3416445),(1307,11548112178695171801122),(1308,14315123807345938333762),(1309,133606032556210),(1310,16309330098),(1311,103366643826827),(1312,28413151358205853526523936),(1313,2914918847612801204241),(1314,118761685434515),(1315,824241204979908742),(1316,1058448728581857446),(1317,1062978718233223343),(1318,1035946675981140168),(1319,1094504467595583658),(1320,9298276039463033012434),(1321,3383631),(1322,2892111),(1323,1058448728716075162),(1324,2744607),(1325,2170465435547780508135207559380998),(1326,1425454),(1327,1044962120432017583),(1328,1040432130981970062),(1329,1134992872366907451),(1330,4612109392529710120989),(1331,8486340029205837258813),(1332,8929061886975671803965),(1333,134706416558269),(1334,1612355193964904486),(1335,232752374496471756036974493710),(1336,396360202884530208),(1337,71032730754029767500349595),(1338,23879015370781403396653070),(1339,16309330130),(1340,117570471193471488694116358),(1341,232756605441688001758707834902),(1342,8929070911221921120426),(1343,423355959239426062),(1344,842274297670213779),(1345,3481969),(1346,233653200879664),(1347,10551929453568162258958),(1348,129206173802669),(1349,12617969311018801094687),(1350,13557252179),(1351,968374537145409671),(1352,6494024117452704669832),(1353,562985691509047338),(1354,95),(1355,1026938926702100680),(1356,3039543),(1357,1855549573910167608),(1358,102816753819802),(1359,16616688732438838669006218255830958086),(1360,2028404384168011861222355525255174),(1361,3246987262537337356310),(1362,1135043453391888414),(1363,11142315338119445266446),(1364,1612380482732572742),(1365,1117021357562339383),(1366,8296213655892576140887563882840074),(1367,1134973634403524686),(1368,1135028616293875868),(1369,1116976274834137143),(1370,19647258443765338347929626),(1371,9150422825756194070571),(1372,193520221151264),(1373,129207784136843),(1374,129207784038539),(1375,11806461178466844147744),(1376,184175177629744),(1377,96218408665131),(1378,1139536064144818376),(1379,120960373448851),(1380,842270998598623371),(1381,11585073225236054728730),(1382,3416427),(1383,3948026603128125538351),(1384,1711436585058926652),(1385,8966176093294126874824),(1386,1116927895785627673),(1387,133605092835482),(1388,1657393389530382384),(1389,3449191),(1390,702630265642000443),(1391,8966176083945324929159),(1392,8412710711340798935190),(1393,99517681959056),(1394,130307833028746),(1395,128657626120396),(1396,136351858401432),(1397,1053968764360220736),(1398,1914089222441615402),(1399,1035929630799093894),(1400,69519986937908557633470598),(1401,123617277192009961460531234),(1402,16617114724944771795730637837180223498),(1403,1094477526070509718),(1404,1094477526070542490),(1405,282280554205729115229634494482),(1406,119311374540934),(1407,3837346154078292672529),(1408,3023201),(1409,133605160050838),(1410,139103993176218),(1411,8412683683694915035271),(1412,37782769146048201573662752),(1413,133605831123098),(1414,118211594494102),(1415,14094540954),(1416,10551929440923711389721),(1417,1094498968359362743),(1418,124807925784691),(1419,828762948898046099),(1420,4612231017210527285304),(1421,11806479192865622130720),(1422,1099011913835569335),(1423,7505387856700126030729720984199195),(1424,1630371791766306890),(1425,134702725243050),(1426,12507189738243388162054),(1427,127558852591655),(1428,86441664356061815668711446),(1429,515043509127709532471063355532),(1430,1040455773099180175),(1431,1044962122311065769),(1432,1099011914909311159),(1433,940931148534630622182609690656),(1434,297140974714950986839901093940),(1435,202317388111945),(1436,1950088878576943126),(1437,202317387915312),(1438,129207784259723),(1439,145657470096019569166547312004427082432546),(1440,202317388120143),(1441,15906521293),(1442,61057026490673648194666635),(1443,8966176068551893532811),(1444,12987052815128784871456),(1445,1035925232752582790),(1446,1630361895557636173),(1447,3407966),(1448,563001636373659677),(1449,100615380738099),(1450,1855551773738893372),(1451,14765211731),(1452,12618090908207934595091),(1453,1121523315976298665),(1454,423370803921633306),(1455,1121523315976364201),(1456,1094503917571096746),(1457,423369154989801494),(1458,118761685926023),(1459,1121529913046130869),(1460,1044962122311319752),(1461,517249969341432039186687935647780430217282),(1462,115462278439051),(1463,14764630043),(1464,11437373169657520209951),(1465,3473502),(1466,73752592536779443454320793),(1467,423371354281492506),(1468,103371274567829975963230230),(1469,9187573052624927580329),(1470,1040450275608289415),(1471,423355959239458838),(1472,1950094376806318112),(1473,14020088512500852416604),(1474,1135036313882042570),(1475,9298253517067185127626),(1476,118761685827607),(1477,1094503914618151051),(1478,792729753094414482),(1479,3506207),(1480,1094493471136735379),(1481,1094492920508293259),(1482,120960373203091),(1483,309517956149306867213540851746),(1484,563008784273490000),(1485,1657393389530579024),(1486,13556752411),(1487,14764564507),(1488,11806479192865622065184),(1489,118761684885527),(1490,3837283091039662768160),(1491,118211594018951),(1492,6775131975356348764950071230414920),(1493,1666456664415027250),(1494,486445940266885152),(1495,129207381745803),(1496,1441187618913452057),(1497,1711436585663029340),(1498,133605830836371),(1499,3813882065300745560857892824355396323750723615),(1500,2908499),(1501,127008761258150),(1502,623996742166823858302160109778),(1503,1094504467595583690),(1504,819754099772031030),(1505,1139544311555875029),(1506,972895730301067417),(1507,1044962121573015718),(1508,1139544311555596466),(1509,12322848430735546228806),(1510,67963555842068352477073370509482319890),(1511,846853145309238579751365017670),(1512,3813882065134531191873349167826144538537771042),(1513,563008783870836778),(1514,1121529913046376658),(1515,133604220297363),(1516,1121529911972421813),(1517,111838108835827811588161620),(1518,103366643826845),(1519,2028384577127457100133599765872650),(1520,1135043461982617789),(1521,827043686533885356516693344326),(1522,62871706699349633019265160),(1523,1040450275608019079),(1524,1089975025887764626),(1525,8929066404872709161106),(1526,846779545692643467),(1527,1058449279075721355),(1528,522480785271013458),(1529,101167351947411),(1530,127558852821063),(1531,4612109392530448449568),(1532,114852565094394337404878905),(1533,163425616307353245215308726278),(1534,202318528970829),(1535,14765211723),(1536,1053963272775221386),(1537,1094477526137757862),(1538,13761721467540317995042),(1539,125359158263965),(1540,454634856505791655805331191643960242651202),(1541,851282596369686674),(1542,13651113095329265180691),(1543,127008761233513),(1544,35738154893343),(1545,8560329705972183711912),(1546,8929061901822569136274),(1547,1441253589946597408),(1548,842273746773524627),(1549,511805451490984385436834557390216818393122),(1550,309521584144417456451582492706),(1551,65288783422205408773849233),(1552,75263602025646816876478609),(1553,129758144053347),(1554,1094477525197996179),(1555,8966176069101918019757),(1556,109411734719749163661615131),(1557,396360202884218894),(1558,1040432681274515591),(1559,1026935627563204762),(1560,1094478076094898330),(1561,8929066404873044705419),(1562,13355924648406880313355),(1563,133605428011155),(1564,9150625517433354133702),(1565,1012671525831125987456742391842),(1566,4464535452585558474784),(1567,3837346154080440287264),(1568,1657391190238691376),(1569,8965964399367460831366),(1570,136355079987377),(1571,27716673615),(1572,116009685147786),(1573,68613440138143526198296711),(1574,2150183023526277184971203076702218),(1575,1135007172125237302),(1576,846779546028163211),(1577,14020088505352482938909),(1578,3468280652271989293085),(1579,37782879826512643830841361),(1580,819684822149750799),(1581,123615100291544634567647238),(1582,11806479223652350337056),(1583,114859759342597481028821024),(1584,117269494144196338226946082),(1585,11806208973589042167833),(1586,122105197422654854925770786),(1587,102816485294234),(1588,76472675500278829288685715),(1589,139100771664029),(1590,815237854619844742),(1591,133605831155925),(1592,792729752825897095),(1593,1058449279075868826),(1594,1094503917571219669),(1595,14765605011),(1596,1044962122311000233),(1597,1585388571178237984),(1598,73146875099735434166681735),(1599,12214476854),(1600,73450914551760238665187532),(1601,1121529913046163637),(1602,1040428282691272873),(1603,103366643761299),(1604,102265051635847),(1605,1896072624640639014),(1606,770184260119650354),(1607,972895730300936330),(1608,8523422700980447428758),(1609,1135011021960085660),(1610,1135011021960126620),(1611,98416425255046),(1612,9150625516330419536014),(1613,8966135548799832473746),(1614,14020088509751536091181),(1615,1035946125889290383),(1616,1035946125889290374),(1617,1035946121862733958),(1618,133605831139506),(1619,133605831139509),(1620,16616688737389691836617105506075492358),(1621,8966135551548611543186),(1622,18112759891526742782501747786997104674),(1623,1040432681274695830),(1624,788210208669253766),(1625,138554371711148),(1626,1040450824424702118),(1627,8523422700980582056135),(1628,599232499111764944048062873734),(1629,11031603344631304355874),(1630,1878064824006098994),(1631,1950085030084952102),(1632,11437499272096421175334),(1633,128107534688406),(1634,9298217483319410770074),(1635,127008760782983),(1636,13872514559911175979064),(1637,1040450275608436886),(1638,123617129618052973334986786),(1639,139101778190490),(1640,1040455769877831815),(1641,73147908202978552159813771),(1642,1089992620221554834),(1643,9298217470124130271386),(1644,9003105565702706249862),(1645,11585118260682304167978),(1646,13651113095330943262770),(1647,9335174031210079281335),(1648,129207784546474),(1649,13208386729564038815782),(1650,9664061455),(1651,100949106390486919353589774),(1652,9664339984),(1653,1657381842778980369),(1654,3468343696068628963350),(1655,792729753094307879),(1656,85771571306524),(1657,102265051004955),(1658,134156727894231),(1659,8744810635517526139046),(1660,5234892847),(1661,202317388120111),(1662,13208337187767973437478),(1663,767576023550124882096065527823),(1664,4295352335),(1665,1135033558256771143),(1666,851281496925184150),(1667,8412526042313250930856),(1668,98967590600734),(1669,85221816000646),(1670,846779546095444138),(1671,846779546095444141),(1672,56630687883294),(1673,842269899086971035),(1674,56524108186547236784939142),(1675,98967590600768),(1676,6899893027719043416128),(1677,824256600088977543),(1678,1040455773099180166),(1679,1094503917571063974),(1680,1035945567341568064),(1681,1094503917638443174),(1682,102816753819818),(1683,101716571013289),(1684,127008760971335),(1685,76473487157030168680571050),(1686,6862977020473640075402),(1687,1139539913509134509),(1688,1139539913509036205),(1689,842269349196808334),(1690,1116978479696125980),(1691,117570471175457090184601610),(1692,8966153565944704819334),(1693,128656954572938),(1694,13356577675302262013994),(1695,1135040155125456974),(1696,819711762869313590),(1697,8486321992267675230262),(1698,1139513522210095274),(1699,1058470170803527855),(1700,127008962789590),(1701,111063292403859),(1702,128651249950750),(1703,1040455770549117063),(1704,792729753027223687),(1705,56523923687580200839815198),(1706,788210208870621214),(1707,6494042137350181625991),(1708,788223404620783751),(1709,96768768532615),(1710,792729752087707787),(1711,120959836332171),(1712,129207381500043),(1713,1117019716348870822),(1714,129758144512139),(1715,1040432130981437511),(1716,70729023428980979902275750),(1717,1053944579802652841),(1718,1657391190574424112),(1719,13577348633185682464815),(1720,65289410570967669760229521),(1721,914332989407846546),(1722,120960373448861),(1723,136355079987368),(1724,15638143161),(1725,13355929156955920621615),(1726,1094503917571219657),(1727,1504253957890424846),(1728,963141229284199191599173033999),(1729,663582),(1730,1135043460975263849),(1731,1508732266602610702),(1732,2028448958775171461897076169121826),(1733,8707921672960638042284),(1734,770167216548470822),(1735,1053967119656853683),(1736,1135036313881641130),(1737,1117025763930816617),(1738,1117021365884239977),(1739,564555066033151200969620537478),(1740,1116991675178483832),(1741,1053967120931905690),(1742,2069053383298060412922936460328966),(1743,1058449279075877039),(1744,6789226075725204103318),(1745,846779546229465235),(1746,968375087236792473),(1747,5111781311830583955540573393682601),(1748,8412557571359201657000),(1749,68915413320611904489603206),(1750,8412526040113757872262),(1751,10884029392041627942946),(1752,819684821075894287),(1753,1693419988130259000),(1754,133605160050823),(1755,102816283967627),(1756,129206710657163),(1757,68915671624569631903293594),(1758,788223404419457159),(1759,842270998262898835),(1760,1094477526137757831),(1761,68915671629080378624761991),(1762,3468343687822224605201),(1763,16711122974),(1764,6457018031068129869854),(1765,85222285762590),(1766,102816283967549),(1767,1044962121572728967),(1768,101167351849095),(1769,824254950485901447),(1770,8670987630975357599883),(1771,968374535332282392),(1772,1135036313881682090),(1773,79168125919262),(1774,5436063761),(1775,4612109392530448441376),(1776,14094123083),(1777,968375087236792467),(1778,1040432681274720431),(1779,10335526995),(1780,69823878640316744065187990),(1781,968375087236694151),(1782,11437499272096421175318),(1783,8375664084311025746090),(1784,1121521114201645228),(1785,1139513522210095258),(1786,133605092581515),(1787,846779546028318867),(1788,8412526040113959207050),(1789,98967590600782),(1790,1035927975088218151),(1791,828762948898177171),(1792,963870386016215063),(1793,1035926881885814886),(1794,423364756406353958),(1795,9150620988537844391975),(1796,1094500068206264470),(1797,28413151317663559396352022),(1798,133605092892873),(1799,11437373169657520111647),(1800,3367548648892260790728930442054176270729756678),(1801,10588822941716789379103),(1802,1139544311555645621),(1803,8966176068551893729427),(1804,9298253512116429856951),(1805,1441187618913378336),(1806,11806208974138932191257),(1807,11437247068317056942099),(1808,777516413555760094553181634604),(1809,1099011912090706067),(1810,14905496164052754554914),(1811,968367938397724810),(1812,101716705263788),(1813,13356005718149585920047),(1814,118761685672083),(1815,8744693534779314937998),(1816,413),(1817,14020088504801988935713),(1818,11437526291494759424041),(1819,108211921663782136115421222),(1820,14942425704639981224002),(1821,16616688732437931716369072554770653190),(1822,1824005133722869778),(1823,411078048925814595148352666896638757109794),(1824,1117019716348993711),(1825,8276139231400080858977336694308914),(1826,1135036313881641003),(1827,846779546430840979),(1828,133605830910099),(1829,56825417187140972093513867),(1830,4125806661722910743014263376384913609589063714),(1831,1135036313881764015),(1832,549957784193497929607120731413282958934050),(1833,13761721474687680520226),(1834,122406174417886809864421391),(1835,432),(1836,35737886392352),(1837,747805852612901954708832616486),(1838,846779546229514387),(1839,950361788171845811),(1840,6863017558368784269427),(1841,15053106169082238533698),(1842,2434178864865468816027776591470626),(1843,222109000056931),(1844,111234457600766989421617192),(1845,963870386016665623),(1846,2434136767347830231678982132613144),(1849,10847144907794660253719),(1850,133605428256915),(1851,1058442681200525451),(1852,1058470169058599051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39be12c82650bc5 0x2bea738c22306dd 0x2bee1b9836f0176 0x10e41f5847d08dd) (w 0x388273dc7670eaa 0x1c2c45e8e7d8576 0x1a546ad8c969cff 0x3a060f58caf064e)) (q (w 0x2cba741c0ff13ed 0xfc0924b2f8426 0x2f261668bc89d0b 0x12d43274e878ae6) (w 0x175a744c6710cea 0x3a2e2b58b4f159a 0x3a3617b82fd064d 0x1b225dac2d91769))) (q (q (w 0x14bc5ff4e8f83ba 0x3a4e02f8e6e9d23 0xb1a74ac33b1081 0xebc5e0498f931e) (w 0x262c2b34e978756 0x2fb611d8bec9317 0x36ea74cc3e70b51 0x96c1dd4e9b8286)) (q (w 0x4e274ec381070e 0x1de236cc6b50db2 0x2f424b81390dba 0x9d414780008273) (w 0x1b7614980730396 0x263e0d380bb131d 0x178a1d4c7390751 0xe9442446018c02)))) (q (q (q (w 0x1cde1f887368e73 0x1b6274fc3330d6d 0x36f2750c07d0106 0x8dc3004dbd847a) (w 0x3a9603b8a7e9d47 0x21940008d0114fd 0x33a62458ce89d4f 0x198a754c5c10b51)) (q (w 0x170c1f24eab898e 0x3abe155828c9d5b 0x31644304eb1845e 0x2acc227882298b3) (w 0x2acc56a8826889f 0x3804076881c9047 0x21c0ba4ab3899e 0xab40ee828e95ab))) (q (q (w 0x3ad614f89709d67 0x18626fcc0111bf1 0x74c51346eb8dd6 0x3ade0f38bba944f) (w 0xd1c1a183a10369 0x3ae614f89c10792 0xb4a49dca771275 0xdfa53bc1d307e2)) (q (w 0x176c572485d90ba 0xa7c59d45db80ca 0x3aee22085e295cb 0x2ae275ec1ab064d) (w 0x2d0275fcae51602 0x3402580cab91602 0x27ec4e04ec1853e 0x14cc3aa4ec39572))))) (q (q (q (q (w 0x361c6734ec58a6e 0x7943644d8783a6 0x160c2bf866e9d8f 0x3b1461d83c69d93) (w 0x3b36198832c9d97 0x3b3e13e83cb0396 0x21dc430833b1135 0x3b460f28c029137)) (q (w 0x62c1e58a191c1d 0x3b5611a83829da7 0x32fa76bc06d02c5 0x36a46f94cbf853e) (w 0x5140ab4ed98022 0x2bcc7314edb828e 0x3b5e1db8ed69dbb 0x3b7e29f80df02bd))) (q (q (w 0x55a770c0dd023d 0x3af2771c141027a 0x2adc4a74ebd835e 0x3b9637b8e36956f) (w 0x369260fc355183d 0x48a773c351059a 0xb944f54ee981ba 0x31ee4fc8c7a9dd7)) (q (w 0xaba776c4151669 0xb5472e4eef853e 0x3bc601881269cbb 0x2dda779c0690151) (w 0x12044504ef5857e 0x29960c88a649def 0x3be608180ff0eb5 0x19d267ec1d319f9)))) (q (q (q (w 0x166a77dc33b09ee 0xeac6844efd87e2 0x17ac48d4eff875e 0x3c0e4fd8ab89e03) (w 0x247a74ace9510ad 0x3662782c8cb0676 0x1dda5e0cbc10676 0x3c1e008800d0026)) (q (w 0x3c2628b80df0245 0x3c2e1ad835d1a11 0x3c3627a847d132d 0x9a62ac19118a9) (w 0x99c0af40278412 0x303c5a04f0f8772 0x28dc1a74c0f87ce 0x3c46297852a946f))) (q (q (w 0x123c2954f138862 0x3c5e248874a9e2b 0x219a78cc17f1089 0x4fc4444f1b8866) (w 0x3c7e12c8df89e3b 0x200a790c1d319c5 0x3692791c17f0312 0x20123f9c1070fe6)) (q (w 0x218a0c7cf23031e 0x2ca2791c8df010e 0x16246c54f2582fe 0x115401f848c9e4f) (w 0x26f2794c0ad014e 0x209a4dec2190bd2 0x2072795c18b030a 0x345a796c18b032a)))))) (q (q (q (q (q (w 0x5fc40d4f2f876a 0x63441c4f31830a 0x247a0c6cf31103a 0x23b2798c8290a12) (w 0x16bc47d4f338a12 0x2d8412f8bbe9e6b 0x20dc2848956977f 0x3cce79988249e6f)) (q (w 0x248279cc53910ad 0x24ba79dc8490a72 0x255a79ec83709f2 0x12047984f399e72) (w 0x248279fc5630aca 0x3a343644f419e02 0x2dfc50e8b789e87 0x21a25bcc0eb0ff2))) (q (q (w 0x14bc5bc4f459322 0x2de627c8185132a 0x2bda7a3c4b90fa9 0x3242964f498056) (w 0x13b401a8ca09e97 0x21c6794f4d865a 0x29427a7c17502e2 0x12044cb4c6f98de)) (q (w 0x3d4e2d184ec9ea3 0x3d567998f251a69 0x3d5e084810b0361 0x3b1a615c0871855) (w 0x12044c54ec7837e 0x3d662c385a49317 0x36ae008800d1b55 0x16bc54dc98d1535)))) (q (q (q (w 0x3d7617d82e09eb7 0x3d1a7afc2970369 0x267c3ed84870912 0x16bc4c68997132a) (w 0x309c2ba87f49e8f 0x159c623878c8feb 0x5040ae4c478902 0x4f400a4f6180d2)) (q (w 0x2c5e07f8b169ec7 0x16bc24582a10c31 0x1bae2d786ea8543 0x169a7b2c5eb0fed) (w 0x2e0a7b3c1e50422 0x213c7834f698a72 0x10ec5c289629e0f 0x13e44704f6b87be))) (q (q (w 0x13e44254f6d904a 0x117c7174f6f9036 0x10a301c6050c06 0x10a605380ad0852) (w 0x2562135c26b08c9 0x161c32e446584de 0x19760d18e248c0b 0xd9a712c3ab1c8d)) (q (w 0xc2c55943678556 0x339e2a98ce69567 0x368a717c5511e49 0x155c53d4da38196) (w 0x2d262a78b4894f7 0x336270bc2db1c2d 0xbf46824cd98016 0x1ebe2bf87ae9a0b))))) (q (q (q (q (w 0x17ea5efc1a517bd 0x154439345fb8b02 0x1c9e2a78e0a8aa3 0x2a7a0d9c1b31cd1) (w 0x155c6764a9f834e 0x29de2a98a7699db 0x37126d3c1bf1b4d 0x155440345578aae)) (q (w 0x1f5676487d48aab 0x39ea129c19104a5 0x154c5e8454f8a9e 0x201e24184708aa7) (w 0x12ac25e83df1801 0x97c6fc4bd19a76 0x300612c824484bf 0x371630c89ad19cd))) (q (q (w 0x2ca2688cd1110e1 0x9a46c84e0b81d6 0x4c0d58d1c9c8f 0x34ea734c00d0022) (w 0x7745244e7b819a 0x3c9616a81ae9493 0x23827b8c1eb1ac5 0x382c43b48e189ee)) (q (w 0x24b441a88ed10ae 0x24be27b892e9c17 0xdca5c4c3e71711 0x6fc7474f738432) (w 0x1ffe5cb87fe9d1f 0xdc27bac4a30a45 0xe6e1cd8f778262 0x1c6c37e800303b5)))) (q (q (q (w 0xa2a001c1a70dde 0x13dc6cc4d699ad2 0x27147054f799126 0x238647088ec938b) (w 0x29b2705c48111bd 0x378a7bdc3e70396 0x3240d64f7d85aa 0x37e27bfc381147e)) (q (w 0x1941464f81845e 0x39de0468e769f07 0xf8624683e1185d 0x29127c2c1ad1b21) (w 0x4246514f878212 0x3e262408ce69947 0x207c7c5c34912f5 0x21927c6c75f1112))) (q (q (w 0x7ca795cf2b1e5a 0x64c4064f2d8412 0x9e4760827e8327 0x270479a86749d83) (w 0x1e5c3c8874712f2 0x2bc457b47918ace 0x34844794af185ae 0x2a045778c189e6b)) (q (w 0x24345cb4f8f81fe 0x41c523490d913a 0x41c26d8052972f 0x34c60a4f9181c6) (w 0x1bac4384f93865e 0x3e5614f855f0316 0x19459886a30a51 0x2d1c1c083870aea))))))) (q (q (q (q (q (q (w 0xe0c1d88ed88d47 0x3e5e24088f2968f 0x34661c38df31a31 0xecc5f68e5d1111) (w 0x36de11d8db69cbb 0x1a8a7cccf5111e5 0x14247cc46a385ae 0x311c4794f9b904e)) (q (w 0x3e6e7958f9a988f 0x1594229814f0f0d 0x1b544fc8173013a 0xa843e387c5136a) (w 0x256440680750916 0x53e47b88f10002 0xa865a382351db1 0xf460f819b0fe5))) (q (q (w 0x53c24c82a106aa 0x41c2738889028e 0x13fc28288f51f1e 0x21947cc84ef09ee) (w 0x53e47d88f90d06 0x58c297899111e5 0xe0416a81af00d2 0x1ea40bf88450766)) (q (w 0x3c72229c17910ca 0x21940bf88450276 0x222460f82a08dab 0x13dc47a8f8f020e) (w 0x1b5422987a909de 0x23e47cd814f02f2 0x1b840ba414f8d5a 0xa7c240808713b2)))) (q (q (q (w 0xd2440e882908a7 0x24623e2c0e312f6 0x1f163e2887108a6 0x17a43534b4781c6) (w 0xe0a78ecd6f1db3 0x72c75a83891b1a 0xa7c4bd8331065a 0x3e6e24089189b1b)) (q (w 0x363441783490f22 0x1e460a78001168e 0x1e440a381451f19 0x114c79847918002) (w 0x2d1e0718509103a 0x21c2398a5313b1 0xa7c40e8f310902 0xcfc27583e70a12))) (q (q (w 0x43c88b4709de 0x3ad23c8cf2b029e 0x1946c6c3830712 0x53c0008f8d99a6) (w 0x1e4408386a3001e 0x3c7c646a38d5a 0x14a463d87149f1b 0x1c5610c806504f2)) (q (w 0x14a43f9843d12fd 0x29047a6852f0932 0x1c541c18c6b0712 0x72c0f98f2d0382) (w 0x25ec1988f8d065a 0x1a8c5788001053e 0x7ce356814f0f22 0x363438a81cb0659))))) (q (q (q (q (w 0x7cc49982a106aa 0x53c14f86ad0d46 0x6b20f9c7910002 0x1a8e1c1838105aa) (w 0x25ec1988f8f1d79 0x1c547cd85668e2b 0xe241e4874513f2 0x53c14f81f30d46)) (q (w 0x3c720f9c7910002 0x26543de863b0a5e 0x7ca38ac98d133e 0x12e43a947f3828e) (w 0x1e344c38eb90ac6 0x121c24489790e7a 0x5c455186e50dc2 0x1c561c487148dcb))) (q (q (w 0x1ddc37280e3148d 0x1d5c0d0873b0eb6 0x1fcc0a281430ebe 0x40a781f30256) (w 0x21ac22989128343 0x27020f9c0e3020e 0x381439e81cb1d9a 0x363410c829f131a)) (q (w 0x1e440a7800103e6 0x3a0a0f9c1a109ee 0x5145234453820e 0x13dc0f9814708a6) (w 0x3d120d0c7910342 0x15c0b1852f1f2a 0x20e41d983830d46 0x6440bc86ad0002)))) (q (q (q (w 0x7ce0a781a10316 0x1d6a372c13f1071 0x7cc37288390276 0x53c0d081910316) (w 0x68638683c8829f 0x14244798d011315 0x7ce071882710ca 0x40f98b470f89)) (q (w 0x13dc62341f381c6 0x1c3638a8eb48dcb 0x3d4448c471589ee 0x13dc37287150e77) (w 0x1ab40f9810700a6 0x160465641f38002 0x257c4b083470686 0x2b6c4e08d6f090e))) (q (q (w 0x3ad439e87bd13b2 0x16bc14f898d0ff2 0x1c562a48ed68dcb 0x1d5e14f898d13b1) (w 0x3404479876f1afd 0x14c27583e71386 0x1e467cc84ef09ee 0x1c3427f85050dc9)) (q (w 0x299c52046e58002 0x1d5a386c52f0a8a 0x1e4437289190902 0x7ce00086ad03e6) (w 0x1baa0c9c193104d 0x17c79484810526 0x1514034852911e6 0x1ea4432817f108a)))))) (q (q (q (q (q (w 0x1d5e0bc88fb1e56 0x21c443484810dd5 0x7cc3ab829f0316 0x29123abc0010d5a) (w 0x14c4138791820e 0x3e6427784f70a12 0x3cbc0b047c59112 0xf401f85491dae)) (q (w 0xedc0ae47f391f2 0xd441aa801300da 0x211406c87f3023e 0x1ea443280ff02fe) (w 0x22243e281791e56 0x1f163ab86ad11f2 0x1fce06c819b023d 0x5841a4819b105d))) (q (q (w 0xe2453388131382 0x263475a89970e7a 0xa7c3868527018e 0x25bc3c88052818f) (w 0x31c386c4ef09ee 0x53c35686e50ebe 0x31e00087c50eae 0x3b5c0b083b50025)) (q (w 0xf401f83b58a92 0x20e407f87f301b2 0x1d6c79587a910de 0x16bc0bc8a9b0662) (w 0x62c43886eb0abe 0x1f1414f80c70322 0x600086ad0eae 0x41c27384a31971)))) (q (q (q (w 0x13dc2848053104e 0x31e0078f9909de 0x13bc27b84e700a5 0x3240688f990dcb) (w 0x2112063c0c71112 0x31c432817f0282 0x1e4678c88648eaf 0x31c3ab8889027a)) (q (w 0x324229881e818f 0x6440a088388eaf 0x406381f30316 0x4f441c47c5829e) (w 0x62c0c887c50eb6 0x53c00080c703e6 0x1f2c5ab86268003 0x15ac3628b4f0a5e))) (q (q (w 0x375447988fd0902 0x23ec68b88ff03ba 0xe1c16b85770566 0x29fc40240c78476) (w 0xc8c1448073011a 0x22f4762414f81c6 0x2414424848903e7 0x265c4ca8ec9111a)) (q (w 0x1f164c687db1ea2 0x241c49181f31571 0x7ce489884b1122 0x72c0ee8a6d1c05) (w 0x7cc275832d07ce 0x1f1427784f70a0a 0x53c1e383310686 0xa9c39e878d15b6))))) (q (q (q (q (w 0x25c44c687f90526 0xeb41d880c70476 0xe0c1c383890766 0x3dec60a40c78476) (w 0x41c704814f89d6 0x13dc2848053104e 0x1fe456d8f9909de 0x7ce00788f911f6)) (q (w 0x1afc4b882571ad9 0xd0c25c8755117a 0x25847ad899f068e 0x2b6c3de85af12be) (w 0x26343ed8ec90ff2 0x41c7aa881c8f8b 0x394c744481381c6 0x19c41e383cb05e2))) (q (q (w 0x3054196861b0662 0x29b43be81cb0afa 0x2462448c5af12c2 0x265424384890f8a) (w 0x2c7a483cf51132e 0x128c41888330ad6 0x149c2188441091e 0x3ccc2a28b7f0a52)) (q (w 0x38c0838813103a 0x1f2c56689c30dd2 0xf9c4484813969e 0x3c341881309d6) (w 0x2b6c4c687db0e7a 0x14c28484ef0ff2 0x3a444ae481389ee 0x13ac1f389191572)))) (q (q (q (w 0x14c409896f020e 0x1dbc48384ef09ee 0x7cc4c689c30f1a 0x8fc59e40c7818e) (w 0x406386ac83e7 0x1f6c56d8890818f 0x204e4c687f90e7a 0x265424384890f89)) (q (w 0x2dfc3a647c5932e 0x128c0a7474d81c6 0x13bc27b86e500a6 0x2dfc56d80e31f32) (w 0x3c47d88650ff2 0x13ac1f38812829f 0x13dc28480530e9a 0x30423a6c7c509de))) (q (q (w 0x21445338ec51876 0x27640a082a50546 0x242c44c898d0d8a 0x53c3a688711262) (w 0x265c282800f0256 0x51c0a7874d1f36 0x4ac00786ad0d06 0x42460c40c7818e)) (q (w 0x7747cc84f711ea 0x53e44482d51a32 0xf1c00983311b41 0x114c6f983890762) (w 0x20ac49282d50d46 0x3df475e445393ee 0x1a8c1c483c70662 0x1f1427b850908a6)))))))) (q (q (q (q (q (q (q (w 0x53e4c6873d029e 0x1cf415184891d95 0x26344b88997132a 0x249c1aa8da488a7) (w 0x7dc22984f712de 0xecc1d88df910a2 0x1a8c1c38df30712 0x23ec499875f05aa)) (q (w 0x53c44c890b1262 0x13ac7bd8f92829f 0x114e0848b910dca 0x3e6427784f700a6) (w 0x1d363fc8adb1112 0x14c2298b97103d 0x1f1427784f70a12 0x114e3fc8adb0e9a))) (q (q (w 0x1cea3a6c19b02b9 0x114e229875f0e1a 0x31c00086ad029e 0x8f416a8386829f) (w 0x14243ab8a468e1b 0x22243af87c509ee 0x53e0a780c7028a 0x31e0a780c708a5)) (q (w 0x53e0c8818b1071 0x62c3ad44538f22 0xecc72e8bed0e77 0x392c229475788a6) (w 0xb8417b82f902f2 0x23cc0c5886885f3 0x72c2cc83f10f23 0x151429347c5864a)))) (q (q (q (w 0x38c26c848f1027 0x114c3d482f90f8a 0x1c123e2c05309ee 0x121c2b48561169a) (w 0x123c25887d50c62 0x38c7c884d907da 0x18ec27b8ec90b5e 0x3b5c6fd47d58c36)) (q (w 0xfc42b48bc90a8a 0x72c0ee85990b2e 0x1a0c3e287d5065a 0x5e422987a91e56) (w 0x26343ed87bd0f1a 0x2d3c56689c30f02 0x16bc3fc8adb12be 0x13dc4cf8f5b0662))) (q (q (w 0x22b47ad47c580a6 0xca40e583310b32 0x2b6c2d782f9182a 0x1c5468b42f98ff2) (w 0x1c5468447d591f2 0x144c3ea818b10de 0x7742cc83e709d6 0x114c3d481790396)) (q (w 0x102238acf2b020e 0x186414980ad13d2 0x3d6c277855f09d6 0x3b9c38a832d0662) (w 0x2b6c3e2810705f2 0x16bc4c687f90f7a 0x1a40468f2b0eae 0xbe60bc87a908a6))))) (q (q (q (q (w 0x1d5e47d818b10e1 0x1cec44442f985f2 0x1a8a17cc2f90f8b 0xf8c1da47d58766) (w 0x1fcc091803d007e 0x14c27b8f5b0662 0x1c5419643b581b2 0xf8e79580ff162e)) (q (w 0x13bc3728b911f25 0xcc41a88f5b0e2a 0x1fe456d83b507c6 0x3fc22987a90b5e) (w 0x1f543ab81791e56 0x1ab417c800f08a6 0x114a000c0c70002 0x4ec39d42f98282))) (q (q (w 0x3d6a1dac4530daa 0x3443728757134e 0xbe43e280cf0192 0x247a000c0c70002) (w 0x215c5f7894f1dee 0x255c75a8a650712 0x17bc60242f9853e 0x253c2b585d30ca2)) (q (w 0xb5c10c824112a6 0xe041c182eb0566 0x2b343e583891382 0x26345a78eb50e7a) (w 0xa840fb893d1146 0x252449f82f90d06 0xe2435142f99182 0xbe646082f91d6a)))) (q (q (q (w 0x38121f1cddf12ad 0x2adc4ae85d70b26 0x10c4220891f129e 0x2b3442b85450a52) (w 0x270c5a78c550ede 0x23b448088c1053e 0x23b4460894907c6 0xf8e000890105f2)) (q (w 0x24b436ac7a1123d 0x31dc2938431094a 0x1dbc42b89570a8a 0xa7c4e18c551bbe) (w 0x1c5647689011182 0x5239dc1091c11 0x252417c83e30e2a 0x3ce217cc0011202))) (q (q (w 0xa240ee82a11b76 0x205c48f808d1572 0x25c43c68293054e 0x24fc1c18389131a) (w 0xbe411d80011202 0xc940ee801287c7 0x20d44f580ff05c6 0x3df443b892d16f2)) (q (w 0xf1c15182a50662 0xe1c1c4822f12e2 0xc2c4c6873d0d46 0x5416a8901127e) (w 0xf8e17c800107c6 0x13ac43b80e31651 0x1e84237805307ce 0x23b442b85290862)))))) (q (q (q (q (q (w 0x22f2237c52f0902 0x2fdc1c885eb1666 0x2f2c3c387551812 0x1fa439e8f0d07e2) (w 0x12cc24089c30ede 0x3d444c6878d1572 0x11442d887868e2b 0x1f565fb86170c32)) (q (w 0x205c0468f830a51 0x52c3ea8293054e 0x13bc29784b308de 0x247c2408f511572) (w 0x1e343de86e90ede 0x24f4488898d1386 0x23b417c89491202 0x215a17cc00107c6))) (q (q (w 0xb9445e446f8a8a 0x4c47628c1116ee 0x2ae443b838f18aa 0x1e3448f8f0d0e2a) (w 0x2444451892d131a 0x23b44a48901127a 0x54651800107c6 0x51c17cc00105f2)) (q (w 0xa8c1528eea87c7 0x2ddc0718b528e2b 0xe3c43b8b7f1822 0x50448088ed10ae) (w 0xbe4095800107c6 0x1f560a2801487c7 0x207e17c800107c6 0x30445bb81130e29)))) (q (q (q (w 0xe3c43b89c518aa 0x4f465088ed10ae 0x5406480d1103e 0x4480830b07c6) (w 0x21da17cc2f90256 0x240417c83e38316 0x6a431340018002 0x6bc1c342f9834e)) (q (w 0x39e2386c70d047a 0x334a38ac23f1bb2 0x1a8a40fc065001e 0x207c1c1482b98a2) (w 0x34c4d7481f8d46 0x240c29c88449123 0x241e1988c109183 0x2e32485c24b0e35))) (q (q (w 0x34431c49238526 0x130c5264927819e 0x65c0ca88009267 0x114c09f83b492bf) (w 0x21bc0c588f8876b 0x26362498f169317 0x3e024d3c1831051 0x26be1478291041a)) (q (w 0x6f41958de905c1 0x161c2e38d79037e 0x27160e28f268657 0x334a4f4c9ed06dd) (w 0x14b24f6c00f028e 0x10f429149f789c6 0xf7c22c896294cb 0x10f40a3852894cf))))) (q (q (q (q (w 0x2cce7ac8c3895e3 0x2b9a563c4a5158d 0xa7c30a4a6594ca 0x2b9c2208522967b) (w 0x21f40308524968f 0x2d5e5978ec696a7 0x1a3a559cab31cd5 0x24325bcc2191b9a)) (q (w 0x6e47c2490d8bd6 0x6ac0db8d629723 0x2e460d88b90836f 0x2a4057826300e1) (w 0x2e5e1d28ad084c7 0x231a5e4ccb71419 0xac27548239046 0x62c47e4bf7805e))) (q (q (w 0x23cc0cb880e980b 0x301660288729873 0x2a5470e80e912d5 0x304451a8bf892d7) (w 0x2fe654a8b4f132a 0x2a540e9871304fd 0x3d943348b988e27 0x30ee54a84811322)) (q (w 0x36923efc0cb0fbd 0x10045834c4786b2 0x3640808120960f 0x31ee14f83c498a3) (w 0x64a01bc1cb006d 0x1df4438419392be 0xb743fd89a892bf 0x1ce639c892085bb)))) (q (q (q (w 0x231a3fdca011c35 0x26a668088fb0e26 0x2806168822f0fcd 0x310a656cd5b17cd) (w 0x28041c04c4397da 0x7b46384a018706 0x1a4036824498e3 0x18409d81ac996f)) (q (w 0x276a65cc9bf1862 0x3c042e94cd3880a 0x3aa268cc9211236 0x7b42d54d6f83c2) (w 0x6b41bf4d7f880a 0x2fb462189dd0276 0x4fc09d81569887 0x1fee3fd8ad09b1b))) (q (q (w 0x34326d0c23b0359 0x37361e382930712 0x25b2499c4bd1265 0x8fc7ab496d8ad2) (w 0x1dc1538a6e9bab 0x37341e54e1d952a 0x30c403089be9b9b 0x394e1d88c269c97)) (q (w 0x6b269fcd3f123d 0x39761978a8f0212 0x5d20b8ca9502e1 0x2a5426b4175952a) (w 0x159e54a856689af 0x5ca2b1ca950ac5 0x2a540bb4173952a 0x159654a856482ef))))))) (q (q (q (q (q (q (w 0x136a2b0ca950ac1 0x2a5426e44db952a 0x136654a84d889bb 0x11c24ecca9513b1) (w 0x2a542394471952a 0x11d654a847488e7 0x29fa4f8ca9513e1 0x2a545374a7f952a)) (q (w 0x265654a899494df 0x2c62520ca951481 0x2a545944b19952a 0x2d8e54a8b629653) (w 0x1f924c9ca951325 0x2a543fc47e5952a 0x2d3e54a8b4e8ff3 0x2dca4e1ca951385))) (q (q (w 0x2a545f14b73952a 0x2ea654a8ba897c7 0x2d725e6ca951799 0x2a545e74b5d952a) (w 0x2dfe54a8b7e979f 0x1fba5e5ca951795 0x2a5460447ef952a 0x265e54a89969813)) (q (w 0x2e62176ca9505d9 0x2a541694b99952a 0x2fc654a8bf085a7 0x8e23eeca950fb9) (w 0x2a543624239952a 0x267e54a899e8d8b 0x1fda4ffca9513fd 0x2a5457f47f7952a)))) (q (q (q (w 0x2dde54a8b7695ff 0xaba0bdca9502f5 0x2a545e942af952a 0x2b3e54a8ace97a7) (w 0x377a450ca951141 0x2a544b84ddf952a 0x1aa654a86a892e3 0x3812735ca951d15)) (q (w 0x2a5444d4e05952a 0x289e54a8a269137 0x94a6c3ca951b0d 0x2a5436e4253952a) (w 0x39e654a8ea68dbb 0x3a92459ca951165 0x2a5479f4e83952a 0x315654a8c549d17))) (q (q (w 0x3ad2748ca951ddd 0x2a5477a4ea5952a 0x3aa654a8f469d4f 0x3d9275aca951eb5) (w 0x2a544034eb9952a 0x2a6e54a8a9a900f 0x3d3a4c1ca951305 0x2a545a84ecb952a)) (q (w 0x30fe54a8c3e96a3 0x31a000ca950001 0x2a547a840c7952a 0x30f654a8c3c9d9b) (w 0x2b52375ca950dd5 0xac1484a95952a 0x2b5616a8323035e 0x2972773c02b1ba5))))) (q (q (q (q (w 0x1e0426d4eeb851a 0x380455988609ddf 0x38061478a5c9567 0x5d250fca1f09b9) (w 0x95c3d74ef580ee 0x11ca77bc6190c2e 0x1a40af4b899712 0x1dc15389f09e1b)) (q (w 0x140428387549e2f 0x3c661f384728a03 0x297278ec9fb0acd 0xcc41498f279d02) (w 0x3ca61e48e1b078e 0xa2c68e82330ae1 0x2472796c2ab18e2 0xb2c6f14f2f810e))) (q (q (w 0x159422886169bc7 0x3ce6243878d0f7a 0x11ca79fc4811239 0xbec25f4f45810e) (w 0xbee355832909ce 0x2b427a3c4550919 0x15240b34f4f8a5e 0x3d4609881728a93)) (q (w 0x24727aac0e50d79 0x8347474f599572 0x3d960c588749eb7 0x43a4e3c9c702e9) (w 0x159a7bdc009001e 0x12047c0c6e10f1a 0x2f43a54f83952a 0x7ec13c474b895e)))) (q (q (q (w 0x7c0fd8ca89f0b 0x9f413d80b5009e 0x26d438b817502e6 0x13c35e4ca985d6) (w 0x9f413d80b5003e 0x1b844c08a9502e6 0x29542b24f8d810e 0x2c4458ca09f1f)) (q (w 0x3e4610187ae9117 0x3e5634586ab12a9 0xf227cccf851c7d 0x32a63a383cb1952) (w 0x3b3e3a387171d9d 0xcb217dc2fb0d01 0x13ac17d84210ffa 0xf127cdc51506b2))) (q (q (w 0x1aec0da83330716 0x7340e8821b0442 0x1d1c38b827d04f6 0x270c4fc85609f3b) (w 0x13440944f9f89ee 0x3d967b288fe9f43 0x3e8e09084d10161 0x5dc7d2c9b51cad)) (q (w 0x3ea651a8b4e9f4f 0x35727d5c33b11ad 0x120478e4d5d801e 0x3eb614989709e3b) (w 0x11ca7d7c22316b9 0x12042b38a5594aa 0x3b661c48ed89f63 0x386a5e7c40d179d)))))) (q (q (q (q (q (w 0xa7c5204fb3874a 0x36fe16a8dbe9483 0x3ed616a837b17a1 0x11ca73dc1451cf5) (w 0x3a4c1484fb7935a 0x8ec1918da90516 0x3ee608588889d27 0x3ed63dc8fb51dcd)) (q (w 0x6aa7a7c3891e9d 0xcb419481e905aa 0x3ef60f585aa9f77 0x5da7dfc3510651) (w 0x1e0c26e4fc1943e 0x1dc44da81728f07 0x440068d969f87 0xd741ad8df89b2f))) (q (q (w 0x95c12783729f8b 0x113e22788229f8f 0x11c2411c0c91111 0x28141b94fc39f86) (w 0x188c3e687f89f93 0x3f3629785649f97 0x2e924b5c18312d5 0x8f46e64fcf853e)) (q (w 0x3f4e5418b729fa3 0x23ca7eac2331bf1 0x2a0c4eb4fd79e0a 0x3aba4ebcb731cb2) (w 0x60c5884eaf8466 0x1fc45bc8d189623 0x1fc64908f010f6e 0x5da5bcccbd169d)))) (q (q (q (w 0xb4438c4cbd810e 0x2e0472b47199b7a 0x2bb65768b729703 0x395a4b4c96902e1) (w 0x14bc0b04fd99952 0x1ed45b94fdb8712 0x17ac7188b549fbb 0x3c6678c85a896ab)) (q (w 0x3214148821100e6 0x34c16f4fdf83c2 0x3f8e24585649fc3 0xc6417380b70d71) (w 0x1d1c39683c7062a 0x396472b82a50546 0x3f9624085668d73 0x270a78ac52f1e29))) (q (q (w 0x11c36c4fe78ede 0x5d407a812c808f 0x3e940b94fe982e6 0x3fb621d878e9fd7) (w 0x3fbe1d783ab1a0d 0x23ea7f8cfa90d25 0x87c5504ff38efa 0x5cc1b9804b0032)) (q (w 0x1cd44e186e916fe 0x13d43aa4aa1969e 0x14e43624ff589e2 0x3bbe77789c29fef) (w 0x2942a44ff987e2 0xe447f840a5807e 0x3fc631e87f68a93 0x3fee2918d730a4d))))) (q (q (q (q (w 0x29823f6c17d0fd9 0x2341584ffd998e 0xf1a7ffc6950522 0x16c56a496992d2) (w 0x2c4a56ac3230522 0x300c0f58c490aea 0x175a589c23b047a 0xcec46e45d79fba)) (q (w 0x39644324fdd91da 0x24040be8856a003 0x2ce659c8e56a007 0x2d72802c63d0c45) (w 0xa7c13c5007857e 0x9ec0ba8dda84f3 0xe6a6edc717136a 0x5ee15f817b140a))) (q (q (w 0xe6e6f68a191635 0x136c26e84ad092d 0x1a3c25c864c940b 0x38c43f483910a92) (w 0x1b0e3618ae49433 0xcdc1c68e3b02e5 0x25c44da80f50666 0x402672b8a7f1cb2)) (q (w 0x34dc1b8838b0d6d 0x29e474f500b82de 0x2a7c8058b7f16c6 0x20c74fce570d8e) (w 0x40241c6833700fa 0x38c439e83c90796 0x115622a8be4a013 0x3c0a288971a75)))) (q (q (q (w 0x1b0e3618e1a97cb 0x2d92805c5450f1d 0x66c6b8500d8a42 0x403e7998fe49ae3) (w 0x1ee2808c4fd1f15 0x404e11e828d040a 0x11d280ac13b02b9 0x10c45ce5017810e)) (q (w 0xa4c14f8e00973b 0x162c2c486a6a033 0x3e450f8a86a037 0x14a4558852c943f) (w 0x322e64587f89563 0x219278bc1871e2d 0x20ac1c48a7f12e2 0x1cc07186950526))) (q (q (w 0x2343d4805b0056 0x15ac7e5501d8646 0x407e24088a09f97 0x21e23e7c7cf09b1) (w 0x408643988690ed2 0x21a2400c4f91001 0x207427c90239d9a 0x26546f384d8a04b)) (q (w 0x2b626f3c7f9143a 0x132c6f35027853e 0x40945bf8ced0256 0x40c07180531e56) (w 0x2972812cf250216 0xc8c16b90251f6a 0x3c94085831f1ba2 0x116e22d89a09f6b))))))))) (q (q (q (q (q (q (q (q (w 0x51c40f84e116d9 0x1ce44f8481f8012 0x178a4d0c86911e6 0x3a94479443f887e) (w 0x2a5443250258e4e 0x40a63a389b50792 0x405e54a8a59202d 0x12fc33183df168d)) (q (w 0x1aac7558fb50592 0x407414844bf85ae 0x198e7da83230476 0x36ea520ca4110c9) (w 0x138434085871d5a 0x150c5b689ed0a7e 0x2d1e02d805f0a52 0x1174083819d1655))) (q (q (w 0x14a455889ed07b2 0x2d1c64a8c93037a 0x1aac18f82d7097e 0x198c049805500be) (w 0x1567da805b0706 0x217c049d0251481 0x13bc1c183891e56 0x2906043887093db)) (q (w 0x41c270814713d9 0x262c04949ed81c6 0x149c5b6852f08ae 0x12ac0a383830712) (w 0x27b408785170a32 0x297400480e309de 0x85410880a68127 0x1ea409f8dbb00d2)))) (q (q (q (w 0x115e2c3817908a6 0x2ac23289711cf1 0x21ec02c843d091a 0x36ec2e182150422) (w 0xe2422b858714ba 0x33a423849ed8706 0x33944d090290ee2 0x109c7a349a188ca)) (q (w 0x2ac08c819c9657 0x10c44d08b2b015a 0x3254649826700ce 0x38c1c1838913da) (w 0x115c3318a5d0d56 0x3ed40a38fb500aa 0x154049868080ab 0x3ed418f82d505ae))) (q (q (w 0x1a0202ac4bf0cc6 0x29c3d44093903e 0x30bc055411982f2 0x99e032805700ba) (w 0x376c4e387c71339 0x464133846519ca 0x1f9c2e182150422 0x19404985ad0b0e)) (q (w 0xddc1bd823500ae 0x12fc02a821900ba 0xb2416b866314ba 0x1567da831f01c6) (w 0x178202bc29f1cb1 0x26240ba4093847a 0xc7e55c88de84cf 0x11ca22bc3571da1))))) (q (q (q (q (w 0x10547c844bf890a 0x207e14f81a08cc7 0x262610c83890396 0x26761038a9d1bf1) (w 0x34740048cc71a59 0x36045bf49a183d6 0x104430949ed94fe 0x3b426d4b47881a)) (q (w 0x33c0d640ed89f2 0x341c0ee8d68985f 0x2dfc4e58b769927 0x16862d087fc9397) (w 0xcba3fec0550659 0xb5c66c8e23133a 0x3446188af904b6 0xcc57b40d1963a))) (q (q (w 0xb47a44d07806a 0x2ba44d7885c9ad3 0x386433b865b0d32 0x2a6a32dc2d70c66) (w 0x19ec48f8d8189fa 0x196c2ba85a90b5a 0x20a448989170662 0x2464808891e8cb7)) (q (w 0x96c6fd89d106ae 0x4ac57c8c31153a 0x270439e86e11622 0x60c32d87b914ba) (w 0x42c414891310d2 0x341c16b8af70206 0x23cc6b48dc10662 0x2cc44b682788cb7)))) (q (q (q (w 0x25b669283010432 0x38641c4856912cd 0x25b46fd8e530fea 0x2464198891f0b5e) (w 0x21223fac8f3053e 0x94c6138967875e 0x37ec64789210996 0xd4c33e83590d56)) (q (w 0xcc468380090fea 0x78c0e588f31b82 0x196c0f781e914ba 0x86465f87e28feb) (w 0x247c4df85af0ce2 0x386431d86770d32 0x24643fa85750c66 0x72c0f481ef14ba))) (q (q (w 0x370419888f30cb6 0x1fd6000865b85ae 0x36b456480d10371 0x2bbc3fa83530cee) (w 0x81c48b865b05ae 0x392c17689668feb 0x225c27581570996 0x2c7449085730b46)) (q (w 0xd643558dad1662 0x196c1a9867d0cee 0x297414f8207122e 0xc8416b87f5145e) (w 0xec435642ed91e6 0x55c72582fd1b5a 0x2cc458e8573112e 0xb5c5178207122e)))))) (q (q (q (q (q (w 0x15a43f845a38642 0x293c1e28e190e8e 0x8d41c4869904d2 0xcc447982d71c96) (w 0x28bc5f246778c76 0x1fc632d815705ae 0x8dc6138269149d 0xc046d686770fe2)) (q (w 0x297414f82ed0b46 0xc8410387f5145e 0x23cc48b865b05ae 0x36fc12d8da285db) (w 0xc8676d83868603 0xc040ab8235846a 0xb5c17683290cb6 0xc147bf8b228603))) (q (q (w 0xca432d83011bf6 0xc060f282d705da 0x168e13c87b31a31 0xeb42d182190641) (w 0x312472582351bf6 0x2cc458e85690ae6 0x7940e588f305ae 0x196c18081eb14ba)) (q (w 0x8d616b82ed0652 0x386c1e4892314b9 0x5f40b886e10e7a 0x4ac6c6884910d2) (w 0x23cc16b8dbf070e 0x2a4461c417d81c6 0x269c434430182f2 0x68418081571362)))) (q (q (q (w 0x29740138b4b053e 0xe240be82191626 0xca40e588f30cb6 0x8d611a82d705da) (w 0xc0651f8da302ad 0xb5c1768329046a 0x13f450b42358cb6 0x21a431d89130306)) (q (w 0x245c0ab80d10212 0xb5c180838911e6 0x37d47bd40d1923e 0xd541ab882901a2) (w 0xbf40be825b1bf6 0x300c19883010712 0x196c16b823515ee 0x26743698a3a81a3))) (q (q (w 0x81c16b8af904b6 0x368c0d6417d85fa 0x5f46184235937e 0x5f616b8329065e) (w 0x23f447d8fcb11fd 0xc061bc8d1285db 0x254a190c1c31a55 0x13dc4c343798d56)) (q (w 0x196e2528d3a8b47 0x11a33bc4f70ac5 0x27405a80f7029a 0x11e3c980771dea) (w 0x181a04ec7fd064d 0x8bc2bc86a708b2 0xe0c1c085270a52 0xd54192414d8d56))))) (q (q (q (q (w 0x27222cc10303c6 0x6722bcc1e306ae 0x2ae05680ab0076 0x8d2087c4a3021d) (w 0x162412f42359c96 0x43e254810e84bf 0x32942518f530ae9 0x1ece40984528c0f)) (q (w 0x33623f8c3b317b9 0x44c79547f5801e 0x225e1a88b168ffb 0x299a491c00b1945) (w 0xf64583496788c6 0x26760078e7a92db 0x24ca4d3c6291ed5 0x694378493387b6))) (q (q (w 0x27461bd8ad48de3 0x26323a5c3d10e95 0x199c00043d187a2 0xf761ee896c931b) (w 0x222a4b6c1871c39 0x199c063488b8212 0x285e0838f9a818f 0x5ca195c42b0655)) (q (w 0x14546da442b92e6 0x28ee218895c92e7 0x1b4a533c08714b9 0x21821d6c3b1075a) (w 0x2ffc23847c18f82 0x12400d898e9593 0x1dec7078b71073a 0x26d439683c7150e)))) (q (q (q (w 0xe6464e4ad58e8e 0x2c1e31d899295df 0x1fba210c4210b41 0x3fdc7b745a18bd6) (w 0x210a588c9971e7a 0x14bc29c8529140e 0x2c5e3ef86349627 0x3212591cf0f02c1)) (q (w 0x2972598cc790422 0xb6c31c4be59d62 0x8143cf42db894e 0x2c00780908f3f) (w 0x29741178290984f 0x2dfa61cc07319ca 0x21c5f24c7981d2 0x30e60398c3917cb))) (q (q (w 0x323e0c484830d89 0x114a64ec2e5131d 0x275a651c17902c6 0xf8c4804cbf854e) (w 0x34963e0887699b3 0x21da695cfdd1189 0x22f26c6c8711b66 0xcec58d4da38666)) (q (w 0x36fe1558e769b5b 0x21946edc2a71009 0x38667c081729bf7 0x212270ec1010fe5) (w 0x25fc6284e238902 0x39ee153897098a3 0x774524820d1805 0x247c7988f8a9493))))))) (q (q (q (q (q (q (w 0x352755c9191052 0xe9447740d58202 0x135a531ca631086 0x33542964ead87e2) (w 0x97c2f34cd58a52 0x286c26e425f8bbe 0x3e44384a1b8636 0x11045c94ed191a6)) (q (w 0x3240d886389727 0x11042738527192e 0x3c3e7ba84a316ca 0x256c22483cf1811) (w 0x2a2c6a08ed09e7b 0x135c68884d909ae 0x3d2611f8ffe9a83 0x398a4acc95912e1))) (q (q (w 0x3d4e2b1856708fa 0x1a4c62f82550d6d 0x317e1e483c703fe 0x2c247b5c4171cc5) (w 0x12047c68ab91fca 0x1d144fc873d053e 0x1bc27bfc3911c36 0xdc41b7804f0496)) (q (w 0x20741a488769f03 0x3e361988da51f17 0x26fa0a8c41302a1 0x14a122ce4b048a) (w 0x3e6e27784f71b6a 0x3ed615582ad1a11 0x3141bb8d27023d 0x151463440c58196)))) (q (q (q (w 0x3ed42298d5301b2 0x1fca634c1791e56 0x4ec52b803d133a 0x1ab23f9cfb51aa6) (w 0x354c06287f306ba 0x3ed4229803d18d2 0x110c6a540c582f2 0x1d6c06c815d00de)) (q (w 0x114c047808d076a 0x5823f9cd9f02f2 0x4ec06c82071f42 0x2bc4378d53051e) (w 0x3143f98fb5007a 0x3cac0bc8fb508a6 0x1c646ec40c5837e 0x321c7da837f0eb6))) (q (q (w 0x9bc4e48d9f17de 0x38cc450471986ca 0x38c18b83c3077e 0xec51a86c1023e) (w 0x21843ad8b4f0ff2 0xacc16482cf05ea 0x2f7406e886502f2 0x2fb438c887310f2)) (q (w 0x3cac22980c51dfe 0x37dc6e486028fe7 0x3424117806d04da 0x5e45f687f31f6a) (w 0x114c0628eff0e32 0x180e06c901484db 0x218469280e316c5 0x2a7415982c9023e))))) (q (q (q (q (w 0x37435581431be6 0x37477f886f014a 0xcc42778a9a814b 0x21c408f81210b5e) (w 0x1d6c01d8c711ab6 0x2fb435588771c4a 0x29677f80a501ba 0x23c1fac03b07e9)) (q (w 0x34246fb875b0e33 0x9b45f680a51f6a 0x3cac06284531dfe 0x16bc6e240a582f2) (w 0x235455f894e818b 0x3104480426d91fa 0x282c4a747f391f6 0x16cc2d888a31222))) (q (q (w 0x186430b857f0b5e 0x2dcc4fe847490df 0xfc42b5877c9393 0x1b4437480469417) (w 0x11e5b989c312e2 0xbfe09382ff0241 0x23ca368c07317c9 0x22ca55fc849071e)) (q (w 0x341c2034bdd8446 0x300c10985a897cb 0x34444af4bed83ca 0xa7c30b495f90ee) (w 0x31a61ac8c2c9883 0x3b12683cecd123d 0x354e2b2898509ea 0x1d5269cc00b1a71)))) (q (q (q (w 0x12d43be85ed081e 0x16bc6d9856b0c26 0x1adc37d81d91d6a 0x37b41c5801f117a) (w 0x25e472b872d1982 0x38c43de87f915b6 0x387a6e2c2a50546 0x11342e84dc981e6)) (q (w 0x7ec2cb45d1888e 0x27c30c45978406 0x27e77b84170832 0x106616c80c9145d) (w 0x358a6ecc573124d 0x15ac4734e1f965e 0x350c46a4e3391d2 0x3bde27b89969a87))) (q (q (w 0x3e864fc852f1fc5 0x22227e5c2231371 0x15927eec101020a 0x1884529878d1f2e) (w 0x348669089c89fc7 0x2e9a7ffc7090459 0x3e5c67350118946 0x40763c089c2a02b)) (q (w 0x4052812c3511a2d 0x23ec47a89c30ede 0xbc68f901111e6 0x2222814c073005a) (w 0x295a815c05b027a 0x1cc690502d93ba 0x40ac296843111e6 0x2ab47fa4d21a052)))))) (q (q (q (q (q (w 0x339c75684790abe 0x270c4da876f0f02 0x23dc03988f31cae 0x114432888711e2) (w 0x348424784a91112 0x34862c684cf2052 0x10e44fe844719cd 0x4c47a88a750dce)) (q (w 0x3dc35e876708a6 0x23c40988fc101e2 0x3f064228865110e 0x2be44638453143d) (w 0x23cc79a8fc111ba 0x17402f852d091e 0x21942e48073008a 0x3f06690858d099e))) (q (q (w 0x14bc21884531fc5 0x12a4293852d11e6 0x40a40398fc11112 0x3e947a84fc19a42) (w 0x2194039845311ba 0x16c4448145108a 0x34868148d211f82 0xacc07c81cb1671)) (q (w 0x2ed431c88c71a3a 0x15cc55e88890952 0x40a42678d2111f6 0x37647044d2190ca) (w 0x2af465288890196 0x23d481488f90ae6 0x3cac53f4abd9a42 0x2b5c071805f1fba)))) (q (q (q (w 0x219447c80731c12 0x327a7e0cd2111ea 0x3f0402d88890192 0x348447a84a32052) (w 0x16bc7904abd957a 0xbac19b809e9a43 0x396474889970f7a 0x65c52e8e3112b2)) (q (w 0x177c4de85e6813f 0x169433c8b32832f 0x31d46be83e492b3 0x2cce03b88f2937b) (w 0x2e562508c071729 0x1862232c46515b1 0x1d46544c759fa6 0x12ec0904075853a))) (q (q (w 0x252c1d28850853b 0x2e5e29c8b968977 0x36326bec67b0139 0x84c6d44d8d954a) (w 0x3f062c3832d065e 0x1d5a7f1c3491879 0xf8e1f1829f0dd6 0x31f203ac0751cad)) (q (w 0xd447704c7d8016 0xa76260829c9dc3 0x343a814c2b30d61 0xe245318a5d0526) (w 0x343e1e389c10796 0x2974043829f1fb1 0x211c41d884d03d2 0x3f640a387769fb3))))) (q (q (q (q (w 0x20e404e88451092 0x26ec7024fd988a6 0x200a4ddc29f1d4a 0x36a41c483671cf6) (w 0x7a40ee8fbb1056 0x3f6422989bb14ba 0x2114427805505aa 0x2622415c09d0396)) (q (w 0xe1c11d8a5d08a6 0x20ac51f809d108a 0x3dbc4ca4989828e 0x3df4064885f08a6) (w 0x26243bb8c491502 0x27441583290062 0x1b1430785489057 0x211442c89899426))) (q (q (w 0x1aac41589bb9086 0x2fcc448885f08a6 0x7a46ae8ebc947f 0xf2470d829314ba) (w 0xdc4399873d08a6 0x298c194832d0566 0x1aac4158843108a 0x29725f9c12b147e)) (q (w 0xf2470d82931aba 0x1b840b888389edf 0x298c3bb8f6f0e7a 0x28fc355882b108a) (w 0x114c5f980e30256 0x214a5f9c82b1912 0x200c6788c5719ae 0x335e42286ab10b2)))) (q (q (q (w 0x3df64248f7f14b9 0x17c02e8cd7011a 0x2164423883b109a 0x2ac266bc8450d56) (w 0x335c355806700d6 0x210c5f984531072 0x15ac5e9406b9056 0x15d45b388551fb3)) (q (w 0x27a2815c85310a2 0x40ac6f28f290566 0x3acc1b3823f0022 0x1aac5318859109e) (w 0x2114229883919ae 0x864415884317e6 0x40ae7bf884893d3 0x213403589e91ef9))) (q (q (w 0x1aac42c88471076 0x210c42284531072 0x2134815406b9056 0x1aac42c88471076) (w 0x2114229882b1086 0xa4c50949e99072 0x27a452e828d1efb 0x1aac42c806b00ca)) (q (w 0x2114229883919ae 0x1ae415884317e6 0x1d142208fa10a51 0xa9c62b8ba110a6) (w 0x2164035880319e2 0x114c41588430d56 0x28b2035c84517e6 0x21247bf8a5d1efa)))))))) (q (q (q (q (q (q (q (w 0x114c41c806b0eee 0x21344158843147e 0x1aac42c88471076 0x284c42c406b908a) (w 0x2042415c8450d56 0x20c7f2807d081e 0x10c4424862112ba 0x20ec426852f18ee)) (q (w 0x2cc3558859108e 0x27a655c88489023 0x28fe08085151605 0x26244fe878d1021) (w 0x212c3bd86e70dc2 0x21044b5881b147e 0x1aac42c839100d6 0x217c4c44811908a))) (q (q (w 0x211425488110256 0x2122408c6ab10b2 0xe6c19986b713da 0x2164423883b109a) (w 0x210442a88450d56 0x1454522496b80d6 0x3e440d8053147f 0x20444b580e301d2)) (q (w 0xa8c152806b1082 0x4d454f4811908a 0xa3410c88b31526 0x20443bb8017011e) (w 0xa941518a5d1006 0x20ac149829f054e 0x1ac4208847109a 0x211435588590722)))) (q (q (q (w 0x1eba408c4531072 0x379c20b82a50546 0x214c5cc88a11cd6 0x8647528a5d14ae) (w 0xe1c07c838905c6 0x215442583811d3a 0x39d456380d30862 0x20ec297885f18ee)) (q (w 0x211435588590cce 0x114c41c806b1082 0x204442184530d8a 0x204442181451c46) (w 0x12241cf8d889057 0x265c11c8b810a62 0x206c19c8195132a 0x20ec42684ef0a2a))) (q (q (w 0x21143558859108e 0x29724b5c06b1082 0x3964149829f1ab6 0x114c082881b0672) (w 0x1ac420884509d6 0x1712522c82b0eee 0x130407081bf060e 0x49411c881a81c3)) (q (w 0x1004014901901c2 0x211452280350066 0x25ac5fb806b1082 0x2912014c82b0eee) (w 0x1ddc4b58029080a 0xa9c02340299056 0x200c67888391092 0x211c41d8dbd031e))))) (q (q (q (q (w 0x7b44258843108a 0x297403c809e808f 0xa9c4508853008e 0x1634422883b1006) (w 0x27e07c8a7e80f3 0x1ac4208839010e 0x4064450885281c3 0x29740f68047011e)) (q (w 0x212403c845301c2 0x211435588591c46 0x204441587771082 0x11e014884b00d6) (w 0x3e403cd01d09b9 0x21041f8848f1072 0x2124014884b00d6 0x2122014c04710a2))) (q (q (w 0x114c27780479d9a 0x4ac3bd883881c3 0x270c36286e910be 0xa4229806b1082) (w 0x1ddc0708b651096 0xa671180291056 0x1b12035c4a310bd 0xa7c77540e188a6)) (q (w 0x214c45081258526 0x2164032805f0882 0x120401488450d56 0x298c7b743079092) (w 0x14bc294814708a6 0xc1c72b8747108a 0x120407086ab0052 0x196440140299092)))) (q (q (q (w 0xa4c1538a5d1086 0x21641e589c11636 0xa419888450d56 0x1d144fc89e881c3) (w 0x206a183c45301c2 0xd6c095884118f2 0x17160148a9d06a6 0x3544424896d1005)) (q (w 0x21041af80e9041a 0x206c0148331108a 0x21247818d0e86bf 0x1aac1ab88119e0e) (w 0x20ae0148331108a 0x20ac1af835d1021 0xa419888450d56 0xd7e41c84530b8a))) (q (q (w 0x2a2451a8ad110a5 0x343c6fb873f0712 0xcc442286ab10b2 0xd7c3bb84530052) (w 0xeec6a5473f860e 0x17141af87770e7e 0xc1c355883908a6 0xcc47618848860f)) (q (w 0xc1c52e88450052 0x114c35589bb08a6 0x1b843688172860f 0x344248d0f0e7a) (w 0x2114427835306ae 0x114c09580290662 0x31dc0a488390eee 0xc1c29786ab0a52)))))) (q (q (q (q (q (w 0xd6c1ae8f0686bf 0x3a439e881b1a1e 0xcc44228b7f1c62 0x1aac294812b0052) (w 0x210422983070a5e 0x21521afc83906be 0x3f40298acb1eea 0x1af436b85011fea)) (q (w 0x261400c80b7000e 0x27e40b9817106e2 0x1cf43a286e10e66 0x20e4531884301c2) (w 0x213402281471c46 0x14d442288471076 0x1aac294812b10b2 0x38622983070a5e))) (q (q (w 0x1b8441c87931091 0x200c15383cb0e7a 0x4ac22980e106be 0x2114183852f0a52) (w 0x3c1a070c0290662 0x171475889af040e 0x200c039808714ba 0x213c4248a431f86)) (q (w 0x38441c84310052 0x30e431040fd9c46 0x343c39e884914a6 0x21141ab831d1e0e) (w 0x3a7407084310662 0x3f40958a9d0d56 0xc1e41c802908a6 0xb7c711806b0ac9)))) (q (q (q (w 0x27e45b880531c5a 0xcc439e8745142a 0x1aac74e82b30cfa 0x114c07e812b153a) (w 0xc1c42088390052 0x8642f58aec80d7 0xe246cf8d0d10a6 0x27041e3829314ba)) (q (w 0x2164229806b0796 0xa419888450d56 0x2e02035c0e10862 0x298c01480e18662) (w 0x114c03586ab108a 0xc6407a8a9e8053 0x210c41c81cb13be 0x297440186590d2a))) (q (q (w 0xa7c15382a50546 0x1d1c39683c50526 0x21344208e951cae 0x1140148857108e) (w 0x3f60df8ae280d7 0xc1e149845312e1 0x1ac4c681eb0d2a 0x1ae004802910ae)) (q (w 0x2d8434e80630705 0x114c752431d949e 0x265a035c06b14ba 0x171614f835f93ae) (w 0x12040148857029e 0x215c22982ae8cfb 0x14a368c0291082 0x215427b852f1eea))))) (q (q (q (q (w 0x1946e289970d8a 0x39dc092884310a6 0xf04401808d0cb2 0x12043688293054e) (w 0x20ec42688411d2a 0x1ac0148857108e 0xd7a035c67d107e 0x26340f586950526)) (q (w 0xa442b814f0902 0x1ac33e883f0012 0x14a035c849108a 0x1a5c528414f96ca) (w 0x12a458586310a4e 0x31bc5b2435f924e 0x19f60188cd08c63 0x1a5e66381ed1931))) (q (q (w 0x1b460f78e1f0659 0x1b5e2d382131ac5 0x85621682150b8d 0xa4198832d1d29) (w 0x264c259868c8e7f 0xf1457987550c8e 0x16e471887e90e7a 0x1a3671887bd0c2a)) (q (w 0x129e25389b309d9 0x53e27784f7029d 0x200e08081050eed 0x1dde03584a50eed) (w 0x20fc14782931749 0x1204422873f1f9e 0x200c01488570b5e 0xd4428884900d6)))) (q (q (q (w 0x13ac3bb8bf717ce 0x34d402988030dca 0xa442b806b09ee 0x1ffa014c45309de) (w 0x1ae1a183470cda 0x31f239fcf1d1381 0xa402347778206 0x391c2f0402988a6)) (q (w 0x26e472a8e66808f 0x7223ffc22313a6 0x6d437b8e550e26 0x1ffc14b829b0d6e) (w 0x21e23ffc2231c56 0x1e2c31a48039732 0x2c5c340478b9816 0x206e2518ffa9023))) (q (q (w 0xa1603982851e31 0x2862415c9ad19d5 0x22f430e883b8fae 0x17ac66d85d31526) (w 0x395c3638b730f6a 0x20ea41fc39116aa 0x5a418b483b917a 0xccc15a8b1b16ee)) (q (w 0xe4472b872d0e8e 0x22f42448754908f 0x212e42385490896 0x20fc30e8eed0c29) (w 0x2a0c66d85d31526 0x395c3638b730f6a 0x112c1c88b550972 0x2cfa426c5eb0a92))))))) (q (q (q (q (q (w 0xcdc225884d082a 0x2a0c4f088a10c2a 0x12e472b874716e6 0x17ac2a4839116aa) (w 0x173c4ad891e882b 0x6426d484d8ede 0x10dc24a86bb08e6 0x21343138b21017a)) (q (w 0x228c3aa8411082e 0x1e043b7893d1222 0x1f2c5b987b51386 0xe445aa84b9169e) (w 0x23b411385eb0a92 0x1eba113c7790ece 0x89c1ea8b4d0ad6 0x15245b987b50c22))) (q (q (w 0x23b42f5883b117a 0xa9445182a3036a 0x212c43b4227927a 0xafc56582271732) (w 0x228c20a883f1076 0x395c363893d1222 0x15241c88b550972 0x89e476894f0bd6)) (q (w 0x23b4113884710ed 0x183c46687dc844f 0x318c71d44378c1a 0xde1f380368fbb) (w 0x20fe14c83451cb1 0x211e2978bff0c41 0xa7c72b8f2f1951 0x22fc49c890f113e)))) (q (q (q (w 0x2e02425c8ff1eca 0x48c0b083310712 0x14bc7c784708247 0x213629685270862) (w 0x10c43c68fcd0a45 0x4ac0b98fc30dc2 0x1b7c0a8484d909a 0x270c5a88ff71702)) (q (w 0x212c43a48558a72 0x265c65f83789097 0x3e544a948bf8916 0x14247f188fe919b) (w 0x25ae27b8ecc9223 0x1aac4a98f65123a 0x4042fe812292db 0x29a43b1819b01b2))) (q (q (w 0xa4c6cf8e7718e2 0x205427789d70a5e 0x120445f8ecd0d8a 0x25b449588ff123a) (w 0x1aac4a98f650712 0x3d9448841239096 0x1aac4a981231066 0x113622689b68247)) (q (w 0x23322fececd1239 0x120430b83c913ae 0x196414988ff1572 0x205439e878d0f7a) (w 0x247474185fd1c62 0x212c43a80e31eca 0xe241e488fe8bfb 0xa4c0188c9706fa))))) (q (q (q (q (w 0x4ac039828d0522 0x38c45bf8a7f0e7a 0x1d8a1bec0e31096 0x3d6240ac5fd133a) (w 0x22fe718878d1eca 0x23fc1e483890299 0x1cf409588bf0a5e 0x21d40718e3116fe)) (q (w 0x20546ad82931eca 0x17ac2ea414d9096 0x53429489550862 0x22fc3da812b0a5e) (w 0x25340718b7316fe 0x21d42fe837d0432 0xac3dc414d9eca 0x32452b437d8062))) (q (q (w 0x5341be8763192e 0x21d20a6c84b0bfa 0x3a222fec0e302ea 0xe441c586b70402) (w 0xabc5c0897904a2 0x23fc49c889f0ff2 0x12047fb48158fa2 0x3741ad8308917f)) (q (w 0x24461ac8328919b 0x3b3424084d308e5 0x26b617a8a2e92db 0x2d024d7cf550a01) (w 0x17b45e58b4d0b1e 0x21d64f688748b1f 0xf9c23685fd09d5 0x17f67b285cb0b2a)))) (q (q (w 0x38c0a6887511d5 0x17f44ae83e709d6 0x364c2c78b411472 0x24e4487889f128e) (w 0x38c43de87f915b6 0x1ba45b987b513fa 0x1b1425984ef1386 0x254c27b892b0a0a)) (q (w 0x1ae20a6cf65132e 0x188439086dd102a 0x27f449c889f1752 0x265c28284f716e6) (w 0xcec7188f6513b2 0x58f91fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354878382214),(1,2312447264809442618846977190068263),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1116972981198831736),(19,126455515504777),(20,1277980),(27,5534662808035803062311),(35,1135036313881780394),(41,1753174),(42,1121499123834839191),(43,35737886384160),(53,34714767393886764328908164866588571771221077073954),(58,247607957531388113819781029905),(60,47834259308566),(69,1582191371073917348503010435743750),(73,1062978719843836079),(74,9335146994218279608473),(77,8670987639222433071242),(78,1121499123901980838),(79,391843406298734606),(82,842269347316768798),(85,62870636576515928840306823),(97,121508115734677),(98,36573806464478870050832398),(99,1035928528602734624),(104,133603213631566),(106,64987511238522682488291475),(109,64383048328715367900954771),(112,101709188136992),(115,1012654900665982928595003260938),(118,1540278906014588953),(126,12148154512),(135,1094490718129545350),(140,792711609139134497),(145,9335142501614976122941),(146,93468018352177),(150,123615100178952994481725446),(151,4612167954170353516576),(156,34457485285851971472023562),(166,74962330076129277894066255),(167,115457781604441),(168,25942769225122153660669548427196984680334556897306),(169,100059920646177),(171,80273610948686),(178,127001244287006),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(189,37783174879836731571675161),(190,1094477526070411414),(192,2914918847062709837841),(198,10470228001),(199,10470162465),(201,10201727009),(203,71032730740451889146880014),(208,19647258394225192691089440),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,13578425000093626638381),(218,14905419600110310195234),(219,9150625516328473149574),(220,95117554827398),(221,99515601338502),(228,194621209362531),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912192706764806),(248,8523413684433464967302),(249,129207784300683),(250,1035927981128999046),(261,128104850071694),(263,62870562861605474578579596),(266,16644907145),(275,74962034730071763123183671),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(280,601694174053664785228046057536),(282,8965964399369407094918),(284,35737819283481),(289,837765199746654346),(290,73450877464594764998754476),(291,1053944578930204810),(297,562998336295469085),(303,1058470170803470504),(305,515044717463179285298995609736),(307,1589788262728384526),(309,16913375373),(310,96723216208173269390852128),(316,1360122824748253222),(322,827014072463364667529470017615),(334,7859263322892843270280),(336,76472970648196653763477643),(340,2028399432408039214169089823227920),(343,544971292731113504),(354,11289920813158069854226),(355,11289920815357093109778),(361,517972787932479526),(365,1094498968694907027),(366,4381461043096104420541146531512456),(367,1089971177462849682),(368,1089973376486105234),(372,921139219441970303187357958226),(374,8929278100439850025010),(377,126034796609696959604080660),(380,203417369329699),(381,616567288136468207895427080342),(383,7969808679346279465096),(384,851283145722814619),(385,121508719665298),(387,97317248573500),(398,76473524266718036718076043),(399,1585369329590288416),(400,9335142475223409205418),(405,5030636815113080754887908329177234),(415,136353804386393),(431,136355751149715),(435,96218878451851),(444,139104462241906),(446,1058448728514551943),(461,309519768837001462063827255318),(468,2515266397298923014271456770277404),(470,1139535512979595432),(474,102814740168737),(488,2332724718724998253256490438705158),(489,29922832695026112912244742),(491,14794739153262386675778),(494,118210990121095),(496,114912522731674),(497,9150620932459060387873),(506,435807185773817442327222927495),(508,12027664488512367419398),(509,12027736546106405347334),(510,12027736550504451858438),(522,170161124050871441018041038352705722384418),(524,8966158051953823932563),(525,127243279833567804797796360),(528,15637995687),(532,435805674616520401644369838214),(533,19647258394216945615585294),(535,7969930299079226622057),(539,20771641892936387144240437206897147936),(540,1486246156249423882),(543,1062978718434410635),(550,2515288693821595278891962281033762),(551,136351656902713),(553,1277985),(554,7564079388915934544008),(555,9187573050422951600297),(556,824256599686324359),(557,111611974221965),(562,13577452225323229380655),(567,1139547059998621724),(568,1504246261309063182),(569,1504246261309030414),(570,1504245711217672206),(586,1522263958689046546),(587,1522279351851835410),(595,8966158069546546806931),(603,64987511112381206024683534),(605,9298194926832661831741),(607,1504245710948802574),(613,117657945448526),(616,125359158403281),(619,1540279456911474758),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(640,15052993573043099418649),(641,83571004612638),(646,1121521666105204940),(653,136354006221005),(676,563009333223759931),(678,1540278906819895321),(679,67797402372312751034098613982509678602),(680,3394561215127013769238),(681,465561775529117575319551556915063255744546),(682,8296213655892576140887563882962958),(683,355801964828901393),(688,193520221225040),(689,193520221224992),(690,193520221159456),(691,193519952724000),(694,194620672491619),(695,194621209395299),(696,16242262243),(698,15705358563),(699,16242229475),(700,1121499123834757255),(711,599199553226484455537247862839),(715,1612345298024603689),(720,4612167947571941343261),(721,1693419988130259031),(734,13282196222757367775272),(738,544979539739402272),(739,136355079848104),(744,1630361895557537869),(747,58830449360938),(749,15906463915),(764,14020088496555383291949),(765,307042076882487431396084695084),(768,1058458625931321514),(769,56826413324833400894414988),(770,133606300901530),(771,8966171580345093513366),(772,138554371571884),(784,183623744045070),(788,139103993348301),(792,76171477315281166639186055),(806,13724918087124272185396),(807,13724936101522781667380),(808,921139219441970303187357696050),(812,842269899086766219),(813,1053960520640651402),(814,1819518574713471015),(816,1117027414004367540),(817,297137347494756763937762803746),(818,1135043461982617780),(827,1585333595462623264),(830,127008760848519),(834,1585335794150318160),(838,170161290224653326758528291299403116118050),(840,14020088496554242416693),(842,96768768655499),(843,1117019716348928135),(847,1139532214310420634),(848,1121524412602171542),(849,6936818045460759527558),(852,20771215838525594552040946039781605407),(855,14351864145614343323654),(856,13651153631026661179442),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442302471332147667059121340448),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,3984852540029980237856),(866,6174670880),(867,3547451),(868,8929061902373466046630),(871,837768498281513018),(872,9150625516330956275847),(873,124806650757288),(874,12323541999923178954826),(875,1117019716349010086),(876,163425615864559321056148537350),(878,3288653839),(879,3514653),(880,3383583),(882,115458788237401),(884,3514655),(885,66527366348848),(886,3318049),(887,14499591230488700059682),(888,262473513392659557448776220682),(889,14794739135668052885538),(890,14499591248083033849922),(891,3187043),(892,56826413437437686706446470),(893,3186983),(896,3350823),(897,3186987),(898,500916249595990120877827675837286534676546),(901,3350827),(902,71031291808897980798419078),(905,463901001343385614),(906,1135036313881665675),(907,3547439),(908,435807790716356108556700885127),(909,282280554095039643588122443794),(913,1040449725516931207),(915,3394556719773790756886),(918,3547447),(921,3383611),(922,3416379),(923,108202661326189092844003375),(924,1134992873239355453),(925,8966144558747664728211),(927,3246982777081329737760),(928,1914089222441812010),(931,3547457),(932,3219787),(933,2028471242300489109506482273075206),(934,56825306493165181198278796),(935,3318087),(936,3318099),(937,14942313105852063088706),(938,15052993570294320398402),(939,15435874337),(941,80273610948638),(942,15053002578592818323462),(943,1035908187906162790),(944,3187019),(945,1089951383434608754),(948,1657393389530579023),(950,1121523315976626377),(951,3514703),(953,3187027),(955,8929061901823173140615),(957,10551929453568162258970),(958,1612355193965133894),(959,1121530463204868153),(960,3514711),(961,1364638521352568854),(963,307039356319737415769300418588),(965,614091709883496945490031198354),(967,120959836577949),(968,639009),(969,10551893412126692425745),(970,1121523865060548665),(972,396364600662482975),(975,100617193595030),(976,1504258906229694538),(977,3481959),(980,1179681),(983,297137347494716228791800496162),(984,3383659),(985,139102315036705),(986,3481963),(988,1058448728514674830),(989,9150548933140145455136),(991,129208119345182),(992,100063678767134),(993,13577366652532061610064),(994,80273610948641),(996,65289669010057027776749704),(997,3416435),(998,3449203),(999,35063091916325800731099158),(1002,9150427318911669158008),(1004,6936818041062713122950),(1006,29231147873723330936595397665455919958160799113222),(1007,102266997989527),(1008,129207381934285),(1010,4612231017761222754369),(1011,1026919683100868776),(1013,563016481593065532),(1014,11806208973589243486237),(1015,4612172451171568713757),(1016,139100771729565),(1017,13577920657407024300080),(1018,134156727279763),(1019,68727262249052),(1020,420),(1021,37782879880555839426519072),(1022,270361),(1023,270908146706815252712057598481039808715004000268967954),(1024,684626314170916880),(1025,1134965936949428254),(1027,1504245711217238030),(1032,616567893005278442977163165847),(1033,139102315061402),(1037,8966108529950847107218),(1039,2398346971401226076192),(1040,1044962122311344342),(1041,698140964632444992),(1045,1508763055075754001),(1053,20771621605574722358410737808524582946),(1054,2454431560583041301546289728946210),(1055,292759817054060569),(1059,1504286944178855950),(1061,16241770610),(1062,7747992842361058353166),(1066,20771215838527408125233297973515100186),(1070,8633923006042299809964),(1071,14094123101),(1075,297137346941367964621597106216),(1079,7464540823129261119710281981100076),(1085,1026931779137937562),(1086,8633913992245169733770),(1088,819735405792378934),(1090,837749804301860922),(1092,80273610948672),(1093,1035946124077547667),(1095,1053905541636317214),(1096,116010826260627),(1097,963869287847886934),(1099,100617461899411),(1101,9150404751430273728542),(1104,68726658039856),(1106,3984857043629607616544),(1108,1135006073687965820),(1110,118207567044679),(1112,13651153627726985224245),(1113,32989308600346),(1114,2069018727022511956627962493747206),(1115,76473708738656327737770163),(1116,1121521666105114777),(1117,1612355193965133862),(1118,15089887047994768236578),(1119,68724778598429),(1120,138548934844480),(1121,13208413748962376736809),(1126,75264635128894884081279129),(1136,1117010367815032890),(1155,101709188136991),(1157,2312442299146564760276648040136722),(1158,70726772624412777812230184),(1160,1121496924475826326),(1169,126458267099283),(1171,133605830647955),(1175,1135024762164027481),(1177,126458670014677),(1181,15369650290),(1196,127008761389254),(1197,1504246261309063238),(1198,183623744045126),(1199,13208985775934041415710),(1200,196819561537571),(1201,1089992070465749194),(1202,3383655),(1203,133056813514957),(1204,19647258430245742634549270),(1205,66526292598816),(1206,12322816897838418681870),(1207,1117019161626460249),(1208,35738154827808),(1209,1121529912307687559),(1210,1292568830941724704),(1211,102816283074587),(1212,3449209),(1213,36573806468974221797482528),(1214,1094503917638443206),(1215,1026940026482163865),(1216,3383599),(1217,207263848071200),(1218,1585315452715278367),(1219,1693419988130259032),(1220,563000535318749216),(1221,1876001),(1222,126456119214201),(1223,282270278373146871828672757766),(1224,6174736463),(1225,66528238829624),(1226,6174736416),(1227,5906235424),(1228,36573843430029008950460454),(1229,133605831188693),(1230,128655411044499),(1231,66528238952536),(1232,69823804974938738677637293),(1233,183632065585166),(1234,3088695),(1235,1090000317608280269),(1236,1035927974148694058),(1237,1026940026280878283),(1238,8523229028602338467990),(1239,16617155269953007911884985071055224838),(1240,1094475876802961555),(1242,3547423),(1244,11142297321521979711530),(1246,8966176092744169758924),(1247,1094478076094898346),(1248,1441187618644942880),(1249,428),(1250,1058471821681574062),(1251,14508844018487257410486286),(1252,43435675926542),(1253,55617339480852335115362330),(1254,108205613165563492789141574),(1255,1040450275608043655),(1256,6899906540717217112215),(1257,11142315338119512449038),(1258,9298276039463032750258),(1259,4464512930189375045664),(1260,15200662096276409942048),(1261,1044962120431952007),(1262,1094477525801844870),(1263,11437526296992653131814),(1264,11806479192865622130736),(1265,100616656593031),(1266,14020088512500382261301),(1267,1657391190573965353),(1268,1585352836915658780),(1269,614054529363309102598229131288),(1271,1044962122311065775),(1272,19647258394216945615552526),(1273,851266649557827642),(1274,1139513522008596634),(1275,968384983914987671),(1276,3514721),(1277,2892097),(1278,3481935),(1279,24181431311148993462222862),(1280,73450656103665879947215002),(1281,129206710804573),(1282,103375628089502813068115986),(1283,86322065752122),(1284,1134987379708313724),(1285,108203325485547936780312655),(1286,133605160050886),(1287,3481903),(1288,19647258394225192422604814),(1289,562985691509030944),(1290,3383607),(1291,9187568546275447464089),(1293,26297162157928486757777430),(1294,3449175),(1295,26297162157928485549760526),(1296,26599578080260235488075790),(1297,75263159357832243644145800),(1298,1292563332980850710),(1299,463901001410535438),(1300,26599578134329822517215302),(1301,129208052834443),(1302,828762948562706567),(1303,1040432131183337622),(1304,139103523545288),(1305,1117010367546597430),(1306,3416445),(1307,2434136759790973803798492227059736),(1308,14315123807345938333762),(1309,183632065585222),(1310,16309330098),(1311,1121514514984124563),(1312,1035883994690215951),(1315,824241204979908742),(1316,8966176068551893704873),(1317,1062978718233223343),(1318,1035946675981140168),(1319,1094504467595583658),(1320,9298276039463033012434),(1321,3383631),(1322,1589814654229069838),(1323,1058448728716075162),(1324,2744607),(1325,2170465435547780508135207559380998),(1326,1425454),(1327,1044962120432017583),(1328,1040432130981970062),(1329,1135009371148263485),(1330,128657626120331),(1331,95662813470735),(1333,134706416558269),(1334,1612355193964904486),(1335,19647110820264355939139598),(1336,396360202884530208),(1337,71032730754029767500349595),(1338,23879015370781403396653070),(1339,34760565381070958293868591),(1340,117570471193471488694116358),(1341,23878056036510077672480790),(1342,8929070911221921120426),(1343,17594266599438),(1344,842274297670213779),(1345,3481969),(1346,233653200879664),(1347,10551929453568162258958),(1348,129206173802669),(1349,12617969311018801094687),(1350,13557252179),(1351,968374537145409671),(1352,6494024117452704669832),(1353,562985691509047338),(1354,10551893420373096783894),(1355,1026938926702100680),(1356,3039543),(1357,66527433523256),(1358,102816753819802),(1359,2028404386284037923462673126735878),(1360,1193225992035504769351963476334033625973735442),(1361,3246987262537337356310),(1362,1135043453391888414),(1363,11142315338119445266446),(1364,1612380482732572742),(1365,1117021357562339383),(1366,8296213655892576140887563882840074),(1367,1134973634403524686),(1368,1135019269840666778),(1369,117659959230487),(1370,19647258443765338347929626),(1371,9150639005139001606187),(1372,193520221151264),(1373,129207784136843),(1374,133606434529344),(1375,85767141957691),(1376,184175177629744),(1377,96218408665131),(1378,1139536064144818376),(1379,120960708993171),(1380,12323415917823766683662),(1381,11585073225236054728730),(1382,3416427),(1383,481918149437308975),(1384,1711436585058926652),(1385,8966176093294126874824),(1386,589388002770738417019819339684221330645021),(1387,133605092835482),(1388,1657393389530382384),(1389,3449191),(1390,702630265642000443),(1391,8966176083945324929159),(1392,8412710711340798935190),(1394,1657384041802375215),(1395,128657626120396),(1396,136351858401432),(1397,1053968764360220736),(1399,14020088509751536082989),(1400,120960037904523),(1401,123617277192009961460531234),(1402,16617114724944771795730637837180223498),(1403,1094477526070509718),(1404,1094477526070542490),(1405,52174511276858908223245567086349860904),(1406,119311374540934),(1407,468422742979641361),(1408,486445940535320608),(1409,133605160050838),(1410,139103993176218),(1411,134698295296056),(1412,37782769146048201573662752),(1413,133605831123098),(1414,118211594494102),(1415,14094540954),(1416,9298122869241979469856),(1417,7453322348985018196026),(1418,124807925784691),(1420,563016481593032760),(1421,11806479192865622130720),(1422,1099011913835569335),(1423,7505387856700126030729720984199195),(1424,1630371791766306890),(1425,623988277582909994478114914452),(1426,12507189738243388162054),(1427,127558852591655),(1428,10551803340134145040406),(1429,15638077643),(1430,1040455773099180175),(1431,1040455771153162409),(1432,1040455770481967273),(1433,35186452602895),(1434,297140974714950986839901093940),(1435,202317388111945),(1436,30239925518358),(1437,202317387915312),(1438,1657384043480096815),(1440,202317388120143),(1441,15906521293),(1442,61057026490673648194666635),(1443,202317387866183),(1444,1585333594590093344),(1445,1035925232752582790),(1446,1630361895557636173),(1447,416),(1448,68725382578205),(1449,4746628604347835298664172181831822),(1450,68727262240828),(1451,8929264587446643253417),(1452,12618090908207934595091),(1453,1121523315976298665),(1454,32438948806682),(1455,1121523315976364201),(1456,1094503917571096746),(1457,30790016974870),(1458,118761685926023),(1459,1121529913046130869),(1460,1044962122311319752),(1461,517249969341432039186687935647780430217282),(1462,115462278439051),(1463,14764630043),(1464,11437373169657520209951),(1465,424),(1466,73752592536779443454320793),(1467,32989308665882),(1468,63779392602162),(1469,9187573052624927580329),(1470,1040450275608289415),(1471,17594266632214),(1472,35738154893344),(1473,14020088512500852416604),(1474,1135036313882042570),(1475,9298253517067185127626),(1476,100953275899579284265820174),(1477,1094503914618151051),(1478,792729753094414482),(1479,3506207),(1480,1135036308512653446),(1481,1094503916496986251),(1482,1026937826451890323),(1483,1711436585058705437),(1484,68726658236496),(1485,1657393389530579024),(1486,6241738779),(1487,14764564507),(1488,11806479192865622065184),(1489,118761684885527),(1490,3837283091039662768160),(1491,118211594018951),(1493,1666456664415027250),(1494,486445940266885152),(1495,129207381745803),(1496,1441187618913452057),(1497,1711436585663029340),(1498,133605830877331),(1499,3813882065300745560857892824355396323750723615),(1500,2908499),(1501,127008761258150),(1502,623996742166823858302160109778),(1503,1094503917571096749),(1504,74960116241692341310070841),(1505,1139544311555875029),(1506,972895730301067417),(1507,1044962121573015718),(1508,73450766964290252902662348),(1509,1504253408134668358),(1510,8296332496021207130562548075782162),(1511,846853145309211557603643629641),(1512,8929278091646307811466),(1513,68726658187306),(1514,1121529913046376658),(1515,133604220297363),(1516,1121529911972421813),(1517,111838108835827811588161620),(1518,481918149437284378),(1519,247605539200129040543652315146),(1520,1135043461982617789),(1521,100957481266335730660638790),(1522,8966081500107618345143),(1523,1040450275608019079),(1524,1089975025887764626),(1525,8929066404872709161106),(1526,8966158060200966676649),(1527,1058449279075721355),(1528,63779392733266),(1530,127558852821063),(1531,118761685377159),(1532,37783396389389903293841439),(1533,163425616307353245215308726278),(1534,202318528970829),(1536,1053939631262097546),(1537,1094477526137757862),(1538,15704342561),(1539,125359158263965),(1540,55497419007051623021921723318199173186),(1542,13651113095329265180691),(1543,13577844094016214917191),(1544,35738154893343),(1545,8560329705972183711912),(1546,8929061901822569136274),(1547,1441253589946597408),(1548,842273746773524627),(1549,511805451490984385436834557390216818393122),(1550,309521584144417456451582492706),(1551,65288746528717261354746001),(1552,75263602025646816876478609),(1553,129758144053347),(1554,1094477525197996179),(1555,9866182799),(1556,109411734719749163661615131),(1557,3246982782028527960095),(1558,1040432681274515591),(1559,806238351946498182),(1560,1094478076094898330),(1561,8929066404873044705419),(1562,13355924648406880313355),(1563,133605428011155),(1565,563016481056194639),(1566,544983937785987104),(1567,468422745127256096),(1568,1657384041869484079),(1569,8965964399368870273158),(1570,136355079987377),(1571,1121514516997619865),(1572,116009685147786),(1573,68613440138143526198296711),(1574,2150183023526277184971203076702218),(1575,1135007172125237302),(1576,564565645203929936007949082760),(1577,14020088505352482938909),(1578,35738087718941),(1580,100059182391311),(1581,123615100291544634567647238),(1582,11806479223652350337056),(1583,64475265903537215234865257122017591328),(1584,117269494144196338226946082),(1585,11806208973589042167833),(1586,122105197422654854925770786),(1587,102816485294234),(1588,1121523313090437255),(1589,139100771664029),(1590,815237854619844742),(1592,1040428282691068039),(1593,1058449279075868826),(1594,6979977264),(1595,14765605011),(1597,1441187618913452079),(1598,8929061901823173116039),(1599,12214476854),(1600,73450914551760238665187532),(1601,1121529913046163637),(1602,1040428282691272873),(1603,103366643761299),(1604,102265051635847),(1605,57181517660198),(1606,770184260119650354),(1607,50582836731921),(1608,8523422700980447428758),(1609,579424854020289055635369484460),(1610,1135011021960126620),(1611,98416425255046),(1613,8966135548799832473746),(1614,282270278373169389826809610246),(1615,1035946125889290383),(1616,1035946125889290374),(1617,990895282450432033),(1618,133605831139506),(1619,133605831139509),(1620,71946493676246668789299004826024402958),(1621,8966135551548611543186),(1622,8523368657782637453447),(1623,1040432681274695830),(1624,788210208669253766),(1625,138554371711148),(1626,1040450824424702118),(1627,8633859946850014077069),(1628,8965964399369407144070),(1629,11031603344631304355874),(1630,10551893420373029634070),(1631,4464512930189374914577),(1632,11437499272096421175334),(1633,128107534688406),(1634,9298217483319410770074),(1635,127008760782983),(1636,13872514559911175979064),(1637,1040450275608436886),(1638,123617129618052973334986786),(1639,139101778190490),(1641,1044962121572802695),(1642,1089988771125084306),(1644,16643981345),(1645,11585118260682304167978),(1646,13651113095330943262770),(1647,9335174031210079281335),(1648,129207784546474),(1649,13208386729564038815782),(1650,9664061455),(1651,12322888959833724805134),(1652,1179729),(1653,1657381842778980369),(1654,355810211233259542),(1655,792729753094307879),(1657,102265051004955),(1658,134156727894231),(1659,8744810635517526139046),(1660,5234892847),(1661,202317388120111),(1662,108202698242195238399959087),(1663,767576023550124882096065527823),(1664,4295352335),(1665,1135033558256771143),(1666,103916131229846),(1667,136347495628832),(1668,98967590600734),(1669,85221816000646),(1672,126449676247070),(1673,842269899086971035),(1674,56524108186547236784939142),(1675,98967590600768),(1676,13356577745121250492458),(1677,824256600088977543),(1678,1040455773099180166),(1679,1094503917571063974),(1680,108203325485547936780050479),(1681,1094503917638443174),(1682,136351656124446),(1683,101716571013289),(1684,127008760971335),(1685,1116994974383554617),(1686,6862977020473640075402),(1687,1139539913509134509),(1688,1139539913509036205),(1689,842269349196808334),(1691,117570471175457090184601610),(1692,1094501167717859475),(1693,128656954572938),(1694,13356577675302262013994),(1695,1135043461780512846),(1696,12618608874393092939858),(1697,8634112154473641828406),(1698,1139513522210095274),(1699,1058470170803527855),(1700,127008962789590),(1702,128651249950750),(1703,1040455770549117063),(1704,792729753027223687),(1705,67797767440825499851512387776335306781),(1706,788210208870621214),(1707,6494042137350181625991),(1708,788223404620783751),(1709,96768768532615),(1710,96768768565387),(1711,120959836332171),(1712,129207381500043),(1713,1117019716348870822),(1714,129758144512139),(1715,1040432130981437511),(1716,1094477526070321287),(1717,1053944579802652841),(1718,1657391190574424112),(1719,1121523314097250473),(1720,65289410557456870878118033),(1721,914332989407846546),(1722,120960373448861),(1723,136355079987368),(1724,15638143161),(1725,13355929156955920621615),(1726,1121524412870746278),(1727,1040455773166362759),(1728,544992735355404313),(1729,663582),(1730,1135043460975263849),(1731,255041945181199821217651351566),(1732,2028448958775171461897076169121826),(1733,8707921672960638042284),(1734,113648325319807451179450398),(1735,1053967119656853683),(1736,1135036313881641130),(1738,1117021365884239977),(1739,8412526041763293757582),(1740,1116991675178483832),(1741,1053967120931905690),(1742,2069053383298060412922936460328966),(1743,1058449279075877039),(1744,842269349062525062),(1745,123616354697175890575892514),(1746,968375087236792473),(1747,623996742166819330510323900585),(1748,8412557571359201657000),(1749,1026919682631073959),(1750,96718677800160054364004384),(1751,10884029392041627942946),(1752,819684821075894287),(1753,1693419988130259000),(1754,133605160050823),(1755,102816284008587),(1756,129206710657163),(1757,68915671624569631903293594),(1758,8670811983992216232071),(1759,1058442131310518411),(1760,1094477526137757831),(1761,68915671629080378624761991),(1763,16711122974),(1764,11437373171306787553299),(1765,85222285762590),(1766,96720965439677298989531168),(1767,1044962121572728967),(1768,101167351849095),(1769,824254950485901447),(1770,71032767692543465094471831),(1771,968374535332282392),(1772,1094503917570711699),(1773,79169199677470),(1774,5436063761),(1775,562985691509022752),(1776,14094123083),(1777,968375087236817043),(1778,1040432681274720431),(1779,693602726965411862),(1780,69823878640316744065187990),(1781,968375087236694151),(1782,11437499272096421175318),(1783,8375664084311025746090),(1784,1121521114201645228),(1785,1139513522210095258),(1786,133605092581515),(1787,846779546028318867),(1788,1026919682631098536),(1789,9664077854),(1790,1035927975088218151),(1791,828762948898177171),(1792,96768164479022),(1793,1035926881885814886),(1794,26391433527334),(1795,9150620988537844391975),(1796,1094500068206264470),(1797,12482912314),(1798,133605092892873),(1799,11437373169657520111647),(1800,3367548648892260790728930442054176270729756678),(1801,10588822941716789379103),(1802,1139544311555645621),(1803,1094503914618151059),(1804,3246987262537337356302),(1805,1441187618913378336),(1806,64986551913254707258335368),(1808,777516413555760094553181634604),(1810,102816485187731),(1811,968367938397724810),(1812,101716705263788),(1813,13356005718149585920047),(1814,118761685672083),(1815,1288061931101593622),(1816,413),(1817,8634112156672665083962),(1818,11437526291494759424041),(1819,108211921663782136115421222),(1820,14942425704639981224002),(1822,1824005133722869778),(1823,411078048925814595148352666896638757109794),(1824,1117019716348993711),(1825,8276139231400080858977336694308914),(1826,1135036313881641003),(1828,133605830910099),(1829,1094478076094898315),(1830,4125806661722910743014263376384913609589063714),(1831,1135036313881764015),(1832,549957784193497929607120731413282958934050),(1833,9335147005211651268781),(1834,122406174417886809864421391),(1835,432),(1836,35737886392352),(1837,747805852612901954708832616486),(1838,64986515114354248252702858),(1839,950361788171845811),(1840,6863017558368784269427),(1841,15053106169082238533698),(1842,2434178864865468816027776591470626),(1844,69823878815973622005727400),(1845,517972787932512298),(1846,2434136767347830231678982132613144),(1847,129206173704365),(1848,11585037196439035723823),(1849,10847144907794660253719),(1850,133605428256915),(1851,1058442681200550027),(1852,95661806845974),(1853,35738154696721),(1854,6369414462570566893675908771987500),(1855,4560929806862167753587972250840509997209976866),(1856,1040432681274704047),(1857,355801964828868625),(1858,65289410679054060817121425),(1859,9335147005214604058805),(1860,931043344219167655751412285492),(1861,1585403418477559840),(1862,103916131229862),(1863,8929061902373466005673),(1864,544971292731105312),(1865,4766930814040091064588401508540555),(1866,9150404801458388541468),(1867,6973711533059362496566),(1868,127558852329543),(1869,8412557571358597644445),(1870,9298001285247925452954),(1871,9135121246392914320891094153031535434934031302662),(1872,1602473784304346536324238242103311),(1873,1058458625931436205),(1874,35738154819616),(1875,517946946456313882),(1876,307045703955139225256402108448),(1877,74961887002970943901786144),(1878,12618036865563303231567),(1879,1058442131310518414),(1881,824254950418817166),(1882,66527366414392),(1883,1040455772226789511),(1884,68727262240860),(1885,129758144053387),(1886,828762946549137542),(1887,3984911094522052993056),(1888,166029410254886),(1890,15052993575241854238749),(1891,8929264565456276480169),(1892,206716307021912),(1893,86445058993828788485480470),(1894,5906227232),(1895,1072111387911702669827462397966),(1896,1035927976699158551),(1897,26296534905579585715617823),(1898,846779545893945483),(1899,76472675437228434505547921),(1900,1139544860908167229),(1901,102814740168782),(1902,2535548816574497813508442351271970),(1903,7859033637662647066764),(1904,55315034689386229911437448),(1905,86322065752142),(1906,117581244339748101895807014),(1907,824254950485975175),(1908,65288783476248604570755222),(1909,96768432914478),(1911,48384350666774),(1912,65288783413198209518993543),(1913,62870046285209169762017416),(1914,10551893412126692392977),(1915,66526292607008),(1916,824242854582894622),(1917,13872496536164938293303),(1918,13208332681419566997542),(1919,851283145185796126),(1920,128651249950798),(1922,1116992768381034553),(1924,75263491412736369298186390),(1925,1121498023584800798),(1926,66496823744058005491163275),(1927,1094503916833013975),(1928,115462278168669),(1929,115459056443467),(1930,111061009932371),(1931,2914878330609317625873),(1933,2434154103344120398951144307089448),(1935,1026919682966642856),(1936,108203104088588605979025455),(1937,102258474082319),(1938,842273747645841542),(1939,1040432681274703918),(1940,11806956639297712128032),(1941,1245217),(1942,73148535446313658018480273),(1944,136349643120718),(1945,1116994972370542650),(1946,126458199072832),(1947,1135043455740772441),(1948,226504563097632),(1949,138548934844494),(1950,6774587281134563385326454354542662),(1951,16241279057),(1952,138554169466958),(1953,8929075414271926919334),(1954,12322785372643577421855),(1955,14027415752),(1956,8670757939147554734219),(1957,115462278144147),(1958,8486470663287348846742),(1959,1711489367120257131),(1960,10551803340134145040398),(1961,1010265462141132818458998226976),(1963,1022435325195247754),(1965,8929061901823307538601),(1966,1103514962096447634),(1967,122105197364106410368237602),(1968,6936696433976766767243),(1969,9150292210922848043128),(1970,16241279009),(1971,1040455771018895529),(1972,14020088512500852416541),(1973,123315045759643545905078338),(1974,963872585039945786),(1976,9150625516330956480680),(1977,1414224295265525786),(1978,133605428486346),(1979,11584825526706189361181),(1980,9150548929847785488473),(1981,117657945956491),(1984,52174349017582079009859655311515041832),(1985,3246982767184114343958),(1986,11142090152090762821673),(1987,118761685704851),(1988,1504258906229694478),(1989,1116976274834137118),(1990,74961333740315296645193758),(1992,297137347494716231541116469282),(1993,8929174493463661822102),(1995,663616),(1996,411078048925822023393198867443441444667426),(1997,133599723462745),(1998,589385676195812714046778662438842814054414),(1999,66526628208720),(2001,37887480728195765903539943364824760456),(2002,287),(2003,17044175241230),(2004,381),(2005,8929043853335708835897),(2006,97311141625888),(2007,481917599077490714),(2008,396360202615783438),(2009,11806479192864816627741),(2010,810745251450986526),(2011,1661872248266997774),(2012,7932924193449842917440),(2013,6899911046515867697290),(2014,1040455772025577647),(2015,824258249557745814),(2016,8597025012095827361942),(2018,9187505471138766872729),(2019,1414190210337841178),(2020,1292566082363932698),(2021,91277847448039477437923375),(2024,96722736381154319414001696),(2025,369),(2026,8670996634326321684648),(2027,136351656296505),(2028,563013182521401386),(2029,5903665253400881897533),(2030,968358042658750528),(2031,100953829121806994521063503),(2032,1089987120515678387),(2034,193519952715808),(2035,335),(2036,8296213649545309759541139105619982),(2037,17594266632206),(2038,1058466872469971101),(2039,68915745429563624255717533),(2040,563016481593196636),(2041,13208904651217364893760),(2042,15052993573043837698114),(2043,68724845707293),(2044,463919145969901590),(2045,990907379225952402),(2046,8523413676186657964167),(2047,14905446625006609326090),(2048,30789547065374),(2049,1116978477548183583),(2050,13651153631026661310514),(2051,517946396431958042),(2052,16616952421097869300463539164922773535),(2053,139101778436253),(2054,972895730636382343),(2055,106394622548901026188443680),(2056,133605092352135),(2057,1058448728514699406),(2058,12322888959833657573390),(2059,23879015370789649801011222),(2060,91268995096625),(2061,139103590645948),(2062,343),(2063,68726658031664),(2064,1657463217041768478),(2065,5905842206),(2066,6826119560573618430016),(2067,13577366647032892629039),(2068,13651396827605965365330),(2070,73450914353572713774268550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31dc2948d5d0ec5 0x390446b858f0862 0x212c0a6858d195a 0x15c4362852f09de) (w 0x254c27b892b129a 0x24747b289970d56 0x2d541778b80829b 0x23fc2c7c8bd15e6)) (q (w 0x1b144cb84171cc6 0x2b645cc8201121e 0x5344aa8e310f7a 0x227c49c8f65129a) (w 0x6d41ca88ea829b 0x1a3c1c482511b3e 0x24e444f82010c1a 0x25c447f45fd9096))) (q (q (w 0x1ef47b286170d16 0x23fa390c9551c62 0x1a2459a82ef078e 0x1cf439085fd0cd2) (w 0x265c2598e310fd2 0x243c71c8535029a 0x255449c8f650d8a 0x8f46898cc48bfb)) (q (w 0x388474088eb0aee 0xcc419982e511ae 0x3d9413788ff1702 0x212c2e48b4f0e6a) (w 0x1a2445e88fe8d13 0x184c30c868b04aa 0x38e473187090bfa 0x1ef449c890f113e)))) (q (q (q (w 0x5347b286c51c62 0x2f8c48e45fd92aa 0x1a2445e47638ece 0x95447f87630e16) (w 0x105c30986190d16 0x255429a85fd081e 0x38c43de8939113e 0x1b144cb8b7313fa)) (q (w 0x17f60a685c91eca 0x3eaa1bcc50506f1 0x48c47f8b811e52 0x1aac4a98705128e) (w 0x1cf47b28939121e 0x1a0c2e48e310f7a 0x12cc0a685fd06f2 0x48e7b289970d8a))) (q (q (w 0x32bc19680351319 0x235c198810709d6 0x13bc42582af1cb2 0x13dc49581230526) (w 0x3d944cb85091066 0x1c820a6c95311fe 0xa4c7b286c50d56 0x3062091c14d0246)) (q (w 0x7ac4c6414d83d6 0x3cfc091437983d2 0x17f603989f08247 0x1a2610882050b51) (w 0x37ba390c1ed1b79 0xda45b1476384c2 0x281240acb7f1702 0x1d8c1bf48338ef2))))) (q (q (q (q (w 0x1d8e0f5828b1bca 0x10c4406812b0301 0x98473782ab18e6 0x2741ac8def104e) (w 0x1f2c311863d1202 0xacc4798865169e 0x1a0c72785690ec6 0x60611e81eb0516)) (q (w 0x16a423885ad1581 0x10c4406802f090a 0x98473782ab0df2 0x1cc47c820d1b52) (w 0x23cc14582930f72 0x3f7a37cc23d03d6 0x63c2428ef514b2 0x3a4c48183b3101a))) (q (q (w 0x3af40c08c73011a 0x32bc6e880e313a2 0x48c47988650df2 0x1ee447c82d505ae) (w 0x22220c0c23d03d6 0x1d8c0648ee71576 0x8f40c08a2f14ae 0x1be602d88228303)) (q (w 0x7ac1458e6f0561 0x17c0468de51a4e 0x16b4142482394c2 0x2222425cceb050b) (w 0xaac04848239046 0x63453f4875801e 0x24405080a302ba 0x219443a8d171d1a)))) (q (q (q (w 0x208c00780ff0182 0xa2c69380730df2 0x38c6f281eb14c2 0x99c33b40a1945e) (w 0x2404295852f1e56 0x379468e8df10bba 0x397447a823301c6 0x3fc06480cd03d6)) (q (w 0x28411f88651112 0x2642051c073145e 0x177429582678a5e 0x240427e88f31a3a) (w 0xa3c1068df906a6 0x32407f88270146 0x397444488f5019a 0x23e40508233047e))) (q (q (w 0x2866f28a2f03d6 0x16b46f88d811201 0x16a42d5882711ea 0xac0818a8f1a5a) (w 0xcc405080090066 0x6040f58a2f1bca 0xdbc12b86b68143 0x1ef43638a790c2a)) (q (w 0xd2c7188e5716ba 0x16a410c85ad1536 0x356c0198ee70526 0x305444482e3002e) (w 0x23dc478888705c2 0x28415988dd03d6 0x1ff451040a38302 0xa3c52f807307ce)))))) (q (q (q (q (q (w 0x1b241b1879f0426 0x6040f582cb0196 0x28a1a5c1130142 0x7ac1a58c151ef6) (w 0x199c08988f50302 0xa1430c40a390ca 0x38c45b987bd13fa 0x20344798293090a)) (q (w 0x34b414582858556 0x1b241ab8d170466 0x2840f5800f0596 0xd2e05189010302) (w 0x18541b786870c45 0x1ef436387cb1c86 0x38c472b8b4f18b6 0x8642d6856916ba))) (q (q (w 0x3b9c43285a90b56 0xa4c44480170066 0xb8c1a98e811e92 0xb8460a81bf0386) (w 0x221c05189010696 0x17240f5858d11e2 0x48c05082b311ba 0x28e47a84f90302)) (q (w 0x3c7c68b828514c1 0x3d6c05088f90596 0x3d22142c8af0302 0xb840d7834b8386) (w 0x2840f58f5b050a 0x60405188270eee 0xd547ea4285915e 0xa14740828b05ea)))) (q (q (q (w 0x7ac47c80a3104e 0x8c2051c8af0142 0x3a041458d4f0426 0x994527423183d6) (w 0x8c41088f1f1a2e 0x23e46918573059a 0x325a118c0a103d6 0xbd460a8dd11e92)) (q (w 0x7ac47c87e70596 0xa160c082310142 0x14ae2ce8d7909d1 0x70c1558c2705c1) (w 0x3d6c0508a61050a 0x3052142c1810462 0x8fc78f82cb1f72 0x7ac47c8f5b050a))) (q (q (w 0xa1611880a10302 0x3e4c60a80cf1921 0x28c1428e810fbe 0x23e40c080a10462) (w 0x38b2050c8af03d6 0x240468e8a9b09de 0x331c4f785ad03d6 0x3a0419880a10ae2)) (q (w 0x3e1c68e40a3915e 0x28c33f88af03d6 0x2842b88cc713de 0x91c0dc88af1d02) (w 0x15c4141805d198e 0x3472051c8af0142 0x15c47de81eb13ee 0x305400488af0142))))) (q (q (q (q (w 0x21f4007806100ca 0x22bc05081eb0146 0x1f647b38d5a8147 0xddc1bd8da91f82) (w 0x7ac47c80a3045e 0x22bc050857113de 0x6e407f8ae88147 0x1b5c6f24181848e)) (q (w 0x7ac05085710146 0x397468e4231915e 0x23e41a98f1f0d2a 0x3ef4517803303d6) (w 0x15c40518de5165e 0x28e11888af0142 0x8c60f581091a39 0x2034141c82b097d))) (q (q (w 0x2224046828591e6 0xf9c4f785ad0462 0x2842b88ffd1f7a 0xa2c1498a6100e6) (w 0x8c645781eb0146 0xbd468b82ab0509 0xa4c1188caf145e 0x29841458b3100e6)) (q (w 0x3ef42d683e70146 0x22bc0f5857113de 0x359c26d40a38142 0x14bc7cf89008463) (w 0x2f4c48186a70d56 0x18bc295825b11ea 0x297c67b8c930c56 0xbc6b48a2f0ad2)))) (q (q (q (w 0x8644448d5b1a9e 0x7ac47c828b0d2a 0x28c05088fd115e 0x16b47e98cea850b) (w 0x3f9c25f42cb901a 0xb2c52f82f587ce 0x203447988af0526 0x70c6b482468597)) (q (w 0xa2c34a82851112 0x28c61380a10596 0x23cc24288af03d6 0x1ea47414285901a) (w 0x21941428caf01c6 0xa1640688af11e6 0x84452f82f511e5 0x298412c880d0562))) (q (q (w 0x22bc0f58285051e 0xb2e5998864850b 0x203217ac20d2049 0x2982142c2850596) (w 0x28bc7ab808d1bea 0x37941a981eb0dae 0xab468b80a3059a 0xb2e14288af0556)) (q (w 0x270c54d87810461 0x240416588f509fa 0xcc417a8353104e 0xb345178de501c6) (w 0x22bc15582ad1a2e 0xd8a118c2850146 0x6320c0c181153a 0x26d40ba817902ba))))))) (q (q (q (q (q (q (w 0x240c2f585d30f6e 0x37c412d825d0d56 0x86474088fd0302 0x28420c886500e6) (w 0x28bc06080ff01c6 0xb6472e8d1d0ad2 0xa2c34a80a31112 0x8c463881eb051e)) (q (w 0x2c1a0c0c8af050a 0x35ac4808b1d09fa 0x23d4413818106ae 0x28bc72e80cd01fe) (w 0x31c4198888905b2 0x8c4740828b0d2a 0x7ac05080a3050a 0x42444440cd915e))) (q (q (w 0x10c458f41818216 0x204c2a2848f0a52 0x14a47a783828463 0x2c842e984310432) (w 0x1834702425b8bd6 0x9765b987a319c6 0x18d2142c63d16a9 0x284a165c4c7097a)) (q (w 0x3bd217ac2a7030e 0x48a1b1c0771712 0x2ec31343779a3e 0x3304138836e897b) (w 0x88c35444bf857e 0xad415e87fe898f 0x131c38b87b5057e 0x2f2227ece5716e6)))) (q (q (q (w 0x14ae2a1853f0a1a 0x2de22d5cca50245 0x19fe15f900716de 0x205a364cdb11011) (w 0x48a37cc8770312 0x123c3c146398c72 0x1f6654f836e8f07 0x123c2b4861f0c71)) (q (w 0xe4c15d83708c3f 0x32bc68a8d988727 0x27f442547df8f3e 0x38c0ba86e71506) (w 0x2416484850fbe 0x205c0c3829300e6 0x9bc0668877011a 0x3e456b892c8593))) (q (q (w 0x205c4808f17090b 0x247c148808d00be 0x236443b83830712 0x289477a47df95f2) (w 0x247c0c384850ffb 0x236443b83870566 0x205c146805f0396 0x240fa82050cb2)) (q (w 0x121648087df15f2 0x395c3968cff14fd 0x1ffe149828a8fbf 0xd427584ef1a0d) (w 0x38c07c892d0ffe 0xe244b882930fbe 0xe1c15988d910ee 0x36623efcaf90706))))) (q (q (q (q (w 0x61c1d788171ab2 0x319c48087df2006 0x12144ee88770706 0x61c4b84485870e) (w 0x21dc6e9808f102e 0x2fa40f489010ffe 0xe0c00584850712 0x1f7c64380148fbf)) (q (w 0x208e0698d3a8fff 0x255a415c7df002a 0x2b1c29786a50d26 0x1cc23a83f1125a) (w 0x17a41348d992026 0x20ac6a380930862 0x270c718876f0fd2 0x12142bb8949123e))) (q (q (w 0xe243ef8015059e 0x3eb434a47df8ffe 0xa8442b81dd0322 0xe0c1c4893f18d6) (w 0x3c4c59047ff9202 0x123c3ff895715a2 0x1f343f487b50c4e 0x15ac3fc8e3116e6)) (q (w 0x30cc1c481f3129e 0x252415987df0706 0xe1c24285770246 0x404c6998d98890b) (w 0x2a1a3efc23d18ce 0x3244801892d1c26 0x325c46c8fe110ee 0x293c0e5802d03d6)))) (q (q (q (w 0x9a41d7805f0516 0x24fc6cc8a8904c2 0xacc6338383090a 0x1f7c039823d070e) (w 0xdf46578be88fff 0xe0c1c38091184e 0x8446918d270fbe 0x121464282ad03c2)) (q (w 0x30ca1bec23d0ffe 0x844691837d0592 0x1f7c3ff8c8503c2 0x8f448f8485070e) (w 0x24040c385568593 0x21dc164891f0256 0x33c00a808f102e 0x10aa1bec2c900b6))) (q (q (w 0x2e341498901030e 0x4ac0398877184e 0xdf41bf83890592 0x1f521bec817047a) (w 0xb2402d837d011e 0xcc419288d88593 0x1ba466c83c7150e 0x270c1c482870e7a)) (q (w 0x24b41c083871c62 0x34ec4ce84a501a6 0x1cc00781451202 0x52069c2c910ee) (w 0x1e4a164c08f011a 0x27f43748807173e 0x1b145b989c30a5e 0x247c43b80730906)))))) (q (q (q (q (q (w 0x34c16486f9102e 0xb26612812281a7 0x2f82192cd390245 0xa1447e437d8d32) (w 0x376c800442b9206 0x1be6692855790ca 0x8542e382130251 0x18641e18a9a8427)) (q (w 0x38c43de85b908fe 0x1e4e0438fea88ff 0x232c46f817b1091 0x5ee43489211052) (w 0x7fc15f83331f01 0x1f7e0468b448fab 0x48a2d0c17f0b41 0x140c43b47ff949e))) (q (q (w 0x128e25181228a07 0x48a170c61b05c1 0xb4409142cd859a 0x195e32b812285a3) (w 0x48a319c6330245 0x18dc09146358c6a 0x15ce2b981228c6f 0x48a330c61b0cc1)) (q (w 0x186c2b8482b93ba 0x18ae31581228ae3 0xb7a317c62f0245 0x194c09142df8c36) (w 0x126e24d81228ca7 0x12aa24fc49f0245 0x12a409144ab8c36 0x18b631681228953)))) (q (q (q (w 0x48a16bc2d70245 0xb6409146558caa 0x212e56b812285b3 0x48a2bbc61b0aed) (w 0x294409148759616 0x22be57b8122913f 0x48a46bcbbd0245 0x25f409148eb9786)) (q (w 0x25604a812291e3 0x48a47cc99b0245 0x186c4b148ff941a 0x24765eb8122921f) (w 0x48a495cc370245 0x329c09149399956 0x253630d8c14928f 0x48a4a9ccdf0245))) (q (q (w 0x320c0914955970e 0x25f630d8c3292c7 0x48a4cdc61b14d5 0x2754091499d9902) (w 0x26de56981229367 0x48a4ddcdb50245 0x370409149d599ea 0x26fe4df812293bb)) (q (w 0x48a4f6cc030245 0x2f6409149f79b4e 0x283664d8122940b 0x48a50ccdf50245) (w 0x2c0c0914a2195be 0x18163028122944b 0x48a521ce0d0245 0x38540914a459c12))))) (q (q (q (q (w 0x294670b8122949f 0x48a52cce490245 0x2d9c09147f58fea 0x29ae743812294d3) (w 0x48a544cb610245 0x26c40914ac19cea 0x2b4e5bd81229363 0x48a53ec61b14f9)) (q (w 0x186c7a14ad7977e 0x269e30d89a695b3 0x3a3a56fc61b1d8d 0x2ed40914ae38c36) (w 0x259e30d896695d3 0xcaa576c61b1f25 0x1cec091432b8c36 0x2bde30d8b568e77))) (q (q (w 0x48a493c9270245 0x3dd40914b039886 0x2c2e7258122960f 0x48a58bccb90245) (w 0x394c0914a019402 0x2c7e5e48122963b 0x48a597c61b1a7d 0x186c5e84af995f2)) (q (w 0xbee30d82fa9667 0x3cb250bc61b142d 0x348c0914b3f8c36 0x2d5e6188122968b) (w 0x48a068c0d10245 0x186c176445788ae 0x5f60be812285db 0x2faa11ac2350245)))) (q (q (q (w 0x181c0914b618c36 0x25ce4b981228c0f 0x48a087c10f0245 0x28f40914b679ad2) (w 0xc8630d8320947b 0x33525b7cbd50245 0x2fb40914b7b8c36 0x2e7e7878122970f)) (q (w 0x48a122c2450245 0x2e4c0914ba99f36 0xb6e16d81229727 0x48a5dacbe50245) (w 0xc740914a499492 0x206e40d8122863b 0x48a5decdd90245 0x26f409144a7894e))) (q (q (w 0x2af655e8122937b 0x31f23c5c78b0245 0x20440914bbf8c36 0x1dde30d87769023) (w 0x48a5e1d02d0245 0x10640914b8b9716 0x2f2630d8f5c8833 0x48a5e8c61b1fc1)) (q (w 0xd7c09146318c62 0x2f56808812286bf 0x48a051c61b0145 0x14ac09142cb8596) (w 0x14ae28c8e848247 0xeb61d686990c65 0x2e0230dc4a31a75 0x13bc34046998672)))))))) (q (q (q (q (q (q (q (w 0xab4155801097af 0x2f863638f7297b3 0x1d065b9856b0e81 0x2de25f2c9191236) (w 0x1b1c15d8e7105e2 0x16bc6714be99cae 0x185c331861497d7 0x2fce2448d8897db)) (q (w 0x2ffe46382bf05d9 0x1942601cf21118d 0x300c47e4c0b8fa6 0x3b3446f4c0391f6) (w 0x306615f8fae982b 0x232a612c08302ed 0x3f944654c319d9a 0x290c7a34c3389de))) (q (q (w 0x54c4634c37960e 0xee613083b882a7 0x54c46d83911701 0x10ec5834c39918a) (w 0x1b8452983629887 0x22cc10c812498af 0x393a637c3911426 0x80c76e4c798ae6)) (q (w 0x23740c8884298fb 0x383c66088629903 0x326624385609907 0x326e18b8e730629) (w 0x72c0e98bbb10e1 0x329e27b8eb4994b 0x188a655c41f1969 0x2912656c56d0cba)))) (q (q (q (w 0x24e42d589270196 0xf9c53888ca924f 0x10c4251815309da 0x24e64dd84ef160e) (w 0x1b843c68c331375 0x38c0a9886102e2 0x128c293812b1272 0x316443e88aa9273)) (q (w 0x232c3038a7500e6 0x107c26283e50876 0x13b4512863507ce 0x2b0406480cf10c2) (w 0x4ac03189391102 0x54c58385270862 0x2ae220fc4a311a2 0x54c455ce310f1a))) (q (q (w 0x107e465841f0a5e 0x1b143b78bcb1811 0x265c27884f51386 0x14c0a988c9119e) (w 0x23262e48481083e 0x14c26981531d99 0x30c2464c8c9083e 0x29c6277893982a6)) (q (w 0x30c624884b917e1 0x30ce09e81411101 0x3b3a65ac5851a91 0x305c6574cb981c6) (w 0xd4c6f88e68982f 0xf1a65accb506ae 0x1d1c1e24cd18676 0x10ac48043c59cae))))) (q (q (q (q (w 0x298c56e890299ab 0x335e7d48ad095bb 0x245a4adc43112b5 0x337e12f84310f42) (w 0x250a675c24f0459 0x397c49d4cf18d56 0x25c267ac1c7147a 0x71c0e08d171316)) (q (w 0x15144274cf7838a 0xe241c7884f8d4e 0x213e1c4884e99ff 0x362c49b8acf18aa) (w 0x23942c4858b0b0a 0x297414f8a3d0566 0x7140e381c11a2e 0x3de475689169a1b))) (q (q (w 0x1fe450e89d51126 0x34344f78e030d56 0x71c49d8cf5091e 0x7142c581c10b0a) (w 0xcc4730493b8b0e 0x1aac49f8379194e 0x16140e389ef1c06 0x24ec2c381c50382)) (q (w 0xcec27b8c3c9a1b 0x345c68688d11a1f 0x262c0e281c70382 0x2efa686c6ab127e) (w 0x34560008bbf8216 0x347e2c3858513de 0x71c0e08b811a2d 0x347c5e08cff038a)))) (q (q (q (w 0x1aac4c58d0d124a 0x70468b85890b16 0x24ec47281c5038e 0x24ee5f986c4924b) (w 0xa7c62a884f19ed 0x16242c5892514ba 0x7140e381c11a2e 0xce4468484f91ca)) (q (w 0x14541708329105a 0x149c34084a509c2 0x262458d852f0662 0x345c2c3858b1316) (w 0x71c0e281c11152 0x1ab44728e310e7a 0x372c1944925909e 0xd1463783311542))) (q (q (w 0x20b449b81951762 0xb0c10c8c471b22 0x22cc46882b30576 0x24940958ea716ee) (w 0x22542bd85850d5a 0x213c45483911212 0x7140e381c11a2e 0x6564728e310e7a)) (q (w 0x17ac2c78b371cc5 0xa9448488950af6 0x7140e381c11a2e 0x20b466f8936905b) (w 0x345c2c289891742 0x22a44e1876f11ca 0x71c0e281c1109e 0x654449882d9316)))))) (q (q (q (q (q (w 0x380c718873d0f7a 0x6560e381c50382 0x249652e829f19ed 0x2a4a4e2c5851389) (w 0x239468b8aa19c8a 0x7140e0884f1152 0x234415f8585038e 0x161c2c289c513de)) (q (w 0x159a4e2c19511ca 0x262c5f9833117ae 0x72c15f8415062a 0x16144f785a711a2) (w 0x22542c3857b0b16 0x270c4fc81951212 0x19142988285127e 0x335c72b872d16aa))) (q (q (w 0x345c1c889c5126e 0x70442788a911ca 0xe4449281c7038a 0x70468b884f1152) (w 0x65647281c5038e 0x29744f7882d1c05 0x28f444982b3159e 0x1cf43de89d519ea)) (q (w 0x161c2c585851c62 0x345c42788a90722 0x23940e281c70382 0xacc550482d832a) (w 0x6544168937147a 0x345c42788a90b0a 0x23940e281c70382 0xa942c78f6a832b)))) (q (q (q (w 0x407c7668ab90ed2 0x345c48488950af6 0x1ef40e281c70382 0x262c416c9171c62) (w 0x7046848b8f13f2 0x24c49b81c5038e 0x33c40ca85890b0a 0x27e455c8916909f)) (q (w 0x71c0e08d09171e 0x31a449c98b038a 0xcc45e08a2d13de 0xe241e48b810526) (w 0x161c449852f2036 0x71c0e08d171316 0x1614718873d038a 0x22a2063c84f127e))) (q (q (w 0x2e3c4fc80c7105a 0x161404989371a12 0x7140e381c10b12 0x31f2063c98b032a) (w 0x1a2c62086150912 0xa7c48488950af6 0x70468b80571d4a 0x1ef44c581c5038e)) (q (w 0x224c0638a5d1c62 0x6543538942832b 0x3a941c488930a5e 0x162c4c580c714ba) (w 0x71c0e08d170b12 0x15c46e40c7838a 0x164031815e832b 0x7160cd8f0c8383))))) (q (q (q (q (w 0x24020e3c92f12ad 0x298c46e457b9dee 0x3774401458595ba 0x114a2c3c873100a) (w 0x15a0e0c1790382 0x18ca2c4c8651a4a 0x226c432458b8566 0x199416e86348d17)) (q (w 0x574264811501ba 0x18f40e3411582c6 0x243a16ec6710cea 0xf921efc3df0876) (w 0x31c4d543e5818e 0x18d6063897e8993 0x2a5a416c0c71461 0x31c46b484f818e))) (q (q (w 0x4e06380129127 0x32008c0c70021 0x31c286400d818e 0x134606384d08a1b) (w 0x22e244ac0c7180d 0x31c3f3489b818e 0x22a60638ac48fcf 0x267245cc0c71921)) (q (w 0x31c6d448d1818e 0x23960638dba91af 0x2b82484c0c71b85 0x31c6f44917818e) (w 0x24be0638a44924b 0x21ea49bc0c71bf1 0x31c150487b818e 0x1cee063873a8543)))) (q (q (q (w 0x2c7a49fc0c71401 0x31c7e24943818e 0x262e0638fa292ff 0x3a6a4cec0c71b2d) (w 0x31c7f749ab818e 0x28060638f1e938b 0x36aa516c0c71925 0x31c4de4a31818e)) (q (w 0x28f60638b94937b 0x2f62091c0c70245 0x31c6284a45818e 0x31e063892694c7) (w 0x125a493c0dd02b9 0x1e425680bd164a 0x12404183f11ff2 0x399254bca7f16fe))) (q (q (w 0x335c5c089710972 0x128c0294aa196aa 0xd4c484809c958b 0xc4472c4add8386) (w 0x225409e816095c3 0x2c961268c4c963f 0x34bc5988a311ac5 0x31e411e86ab149e)) (q (w 0x15cc0638b958ae6 0xf347f3895c9763 0xe3c7bb43cd879e 0x10ec4278526879f) (w 0x2f665f786a29783 0x6aa1e6c3cd1209 0x7a40f9870d028a 0x2b742bc89368357))))))) (q (q (q (q (q (q (w 0x6f42e389b68e1b 0x152c57345c78c12 0xf3407280e6920b 0x172457585d681cf) (w 0x104402888b4936f 0x3ec470c80b50042 0x12040438c2b1f06 0x151c35348b5879a)) (q (w 0x15e400644c5898a 0x2fbe1558d568a8f 0x61e15381871cb1 0x189c1f3848f09d1) (w 0x25d40b94c078b2a 0x1d1c80c8c1692eb 0x2a8c3cb807301c6 0x9bc0668fe51c32))) (q (q (w 0x159260bc48103d6 0x24240d64c4788f2 0x22e2484c241046e 0x313644584a50212) (w 0x24ce24c89330a4d 0x5262948c770291 0x55c3ad8cb114cd 0x404c0fa4a6780e6)) (q (w 0x29046fe41f58f72 0x98e0ce82629483 0x404c6998c671339 0x127406d4c51847a) (w 0x12767e4817081b7 0xc6c70780491939 0x26d4396877b150e 0xf0449d4c55879a)))) (q (q (q (w 0x33841f243c1879a 0xf944de8cca9277 0x101425184ec98df 0x31bc24d84e698f3) (w 0x30bc2d5449b937a 0x126c6708a19125e 0x15a24dc57318f2 0x233c6544c2f9fae)) (q (w 0x21c13e81a315c2 0x2dcc5078e5719da 0xa7c6928c6f879a 0x1aba63ecc2f00ae) (w 0x32461e6808500fe 0x3964040827518a9 0x324e07c8a7f1cae 0x16d42ca840f0cdd))) (q (q (w 0x151e56e85468b6b 0x226264ec3b10705 0x332e0d181a91dfa 0x21da66fc4f70acd) (w 0x3bdc48f4cf19dee 0x33de27c856699eb 0x398257ac3cd15e9 0x40451f4cff9bfe)) (q (w 0x1cc0958c50947f 0x3512686ca870ef6 0x2f1a68fc00d11ae 0x10141bb4bc79986) (w 0x3d1263ccc790062 0x8dc53e4cc39fce 0x18c6624d23875e 0x18e1208a890ae6))))) (q (q (q (q (w 0x2bea69ac0c90649 0x1b1c1e483c703fe 0x11ac4cb4afb8e8e 0x17741454d399dde) (w 0x19740ea86ba9a7f 0xf3407c8b710636 0x3a40c1839a8cbb 0x40448b41838672)) (q (w 0x11dc14980b08737 0xfc45e586c4922f 0x1bfc7fa81d908f2 0x20c69c86bb0d7a) (w 0x33b45bf8a7f026a 0x35161e689c30ede 0x149c1ef84a107c9 0x4042734d47912a))) (q (q (w 0x296e1e68a5a9a93 0x1a35ac3cd0d69 0xf3435d4007879a 0x1af61e686bc8d77) (w 0x1c12556c3cd1559 0xf343c34705879a 0xf5e1e683d68f0f 0x28e23a9c3cd0ea5)) (q (w 0xf343aa4a39879a 0x1bd61e686f48eab 0x1aca357c3cd0d5d 0xf345e646b3879a) (w 0x2dae1e68b6a979b 0x2eda59ac3cd1669 0xf346044bb7879a 0x30761e68c1c9813)))) (q (q (q (w 0x2fea62dc3cd18b5 0xf3441e4bfb879a 0x4b61e6812c907b 0x38e260dc3cd1835) (w 0xf347084d4b879a 0x154e1e685529a9f 0x153a6abc3cd1cc5 0xf34354454f879a)) (q (w 0x356e1e68e548d53 0x2a7a69bc3cd1a6d 0xf3453c4a9f879a 0x17ee1e685fa94f3) (w 0x1b626b3c3cd1d89 0xf344c746d9879a 0x15561e68554931f 0x3aa26b4c3cd1d41))) (q (q (w 0xf346544d6b879a 0x14061e685009953 0x3a7a6c0c3cd1f39 0xf347f44d89879a) (w 0x365e1e690089b27 0x3fd26cfc3cd1cd9 0xf340454da7879a 0x2b561e68ad48117)) (q (w 0x5425f9c3cd17e5 0xf347a94151879a 0x354e1e68d529b53 0x105203ac3cd00e9) (w 0xf340354415879a 0x1a361e6868c80d7 0x10da3eec3cd0fb9 0xf3442a4437879a)))))) (q (q (q (q (q (w 0x13f61e684fc90ab 0x1f626d5c3cd1db9 0xf344d747d9879a 0x131e1e684c6935f) (w 0x2be21e6c3cd152d 0x25dc5c04a978286 0x129e08484a692ef 0x348a18ec2410639)) (q (w 0xdac13d4d238386 0x1c5c0b98db18792 0x270c72b86e90e8e 0x36ee24780789b6b) (w 0x370646e8ea7118d 0x231442085a111b5 0x3fdc43c45a191aa 0xb0418d48399072))) (q (q (w 0x13d427887869b87 0x27f436289851796 0x3716718878d16e6 0x149a6e9c0e302e9) (w 0xb6c0634dd98946 0x376e456847285b7 0x377643c818b1205 0x338e67187a316e5)) (q (w 0xca26f4c14110f5 0x8d616b89dd046a 0x369a6f8ce4f14b9 0x112c3a54df59796) (w 0x164430a4df9881a 0x380e7188e050f7a 0x38261f88b591ad1 0x2ba416c85691399)))) (q (q (q (w 0x15a4554829085b3 0x299c0f9823f139b 0x1c5216cc07305b2 0x30d238ac23f139a) (w 0xae417949cd886a 0xe2c1a1864b01ae 0x1bf435986f50dde 0x13c1b840d783ae)) (q (w 0xc3c5bf41d786de 0x3743a642b996ee 0x1abc35b42f3948a 0x2aa62b98a0c8c97) (w 0x30d646e818b10c5 0xede03683b702cd 0x38361ae889b0251 0x37c1ed8179163d))) (q (q (w 0x97a58fc4531e56 0xefc1b74e118da6 0x395c36086c71bda 0xc22709c2bf0ff2) (w 0x2132184c0dd06a2 0x385e0438e158902 0xc6a580c5eb1601 0x9743a04e1f81c6)) (q (w 0xe9442a897084bb 0x388e095817290ab 0x3aea4e4c3f11391 0x19e46224e2d847e) (w 0x38e66578a5c988b 0xbac71dc4171f21 0x1e341e483cb1fca 0x26b46574e438e7a))))) (q (q (q (q (w 0x25c436f8150935b 0x2e3c4ca86c51822 0xc444bb817282a3 0x270c3748ae10dba) (w 0x11c422486c48dbb 0x1b7e4e1876f08f2 0x186430b82571c85 0x39607286ba92ef)) (q (w 0x33b2722ca5f14b9 0xaac3d44e4781d2 0x41401d82fe9c93 0x392e06f83e485ff) (w 0x57c01e80dd126d 0x5e46ae8119051a 0x114c3d48069011a 0x393e35987589abb))) (q (q (w 0xffc080882d1ff5 0x394e25188ff144a 0x133629784990999 0xf9272ac3dd1129) (w 0x10f443d4e5f87fe 0x310e44a8c429cc7 0x26ce0d881af1365 0x39960578461014d)) (q (w 0x114a733c575113d 0x2cea72acf2b1caa 0x2e9c29084670bd2 0xa4c3c88e310f7a) (w 0x1bc0588e550152 0xec0bc84530c6a 0x21ea233c7a91e56 0x119c4e1876f1346)))) (q (q (q (w 0x1bc05480730f22 0x114c0bc85130c6a 0x119e79587a90076 0xf9400684010f91) (w 0x2a2200c06f00da 0x49c06f840117ee 0xec23382ff0242 0x3cac22987a9020a)) (q (w 0xec795440182f2 0x83450044678f52 0xd823e4c28f0522 0x1aac330862d065e) (w 0x22846ee462d8d4e 0x9843008c050c5a 0xa4c1068e291402 0xd422f8e650f92))) (q (q (w 0x13ac1f2854308aa 0x37c1ee8b6517ee 0x5e417f81270242 0x114c233840108ee) (w 0xd679581050f52 0x16a452e83e31b81 0x8341038c371aa2 0xbf41d9800d06aa)) (q (w 0x57c0b3812b0712 0x5e408e8d79076e 0x1184268845308ee 0x10043d486ad0c6a) (w 0x47679580350a2a 0x5e408f815507c1 0x128a090cf2b08a6 0x37409086a70cc2))))))))) (q (q (q (q (q (q (q (q (w 0x5e426f811d023e 0x1344082845308ce 0x18d422f84c9084a 0x1454200850f0d5a) (w 0x148a08ecf2b006a 0x143c08e84c909a2 0xd62008f2b006a 0x476252813d0a49)) (q (w 0xd408e8d5f0f89 0xf9c217411d88a6 0x1cc14984730c32 0x1d5a058c0a90162) (w 0x1c5c513827d164e 0x9c470f41219cae 0x221c47b86a909d6 0x19a0aac29f10ca))) (q (q (w 0x4840398d01191a 0x1ea4229806902aa 0xbca033ce570e5a 0x864548836f0712) (w 0x10740338a5d0fbe 0x1b1c24080b1084e 0x270c72b87bd0ede 0x30d40bc82bf1c62)) (q (w 0x114c01a87c500d2 0x1e443d48f2b007e 0xffc1ac800080cf 0x54c08384eb024e) (w 0x150c31a817900ce 0x1ea47958895007e 0x1f140a0811d1096 0x35c2033c453006a)))) (q (q (q (w 0x40406c88950c6a 0x3cac08e854300ce 0x3772033c7a908a6 0x129409e80b18f66) (w 0x333c6ee411d88a6 0x19c08e87c50282 0x2ce2033c453006a 0x54c04382bf194a)) (q (w 0x88c071810713fe 0x29141068a5d024e 0x2a405384770526 0x18d41f28011007e) (w 0x1e4476b8c050ae2 0x10f46ec80dd01be 0x7040a0844100be 0x37743e2854500d2))) (q (q (w 0x3cac01a8179023a 0x10c461a87a908a6 0x3741dc40df80ce 0x47603481c502c6) (w 0x29c23b82931141 0x30141f2803f0152 0x110402f843d1dbe 0x114c795817900d2)) (q (w 0xfc53140a78f52 0x2c8a090c543112a 0x354090816105ee 0x29c3e280d9094a) (w 0x114c795803502f2 0x1f12053c6830f52 0x29c06ac141027a 0xd4229806701be))))) (q (q (q (q (w 0x11cc48b827c80cf 0x270c72b876f0e2e 0x37e58683e4814f 0x2972090c22712ad) (w 0x404192413d8512 0xbec210894c82ab 0x7060838bc506b2 0xfc521805f1de5)) (q (w 0x2c3c1cd88950f8a 0x50c2518dd91096 0x114c795803502f2 0x5720e2c0670f52) (w 0x3b52113c0dd0756 0xebc30187c5027e 0x19c01a817900da 0x9c63d484531e56))) (q (q (w 0x4fc2898e630c69 0xa2622980671e56 0x4fc0078b610389 0x307a0e2c06708a6) (w 0x9c400881c5020e 0xa240bc8f2b0f52 0x3cac229813f044e 0x37720e2c17900ce)) (q (w 0x114c03388a12016 0x3014054829308ee 0x904032805d1522 0x89c008803d038a) (w 0x3cac0338179027e 0x4613887a908a6 0xf470e820d1315 0x364113815f0026)))) (q (q (q (w 0x443e2813b0202 0x3cac033803502f2 0x4613887a908a6 0xf9400982cf01b5) (w 0x40406c8d71007a 0x1f1431a8a630276 0x9c4008806900de 0x5e479584530f52)) (q (w 0x395a008c067006a 0x1a4a01ac29f1952 0x18540da855d04a2 0x2ff460e87530c26) (w 0x1f0c7cf405d8c8e 0xcd4337805d0912 0x28d43de87db067a 0x13dc5a78e311536))) (q (q (w 0x1c2471a822a80bb 0xe5c69b86bb0d6e 0x401c75383930096 0x3d4409880f501de) (w 0x10e2033c2bf1c5e 0xf5a054c6b50eca 0x28dc39883990bf2 0xbac34840db869e)) (q (w 0x13c43e740db81b6 0x159a0afc4910c86 0x355c6d384db081a 0x20c62d41c58a6a) (w 0x89e2518630841b 0x184a115c21b0bf5 0x1ef4334863d0bf6 0x156427f85051c62)))))) (q (q (q (q (q (w 0x33042c8856c84e3 0x1e746b383a917b6 0xa260da86bf0ea2 0xadc18b8ba30c49) (w 0x19c41008dab0512 0x1f6c49a889d04e2 0x1cb45a787cb1c62 0x13fc28284ef1cae)) (q (w 0x94427b892911fa 0xbce308867084e3 0x1b1417986410781 0x23f41368b8104e2) (w 0xc2c49a889d09fe 0x199c71887db0e7a 0x6c00e82d284db 0xbce15f831a84e3))) (q (q (w 0x2f3217bc1ff1f09 0x297217dc0f109a6 0x51c150422f845e 0xbfe6998a5c85fb) (w 0x187a19acd6f14b9 0x74c39b831b0566 0xe4e69c8a7e869f 0xf221cbc38d1f31)) (q (w 0x1a5c52e439b871a 0xede4fd8f288753 0x29721ebcd0d14b9 0x314452e43dd9b9a) (w 0x10065ca8a5c87c3 0x265c48a888d1bf1 0x12400e8393132a 0x1e0426c8b7f14fe)))) (q (q (q (w 0x2dba20eceef1386 0x3f4452e4421893e 0x109e6d58698884b 0x10be20e8d111ddd) (w 0x272221ec46d1641 0xf4403e817300a2 0x27f45e5847d1d5a 0x265c07b89b5143a)) (q (w 0x395c3fc8b73132a 0x1bfa22fc3f11ff2 0xef43ea44618d76 0x1f409a8fa688cf) (w 0xcf40ec86fd0d66 0x1cb415f8ded0636 0xd6c774433d9cae 0x11f657b8f7088ef))) (q (q (w 0x2eda179c0f905e5 0x2ae424083f11796 0x3b3427b89490923 0x270c3c0876f1996) (w 0x30f2264c7f915b6 0x137e43288771a4a 0x238c44188e108bd 0x143e029886311be)) (q (w 0x3e443f845f1195 0xf42292c0f9119e 0xfc404180791796 0x247c451893d1572) (w 0x270c3b78e310f1a 0x2dfc02484f509ee 0x3b3448c455994fe 0xbec6fa8ab88acf))))) (q (q (q (q (w 0x24f424084d30b23 0x1e342ac891f1146 0x13dc4e1876f1c62 0x10be292842e8ab3) (w 0x1654357857f1471 0x10d4673856b0106 0x12042488bcb16b2 0x332c55c83f10f42)) (q (w 0x17e624489968a4b 0x1cf450984671635 0x18065a787351c62 0x68c13f46039bbe) (w 0x28cc49c461f834a 0x191e0068d1c8c5b 0x35aa330c7c9195d 0x35ac46c469189ee))) (q (q (w 0x2a8234bc8d3119e 0x16bc02e46998722 0x1d4607c8b7e8e63 0x20e23b2c3591d01) (w 0x232446547c39b06 0x19dc48f47cf81f2 0xf3448f47d59572 0x13dc45189490fbf)) (q (w 0x36bc64d4839883a 0x245e17d8da69193 0x24a62b786bd0f39 0x24f24c5c29f04f9) (w 0x26b433049a39d92 0x38c039866183d6 0x270c3748b7f02e6 0x255c1c88aca93f7)))) (q (q (q (w 0x25324ffc90111b2 0x2bb4372494d984e 0x126c0294a43820e 0x2482531c0e301f2) (w 0x237c48f88cb1b5a 0x290c7984af791e6 0x38c5174a43923e 0x19846ea8a60964f)) (q (w 0x3d5c57684b69673 0x390459c8073011a 0xd0c1cb44b783d6 0x1e4c4fd8a5c872f) (w 0xa9c24589d89677 0x3a0407e8e6096df 0x61c52e833103d6 0x220c471880b00ea))) (q (q (w 0x23b46958c3c80eb 0x3a9c1df8b62830f 0x390c30c4b95857e 0x15cc7204ba38902) (w 0x38c3308ab6974f 0x160430a4bb780e6 0x3a3449346158afe 0x291403080691ef6)) (q (w 0xa3c43e8a610cc2 0x392c109492783d6 0x26f42b98b451776 0x8642ff87fe8427) (w 0x72c0f282791462 0x2e7440345ff94d6 0x202c59d8077191e 0x201e4e1876f11be))))))) (q (q (q (q (q (q (w 0x25360f5894d0cc1 0x29ae23c85350ac9 0x1afc5cec5011b51 0x27ac1a0ca6b0682) (w 0x161429c87ea93d7 0x1c225edc8ef1086 0x13bc1b14bfd8d76 0x270c4cb89b50ede)) (q (w 0x2a6464d43639cae 0x220237fc6ff1ca2 0xffc25288951ac2 0x2a662758be709ce) (w 0x29725e0cbc110f5 0x171447084b7896e 0x12044768ecd100e 0x2e471e480791be))) (q (q (w 0xb9c31283170dfe 0x17ec5a086690512 0x1cb43e582a3054a 0x2e0428284ff0f7a) (w 0x2d3c3628ef7055e 0x3a440c38e311cae 0x1204476888311c6 0x1a0c4038d2b118a)) (q (w 0xa2646f85c90b1a 0x1cf46ab8c5d1179 0x38c4362850513ae 0x120414488ef1d9a) (w 0x238c44188df11da 0x18963de8ba28513 0x228c2c6838d1c62 0x1e1c0988fc68dff)))) (q (q (q (w 0x105c25984510bf6 0x27e430c8ab91fca 0x1d0c3a287331506 0x1bfc79488a50e7a) (w 0x120449e86830b92 0x215c2a28c768dff 0xa2c09880150bba 0x7ac4fd8c711cee)) (q (w 0xa9c52e881708fa 0x1bfe37f8293053e 0x11f40f58d3f0a51 0x2974297812b0526) (w 0x17143628b3b13ae 0xa2437f84811d9a 0x39341c58b808dff 0xa9436387cb08ce))) (q (q (w 0x395c5a7829f0546 0x228c46c82bf1b2e 0x21fc3774743927a 0xff437887590cfe) (w 0x1b7c5e5807d0106 0x2e043f6838b0f0e 0x2d042bf866d0cd2 0x1dbc15182a50bf6)) (q (w 0x275c297873d0f7a 0x270c77b850509fe 0x3b342e286c51c62 0x163437f87430902) (w 0xff634182890b92 0x3af42fdc7771051 0x19a6198834919fe 0x247c27b8a4300a5))))) (q (q (q (q (w 0x3984571834a8cff 0x19fc61e83310cd2 0x3032334c91f03d6 0x1d545bf80b90c7e) (w 0x1adc35f8a790d5e 0x20403d838d0f96 0xd0c1a384870912 0x171401a8ea5169e)) (q (w 0x3b8c5e0467f80ae 0x21245f38bc70a8a 0x37b41e781cb01c6 0xafc50a87331982) (w 0x149c0a78ee28dff 0x1c943e58627091e 0x1bdc37d856d1936 0xe2c55f86b70a8a))) (q (q (w 0xf2c66882a3054a 0x14c27786ff0e7a 0x3f5c15f8d0f187a 0x19fc52e86691196) (w 0xff448a888d123e 0x53e14485c90b1a 0x233c43f806b11b5 0x1ab2144c33b0cd6)) (q (w 0x11f452e414f829e 0xe2c15288c887fb 0x1dc43104669871a 0xa7c0cb8ca90862) (w 0x220c4718f23032f 0x2ec43dd466b8902 0x12043358a5d174e 0x369a37dc14f0ae6)))) (q (q (q (w 0x20c3c68c5b14d6 0x29fc1c98e3116fe 0x228c24081968dff 0x250a0cbc087127a) (w 0x25ac029472591d6 0x15cc31489bd0e4a 0x2e9c52e81970d5a 0x36220cbc14f0ae6)) (q (w 0xa8c152807d0106 0x1892392cd9714fe 0x23621cdc73d0736 0x1d0e49e88a30e4a) (w 0x1f3c3a184f70725 0x15cc0cb80c700a6 0xd20cbc6fb029e 0x2f3c6a546fb810e))) (q (q (w 0x14c46308c650ee6 0x284c5fc83430f02 0xe4477b8c11171e 0x2aec302474389ee) (w 0x16ac1918c97168a 0xc8e2b9849b18f2 0x20a40cd85ff0425 0xd2455f87170c52)) (q (w 0x39644b88e571242 0x15cc2e28ce90e86 0xa7c48f888d122a 0xc8c0298ba714ba) (w 0x126e0a7819711be 0x232c0638d0f00a5 0x15cc0cb891f0936 0x1294444414f829e)))))) (q (q (q (q (q (w 0x2f141f38cc2832f 0x2f9c0cb449b8146 0x21146b08fdd09ce 0x209c24d88c700ce) (w 0x1ba436080530d8e 0x395c27785090a5e 0x1b144e187f90af6 0x23dc44385c91d9a)) (q (w 0x23cc7cb890111ba 0x15ec0294067829e 0x53c7cb8323032f 0x31c0cb449b80ce) (w 0x3e5c03385730936 0x6f46c54067829e 0x7bc5dd8d630b8e 0xc8c04d8b910876))) (q (q (w 0x53e5d3857315d2 0x21d424f8bbd1551 0xcec40a41978ae6 0x4cc041833c8937) (w 0x13642798af48b8f 0x4cc293848f00f2 0x1ba465e812b026a 0x2b22279c9c30f02)) (q (w 0x32f4279812b08f6 0x13ce4e1876f0dd2 0xa722ffc18b00cd 0x18a4109429d8076) (w 0x53e2b9814f03de 0x188c61882bb1835 0x1f3471887db0c7a 0x13dc13342138ff2)))) (q (q (q (w 0x1816479801100a6 0x31dc291829d0f89 0x11c40718431121e 0x221c0bc8d0109e6) (w 0x1dbc3d48f2b11ee 0x4402988f31386 0xfcc249833c853b 0x54c07c87991516)) (q (w 0x270c3c0829d0146 0x23cc3028d611f2e 0x114c46e88870b1a 0x2404008805309ee) (w 0x255214ec0670bfe 0x15142a188930a3e 0x407454544f38a7e 0x53c0a98aa9091e))) (q (q (w 0x13cc6b0892b0f8a 0x13dc795845302f2 0x2404033801100a6 0x237a033c29d0bfe) (w 0x2afc0a8414f9156 0x2454446884919e6 0x53c718878d1572 0x1fac46d41518a5e)) (q (w 0x3a540988acb13fe 0xa7672b8b810d8e 0x215c42485c71081 0x2dfc53f8ecb05f2) (w 0x1394071848f1c5e 0x1f344e186e909d6 0x19dc47644f38ff2 0x171e07c86fe8a3f))))) (q (q (q (q (w 0xffc74585131789 0x144c3ea80528a27 0x2bda289ce310f1a 0x38c439e878d1572) (w 0x5442a288950a26 0x213a0a8c18b0a5e 0x144e0a085271cc6 0x149a271c4e315d9)) (q (w 0x21f22ffc7231ec6 0x76a302ca6100ca 0x7e400f846188c2 0x215c15f83ce803f) (w 0x313a1e7c8ed11b2 0x16145ed829d19a2 0x1b1c1e78e310e7a 0x120c1b1429d9cae))) (q (q (w 0x2ca45db837286c7 0x1cf437087331ea2 0x23b4098838f1e52 0xe6c4c0827a86e7) (w 0x23b455b8087053e 0x120e52e88a3123e 0x1cce46f84810b89 0x1d16043829f1b69)) (q (w 0x1d1448a888d0cfd 0x297424187330cff 0x19c2b8858d08fa 0xffc289801488fb) (w 0x35fc27384eb094a 0x13bc07180f900a6 0x120c68383cf0e4a 0x228c48f88ed11b2)))) (q (q (q (w 0x1b1c2b8858d127a 0xe7445e43cf9cae 0x1a422143ff9ace 0x281c22281630a52) (w 0xffc42187870336 0xa941c48dab1afe 0x23842598a5d1016 0x403c5b782af19a2)) (q (w 0x30540a787331692 0x238c44188df118a 0x38c43c6873d0ae2 0x14a4030812482c7) (w 0x11cc21880730292 0x163427983e712ba 0x13bc24089c30ede 0x303c5e544f39d9a))) (q (q (w 0x16045a0475988a2 0x52c3c347738afe 0x2ae4259868309e6 0x1ef43b98ecd0f1a) (w 0x2c6c3c344f39c62 0x13cc14e82890296 0x276402987590ee6 0x3b3424084b309ee)) (q (w 0x1cf42b88b491572 0x38c43f487bd0f1a 0xa2603389c30ede 0x30441e582bf0cd1) (w 0x22347eb88cb185e 0x38c439e8289122a 0xa262c687f90d82 0x58a14ec66919a1)))))))) (q (q (q (q (q (q (w 0x19c23e83cf0512 0x2a9a0a8c18b02a2 0x4d409989d3003e 0x28c59d8d0119da) (w 0x23cc443858d0616 0x36a200fce570e2e 0x29ac5a4875509fe 0x33040fe8c9a82c7)) (q (w 0x58c3808ccd0ce2 0xafc31e8aef098e 0x2ca403e8d3683fb 0xa263c38a391ea2) (w 0x3b3455c84ff0eb2 0x2d2400f88c703fa 0x23dc44385710b1a 0x23cc47e890111ba))) (q (q (w 0x1fa43ed87bd0f1a 0x270c3b786e91c62 0x19c0a887f90d82 0x131c09580b0803f) (w 0x124c1f9833d1832 0x3e45458799091e 0x14c4e18781057e 0x2fa46d740b18022)) (q (w 0xfa41f983d103b6 0xa6c14b8433086a 0x274c3108aa71986 0x54c0518d011f2e) (w 0x4402984f70162 0x395c3b78717003e 0x240447e88f31386 0x54444388f711ba)))) (q (q (q (w 0x229a00fc0670b1a 0x3af2051c1a71526 0x17fa058c1eb19fe 0x30a20a8c4a314ca) (w 0x1ec42948f290862 0x1e5c3c6812b0e8e 0x1e1a0edcfe5182e 0x2d3c3628acd169a)) (q (w 0x14c0ed84f509e2 0x1a0c2a2856902a2 0x120442b86ad1c82 0x163448f848306e6) (w 0x23b466c893d003e 0x1fb20a8c067129e 0x1cf4098838f0572 0x289402941db9c62))) (q (q (w 0x1c9427780e301f2 0x24f400f891f1a0e 0x23644768cd91146 0x286443e415182a2) (w 0x3c8c52e81eb14c2 0x237c251884d00e6 0x237c24087bb03fb 0x250a19ec01f00ce)) (q (w 0x1504416853d1956 0x129c39181b114ca 0x18bc59343738946 0x14bc09585271bce) (w 0x14c27b899513f6 0xdce0f58e4106e6 0x2afc111829f1569 0xe3e70b891b19e6))))) (q (q (q (q (w 0xf3e0d781b10b55 0x128c2a2892b14ca 0x128c391838f086b 0x3a941cb8056871f) (w 0x246c38b8223053e 0x25ac72b8915111a 0xdcc52e838f00a6 0x1ab418580670b1a)) (q (w 0x62c19e8151003e 0xdce07a8174867b 0x14a1c7c0f90935 0x10d47294397925e) (w 0x61c2778ba91e66 0x19c46f84810f76 0x61e19e8151003e 0x38c51284ef1879))) (q (q (w 0x11f620f833b102a 0x11f4029838f0c59 0x54400f8187071f 0x14146d54187867a) (w 0x304461d8c3d03f2 0x34ac47786b9055e 0x220c46f88e9118a 0x7c0c3838f11c6)) (q (w 0x62c033833d02a2 0x61e0d1827882a3 0x15ec19ecac51099 0x3404479801f1f2e) (w 0x11821c7c151019a 0x136c09a813307e6 0xb9c0014461997a 0x5a45ee8faf04a2)))) (q (q (q (w 0x9ec13f81f908c2 0x395c37487810e2e 0x4402984f71386 0x16344798d01071e) (w 0x240447b8887003e 0x237406682230616 0xe033815111fa 0x5a653f820d16fd)) (q (w 0x5a407a80ef0d79 0x13fc5a68288841b 0x8340b18ecd1572 0x221c0638569139a) (w 0x231c47e88dd11ee 0x2d3c56689c30dd2 0x38c43c688f31692 0x13dc07c839284a3))) (q (q (w 0x23cc463825100a6 0x15a4590878684a3 0x148c50684450862 0x14bc257892b15ce) (w 0x1e6424783e91322 0x114c0bf84f71516 0x2b34128801100a6 0x23cc4e18b4f0f02)) (q (w 0x23f448088f7003e 0x54400188c700ce 0x228c37d891e8007 0x3c8c01a401f927a) (w 0x31820a8c8e31106 0x5cc6d8861f14f2 0x21c6ef892084a3 0x11ec4f3868c85cf)))))) (q (q (q (q (q (w 0xe4e6ec8052871f 0x22ca230c33b0241 0x359c623447b8256 0xe740da86bf0ea6) (w 0x4c42378528873b 0x33bc52e446f8256 0x120e5df898c88fb 0x29e424dc07d02e5)) (q (w 0x2e041c586b71a6e 0x119c15182a501ea 0x345446c8d970e4a 0x7c2488a5d00a6) (w 0x2524451893d123e 0x1ba4718878d11da 0x1b1c4e187810ede 0x131e2e484a79cae))) (q (q (w 0x1ef427f85050e09 0x38c40a78ecd09e7 0x1a0c46f848111c6 0xc47384c70b92) (w 0x132626480528a7b 0x13dc20e80eb0bf5 0x263424180530992 0x3d41c58d9c8af7)) (q (w 0x33444ef82a3054a 0x234c15f82af0e4a 0x1cf448c89311132 0x17ee3fc86c11c62) (w 0x2ae45a484ff0e09 0x17fe3b984811d9a 0x14141e08bf30e09 0x334461e838b09fe)))) (q (q (q (w 0x24544658fd7055e 0x17ec2d789610bfe 0x1a0c33f8a5d0af6 0x1e3439e84c70b92) (w 0x1fe456d8e310f7a 0x29721e0c0030a7a 0x1ccc28784c78906 0x14a287c8ed11ce)) (q (w 0x7c52e8d150ab2 0x1e1a29ec9491a0e 0x268c4c3814b0c7e 0x322422584890ace) (w 0x2ccc3ea8ef709ee 0x19fc52e848300a6 0x24005850f0a7a 0x1f6c3c686830002))) (q (q (w 0x143e00183c11c62 0x13fc151839d0f0d 0x2d341578cd11186 0x53c4628c151692) (w 0x23a44738e3311be 0x1cf4471888311da 0x1fe456d8e310f1a 0x14ec1068788829f)) (q (w 0x12cc0ed89cd169a 0x341c46c856b1572 0x228c4a4894f123e 0x35a1cece310f1a) (w 0x2d3415182a50046 0x2ae463a877d139a 0x350c5f58b490902 0x1e3446a88cb119e))))) (q (q (q (q (w 0x16bc4b08acd1c62 0x301a011c7f915b6 0x38c277826d0ad6 0x343c18b8c3d00a6) (w 0x16bc01182bf0676 0x31f40a7839d0bf6 0x2b6c36086830a1e 0x2d3c56687f90f9a)) (q (w 0xa72011c0030782 0xafc157833b1d22 0x1cf4498889911a6 0x35e3fc86c11c62) (w 0x13fc282806b0ce1 0x267c3de87db0fd2 0x239c2d7863d1c62 0x238c44188ed11de))) (q (q (w 0x1ef42ff8920829f 0x252c4ab8e310f1a 0x132467a426d8b92 0x1a3c241860f00a6) (w 0x377c3c687e914ba 0x18f41c88e311426 0xc0a7826d094e 0x1aa14ec0230b92)) (q (w 0x267c467887f0a0a 0x1ef43f485310676 0x38c45fc8b8101ae 0x129c14e863d0722) (w 0x8c001814f04da 0x17cc2e9406b8b92 0x2f1479b40d7843e 0x248210fc4ef038e)))) (q (q (w 0x13a210fc21f1d9a 0xb74071848f09de 0xcec5b18627187a 0xf9c10f88db057e) (w 0x25442b58d850efa 0x38c43ed894b12ae 0x87e3fc87cd15b6 0x17ac136cb371aad)) (q (w 0x253c568829d8b1e 0x1ef449e88a31292 0x10da16ece310fd2 0x31743478285113a) (w 0x2c6c0ff82dd0c7a 0x1fa410f83911426 0xc0a78e310e7a 0x11c06b0046))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354878382214),(1,136354945515551),(2,297137347494770285183347638311),(3,1805962143481282566),(6,98967590600839),(8,1761313),(9,98967590600851),(10,1116972981198831736),(15,9150125528252504342559),(17,9150422793316909449247),(19,126455515504777),(20,1277980),(26,30225543778783187941187598),(27,5534662808035803062311),(35,1135036313881780394),(41,1753174),(42,1121499123834839191),(43,35737886384160),(46,309521583664761586384086777889),(49,9298217486068189585522),(51,1117021915707818015),(58,4685697187451819457006285783040031),(60,47834259308566),(69,193132550029904561722414415878),(73,1062978719843836079),(74,9335020892325443477618),(77,8670987639222433071242),(78,1121499123901980838),(79,391843406298734606),(80,1058472918306521134),(81,1134942844185034787),(82,842269347316768798),(83,3245544581513081584834207688212494),(84,32039338462675541940060166),(85,62870636576515928840306823),(88,571984519989683841333472575603),(97,121508115734677),(98,36573806464478870050832398),(99,1017931725769457778),(102,127005874454574),(104,102816619053134),(105,1116995523670302840),(106,86322065752097),(107,13356005718149585920045),(109,34712057846536005809471313895814696332731686862872),(111,968390482211733654),(112,101709188136992),(114,122404993754203550075928582),(115,15089589791725851959306),(118,1540278906014588953),(126,12148154512),(135,950343094393421938),(138,1544941100557331636090438912874897083627605042037095759986),(140,792711609139134497),(142,41875144457904848849307853798786605195),(144,76171477274726773383766071),(145,9187519001731743850610),(146,93468018352177),(150,15089589791726120427526),(151,4612167954170353516576),(156,34457485285851971472023562),(158,792727004046802990),(164,990902981179441290),(166,8523238035801190350995),(168,6862481561284723867679),(169,12214255649),(170,1035946122064060530),(171,80273610948686),(175,4612203980218995982358),(177,123323420671536547930693664),(178,127001244287006),(180,123615579906890551083130902),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(189,76169189644257962249576526),(190,842273745968218226),(192,968374535333167168),(193,37783174906860529969782809),(195,1360122824748253219),(198,10470228001),(199,10470162465),(201,10201727009),(202,837701420286599200),(203,8671010163267883942002),(208,19647258394225192691089440),(213,8670987630975894544551),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,13578425000093626638381),(218,14905419600110310195234),(219,9150625516328473149574),(220,95117554827398),(221,99515601338502),(224,616559429491316288716578898035),(226,8276094731445308154164325199904790),(227,1135043459901522009),(228,194621209362531),(235,1414163272303001611),(236,10847144907794660253702),(237,2398342472198974070813),(248,8523413684433464967302),(249,129207784300683),(250,71032878246906568029356166),(254,38884604645697671513651672111068217375),(261,128104850071694),(262,1012658830597341971164761939978),(263,62870562861605474578579596),(265,20771641890460508246445965851228438562),(266,16644907145),(275,9298276030116445347954),(276,10994520702001000833034),(277,2515288693821337037996725352390699),(278,10994736881380184383498),(279,102815948431406),(280,61484137663773996925431986227134291995),(282,846779546632380530),(284,35737819283481),(289,837765199746654346),(290,70729097265501268822294642),(291,1053944578930204810),(296,3568530340386069447530724985114834506866606086),(297,562998336295469085),(301,114861309148356938415562850),(302,4243233078741328805926),(303,1058470170803470504),(305,515044717315587318310809714824),(307,14831779919),(309,16913375373),(310,123324010967339760012263517),(312,517972787932028935),(316,1360122824748253222),(321,3837278590188277342222),(322,563016481593188412),(324,26125724549620599309270050836903388166734739669023),(334,500916415465528430993999945348220637691936),(336,9334894775043940892811),(340,2028399432408039214169089823227920),(343,544971292731113504),(348,18136064266755552825303066),(354,11289920813158069854226),(355,11289920815357093109778),(356,842266599142613106),(357,121510330515570),(358,100617462112370),(360,102816485367922),(361,517972787932479526),(363,102816619585650),(364,59487719630770793872679081333079195663),(365,1017931725500735602),(367,819754100241612915),(368,837768498751094899),(371,76164724978189438934048783),(372,921139219441970303187357958226),(374,8634112118189757825074),(377,93695994163116321102151711),(378,562985691508891665),(379,1360118426701742121),(380,203417369329699),(381,8296332498741585417643786171047959),(382,1139513522344231051),(383,842268248410013742),(384,851283145722814619),(385,121508719665298),(387,97317248573500),(388,73751411796522344006262937),(398,9335110974215608688754),(399,1585369329590288416),(400,9334894774494520754291),(401,1058472920454979698),(402,1035946121862733938),(405,5030614531587394046269847436935283),(410,1121523314097201198),(414,34457559059329012568678414),(415,136353804386393),(416,479138343840552070405467397469908809023513),(421,8670784962394586398859),(423,7261870192064704909931283600498710),(431,136354609651826),(433,968317352741691409),(435,96218878451851),(441,10551785325735635435527),(443,1058472919313989746),(444,100617059360889),(446,136355885252797),(455,4103507277819859311370842327348462123133296674),(457,120956614754390),(459,84672462602326),(461,8356649893144439984435347977420832),(468,1117019716348600366),(470,9334903784442890092658),(474,102814740168737),(475,13024441748162542534688),(476,1135011022429913265),(482,35738154893360),(486,282281462007011051268118667286),(487,968354193495605362),(488,2332724718724998253256490438705158),(489,29922832695026112912244742),(491,708172733762614003680923615263),(494,96720965417101575888158752),(495,1058466873074098291),(496,1058448727105191982),(497,9150620932459060387873),(498,14228750536),(506,435807185773817442327222927495),(508,12027664488512367419398),(509,12027736546106405347334),(510,74961924229784845293609006),(511,247616118039006009236484538397),(512,1058472918575366190),(522,20771621588241142665477075745131331618),(524,8523220017003292156018),(525,127243279833567804797796360),(526,396364598112149526),(527,118209714733110),(528,136904366006386),(530,96722736381093845670412320),(531,20771215905378286051322624052652408857),(532,435805674616520401644369838214),(533,9298212921990590234684),(535,569507428439282448180212662303),(538,9335106461817874989170),(540,1486246156249423882),(542,109412398843081409199398927),(543,1062978718434410635),(550,2515288693821595278891962281033762),(551,136351656902713),(553,1277985),(554,7564079388915934544008),(555,9187518983037898793074),(556,824256599686324359),(557,111611974221965),(559,2332732150294427396269865938714655),(560,76171477274726769692713015),(562,13577452225323229380655),(563,52174531574135881825906638357912756270),(567,76473708585478954623950875),(568,1504246261309063182),(569,1504246261309030414),(570,1504245711217672206),(571,75263602079690012673384598),(573,85216178167850),(574,792727002435403815),(575,4464508426040528871457),(577,69521167565563020402696307),(578,74961887160650264221007992),(584,479174403896110727579026285000823224401951),(586,1522263958689046546),(587,1522279351851835410),(589,10551893412126692425739),(590,18136064199188913963876374),(591,14295916658),(593,14430134386),(596,14161174642),(597,963886882650996851),(603,2765612308428522508629323897660531079383466016),(605,9298194926832661831741),(606,13651108582383788711955),(607,6369444173129812637842476311650351),(610,9335115470120399896733),(611,69521167565563016778768430),(613,117657945448526),(614,9002984003701568602205),(616,14832836817),(619,1540279456911474758),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(623,1116992769051852830),(625,64987548226604016281632883),(633,8356659802408148205986344914853968),(638,309517352276634317414853787679),(640,1837523629521862681),(641,136349643120670),(646,136903762043084),(649,990910128944554123),(653,136354006221005),(655,106394622548868041376481312),(658,32705024531995672066387162856002817450277706399775),(661,75263048690874751508447377),(675,1121499123834781831),(676,563009333223759931),(678,1540278906819895321),(679,8276050094276458866467115964661770),(680,3394561215127013769238),(681,56831271426894235268499945912483307554),(682,1012721393541430119660534341646),(683,79168595558430),(688,193520221225040),(689,193520221224992),(690,193520221159456),(691,126450683019296),(694,194620672491619),(695,194621209395299),(696,15705333875),(697,129208120270962),(698,15705358563),(699,15436898419),(700,1121499123834757255),(706,138550948626493),(707,1135035758622343198),(708,1116992766300389406),(709,134155586125875),(711,8295815045245809864730139389345824),(712,3925385788800751343889395161376254756064059415),(715,1612345298024603689),(720,623992508823287650675289669663),(721,1693419988130259031),(725,124259243802738),(730,113652235457531251960594505),(734,13282196222757367775272),(738,544979539739402272),(739,2535548814761367306972833761198111),(744,1630361895557537869),(747,58830449360938),(749,15906463915),(764,5906178080),(766,43221496398194943306489878),(767,911230258961503493809039335456),(768,2535585958705718301825463312826400),(769,309519770349819128640803627040),(770,579425761341856577561457639566),(771,8634044598283698094194),(772,138554371571884),(778,24696889392),(781,1053960520640577650),(783,166029410197518),(784,183623744045070),(786,8356649893144439984429300395032608),(788,139103993348301),(789,134705409581170),(790,136353804632118),(791,124808731189362),(792,76171477238713925323776114),(793,134155586650226),(794,119311441690777),(795,1099002567986659442),(796,124258908258418),(803,69823804974935439404499110),(805,247603725516224686323537100806),(806,13724918087124272185396),(807,13724936101522781667380),(808,921139219441970303187357696050),(809,139104933027954),(810,136905641074802),(811,136905640812658),(812,842269899086766219),(813,1053960520640651402),(814,421969577030705656456758333513648002187274),(816,1040432130981806222),(817,297137347494756763937762803746),(818,1135043461982617780),(821,4766925861973865031921625960022047),(827,1585333595462623264),(830,127008760848519),(834,1585335794150318160),(836,127006882013353),(837,1116992767172804638),(838,20771641873126626801573652011042537506),(840,37481165033586331208048672),(842,96768768655499),(843,614087779435349809389650755616),(844,2535598340524221206903788348391456),(847,1139532214310420634),(848,1121524412602171542),(849,6936818045460759527558),(852,2535548806298001085418097323819039),(855,1751918947952836614),(856,13651153631026661179442),(857,1769933346462318598),(858,1787947744971800582),(859,14315123789751604543522),(861,1823976541990764550),(862,1841990940500246534),(863,15089887040847405711394),(864,3449143),(865,3984852540029980237856),(866,6174670880),(867,3547451),(868,819734300642762767),(871,837768498281513018),(872,9150625516330956275847),(873,124806650757288),(874,12323541999923178954826),(875,1117019716349010086),(876,17530678889124769464139782),(878,463043374290029522814918451223),(879,43435876941838),(880,3383583),(882,115458788237401),(884,3514655),(885,66527366348848),(886,3318049),(887,14499591230488700059682),(888,262473513392659557448776220682),(889,14794739135668052885538),(890,1769969634775760968),(891,3187043),(892,1116992772809949214),(893,30226060368689192061108255),(895,2535548814761367306961288754880534),(896,3350823),(897,3186987),(898,61147003124510512802469198710606266440),(901,3350827),(902,9187320822454533054599),(905,463901001343385614),(906,886441239125725921118713077830),(907,3547439),(908,435807790716356108556700885127),(909,282280554095039643588122443794),(912,8671010148973494280327),(914,2028436574538595664733254357082134),(915,3394556719773790756886),(918,3547447),(920,309521583627868098236667674657),(922,3416379),(923,108202661326189092844003375),(924,1134992873239355453),(925,968374535534567538),(927,3246982777081329737760),(928,517973337956999210),(929,170161290346347787704947397268622929035295),(930,2914878330060635635743),(931,3547457),(932,3219787),(933,2028471242300489109506482273075206),(934,56825306493165181198278796),(935,3318087),(936,391843406298734618),(937,1824012830304206920),(938,1837523629186318408),(939,15435874337),(940,111233498870042887031742541),(941,80273610948638),(942,15053002578592818323462),(943,1035908187906162790),(944,3187019),(945,69823841746828046554751146),(946,9187518980838405824665),(948,1657393389530579023),(950,1121523315976626377),(951,3514703),(953,24696889423),(955,6863013050369298194547),(957,10551929453568162258970),(958,1612355193965133894),(959,1121530463204868153),(960,3514711),(961,1364706691409035286),(963,37480390175749196260900892),(965,614085060385566118166249226354),(967,120959836577949),(968,639009),(969,355810211233259546),(970,1121523865060548665),(972,396364600662482975),(975,100617193595030),(976,1504258906229694538),(977,3481959),(980,1179681),(983,297137347494716228791800496162),(985,139102315036705),(986,3481963),(988,1058448728514674830),(991,129208119345182),(992,100063678767134),(993,138548934344734),(994,80273610948641),(996,833264898855452814),(997,3416435),(998,3449203),(1004,52174227224088951577941800193437548550),(1006,3568255355512842314900971159197495528282857478),(1007,5030334721773229036532871182147606),(1008,129207381934285),(1010,4612231017761222754369),(1011,98968060395688),(1013,563016481593065532),(1015,4612172451171568713757),(1016,139100771729565),(1017,13577920657407024300080),(1018,134150553231474),(1019,68727262249052),(1020,420),(1021,37782879880555839426519072),(1022,195611150781955346336275677201),(1023,1062978720179241074),(1024,684626314170916880),(1025,1134965936949428254),(1032,616567892599378012461369319538),(1033,139102315061402),(1034,19647221536770239666315286),(1037,8117535768617138929778),(1039,2398346971401226076192),(1040,1044962122311344342),(1041,1053940729431351434),(1045,842271545871089778),(1046,16980353224),(1049,123323051687096784127180818),(1052,74961886831839103649308694),(1053,20771621605574722358410737808524582946),(1054,299613227610234533879222730786),(1055,292759817054060569),(1059,1504286944178855950),(1061,118211057238130),(1062,7747992842361058353166),(1066,37782621504524573244366874),(1070,8633923006042299809964),(1071,14094123101),(1075,297137346941367964621597106216),(1079,7464540823129261119710281981100076),(1082,124259109388402),(1085,111064097464474),(1086,8633913992245169733770),(1088,819735405792378934),(1090,837749804301860922),(1092,80273610948672),(1093,1035946124077547667),(1095,1053905541636317214),(1096,116010826260627),(1098,14832697501),(1099,100617461899411),(1101,136903761952921),(1103,9298276030116244635762),(1104,68726658039856),(1106,3984857043629607616544),(1108,139102315430088),(1109,6174662688),(1110,118207567044679),(1111,842273746773524594),(1112,13651153627726985224245),(1113,32989308600346),(1114,2129905574750980839403272060272671),(1115,76473708738656327737770163),(1116,1040449725516693654),(1117,1612355193965133862),(1118,15089887047994768236578),(1119,68724778598429),(1120,138548934844480),(1124,421967084667289578646179748031015021772834),(1126,75264635128894884081279129),(1128,8671010165468786425970),(1131,842273747646120104),(1136,1117010367815032890),(1138,6899906535768945041562),(1144,1058473471284658290),(1148,124259646742642),(1151,118761685827698),(1154,9298212972024745787548),(1155,101709188136991),(1156,71031291813405979613388946),(1157,2312442299146564760276648040136722),(1158,70726772624412777812230184),(1160,1121496924475826326),(1163,55497297285360226941985524556241297431),(1166,111063224967282),(1169,126458267099283),(1170,8523238036351483216022),(1171,38884604643221791435355675125649383566),(1172,34458297014635613919461382),(1173,120956816351346),(1175,118207835979890),(1177,126458267345050),(1179,98967590625448),(1180,12214534198),(1181,1058470171474722986),(1183,6936818041063652671602),(1185,8523368657785053610098),(1187,124259243827314),(1190,69822329095795203936223347),(1193,9335174021861613166706),(1194,9298217486069330952306),(1196,127008761389254),(1197,1504313881341321286),(1198,183623744045126),(1199,13208985775934041415710),(1201,1121520564580032626),(1202,3383655),(1203,130306490867827),(1204,19647258430245742634549270),(1205,66526292598816),(1206,12322816897838418681870),(1207,1117019161626460249),(1208,35738154827808),(1209,1121514514984001650),(1210,19647110820264355939172366),(1211,560846487607654410305440867245820192505888),(1212,3449209),(1213,36573806468974221797482528),(1214,6899902034917157068915),(1215,1121498023584948377),(1217,207263848071200),(1218,1585315452715278367),(1220,563000535318749216),(1221,1360122824748220430),(1222,126456119214201),(1223,34456525915544701768908806),(1224,6174736463),(1225,66528238829624),(1226,6174736416),(1227,5906235424),(1228,36573843430029008950460454),(1229,134705007009907),(1230,810744151738220686),(1232,69823804974938738677637293),(1233,206724829847640),(1234,3088695),(1235,1058470171608981619),(1236,1035927974148694058),(1237,842273747042107549),(1238,1040432131384664214),(1239,2028461336663004930983957629059078),(1240,828762947018973298),(1241,76171477031510404481728626),(1242,3547423),(1243,8486020246692380016682),(1244,11142297321521979711530),(1245,118761685311602),(1246,1058472920589369458),(1247,846779546565165170),(1248,1441187618644942880),(1249,428),(1250,6973711529761297465501),(1251,14508844018487257410486286),(1252,463918595677175822),(1253,55617339480852335115362330),(1255,1040450275608043655),(1256,6899906540717217112215),(1257,11142315338119512449038),(1258,134155586953330),(1260,15200662096276409942048),(1261,1044962120431952007),(1262,842274297670066290),(1263,11437526296992653131814),(1264,11806479192865622130736),(1265,100616656593031),(1266,14020088512500382261301),(1268,1585352836915658780),(1269,263420325755663203586811467834382490945960918621896736),(1270,842274297670320242),(1271,1044962122311065775),(1272,19647258394216945615552526),(1273,851266649557827642),(1274,1139513522008596634),(1275,623996741834566266351730892914),(1276,3514721),(1278,3481935),(1280,98967926169768),(1281,129206710804573),(1282,1121511768487010418),(1283,86322065752122),(1284,1134987379708313724),(1285,108203325485547936780312655),(1287,3481903),(1288,19647258394225192422604814),(1289,562985691509030944),(1290,3383607),(1291,9187514494831434080371),(1293,26297162157928486757777430),(1294,3449175),(1295,26297162157928485549760526),(1296,8670938091379456270450),(1297,75263159357832243644145800),(1298,118761685434482),(1299,463901001410535438),(1300,26599578134329822517215302),(1301,129208052834443),(1302,70729023460508926341406892),(1303,1040432131183337622),(1304,98967590600871),(1305,1117010367546597430),(1306,3416445),(1307,2434136759790973803798492227059736),(1308,1747451636638908488),(1309,183632065585222),(1310,117111411417235),(1311,136903627317395),(1312,8486321985116822626319),(1314,810745251450986635),(1315,824241204979908742),(1316,8670811988390866919538),(1317,1062978718233223343),(1318,1035946675981140168),(1319,1139534963089514610),(1320,1058448729051390066),(1321,3383631),(1322,1589814654229069838),(1323,1058448728716075162),(1324,124257364500594),(1325,264949393471234821048244518918),(1326,1425454),(1327,1044962120432017583),(1328,1040432130981970062),(1329,8671010108833265868823),(1330,128657626120331),(1331,80273610948623),(1332,1121520564311597170),(1333,1585335793613381664),(1334,1612355193964904486),(1335,19647110820264355939139598),(1336,14564114486),(1337,71032730754029767500349595),(1338,23879015370781403396653070),(1339,34760565381070958293868591),(1340,14351832620417824284678),(1341,23878056036510077672480790),(1342,6936818044912748806259),(1343,17594266599438),(1344,842274297670213779),(1345,3481969),(1346,233653200879664),(1347,10551929453568162258958),(1348,1058472919582457970),(1349,12617969311018801094687),(1350,13557252179),(1351,968374537145409671),(1352,6494024117452704669832),(1353,562985691509047338),(1354,10551893420373096783894),(1355,842273747042017394),(1356,581901641900173287865934069814),(1357,66527433523256),(1358,102816753819802),(1359,247605841542286926641138581510),(1360,2535598340524221206903788415500320),(1361,3246987262537337356310),(1362,1135043453391888414),(1365,1117021357562339383),(1366,1012721393541430119660534218762),(1367,1134973634403524686),(1368,1135019269840666778),(1369,117659959230487),(1372,193520221151264),(1373,129207784136843),(1374,129202213765184),(1376,120958829617266),(1377,96218408665131),(1379,120960708993171),(1382,3416427),(1383,481918149437308975),(1385,9187537021625127215218),(1386,71946777681974601931646337049015083037),(1387,1058472919582482546),(1388,6973707030560253460595),(1389,3449191),(1390,1121499123834855559),(1391,8523233532751855820915),(1392,2398324453952643661847),(1393,6863017558368448749683),(1394,1657384041802375215),(1395,128657626120396),(1396,124257096065138),(1397,1053968764360220736),(1399,14020088509751536082989),(1400,120960037904523),(1401,123617277192009961460531234),(1404,842273747041992818),(1405,71946777714161043026866710741162213408),(1406,119311374540934),(1407,468422742979641361),(1408,4612167960768295854112),(1409,6936818041062914310258),(1410,139103993176218),(1411,120960709116018),(1412,37782769146048201573662752),(1413,846779546564911218),(1414,118211594494102),(1415,14094540954),(1416,9298122869241979469856),(1417,7453322348985018196026),(1418,124807925784691),(1419,6936818045460960821362),(1420,563016481593032760),(1421,11806479192865622130720),(1422,9335110950026084720754),(1423,117110606028833),(1424,1630371791766306890),(1425,623988277582909994478114914452),(1426,2150183024433192946639856491315210),(1429,15638077643),(1430,1040455773099180175),(1431,1135043453391888462),(1432,1040455770481967273),(1433,8634040081488521805939),(1434,36272091640008665385730100),(1435,202317388111945),(1436,71032915320556843022278798),(1437,8523219964218478682138),(1438,1657384043480096815),(1439,69823362077433436214272115),(1440,202317388120143),(1441,15906521293),(1442,1058473471284396146),(1443,202317387866183),(1444,1585333594590093344),(1445,1035925232752582790),(1446,1630361895557636173),(1447,416),(1448,68725382578205),(1449,4746628604347835298664172181831822),(1450,68727262240828),(1451,846779546565034098),(1452,12618090908207934595091),(1453,1121523315976298665),(1454,32438948806682),(1455,1121523315976364201),(1456,6899902032168378056819),(1457,30790016974870),(1458,118761685926023),(1459,842273745229897842),(1460,1044962122311319752),(1461,63140865398124028221031242144504447048),(1462,115462278439051),(1463,1855549571292463121),(1464,11437373169657520209951),(1465,424),(1466,73752592536779443454320793),(1467,32989308665882),(1468,63779392602162),(1469,963881381267652723),(1470,1040450275608289415),(1471,17594266632214),(1472,35738154893344),(1473,14020088512500852416604),(1474,1135036313882042570),(1475,8523287577596651708530),(1476,100953275899579284265820174),(1477,1058448729051324530),(1478,792729753094414482),(1480,1135036308512653446),(1481,1058464120469282930),(1482,34759015656392787813941270),(1483,1711436585058705437),(1484,68726658236496),(1485,1657393389530579024),(1486,1010265462141132813510994296857),(1487,1058466873208397938),(1488,11806479192865622065184),(1489,68462706006793751221031839225776193568),(1490,3837283091039662768160),(1492,74225155981401),(1493,1666456664415027250),(1494,486445940266885152),(1495,129207381745803),(1496,8671010164367127076978),(1497,1711436585663029340),(1498,7896107292887120011378),(1500,2908499),(1501,127008761258150),(1502,1058472916428152946),(1503,7932937721842857205875),(1504,8670960624772433813658),(1505,71031291772857637833588850),(1506,972895730301067417),(1508,1103484175300837491),(1509,1504253408134668358),(1510,1012735900393213761052850970642),(1512,950359589014364275),(1513,68726658187306),(1514,118207097659506),(1515,1121530463204606041),(1516,71031328720404924974973062),(1519,247605539200129040543652315146),(1520,1950152650922614810),(1521,100957481266335730660638790),(1522,8634112117639532363818),(1525,13208413755560050876454),(1526,7464223872398003729398358012690466),(1527,6457139642003507781767),(1528,63779392733266),(1529,30226244908197420007301154),(1530,127558852821063),(1531,118761685377159),(1533,17531121683048928624328710),(1534,1346594981489491974),(1535,70730646769448624687939643),(1536,1053939631262097546),(1537,886435798775101724901966872623),(1538,15704342561),(1539,61484056442545548688442607980019204146),(1540,6774587281134231325918179115991110),(1541,990463861641951598581708652594),(1545,8560329705972183711912),(1546,102260487438368),(1548,4243233054552609906714),(1552,75263602025646816876478609),(1553,129758144053347),(1554,10551893411576601034759),(1555,9866182799),(1557,3246982782028527960095),(1558,1040432681274515591),(1559,9150404758577434976288),(1560,517967839459205205),(1561,819741454247182390),(1562,12482723873),(1564,9297996782740225589302),(1567,468422745127256096),(1568,1657384041869484079),(1569,8670938101276738822258),(1570,15638143153),(1572,116009685147786),(1573,68613440138143526198296711),(1574,968374536876802195),(1577,14020088505352482938909),(1578,71946777681972486200700469567958466566),(1579,1022603762376443580140264611857),(1580,100059182391311),(1581,15089702383366206349318),(1583,64475265903537215234865257122017591328),(1584,117269494144196338226946082),(1585,11806208973589042167833),(1587,102816485294234),(1588,1121523313090437255),(1589,139100771664029),(1590,815237854619844742),(1591,55009039670789640770813983),(1592,1040428282691068039),(1593,1058449279075868826),(1594,6979977264),(1595,14765605011),(1596,1058472920454586482),(1597,1441187618913452079),(1598,1116992767508471840),(1599,12214476854),(1600,102265050841121),(1601,93698613726890970654892070),(1602,1040428282691272873),(1603,103366643761299),(1604,102265051635847),(1605,57181517660198),(1608,14351922699557398528015),(1609,2312410116030310727779912348074015),(1610,1135011021960126620),(1611,98416425255046),(1612,193520221225037),(1614,1139513521673158810),(1615,1035946125889290383),(1616,1035946125889290374),(1617,990895282450432033),(1619,66527366406200),(1620,8782530966035846037480816169443342),(1622,67133519155187911042231414372339908647),(1624,788210208669253766),(1625,138554371711148),(1626,9187518997881440100524),(1627,8633859946850014077069),(1628,1072111384775679615552410804238),(1629,11031603344631304355874),(1630,10551893420373029634070),(1631,4464512930189374914577),(1632,11437499272096421175334),(1633,360331405596942367),(1634,9298217483319410770074),(1635,127008760782983),(1636,13872514559911175979064),(1637,1612415116274950179),(1638,123617129618052973334986786),(1640,11806461178467179749408),(1641,1044962121572802695),(1642,9298276034507780390972),(1643,68726658138172),(1644,16643981345),(1645,11585118260682304167978),(1646,13651113095330943262770),(1647,1585333595127021600),(1648,129207784546474),(1649,517972787999858726),(1650,9664061455),(1651,12322888959833724805134),(1652,1179729),(1653,10994750418568285085706),(1654,355810211233259542),(1656,1116940541712662558),(1659,1585314902959194137),(1660,5234892847),(1661,202317388120111),(1662,108202698242195238399959087),(1663,6863017558367844589683),(1664,4295352335),(1665,1135033558256771143),(1666,103916131229846),(1667,136347495628832),(1668,98967590600734),(1669,85221816000646),(1672,126449676247070),(1673,842269899086971035),(1674,74961887286757101973921907),(1675,98967590600768),(1676,13356577745121250492458),(1677,824256600088977543),(1678,1040455773099180166),(1679,76471457997162163891142791),(1680,108203325485547936780050479),(1681,8670811987840976789619),(1682,136351656124446),(1683,101716571013289),(1684,127008760971335),(1685,1116994974383554617),(1686,6862977020473640075402),(1687,1139539913509134509),(1688,1139539913509036205),(1690,1035946122198278258),(1691,14351814606019314769930),(1693,128656954572938),(1694,13356577675302262013994),(1696,12618608874393092939858),(1697,8634112154473641828406),(1698,136127403725285994049282505562781470867474),(1699,71032288009629259174928499),(1700,972895731106128019),(1701,1824026575273435208),(1702,128651249950750),(1703,411077715827796721407849408258558233034758),(1704,792729753027223687),(1705,8276094658303894024842268803063837),(1706,788210208870621214),(1707,1837537374155546696),(1708,788223404620783751),(1709,14942074387581001416719),(1710,66497414120943053429628961),(1712,129207381500043),(1713,1117019716348870822),(1714,129758144512139),(1715,1837523629790265373),(1716,195612056885992719552767737871),(1717,37481165033586331208056864),(1718,1657391190574424112),(1719,1121523314097250473),(1721,914332989407846546),(1722,120960373448861),(1723,136355079987368),(1725,13355929156955920621615),(1726,1121524412870746278),(1727,1040455773166362759),(1728,71946493673768975580257750110984880142),(1729,663582),(1730,1135043460975263849),(1731,255041945181199821217651351566),(1732,1115125743146102711470055765401584230054576134),(1733,8707921672960638042284),(1734,113648325319807451179450398),(1735,1053967119656853683),(1736,1135036313881641130),(1737,1012721392360838498943123038222),(1738,1117021365884239977),(1739,2028436574538595664740951072702495),(1740,1116991675178483832),(1741,1053967120931905690),(1743,297135835857889432578000748568),(1744,842269349062525062),(1745,123616354697175890575892514),(1746,968375087236792473),(1747,1837523629521952844),(1749,309515236398254127075517857826),(1750,96718677800160054364004384),(1753,1693419988130259000),(1755,102816284008587),(1756,129206710657163),(1757,116004315774998),(1758,8670811983992216232071),(1759,1058442131310518411),(1761,11437499269896189689875),(1762,20605062391052309464000715931716411420),(1763,16711122974),(1764,11437373171306787553299),(1765,85222285762590),(1767,1044962121572728967),(1768,101167351849095),(1769,1288112508703596558),(1771,968374535332282392),(1772,120960708722802),(1773,100953238713362108937527310),(1774,16912449569),(1775,562985691509022752),(1776,14094123083),(1777,968375087236817043),(1778,1040432681274720431),(1779,693602726965411862),(1780,111064097464459),(1781,968375087236694151),(1782,11437499272096421175318),(1783,8375664084311025746090),(1784,1135036313881763886),(1785,1139513522210095258),(1787,846779546028318867),(1789,9664077854),(1790,1035927975088218151),(1791,828762948898177171),(1792,96768164479022),(1793,3984960645111929495594),(1794,26391433527334),(1795,9150620988537844391975),(1796,465525387689586840804952077868457921830927),(1797,12482912314),(1798,75263159303789047847223432),(1799,11437373169657520111647),(1800,1058456975187476648),(1801,34759015656392788417978390),(1802,945799354604838926),(1803,945799355611480095),(1804,3246987262537337356302),(1805,1441187618913378336),(1808,777516413555760094553181634604),(1809,1288114707726852110),(1810,102816485187731),(1811,968367938397724810),(1813,13356005718149585920047),(1814,129758144094347),(1816,413),(1817,8634112156672665083962),(1818,11437526291494759424041),(1819,108211921663782136115421222),(1820,1040432681274490926),(1821,297137347494792792734781767714),(1823,411078048925814595148352666896638757109794),(1826,1044962120432017454),(1827,2914833287466285522969),(1828,97318524526625),(1830,4125806661722910743014263376384913609589063714),(1831,1472695771055865862),(1835,432),(1836,35737886392352),(1837,747805852612901954708832616486),(1838,64986515114354248252702858),(1839,1040449725651321031),(1840,6863017558368784269427),(1841,923347885311082635),(1843,76171477274750968814780530),(1845,517972787932512298),(1847,129206173704365),(1848,11585037196439035723823),(1852,95661806845974),(1853,35738154696721),(1854,6369414462570566893675908771987500),(1855,4560929806862167753587972250840509997209976866),(1856,1040432681274704047),(1860,931043344219167655751412285492),(1864,544971292731105312),(1866,9150404801458388541468),(1867,6973711533059362496566),(1868,127558852329543),(1870,9298001285247925452954),(1873,1058458625931436205),(1874,35738154819616),(1875,517946946456313882),(1877,74961887002970943901786144),(1878,12618036865563303231567),(1879,1058442131310518414),(1881,824254950418817166),(1882,66527366414392),(1883,1040455772226789511),(1884,68727262240860),(1886,828762946549137542),(1887,3984911094522052993056),(1888,166029410254886),(1894,5906227232),(1895,1072111387911702669827462397966),(1896,1035927976699158551),(1897,26296534905579585715617823),(1900,1139544860908167229),(1901,102814740168782),(1904,55315034689386229911437448),(1906,117581244339748101895807014),(1909,96768432914478),(1911,48384350666774),(1912,65288783413198209518993543),(1915,66526292607008),(1916,824242854582894622),(1917,13872496536164938293303),(1919,851283145185796126),(1920,128651249950798),(1922,1116992768381034553),(1924,75263491412736369298186390),(1925,1121498023584800798),(1928,115462278168669),(1930,111061009932371),(1933,2434154103344120398951144307089448),(1936,108203104088588605979025455),(1937,102258474082319),(1938,842273747645841542),(1939,1040432681274703918),(1940,11806956639297712128032),(1941,1245217),(1946,126458199072832),(1947,1135043455740772441),(1948,226504563097632),(1949,138548934844494),(1950,6774587281134563385326454354542662),(1952,138554169466958),(1954,12322785372643577421855),(1956,8670757939147554734219),(1957,115462278144147),(1958,8486470663287348846742),(1967,122105197364106410368237602),(1968,6936696433976766767243),(1971,1040455771018895529),(1972,14020088512500852416541),(1974,963872585039945786),(1976,9150625516330956480680),(1981,117657945956491),(1984,52174349017582079009859655311515041832),(1985,3246982767184114343958),(1987,118761685704851),(1988,1504258906229694478),(1989,1116976274834137118),(1990,74961333740315296645193758),(1995,663616),(1999,66526628208720),(2002,287),(2003,17044175241230),(2006,97311141625888),(2008,396360202615783438),(2009,11806479192864816627741),(2010,810745251450986526),(2011,1661872248266997774),(2013,6899911046515867697290),(2014,1040455772025577647),(2015,824258249557745814),(2021,91277847448039477437923375),(2025,369),(2027,136351656296505),(2028,563013182521401386),(2029,5903665253400881897533),(2034,193519952715808),(2038,1058466872469971101),(2040,563016481593196636),(2041,13208904651217364893760),(2043,68724845707293),(2044,463919145969901590),(2045,990907379225952402),(2047,14905446625006609326090),(2050,13651153631026661310514),(2051,517946396431958042),(2053,139101778436253),(2054,972895730636382343),(2058,12322888959833657573390),(2059,23879015370789649801011222),(2060,91268995096625),(2062,343),(2063,68726658031664),(2064,1657463217041768478),(2065,5905842206),(2067,13577366647032892629039),(2068,13651396827605965365330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561603 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35b430c82570899 0x16bc1a18347077a 0x17442f6861280d7 0x24042ff88f2829f) (w 0x38c43de878d11f6 0x87e01185c90006 0x4ac09882311089 0x2b343fc87cd11ba)) (q (w 0xa244634231969e 0x2d2452e848309fe 0x340479a8ecd1572 0x237447b888711e6) (w 0x2d3c566814f0f1a 0x16bc7f98e310f7a 0x5cc3fc8adb11f6 0x240c57588fd0462))) (q (q (w 0x240410f89c30dd2 0x231a0a7c0030046 0x1af410680170002 0x4d409988f302c6) (w 0x240446e88f7110e 0x8c718878d029e 0xf9c5e2421f8006 0x33340fd88c70b32)) (q (w 0x352c6ab8827036a 0x13dc282850900a6 0x20f4338866f09de 0x279429a85310732) (w 0x23dc4438ff10d1e 0x1fa43ed863d11ba 0x8c63fc8adb1c62 0x58c03e82c30d79)))) (q (q (q (w 0x178410c88f316ba 0x5cc00c82310bd2 0x221c2bb821f16fe 0x53c47d88dd11ee) (w 0x1ba4718878d1202 0x87e00180231386 0x4d41b4874b0fd5 0x19bc298883c84af)) (q (w 0x2dfc07186e50ac6 0x26342f8801704ae 0x23ec47b88870462 0x18f457787db0f1a) (w 0x237415d8e310fd2 0x16d447e8bff091e 0x23ec3fc8adb0fb6 0x87c1768aeb17e2))) (q (q (w 0x24040a78e310c7a 0x8e001802311ba 0x23846ec852f063d 0x1e3447688e31ad6) (w 0x8c00188e71c62 0x236407c87de829f 0x1dbc21886d4843f 0x15146ec80531386)) (q (w 0x25244ab846f10ae 0x27a2118c1310256 0x128c6ec88130a5e 0xcb212bce310f1a) (w 0x297434b828986f2 0x264c198834304a2 0x135c20687870972 0x3e407b8527091e))))) (q (q (q (q (w 0x14bc22580e302de 0x3bdc33b89a31bce 0x4c412b805309ee 0x38c43ed878d0e7a) (w 0x1c5c4e187810dd2 0x4ac0a782311cae 0x452128c0030046 0x28240cd878b00b2)) (q (w 0x24bc42581010002 0x2ea440c84a31bb2 0x2dbc27781c71e6e 0x1664a0894b1ad6) (w 0x4564e4816f0799 0x38c4128805910b1 0xc0a781310462 0x263202cc12b0046))) (q (q (w 0x8c6497814f8216 0xd2414481031051 0x3e41cb42518662 0x1f5c744425781c6) (w 0x13bc70c42c38d7e 0x1f2216ec07317ee 0x7a4547832d059a 0xc7e52e83178216)) (q (w 0x424082dd003e 0xb346cc42dd923e 0x7a468d89e31a5a 0xa8c6c443978012) (w 0xe766cb807d054a 0x246448a888d00d5 0x1cf43c98e1b1382 0x1f221dece310f7a)))) (q (q (q (w 0x272a1e0c28906f2 0xb3419744378662 0xef452e83790782 0x1cc5bf80e30b92) (w 0xf064e186e902e6 0x3efa226c77b0c59 0xef452e446f859a 0x1cc2e4831705ba)) (q (w 0x32844e186e902e6 0xef65bf80e30946 0xb747a683311325 0xef42ba89d50c76) (w 0x38c2518a2509de 0xe5c16c42dd96fe 0x247c41a8a5d07e2 0x2b6c1e08949003e))) (q (q (w 0x5cc03980e30ff2 0x2dfc07589c30dd2 0x369c21987a0803f 0x253c03e86bd1a0e) (w 0x24f44518949123e 0x18e453281ae85b3 0x159c4d18d6a872f 0x471887db1752)) (q (w 0x643b7801f05b2 0x3c44e186e902e6 0xc5bf82dd00a6 0x3ad200fc0590046) (w 0x3e40298a2509de 0x23b447388c51a56 0xb6607180230006 0x2c1c06f843b0ae9)))))) (q (q (q (q (q (w 0x151404a84a3018e 0x3a442b8053106a 0x38c46c81db01f2 0x176426280de812b) (w 0x22a41c48ffb0876 0x34d46688575105a 0x31c4978a25161a 0x1a4206fc4a3083e)) (q (w 0x14c3bd8ed1119e 0x8c16c809501be 0x1ba40718e310e7a 0xc00f8b7f1386) (w 0x310c31a409580b2 0x31c5128b0d0aea 0x216402988370946 0x236c0ed80f901d2))) (q (q (w 0x2dfc071809511de 0x1640118003003e 0x1660f981ac803f 0x2ae4277852f173d) (w 0xae45c040959fca 0x5c35e40df91b2 0x297200bc98d02c6 0x10dc5c042d9811e)) (q (w 0xef61d1897085bb 0x237a1e0c23111d9 0x14bc293848f1d5a 0x1e3447388e10a3e) (w 0x4ac71889c30f02 0xe9462f443780a6 0x14a435786d90a5e 0x10c402880b501ee)))) (q (q (q (w 0x1fa439e8115079a 0x10da08ac12b1c62 0xc011812b0782 0x1024791831e8783) (w 0x1cc2518b0d09da 0x237c03e8016863f 0x14c078888311c6 0x2dfc0b980e3063e)) (q (w 0x270c3c686e90782 0x23b4011801f1c62 0x144054431f8006 0x2a66738475088e) (w 0x5429f84411ccd 0x3764085823110ae 0x128c39d892f1096 0x3dc05442318256))) (q (q (w 0x247c41c83f102de 0x252445189c30ede 0x369a054c1330b92 0x29ac756816f155a) (w 0x38c43c6891f1072 0x24f44e187810dd2 0x227c24789491146 0x4ac054857510ea)) (q (w 0x4c41188053026a 0x377c71040a98d06 0x1c741628a930496 0x3dc35a80070e0e) (w 0x2b6c5098ccb1072 0xd0c72b86c70ff2 0x29721e0c3911702 0x22344c6874304a2))))) (q (q (q (q (w 0xc2c1e08251922a 0x29721e0c3911702 0x1c741628acf0512 0x20e407180f7000e) (w 0x1fe456d830b1996 0xe445c083430662 0xe445c082510782 0x2a40298133026a)) (q (w 0x2a634181310462 0x8c62c185810d1d 0xc7c01180030151 0x92c4f540a9803e) (w 0xdc45d082e503fe 0x1b8439a873d0f1a 0x5c44b4849d0dc6 0x946451893d0722))) (q (q (w 0x10c452e808714e9 0x22541f38b07062e 0x2c3464f84ed1912 0x944071892f1942) (w 0x94648f84a30616 0xa2612582310e35 0x7fc3f48343016e 0x2e045bf8b771166)) (q (w 0xc2c1288a131c62 0xb9414442518722 0x22cc0ff87e901e2 0x38c45c08b7f16ee) (w 0x2a412880531426 0xc185831f0722 0x35a2054c01f0046 0x2ee5b18a7f0176)))) (q (q (q (w 0x220c341854b0296 0x24cc46f80e3118a 0x128c4978dd9161e 0x34ac011801f0006) (w 0x1072128c12b0152 0xa2602980f911c2 0x2dfc05488c504a2 0x2c1c2a1884284a3)) (q (w 0x13bc31a843b04a6 0x38c0748a25104a 0xc063857504a2 0x34ac462801f0046) (w 0x2a446282890152 0x414080801484a3 0x3a540958b93125e 0x76c6d682b90aea))) (q (q (w 0xe445c0841f018e 0x2522082ce310e7a 0x41402988a3043e 0x9441c88b81089e) (w 0x8c001801f0152 0x355c20684d6843f 0x5bc2938aad091e 0x19dc77b8de70a5e)) (q (w 0x87c6d6887f1466 0x1e3439e812b026a 0x8c44e187810dd2 0x4140298e310fd2) (w 0x9441c88b81089e 0xc011801f0152 0xd0c05b890a820b 0xae45bb88b316fe))))))) (q (q (q (q (q (q (w 0x1fa4118810501be 0x284c7188b8103fe 0x7c05482510722 0x834463401f8046) (w 0x5e4818163002e 0x2a604a8e310f19 0x38c476684f30d89 0x3bdc054805281bf)) (q (w 0x8c4798f970153 0x3ab2082c01f1202 0x3764247805309ee 0x211400b85451026) (w 0x4ac09881350266 0x23ec46e88f7110e 0x270c3c08e310f1a 0x28942778d6a802f))) (q (q (w 0x14a10fc68311ee 0x23dc341821f0d22 0x41138052843f 0x83435e88c701e2) (w 0x1f410f890302c6 0x2dfc0b980e30106 0x237447b8887002e 0x15d401188fb1202)) (q (w 0x270c3748e310f1a 0x23cc001801f020a 0x112c3824017803e 0x112c309401f87aa) (w 0x13ec23f40238bda 0x1d52082c01100a6 0x1af441940238046 0x309426e807d017e)))) (q (q (q (w 0x2fe3c086e902ee 0x40520b1c18b002d 0x270c7fc876f02da 0x14c48084f711f6) (w 0xc0b6c01111e6 0x32a200bc01702c6 0x14ea0b1c7170c3e 0x24da0bbc7890dbe)) (q (w 0x3f4c3b9421f8466 0x94615283ca844f 0x3a041458353043d 0x18645cd829311d2) (w 0x87e0f585ad0b82 0x103c20b8b9b17c5 0x942129c7490dea 0x20c1b94251866e))) (q (q (w 0xb161a98de28513 0x1e5218bc1090649 0x2e645aa8b1b0b5a 0x13d4292431f8722) (w 0x2e240ba432580a6 0x1e345298797136a 0x29141b38a2c86e3 0x3abc759899c86cf)) (q (w 0xf060f78dce86e7 0x110434a8e6f1e91 0x2efc27188851ade 0x2c4a1eac4a503d6) (w 0x159421884ef16fa 0x1dc43cb8471130a 0xf5452e829f1952 0x220c47180171c2a))))) (q (q (q (q (w 0x2984084805887ab 0x29745df86611672 0x23bc1ea80731e46 0x382c46f80170d56) (w 0x87c1f38fb680b3 0x1f1a084c9ef1f7a 0x87e14f90271952 0x220c471810914ba)) (q (w 0x1847888b0087ab 0x181443e85ad09c6 0x7ac4f78fbd14c2 0xf540398f2314ba) (w 0x23a42b886ab11de 0x382c46f801700b2 0x2c40cd811c80b3 0x1ddc3b286ab0b0a))) (q (q (w 0x3db452e8f2906b2 0x54439e812b0a5e 0x2cec03a86c5132e 0x237c00b80591c62) (w 0xc8c0fe40599c16 0x29744d086ce80eb 0x15cc5af866b14d2 0xcc52f411d91be)) (q (w 0x28bc33d8359021e 0x42470a862f1bca 0x366c32b83088213 0xd9c1c485851a3a) (w 0x22940048f7b00c2 0x181480c887d1016 0x1cc03b866114c2 0x17ac46f81eb0212)))) (q (q (q (w 0x47447486ab11de 0x18600b8e0b00ea 0x18452e8f23043d 0x47447486ab11de) (w 0x220c705805900ea 0x5a02cc01711c6 0x2e1429440618d56 0x1de2208abb00eb)) (q (w 0x225455c8585076d 0xd2c73041098a5e 0x17045df867b0162 0x25040b187c6821f) (w 0x21c14f8b090c32 0x29740f5810e823b 0x5c2d68481023a 0x66e039884c821f))) (q (q (w 0x27bc52f8b3909c6 0x1d8451c41fd83d6 0x103c22484390966 0x3d1423889850aca) (w 0x2e443b88797008a 0x38542bf84a502c6 0x2974043829f023a 0x43c1e0848103fa)) (q (w 0x43e2e4806100b2 0x1dc427389b51ba5 0x12047d8847309de 0x29843028b5283fb) (w 0x138c08481fd00e6 0x15c40f58fbd07ce 0x4720fec0170b7e 0x16b40fe8a5d0902)))))) (q (q (q (q (q (w 0x7f6087806100b2 0x58c3b88bf51e89 0x120414f811d0afe 0x15c44f78a5d010e) (w 0x164030810f03fa 0x18941528e4c821f 0xe2c1c68369114e 0x18479487730722)) (q (w 0x1642c686670b92 0x1f3471887bd0e7a 0x7f600b8b3b0ff2 0x254421984510ba9) (w 0x13d41c8836b0f0e 0x3ca455c877309e2 0x1e3439e86ab1d9a 0x2cec0988e310f7a))) (q (q (w 0x2d3c56681fd00a6 0x43e02c8017021e 0x3ca41c886ab1241 0x5c0878e310e7a) (w 0x1aac084410f80b2 0x14444a14109802e 0x18120fec3d907b6 0x1cc0438a5d03d6)) (q (w 0x128c0848b071c2a 0x42600b81fd0646 0x2d141bb80330d41 0x11043558b9103de) (w 0x2d7c5748a6904be 0x33a40cd40338ae6 0x26841558a610c5e 0x379416687e71402)))) (q (q (q (w 0x66e2e0867b1d02 0x101c004802f10f9 0xcc0f5819b14be 0x7f60a08e628337) (w 0x4742bf81631cad 0x29740438481053e 0x5c030819b043f 0x66e02c810f0212)) (q (w 0xb362408a551571 0x50465a8d9b1bc9 0x2984147887d04b2 0x152c16680730c0a) (w 0x3dea12cc1eb0a5e 0x6c46f28a2f06b2 0x96457384a90c5e 0x27bc52f83e70806))) (q (q (w 0x87c2df83db07b2 0x5c01980610336 0x42602c810f0212 0x223435586991241) (w 0xcc084891b122a 0x5c3338059021e 0x1bfc0b782dc80b3 0x332c498894b0722)) (q (w 0x117a084c7f915b6 0x12f435e410f9b4e 0x5d45bf80830e96 0x38cc5a6850101ce) (w 0x1140f9850711d2 0x2efc0e08885104a 0x220c47185771246 0x382c4cb84ef0d8a))))) (q (q (q (q (w 0x1fe43e689c30dd2 0x1e0456d8acd064a 0x2974259878d0ede 0x38c44e187f9169e) (w 0x382c0a886c5132e 0x2b8a0cdc01711ce 0x1ebc011421f86ae 0x318c2838945117a)) (q (w 0x7043af882f03e6 0xa941518a5d177e 0x1bec55c84ef0966 0x24c444c85670736) (w 0x1cf449185770cce 0x8e71887bd0f1a 0x38c2408ddb1d99 0x9664e1876f14fe))) (q (q (w 0x141c50988bd1aad 0x2274418895118c6 0x26bc0b48500851f 0xc7c5a688a7106e) (w 0x13bc0e0828f0ad6 0x1cf42408ecd0ee6 0x7064558e310f7a 0x1f40e081f31721)) (q (w 0x2efc03082590106 0x2d3c56689230aee 0x5c02c819b0046 0x8c3a28a5c8047) (w 0x29fa011c0590336 0x7064e1876f12da 0x9660e086ab0211 0x12043b98d531b89)))) (q (q (q (w 0xfc471887bd0f1a 0x29ac118810e851f 0x1f435e828f0722 0xfc45ac81c10106) (w 0x1e0471887e90f1a 0x2b6c66582591386 0x66c01180530ff2 0xca2011c059002e)) (q (w 0x189c159836901c2 0x5cc0718ca1091e 0x1f344e186e914fe 0x4cc04540e18ff2) (w 0x24841c882f505ba 0x15ac070827100c2 0x55c02281f31236 0x24642bb826f177e))) (q (q (w 0x116491888d11be 0x1f740da80e516fd 0x1ec1a2838b071a 0x15c75288290102) (w 0x11452e8a17006a 0x1cf44468915002e 0x106a022c8df1c62 0x369c1f685b10912)) (q (w 0xa9429a8d570072 0x248450982f51312 0x29e462d86cb0d56 0x29fc0b980f701d6) (w 0x223446f89151232 0xe64e186e90ff2 0x22c0e282711cfd 0xa8c09a813302de)))))))) (q (q (q (q (q (q (q (w 0x284c17a898905ba 0xe403089210722 0x1e34446891504de 0x1e0446f89191c62) (w 0x5c72b86c71386 0x164011804500a6 0xd435582e68073 0x237c446803914ba)) (q (w 0x8e00b8023122a 0x14bc2ba89bb072d 0x3b3455c809509de 0x16418b80398946) (w 0x116718878d0046 0x2f2c0788bcd1b4d 0xf342c88ecc81c3 0x238c4738e0b07e2))) (q (q (w 0x270c3b78e310f1a 0x3963fc8adb1996 0x4241f880e10799 0x3b3455c87730d56) (w 0x332c07281c10902 0x1dbc56d804500a6 0x270c3fc878d0f7a 0x5c01180591c62)) (q (w 0x8646e8828c808b 0x358457d892b1d7a 0x14bc79d8a5d0662 0x2c6c48d82930546) (w 0x1a6450989891bbe 0x1cf403089210722 0x237c4468e311cae 0x199c0118045122a)))) (q (q (q (w 0x2dfa011c0170616 0x11e46a940458176 0x1f470486bd07a2 0xa2427a8b5900f2) (w 0xfc407c8a870ef6 0x239c46f88c5085e 0x38c43c688e31106 0x1664e187810dd2)) (q (w 0x1f5c6a2857d0ca1 0x5a409981fb0666 0x3e43bd82f316e2 0x1b044e186e9057e) (w 0x254205dc7f90f9a 0x1bfa070c9350c02 0x3e405d83910462 0x1af205dce310fd2))) (q (q (w 0x2d6407b8c5b0936 0xfc453586ff1b4e 0x234c46788db085e 0x38c43c68ccb0176) (w 0x2b6c4e187810dd2 0x25dc4b840eb8ff2 0xe6a07bce310f7a 0x5ca084c2a718ae)) (q (w 0x1ba4144839d18b6 0xe346c4410f9386 0xd475281350102 0x38c439e82511832) (w 0x367c07381688337 0x43c259817681cf 0x89c7668ab9073a 0xa240ed8e310f1a))))) (q (q (q (q (w 0x6b2087c9c30dd2 0xa4411f85dd1e96 0x2d942728073162a 0x5de2b88e1509ce) (w 0x6c47168dbf0c11 0x76e1f285bf19a6 0x178c3cb813117c1 0x150c2318ab91082)) (q (w 0x1272098c8cb0a5e 0x38c018808f1586 0xc60958a991866 0x5243f785e91c59) (w 0x4c429480311082 0x129424c81db0876 0x202446d839102ee 0x21fc5388c7f0212))) (q (q (w 0x199c2c688c51196 0x14c400240318ae2 0x28442fa8ab9082e 0xa7c3618371116a) (w 0xe442678087023a 0x22542468262800b 0x4042938b0f0086 0x385427380730192)) (q (w 0x10e0f98b91094a 0x144c29384a51101 0x10c2d088951866 0xc43b68b5b1afe) (w 0x424404800514ba 0x21fc53888db18fe 0x18433388cb118a 0x1600b80230b1a)))) (q (q (q (w 0x5dc63884a50361 0x210c29782931ac2 0x13bc55c80f714ba 0x382c0a8880b117e) (w 0x199c44188ef182a 0x15c4718878d0b1a 0x1dfc40a403186c6 0x139c27280e30b3a)) (q (w 0x14345018562811f 0x18ec247808f09de 0x1e3415f86230c4e 0x15a43fc87cd1c62) (w 0xc446f408f8ae2 0x105c2de4031811e 0x1eac02188e91732 0x2d6c6bf82530eda))) (q (q (w 0x94455c8a5d0a62 0x5444058a6b09de 0x238c4778c151c16 0x1e3439e858d0cce) (w 0x270c3b78e310f7a 0x5c1b180610062 0x229c0874031800a 0x10e2e482270c06)) (q (w 0x1bec087831f01c1 0x89c2408e310e7a 0x22745e988a6811f 0x23a070c1a50352) (w 0x10c76680e109de 0x18400280310087 0x2fcc18f4031802e 0x14c441483330a2a)))))) (q (q (q (q (q (w 0x180c4c48a131636 0x237c44689210306 0x38c439e8031122a 0x1600b8061000a) (w 0x31fc37f8a6b122d 0x231443f88db1272 0x38c43c688cb119e 0x369a018c9c30ede)) (q (w 0x29ac07b80451b46 0x220c4778e0b117e 0x3e4718878d11c6 0xbcc0d180ba811f) (w 0x10743fc86c1011e 0x6c04540bb81f2 0xb9c09983911cf6 0x237c446892105e6))) (q (q (w 0x2a1c3bd80490176 0x1fe437486c10062 0x163400280531386 0x18401180170cce) (w 0x2ddc0958bc0800b 0xd3428582bb0816 0x1cbc3c2834111aa 0xc7c420852f0546)) (q (w 0x29ac298825303fe 0xe4445f89891426 0x236c49c8c3918fe 0x233c462887f14e2) (w 0x1e3439e86671196 0x270c3b78e310f7a 0x2cdc6cf4101899e 0x177c5bf85e901d2)))) (q (q (q (w 0x29345e085210256 0x13bc2678e310f7a 0x12cc2138d9e8213 0x2e6408488e8821f) (w 0x12cc087840b0b62 0x94455c88430a5e 0x305470588bf14d6 0x238c44188e711de)) (q (w 0x38c43c6873d0cce 0x4262bb8101099e 0x38c439e831f0c05 0x4040218108823b) (w 0x284c128829c8087 0x223449086031312 0x10c48c891511be 0x38c43de873d0202))) (q (q (w 0x40673d808a8087 0x37f402481330722 0x1dec44689210036 0xc407582f3150e) (w 0x1b04021805300b2 0x144e187f90dd2 0x8c00b866700c2 0x1544297881a800b)) (q (w 0x2c3c0958a070192 0x167440886551286 0x28944dd88ff01c6 0x2a8a00dc0c70946) (w 0x209458780e90256 0x6c27785150a1a 0x6e20f84a31c16 0x385407087730739))))) (q (q (q (q (w 0x270c3de86e90512 0x15cc35584a31c62 0x248434c891a8087 0x6c0218915111a) (w 0x107c06386ab0ae6 0x5c00280230cce 0x14c35580308037 0xe740d280a28063)) (q (w 0x29fc041808f0ee6 0x10e71887bd01f2 0x284c4c48da30389 0x237c4468921102a) (w 0x1e043558043122a 0x107471889c30f1a 0x6c029803101f2 0x5c01186670b1a))) (q (q (w 0xc620f80308037 0x139c27584991cbd 0x1661ec81fc8087 0x26f2041c6350085) (w 0x274c602408f8a36 0x84459580ae8147 0x169c6b1887b0076 0x2be5dd8d1d165a)) (q (w 0x86c35d879d1959 0x75c1b7813318b6 0x1f3415f8ea71ce2 0x68c72b86c70ff2) (w 0xdb413f40c983a2 0xf945dd81cb0636 0x4ac0b580750876 0x1c5c3fc86c101f2)))) (q (q (q (w 0x3ae00880531cae 0xcc431c8c49024d 0x72c18d83190566 0x23441f28bbb007e) (w 0x4262b984410876 0x4244aa80590135 0x5fc0c288491052 0x3ac7d38cbd19ca)) (q (w 0x15cc52e80f902f2 0x1fe436089c30dd2 0x3bc202cc01100a6 0xcfc47881f1085a) (w 0x123c03c8a8b07ce 0xc6415983310c72 0xf945dd81cb0636 0x1643558629011e))) (q (q (w 0x270c3fc87810d82 0x14c0a980f902f2 0x1660cb85730022 0x26e14d8297153d) (w 0x189c31184b10929 0x4c607c883881d7 0x7e243801f0d89 0x5266768dfd0635)) (q (w 0x24541b6809b1371 0x33b404081491232 0x4ac09a825714fe 0x395c38b87f90d82) (w 0x1f8431a88288137 0x128c27789950a5e 0x38c0748053144a 0x26c3c98b7f0ef6))))))) (q (q (q (q (q (q (w 0x24a204dc9c30dd2 0x211c55c41518352 0x60e28285f882ef 0x14a0c2c7931195) (w 0x26520d4c0110e62 0x2de424a84ad095e 0x86c0ff81b505de 0x74c3898a271982)) (q (w 0x1de4075857d0ada 0x187c62d86bb0f3a 0x4d415f80f502de 0x1fe43e686c10266) (w 0x2972099ce570e2e 0x3e409941498292 0x17243fc86c10292 0xe4a099c2bf14ba))) (q (q (w 0x237c55c852f01ca 0x3960958e310f1a 0x3d40778e4f07f1 0xadc52d414981f2) (w 0xc6c04081db8582 0x7c63fc86c114fe 0xc6c18c82e5131d 0x7f602481d30102)) (q (w 0x13c12586bb1ffd 0x3d40b78713144e 0x1ef400f421b81de 0x144310401f9c62) (w 0x5d203ec07d02e6 0x26d4396817103fa 0x22435986cc82e3 0xfc43b98f3c8113)))) (q (q (q (w 0x13d427884811572 0x7f66c18cf082eb 0x2aea113c4a51a91 0x148c294848f1756) (w 0x273c113875b0882 0x1d4c2568994847f 0x188c2b6879b1a96 0x21dc5a48aa50d62)) (q (w 0x29ac3fc87cd10da 0x94e4e189f910f2 0x246448f8aaf19b9 0x98e04a805284b3) (w 0xa3604a817500a5 0x35ac27f801f1471 0x89c6b9428f8306 0x14c6ec8b07086a))) (q (q (w 0x13bc2818ba90a5e 0x21dc76686c51dee 0xa763558876844f 0xaee2f5853918a5) (w 0x37c029823f10e1 0x13bc436887703fa 0x1fe43e688691d9a 0x17246c186c50a5e)) (q (w 0x15b431340df8d06 0x123c6f085d6847f 0xb363fc87cd0c4e 0xafc6f680e3180d) (w 0x2b6c72b872d111e 0x2cd216ec7f90f9a 0x6c40db42e5874e 0x7760ee8a5c836f))))) (q (q (q (q (w 0x2972119c23314b9 0x7a452e423d847a 0x7b60f68a5c83d3 0x29720efc1df14b9) (w 0xa2c52e42e793b6 0x90e13782428517 0x2972148c29114b9 0x7ac52e423b8476)) (q (w 0xa1e1438a5c83d7 0x297204bc26f012d 0x78452e408d811a 0xab61568a5c83c3) (w 0x2972155c2ab14b9 0x9bc60942818502 0xc261378a7285df 0x297218bca4b14b9))) (q (q (w 0x32c452e431f9896 0xc964be8a5c8647 0x29721a2cc8514b9 0x2e3452e434b9ab2) (w 0xd8e6938a5c869b 0x29721b4cd1b14b9 0x2a3c52e436d8f72 0x82e1058a5c8727)) (q (w 0x29721cbc9ef14b9 0x37dc52e439d9442 0x83e137820e874f 0x29721dbcdef14b9) (w 0x9bc6c543d59a26 0xfe65698a5c87db 0x39e2201c65914b9 0x36f452e440984de)))) (q (q (q (w 0x106e7b88a5c881b 0x2d2a0f9c1f314b9 0x9bc013442784de 0x10b65818a5c804f) (w 0x2972217c93f14b9 0x35fc52e443396b6 0x10de6388a5c886b 0x297221cc26f196d)) (q (w 0x397452e444799a6 0x112e137888a8893 0x297222fcfbb14b9 0x31cc52e4463933a) (w 0x11d652b8a5c88e3 0x297223ccb3f14b9 0x9bc42e447f938a 0x12565178a5c8907))) (q (q (w 0x2972049c09314b9 0x274452e449b9a62 0x129e1378c00893b 0x2972257cdb714b9) (w 0x379452e43018602 0x2960528a5c897b 0x2972122c26f0489 0x3d2452e44c59aaa)) (q (w 0x138e38c8a5c8993 0x2972273cd5114b9 0x2cc452e44e99f6a 0x13ce5248a5c89db) (w 0x297227dc77714b9 0x106452e45019786 0x141e3908a5c8833 0x29720a6c14d14b9)))))) (q (q (q (q (q (w 0x121452e450b8ec6 0x34e0698a5c890b 0x29721bcc37914b9 0x2ec452e450f9b42) (w 0x6ae0d58a5c8a23 0x3132289cbef14b9 0x7d452e451b84de 0x147e3e48a5c83eb)) (q (w 0x2972290ce4914b9 0x26b452e453b8e2a 0x15666ae8a5c8a7b 0x4ca2b1c76514b9) (w 0x345452e413384de 0x16613780588af7 0x2972137c94d14b9 0x87c52e437386e6))) (q (q (w 0x2c60588a5c843f 0x29722c2cbbf14b9 0x249c52e436786ce 0x168600880528b23) (w 0x21b442d81a910f1 0x169e36986468353 0x5942b682bf2009 0x2a940e4456d8b1a)) (q (w 0x27940da80d715de 0x352c3cd856d0bd6 0x16e42dd87e90f9a 0x17471887f90f6a) (w 0x1634434899116e6 0x13dc43c886d10b6 0x6d202ec5a110ee 0x7c3a982a305e2)))) (q (q (q (w 0xf2c128867119a2 0x1f6c2d084ff0a0a 0x38c46538eb50e7a 0x16bc432886d10b6) (w 0x349443888770b92 0x7e341830b002e 0x21e41c881a91701 0x349400f886510c6)) (q (w 0x5c185887710e2 0x6a61498e00803f 0x1fe41478adb1dc9 0xe2c161428f8b5e) (w 0x2e043ed82a50546 0xb0e19d8e31055e 0x3cc2588bb9092d 0x136c26b86730ade))) (q (q (w 0x1e8c3c087db0e6e 0xbc6394872b142a 0x7a1e5c1cb0521 0x308468444978d56) (w 0x12c59244db88ee 0x220c4738a271372 0x160c2be862289ff 0x8b405b8bfc8a0b)) (q (w 0x12c00c81a5049a 0x26e466083150632 0xa7c63d81d3144e 0x94419984fe8adb) (w 0x23740ca829f1d4a 0x1c5c718873d11c6 0x1443141959cae 0x8342a744ff91ba))))) (q (q (q (q (w 0x29ac55c807d0a62 0x240c432854f91e6 0x125c2e4888711f6 0x395c4da8e310f1a) (w 0x1f3428289c30ede 0x160e27f82bf0ff2 0x160c300800510f1 0x17243fc87cd0a0a)) (q (w 0x160e27f82bf092e 0x219447981330f25 0x377c43c41338616 0x125c09980050b6b) (w 0x4ce2e48583032a 0x1e45c2848f0a45 0x21944ae80f90862 0x328a0cac9c30ede))) (q (q (w 0x17a413585490a5e 0x86409585e1008e 0x6541c88a931d4e 0x37742d0879107e2) (w 0x125c3ab8c35057e 0x8fa023c1330aee 0x1adc357879d0926 0x1dec13141338d7e)) (q (w 0x1ba44fc88df01ca 0x39602388631386 0x1e344da876f0a9d 0x21947188e571386) (w 0x221c47b88fb1206 0x166211fc4970b92 0xa347664263803a 0x1e342e4894b1242)))) (q (q (q (w 0x270c3b78e310f7a 0x1834131891884d7 0xbd441d87250116 0x8c450987f915b6) (w 0x4d453f83330fd2 0x38c439e8b1b0572 0xc3c18681a70722 0x1b1c1998f81057a)) (q (w 0x2c6c50981ff1cae 0x38c43f482310e7a 0x714029408b8722 0x21a445e8989012a) (w 0x3e040d3830f0116 0x2c6c11881ff0666 0x172413583911426 0x38c43f4878d0e7a))) (q (q (w 0x270c3c08e570d8e 0x11c00f84970cce 0x16d2045c0e5047e 0x22c072823f0136) (w 0x22e02384970616 0x2fc0e780db16c5 0x5ac2ad84f50b36 0x1a142a980f90ad2)) (q (w 0x3e5c43281951f12 0x38c43f4878d11ee 0x2b6c4e187810ede 0x3cac0898ddd0ff2) (w 0x26e2d0879107e2 0x13d42a485f51811 0x360c34285530ab6 0x8c42d083f10316))))))))) (q (q (q (q (q (q (q (q (w 0x199c2e4809b0722 0x1dbc71887e90f1a 0x1d5c6ee89c30f02 0x1fe456d87911996) (w 0x11c24b8c350b42 0x240a00fc01f0116 0x221c47988650b8e 0x13d40fd80da808f)) (q (w 0xbcc5b8815f0ab6 0x168443280f90f32 0x38c43f48f2b0226 0x1f342828e570e5a) (w 0x23ca045c2bf0ff2 0x1f3428289210c02 0xf3204dc2bf0ff2 0x332c43c894b01f2))) (q (q (w 0x1b6a05fc7f915b6 0x3cc07d8137000e 0x1b1c5b18b7703ae 0xb2c5ba40e59cae) (w 0x4de32a849f0a2e 0x57e43b84f709bd 0x140a0b5c06710c5 0x21a426f825301be)) (q (w 0x19c2c685c90616 0x7c0b582bf003e 0x24044b588f281bf 0x7e40d188c882d7) (w 0x3964660838d0716 0x141472b872d1702 0x69e15f87f90f9a 0x1acc377838d03ad)))) (q (q (q (w 0x190464181d90dfa 0x1cb407d80f30b76 0x2d8c54d89930e6a 0x13dc15f8b4f1cae) (w 0x37c2d0858d038b 0x218c18588770f82 0x19c436885b10ca 0x12480340df803e)) (q (w 0x36040da82770d76 0xe341c58cc11c6a 0xf1439680fb01e6 0xafc72b8b630b42) (w 0x216c4368057053e 0x21dc3e0886310ca 0x12fc4f041cf8616 0xe443a3872d0d8e))) (q (q (w 0x7c03381ce83f3 0x74418d40df81be 0x7e443c41cf81f6 0x162c18a41d19cae) (w 0x395c4c9872d0c76 0x2d1410482ee83f3 0x28c2104c573042a 0x37c3df4207840e)) (q (w 0x1aac033c01f00ce 0x5ec26688aa81bf 0x197c71380c1147a 0x10d41f280431722) (w 0x306008876d0a1a 0x237443180bb11bd 0x19c333801f0b1a 0xcdc726417b81be))))) (q (q (q (q (w 0x18041c681a7114e 0xafc282836f008e 0x7c2c685c902f6 0x395c36380df0cce) (w 0x86403387f90f9a 0x3644219893705c6 0x19c02980df003e 0xe2458f83e4842b)) (q (w 0xdbc33e803f1112 0x226c23b81291526 0x377415f835b01ba 0x30d43d48f2b08a6) (w 0x395c363821502f2 0x10cc49b80c10432 0x364430483ed1aca 0xc2c00f806701be))) (q (q (w 0xc2421a81ac8183 0x1d45c28c771576 0x30421d8ce1134e 0x2a32060c0df003e) (w 0xafc80386270256 0x139210ac7f90f9a 0x18ec24786810b3a 0x37b431186270662)) (q (w 0x395c3968569057e 0x30427f87f90f9a 0x143402180e30022 0x5ea021c01f00ce) (w 0x2ec43c417b986a 0x172404d80470c02 0x37c333801f0b1a 0x1f340bd82bf0a0a)))) (q (q (q (w 0x85205dc0670ff2 0x8fe2b482190bba 0x135403983cb0635 0x178c218895d0c42) (w 0x189c05d8791047e 0x395c396817b057e 0x1fe43e689c30ede 0x6c2da42538ad2)) (q (w 0xf42023c04704c7 0xfa4620885b0bea 0x1204680808700fe 0x37743c8862112ba) (w 0x14142f18431008e 0xafc11f81cf0c4e 0x15a406f801f02f6 0x395c3968e310f7a))) (q (q (w 0x1fe43e689c30ede 0x10c02980c104a6 0x13fa021c0df0c12 0x8fc27f4047986a) (w 0x2ea11fc01102f7 0x14c1ef854308a6 0x10ec06085e3047e 0xafc27f40bb8086)) (q (w 0x123c3fc87cd0c4e 0x2ec4b38b430022 0x2ee02180c10ad2 0x8546f48c8102f5) (w 0x15a42f182190486 0x10c21d83d90182 0x2b9446f417b8176 0x1f3431382bf11ba)))))) (q (q (q (q (q (w 0x123c71887f90f7a 0x2ec0bd85e91686 0x10e02180c10ad2 0x180423388a70735) (w 0x69c36387cd0a0a 0x38c472b87f90136 0x103c5f1409b857e 0x83205dc7670eaa)) (q (w 0x1dbc72b89b500fa 0x5ee43280c19386 0x12cc3b785350176 0x3e5c76689c30d8a) (w 0x221c47b890311e6 0x172404d420d8b92 0x98c10686670b1a 0x19c06f84ff041a))) (q (q (w 0x17a45f6409b803e 0x36c3808d56841b 0xfcc1f481fb03b2 0x22c08982f316e2) (w 0x221c2d08f2b10ca 0x1fa415f890311ee 0x36e72b872d1c62 0x2dc47d3836b0191)) (q (w 0x340407c86a905e6 0xafc47b888710ca 0x37c4818e570e5a 0x163404d85a111ba) (w 0x1e3434280db003e 0x240c4798f971c62 0x19c333858d11ba 0x7c04d85a101be)))) (q (q (q (w 0xccc19b86f08193 0x2a4c5bb80e5009e 0x377442d886d0722 0x62c0c885a10b92) (w 0xdbc0d28132809f 0xcdc0e781d70a0a 0x1b1c3e683bf0666 0x395c3fc81d10e5a)) (q (w 0x16842e4818b009e 0x16340648c35057e 0x26c021824901be 0x72c74c4043803e) (w 0x26e00d88dc809f 0x23cc28886ff00a5 0x32644388f71206 0x10c2e4801b02c9))) (q (q (w 0x26c06480db803e 0x1aac2e4816514c6 0xc2c00f804300ce 0x26c06d84088137) (w 0x10c2e4816514c6 0x7b40dd409b803e 0x1d47088377177a 0x65408483e715ae)) (q (w 0x15cc355819703e6 0x3cac3d483f902f2 0x17240b28a630f22 0x10c0088e570e5a) (w 0x26c2d0830b003e 0x86423d40c980ce 0x65c0848a8900ea 0x440bc85730d56))))) (q (q (q (q (w 0x1cb4185801f0086 0xe44033809b1cae 0x3cac6ee8a630192 0x1aac2e481650f52) (w 0x30d400f80670086 0x16461a40678136 0x10c03385c902ca 0x7e04d830b003e)) (q (w 0x14c27785af05b9 0x218c692815f09be 0xc2c00b887710e2 0x1663558043803e) (w 0x17ac060826d1571 0x240c479886511fa 0x1ef43c6888711f6 0x13bc08e40679c62))) (q (q (w 0x21a46c188791d9a 0x141402c8067000a 0x1fe43e68047057e 0x2e52021c043003e) (w 0x7ec32e8a37026a 0x3e41798b710346 0x14142d08e570e5a 0x1663fc87cd057e)) (q (w 0xe4420a83c301c9 0x191402c886510b6 0x2d3c566863d01ae 0x189c24985050c46) (w 0xafc3fc87cd0ad6 0x349465340598b42 0x1aac00b806799b2 0x52c08980591bba)))) (q (q (q (w 0x1d5c61a84531e56 0xc2c02185a1180a 0x17fc4a24043803e 0x1ef43c6894f1236) (w 0x10c478a40599c62 0x2bac5908ab90c4e 0x1e3448188f311fa 0x2b343fc87cd1c62)) (q (w 0xa8c71d409b969e 0x1bcc1608c0a8193 0xc43240d794b6 0x17342e5821481b7) (w 0x103c5a0895d0862 0x1dbc71887bd082e 0x5ec3aa40df9386 0x2ae4259875901be))) (q (q (w 0x23dc44388f31fca 0x1dbc71887bd0f1a 0x237402185711386 0x36a06fc01f11fa) (w 0x349206dc0430d56 0x16340d3830b0006 0x10c06d84ff0d56 0x349442d81c48213)) (q (w 0x1634185800319b2 0x14142d080db0086 0x1f340848c35057e 0x355a06dc6ab0ff2) (w 0x6c0214109882e 0x40840648fe4823b 0x21e442d88691426 0x1e34021858d023a))))))) (q (q (q (q (q (q (w 0xcec00f8e310f7a 0x16340d380db0666 0x326021804701be 0x199c0e58d290115) (w 0x221c432801705e6 0x395c39685a10ae2 0xa14090408b803e 0x30d41c8801f180a)) (q (w 0x37e06d80c91bba 0x10541e18b7101c9 0x1cb42d08b550c8a 0x1fe43e685051cae) (w 0x6941c884530296 0x199c15f8ddd1526 0x3774602808b01be 0x30d406d8043003e))) (q (q (w 0x1aac481408b8192 0x23f443284fd002e 0x22c46e888711ee 0xc2c440c9803e) (w 0x216c1cd88688007 0x38c42c6829f00c2 0x22c00186670192 0x36e023830b0086)) (q (w 0x2cf419983a30cc5 0x17ac4e08ea5204e 0x163444188e911de 0x32471887bd0e7a) (w 0x7c02180030cce 0xe04580db0616 0x3846ef819b12a1 0x1fe43e682bf0a0a)))) (q (q (q (w 0x22c06d80030b6a 0x61a001c0c9003e 0xe8c5f64043834a 0x122c23240db8bd6) (w 0x36425540df901a 0x151440981610982 0x3cc0e6864a823b 0x384c13c838b071a)) (q (w 0x88c60c8acf0092 0x141438b8c050146 0xafc0e787f90f9a 0x168400f8e570e5a) (w 0x3240218047053e 0xc0458e570e2e 0x3b437681988007 0x28e00b88628117))) (q (q (w 0x12d432640c98d56 0x2e62090ceb9132a 0x36ac2448997082e 0xe7c57987d70242) (w 0x220c05186671542 0x1cf412888dd11c6 0x23bc46e80031c62 0x28e00f88e90192)) (q (w 0xccc1d187bd17d9 0xa7c02b8ea51c62 0x2dac4ca40c99d22 0x121c19b87e91b56) (w 0x15c7528e310912 0x17ac748829f1142 0x28e61a80a28243 0xb0a099c4870d19))))) (q (q (q (q (w 0x21dc42d886d0b5e 0x1a0c051886510e2 0x21c20b0c0170006 0x19e18585a100ce) (w 0x89a0b0c161002e 0x5c00f88691b06 0x15a40fc41658006 0x406410c81cb0ba6)) (q (w 0x2d3c566860d024a 0x65649584c482f7 0x5ec1e28ed90c2d 0x360c4c8852f032a) (w 0x13dc4c9863b0f22 0x1ea466c8d251df6 0x1684185886508a6 0x301471887db0f7a))) (q (q (w 0x5c00f81650006 0x12e43058f9e82f7 0x1f4c0e4864f1af6 0xe3435b86f30dee) (w 0x31ec2dd89930716 0x216c4368efb09ee 0xc2c4328cd91a4a 0x38c43ed873d0b42)) (q (w 0x28c0bd8b4f159a 0x5842c680170d06 0x7c0b28c050006 0x2c6c43c41618d56) (w 0x38c439e886508c2 0x5c00f81610146 0x17400b806702cb 0x59400b81610146)))) (q (q (q (w 0x14c420b875480bb 0x2ae43b48a6b0182 0x221c05188f31d9a 0x1e3448188fd11ee) (w 0x7c0b08e310f7a 0xe64154406790ca 0x228466b85b3072a 0x3062af855b1732)) (q (w 0x6240608f350f31 0x23f447b88870146 0x19c00885a11206 0x219447d801f02c2) (w 0xe541cc87ae8183 0x16842ad84f519ae 0x158429a886682cb 0x1a1410081650f32))) (q (q (w 0x23cc7cb901f0ed2 0x221c02e86670146 0x1e342d0890311fa 0x5840338e310f7a) (w 0x2194060858d003e 0x6d41fb808a8183 0x13414d829707a6 0x74c3898e031b92)) (q (w 0x1e0472b872d0b42 0x12c459a404d9386 0x2d1c6a58eb91932 0x66427c854d01da) (w 0x1340e4879b0dda 0xaec66d85d50132 0x1b1c3c08acd01be 0x2f4c3c687bd0fd2)))))) (q (q (q (q (q (w 0x395c4e18b4f09fa 0x88c03385a11c62 0x23f448185eb0182 0x28c001888711ee) (w 0x174333801f02c2 0x31c05f8052809b 0x584001830b1242 0x1662033c01f0aea)) (q (w 0x18344a281d507de 0x14c437887d9121a 0x2624151883b0d32 0x2b6c72b86c701c2) (w 0xe441188a130ff2 0x2c6c19b83330fd2 0x4d4045ce310e7a 0x19c1c88b1b0572))) (q (q (w 0x17433380a30006 0x584718873d009a 0x58443c4067803e 0xc3471b406780ce) (w 0x75c306879d128a 0x22c41d88bd0d32 0x2b6c72b86c701c2 0xe441188a130ff2)) (q (w 0x1cf458d83330fd2 0x28c00180671c62 0x174333801f02c2 0x21e4026801b009a) (w 0x2ec780401b82c2 0x14c429a860f132e 0x262441d88bd0d32 0x1dbc509866701c2)))) (q (q (q (w 0x38c43f482311386 0xc5c083330722 0xe4402e801f02c2 0x6e02680a30036) (w 0x377c4a88fcb1295 0x28c72b8717053e 0x7c00d804d02c2 0x377c1cd892080cf)) (q (w 0x5840518e3101c2 0x163400f805d0cce 0x6c026829f00ce 0x20ec15a80e48037) (w 0x335c2ae88a10786 0x6440c580e10bd6 0x38c43f483910462 0x199c6028ddd0b42))) (q (q (w 0xc051816100ba 0xe00d804d003e 0x21cc42d886d0d31 0xa544dc401b90f2) (w 0xd644d8401f843a 0x1762b883fc809b 0x18ca033c2eb01b5 0x2012045c1b1035e)) (q (w 0x14c65f857b096e 0x21a40fe8ecd0902 0x5c43b886110ca 0x2a2051c6ab0006) (w 0x5c43b88690902 0x2182051c6ab0146 0x1600188c7000a 0x3e1c2c28181148d))))) (q (q (q (q (w 0x1e0424884ef00a6 0x270c3c689970ede 0x15dc47d81f31c62 0x28443288f31f2e) (w 0x2a600285c9110e 0x2ec35f870b1cf9 0x12cc29a82a50546 0x1b1450989fd0e6a)) (q (w 0x12045b98b4f132e 0x21b443488790722 0x172427f802310b6 0x28e05480050146) (w 0x125429e84790fcd 0x5a054c1eb04de 0xc600188610062 0x2a0c4fe878d0519))) (q (q (w 0x17245b98e311d9a 0x28447d88f30177 0x21a2050c0a30062 0x8c3df88710176) (w 0x28605080a30062 0x13bc1f384eb00a5 0x3b3466181c101c6 0x340447988650812)) (q (w 0x28405dcf970147 0x9f40278472817f 0x12042e2829c809f 0x28405f802310d2) (w 0x2fc01185b5000a 0x11e0508047000a 0x42d78ba9187d 0x21c4434848110ee)))) (q (q (q (w 0x30435585b48183 0x8c43187bf053e 0x2840238031017e 0x14940738d56808f) (w 0x18448185eb166e 0x2b6c5a684b300fa 0x1ba43b78781159a 0x1ef45a787f90d8a)) (q (w 0x38c44e189970f1a 0x221c06688fb15d6 0x3e5c47e88f311ee 0x18643280170cce) (w 0x182050c8b51759 0x13fc0028f970146 0x131c0294061808e 0x1aac43b81fd07fa))) (q (q (w 0x15c400280610046 0x163c08440a3808e 0x21b442d8ecd1006 0x229415288790902) (w 0x21e46a68391025e 0x120443984ff0146 0x11c030802310d2 0x371c43b40a3800a)) (q (w 0x28c05fc5c51bbe 0x18401188690902 0x5a2002c00509fe 0xe46ab805305f6) (w 0x1dbc4fc8ae9082e 0x270c76686c51732 0x23cc47b888711ba 0x240c2ba8f9711fa)))))))) (q (q (q (q (w 0x1401880470046 0x5c01180cd0d56 0x2892030c0050062 0x3b3427785091bae) (w 0x21dc77b805310ee 0x21a424080050062 0x1aac00d40a380c2 0x218c43280a30cce)) (q (w 0x6e002804700c2 0x1401880230175 0x120405f40058036 0x14431886510d2) (w 0x228c07b40058036 0x6e240829f0b8a 0x2cbc4908f010fc9 0x2dcc3d185af1416))) (q (q (w 0xdcc123813c8047 0x1314274837909c6 0xec770800b0012 0x5e400181530206) (w 0x1ea46c1800107c6 0xc0a98f2b08a6 0x5c43b8865000a 0x2c41aa80a88063)) (q (w 0x54c27d80111df2 0xab426440478006 0x7ac23c80470ab2 0x3cac00181530022) (w 0x8aa023c7bf000a 0x15a47028c310426 0xf9c2d485a50396 0x1fc04283d109ae)))) (q (w 0x11442d685bb009e 0x11c14f8ae518ea 0x283c4fe87810a5e 0x270c0828f9f0f7a) (w 0x17243df8e3116e6 0x2194436885b10c6 0x168427b8d8310d2 0x47800a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354878382214),(1,1523767),(2,1523744),(3,1805962143481282566),(6,98967590600839),(8,1761313),(9,98967590600851),(10,1116972981198831736),(11,16644522015),(13,9150044471157001150496),(15,91277847448042775972798509),(17,5111781309106331572945489654112321),(19,126455045496879),(20,1277980),(24,16644882618),(25,1121525515335164018),(26,30225543778783187941187598),(27,5534662808035803062311),(28,106393958596715465652428832),(33,166030618255395),(34,1602453976660029837196619243814934),(35,8671010148421725003806),(38,1121496922798055538),(39,6775072593529606585026371066912782),(41,1753174),(42,1121499123834839191),(43,35737886384160),(44,9150639029324901859360),(46,74962034932767285687771182),(49,9298217486068189585522),(51,61147023404444538569972634036977664034),(53,61147003124510512802469183315899785250),(58,1135036313881886874),(59,138554237534347),(60,47834259308566),(62,12323713114164265476107),(65,1040449725114032278),(68,193128923104871765245213884422),(69,1098958582689349746),(70,79724190720046),(71,9150643533480527052914),(73,1062978719843835950),(74,12987566292009107447840),(75,78624343506991),(77,623992510446475005831101693984),(78,1121499123901980838),(79,391843406298734606),(80,2190752803561935850675113814130719),(82,842252847998574622),(83,3245544581513081584834207688212494),(85,62870636576515928840306823),(87,41210753665564417009266912332937896081),(97,121508115734677),(98,36573806464478870050832398),(100,309517654581903218964749893664),(102,127005874454574),(104,102816619053134),(105,1116995521522630702),(106,86322065752097),(107,2268186199260011093222982293004695722995455806136694095878),(117,111838108831314865306353682),(123,297136439988726310921184755744),(126,12148154512),(128,12961291464093875735083598729407709190),(135,11419319722487991735028568315067619449906917556256),(138,1393951760783318796401924240471935919788908571),(140,792711609139134497),(142,626462344346448235736973123699),(144,2535583483127871185966371248029728),(145,9187519001731743850610),(146,93468018352177),(150,15089589791726120427526),(151,4612167954170353516576),(152,74961886831839105192820767),(153,20771641873126626986041092748138053666),(155,9187437913295058837618),(156,34457485285851971472023562),(158,792727004046802990),(164,193140409412957761349448032266),(166,8523238035799512604718),(167,1035946124077359225),(168,4206335084793312657414),(169,12214255649),(170,1035946122064060530),(171,80273610948686),(175,1116992768984743966),(177,1072086299564922611997035716622),(181,136345280839712),(182,1117019155720314911),(184,8782565639842110285384908540207126),(185,1288047087694594062),(186,7464798344880688735210975695331360),(187,12988012114834763284494),(190,842273745968218226),(193,8120770592),(194,6714858063050825785370),(195,1360122824748253219),(198,10470228001),(199,10470162465),(201,10201727009),(202,66496713009544318108942366),(208,19647258394225192691089440),(212,91268994965550),(213,8670987630975894478894),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,13578425000093626638381),(218,14905419600110310195234),(219,1117019710979915910),(220,95117554827398),(221,99515601338502),(224,391856600438267918),(227,1135043459901522009),(237,2332742053813524032056022133964806),(238,100616656707630),(239,92919940833326),(240,127004935774254),(244,100616522227758),(245,127005875298350),(246,127004801294382),(248,156547669236452464418905822690118446866454),(249,129207784005678),(250,71032878246906565814698030),(259,101716906573991),(260,74962071826253230996602927),(261,128104447197230),(262,7464513553993973967226571931877410),(263,62870489020577737673375791),(269,2150190451166623591223145204506647),(271,9187316318854703898670),(276,10994520702001000833034),(278,10994736881380184383498),(279,102815948431406),(281,129204227498030),(282,846779546632380530),(284,35737819283481),(285,102815813951534),(286,129205167022126),(290,70729097265501268687601711),(296,1441187618577784864),(299,693617018469081111),(300,916151800548438076766691115058),(301,114861309148356938415562850),(302,4243233078741328805926),(303,1058470170803470504),(307,14831779919),(309,9298217485514205708320),(312,517972787932028935),(316,1360122824748253222),(320,97318256042030),(321,3837278590188277342222),(322,563016481593188412),(323,94019452526638),(324,10551893424771143294983),(325,96768433111086),(327,307045703955152737705356738592),(328,93469629595694),(334,16979525662),(336,9334894775043940892811),(341,97318390079534),(342,97318121644078),(343,544971292731113504),(354,1121514516997644435),(355,11289920815357093109778),(356,842266599142613106),(358,5682115147490138669098),(360,102816485367922),(361,517972787932479526),(363,102816619585650),(364,79724190687278),(365,1017931725500735602),(367,819754100241612915),(368,837768498751094899),(370,2535598341431173753980246311804957),(371,1044962120431624238),(372,921139219441970303187357958226),(374,8634112118189757825074),(376,3467930593980750763120406401560156361378422831),(379,1360118426701742121),(380,203417369329699),(382,1139513522344231051),(383,842268248410013742),(384,851283145722650670),(385,121508719665298),(387,97317248573500),(395,1062978718233223214),(398,9335110974215608688754),(399,68613440138141325228826670),(400,9334894774494520754291),(401,657603620183785518),(402,6899902023371278147630),(405,5030614531587394046269847436935283),(410,1121523314097201198),(414,34457559059329012568678414),(415,136353804386393),(416,479138343840552070405467397469908809023513),(418,1040428282355720238),(421,765704855117422638),(422,792727003308638254),(423,7261870192064704909931283600498710),(431,136354609651826),(433,101716235460654),(435,70729023460508924260737070),(436,824256598612434990),(438,1058448727910498350),(440,874050957662197947152369704974),(444,100616522113070),(446,136355885252797),(455,4103507277819859311370842327348462123133296674),(457,968374537145081902),(459,1044962122311065646),(462,8670938091376771743790),(467,846779545893888046),(468,1117019716348600366),(470,9334903784442890092658),(474,102814740168737),(475,8375664084310824402990),(476,1135011022429913265),(478,562985690770808864),(480,1044962121572868231),(482,35738154893360),(487,968354193495605362),(488,2332724718724998253256490438705158),(490,842269898751303726),(491,708172733762614003680923615263),(494,96720965417101575888158752),(496,1058448727105191982),(497,9150620932459060387873),(498,14228750536),(506,435807185773817442327222927495),(509,12027736546106405347334),(511,247616118039006009236484538397),(512,1058472918575366190),(513,842269897073451054),(516,35187526467606),(518,8670811979043004538926),(524,8523220006007638736942),(525,9150625516330956423214),(526,396364598112149526),(527,118209714733110),(528,136904366006386),(530,96722736381093845670412320),(531,1035925232282550319),(532,435805674616520401644369838214),(533,9298212921990590234684),(534,6936818031165765992494),(535,6936818037214422122542),(537,1121523315976249390),(538,1040455773166034990),(539,1040428280677720110),(540,8633846428353745231919),(542,109412398843081409199398927),(543,1062978718434410635),(547,1044962121572474926),(548,64986515114352048893673518),(549,1035946124077326383),(550,708176663768079790761903906842),(551,136351656902713),(553,1277985),(554,7564079388915934544008),(555,9187518983037898793074),(556,824256599686324359),(557,111611974221965),(559,6899911046514189877294),(561,810742502202130478),(567,824258247879999602),(568,1058449279075696686),(570,1058448728715903022),(571,75263602079690012673384598),(572,69823362068422387259301934),(574,792727002435403815),(575,6973711529760827613230),(577,8633923006042299793455),(578,74961887160647514367918126),(584,479174403896110727579026285000823224401951),(589,1139539913509019694),(590,6899906540715874902062),(593,14430134386),(595,1053939631060500527),(596,14161174642),(599,102816283713582),(605,9298194926832661831741),(606,1040432681274720302),(612,8670744426149514928174),(613,117657945448526),(616,14832836817),(620,1540279456911474710),(621,5050854833395951128523527764975646),(622,1540278906820018198),(627,792726452881645614),(630,1040455770146414638),(633,8670811988390463815726),(637,6863013038273462165550),(640,71031291678273249297186862),(641,136349643120670),(642,203417369485362),(643,8671010148971480932398),(645,69823841746828046554710062),(646,136903762043084),(647,842267148361449518),(649,6383339152709354840110),(653,968374535534567471),(655,833264898251276334),(656,97318389268513),(661,75263048690874751508447377),(669,886441239125577300679326220334),(675,1121499123834781831),(680,3394561215127013769238),(682,1012721393541430119660534341646),(683,79168595558430),(689,9187518980838405644334),(690,193520221159456),(691,126450683019296),(694,53175408126124311190840962812886835247),(695,194621209395299),(696,15705333875),(697,129208120270962),(698,15705358563),(699,15436898419),(700,1121499123834757255),(707,1135035758622343198),(708,1116992766300389406),(712,38884604643221791435288119481166053422),(715,1612345298024603689),(720,704545),(721,1693419988130259031),(723,8523359631341660733606),(725,124259243802738),(738,544979539739402272),(747,58830449360938),(749,15906463915),(766,43221496398194943306489878),(767,911230258961503493809039335456),(771,8634044598283698094194),(778,24696889392),(781,1053960520640577650),(783,166029410197518),(784,183623744045070),(788,139103993348301),(789,134705409581170),(790,136353804632118),(791,124808731189362),(792,76171477238713925323776114),(794,119311441690777),(795,1099002567986659442),(805,247603725516224686323537100806),(809,139104933027954),(811,136905640812658),(813,1053960520640651402),(818,1135043461982617780),(827,1585333595462623264),(830,127008760848519),(834,1585335794150318160),(836,127006882013353),(837,1116992767172804638),(847,1139532214310420634),(849,6936818045460759527558),(858,1787947744971800582),(859,14315123789751604543522),(861,1823976541990764550),(862,1841990940500246534),(864,3449143),(866,6174670880),(867,3547451),(868,819734300642762767),(872,9150625516330956275847),(873,124806650757288),(875,1117019716349010086),(876,17530678889124769464139782),(878,463043374290029522814918451223),(880,3383583),(884,3514655),(885,66527366348848),(892,1116992772809949214),(893,30226060368689192061108255),(897,3186987),(901,3350827),(902,9187320822454533054599),(905,463901001343385614),(907,3547439),(915,3394556719773790756886),(918,3547447),(923,108202661326189092844003375),(924,1134992873239355453),(927,3246982777081329737760),(928,517973337956999210),(931,3547457),(934,56825306493165181198278796),(935,3318087),(936,391843406298734618),(938,1837523629186318408),(939,15435874337),(941,80273610948638),(942,15053002578592818323462),(951,3514703),(953,24696889423),(957,10551929453568162258970),(958,1612355193965133894),(960,3514711),(961,1364706691409035286),(967,120959836577949),(968,639009),(969,355810211233259546),(972,396364600662482975),(975,100617193595030),(976,1504258906229694538),(977,3481959),(980,1179681),(985,139102315036705),(986,3481963),(991,129208119345182),(992,100063678767134),(993,138548934344734),(994,80273610948641),(997,3416435),(998,3449203),(1008,129207381934285),(1011,98968060395688),(1016,139100771729565),(1017,13577920657407024300080),(1018,134150553231474),(1019,68727262249052),(1020,420),(1021,37782879880555839426519072),(1022,195611150781955346336275677201),(1023,1062978720179241074),(1024,684626314170916880),(1032,616567892599378012461369319538),(1033,139102315061402),(1039,2398346971401226076192),(1040,1044962122311344342),(1041,1053940729431351434),(1045,842271545871089778),(1055,292759817054060569),(1061,118211057238130),(1066,37782621504524573244366874),(1071,14094123101),(1075,297137346941367964621597106216),(1079,7464540823129261119710281981100076),(1082,124259109388402),(1085,111064097464474),(1092,80273610948672),(1095,1053905541636317214),(1096,116010826260627),(1098,14832697501),(1099,100617461899411),(1101,136903761952921),(1103,9298276030116244635762),(1104,68726658039856),(1110,118207567044679),(1111,842273746773524594),(1112,13651153627726985224245),(1115,76473708738656327737770163),(1116,1040449725516693654),(1117,1612355193965133862),(1118,15089887047994768236578),(1119,68724778598429),(1120,138548934844480),(1126,75264635128894884081279129),(1131,842273747646120104),(1138,6899906535768945041562),(1148,124259646742642),(1151,118761685827698),(1154,9298212972024745787548),(1155,101709188136991),(1156,71031291813405979613388946),(1160,1121496924475826326),(1166,111063224967282),(1170,8523238036351483216022),(1175,118207835979890),(1179,98967590625448),(1180,12214534198),(1181,1058470171474722986),(1187,124259243827314),(1193,9335174021861613166706),(1196,127008761389254),(1197,1504313881341321286),(1198,183623744045126),(1199,13208985775934041415710),(1201,1121520564580032626),(1202,3383655),(1207,1117019161626460249),(1208,35738154827808),(1209,1121514514984001650),(1210,19647110820264355939172366),(1212,3449209),(1213,36573806468974221797482528),(1215,1121498023584948377),(1217,207263848071200),(1221,1360122824748220430),(1222,126456119214201),(1226,6174736416),(1227,5906235424),(1228,36573843430029008950460454),(1229,134705007009907),(1234,3088695),(1236,1035927974148694058),(1237,842273747042107549),(1240,828762947018973298),(1241,76171477031510404481728626),(1242,3547423),(1243,8486020246692380016682),(1244,11142297321521979711530),(1245,118761685311602),(1247,846779546565165170),(1248,1441187618644942880),(1249,428),(1251,14508844018487257410486286),(1252,463918595677175822),(1255,1040450275608043655),(1258,134155586953330),(1260,15200662096276409942048),(1262,842274297670066290),(1263,11437526296992653131814),(1264,11806479192865622130736),(1265,100616656593031),(1270,842274297670320242),(1272,19647258394216945615552526),(1273,851266649557827642),(1274,1139513522008596634),(1275,623996741834566266351730892914),(1276,3514721),(1278,3481935),(1282,1121511768487010418),(1283,86322065752122),(1285,108203325485547936780312655),(1287,3481903),(1293,26297162157928486757777430),(1294,3449175),(1295,26297162157928485549760526),(1297,75263159357832243644145800),(1298,118761685434482),(1299,463901001410535438),(1300,26599578134329822517215302),(1301,129208052834443),(1304,98967590600871),(1306,3416445),(1308,1747451636638908488),(1309,183632065585222),(1311,136903627317395),(1312,8486321985116822626319),(1319,1139534963089514610),(1320,1058448729051390066),(1324,124257364500594),(1325,264949393471234821048244518918),(1330,128657626120331),(1331,80273610948623),(1332,1121520564311597170),(1333,1585335793613381664),(1334,1612355193964904486),(1335,19647110820264355939139598),(1339,34760565381070958293868591),(1341,23878056036510077672480790),(1342,6936818044912748806259),(1343,17594266599438),(1344,842274297670213779),(1345,3481969),(1346,233653200879664),(1347,10551929453568162258958),(1349,12617969311018801094687),(1352,6494024117452704669832),(1354,10551893420373096783894),(1355,842273747042017394),(1357,66527433523256),(1358,102816753819802),(1360,2535598340524221206903788415500320),(1365,1117021357562339383),(1368,1135019269840666778),(1369,117659959230487),(1372,193520221151264),(1374,129202213765184),(1376,120958829617266),(1379,120960708993171),(1382,3416427),(1386,71946777681974601931646337049015083037),(1388,6973707030560253460595),(1389,3449191),(1390,1121499123834855559),(1391,8523233532751855820915),(1392,2398324453952643661847),(1394,1657384041802375215),(1396,124257096065138),(1397,1053968764360220736),(1400,120960037904523),(1401,123617277192009961460531234),(1404,842273747041992818),(1406,119311374540934),(1407,468422742979641361),(1410,139103993176218),(1413,846779546564911218),(1415,14094540954),(1416,9298122869241979469856),(1419,6936818045460960821362),(1420,563016481593032760),(1422,9335110950026084720754),(1424,1630371791766306890),(1425,623988277582909994478114914452),(1431,1135043453391888462),(1433,8634040081488521805939),(1438,1657384043480096815),(1440,202317388120143),(1442,1058473471284396146),(1444,1585333594590093344),(1447,416),(1448,68725382578205),(1451,846779546565034098),(1456,6899902032168378056819),(1457,30790016974870),(1459,842273745229897842),(1460,1044962122311319752),(1462,115462278439051),(1465,424),(1467,32989308665882),(1468,63779392602162),(1469,963881381267652723),(1470,1040450275608289415),(1471,17594266632214),(1472,35738154893344),(1473,14020088512500852416604),(1475,8523287577596651708530),(1477,1058448729051324530),(1480,1135036308512653446),(1483,1711436585058705437),(1486,1010265462141132813510994296857),(1487,1058466873208397938),(1489,68462706006793751221031839225776193568),(1490,3837283091039662768160),(1495,129207381745803),(1497,1711436585663029340),(1498,7896107292887120011378),(1501,127008761258150),(1508,1103484175300837491),(1512,950359589014364275),(1514,118207097659506),(1515,1121530463204606041),(1516,71031328720404924974973062),(1519,247605539200129040543652315146),(1522,8634112117639532363818),(1525,13208413755560050876454),(1531,118761685377159),(1533,17531121683048928624328710),(1537,886435798775101724901966872623),(1538,15704342561),(1553,129758144053347),(1555,9866182799),(1557,3246982782028527960095),(1558,1040432681274515591),(1559,9150404758577434976288),(1562,12482723873),(1568,1657384041869484079),(1570,15638143153),(1578,71946777681972486200700469567958466566),(1579,1022603762376443580140264611857),(1580,100059182391311),(1584,117269494144196338226946082),(1587,102816485294234),(1588,1121523313090437255),(1589,139100771664029),(1590,815237854619844742),(1591,55009039670789640770813983),(1594,6979977264),(1596,1058472920454586482),(1598,1116992767508471840),(1599,12214476854),(1603,103366643761299),(1605,57181517660198),(1608,14351922699557398528015),(1609,2312410116030310727779912348074015),(1610,1135011021960126620),(1611,98416425255046),(1614,1139513521673158810),(1617,990895282450432033),(1625,138554371711148),(1628,1072111384775679615552410804238),(1629,11031603344631304355874),(1630,10551893420373029634070),(1633,360331405596942367),(1634,9298217483319410770074),(1635,127008760782983),(1636,13872514559911175979064),(1640,11806461178467179749408),(1642,9298276034507780390972),(1643,68726658138172),(1644,16643981345),(1647,1585333595127021600),(1648,129207784546474),(1649,517972787999858726),(1650,9664061455),(1652,1179729),(1653,10994750418568285085706),(1654,355810211233259542),(1659,1585314902959194137),(1660,5234892847),(1661,202317388120111),(1662,108202698242195238399959087),(1663,6863017558367844589683),(1664,4295352335),(1665,1135033558256771143),(1666,103916131229846),(1669,85221816000646),(1672,126449676247070),(1675,98967590600768),(1676,13356577745121250492458),(1678,1040455773099180166),(1679,76471457997162163891142791),(1680,108203325485547936780050479),(1681,8670811987840976789619),(1682,136351656124446),(1687,1139539913509134509),(1691,14351814606019314769930),(1693,128656954572938),(1694,13356577675302262013994),(1696,12618608874393092939858),(1697,8634112154473641828406),(1699,71032288009629259174928499),(1701,1824026575273435208),(1702,128651249950750),(1703,411077715827796721407849408258558233034758),(1709,14942074387581001416719),(1712,129207381500043),(1715,1837523629790265373),(1718,1657391190574424112),(1722,120960373448861),(1723,136355079987368),(1725,13355929156955920621615),(1726,1121524412870746278),(1729,663582),(1730,1135043460975263849),(1731,255041945181199821217651351566),(1734,113648325319807451179450398),(1735,1053967119656853683),(1737,1012721392360838498943123038222),(1738,1117021365884239977),(1741,1053967120931905690),(1743,297135835857889432578000748568),(1746,968375087236792473),(1747,1837523629521952844),(1749,309515236398254127075517857826),(1753,1693419988130259000),(1756,129206710657163),(1757,116004315774998),(1761,11437499269896189689875),(1765,85222285762590),(1768,101167351849095),(1772,120960708722802),(1774,16912449569),(1779,693602726965411862),(1780,111064097464459),(1781,968375087236694151),(1784,1135036313881763886),(1785,1139513522210095258),(1789,9664077854),(1790,1035927975088218151),(1791,828762948898177171),(1794,26391433527334),(1795,9150620988537844391975),(1798,75263159303789047847223432),(1799,11437373169657520111647),(1802,945799354604838926),(1803,945799355611480095),(1804,3246987262537337356302),(1805,1441187618913378336),(1809,1288114707726852110),(1810,102816485187731),(1813,13356005718149585920047),(1816,413),(1820,1040432681274490926),(1823,411078048925814595148352666896638757109794),(1826,1044962120432017454),(1827,2914833287466285522969),(1835,432),(1836,35737886392352),(1837,747805852612901954708832616486),(1840,6863017558368784269427),(1845,517972787932512298),(1848,11585037196439035723823),(1853,35738154696721),(1866,9150404801458388541468),(1867,6973711533059362496566),(1870,9298001285247925452954),(1873,1058458625931436205),(1874,35738154819616),(1877,74961887002970943901786144),(1883,1040455772226789511),(1884,68727262240860),(1886,828762946549137542),(1887,3984911094522052993056),(1888,166029410254886),(1894,5906227232),(1895,1072111387911702669827462397966),(1897,26296534905579585715617823),(1901,102814740168782),(1909,96768432914478),(1911,48384350666774),(1915,66526292607008),(1916,824242854582894622),(1917,13872496536164938293303),(1919,851283145185796126),(1922,1116992768381034553),(1924,75263491412736369298186390),(1925,1121498023584800798),(1933,2434154103344120398951144307089448),(1936,108203104088588605979025455),(1938,842273747645841542),(1939,1040432681274703918),(1941,1245217),(1946,126458199072832),(1948,226504563097632),(1949,138548934844494),(1952,138554169466958),(1954,12322785372643577421855),(1967,122105197364106410368237602),(1968,6936696433976766767243),(1971,1040455771018895529),(1972,14020088512500852416541),(1985,3246982767184114343958),(1988,1504258906229694478),(1989,1116976274834137118),(1990,74961333740315296645193758),(1995,663616),(1999,66526628208720),(2002,287),(2006,97311141625888),(2008,396360202615783438),(2009,11806479192864816627741),(2027,136351656296505),(2028,563013182521401386),(2029,5903665253400881897533),(2034,193519952715808),(2038,1058466872469971101),(2041,13208904651217364893760),(2043,68724845707293),(2044,463919145969901590),(2053,139101778436253),(2054,972895730636382343),(2059,23879015370789649801011222),(2060,91268995096625),(2062,343),(2063,68726658031664),(2064,1657463217041768478),(2065,5905842206),(2067,13577366647032892629039),(2068,13651396827605965365330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561603 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e42c8805d0329 0x14bc008800302a6 0x5c6c188771f3e 0xf1202ec0050b42) (w 0x16ec71f83430716 0x2b941118c750bde 0x2a0c507805d053e 0x360c0238c0516e6)) (q (w 0x1443b800308a6 0x2194436885b10c6 0xc42c6801710d2 0x7ca00bc0050f52) (w 0x8cc49d40318aee 0x225c0098f090a56 0xc43e280ff01b2 0x15dc1ac845302f2))) (q (q (w 0x54c00b84fb043e 0xc60028f2b0006 0x38c5e48bd71ff1 0xcb41938cff0b5a) (w 0xb4c2b581cb0b2a 0x3cac1ac8031180a 0x2dcc3d1879107e2 0x54c00b85a10eae)) (q (w 0x14ea018c003000a 0x7a41964047811a 0x11c3e2405d8206 0xd6402e86ab009a) (w 0x29a41b340479e56 0x3cac1ac805d0f8a 0x2dcc3d180470aea 0x1d5c2d0879107e2)))) (q (q (q (w 0x26c4002800302a6 0x54c79583590062 0xc600b8003000a 0x11e01384270231) (w 0x9c0238073014d 0x1d5c1f881790396 0x3e5c66140278b42 0x143c88865008f)) (q (w 0x2ddc095852c809b 0x123c3558ddd0722 0xc9c07182b300f2 0xfc47958359065a) (w 0x2b92030c4310b42 0x15a460285e50bd2 0x3b042cd82190446 0x16843c883f1186a))) (q (q (w 0x28c0e580608147 0xc402687a10862 0x2a0c50789fd0f46 0x30d43ab83f116e6) (w 0x140a985a10f22 0x12018c0170006 0x13246c7404d8f52 0xab407f81af0b4e)) (q (w 0x12f402e8d1d0a42 0x440f585631c72 0x3cac1ac804d0062 0x5c001800502a6) (w 0x6c406e8f6080c3 0x347456c8e6119fe 0xd64229801102f2 0xc0a98f2b18d2))))) (q (q (q (q (w 0x134402d820e8147 0x37423b815d02ce 0xca417081c31a0a 0x140a9835902f2) (w 0x29e03480170006 0x1884095843116f5 0x444328d01197a 0x13d41e840a98f22)) (q (w 0x80c43380791dde 0x2b943428c750bea 0x9f404380851b06 0x2a414f861513c2) (w 0x199c3e280a701c6 0x1ef43c6873d08a6 0x270c37489fd1c62 0xc0a98f2b18d2))) (q (q (w 0x8840d286ab1bba 0xc405181cb1d82 0x16845b98a0f009a 0x30d403080170f22) (w 0xee405640a3800a 0x1b43a68b2308ba 0x14ac3f380cf07ca 0x225c04b8f090652)) (q (w 0x28c00780ff01b2 0x18422981790d56 0x1340188adf18d2 0x140a98f2b06b2) (w 0xcc007c0170006 0x140a9804d0062 0x2042019c0170006 0x328c08b88950b7e)))) (q (q (q (w 0x39c409583890e9a 0x35ec3db86c706ea 0x114c2b4862f0c56 0x30d460282231e56) (w 0x6bc0348d1d0566 0x44196832701fe 0x17ac634806106b2 0x1aac6ee8033180a)) (q (w 0x1340188453001e 0x5c00181531e56 0x18ec5d9406d800a 0x16fc28c852f0d02) (w 0x1f140a08de90a52 0x17542b4843115d2 0x1c3c5668a351c56 0x17ac03681cb1d82))) (q (q (w 0x31a40198c050446 0x37740308359186a 0xc4229800f0d56 0xc0a98f2b009a) (w 0x2e72001c005002e 0x2d44490400594d6 0xd94001400f9092 0x2d84711875a802f)) (q (w 0x1a9456340318006 0x16840298031190e 0x24c0fa80731392 0x15dc2f3843103e6) (w 0x2402019c003047a 0x2d841ea82931ada 0x8f46f880330016 0x15dc47980930bd2)))))) (q (q (q (q (q (w 0x1ef44da88fb0006 0x23ea019ce311cae 0x114c14881cb051e 0x31ac47b8901157a) (w 0xc11e85c90d06 0x72c45d88fa809b 0x15a44808abd0522 0x2dcc3d1804d1be2)) (q (w 0xce0018033047a 0x1ef479a84ef18ad 0xa4c30c828315fe 0x3e5c3d4880d00e6) (w 0x10341b6828b11e6 0x23ec2d7800106f2 0x8f401988651202 0x219c6cf40338006))) (q (q (w 0x185c20882010cda 0x44c3b985370a66 0x2d044ae8ecd1572 0x3f5c2278e950902) (w 0x1e343de89fd084a 0xc7188b730e7a 0x24c2f485e70862 0x15dc6f88c6b08a6)) (q (w 0x1360018033047a 0x2542ff81751259 0x114c2128fd71d9a 0x8f42e4868318d6) (w 0x38c43de878d0e7a 0x1860018b7313fa 0xe241808143060d 0xc11e837f070e)))) (q (q (q (w 0x252419d842480db 0x31ac030845311a6 0x1cf40268033047a 0x13635680031c62) (w 0x235c30b82ad19d1 0xa4c718806d0f7a 0x126c2f4828b0006 0x15dc04981ab1be2)) (q (w 0xc0268033047a 0xb5c1d686ac8067 0x13401989bf09e6 0x37c2019c003047a) (w 0xc01985770d56 0x14c07c8550809b 0x50c1ce84531182 0xf840fa84810256))) (q (q (w 0x2af447988c710ca 0x3eb414540618006 0x11c4280802d0712 0xc515823d07c2) (w 0x9ac1d28970805b 0xf540a182930052 0x1aac030823d005a 0xb6001804d0066)) (q (w 0x50c1f082d90a01 0x28ac01684530f52 0x2e42016c003009a 0x294418082610a8e) (w 0x37c42bb89bf15f2 0xcc01686ab1456 0x359a016c003047a 0xce55c846d1b26))))) (q (q (q (q (w 0x23cc4228ff31692 0x23dc4328aeb136e 0x1e3448088c7110e 0x1e8c72b89b51c62) (w 0xffc55c404d96e6 0x24641578cd11692 0x134218900a80c3 0xc3418059136e)) (q (w 0x204c2ed88b680db 0xecc80587f10a8a 0x14a2049c0030286 0xb3421882b30d3e) (w 0x252204ac0030bae 0x15f46a1856b00c2 0x34ec24782f9012a 0x1f34718878d0e7a))) (q (q (w 0x1b745bf40958ff2 0x25e00188cb10d2 0x13bc63a8bf72031 0x72c04b8ecd0902) (w 0x2dcc3d185af17d6 0x11b436e82d28147 0x21dc46c817316fe 0xc72b89b5123e)) (q (w 0x25c5058052814f 0x175c0538beb0146 0x25e5b987a30ad6 0x252444c893100c1) (w 0x5140d6809711a6 0x1cf404a812b06f6 0xa410c8e310f1a 0x16403680030126)))) (q (q (q (w 0x8ec10c802d0d06 0x24c22940618006 0x1c2c114406180c2 0x1fcc3098d6704aa) (w 0x1f40c185af1572 0x23cc7cb804d108a 0x240447b886511f6 0x26d471887bd0f1a)) (q (w 0x114c5b989fd1cae 0x21fc45e404d802e 0xcec1a189d91ace 0x2522036ce310306) (w 0xccc4b883a110de 0x1b406988d9024a 0x2ae43b984810966 0xa41ee8f051d9a))) (q (q (w 0x31ac2298059009a 0x1e3439e868300c2 0xc0168e310f7a 0x25247ec895680c3) (w 0x36545558cc880db 0x1f6c46a894f12a2 0x5fc05240959c62 0x21e44538032812f)) (q (w 0x175c3be858111b6 0x15ac3a08fd91a32 0x395c4da8e310f1a 0x60c5b987b50f46) (w 0x252c45f89188067 0x25c0c740a38066 0x11418982cc812f 0x252c19d856b17d6))))))) (q (q (q (q (q (q (w 0x236c43c89211206 0x11600b8b730f46 0x23ec49882511b55 0x3f645c1828511a6) (w 0x1fa439e8183008a 0x34ec24782f91c62 0x1f3405180290286 0xc04a806d0ff2)) (q (w 0x1e445058756808b 0x1b402280a38b42 0x1e8c10c823b012a 0xa022c00316e6) (w 0x334446d4097812e 0x2f7a053c2850856 0x21e4019825100fa 0xe841d284bb11b6))) (q (q (w 0xa4026850504b2 0x29f40a182b305c6 0x29c1c4838306fe 0x395c4da8e310e7a) (w 0x1fe43e68b7313fa 0xc00b8095008a 0x2545b987a30146 0x13645f80288067)) (q (w 0x336448f89570286 0xc0228033090a 0x2142019c02d00c2 0x1167ec8919117e) (w 0x2dfc1748d370fa1 0x14a4291812b091e 0x14bc25985d70862 0x3b3455c807d0ad6)))) (q (q (q (w 0x236c45389211296 0x395c4da8e310f1a 0x1fe43e68b7313fa 0x34ea022c04500c3) (w 0x319c1c3832517a2 0x3f6443c40a38006 0xa054c871014f 0xb4400140ad859e)) (q (w 0x2ee1d580028163 0xa05fc2370005 0x8f400140c18482 0x33e4158002818f) (w 0xa06dc1470005 0x50c00140df828a 0x3961bd800281c3 0xa073c13f0005))) (q (q (w 0xdfc00140ed8276 0x4261c18002820b 0xa089c3850005 0xecc00141178702) (w 0x4961c380028233 0xb1a09ac0170459 0xb5c001413b802e 0x5061178002827f)) (q (w 0xa0a1c23b0005 0xec4001414585aa 0x5761d78002828f 0x27ca0b0c017140d) (w 0x2a040014165802e 0x5a6457800282cf 0xa0bdcbaf0005 0xc5c001417f923a))))) (q (q (q (q (w 0x62618f80028303 0xa0c7c2c90005 0x3314001419192a6 0x65e5b68002832b) (w 0xa0ccc9630005 0x5c5fd419b864a 0x6ae1b68002834f 0xa0d7c2ff0005)) (q (w 0x31ac00141c39aea 0x72654e8002838b 0xa0e6c8d70005 0x36e400141cf91ca) (w 0x7564df800283a3 0xa0ebc9ed0005 0x5c72d41d993ee 0x7d6502800283e7))) (q (q (w 0xa0fcc9250005 0xe9c00141fb9be6 0x83e527800283fb 0xa109c3b70005) (w 0x294400142159c4a 0x88652c8002843f 0xa111c3d50005 0x100c00142279582)) (q (w 0x8ae75180028453 0xa116c0170db1 0x5c09c422f9db6 0x8c677f80028273) (w 0xa119c2a10005 0xed4001423795e2 0x8f635180028477 0xa11fc42d0005)))) (q (q (q (w 0x2c5c00142419616 0x91e21780028487 0xa129ce9d0005 0x2be400142558f1e) (w 0x98e22f800284b3 0xa135ca7d0005 0x11d4001426d88e2 0x9de4d5800284df)) (q (w 0xa141c47f0005 0x3a5c001428d8906 0xa5e5ab8002851f 0xa150c49d0005) (w 0x34400142a5958e 0xaa6257800281a3 0xa15ac7f10005 0x115c00142b99a5e))) (q (q (w 0xaf62bc80028577 0xa15fc01715a9 0x154001409d813a 0x5f60be800280ab) (w 0xa161cb610005 0xc8400142c796ce 0x29605280028593 0xa165cb870005)) (q (w 0x2ed40014245848a 0xb3e18e8002859b 0xa168cb8b0005 0x35f400142d59be2) (w 0xb76283800285af 0xa0a6c14d0005 0x142c001425b84b6 0xba6242800285c3)))))) (q (q (q (q (q (w 0xa177cc670005 0x2c7400140d381a6 0xbd64ee800285e7 0x33aa17dc50f0005) (w 0x3fb400142ff802e 0xc1e56e80028603 0xa184c4010005 0x1c34001430b9e4a)) (q (w 0xc4e2a38002861f 0xa18bca970005 0x402c001431d9212 0xc861f08002863f) (w 0x324a192c01718a9 0x2f640014327802e 0xd6e64e80028687 0xa1b2c3d70005))) (q (q (w 0x348c00143679a3e 0x18e031800286d7 0xa11ac2350005 0xbf4001436d93ea) (w 0x45600b81148007 0x5c210dc0170435 0xfac4ad4017802e 0x29ac429810f04aa)) (q (w 0x14bc35589511fee 0x12447668ab90902 0x246c4a2893504a2 0x23f446a889d10e6) (w 0x27f4718878d0e7a 0xb44e1878116e6 0xca087c0330cce 0x14bc12a41718d56)))) (q (q (q (w 0x2f942ea8ab90862 0x1e3402280610bd6 0x1165b987b51c62 0xb408781710152) (w 0x18610c80330cce 0x3f64218831f1bb9 0x301422987571cd6 0x186016821900c2)) (q (w 0x2a64638e7b1011 0x406479888d0201 0x93430b89711f2d 0x38c43de85ef0496) (w 0x2e46a18626821f 0x69a0b8c0ef016e 0x246a087c04b021e 0x69e4a88853117e))) (q (q (w 0x199c0d3810f0089 0x5cc00c80e10d56 0x2dfc0b88e57136a 0x1fe43e680a30256) (w 0x1aac05180e10f86 0x116016803300c2 0x3774070856b04b5 0x11460284530eae)) (q (w 0x1fa43da80330d56 0xce0168e3116e6 0x1162d580e50c35 0x14c316813102bd) (w 0x43e15684e680c3 0xcc0a1804500c1 0x246a098c02d0aea 0x2462125c94502ea))))) (q (q (q (q (w 0x96c2ea859308da 0x74192824b0bd6 0x34ec24780791a06 0x1dec543841d0256) (w 0x1fa43de878d01f2 0x27f472b89b51c62 0x36aa125cb730f6a 0x24e45508ab909ea)) (q (w 0x233c46588db11aa 0x36aa12dc8c710fe 0x21945508ab90b62 0x21c443c88732042) (w 0x92c42d886d10d2 0x38c43de878d04b6 0x50c02280530432 0x66449b81f70cce))) (q (q (w 0x4c42ba81410d56 0x26ca098c033005a 0x128c16d89470c62 0x247c7eb8db28497) (w 0x1e343ed80391232 0x2754355863b1c62 0x18201cc57505b6 0xcc01680390d56)) (q (w 0x186039847c8073 0x92c33288f914c9 0x92e4a389d50946 0x23fc3f384231c19) (w 0x14341f2815d02b2 0x240868303120a 0x186c4978dd9161e 0x3a086c4a30212)))) (q (q (q (w 0x26ec277800f9d9a 0x43407080db019e 0x16ac4a3824b0842 0xcc016857505b6) (w 0x5aa086c0390262 0xba4084838919a2 0x1f0a0acce310e7a 0x4ac070824b8ef6)) (q (w 0x395c31689b502b2 0x18418d415980a6 0x1cb44da80f9150e 0x23f480f88f280c3) (w 0xa4c64a83c902ca 0x2a8443241658712 0x216c436887910e6 0x235455088c684b7))) (q (q (w 0x18443f88cf11b6 0xe24159816504b6 0x1863338109024a 0x236c46388551081) (w 0x92c0b2c87f119e 0x18409580e10497 0x26d4718873d00a6 0xe408681591cae)) (q (w 0xe6019802d0262 0x36ea030c14b012d 0x2941f88d3b01f2 0x1ea43ab879101c2) (w 0x54c2d0814308a6 0x2d8a04bc039005a 0x3e4159816d0676 0x1ea407080a5024a)))))))) (q (q (q (q (q (q (q (w 0x168404b8cd908a6 0x85a04bc03902a6 0x21ec0d685c303be 0x1ed42ea843102fe) (w 0xab401e85eb16e6 0x3cac3d480e112fe 0x24dc3558ddd08a6 0x301410c81410286)) (q (w 0x226c09340a58332 0x14bc0678111046e 0x335c1ae803d0696 0x63c1c4815d0fce) (w 0x7146ee8109024a 0x114c79587a901c2 0x301404b8199014a 0xcc01c81790022))) (q (q (w 0x159a019c02d0aea 0x189c1aa856b12de 0x123c19682b3039a 0x2ccc69d83930216) (w 0x7a400581430282 0xe63fc87cd0002 0x40c5bf833f2045 0x3941c9832f01c6)) (q (w 0x1a0c02c80390256 0x253a01ec00103d2 0xe4c24780592052 0x50c5998d3b0072) (w 0x1fe43e680010016 0x71c7b4806c8073 0xe4c014800f034e 0xf401c80e501c2)))) (q (q (q (w 0x410c8e310fd2 0xda419f89968073 0x4fc022803d8902 0x15d4000803901a2) (w 0xe6019802d0286 0xd2c19f8ce9132d 0x116000839308b2 0x71a036c14706cd)) (q (w 0xa400781a7172e 0x384022806d19aa 0x41409283930712 0x3e0008e310fd2) (w 0x189c1988b8115d5 0xe240a7848f065a 0xba40848b331a76 0x155a022c7f90f9a))) (q (q (w 0x26d403982d902e6 0xa4204bc2911cae 0x4ac04b83311ba2 0x7a400782b3008a) (w 0x2600080090016 0x4fc2d5803d0001 0x15d401c800901a2 0x272004c02d0066)) (q (w 0x2002007c35703ba 0x116c4ca848b0852 0x14b442f8b1100a6 0x22440ce8281050e) (w 0x85444b82c51bfe 0x37c49b835303f6 0x50c18782fb0616 0xcc004800f0282))))) (q (q (q (q (w 0x22244838ebc8073 0x33a4588403d8eb6 0xe4c1b4806d0a26 0x3c01e831303d2) (w 0x49415480df0712 0xe40078277020a 0x203a01ec0330012 0x8a40148819117e)) (q (w 0xf2419882a704c6 0xe24130809b1702 0xacc13b810906b6 0x1cf400781cd00aa) (w 0xcc404b40459c62 0x36c185826303d2 0xe401680450256 0xcc004803d00aa))) (q (q (w 0x7a4163813c807b 0xaa41dd81b904c2 0x64457481d514d2 0xe413b803d027e) (w 0xb42ba8009001e 0xad435640098066 0x282c3c8403988a6 0x301466c8039027e)) (q (w 0x1d5c2d08b730f46 0xb601680330012 0x9dc0b3805d05f5 0x114c016800f06b2) (w 0x2601980091e56 0xb672b89b50495 0x245200ac98d0029 0xabc43240338ee6)))) (q (q (q (w 0x3e4054403990c2 0x5d47f2403d94fe 0x1560738c6c808b 0xa1c49b83530139) (w 0x7f202ec00f0282 0xbea009c013028e 0x118a036c0c70cb6 0x6bc7758291040a)) (q (w 0x29c439409785de 0xa1446d409b90e2 0xeea052c8d911aa 0x1dec36440a781fa) (w 0x43c49b40e582e6 0xac2086c14105f6 0x732098c28302ba 0x2dfa09ec2ad0556))) (q (q (w 0x270c37481730032 0x18603080288033 0x6a20a7cd3d11f9 0x5ac543897100e6) (w 0x5664e186e902be 0x2417d84351665 0x9bc0b6c5710286 0x14c0ac862c82eb)) (q (w 0x24dc0f0806d02b3 0x50c0a0800903f6 0x5fe1c481750016 0x228c03e82890c95) (w 0x7fc19982a3127a 0x2e044b88cd11fae 0x1a2c0bf8cd5014a 0x270c3b786e90712)))))) (q (q (q (q (q (w 0x2cc1378e570e8e 0x2e0a052c11702ea 0xdb46ee82851fb6 0x3cac2298cd901b2) (w 0x2940bc826f180a 0x29671887e902ea 0x9bc0a1861b02b1 0x24dc0f081170712)) (q (w 0x50405286ad03f6 0xa4c21b40a58012 0x5662548d3a81b3 0x294229836d0d59) (w 0x57405d8a30814b 0x296052812482eb 0x208c0b6c0c702d9 0x5fe0528143018e))) (q (q (w 0x33c1d4862f1a75 0x50c063800902fe 0xab4613417f814a 0xc840048013068a) (w 0x1ab40bf82c305de 0x64615683448027 0x4e009817f0145 0x5fc08481470d59)) (q (w 0x22c02f8d9a828f 0x13b4344862b005e 0xc240a387e7068a 0x25c05280b1031e) (w 0x4e004817f0026 0xa4c14885fd1a2d 0x5d411880bb01f2 0xe24147815d0506)))) (q (q (q (w 0x21dc3a888d88117 0x270c374844c814b 0x36401c414780a6 0x14c05281470df2) (w 0x2406f82fb086a 0x31c00985710256 0x36607084528073 0x35da01cc0130072)) (q (w 0x26ec5ea84470416 0x57c19d82be828f 0x18b40528e5702d6 0xa417d814700a6) (w 0x4c09580e101be 0x4a01cc0390012 0xe601c80a581b2 0x6ec5c8811904d5))) (q (q (w 0x220a3c0ed01ce 0x4c06d80df036e 0xb2434482b082bf 0xbc16e80130446) (w 0x2401c81ed0522 0x984053417582be 0x29c07e826a814f 0x88c0af82dd02ea)) (q (w 0xe4009800901c2 0xea45338030814f 0x37c06d89c30dd2 0x15c401c80130012) (w 0x39c0db4031814e 0xc2053c00901da 0x260c33a4031814a 0x67c094844f067e))))) (q (q (q (q (w 0x1a9c67485450186 0x2fdc082862b0d5a 0x16b4622826104ca 0x1a242d486d306c2) (w 0xb64017802501fa 0xea41a6829101a6 0x4c0af800b03da 0xc600480310072)) (q (w 0x16a41b08c45024d 0x940c980fd0d12 0xa4416c802b005e 0x3b4053834d03da) (w 0x4c018817900c2 0x3c9a009c0390012 0x7ac20d86d71ece 0x60434e86ac804b))) (q (q (w 0x1e7c6e88c9700be 0x42413086d30426 0xb84145813d01fa 0x942b881ab018e) (w 0xae004801303d6 0x33a42d485ad1749 0xcb401783310f52 0x4f401582a11a16)) (q (w 0x6ac14582e10526 0x7ac0668571018e 0xae0048013004a 0x6b41ed837d0fe9) (w 0x147c16582c7059a 0x5a414b81c9126e 0x4fc224814103ae 0x3962018c14303d6)))) (q (q (q (w 0x6b4163901901b2 0xcc40a180310832 0xac09f81d705c2 0x4c0f580cd004a) (w 0x369c49c40138012 0x962aa8a87119e 0xae0b780f902c9 0x184a018c5811b4d)) (q (w 0x1af4018810108d6 0x13645bf801d0092 0x1ba4012802b00f2 0x38c43de89c30f02) (w 0x16fc1f284452042 0x1ef400980090b5a 0x2084340401d9c62 0x1fe43e682f9003a))) (q (q (w 0x1b424784a100a6 0x7ec05981431a76 0xe2410a80290392 0xbec0568117060a) (w 0x4c2b88433126e 0x7606381410012 0x235446d812f1195 0xae005816c804b)) (q (w 0x10cc49b821508a5 0x50400480c70ae2 0xac17d801d0026 0xae0168052803b) (w 0x38406f82fb086a 0x4ac06385710d56 0xc60098009003a 0xec06e867d023d))))))) (q (q (q (q (q (q (w 0x3cac3d4805512fe 0x74018817908a6 0x5042b88433126e 0x760098009018e) (w 0x1ba44328365118d 0x1a0419889c31702 0x11e42a5859f0986 0xb540c887e70116)) (q (w 0x266c0298d3b0122 0xe242938b0f1172 0x42404b80cb17a2 0xbbc16181250336) (w 0x7400480130d56 0x9ac0dc83ba8063 0x1aac07080df01b6 0x37c06d81ba8073))) (q (q (w 0x4c01880398072 0x9841354031803a 0xbc19a82b101fa 0x7b4148828b05b2) (w 0xdac0c887e680ab 0x28c13784530f52 0x4c00e80550062 0x51c229406d8012)) (q (w 0x4c00e80550062 0xe403640318012 0x24009801d00aa 0x7401882ee80db) (w 0x74051403180da 0x7402a80390062 0x4e200ec0090026 0x1dec0248079095a)))) (q (q (q (w 0xf4374879901f2 0xc61c489c30152 0x74184815905f5 0x96a01cc0090286) (w 0x18bc08b83890062 0x94a018c0530cce 0x34ec31780310296 0xf9c01c810f080a)) (q (w 0x50c49b8433066a 0xc2400986ab0282 0x2bf2018c009003a 0xd8c31586811096) (w 0x4c421983350b82 0x33c046805f0212 0xe60048097024a 0x2acc26587fd1001))) (q (q (w 0x407409385871516 0x1044ac85ad0cf6 0xf64012840716d2 0x14a4558848f0a5e) (w 0x14c1598d9b032e 0xa2c0e5884b0222 0x67c1dd8c95037a 0x33c046805f0072)) (q (w 0x63c18480130d56 0x25c0848389024a 0x9600e80090062 0xa2c19a82610da5) (w 0x940f6802f198e 0x4c0188109012e 0x37c17d40258012 0x14c070802c8063))))) (q (q (q (q (w 0x24dc19a8031080a 0x2400986ab0282 0x8fa016c0250256 0x784148403182ba) (w 0x41406787e700b6 0xc8a020c0090776 0x98468581fd01b6 0x58402082230556)) (q (w 0xb401280130d56 0x2a143734041803a 0x154072858680ab 0x16b433c8bf700a6) (w 0xbc16c82e719d2 0x7b41a682910526 0x4ac01680410016 0xc2400986ab004a))) (q (q (w 0x10ca012c009003a 0x86449b85d30ad2 0xb600480390062 0x7b416c810d0521) (w 0xb2005c0090016 0x2dcc3da800b01aa 0x1ea46028ddd0bd6 0x4c355802500c2)) (q (w 0x2e004801d0612 0x50c0fa84a90361 0x4c005819905de 0x1ed40a74025803a) (w 0xe241848b7312e2 0xf4029402d848e 0x37ec173867917ee 0x62421b8073005e)))) (q (q (q (w 0xe24012802d0526 0x1aac17782470432 0x6642b48009037e 0x9600e80130016) (w 0x128c015402d81c2 0x7d4012812b005a 0x7400986ab0016 0x3cac05d88cc804b)) (q (w 0x2c432b802500c2 0x2e009801d0016 0x9bc13681cf1929 0x15c416b8396803b) (w 0x1aac007828b003a 0xd4c28f805d04b2 0x2400981eb013a 0x3c13b401d8016))) (q (q (w 0x2741a9851f00ba 0x2400581eb0026 0xbc16b8e44801f 0x25d46e5814d0eb6) (w 0x4ac02d800f031a 0xd6419880cd003a 0x174145829300e6 0x4c04e83530a3e)) (q (w 0x26004800b03d6 0x252c4a88d851e41 0x26a4004400b91b6 0x231a007c00918fa) (w 0x340479a8865143e 0x26e4520401380a6 0x7614f827904f6 0x2dcc0078a0f02a6)))))) (q (q (q (q (q (w 0x9610c80091352 0x231c015c21b02e5 0x31f42048d0111f6 0x16242e4800f034a) (w 0x29fa007c9c30dd2 0xb6680802b8056 0x22017cc7f0c31 0x348447e400f801e)) (q (w 0xc647d8901118e 0xc475283890211 0x240078b730f46 0x18742d1400f804a) (w 0x74c2d7831b1916 0x219447d890101f2 0x1fe43608e310fb6 0x1f042b640398012))) (q (q (w 0xe40c5887110ee 0x1fe439e8a0f0d82 0x16840048e3116e6 0x464229403982a6) (w 0x3c3d98bd10226 0x3cd4536403d804a 0x1e8c47d890103a6 0x21c7eb404196e6)) (q (w 0x15614f8a270ada 0x2d8c1c482b30225 0x1544a4833b078a 0x283c718873d01f2) (w 0x16843fc86c116e6 0x1562e4829f02a6 0x247a02dcd251b19 0xe3a011ca770046)))) (q (q (q (w 0x8c4a489190676 0x25400585eb204e 0x10c30a805b00aa 0x16840a98041053e) (w 0x283c3d1800f0022 0x38c45b987bd0fb6 0x2e0048025007a 0x422007c01d0011)) (q (w 0xe2400780238432 0x3e5b98a0f1d4a 0x934012ccbb03e5 0x8e01189b8807b) (w 0xbfa020c6ab0015 0xb202ac24f1976 0x1ba42e488fb110e 0x283c00e402d9386))) (q (q (w 0x3c016405b96e6 0x231c62c8034801f 0x17e43f88cf00bb 0x1c0c09a400f801e) (w 0xe7c35b804b00c3 0x94413c827d0746 0x21940e9829f1d4a 0x21b4438886110f2)) (q (w 0x1cf4507800f10b6 0x3e2e48e3116e6 0x1af415b877901d5 0x5c407a80f914b6) (w 0x3f642d9822503e2 0x23f46018aeb03a6 0x23ec44388f71206 0x252a036cb730f46))))) (q (q (q (q (w 0x8c045c94500ce 0x3a9402b80430712 0x38c43de806d053e 0x1f2c02f8b73141e) (w 0x11a44344023969e 0x223c16990271642 0x21cc43c886503a6 0x1ef4011887110c2)) (q (w 0x3c5a78e31159a 0xccc18a400f8cce 0x1040074023856e 0x472005c00b0012) (w 0x3cac00884530232 0x356c7af400f82f2 0x283c3898e0505ee 0x492020c1d316e6))) (q (q (w 0xadc020808d8432 0x383c18d82b30582 0x23ec44388f703a6 0x62c07c87f90d82) (w 0x10600481530b42 0x154620855d0d25 0x9f41df83370096 0x15b414f802304f2)) (q (w 0x21c443c886503a6 0x1724020885b10da 0x1cf45a78a3502a6 0x2dcc5078e310f7a) (w 0x10600487f90d82 0x16cc18d83f703b5 0x300c0e98fd905a6 0x23ec47b890311fa)))) (q (q (q (w 0x168400480f90316 0x1b045b987a302a6 0x344416940918ff2 0x244438887303a6) (w 0x1684004800f0082 0xbb2005c00b02a6 0x3d452d82b70c82 0x16dc12e81f102e2)) (q (w 0x23dc47e8c0303a6 0x219447d8901118e 0x1fe43e68b730f46 0x338c2bf8a5a812b) (w 0xac0b880f50532 0x270c3748a7f144e 0x1fe436080230f9a 0x34dc18c402b834a))) (q (q (w 0x223401182af18c2 0x1b046808fd7122a 0x25e03d80870ff2 0x28e4398a7710d1) (w 0xbbc10c805b0059 0x1ada016c0090016 0xf413c406180c2 0xa7c75289c1066e)) (q (w 0x21c443281d3007b 0xb8c016885b10da 0x283c718873d0016 0xb62e4800916e6) (w 0x21fc467805d10c1 0xb6004802d00bb 0x252052c4110291 0x7c204ac6ab18fa))))))))) (q (q (q (q (q (q (q (q (w 0x1b42d986fb0292 0x8940d287f90f9a 0x1e8c79084110afe 0x29e0e982d316e6) (w 0x934053807b00c1 0xcdc13c802b0c2a 0xa7c75289c10086 0x38c43de873d00da)) (q (w 0x1fe43e68b73141e 0xae171809503a6 0xcec04586ab1291 0x23ec14f8ea51382) (w 0x1ef439e802b1132 0x2e4313402b9c62 0x9c452d82c10636 0x219414f8279144e))) (q (q (w 0x223c0e98f210b66 0xac436887110e6 0x2dcc3d18a0f05c6 0x1743fc87cd0d82) (w 0xae0058009005a 0xb65b98a0f04f5 0xba030c0ef1b85 0x1f1c35588d90b5e)) (q (w 0xaa017c8cf02c6 0x106015800f0082 0xaa036c7570055 0x168405180410122) (w 0x54c004804100da 0x18435d406d8056 0x16cc0da83f710ee 0x8945f580430afe)))) (q (q (q (w 0x9e4790801f05a6 0x1aac0e980390062 0x1e8c360806d0eae 0x1045b987f9141e) (w 0xb8c01585a102a6 0x2462005c0090016 0x614430401f8f26 0x4ac00f80088057)) (q (w 0xc61a784dc803f 0x16c128839f00a9 0x252c47d8ea50192 0x1cf42e488991262) (w 0x9446a740399c62 0x22340118e1b053e 0xe40e98d01122a 0x640b980ef00f6))) (q (q (w 0x2c095879316fe 0x38c439e89c30dd2 0x1fe43608b73141e 0xe8c01240198012) (w 0x8c70d829f04a2 0x21c443c886503a6 0x172400c885b10da 0x2dcc5078e310e7a)) (q (w 0x17400487f90d82 0x93409a40198012 0x1c246808ec11c36 0x1ec6fe888d1ab6) (w 0x1cf450780ef02e6 0x38c45b98b7f0dd2 0x4ac00487931386 0xf2012c5c90016))))) (q (q (q (q (w 0x1cf450786c10046 0x17247188b730ff2 0x11201cc86d10b6 0x1063b789f90f7a) (w 0x21c40e9803910c9 0x234a012c009004a 0x3164004829f005e 0x640128861118e)) (q (w 0x29416940198012 0x74c48d888d1e42 0x2dcc3d1801f004b 0x5cc03d8b7f0f26) (w 0x4ac00c89c30dd2 0x159200fc0090016 0x27e451386111a96 0x74c16984111386))) (q (q (w 0x21b404d821d036a 0x1f3443c888f1162 0x3c842d9885b0ff2 0x645b987a310e6) (w 0x10f4004801f10e2 0x223c5b987b510d2 0x6443982d310f2 0x2400f887103a6)) (q (w 0x6940c38886803f 0x1ec0128918805f 0x4ac5bf879302e6 0x1fe456d8e57136a) (w 0x80c06b40258012 0x9c413982af1cb2 0x1fe456d8f210f9a 0x74c011825d043a)))) (q (q (q (w 0x1c5c4c58e570e5a 0x223c43281d31cae 0x21c442d886d10e6 0x2c00f8683004a) (w 0x4ac01580190012 0x353a00cc0090016 0x3a941288ae10666 0x24544798cf91382)) (q (w 0x21c0408b7f01de 0x1c5c0178e310e7a 0x6cc0da401f9cae 0x1aac61740238f5a) (w 0x96004808711e6 0x247c04b8275055d 0x3aa015c08711e6 0x296c31082b70b9e))) (q (q (w 0x270c3b788f70536 0x1dd407c87f90f9a 0x187c0778225000e 0x3d40048e570e2e) (w 0x9f467c829f14fe 0x2472b871704fe 0x1e340bb88f2800f 0x4ac4e1876f1c62)) (q (w 0x270472b89b502e6 0x38c439e80070622 0x23f2003c00914fe 0x187c0038935006a) (w 0x1e0048e570e2e 0x1a01ccae104f9 0x1aac2c44007804a 0x1e00380258012)))))) (q (q (q (q (q (w 0x233c43f8035118d 0x316400388610012 0x178a003c009000e 0x20a021c4410182) (w 0xa7c01c4045960a 0x395c53f87170073 0x16e01280558012 0x38c0958045104d)) (q (w 0x2453f87931c8e 0x1c02d88f3004a 0x3e5c66f40078032 0x14c54386e10f1a) (w 0x9402d8901000e 0x1aac00480250056 0x9602f8008800f 0x10fa003c00710c2))) (q (q (w 0x22242948cb30182 0x20c51f843b0456 0x209c0958515139e 0x23cc07180e90f26) (w 0x14a02dc00914fe 0x15402d805d813e 0x10ec43d804c80ab 0x23cc413808307b2)) (q (w 0x3a40b9812b1206 0x395c53f89b501c6 0x13600c800700ba 0x16e617829f18dd) (w 0x640048055009a 0x308c311404d800e 0xb413e830d0432 0x15c75285e90d0e)))) (q (q (q (w 0x395c38b80c9053e 0x21e443287f90f9a 0x1634004804d10b6 0x2de2026c019000e) (w 0xf46ad830d017a 0xcdc1998687036a 0x3a943a387170bee 0x395c00f80c900ae)) (q (w 0x23cc44689150b1a 0x24842e48019010e 0x1c0268009010e 0xa7c1d18ba2803f) (w 0x163433388651c36 0x24434887910b6 0x395c3a385890f7a 0x6400380091c62))) (q (q (w 0xf9c023401f803e 0x24413851509d6 0x1ba454380530072 0x29fc07180e91386) (w 0xe60048e570e2e 0xe448a803511e5 0x2472b87170c3e 0x3d040648d008073)) (q (w 0xe4043888d1242 0x2400380190b1a 0x1f41164039803e 0x270c3b786e9117e) (w 0x395c38b861f007b 0x5cc53f80f501de 0x240c00489c30dd2 0x16c479800900b6))))) (q (q (q (q (w 0x1c01c802b0012 0x324432402b8012 0x2400c858d1a9a 0x1c43c801f10b6) (w 0x95442040198056 0x2ae429c84310a5e 0x7e3cb87710c42 0xf43b780211e89)) (q (w 0x2a540b980b51386 0x21fc63f801f136a 0x316446d80091196 0x1c00c88610012) (w 0x16ec6d58676800f 0x3a9459e848900ce 0x27e414f90271382 0x1ef472b87471386))) (q (q (w 0x5ea00cc5eb1c62 0xdc40db8ab90a5e 0x3854252848116fa 0x4b4205875c803f) (w 0x11401780290a3a 0x10c40958717063e 0x30ac70c87970042 0x13847c18fe51f62)) (q (w 0x385424c801f09de 0x1aac2c680090902 0x1a6c021401f80a6 0xcac1e0402182f6) (w 0xc2c0f7810b16fa 0x30b4414402b828a 0xe647983310692 0x8f201ec0930389)))) (q (q (q (w 0x21c00f4045845e 0x3694414401f8012 0x247c02b83310692 0x1aac004801f11e6) (w 0x1aac029802b00a6 0xe4022401f8042 0x3a941c4801b123e 0x5ac2c6800900ae)) (q (w 0x1c3558021003e 0x330c07188ac8037 0x7e2408ced1d9a 0x10c08482691965) (w 0xae0bd80db0182 0xe60f782d70781 0xe45c880df0a35 0x21c0e040398012))) (q (q (w 0x2740f7823c808b 0x2124198838901c2 0x23cc7d980571d4a 0x395c3a380451242) (w 0xe402980070012 0x1c00d86ad0056 0xd5c0f2809c8037 0x395c65c8cec808b)) (q (w 0xac01c4047810e 0x21da015c0070d56 0x246c1802b0b8a 0x3da015c01b10ca) (w 0xe642d858d0cce 0x3e2c61681670eb5 0x13dc39f80210662 0x360c01c88770d5a))))))) (q (q (q (q (q (q (w 0x21ac432829f10d2 0x24003801b0056 0x8600f88f28037 0x654670850d2019) (w 0xc1c189825f017e 0xae03b8b91057a 0xaa01ccaf31739 0x6c22585770d56)) (q (w 0x247a015c0070012 0x1854026c91900d6 0x1c5c3de8047005e 0x38c402b8ea5053e) (w 0x172400480211cae 0x1a0c00d802b000e 0xc740f1827680ab 0x11c0008deb0e72))) (q (q (w 0x15c752829f0662 0x15400480210896 0x86003801b0056 0x23cc68081c111e9) (w 0x1ad40788b7e8057 0x4d408487070256 0x2047028219049a 0x244c01a81cb00f6)) (q (w 0xe240238615013a 0x15c752829f0662 0xac71887bd0b92 0x2472b8717005e) (w 0x13202ac021000e 0x3a9414f86150df6 0xbc71887bd00ae 0x1a0c72b802b0e2e)))) (q (q (q (w 0x6c01085c90012 0x2cbc2d1404d80aa 0x1bec48c891f1226 0x1f6c3de829f0c2a) (w 0xac38b802f1c62 0x2402a804d1cae 0xa72010c01b0042 0xa7c00d88710dd6)) (q (w 0x846c1800910ca 0x16cc20b8daa809b 0x3a947668c750d8a 0x216c6c1804d10f2) (w 0x6c438886910da 0x240108865053e 0x23cc00f802a8037 0x8614f8046803f))) (q (q (w 0x3472001c1bd0005 0x7340fc81e5020e 0x59c0ab8003051a 0xcc41c48829185a) (w 0x247c02b8ea50692 0x1652001c5710042 0x16bc081803b006e 0x1cc672856b17d6)) (q (w 0xd448c891f1d56 0xcc000802f0df6 0x1fe438b87bd15b6 0xc02c8e571c62) (w 0x24003801f0d56 0x2222000c6830036 0xa9412a827700ca 0xdc455c852f1182))))) (q (q (q (q (w 0x17ac05084ef16fa 0x240c44388fd1f2e 0x8426780870b1a 0x840154003808a) (w 0x1ef403340038006 0xce71880571d4a 0x24844798cf91236 0x1c2c68003111a)) (q (w 0x199c000801b0012 0x3ae432187548007 0x12242cb8dab15e6 0x22842b58f3915b6) (w 0x38c43fc80571d4a 0x245444689211236 0x7c14f80211232 0x6c00480070006))) (q (q (w 0xd1c6d540038002 0x15c75281831d72 0x248448f8b2f1236 0x7c0108915111a) (w 0x6c00480070006 0x171407b40018002 0xa7c434885b1b06 0x1634004800110ca)) (q (w 0x1aac80f88788007 0x7e0048865053e 0x21ac23581071d9d 0x3e2c4af877d0dd6) (w 0x15c56d801f10ee 0x21c42b58e570ff2 0x2194439829f0006 0x2400d800110d2)))) (q (q (q (w 0xe45c04001800e 0x270c4fc8a6b0682 0xd0457983c68007 0x1e3400282950532) (w 0x160459e40058e7a 0x36400740078afe 0x2dec059822c801f 0x330c218805107e6)) (q (w 0x114c0a584810c42 0x4ac44385a10022 0x1ba44798d01197a 0x200dc9c30ede) (w 0x99c294400f801e 0x1884661843109a6 0x6c22980e11f2e 0x270c3b78d0111e6))) (q (q (w 0x62c00480010b42 0xd6404e401b8002 0x2fc0ae8112803f 0x32442058a388043) (w 0xd607080b31a8e 0x16a401081f71461 0x257416f83e710ce 0xec21884551446)) (q (w 0x1cc01a875b16f6 0x440bc8667009e 0x21b442d80010b42 0x16b407080090036) (w 0x349427b8b18806b 0x17d4021803510ee 0x1ef43428ae50bd2 0x21cc3b789f90e2e)))))) (q (q (q (q (q (w 0x270c72b8e3118ea 0x16840078879203e 0x479584530f52 0x2400d8865053e) (w 0xd600d8d8310d2 0x8cc43988a110f1 0x59c11d875b0686 0x1141ac8c690462)) (q (w 0x219414f8f2b08a6 0x3c35640378012 0x360c0008035006e 0x4640ca400f8036) (w 0xb4c439831d0212 0xd6400f81670396 0x2c00d88710aee 0x360c68880e107c6))) (q (q (w 0x3cac22988650b42 0x3c004801b0002 0x6dc33e86d08003 0x42b982cf06be) (w 0x3e281873e8017 0x5cc071812b02f9 0x40688009152a 0x40688009010e)) (q (w 0x2a0c10687fe8037 0x68c10c824d05d6 0x29ec4e389f10dce 0x16340008087152a) (w 0x2201ac009053e 0x231c43280e919da 0xde795882711e6 0x232a01ccc6f0011)))) (q (q (q (w 0xa7c01c88290472 0xe601b8f2b0012 0x3cac00486ab001d 0xdc430833910d2) (w 0x8e201dc039103a 0x216c43c8e31000a 0x3cac004803b10da 0x207401b886110d2)) (q (w 0x3e3400740378072 0x4068813f0d56 0x270c374801b10ca 0x3e01b8f2b0012) (w 0x3c4358d8319ed 0x1ba400d881d13f2 0x3e01b8f2b1386 0x21e400283bd0005))) (q (q (w 0x2074432883f001e 0x1ba400d885b10da 0x34400489c31c62 0xe79580370002) (w 0x24da002c0db04b1 0x2fc0d683e51d6e 0x66411088750876 0x15cc0318075032a)) (q (w 0x5c72b400f8002 0x33b400b8918806f 0x5e00480011cae 0xde00080370011) (w 0x16ac63c81d1019d 0xe600085730946 0x14bc3ad872702ad 0x2304393403b81c6))))) (q (q (q (q (w 0x21c6fe404391e6 0x3852022ced314de 0x34044798013091e 0x259402040138012) (w 0x150c18040418f4a 0x28fc0e883ce808f 0x400189730946 0x26ec01d8b9e809b)) (q (w 0x128c0e88009144a 0x381c53d403b8002 0xa7c0228fd70676 0x14c00480f90026) (w 0x21dc27b897a808b 0x13e4328d2510e2 0x27047d980351241 0x1b8439e80090086))) (q (q (w 0x17c01480f90ef6 0x1efc007812b01c2 0x1aac33380090002 0x5a014c04d00a6) (w 0x2402f805301f2 0x68200bc029009a 0x1c2c5798ebf05fe 0x1e6c3ce807f1a96)) (q (w 0x15bc6c385b10b66 0x10439b829f19fa 0x21a46c1887903a6 0x21b4432886110e2) (w 0x14c014801710b6 0x1724000804d0d56 0x2ac0cf40178012 0x1b5c108848d024e)))) (q (q (q (w 0x331c0f38b451776 0x6dc038800d0cfa 0x88415c8629041e 0xe4104808f059e) (w 0xc00080090ae6 0x1f82014c6ad007a 0x55401d86350a82 0xd600180010946)) (q (w 0x316414f8c7f0189 0x231c46c88cb11a6 0xe4022804e8073 0x1ab4014803500a6) (w 0x2e4200bc009002e 0xc35589110206 0x3201ac001027e 0x5417a89e306a2))) (q (q (w 0xd435682f30016 0x87c16880030002 0x1f12005c001002e 0x3584057822703ce) (w 0x5e400180e10a8a 0x114c35587a90022 0x345c00085730016 0x42b982b9041e)) (q (w 0x3e5c79a8a28801b 0xc7c24784310f22 0x13dc00885450386 0x114c3558cd90b42) (w 0x269418c40158016 0x3400a40178cea 0x222006c00b0316 0x1c5c13e89b90096)))))))) (q (q (q (q (q (w 0x1f8c07d80f307e2 0x16bc77d80171332 0x349414f84f703a6 0x216c43287bf10e2) (w 0x243558cd9001a 0x54c3d480990002 0x3a006c00b0b42 0x2c006845301c2)) (q (w 0x2b6c018400f8052 0x1dc43b5872d143a 0x1e446808f351f12 0x1d5c2d080110012) (w 0x54c00785a101f2 0x3e005818b0016 0x8640e187830039 0x4a408b812502b6))) (q (q (w 0x2409b83e5007e 0xc023889b01c2 0x4600087bf1a22 0x123c4fe8a3b0a59) (w 0x5618d8a1b0e52 0xacc0108f0b0021 0x21c40e98003002a 0x1efc68880e10012)) (q (w 0x1c5c0f940118002 0x92439b87090f4e 0x3cc26d81510d76 0x1fc042801101c6) (w 0x17246c1829f1b0e 0x219442d85a102f2 0x54c3df887103a6 0x114c023889b0012)))) (q (q (q (w 0x1e4400180010016 0x46007800b0f52 0x240e9808d04fd 0x15a431b40158566) (w 0x350439b863b091e 0x25e450e8adb0ce6 0x19ca00bc0010012 0x259409d87db0c92)) (q (w 0x54435d87370e3e 0x5200ec0010012 0x5c388801d00fe 0xc6415980b701f6) (w 0x1e4468882f113be 0x377422985c901c2 0x74c432885b001a 0x54c00087bf10e2))) (q (q (w 0x336427b8d250012 0x3c00585a10022 0x3fc08181ac801b 0x11bc103400f8006) (w 0x2fc00781690652 0x409f83170182 0x2c229800d0006 0x23cc07c833c8017)) (q (w 0x40218f971a02 0x3762006c6ab0012 0x4607080010246 0x34008802b0011) (w 0x194c4ea8012801b 0x4e00585750002 0x104c24384b505c9 0x2d447fb8eb919ae))))) (w 0x400989031182 0x211400588fd0cce 0x27 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,100616723587186),(3,202316918038575),(4,46),(5,235),(6,9187518915409342627871),(7,100616790794378),(8,136904701567133),(9,75264118593025470902829087),(12,2535566150456164015208925552197664),(13,157242443956255),(15,136901479940249),(17,8195004640015727065780428596379682),(18,100059182268447),(19,569502896074430196217824010273),(22,26391433527310),(23,20267261987),(25,2535598338408416397502116585029664),(27,463901000336662550),(41,1753174),(60,47834259308566),(104,12281856078),(112,1286299),(138,170160127048744970263906767622540091449371),(140,16980091037),(144,2535583483127871185966371248029728),(153,20771641873126626986041092748138053666),(156,4206235996806088712202),(159,12282388594),(169,12214255649),(180,100616455241842),(225,14765670557),(235,101167352037490),(236,76171477274725678100848754),(280,103915124400158),(282,103366442541170),(288,103366375071858),(289,846777345796784242),(290,8633923003842873409583),(299,693617018469081111),(349,1121523313090568306),(395,100616723734642),(399,16980197533),(402,8782565635006296249892509514383366),(403,282276625491972282262648782879),(506,435807185773817442327222927495),(509,12027736546106405347334),(527,118209714733110),(540,8633846428353745231919),(553,1277985),(593,14430134386),(595,1053939631060500527),(698,15705358563),(708,1116992766300389406),(720,704545),(771,8634044598283698094194),(784,183623744045070),(834,1585335794150318160),(924,1134992873239355453),(935,3318087),(968,639009),(969,355810211233259546),(980,1179681),(1019,68727262249052),(1020,420),(1021,37782879880555839426519072),(1039,2398346971401226076192),(1061,118211057238130),(1103,9298276030116244635762),(1151,118761685827698),(1160,1121496924475826326),(1208,35738154827808),(1258,134155586953330),(1265,100616656593031),(1278,3481935),(1287,3481903),(1294,3449175),(1343,17594266599438),(1349,12617969311018801094687),(1352,6494024117452704669832),(1357,66527433523256),(1382,3416427),(1424,1630371791766306890),(1447,416),(1465,424),(1471,17594266632214),(1538,15704342561),(1598,1116992767508471840),(1617,990895282450432033),(1633,360331405596942367),(1644,16643981345),(1654,355810211233259542),(1661,202317388120111),(1664,4295352335),(1682,136351656124446),(1702,128651249950750),(1729,663582),(1772,120960708722802),(1774,16912449569),(1779,693602726965411862),(1803,945799355611480095),(1816,413),(1835,432),(1915,66526292607008),(1916,824242854582894622),(1933,2434154103344120398951144307089448),(1949,138548934844494),(1952,138554169466958),(1985,3246982767184114343958),(1995,663616),(2002,287),(2059,23879015370789649801011222),(2063,68726658031664),(2067,13577366647032892629039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2561603 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4c0708257006d 0x36000800d11f6 0x2482009ce170011 0x246c39c8f3b0ff6) (w 0x2400084a30026 0x1ce44b840158d56 0x29fc040832504ea 0x14c07c8ced1cae)) (q (w 0x1aac0048001002a 0x1d3c0118970802b 0xbc19283fb04ea 0x283c0408079000e) (w 0xccc02481390f7a 0x29fc27a84f1066e 0x2dfc7188b731cae 0x46768de7064e))) (q (q (w 0x3840a5858d0cce 0x407082570012 0x1e00a801100a6 0x405c7a087f71241) (w 0xf9c31d852f0862 0x23fc4ea8dd91096 0x15d400480030a2a 0x644a540118002)) (q (w 0xdc4988899128a 0x38412b801100a6 0x400486ab002a 0x1e005800d000e) (w 0x1aac14f803311b5 0x2446a887f0cce 0x1e4a006c8c70b1a 0x1aac46d88cb022a)))) (q (q (q (w 0x107c029800d11a6 0x1c43f88cf118e 0x1e00580010012 0x216c355812110f1) (w 0x2194000800910da 0x2c003887310c2 0x128c00988f2800f 0x3e0c479400d8002)) (q (w 0x3402980f909ee 0x22006c9010012 0x94003800d18fa 0x342c48008801b) (w 0x3e9400d4007800e 0x181c0b4400d800e 0x409f8003020e 0x2410c881e8023))) (q (q (w 0x8d400283890396 0x24441ac801f1df2 0x2194000813f0006 0x21ac6c18ef6800b) (w 0x3400288770022 0x3c6a002c00b000e 0x188466186850402 0x34047cb8cfb203e)) (q (w 0x1ef43c685a10f22 0x199c60285eb1c62 0x1aac5b989fd1bba 0x62c0058009000a) (w 0x360c8134007800a 0x377471887bd10ca 0x2c60280070d56 0x110a003c009000a))))) (q (q (q (q (w 0xc7c651806900de 0x1ea400581190a8a 0x36002845301c2 0x444f85691641) (w 0x70c296853f0862 0x301427b8a8b091e 0x2d3c566800719b2 0x54c00587f9143a)) (q (w 0x377422980e10b42 0x4ca008c005001a 0x353414f90270b76 0x2a6c432886d10b6) (w 0x38c43de85a109ee 0x34940068ddd180a 0x240038cd90022 0x3a003c0050016))) (q (q (w 0x5a40eb811b1522 0x9fc01681cb0526 0x86400180010012 0x762007cb73141e) (w 0xc00082bb06aa 0x90c25383f48023 0xc0048241048a 0x75a009c001062e)) (q (w 0x278c1aa8011004e 0xc5c21c80d10006 0x114c0058009000e 0x3400287a90002) (w 0x21c11880128007 0xc5c001800f00e6 0x114c3d4800701a2 0x4004800502f2)))) (w 0x16 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3895,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),Z1781,Z2789⟩,⟨⟨Z317,Z3984,Z317,Z317⟩,Z1156,(R u56 (R u48 Z2019 48) 56),(R Z3121 u123 123)⟩,⟨⟨Z542,(R Z4077 u96 96),Z542,Z542⟩,(R u82 Z1329 82),(R u48 Z2236 48),Z3506⟩,⟨Z782,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z382,Z4012,Z382,Z382⟩,(R u56 Z1192 56),(R u109 Z2097 109),Z3220⟩,⟨⟨Z613,(R Z4113 u103 103),Z613,Z613⟩,Z1375,(R u109 Z2320 109),Z3564⟩,⟨Z830,Z1514,Z2630,Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,(R u109 Z1898 109),Z2969⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,(R u98 Z2152 98),Z3333⟩,⟨⟨(R u109 Z653 109),Z4151,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1406,(R u109 Z2363 109),Z3616⟩,⟨(R u82 Z909 82),Z1620,Z2682,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3964 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),(R u98 Z1944 98),Z3015⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,Z2200,Z3460⟩,⟨Z720,(R Z1442 u96 96),(R (R u48 Z2456 48) u64 64),Z3661⟩,⟨Z950,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3901,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z999 82),(R (R Z1795 u97 97) u103 103),(R Z2805 u120 120)⟩,⟨⟨Z322,(R Z3988 u96 96),Z322,Z322⟩,(R Z1176 u95 95),(R u56 (R u48 Z2028 48) 56),Z3196⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1337,(R u48 Z2242 48),Z3524⟩,⟨(R u48 Z786 48),Z1500,(R u98 (R u82 Z2586 82) 98),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3928 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,(R u98 Z1838 98),Z2946⟩,⟨⟨Z401,Z4016,Z401,Z401⟩,Z1203,(R u109 Z2109 109),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z617,Z4119,Z617,Z617⟩,(R (R Z1390 u95 95) u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3577⟩,⟨(R u18 (R u1 Z840 1) 18),Z1525,(R (R Z2645 u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3949 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u34 Z1910 34),Z2978⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,(R u98 Z2161 98),Z3341⟩,⟨⟨(R Z665 u79 79),Z4156,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1413,Z2375,Z3620⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1630 u31 31) u64 64),Z2700,Z3833⟩⟩,⟨⟨⟨Z275,(R (R Z3969 u79 79) u103 103),Z275,Z275⟩,(R u82 Z1120 82),Z1959,Z3085⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3465⟩,⟨Z725,Z1453,Z2488,Z3680⟩,⟨Z960,Z1751,Z2753,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3907,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u34 Z1802 34),(R u56 Z2878 56)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3995,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),Z2067,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z564 u79 79),Z4099,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1349,Z2257,Z3539⟩,⟨(R u48 Z793 48),Z1504,Z2598,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z1852,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2125 34),Z3318⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1394,(R u48 Z2341 48),Z3585⟩,⟨(R u82 (R u65 Z866 65) 82),Z1535,(R u56 Z2653 56),Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z2991⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,Z2172,Z3395⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,Z1423,(R u63 (R u48 Z2392 48) 63),Z3637⟩,⟨Z934,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3975 u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1130,(R Z1982 u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z525,(R Z4065 u96 96),Z525,Z525⟩,(R u18 Z1306 18),(R u48 Z2224 48),Z3489⟩,⟨(R Z747 u31 31),(R (R Z1470 u31 31) u61 61),Z2513,Z3688⟩,⟨Z964,Z1763,Z2761,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3917,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R u34 Z1814 34),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z353,Z4005,Z353,Z353⟩,Z1187,(R u109 Z2091 109),(R u128 Z3216 128)⟩,⟨⟨Z596,(R Z4108 u103 103),Z596,Z596⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3546⟩,⟨Z798,Z1509,(R (R Z2619 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z3940 u79 79),(R Z162 u2 2),(R Z162 u2 2)⟩,Z1059,(R Z1877 u45 45),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4027,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1241,(R u34 Z2134 34),Z3324⟩,⟨⟨(R Z643 u45 45),Z4147,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1400,(R u48 Z2345 48),Z3602⟩,⟨(R u82 Z902 82),(R Z1548 u96 96),(R u56 Z2664 56),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3960,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),(R u98 Z1937 98),Z2997⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1277,(R Z2193 u59 59),Z3445⟩,⟨Z713,Z1430,(R u48 Z2446 48),Z3644⟩,⟨Z940,(R u98 Z1735 98),Z2732,Z3854⟩⟩,⟨⟨⟨Z310,(R Z3980 u79 79),Z310,Z310⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2013 48),(R u128 Z3114 128)⟩,⟨⟨Z531,(R Z4072 u96 96),Z531,Z531⟩,(R u82 Z1322 82),(R u48 Z2230 48),Z3496⟩,⟨Z777,Z1481,(R Z2539 u97 97),Z3706⟩,⟨(R u18 Z971 18),Z1768,Z2773,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z985 18),Z1782,(R Z2800 u120 120)⟩,⟨⟨Z318,Z3985,Z318,Z318⟩,Z1158,(R u48 Z2020 48),Z3177⟩,⟨⟨Z546,(R Z4078 u96 96),Z546,Z546⟩,(R u82 Z1331 82),Z2239,Z3517⟩,⟨Z783,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z387,Z4013,Z387,Z387⟩,(R u56 Z1197 56),(R u109 Z2102 109),Z3222⟩,⟨⟨Z614,Z4116,Z614,Z614⟩,Z1381,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3572⟩,⟨(R u18 (R u1 Z833 1) 18),Z1515,Z2636,Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,(R (R Z1901 u97 97) u103 103),Z2971⟩,⟨⟨(R u65 Z437 65),Z4033,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,(R u98 Z2154 98),Z3335⟩,⟨⟨(R u109 Z654 109),Z4152,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1407,(R u109 Z2364 109),Z3617⟩,⟨(R u82 Z910 82),Z1623,Z2693,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3965 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z3016⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1288,Z2211,Z3462⟩,⟨Z721,(R Z1446 u96 96),(R (R u48 Z2458 48) u64 64),Z3663⟩,⟨Z951,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),Z1799,(R u56 Z2871 56)⟩,⟨⟨Z323,Z3991,Z323,Z323⟩,(R (R Z1177 u95 95) u119 119),(R u56 (R u48 Z2031 48) 56),Z3197⟩,⟨⟨Z558,Z4091,Z558,Z558⟩,Z1341,Z2247,Z3525⟩,⟨(R u48 Z787 48),Z1501,(R u98 (R u82 Z2587 82) 98),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3929,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,(R u98 Z1839 98),Z2947⟩,⟨⟨Z402,Z4017,Z402,Z402⟩,Z1211,(R Z2114 u97 97),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,(R Z1391 u123 123),(R (R u109 Z2327 109) u125 125),Z3578⟩,⟨(R u82 (R u65 Z859 65) 82),Z1532,(R (R Z2646 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2981⟩,⟨⟨(R u65 Z446 65),(R Z4038 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,(R u98 Z2163 98),Z3351⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,Z1414,(R Z2381 u112 112),Z3632⟩,⟨Z917,(R (R Z1631 u31 31) u64 64),Z2706,Z3835⟩⟩,⟨⟨⟨Z277,(R Z3970 u79 79),Z277,Z277⟩,(R u82 Z1121 82),Z1965,Z3087⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3467⟩,⟨Z726,Z1455,Z2499,Z3683⟩,⟨Z961,Z1752,(R u56 Z2755 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R u34 Z1810 34),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3996,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1182,Z2080,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z565,(R Z4103 u103 103),Z565,Z565⟩,Z1355,Z2258,Z3540⟩,⟨(R u48 Z795 48),Z1506,Z2610,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3937,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z1855,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z406,(R Z4022 u103 103),Z406,Z406⟩,Z1235,(R u34 Z2128 34),Z3319⟩,⟨⟨Z630,Z4142,Z630,Z630⟩,Z1395,(R u48 Z2342 48),Z3589⟩,⟨(R u18 Z890 18),Z1536,(R u56 Z2654 56),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),(R u34 Z1923 34),Z2992⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1271,Z2179,Z3397⟩,⟨⟨Z695,Z4165,Z695,Z695⟩,Z1424,(R u63 Z2399 63),Z3639⟩,⟨Z935,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z300,(R Z3976 u79 79),Z300,Z300⟩,Z1132,(R Z1983 u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z528,(R (R Z4067 u96 96) u103 103),Z528,Z528⟩,Z1311,Z2226,Z3491⟩,⟨(R Z748 u31 31),(R (R Z1471 u31 31) u61 61),Z2525,Z3697⟩,⟨Z966,Z1764,Z2762,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,Z1824,Z2912⟩,⟨⟨Z361,Z4006,Z361,Z361⟩,(R u56 Z1189 56),Z2093,(R u128 Z3217 128)⟩,⟨⟨Z599,(R Z4109 u103 103),Z599,Z599⟩,(R (R Z1367 u31 31) u59 59),(R Z2270 u112 112),Z3553⟩,⟨Z814,Z1510,(R (R Z2620 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,Z1063,(R u109 Z1886 109),Z2965⟩,⟨⟨(R u1 Z423 1),Z4028,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u98 Z2145 98),Z3325⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1401,(R Z2354 u45 45),Z3613⟩,⟨(R u82 Z903 82),(R Z1552 u96 96),(R u56 Z2665 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3961 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R u98 Z1938 98),Z2998⟩,⟨⟨Z489,Z4049,Z489,Z489⟩,Z1280,(R Z2195 u59 59),Z3446⟩,⟨Z716,Z1436,(R u48 Z2448 48),Z3649⟩,⟨Z941,(R u98 Z1736 98),Z2736,Z3858⟩⟩,⟨⟨⟨Z314,Z3981,Z314,Z314⟩,(R (R Z1153 u31 31) u55 55),(R u56 Z2014 56),(R u128 Z3115 128)⟩,⟨⟨Z532,(R Z4073 u96 96),Z532,Z532⟩,(R u82 Z1323 82),Z2231,Z3498⟩,⟨Z778,Z1490,Z2541,Z3716⟩,⟨(R u18 Z972 18),Z1769,Z2778,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3897 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z997 82),Z1792,(R Z2801 u120 120)⟩,⟨⟨Z319,Z3986,Z319,Z319⟩,Z1161,(R u56 Z2021 56),Z3194⟩,⟨⟨Z547,(R Z4079 u103 103),Z547,Z547⟩,(R u82 Z1332 82),(R u48 Z2240 48),Z3519⟩,⟨(R u48 Z784 48),(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3726⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z391,Z4014,Z391,Z391⟩,(R u56 Z1200 56),(R u109 Z2103 109),Z3223⟩,⟨⟨Z615,Z4117,Z615,Z615⟩,(R Z1388 u95 95),(R (R u109 Z2324 109) u111 111),Z3574⟩,⟨(R u18 (R u1 Z836 1) 18),Z1516,(R (R Z2641 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨Z194,(R Z3946 u96 96),Z194,Z194⟩,Z1072,Z1905,Z2972⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1259,(R u98 Z2157 98),Z3337⟩,⟨⟨(R u109 Z663 109),Z4153,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1411,(R u109 Z2365 109),Z3618⟩,⟨(R u82 Z912 82),(R (R Z1628 u31 31) u64 64),(R Z2696 u120 120),Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3966 u79 79) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z3017⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z722,Z1447,(R (R u48 Z2459 48) u64 64),Z3665⟩,⟨Z952,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2751 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3903 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),(R u34 Z1800 34),(R u56 Z2872 56)⟩,⟨⟨Z329,(R Z3993 u103 103),Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4093,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1343,Z2252,Z3536⟩,⟨(R u48 Z790 48),Z1502,Z2594,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,(R u98 Z1841 98),Z2948⟩,⟨⟨Z403,Z4018,Z403,Z403⟩,Z1214,(R u34 Z2119 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z619,Z4122,Z619,Z619⟩,(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3579⟩,⟨(R u82 (R u65 Z862 65) 82),Z1533,Z2647,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3953,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2989⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2166,Z3384⟩,⟨⟨Z679,Z4159,Z679,Z679⟩,Z1418,(R u63 (R u48 Z2388 48) 63),Z3633⟩,⟨Z922,(R u34 (R u1 Z1663 1) 34),Z2710,Z3837⟩⟩,⟨⟨⟨Z287,(R Z3973 u79 79),Z287,Z287⟩,Z1126,Z1971,Z3091⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3473⟩,⟨Z729,Z1464,Z2511,Z3684⟩,⟨Z962,Z1754,(R u56 Z2756 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3915,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),(R u34 Z1811 34),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4002,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1184,(R Z2086 u45 45),(R u128 Z3214 128)⟩,⟨⟨Z593,(R Z4106 u103 103),Z593,Z593⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3542⟩,⟨(R u48 Z796 48),Z1507,(R (R Z2615 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1868,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,(R u34 Z2131 34),Z3321⟩,⟨⟨Z632,Z4143,Z632,Z632⟩,Z1398,(R u48 Z2343 48),Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),Z1545,Z2655,Z3806⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3958,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2994⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,Z1273,Z2185,Z3399⟩,⟨⟨Z703,Z4166,Z703,Z703⟩,Z1428,(R u63 Z2401 63),Z3641⟩,⟨Z937,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨Z308,(R Z3978 u79 79),Z308,Z308⟩,Z1135,(R Z1984 u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z529,(R Z4068 u96 96),Z529,Z529⟩,(R u82 Z1316 82),(R u48 Z2228 48),Z3493⟩,⟨(R Z749 u31 31),(R (R Z1473 u31 31) u61 61),(R Z2537 u97 97),Z3703⟩,⟨Z967,Z1765,(R u56 Z2767 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3919 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,(R u98 Z1826 98),Z2921⟩,⟨⟨Z377,Z4007,Z377,Z377⟩,Z1190,Z2094,(R u128 Z3218 128)⟩,⟨⟨Z607,(R Z4111 u103 103),Z607,Z607⟩,Z1369,(R Z2275 u112 112),Z3559⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1512,Z2623,Z3774⟩⟩,⟨⟨⟨Z184,Z3942,Z184,Z184⟩,Z1064,(R u109 Z1887 109),Z2966⟩,⟨⟨(R u1 Z424 1),Z4029,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,(R u98 Z2148 98),Z3327⟩,⟨⟨(R u109 Z651 109),Z4149,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1403,(R u109 Z2361 109),Z3614⟩,⟨(R u82 Z906 82),Z1617,Z2671,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3962 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),(R u98 Z1942 98),Z3001⟩,⟨⟨Z497,(R Z4050 u96 96),Z497,Z497⟩,Z1282,(R Z2196 u59 59),Z3449⟩,⟨Z718,Z1440,(R u48 Z2450 48),Z3651⟩,⟨Z948,(R u98 Z1737 98),Z2745,Z3860⟩⟩,⟨⟨⟨Z315,Z3982,Z315,Z315⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2016 48),(R u128 Z3116 128)⟩,⟨⟨Z536,(R Z4074 u96 96),Z536,Z536⟩,(R u82 Z1325 82),Z2233,Z3500⟩,⟨Z780,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨(R u18 Z974 18),Z1770,Z2787,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3900,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z998 82),(R (R Z1794 u97 97) u103 103),(R Z2802 u120 120)⟩,⟨⟨Z320,(R Z3987 u96 96),Z320,Z320⟩,Z1167,(R u56 (R u48 Z2025 48) 56),Z3195⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,(R u82 Z1334 82),(R u48 Z2241 48),Z3521⟩,⟨Z785,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3925 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z400,Z4015,Z400,Z400⟩,(R u56 Z1202 56),Z2106,(R Z3228 u125 125)⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,(R (R Z1389 u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),Z1519,(R (R Z2642 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3947,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1074,(R u34 Z1906 34),Z2977⟩,⟨⟨(R u65 Z441 65),(R Z4035 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1260,(R u98 Z2160 98),Z3339⟩,⟨⟨(R u109 Z664 109),Z4155,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1412,Z2374,Z3619⟩,⟨(R u82 Z914 82),(R (R Z1629 u31 31) u64 64),(R Z2699 u120 120),Z3832⟩⟩,⟨⟨⟨Z244,(R Z3967 u79 79),Z244,Z244⟩,(R u82 Z1119 82),Z1955,Z3071⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z723,Z1452,(R (R u48 Z2460 48) u64 64),Z3670⟩,⟨Z953,Z1746,(R (R Z2752 u119 119) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3906 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u34 Z1801 34),(R u56 Z2875 56)⟩,⟨⟨Z332,(R Z3994 u103 103),Z332,Z332⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4097,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1344,Z2253,Z3538⟩,⟨(R u48 Z792 48),Z1503,Z2597,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,Z1850,Z2958⟩,⟨⟨Z404,(R Z4019 u96 96),Z404,Z404⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2122 34),Z3317⟩,⟨⟨Z620,Z4123,Z620,Z620⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3582⟩,⟨(R u82 (R u65 Z864 65) 82),Z1534,(R u56 Z2652 56),Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z2990⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2170,Z3385⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,Z1420,(R u63 (R u48 Z2390 48) 63),Z3635⟩,⟨Z926,(R u34 (R u1 Z1666 1) 34),Z2719,Z3840⟩⟩,⟨⟨⟨Z288,(R Z3974 u79 79),Z288,Z288⟩,Z1129,(R Z1979 u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,(R u18 Z1303 18),Z2223,Z3488⟩,⟨Z735,(R (R Z1469 u31 31) u61 61),Z2512,Z3686⟩,⟨Z963,Z1756,(R u56 Z2757 56),Z3878⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z1021,(R u34 Z1813 34),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4003,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u56 Z1186 56),(R Z2089 u45 45),(R u128 Z3215 128)⟩,⟨⟨Z595,(R Z4107 u103 103),Z595,Z595⟩,(R (R Z1364 u31 31) u59 59),Z2265,Z3543⟩,⟨(R u48 Z797 48),Z1508,(R (R Z2616 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z139,Z3939,Z139,Z139⟩,Z1058,(R Z1874 u45 45),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,(R u34 Z2132 34),Z3323⟩,⟨⟨(R Z640 u45 45),Z4144,(R Z640 u45 45),(R Z640 u45 45)⟩,Z1399,(R u48 Z2344 48),Z3596⟩,⟨(R u82 Z901 82),Z1546,Z2656,Z3809⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3959,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2995⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,Z1274,(R Z2191 u59 59),Z3427⟩,⟨⟨Z704,Z4167,Z704,Z704⟩,Z1429,(R u63 Z2402 63),Z3642⟩,⟨Z938,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z309,(R Z3979 u79 79),Z309,Z309⟩,Z1141,Z2011,(R u128 Z3110 128)⟩,⟨⟨Z530,(R Z4071 u96 96),Z530,Z530⟩,(R u82 Z1319 82),(R u48 Z2229 48),Z3495⟩,⟨(R Z750 u31 31),Z1478,(R Z2538 u97 97),Z3704⟩,⟨Z970,Z1766,(R u56 Z2768 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u98 Z1827 98),Z2932⟩,⟨⟨Z378,Z4011,Z378,Z378⟩,(R u56 Z1191 56),(R u109 Z2096 109),(R u128 Z3219 128)⟩,⟨⟨Z612,(R Z4112 u103 103),Z612,Z612⟩,Z1370,(R u109 Z2307 109),Z3560⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1513,Z2624,Z3784⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,Z1065,Z1888,Z2968⟩,⟨⟨(R u1 Z426 1),Z4031,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,(R u98 Z2151 98),Z3328⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,Z1404,(R u109 Z2362 109),Z3615⟩,⟨(R u82 Z907 82),Z1618,Z2681,Z3828⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3963 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R u98 Z1943 98),Z3007⟩,⟨⟨Z498,(R Z4053 u103 103),Z498,Z498⟩,Z1285,Z2198,Z3456⟩,⟨Z719,(R Z1441 u96 96),(R u48 Z2453 48),Z3654⟩,⟨Z949,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z316,Z3983,Z316,Z316⟩,(R (R Z1155 u31 31) u55 55),(R u56 Z2017 56),Z3117⟩,⟨⟨Z541,(R Z4076 u96 96),Z541,Z541⟩,(R u82 Z1328 82),(R u48 Z2235 48),Z3505⟩,⟨(R u48 Z781 48),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨(R u18 Z981 18),Z1780,Z2788,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
