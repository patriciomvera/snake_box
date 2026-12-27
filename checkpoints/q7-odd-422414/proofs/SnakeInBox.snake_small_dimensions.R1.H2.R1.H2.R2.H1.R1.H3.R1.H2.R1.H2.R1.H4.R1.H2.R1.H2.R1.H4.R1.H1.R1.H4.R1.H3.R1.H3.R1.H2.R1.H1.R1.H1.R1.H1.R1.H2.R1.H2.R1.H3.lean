import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155659) (lf 3288702993) (lf 12691900403601495457816) (lf 3211601)) (node (lf 113811198828687) (lf 12282290327) (lf 16175145191) (lf 3383707)) (node (lf 1269787) (lf 175925887434784) (lf 1666395090623021106) (lf 10604027934)) (node (lf 1466531) (lf 113813078204559) (lf 3211543) (lf 133053390143546))) (node (node (lf 4765048839) (lf 63225610018867) (lf 778327) (lf 3318163)) (node (lf 5570256915) (lf 136901614280857) (lf 129758144512202) (lf 119856431841296)) (node (lf 120407194820755) (lf 14430101703) (lf 136905641320629) (lf 14362632278)) (node (lf 127005338427527) (lf 16174948559) (lf 3227941) (lf 126457662455886))) (node (node (lf 2885902347) (lf 8929061901273753084066) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 17044108140563) (lf 846779546229620890) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 10551960966121102983182) (lf 127557309087880) (lf 16712106168) (lf 12483674170)) (node (lf 1400875) (lf 120410953375891) (lf 3408183) (lf 131956025983066))) (node (node (lf 17043571204107) (lf 16443220149) (lf 1612345298024710182) (lf 3539315)) (node (lf 118209782161559) (lf 139100906021037) (lf 1657386792259289136) (lf 10469810204)) (node (lf 270367) (lf 119860593516682) (lf 3227907) (lf 119858981978166)) (node (lf 3288702989) (lf 12617996333166656798742) (lf 3547567) (lf 136355146301546)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 1558297154224275482) (lf 3342675)) (node (lf 97316511015053) (lf 3825655849) (lf 16712081641) (lf 3506559)) (node (lf 50031738724379) (lf 614467) (lf 134156727763122) (lf 133051511095326)) (node (lf 1417385) (lf 114363102445710) (lf 3277083) (lf 14362001475))) (node (node (lf 13355835527) (lf 63225610002451) (lf 6376087631) (lf 3490145)) (node (lf 10403111059) (lf 1531963) (lf 1941613) (lf 131951059927056)) (node (lf 1286173) (lf 14430036103) (lf 138554908754100) (lf 15436374118)) (node (lf 3288670247) (lf 1728595) (lf 3162407) (lf 136353267253326))) (node (node (lf 13624254603) (lf 7852171315) (lf 128658297348258) (lf 3309933)) (node (lf 30238650327059) (lf 4094124061) (lf 139104396091565) (lf 136349643374616)) (node (lf 10805829775) (lf 58829979623499) (lf 208915598835820) (lf 14631157850)) (node (lf 10994736873683535806474) (lf 133055538421906) (lf 3359035) (lf 15435874405))) (node (node (lf 43432789794823) (lf 31339772796967) (lf 127558852821158) (lf 3342709)) (node (lf 118209782145159) (lf 1532087) (lf 132506990739632) (lf 133051376877596)) (node (lf 2214797329) (lf 7315497035) (lf 3326211) (lf 131953610063926)) (node (lf 12684992683) (lf 118211594469526) (lf 3260741) (lf 138554572243056)))) (node (node (node (lf 89070240874630) (lf 97318524493969) (lf 14698504347) (lf 3473751)) (node (lf 7674638256168252850312) (lf 66524279136281) (lf 1925227) (lf 86871082516496)) (node (lf 50029859659787) (lf 1630279) (lf 66528306159701) (lf 1425571)) (node (lf 1368103) (lf 62127843434573) (lf 3359007) (lf 15704342595))) (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 6375989279) (lf 3309923)) (node (lf 14161240211) (lf 32439015923739) (lf 68726792478797) (lf 86871619387416)) (node (lf 10537312397) (lf 127007486173319) (lf 66528305946681) (lf 16107462768)) (node (lf 7046832169) (lf 63228026216531) (lf 3244331) (lf 128657222615126))) (node (node (lf 11476885643) (lf 4094074901) (lf 860261) (lf 3408241)) (node (lf 47830836371463) (lf 68723570860061) (lf 1974385) (lf 10940022812)) (node (lf 1318945) (lf 58829979607051) (lf 16980549869) (lf 16107552880)) (node (lf 6862972516324592599178) (lf 5973385237) (lf 3277117) (lf 16643981413))) (node (node (lf 96216999387271) (lf 1396146674501828646) (lf 66528037642343) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 1499295) (lf 1085497268139327664) (lf 10940039198)) (node (lf 88521357598865) (lf 44535523139655) (lf 3514795) (lf 12482797626)) (node (lf 15906218125) (lf 118211594469526) (lf 3211591) (lf 15906218125)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 2064602) (lf 3359067)) (node (lf 1812127763) (lf 8120639513) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 85232590957988797898440714) (lf 56630687883271) (lf 112434528969722038816768052) (lf 12483584058)) (node (lf 10847144904496058220550) (lf 7583965261) (lf 3490079) (lf 16912449603))) (node (node (lf 1006739467) (lf 133603213631667) (lf 193520355377184) (lf 3178857)) (node (lf 99516071190675) (lf 1414163272302936090) (lf 68727060930605) (lf 100065759117336)) (node (lf 1302559) (lf 1908935) (lf 1693419988130136120) (lf 16644333688)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3277107) (lf 138552827412566))) (node (node (lf 9887797121271134789642) (lf 16443154611) (lf 57731273482311) (lf 3359091)) (node (lf 87421443301523) (lf 8389107757) (lf 62129454063665) (lf 10469531676)) (node (lf 2214846489) (lf 129207314800843) (lf 3129438) (lf 102266795671606)) (node (lf 4094009387) (lf 48934106488855) (lf 3440961) (lf 136354877866086))) (node (node (lf 113810124955787) (lf 12416639155) (lf 13282160193960349040680) (lf 3391869)) (node (lf 828750302635278484) (lf 4094107681) (lf 64329148424243) (lf 10603749406)) (node (lf 417827) (lf 12322848423588720623686) (lf 3211535) (lf 12483076154)) (node (lf 11879702671) (lf 66526426882073) (lf 3244363) (lf 11879702671))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703085) (lf 1794139) (lf 3260753)) (node (lf 7600842271574514024582) (lf 1515577) (lf 132506789404841) (lf 3408255)) (node (lf 17044376608787) (lf 175925887369248) (lf 134706483716307) (lf 126454441230366)) (node (lf 1859747) (lf 114363102478534) (lf 3490073) (lf 136351925076026))) (node (node (lf 11208302727) (lf 63225878454323) (lf 778319) (lf 3375457)) (node (lf 5570453523) (lf 136901614182553) (lf 129758144512170) (lf 9664503824)) (node (lf 120407194820747) (lf 15503843527) (lf 139104664576181) (lf 14630469667)) (node (lf 6715398561535624495238) (lf 14027448465) (lf 3260709) (lf 128656685744206))) (node (node (lf 5033385995) (lf 1482805) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 30238650343447) (lf 1548349) (lf 139104396091627) (lf 10201374744)) (node (lf 10551960966121102950414) (lf 1663051) (lf 16712007864) (lf 1425475)) (node (lf 58827831877675) (lf 133605092909203) (lf 3424567) (lf 133055537627226))) (node (node (lf 17043571204103) (lf 16443154581) (lf 128108608643271) (lf 3178869)) (node (lf 118208171532435) (lf 139100906021021) (lf 132507057856721) (lf 126454307012636)) (node (lf 2214830105) (lf 128656686538890) (lf 3260675) (lf 12214640694)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3178821) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 11216124826914660876304) (lf 1558297154224209946) (lf 3359063)) (node (lf 6493974569610265067656) (lf 3825655833) (lf 136905372803241) (lf 3539327)) (node (lf 32437673615379) (lf 680003) (lf 133605831098546) (lf 136350046027806)) (node (lf 1482921) (lf 113813011087502) (lf 3293467) (lf 14630469699))) (node (node (lf 11208417415) (lf 63225878437907) (lf 6376087583) (lf 3514795)) (node (lf 12013723795) (lf 33539064487979) (lf 68727060930667) (lf 133050571571216)) (node (lf 10478020867438799962132) (lf 15503777927) (lf 138555110105268) (lf 15704342563)) (node (lf 3825541159) (lf 50033618231379) (lf 3211559) (lf 138552290541646))) (node (node (lf 10403045515) (lf 4094107701) (lf 133056343859362) (lf 3342701)) (node (lf 47830836371475) (lf 8389107771) (lf 131957302050988) (lf 138548666662936)) (node (lf 10671579279) (lf 58829979639883) (lf 1711436585663037500) (lf 1425509)) (node (lf 129204361732267) (lf 5973385299) (lf 3391803) (lf 15704342629))) (node (node (lf 9961593089371192508422) (lf 31339772796951) (lf 127558852591782) (lf 3252619)) (node (lf 6715326495144419672198) (lf 1532079) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 270361) (lf 7315529805) (lf 3350935) (lf 133053121708086)) (node (lf 15906218155) (lf 14430126230) (lf 3293509) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 120410684874907) (lf 3490135)) (node (lf 7674638256168252833928) (lf 3825639449) (lf 59930565173323) (lf 9663963152)) (node (lf 50031738740763) (lf 56630687948871) (lf 66528306159669) (lf 12214255651)) (node (lf 56628540153895) (lf 7583965263) (lf 3408159) (lf 16107044931))) (node (node (lf 10268844169) (lf 133602945179827) (lf 5973352481) (lf 3342691)) (node (lf 14161436819) (lf 11584825526706189451290) (lf 68726792478765) (lf 10200834072)) (node (lf 12684861589) (lf 127008023044231) (lf 66527500640313) (lf 16241279011)) (node (lf 7046897705) (lf 50033618214931) (lf 3309867) (lf 131955757547606))) (node (node (lf 13624369291) (lf 7852236853) (lf 893029) (lf 3457393)) (node (lf 47832447049751) (lf 4094074909) (lf 62129722695761) (lf 11678220316)) (node (lf 18144022470681) (lf 99739700883462732043010058) (lf 16980549821) (lf 16241770610)) (node (lf 8633913990596238000266) (lf 1761367) (lf 3350935) (lf 16912449637))) (node (node (lf 113809185431687) (lf 1396146674501828630) (lf 62129454243881) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 1433759) (lf 1990771) (lf 11678236702)) (node (lf 88521223381137) (lf 44535523139599) (lf 3547567) (lf 113262180548666)) (node (lf 8707709976289488486540) (lf 5973401685) (lf 3342663) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 797232803100295312) (lf 1786012) (lf 3391835)) (node (lf 3422740499) (lf 136901614297269) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 120407194837147) (lf 12027664488512300269574) (lf 112434676543674628493180980) (lf 13825064995)) (node (lf 127005338443943) (lf 5436448785) (lf 3522847) (lf 117661569302606))) (node (node (lf 1812062219) (lf 133602945163411) (lf 1585318751787155488) (lf 3211625)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 62129722466349) (lf 102264782405656)) (node (lf 18144022454287) (lf 1630345) (lf 1693419987324829752) (lf 16912449571)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3309875) (lf 14630559834))) (node (node (lf 86321394720907) (lf 12685090997) (lf 1612345848116297798) (lf 3391859)) (node (lf 118207768879251) (lf 8389107741) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 2214846489) (lf 120410416439435) (lf 3162371) (lf 12214362166)) (node (lf 3020251149) (lf 47834326425623) (lf 3473729) (lf 138553901154406))) (node (node (lf 113811198697611) (lf 101717107957927) (lf 13282196222757368004648) (lf 3416479)) (node (lf 828746454143238280) (lf 4094042145) (lf 1666395641519816786) (lf 113260301500446)) (node (lf 811043) (lf 12322848423588720623630) (lf 3244303) (lf 126456320278586)) (node (lf 11745452175) (lf 8120901717) (lf 3359055) (lf 11745452175))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 50033349713947) (lf 3162451)) (node (lf 1187857) (lf 3825655861) (lf 16712016103) (lf 3441023)) (node (lf 32437673631771) (lf 175925618933792) (lf 134156727894226) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 3522841) (lf 138550948364346))) (node (node (lf 10134610055) (lf 32439284424723) (lf 778271) (lf 3408225)) (node (lf 12013707411) (lf 833265998702641304) (lf 129758144315562) (lf 126453501706256)) (node (lf 120409073868947) (lf 13893165191) (lf 139104933028021) (lf 14631067738)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3309861) (lf 131955220676686))) (node (node (lf 5033517067) (lf 3825639475) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 47830836387863) (lf 4094124085) (lf 132507057873069) (lf 126454038577176)) (node (lf 10551960965571011592206) (lf 50033081294923) (lf 2072701) (lf 13825851470)) (node (lf 58827831861259) (lf 133605361344659) (lf 3506487) (lf 136354072559706))) (node (node (lf 43432789811215) (lf 9002857885867424759956) (lf 128108608413863) (lf 3277173)) (node (lf 118209782145171) (lf 139100905971869) (lf 132507057856689) (lf 128653330300956)) (node (lf 2214830097) (lf 128657491845258) (lf 3285391) (lf 126456051843126)) (node (lf 7315365933) (lf 118211661586583) (lf 3195205) (lf 133057014022256)))) (node (node (node (lf 1335435) (lf 97318524526737) (lf 12765570287405265141786) (lf 3408215)) (node (lf 7674566190327676371080) (lf 8120639543) (lf 16175145129) (lf 83572547584016)) (node (lf 50029859659795) (lf 811075) (lf 2007157) (lf 138549069316126)) (node (lf 1482925) (lf 1712209) (lf 3391773) (lf 827459))) (node (node (lf 13355901063) (lf 92484965266054652776169490) (lf 6376054863) (lf 3539297)) (node (lf 14161207443) (lf 33539064487963) (lf 62129722712141) (lf 136349106503696)) (node (lf 10478020867438799962124) (lf 127008023109831) (lf 2039929) (lf 15704809578)) (node (lf 3825606697) (lf 63227757764691) (lf 3309863) (lf 119861129461846))) (node (node (lf 11476787339) (lf 3825639445) (lf 133056612294818) (lf 3285391)) (node (lf 47832446984211) (lf 33539064504349) (lf 138554371817644) (lf 86871887822876)) (node (lf 10671546511) (lf 50033081278475) (lf 208915598835772) (lf 15436464230)) (node (lf 129204227498123) (lf 7852433491) (lf 3506491) (lf 16107044965))) (node (node (lf 96216999387275) (lf 31339772698647) (lf 127008761233574) (lf 3375481)) (node (lf 7896026205551422750854) (lf 1532063) (lf 132506990543024) (lf 138548935098396)) (node (lf 270353) (lf 5436448781) (lf 3449251) (lf 136351656640566)) (node (lf 11879686285) (lf 118211594469526) (lf 3342661) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 132503030849681) (lf 120410617757850) (lf 3539287)) (node (lf 1204243) (lf 8120639541) (lf 1630362445917470794) (lf 10939924496)) (node (lf 85231410240267290920763402) (lf 47834057990151) (lf 68727597867093) (lf 12215148598)) (node (lf 56628540137479) (lf 5436465169) (lf 3440927) (lf 16241279043))) (node (node (lf 11342651529) (lf 133603213615283) (lf 193520355442768) (lf 3424615)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 59930564993069) (lf 10939990040)) (node (lf 12684861581) (lf 1035945575865442438) (lf 1693419988130267224) (lf 16241680498)) (node (lf 11879653543) (lf 63227757748243) (lf 3211569) (lf 133055269191766))) (node (node (lf 13624500363) (lf 12416622771) (lf 958565) (lf 3482023)) (node (lf 47832446984199) (lf 8389107765) (lf 62129722695729) (lf 100066027552796)) (node (lf 2214846493) (lf 99740291179273090748661770) (lf 16980484285) (lf 16644423800)) (node (lf 1417261) (lf 48934106587207) (lf 3375425) (lf 128658296356966))) (node (node (lf 113810124972175) (lf 1396146674501730326) (lf 66527500754985) (lf 3219847)) (node (lf 84122774184073) (lf 102266796621982) (lf 64329148555347) (lf 100066161770526)) (node (lf 319523) (lf 44535523106831) (lf 3383707) (lf 117660227125306)) (node (lf 11879702699) (lf 8120901719) (lf 3162443) (lf 11879702699)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 2064540) (lf 3440987)) (node (lf 5570224147) (lf 136901614297257) (lf 130307900334283) (lf 9664225296)) (node (lf 120407060603027) (lf 12027736546106338197510) (lf 112434676557187076642734132) (lf 13825761358)) (node (lf 127005875314855) (lf 7583965201) (lf 3178789) (lf 119860592590926))) (node (node (lf 2885804043) (lf 133603213598867) (lf 1859683) (lf 3309929)) (node (lf 98966516703378) (lf 12550824107) (lf 110016382146554406048989228) (lf 113259898847256)) (node (lf 17044242358287) (lf 1908945) (lf 16712106216) (lf 16912769148)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3326259) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 12416622741) (lf 1612345848116297766) (lf 3424627)) (node (lf 118208171548823) (lf 95509714816837451367415836) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 2214846481) (lf 129206509461643) (lf 3187075) (lf 113261912113206)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3506497) (lf 131957099724906))) (node (node (lf 113810124955783) (lf 101717107957911) (lf 13282196226605860028456) (lf 3539325)) (node (lf 828750302635278472) (lf 3825606689) (lf 1666395641519816754) (lf 117658348077086)) (node (lf 1368227) (lf 12322848423588720590862) (lf 3326223) (lf 128655343566906)) (node (lf 792729753094504590) (lf 5973385241) (lf 3457359) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 7583703081) (lf 1558297154224275530) (lf 3277139)) (node (lf 82209907429036952849072140) (lf 66524279136309) (lf 136904835915945) (lf 3473791)) (node (lf 50029859676187) (lf 581699) (lf 134156727894194) (lf 131951999451166)) (node (lf 1482915) (lf 114363102478478) (lf 3244315) (lf 13825065027))) (node (node (lf 11208351879) (lf 63225878470707) (lf 6376087639) (lf 3440993)) (node (lf 14161191059) (lf 1116994424628740264) (lf 129207784521898) (lf 128652524994576)) (node (lf 120409073868939) (lf 15503909063) (lf 136355885498548) (lf 15435874339)) (node (lf 1384489) (lf 16174948497) (lf 3326245) (lf 133054732320846))) (node (node (lf 11476770955) (lf 4094074931) (lf 133606435250403) (lf 3244397)) (node (lf 47832447000599) (lf 4094124077) (lf 139104127639725) (lf 131951596797976)) (node (lf 10805829783) (lf 58829174317131) (lf 68727329366077) (lf 14362722390)) (node (lf 10994520700901422022666) (lf 119861130453138) (lf 3522871) (lf 138553095848026))) (node (node (lf 43432789794827) (lf 1499191) (lf 127558852821190) (lf 3309941)) (node (lf 118208171532423) (lf 139100905906333) (lf 132506990739664) (lf 131951865233436)) (node (lf 270365) (lf 5436448843) (lf 3293443) (lf 128655075131446)) (node (lf 11879686315) (lf 14430126278) (lf 3227973) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 14698569931) (lf 3424599)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 16712016041) (lf 85771570872336)) (node (lf 32437673615371) (lf 1459221260487196738) (lf 68727597867123) (lf 1425443)) (node (lf 98967590600866) (lf 5436465229) (lf 3490077) (lf 15435874371))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 6376054815) (lf 3162467)) (node (lf 12013756563) (lf 33539064422427) (lf 62129722712109) (lf 138548129792016)) (node (lf 12684894365) (lf 118211393151111) (lf 66528306077785) (lf 16107044899)) (node (lf 3288670217) (lf 63228026200147) (lf 3162411) (lf 14362124374))) (node (node (lf 13624270987) (lf 7852204085) (lf 827491) (lf 3375473)) (node (lf 30238650327047) (lf 68723570860085) (lf 138554573168812) (lf 10469269532)) (node (lf 720663361889681550) (lf 58829174300683) (lf 208915598770236) (lf 15704899690)) (node (lf 129204361715851) (lf 7852466261) (lf 3522875) (lf 16241279077))) (node (node (lf 113809185431691) (lf 11437233557518980268054) (lf 1908841) (lf 3424633)) (node (lf 1253401) (lf 1499311) (lf 132506722107568) (lf 10603487262)) (node (lf 88521357631641) (lf 1695823) (lf 3482023) (lf 138550679928886)) (node (lf 15906250925) (lf 14430027926) (lf 3162439) (lf 138555109113976)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 16980336797) (lf 3293529)) (node (lf 1812111379) (lf 8120639529) (lf 1630362445917470762) (lf 11678122000)) (node (lf 85232590831888008332066826) (lf 56630151012359) (lf 68727597867061) (lf 12482723875)) (node (lf 10846928731713944436742) (lf 62127843434513) (lf 3473695) (lf 16643981379))) (node (node (lf 1138699) (lf 133602810945683) (lf 193520355442720) (lf 3457383)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 68727060930637) (lf 11678187544)) (node (lf 6936696433977169445004) (lf 1712327) (lf 1693419988130267192) (lf 16643981347)) (node (lf 12416524455) (lf 63228026183699) (lf 3162419) (lf 136353804124246))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 1892455) (lf 3506545)) (node (lf 84023517546404981246148614) (lf 4094009373) (lf 62129722499121) (lf 102265050841116)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 139104597409980) (lf 16912859260)) (node (lf 3288703019) (lf 48934106587159) (lf 3408193) (lf 131956831289446))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 66528037642281) (lf 3375485)) (node (lf 720660063086346376) (lf 4094107697) (lf 64329148555315) (lf 102265185058846)) (node (lf 352291) (lf 43435743043599) (lf 3178765) (lf 119859250413626)) (node (lf 11879702695) (lf 5973401625) (lf 3195211) (lf 11879702695)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 778331) (lf 3490139)) (node (lf 3422773267) (lf 136901614297241) (lf 130307900137643) (lf 117657408552976)) (node (lf 120407060603019) (lf 12027736550504384708614) (lf 139104933028083) (lf 14362001443)) (node (lf 127005875364007) (lf 12396716465226540220432) (lf 3195173) (lf 13825253454))) (node (node (lf 5033287691) (lf 6863008549520194945170) (lf 63229100089443) (lf 3342697)) (node (lf 1237015) (lf 12550758555) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 10551960966121102983190) (lf 1908873) (lf 136905574121656) (lf 12215238710)) (node (lf 15637815465) (lf 133605361377491) (lf 3359031) (lf 128657491050586))) (node (node (lf 1171471) (lf 16443187381) (lf 1612345848116068390) (lf 3506547)) (node (lf 118207768879239) (lf 139100906021045) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 2214846481) (lf 129207314768011) (lf 3195139) (lf 117659958689846)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3522881) (lf 133056611369066))) (node (node (lf 113811198697607) (lf 12416639143) (lf 136905372803303) (lf 3359103)) (node (lf 828750302635262088) (lf 175925887434800) (lf 1666395641519685682) (lf 119857371365406)) (node (lf 1400995) (lf 12322848423038629232654) (lf 3457297) (lf 131953878499386)) (node (lf 1450033) (lf 8120901657) (lf 3490127) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa3f8c3bf07cd 0x108c1bc44bf88a6 0x11723fac3930fe7 0xe1a3fbc17502f6) (w 0x16423fcc38b066e 0x1fee2ea85918d02 0x1b1a3fec6810ba9 0x4fa3ffc7e707fe)) (q (w 0x107c0b088018226 0x200e3e2870b0f06 0x19ba2efc5730bbd 0x17662ec88058ce2) (w 0x189a403c44708cd 0x14d2337c66f0ce2 0x44c3bd480988e2 0x1644311480b8f7a))) (q (q (w 0x1562407c143101b 0x19fa408c5750cfe 0x156431188138d02 0x172240bc43b102b) (w 0xe7434845c98d02 0x15bc31b48198e0e 0x19b240ec4611037 0x207e2ac88139026)) (q (w 0x166a410c0250711 0x1a242ac48238ae6 0x15642b9868a904b 0xb24373459b8b36) (w 0x20a606f83ee904f 0x584415c1130281 0x107c21286fe905b 0x1e0c1fa8816905f)))) (q (q (q (w 0x14cc27048318eea 0x188c32783050876 0x8f400845338baa 0x19cc2db48338302) (w 0x614117859d0b6f 0x20d61468270845f 0x14aa41bc2cb05fd 0xcdc1f7483984be)) (q (w 0x20f612a823e9077 0x20fe0f481eb0aad 0xad4420c5c90ba9 0x210e0b082cb0602) (w 0x11a2422c4c309cd 0x147c2844847833e 0x212e244853c9093 0x18a2426c5750ced))) (q (q (w 0x21462ee884f8c56 0x19542fe48538872 0x17fe31585fe8bfb 0x10e22b6c56d0b85) (w 0x19ec2eb45c3901a 0x109c37f48558cf2 0x1866340861890af 0x172a42cc5710b99)) (q (w 0x216e2c985cb8cf6 0x4242cc8590c3d 0x1cf400847258e4a 0x1c6638c801090bb) (w 0x169c187856b0bd9 0x2186196838290bf 0x1d1a342c6850ab1 0x218e210879b0102))))) (q (q (q (q (w 0x219637d842f0f35 0x2194218842d0df9 0x16fe34085be90cb 0x1752433c5d90a71) (w 0x87415b48698b7e 0x183e338860e90d7 0x1a04305486d8b2a 0x1652437c66d0c17)) (q (w 0x1c5400848718ada 0x1d7c14687b68e2b 0x1d7c1fa876c90e7 0x21de33d867890eb) (w 0x16e22b8c5710b31 0x15962d182310aca 0xc3a2ccc721031d 0x1cf40c747218bc6))) (q (q (w 0x6142b585a68e7b 0xc3c12685ed0ad7 0x169e28f8540849b 0x1dd243cc3e50715) (w 0x147c283487b8842 0x21fe22384a290fb 0x188c2fdc6810bf5 0x220e33d861a9103)) (q (w 0x14f2442c3210711 0xa0c2a048878a3e 0x215e42b86fc9113 0x215c217842b0f59) (w 0xb2c16486ec90af 0xc0c3fe867e9117 0xb243c047fd8ab2 0x1c44008488d8dd2)))) (q (q (q (w 0x1c7638e8010911f 0x224621084250df9 0x1c24449c43f0e09 0x225e21286f0912b) (w 0x13ba44cc33709dd 0x13a244dc1b50372 0x1a2244ec4ed067a 0x166c0a146898c56)) (q (w 0x15be2b78652913f 0x194e3a383f50ea9 0x22861d084810681 0x22a32ec6710cb9) (w 0x1962023c047009a 0x6ec10d46818d02 0x229642a83009147 0x229e32d867b0b81))) (q (q (w 0x4232cc84d0cb1 0xada426c0e701c6 0x22ae18088a99082 0x1674456c6730ab5) (w 0x1c2a457c1850006 0x19ec32d48b18a1e 0x22c6458870c8cb7 0x156e2ae855b0005)) (q (w 0x1b222aec8770ca1 0x1cfa328c28b051a 0x15cc2e748b3851a 0x112e0c1844a8ae7) (w 0x153415b85c90ced 0x22d61ac838a8b9f 0x22de026804f094d 0x128a45cc28d0609)))))) (q (q (q (q (q (w 0x109437d48bb8986 0xb2445548bd8846 0x89c28048ab844e 0x225e44b8010917f) (w 0x1bca460c0db07d1 0x195432148c3884a 0x231611382b68c87 0x126a320c67b0c81)) (q (w 0x15cc15a48c7887e 0x232e24084e69193 0x1812466c4a909cd 0x233e2f186058ce6) (w 0x1eaa2fac6730be9 0x20444748d18a1e 0xd6420a407d80fa 0x2356255854e91a7))) (q (q (w 0x105246bc3230711 0x19c431a48d9877e 0x12e02583868c6b 0xfc2338c3210705) (w 0x97c29448db865e 0x14f2294c53d0a86 0x11bc2a148dd8a1a 0xa92470c28311bf)) (q (w 0x1ad400848e384aa 0x15d433b854e8d6b 0xc45685e28aeb 0x89445745e3861e) (w 0x98429548ad843e 0x217c0c242618aa6 0x1cfc14586b690bf 0x239e211874491cb)))) (q (q (q (w 0xfaa32bc62b0cad 0xd641c148e9877e 0x23b6247853c91d7 0x4fa2b2c5650309) (w 0x164a477c42f018a 0x216c0a048f18cf6 0x23ce165815d056e 0x204e2ac88130a71)) (q (w 0x205421b48f58a1e 0x23e6441868291ef 0x107c47dc559080e 0xd141a685e291fb) (w 0xcf419b846a869b 0x9cc438814291ff 0x219e43383009203 0x240e24d82b10a01))) (q (q (w 0x13ba482c4ab0929 0x23c430d490788fe 0x44c20588010c37 0xecc1d585e291e3) (w 0x1a1e34385589213 0x102a31bc6370caa 0x1332485c34b020e 0x243627784e703de)) (q (w 0x243e30f862b1049 0x244621b82f90a71 0xe540a0880d0875 0x41409f491380ca) (w 0x245e19683f0922b 0x1532025c0530095 0x14e1fa850f1222 0x187c27d862b0cbd))))) (q (q (q (q (w 0x18a632b86289223 0x9ca32bc3bf0e91 0xe4c26d491990e2 0x15e02d80569237) (w 0x184a48ec15b0d6d 0xf84344c5590d12 0x24862cd8800923f 0x1b4a491c6830ab1)) (q (w 0x19ec341492585c6 0x1a0e2ac86798cf2 0x17b418749278a92 0x24a607c86b68bdb) (w 0x4fa495c6770a95 0x18dc22d459b8b36 0x1ada31bc75108e2 0x21542a7492d81c2))) (q (q (w 0x18de31b874c90ab 0x1d02271c4e30a79 0x1bcc176892f8596 0x184e31586129263) (w 0x15d248fc0d3123d 0x15643a0867f0596 0x153a2bac6f305da 0x1a2a33cc5590cf2)) (q (w 0x156415d867f8ae6 0x202640f88089267 0xbb437949358ea2 0x171e2f085c6926f) (w 0x24e62ac82730d16 0x24ee1f3802d07d5 0xe3449ec8150869 0xcbc012838a927f)))) (q (q (q (w 0xba4497494191b6 0x136c3148434925f 0x251606e86f29287 0x1a5c4a3c0750de5) (w 0x252e0b086f29293 0x4fa4a6c15f0de5 0x1a241ee494f81a6 0x2546238845a8d13)) (q (w 0x150a13cc2790a81 0x254e2438469036e 0x2556243819d08d1 0x255e28380b3078d) (w 0x24f22f3c5e7061d 0x15742a4493d8726 0xcc4236455d89b6 0x256e23f853c92b3))) (q (q (w 0x1bca46ec8dd0a91 0x213406d891d923a 0x1a5a388c7110022 0xd0c252484d82da) (w 0x257e18883ec92bb 0x102a4b0c50d0a99 0x17ac18749638226 0x259621e85048bd7)) (q (w 0x141428582590a55 0x207e40f853a92cf 0x25260b0816d1291 0xffc1f580db0d6d) (w 0x41c492874092d3 0x233c18749258226 0x22264448300919f 0x18ac30f496b9262))))))) (q (q (q (q (q (q (w 0x25b609384148c3f 0x15624b7c9370e81 0x34c139467f8cfe 0x24d649a874c92e3) (w 0x25ce083810912dd 0x1d2233fc67f056d 0x1541b04975883e 0x24b24bbc4a30942)) (q (w 0x1022496c8b30532 0x13a247cc55911f2 0x1fd24bcc1ff08de 0xcb41f3497b8626) (w 0x25fe23f84e692fb 0x11224c0c0650281 0x5f40d144498306 0x11360c1844c8347))) (q (q (w 0x74a0e8c17f03a1 0x5f40d241d382fe 0x9060c08240834b 0x20f211fc181047d) (w 0x1e403e483d8302 0x1f60bb81c880f3 0x146a0e4c45108f1 0xc1c18f447988aa)) (q (w 0xd5e1848356863f 0xd4a1aac30906a9 0x114423d43538612 0x11f6228847c88f7) (w 0x146228dc4550a39 0x5e4118451988aa 0x8b60bc822c8463 0x13020cbc175032d)))) (q (q (q (w 0x114c25e44c188a6 0xef618583bc897b 0xeea1dcc30b0771 0x5dc0e343bb8616) (w 0x6660ba8198838f 0xc6a18ec3070639 0x5ec221431b860e 0x11060bd84408887)) (q (w 0x2242222c17b0889 0xc8c450451d90c6 0x2006215880090c7 0x20b2450c41f0815) (w 0x5e4117482d884a 0xd36184834c845f 0x23da489c4311225 0xc2c4844983883e))) (q (q (w 0x159e2b380029213 0xa2b4c5690005 0x1584001455f8abe 0xe2b180028ac3) (w 0x6122b1c59d0309 0x16840c2459d8b3e 0x16862d181848b3f 0xc3a0c2c5a50309)) (q (w 0x17a418745a38bca 0x15663458558861f 0x15fa2c6c67b0b19 0x18ac2c1457f8caa) (w 0x163e315858e8b07 0x18ba2c2c5e10b09 0x19cc2f745a58ce6 0x16a633985a88bc3))))) (q (q (q (q (w 0x17da2d7c6730b5d 0x19d42af45e58cea 0x167633a859c8abf 0x15822d1c6750b45) (w 0x19ac2cf45618cd6 0x179e33585e68b3f 0xa2f4c64d0c05 0x19342d040038c9a)) (q (w 0xc3e326830e8b43 0x185a2c5c6210b15 0x18842b345ef8c42 0x17ae31085ea8acf) (w 0x16f22bec5d30af9 0x174c2b445bd8ba6 0x5f60be80108ad3 0x420c3c1870021))) (q (q (w 0x5fc00841838306 0x6060c0801082ff 0x422e9c6f10021 0x1cd400845f78e52) (w 0x185e39880108c07 0x42310c6d10021 0x1cb4008462b8e72 0x4634a80108c5f)) (q (w 0x63a004c009031d 0x3c0c7400d801a 0x63e1868442801f 0x1112220c30d0881) (w 0x113c0c74443861a 0x11062278440831f 0x1472221c44f0885 0x10bc4a744458846)))) (q (q (q (w 0x193621588f08a3b 0x247a32ac15f1225 0x21ec418466b885e 0x19d618883828ce7) (w 0x20f233dc5cb056d 0x240c0468b84fa 0xb241804695801a 0x1bc623a885e8da3)) (q (w 0x1cfa394c8110ba9 0x159c2dd472d85e2 0x14e443783de8b77 0xb2408282b68e63) (w 0x19ee33d85928e6b 0xd9239cc1410de5 0x20c61c48383009e 0x1d4448286430d0d))) (q (q (w 0x32c2b4486f8e9e 0x15aa43dc14301a2 0xea44b248f185b2 0x247e1d489169227) (w 0xc0a4a7c7290609 0x21843a2485590aa 0x14ea4b2c3430696 0x7fc23783050bb2)) (q (w 0x18222ecc4ed09ce 0x2444749858ad2 0x14224c3c00d001e 0x12ac33c49898752) (w 0x215233cc74f0ea2 0x139c27784a903fe 0x1141a9485588fe 0xedc1a6498b892e)))))) (q (q (q (q (q (w 0x10a4204840b131b 0x1a0e341854c931f 0xc02398c0c70e61 0x13e42a647298e52) (w 0x129c0f584ce89f3 0x24b414c89289323 0x2fc1f749298506 0x264e06383de925b)) (q (w 0x13ea398c2910e61 0x18f24cac43d0a1a 0x17ac324463d8bd6 0x7224cbc1e5097a) (w 0x223a4ccc59d0c76 0x37c447499b809e 0x217a460c3e91182 0x136a4cec4b9096e))) (q (q (w 0x17cc18e499f8956 0xea41f549a18ad2 0x269628685409347 0x244420349a78506) (w 0x26a61d483e69223 0x26ae3fa84070622 0x26b624a81dd0981 0x233c1dd49af8936)) (q (w 0x26ce1a584069363 0x10d247dc34b11f5 0x213c1ee840706e2 0x248c412860f1106) (w 0x26de1d889b58d0a 0x1fd418fc01b063d 0x7224dcc39306f6 0x72640985350366)))) (q (q (q (w 0x1a14402843f09ea 0x179c31d8647135e 0xd2c47d83af0b46 0x1cfa31dc9230c82) (w 0x26be1788741044e 0x26ee00d85690be5 0xdec4dc83b70082 0x23ec24c840b0fea)) (q (w 0x248c32088830696 0x26f61c988250bfe 0x26e41db803b1375 0x101c20587f506f6) (w 0x3741f549b98726 0xdf400f81449377 0xd344dd86f300d2 0x13ec1d483b7080a))) (q (q (w 0xd142f586310882 0x14bc23889bd1372 0x1c3c3a1874b09b6 0xffc35b83fb07ea) (w 0x1a1432e85591046 0x20942ff89231106 0x7e1c988110c9e 0xb0c49482630aad)) (q (w 0x85c4c38303060a 0x13b434b81ff0432 0x98e21c838d072a 0x4ee4dd813b0de5) (w 0xea4205837b0872 0x23ec44185ff109e 0x10161a58923104a 0x155a494c3a907e1))))) (q (q (q (q (w 0x59c28686d305ca 0x85c23789870a6a 0x1a5c27684e70432 0x201421a838d072a) (w 0x209434288f7109e 0x5ac21b49bd8eae 0x270610b8986937f 0x18ea4e1c16b0d6d)) (q (w 0xc0231dc435071e 0x6b429b49c582d6 0x11024e3c47709c2 0x92c27e853708e2) (w 0x18c44e38185048e 0x153425c84b70bd6 0x21dc2b783fb0a92 0x1a1c49e865d100a))) (q (q (w 0xe4c28786851246 0x27262558548938f 0x248c43b850f138e 0xc9c4d484fa9397) (w 0x11c4297874d0882 0x18c425f81e309c2 0x1d2c2f385eb0c8e 0xd144d549cd8e86)) (q (w 0x194c1fd8393139a 0x187c2ff84050eaa 0x1c3c4e586850cba 0xe4c412874b0e86) (w 0x194c00f83ff0d6e 0x1d54343856f127a 0xf9c05683c8803f 0x272e19389ab87de)))) (q (q (q (w 0x1d5c26189770896 0x58449849cd8ca6 0x143c4e8c54d139f 0x248c43b84f3139a) (w 0x130c13149cd8eaa 0x15340f284bc84c7 0x1d5c28789d38a92 0xe3c2f3864704c6)) (q (w 0x1d0c3a589cd0872 0x15642ef875106de 0xfec329892310ee 0x263a131c74f0eaa) (w 0x41c2cd8141002e 0x5cc0b886d30de6 0x54421c83950d2e 0x12f20b8c70f0e96))) (q (q (w 0x120423344bd8c8e 0x15a24c7c3270c8f 0xc44088837f00d2 0x1d0c4dd83e70de6) (w 0xd2c20585ff0e1e 0xedc1d488250c3e 0x10141c785ed11f6 0xffc35b817104c6)) (q (w 0x1d0c3a5865307f6 0x187c2b8801f0806 0x5c63aa8825109e 0x98e3ab84c31379) (w 0x1524466c46f1199 0x2014131850f0a6a 0xe3449188770d0a 0x98e412884f086a)))))))) (q (q (q (q (q (q (q (w 0x92c0d984b30309 0x17ac29a85490a9a 0x18ec1d7850f11ea 0xe3c131874f11f6) (w 0x201443b8171086a 0x20943428923109e 0x1d5438787430e96 0xc1200fc01f0ea2)) (q (w 0xba4459853712f2 0x68a0b8c2cb0e82 0xc9c233426381c2 0x11c43a684470c77) (w 0x15bc3a784db08de 0x25e61c98687080a 0x25e24dec0e107dd 0x27361ff86b70952))) (q (q (w 0x10242ab89250de5 0xfbc1d4850301ba 0x18dc18889d587ce 0x220c3ab843d088e) (w 0xe4c202874f1246 0x10143a789770ea2 0xffc35b840306de 0x194c3a889cd0726)) (q (w 0x27363aa801f0ea6 0x14da4ebc32707dd 0x65c0c28517050e 0xc5c22e84e10352) (w 0x1d2c3a6863708e2 0x1a1440286350e1e 0x65e3a886870ade 0x65c4ecc44712ed)))) (q (q (q (w 0x17ac2d586310886 0x12a425c84b70b46 0x1d2c202874f12f2 0xfec201836f0e86) (w 0x1adc00f87530ca6 0x1d441c9875507fe 0x181c1dd4197939a 0x102c18786f3021a)) (q (w 0xea4441838f1376 0xd2c47d8923080a 0x263a202c7430e96 0x5842ba44b9888e) (w 0xeee05083ba92f3 0x116c1b888fd1142 0x17ac30386310886 0x25e421c838f061e))) (q (q (w 0x21dc42785490a5e 0x248c41286351106 0x12a43a1874b0d0a 0x12e43a684c30eae) (w 0xffc35b84050e9e 0x25e63a983f507f6 0x273619c833709cd 0x1d5c201897713aa)) (q (w 0x1d4c1b789231106 0xffc35b84050e9e 0x65c4bc83f507f6 0x27563aa801f0ca6) (w 0x58437980dd07dd 0xb640c249db939a 0xc1418181ab13bb 0x261c221824308ba))))) (q (q (q (q (w 0x123431882170e9a 0x1a5c25c81ff08de 0xe5427684e70bd6 0x276c21c838d071e) (w 0x20942ef8635109e 0x1d0c3a585590d0a 0x10143a787530e1e 0xfd41fd83ff0d6e)) (q (w 0x7c329819712f2 0xc120cbc9d50eaa 0xeec203440583fe 0xc7c1bc43bb9142) (w 0x65c49e431f86f6 0x116c23a89dc92f3 0x18c41dd844306e2 0xe3c18785eb0c0e))) (q (q (w 0x153c21a85170a2a 0x220c43b884f0a92 0x1a1449188250c6a 0x130c25c87570e9a) (w 0x1c3c3a1874b0922 0xeee25483d30ea6 0x116435b813b06fd 0x14d44c7874d02d6)) (q (w 0x10f41c789b1079a 0x102c24a84350142 0x220c32085ff109e 0x209447b83a9100a) (w 0xd2c47d86851246 0x1d2c25483bb0e9e 0x239209dc3d30e86 0x1bcc29d89db05e2)))) (q (q (q (w 0x1d54273816108de 0x20144278435071a 0x4ec342882511ee 0x7c0cb89790ea2) (w 0x111c4b3413b8eaa 0x102c01d837e8777 0x118400e834d0ab6 0x1c84318844307c2)) (q (w 0x213c21a838f0bd6 0x183c31a88830bfe 0xecc3428923104a 0x181e18989b50756) (w 0x124426183bb0e9a 0x1d4c38787430e96 0xea44bc8751003e 0x65c09d8747136a))) (q (q (w 0xf8400b837e91cb 0xe3c4848979862a 0x102c24c84350082 0x220c32085ff109e) (w 0x1a1449188250c1e 0x12a4472874f0696 0x1d1c4da870f0e96 0x1d32472c1970276)) (q (w 0x12444bb8607088e 0xdbc38787430e96 0x63a303c7530806 0x1041bf849b0626) (w 0x18c44bc855b0076 0x10d41c785eb0e42 0x19042ff884f0816 0x248c412860f1106)))))) (q (q (q (q (q (w 0x181c3a7834b0d0a 0x26d41d983ab11ca 0x1d0c3a5813b0e8e 0x7e0cb801f0e1e) (w 0x1ff209dc4470941 0x93c23c419783fe 0x11aa303c5350a76 0x5c2b448e5864e)) (q (w 0x25e61be8379007e 0x90c16b82970309 0x8644c38303060a 0xb5e387874b03fe) (w 0xf741f0809d0779 0x27562408806936b 0xdc44ea84950e9d 0x18140c789b50622))) (q (q (w 0x1d2c2f587210c62 0x1d4c254874d0e86 0x1a1440281c893b7 0x277646789b48393) (w 0xb5a4efc7430e96 0x223a16bc697042e 0xea428249e1823a 0x13ec05183b893c7)) (q (w 0xfc1ab49e589fa 0x24721abc37d06f2 0x1c4638880e701be 0xfba48ec3c1111d) (w 0x59c36949e78622 0x27ae3ab841713d3 0x201443b884f00a6 0x1a14491882511ee)))) (q (q (q (w 0x1d1c00f87490eaa 0x92c0d9899880a7 0x153429a853903ca 0x1d54387874b0a92) (w 0xc4428a89de93db 0x1d1c3aa89d513da 0x27b63a8874d0ea6 0x18fc259824b0ad5)) (q (w 0x15242a685350366 0x1a1440288130392 0x14ea0d9c92310ee 0x614273846f052e) (w 0x26d41b884950966 0x1c843188605031e 0x145c28a89db0bd6 0x1d2c4f6874f0366))) (q (q (w 0x7c3aa870f0e86 0x14c49e87510e8e 0x190434288050c1e 0xe3c1c6892310ee) (w 0x6ce412884f086a 0x21dc40982f90a99 0x14544ee41c99246 0x1d2c0d983130392)) (q (w 0x1d1c00f87550e86 0x1a1430788f700a6 0x20944278435071e 0x7c3a488f713d6) (w 0x243423183e680a7 0x10720d9c3bf0972 0x92e1af88d9023e 0x6cc22483eb0e22))))) (q (q (q (q (w 0x143c3a983bf0a0a 0x23dc2a281c90a1a 0x20944278435071a 0x7260ab89448367) (w 0x27aa1b8c32707cd 0x24f43a888f70366 0x7c3a480530eaa 0xb4411385ce80a7)) (q (w 0x47c09386d30e82 0xd7c39f84150202 0xfac49d888f01c2 0x143c1ff86b712d2) (w 0x274c32c89e48367 0x18c432486050882 0x1a5a2e7c5eb0e42 0x10e437983a702be))) (q (q (w 0xd442780dd0682 0x13ec07081a30cbe 0x10f441483ef08d6 0xe3c4c783270902) (w 0x12440d983a90b9e 0xfec1fa87430e96 0x13441ff86b70e92 0x5c22e7c4570a1e)) (q (w 0x20142ac85df0a1e 0x124c18f84330d0a 0x1c842f8860513ca 0x153425484b10b46) (w 0x197443b85ff0a92 0x1d3c3428923104a 0x1d0c3a584570b9e 0x1d4c28783fb07ea)))) (q (q (q (w 0x128420781b282e3 0x6ce28785490952 0x10fc25888cf13c9 0x21dc2a481b30e9e) (w 0x112c34289230cba 0x1d4c28781710e9a 0xfd43a487430e96 0x11244b3417187f6)) (q (w 0x24ec447824b06e2 0x15140b883bf12d2 0x14c00f87490ca6 0x6d413141718eaa) (w 0x227441483ef08d6 0x6ce26183270902 0xd7c20789cd1181 0x130c0d9844b0942))) (q (q (w 0x279405189848367 0x14bc0ca84fb09fa 0x1cfc22d8461006e 0x24ec0708311111e) (w 0x1d0c4b483eb07ce 0x1adc1fd83f50e1e 0x12d424a41b587fe 0x156c2f68563068e)) (q (w 0x8a40c980370ad2 0x38406f873f111e 0x1174188831707de 0x1404297851308b6) (w 0x6d41d483c109f6 0xfec38787430e96 0x10fc1ff86b70e92 0x19044c782638e9a))))))) (q (q (q (q (q (q (w 0x1a1449186350cba 0x1d4c0d9874f089a 0x14c1ff86b70ca6 0x1d5c00f87490eaa) (w 0x159c16b41b382e2 0x19403485df09e2 0x227c2ac85510206 0x11240ab85050b36)) (q (w 0xc9c3698845006e 0xcdc19c888f0de6 0x24ec4dd8417017e 0xefc4b483eb07ce) (w 0x1d0c0b887570366 0x7c3a486530e1e 0x1d5402983ff0d6e 0x1b4c0e483ee8207))) (q (q (w 0x1adc0b8c417064e 0x6ce329875507fe 0xd7c3fa871113cd 0x136c25484a10686) (w 0x6cc3a6844b08e2 0x1d2c24889c70eae 0x1d24329870f0e86 0x17fc3aa8053003e)) (q (w 0x213c21c86870ade 0x40c3a88393104a 0x143c4e441b38ea6 0x55c20b86d28393) (w 0xc7e06e86f305af 0x7c3a481710ca5 0x10e402983ff0d6e 0x1d5c1c98825109e)))) (q (q (q (w 0x1d4c0d9874f0392 0x40c3a8892310ee 0x6cc3a782630eaa 0x14c00f86530ea6) (w 0x1a1432e86350eaa 0x23620b8c9230c82 0xd0c36981b3823e 0xc4437987f502ae)) (q (w 0xfac1f389bb0e22 0x213c21c8171077e 0x1d441c988250bfe 0x7c3a486530206) (w 0x1d5402983ff0d6e 0x111c4c8813a803f 0x11b419c846880a7 0x5c619983ee8207))) (q (q (w 0x4fa0e4c9cd07cd 0x130c0e442638b86 0xd1e28185568393 0x223a25ac5d50609) (w 0x2d2281c0df01b6 0xd1c4bb456f816e 0x173e16587fc868f 0x18161b0800b078d)) (q (w 0x1d32307c5310a99 0x12dc26d4649900e 0x268a1c8c3910cb3 0x122429447f5817e) (w 0x128c0e082b49183 0x1d0439f84a9044e 0x24c417682f10aea 0x112c49185cb0de6))))) (q (q (q (q (w 0x25162428528919f 0x14fa4b4c9910941 0x153414189918a1a 0x18942ef88770602) (w 0x21541c684390c5a 0x167c2d8807c8c4b 0x215607381708b63 0x10e2312c47f0c49)) (q (w 0x271e1c989b5902a 0x7c3ab8945119d 0x6ec2a148cf8ea6 0xd5c2fa8720928b) (w 0x1d4424488449393 0x10e24e9c38d0726 0x209442789d302ce 0x7c46784170da6))) (q (q (w 0x18f423d49d38e92 0x276e01781a28c7b 0x119a4d7c2ed135d 0x1a5a4edc46913b6) (w 0x5b427489db0432 0x19e4254847f0c4a 0x1bcc49882f10aea 0x25aa312c757003e)) (q (w 0x153428685590bbe 0x25ae49188771262 0x122401983a70681 0x1adc34b80dd066a) (w 0x5440b5816d029e 0xd8c002804f12d6 0x140408083a9082a 0x26bc33c8741056e)))) (q (q (q (w 0x7c1b7893105da 0x1a1432e843f0de6 0x1d3c3a689230b96 0x276a19ac7570c4a) (w 0x1214178862592a6 0x14344444931803e 0x13f416481671113 0x197417689af0e82)) (q (w 0x25ae2ac85df0d0a 0x1544141840509e1 0x1d44244853d0a86 0x7c21c838d0726) (w 0x15642ef8825109e 0x1d3421f896a880b 0xcd420b86d31262 0x7c4e9874f089a))) (q (q (w 0xcd63a486f30ea6 0x254c2a1827f13b5 0x32c1f1493188d2 0xf5427d496b876a) (w 0x2776242846693a7 0x10d231dc4850c75 0x11fc29449e587e6 0x27ae460801e93cf)) (q (w 0x15324f6c1610871 0x27b2444c2cb1112 0xe4c4f6c825109e 0xcd44f5c9eb0ea2) (w 0x27c60dd898693df 0x10124cac9950a79 0x27bc20b86d302ae 0xf9a19ac3350e92)))))) (q (q (q (q (q (w 0xb2c1804405923a 0x137c0d8863c923b 0xb2c181463d89b6 0x27c033855a93df) (w 0x14fa4f9c89f0b36 0x14a24fac5250536 0x16bc0e349f7867a 0x13ea4fcc5630b5f)) (q (w 0x1d1a4fdc6850cba 0x27ac46749fd9396 0xe4c4bc83e2919f 0x256c1a68751062a) (w 0x13ec280850d013e 0xec438784570882 0xd142f586310bda 0x257218ac7430e96))) (q (q (w 0x261c488895d83ce 0x143429281bb087a 0x256c27485431262 0x24461d884c308fe) (w 0x102420383f30629 0x184c30f865d136e 0xec441286850bfe 0x12443a98335003e)) (q (w 0x1d1c20189ca862b 0x13a218ac335062a 0x2516261848b128a 0xc6151803101f9) (w 0x270a4dbc4c312ed 0x150c29289870546 0x131c26d846f0a7a 0x10e44bb89eb8952)))) (q (q (q (w 0x26dc3a883930c46 0x193c1b784030896 0x233c18a83351022 0x112c2504315803e) (w 0x12ac27a855c919f 0xd2c3a8886f0726 0x1d3c3a9833511f6 0x10425885e289eb)) (q (w 0x116c24d8495062e 0x13d423f874d087e 0x187c31a86411142 0x1a1449183af076e) (w 0x1d0c3a588fb104a 0xd2c3a9801f0e1e 0xc5e23783350e9e 0x1d5c18b8529003d))) (q (q (w 0xb9c4c34317862a 0xec44dc44f585ca 0x115c23f875111f6 0xd2c00f870f0e86) (w 0x1d3c412861f0bfe 0x15763a98335062a 0xc4c3a389a911f5 0x1d3421f845b0622)) (q (w 0x1d4c34286350aba 0x11bc19a83150e9e 0x23ec1d889fc8abb 0xc543a787530806) (w 0x25cc08a49a9866a 0x16cc160858b124a 0x8741588741038e 0x10429e850d09fa))))) (q (q (q (q (w 0x126c08081c103ba 0x19041db840b092a 0x248c47d861f0cba 0x1d3421f88250d0a) (w 0x7c18b855d1352 0xc543a7834b0ea6 0xebc4c64115866a 0xb061c684ee838f)) (q (w 0x13b218ac65d0d09 0xce41f34317871a 0xede452854c866b 0xa7c35b816b125e) (w 0xefc19a455d8506 0x24961e2850a914b 0x27a2497c4a90aad 0x30c09f44f589ea))) (q (q (w 0xfdc0b5843a92e7 0x267a4c6c29f0d6e 0x24e439f49a98726 0xa844e1427d84fa) (w 0x100c20c49b9930e 0x27a624487509387 0x13c434b81bb1381 0x1c82278c38d072a)) (q (w 0x1bcc1fe819513e6 0x1adc1398275071e 0x1cfc21b843901c6 0x1c4444785030e9a) (w 0x1d2c12583710aba 0x15b43ab870f0e86 0xfac05f893b0d0a 0xa0c29e850d077e)))) (q (q (q (w 0x270c3a488a50a86 0x7c08a88110c46 0x142c10e827c8abb 0xa0c2ae83270892) (w 0xfac05f88a50a86 0x1d2400f83bf07ce 0x1d3213ec1151386 0x17e41ab8313090a)) (q (w 0xe4c1c889e50bce 0x1d2c24884890ea2 0x270c3ab801f0e86 0x17fc408864f0c46) (w 0x11bc13e8747104a 0x1d3c4d489e886af 0x1d5c00f846f06ae 0x19221abc8110c9e))) (q (q (w 0x27221c8c3110626 0x14f42868549096e 0x1d0c3a5839313ca 0x188c4e18757003e) (w 0x20942ff88110cee 0x1d1c1ab83910922 0x26e22aec11504fa 0x6ec21c837912ba)) (q (w 0x12a427384e9071a 0x14f42a1850d0a92 0x7c1c8855d0ea2 0x19dc31181150eae) (w 0x1d1c41285ff1022 0x237213ec35704fa 0x19dc3ab801f0956 0x9f43a783571022))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c4e7843884fb 0x15242a684a909e2 0x14f42a1850d0a42 0x19dc1ab827d0ea2) (w 0x7c08a88110c46 0x58449b427d8eae 0x13bc26289f086af 0xa0c2a1437989ce)) (q (w 0x136c27a892e8723 0x13c6311864f0872 0x11bc47683931022 0x9f408a851f0a7a) (w 0x13242ab455d803e 0x14f42ae89e88bcf 0x7c08a827d0a3e 0x4564ab8504803f))) (q (q (w 0x1ce213ec3430ce9 0xea420a81010296 0x188c411860b07ba 0x52e02f84370c5a) (w 0x9f22aec32d08cd 0x10d41ee8407071a 0x209431186130c3e 0x9f600f87451022)) (q (w 0x7ac0e8460b8762 0x19d64a483868c93 0xc443a6843f08b5 0x217a39cc38310c2) (w 0x16742da48a58352 0x20841f7420b8416 0xc841f345b5865e 0x26aa46ec3a91043)))) (q (q (q (w 0x7c3a2892f8642 0x27424abc403126f 0x223a4aec53d0a1a 0xd524d4c07300de) (w 0x26524e0c7210bea 0x27ac26d84a108de 0x244426188ce932b 0x19d44fb89950ea2)) (q (w 0x27041b483670872 0x1d143a1874b0922 0x10c1a187530762 0x156c06a872c919f) (w 0xf8c43d80990de6 0xe1c33a831100be 0x1d1438787430706 0x267c3a8472d803e))) (q (q (w 0x189243dc46f08fe 0x21ee43d8543131a 0x156c237831908b5 0x1404286809f0a7a) (w 0x146a488c43f09f6 0x92627d85010492 0x124c31e83a10ea1 0x24443a6887b0492)) (q (w 0xc3c332872d071a 0x11341a487210bda 0x1d0c3a588cf0e9e 0x14b400f87450e1e) (w 0x2044327862307e6 0x197431a86130ae2 0x10c1a1860b0d0a 0x209430f84070812))))) (q (q (q (q (w 0x25ba124c7530762 0xd2639f822702c2 0x14042868541131a 0xfdc4df463d89f6) (w 0x13d426385568e5b 0x9243a3487b9372 0x203c21c424992ae 0x53434b86f302be)) (q (w 0xe2c1c6805f1352 0x7c3a283590706 0xc8c1c1480f817e 0xfdc4c948cf86b2) (w 0x6dc13f81a29223 0x12141c58543004e 0xd64467832311fe 0x9243a4801f0e8a))) (q (q (w 0x9fe103856a804f 0x9c22684851261 0xf0415f8414804f 0xe1c026888f03a2) (w 0xcf429e42bf8b6a 0xafc467c9f70aa2 0xd6425084a703d6 0xd6c1888404857f)) (q (w 0x16d421f873908b6 0x143446e84fa880b 0x10fc202846f0a7a 0x15a239cc7530e9e) (w 0x140439f80370452 0xea407087110be6 0x841f383ef0636 0x1d0c22d845d0622)))) (q (q (q (w 0x268a2f9c7470e1e 0x14343ab84fb063e 0x17cc237853d12ba 0x1d1c21c816b0d6e) (w 0xc7c1c68738863f 0x188c33b86350cba 0x1d3c21f88110d0a 0x7c3a28747057e)) (q (w 0x14a215fc7530e92 0xe0c19c853d0aa2 0x233c22583590942 0xc7e22583590942) (w 0xc0c47b854713a5 0x12a427681ff1292 0xe241a1886f092a 0x11bc22d83110706))) (q (q (w 0x7c3a287570a52 0x18d440885d5087e 0x248c32086850cba 0xc0a2a3c7530e9e) (w 0x155c26b82c309ea 0x1ce625485d509e2 0x15a437980410289 0xed41ed89af0bda)) (q (w 0x143427d84fd075a 0x123c3a884ad0e72 0x17c24a849b0912 0xc641c183890686) (w 0x1d2c237845b0622 0x7c3a2870f0e86 0x18d44128571087e 0x248c32086850cba)))))) (q (q (q (q (q (w 0xec45743199022 0x9d444f81950326 0x1bcc06981610b36 0xed44d781d50442) (w 0x13ec27e89870e7e 0x1494141829f0546 0xc6429e85430a1a 0x1d2c2a3872d0d6e)) (q (w 0x188c21f870f0e86 0x1a1432e856d1022 0x1ce218cc7530e9e 0xc7c18c45479022) (w 0x1d243a6844b057e 0x13f218cc01f0e8a 0x150c286898d0692 0xf5422d846f0a7a))) (q (q (w 0xe3421c84350c7a 0x188c31a865d0632 0x1d3c21f88110d0a 0x1d3422582bf063e) (w 0x1d141248749004e 0xe22013c753003e 0xcb443085b51336 0xafe02189c08493)) (q (w 0x25a218cc1430de5 0x2b41f7431f86b2 0x9264be832d0492 0xd263a386530c15) (w 0x17c05f814d0631 0x182e38883ee8633 0xd22026c04d070d 0x1d4c0138749126e)))) (q (q (q (w 0x18f61ac86708693 0x20ec1f380ad101d 0x7c3a2863d0642 0xc444a4814a8c7b) (w 0x7c3a28383070e 0xd64329893f0e8e 0x18f4013801f0e8a 0x9243a2414b8692)) (q (w 0x140c35b4349803e 0xd2231ec3ff07de 0x52c226855d067a 0xe221a4c01f0e8a) (w 0x1cb6191855d9292 0x1ce600f874511ee 0x1ce2407c50f0a99 0x9c1a48653127e))) (q (q (w 0x19be33784368693 0x13c20387111251 0xc841c183890686 0xe0c1ad860a8e23) (w 0x1d1447b860b8642 0x14bc2024739803e 0x1ce40da83a909f6 0x7c3a289370806)) (q (w 0x1a1432e8635087e 0x6d63a987550e9a 0xea434b89bb1299 0x14bc3a884fb074a) (w 0xffc35b85f308e2 0x6d41c684350872 0x10fc00f874507a6 0x197431a88110c46))))) (q (q (q (q (w 0x1d4c3aa874d0d0a 0x13740eb8496836b 0x17ac0d58185095e 0x1444289853b08ba) (w 0x1d4449a84710732 0x10fc38787430e96 0x18d4408866d0c9e 0x1d3449186410d0a)) (q (w 0x10d41c6855c880b 0xd9c02285e28be7 0x139c2548495092e 0xeb41da801d08de) (w 0x11841ee83e108b6 0xe3420285f30622 0x1d1c32988f7086a 0x1c3c3a1874b036a))) (q (q (w 0x188c21f801f0e8a 0x18d441286131022 0x1d3449186410d0a 0xd243a9874f0eaa) (w 0x9fa013c0270296 0x64c22e414b8406 0x34c0a141b588ea 0xd261a1838684ff)) (q (w 0x182c3a444059352 0x1d14412861f0e22 0x10d41c68437003e 0x121440345f3902a) (w 0xbc44a5460b8646 0x134c188845a8e73 0x5844a485750712 0x17ac3188443071a)))) (q (q (q (w 0x1d0c3a5827d0756 0x7c3a2849109e6 0x18d421a8399086e 0xd6433a45758d0a) (w 0x17cc3a385750e92 0x182c3a684370eae 0x205421a838d0ea2 0x15d600f8745004e)) (q (w 0x17ce4828913080d 0x11ee2b5863f08f5 0x136c26f81b103be 0x199c28c467584a6) (w 0xd242f948618bd6 0xefc1e187491352 0x19042a4850d0a0a 0x209449186770c3e))) (q (q (w 0x1d1412484491022 0x1d443a784ab003e 0x34c4a38388919f 0xf341ee83df0622) (w 0x184c2a4825310c2 0x19e440888250cee 0x1d0c3a587390e7e 0x1d3c255801f0e8a)) (q (w 0x1a5c46787470ea2 0x10d41c6839d0732 0x1d5c2ba8815086e 0x1d543a8802709e6) (w 0x1504476887a8aeb 0x21ee28f8815086e 0x259418c891f080d 0x186431688230712))))))) (q (q (q (q (q (q (w 0x20ea467c32d0c46 0x101c1a1838b0632 0x18643168823119e 0xea432b832d0c46) (w 0xe8c34b465792fa 0x195c467c16d0492 0x26a40f8808c8caf 0x13d419f83c30aae)) (q (w 0x14f447685051372 0x92434b84490a82 0x10d40a8838d073a 0x7c3a28815086e) (w 0x15d443d851f0ea2 0xc720f8c0270eaa 0x19ac08981450036 0xc76412857101a6))) (q (q (w 0xe24231c4630a79 0x17c418e86f300ea 0xea41d585050b46 0x147c3a1874b04fa) (w 0x1cfc22b8399071a 0x10d41ce86970e72 0x1d141ab87410ea2 0xc7640a8437003e)) (q (w 0xb5c379807511ad 0x1d1418e874905af 0x1a5c1c68437003e 0x1d4440a8435073a) (w 0xe241888688863b 0x26a41abc01f0e8a 0x141428383a90166 0xe7434b831d0892)))) (q (q (q (w 0x1d1c40a8435071a 0x15d428f887b03e2 0x9c00f87450eaa 0xe3412441f18ea2) (w 0x7c3a28815086a 0xeec1d4827c863b 0x34437943bb8e8e 0x13d6188807507c2)) (q (w 0xd441c183870ad2 0x1a5c2f685f30686 0xe341ce83990a1a 0x187c32084350a92) (w 0xecc31186770c26 0x204441289230756 0xeec3a784ab04fa 0x1d4438787430e96))) (q (q (w 0x1d1c00f87450eae 0x15d61ac80528777 0x17d40c7898b10dd 0xe6428a87210b4a) (w 0x19dc32084350a92 0x12ac40889230c46 0xeec3a485750e9e 0x1d0c3a58457063a)) (q (w 0x1d44279801f0e8a 0x9c0f887570a5a 0x10d41c687108777 0x204441286230c3e) (w 0x15d600f87451306 0x105412589e10839 0x92e1df83591282 0x1124282850d1269))))) (q (q (q (q (w 0x15d43a483bf0496 0x9c0f8801f0e8a 0x77c26e45758776 0x26742f9c1850a9e) (w 0xe6422e85eb0356 0x141421a853b087a 0x193c33686770c6a 0xeac28685170c46)) (q (w 0x24d440886850752 0x1c3c3a1874b04fa 0x17d63a8874d08e2 0xe641c1831113bd) (w 0x188c3098435071a 0x24d440888250a2a 0x1d143a483590ea2 0xf144d4466b803e))) (q (q (w 0x19ae279866a8d13 0x14ec0ef81ad0ad5 0x19b41cc85ed09ba 0x250c28b85150c9e) (w 0x12ac49a88110cf2 0x1d1c2fa866b0e9e 0xeec3a684710aea 0x1c3c3a1874b0eae)) (q (w 0xeee0f88751004e 0x14d42378323100d 0x189c40281150a1a 0x111c201801f0e8a) (w 0x10d41c6872c8aeb 0x7c3a28575086e 0xe1c27a89088aeb 0x12541a183510706)))) (q (q (q (w 0x19940c7860709a6 0x1a5c390830f0b4a 0x10d41c6839d0732 0x188c33686130c82) (w 0x204441289230756 0x1d2c2ba874f04fa 0x1d44279870f0e86 0x7c3a284570a8a)) (q (w 0xb5c34b418f8e8e 0x10dc21a838d073a 0xc740c78749102a 0x7c43a8801f0e8a) (w 0x14ea0c7c0270776 0x1ce4408866d1166 0x1d342388815086e 0x63e0f8818f0ea2))) (q (q (w 0x19d4129839910c1 0x233c21c41f18a92 0x7c213ec249071a 0x19e4408864f0cee) (w 0x1d2c305874f0956 0x1d44279870f0e86 0x9f43a383f308ae 0x1d143aa8757102a)) (q (w 0x268c20441f1803e 0x94c1e7886085af 0xc761ae8386861f 0x1a5c1a8c9a9111e) (w 0xeae1c6839d0b6a 0xc3e2a7830f0a91 0x10e442683a30e21 0x187c41083c30756)))))) (q (q (q (q (q (w 0x1d1c1258749104a 0x1d44013801f0e8a 0xd6447e87488497 0xc441ea83830686) (w 0x134c318844308b6 0xe341cc830f0bd6 0xfcc24887430e96 0xe2419283508777)) (q (w 0x3da192c9a90746 0x1bcc05b80d981b2 0xcc0b381610da6 0xc940b6869702a2) (w 0xeec21c816d0d2e 0x204434286770c6a 0x1d143a6875109e6 0x92c1fb86b7003e))) (q (q (w 0x63c3ab81f1102a 0x77c2d0424b804e 0x136c26f866508e6 0xf3c12983990a32) (w 0x193c33b8549061e 0x1d3c25588110cf2 0x1d5c0f8874d0496 0x13cc38787430e96)) (q (w 0x7c60c78751004e 0x1424419823b05e9 0xea44d4807300ea 0x187c1ce84070d2e) (w 0x1d14408882509e2 0xd641ae8749003e 0xcf41c183890686 0x1d4400f87450672)))) (q (q (q (w 0x147c29e846f11da 0x92e3aa802703e2 0x7c3a2865704f9 0x9f6125874f004e) (w 0x9cc13880d50331 0x17b42b585ad048e 0xe6410383010bd6 0x13c42b684dd0866)) (q (w 0x1a142a385d50c9e 0x1c3c3a1874b1022 0xfcc29e846f0506 0x261c0ea829f0e7e) (w 0x15041fb86b70542 0x115c13e874711da 0x7c428f818f0ea2 0x1d2213ec755004e))) (q (q (w 0xe141a1840f080e 0x187c1ce86971352 0x1d14408882509e2 0xea428f8751003e) (w 0xcf428285070166 0x92c13e84490672 0x147c29e88ed08de 0x7c6013875503e2)) (q (w 0xe3406e89ed0de5 0x1adc196824907de 0x1d14296865307fe 0xda415f40dd803e) (w 0x187c26d8409080e 0xeac40888250c9e 0xea41df83c30e92 0x1d0c3a584911042))))) (q (q (q (q (w 0x926238801f0e8a 0x18dc22e80210635 0x20841d484070926 0x136c25685a30be2) (w 0x1d3423887430e96 0x187c408864f0ea2 0x1d143428635104a 0x654035424b803e)) (q (w 0x1cfc01b845f0286 0x38428183110de6 0xfac1f389bb017e 0xf0c202840684fb) (w 0x17b42be827d0752 0x10cc1ce83990d2e 0x1d0c3a5824b071a 0x9243a7847107ea))) (q (q (w 0x15c43a883fb0e9a 0x1a1431a88250c3e 0x14b432983ff0d6e 0x37606e801f0e8a) (w 0x1d22124c3210fe1 0x14b4329824901ba 0x7c3a2818f03e2 0x122448640dd804e)) (q (w 0xe84338418f8742 0xfaa125c34303e3 0x14841bc427d8786 0xe84244853d0a86) (w 0x1d140c7801f0e8a 0x1d5406e8027003e 0xd460dd84ee857f 0xafc1bcc51f1095)))) (q (q (q (w 0xafe06e80270eaa 0x20c21d5c0d31001 0x266c1c143bb8642 0xe8419085b50712) (w 0x7c3a288210786 0x10ce12b823e880b 0x124e296865311ed 0x2e406c4405880a)) (q (w 0x58410c89870de6 0xce44e68899098a 0x5441d083250aba 0x1a5c0b586b70066) (w 0x1a2441840b982da 0x112419c89670712 0xcc43180b9121a 0x5b40b586970d6e))) (q (q (w 0x37401384050742 0xafc296801f0e8a 0x208c18c83ee8173 0x13c31e84370c5a) (w 0xe8419083890706 0x366249801f0e8a 0x157218cc4c31139 0x278c1ab43258742)) (q (w 0x8644c389490a46 0x211444c84c90892 0xce44e687470ca6 0xcc43183250642) (w 0x5ac0b686b70d2e 0x14b405c83a101b2 0x7c3a280dd057e 0x121429e401f804e)))))))) (q (q (q (q (q (q (q (w 0x2e6198838a804f 0x197a06cc1c50935 0xa8c2a140dd8c26 0xc8c4ee42bf890e) (w 0x14ec26c8304864b 0x213c40285d50876 0xcc641286851022 0xf7a1abc62909c1)) (q (w 0xec41ee43838762 0x124e1ad888e880b 0xf9a278c50f10cd 0xf9a27ac3210786) (w 0x13cc4604503881e 0x15762a8853c8a8f 0x14942a0457589ce 0x17c62b982b88afb))) (q (q (w 0x17d628b85151339 0x5f2303c1090811 0x932305c02b015a 0x6b40f0836d07a2) (w 0x1052126c12d0256 0xe061e083f10702 0x129a1f8c2990ed9 0xb442a74637888e)) (q (w 0xcbc209838a85a3 0xcbc1f7441391b6 0x42c08785688c7b 0xa5416a83008ca7) (w 0xc04127854c8caf 0x4442b3466b85aa 0xa4c1804671821a 0x7dc2354293858a)))) (q (q (q (w 0x19e6179873e8ceb 0x1bd2344c07b0715 0x66c23446978cf2 0x1b4e16584f08d6f) (w 0x69218bc4a9062d 0x20cc49241a58372 0x1484283470f8e2a 0x12c38a4711846a)) (q (w 0x1fc461404b8152 0x22f4448832f0716 0xcbc03983888e5b 0x1d0611384fc8e73) (w 0x1cb444b807b1185 0x20bc1e088bd0716 0x167c2fc472d9122 0x13ec45382748bf3))) (q (q (w 0x14f42a1850d0506 0x22f4190872c8e97 0x2084417840f1122 0x602396c8bd1122) (w 0x96411f474d8156 0x142a3a7c50b0a0a 0x9642854751877e 0x142a3abc3bf0a0a)) (q (w 0x20561df8757047e 0x68a417c2f30e59 0x20ce233846d0372 0x59616481650605) (w 0x20ca426c82f12e9 0x19242504863864e 0x20bc3a24649894e 0xcb423648678846))))) (q (q (q (q (w 0x1e603c872c90df 0x219a0a6c14d0e59 0xe04222407980f2 0x219c42680790242) (w 0x3e203cc14d0e5a 0xa0c14586b5017a 0x2f40b388aa817b 0x60c0c388150c06)) (q (w 0x2f638a87190c42 0x20bc05e84130e89 0x40417682f10846 0x21340a781230236) (w 0x118205ec72d00f2 0x2f43a3411b8622 0x1d1a05ec421105e 0x10520a6c421105e))) (q (q (w 0x223c1ad812310f2 0x2f40a6874501ce 0x108c426882f0e5a 0x38c3a340bd80f2) (w 0x1e405e8121029e 0x1084426882f0e5a 0x2f6196883280f3 0x13fa073c3210715)) (q (w 0x51c03c414f8cb6 0x89c13841478e5a 0x39c1e0849285db 0x107c31e874907d6) (w 0xfba073c82f028e 0x113c4574147865a 0xce41f7432d861a 0x20bc07388e68703)))) (q (q (q (w 0xeee41d83ba81cf 0x1e4396814901cd 0xe341a44079829a 0x52623f846881cf) (w 0x53610f82cf0569 0x139a10fc43f09f9 0xb842ab42cf8912 0x20f412a8695098e)) (q (w 0x1414059854111da 0xf7a1a4c51f0a0e 0x41436d43df81a6 0x1b9a209c7730df6) (w 0x11163bf8707020a 0x2402249c4c50945 0x1e400f44ff81a6 0x20f435ac2eb0c43))) (q (q (w 0x141c28280b30a82 0xb2c46485588e5b 0x3400487188e93 0x342e9482f801e) (w 0x13a2426c00f0012 0x19bc29c4867899a 0x95413d82a68cdf 0x131c251427b836e)) (q (w 0xffc36042a78396 0x130c27446c18f8a 0xd8e1b1841490f3 0x155a43dc8d10f4d) (w 0x10fc3b2488f8a3e 0x225e28689889123 0x174a265c4cb0aad 0x124a038c07100da)))))) (q (q (q (q (q (w 0x6ec27444938396 0x1bc03985d29157 0x22ce1c9843880e7 0x158a45ec03301ed) (w 0x11fc27445e18bc2 0x149416f85569183 0x230e32e850085bf 0x14f2464c48909dd)) (q (w 0x139429e48cf8a4a 0x149416f84e31192 0x150c2a888aa85bf 0xd42271c48b11da) (w 0xc5427e43518916 0xb7c271884c862b 0x89c44a831485bf 0xa7423486f50e06))) (q (q (w 0x25142a1844d036e 0x147c384850d0916 0x23b403c82df0dee 0xb7e2618556853b) (w 0xa744268489119d 0xc561a586fe853b 0x1bca271c34b0815 0x2132272c84d0336)) (q (w 0x73c379489592a6 0x40a468c4a71157 0x111c42681d10336 0xce44ed48db80aa) (w 0x8ec46d81890396 0x1bca46dc447046e 0x174a46ec84d0396 0xaf402a88db0656)))) (q (q (q (w 0xccc1e185d2857b 0x25dc1e285d28667 0x15415e850b0656 0xaf61918447093e) (w 0x236e1e2835f0ba5 0x131c27246058c0a 0x1414285896704b2 0xc9c19581030c0a)) (q (w 0x111c15e84a30646 0xaf622388d104b3 0xf14282855112cd 0x1ac41fc873089cb) (w 0xea430580a701f6 0x1bd4324823d0a16 0x21340db819d0336 0x129c09d81eb0a46))) (q (q (w 0x19220cec50d088e 0x1cc437a819f05d2 0x29c07d86b107f2 0x259c41c83a90c16) (w 0x139408a850d033a 0x1bf443282bd0ba6 0xc9c195833b0206 0x111c38582590276)) (q (w 0x7ac44a41158646 0xcac302813b094e 0x4542908323088e 0x8ec2e9419d8666) (w 0x6de23489db005e 0x204425486770a91 0x6240db81cb0946 0xc9c4328895088e))))) (q (q (q (q (w 0x14840ce850b090a 0x45419184470a1a 0x8cc396419d8e1a 0x8ee22381b78a0e) (w 0x141c0598279047d 0x1cb212cc4470a0a 0x141c11d82590472 0x67608a8447033a)) (q (w 0x2134263883f10fd 0xd24283823312aa 0x1bca11cc4470a3e 0x40e2238103033e) (w 0x8fc24282eb0c49 0x67400584470a42 0x1cb408181150472 0x40e08a84470206))) (q (q (w 0xc8c25383270c09 0x45411c819d000a 0x22ac22381030a16 0x40e08a8239033a) (w 0x14e291848100a5 0x20cc42682330a0e 0x1402a81cf039a 0x201c223846d0372)) (q (w 0x6842e941158206 0x141428381d10166 0x7420cec5210e22 0x2cc11a85d30342) (w 0x14c0e6c5050a0e 0x6e40f5849f109a 0x40c403844708da 0xba40e84053822a)))) (q (q (q (w 0xa3429b4233833e 0x215c203861d100a 0x174c46d83c30dfe 0x8cc37a86f30342) (w 0x143429189670752 0x6340ce81cd0e16 0x201c237844708da 0x4ec1a181150206)) (q (w 0x11b40dc88dd00a6 0x14e0818807088e 0x1a4208ac66908f1 0x136c0ff8397011e) (w 0x10a4408864f09ba 0xd7402486ff0df6 0x6842e988db116e 0xcfc29185050de6))) (q (q (w 0x131c383884d067a 0x11b40dc846f0986 0x12a42538103100e 0x4ee22380530946) (w 0x6340cf82eb047d 0x11b429585070de6 0x4ec267818d0206 0x121422380530946)) (q (w 0x201c2408103100e 0x40c4ea413b8206 0x131c2428966833b 0x6e40598237109a) (w 0x128c081880708da 0x4ee09d844700a6 0x73642684c70a55 0x7340c68523099d))))))) (q (q (q (q (w 0x67409d8507090a 0x11b40dc80530946 0x14e2238103100e 0xe1a081c28107dd) (w 0x1dc1c3413b86b2 0x5ac145894e833b 0x10fc40e8686839b 0xfd41fb86c88467)) (q (w 0x1edc1ff86be846b 0x14c3844235846a 0x8ee24588668473 0x150a0a9c15312e5) (w 0x9e61f382598672 0xa060b0816d0d21 0xaf63b483930eb9 0xa84174c0bb01fd))) (q (q (w 0xcce19f80fe8657 0x1ca19fc0771351 0x10ac4b1407380ea 0xe5e007869480eb) (w 0xe0a1efc42f07bd 0x10a44854383884e 0x10c6218898087f3 0x20aa267c42113c9)) (q (w 0x10bc4b5442b8856 0x9fe217827e89cb 0xcb2302c4251049 0xc2c4d8432d82f6) (w 0x187622a88608c17 0x8ea312c3091381 0x114c4ce41898312 0x17d622985f48477)))) (q (q (w 0x244234ac4510de1 0x109c20244218842 0x109e21188b2880b 0x23ea211c4231279) (w 0xb243fe46f18852 0x15842bd806a8de7 0x1c4629585068af7 0x1fe2396c43f08b9)) (w 0x11940d2473186b2 0x11c43f7402f805e 0x1540e841a58fb6 0xe8c4a30942))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,1425502),(19,16712106215),(23,128106460790951),(24,9187239745015581425809),(35,6494024117452704669832),(37,62871780391747587306209334),(38,936862535503929483),(41,1094503917570736158),(43,61057026490673648194666635),(56,6457072074813548388382),(57,932325396946477086),(58,1558295503815794719),(60,95),(62,1342130966025822218),(92,1040445326933213319),(94,69823804979453883109982342),(108,13355924648406880313355),(110,3039575),(115,113808983597131),(129,118210789040295),(138,15053101674829869383732),(141,1612398074918617126),(157,1058466322915647630),(163,127008023109782),(164,1121528813870399654),(165,15089945614031377539106),(166,11585118260682304167978),(167,1878064824006098994),(169,86441664338046867269173273),(178,1441184319573041169),(184,127008022642823),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,99515601338502),(196,9298280541963685331113),(199,1135044011470176463),(203,97313087782944),(204,1324114368224616454),(206,936862535503962257),(209,819750800968704134),(210,9298276032309361516649),(217,8966104026352293486731),(218,13208413748962376736809),(219,1121530463943147701),(227,284756435538809092576119111686),(228,1139543212648227026),(230,51680737886233),(232,8707921672960638042284),(233,1053944578930204810),(248,132505581248714),(261,277328793864097631546246447120),(271,13651113095330943262770),(278,11289668611578937106450),(279,282280554095039643588122443794),(280,11289920815357093109778),(281,4243233078744483151910),(282,136353804386393),(284,1058472916629209118),(285,309519165997517728723721584674),(287,837769598330101906),(288,1089973376620331187),(292,133605361377487),(293,132505581248587),(294,3166841945927421353194763392032168516887224346),(300,16711737528),(304,16645005501),(305,3468348191421851975702),(316,136903627784376),(317,136351858450599),(318,133605092409491),(319,10551929453568162258958),(320,10604380193),(329,1441184319908610073),(334,9335174030106943537182),(339,1139539913509036205),(350,1080977172481056822),(351,136904701190297),(352,132506721845329),(359,136905372827856),(360,1711436585125765149),(363,12766115255396575436826),(367,1139544862318485692),(372,6789217058629136621704),(374,11437499272096421175334),(391,7707625170669437038700102599409730),(394,8043492043707663343646),(395,132502963200081),(396,139104396075184),(397,1468220762757849094),(398,1058460275534053515),(399,9298240006267967594703),(402,136904701657295),(405,9187293788211378331784),(406,29922832695026112912244742),(408,4464621024278556901408),(409,1049439878985752724),(410,15638126802),(415,113809252556943),(419,626471110829865676385589772476),(420,9335174031210683580598),(422,247615514018881117781284241414),(424,1121528812326559913),(425,12175256455500821782538),(426,12175328513094859710474),(427,1589832797848731696),(433,8634062630277010899082),(440,15503909074),(444,139104933011697),(448,15638126742),(449,12618090910408166268950),(456,16712007737),(459,98968060395688),(469,86441553801713007995387935),(475,563013729122713632),(476,12470404365078758055954),(477,1053962174002225302),(478,12470512453668838203410),(495,12617969311018801094687),(504,1116992766971658265),(508,12765628834200219279389),(514,12618090910408166268998),(521,7600896314770914394139),(528,1540278906819895321),(529,7584022607),(531,193521630437408),(533,10551947470165694996494),(536,10551893412126692425745),(537,851282596369686674),(544,194620672491619),(545,194621209395299),(546,8855274911783164182555),(548,15705358563),(549,16242229475),(550,16242262243),(561,1121530463137849543),(572,13724936101522781667380),(573,297137347494842329581366870050),(574,1621361844068098088),(585,1085496717980590253),(602,226503153811488),(604,1094507216374653143),(606,14610325769466728251436),(607,13429788191944845393964),(608,13429788193594314162220),(613,9335151511563211866284),(615,193519885656144),(625,12765628835850292420634),(626,12618090908207934595091),(632,37783396492985339107278880),(634,133605092876435),(636,14020088509200169664563),(639,232759023588511171590498803726),(641,120410953310406),(652,13724918087124272185396),(653,13724936103172250435636),(654,10551929453568162258970),(660,138555177189608),(665,124523824041331083014701088),(675,138555177181299),(684,3539038),(685,14351864145614343323654),(686,139104932962536),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,2312442300355490579888528234397714),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,63475173277808086433841299),(696,3514655),(697,3547451),(698,1139547611097530576),(701,193138594659002634868287946758),(702,139104932528309),(703,3481873),(705,3514649),(706,3547417),(709,3318043),(710,3416349),(711,3514653),(712,3383583),(716,963869287847886934),(717,423355959239458838),(718,14499591230488700059682),(719,14647165183078376472610),(720,14794739135668052885538),(721,1769969634775760962),(722,3187043),(723,139104933011640),(724,3186983),(727,1751932143837470730),(728,262473513392650549699564290058),(730,118211460325511),(731,3186995),(733,11326598117525976858630),(734,3350835),(735,3383607),(737,157786227474464),(739,3547447),(740,3383611),(741,3416379),(743,563001634427633696),(745,711649014735487006),(748,72846488431799447536992288),(751,3547457),(752,12064621012759039246370),(753,247613398103490317664657686534),(754,3219787),(755,1139544862318100653),(756,3285329),(757,1824012830304206914),(758,1837523629186318402),(759,3318105),(760,1950091627960025114),(761,549959450738272593770551726788949766897698),(762,309521584144435491191057088546),(763,1035908187906162790),(764,12212194965348715659298),(765,3383631),(766,3481935),(767,3514703),(769,1089951383434608754),(770,3506207),(771,12765570287405265018909),(773,34458075595187426402336786),(775,14020088512499107201081),(777,3514711),(779,1080944184179867760),(780,3383643),(781,2842911),(782,36272091640008665385680948),(783,3514715),(784,174),(786,32040223946947669793529866),(788,3023201),(789,1116972981198831736),(791,1053922586415644778),(794,3449191),(795,1094503917571096746),(797,136904701657303),(798,118211392749703),(800,3416427),(801,3481963),(803,132506655146182),(804,8670987639222433071242),(806,3357640720225304567830),(808,136349642858551),(809,123615100291544634567647238),(810,396360199998488593),(811,1441220608355901472),(812,13577366650333038248013),(813,3416435),(814,3449203),(821,1711543788650274848),(823,4464634535077439012896),(824,122407096840658888262115334),(825,9150548933140145455136),(826,1044962120431968431),(828,12215115830),(829,1292566082363998234),(831,423371354281492506),(832,3383667),(833,68727262134332),(834,3440734),(835,3473502),(836,932356186829086859),(837,837771247530205330),(842,2454431560583041301546289728946210),(843,12214255646),(858,187),(859,1044962122311000233),(864,1117012564556595289),(872,1441184320109936669),(873,37783396492985339040170016),(888,58829979664463),(889,423370803787333661),(903,601707171482019217629267410998),(904,9298276039463032750258),(906,819735405792378934),(908,837749804301860922),(910,927821796849270862),(912,1747451636638908482),(914,981864992377716826),(916,51681073496096),(918,13208386729564038815782),(920,129207314800782),(922,1414162721943052317),(924,968388282986668167),(926,1135006073687965820),(928,13651113095330338922551),(932,563001634427650090),(933,616564261504849560192244039702),(934,98416425255046),(935,8966135548799832473746),(936,1094498968963571890),(939,1094498968963571893),(1016,133605361377478),(1017,1504246261309063238),(1018,14429085719),(1019,196819561537571),(1020,13893189774),(1021,2629919),(1022,51681073430560),(1023,1117024659184681049),(1024,10551947470165694996502),(1025,86447346669393529881427990),(1026,3449209),(1027,1094503917638443206),(1028,4464634545523806421080),(1029,8486484160886587252763),(1030,2892063),(1031,1711436585998639164),(1032,3383390),(1033,544999332895195192),(1034,73450582456316567458594962),(1035,51682952740896),(1036,1080950781651853342),(1037,3481959),(1039,544992735825428536),(1040,14430126287),(1041,3547423),(1042,3506270),(1043,1080949679992578107),(1044,118210788794503),(1046,1288079525166702606),(1047,837768498281513018),(1048,1053962173532463302),(1050,1396182408629731366),(1051,1441220604195176496),(1053,14430118038),(1054,837771247731761298),(1056,2629947),(1057,4611951761595084128287),(1058,1139543212648366288),(1059,1044962122311065775),(1060,1139547611231568050),(1061,16712106225),(1062,810742502202261534),(1063,3514721),(1064,2892097),(1065,176477925146656),(1066,127008022716551),(1067,119861130018911),(1068,2842939),(1069,2580767),(1070,1134987379708313724),(1071,247613398103490327562007412770),(1073,8523413693779313803398),(1075,9298244509318241452204),(1076,2629943),(1077,1414228693312036890),(1078,2810143),(1079,1040455773166624934),(1080,2547999),(1081,1117010367546572857),(1082,1117010367546597430),(1083,3416445),(1084,1139543212648366256),(1085,9298248997517256466510),(1086,1139547611231699122),(1087,1094504467595583658),(1088,2892111),(1089,3416411),(1090,118211460325518),(1091,139104933011688),(1092,14020966784797604536352),(1093,138548934582331),(1094,1089973374874959933),(1095,1139547611231781052),(1096,8486321992267675230262),(1097,8633787858466026315806),(1099,133602609111123),(1100,132506722033840),(1101,132505111175335),(1102,16175169712),(1103,423355959239426062),(1104,190221619118106),(1105,833263249520951440),(1106,2028448957263792763390713772957730),(1107,3039543),(1108,1445688469694595098),(1110,16616688732438838669006218255830958086),(1111,2028404384168011861222355525255174),(1112,9298275992726473170974),(1114,1058466322848465038),(1115,129207784038539),(1116,1441218404903419936),(1117,1139543212648317098),(1118,720660063086346385),(1119,13651108582383788974135),(1120,1121528814205984944),(1121,1896078671618916402),(1122,11585073225236054728730),(1123,13355960682153647882282),(1124,136905372598448),(1125,132506990731472),(1126,132505110683753),(1127,139104932921525),(1129,1058466323049865370),(1130,1711436585461702716),(1131,127007553347726),(1132,1094495120404332698),(1135,16711614569),(1136,16710967353),(1137,833265998635532440),(1138,127558852731046),(1140,133605361377430),(1141,1058466322915647686),(1142,16712106153),(1143,10551929440923711389721),(1144,123617277192007761833295906),(1145,309513421755047010233657466894),(1146,4612231017210527285304),(1147,6308954144),(1148,51683154083866),(1150,6107578442),(1151,15503859878),(1152,232749654376493142173167042574),(1153,7505387856700126030729720984199195),(1154,13356005721448725102666),(1155,1121528813870252208),(1156,247615514129579597171806781446),(1159,2842718),(1162,86441664356061815668711446),(1163,1040449725517127830),(1164,1292563883072307222),(1165,1657386792527921231),(1166,1441220604195176480),(1168,3468397745861227175958),(1169,3407966),(1171,68727262249054),(1172,118210788769875),(1173,1855551773738893372),(1174,14430027799),(1175,133055538454735),(1177,423370803921633306),(1180,423369154989801494),(1181,14430126215),(1186,1139547611097555113),(1191,51680804995104),(1192,13208413754460270772294),(1193,136904701657257),(1196,1040455772629418119),(1197,136905574195431),(1199,118211594076231),(1200,208923651973180),(1203,1135043461848514770),(1206,986403780672577675),(1208,11437373169657520209951),(1211,1062978719844090062),(1212,67963555842068352477073370509482319890),(1213,12322934004626561294410),(1214,127008023134415),(1215,1121528814205984976),(1217,6107627552),(1218,12507189738243388162054),(1223,132506655146199),(1224,136904768422005),(1227,277331515939669829996165742653),(1228,277330306866276245182980882466),(1232,252563344687434976083396608006),(1234,16711614581),(1235,16711065657),(1237,133055538454726),(1238,7383693401798483610300883088785451),(1241,12765628835850292445263),(1242,6308888608),(1243,9335137998015014060238),(1245,118211594150041),(1246,118210789040281),(1250,175925887434777),(1251,62128715849760),(1252,454634856505791657618867499523742844371010),(1253,133056410894551),(1254,16175169735),(1259,15503909014),(1260,8966180598543021719758),(1261,8560329705972183711912),(1267,1135044011537342695),(1271,1441220604195110944),(1274,1139547610493149365),(1276,247605539200120032794440384522),(1277,522480785271013458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119603f807b0ba5 0x13ea40ec34b0935 0x149c2f344fb8762 0x3400781829057) (w 0x3c0be48338012 0x17462d085d082fb 0x2e241cc4710a6d 0xefc49d40b980fe)) (q (w 0x21861af896c907f 0x17b2432c9610a81 0xcf42a148958296 0x102444b854c867b) (w 0x22ae18986fa912f 0x14e38480530e09 0x2362459c22704e5 0x5fa028c05100aa))) (q (q (w 0x1c72468c00f0012 0x1c76007800d0012 0x276a46dc1050dbd 0x147c29f48dd88fe) (w 0x236e08988da91cf 0x23ee06980c30d7d 0x1e435d83ff11ed 0x42408986cc9217)) (q (w 0x1ae4062875e8213 0xe9427748fb91f6 0x244619b87f0921b 0x54a489c0d304e9) (w 0x5641804153820a 0x93c0c2491f8516 0x3aa127c4550356 0x2c00282a10536)))) (q (q (q (w 0x2496146894e8537 0x24c615082a30e39 0x23c249ac31306f9 0xe6432c48f185aa) (w 0x24de1af84a68cb3 0x6620d0c1a112b1 0x7040a6493b803a 0x24f603b813a829b)) (q (w 0x24fe2b185a90331 0x156a4a0c643092d 0x11fc29f4943821e 0xa0c2a088728a7f) (w 0x12f62cf84bc928f 0x1a1a2cfc2a10a81 0x15624a4c4ab1282 0x58439445f18be2))) (q (q (w 0x1e43a4494b884a 0xb2c4a586fc8e93 0xb2c439894a929b 0x1e4341494f8dfa) (w 0xa0c2a0850d0596 0x150a4a6c94f129a 0x25343ba494f88fe 0x25561e3850a929b)) (q (w 0x225a4a6c2f31299 0x10e244bc8771106 0x4744694957873a 0x2576067855a92b3) (w 0x98a4b0c1c103f9 0x16624b1c4250226 0x21e24b2c2e505ce 0x24943db49698906))))) (q (q (q (q (w 0x6fc0dd88e712d7 0x6fe0ff87b912ca 0x2ec13282a112d5 0x83c10985990a46) (w 0x169c439426583fe 0xe7442983050506 0x7fc0df82650f66 0x6fe4a687b90ebe)) (q (w 0x844019832b0b31 0x249434f87b7041a 0x7fc20b8857037e 0x9964a687b90ebe) (w 0xb14291c3991129 0x24944a589b507f6 0x1edc439850d1026 0x1ebc3c4888f0aae))) (q (q (w 0x24e22ccc75f0e3e 0x6fc34f47b7855a 0x6fe132817300f2 0x242132c05f12c1) (w 0x2b407b48538066 0x4cc01a8509078e 0x259420b8553025e 0x14241d488f8806b)) (q (w 0x22742cc87b2825f 0x215c089812f0aa2 0x6fc01a84170f5a 0x25343dc86fd0eea) (w 0x4be28f88ec806b 0x10dc1d488490469 0x164444186230812 0x215c08988010b26)))) (q (q (q (w 0xd447d84170f5a 0x25343dc86fd0eea 0xf441b685e2806b 0x10dc06480cf0072) (w 0x504096812b0872 0x16442c6884f122a 0x4142ea85d70bba 0x4ac4a383008257)) (q (w 0x1c7c3d7878900f2 0x6fe16486fd0ebe 0x1ebc3c480790255 0x147c43983010e3e) (w 0x25343dc875f037e 0xd436e82c90dfa 0xf3428d40358eea 0x6fe2d485628257))) (q (q (w 0x87411380350f69 0x54a01ac75f0eea 0x178a0a9c1050cf6 0xfc11ac3cb06ce) (w 0x10dc21c80c9019e 0x200421580750812 0x17342b8861f109e 0x105c3d68113056e)) (q (w 0x1c7c3d7878900f2 0x414454436d8dfa 0x33c01c855a87a3 0x41448a81410192) (w 0x15c409681e10ac6 0xa1415b85cd0b1e 0x1e2418183010512 0x4143af871f0f5e)))))) (q (q (q (q (q (w 0x1d7c1b686dd07a2 0x8d201cc0790dfa 0x10e406480cf007a 0xaec03a8409086e) (w 0x1864427813f0282 0x17542ee85910b92 0x216403a412d8226 0x156c01e803f0576)) (q (w 0x4fc0a080c9019e 0xebc20041e18226 0x220c3118409086e 0x1ed40f085930b22) (w 0x158c0c285ef0b4e 0xa0c439828d0512 0x1d7c38f87af0f12 0x214a11ac11301de))) (q (q (w 0x1a7c3d98173074e 0x17c2b18205040e 0x1ebc3c4814103c2 0x7860ff81130e3e) (w 0x1f4102834b073d 0x16cc0c2814b0c02 0xd9c2f585ed0b46 0x10dc21c80450796)) (q (w 0x188c15d80750812 0x164c2c885cb1106 0x4b411a830503c2 0x1b7420b87ad0226) (w 0xe416382c9058a 0x1d7c38f87af0f12 0x229201cc0790dfa 0x9bc21b82c70796)))) (q (q (q (w 0xa4c18283670812 0x220c2b68623123e 0x16542c8812d04c6 0x44c400864d0b26) (w 0x1ebc3c484170f5a 0x54a022c28b0e3e 0x23ec02286dd0592 0xd403c80390d7e)) (q (w 0x25343dc875f0eea 0xbcc37e81610dfa 0x12242ae889c806b 0x11623e845c8073) (w 0x158c096c10b1285 0x54e064895c8297 0x140201ac0350e8d 0x1104095c4fd0256))) (q (q (w 0x158c2b585a50cd2 0x8d647f88ca83c3 0x614220851309f9 0x2cc11f426f8c62) (w 0xdb626184ec8527 0x4521d7c8fb0df9 0x225a08ac56b079e 0xbbc01a43d18226)) (q (w 0x22dc3fc44018e8e 0x44c43583d08883 0x11f61d388c887a3 0x96e12f825b0aad) (w 0x3ea2a9c43f0a01 0xe9c46540fb8066 0x14ec1e784788abb 0xda426044798a6e))))) (q (q (q (q (w 0x12041d384ee86d3 0x248c320849a8b33 0x18fc02245a3887e 0x1bf417987468b4b) (w 0xa3436a45a982c2 0x8c62dd82308bdf 0x4622ddc06504fd 0xf8a08cc5610b0e)) (q (w 0x8c22b0c3070616 0xc12118c179013e 0x18061448587840a 0x186606989190a39) (w 0x91c16ec5d105b9 0x18c614285628ba3 0x19ee03380690231 0x11aa247c48f0a85))) (q (q (w 0xfc435c469f890e 0x31c35843f18ca2 0x234235fc3d311f6 0x14942cf46dd801a) (w 0x187c1eb84088b3f 0x85c10c839687af 0x20941eb859a8dfb 0xa3434c43d791ee)) (q (w 0x11bc160471f8d5a 0x109c314891a8583 0xe4c1ab84268c53 0x1d1e2ad864486af) (w 0x1ca21ebc11307ad 0x1ca638586f5051a 0x1d7e3d680d30ec1 0x15242a6836b132d)))) (q (q (q (w 0x214e15088328f5b 0x26d444183670815 0xe3404948579246 0x65e161819690b3) (w 0x13ba435c1130eb1 0x160406b44838906 0x131c173888e81af 0x21ce05d80f88b03)) (q (w 0x225610c848d1219 0x19fa44bc05b0119 0x109c3b448a5844e 0x102c0e384089153) (w 0xa842908540838f 0xa341fa853a8817 0x232e1898460916f 0x1baa468c03d0acd))) (q (q (w 0xa343d445ef8bde 0xb9441748e78eba 0x3c30b48ff85ce 0x1b6a48cc00d0012) (w 0xec4280494382ce 0x59c3794947844e 0x7ce02e81f2929b 0x1b721d6c3ad0bc5)) (q (w 0xfe436b41e783ce 0x20e43c143f98efa 0x255241cc77b0efe 0x10ac3864955872e) (w 0x55c48a495d8f0a 0x25ae0b586c692cb 0x25b60b0816b0d61 0x2556007883312a9))))))) (q (q (q (q (q (q (w 0x3c00680090e49 0x1af41ff87a892df 0x25ce1ff87828d7b 0xffe36583ff0fdd) (w 0x1ffa4b9c9730d75 0x10dc21c86bd0726 0x57c0b486b08d7b 0x1a440ad868c82d3)) (q (w 0xd64324416982d2 0x25d61cb887c8c93 0x20020e8c4c303a1 0x205a4c0c38310da) (w 0x25743e349878726 0x1e1408987c692bb 0x34004817c9313 0x5f6238881e8013))) (q (q (w 0x1eca4c5c4ab124d 0x1b9a4c6c6c707ee 0x1dd2347c68f073a 0x1e0a1fbc6bb07ee) (w 0x20423249939216 0x93e0ba824e8103 0x23fa232c2670d7d 0x10b449a42e385c6)) (q (w 0x181e20f8606885b 0x255a35fc42512c9 0x114423d48ff883e 0x20ae0c6882a88f7) (w 0x13fa49ac17713f1 0x114c25e442f885e 0x98e2128262897b 0xf42212c1791159)))) (q (q (q (w 0x10a427143d1883e 0x13fe10b847c89c7 0x71a20fc41f0d05 0xe5421641c78852) (w 0x1a0e0f586dc8853 0x10b2455c8ab0e05 0x15843c4442d8bfa 0x1dd61fa8774915b)) (q (w 0x24b23dcc3f50f71 0x8ec2a449578622 0x1dd63ba87828a93 0x7a4b2c16b0d75) (w 0x1bc18e499585de 0x73e0e78936863b 0x1b3249bc173026d 0x1bea0b3c16702c2))) (q (q (w 0x584381499782c2 0x26760b085d29337 0x23424cfc0330119 0x1baa468c185002e) (w 0x187c16b49a3882e 0xbbc3aa42d7904a 0x166c05f82d68eab 0x5e40bd850085af)) (q (w 0x13602a804c9353 0xfaa2a9c3b10aa5 0xa5c2c349af8792 0x22ec0f4882a8b0f) (w 0x22ec38841d183a2 0x60c0bf81870302 0x61e0eb822e8303 0x7a0f4c2970415))))) (q (q (q (q (w 0x2c4285422f85e6 0x5ac34640af815e 0xe9418e40b182da 0xeb61da83ac82d7) (w 0x68a1d7c465075d 0xd0444d81f70046 0x8e24084ef08d6 0x141a0d1c3270fe1)) (q (w 0xd062a088ed11c6 0x1ca2346c33707cd 0x941f7471180f2 0x1bc438240298052) (w 0x1022394c6ff0df6 0x1aba204c0790226 0xb2c46a489b80ca 0xb5e08982d691c7))) (q (q (w 0x1bfa4d8c2cb0e21 0x58438249b982c2 0xabe15788d4937f 0x8ba4e0c07911ed) (w 0x2654473422f80f2 0x14844ad49c380f2 0x27461d486f0939f 0x26522e7c0790b9d)) (q (w 0x21dc30749d380f2 0x1e449188f71296 0xe542e184308c1f 0x102439445c380f2) (w 0xa3c0c9827493ab 0x164c2e583d093b7 0x277603c89b487a3 0x1c12230c26908c1)))) (q (q (q (w 0xe4c3e049b39366 0x8a4f0c79d13bf 0x1204193846b0206 0x20a619488288207) (w 0xfac3a780ab0a15 0x27541d489950e9f 0x26d41c681030892 0x8bc15489231106)) (q (w 0x3843a7499580f2 0x27544f1c3a907d6 0x25b41d381030892 0x243c11782810552) (w 0x11e24cac079132a 0xc0416382c50d2a 0x3f4070876093cb 0xcc4f28283051a))) (q (q (w 0x1a8433387bd02e6 0xe3c1ca85eb0206 0x19b436083fb071a 0x204447b89b50bbe) (w 0x1e2c2a284f30ab2 0x1e43e287230f76 0x26543ce89b90207 0x1a8620d822f0832)) (q (w 0xdc407084490e9d 0x1af44ea83a907d6 0x248c4128883109e 0x26ca35ec0790552) (w 0xea448780790812 0x25b21b8c07906e2 0x248c44189d513c6 0xdc422480790552)))))) (q (q (q (q (q (w 0x1a8411786bd132e 0x1f044dc89c686e3 0x8bc35083710f3a 0x8542cc437180f2) (w 0x2dc06d80f68813 0xbcc17888628d43 0xd1a178c44710aa 0x130c0e48319032e)) (q (w 0x1e416b419780f2 0x1bec1c9870685af 0x26d40cb82d70d7b 0x40c4ef419780f2) (w 0x158a081c079136a 0x40c3ce46c1852a 0x106c1178419032e 0x8bc0b3410386e2))) (q (q (w 0x3fc05848558206 0x20cc0dd81bd0432 0xd1c172813305ce 0x130c4bb81c90632) (w 0xcc17440b182a2 0x201c0dc827b072e 0x1544283828112da 0xbc4193846d098e)) (q (w 0x4ce0a889d9088e 0x22c014806d1339 0x7c2868557026a 0x12a40ff82fd0a6e) (w 0x193c336891b09c2 0x1c1c35e881108e2 0xa044cb81610e16 0x5444b686a11336)))) (q (q (q (w 0xa044b6803300f2 0x21540588133045e 0xa620c83710206 0xcd428383c30d15) (w 0xaa424283810892 0xa428f853d0b4e 0x1edc3b0408b8832 0x18b42ef82ef0602)) (q (w 0xe4c213801f04c6 0x65c3ce87c10dfe 0x7e03c80bf0506 0xa7c1a485811065) (w 0x8bc00f896d0542 0x22c20d84890702 0x147c29e88ed0b4e 0x72200fc4190052))) (q (q (w 0xba2014c4c3068e 0x25aa045c23f107a 0xea44af40b18726 0x4d61fd860a8207) (w 0x242a0cbc19b0d3d 0x109c3bf419b92ca 0x10dc1c781348373 0x26ec37b81610872)) (q (w 0x188c30f84e30142 0x2044412819b0752 0x1de41e987830de2 0x4d603c87730efa) (w 0x1df422489d10a09 0x13cc09a851f004e 0x7c3b987770832 0x1dfc2378628804f))))) (q (q (q (q (w 0x12e42548133100e 0x7c3b989d9064e 0x84c17141338832 0xa6014831905ea) (w 0xc0441c825305b9 0x80c10385df100a 0x109c1ab862d0c4e 0x584014877f08e2)) (q (w 0x1dcc38b85450dee 0x1e0c3ac828d0ef2 0x1064117877b0252 0x7c013841b0266) (w 0x2594314877e8053 0xa8423784890952 0x20cc2d3853d04b6 0x147c20d858111da))) (q (q (w 0x1dcc01380290692 0x7e35a8419003e 0x1c2a013c2eb0e89 0x58437a402982c2) (w 0x4d603c88f88267 0x25d20cdc3150e09 0x274c00f41bd9066 0x72643d87a8803f)) (q (w 0x7fc02f819103f9 0x171c182814304ea 0x9ee03c85df1046 0x4fa14fc0790cdd) (w 0x1e40a1413f80f2 0xaa603c83dc8287 0x10da171c0790875 0x1e40a042f180f2)))) (q (q (q (w 0x51603c81448283 0x10e217ec079080d 0x1e421a431580f2 0xd5e03c83e0868f) (w 0x10321b8c07907c5 0x1e4299439780f2 0xdee03c837a87bb 0xdfa1bec07906f9)) (q (w 0x1e444f437f80f2 0xf8e03c890087c3 0x23d2203c07911e5 0x1e448a440d80f2) (w 0x106e03c89388833 0x204a21ac0791021 0x1e42ac443780f2 0x10ee03c86848873))) (q (q (w 0x2092271c0791245 0x1e4343453380f2 0x156603c89788aaf 0x166a305c0791265) (w 0x1e44e4459b80f2 0x18a603c88168c4f 0x27ea119c0790465 0x1e40e6466f80f2)) (q (w 0x1a1603c86f2839b 0x249a343c0791011 0x1e433f468b80f2 0x1a7e03c89248cff) (w 0x1ff2379c0791291 0x1e42d147b780f2 0xf5e03c83d68b47 0x17c23fec07910ad)))))))) (q (q (q (q (q (q (q (w 0x1e42b045f180f2 0x201e03c894c8ac3 0x5f2404c0791149 0x1e44c5417d80f2) (w 0x204e03c881e9023 0x261a40bc0791159 0x1e4198481f80f2 0x1e603c89208663)) (q (w 0x1bd2412c61306ad 0x18821d7c8fb075e 0x21b41b8483d841e 0x215e1a182fc90ab) (w 0x11ea431c0650285 0x79627084df03ca 0xdf223dc1fd0c41 0x203418a44e192ae))) (q (q (w 0x21b63fa8396901b 0x21ee38482f30ea5 0xa9244fc3fd0bd9 0x1fec0a042a584be) (w 0x180a0b2c10502ca 0x188c18a460386b6 0xe3c18a47fb8732 0x22b60828140914b)) (q (w 0xc52479c3c1122d 0x7bc48348819102 0x25c09f41ef92fe 0x21ea04bc0c101e2) (w 0x213c1a340c182c2 0x10e243dc3f50a66 0x23de0a288f59046 0x138a44bc06f112d)))) (q (q (q (w 0x15b448948f990ee 0xd941c545958b2a 0x24061d8813491f7 0xdc2485c3b1072d) (w 0xa7438540dd81ba 0x24561098620921f 0x130230dc61b072d 0xa8436e44c18e8e)) (q (w 0x89c3bf46dd8546 0x89c08986188e8f 0xd461a88542922f 0x18820fcc1f90c41) (w 0x70c2604921842a 0x67c31044c1838a 0x211c310419f88da 0x211e19a853c88db))) (q (q (w 0x11f2491c83d1139 0x2514226447d842a 0x2496245888712a6 0x1324460820f0e89) (w 0x256c29289250e3a 0x7bc41983248e3b 0x2494292871d0742 0x10d425a471d92b6)) (q (w 0x249641e84ec896b 0x17522bac4890ae9 0x24ce1808927886a 0x1dca2bac3a10ae9) (w 0xbbc3a24027804e 0xfb43cd47458aea 0x106c18880bf07b6 0x1504237828308b6))))) (q (q (q (q (w 0xea421d86350a7a 0x89c27e85010a1a 0x1d7421d865d0f42 0x9c2ba871d0e8a) (w 0x2772013c5750f4e 0xb3c4a183db871a 0xb8411f42cf882e 0x167c49880b30bce)) (q (w 0x147c1a085050a0e 0x8fe2ba87450b4e 0x8fc3d3843f004d 0x15d43d084910892) (w 0xb3c1b040278e3a 0x130c45d84a100aa 0x9e2ba80270f46 0x1c7401383790895))) (q (q (w 0x15619b8466804f 0x138a11fc61306e1 0x5ec24d414f829e 0xec437842cf82ee) (w 0x5141bb837085c3 0xe942764145872e 0xd8601280f68683 0x150a01ac6b50069)) (q (w 0x155a152c53d054a 0x10d449543718c86 0xde61d188d686ef 0x15921f6c39d0629) (w 0x9c413a82470136 0x80c2ef85c70602 0x119e25a8439040e 0x132a283c2470ac9)))) (q (q (q (w 0x26620c6c18d0a4a 0x9a4022453d8362 0xec41a583968a83 0x179e3b0875d0ece) (w 0x178a378c8f90a9d 0x1d404e83cb007e 0x5c30f87fd0c0e 0x166c29985710282)) (q (w 0x22ba2f1c9c1020a 0xae401e80170386 0x14cc2b8859b0282 0x17b2303c4e30b96) (w 0x2094299471d87e6 0x22ba3cdc3130e8b 0x6bc00a81df04a2 0x3cc182809701e2))) (q (q (w 0xb2c37840158286 0x3c6287868a812f 0xc0410082050d81 0x242415440f38606) (w 0x9461cd8720835f 0xc02154c1550da1 0x3a430b4015802a 0xdc424d40e581ca)) (q (w 0xd5c3af86fe81d3 0xa343c14371880a 0x1f04089877e880b 0x1b06113860a8d17) (w 0x1bc645988691239 0xc2418684950f21 0x22161d18884904b 0x206c2ab48af80ee)))))) (q (q (q (q (q (w 0x2004089886c91af 0x7ac24f81d290db 0x1fb2026c1fd009a 0x4ec3ef841711c6) (w 0xeac08287c30dd2 0xbcc3b587090a3a 0x1ed20e9c0c105de 0x1c2406082d707ae)) (q (w 0x1fb420b87c3045e 0x1edc3c0888d0596 0xe8c0e941eb8182 0x74e45780770f6a) (w 0x208c0e984270f4d 0x10d421c86230cee 0x8243a986ab0182 0x1320e9c78103d6))) (q (q (w 0xd041c38389005e 0xbbc10a8077121a 0x1f94310802f874a 0x52c0a0404d83a6) (w 0xa1414482c70297 0x12d43db8823019e 0x180a0f5c43907c2 0xfac31e87f90782)) (q (w 0x34c21587b50f86 0x10e41f08823017e 0x7f611787090182 0x54c15b82c50ac5) (w 0x4b4318449f827a 0x109424f859b0836 0x1eda212c4390ae6 0x18042128201058e)))) (q (q (q (w 0x18403184350baa 0x1ccc3e7879503fa 0x7f611787090182 0x208c067812d0281) (w 0xb142b1843907c2 0x1e5418283010402 0x8bc38487330f9e 0x52a24fc0c10c02)) (q (w 0x7ac41180cf0402 0x1e54142843907c2 0x1c2406087330f9e 0x304300849f045e) (w 0x17c49382ef0ed6 0x1884177876b03fa 0x13602686ab0f02 0x1ed20a5c9271239))) (q (q (w 0x19d20fec3ab10da 0x130c4e683190902 0xc6224fc8bb0896 0x127e24f860383ea) (w 0xa0c14688650fd5 0x3042ea8677123a 0xc9c01146318596 0x10d431846759076)) (q (w 0xbbc3b5849f0fda 0x109224fc6210fca 0xb1c144806700d2 0x1754181830503d6) (w 0xd2c0fe41eb886a 0x7f611787090182 0x6b413882ab0601 0xa3415446318352))))) (q (q (q (q (w 0xe420b87eb0dd2 0x7f43e180970fda 0x7ac0ff889d0952 0x187c3a982ef0ed6) (w 0x10e429985d51046 0x1e9c24f87df086a 0x1e540e987e5009a 0x1c2406087330f9e)) (q (w 0x110201cc781045e 0x16cc03e404d86b2 0x3060b988bc80fb 0x74e069885504fd) (w 0x10aa0fec21f0f7d 0x274c3b6421f91ea 0x72e0e586208883 0xe2224fc9d30eb1))) (q (q (w 0xfd417845b380ee 0x1ba610a84ee8d57 0x59a384c07f0c41 0x147c2824733882e) (w 0x170e0af85c28a0b 0xfaa2d8c1770b61 0x5540b2476b8166 0x14f6228853c82cb)) (q (w 0xeb21b8c3d306e1 0x5dc26043ad8616 0x16442ea83028983 0x2ac3b547818286) (w 0x1e5614686f48ed7 0x7a3d3c8510d55 0xe8c39c47b58ff2 0x1f0e44d870c8e73)))) (q (q (q (w 0xf4616583d11059 0x1bec3ce81130ee5 0x57c1ca89dc8fbf 0x1fae3ca870a8fcb) (w 0x1f9a202c4050eb1 0x247242ac769051a 0x21b63e28865851a 0x1a4638382090d21)) (q (w 0x2d2446c2090f6d 0xb6c3c2489b81b6 0x1892445c88b0dae 0x1a0c253462586ce) (w 0x89c3f646838942 0xae615c82bb0596 0xaee3b280d30e05 0x25b2153c2a70c41))) (q (q (w 0x2c41a347ed845e 0xd7c0d940b185e2 0xd1e1c9877e8367 0x10620dbc521036d) (w 0x78c2b1452181a6 0xc040d6854f0cd6 0x75c2d848af8606 0xadc15a80410b63)) (q (w 0xfd441f8400917b 0x834108884c91c7 0x2426177876891eb 0x1f82486c2f30e0d) (w 0x3da45cc7671172 0x1b5a07bc0fd04ba 0x236c3bb81070212 0x41e16486da81fb))))))) (q (q (q (q (q (q (w 0x15c43ae84310d31 0x4262cd853301a6 0x6f212ec86b0ec1 0x84c4b4412f825e) (w 0x1c1c0aa86e6837b 0xc5412682f082ab 0x175431183030602 0xb242c985910b1a)) (q (w 0x21ae46c801e8b1b 0xd9e1b3836b0929 0x2ba46dc3a11191 0x19444e240af888e) (w 0x10fc3bd46518d92 0x22443b346c98efa 0x19421685969123 0x1882216c863072a))) (q (q (w 0x17fc1bf41fb83f6 0x24ae0368620924f 0x1882498c07b0c41 0xd74344493980ee) (w 0x251608983969287 0x1eec3e784fb0f5d 0x1c1227dc455089e 0x1ebe38186ff0aa6)) (q (w 0x18823e7c3a11061 0x2a446946898d12 0x135c04b4831815a 0x74a4a4c5cf13ba) (w 0x15224a6c31100be 0x181a2a4c295052e 0x26c13587630eb6 0x166c102824502ee)))) (q (q (q (w 0x173c49985f10cfe 0x98428442458596 0x20cc0a442618866 0xac31e40098012) (w 0xd42015c86f017a 0x17ec3f940bd8916 0x118c1f341498c46 0x10ce1c688cc86a3)) (q (w 0x1f84231c4ab012d 0x18c096448b8f06 0xe22fdc143027e 0x134324403985d6) (w 0x166c04e8396809b 0xe5e299861f021a 0x10541a1888106f5 0x404406814086f7))) (q (q (w 0xab4139437b86f6 0x10e42e380c30b36 0xe601c87528c0f 0x512324c39313b9) (w 0xdf20a2c3b30196 0xdf640f839307b2 0xece0f7847f00a9 0x1d4e478828d1265)) (q (w 0x77c1fd825310bd 0x201418088130a6e 0x201621a85d50876 0x6142f583fb1381) (w 0x195c2c382010736 0xe2a42fc4350baa 0x22061ac832f00fe 0x166c49982ad0835))))) (q (q (q (q (w 0x8240ae85ce919b 0x194270886292af 0xd261a4803889c3 0xe24afc4a9012d) (w 0x1943ae47518ea2 0x1943d449658d32 0x31c3b449698d5a 0x18e402240c78d8e)) (q (w 0x142e285803892d7 0xada3e7c3390f9d 0xe2166c2cd0446 0x9f401c48499092) (w 0x25d634884b484fb 0x1dfc41381550f6d 0x4d433b84f892f3 0x2227cc4350cfe))) (q (q (w 0x23d24bfc1ef139e 0x20dc37b48f582c2 0x78c25e49878e1a 0x51608681449317) (w 0x26563bf89510ef5 0x6b411382851179 0xe5440688629333 0x15e03680569367)) (q (w 0xe2036c87f0071 0x8dc01c43bf877e 0x14262848038846f 0x1132223c4470071) (w 0x13cc1e4444d89e6 0x147e28f80388793 0xe21e2c3c50071 0x13cc12043c38786)))) (q (q (q (w 0x8f611e80388483 0x112a43fc8d90071 0x13cc294444b89e6 0x23664b380388a53) (w 0xe24b3c4f31355 0x13cc4f344b98972 0x26d627989ca9357 0x24ba3f8c7f10071)) (q (w 0x13d401c492f89e6 0x926124803889eb 0xe240ac8150071 0x1c3c01c47578eae) (w 0x149e27985268e1f 0xe243ec87d0071 0x13cc415483f907e 0x223e44780389057))) (q (q (w 0xe2028c0510071 0x23a401c49119222 0x169e2d3803891d3 0x74231bc6370071) (w 0x60401c41d189e6 0x26be27989ae8303 0xe200fc01f0071 0x160401c474f8e9e)) (q (w 0x68e0d180388b03 0xe20e4c4f30391 0x141401c495592aa 0x221e44380388a0b) (w 0xe23dac7b50071 0x21ac01c412f825e 0x6de0db803890d7 0xe215cc4f30571)))))) (q (q (q (q (q (w 0x6cc01c48e391c6 0xf461e880388367 0xe2057c0af0071 0x13cc27d426184c2) (w 0x13ee4bf803889e7 0xc0a01cc40b0071 0x158c16382b303ae 0x177c144828504d6)) (q (w 0x209c3bf42b38ae6 0x102e21f881c8607 0x24ca4bfc3bf06c5 0x83400649bb8516) (w 0x16fc459400d8422 0x10fc4a0420d8baa 0xb2c2a542118aae 0x1c1c40c84de9283))) (q (q (w 0x2716238872c9033 0x1da24e3c2270835 0xfc48549c9903e 0x4ce33c81329397) (w 0x4cc37a83af00f1 0x4cc0a5876e8cf3 0xa0c25a414b8eb2 0x175c43b854a939f)) (q (w 0x248e264892293a3 0xa024eac38d10f5 0x273432349d9845e 0x244c17686f68c8f) (w 0x18fc2a0812a93bf 0xa242d0856b0cca 0x213c18a4541850a 0xa0c2d349e38bba)))) (q (q (q (w 0x9cc49d827093cb 0x1c6441680809277 0x1bd2416c05f0e4a 0x279e3ac8761043e) (w 0xcc0a8825b05d1 0x1ca60b0872885d3 0xea41d882370a11 0xba426185510e52)) (q (w 0x1a842d484171372 0x25b40a882810066 0x1f3c04484ee846f 0x3dc05481370ff2) (w 0x13242aa8365001e 0xe9c20b800b0986 0x22644a8033016e 0x85c199825b001d))) (q (q (w 0x2254044834109ce 0x2dc14083a702a2 0x24a044c23712da 0x13ba07bc21700ba) (w 0x3c10c8217891a 0xe9c019808901ee 0x59c0a8828112da 0x460af8010801f)) (q (w 0x1cc03883610105 0x24c048813100b6 0x25b41d380331242 0x58400781510502) (w 0xfd40be400f82ce 0x1d4405588e880e3 0x1bf40474073902a 0xe4c1ca87690d32))))) (q (q (q (q (w 0x20c0a483148107 0x1d7402780490266 0x92438a83110676 0xd0c488883f0fe2) (w 0x1d4411e875710fe 0x20fc387408380e6 0x20e0418073024e 0x48c1c682630de9)) (q (w 0x20c408087150096 0x4cc4be844911a6 0x2fc41f8083077e 0x2114454404b91d2) (w 0x21dc31182d10ede 0x106425485930b22 0x1d6437a86d5094a 0x218409181b300a2))) (q (q (w 0x4cc20880a90e2a 0x1d7447480bf107e 0xefc025868d066a 0x19c2b4889e80a3) (w 0xdfc178838f00d2 0x16442fe86230fe6 0xff43d640898b2e 0x19dc18a82f1084e)) (q (w 0x1dbc21a808f8c46 0x1d6420c86d5082e 0x1d8c044873f05d6 0xc44099875b0e26) (w 0x1fc43ae8491017e 0x1ae404a83430096 0x60c07186f501b6 0x1d34284850d0106)))) (q (q (q (w 0x23a4028887f06be 0x1532025c3bf107e 0x1122028c59310ee 0x12c3f88083064e) (w 0xe4c09989dc8097 0x111c26186468107 0x4cc355876c8113 0x14cc427804b006a)) (q (w 0x150c141891c8127 0x177c04984890266 0x20c3b4876f0872 0x147c42540938eb2) (w 0x1a6410a873e8153 0x18a41c6839506da 0x1da404980a910ea 0x20e02581330106))) (q (q (w 0x24e09989c90eb9 0x138a07bc65d0875 0x97c00441239106 0x84c107894f12b6) (w 0x4c61468300824f 0x52621c85df05fd 0x4c2107c8f911a9 0x12ac10842378f4e)) (q (w 0x96e23a8536847b 0xcc212fc8510609 0x2772131c28d07ea 0x82426f42d18a46) (w 0xe8c1c242e9873a 0x44c30d42ff80de 0x8fc29943339002 0xcce1a18332847f))))))))) (q (q (q (q (q (q (q (q (w 0xe2a19ac7b90fdd 0x3b4012802d081e 0x2b41e389d3015a 0xe8c19f8388805b) (w 0x3b601683e5015a 0x4417580790e31 0x2fc040807b0e4a 0x37c0768621015a)) (q (w 0x1ad438c4081805a 0x174c392801100f2 0x37c040838b06ba 0xb41f280ad017e) (w 0x5a44ee408181da 0xb42da838d01da 0x2b44e9808101d6 0x3b64a186208103))) (q (q (w 0x3b40bf8183094d 0x20445a8359004a 0x20601683e5015a 0x942e9899d0285) (w 0xe2c05680bf00be 0xb41f285330ae2 0x3b601683e50d12 0x3b219dc2eb0ee1)) (q (w 0x9447d40ed881e 0x3b41f280ad0ba6 0xe2a012c081005a 0xf941d482fd0686) (w 0x3b4299861f0dfe 0x960128931005a 0x230a19fc28d1199 0x1c6421f843b044e)))) (q (q (q (w 0xc521a0c62f0bee 0x188c02f8389071a 0x9405f843507c2 0xa021aec02d07ca) (w 0xd861ae835f8746 0x1bc17f8049133d 0xb41f283610502 0x544056800501d6)) (q (w 0x5a2002c9d306ba 0x23ea008c01101be 0x2fc00883e100be 0x20407683e5015a) (w 0x460168005004a 0x44310807711f5 0xf9404080ed000a 0x1422002c22f005a))) (q (q (w 0x3d405d852b0116 0xf2400f4011826e 0x14ec2878334804b 0x26141de402d8a6e) (w 0x1e6c11f83cb0142 0x166c01d80690626 0x34c40b406f87c2 0x140a340818f12)) (q (w 0xc5c412408b92fa 0x138c2ff86410fe6 0x124418483070a66 0x14cc03289268143) (w 0xc2418382f30df2 0x188405082150d3a 0xbcc37c40a18f0e 0x1474156830081d7))))) (q (q (q (q (w 0x1e5a076c97102c2 0x3b4141828d129e 0x18542ef88230b8e 0x1be4076c0d30ac2) (w 0x3d635a8771045e 0x28407a808b0f11 0x24744cc89ee8143 0x177c2b980f58596)) (q (w 0x12e411385010cc2 0x1dc4185878d061a 0x4de050879105d6 0x51e26181271181) (w 0xa3418281ff0631 0x7d445f806c82d3 0x5a42ea86810632 0x1e6426181470f2e))) (q (q (w 0xc341758771026e 0x1b605087910616 0x4de185830d117d 0x241c3cb41478ee2) (w 0x2243cc83a710ca 0x8541758771028e 0x1942ef865b0d3a 0x15840e986150c1a)) (q (w 0x584036878901a6 0x2843c8830b060e 0x22c076878880db 0x1b619d806d0f0e) (w 0x28618583091289 0x1d0a036c06d0e85 0x1b437c80ed85e6 0x51e1ac81f080db)))) (q (q (q (w 0x1cc43b883ab0f15 0xc1c0e9805f05d6 0x1cc43c541d38616 0x1be417587710142) (w 0x1dc0af869c83eb 0x208c44181d303ea 0x34c40b86150c1a 0x57e3c482f30df2)) (q (w 0x11bc0e9c6e90d39 0x1fcc22d8065071a 0x18442fe881b06fe 0xc2418380d3102e) (w 0x1b43c78789061a 0x57e0af878701d6 0x1fcc032838d03a5 0x1e2c0a3878706fe))) (q (q (w 0x17f4299861f0142 0x1be418483070aae 0x57c175877105e6 0x235c22d406588de) (w 0x1e3c186830700ca 0x284075406580da 0x4de07b8136828f 0x1943a1415f8ee2)) (q (w 0x74e175874280cb 0x10ec31a88df08b5 0xc34183828d0f2e 0x7d6141806d0f1e) (w 0x116c3f984330929 0x155c31a85fd0c86 0xc3418483070876 0x1943c8806d0f1e)))))) (q (q (q (q (q (w 0x7d40b6830485ff 0x13a40ff84390bbe 0x11bc27383a50d3a 0xc1c21d863508b6) (w 0x155c32184950952 0x1e3c0328791061a 0xbfc3c3830900da 0x1b60b086f880cb)) (q (w 0x9243c581230141 0x48e3a182eb0ee2 0x3aa050c61f0141 0x8fa091c7430246) (w 0x1e2407686f901a6 0x3b618583070246 0x3b4091c1d302bd 0x20604080ea81db))) (q (q (w 0x134c44380970f31 0x116c3f9879708de 0x155c31a85fd12a2 0xc3418483070876) (w 0x1e3c09b80ed0f0e 0xbac3b880650f26 0xf1446940eb8e86 0x105c36c40af815e)) (q (w 0xa3417986f90552 0x135c4ee40ed8e86 0xbcc161806d0f6e 0x12a40768797111e) (w 0x155c2ef8643104a 0x1d0c0e987710872 0x1be2036c0650f26 0xbcc29987710142)))) (q (q (q (w 0x1cc04040a185d6 0x187c30981470f16 0xbac3b884470a66 0x99c3a180eb0246) (w 0x1b4050878a8103 0x155c32189050f32 0xc2409180810f22 0x1d0c0328793061a)) (q (w 0x111c175807280cb 0x194177875a80db 0x4440a040658e86 0x269c20d408180ce) (w 0xe9c27640a1829e 0x8240ae84b481d7 0x116c081850081db 0x48e1ac887e8207))) (q (q (w 0x4de0b6825f07d9 0x51e03282fb05a1 0x1dfa0aec1630da1 0x1fa43b487e710ca) (w 0x43400d89a082bf 0xf842cd823f0076 0x7ca0b1c0650762 0x232c39341d385ce)) (q (w 0xb8a0f9c17502f6 0x21c409f41f587ea 0xe04472413f84e6 0xb461d1831c84bf) (w 0x1da2173c3cb05f9 0xc0c49942fb93a6 0x6b446888ac85fb 0x25e42b8822303ae))))) (q (q (q (q (w 0x166c33f85f105fa 0x1c1c3e6872f0a66 0x55418186e70efe 0x34c2cd42ff80ca) (w 0xbf4135867e860f 0x1da4181877f0b36 0x494080862105de 0x48408e81550e0e)) (q (w 0x39607283ea8243 0xa7a092c22f0e0d 0x1f9c14887e70ffe 0x56c38341558d8e) (w 0x10d404787e882b7 0x12440ad81551092 0x143427a87a506c6 0x36c05586c70a12))) (q (q (w 0x1f3400588e901c6 0x23e03283c50242 0x1da4047898d1381 0x1942fd82508157) (w 0x6ec0f6891881c7 0x244046832b01fe 0x38c35481730066 0xfcc02f8445016e)) (q (w 0xf842cd8571071a 0x1cbc29989dd1382 0x34c383877f0f9a 0x1ecc055822f0e0e) (w 0x1c1a048c769011e 0x38e11780ab82c2 0x105c3f440918122 0x58411b83030596)))) (q (q (q (w 0x23c3d9877f0e0e 0x105c181408f8fce 0x177c3b4815f046e 0x3fe3f386ab0c5a) (w 0x1da4048822f011d 0x18a2047c6b513a6 0x170a048c74506ea 0x1e941798707088a)) (q (w 0x34c4d941558d52 0x5440aa816f0e0e 0x1da43d286a901f2 0x2c3a680a501f6) (w 0x23c1208255000e 0x2963d989d30c42 0x1714427898d0161 0x1da4063828b04e6))) (q (q (w 0x1b1c3d987a5043a 0xfac31082ef014a 0x2cc003800b0e9a 0x93c0ca8566800f) (w 0x194069897104ee 0xbcc3838909014b 0x196c2b6862109fa 0x138c21d81c50386)) (q (w 0x2543eb85a3087e 0x1f743bf821d0e5e 0xd0c3d9808f11a6 0x2c609080b3082a) (w 0x1c1c192816101fd 0x188417987b313a6 0x1c469844d0162 0x1dac04780b30242))))))) (q (q (q (q (q (q (w 0x2c622282fe800f 0x56c14180f90d8d 0x1c1c1f0841b02a2 0x17c20787f88167) (w 0x1dfc11380b2818f 0x34c06380a7011e 0xbcc38382ef0ed2 0xbac1e087b3015a)) (q (w 0x253447540a78c42 0x172c27140ad8e62 0x640b083e08167 0x4b421d856d04ee) (w 0x1cbc14482850ac6 0x1943bf87070f9a 0x1f740e18227138e 0xadc15a877f11a6))) (q (q (w 0x23c11380bf0166 0x105c3f482cb045e 0x2ce3bf8121014e 0xa2c06181590de1) (w 0x2cc05a80b70d8e 0x8bc383877f011e 0x29c20b87e9000e 0x25411780b10242)) (q (w 0xfaa053c2fb011e 0xbac05340b381b6 0x1ad400340a78c42 0x2d61c789dc800f) (w 0x1a404885690e3a 0x1942cd83e1021e 0x1cbc04a8161018f 0x1dfc05387a50f9a)))) (q (q (q (w 0x1c1c3d980d30d6a 0x1afc42d873481f3 0x3e607c82fa81ff 0x3e41e0800b01c9) (w 0xa4413c87e68017 0x1b1c061841b0506 0x30e3b482270e0e 0x30c44d80b70161)) (q (w 0x1dfc09080950016 0xf04003808f0d6a 0x1b42003c22f01f2 0x278c48e400b841a) (w 0x25606d827c811f 0x1dfc3458227027d 0xd2c4d6881c8163 0x1741d1899e8187))) (q (q (w 0xa02ec07702e6 0x1942b3400380ca 0x3e6032856881cb 0x1c82090c0650bd5) (w 0x1942f6415580ca 0x56e032855a82b3 0x15620b7c0650abd 0x19418741bb80ca)) (q (w 0x836032861c83db 0x8ea10ec0650c4d 0x194338423780ca 0x90603285f48477) (w 0x1a52128c0650ca5 0x1940a9427980ca 0x4b6032812c82a7 0x1eb208cc0650231))))) (q (q (q (q (w 0x194118427d80ca 0xa46032867a8463 0x109214fc0650981 0x19400a42f380ca) (w 0x7ae03281ea802b 0x178a17dc0650e39 0x1942bd42ff80ca 0xc2603285228607)) (q (w 0x1632126c0650499 0x1942a4430b80ca 0xc3e03285fa861b 0x217a18bc0651009) (w 0x194037431d80ca 0x1be03d861680cb 0x3f2017c2eb005d 0x941e340fd8272))) (q (q (w 0x55e0ab82fe804b 0x1fe217fc1050be1 0x1a6203dc07b06b6 0x1f82195c76907da) (w 0x1f8c3b3877d10ca 0x9fc1c6880c8677 0x1ec31040ad815a 0x94c0ef853c80f7)) (q (w 0x10dc409894b096a 0x56c0aa435b82c2 0xd8646b872c86bb 0x158a048c09107c1) (w 0x1edc25a82d9052e 0xd8e21a85d50cae 0x243206cc34f01b1 0x1dfc162856302a6)))) (q (q (q (w 0xada1a7c72f0f9a 0x166a1b2c2b50082 0x24da1bac67f04d6 0x1502006c00d0176) (w 0x10fc163881b0cba 0x1edc2ab843b096a 0x1f343ee869f0b9e 0x18c417940bb8e5e)) (q (w 0x87c2ea85c7038a 0xdfe21a84390d82 0x1cbc3e687d70176 0xdfc0f543858fba) (w 0x1f341c2808b0f4a 0x24ca1bfc7dd0e5e 0x33c3e0837f058e 0x1a2c30c84010162))) (q (q (w 0x221a1bfc77f044e 0x56c2b143858702 0x8e1918022871f 0x111c4a383b101b9) (w 0x58437b40dd887a 0xef60b0870c874b 0x1a0a1e2c9d30265 0xe9c10b43c79066)) (q (w 0x14ca109c2130502 0x1da210bc313124e 0x210409843c98e8e 0x14f429b43cb918a) (w 0x1edc2c7824c87cb 0x18144e089dd1296 0x86610c8482849b 0x71e0a08069038d)))))) (q (q (q (q (q (w 0x1a406bc16f01ad 0xff6040842b1002 0x54c4e083fb02a9 0x55629985710102) (w 0x14cc30f8571038d 0xb1c0d4820a838f 0x4c434f8835058a 0x10461e08958881f)) (q (w 0x1066117882912d9 0x11c15a82c30019 0x15cc31080570382 0xe940a882270872) (w 0x59c20c899d00b6 0x36140896d0066 0x38441d892b0119 0x16c0a8800d0266))) (q (q (w 0x21ac140896d0066 0x10644ce811f00f6 0x2dc060400d82ce 0x59c4b6800d01b6) (w 0x105c1de400d8502 0xcdc281404782ce 0x16c0278033011a 0xa040b3896d02a2)) (q (w 0x15e01986a0809f 0x10640a8804f133a 0x34140816712da 0x122c3f7400d845e) (w 0x202417c89c6809f 0xcdc01283e680b7 0x36c1f74025801a 0x8bc4b68337004a)))) (q (q (q (w 0x94117835e804b 0x23600283e6804b 0x2672060c02f0c41 0x59c01988970d42) (w 0x94140841902a2 0x47e117896d045e 0x112c07884a912ed 0x34014811f077a)) (q (w 0x89c1e24337845e 0x196c4df843f09fa 0xcdc014850f09c6 0x8bc1d2899b077a) (w 0x14442b58158866f 0x89c0da84fd0a26 0x254418889bd0266 0x1fdc21f84ad095e))) (q (q (w 0x114c21d863508e2 0xd7e21f834b092a 0x26fc4bb84a91235 0x26e4225847106be) (w 0x190421a864f0052 0x265c4cd84e30cb6 0x8bc08f87ed074a 0x3c11780ab001a)) (q (w 0x47c00f822f066e 0xcc44b411f801a 0xa040b3896d02a2 0xcdc04a899c866f) (w 0xcde4b68419003e 0x38414189c70265 0xce44d78543017e 0xcdc01989670d42))))) (q (q (q (q (w 0x5444b6828102ce 0x8bc01283a5001a 0x26d400f4025823e 0x36012800d0116) (w 0x32012c8f50c41 0x4842f9400d8d6a 0x14d428a86590482 0x193c336828f050e)) (q (w 0x138c21a881310ee 0x8bc4df40e187ea 0x166c3fa8134823f 0x1f6072807c826b) (w 0x188c03c88a502a9 0x3e417d4241886a 0xcde0348250850f 0x204a1afc0bf11d1))) (q (q (w 0x1f72160c6290582 0x14dc23784d909de 0x1f5220cc38d03fe 0x20d427b845d131e) (w 0x18d421c85c7089a 0x14bc1fa87b10876 0xc5c1cd820a884b 0x51c3ee84250352)) (q (w 0x277420c852f0a26 0xfec45c893303be 0x175413387cb0e56 0xc5e29684350cda) (w 0x106600c801b0465 0x106020804301d1 0x6ea212c22704ed 0x221a0ddc0cb07b2)))) (q (q (q (w 0x65c31043d9890a 0x1c8c03287bc832f 0x10ce16589ba8857 0x50223ac38d0bb1) (w 0x44400a40418082 0x208c2c2828b11de 0x1d6438b87790bbe 0x3141c189810c2a)) (q (w 0x15c42ea80148707 0x17142df810f0b06 0xa2c11388b3027e 0x1c8c3dd87610eee) (w 0x16b200ac0c50706 0x1dda062c19901ca 0x26621c1c2270762 0x122e459848385ee))) (q (q (w 0x5bc033810f11ed 0x9dc14781990b56 0x10e42e382271166 0xa861508872851f) (w 0x56c0c282c701e5 0x161c0a180d101ca 0x43c31685df1046 0xe5432a82e30216)) (q (w 0x1c4c3b189650d32 0x34c21240f38eba 0x1d942dd86a4884b 0x1a644b28428891b) (w 0x10b435180c68853 0x7cc246842901a6 0x42c2b885ff0c6a 0x42608485330876)))))))) (q (q (q (q (q (q (q (w 0x1c2c3f583310e0d 0xfb61f683028853 0xbec06580d101f1 0x10b64e081630ffa) (w 0x18e2246c28301d9 0x175407a44ab82b6 0x3d627185cb086a 0x1f1c3b783ab0f09)) (q (w 0x87a175c2eb095b 0x1d6412e842d1396 0x196c4d485330c3e 0x58a216c3b109c6) (w 0x13cc4d4842d01a6 0xd41d884e30cb6 0x10b643a809282c7 0x2702260c51d0bcd))) (q (q (w 0x11c407044c987ea 0x134e23183bc81c3 0x3aa26bc9490e19 0x3cc3b640eb842a) (w 0x3ce200875910ea 0x1e0c38584070d59 0x1d9c2318768880f 0xcc42c44df8eb2)) (q (w 0x1d72019c173062a 0x1ea2041c0d30106 0x24ea273c4270d56 0x6ec17d41bf837e) (w 0x13b62ca827e8377 0x18ca277c9b10e19 0x1d82221c44301f2 0x1c4c3ac86d502ae)))) (q (q (q (w 0xdcc45041578ec6 0xa640ae44f793ba 0x15c427b814082bb 0x138c29988830533) (w 0x149c0c5821a89ef 0x20ac18c82df0aba 0x1a41ae418b8986 0x55416083e107f6)) (q (w 0x10143c184b503fe 0x97445287790e2e 0x2044278113021a 0x1d6210dc5330ae2) (w 0x22943bc878302aa 0x14ca0aac533109e 0x89c20742998532 0xf9616c83e486bb))) (q (q (w 0x220c177821b0531 0x21ea281c62109c6 0x34c47b88a106e6 0x138c44181130266) (w 0x342d481390052 0x140c1d2862105de 0x275c3af41338272 0x1d8414688cd017e)) (q (w 0x26e43e2877713a6 0x2312099c1330272 0xdce3b687ef0596 0xf2a281c7630b61) (w 0x275c20045098596 0xbca288c0bf01a6 0x33c16381a9038a 0xf2c34f86c105da))))) (q (q (q (q (w 0x1d744738079043e 0x1dcc3ef87a90f46 0x171c09c879f0e36 0x21943d545158872) (w 0x148e3b987a90eba 0x1e0c202840d0f09 0x62c0fb82348a4f 0x10020c5c4c30632)) (q (w 0x233405f80d30cea 0x1dcc4e9875d11ce 0x91c11841f78266 0x166c20d806100c6) (w 0x8a11ac93307c2 0x8e0fb89d30742 0x1d7a0fbc3d70801 0x4e44cb452b8116))) (q (q (w 0x6761a1819c8a6b 0xa0409980c10a69 0x158a011c0230272 0xf4103813382a6) (w 0x87c03c82c7058a 0x89c33f860b03d6 0x1f4439b876d0fce 0x44c27b45358226)) (q (w 0x1e7432487c089ef 0x8241ce83dc8a77 0x14f6045877487bb 0x15263c184050661) (w 0x9043b4453d8a7a 0x1cbc3bf87a513a6 0x8c3f387c10f9a 0x144403c45518c92)))) (q (q (q (w 0x274c2a8875d0ee6 0x1dfa288c0230a76 0x274c28880230a7a 0x14f62b582fa8047) (w 0x8c288808b03ed 0x1be03f806e8047 0x233203fc2630801 0x1f143b0828d0a56)) (q (w 0x14444e980230eee 0x1f943b9402382c2 0x1f9438f45118d36 0x274c295c4b511ce) (w 0x1546261889d03fe 0x22942bb81db00b1 0x213c0a982b5010e 0x177408785c90afe))) (q (q (w 0x101c3c085d50bb6 0xe540b282cb13de 0x1ab44b487ef044e 0x16609c87370eda) (w 0x21e2e7869f0edd 0x21c3d4405980b2 0x54c187405980b2 0x17342b1857103b7)) (q (w 0x8141008483050a 0x210c067807c8aab 0x43c08585550de2 0x1fbc1138201080e) (w 0x1cdc3b686ad12d2 0x1382203c1390fa2 0x10e429988230bfe 0x9bc453893a89c3)))))) (q (q (q (q (q (w 0xf0442e426f8b5a 0x39401b817107d6 0x2fc06480cf04de 0x81421783e30802) (w 0x1abc113828d0402 0x115c3b7873b0fa6 0x21d414a84f082e3 0x218c05f89d701e6)) (q (w 0xb2c4e9869900a2 0xeda028c50f0a22 0xb2c2878051051a 0x164203802302e2) (w 0x12444e985110aa2 0x142409e86f080a3 0x1444b287c3051a 0x154402c84070272))) (q (q (w 0x14624889d30a22 0x1e7c3ae80f50f55 0x14444e9849100a2 0x143c1db40518aa2) (w 0x130c2ae40598596 0x5c634f878281e7 0x24cc33682d507c9 0x143c2028717086a)) (q (w 0x3cc0b887830f0a 0x274c26884570eb2 0x124407a417180a2 0x8163b687ef0fa2) (w 0xa562eb8877101d 0x6b410581e306ed 0xa5432b89ef123a 0x1c4c3b782cb0a1e)))) (q (q (q (w 0x97c20042958ec6 0x22cc4b88191017e 0xc142ea85bf106a 0x10e21bbc28d044e) (w 0x82c0d482ed0b8e 0x21426882c7058a 0xf8e3e9873b051a 0x6a40eb80e504dd)) (q (w 0x20d445982b5003a 0x4c42ea85bf0b92 0x115c087810b07c6 0x1cec14682270922) (w 0x19c03e426f8fa6 0x15c42e581410572 0x6a417685c50b82 0xb1406480cf0416))) (q (q (w 0x9bc1e5813f058e 0x124439d87d306ee 0xa34113808509a2 0x81414a828d00b2) (w 0x144042817101e6 0xeda09fc4d113a6 0x7243d582058596 0x5c4079813f11ce)) (q (w 0x1dca028c9d300a2 0x144079c77f0c92 0x7841628932827f 0x81c2b9865b0906) (w 0x7ac21c84e30406 0x1cdc3b687e7044e 0x105c22241718fa2 0x105c41341c98272))))) (q (q (q (q (w 0x8c3b481c90796 0x115c248854502e2 0x4fc02889d30c92 0x72620b86da82e3) (w 0x9be11385c90e6a 0x17540988417020d 0x1884177875d04de 0x4fc01181710f52)) (q (w 0x1db407a87ee82e3 0x1643f4426f8fa2 0x166248826f10aa 0x14c4389830d0edd) (w 0xb140df4295851a 0x24cc113873b0fa6 0x81c14a814b123a 0x175433b85c70406))) (q (q (w 0x10d421c808707f6 0x274c1378059103e 0x4fc028849108ae 0x3d43ae405182e2) (w 0x1e7c3d5862105de 0x4fc248817100a2 0xb1410381be80a3 0x10141ad4059858e)) (q (w 0x134425c877513a6 0x1e0c38b805108ae 0xbbc0368672827f 0x4fc3bf83930c42) (w 0xbea036c0510046 0x1a43118251114a 0xf8404884350b36 0x5c63e88737027f)))) (q (q (q (w 0x5c4048c3f50121 0x12e420089d30106 0x5c603680510046 0x81c033806905e5) (w 0xa560f583e10406 0x1f4439b876d0fce 0x1cc20080830122 0x111c011817113a6)) (q (w 0x2472036c06d00a2 0x1eac20089c30f4e 0x1ea43b980890972 0x1d74039807e8113) (w 0x1ea404487a513a6 0x8c028844700da 0x17c1d480ac80a3 0x1bac08e8731082a))) (q (q (w 0x22c20080d301fe 0x89c31080b90c56 0x1ec1ac87830eda 0x1fe264840080db) (w 0x274c03680898116 0x5fa036c02300a2 0x18dc02681a1015e 0xd6403d806d088e)) (q (w 0xcfa028c02300a2 0x1a4147406d81a6 0x58402840918216 0x27044c7877480a3) (w 0xc9c0cf40ad889a 0x21d429086ea815f 0x188c2b889c10d56 0x2e620084350a66))))))) (q (q (q (q (q (q (w 0x14422680ad131e 0x24436a40ad93a6 0xf844d486eb0db6 0x2fc1d486bf0b36) (w 0x14cc2b883ef07ce 0x2e4193843b0cba 0x115c4e980ad01e6 0x1134240846c8123)) (q (w 0x2e63ba8526815b 0x1db407fc0d3027d 0x1aac08ec7d10e6e 0x10d42ea86230a46) (w 0x263c05684010172 0x1f9a056c051089a 0x2bc20086ab09ce 0x2be22684350c46))) (q (q (w 0x188c291842702bd 0x2b405784350baa 0x1440118091082e 0xbec178409182c2) (w 0x1bac1138734815b 0x1382057c7830eda 0x1f4c1ae40b9872a 0x246a0afc76f0e76)) (q (w 0x4c20b8c45108a6 0xfec178405980b2 0x18aa0acc8a502b2 0x9dc0d080bf11e6) (w 0x1ec43781910056 0x70c15a402b8eda 0xa2417982c702ff 0x9fc4b8810f0032)))) (q (q (q (w 0xac20084250a3a 0x89c2b8856d0ae6 0x1db4299843b0872 0x1cdc3c187e113a6) (w 0x14422680230fa2 0x5e43a4873a8057 0x244044802a833f 0x13e20b804e8057)) (q (w 0x153c1b584b30a79 0x24633e862d062a 0xbe100802f0d59 0x208c311809105e1) (w 0x158c105830f0b22 0x1cdc3e884d1005e 0x1fbc16580d30fc2 0xbe3b682850512))) (q (q (w 0xdea015c1610055 0x1ea43568969072a 0xb241ba82a88123 0x68621a85d5020a) (w 0x21fc4bf80490065 0x24741ba86510202 0x24420b87ef0596 0x10d431185d5077e)) (q (w 0x1f4439b81eb03fe 0xce0d086eb0f52 0x8c019811d0801 0x1e0c09c80290056) (w 0x1443d489d30eda 0x34c47484008067 0x41418586be8123 0xdac106411d81a6))))) (q (q (q (q (w 0xb2c4ee80970a9a 0x27041f984350cee 0xa3e06988cd050a 0x17c276802f0f01) (w 0xe8423583890322 0x1db406983230902 0x105c31087ef0596 0x22c200811d0dd6)) (q (w 0x1443c187370fa2 0x1db2017c0230eda 0x13c375411d8342 0xcc01787e7023a) (w 0x4e4014878313a6 0x1a6a017c02300a2 0x1a7c05c81ff0b32 0xd6a019c7590ee6))) (q (q (w 0x1c5c20280330eea 0x13444e9802f08ae 0xa341af88cc8067 0x33c0a1404f8096) (w 0xcc027807e823b 0x8c015802f13a6 0xe4c0d186728067 0xac01187730efe)) (q (w 0x1b421642f18066 0x8c178804f0802 0xcc4e9802f0056 0x224017402382c2) (w 0x166a011c1610046 0xde2015c3e1066e 0x27c181402f80ee 0xfe43b940338076)))) (q (q (q (w 0x97414c404f8eee 0x187c4e987610eba 0xb2417f406d8a66 0xbc620b86d48113) (w 0x2240eb843103d1 0x201c08282a9059a 0x15c421a85d50daa 0x1d7421c85730a66)) (q (w 0x105c389876d0ec6 0x1344036849f13a6 0x7fc10a852a80db 0x74403682670632) (w 0x9020f4c0230896 0x41c0bb86df0dc2 0x2bc46286c10342 0x187c13380fd009e))) (q (q (w 0x13e21c85730a66 0x6d420d81d70ba1 0x55434f81310816 0x1df4202877b0d92) (w 0x1de438b87730f06 0x10d42ea82670eee 0x138c320843b0c6a 0x13e02781290046)) (q (w 0x1eec3e287e5081d 0x10d42ea84f70e46 0x41e113843b0ada 0x41c120c5150f39) (w 0x482027c267009e 0x41e1698185114a 0xb74289824709f9 0x6d40ef83fb020e)))))) (q (q (w 0x1b2434f81311382 0x1c5c3b987830ef6 0x188c2ea85450ef2 0x10ec32e8635086a) (w 0x364064838e820f 0xb141638193032a 0x4c441a843f119a 0x1b9436786e10bde)) (q (w 0x175413380af0dc6 0x15cc21d856d086a 0x1b6c0d082270872 0x13c08381a1082e) (w 0x1b40f484e30c82 0x1b626885450046 0x112c0e886031175 0x1078046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,14161666199),(3,131956093378672),(4,9187564043223227007144),(5,34758794281953104350126102),(6,1761313),(7,139104395444257),(8,188591442872195216207427061292494920106301537737867378),(10,4422025862301046253849942012715033),(15,119861197521010),(17,136354945515551),(18,810745250310135841),(19,139104932995150),(20,136350046027809),(21,123615579906890551083130902),(22,931007081019790585770514645048),(23,127007485976721),(24,9187239745015581425809),(25,23575935203518019092471814),(26,14362787926),(28,136901345615986),(32,86442144147048117584379915),(34,891425031574052344718489354278),(35,120407127457825),(37,986406528108871734),(38,8670987648569691291822),(39,337598992326523045656825698608656568025119),(40,1117021915707818015),(41,1040418382992457758),(42,127558852821201),(43,7932820613957418115217),(44,29233489526839273614888698357685578835960189435936),(45,4243016879569996300310),(46,7637740271568837353617),(50,2312449737668424247267662166745110),(54,626472622171477013421330006047),(55,8855369496720516964464),(56,544997684231725112),(57,8338914727845095194738),(58,1558295503815794719),(60,409860003831472150),(61,14698537099),(62,32038157726939636452900870),(63,117660227412000),(64,10551947481160811274251),(65,4766908536861892264854642502131735),(67,9297978734806208741408),(68,32438411845661),(69,15503909071),(70,118211393142935),(71,562993937846304800),(72,66195551488298987227963415),(73,1080977172481114166),(74,118207768846450),(75,8389492795),(80,9186996507748172447766),(82,421969577030705656456758333513648002187274),(83,1080984320984899696),(84,139104932995186),(85,131951999451169),(86,15054128486197249015840),(87,777501304935043455967577399327),(88,39881261899389527615064919489227513878),(89,118211594100883),(90,5302231072),(92,968317352741691409),(93,4868357695575536308212293714706464),(94,136905372598441),(96,16174932113),(97,7383693401798483610300884095459404),(98,30829084315358019092299782),(99,2028456385810464504892163100950546),(107,212942008510136900825406062598),(108,13355924648407215857675),(110,4766938253766190357717882698653718),(112,309521583996816497658714054690),(113,16107044897),(114,1823976541990764550),(115,113808983597131),(116,58830449360938),(117,132506990272657),(118,62126165319697),(120,68727597850732),(121,1080977172749303840),(122,37783175091530654948974624),(123,371),(124,1841990940500246534),(125,828746454143238289),(126,981886983817388059),(127,247614304908503979427350446111),(129,7505377983404543734616880419979314),(131,76473708761182570533511199),(132,4665464295147507620796584285175839),(138,2515308503280075520234416035397666),(140,222846737750257574251306500102),(141,1612398074918617126),(142,10551785325735635435527),(143,15704342561),(144,222657816199244),(145,8670956121173276180594),(146,16107044894),(147,1121528813869998255),(149,921139219441970303187357696050),(150,14351832620417824284678),(151,1139547607003398258),(152,1441218405239021600),(153,2028377149487147582856308617043978),(154,968323949811458074),(155,62126165458961),(157,1058466322915647630),(159,247614304908503967882344128534),(160,1288047087694594062),(161,1288047087694561294),(162,856757880895007686586643243027),(163,34155844131263923389603874),(164,4026990640),(165,1135009372893020214),(166,11585325462549315379253),(167,63779392602162),(169,14351814606019314769930),(170,41209840848156351547838317052777717783),(171,8043618185734082969631),(172,15054128497742993547296),(173,1751918947952836614),(174,1441218405171699737),(175,435612942355255766498880383385895665139728),(177,36225803781362843976263949142540419103),(178,2176931990524217401358),(179,10604478497),(180,96723400707168341942788128),(181,1085496716705276043),(183,1769933346462318598),(184,202317723639887),(190,544997684231733304),(191,11585037196439035723821),(192,74962293205176722878677106),(193,124804368777350),(194,14905419600110310195234),(195,2312442299146564760276648040136722),(196,9298280541963685331113),(197,76473708761182573554008179),(198,9335174029561348718773),(199,1135044011470176463),(203,136904701427881),(204,1324114368224616454),(205,8634058098081557733406),(206,936862533691777099),(207,138542424866851),(208,265742616732360733),(209,127008291610738),(210,9298276032309361516649),(215,56826525286097205461726659307928371206),(217,8670956121169920614514),(218,13208413748962376736809),(219,136904365744242),(220,12987588794061976715296),(221,55497297285360226941985524556241297431),(222,9335137998015349252265),(223,51509653890049997393332488773183012898),(227,284756435538791053435712299034),(228,1139531116073041948),(229,15772000427),(230,3691380761),(231,1058470171944280203),(233,76473265746556739791331473),(237,7890565455356656166736593024065546),(240,4125806661722910743014263376384913609589063714),(242,61146921975063847792675913575528988706),(243,98967926169768),(245,247611886318976968973818789919),(246,940872213216484013513196118092),(247,1121528813870252205),(248,132505581248714),(249,1612415116274950179),(250,1585333595127021600),(251,7896044183110117752863),(252,1450127),(253,1400975),(254,916146359274931756155043266610),(258,563013729055604768),(261,277328793864097631546246447120),(262,4427745561524495286324),(263,68727060914236),(264,517973337956999210),(265,1085463728806412321),(267,463918595677175822),(268,1085494517749325969),(269,41210956469844951006652784098117148699),(270,6774587281134452704862012097265734),(271,409860003831472142),(278,11289668611578937106450),(279,159),(280,34456525915544701768908806),(281,517972787932479526),(282,282267860447734166629275320337),(283,37783101318056362429972514),(284,1058472916629209118),(285,14942272545964605792262),(286,4612203994514123972650),(287,47834259308566),(288,41210814492983770222041689563295121439),(290,450647957179610338971116322833),(292,120410953343090),(293,132505581248587),(294,30225359252794556111101978),(295,1819518574713471015),(296,15089702383366206349318),(300,16711737528),(301,13872496542763081728041),(302,8043618185727237677083),(303,127008022773910),(304,74961149299900563212877938),(305,544997683157721120),(306,792729752825061391),(311,623996739915803103572584259616),(316,299613227610234533879222730786),(317,1072108970797892674968132771862),(318,940872213068901052624753295441),(319,10551929453568162258958),(320,10604380193),(323,247614909666638241569009909766),(327,309521281802183002012665511967),(328,1825612476385536330874805383479311),(329,950361788171845811),(330,2292159897098957734867316498489366),(332,12765556770005957468186),(333,9187311814154826997899),(334,9335174030106943537182),(335,2515296122368783587787465577086982),(336,9187293788211378331798),(338,1121523862779265176),(339,139103993348269),(340,1441184320109928477),(343,114852565058373784709718043),(345,71952335094390630085134960507564015639),(348,94909974516707936260407322),(349,8486322015906839584791),(350,1080977172481056822),(351,136904701190297),(352,8892123343588780605472),(359,199018785882147),(360,129206508986507),(363,968323951623405599),(367,1139544862318485692),(368,517972787127312463),(369,193519952724000),(371,1558295504822640714),(372,202317723697169),(373,5801393134317350144945693674176543),(374,11437499272096421175334),(376,1139531114462232604),(377,136122750940485778154724214206602305159174),(381,1837523629521952844),(382,8855274910680699306016),(385,23575307942155871548686342),(387,391843406298734618),(388,34155844131274918505881634),(390,940872213253386511607575027746),(395,579392512634829878631049125920),(396,139104396075184),(397,1468220762757849094),(398,309521583517102044509360095249),(399,9298240006267967594703),(402,136904701657295),(405,12987588791867315503136),(406,29922832695026112912244742),(408,544997683224838176),(409,61356343022191452939870230),(410,1135043459901522009),(413,792357796619918102712984354848),(414,16711819448),(416,4746653355892999837050313785360439),(419,1080966170586767418),(420,9335174026812032729202),(422,247615514018881117781284241414),(423,39880612835046621321395870992745816074),(424,9187577554025263587538),(425,12175256455500821782538),(426,12175328513094859710474),(427,1540279456911376406),(431,120410952581143),(432,517972787999858726),(433,117270416733627991049125920),(434,1414163272303001611),(435,1630361895557537869),(436,13429788193594314154028),(438,1139543212648169648),(440,846816880043695580120248672326),(441,777502516148259315945191202842),(442,18136064266755552825303066),(446,100949475293838794884833294),(447,39881586497192807100286866479332458527),(448,15638126742),(449,65893319875754501448589363),(450,1139547609352028274),(455,247603725516224686323537100806),(456,16712007737),(459,409868250168680467),(466,102265185058849),(469,86441553801713007995387935),(470,284756435391235138334423597062),(471,963870386419859479),(473,1121528813870399661),(476,12470404365078758055954),(477,1053962174002225302),(478,138549069316129),(479,120410953375858),(481,118211661160562),(482,442401),(483,1058456975187476648),(484,8855274924974552252467),(488,4612199478816646881294),(491,409875398806208543),(492,139104932913266),(493,1712160),(494,1855549574513688593),(495,12617969311018801094687),(496,17594266599438),(502,7139687978509574490378925498253318),(504,136351656902713),(507,963872585039945786),(510,389298149470488493894053819065873750753298),(511,1135043455740772441),(512,14362820694),(514,1116994974383554617),(516,132506654728337),(518,563016481593032760),(519,435612939698086789559169020407340656230416),(520,8670956121173276205203),(521,7600896314770914394139),(524,517972787932028935),(525,30790016974870),(527,68727262109756),(528,1540278906819895321),(529,7584022607),(530,93695994163116321102151711),(531,193521630437408),(532,74962256073004388922425374),(533,4665493985154719288114523450630166),(536,10551893412126692425745),(537,562982392705581081),(538,413),(539,66528238829624),(540,432),(541,420),(544,16643981366),(545,34458297014635613919461382),(547,129208120270962),(548,15705358563),(549,15436898419),(550,15705333875),(560,108202661326179745518772275),(561,68727060914235),(562,711652309847171095),(563,2312474499490454489182211777249312),(570,72846488039968137544138784),(572,931043344219167655751412285492),(573,96768433111182),(574,136905372328081),(577,777461105199692869254003482673),(581,6369444173131509922946491580030998),(582,101712409124881),(583,16711614633),(585,1085496717980590253),(591,12482723894),(597,1625818158386462726),(598,5801393134317497750423480742182943),(602,3758489632),(606,277331515939561726010775109666),(607,13429788191944845393964),(608,470998320466051795553780915749505871372314),(613,9335151511563211866284),(615,193519885656144),(617,9297870644020326653985),(619,9297870644017105207326),(623,8855491099960185692214),(625,416),(626,12618090908207934595091),(631,76171477040524195503800350),(633,1666451723256750181),(634,118211392725106),(636,4612203982416341590042),(637,9187564043225106022514),(639,136905372311697),(641,450642212826580781818586660874),(642,1139547610090717298),(643,2312442301262406305528384630046738),(645,124258908258418),(652,13724918087124272185396),(653,13724936103172250435636),(654,10551929453568162258970),(655,139104933027954),(657,792357796619792001923417751584),(659,76171477058551791911370810),(660,138555177107571),(665,428),(666,41210936098283714778547633101478297631),(669,1080983771161509920),(671,1121530463808970936),(672,33801217365467661710479232388333880489371964375074),(675,138555177181299),(676,74960263824619689279438880),(681,111829881547431942942285874),(689,14315123789751604543522),(690,2312442300355490579888528234397714),(693,15089887040847405711394),(694,3449143),(695,63475173277808086433841299),(696,3514655),(697,3547451),(698,139104932995279),(702,139104932528309),(704,9335174026808475754610),(707,1441218403963764753),(709,3318043),(717,17594266632214),(718,14499591230488700059682),(719,139104932503705),(720,14794739135668052885538),(722,1010267275345448851108805279782),(723,139104932528242),(724,14362001441),(727,1751932143837470730),(729,936862535235526801),(730,118211460325511),(731,3186995),(734,3350835),(735,3383607),(739,3547447),(741,3416379),(743,68723436552224),(751,3547457),(752,12064621012759039246370),(754,3219787),(756,3285329),(759,1116992773615460380),(760,32989308600346),(764,12212194965348715659298),(767,3514703),(768,1441182120080048145),(770,3506207),(771,18438295717155610491609113),(775,563016477901586463),(777,3514711),(779,1080944184179867760),(780,26296202859679909463449626),(783,3514715),(784,174),(786,32040223946949319195189258),(789,1116972981198831736),(792,792375319070627035314632597536),(794,3449191),(797,136904701657303),(798,118211392749703),(800,3416427),(804,7583948832),(806,3357640720225304567830),(811,1441220608355901472),(813,3416435),(814,3449203),(821,1711543788650274848),(823,63779392733266),(828,64684246675877801239207990),(831,32989308665882),(834,32438814507037),(835,544999334170386520),(837,8855419042361449373723),(839,1080949682140225564),(840,1080950781651591198),(843,12214255646),(847,66524144861216),(853,193522167373856),(858,187),(859,1044962122311000233),(862,1080977170870444062),(864,517946396431958042),(868,8634112156672665083962),(872,1441184320109936669),(873,37783396492985339040170016),(878,1121498023584948377),(889,563012083009732650),(900,13892706439),(904,9150404802557564420126),(908,837749804301860922),(920,129207314800782),(921,139102919049249),(922,1414162721943052317),(924,118211392708743),(926,1135006073687965820),(928,13651113095330338922551),(932,68723436568618),(933,616564261504849560192244039702),(934,98416425255046),(935,8338896710697806643314),(937,1012672735531866478068896120864),(938,16644497528),(943,8043744286519219970071),(949,14429872275),(954,1117010367815032890),(970,819742001720664094),(983,7505070978810781734718419558088734),(986,981902929823907954),(987,4026925088),(1007,8043708259925788049435),(1013,1116992773749678110),(1016,120410953269362),(1019,196819561537571),(1020,13893189774),(1021,226506979254304),(1022,50032946708506),(1025,86447346669393529881427990),(1028,517946946456313882),(1029,8486484160886587252763),(1032,68727262290027),(1033,66527433523256),(1036,111230030553349177867632670),(1040,14430126287),(1041,3547423),(1046,5801308951070280309111458366570630),(1047,837768498281513018),(1049,124806650757288),(1050,1396182408629731366),(1051,1441220604195176496),(1052,931005871798895159290219675704),(1054,16174686381),(1055,120410952753266),(1058,1139543212648366288),(1059,136905573982418),(1062,810742502202261534),(1063,3514721),(1064,2892097),(1065,9187500967539139477657),(1066,1117024661197946937),(1067,190229135450194),(1070,1134987379708313724),(1074,11806479223651947700256),(1075,9298244509318241452204),(1076,2629943),(1078,792356586586802898517040226336),(1082,1117010367546597430),(1084,1139543212648366256),(1085,8120885328),(1086,1139547610090455154),(1087,986406529451376754),(1088,8670956121173276352647),(1090,118211392708750),(1091,139104932921458),(1092,14020966784797604536352),(1093,138550948626493),(1094,62126433763345),(1095,1139547610761625714),(1096,8634112154473641828406),(1097,8633787858466026315806),(1100,132506722033840),(1102,16175169712),(1105,833263249520951440),(1106,193519348719648),(1108,12987588791862953426976),(1109,8486430102296889712670),(1111,960756330244797695200460029984),(1112,9298275992726473170974),(1113,11437499272096421175318),(1115,1693419987324821559),(1117,1139543212648317098),(1118,6368939089060312379133258705018920),(1120,1121528814205984944),(1123,13355960682153647882282),(1124,136905372598448),(1126,2176968032515577339926),(1127,139104932921525),(1130,1711436585461702716),(1132,1135043460707532914),(1133,136905372590256),(1134,75264524642109965081100456),(1136,16710967353),(1137,8080511648040630501465),(1139,1117005969499996217),(1140,120410952876146),(1141,1058466322915647686),(1142,16712106153),(1144,15089999657227509891106),(1149,8634058125027579117706),(1150,6107578442),(1151,1585329197348552721),(1152,63228026216474),(1153,7505387856700126030729720984199195),(1154,13356005721448725102666),(1155,1121528813870252208),(1157,12765664862997775466522),(1159,9335137963375833579550),(1161,11437373169657520111647),(1162,16174686377),(1163,284753715308032908034016804895),(1166,1441220604195176480),(1167,1441184869798633497),(1168,16174686353),(1169,16980517037),(1170,132506990543021),(1172,118210788769875),(1174,14430027799),(1175,119861197529203),(1177,4026990624),(1178,30225285546889652440727562),(1180,13892722831),(1182,8670956117324985655441),(1183,252569993078367505851036745734),(1184,1711436585663037499),(1187,111829881506892948957519927),(1188,68727060520992),(1189,4026990623),(1191,136905372786872),(1192,13208413754460270772294),(1193,136904701657257),(1194,8043744285425212391538),(1195,563012079787958289),(1197,136905574195431),(1198,708177872841491411418101317646),(1199,15905824827),(1200,792729752825872427),(1201,3357667741823068790806),(1205,960749673774033640112840310822),(1206,10604445729),(1207,981883686357368922),(1208,11437373169657520209951),(1209,1116994972370542650),(1210,8855148803290304872478),(1213,12322934004626561294410),(1217,6107627552),(1219,96723363565939879458504734),(1220,9298140900131283918875),(1221,277331515939561726011110653986),(1224,136904768422005),(1225,1116994972370288672),(1226,886437612163849164542370693178),(1227,113260301500449),(1229,126454441230369),(1233,1139547059864403996),(1234,16711614581),(1236,203417369329699),(1237,1135044011470151795),(1242,127008224501875),(1243,9335137998015014060238),(1244,119857371365409),(1247,128653464518689),(1248,720928),(1250,108203325485551235583762470),(1254,16175169735),(1255,12415533088),(1256,1445724207648178236),(1257,183),(1258,14026743895),(1259,15503909014),(1260,1179681),(1261,11437526317883373985814),(1262,655392),(1263,767579045237236939775961128998),(1264,1080983771161509969),(1266,139104931954745),(1267,65893320177534707198853134),(1271,1441220604195110944),(1274,1139547610493149365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2274254824b0929 0x1a7c4e081ff0eea 0x138c32089d30eb2 0x8c3c1877d0d92) (w 0xa7a0e8c10700da 0x5c0748495072e 0xe1a0f4c079043e 0x19040f483430742)) (q (w 0x10fc27187fd00be 0x1f643f08113043e 0x92e26880230f8a 0x7a41a183db070d) (w 0x17c27187fd0c82 0x9743b3889113ce 0x8c09c89d30ec2 0x41c03684d10a8a))) (q (q (w 0x258431041e983a2 0x87c14fc6c100be 0x14bc08142cd8226 0xb343de81fd087e) (w 0xb042008191062e 0x7fc05f80d3106a 0x23342b686350cba 0xa34113843b0d3e)) (q (w 0x1b42a280230496 0x7a60e881e9020e 0x2ba125c1051345 0x15cc3aa80af882e) (w 0x274c3b342c18872 0xfa41d4890285a7 0x50c05f89d31122 0xe84190838900be)))) (q (q (q (w 0x10ec32e85330ae2 0x57411580d685bb 0x3a40e282f10e6a 0x50400b89d31122) (w 0x17541e982dd0b36 0x15cc2998571086a 0x100206bc2cf0872 0x188c06b815d8d56)) (q (w 0x57206bc2d3086a 0x188c06b834303e2 0x71419640d7886a 0x7c41a184950932) (w 0xc5c06484010952 0x25c400e81a9113a 0xb1416389c1119a 0x4c4146883503fe))) (q (q (w 0x190406b82270d3e 0x10ec27185d50ada 0x7a41608023086a 0x1b6036810703a2) (w 0x20e41fd8513028d 0x10142a4869f0262 0x19b44e980d78eb2 0x1e0c3bf84350baa)) (q (w 0x1b401187790e2e 0x746454875c820f 0x10d4311806d13a6 0x1f1429a87a883d3) (w 0x4b40b8856283e3 0x8ae09c87df0d16 0x8ac0a082650d81 0x6440ba801d0352))))) (q (q (q (q (w 0x7fc46682c5058e 0x1a7c1468131106a 0x99c113862103e2 0x193c2ea806d03d2) (w 0x15b42998571086a 0xb1c03e41e98876 0x1b0440480c9007a 0x87c00b89d30eda)) (q (w 0x1cdc3e288030226 0x7c629985710272 0x14cc30f803f00e9 0x15e42f28354807f) (w 0x1ae181806b072e 0x1ff41ee8017007e 0x9743b4821f00f2 0xfe21a87130ec2))) (q (q (w 0x44c09687bb0ac5 0x1d414f814080eb 0x6440ba801d0352 0x7fc46682c5058e) (w 0x1a7c1468131106a 0x7c44e9803f044e 0x14cc2b884350baa 0x7a41b7843b0ada)) (q (w 0x76083849100da 0x54c09680670281 0x33c49982c50ac6 0xa542418203040e) (w 0x1ea44e9876d03d6 0x1f9c3c187370fa2 0x10e42b985330ae2 0x7043608440807f)))) (q (q (q (w 0xfc1ac84a70496 0xfe248844b0f06 0x24f2083c06d01e5 0xf7426d869b071a) (w 0x82409b41e98c9e 0x12a421a81e8826f 0x41c02683590942 0x112c3bf877b08e2)) (q (w 0x8c036801d007e 0x10c4087834e820f 0xbb420782c70326 0xf243108131119a) (w 0x1f5c4e9876910aa 0x17543d2872f0f9a 0x15b42998571086a 0x24fa0f4c0230876))) (q (q (w 0x80c10380cf058a 0x1a7c14a8131106a 0x1f243938765044e 0x15b421a85d50f42) (w 0xfec0a341f18876 0x1a7c0988331058a 0x109c3cf875d11ce 0x274c0f884710fee)) (q (w 0x1b400e803f03d2 0x18d421a86230baa 0x7a601181070876 0x1be053806f0e61) (w 0x8ae35280770e61 0x4ec03b84170d1d 0x8ac23884db071a 0x704044806f07ba)))))) (q (q (q (q (q (w 0xd6425084a70952 0x10d432781e9009a 0x7401f844b020e 0x1da200ec02300da) (w 0x740368545009e 0x188c4e98241084e 0x1dfa01fc01d086a 0x1de438b878301ae)) (q (w 0x13e21a866d0baa 0x714181860105e5 0x33c06486c10386 0x200c3b68113043e) (w 0x1f4439b87c50fc2 0x15c421a85d50272 0xdfc3b4406f8a66 0xe5c181407790aa))) (q (q (w 0x23ec1c580370686 0x1064188805f06de 0x1d8444889e712a2 0x4e43b387650e26) (w 0x1dc1ee843b0c6a 0xdbc4e9804f00de 0x8c00e8435007e 0x714181403780da)) (q (w 0xc5c03a86c10282 0xb140ba80cf0192 0x9cc10182070662 0x1a7c1468131106a) (w 0x1dc1ee8037044e 0xdbc4e9804f00de 0x15c421a85d5007e 0x7421d856d0a66)))) (q (q (q (w 0x1ea201bc02300da 0x10d431187e7084e 0x364163834e807f 0x10fc4668933036a) (w 0x1f5c3ee88550ed2 0x190421d86350f4a 0x13e011862109c6 0x10d431184270eb9)) (q (w 0xc5c21f810280df 0x1de1988401017e 0x89c146826304e6 0x13c0f8847100de) (w 0x15b44e980f3007e 0x7421d865d0c6a 0xc6a01fc02300da 0x8410182530bc2))) (q (q (w 0x1a7c09882631072 0x10144ca89c5036a 0x1dfc3bd86c90eb2 0x1de438b87830efa) (w 0x18d421a866d0baa 0x15cc05740218876 0xa3402c404f8872 0x1c9c3b282270d3e)) (q (w 0x10d42ea87d70f92 0x100202cc43b0ada 0x23344b880bf0c7a 0x21541e487690c2e) (w 0x1ec21d856d014e 0xf6c2d9862080df 0x1a6444889510622 0x18d402c843507ba))))) (q (q (q (q (w 0x2332044c0230876 0x89c146826300ee 0x16403784710112 0xdbc4e98021009e) (w 0x10ec32e8635007e 0xdc011806d003a 0x101412d8752803b 0x143c0ac89d30eb2)) (q (w 0x1e0c3c2877b0ee6 0x19b431187790e2e 0x86011801d086a 0x82c2b1812d0861) (w 0xb1416381950352 0x1cec1138131106a 0xde3ed876f0fa6 0x152c38982971315))) (q (q (w 0x2294165891d0cae 0x21c01b850f10ca 0x844e9852304de 0x19dc31185d509a2) (w 0x15b42998571086a 0x8c248801d0876 0x1f1408984f88043 0xbbc3b640378fde)) (q (w 0xb2c01b804d01ea 0x12443e887830fde 0x260c1fd827c806f 0xfe21a867713ba) (w 0xd6425084a901e1 0x1e14287803f0eee 0xfe248844b0ef2 0xb1c01e86310265)))) (q (q (q (w 0x1dbc09882b9058a 0x257403c89d3010e 0x1f1c4c487d30e76 0x15c421a85d50272) (w 0x15cc21d856d0a66 0xb2c307404d8872 0x158a02cc04d009f 0xb14067806d825a)) (q (w 0x122c15c85870402 0x1cec3b7815f0262 0x143c4a0406f8fa6 0x21c25481c100de) (w 0xd644e984a1094e 0x112c01b803f00b2 0x10d433b85d50922 0x10e42b9843b0ada))) (q (q (w 0x84268801d0046 0x104444087188043 0xc3429b403780f6 0x1a1c336867707f6) (w 0x1dec238850f086a 0x1c5c3c1877f0f0a 0x1eac18f804c807f 0x1fa421a8623084e)) (q (w 0x13601f844b0fde 0x13c3e880f50881 0x74011803f009a 0xe7a010c0210922) (w 0x3c44ee84b1063a 0x16dc2f4815906c6 0x2772026c5b90b7a 0xb641fd827906ce))))))) (q (q (q (q (q (q (w 0xa3409885270a6e 0x28c026822d04ce 0x1974320865709fa 0x13442ef884f0cda) (w 0x19bc21a843b09c6 0xfc21c850f0a66 0x1df43c2877b0d92 0xfe3bc87170f06)) (q (w 0x15ac16686090771 0xb1c0c880c9079a 0x25c428084fd058a 0xbb40da81ff0836) (w 0x21c113828d0262 0x18d432e89d30ede 0x10fc21d85df0b8e 0x1f4c39d87e30872))) (q (q (w 0x8401f87db0fde 0x125a026c023003a 0x82a02cc1c30966 0xa14087856303b6) (w 0x1884177876d06e6 0x15cc32081ad00b2 0x138c2e789330ae2 0x1f84299843f0872)) (q (w 0x13443e887370fb2 0x8401f804d0596 0x1340278023003a 0x8c00e8021007e) (w 0xb405f8928809b 0x89c146841b0a02 0x254418889d30ede 0x1f8c3f4843f034a)))) (q (q (q (w 0x10d433687db0fde 0xb621d865d0c6a 0x19dc3f088d50fcd 0xb4165860f086a) (w 0x74011803f009a 0xda4074401d8042 0x19a409582ab092e 0xb14163856b0c96)) (q (w 0x125a010c43b0cba 0xd82016c1c303c6 0x12d401081b10352 0xc0201fc43f1266) (w 0x127a026c4a913a2 0x13e21a85d502d2 0xb4439c80570e31 0x25cc34d877302e6))) (q (q (w 0x27041ee84270eea 0x3f44c4804f0d16 0x13e21a86230f06 0x1ddc3b989d30435) (w 0x1d3c00283ba80af 0x15c4e989c10eea 0x15e0118449003a 0x4c441c8253028d)) (q (w 0x274c3ac84050d3e 0x15c34589c107f6 0x17543c187170ef2 0x8c02784350cda) (w 0x15e4e9825c809f 0x1d4037c1931069 0x77c16282ad019e 0x1a7c1468131119a))))) (q (q (q (q (w 0x10d42ea81130e46 0x1ef402b843b0ada 0x8c02781130f8a 0x11240398774809f) (w 0x274c3ac81691382 0x10d42ea8783003a 0x109c3b940578046 0x27043ba87f10642)) (q (w 0x10d431180570efe 0xe2202bc01d0f0a 0x92c3f740778742 0x1cc0b484488113) (w 0x17544e9815d0096 0x2332051c4350c46 0x8c05140af81a6 0x6cc0c040a3803a))) (q (q (w 0xffc47184490166 0x2ce1df89c111b2 0x1bb405983351381 0x15c04481050146) (w 0x28e011801d009e 0x1b9c21382490db5 0x57421a8623082e 0x22421a8623020a)) (q (w 0x28c00e804f00ae 0x98402480108167 0x36c4e9885d02e6 0x1abc1df88e910fe) (w 0xf7419a83ff11c6 0x192008c7e91382 0x1bb2024c217027a 0x10d405180b30022)))) (q (q (q (w 0x13c02b81050112 0xfba008c101003a 0x1004027c3811132 0x1d6434f851d03fe) (w 0x14cc2b8862105de 0x45202bc59b017e 0x20e4103820304a6 0x101434f893302fa)) (q (w 0x15c3bf89d30eb2 0x4400e84350cda 0x1dec3c187170ef2 0xc841f740578046) (w 0x15ac33484788113 0x187c14c87a88147 0x1da059c7c50a66 0x87c02f80b30642))) (q (q (w 0x166c06984010f8a 0xbca03bc9d30eda 0x7ac03382070406 0x1840a982b28167) (w 0x35e2cd843901da 0x1ab43d4805f1109 0x1dc3f380b301ae 0x87c06980cf0802)) (q (w 0x1f144e9876d0b36 0x15c00887d10e6e 0x1a7c0ff804e80af 0x21d43fe81ae809f) (w 0x1c4c3ae831300ce 0x1d7c28e82bb0ec6 0x184c09c801f0802 0x14cc2b88141002e)))))) (q (q (q (q (q (w 0x8c00e89d30b36 0x1dc044815c80ef 0x10d42cd8623017e 0x22202bc01100ae) (w 0x2443b64077817e 0x23a403f4091817e 0x2fc00e80570122 0x4600889d30b36)) (q (w 0x24ca02bc0eb0c41 0x44c4e9876d06ea 0x443c182cb0f8a 0x2461b7801e80ff) (w 0xf0c06d876b0add 0x1a6c3bf816b0302 0xe3418e85b50612 0x260c4ee899307f6))) (q (q (w 0x40421a85d50cae 0x1ddc38b877901fa 0x1a7c43280910fbe 0x10d42ea813904ba) (w 0x1c5c0aa87768123 0x17c414b850281d7 0xb2c043891d10ca 0x195c248806701d6)) (q (w 0x5042cd84350baa 0x15c400e807f0122 0x442a289d30a66 0x3ac03b852281d7) (w 0x10d42ea80910b36 0x74008854513a6 0x654118409180fe 0x147448989710222)))) (q (q (q (w 0x1dec3bb8759080a 0x61a075c01d0046 0x166c33f85f10196 0x219414b825d0ec6) (w 0x3ac1658087123a 0x15c42b6865713a6 0x10d4299843b0baa 0x7403f80910802)) (q (w 0x9ca03fc0110a8a 0x158a043c9db0a0e 0x33c0a9823100de 0x4d4088810d010e) (w 0x101432b813105b2 0x1e0c3bd87770eb2 0x10ec2b687790e2e 0x4401184350baa))) (q (q (w 0x21b2037c01d13a6 0x1d82043c25d0226 0xf400b830307fa 0x5041ba81790136) (w 0x9142cd867f0be2 0x24741f880ef010e 0x15c41e9806f0596 0x10d42ea833b0a66)) (q (w 0x274c03f80110a8a 0x1e0c32b80ea80df 0x14741eb876080ff 0x1bc200807f010e) (w 0x10ec2ea85710ada 0x444e984350a66 0x46416d88ae80df 0x10c04c80d102b6))))) (q (q (q (q (w 0x1754201804900ca 0x152a021c4350cee 0xa42024c45508a6 0x4a420d83e1013e) (w 0x1d6438b8545083a 0x11240918773017e 0x44011807311d2 0x101400e806f0806)) (q (w 0x141a03fc10113a6 0x15b416c809f13b6 0x34c21d89330836 0x74008807f0802) (w 0x1dec3c187170ef2 0x274c20287590046 0x741af859b00ff 0xc1c200408780de))) (q (q (w 0x1d6403f80870123 0x36c315407f93a6 0x17bc0d988e901be 0x1cc0d088650892) (w 0x175416589330096 0xa3c3b6404b886a 0x24cc1f8804b0802 0x444e9807f0596)) (q (w 0x1aac00e806f0046 0x12c20084350c46 0x1fc165893307e2 0x74008806f13a6) (w 0x6cc20e40118046 0x12e02f8730803b 0x39c326406f84fe 0x4d4200407f92c6)))) (q (q (q (w 0x1944e98082810f 0x58400840838806 0x12d4141833c8023 0x26ac422887903fe) (w 0x4204cc01108fe 0x49c451409b9356 0x1541d98907129e 0x4404c844d08fe)) (q (w 0x8544fa88dc80ab 0x7bc48382190012 0x15404d83a708fe 0x1560088099089a) (w 0x13ea04cc47f110d 0x188204dc011017a 0xf6c04d409f824e 0x1f340e3409b80aa))) (q (q (w 0x278434587a50e5e 0xe4c3ef813481b7 0x26c4f0813901b6 0x58c1c980da81bf) (w 0x115c4f0862105de 0x36e4ee809b01be 0x202206fc2070609 0x1fa43bf87690596)) (q (w 0xd1c3b940e78d16 0x44c00f809081d7 0x24615e89e101d6 0x2772075c01f03ed) (w 0x3be4e980918122 0x3c63d289490f55 0x47206fc28901bd 0x36c07740fd80d2)))))))) (q (q (q (q (q (q (q (w 0x16bc32240ef8136 0x20424a80c303ba 0x15c40748641114a 0x14cc1a584e30c46) (w 0x1dcc364877d086a 0x112c4db85468187 0x26a41a6875c820b 0x242c4e083f30196)) (q (w 0x100427983b101a6 0x87c08982d7002e 0x414079853b00f2 0x14cc21d861f0cba) (w 0x32e4e980ef0022 0x1dcc05c847d0d35 0x51414389c0820b 0x20407e81050802))) (q (q (w 0x15c4309861f114a 0x1d6421a85330c46 0x1de438b87770ee6 0x41e3af842a820b) (w 0x45600f840107ae 0x1d7403c80d3010d 0x41408a879d0fbe 0x274c077813905ea)) (q (w 0x32c04880cb0022 0x15142a3407993a6 0x134400887770186 0x44c26080868123) (w 0x21e299861f0ae2 0xea442340c38122 0x10041da80a48197 0x7f4280850d0196)))) (q (q (q (w 0x89c21f80d9005a 0x1e743b087bf03d6 0x30c3de87230f76 0x10ec32e856d0122) (w 0x24600884e30c82 0x24407980870a75 0x21e03c89d301de 0xc4c06982fb06ad)) (q (w 0x3f407c801f0802 0x184c1cb88a50102 0x14cc1a586230ae2 0x1dcc3ac877d086a) (w 0x2063bc87170ef6 0x41c200409181d6 0x246048879d003e 0x274c0778079010e))) (q (q (w 0x34412880ac80f3 0x1cbc3e6813f114a 0x2b617d89c0810f 0x14cc2ff837d07c1) (w 0x9443e680ac8187 0xf840a080c301a2 0x30e2998571016a 0x19243e680b50159)) (q (w 0x30c034806701f2 0x14cc309831309ca 0x4e420b8412815b 0xefc28f8846816b) (w 0x143402688c08187 0x256c09382cb0506 0xdb2026c76f129e 0x11f431040cb874e))))) (q (q (q (q (w 0x3463b980b90d36 0x10fc01f802d0a81 0x7fc18c86a7005b 0x1a94351869303d6) (w 0x18d426880b90d32 0x9c2a2843b0cba 0x344310852d08fa 0x19c45283ac8173)) (q (w 0x34c13f80fd047e 0x1dec3b987590626 0x10d431187790e2e 0x116a033c5330ae2) (w 0x2244189803f11c2 0x14b43b287630ece 0x3ae21d863503e6 0x19a4063844f0255))) (q (q (w 0x25c4015810b050a 0x15c411380d30a3a 0x10ec32e856d0a66 0x85406580eb018f) (w 0x134429681f30212 0x18842a2843b0c6a 0x2e42008067004e 0x274c02a84e30c82)) (q (w 0x3d43f140558022 0x12409f40b98f96 0x19dc06980c70596 0x1542a340c7886a) (w 0xea43a540558022 0x11ac1f380bf0322 0x3ae242832713ae 0x742077c05501e5)))) (q (q (q (w 0xd4207cc4350c46 0x13f4280850d0752 0x1974113863b087a 0x274c07780f90876) (w 0x312082c01100aa 0x42c0ba81ab0032 0xec0798425119a 0x3e4069827f0a3a)) (q (w 0x14cc21d85710ada 0x274c22b81050802 0xca4496410580aa 0x1c0f586170916) (w 0x15cc21d856d0f9a 0x10d431184270872 0xbb4470845c800f 0x15b40ba817b0e4e))) (q (q (w 0x1a083c43b0c6a 0x2ea003c491039e 0x1f5c3e687dd005a 0x14b431080070c92) (w 0x10ec32e86350a8a 0x4422584e30c82 0x3bc0d081070392 0x274c03c805501f2)) (q (w 0x2b2003c011020a 0xb63b2875d0e26 0x10940ba80c70169 0x1004033802d0a3a) (w 0x10ec2b8856d000e 0x4429681050a66 0x1e02a89d300f2 0x6e2016c4850a51)))))) (q (q (q (q (q (w 0x1cea033c4350c46 0x5dc0bd872b0de6 0x2d60788772815b 0xaf409f88a50375) (w 0x1d8c3ac87130126 0x17fc21a86230eba 0x25243b440938a66 0x1b2063c7590ede)) (q (w 0x2024144828503ae 0x7ac165891d0e92 0x175439787cd0fd2 0x14cc2b880fd086a) (w 0x31c0338649044e 0x154003806d816a 0x20fc0c140ef93a6 0x3bc0d1807881e3))) (q (q (w 0x1b5414182a881f3 0x1002082c4170b4e 0x5dc0cf40938126 0x19c04381710166) (w 0x34c2cd83e100d2 0x2d421a864f0c46 0x100404d809307b2 0x4407789d301f2)) (q (w 0x1a6082875880cf 0x1d6403488890edd 0x1a621a86770baa 0x9dc0d581750189) (w 0x21e11388b30216 0x16002874d0a15 0x8f2049c28312e1 0x11cc1c7409b855e)))) (q (q (q (w 0x13f4081809d04a6 0x197431a82b70a02 0x2fc21c85730876 0x10d433b809a813b) (w 0x13f422a809c8137 0x1b0421f81d9038a 0x10ec32e8809044e 0xfb204ec59b019e)) (q (w 0x42c08784350c46 0x2772059c11300ca 0x76403e40b58732 0x1b040648177007a) (w 0x1ef200bc0171012 0x5ec221403d826a 0x3407085a880fb 0x1cc0408776818b))) (q (q (w 0x11243ac80d30802 0xc8404680888103 0x3861ed88ea8113 0x1ddc34d88ff0efd) (w 0x130c4e688ea81f3 0x1af44ee41058742 0x1bec2138706820f 0x18841c6819c8213)) (q (w 0x21f41498504822b 0x47603984008233 0x89c45980bf0205 0x18d421c85c71126) (w 0x1d02081c43b0cba 0x1bdc38188931162 0x4ce2498620824f 0x188209ec27b0c41))))) (q (q (q (q (w 0x2204310413f8d6e 0x5564168620828b 0x188202ec05d0c41 0x84c310415985d6) (w 0x5760de862082b7 0x18820afc4090c41 0xbc310404d809a 0xde01b8620805f)) (q (w 0x1c32006c00d0b51 0x31638086ef018a 0x111a050c3b10141 0x6120b5c43d128e) (w 0x2d4090820304a6 0xc1406f85370262 0x1754336800d07f6 0x1bbc21a807102fa))) (q (q (w 0x1fac38384710e02 0x44385870304ce 0x17540078168816b 0x4438580b5086a) (w 0xb2c0628932816b 0x13aa062c6f70e1a 0x11bc43d838d12be 0x19b400681ff116e)) (q (w 0x1c1c21a89330292 0x2d438682cb018a 0x1bdc38587030fd6 0x2d6117801104ce) (w 0x81c10182c50145 0x10d434f89330cda 0x11d40fa40a3851a 0x275442240c587ea)))) (q (q (q (w 0x4861fa881308de 0x4ba098c0170281 0x129a0a0c5810072 0x24bc1ac873103f6) (w 0x65401941498896 0x3b428e827f12e2 0x208c37b877b0efe 0xce0ba84390b8e)) (q (w 0x11ec42686dd091d 0x1a440b989390542 0x25c436680bf08ca 0xcc11386d11166) (w 0x12d40ff89df0322 0x10e42e384350baa 0x6c1f6417186de 0x1ddc08683b1047e))) (q (q (w 0x34c01d805f0e62 0x1bdc3bf851d04fe 0x208c21a86230e2e 0x99c01a836f0872) (w 0xbec25d82e8821b 0x13cc4e080750d16 0x6439882510606 0xec085805f02ea)) (q (w 0xdbc28e827f084a 0xdc203ac267006a 0xe3449c84590276 0x12fc171881909ba) (w 0x199432582fb0256 0x1edc16385a10ad6 0x1c0c38384830ff6 0x89c03a86ef0e02))))))) (q (q (q (q (q (q (w 0x5c41448285021a 0x112c1538149006a 0x1514296849104ce 0x188c271865b0b96) (w 0x171c41184350c9e 0x2d429986130872 0xa6c384815482e3 0x4bc3da838509ea)) (q (w 0x223c263849d0b4e 0x2794499412f8492 0x208c09782c302ab 0x119a097c3490872) (w 0x1c5c3bc877f0066 0x27041f981468067 0x2bc37787010e0e 0x24cc25a8033058a))) (q (q (w 0x4bc01a89e50067 0x2d4133836f02e2 0x5ce00386f682e3 0x10d431180070211) (w 0x7a0bdc1710213 0xe4c17e401f8186 0xa0c20b803313ba 0xd408380790b4e)) (q (w 0x99c0b8817b003e 0xc4426401f816a 0x2844dc40318542 0x54401880bf0e66) (w 0x5841538227001a 0xe944b682810896 0x50405a801f02ce 0x2d400f896d02ce)))) (q (q (q (w 0x113c27e401f845e 0x8bc37b403188aa 0x1a6c49c88848067 0xe6403540a181da) (w 0x1cc44ee8777073a 0xf842cd805f0076 0x1c5c248826d032a 0x2642035c36f0ef6)) (q (w 0xea422f814f08de 0x2fc1f783eb0622 0x18d421c85c704ee 0x221407c40c38876) (w 0x9ac1f0805f0e62 0x284141806b0186 0x213c37b80ef021a 0x1dfc3bd80b50a66))) (q (q (w 0x4b4098406b845e 0x77c16280cf0ac6 0x208c4a584b5119a 0x10ec32e80310872) (w 0x4b42cd40a1844e 0x30c2b1826d032a 0x120c03a87b7058e 0x37c0508283050a)) (q (w 0x1cec3ed87e901de 0x197401880f50e1a 0x193c41185c70ae6 0x10d421c843b0baa) (w 0x89c00f80b50922 0x128a035c22f00d6 0xef43a481c112be 0x7c1d282270187))))) (q (q (q (q (w 0x1ae117806b0896 0x25744c480170b35 0x197401880f50e1a 0x89c21c843b1046) (w 0x1b5c080824c802f 0x1c5c01b81231116 0x1bc01a40ed8ef2 0x99c076c0ed0203)) (q (w 0x7c299857100d6 0x8dc1a182e6821b 0xe64335838703da 0x24e44ee8983071a) (w 0x14b408680f90eee 0x187c3bc871700d6 0x7c3c28533109e 0x10d42ea80df0cee))) (q (q (w 0x1bdc079877f016a 0x10440a2885c81e7 0x684376810100f6 0x10e441182670e1a) (w 0x12e02583e08203 0x12c381811b01c1 0xa1445e826904d6 0x173c48e8049035a)) (q (w 0xc7c21e81010596 0x10d433b85d50922 0x10ec31a84390ae6 0xd444286ae8097) (w 0x2624256805f01ae 0x1cec3e987e912ba 0x208c133801f0e1a 0x6c22f40d78872)))) (q (q (q (w 0x25c18184d50037 0xec345880b111a 0x10ec31a83e106ea 0x175448e82cb0b9e) (w 0x252438340e1886a 0x9ac11280e1021b 0xa1445e817904d2 0x173c48e8049035a)) (q (w 0xdbc02580d70596 0x1754079801f0922 0x10e42b984350cee 0x1fa421387aa8097) (w 0x1e8206bc4350c46 0xa5418184d50036 0x10ec31a8957012e 0xf8433b80490b9e))) (q (q (w 0x175448e8375021e 0x169200dc2cb086a 0x1e9407e802b00fa 0xdd4087801b0fae) (w 0x5e421d86351046 0x22f4112826b04d2 0x6b421c8573050a 0x1242ea891d0b9e)) (q (w 0x43416584350cee 0x41a00dc49101ae 0x12c00d402b80f2 0x1ac05a801f0a5a) (w 0x1cc200dc22f01e6 0x12e11782811272 0x1434476805d1099 0xb2c01c8161083e)))))) (q (q (q (q (q (w 0xef4140896d1372 0x2d400f8167074a 0x8bc035801b0096 0x25c25b821c8097) (w 0x58405586bd099e 0xb2c024800d0626 0x19dc31184910806 0xef429985ff086a)) (q (w 0x83202ec9971336 0xd1425484a5029a 0x25ec04b84cf0686 0x58405586bd083e) (w 0x15cc21a8623001a 0xb2c29985ff0872 0xef44cb805d1372 0x7c296899b074a))) (q (q (w 0x12c05a801b00d6 0x222c2a7401b845e 0x12a40378035006e 0x4141ac87850942) (w 0x10d433b801b04ce 0x24bc00fc4391046 0x189201bc44b0dee 0x14741f988fd0222)) (q (w 0x260c01b80350762 0x1bdc00f877713ba 0xdbc24882670ef2 0x7e22584391046) (w 0x3d41b780270201 0x6c2ba8491002e 0x10ec32e82270062 0x5e117801f016a)))) (q (q (q (w 0x10d433b85d51111 0x10e441180ec803f 0x2d400d836f004e 0x1eda01bc6f704ce) (w 0x7b425e82d903c6 0x27744c1866b0736 0x1a6c30080370eee 0x134429684910182)) (q (w 0x1c5c21a86770baa 0x2d401387850ef2 0x5c117836f0036 0x166c03b8034802f) (w 0x1c34080898902b2 0xdbc01384391046 0xde13380b50036 0xdc2e781ff11b5))) (q (q (w 0x8bc00b80b50036 0xde2628924802f 0x12e39881f911b5 0xda02ec4890a85) (w 0xa8c0478955071a 0xde01c805d0506 0x1ae1e8805f00fd 0x6c00b80c113b1)) (q (w 0x15602a86f6802f 0x79c161852505bd 0x70418c82b5122a 0x10e42b985471176) (w 0x2d402a82270896 0x30a03bc01b002e 0xa0411389210196 0x112c00d8077074a))))) (q (q (q (q (w 0x20c01a4077845e 0x1dec3b986f701a2 0x17203fc22f0e2e 0x5c3d5891d0506) (w 0x6c05484350baa 0x2540784083816a 0x760548073003a 0xa0c151891d0e79)) (q (w 0x2a40db813300ba 0x1f6c0698064811f 0x10ec31a81f30e1a 0x1c0c455846080cb) (w 0xa2414280ff117a 0xb2c2e7891d0092 0x7cc047843d00ca 0x1754248801d006a))) (q (q (w 0x10e42b984350cee 0x20c201843b0c6a 0x99c054801700fe 0x1dc05a801b045e) (w 0x173c0e686ca803b 0xa2c303891e8093 0x10d42ea870d0d96 0x1f4134896a811f)) (q (w 0x22f4087810b025a 0xa24142837501fa 0x1b1435986c30d62 0x23c21982cb123a) (w 0x14b4248801d0092 0x208c21a85d509a2 0x10ec31a84390ae6 0x2a400b807f0106)))) (q (q (q (w 0x2d400d822f04ce 0x1e414e401d80ee 0x7c38640499246 0x12403c86f700fb) (w 0x6c1178017003a 0x21a44b8401d816a 0xc2c440498602 0xd9406680d5022e)) (q (w 0x10e42b9841b0cfe 0x6dc099884c8007 0x1314429407f845e 0x116c23784e900ba) (w 0x5840ad807f087a 0x10ec31a8921045e 0xa044b689970626 0x8bc00e800d1336))) (q (q (w 0x5c05a801b00ee 0x1c2c1fa8428802f 0x14401a822f0037 0x5c0458267002e) (w 0x5c0288106803b 0x6fa00ec01d045e 0xb1c16281a902ea 0x171c49984b505da)) (q (w 0x10ec32e80310872 0xb1c1b24077844e 0x6642d5816f0b3a 0x33423b851313be) (w 0x10dc2e585c701aa 0x138c21c841b1026 0x115c03fc3f5044e 0x1c2c3ca801d001a))))))))) (q (q (q (q (q (q (q (w 0x1bbc37b870704ce 0x8bc00b80510e02 0x20e42880c4803b 0x5740c582e51099) (w 0x22c410240959246 0x1c2c3ca80950e1a 0x20c0b4409584ce 0xfd4369870d0986)) (q (w 0x20d40c8825e8107 0x2c2ea80bf0b7e 0xd404a86cd0da2 0x99c38587950106) (w 0x1034386400b844e 0x2c00683f50242 0x1bdc133870b0f2a 0x8bc00e801700a2))) (q (q (w 0x14411782388017 0x13f2005c00b002e 0x14607b801d934a 0x1814003857100dd) (w 0x167c24282a480df 0x25603780348107 0x99c00580170c76 0x2a4041884c8153)) (q (w 0x2c00b82a712a6 0x22c003408384ce 0x245c4b740a9802e 0x167c00540b5905e) (w 0xfdc00a86ba8187 0x37c0f04015806a 0x196c2ea87bb0e46 0x17042df82c70226)))) (q (q (q (w 0x89c45980490c32 0x2d412180c3002a 0x2a401a80d30162 0x14b422b849104ce) (w 0x5c00589530a8a 0x1dc37b40b1854e 0x5c22b80830162 0x21342cf86b08107)) (q (w 0x254c31d803500de 0x99c0058017054e 0x58c03a877680df 0xdbc32785c70cba) (w 0x10d421c843b0ae2 0x115c133860501b6 0xec41994075802e 0x15f4417896f078e))) (q (q (w 0x99c054803501a6 0xa9c00b800b12a6 0x15f442640a98506 0xa0c145806f0152) (w 0x5c4a982a70106 0x3ac005406f8016 0x1bc04a843d002e 0x115c03b408384ce)) (q (w 0xa0c2428542812b 0x20c37b8095812a 0x36a041c00b002e 0x1a2a054c0170116) (w 0x1d42cd85d501be 0x99c01a80d3086a 0x20c054824300eb 0x1d4142813c8163))))) (q (q (q (q (w 0x99c01a80d30872 0x1d604180a90396 0x5c00582bf0029 0x196c0f0401584ce) (w 0x1eec39182c7058a 0x22cc06e80490b82 0x115c2488015044e 0xd406985450a5a)) (q (w 0xc440d382670152 0xe4400b800b032e 0x2c403a8833090e 0x20c037800b002e) (w 0x72c42b84a4802b 0x167c15f8833098e 0x184c30f84210d62 0xd40b583b10cbe))) (q (q (w 0x5437b86ff136a 0x2c00b806f0106 0x233c004401584ce 0x5423f892302ba) (w 0x5611780170016 0x25b42cf81611099 0x2c1178953054e 0x74a024c015002e)) (q (w 0xafc41984c70396 0x25b40b3859f004a 0x5c005822f0502 0xe0c3374015802a) (w 0x9621d865d09fa 0x1bda00ac0150091 0x54016404981de 0x12200ac00b002e)))) (q (q (q (w 0x8bc1d2402d874a 0xe3404f890680df 0x111c192407593ba 0x5c00a800b0107) (w 0x54248805300ce 0x14a005c22f002e 0x5c00a849102c2 0x40a005c22f0016)) (q (w 0x6c383803508e2 0x1c2c38186f70fd6 0x5600582670022 0xf5434284d908b5) (w 0x105c4ee89c10d9a 0x224c28087070c6a 0x23200bc43b0cba 0x1fe200dc63d065e))) (q (q (w 0xf041a040539272 0x185a046c00b0752 0x208204fc85d1292 0x6e03d801b011a) (w 0x12bc09e82851269 0xd0c07484950382 0x147402f803b0ff2 0x1bdc06f80d304fe)) (q (w 0x1de4364877d0efe 0x10e441184350baa 0xd400584e30c82 0x25d201dc2670036) (w 0xe8c19e828312e2 0xe22046c4390b8e 0x25c402f828304b2 0x2a6133803504fe)))))) (q (q (q (q (q (w 0x23405480170e05 0x2c21c85c71046 0x99c00d8035002a 0x231a00bc03b044e) (w 0xbcc04383430386 0x17c08780190ff2 0x34c13f851d084a 0x190421c85c71046)) (q (w 0xc4133803509c6 0x23621d865d044e 0x2b405c80df09ae 0x10d42ea809f014e) (w 0x16409540a780f6 0xa1433182f3087e 0x25c4096810f010e 0x208c069827f0a3a))) (q (q (w 0x138c32084390b8e 0x10ec32e82270062 0x2b406f84d7010f 0x2a605c84350baa) (w 0x2ec3a48631010d 0x1cbc3eb87e90e0e 0x10d42ea80b90152 0x2a611384390b8e)) (q (w 0x5c0548013014d 0x99c00d80350076 0x5e00a852d0016 0x1c1a00dc26700d9) (w 0x42400d803b89ae 0x12d200bc017005a 0x199c28d401b828e 0xf7c1e784190476)))) (q (q (q (w 0x9413f851d0442 0x24bc01a85530762 0x10e441182670a8a 0x10ec32e85330c26) (w 0x1b243bd87170a5a 0x963bb800b0efa 0x3e44ee81151209 0x1dfc37b80250f0a)) (q (w 0x10d431186c90efa 0x5400584e30c82 0xbdc4044025802e 0x1f7405d868b007e) (w 0x138c320872f0fae 0x10ec32e82270062 0x21c3df402d8016 0x10941d5801902ea))) (q (q (w 0x37c497803504fe 0x10d42ea8267005a 0x2c21c85c71046 0xd200cc5450a5a) (w 0x99c00c87af125e 0x941138017002a 0x56005843b0cba 0x2b404e809b1311)) (q (w 0x202c01e40198016 0x2b406f808d0032 0x175413380b901ce 0x9400b800b086a) (w 0x9400a803b002a 0x16a00ac0170056 0x10940ba80a5021e 0x3421c85c701a6))))) (q (q (q (q (w 0x118c3834017844e 0x138c3208059002e 0x10fc28083b509fa 0x34113843b0cba) (w 0x10fc4a389b9008e 0x344df899b00de 0x2c21d865d002a 0x8bc0934015845e)) (q (w 0x8c01940198022 0xc940244025802a 0x8bc00a800b089a 0x8bc3f54025804a) (w 0x115c03b82670046 0x9600a8025012a 0x1fac377807f0e0d 0x115c13380230052))) (q (q (w 0x89c018800d002a 0x10ec32e802500de 0x2c00a844d064a 0xb8439989b8802b) (w 0x94006811f132e 0x5611780150016 0x2c08f84d30155 0x8bc012806f002a)) (q (w 0x8e0088032802b 0x21f408c82570319 0x9600a800b04ce 0x22c2d380930069) (w 0x449a402b84ce 0x7541238507092e 0x223c265802b0952 0x1c5c03381550586)))) (q (q (q (w 0x10e42e3877d0ef2 0x175406f84e30c82 0x112421e851f086a 0x2c3bf8023004a) (w 0x1462000c033002a 0x19a440889c1079e 0x14b410782d511e2 0x37c3bc87170046)) (q (w 0x1e1400a84350baa 0x2c3be877f0002 0x11c4051400180de 0x1c0c38586ef0e02) (w 0x42a28011045e 0x440924023802a 0x1c2011c0230057 0x3438180290fd6))) (q (q (w 0x8c0088267045e 0x6a011c011024a 0x1bbc38083fb058a 0x10a438887eb0e16) (w 0x8bc13380110002 0x108c4cb401b8056 0xa0401483f5005e 0x6c011822f001a)) (q (w 0x4da011c011024a 0xf64224402b93ca 0x8c00a800b004a 0x96117870c8047) (w 0x6c08f822f09a5 0x38c00580010046 0x4d43e3401b8036 0x5413380731312))))))) (q (q (q (q (q (q (w 0xb600580230892 0x1435780b701f5 0x2cc0098063013e 0x1474256828300f6) (w 0xd413f80d3015e 0x112400a8267005a 0x1cec3ed84391046 0x23c0d086ed0fd2)) (q (w 0x2c01180010272 0x1cc0328034800b 0x1403c87ab0806 0x1124011801504ce) (w 0x472002c1390016 0xdd44a4868b051e 0x99c00282cb123a 0x6c2968001002a))) (q (q (w 0x2c21a85d50892 0x140118024800b 0x4c4a481248027 0x1eda002c0050002) (w 0x1abc104839d03ca 0xd40578285005e 0x413380670116 0x1422b801b0a5a)) (q (w 0x175406f864f0e76 0x9401187e9086a 0x5414740138046 0x494000801b0a5a) (w 0x2524133808b006a 0x560008013000a 0x252400a80670249 0x160008013000a)))) (q (q (q (w 0x38a009c22f0779 0x1408f801308c6 0x6000800b0046 0x2fc24c82ab0835) (w 0x1bec20b804f0336 0x1b3401a84a90112 0xb241fa81ff113a 0x1c444e084b50c82)) (q (w 0x1c14385826709c6 0x2c13386f70fd6 0x1611780010022 0x4002822f001d) (w 0x1bdc2ba8066800b 0x3e11780050002 0x14000857502e5 0x46412a85a68027))) (q (q (w 0x8bc009401590fa 0x2c1338449002a 0xa72007c00f000a 0xfc0504013845e) (w 0xbb403b81750326 0x138c32084390b8e 0x10ec32e82270062 0x8e0bf85408037)) (q (w 0x248c4878575000d 0x1e00080050a5a 0x15cc21f80210045 0x138c32086350872) (w 0x10ec32e82270062 0x8bc00340218512 0x2c1338449002a 0xa0c29f4007800a))))) (q (q (q (q (w 0x240c8852505da 0x248c226895308d2 0x2c003809908fe 0x400784390b8e) (w 0x14944ad4007800a 0x2c226813f0012 0x4002847f1246 0x1a004c47f110e)) (q (w 0x25c4009400f80de 0x10e42e3800f044e 0x144918007001a 0x844cd40138002) (w 0xbe415a822f02ee 0x15cc00782270026 0x151400084d10872 0x2c08f80050a5a))) (q (q (w 0x99c2248015000e 0x1400480050016 0x197400c40058002 0x1e00580050876) (w 0x10e441180610081 0x54c114841a8013 0x18fc022819501ca 0xb6447881850ac6)) (q (w 0x10d42ea830105aa 0x12aa007c43b0c6a 0x9a40a180450832 0xa0c028822904d6) (w 0x1a6c3008009001e 0x134437b80550182 0x10e441184350baa 0x1c296843b0c6a)))) (q (q (q (w 0x1df43bc87170002 0x1e143bd800b0d92 0x1c32007c22f000a 0x10d42ea891d0036) (w 0x1cec01087da8027 0x134405c8013003e 0x4007822f0a5a 0x1e003800b000a)) (q (w 0x162c08b400f80de 0xc1198809049e 0x36418982cb002e 0x14044cb83b503e6) (w 0x4a4060805909fa 0x59c140843f0aa6 0x411783bd1336 0x18d4003811f001a))) (q (q (w 0x138c320843b0cba 0x3c113800b000a 0x1ddc11d81348007 0xd40d48073030a) (w 0x106c4b88271019e 0x10e42e3844904ce 0x12d400187790e2e 0x175418082d905aa)) (q (w 0x143c2800b086a 0x8d40648564800f 0x3e21a85d50c02 0x3040c9808104e9) (w 0x1c007869b0416 0xc0425a82d505b2 0x175400184d104ce 0x2c21c85c7086a)))))) (q (q (q (q (q (w 0x1e143bd87790e2e 0x2322003c001000a 0xe4417400f907a 0x1aec1d080bd001e) (w 0x400180070516 0x10c01a40078022 0x2443b9859b00e6 0x112413380070102)) (q (w 0x1de438b80030016 0xcc00287850ef6 0x99c00884ee800f 0x3c39e4013800a) (w 0x1cc04883a10072 0x2bc0ff80350312 0x2c2248267096a 0x1400080070006))) (q (q (w 0xa0c02e80008007 0x4c002808f0006 0x7c0034003800e 0x1f400380130006) (w 0x8bc00380050026 0x25a003c06f0007 0x10dc28b820b0966 0x22dc1fa88370362)) (q (w 0x1fac3778701010a 0x99c14083bd0052 0x10d433685d509a2 0x4117811f001a) (w 0x44001800b000a 0x13fc2664007800e 0x4117828100ae 0x1c001800b000a)))) (q (q (q (w 0x4400986f68007 0x7544334007845e 0x6c429c85170416 0x5b445b83f508de) (w 0x3421a866d09a2 0x1c04386898703fe 0x99c3f5870b0dde 0x421a85d50022)) (q (w 0x8bc003800b000a 0x1e0af89d8800b 0xc00280750001 0x60008003000e) (w 0xe00089d30de9 0x1e11780058022 0x1a62005c001018d 0x128425482e900a6))) (q (q (w 0xd2006c76906b2 0x9743b081491202 0x1bd421a864f001a 0x8bc4e9844b0002) (w 0x3e49c832a801b 0x116c2a184d5139d 0x10ec31a83110672 0xcf424686988027)) (q (w 0x4c1c440178746 0x19043fc8343092a 0x1da400b800f09c6 0x14cc42788910ece) (w 0x1c00680010eca 0x274c11780010dea 0x55c0a08678801b 0x1d6409787310ec2))))) (q (q (q (q (w 0x3400a84490dea 0x1a62007c0070002 0x3400789390056 0x2c0008769000e) (w 0x4ea005c22f13a6 0x27bc3b7400d87b6 0x18b436a85df082e 0x1a64195820902ca)) (q (w 0x1da4006805f1272 0x342268324801b 0x340b18760801b 0x43ac86f50116) (w 0x2c22b800706de 0xf64006c22f13a6 0x1dba007c0070016 0x34041800f09be))) (q (q (w 0x274c00080070016 0x2e00083c4800f 0x1e00083c5000d 0x441b780270a8d) (w 0x3600086f5000e 0x1d8401b83af00d5 0x1d6400680890096 0x441b780270ede)) (q (w 0x8bc00080070dea 0x3e013804c801b 0x17e2009c0110d2d 0xad425883530446) (w 0x5e02c82110936 0x44c00b82b10039 0xb2c1228283035a 0x15cc32e864113de)))) (q (q (q (w 0x242ea876f0296 0x9c21c843b09c6 0x1c4c3ac8891086a 0x43b287670ec6) (w 0x540c740098022 0x4406086990012 0x4224800706de 0x260008697001a)) (q (w 0x1c1b7800f0025 0x274c00480010eb2 0x1a2003c001078a 0x44e9807901de) (w 0x2c0018005000e 0x6b5045e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u32 Z1196 32),(R Z2247 u36 36),Z3690⟩,⟨Z346,(R u95 Z1384 95),(R u100 Z2679 100),Z3881⟩,⟨Z618,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,Z3424,Z4062⟩⟩,⟨⟨(R u1 Z104 1),Z1239,(R u63 (R u48 Z2388 48) 63),Z3756⟩,⟨(R u1 Z424 1),Z1436,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z657,(R u100 Z1777 100),Z2995,Z3996⟩,⟨Z962,(R u100 Z2043 100),Z3491,Z4108⟩⟩,⟨⟨(R u1 Z211 1),Z1283,Z2511,Z3803⟩,⟨Z513,(R Z1498 u125 125),Z2779,Z3930⟩,⟨(R Z748 u31 31),(R (R u100 Z1850 100) u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4018 u23 23)⟩,⟨Z1023,Z2103,Z3574,Z4129⟩⟩,⟨⟨Z302,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z548,Z1535,(R (R Z2884 u55 55) u64 64),Z3953⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1900 u97 97) u102 102),Z3321,Z4040⟩,⟨(R u18 Z1088 18),(R Z2195 u59 59),Z3620,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),(R (R Z2299 u46 46) u61 61),Z3706⟩,⟨Z382,(R u32 Z1399 32),(R u100 Z2690 100),Z3885⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3446,Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1251,(R u63 Z2396 63),Z3762⟩,⟨(R u65 Z443 65),Z1447,Z2753,Z3914⟩,⟨Z671,(R u100 Z1781 100),(R (R Z3016 u106 106) u114 114),Z4006⟩,⟨(R u18 Z971 18),Z2064,Z3498,Z4112⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R (R Z2537 u97 97) u114 114),Z3816⟩,⟨Z524,(R u32 Z1503 32),Z2794,Z3938⟩,⟨(R u95 Z758 95),Z1860,(R (R (R Z3198 u46 46) u61 61) u64 64),(R Z4024 u23 23)⟩,⟨(R Z1046 u23 23),(R (R Z2115 u97 97) u106 106),Z3589,Z4141⟩⟩,⟨⟨Z318,Z1343,(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨Z558,(R u127 (R u95 Z1592 95) 127),(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨(R u48 Z795 48),(R u34 Z1911 34),Z3327,Z4046⟩,⟨(R u82 Z1107 82),(R (R Z2218 u108 108) u111 111),Z3637,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1214,(R u110 Z2311 110),Z3721⟩,⟨Z404,Z1404,Z2700,Z3897⟩,⟨Z633,Z1746,Z2968,(R Z3982 u23 23)⟩,⟨Z917,Z2014,Z3460,Z4093⟩⟩,⟨⟨Z184,Z1260,(R u63 Z2402 63),Z3773⟩,⟨(R u65 Z450 65),Z1464,Z2761,Z3919⟩,⟨(R u110 Z715 110),Z1791,Z3087,Z4010⟩,⟨(R u18 Z983 18),Z2076,Z3521,Z4119⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1305 18),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z530,Z1510,Z2859,Z3942⟩,⟨Z777,Z1872,(R u110 Z3220 110),(R Z4030 u23 23)⟩,⟨Z1070,(R u34 Z2132 34),Z3602,Z4149⟩⟩,⟨⟨Z332,(R (R Z1363 u31 31) u59 59),Z2652,Z3861⟩,⟨Z588,(R u127 (R u95 Z1598 95) 127),(R Z2911 u128 128),Z3962⟩,⟨Z808,Z1959,Z3337,Z4051⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3644,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R (R u110 (R (R Z2376 u102 102) u106 106) 110) u112 112),Z3733⟩,⟨(R u1 Z417 1),(R u32 Z1413 32),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z643,Z1766,Z2989,Z3986⟩,⟨(R Z940 u23 23),(R u48 Z2025 48),Z3465,Z4101⟩⟩,⟨⟨(R u1 Z195 1),Z1274,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3793⟩,⟨Z488,(R (R Z1471 u31 31) u61 61),Z2768,Z3923⟩,⟨Z724,(R u100 (R u98 Z1828 98) 100),(R (R Z3094 u59 59) u64 64),Z4014⟩,⟨(R u82 Z1000 82),Z2086,Z3559,Z4123⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1323 82),Z2597,Z3833⟩,⟨Z539,(R u32 Z1515 32),Z2878,Z3947⟩,⟨(R u32 Z783 32),Z1892,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4034⟩,⟨(R u18 Z1081 18),Z2179,Z3616,Z4156⟩⟩,⟨⟨Z341,(R u95 Z1368 95),(R Z2670 u36 36),Z3874⟩,⟨(R Z614 u108 108),(R u32 Z1618 32),Z2922,Z3967⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z3384,Z4057⟩,⟨(R u95 Z1163 95),Z2233,Z3665,(R u95 Z1163 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1197 32),Z2276,Z3692⟩,⟨Z352,Z1394,Z2680,Z3882⟩,⟨Z619,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2946,Z3975⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z3437,Z4063⟩⟩,⟨⟨(R u65 Z117 65),Z1242,(R u63 (R u48 Z2390 48) 63),Z3758⟩,⟨(R u1 Z426 1),Z1440,(R (R Z2748 u119 119) u125 125),Z3910⟩,⟨Z659,(R u100 Z1778 100),Z2998,Z3997⟩,⟨Z964,(R u100 Z2044 100),Z3493,Z4109⟩⟩,⟨⟨(R u1 Z212 1),Z1288,Z2512,Z3806⟩,⟨Z518,Z1500,Z2781,Z3932⟩,⟨(R Z749 u31 31),Z1852,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4020 u23 23)⟩,⟨Z1032,Z2106,Z3575,Z4130⟩⟩,⟨⟨Z305,(R u82 Z1334 82),Z2623,Z3842⟩,⟨Z551,Z1536,Z2897,Z3955⟩,⟨(R u32 Z789 32),(R (R Z1901 u97 97) u102 102),Z3323,Z4042⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3632,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1205 u23 23),(R (R Z2300 u46 46) u61 61),Z3716⟩,⟨Z400,(R u32 Z1400 32),Z2691,Z3886⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z3979⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3447,Z4083⟩⟩,⟨⟨(R u65 Z128 65),Z1254,(R u63 Z2398 63),Z3763⟩,⟨(R u65 Z446 65),Z1452,Z2755,Z3915⟩,⟨(R Z694 u46 46),(R u100 Z1782 100),(R (R Z3017 u106 106) u114 114),Z4007⟩,⟨(R u18 Z972 18),Z2065,Z3500,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R (R Z2538 u97 97) u114 114),Z3817⟩,⟨Z525,(R u32 Z1504 32),(R (R Z2802 u102 102) u114 114),Z3939⟩,⟨(R u95 Z764 95),Z1866,(R (R Z3199 u61 61) u64 64),(R Z4026 u23 23)⟩,⟨Z1053,(R u34 Z2119 34),Z3591,Z4143⟩⟩,⟨⟨(R Z323 u23 23),Z1344,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z559,(R u127 (R u95 Z1594 95) 127),(R Z2908 u119 119),Z3959⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1917 34),Z3328,Z4047⟩,⟨(R u82 Z1109 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3639,Z4165⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2320,Z3722⟩,⟨Z405,(R u32 Z1406 32),Z2706,Z3898⟩,⟨Z634,Z1763,Z2969,Z3983⟩,⟨Z926,(R u48 Z2019 48),Z3462,Z4095⟩⟩,⟨⟨(R u100 Z185 100),Z1265,(R u48 Z2453 48),Z3774⟩,⟨(R u65 Z452 65),(R Z1468 u31 31),Z2762,Z3920⟩,⟨(R u110 Z716 110),Z1792,Z3091,Z4011⟩,⟨(R u18 Z985 18),Z2077,Z3524,Z4120⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z531,(R u32 Z1512 32),Z2871,(R Z3943 u23 23)⟩,⟨Z778,Z1874,(R u110 Z3222 110),(R Z4031 u23 23)⟩,⟨Z1074,Z2170,Z3613,Z4151⟩⟩,⟨⟨Z333,(R (R Z1364 u31 31) u59 59),Z2654,Z3866⟩,⟨Z590,(R u127 (R u95 Z1599 95) 127),Z2912,(R Z3963 u23 23)⟩,⟨Z814,Z1962,Z3339,Z4053⟩,⟨Z1126,(R u48 Z2224 48),Z3651,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1229 u96 96),(R (R u110 (R (R Z2377 u102 102) u106 106) 110) u112 112),Z3735⟩,⟨(R u1 Z420 1),Z1424,(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z648,(R Z1768 u36 36),Z2990,Z3993⟩,⟨Z950,(R u48 Z2026 48),Z3467,Z4103⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R (R u48 Z2460 48) u64 64),Z3794⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2769,Z3924⟩,⟨Z726,(R u100 (R u98 Z1829 98) 100),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨(R u82 Z1007 82),Z2088,Z3560,Z4125⟩⟩,⟨⟨Z275,(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z542,(R u32 Z1516 32),(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨(R u48 Z784 48),Z1893,Z3317,Z4036⟩,⟨(R u18 Z1082 18),Z2185,Z3617,Z4157⟩⟩,⟨⟨Z342,Z1369,(R Z2671 u36 36),Z3875⟩,⟨(R Z615 u108 108),(R u32 Z1620 32),(R (R Z2933 u59 59) u61 61),Z3969⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),Z3385,Z4059⟩,⟨(R u95 Z1169 95),(R u48 Z2235 48),Z3680,(R u95 Z1169 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),Z2294,Z3697⟩,⟨Z353,(R u32 Z1395 32),(R u100 Z2681 100),Z3883⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),Z3439,Z4064⟩⟩,⟨⟨(R u65 Z125 65),Z1247,(R u63 (R u48 Z2392 48) 63),Z3759⟩,⟨(R u65 Z440 65),(R Z1441 u96 96),(R (R Z2750 u119 119) u125 125),Z3912⟩,⟨Z663,(R u100 Z1779 100),Z3004,Z3998⟩,⟨Z967,Z2047,Z3495,Z4110⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),Z2513,Z3810⟩,⟨Z519,(R u32 Z1501 32),Z2783,Z3934⟩,⟨(R Z750 u31 31),Z1854,Z3177,(R Z4022 u23 23)⟩,⟨Z1043,Z2109,Z3578,Z4131⟩⟩,⟨⟨Z309,Z1337,Z2630,Z3847⟩,⟨Z554,Z1545,Z2898,Z3956⟩,⟨(R u32 Z791 32),(R (R Z1903 u97 97) u102 102),Z3324,Z4044⟩,⟨(R u18 Z1094 18),Z2211,Z3633,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1211,(R Z2302 u61 61),Z3718⟩,⟨Z401,(R u32 Z1401 32),(R u100 Z2692 100),Z3895⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),Z2965,Z3980⟩,⟨(R u82 Z910 82),Z2011,Z3452,Z4087⟩⟩,⟨⟨(R u65 Z129 65),Z1256,(R u63 Z2399 63),Z3764⟩,⟨(R u65 Z447 65),Z1453,Z2756,Z3916⟩,⟨(R Z695 u46 46),Z1789,Z3071,Z4008⟩,⟨(R u18 Z981 18),Z2067,Z3505,Z4114⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1302 18),(R (R Z2539 u97 97) u114 114),Z3823⟩,⟨Z528,Z1506,(R (R Z2804 u102 102) u114 114),Z3940⟩,⟨(R u95 Z767 95),Z1867,(R (R (R Z3200 u46 46) u61 61) u64 64),(R Z4028 u23 23)⟩,⟨Z1059,(R u34 Z2125 34),Z3595,Z4145⟩⟩,⟨⟨Z329,Z1349,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z564,(R u127 (R u95 Z1595 95) 127),(R (R Z2909 u119 119) u128 128),Z3960⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1918 34),Z3333,Z4048⟩,⟨(R u82 Z1114 82),(R (R Z2220 u108 108) u123 123),Z3641,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1218,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z406,(R u32 Z1407 32),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z639,Z1764,Z2977,Z3984⟩,⟨Z937,(R u48 Z2020 48),Z3463,Z4097⟩⟩,⟨⟨(R u100 Z187 100),Z1268,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3787⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),Z2763,Z3921⟩,⟨(R u110 Z717 110),(R Z1798 u97 97),(R (R Z3092 u59 59) u64 64),Z4012⟩,⟨(R u82 Z997 82),Z2080,Z3546,Z4121⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z532,(R u32 Z1513 32),Z2872,Z3944⟩,⟨(R u32 Z780 32),Z1875,(R u110 Z3223 110),(R Z4032 u23 23)⟩,⟨Z1076,Z2172,Z3614,Z4153⟩⟩,⟨⟨Z335,(R (R Z1366 u31 31) u59 59),Z2656,Z3868⟩,⟨Z593,(R (R u95 Z1600 95) u96 96),Z2920,Z3964⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,Z3341,Z4054⟩,⟨(R u95 Z1157 95),(R u48 Z2229 48),Z3661,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R (R u110 (R (R Z2381 u102 102) u106 106) 110) u112 112),Z3737⟩,⟨(R u1 Z421 1),Z1429,Z2732,Z3904⟩,⟨Z651,(R Z1769 u36 36),Z2991,Z3994⟩,⟨Z952,(R u48 Z2031 48),Z3488,Z4104⟩⟩,⟨⟨(R u1 Z206 1),Z1280,Z2488,Z3799⟩,⟨(R (R Z510 u66 66) u106 106),(R u95 Z1484 95),Z2776,Z3928⟩,⟨Z735,(R u100 (R u98 Z1837 98) 100),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4016⟩,⟨(R u82 Z1008 82),Z2089,Z3561,Z4127⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z545,Z1525,(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R u32 Z785 32),Z1894,Z3318,Z4038⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3618,Z4158⟩⟩,⟨⟨Z344,Z1370,(R Z2673 u36 36),Z3879⟩,⟨(R Z616 u108 108),(R u32 Z1623 32),(R (R Z2934 u59 59) u61 61),Z3970⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),Z3390,Z4060⟩,⟨(R Z1178 u119 119),(R u48 Z2236 48),Z3684,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),(R (R Z2297 u46 46) u61 61),Z3703⟩,⟨Z377,Z1398,Z2682,Z3884⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z3977⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z3445,Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R u63 Z2394 63),Z3760⟩,⟨(R u65 Z441 65),(R Z1442 u96 96),(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨Z664,(R u100 Z1780 100),(R (R Z3015 u106 106) u114 114),Z4005⟩,⟨Z970,(R u100 Z2056 100),Z3496,Z4111⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),Z2525,Z3813⟩,⟨Z522,(R u32 Z1502 32),Z2788,Z3936⟩,⟨(R u95 Z756 95),Z1855,Z3195,(R Z4023 u23 23)⟩,⟨(R Z1044 u23 23),(R (R Z2112 u97 97) u106 106),Z3579,Z4132⟩⟩,⟨⟨Z315,Z1341,(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨Z556,Z1546,(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1906 34),Z3325,Z4045⟩,⟨(R u82 Z1103 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3635,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,(R u110 Z2307 110),Z3719⟩,⟨Z402,Z1403,(R u100 Z2693 100),Z3896⟩,⟨Z632,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2966,(R Z3981 u23 23)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2013 48),Z3456,Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1259,(R u63 Z2401 63),Z3765⟩,⟨(R u65 Z449 65),Z1455,Z2757,Z3917⟩,⟨(R u110 Z713 110),Z1790,Z3085,Z4009⟩,⟨(R u18 Z982 18),Z2070,Z3517,Z4116⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z529,Z1507,(R (R Z2805 u102 102) u114 114),Z3941⟩,⟨(R Z772 u111 111),Z1868,(R (R (R Z3201 u46 46) u61 61) u64 64),(R Z4029 u23 23)⟩,⟨Z1065,(R u34 Z2131 34),Z3596,Z4147⟩⟩,⟨⟨Z330,(R Z1362 u31 31),Z2647,Z3860⟩,⟨Z565,(R u127 (R u95 Z1597 95) 127),(R (R Z2910 u119 119) u128 128),Z3961⟩,⟨Z804,Z1958,Z3335,Z4049⟩,⟨(R u82 Z1115 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3642,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R u110 Z2365 110),Z3730⟩,⟨(R u1 Z411 1),(R u32 Z1412 32),(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨Z640,Z1765,Z2978,Z3985⟩,⟨(R Z938 u23 23),Z2021,Z3464,Z4099⟩⟩,⟨⟨Z194,Z1271,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3789⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2767,(R Z3922 u23 23)⟩,⟨Z718,(R u100 (R u98 Z1826 98) 100),(R (R Z3093 u59 59) u64 64),Z4013⟩,⟨(R u82 Z998 82),Z2083,Z3553,Z4122⟩⟩,⟨⟨Z244,(R u82 Z1319 82),Z2594,Z3831⟩,⟨Z536,(R u32 Z1514 32),Z2875,Z3945⟩,⟨(R u48 Z781 48),Z1877,(R (R Z3225 u125 125) u128 128),(R Z4033 u23 23)⟩,⟨(R u18 Z1077 18),Z2174,Z3615,Z4154⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),Z2665,Z3873⟩,⟨(R Z613 u108 108),(R u32 Z1617 32),Z2921,Z3965⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3372,Z4055⟩,⟨(R u95 Z1160 95),(R u48 Z2230 48),Z3663,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R u63 (R u48 Z2385 48) 63),Z3739⟩,⟨(R u1 Z423 1),Z1430,Z2736,Z3907⟩,⟨Z653,(R Z1770 u36 36),Z2992,Z3995⟩,⟨Z961,(R Z2034 u36 36),Z3489,Z4106⟩⟩,⟨⟨(R u1 Z207 1),Z1282,Z2499,Z3800⟩,⟨Z512,(R u95 Z1487 95),Z2778,Z3929⟩,⟨(R Z747 u31 31),(R u100 (R u98 Z1841 98) 100),(R (R Z3119 u123 123) u128 128),(R Z4017 u23 23)⟩,⟨(R u82 Z1009 82),Z2102,Z3572,Z4128⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z547,Z1533,(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨(R u48 Z786 48),Z1898,Z3319,Z4039⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3619,Z4159⟩⟩,⟨⟨Z345,(R u95 Z1372 95),Z2678,Z3880⟩,⟨(R Z617 u108 108),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2935 u59 59) u61 61),Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3395,Z4061⟩,⟨Z1182,(R u48 Z2242 48),Z3686,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
