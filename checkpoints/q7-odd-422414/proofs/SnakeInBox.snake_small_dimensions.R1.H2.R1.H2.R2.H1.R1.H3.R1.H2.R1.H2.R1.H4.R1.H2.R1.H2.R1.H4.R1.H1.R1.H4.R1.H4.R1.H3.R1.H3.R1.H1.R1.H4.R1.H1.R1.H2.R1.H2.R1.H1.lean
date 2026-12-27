import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2563613 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 103916399648939) (lf 7449731119) (lf 17314234374)) (node (lf 3246879176145877778452) (lf 129207314800843) (lf 3326245) (lf 3246879176145877778452)) (node (lf 12081004712) (lf 16443449557) (lf 126456320278586) (lf 12081004712)) (node (lf 3288719401) (lf 123709890928797) (lf 3288719401) (lf 3288719401))) (node (node (lf 1663131) (lf 499741) (lf 136905641320629) (lf 1663131)) (node (lf 6107127827) (lf 8707854109071898132620) (lf 100065222246416) (lf 6107127827)) (node (lf 15637749927) (lf 118761685926038) (lf 136353804124246) (lf 15637749927)) (node (lf 133603213631667) (lf 778319) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13892968591) (lf 1745101) (lf 136905641107641) (lf 13892968591)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 123155503644696) (lf 8117414157133615890572)) (node (lf 15772000427) (lf 123709622509721) (lf 136355146301546) (lf 15772000427)) (node (lf 1499191) (lf 1892455) (lf 1499191) (lf 1499191))) (node (node (lf 117110136316053) (lf 15638012103) (lf 67077457805372) (lf 117110136316053)) (node (lf 6509830161) (lf 63228026216531) (lf 123156980039726) (lf 6509830161)) (node (lf 15906218125) (lf 120960977617098) (lf 15906218125) (lf 15906218125)) (node (lf 8120639541) (lf 4501501008774590709802) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 110511187435657) (lf 103366643826858) (lf 4501537042520552914994) (lf 110511187435657)) (node (lf 88520954929289) (lf 1053962173398221003) (lf 3309875) (lf 88520954929289)) (node (lf 127005338443943) (lf 9003002018649834406036) (lf 136351925076026) (lf 127005338443943)) (node (lf 97318524493969) (lf 1008927827197264028) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13758505101) (lf 103916332548252) (lf 8121147495) (lf 13758505101)) (node (lf 120409073885339) (lf 4058707078566841499662) (lf 119856431841296) (lf 120409073885339)) (node (lf 12416524425) (lf 53332287348809) (lf 1785946) (lf 12416524425)) (node (lf 3825639475) (lf 436900846807679008) (lf 3825639475) (lf 3825639475))) (node (node (lf 114910844690577) (lf 12027736546106405347334) (lf 1121530463204868280) (lf 114910844690577)) (node (lf 51679194202126) (lf 114912858316945) (lf 136349643374616) (lf 51679194202126)) (node (lf 15772115115) (lf 123709622493337) (lf 15772115115) (lf 15772115115)) (node (lf 101717107957911) (lf 128108608413863) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1677910035) (lf 15638143177) (lf 2031840) (lf 1677910035)) (node (lf 6509830169) (lf 133605361377491) (lf 117659958689846) (lf 6509830169)) (node (lf 61026184060943) (lf 120410617757850) (lf 61026184060943) (lf 61026184060943)) (node (lf 101717107875993) (lf 129758144315562) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1171597) (lf 1548349) (lf 133605898215603) (lf 1171597)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 3211591) (lf 7969714099905612644488)) (node (lf 126455515512999) (lf 4353854988144777773126) (lf 126457662455886) (lf 126455515512999)) (node (lf 97318323159184) (lf 6510338135) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 3154255887) (lf 3825606689) (lf 7986896983) (lf 3154255887)) (node (lf 121508719763613) (lf 114912858300559) (lf 1179664) (lf 121508719763613)) (node (lf 1400875) (lf 53332287332377) (lf 1835104) (lf 1400875)) (node (lf 12148170901) (lf 15101206689) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674638256168252850316) (lf 127008023109831) (lf 1007675) (lf 7674638256168252850316)) (node (lf 2214830105) (lf 123709085556881) (lf 117658213859356) (lf 2214830105)) (node (lf 4094009387) (lf 1794139) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 127558852591782) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3691175955) (lf 58829979639883) (lf 3227907) (lf 3691175955)) (node (lf 123705863905425) (lf 133055538446547) (lf 128655075131446) (lf 123705863905425)) (node (lf 97318524477583) (lf 6510321749) (lf 97318524477583) (lf 97318524477583)) (node (lf 136901614182553) (lf 15906717900) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1269903) (lf 499771) (lf 133605831098546) (lf 1269903)) (node (lf 1269787) (lf 15906513101) (lf 3187075) (lf 1269787)) (node (lf 3825606697) (lf 119311441748119) (lf 119861129461846) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 6376087631) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5301985295) (lf 3758489632) (lf 7986667575) (lf 5301985295)) (node (lf 8117288054694580748428) (lf 114363102478478) (lf 102264782405656) (lf 8117288054694580748428)) (node (lf 11745468587) (lf 136903762043093) (lf 133056342933606) (lf 11745468587)) (node (lf 16443187381) (lf 133606435250403) (lf 16443187381) (lf 16443187381))) (node (node (lf 1812127763) (lf 1646665) (lf 8255266907) (lf 1812127763)) (node (lf 2214797329) (lf 1008921229322190992) (lf 128653330300956) (lf 2214797329)) (node (lf 12685025453) (lf 4501428942933745811482) (lf 12685025453) (lf 12685025453)) (node (lf 3825655849) (lf 136904835670185) (lf 3825655849) (lf 3825655849))) (node (node (lf 118209782161559) (lf 13893214411) (lf 3178789) (lf 118209782161559)) (node (lf 160532187676712) (lf 14832804051) (lf 113262180548666) (lf 160532187676712)) (node (lf 96768768655502) (lf 123709890977997) (lf 96768768655502) (lf 96768768655502)) (node (lf 32439015923739) (lf 7449960527) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 1006706695) (lf 103916399648923) (lf 1990771) (lf 1006706695)) (node (lf 3246879176145877778440) (lf 14698537163) (lf 3244331) (lf 3246879176145877778440)) (node (lf 1368103) (lf 16443482325) (lf 128655343566906) (lf 1368103)) (node (lf 3288719377) (lf 123709890863261) (lf 3288719377) (lf 3288719377))) (node (node (lf 1663147) (lf 103916399665309) (lf 134706416484532) (lf 1663147)) (node (lf 6107389979) (lf 1695823) (lf 102264245534736) (lf 6107389979)) (node (lf 12416589993) (lf 118761685827734) (lf 123159932829786) (lf 12416589993)) (node (lf 102266796671155) (lf 1843297) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 113261375783055) (lf 14228750536) (lf 16712016089) (lf 113261375783055)) (node (lf 2214813711) (lf 53331750412361) (lf 126454038577176) (lf 2214813711)) (node (lf 12550791339) (lf 136903762043081) (lf 1982578) (lf 12550791339)) (node (lf 531455546046693398) (lf 4353927053985891008550) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 116560313385109) (lf 13490512009) (lf 974959) (lf 116560313385109)) (node (lf 794657) (lf 120410953392339) (lf 1425454) (lf 794657)) (node (lf 8707709976289488486540) (lf 990912328639266970) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120639513) (lf 130307900137643) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 110512261243017) (lf 103366643826842) (lf 4501537041969656250418) (lf 110512261243017)) (node (lf 119307817394327) (lf 5436448843) (lf 3350935) (lf 119307817394327)) (node (lf 127005875314855) (lf 1761367) (lf 117661569302606) (lf 127005875314855)) (node (lf 97318457409704) (lf 995415378645057692) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 112710479126669) (lf 103916332482716) (lf 8121147479) (lf 112710479126669)) (node (lf 14698373275) (lf 4058707078566841466894) (lf 123154966773776) (lf 14698373275)) (node (lf 15637881001) (lf 66526963769431) (lf 133055537627226) (lf 15637881001)) (node (lf 4094107701) (lf 15101305049) (lf 4094107701) (lf 4094107701))) (node (node (lf 6493974569610265067656) (lf 118211393167559) (lf 1007731) (lf 6493974569610265067656)) (node (lf 51679194169358) (lf 123709085573321) (lf 100066027552796) (lf 51679194169358)) (node (lf 1053944579064430763) (lf 136903762026649) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100617327796375) (lf 127008828350631) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1677910023) (lf 14564270217) (lf 3162371) (lf 1677910023)) (node (lf 88521223381137) (lf 119861130461395) (lf 119858981978166) (lf 88521223381137)) (node (lf 495422350444281870) (lf 1810525) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 136901614297257) (lf 129207784521898) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 1269901) (lf 4094124085) (lf 134156727894226) (lf 1269901)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 3244363) (lf 7969822190145161576596)) (node (lf 126456052383911) (lf 4353854988144777773078) (lf 128656685744206) (lf 126456052383911)) (node (lf 1466419) (lf 6510338127) (lf 1466419) (lf 1466419))) (node (node (lf 5301739535) (lf 4026990640) (lf 7986896951) (lf 5301739535)) (node (lf 121508719730837) (lf 114912858267791) (lf 136349106503696) (lf 121508719730837)) (node (lf 58827831894059) (lf 66526963769417) (lf 136354475212896) (lf 58827831894059)) (node (lf 16443154611) (lf 1013430876934635680) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638256168252850312) (lf 117661570236615) (lf 8255332459) (lf 7674638256168252850312)) (node (lf 2214830097) (lf 123709085524113) (lf 119857237147676) (lf 2214830097)) (node (lf 11879686315) (lf 51133398278171) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 127008761233574) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3691175943) (lf 1486246157188956235) (lf 3293443) (lf 3691175943)) (node (lf 123156108116120) (lf 6241853525) (lf 1490998) (lf 123156108116120)) (node (lf 96218744414351) (lf 6510321741) (lf 96218744414351) (lf 96218744414351)) (node (lf 1116994424628740264) (lf 15906717868) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 1400975) (lf 4094124061) (lf 2007157) (lf 1400975)) (node (lf 3959660571) (lf 15906611405) (lf 3219847) (lf 3959660571)) (node (lf 11879653543) (lf 119311441649815) (lf 126458199326806) (lf 11879653543)) (node (lf 102816619602099) (lf 778331) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 11745239183) (lf 178126521466952) (lf 2039929) (lf 11745239183)) (node (lf 8117414157133615939732) (lf 114363102445710) (lf 113259898847256) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 119311441764505) (lf 136354877866086) (lf 129204361732267)) (node (lf 12685058197) (lf 15705358563) (lf 12685058197) (lf 12685058197))) (node (node (lf 3422773267) (lf 5436416009) (lf 8255266875) (lf 3422773267)) (node (lf 270361) (lf 1008921229322158224) (lf 1277980) (lf 270361)) (node (lf 15906250925) (lf 4501428942383386017818) (lf 15906250925) (lf 15906250925)) (node (lf 3825655833) (lf 128108541313192) (lf 3825655833) (lf 3825655833))) (node (node (lf 12215058583) (lf 129207314784459) (lf 3195173) (lf 12215058583)) (node (lf 1417385) (lf 16443416787) (lf 117660227125306) (lf 1417385)) (node (lf 96218677297294) (lf 123709890977949) (lf 96218677297294) (lf 96218677297294)) (node (lf 549472143847866410) (lf 7449960495) (lf 549472143847866410) (lf 549472143847866410))))) (node (node (node (node (lf 2617434119) (lf 102816351084699) (lf 4501537042520553046098) (lf 2617434119)) (node (lf 84122774184073) (lf 15772278987) (lf 3211569) (lf 84122774184073)) (node (lf 56628540203047) (lf 14832803989) (lf 1523770) (lf 56628540203047)) (node (lf 11215841098488869093392) (lf 1008927827197329612) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 909820593553129612) (lf 103916399599773) (lf 136355885252788) (lf 909820593553129612)) (node (lf 12550643867) (lf 44535523139599) (lf 113259361976336) (lf 12550643867)) (node (lf 11879653513) (lf 118211594469526) (lf 126458467762266) (lf 11879653513)) (node (lf 133053122248883) (lf 436900847076180000) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 114908697043081) (lf 1630279) (lf 16712016057) (lf 114908697043081)) (node (lf 1812127759) (lf 53331750412305) (lf 128653061865496) (lf 1812127759)) (node (lf 129205167055019) (lf 119311441666201) (lf 2031736) (lf 129205167055019)) (node (lf 531455546046595094) (lf 128108608643271) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 116560313417877) (lf 14564335817) (lf 67078129041502) (lf 116560313417877)) (node (lf 2214830097) (lf 133605092925651) (lf 102266795671606) (lf 2214830097)) (node (lf 1433647) (lf 120960977617050) (lf 1433647) (lf 1433647)) (node (lf 101717107974297) (lf 129758144512202) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 109962438246537) (lf 103366643761306) (lf 134706483716275) (lf 109962438246537)) (node (lf 101715094462601) (lf 6241755211) (lf 3178821) (lf 101715094462601)) (node (lf 127005875364007) (lf 47834326425623) (lf 119860592590926) (lf 127005875364007)) (node (lf 97318457409680) (lf 1008927826794610844) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 1171471) (lf 103915929829532) (lf 8121147447) (lf 1171471)) (node (lf 119859250954395) (lf 4058707078016750108686) (lf 126453501706256) (lf 119859250954395)) (node (lf 15637749897) (lf 53332287348761) (lf 126458870415456) (lf 15637749897)) (node (lf 12416622771) (lf 15101305041) (lf 12416622771) (lf 12416622771))) (node (node (lf 7674566190327676371080) (lf 127007486189767) (lf 1007723) (lf 7674566190327676371080)) (node (lf 51678791516174) (lf 114912858284177) (lf 102265050841116) (lf 51678791516174)) (node (lf 1417261) (lf 123709622395033) (lf 1417261) (lf 1417261)) (node (lf 101167352135846) (lf 127558852821190) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 3691192343) (lf 15638012041) (lf 3187075) (lf 3691192343)) (node (lf 123705863938201) (lf 133055269994707) (lf 123157516910646) (lf 123705863938201)) (node (lf 495422350444249102) (lf 6510321755) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 136901614297241) (lf 1941613) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1400973) (lf 4094124077) (lf 134156727894194) (lf 1400973)) (node (lf 7969822190145161576584) (lf 15906480331) (lf 3318163) (lf 7969822190145161576584)) (node (lf 126456052433063) (lf 4353854988144777674774) (lf 1687630) (lf 126456052433063)) (node (lf 63225878470707) (lf 794719) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 4026990624) (lf 7986798679) (lf 43433863553039)) (node (lf 121508719730829) (lf 114363102478534) (lf 85772107743256) (lf 121508719730829)) (node (lf 1342130966160048171) (lf 53332287234073) (lf 128658296356966) (lf 1342130966160048171)) (node (lf 12685090997) (lf 1859683) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638256168252833928) (lf 126457663258823) (lf 8255332443) (lf 7674638256168252833928)) (node (lf 270365) (lf 1008921229322191048) (lf 123155772080156) (lf 270365)) (node (lf 12684992683) (lf 4501428942933745877066) (lf 12684992683) (lf 12684992683)) (node (lf 1515577) (lf 136904835915977) (lf 1515577) (lf 1515577))) (node (node (lf 5838659591) (lf 120410416455883) (lf 3326211) (lf 5838659591)) (node (lf 123156108116112) (lf 6241820693) (lf 133053121708086) (lf 123156108116112)) (node (lf 96768768688294) (lf 6510321693) (lf 96768768688294) (lf 96768768688294)) (node (lf 1116994424494424216) (lf 15906472108) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 1663119) (lf 499765) (lf 8121131123) (lf 1663119)) (node (lf 6107144219) (lf 14832738445) (lf 83572547584016) (lf 6107144219)) (node (lf 12416524455) (lf 118211661586583) (lf 1753174) (lf 12416524455)) (node (lf 133602945179827) (lf 6376054863) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13892722831) (lf 1679561) (lf 16712114393) (lf 13892722831)) (node (lf 8117414157133615939724) (lf 113813011087502) (lf 117657945423896) (lf 8117414157133615939724)) (node (lf 12550774955) (lf 123709622509769) (lf 1917034) (lf 12550774955)) (node (lf 16443220149) (lf 16242229475) (lf 16443220149) (lf 16443220149))) (node (node (lf 99516339658901) (lf 14027399367) (lf 8255135803) (lf 99516339658901)) (node (lf 6509830169) (lf 1008921229187940496) (lf 136349911810076) (lf 6509830169)) (node (lf 12684992653) (lf 121510733439179) (lf 12684992653) (lf 12684992653)) (node (lf 8120639543) (lf 136355079848104) (lf 8120639543) (lf 8120639543))) (node (node (lf 14362542231) (lf 14698520779) (lf 3227941) (lf 14362542231)) (node (lf 1482921) (lf 14295916693) (lf 119859250413626) (lf 1482921)) (node (lf 1450033) (lf 121510733455517) (lf 1450033) (lf 1450033)) (node (lf 549472143847866394) (lf 7449927759) (lf 549472143847866394) (lf 549472143847866394))))) (node (node (node (node (lf 92919001391241) (lf 846779546229620890) (lf 4501537042520553046066) (lf 92919001391241)) (node (lf 119307280507029) (lf 15772377291) (lf 3162419) (lf 119307280507029)) (node (lf 100617059377319) (lf 16443416725) (lf 133053390143546) (lf 100617059377319)) (node (lf 97318524526737) (lf 1008927827197329564) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 10537279629) (lf 103916332548268) (lf 8121147507) (lf 10537279629)) (node (lf 14698127515) (lf 4058707078566841499718) (lf 117657408552976) (lf 14698127515)) (node (lf 15637815465) (lf 1777753) (lf 128657491050586) (lf 15637815465)) (node (lf 133053390684339) (lf 436900847076114464) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 114910844559497) (lf 56630687948871) (lf 136904835801273) (lf 114910844559497)) (node (lf 51679194202134) (lf 123709085573325) (lf 1245208) (lf 51679194202134)) (node (lf 15772016811) (lf 136903762043033) (lf 136355683172466) (lf 15772016811)) (node (lf 531454995955236886) (lf 128108608643239) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 1237015) (lf 15638077641) (lf 2040033) (lf 1237015)) (node (lf 6509830173) (lf 133605361361107) (lf 113261912113206) (lf 6509830173)) (node (lf 26941189349391) (lf 120960977551514) (lf 26941189349391) (lf 26941189349391)) (node (lf 136901614297269) (lf 129758144512170) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 109962438312073) (lf 102816283967642) (lf 134706483585203) (lf 109962438312073)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 3342661) (lf 6789122479188201341064)) (node (lf 100067236446375) (lf 65426781003799) (lf 123159127523406) (lf 100067236446375)) (node (lf 97318457376912) (lf 6510338139) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 1140973575) (lf 4094107697) (lf 7986896999) (lf 1140973575)) (node (lf 121508719730843) (lf 114912858300615) (lf 128652524994576) (lf 121508719730843)) (node (lf 8560118009301034123400) (lf 66526963769429) (lf 128657893703776) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 15101304993) (lf 12685058227) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 127008023060679) (lf 1007707) (lf 7674638247921714299016)) (node (lf 1318945) (lf 123709085573265) (lf 113260167282716) (lf 1318945)) (node (lf 3288703019) (lf 136903761928345) (lf 3288703019) (lf 3288703019)) (node (lf 101167352135830) (lf 127558852821158) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 5838675991) (lf 1663051) (lf 3195139) (lf 5838675991)) (node (lf 123705863938193) (lf 133055538430163) (lf 126456051843126) (lf 123705863938193)) (node (lf 495421800352890894) (lf 6241869853) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 136901614280857) (lf 130307900154029) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 1663117) (lf 4094124061) (lf 134156727763122) (lf 1663117)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 3252619) (lf 7969822190145161560200)) (node (lf 3825541159) (lf 4353854987594686316566) (lf 133054732320846) (lf 3825541159)) (node (lf 11289920813158069854226) (lf 6376087639) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 3154239495) (lf 4026925088) (lf 7986798647) (lf 3154239495)) (node (lf 6936696433977169445004) (lf 936862535504150670) (lf 100065759117336) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 123709622509781) (lf 1884262) (lf 102816082665643)) (node (lf 12416622741) (lf 63229100089443) (lf 12416622741) (lf 12416622741))) (node (node (lf 1812111379) (lf 126458200129735) (lf 8255332411) (lf 1812111379)) (node (lf 6509830173) (lf 941365585509941392) (lf 126454307012636) (lf 6509830173)) (node (lf 15906218155) (lf 4501428942933745877018) (lf 15906218155) (lf 15906218155)) (node (lf 3825655861) (lf 136904835915945) (lf 3825655861) (lf 3825655861))) (node (node (lf 5838921751) (lf 129206509478091) (lf 3350935) (lf 5838921751)) (node (lf 123156108083344) (lf 14564368595) (lf 136351656640566) (lf 123156108083344)) (node (lf 96768768688270) (lf 123709890978005) (lf 96768768688270) (lf 96768768688270)) (node (lf 1531963) (lf 7449960551) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1400987) (lf 499757) (lf 136905641320661) (lf 1400987)) (node (lf 3959644179) (lf 15906480269) (lf 85771570872336) (lf 3959644179)) (node (lf 11342766217) (lf 118761685926086) (lf 133055269191766) (lf 11342766217)) (node (lf 133603213615283) (lf 778327) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 113811198713999) (lf 1745097) (lf 16712114361) (lf 113811198713999)) (node (lf 8117414155484147122316) (lf 1712209) (lf 119856968712216) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 136904298930391) (lf 133056611369066) (lf 129205167038635)) (node (lf 9002857885867424759956) (lf 16242262243) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 117108525703317) (lf 14564270279) (lf 67077994676284) (lf 117108525703317)) (node (lf 270353) (lf 1728595) (lf 100067235512366) (lf 270353)) (node (lf 15906349229) (lf 121510733439131) (lf 15906349229) (lf 15906349229)) (node (lf 3825639449) (lf 1925227) (lf 3825639449) (lf 3825639449))) (node (node (lf 14362787991) (lf 15772262603) (lf 3309861) (lf 14362787991)) (node (lf 1482925) (lf 14832836821) (lf 123157785346106) (lf 1482925)) (node (lf 3288719405) (lf 121510733389981) (lf 3288719405) (lf 3288719405)) (node (lf 549472143847800858) (lf 7449927727) (lf 549472143847800858) (lf 549472143847800858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x90a2a4c2e9063d 0x97415c454b84ca 0xffc271454d857a 0x28c063454f8a6e) (w 0x154e00d82b88aa3 0x155601f82c90571 0xfa22abc3b90799 0xd1412145598036)) (q (w 0x15761ca83a88ab7 0xd822afc11d039d 0x4841ee45618502 0x159617483608ac7) (w 0xaec2b3c2910a95 0x15ae00e82ba8ad3 0xb2616482cd0485 0xb3615e854d04ad))) (q (q (w 0x8222b6c14502f5 0x85c269456f8342 0x19c0e74571846a 0x116422d84fc8ae7) (w 0x10a4215851a8aeb 0x15e61fb85368aef 0x15dc29d84350a41 0x15ee05180c88aef)) (q (w 0x10e427b457d81c6 0x10b4274457f8856 0xaf22bfc57f0a42 0x10b427745698ad2) (w 0x10dc29d45818852 0x13ca2c0c58109ee 0xd9a2c1c5370216 0x161614182bd0032)))) (q (q (q (w 0x12aa2c3c13302d5 0x14922c4c0e301be 0x121a2c5c51904a2 0x3e40cb84790932) (w 0x121e10c8232832f 0xc8a0dcc1b90849 0xfa22c6c25d04ca 0x32a2c7c177003a)) (q (w 0x164e06e859180da 0x8d22cac1ad0345 0x4341e745978432 0x166e22784fc8b33) (w 0x167605280a709f9 0xad22cfc2cb0485 0xde42cf45a184a2 0x156e19d855a8b3f))) (q (q (w 0x7f22d1c2c70485 0x4e40bb45a58326 0x16a608681d28b4f 0x8ea2d5c44b08bd) (w 0x11dc24045ad891a 0x1040bd447781f2 0x16be00c817a8903 0x82c2d8c01f0411)) (q (w 0x16d60a283e88b67 0xd5a2dbc3b907cd 0x2cc03245b985c2 0xad22ddc1bb060a) (w 0x149a2dec2bb003a 0x15d62ba850308ba 0x8c2dfc10d02f5 0xaec15c82570b83))))) (q (q (q (q (w 0xb8429245c38082 0x112c23245c58a72 0x17260d880648b8f 0x172e020814302ed) (w 0x147a2e6c3f70a79 0x138a2e7c435085e 0x174e29e85d187f6 0x175601083e9077d)) (q (w 0x138627083fb0a5d 0x175e26a836f0a45 0x17660aa815f07d1 0xb722edc29907e9) (w 0x8d22eec23f0482 0x4cc0ff45df8442 0xda22f1c21b0bc3 0x7f22f2c26f05be))) (q (q (w 0x6c02545e7832a 0x3fc0f945e9802a 0x6d410545eb81f6 0x126423545ed835a) (w 0x3e400084790933 0x11b423580008bdf 0x11b617c838c88d7 0x8d22f8c17d046d)) (q (w 0x77426445f38422 0x841f544c983b6 0xa0415e45f5803e 0x6c00e83ea8bef) (w 0x17ee082816c8bf3 0x70a2fec1dd0471 0x5640bb45ff80da 0x46c0bb460182aa)))) (q (q (q (w 0x181616f840a8c07 0xda22cfc3770b3d 0x60c25846078502 0xc8a305c4e30c13) (w 0xda2306c33d0496 0x157c088460f85d2 0x184612882bc8abf 0xae2309c37906cd)) (q (w 0xde412146158032 0x18661bc83608c2f 0x64230dc2ff0485 0xcf4121461d81fe) (w 0x1074202461f866e 0x188607d81f4880b 0x90a311c29306c9 0xddc30b462585f2))) (q (q (w 0x63c07d818c8c4f 0x63e0ca8408831b 0x10261b0802106c9 0x168a157c2af063d) (w 0x47408845a38596 0x157e2af81d28c53 0x8ec00084990919 0x12660de8424891b)) (q (w 0x83a315c1a103a5 0x106c22f462d8342 0x18c612f82528c5f 0xe1e1c382410711) (w 0xc821c4c0210579 0xc0c209463385d2 0x18de17383650c6b 0x128210bc217046d)))))) (q (q (q (q (q (w 0x13a26fc4df0062 0x182a31cc297053a 0xda231dc17d02ee 0x68420c46238c46) (w 0x18fe1e583bc8c7b 0xf42320c42708c9 0x102a321c26704ba 0xc221f0c3e103f2)) (q (w 0xd62184c31d0636 0xd2412146458146 0x2741ac4349869a 0x8221a6c45904e2) (w 0x322323c1b3037a 0x26c06346498066 0x127406984b48c97 0x1936128832481a7))) (q (q (w 0x193e227836d06b1 0x1852301c60302f5 0x10a423246158042 0x194e0d084148ca3) (w 0x195601982c50551 0x31a32bc0330195 0x9c012465980ee 0x19760a4862c8cb7)) (q (w 0xe9232fc2c30751 0x46c088466186da 0x19961ba83a48cc7 0x119211dc48f0475) (w 0xf6c224448f88a2 0x19a601680ca8ccf 0xe92335c44f08c9 0x55c1fa466d81d2)))) (q (q (q (w 0x19c612a831e8cdf 0x442339c1110399 0x7ea33ac1cd01fa 0x28c1ab46778432) (w 0x19ee12a83228cf3 0xd52188c2470621 0xe6c232467d871e 0x1a0609181d08cff)) (q (w 0x1a0e1f5801f06cd 0x1a161eb810b079d 0x1a1e210819d0829 0xf4a344c2530799) (w 0xfaa2b1c3cd0ac6 0x19f2345c2850aa6 0x2641ab467d86da 0x19ae1c7866a8d1b))) (q (q (w 0x1862220c441039d 0x4841ed461984f6 0x10840ce84168d1f 0x19fe227867e8d23) (w 0x104c20c81b30849 0x1a560a483e88d27 0x191234bc0ab06d1 0xcdc338464588ba)) (q (w 0x1a6e01183e48d33 0x94418f469d87ce 0x16dc1dc869a8d3f 0xc4621a83108d37) (w 0x1262350c1e30469 0xe542c944998606 0x15461cd85508b27 0x15f2327c38f0c9d))))) (q (q (q (q (w 0x11442f1457d872a 0xe461c883148bc7 0x1922351c44f06a9 0xe3c33046498742) (w 0x1a961ca80c68cc3 0x2353c43908c9 0x11d4000447388e6 0x11be237800088eb)) (q (w 0x3e2000c4710001 0x11ec07c447188f2 0x11ee23e80f888f3 0x11ba07cc47f01f1) (w 0x126c23c446f8936 0x624b800088f3 0x11ca23dc49708f5 0x122c23a4473892a))) (q (q (w 0x11f61cf865888eb 0x175223fc39b0c89 0xe74188448b803e 0x12561fb84648623) (w 0x119224bc1c90b29 0x9c41aa449b88b2 0x175610c82368b2b 0x18d2244c4730911)) (q (w 0xbec20c463585f2 0xfe424d4645882a 0x87e10f84768937 0x18a1a6c36f0699) (w 0x16ca32cc0bd0376 0xb7c20b46a98342 0x1ab603b80ca8d57 0xfaa351c2710d45)))) (q (q (q (w 0x1ac61f286af8cde 0x11922b9c1930ae5 0x112c32046b388a6 0x1ad60d381cc8c83) (w 0xa9e1fc8271054d 0x1ac235bc2210d41 0x26423e46b18502 0x2741b783568d73)) (q (w 0x1af622a83548d77 0xe9235fc2ef063d 0x93c1e646c181c6 0x1b160f281ce8d87) (w 0xf92363c3b90d25 0x93c19146c98772 0x1b3603c83228d97 0x1b3e14380a706cd))) (q (q (w 0x183a368c24f063d 0xa1c1b346d3814e 0x5241f546d58156 0x1a0e14386828daf) (w 0x1b661e98261079d 0x19d621281b90ce9 0x83c10681af0349 0x1b6e052820c834b)) (q (w 0x93c35f46dd8292 0x6840e646df847e 0x1b8e03280968dc3 0xe9a372c2710551) (w 0x75411a46e786ea 0xdfc1be82428dd3 0xfac14d866e8dd7 0x120c09a466f87ca))))))) (q (q (q (q (q (q (w 0x43c1e7413588f6 0x7440d681a688f7 0xc9c1d4448383a6 0x93c1a183228753) (w 0x159e17b85668ddb 0x1bbe1a183390485 0x90a361c3d50d85 0x152a378c34f0696)) (q (w 0x108a2a5c2ff052e 0xdac34646f3837a 0x110622084148d1b 0x82a37ac2970485) (w 0x67c20b46f78342 0xbac20946f98842 0x19ce0d086728df7 0xf321edc12707b5))) (q (q (w 0x11e424246fd84a2 0xf415e4185830a 0xc0c17d856088f3 0x158601e82b8890b) (w 0x168224ac4530929 0x754224456b8ad6 0x1c060de820a8dff 0x1afa381c6eb06cd)) (q (w 0x1842382c23f0496 0x18541b34707850a 0x1c2e14185a08e13 0xc922d5c41d0b55) (w 0x6a40cb470d85be 0x1c3e149861a832f 0xf4388c2850571 0x1c5620f84128e27)))) (q (q (q (w 0x9dc15a471785ca 0x1c6603b855084ef 0x68a38dc24b0b79 0xa4c312471d835e) (w 0x1c7e17b82ee8c4b 0x1c861e682690ac5 0x1532391c2990485 0x92c2a447258506)) (q (w 0x1ca6125831e8e4f 0x158a35ec2e10d79 0x3fc1fa472b8772 0x50c106472d884a) (w 0x1cc61a083228e5f 0xc820f1c1e309ed 0x83a1d4c3930752 0xee41f54733828a))) (q (q (w 0x89411181008e6b 0x78410e82348e6f 0xe0c1c0824283c3 0x5fc0c080f88e73) (w 0x1cee06a823681f3 0x1cf610681af041d 0xc0618082f70825 0xc0239fc1450419)) (q (w 0x10415e43018772 0x1d0e17b82ea8e83 0x1d16301811302f5 0x185a31fc4030c7d) (w 0xee4357461785fe 0x108420a46af8d92 0x4240ba4747833e 0x1d2e081816c8e93))))) (q (q (q (q (w 0x1a2a3a6c29705b9 0x14c23a7c2430532 0x6bc1164395872a 0x1bd23a9c1590ea3) (w 0x1bd61b4836705f2 0x6cc0d1475584ba 0x1d123abc4190826 0x159c1914759803e)) (q (w 0x97c12a45678576 0x10623adc3250642 0x6cc20c475d85d2 0x17ba209c2e90826) (w 0x68c20c415182a2 0x6922f7c2e90826 0x4340e8475f8286 0x94401187448ec3))) (q (q (w 0x43a3b1c2bb0572 0x1d961e683d30242 0xfd2072c0e5042d 0x9441e942178536) (w 0xaf43aa82b88ecf 0x1da612782428eab 0x73a3b5c2510ec9 0x44407e811d034e)) (q (w 0xed41e1476d8906 0x18442b3864c8787 0x9441e8456784a2 0x1dc60be85d48edf) (w 0xd9a3b9c15f07e9 0x1dd634b82ed05f2 0x8da3bbc2f905d9 0x98412b47798306)))) (q (q (q (w 0x1df612f82568ef7 0x1dfe1f3829507d5 0x1e0601c80310949 0x1e0e28786610a19) (w 0xc4a3c2c0390195 0x13523c3c0770872 0x9ec30947898442 0x141404d84da8c27)) (q (w 0x13ac21c85188f17 0xf9c3b9820c8f1b 0x114433b47738efe 0x1e3e00c81768cef) (w 0x19140dc4791841a 0x44c0ba41b9882a 0x1e5636c82528f27 0xf3a3cbc3b907a5))) (q (q (w 0x6d410447998772 0x48c08e81748f37 0x1e7e17c82ea8f3b 0x1e8609b86010419) (w 0x14523cdc1ad0f35 0xdd426942c5858a 0x7430747a386da 0x1aae20d86aa8f4b)) (q (w 0x1e9e11e823f0715 0xc822ebc7a30bad 0xec0bb47a980f6 0xb4c12147ab8286) (w 0x5643c747ad85a2 0xb6a3d7c209041e 0x1b9216cc2d9047a 0xb8420542db8732)))))) (q (q (q (q (q (w 0x1ec605483648dcb 0x111c095826907b9 0x9a412f8556888f 0x1ed608581a28f67) (w 0x11ea3dbc3d7079d 0x6e40e747b987ba 0x1ef60e881a28f77 0xae23dfc2810571)) (q (w 0x8aa3e0c2cf007e 0xf72114c22901fe 0x90416b422b84ce 0xcb428547c3847e) (w 0x98433847c58976 0x6c0ba47c7863e 0x1d8e02087628f93 0x5e22c7c1470b1d))) (q (q (w 0x4840bc47c98f92 0x98c00647cb824e 0x1f3e14c83e88f9b 0x86e10d809b03f9) (w 0x139a3e8c05d012d 0xfec2c347d38072 0x185e19e86168b0f 0x1bca3eac3190e85)) (q (w 0xe7c3c346f38606 0x1aee1cd86ba8f0f 0x15ea1a6c3990699 0xe7c356457b8736) (w 0x39e07386648d5b 0xe9a332c39706b5 0xfe416d47d7871e 0xf8622b83e085b7)))) (q (q (q (w 0x1aea3ecc38f0749 0xd0c38246bb889e 0x126e1cc849a8e0b 0x1af224ac42f0929) (w 0x10c43594397872e 0x191421284148d67 0x1af614087c0884b 0xd922efc1d50bbd)) (q (w 0x94c2ab47db86d6 0x6fe11481be8fbb 0x73a114c14702ed 0x7c3c747df835e) (w 0xf3c36c83dc8fc3 0x1f9620883bc8fc7 0xfd2332c2e10cc9 0xf4a3f3c3e70efe))) (q (q (w 0xa1416647958f2a 0xefc20883688fd3 0x1fb6136800e8fd7 0x6e23f7c079039d) (w 0x42c1dd41b98342 0x1fc60d086e1084a 0x4023f9c3830c3d 0xbec21147f58336)) (q (w 0x107620e85428fef 0x11d23fcc0210419 0x2a41b3447580d6 0x1ff614386968ff7) (w 0x83c10682250fe9 0x200600c820c8fff 0x186a205c70d0815 0x1c36190832504be))))) (q (q (q (q (w 0x108a401c0190b7d 0xf9a211c1a10336 0x1f8a402c7e702b6 0x4340e64807824e) (w 0x1f6e16f87da9013 0x1aae1ab86ab08bd 0x402405c44b080d 0x402406c79b0f3a)) (q (w 0x194a407c1e703d6 0x8c30747018e02 0xd7415a4811803e 0xfec29a4813863e) (w 0x26c269481587fe 0x2066064857b102f 0x205a2f3c4570bcd 0x44c3e448178146))) (q (q (w 0x115c22985029037 0x1dc03684bc88a7 0x65421981c288af 0x12f604e84cc8387) (w 0x207625c806f09f5 0x115c25b806f09d1 0x188c386836488af 0x9a42a4481f85d2)) (q (w 0xa0c3e3426984c2 0x1c3c31a8549078a 0x188c30782690486 0x712134c2e906ca) (w 0x1f9410747c780ee 0x1a5c055814907d6 0x1f94226852e8fcb 0x208622884ff0782)))) (q (q (q (w 0x2086410844f0a45 0x113429182870a5d 0x194a410c821089e 0x8d2411c1b9087e) (w 0xfd2412c1db01b6 0x79c03d429f853e 0xe428741ef83de 0x100401c816c904f)) (q (w 0x2dc01583849053 0xc4065482b8176 0x63e170818e905b 0x161c27881050a69) (w 0xfec289458782da 0x48c0c5482f8802 0x134092818a9063 0x36c261483380a2))) (q (q (w 0x20d60d084168987 0x20de12383fd0555 0x142310c0ff0c41 0x2f241cc16102b6) (w 0xa1c1f5483b86d6 0x87610e821e907b 0x87e0a288050f21 0x1f9c402815f0f21)) (q (w 0x8ea41fc14507ce 0x191a1b8c37306e2 0x194c0d084250292 0xcce199865e8c8f) (w 0x201a32fc10d0f91 0x201e32f8599021a 0x12023d7c1430f5d 0xaea420c10d028e)))))))) (q (q (q (q (q (q (q (w 0x17e41144843805a 0x169e01d85a68453 0x1a72422c04102ed 0xa1c3f2484787ea) (w 0x18840a1880c8fcb 0x1ede08487b68c43 0xbaa424c36b08bd 0x165a425c4190c8a)) (q (w 0x1cc235484d83ba 0x86e228821a80e7 0x1d362a6874d0571 0x1ca04fc09f08d5) (w 0xe40b7407180e2 0x11ae10885e680e7 0x11441b680a30d55 0x17e400f87548d57))) (q (q (w 0x1694355484f87d6 0xfa2355c4510146 0x65a428c15302b6 0x65e0ff81fb00b6) (w 0x147a429c1310b7d 0x6d40e6451f884e 0x41c35a4855835e 0xd601a816a8d6b)) (q (w 0x15e62bc85cd0a69 0x149a2e6c1dd0469 0x14aa293c44d089e 0x10c42a3452b8896) (w 0x12240cc48578856 0x12260a186da8333 0x5e242cc0a50ffd 0x5e427146698cd2)))) (q (q (q (w 0x16e02d819890b7 0xfa20ccc0410c05 0x113c29543ef87de 0x1134225853e8a57) (w 0x217601686ac8a7f 0x12c242fc3f90a29 0xf5c1e842c5858a 0x218e181842290c3)) (q (w 0x219621c843509dd 0x4dc433c18702ed 0x13240f184b690d3 0x624083817883c7) (w 0x17ee1ff85fa8993 0xe9406383530625 0x21ae35684f286a7 0x145201ac1830069))) (q (q (w 0x774250486d8802 0xa1c1f4486f8966 0x1f5e1b687d690e3 0x136a439c36d0951) (w 0x27429448758442 0x126c26c487789b6 0x7fc0b3857a90f3 0x117405182190baa)) (q (w 0x40c0ea81d082cf 0x137243dc16d0472 0x11f243ec4cb085a 0x1dc275487f81c6) (w 0x4c40b545198a32 0x220e08586e09103 0x174a43ac8750469 0x1412442c54f0772))))) (q (q (q (q (w 0xac05c488788a2 0x222e01082a09113 0x1fba446c05f0171 0x132447c1e5033a) (w 0x15cc0fe4891804e 0x17641fa83e88ae7 0x225608e83ce9127 0x1482445c88b0179)) (q (w 0x14f228fc8570a3e 0x113c2944521889a 0x146c21b84e890af 0x10c429c44e990ca) (w 0x224228dc5cf0a36 0x47c08845cf8012 0x89c0ae80b88223 0x1b961db86e482bb))) (q (q (w 0x13ba432c1530201 0x1192277c433085e 0xcac1c848978b02 0x43c3f14391848e) (w 0x226e22885029133 0x227628281330a79 0x13e2044c089025d 0x11442cd412f8072)) (q (w 0x114422585068b37 0x22862278524913f 0x1512074c0e9098d 0xd4a451c4f3085a) (w 0x1512037c32d00de 0x18a1a9c51d0856 0x229605b80bd060a 0x191a44dc44d1135)))) (q (q (q (w 0x104433746478772 0xfa2453c36706d2 0x1c8419148a98bb6 0x140421485089157) (w 0x12a405184a2915b 0x22be06580c70062 0x14e621384290a71 0xd8a458c42f0a8d)) (q (w 0x19042a148b3814e 0x22ae12888aa8c83 0x11e245ac03d0575 0x1c2c36f48b7850a) (w 0x1bf439085630456 0x22c429d422b84a2 0x19042a245398a72 0x158e21385448a77))) (q (q (w 0x150c320c42f0a6d 0x22c612883228e17 0x86a45cc31b0c61 0xbf42e4421b8326) (w 0x1e43f783210126 0x192c2a884d28b93 0x42c09383ce9177 0x131c196851c917b)) (q (w 0x14dc21a851c917f 0x135c21a84d09183 0xfc414c8838886b 0x4b43f644d187e6) (w 0x5860b0829e8fdb 0x20da14fc1870b4d 0xe64153439d873a 0xe6621c87c6854f)))))) (q (q (q (q (q (w 0xcca2d3c19b0e01 0x6d43ef43338726 0x63e22a818e8727 0x1de201ac4010069) (w 0x37c416445581be 0x1de6200816a8e03 0x1fc23c2c3a10f09 0x3ec40d47c781fa)) (q (w 0xe3e1c786aa8fbf 0x161a0c7c439031d 0x743ba4587902a 0x55e0ab81008d57) (w 0x129e253842b0965 0x12ce280824709f1 0x1fc6291855109fd 0x34c06880d9093d))) (q (q (w 0x34e0af87e681a3 0x36627d832b09fd 0xcae29b83fd0a29 0x1043f444fb88ca) (w 0x1ad607e86b48fcf 0x1bf43b381210455 0x1b4636882428457 0x144240dc0670f09)) (q (w 0x1324080482d87f2 0x36606c8508906f 0x1f22302c1930c09 0x4c06048c3820e) (w 0xa144548710918b 0x22a614383ba8e23 0x1e92461c8c30201 0x1e9640881770f1e)))) (q (q (q (w 0x14c027802701e5 0xeec2d3842481e7 0x176a463c1a10cba 0x5dc1f482b902b6) (w 0x23260a382850082 0x1fa2463c0a5118d 0x29c38148cb807a 0x233e1d18468919b)) (q (w 0x83a468c1cb02f5 0x51c41e48819102 0x234e004804c907b 0x19ea0d8c1b1017d) (w 0x1d6c177823f05ee 0x154e01185528cf7 0x8a60a388050451 0x201610680230ee9))) (q (q (w 0x12ca416c82d0a69 0xff428944b388a2 0xb32416c82d07ee 0x4ba46ac0210032) (w 0x18d41c248d788a2 0xe861d0851491b3 0x83a1cfc39f0a39 0xe6c29448db8286)) (q (w 0x1dd605587748737 0x1c22157c2af06c1 0xed420247098506 0x237e17185a291bb) (w 0xe82470c06d0385 0x187c1ca48e38e12 0x239446f82ae91cb 0xe541d088e3058e))))) (q (q (q (q (w 0x238e1418774855f 0xabe1cd82af073d 0xeac409824b0485 0xe841ca837706f2) (w 0xeb415743a1855e 0xe6c1cf83a1072a 0x1a4c312866e855f 0x1da42a443958c6a)) (q (w 0x132c2f184e48737 0x50c3a2439f89e2 0x204e12e831e8743 0x192472c2870ac9) (w 0x6de0488095036e 0x1192473c42d09e1 0xa4c14448e9855e 0x217e42f853c8513))) (q (q (w 0x14a2099c1330ef1 0x14023bcc2af06ae 0x22ea475c4e50bf6 0xb7c3bc48bb855e) (w 0x127a476c0670642 0x19e2477c0df01aa 0x165233cc2df055e 0x38c2874595855e)) (q (w 0x23ce071852e91e3 0x12d247ac0d509a5 0x21f423244b581b6 0x123e157848e91ef) (w 0x150247cc2af0749 0x18d41c5454191ce 0x239e34d83b90536 0xe1243ec87d0935)))) (q (q (q (w 0x148a47dc23d047e 0xa6c46c48fd81c6 0x105a34dc69b0772 0xabc35145a58b4a) (w 0x236642f867e8d47 0x106c33c80a30b49 0xdac22f836b0432 0x117e0fb859b0432)) (q (w 0x14a22d2c2af09f5 0x10dc273445f88be 0x10dc27846798a22 0xdac31748ff8a6a) (w 0x1fbe0f687ee8c5f 0x240629b843709e5 0xe9a21bc4370941 0x35425a43a7855e))) (q (q (w 0x240e2148536896b 0xabc287866d0975 0xabc07483a48977 0x19b6157835681d3) (w 0x1352252c0df0949 0x1d8226ac0e301aa 0xabc06346e98dd2 0x240e4818544920b)) (q (w 0x1d92483c0671209 0x242e1dc8909849e 0x19d632981a10ce9 0x151426d86b7098d) (w 0x27443c84ce8d6f 0xd5e157858106ae 0xe1a35bc4b50d6d 0x23b40634879875e))))))) (q (q (q (q (q (q (w 0x23da063c2af0a4e 0x217c29380c7013a 0x1eea063c36b055e 0x1e40e983230796) (w 0xe1c1a080c70342 0xd5c0dc85c8818f 0x31c1dd867105be 0xd0429387a710f2)) (q (w 0xe1c22f85050d6e 0x21f426c40c786d6 0x9520dcc0d5099e 0x74c19187bb0796) (w 0x31c0dc81a100f2 0x117c28286b70682 0x23a2063c3870f4e 0xbe434c41b98b36))) (q (q (w 0x117c45681b886af 0x6e606388e70656 0x17263c0860902d5 0xa6c14986950371) (w 0xe1c47383570716 0x31e29480c70f4e 0x6e6157858109f5 0x12821abc0390b21)) (q (w 0x31a1c5c4ad020a 0x1952063c38708ce 0x1e43104387855e 0x68408681d30dc2) (w 0x32615780c88943 0xd5227dc0e309fd 0x1f542204355855e 0xe0c3f986d08883)))) (q (q (q (w 0x150423245918702 0x217c1b585150b2a 0x1b442a0c2af05be 0xe0c1c084a10756) (w 0x4a42f485c88757 0x40409887c71062 0x89405884e3041e 0x150435480a50446)) (q (w 0xeac42f85910822 0xeac48487388253 0x126435443ab8252 0x11a409483ab0ca6) (w 0x117c06385270a0a 0x12c40c486688253 0x14f21d5c2af070e 0x25a1d5c3ab04e2))) (q (q (w 0xeaa250c1f1000e 0x894080853101c6 0xc7c03384890796 0xeae23386f90642) (w 0x12242a0c0af11b5 0xeac28a45918822 0xeae282859110be 0x38c0c482c50751)) (q (w 0x404298874900f6 0x12ec24482250402 0xc9c1a3843d082e 0x14142c886f90756) (w 0x1b821d4c36b08ce 0xea441a810d087e 0x21821d4c5050b22 0x1edc08043ab8212))))) (q (q (q (q (w 0xea43a38489044a 0x31c094845f0a0a 0x11240f887a88753 0x1be408085b3081a) (w 0xf1435486db027a 0x117c0638505063e 0xe9429844bb8252 0xc9c05288a5019e)) (q (w 0x1be4233836b055e 0x12ec377829d068e 0x117c06381290a0a 0x82c157868c874b) (w 0x149c1d282df0822 0x1722105c45f0a0a 0xa5c098801b1066 0xbe42088385041e))) (q (q (w 0x117c282885f0f52 0x1e0444043a589c6 0x25c20680070c12 0x138c1d281f10892) (w 0x117c28283d710be 0x203c08581cc874b 0x117c28283a50342 0x14c415786c0874b)) (q (w 0x2d405783a5064e 0x88c08080b10166 0x119c282820b044a 0x4a41b5845f018e) (w 0x2254224420b8752 0xe961eb87a9081e 0x47c31c86091051 0xf5c1e781030236)))) (q (q (q (w 0x83400d813d0202 0x141428a8747014a 0x20cc258440f89c6 0xd6098801b006a) (w 0x941d284a10085 0x1d1c0808035041e 0x4021d2c22509c6 0x8943a383a50d0a)) (q (w 0x103c05780b30162 0x141414e82970a2a 0x13b41ab84c0874b 0x1b0426080db055e) (w 0x14541a3832709c6 0x110431e4357855e 0x14141d283570342 0xea41058635070a))) (q (q (w 0x117c1b5812908ce 0x4a62948289018e 0x140a105c0990191 0xa261b584f90d46) (w 0x18d434982df0912 0x117c06381290776 0x194c2c088d886af 0x225a1d2c3bb0932)) (q (w 0xe9442f83570cea 0x18d434982df0512 0x117c29381290776 0x119c144c529055e) (w 0x217c33c846486af 0x240424d43a5855e 0xea4074852e8753 0x19fa074c327068e)))))) (q (q (q (q (q (w 0x19c416f859511fe 0xe9447d885f01d2 0x149c094828906ae 0x150435440e986d6) (w 0xd428a42898342 0x3ec05280b1041e 0x68441186730d52 0x3a41dd828909c6)) (q (w 0xa5c22f80c70a0a 0x18d41ab8385053a 0xd629481290776 0x1e42074c45f0a09) (w 0x4a611a817d0422 0x10443d4800b012d 0x83c080880d0512 0x88c05982250ee6))) (q (q (w 0x90c1d78489015e 0x31c1c083830c3e 0x16d2005c035028a 0x19c2057c29b0526) (w 0xe14059c2f905fe 0x2c47d869b015e 0xe52005c0e9006a 0xd40dc83b91216)) (q (w 0x231a005c44f0016 0xd4063800b0c8e 0x13ca005c46701d2 0x3a2057c537020a) (w 0xa6c14983e90292 0x1a6c47d80b3070a 0x2e29480350016 0x195a01ac0390191)))) (q (q (q (w 0x4a411c40c7855e 0x4a6071853281d3 0x2c33880b305dd 0x10b421985468373) (w 0x13d421384f68513 0x1fcc36f42898512 0xabc065429d8e72 0x33615780cc8197)) (q (w 0xc5217fc2af06b1 0xabc18b4315855e 0xc4e1578312862f 0xaa21abc2af06b5) (w 0xabc15542a9855e 0xab615782ac8557 0x192a1acc2af0b8d 0xabc353435b855e))) (q (q (w 0xe9615786e6872b 0x1252073c2af01cd 0xabc35943a9855e 0x109e1578818881f) (w 0x1ba220c2af0e01 0xabc328406f855e 0x117e157853a889f 0x22ba232c2af0b71)) (q (w 0x189c0dc42af855e 0x126604d80c8892b 0xaa2250c0670195 0x91c18a44bb84de) (w 0x24142a884bc862b 0x13d601880ca897b 0x2e227bc06d0195 0x6240804503804e))))) (q (q (q (q (w 0xdec14e452f830e 0xcc419a823a853b 0xcd604c89048663 0xefa299c02d0195) (w 0x61c0ba87950276 0x150601c82aa8a77 0x73c19081b30fed 0x151e09186b48367)) (q (w 0x12322c8c2bf0ab9 0x54202bc2f500ae 0x5ac02c8005022e 0x6ac06580c902da) (w 0x1122002c239046e 0x1a3c0e841178366 0x7b4191811704c2 0xe40664151868e))) (q (q (w 0x6ae01e889082d7 0x6ce150801d00a1 0xfd40b0815f0181 0x227c3fd852a8183) (w 0x123607e83dc85eb 0x1d122cac3270b21 0xb841aa45b9828a 0xf4e08683d28b8f)) (q (w 0x1192310c75302ed 0x9c41ab436f86de 0x154c020802488cb 0x1dd231cc2830c2a) (w 0x322323c14b0046 0x161c475464b8062 0x194640a88e88b0f 0x141e283839709f9)))) (q (q (q (w 0x138a328c65109c5 0x12f427e4653855e 0x209426044bd9176 0xee4195465589da) (w 0x4ec433465790be 0xc3e18789048cd3 0xc36066830d0559 0x2222339c57f11d1)) (q (w 0xfe41c343838706 0x3fc0c5467584e2 0x8c15e418b81fa 0x86422884608cf3) (w 0xaec12f870e88c3 0x6d40e7425f8572 0x1a3608387f50202 0x80c06a85df039d))) (q (q (w 0x177e346822509b6 0x1c2c2a1857906b1 0x177c31683bd07ce 0x434346815f02aa) (w 0x14f2346c72f0bbf 0x150c29b821f0752 0x177c2b7810d077a 0x1fd42d84137826e)) (q (w 0x1a342ef8107026e 0x8e22b7c1d1026f 0xec0be84b101be 0x15bc0ea817b02ea) (w 0x64209bc1370286 0x15be3e4817b0076 0x8443c7817d0e75 0x16c610780a509b6))))))))) (q (q (q (q (q (q (q (q (w 0x5f425880df046d 0x72c0bd81750076 0x16c609b82110b62 0x82410681cb0b5d) (w 0x4de0a181370b62 0xecc39c80090355 0x40402e83830692 0xa0c3d345af859e)) (q (w 0x6fe10781be8b63 0x6fc0e5876300fd 0x171c47a41bf8126 0x1d8c20b851d0a86) (w 0x149c0df81e5035a 0x404011828502f6 0x18941218303060a 0xa4c12f85b10c4e))) (q (q (w 0xfc3e0826f06d6 0xd2212fc5af059e 0x97c1d985af84f2 0xeca12fc2cf0f82) (w 0x185412f45c78692 0xb3c30a425f859e 0x16be2d787c08bbf 0x141e03b88bb0a0d)) (q (w 0x105c283848709c9 0x7940d687630a3a 0xc140df81d50bda 0x1ce431282430606) (w 0x5c0bd804d0012 0x177c12f826f0aa6 0xb3c1d9829306d6 0x5f42d781010f82)))) (q (q (q (w 0x6fe0c4803f030e 0xecc1bd85b10c4d 0x6fc16782750692 0x11fc26641bf8f82) (w 0x23d42b841e589a6 0x27417f425f89fa 0x75412f81e504eb 0x9d447a425f8a4e)) (q (w 0x24c03384bd03ca 0x20cc0ac87f904be 0x1ce4121836b060a 0xd2429380090766) (w 0x5c13c8285009a 0x6fc167801d0046 0x15820dfc28304de 0x13720dfc1bf059e))) (q (q (w 0x28c28241e581aa 0xb42fd425f8a52 0xa4e21988e884eb 0x150a132c26505b9) (w 0x43c1e842dd885e 0xa140a383ea821f 0xd26140884e85ff 0x5140bb811b0ad9)) (q (w 0x24c135861a88ff 0x11b41b4426b811e 0x146c474446d86ce 0x134e01684a0890f) (w 0x141e233803b0b12 0x32a2b0c54f11d1 0x1b9428545718f02 0x143428b85130a22))))) (q (q (q (q (w 0x1302285c51b0a56 0x143a260c0e301b6 0xcb424e450d8f0a 0x23e43ed8312865b) (w 0x16be21885428a2f 0xc4a2d8c2910f9d 0x14c2189c3150b8a 0xc4c28e4315917e)) (q (w 0x1472189c51b0a16 0xc6434b450b8b5e 0x145228dc0ab100a 0x177e03385c58f0a) (w 0x13542c480a50a05 0x141c0bd461b819e 0x1122283c1cb0286 0x72402f80870846))) (q (q (w 0xc1c19c84488c4b 0x66c312807d00c6 0x1afc24346258392 0x95402a82d50482) (w 0xf641eb812d024e 0x186c31284430ffe 0x21b40d0836705ea 0x4400c801d09c6)) (q (w 0x135406785070086 0x1f2021c46709a6 0x4b438180970372 0x110c3ff83d907ae) (w 0xc4a17ac20d0b76 0x1302243c0190d56 0xef43b9848700f2 0x112419388b907a2)))) (q (q (q (w 0x135402186f305ea 0x6410684d3019e 0x19c0d08193003a 0x10e23381cb0392) (w 0x186c05a870f0049 0x2d610685c509aa 0x2d405284d50b89 0x1e41a1833900c6)) (q (w 0xc4a05ac46700ce 0xbd61de80ab0bea 0xc4c1b2870f0d2d 0xd3c17682f50ee6) (w 0xef405a807d0696 0x19c19388b907a2 0xc1c30d40b589c6 0x119c43184230bbe))) (q (q (w 0x12a176c50709c6 0x1ffc013812d024e 0x33c26a8589014a 0xbd42e284e285eb) (w 0xb14298430788ce 0xd0e3048236858b 0x10c2838067060d 0xc1c05a8448860f)) (q (w 0x66c0d081930086 0xbb428381cb0392 0x138c2c485708087 0xc1e3c28782816b) (w 0xc1c067882b09a9 0x1e419c8063016a 0xf3c193851b0626 0xefc27180670892)))))) (q (q (q (q (q (w 0x33c0258588816b 0x3ac3d183a68097 0x90435f807d0a1a 0x13c15f86f505aa) (w 0x5400d80670bd2 0x12c2b882550046 0xf641eb812d024e 0x8c05a84430202)) (q (w 0x81409e8149002a 0xbb4021801b0402 0x64c233850709c6 0x724033819b0342) (w 0xe9c29640438396 0xe9c29840b585ba 0xbb629f88e885ab 0xb742c5836d0a59))) (q (q (w 0x1dec18582d505da 0x174c15e82bf07ae 0x8c2a987550202 0x6c102813d0292) (w 0x119c021819b0342 0x1d9c28e42058a0e 0x23a41df85af016a 0xf6c07940b58a7e)) (q (w 0x147403c87670fda 0x9bc1418529072e 0xf445a82b904c2 0x8442a184550962) (w 0x2d415f8615041a 0x2942eb40b5877e 0xa0c3fd40f38156 0xdb41ba852909b6)))) (q (q (q (w 0x174c05a853106d6 0x83205ac4e308ce 0xaf4080801902be 0x1b5c1de83c507ae) (w 0x81405a828507d2 0x10c0e5819b0342 0xcd410640b58a0e 0x2e2102c14900ce)) (q (w 0x189414d818d0112 0x8b408083f5007a 0x81410185d9004a 0xef41e8825100fa) (w 0xa141f486d702c2 0x7240cd81a10292 0x2d428380430396 0x174c38588e88113))) (q (q (w 0xefc1e7853f0a0e 0x72c05a81a10112 0x1bcc2a584488113 0xbd441986250c36) (w 0x7240d08201044a 0x10c01e80cf0a0e 0x22426a8589004e 0x191c1c240b588ce)) (q (w 0x154c14b8079060a 0x2f445280b7027a 0x9c05a820d0dba 0x33c26a8589014a) (w 0x68423385070112 0xefa021c0430336 0x2263b38611050a 0x148a05ac5f50ee5))))) (q (q (q (q (w 0xc3c35d413d88ba 0x7ac441418d813a 0x16bc11286a88337 0x10e4279818d09b6) (w 0x80e21c84f28403 0x1972102c1a11095 0xc2c1dc8435014a 0x88c26d42dd8b5e)) (q (w 0x402111c10b0202 0x215403e82ed83d2 0xc2c11186e10c56 0xeec2d781a10b66) (w 0xc2c2d7820505ba 0x4742f68100840b 0x80410282028447 0x636282818d06a2))) (q (q (w 0x2352100c1470b7d 0xaea102c01f0b7e 0xd6a16ec2bd0522 0x15cc48242f580ce) (w 0xc1e1e4868e860b 0x83a021c04303a1 0x1f20e8c5530c2a 0x1b8441183bb0c22)) (q (w 0x52400d802305da 0x1aa442a86e102aa 0x135416788ee85db 0x83c05282350617) (w 0x84437081d505da 0xbb60d081d10d52 0x29404c830b1209 0x74603381a103a2)))) (q (q (q (w 0xb341dd831d0c79 0x169c080430b857a 0xaf4185810b0796 0x19740aa801b0046) (w 0x1aa417681d10c5a 0x18b40aa822283a3 0x4043d7862882ab 0x6415e88230796)) (q (w 0x4740da81550042 0x1aa40e881d3039e 0x74628a811d8342 0x73c0e981550ded) (w 0x10c0e641558342 0x73622688f28087 0xe0a111c4010a81 0x3c40df40ef81de))) (q (q (w 0xbb606d84f6837f 0x812059c23f0165 0x149c3bc42058032 0xc3e21d88ce8617) (w 0x542037c0dd00dd 0x10c424d415180f2 0xd3e23e851c8627 0x236a1adc44d09e1)) (q (w 0x1c8c15c43758156 0x26441d43838a9a 0xc1a1cbc35706aa 0x114427f426184c2) (w 0xf6624b8416860f 0x2ea056c8c50159 0x28c232415d82ba 0x108e09d879287b7))))))) (q (q (q (q (q (q (w 0x1a0221ac4370959 0x6a402d44378236 0x135202dc1c7038a 0x15120d4c0cf017a) (w 0x209221dc4f303ba 0xe428a44558432 0x86411084cc88cb 0x2b605680ba8443)) (q (w 0x2ee1b3877706d1 0x55e1f2815707d5 0xa140a488930db9 0x121e14188cc87d7) (w 0x128a24bc2870da5 0x2084296449b88a2 0x13de0a3856e89a7 0x23e42ae82c306e1))) (q (q (w 0x7ec0a781348587 0x27405184cc826b 0x12a204ec81709fa 0x37c002414f81be) (w 0x136a0fdc6090962 0xc341ab437181aa 0x116601c845904e2 0x15a254c60f0015)) (q (w 0x100c0d2405784b6 0x12c212dc01b034b 0xa143a0450781be 0xf3422187208a1b) (w 0xc043d982428887 0x6ee0dd80bc8603 0x1228dc0270cb1 0x2420c1c1830062)))) (q (q (q (w 0x1114021452385ee 0x15be0b285608a83 0x14922b8c0e30a61 0xbf4291457382ce) (w 0x4f609e84fe8a47 0x57c14d83eb0ea1 0x2ac1f4820d041e 0x14ac14086d50292)) (q (w 0x8da08ec11d0a7e 0x47444343eb8442 0xe8602083a0823b 0x9e401485530049) (w 0xae22c5c03d0c2a 0xf40df8051002e 0x12d426a80cf059e 0x1dc43e445a791de))) (q (q (w 0x16ce23384d48b5f 0x1f8a2e2c0fd0c39 0xf721e7c3cf0256 0xf9a136c26d025a) (w 0xb7412140d381a6 0xce417286708bb3 0x204c33845e9847e 0x18760e089008c37)) (q (w 0x150a312c0e30a59 0x1c740d8438f871e 0x9442ec41b18346 0x18a634f82e50bb3) (w 0x27a1ecc3d90891 0xbe0658905005e 0x27e10584bb06d1 0xf420d6c1ad0b51))))) (q (q (q (q (w 0x9da1e8c1270236 0x56440642c7858e 0x4340ba88090412 0xc0c17c84168977) (w 0x18ae3cb85428b53 0x147231ec75d0a85 0x10642a1464785c2 0x191e323866c8833)) (q (w 0x1cf423f87a10201 0x4ac04b4145828a 0x1312095c26d07ba 0x1134289426d889a) (w 0x223232cc78508ff 0x197600b87ad0042 0xc4e29e83130a51 0x127606f80db0939))) (q (q (w 0x1012338c2190bcd 0x75c09a440585c2 0x196a09ac119032a 0x35c1d2465b8076) (w 0xa0c37588b28d03 0x1a3434084d68d1b 0x153415f82c905c6 0x1f0429682cd0572)) (q (w 0x105a296c283007a 0x1ac424283bd0436 0x140412085e30a6a 0xb3414182e30d2e) (w 0x14b42718283007a 0x1c2446f83608437 0x167c38d44858506 0x150a242c4850c4e)))) (q (q (q (w 0xba42a1452d8b6e 0x69e20181a685d3 0x150a0cec19d0a85 0x10842a1419f833e) (w 0x105620a85428843 0x150a20bc4170a85 0x100c1df43b98772 0x10362068542877f)) (q (w 0xbba208c4110a85 0xb942a142ef8806 0xb9e173854285cb 0x150a178c40305e1) (w 0x107c2a141a18342 0x122e201848a883f 0xef229ac60f0a85 0x18dc2a143bd8806))) (q (q (w 0x178e34985428b6f 0x150a307c6910a85 0x100c35f46378d8e 0x155e2ab85428d03) (w 0x150a31ac6350a85 0x1c5c2a146458c8a 0x1a4636485428d1f 0x150a2a4c5490a85)) (q (w 0x1cac2a146938df6 0x1a6639385428d2b 0x150a34dc4030e09 0x100c3b645ef8bde) (w 0x104e20985428d47 0x150a241c4030905 0x1d1c2a146a78d5e 0x1abe201875e8d57)))))) (q (q (q (q (q (w 0x150a212c4250a85 0x100c20e46b18fba 0x1ace3708542883b 0x150a35bc7c70a85) (w 0x1d5c2a146bb8df2 0x1b0640885428d7f 0x150a319c6330a85 0x207c2a1426984d2)) (q (w 0x1a1e34385428d8f 0x150a364c84b0a85 0x1eec2a146d18e6a 0x1b6e44785428da7) (w 0x147a36fc8850a85 0x100c22f451f8806 0x14e6201853888bf 0x227a115c4030455))) (q (q (w 0x229c2a146e18806 0x1ad620186b48dcb 0x150a33dc4030cf5 0x100c47146e78f4a) (w 0xa2620182888de7 0x150a005c00b0a85 0x1aa42a145658aca 0xe6e1cd85428d53)) (q (w 0x151a316c62d0a85 0x100c08b45478806 0x5462018150822f 0x150a29dc4030a75) (w 0x7442a146f78f32 0x66e0cd854283a3 0x1c7a0aac1550a85 0x100c29546f98806)))) (q (q (q (w 0x14fe201853e8a57 0x150a044c4030111 0x100c05d46fb8e2a 0x142e201850a8177) (w 0x150a380c8e50a85 0x125c2a144a98952 0xc061808542892f 0x150a1ecc3d90a85)) (q (w 0x17a42a146298c52 0xa76201829c8bd3 0x150a201c5a90a85 0x10bc47445438cae) (w 0x195e29588e88b53 0xea626c83a909ad 0x89a26cc7ad0765 0x6d40f9470582b2))) (q (q (w 0xac02285c683e7 0x11ea022c0090e72 0x9ec3fd45c7907e 0x1c2e1dc883e8e13) (w 0x70a387c6ad0a39 0x4e442241dd83ba 0x1c5e3b487648e2b 0x14d238dc0990d49)) (q (w 0x1dac277471d850e 0x1c863e581008e3f 0x12aa287c7c50a1d 0xdec3d8432d865a) (w 0x7b41a381168957 0xf42c4472380f2 0x74437982f08e4f 0xb2445a472b8546))))) (q (q (q (q (w 0xf416482b68e6b 0x168c26080ca856f 0xad4016807900ce 0x33c05c88ee8e77) (w 0x6400880cb0e8f 0xbf4016847900ce 0x1cee15e873b05f2 0xffc15785a903a1)) (q (w 0x47415184ad0506 0x74402185388ea3 0x110622087508eaf 0x22604486430c51) (w 0x2240e5820f055d 0x110414180230042 0x1e439d82bb093a 0x168a220c0670632))) (q (q (w 0xe5c05f80f705fa 0xd5c1aa809d06d6 0x40205fc11d05be 0x22b430083578d0e) (w 0x23a405f8501085e 0x2fe08e849d0aa2 0x2fc10386010321 0xaec0cc80170a52)) (q (w 0x5dc0bd81cb0776 0xa1401180210b7e 0x1e422084e30506 0x15e4033873b04de) (w 0x138c14280230b7e 0x1cec00e873b0882 0x66605c84bc817f 0x66402485f302c5)))) (q (q (q (w 0x7ac08083f1041e 0x7240ea806703de 0x233c29841638982 0xb2417e82f902c6) (w 0xf403c82bb059e 0xa141418279017e 0x8c39d8021002e 0x154428041638e76)) (q (w 0x23a421787570a4a 0xa8c0bd80890a9e 0xb9418c811d00ce 0xd541b684fe8113) (w 0x72c10785290aa2 0x47416f80670112 0xaec16782c90982 0xf40b1826f00f2))) (q (q (w 0x840118283017e 0x210c06540898e76 0x58e1bd8584817f 0x169c0b187270579) (w 0xe2405c41998506 0x33c3938589004e 0x443a341c986e2 0x8405c41ef8032)) (q (w 0x7bc15e4207802e 0x81c0e483b3059e 0xbac17e80cf06e2 0x6660cc87430f3e) (w 0x5ec1dd81cb0d91 0xa1404482f10b7e 0x81a0e4c01d0046 0x3ac15741ef81da)))))))) (q (q (q (q (q (q (q (w 0x72427184bd040e 0x1e7c03e819900ce 0x22439582eb05fa 0x138c23c82ae8393) (w 0x14cc15e43558e82 0x1cac0e4835487e3 0x726044819900ce 0x2240cc806707e1)) (q (w 0x1d52044c1c90506 0x6661af82830a66 0x97413181ab0b11 0x33c2d3848706f6) (w 0xdc448241998332 0x6641b38099014e 0x66604480670506 0x12f2075c0eb0a05))) (q (q (w 0x241404c80eb03a2 0xa8c0e841c98546 0xb3c07883b286ab 0x64c0fe84fa86bf) (w 0x84404c83c50d92 0x2b407581ed0892 0x72406785a70252 0xbec17e811d0856)) (q (w 0x8fc12b83550a3a 0x1e7c1af82f105d6 0xb7c12283170e86 0x129c18b41c98a3a) (w 0xbee28e82df01be 0x3b405c80150b7d 0x12f404c802d09c6 0xbec48280cb055e)))) (q (q (q (w 0xbf43cf84670e56 0x170c32942fb85d6 0xd7e2c4823f0bba 0xd7a220c60b046d) (w 0x95c0e482fb06aa 0x66417582f1047e 0xc7403e824500ce 0x4141cc40898112)) (q (w 0x726044807e8333 0x16b2178c72d0829 0xdb41b984fd005e 0xe9c2ae82f310e6) (w 0x1fc404e86a4805f 0x162414283f085e7 0x22dc0e4831d00ce 0x23a217dc1c9063a))) (q (q (w 0x2243a085d30e3e 0xba41df853f063a 0xd5614182fb0392 0x4521afc6790e89) (w 0xbca08ac6af0ed6 0x84075811509aa 0x16f42ee803d057a 0xefc044806700f6)) (q (w 0x1a0417c82fd05f6 0xd540e48319063a 0x33c10384d4822b 0x10433c817a840f) (w 0xd5418e85270ca2 0x72408a876709de 0x45604482fb077e 0xc401b838b00b5))))) (q (q (q (q (w 0x7dc1d084e309be 0xbce27a84348063 0xbcc48280310195 0x83a018c3a109c6) (w 0x99c37e82f38822 0x15ac15e86290046 0x6c179876a85f7 0xe22179c2fb0082)) (q (w 0x1cd401882f30032 0x454172831900ce 0xc604481c9063a 0x138a05fc067017d) (w 0x32c01682af06be 0x96401787f0855f 0xb2415780410bb2 0xb2432982e5057e))) (q (q (w 0xd540338031017e 0x72418e811505ca 0x234c121402f8112 0xf415b8279002e) (w 0xbc06785890592 0xb9418e808900f6 0x23a2017c1c9022a 0xaf2018c2890ba6)) (q (w 0x43a05fc2850ab2 0x2fc2ed856101f6 0x4ac29582890062 0x168c1d882e505fa) (w 0x121423385bd0596 0xbc0e4831d0632 0x1d12018c08900f6 0xb941df84670456)))) (q (q (q (w 0x1d0415d80230b46 0xbc018850d0082 0xbe04481c9063a 0x1e7a018c3cb0849) (w 0xcec2b440bf86ba 0xbc394410f8636 0x4ae177800a822b 0x138c1df87170b0d)) (q (w 0x96637088e88393 0x20a05bc05d016d 0x15e147808100ae 0x20634f802f1161) (w 0xb417642798dde 0x178c31a8408851f 0xa0c3aa42af85d2 0xb2e1dc82fe8577))) (q (q (w 0x181a163c2c70c3d 0xbce033802f066a 0xbee040854b0b41 0xbfe04086f90c99) (w 0x94404083370ad1 0xee411487648633 0x1a5411f86368637 0x119c34a435588ce)) (q (w 0x72c178435d847e 0xbac121832307aa 0x1dfc180835506ba 0x155c31583b90a5a) (w 0x8f435342f18636 0x55c34383dd06ab 0x4841dc82f10046 0x48618d862b0aae)))))) (q (q (q (q (q (w 0x93c17584670c6d 0x4841dc877f0486 0xf7414286b085e3 0xb94142c3f501f6) (w 0x8fc3bf86d10a5a 0xc6e23383b905e2 0xf740e585c70d7d 0xa1407d83210fc6)) (q (w 0xc04368852d07ea 0xbc4322823f0efe 0xa1618d84670772 0xbc614280230d21) (w 0xbc41f182410d4d 0x67423d431b850a 0x55a1aec3b901fa 0xee437b835d0f6a))) (q (q (w 0xf3c07e87bc86bb 0xee41ae826107ba 0x1b4c07e87b886bf 0x8a40a4835f084a) (w 0x119c31b8253063a 0xbc41f181210772 0xd52090c31b050a 0xa1614282f107c6)) (q (w 0xa1409083b90e9d 0x1022090c31b05e2 0x1a423a4285871a 0xc6e1bd83b285e3) (w 0xd560bf818108ed 0x1c321afc2e30485 0x108a17cc38505f2 0xf5c37b438581f6)))) (q (q (q (w 0x84424487888713 0x90c18086ca8717 0x15144268504879f 0x12341ae43dd89e6) (w 0x3f444c43e38346 0xa540a383e3084a 0xb941e7823d0efe 0xc821f1c3b90d7e)) (q (w 0xf3e18083cf05ca 0xee414a86d707c5 0x13c2e44295879e 0xd7445e812d07c7) (w 0xee42fc84250202 0x1452096c4e310da 0x3f43f1810300e6 0x138c14a886d025a))) (q (q (w 0x1a4414c868b002a 0x8c0a381410292 0xee41e7877f0262 0xee4342835680e7) (w 0x46c08f83e2825b 0xee42fc81010712 0x19b427e411b90da 0x16cc04e8465084e)) (q (w 0x108420a81b10bae 0x4b435f82df0236 0x12a41f284e30532 0x51c0a081490ace) (w 0x17d42fc801504fe 0xee41e7877f0262 0x166a00ac0730242 0x1dfc36080150292))))) (q (q (q (q (w 0x23a200ac3b9079e 0x5a411c40738b02 0x9dc2c885308237 0x94419383410ab6) (w 0x1dc263851d1162 0x32c279806700da 0x59447485d30236 0x16aa08dc56f0876)) (q (w 0xc3c284412d8442 0xb404c81448283 0x1c4a0b4c6ad08fa 0x187c13241b18592) (w 0xaf415a831f007a 0x99645188e88473 0x1bbc128828f05b9 0x9fe2798347098e))) (q (q (w 0xa3e04083470455 0x1b441dc80210ee5 0x52405a42958292 0xa661ff88e8816b) (w 0x8dc11a8119032d 0x38c25585308233 0x1194435419786e2 0xc3e3c580c8856b)) (q (w 0x23a21abc1db11c1 0x5f402a435d8af2 0x4842a74389857e 0x215c47443cf8ba6) (w 0xf9623388a287c7 0x6fc029804500a1 0x48442f4045859e 0x115428240538656)))) (q (q (q (w 0x138c2a7818287e3 0x108e23280cc882b 0x1982212c87f09e5 0x2404474442781c6) (w 0x11563c284e2886b 0x11d648083a10ac1 0x13cc27180af0389 0xcac21a44799202)) (q (w 0x11ee052862c886b 0x138c06d881b0abd 0x145421a81370342 0x75440d81ce886b) (w 0x1aa410880db046a 0x145409b81a109c6 0x123605586c688fb 0x138c39e852f0dcd))) (q (q (w 0x65c1c384b10f0a 0x9bc141885f0a2a 0xda403386c10ffa 0xba429880ab091a) (w 0xdd4310872e832f 0x1e14360801d09c6 0x185c31386990a2a 0x136c06a836906ca)) (q (w 0xcd417481970956 0x65c25584db01aa 0x65e246806705d2 0x65c19ac85706b9) (w 0x153c464805286eb 0x5448188e9032e 0xe1e19f819710ae 0x1d8a1bac90306e9))))))) (q (q (q (q (q (q (w 0x174c02981370b46 0xe4c0fa448d832e 0x74c35481cf0b06 0x1514451842d0342) (w 0xdd41e0848d11d2 0xcfc19b819710ae 0x10d20fac3870682 0x11d21bac19710ae)) (q (w 0xdd4151838783a2 0x3a21c9c19710ae 0xf9447440e98286 0xe4c040847d00a6) (w 0x7d40cb8857098e 0x3c41cb88748727 0x3a430582110052 0x13cc21d85fd046a))) (q (q (w 0xc40e940298a8a 0x119c01481a10db6 0x93c29e824304e2 0xc8c42b8529002a) (w 0x7d419082e505be 0xa60cb85150726 0x119c018c90311d1 0x65c42b80530052)) (q (w 0xa8c04083868053 0x65c42b802900a7 0x1eb4283402983ea 0xdc2074c0cf0766) (w 0x2c30680f18e72 0xc84172802901d2 0x14a014c19703ea 0x19f2029c19710ae)))) (q (q (q (w 0x14f4138853110ae 0x14c28a8255002a 0xa4191832105be 0xc2074c1970a52) (w 0x6843f740318656 0x131c018866b1202 0x3a412783750656 0x14c29888570a52)) (q (w 0xc60cb80290646 0x14c40cb86610a51 0xc419380290ae2 0x10408d84e28053) (w 0x138a018c8a30ace 0x7441d040538742 0x9141e140e98546 0xd1c0c9831f0832))) (q (q (w 0x76c21d84c7038e 0x138c2a78479015e 0x19c29b890101d2 0x7442798029005e) (w 0x9fc45140af8546 0x215c3b586df11d2 0x20415181d1032e 0x10408740e9815e)) (q (w 0x2bc04080e900f6 0x2be01482a303a2 0x3a6195870b10bd 0x3a40cb885704c9) (w 0x65c1f1410f815e 0x10841e3844883eb 0x5ec29786ab0f36 0x12c40a1803b0f56))))) (q (q (q (q (w 0x14f423385310cea 0x14a40fa89010e16 0x2bc07481970a2a 0x109c29840e9821e) (w 0x43c0748327067e 0x7d2074c1970a52 0x228c05785150802 0x177a087c0e909c6)) (q (w 0x138c08784670ae2 0x3a601480af01d2 0x131c23280db0195 0x3a409b807909c6) (w 0xa60148067015e 0x1e7a057c0e1018d 0x10a41c840e18256 0x43e215840481d3))) (q (q (w 0x23a2095c3f908b1 0x1f9c2bc41978862 0x642fb41f58a9e 0x174c1a480bb0796) (w 0x120c0fa8283021a 0x185213fc5290de6 0x26432584b10592 0x29c1b8820509c6)) (q (w 0x60a102c2e905ce 0x127c26b818387fe 0x128c0c18500867f 0x138c1b8833f0932) (w 0x1c9c16485ce8307 0x121c1bd85890982 0x52a19fc0cf06e2 0x9431c804f02a6)))) (q (q (q (w 0x6c415b802704c6 0x96141803d0592 0x13e27185d303f5 0x13c35386e50abd) (w 0x9415d802d0082 0xb9c04482a303a2 0xe3411e828306d2 0xd9c1b482e7047a)) (q (w 0xf422040258506 0x121c2e182210eaa 0xa8c0e880250dea 0xda4173833f0a6a) (w 0x16f2012c28306ce 0x1040c1804f849a 0x189c15d802d007a 0xb9c012837b0b46))) (q (q (w 0x744141836906ce 0x6439240258546 0x7f42824089804a 0x64c1108099023a) (w 0xa5c1218303082e 0x22414180190572 0xa8c0e880a70812 0xd0a012c025040a)) (q (w 0x190447440898442 0x138c2df88c90af2 0x7c012811d0112 0x10bc10d40898032) (w 0x90c2bc83a911d2 0x15542df854d1192 0x264012811d0506 0x19020a5c019003e)))))) (q (q (q (q (q (w 0xa0c218851d0c22 0xbcc13f41538032 0xa6429b85d30c22 0xa0c1a8815311d2) (w 0x138c00c8025023a 0x142044c0890296 0x23bc25a82cf037e 0x4c04480cf09aa)) (q (w 0x39425840138032 0x1102044c50509b6 0x8842d3803d0082 0x52e2a3819081cb) (w 0x4e00980e50575 0x1d52072c02f0d45 0x29c14181538082 0x92c11c41838026))) (q (q (w 0x6c6141868d047a 0xa0c05d802501ca 0x2ea072c0a7004a 0x4c05380250506) (w 0x2f40d781a68177 0xa3c22380f7039e 0x168c01783bf0dfa 0xf400882f70d9e)) (q (w 0x20417d85a10362 0x60c07280bb0c22 0x941418013014e 0x1c9c20a84b08027) (w 0xbec3aa8485007a 0xa0c1b380250de6 0x2ac0a980130156 0x23a2009c2830026)))) (q (q (q (w 0x18443ac40258a72 0x1d5400980410506 0x241205dc0410506 0x13541f540e588ae) (w 0x1f840be80a70156 0x23bc29180e481ef 0x168c1d8800d06c2 0x180c07b87c10c4e)) (q (w 0xa0c02082b90a9a 0x1fc053801f0132 0x1043aa80bb0026 0x14fc47440bb8506) (w 0x3de44d88e881cb 0x3420a9c7270575 0x54a068c0cf036e 0x8fc13180d10636))) (q (q (w 0xf415982570efa 0xaec009807f019e 0xf4477815302c6 0x167c02740d18576) (w 0x1c9c14183670c4e 0x54a027c2bb01a2 0x392027c04f090a 0x138c1de8349102a)) (q (w 0xa0c29a84ef0176 0xa0c1b382fb0026 0xaec42e84f281a3 0x4c068851d009e) (w 0x68c07f85da809f 0xef41c185650806 0xd241f487bf0fd2 0x6400f80130506))))) (q (q (q (q (w 0x322068c04f0156 0x1dc279415389be 0x60e28e8163920a 0x3441dd80990bde) (w 0x6be009804f0156 0x2ac0538099073d 0x138c0688013009e 0x6bc22982930176)) (q (w 0x34405d84e3102a 0x29c1b8804f0156 0x29c1b840d1809e 0x147435c81af809e) (w 0x13c00c82830c22 0xb3c0a940d181a2 0x54c1d284ec82a7 0xafc0d780d10996))) (q (q (w 0x26405380190572 0xa0c00980bb009e 0x13e44388e88027 0x16a205dc2e906c9) (w 0x15dc47440d18a56 0x6be1fe88e882a7 0x6c6084814702e9 0x2241fa837f0d9d)) (q (w 0x22607d828707d2 0xcc28a876f069d 0x13cc044825f0192 0x3f40a381a71012) (w 0x141c258812302fa 0x6c409386f70312 0x640d240898212 0x1bdc044856d026e)))) (q (q (q (w 0x51c08481b1024e 0x214432d81908113 0x217c47440fd828e 0x97c2f38504824f) (w 0x11c403889048323 0x854109825f03b2 0x15a038c5050322 0x164c47c855d0006)) (q (w 0x1b406e8083120a 0x15e1dc86be8007 0x20e0f886f1012d 0x34206ec11d11d1) (w 0x1fc04a40d187fa 0x23c1a0807e834b 0x21c2047c05d0fa2 0x6b43b041a7828e))) (q (q (w 0xaa414683a6835b 0x197c27141b18582 0x6fe0c38588836f 0x7120f8c5ab0251) (w 0x10cc12c41c5820a 0x81629388e883f7 0x71a109c86d11d1 0x9f438142158206)) (q (w 0xc8c37c83248437 0x8fe30e88e88473 0x178a072c4ef01c9 0x6ec077424b8776) (w 0x48c43240ef8056 0x4f20ddc17902f6 0x174382413d81c6 0x93601380eb017a)))))))))) (q (q (q (q (q (w 0x18ec27187810391 0x89c1e680790fbe 0x99c12e858d0e0a 0x1eb402e82d7017a) (w 0xa440118017003a 0x10241b382e303de 0x2ec1df83410766 0xdec36780cf014e)) (q (w 0x102200bc5710026 0x9c05c851b05fa 0xdec0538017093a 0x5e1b88571019e) (w 0x1004155838902d9 0x144092800e8047 0x36c263400f809a 0x5b61118512817b))) (q (q (w 0x167427c812f05b5 0x138c0b680990bc2 0xc8c12282550b7e 0x17c056821100f2) (w 0x4be00b8381019e 0x24c048800703e5 0x5b604c84228123 0x89c02381b5011d)) (q (w 0x17c075829f0fc2 0x138a047c7ad0702 0x244033808f02da 0x6400f83e9025e) (w 0x197405680eb0182 0x33c1c0846700be 0x1eb416982bf002e 0xdc405e82d10c3e)))) (q (q (q (w 0xa9c09084ae811f 0xc84122825505de 0x1f0c1a082bf0e62 0x4c431d40918b1a) (w 0x3340ff8233005a 0x19c233886f0432 0x37c25180a30122 0x129424e8017029e)) (q (w 0x12ba048c1c1011e 0xbbc09082a701be 0xc8c190824504aa 0x24427980790b1a) (w 0x53c25283410f86 0xafc00b808f093a 0x2461a38468811f 0xc7a047c08f0ae1))) (q (q (w 0xb3c28340c185ca 0x1832047c571011e 0xecc39c8115822a 0x16244778341025f) (w 0x3c20a7c0cf093a 0x23c06783b3022a 0x5b601f84e281e3 0x3c4312844f0251)) (q (w 0xfdc38988f28393 0x1894047814f0392 0x162c12140f181e2 0x23c0a783450676) (w 0x187c09740f181e2 0x3c426084b50b16 0x3c604780cf029e 0x6405c80ef00c5))))) (q (q (q (q (w 0xcf430f802b001e 0x9400583b3066e 0xcac067808f002e 0x3c4260849d096a) (w 0x6428d80b880c7 0x20e2007c02b001e 0x1a743378847003a 0xec271402b8766)) (q (w 0x1540be85870077 0xac448802d004e 0x98c33d80790a0e 0x2cc11e87a70d02) (w 0x33c1a083b3092a 0x18c078808f002e 0x344312402b877a 0x5c078802b11e2))) (q (q (w 0x4a421481ae8057 0x2ce07888f10c4a 0x14bc01685fb09c5 0x21402a804d02fa) (w 0xeca068c02700ba 0xac00580b30682 0x5c06780f100c6 0x64028402b811e)) (q (w 0x9c05680eb0e0a 0x1e406884f280c7 0x6412640b3819e 0x3460138055009a) (w 0x95405c80b30645 0xd1c31287270032 0x13540688009004e 0xac23385890982)))) (q (q (w 0x18a059c0cf011e 0x44c042817b0316 0x7c12a86cd0646 0x2cc028824d0c2a) (w 0x5c06880070012 0x135401384c1068e 0x23c01584670b12 0x23433340b3819e)) (q (w 0x90c17c80070606 0x23ec0dc858b0356 0x162426a80170166 0x23c23384c1068e) (w 0x15c02b019e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26642366470),(1,436897546125107225),(2,495422350444199950),(5,995415378846400626),(7,4462655062251731180343787454136465),(9,1794255),(10,1058472920454709362),(11,120410953170977),(17,3245544581513081584834207688212494),(18,1117019159613300846),(20,14429937778),(21,1035946124278448161),(23,14161666199),(24,614088082884663658068403240992),(26,43433863675930),(29,9731956782),(33,1121499123901980838),(34,68009715026031669142495374),(37,8264934056631018258465),(39,12483215470),(41,1035941726299537454),(43,8671010161618616500338),(45,292188305797278793230018854918),(49,36558191964418060603885918070898851985),(55,531478088451285017),(56,8043618148893799669792),(57,1117019163639890030),(64,127008090284239),(65,75263159303789047847223432),(68,129208119845033),(71,968388831333007393),(72,123159866695833),(78,119859250954267),(79,66196436751851850104569870),(86,66498963705999737239085204),(87,53331615727633),(90,15772434619),(91,56826191963904516446953612),(93,990912328974418034),(94,1245217),(95,121510397894859),(96,972895731307823218),(99,43432856961041),(100,2147696654),(101,2147663886),(102,1745010702),(104,544756488291096739354963484808),(105,129207784415402),(108,9150593984536695742522),(110,113811735363694),(112,995415378645115086),(114,1053968768856645742),(115,6510280733),(116,4464575989931483717654),(117,8117274542246364086417),(121,123157852938333),(123,128655343665262),(124,222104838873135),(126,71031845184198595260424346),(135,4501550552768538435671),(136,126455515504777),(138,1013428677844263113),(139,616564265231618840321659682931),(140,302091826185366834919793573920),(141,74961038587875734896107552),(142,13893034107),(144,1058472921126355058),(147,128656685875318),(149,3948013107173992554522),(150,837755300718993500),(153,3947959048583220944910),(154,2474738729893287524005027519012910),(155,12550856879),(158,1008926175781675041),(160,136351924887610),(162,1058448728514576526),(165,56221802917644587175641203),(168,9187514494831434080371),(169,1117019165787373678),(170,842273745968218226),(171,1058470170803470504),(174,66497783078335928956305556),(176,1941645),(177,100061396860954),(179,50031738871840),(180,8670811983986913894432),(181,43433863626774),(182,113809185431598),(193,117659958247450),(194,1918682085339255078928),(198,535978389275099168),(199,4280162589091381600311),(200,981886981066162231),(203,67077927714903),(204,463918594133516335),(205,9187518983037898793074),(206,100617462112370),(207,102816485367922),(208,102816619585650),(210,65289890294415920855195784),(211,129758144454831),(212,8265132240304329556001),(214,1040432131384664214),(216,4058720588815833235470),(217,584374197137547163711541747852),(219,127005875372078),(221,833264898855452814),(223,1008903635055517729),(225,517946396499173398),(226,4353895502947090292758),(230,128657893842977),(232,102816619053134),(238,544998780790300694),(240,8120606752),(241,136351656902713),(242,136349911810081),(248,9150593930104561696801),(250,126458200186991),(253,102262299803703),(256,1058472918307430542),(257,12214788183),(258,128657491148910),(259,1008927276434358305),(261,10402136078),(265,113257885909039),(266,752166012648308758),(267,15906611372),(269,986401031759044762),(270,27448025128),(271,1058470169864003759),(272,12483526717),(276,15772434607),(277,9150625516333104226419),(284,981902929555538035),(285,224306009833544),(287,126452025376823),(293,9150639029330808291442),(301,842273196212346995),(303,14631256091),(304,15637995687),(306,136351656657006),(308,1049459124130234482),(309,66800678634040638034854036),(310,128653062004760),(314,644071375254192175),(315,1058460275534569670),(316,1121523315238363340),(322,8265127749902600339612),(324,136351656632435),(327,8523413693780991352947),(329,67077927714871),(330,129208119943282),(334,8523409193480435769459),(335,11745468561),(342,495439394686681102),(343,1117016967100424306),(346,927841584635306016),(353,1837521980187336736),(354,123159127916625),(355,8670983143871089336518),(356,116562259992721),(357,1058472919918043250),(358,1035945575932575886),(362,123151476981792),(364,123159329751184),(366,113813212414094),(371,120410819158130),(372,120410953375858),(374,3691192334),(375,119860996235379),(376,27447730199),(378,83017087582237),(383,8523377664983972364403),(384,1058472920589369458),(386,55617339760076063580094490),(387,123157785567328),(388,73752592532275843088703636),(389,1053962165746810906),(390,33248670146713332513718286),(391,102265050628110),(392,463919145969926223),(393,1053962167290355791),(394,123159664853081),(395,531472590289027094),(396,1040455223410811022),(405,15436726383),(406,8264825971336050040848),(408,1837521980254421017),(409,544988886527975456),(410,128658297274486),(422,58829979639837),(423,117651435421722),(425,16644751479),(426,224853617942575),(427,63225878470681),(428,7919788142),(429,128655075270710),(430,128658296488054),(431,986406530055766216),(439,4501523517975895973914),(440,1277985),(450,8671005642625155195053),(453,1008909132613025853),(455,513463689941581883),(458,67077591982135),(460,47832514355238),(461,69823546729544850863652978),(462,463918595744325646),(467,53332488618016),(469,1121523314097250473),(476,129208120270962),(478,15436898419),(479,15705333875),(487,1013429774603665519),(488,127006882013353),(489,1040455772025577647),(492,616567892599378012461369319538),(493,4501487489178541875259),(494,136351925583904),(496,2393609092689340831520927024373787),(497,14630699118),(503,1058458625931321514),(504,12482699289),(516,14765744338),(517,532374064255357168497080418354),(518,134705409581170),(519,63229301448791),(520,124808731189362),(521,1017933926738862194),(523,134154512908402),(527,136905641074802),(530,100062068400154),(539,100617193595030),(545,127008761389254),(554,95662813478934),(555,117659959230487),(559,16643940462),(560,7248511035),(562,13824811023),(565,851243555451494426),(566,8265127745504016564378),(567,26373931014),(569,27179237382),(571,224853617901608),(572,1035927981530742806),(573,842273747042017394),(575,128656685883470),(576,113811198918822),(577,837770147146154099),(580,103366643802269),(581,129757607059571),(583,7919747131),(587,1058466323385000050),(589,102264246067216),(590,10201727009),(592,10133700622),(596,8154429267762761384050),(597,1013430326775996573),(601,8486430117692468551751),(602,10470228001),(605,8523238035801391882410),(608,15033630753),(609,126454038577185),(612,824254950418817166),(616,1067481765285863566),(617,126458870587488),(618,15033663521),(620,8302025743848803926161),(624,1053965469784858720),(628,126458199982199),(631,126456051982451),(635,1058442131243597990),(637,123157785034785),(643,1179681),(645,14362271859),(647,8265105228602035347534),(651,542264285204920222572702072854),(652,981902378725490711),(655,136353804116083),(656,1917051),(659,15705260155),(661,14630740083),(663,98967926202513),(665,9596829718),(666,986406529451376754),(669,571992983282041853086264336499),(671,15704481907),(672,1121524412870746278),(673,124808395112559),(676,986407080079966322),(679,15436464239),(680,50031738748950),(681,13960339627),(685,119311441690777),(689,16643973235),(690,990912328974811250),(694,1058448728514674830),(695,126452025442351),(696,1835041),(697,8486484114704213336096),(698,128657491705979),(700,15705358447),(701,50031738748942),(702,53332421337102),(703,136353804632183),(704,136354878374007),(708,15033565217),(711,129758144102575),(714,119311038160928),(715,3959881760),(716,1044962122311065775),(717,14631256187),(720,1040449725382910154),(722,126457662619766),(723,13892812833),(727,96218407985184),(728,129206643695786),(729,16711385121),(730,1062978718233223343),(731,1017933926604423282),(732,8671005645374336917646),(733,14832607381),(734,13960339654),(735,1040432130981970062),(736,1040443126635159694),(738,12148154512),(741,113812004274351),(742,66524480462880),(744,11677851755),(745,15704899695),(746,3959816224),(747,123159933321309),(748,8523364152535823220878),(749,15906513068),(750,123159598211216),(754,120406858686539),(755,517946946456313882),(756,9187514494833447780466),(757,136351858475181),(758,102816753819802),(759,8338914727845095194738),(760,11878760480),(762,15772434587),(765,463901001410535438),(766,66524144861216),(767,531455546046693401),(769,96218677321870),(770,7785332210516859183202),(772,9664077871),(775,1121511768218574962),(776,1040449725315760270),(777,1058469622188712090),(778,13960339611),(779,1013431426891849943),(780,1058469622188753101),(781,8486475169637500330190),(783,123709622509772),(785,120410617782426),(786,126458870415393),(787,123709890977992),(790,842273747041992818),(791,134705006460988),(792,119311374598343),(793,986407080079573106),(795,9150643533480191475826),(798,1017933926738837618),(799,124807925784691),(800,15436013683),(803,7895755965930320650266),(804,43432856993809),(806,1040449725517127830),(807,53332421459994),(810,1008906382290452540),(811,119854687215726),(812,8634004035642427965462),(817,126455716888743),(818,4501523517975896342554),(820,1058442131310518414),(822,549489738181656602),(823,129207784677578),(824,63225878470682),(825,1117010367546867822),(827,3959832618),(828,113812742430862),(831,7919747163),(832,8043753311868605218931),(833,129207784669403),(834,1121523315976364201),(835,1121520564311597170),(836,8560329705974331457736),(839,1121520566459342962),(841,9003029041347177382002),(843,120410617757883),(845,9187460451637516640371),(848,66524480274457),(850,53328461643798),(851,1058472919716937842),(852,103366643867762),(855,842273197621723251),(857,842274297670320242),(858,6863017558368448749683),(859,74962034734607802572284018),(861,1121511768487010418),(862,8670983144970063831185),(864,120410953048178),(865,1121523315976626377),(866,824258249557745814),(867,986406526230118514),(868,1017933376915914866),(870,972895730301067417),(871,129207382007965),(872,1058472919582457970),(874,129207382007995),(876,127008761258150),(878,129205234262173),(880,12483256435),(881,534854176828936409132123234440),(884,8523220017002955898912),(885,121510733349021),(886,1121523315238314134),(887,136903762043084),(891,1058473471284396146),(893,1121520566325100658),(895,1121530463204868153),(896,1058466873409724530),(898,103916332548273),(899,1058472920455176334),(900,8670960626971792859293),(902,995413729243398294),(903,117651435421710),(904,1058459723429658766),(906,113811266068653),(908,409875398806396960),(909,85218660974614),(910,1058466323384975474),(912,1049437680969285774),(913,9187523502030688821363),(919,103366643802266),(921,1058448728716075162),(923,103916399558813),(924,123709890822301),(926,102816485294234),(927,1058449279075868826),(928,113813011087535),(932,1040428282691272873),(933,752161614132011022),(934,8265136754352538648718),(937,103915862761628),(941,1035946125889749142),(944,1040432681274695830),(947,1040455773166624934),(948,1040449725651321031),(962,43433863675926),(963,48384350765111),(966,981902378725728346),(967,96768768688283),(969,8486322025807343861928),(974,101716571013289),(976,842269349196808334),(982,123709286916241),(987,1121523315976298665),(996,11812593830),(998,109412682432649),(1001,927841582420713487),(1003,53332421509152),(1004,436899747497443360),(1010,129208053096635),(1011,1058472370632253615),(1013,8634098664021563957402),(1017,1013431426757615773),(1018,842273747646120104),(1020,111613048217770),(1023,6899906535768945041562),(1024,103366643761295),(1025,1040432130981970075),(1027,1117019716348993711),(1028,1040432681274720431),(1029,531488535422451762),(1037,83018429882400),(1038,963872585039691799),(1042,4026982425),(1043,1008919572671488015),(1046,128658297176175),(1047,128656685785135),(1051,6752319075129433923726),(1054,129207784661167),(1056,1058472919918108847),(1059,129207784538284),(1060,121504223100988),(1064,129206173704365),(1065,1040432130981740587),(1066,103916131229862),(1067,1785979),(1068,842273747042107549),(1069,96768164479022),(1071,15705161839),(1074,98967926169768),(1076,842269349196734606),(1077,100061396860942),(1078,13825335343),(1079,1116992772810154000),(1083,14631010331),(1085,55313890766013748052492302),(1091,1523835),(1093,584374197137547170308611612812),(1101,15704998011),(1102,128655343083563),(1104,126458467934310),(1108,126459072700619),(1109,9150625516333104226454),(1110,1117019163908300858),(1116,119310837670039),(1120,15436791927),(1121,824257699667894444),(1124,15772278959),(1125,1058472370632253585),(1128,6752314571529672384654),(1131,927843786074480655),(1134,8375371315147048902738),(1140,8188248174),(1144,123159127375905),(1145,128657893703713),(1146,119857237147681),(1150,123159932780577),(1152,15436529783),(1154,2147696662),(1155,10133700634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563613,get4 s2563613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xecc005829d06e1 0x2040478017019e 0x984241408d8056 0x1e436681ed022e) (w 0x13ec0f885e709e6 0x5c040800b06d6 0x23f4051808d0056 0x23400b84fb0432)) (q (w 0x2b40da80628167 0xc84177805f0126 0x23c00b80cf00f2 0x2cc046858909aa) (w 0x2b404c846a80c7 0x21406840ef8172 0x33c02f82ef0642 0x2342c484d5011e))) (q (q (w 0x13cc07780170166 0x13ec00b80cf00c6 0x2342c484d5004e 0xc2406040638166) (w 0x90c26882a081a3 0x6f40da809301a2 0x1c00481590202 0x7c02680510da2)) (q (w 0x2e410380ad0032 0xac00b808f019e 0x2342c484d5004e 0x23ca00bc0630166) (w 0x6c27186d10266 0x5f4297802d003a 0x33c0428055009a 0x20447884fb011e)))) (q (q (q (w 0x18c2c480270056 0x23426a801700ba 0x154091809480c7 0x57c0d94055800e) (w 0x90c02a81010e0a 0x33c0318323049e 0x1624013802b011e 0x5c02f805d0166)) (q (w 0x222a015c08d09aa 0x24080824302b6 0x640268051000e 0x17402f802b0352) (w 0x162401380b3002e 0x23c067808d09aa 0x1c1a08090800f 0xcf43f9800e800f))) (q (q (w 0x1274046861f066e 0x23c00384c1096a 0xdec3804007819e 0x1c1b8859b1136) (w 0x116c24b88f2801f 0xdc400784fb027a 0x1eb2003c0070dc2 0x3e1d980b905fa)) (q (w 0xdec1c0811501c1 0x1eb2007c00f0e72 0x5e07583b300be 0x454026825b0015) (w 0x5c1d687390012 0x3c255832100f2 0x1c06780a5004e 0x21ba003c5710682))))) (q (q (q (q (w 0x1c05e400981be 0x23ca003c3710a0e 0x124c139400f8746 0x26428b40018002) (w 0x32c019832c802f 0xce3d084e28057 0x138a026c51f11d1 0x5a427140518756)) (q (w 0x1762ba88e880ab 0x1bea02fc14509c5 0x76c001406385ce 0x2161a684ca8007) (w 0x4d2046c1970a39 0x23e2ea81c3045e 0x1d82048c7190a51 0x5fc08c40938376))) (q (q (w 0x2ce0bb84e2815b 0x2e62fd82310731 0x24e08681ad0125 0x24140648067005a) (w 0x154403386e881a3 0x5428e40e18432 0x2414075c06700ee 0x38427140ef8146)) (q (w 0x19e42df40e182ce 0x138a078c2510082 0x120a068c03501a2 0x3842824113821a) (w 0x28c33884f2822b 0x45e29481150a0a 0xb1a08cc84109c5 0x13da091c08104a2)))) (q (q (q (w 0x138c086853b0112 0x63c279865710da 0x141c2a2841d0626 0x147428a85050a52) (w 0x22608b80070a3e 0x112094c571022d 0x33c28384c7007a 0x4ce06d85a7025f)) (q (w 0x22608b81290112 0xb403b83190a39 0xf7208bc57b0aa2 0x4a628a825f01a2) (w 0x16ba09ac09309c5 0x454294413d821a 0x45407784f2822b 0xc2077c5050112))) (q (q (w 0x1472018c55100ce 0x4a42988031084a 0x28c0778575022a 0x45c27940318a0a) (w 0x45409485050062 0x48429840318a52 0x7fa08ac0e301df 0xc3410c802d10a6)) (q (w 0x9c409583db09c6 0x1c28e85150a7a 0x45e42f845d0146 0x9c03e8855016d) (w 0x16fc049852f003e 0x45a049c10d02f2 0xc40448505022a 0x22407740b78a52)))))) (q (q (q (q (q (w 0x1c2bf805c8113 0x38c05b808910be 0xfc049405d8062 0x4bc2b88030807f) (w 0x17401880db06e2 0xb041b983a68063 0x22619882c280bb 0x24e02e81df08ee)) (q (w 0x165c0ef80f9046d 0x1ae10c806b08e6 0x138a05bc09901a1 0x17d413440ef907a) (w 0x5431e81cb0dee 0xdec09641158772 0x2dc1b3411786d6 0xc8a05bc4f9022e))) (q (q (w 0x185c12784db05ea 0x45e018862706f6 0x145426d809b01a1 0x200a094c03106f6) (w 0xd428a401f803e 0xd9c04c801f09c6 0x11a42a280b70252 0x7e01882870062)) (q (w 0x13ca05bc2210b99 0x136c110809b0bce 0x141408b80310d9e 0x77208bc01f08d2) (w 0x147428284f300ee 0x7e00f8545022e 0xddc33780bf0c6d 0x11a408a86830772)))) (q (q (q (w 0x7e00f83b90062 0xf7205fc2e700ad 0x7e0188013003e 0xdec36741158ae2) (w 0xc400f80d509b6 0x86c1af401f822a 0x120a08ac0a706ca 0xbd43744117863a)) (q (w 0xcbc16141298432 0x4b602e83330476 0x4be1948249062d 0x2412026c22b0099) (w 0x10b42794017802e 0x14fc2b188e8828b 0x53e00f885f003e 0xddc1bc86170735))) (q (q (w 0x11a41a982e90812 0x7c07b8031029e 0x3720a7c01f10be 0x864056415b8a3e) (w 0x2b6282889d0baa 0xc60188013029d 0x53e29f8289024d 0xcaa0b4c0310049)) (q (w 0x1b840b441778026 0x62e464832a82d3 0xc40b485790a9e 0xc445688e882d3) (w 0x65e0ea8304831f 0x1d6a0d5c19d0d89 0x65c11a41ad80ce 0x6be2cd818e832f))))) (q (q (q (q (w 0x6bc10c825f032d 0xc42cd80730b36 0xab42f2831080e7 0xc1c06c80e9018a) (w 0x12cc27c85010a12 0x226c04c871d0a3a 0xfd40d340e9823a 0x31c016849b0cd2)) (q (w 0x184c08e84f90196 0x13e422a889b0132 0xa2c00040c7823a 0x31403a839d055a) (w 0x12cc07480c700b2 0xd4404c871d0a3a 0x13e4226889b0a02 0x241c3864001823a))) (q (q (w 0x50418387010c32 0x63c000889b05d2 0x316018816900e6 0x138c0d58669106d) (w 0x192401688d70936 0x2414033881d0192 0x47427c8001018a 0x5a4018818f1136)) (q (w 0xa1c125400180e6 0x131a062c4dd06fa 0x2ec03c80c50d42 0x26417486c70a6a) (w 0x5a4018809b02a6 0x410c845100e6 0x106c42487008137 0x64c31e84170776)))) (q (q (q (w 0x864174845103fa 0x4228809b02a6 0x603981690062 0xc42f788a90a69) (w 0x264000816900e6 0x13fc06c80168137 0xc5a00bc51d00ee 0xd9c16f82810966)) (q (w 0x2dc03b837b06ca 0x147400b88e91136 0x160403980990136 0x427280310a12) (w 0x133204dc905002f 0x9ec073856506fe 0xc9c1a0855b09fe 0x19c03686330972))) (q (q (w 0xc42f783bb0136 0x4272807302d2 0x42728017069e 0xc40008581091e) (w 0x5e1ff85728003 0x15e2039c7e709c5 0xc400b84e30316 0x40bb85050002)) (q (w 0x1c0a940018062 0x26e0fa832a802f 0x5e01880170001 0x1c018859b0136) (w 0x134c00b409b8002 0x2de018800101c6 0xdc41bd86cf1135 0x400b809b016e))))))) (q (q (q (q (q (q (w 0x15e435e8506802f 0x5c298832b0a9e 0x401880e30136 0x19c29982008003) (w 0xefc2cc40178226 0xa943274017802e 0x141428a80a30afa 0x14c429487d70a52)) (q (w 0x2640ae809c8063 0x14bc14f88c28137 0x2de27788e8813b 0xc3a062c20109c5) (w 0x1b3c18740c78dd6 0x31206cc3d5018e 0x31606c802d0072 0x206cc66f06cd))) (q (q (w 0x206c37640c5818a 0xe418786cf0dd6 0x314000801709c6 0xb42e040178062) (w 0x29c37580cb06c6 0x120c094806709b6 0xf4c08b810d07aa 0x31600083bf021a)) (q (w 0xc3a034c06900d5 0x41ea80c7022a 0x5c06284e30072 0x1e12035c0310a0a) (w 0x138c39184c700d2 0x5c03583bf0b32 0x221c04685050002 0x4a427140178a2a)))) (q (q (q (w 0x1a1c143815680d3 0x86a035c3b90d0a 0x2b4271408d814e 0x4443806b027a) (w 0xc428280170382 0x2b60f586b4802f 0x221c47480170c81 0x31e0d686a4818b)) (q (w 0xb14174860f0139 0x31401882e9013e 0x1b04468409d8002 0xe3424b83bb0c7a) (w 0x17a41b286c70c46 0x31a04fc02d05d2 0x27404f809905d2 0xc400b80c50002))) (q (q (w 0x221c47480171182 0x82c40d86c6813b 0x221c47488c10072 0x31400b809d09c6) (w 0x5e29885150062 0x276443829309e6 0x107c1cd871b0c45 0x152403383c507b2)) (q (w 0x27e2f782e90c66 0x12e4311806d0e35 0xba404f83470dde 0x18bc1ec406d89e6) (w 0x18cc2a483c50812 0x27e10c82e9110e 0x27c1a38825098d 0x13cc2f7806d0432))))) (q (q (q (q (w 0x404e80170062 0x14741ca84f280db 0x1b600b888700da 0xc8419182e30ed1) (w 0x20419c85d8813f 0xb410a8178818b 0x23611e808c818f 0x138c42f85430451)) (q (w 0x3a61e7853081cf 0x3e2e8800f09c1 0x40c0e381f902dd 0x36413d82430db2) (w 0x10e403b80990186 0x1a9a061c0070a3a 0x35c2678287011a 0x30c066816b104e))) (q (q (w 0x14741dc84e300ee 0x23605f84f3000e 0x8fa051c0a30a51 0x31c06540bf8af2) (w 0x41401b805a8187 0x31202dc9050196 0x8a427140c58d36 0x33616584e2818f)) (q (w 0x138a06bc887047d 0x51c27140d9820e 0x44e09d84e2820f 0x138a08ac17509c5) (w 0x50c271411782f6 0x43608684e28253 0x138a09dc1650a9d 0x5c4271413d82e6)))) (q (q (q (w 0x10602084e28283 0x138a084c10909c5 0x61c27141438312 0x4e609c84e2828f) (w 0x174a0a9c5cb09c5 0x180c271415782ca 0x5a62da84e282bb 0x138a0b7c6af09c5)) (q (w 0x1e3c27141718e92 0x5d63ce84e282e7 0x138a0bcc56d09c5 0x1cbc271417b8f92) (w 0x6262df84e2830f 0x138a0c5c58f09c5 0x201c271418f8b32 0x6ae26484e2832f))) (q (q (w 0x138a0d6c86909c5 0x232427141af8e82 0x6d60b286628367 0x138a088c1650221) (w 0x1edc27141b98912 0x71e10f84e2837b 0x138a0e4c73f09c5 0x4dc27141cb8e66)) (q (w 0x7763c984e2826f 0x138a0efc8c309c5 0x120427141ef9012 0x7ce25d84e283e3) (w 0x138a0fac72109c5 0x1c5427141f98a5e 0x7fe2dc84e283fb 0x138a100c38509c5)))))) (q (q (q (q (q (w 0x52c27142078716 0x82e0b284788297 0x138a0ddc1bb09c5 0x6fc27141a7834e) (w 0x3f607e84e2837f 0x3a2007c165001d 0x59404640e982ca 0x30e06184e2811b)) (q (w 0x138a056c0ad09c5 0x3c427141658b82 0xfe01f84e281e3 0xc9210ac0070a39) (w 0x165c282421b80ce 0x87c0098070843f 0x6a2038c0d70656 0xfb40b0846106d6))) (q (q (w 0x4c404c83e701a6 0x65410c86770bce 0x119c03883bd09f6 0xe3c29440718002) (w 0x35c298821902ee 0x14a2038c0710a0a 0x119c00040d382ce 0x31a038c07101af)) (q (w 0x7c03841318772 0x69c009886c803f 0x14120b0c3f503f6 0xa6c1b380990ce2) (w 0x5860b0827b034e 0x221c009886d0525 0x1464047416182c2 0x8640c8408f8382)))) (q (q (q (w 0x5860b081678a0a 0x2042d085950a61 0x1c64047417780e2 0x34c282408f8a3a) (w 0xac40bb41918ae2 0x944062827904ee 0x316009801f00e2 0x31428283df011d)) (q (w 0x642047c8870026 0x1bfa047c08f0026 0x5ec20d81c3078e 0xfbc04f880b00ce) (w 0x3bc14383b510a2 0x44c1ab84c7068e 0x141410981950866 0x221c0b0808f0866))) (q (q (w 0x61204fc071003e 0x76428a85d5015e 0x86403b823503ae 0x14c404f851d029a) (w 0x84c0b0808f0a0a 0x59c0478433110e 0x23e00f84670ae2 0x4c28280d30199)) (q (w 0x3ba04fc071011e 0xc4038808f0772 0x1b42984031813e 0x1c404f803110da) (w 0x23c09880708063 0x7c2338030813f 0x3fc12088468063 0x15c36481a305d6))))) (q (q (q (q (w 0x28a02bc3b90026 0x23c4075816b011a 0x15c04f886d09f6 0x704038808f000e) (w 0x7e00f84670062 0x23a2018c0d70ae1 0xb7413c405782ae 0xd1c040407184a2)) (q (w 0x7c44d80be8103 0x23e00f80f6811b 0x1474048801310bd 0x141404680010102) (w 0x7e00f808f10be 0x7c047c3f1098d 0x1b4040808e803f 0x7c23184390a3a))) (q (q (w 0x15c42988001011a 0xf84332401f81ae 0x15e4027406d85c2 0x13ca027c6410366) (w 0x7f40ef408d803e 0x5f42ea8504811f 0x6cc1dd8687011e 0x13e0468001009e)) (q (w 0x23e02781190119 0x11c024834b012d 0x52c16481ed00c2 0x4e42a9807d10ca) (w 0x2b409a818910b6 0x10408683bf0ece 0x4027808d011e 0x22c04d8904808f)))) (q (q (q (w 0x1d3420683d9010e 0x4040fc81f5037a 0x1f40f681ef033a 0x594033802f0272) (w 0x3c409a818910b6 0x13c046810d0026 0xbe0208001008e 0x11e017800700e5)) (q (w 0x9bc036828311f9 0x18940b683b7059a 0x10c408e80070b12 0x6fc0fe4049842a) (w 0x6ac02486870202 0x41dd858902da 0x13ec023857911e6 0x11e00f802f09e6))) (q (q (w 0x33c2c4803f09a9 0x11c00f84f3000e 0x4c06980d7005e 0x423385710a0a) (w 0x3f200fc09d0003 0x136c0db80a7050e 0xcac070852900d2 0x234056801f0a0a)) (q (w 0x5a00fc00108d2 0x14a2017c08d0002 0x141419580e100d6 0x7c0468469005e) (w 0x5c046401f8002 0x7e000801f10da 0x400f885f002d 0x41c0594001811a)))))))) (q (q (q (q (q (q (q (w 0x606b8000802f 0x7e08881b50095 0x44400f802d0045 0x189412380cf0206) (w 0xc4000401f842a 0x2011c1f70003 0x1f94000402f80a6 0xfe2bc80e48063)) (q (w 0x2023c16f0001 0x4fc0004049833e 0x13e0a480008097 0x2029c0ab0001) (w 0x29400040618152 0x1ae104800080d3 0x2036c20d0001 0x6840004073841e))) (q (q (w 0x22e0948000810f 0x2046c2250001 0x1b54000408f82a6 0x25e36e80008123) (w 0x204dc1690001 0x5e4000409d8d2e 0xce0198000813f 0x2051c5ed0001)) (q (w 0x1fd400040a5830e 0x2a63ff8000814f 0x2055c7f90001 0x1adc00040ad8d66) (w 0x2ce35d8000815f 0x205fc1ad0001 0x1aa400040c58372 0x34e3168000819b)))) (q (q (q (w 0x206bc1c70001 0x72c00040e18392 0x3ae39b800081cb 0x632077c1370001) (w 0x216400040f18046 0x3f60e8800081ef 0x207fc19b0001 0x55400040438086)) (q (w 0x3ce07980008207 0x2088c8010001 0x7cc00041138a82 0x4a639e80008233) (w 0x209ac7090001 0x7fc000413788f6 0x17e02f8000827f 0x20a4c2070001))) (q (q (w 0xa54000405580aa 0x2d605a80008297 0x16a000c0290001 0x57408040238046) (w 0xce09480330053 0xd7202dc031007d 0x13a41ae414d8b02 0x404131808282a7)) (q (w 0x90c04680b10a92 0x1ec2dd82850dde 0x1b436380bb0c46 0xabc031805305d2) (w 0x16c01883bb0826 0x148401881530116 0x18426d405b8062 0x7ac06c804280c7))))) (q (q (q (q (w 0x16e077805a8107 0x2da02ac0550a39 0x4fa058c32b0a56 0x2c400040b78032) (w 0x13cc02a805b005e 0x240429385a48163 0x38c02d802f0162 0xef4063405b8a62)) (q (w 0x2ee0b680be8163 0x10a02dc0ef00b5 0x4e409e810103ce 0xb9c1b240bf8106) (w 0x3ec0ee40d986ee 0xd9c1bd822d0ea6 0x1cc0948033003a 0x29602d80a50116))) (q (q (w 0x53201fc0b1007d 0x41c0528527020e 0x38e435851c8163 0x8f412a80c30436) (w 0x13cc017818b07ea 0xb40c985810402 0x1cc063841100be 0xeca061c03f0162)) (q (w 0x1ec1a080ed0c36 0x13cc02a800b0eb6 0x30c0a0875303e2 0x16c02f80c70822) (w 0x2c40368073014a 0x2942c08335007e 0x49408f81148017 0x156029800a807f)))) (q (q (q (w 0x812005c0b70015 0xbc005882d00aa 0x215c2d2400b8b02 0xc60188581005e) (w 0x81202ac06906e1 0xbc4168581014a 0x184102405f8062 0xbc416805f06e2)) (q (w 0x119c2c0800b0062 0x29a005c0ef00b6 0x45a017c143028e 0x1ca018c0c9005a) (w 0x17fc136405b8116 0x9ac47481e306b6 0xde4032807f075e 0x11a406c853506ce))) (q (q (w 0x1240988193040a 0x7404685eb00b6 0x2c04780e70066 0x11c045806d02b2) (w 0x13ca02fc545028a 0x4040b8817d0bfa 0x151402d804900be 0x17e005808b008e)) (q (w 0xf4424e86310349 0x5d401f81f10286 0x234080810902e2 0x17c067800706e2) (w 0x22c023804900da 0x13aa01fc00b00b6 0x12627884e7010a 0x2ac0f8863f0579)))))) (q (q (q (q (q (w 0x1c4202dc0d70222 0x17e0b981590032 0x102a032c053007d 0x1ea042c90500ce) (w 0xbbc34083250682 0x56424583f50482 0x11a4018863f02e6 0xfc04585f50132)) (q (w 0xb4071403180ca 0x23c2f88016811f 0x147200bc2110062 0x27c31f8163010a) (w 0x5c03581110326 0x14ac144808b0132 0xfc03285f5076a 0x2c1158182802f))) (q (q (w 0x5c1df803f0132 0x23d200bc017029e 0x112c087803180a6 0x1a406381e5076a) (w 0x19600b8215007e 0x1a426d836f0061 0x19429f82150132 0x60a00bc017007e)) (q (w 0x26401080190c22 0x992018c00b007e 0x4c401f80530a4e 0x5c01880e70016) (w 0x32a00bc03f00aa 0x176c10b83b3019e 0x22e400e809b08d2 0x40421b83d100ce)))) (q (q (q (w 0x1714016806d02b2 0x4640f88115005e 0x65c1df809f020e 0x640058017021a) (w 0x65c08683bf013e 0x462017c00b002e 0x5c01780870116 0x10cc02440178016)) (q (w 0x1ea017c53f024e 0x16a018c2ff051e 0xfe023808b00be 0xfc1df80310305) (w 0x11c04c800b00a6 0x27c31f82388063 0x241403380c9005a 0x191c28c403f8132))) (q (q (w 0x14ac04c8905007e 0xbc23385d7018e 0x11c018805300d2 0x5b4014402f802e) (w 0x1a42d940318176 0xbe00b802f008e 0xa8201fc0f10f19 0x112431886ef0952)) (q (w 0x1441eb8175081a 0x23407583f3037a 0xb64008801d00da 0x1cc02084670076) (w 0x1b0a023c00b0066 0x30418f82430822 0x90a024c6ef0016 0x1241e5824f0d1e))))) (q (q (q (q (w 0x12600584a90542 0x1e1c22b802b0a1d 0x342218445012a 0x8f427982530d12) (w 0x1fac04e846d05be 0x80c093400d8a3a 0x147403f800d0a4e 0x3ec0af81150092)) (q (w 0x11c07a822d0ea6 0xec00e801105b2 0x4c400b84670082 0x22c019806d00e6) (w 0xa2006c02f0016 0x23406240118032 0xa600c8070803b 0x115c35281490ca9))) (q (q (w 0x1a4c21e843f0dc6 0x6bc2ee83cb0f9a 0x7c402980210c2a 0x3ec00e80f50052) (w 0x5c23380310022 0x3404c800b005e 0x3cc16a401d8116 0x440b98147058a)) (q (w 0x22c006801708ce 0x5c2338571003a 0x4601f851c801b 0x76006808b0251) (w 0x119c02980f30615 0x74059809905be 0xbc0988017001a 0x2a43a9400d8016)))) (q (q (q (w 0x63a00ec0e501c2 0x45400e83bf0226 0x6ec05f80d30106 0x5c086804303ce) (w 0x6ec00c800d0016 0x43400b804303ce 0x15bc005c00b001a 0xfa2006c44b09de)) (q (w 0x2a00bc287009e 0x10cc1ac40198f0a 0x131a00ec00b10da 0x46c387808105da) (w 0x8622584330016 0x12441b6812f0fb1 0x284233846f0a62 0x1dc00580370866))) (q (q (w 0x4c482852905c2 0x46c038851d00ee 0xa8c21983c10016 0x74010802d0896) (w 0x85a006c4f3001a 0x13c00b806d02be 0x10a00bc09100a6 0x32200ec1eb0216)) (q (w 0x13c07b846510ee 0x11a400e80170016 0x12c0804021801a 0x74c03980a30216) (w 0x101c0c98029839e 0x1e1406880670132 0xed42a28563083a 0x119c0058515016a))))))) (q (q (q (q (q (q (w 0x5c295800d0042 0xae1de80b48043 0xd5409640218042 0xbe2a2800503c2) (w 0x7b439183c90085 0xcc419384c70646 0x131a018c5310586 0xb0c198803100f2)) (q (w 0x8d410e853100ba 0xc600581810a2a 0x1c8c03c83c90645 0x24c2634033868e) (w 0xc40ea80430066 0x1454005817f0302 0x2c43680050a62 0x21b4207851c800b))) (q (q (w 0xbc404440318a7a 0x5440d880cb098e 0x1454005886d000a 0x14c4018802f0a62) (w 0x21b400684650a2a 0x21ea002c0210016 0x119c22f40218942 0x16002800b10da)) (q (w 0x16c2017c47301f1 0x1c413c85bd0036 0xac00dc00504a2 0x1406e84310a3a) (w 0x374002402b801a 0x1d2c3b34031801a 0xf430440338016 0x2c28e80710066)))) (q (q (q (w 0x142a019c3bf0862 0xc4019802d00e2 0xc432080050056 0x21dc07580968057) (w 0x1474170811d0cda 0x14c4009852906da 0x140ab801b08ce 0x3400e802b0016)) (q (w 0x6e005802b0276 0xa432683b50c09 0x151200ec11d1156 0x1d4010802f03c2) (w 0x26402c801d0a3a 0x2c06580670192 0x158c002800d0036 0x1c1c0ad401d8036))) (q (q (w 0x3400d801d005a 0xefc026401d800a 0x34002801d023a 0x1408e80250036) (w 0x11a200ec01b001a 0x55c00d80050246 0x8600e800b0276 0x14a417088dd0169)) (q (w 0x1514010851d0026 0x34002811d02ae 0x2c00e84630036 0x8542188358800b) (w 0x36005886d000a 0x3200dc5710009 0x1600d80050266 0x40a006c07b0029))))) (q (q (q (q (w 0x1e1406480670132 0xe400280fd0016 0x5600280fd0016 0x3400582b50a39) (w 0x145200dc4c1000a 0xc0426c40198032 0x1841bd81350b6e 0xee40678371093a)) (q (w 0x6400ec0050242 0x1400684570036 0x660028000801b 0x1e1427380230a21) (w 0x115c274800b000a 0x34260801b8032 0x6e006801a8043 0x119c0f181c50985))) (q (q (w 0x1c279845709d2 0x2c00680210036 0x32a006c0bd002a 0x23a200dc4390fa6) (w 0x2c417878508fe 0x6428e84570036 0x23a200dc00b001a 0x13cc21c80db04da)) (q (w 0x34417801b042a 0x1f4081401b8016 0xd40054021800a 0x12fa012c00501fa) (w 0x35403184c50256 0x2c012821501b6 0x8404c800501fa 0x36006801b0032)))) (q (q (q (w 0x3200dc0050295 0x1bc27640218026 0xa012c4b709d6 0xf8c07484c7062a) (w 0x14740058121004a 0x3f400c80210022 0xe002800d0546 0x4400181570409)) (q (w 0x3f400580190042 0xe002800d0546 0x13cc26381db0415 0x3f4000800b08ae) (w 0xc002800d0546 0xe01188a08003 0x19ca010c67f09d5 0x7413684c507f6))) (q (q (w 0x130423380070016 0x1400682a301fa 0x130a00ec00101b6 0x854005801d0332) (w 0x130423381e309e6 0x3415180fd0002 0x140014001800a 0x4ec47480770016)) (q (w 0x6428e80210016 0x2c00d813b002e 0xe00a801b1202 0x13c09b400d8ae2) (w 0x119c006401b800a 0x5c0908536803b 0x2e2010c005001a 0x145408282150072)))))) (q (q (q (w 0x6c279800b0042 0x12b2010c00306e2 0x1409080071196 0x9d4022402381be) (w 0x4141cc80090462 0x2c00b80210046 0x6c006821509e6 0x40018371019e)) (q (w 0x1dc32c4003803a 0x10e4474800b0026 0x2c0ab80190a3a 0x23a2004c4f30006) (w 0x2c0ab80190022 0x5400480030a4e 0x2400181cc8013 0xc005800f11d2))) (q (q (w 0x2410a84f30872 0x3fc0f480ae801b 0x2b2007c001000a 0x40f4800f003e) (w 0x2c006802701fa 0x162400283710006 0x3ac06640018012 0x14006800906e2)) (w 0xc29040018002 0xd4c001800b00ae 0x42338009000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h56 h62 h69 h79 h95 h96 h120 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2563613 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1478,(R u63 Z2826 63),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z588 u140 140),Z1892,Z3496,(R Z588 u140 140)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),Z4059,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1187 32),Z2368,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u62 (R u32 Z1516 32) 62),Z2995,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u15 Z631 15),Z1955,Z3901,(R u15 Z631 15)⟩,⟨(R u82 Z1000 82),(R (R Z2219 u111 111) u123 123),Z4122,(R u82 Z1000 82)⟩,⟨Z1274,(R u63 (R u15 Z2402 15) 63),Z1274,Z1274⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1739 98),Z3113,(R u69 Z342 69)⟩,⟨Z723,Z2013,Z3931,Z723⟩,⟨(R u69 Z1059 69),Z2256,Z4160,(R u69 Z1059 69)⟩,⟨Z1341,Z2594,Z1341,Z1341⟩⟩,⟨⟨Z501,(R u98 Z1828 98),(R (R (R u62 Z3201 62) u64 64) u190 190),Z501⟩,⟨(R u15 Z786 15),Z2076,Z4025,(R u15 Z786 15)⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u32 Z1407 32),(R Z2726 u181 181),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1495 u95 95) u125 125),(R Z2935 u185 185),Z185⟩,⟨Z596,(R Z1899 u97 97),Z3560,Z596⟩,⟨Z950,Z2166,Z4063,Z950⟩,⟨Z1214,(R Z2379 u126 126),Z1214,Z1214⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1549 u96 96) u126 126),(R u63 Z3023 63),(R u69 Z277 69)⟩,⟨Z654,(R Z1982 u167 167),Z3908,Z654⟩,⟨(R u82 Z1010 82),Z2228,(R (R Z4129 u56 56) u120 120),(R u82 Z1010 82)⟩,⟨(R u18 Z1290 18),(R (R Z2460 u64 64) u176 176),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z399,(R Z1769 u33 33),(R Z3121 u123 123),Z399⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z2041,Z3938,(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨(R u69 Z1069 69),Z2262,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1370,Z2630,Z1370,Z1370⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1839 98),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R u15 Z513 15)⟩,⟨(R u32 Z796 32),Z2102,Z4039,(R u32 Z796 32)⟩,⟨Z1139,(R (R Z2328 u111 111) u125 125),Z1139,Z1139⟩,⟨Z1428,(R (R Z2750 u119 119) u125 125),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1500,Z2958,(R u69 (R u65 Z221 65) 69)⟩,⟨Z613,(R u98 Z1932 98),Z3644,Z613⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2191 u171 171),Z4108,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u63 Z2388 63),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1623 32),(R u63 Z3030 63),(R u15 Z308 15)⟩,⟨Z713,Z1988,(R (R Z3914 u56 56) u120 120),Z713⟩,⟨Z1023,Z2236,(R (R Z4137 u56 56) u120 120),Z1023⟩,⟨(R u82 Z1322 82),(R u128 Z2481 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z403,Z1789,(R u63 (R u62 Z3128 62) 63),Z403⟩,⟨(R u15 Z778 15),Z2052,Z3950,(R u15 Z778 15)⟩,⟨(R u18 Z1081 18),Z2276,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z524 15),Z1866,Z3321,(R u15 Z524 15)⟩,⟨Z821,(R (R Z2116 u73 73) u97 97),Z4045,Z821⟩,⟨Z1161,(R u62 Z2341 62),Z1161,Z1161⟩,⟨Z1440,(R (R (R Z2800 u114 114) u120 120) u126 126),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u62 (R u32 Z1504 32) 62),(R (R Z2964 u123 123) u125 125),(R u69 (R u65 Z231 65) 69)⟩,⟨Z618,(R u98 Z1943 98),Z3866,Z618⟩,⟨(R u18 Z981 18),Z2200,Z4114,(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),(R u63 Z2396 63),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R u63 Z3037 63),(R u15 Z320 15)⟩,⟨Z719,(R (R Z2008 u111 111) u119 119),Z3924,Z719⟩,⟨(R u69 Z1052 69),Z2252,Z4155,(R u69 Z1052 69)⟩,⟨(R u82 Z1329 82),Z2525,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1799,(R u63 Z3138 63),(R u1 Z417 1)⟩,⟨(R u15 Z782 15),(R Z2061 u120 120),Z3956,(R u15 Z782 15)⟩,⟨(R u82 Z1113 82),(R Z2300 u173 173),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),Z2693,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z548,(R u69 Z1882 69),Z3488,Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2148 98),Z4053,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2357,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1464,(R u63 Z2820 63),Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1479,Z2912,(R u1 Z89 1)⟩,⟨(R Z590 u140 140),(R u69 Z1893 69),Z3521,(R Z590 u140 140)⟩,⟨Z917,(R u98 Z2160 98),Z4060,Z917⟩,⟨(R u32 Z1190 32),Z2370,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1532,(R (R Z3016 u114 114) u126 126),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u15 Z634 15),Z1958,Z3902,(R u15 Z634 15)⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z4124,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2435,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3114 128),(R (R Z351 u67 67) u79 79)⟩,⟨(R u15 Z726 15),Z2016,Z3934,(R u15 Z726 15)⟩,⟨(R u69 Z1063 69),Z2257,(R (R Z4162 u56 56) u120 120),(R u69 Z1063 69)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2620 u179 179),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1829 98),(R u63 Z3241 63),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2091,(R (R Z4030 u56 56) u120 120),(R u32 (R u15 Z787 15) 32)⟩,⟨Z1126,(R Z2324 u111 111),Z1126,Z1126⟩,⟨(R u32 Z1413 32),Z2736,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1496 u95 95) u125 125),(R Z2938 u185 185),Z187⟩,⟨Z598,(R u34 Z1906 34),Z3613,Z598⟩,⟨Z952,Z2170,Z4103,Z952⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2380 u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z288,(R (R Z1550 u96 96) u126 126),(R u63 Z3024 63),Z288⟩,⟨(R u69 Z664 69),(R Z1983 u167 167),Z3909,(R u69 Z664 69)⟩,⟨(R u82 Z1011 82),Z2229,Z4130,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),(R u128 Z2473 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z400,Z1777,(R u63 (R u62 Z3125 62) 63),Z400⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z2042,Z3944,(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨(R Z1071 u81 81),Z2265,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1381,Z2636,Z1381,Z1381⟩⟩,⟨⟨(R u15 Z517 15),(R u98 Z1840 98),Z3317,(R u15 Z517 15)⟩,⟨Z814,(R (R Z2112 u73 73) u97 97),Z4040,Z814⟩,⟨(R (R Z1153 u31 31) u151 151),Z2329,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1429,(R (R Z2752 u119 119) u125 125),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1501 32),(R (R Z2959 u123 123) u125 125),(R u69 (R u65 Z225 65) 69)⟩,⟨Z614,(R u98 Z1936 98),Z3665,Z614⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2193 u171 171),Z4109,(R (R Z967 u67 67) u81 81)⟩,⟨Z1235,(R u63 Z2390 63),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u63 Z3031 63),(R u15 Z309 15)⟩,⟨Z716,Z1991,Z3916,Z716⟩,⟨Z1038,Z2240,Z4139,Z1038⟩,⟨(R u82 Z1323 82),(R Z2483 u111 111),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z404,(R (R Z1794 u67 67) u97 97),(R u63 Z3135 63),Z404⟩,⟨(R u15 Z779 15),Z2055,Z3951,(R u15 Z779 15)⟩,⟨(R u82 Z1103 82),Z2283,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z1877 u5 5) u33 33),Z3325,(R u15 Z529 15)⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z2128 34),(R (R Z4046 u56 56) u120 120),(R (R Z826 u79 79) u96 96)⟩,⟨Z1167,(R u62 Z2343 62),Z1167,Z1167⟩,⟨(R Z1442 u96 96),(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u62 Z1510 62),Z2965,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u15 Z621 15),(R u98 Z1948 98),Z3868,(R u15 Z621 15)⟩,⟨(R u82 Z997 82),Z2205,Z4118,(R u82 Z997 82)⟩,⟨Z1262,(R u63 (R u15 Z2398 15) 63),Z1262,Z1262⟩⟩,⟨⟨(R u69 Z329 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,(R u69 Z329 69)⟩,⟨Z720,(R (R Z2009 u111 111) u119 119),Z3928,Z720⟩,⟨Z1053,Z2253,Z4156,Z1053⟩,⟨(R u82 Z1331 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1812 34),(R u63 Z3139 63),(R u1 Z423 1)⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z2062 u120 120),(R (R Z3957 u56 56) u120 120),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1115 82),(R Z2302 u173 173),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R (R Z2696 u114 114) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1886,Z3489,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z4054,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2359,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z2821 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1490,(R Z2933 u185 185),(R u1 Z102 1)⟩,⟨Z593,(R u69 Z1894 69),Z3546,Z593⟩,⟨Z935,(R u98 Z2161 98),(R (R Z4061 u56 56) u120 120),Z935⟩,⟨(R Z1205 u56 56),(R Z2376 u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u69 Z244 69),Z1534,(R (R Z3017 u114 114) u126 126),(R u69 Z244 69)⟩,⟨(R u69 Z652 69),Z1962,Z3906,(R u69 Z652 69)⟩,⟨(R u82 Z1008 82),(R (R Z2222 u111 111) u123 123),Z4127,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2458 u64 64) u176 176),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z392,Z1746,(R u128 Z3115 128),Z392⟩,⟨(R u15 Z735 15),Z2020,Z3935,(R u15 Z735 15)⟩,⟨Z1064,Z2258,(R (R Z4163 u56 56) u120 120),Z1064⟩,⟨(R (R Z1366 u31 31) u155 155),Z2623,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1836 98),(R (R (R u63 (R Z3247 u31 31) 63) u64 64) u191 191),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z791 32),Z2093,Z4034,(R u32 Z791 32)⟩,⟨Z1129,(R (R Z2325 u111 111) u125 125),Z1129,Z1129⟩,⟨Z1423,(R (R Z2747 u119 119) u125 125),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1497 u95 95) u125 125),Z2947,(R (R Z190 u66 66) u67 67)⟩,⟨Z599,(R u34 Z1910 34),Z3632,Z599⟩,⟨Z961,Z2185,Z4104,Z961⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2381 u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z300,(R (R Z1552 u96 96) u126 126),(R u63 Z3025 63),Z300⟩,⟨(R (R Z667 u73 73) u79 79),(R Z1984 u167 167),Z3912,(R (R Z667 u73 73) u79 79)⟩,⟨(R u82 Z1012 82),Z2230,Z4135,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),(R u128 Z2475 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z401,Z1778,(R u63 (R u62 Z3126 62) 63),Z401⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),Z2044,Z3945,(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨Z1076,Z2267,Z1076,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1841 98),Z3318,(R u15 Z518 15)⟩,⟨Z816,(R (R Z2114 u73 73) u97 97),Z4041,Z816⟩,⟨(R (R Z1154 u31 31) u151 151),(R u62 Z2332 62),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1430,Z2753,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1502 32),(R (R Z2960 u123 123) u125 125),(R u69 (R u65 Z226 65) 69)⟩,⟨Z616,(R u98 Z1937 98),Z3756,Z616⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2195 u171 171),(R (R Z4110 u56 56) u120 120),(R (R Z969 u67 67) u81 81)⟩,⟨Z1248,(R u63 (R u15 Z2392 15) 63),Z1248,Z1248⟩⟩,⟨⟨Z310,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u63 Z3035 63),Z310⟩,⟨Z717,(R (R Z2005 u111 111) u119 119),Z3918,Z717⟩,⟨(R (R Z1046 u5 5) u17 17),Z2241,Z4153,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1325 82),Z2488,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z405,(R (R Z1795 u67 67) u97 97),(R u63 Z3136 63),Z405⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z2058 u120 120),Z3952,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1107 82),(R Z2297 u173 173),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1394,Z2681,Z1394,Z1394⟩⟩,⟨⟨(R u15 Z530 15),Z1880,Z3327,(R u15 Z530 15)⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z2135 34),Z4047,(R (R Z827 u79 79) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2345 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1446 u96 96),(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u62 (R u32 Z1513 32) 62),(R u62 Z2966 62),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u15 Z622 15),(R u98 Z1949 98),Z3895,(R u15 Z622 15)⟩,⟨(R u82 Z998 82),Z2211,(R (R Z4120 u56 56) u120 120),(R u82 Z998 82)⟩,⟨Z1265,(R u63 Z2399 63),Z1265,Z1265⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1735 98),(R u128 Z3109 128),(R u69 Z330 69)⟩,⟨Z721,(R (R Z2010 u111 111) u119 119),Z3929,Z721⟩,⟨(R u69 Z1057 69),Z2254,(R (R Z4158 u56 56) u120 120),(R u69 Z1057 69)⟩,⟨(R u82 Z1332 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z497,(R u98 Z1826 98),(R u63 Z3140 63),Z497⟩,⟨(R u15 Z784 15),(R Z2063 u120 120),Z3959,(R u15 Z784 15)⟩,⟨(R u82 Z1119 82),Z2307,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u32 Z1401 32),(R (R Z2699 u114 114) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u69 Z1887 69),Z3491,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),Z4055,(R u82 Z907 82)⟩,⟨Z1182,Z2362,Z1182,Z1182⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 Z2823 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z1494 u95 95),(R Z2934 u185 185),Z184⟩,⟨Z595,(R u69 Z1898 69),Z3553,Z595⟩,⟨Z948,(R u98 Z2163 98),Z4062,Z948⟩,⟨Z1211,(R Z2378 u126 126),Z1211,Z1211⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1548 u96 96) u126 126),(R u63 Z3019 63),(R u69 Z275 69)⟩,⟨(R u69 Z653 69),(R Z1979 u167 167),Z3907,(R u69 Z653 69)⟩,⟨(R u82 Z1009 82),Z2223,Z4128,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2459 u64 64) u176 176),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z398,Z1763,Z3117,Z398⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z2039,(R (R Z3936 u56 56) u120 120),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u69 Z1065 69),Z2259,Z4165,(R u69 Z1065 69)⟩,⟨(R (R Z1367 u31 31) u155 155),Z2624,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z512,(R u98 Z1837 98),(R u128 (R u127 Z3296 127) 128),Z512⟩,⟨(R u32 Z793 32),Z2096,Z4038,(R u32 Z793 32)⟩,⟨Z1132,(R (R Z2326 u111 111) u125 125),Z1132,Z1132⟩,⟨Z1424,(R (R Z2748 u119 119) u125 125),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1499 u95 95) u125 125),Z2948,(R (R Z191 u66 66) u67 67)⟩,⟨Z612,(R u34 Z1916 34),Z3641,Z612⟩,⟨(R (R Z964 u67 67) u81 81),Z2186,Z4105,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u63 Z2385 63),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),(R u32 Z1617 32),(R u63 Z3029 63),(R u15 Z305 15)⟩,⟨Z707,Z1985,Z3913,Z707⟩,⟨Z1021,Z2235,Z4136,Z1021⟩,⟨(R u82 Z1319 82),(R u128 Z2477 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z402,Z1780,(R u63 (R u62 Z3127 62) 63),Z402⟩,⟨Z777,Z2046,Z3949,Z777⟩,⟨(R u18 Z1077 18),Z2269,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z519 15),Z1852,Z3319,(R u15 Z519 15)⟩,⟨Z818,(R (R Z2115 u73 73) u97 97),Z4044,Z818⟩,⟨(R (R Z1155 u31 31) u151 151),(R u62 Z2339 62),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1436,Z2789,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1503 32),(R (R Z2961 u123 123) u125 125),(R u69 (R u65 Z227 65) 69)⟩,⟨Z617,(R u98 Z1942 98),Z3854,Z617⟩,⟨(R u18 Z972 18),(R Z2196 u171 171),Z4111,(R u18 Z972 18)⟩,⟨(R Z1259 u17 17),(R u63 Z2394 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u63 Z3036 63),(R u15 Z317 15)⟩,⟨Z718,(R Z2006 u111 111),Z3923,Z718⟩,⟨Z1051,Z2250,(R (R Z4154 u56 56) u120 120),Z1051⟩,⟨(R u82 Z1328 82),Z2499,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1796 u67 67) u97 97),(R u63 Z3137 63),(R u1 Z411 1)⟩,⟨(R u15 Z781 15),(R Z2060 u120 120),Z3955,(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),(R Z2299 u173 173),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),Z2682,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u15 Z531 15),Z1881,Z3328,(R u15 Z531 15)⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z2145 98),Z4048,(R (R Z828 u79 79) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2356,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1447,(R u63 Z2817 63),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u62 (R u32 Z1515 32) 62),Z2994,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u15 Z630 15),(R u98 Z1950 98),Z3896,(R u15 Z630 15)⟩,⟨(R u82 Z999 82),(R (R Z2217 u111 111) u123 123),Z4121,(R u82 Z999 82)⟩,⟨Z1268,(R u63 (R u15 Z2401 15) 63),Z1268,Z1268⟩⟩,⟨⟨Z336,(R u98 Z1736 98),(R u128 Z3110 128),Z336⟩,⟨Z722,Z2011,Z3930,Z722⟩,⟨Z1058,Z2255,Z4159,Z1058⟩,⟨Z1337,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1337,Z1337⟩⟩,⟨⟨Z498,(R u98 Z1827 98),(R (R (R u62 Z3200 62) u64 64) u190 190),Z498⟩,⟨(R u32 (R u15 Z785 15) 32),Z2064,Z4017,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1120 82),Z2309,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1406 32),Z2700,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u69 Z1888 69),Z3495,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z4056,(R u82 Z910 82)⟩,⟨(R u32 Z1184 32),Z2364,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z1471 u31 31) u157 157),(R u63 Z2824 63),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
