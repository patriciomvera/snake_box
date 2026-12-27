import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837764100167843978) (lf 16443416787) (lf 3440927)) (node (lf 113809185431691) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3342673)) (node (lf 7895918115861830975622) (lf 8389107741) (lf 129207784521898) (lf 3416479)) (node (lf 10537345169) (lf 113813212455051) (lf 112434676557187076642734132) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 2886000655) (lf 14430126230) (lf 3391789)) (node (lf 1204243) (lf 1515577) (lf 1612345298024710182) (lf 3539291)) (node (lf 32437673631771) (lf 630857) (lf 132507057873069) (lf 9664225296)) (node (lf 1384611) (lf 15906480269) (lf 13872528070710125068344) (lf 13825761358))) (node (node (node (lf 1812062219) (lf 131956831289446) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 1558297154224209946) (lf 3211577)) (node (lf 1220629) (lf 136901614297257) (lf 62129453998121) (lf 3342697)) (node (lf 120407194820755) (lf 127008023060679) (lf 132506990739632) (lf 102264782405656)) (node (lf 100616656707719) (lf 62127843434569) (lf 16980484285) (lf 16912449571))) (node (node (lf 95117487743115) (lf 1482805) (lf 1745053) (lf 3195205)) (node (lf 30238650327047) (lf 12685107371) (lf 1925227) (lf 3473779)) (node (lf 52228882915343) (lf 7047028745) (lf 133605898215603) (lf 102265050841116)) (node (lf 11879653513) (lf 120410953392339) (lf 3293443) (lf 117660227125306)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 52232775721043) (lf 3178789)) (node (lf 711647915559436422) (lf 1396146674501828630) (lf 133056343859362) (lf 3391829)) (node (lf 48929945346069) (lf 1532063) (lf 62129722712109) (lf 3383707)) (node (lf 86871888822416) (lf 129206509461643) (lf 139104664576213) (lf 10604027934))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 166029074677774) (lf 66526426882121) (lf 3457327)) (node (lf 3422773267) (lf 3825655833) (lf 1044962122311188646) (lf 3260771)) (node (lf 32437673615379) (lf 1745101) (lf 139104396091565) (lf 9664503824)) (node (lf 1482921) (lf 52232104534031) (lf 136905574121656) (lf 14631067738))) (node (node (node (lf 5033385995) (lf 131957099724906) (lf 5033385995) (lf 5033385995)) (lf 92487031301390908245950482) (lf 14698569883) (lf 3440955)) (node (lf 86321931657363) (lf 833265998702641304) (lf 136905372803303) (lf 3244397)) (node (lf 8043492070650799079562) (lf 118211393151111) (lf 1990771) (lf 119856968712216)) (node (lf 819747502366670982) (lf 12396576851988690042896) (lf 8658067577) (lf 113261912113206))) (node (node (lf 1140973579) (lf 4094107701) (lf 16980287645) (lf 3211591)) (node (lf 100615582834835) (lf 846779546229620890) (lf 1630362445917470762) (lf 3309941)) (node (lf 10551960965571011592206) (lf 127556839325832) (lf 1099011914909499570) (lf 119857237147676)) (node (lf 15637749897) (lf 133605361377491) (lf 3482023) (lf 128655343566906)))) (node (node (node (node (lf 1543626759) (lf 136353267253326) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 52232641372183) (lf 3309861)) (node (lf 44531361898509) (lf 101717107957927) (lf 893029) (lf 3490135)) (node (lf 10330573028832560988168) (lf 175930450870328) (lf 68727060930637) (lf 3506559)) (node (lf 417827) (lf 1053962173263995018) (lf 139104933028021) (lf 133051511095326))) (node (node (node (lf 13745036271623) (lf 138553095848026) (lf 13745036271623) (lf 13745036271623)) (lf 131953275011240) (lf 66526426767385) (lf 3277107)) (node (lf 14161191059) (lf 3825639449) (lf 66528037642343) (lf 3408231)) (node (lf 50031738740763) (lf 56630687948871) (lf 1135039063399170220) (lf 133050571571216)) (node (lf 3691323431) (lf 12322848423588720590862) (lf 2072701) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 133602810945683) (lf 1794253) (lf 3375425)) (node (lf 30238650343447) (lf 1531963) (lf 136904835915945) (lf 3375473)) (node (lf 1279055281468424212) (lf 1035941177416278150) (lf 63228563054643) (lf 131951596797976)) (node (lf 7046766631) (lf 63228026200147) (lf 1056889) (lf 126456051843126))) (node (node (lf 43432789811215) (lf 12416622771) (lf 6376087631) (lf 3260747)) (node (lf 100615582834823) (lf 4094124061) (lf 130307900334251) (lf 3408249)) (node (lf 1302679) (lf 58829979639883) (lf 66528306159701) (lf 131951865233436)) (node (lf 58827831877675) (lf 981902380739747986) (lf 3293449) (lf 138550948364346)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 12617996332616565440534) (lf 3162411)) (node (lf 1225023080250834952) (lf 12282388647) (lf 57731273252903) (lf 3391835)) (node (lf 828746454143238280) (lf 581699) (lf 110016824868412175078228012) (lf 86871082516496)) (node (lf 1466531) (lf 7315529805) (lf 1135043461982617780) (lf 12215148598))) (node (node (node (lf 756688309946753158) (lf 16241279077) (lf 756688309946753158) (lf 756688309946753158)) (lf 32439284441139) (lf 52232909840411) (lf 3424567)) (node (lf 12013756563) (lf 8120639513) (lf 66527500754985) (lf 3539303)) (node (lf 102814874558611) (lf 98531217821732469624815622) (lf 1657395039200706640) (lf 86871619387416)) (node (lf 6912663591) (lf 113813011087502) (lf 1711438235534524476) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 14698586269) (lf 3506497)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 136904835670185) (lf 3539313)) (node (lf 1286285) (lf 5973286983) (lf 1666395090623021106) (lf 86871887822876)) (node (lf 11879653543) (lf 63228026183699) (lf 3195139) (lf 136351656640566))) (node (node (lf 2080497671) (lf 12685090997) (lf 6375989279) (lf 3457359)) (node (lf 118209782145171) (lf 4094074909) (lf 129758144512170) (lf 3187075)) (node (lf 1302685) (lf 99740291179273090748661770) (lf 64329148440629) (lf 10603487262)) (node (lf 90068884532266470469812234) (lf 7852433491) (lf 3391773) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 2007253) (lf 3473695)) (node (lf 113809185431687) (lf 31339772796951) (lf 106994141370980030466244642) (lf 3162451)) (node (lf 7896026205551422750854) (lf 139100906021045) (lf 1941613) (lf 3441021)) (node (lf 1286297) (lf 129207314784459) (lf 139104933028083) (lf 113260301500446))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 20267221030) (lf 14430027926) (lf 3359023)) (node (lf 1812127763) (lf 3825655861) (lf 128108608643271) (lf 3318163)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 139104127639757) (lf 113259361976336)) (node (lf 1417379) (lf 1695823) (lf 13872528070709319761976) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 133056342933606) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 1558295504352788506) (lf 3309881)) (node (lf 15944596496403) (lf 136901614297241) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 120407194820747) (lf 118210990497927) (lf 16175169712) (lf 10201096216)) (node (lf 127005875314855) (lf 62127843434513) (lf 139104597409980) (lf 16912769148))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 2072781) (lf 3227973)) (node (lf 47830836371463) (lf 103916399583387) (lf 59930564976683) (lf 3506547)) (node (lf 1288081172555055126) (lf 15638012103) (lf 134156727894226) (lf 10469531676)) (node (lf 15637815465) (lf 133605092925651) (lf 3326211) (lf 119859250413626)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 52232775721031) (lf 3195173)) (node (lf 927828394321764490) (lf 1396146674501730326) (lf 133056612294818) (lf 3359063)) (node (lf 48929945329673) (lf 1499295) (lf 68726792478797) (lf 3408255)) (node (lf 1335331) (lf 129207314768011) (lf 139104664576181) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 48934106505241) (lf 3506479)) (node (lf 5570256915) (lf 8120639543) (lf 127558852591782) (lf 3309923)) (node (lf 50029859659795) (lf 14228750536) (lf 132507057627309) (lf 126453501706256)) (node (lf 1482925) (lf 52232104501263) (lf 16712106168) (lf 1335397))) (node (node (node (lf 11476770955) (lf 133056611369066) (lf 11476770955) (lf 11476770955)) (lf 92487031319405306755432466) (lf 14698504347) (lf 3506491)) (node (lf 954862087519248530) (lf 1116994424628740248) (lf 132506789404873) (lf 3309933)) (node (lf 8043618172539944263826) (lf 127007486173319) (lf 64329148555347) (lf 10201374744)) (node (lf 1035920284480454790) (lf 12396716465226405969936) (lf 8658067569) (lf 117659958689846))) (node (node (lf 17043571204103) (lf 7852204085) (lf 16980222109) (lf 3293511)) (node (lf 118207768879251) (lf 1548349) (lf 1630362445917274154) (lf 3342709)) (node (lf 10671579279) (lf 1663051) (lf 133605831098546) (lf 10469810204)) (node (lf 1400875) (lf 120410953375891) (lf 3514795) (lf 131953878499386)))) (node (node (node (node (lf 2617368583) (lf 138552290541646) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 12617996333166656897094) (lf 3326245)) (node (lf 44531361882121) (lf 101717107957911) (lf 958565) (lf 3539287)) (node (lf 10330573028832560971784) (lf 175930450870328) (lf 68727060930605) (lf 3539327)) (node (lf 811043) (lf 1679437) (lf 136905641074869) (lf 136350046027806))) (node (node (node (lf 22541666230281) (lf 15435874405) (lf 22541666230281) (lf 22541666230281)) (lf 131953275011216) (lf 12691900403601361141784) (lf 3309875)) (node (lf 10403111059) (lf 8120639541) (lf 62129454243913) (lf 3424615)) (node (lf 50031738707987) (lf 47834057990151) (lf 1974385) (lf 136349106503696)) (node (lf 6912548903) (lf 12322848423038629232654) (lf 68727329366077) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 2072795) (lf 3408193)) (node (lf 47830836387863) (lf 33539064487979) (lf 136905372803273) (lf 3408241)) (node (lf 1279055281468424204) (lf 1035945575462789254) (lf 1666395641519816786) (lf 133051108442136)) (node (lf 7046897705) (lf 63228026216531) (lf 1056881) (lf 128655075131446))) (node (node (lf 5301739535) (lf 12685058227) (lf 6376087583) (lf 3293515)) (node (lf 118207768879239) (lf 8389107771) (lf 130307900137643) (lf 3424633)) (node (lf 1302671) (lf 50033081278475) (lf 66528306159669) (lf 133051376877596)) (node (lf 3959775243) (lf 1089988771796639890) (lf 3457297) (lf 13825065027)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 118211661586583) (lf 3195179)) (node (lf 9731956873) (lf 12282388631) (lf 1612345848116297798) (lf 3440987)) (node (lf 1269787) (lf 614467) (lf 110016824881924623227781164) (lf 9663963152)) (node (lf 1859747) (lf 1679563) (lf 2039929) (lf 12482723875))) (node (node (node (lf 900812294652502150) (lf 16643981413) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610018867) (lf 50033349713947) (lf 3473719)) (node (lf 14161240211) (lf 66524279021593) (lf 57731273269289) (lf 3178857)) (node (lf 120407060603027) (lf 118211393167559) (lf 1657395039200673872) (lf 10200834072)) (node (lf 6912532487) (lf 13893189774) (lf 1711438235534458940) (lf 16241680498))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6863008549520194945170) (lf 16980336845) (lf 3522881)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 1080992019110232232) (lf 3359091)) (node (lf 1548445) (lf 7047028807) (lf 134706483716307) (lf 10469269532)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 3227907) (lf 138550679928886))) (node (node (lf 43432789794823) (lf 16443187381) (lf 1859683) (lf 3490127)) (node (lf 118209782210711) (lf 8389107765) (lf 1062978719843958954) (lf 3219847)) (node (lf 10671562897) (lf 99740291233316286277107722) (lf 68727597867093) (lf 10940039198)) (node (lf 129205167038635) (lf 7852466261) (lf 3522845) (lf 15704342595))))) (node (node (node (node (node (lf 1204359) (lf 119860592590926) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1745045) (lf 3490079)) (node (lf 113810124955787) (lf 31339772698647) (lf 133606435250403) (lf 3277139)) (node (lf 1253401) (lf 139100906021037) (lf 68727060930667) (lf 3539325)) (node (lf 1286289) (lf 129207314800843) (lf 136905641320661) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 14630559834) (lf 11208351879) (lf 11208351879)) (lf 20267221006) (lf 66526426882133) (lf 3408175)) (node (lf 3422740499) (lf 66524279136309) (lf 127558852821190) (lf 3514795)) (node (lf 50029725442067) (lf 1679561) (lf 139104127639725) (lf 117657408552976)) (node (lf 1482915) (lf 44535523139655) (lf 136905641238713) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 136354877866086) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 12765570287405265141786) (lf 3359035)) (node (lf 29139004497941) (lf 136901614280857) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 120409073868947) (lf 127007083520135) (lf 16175136944) (lf 113259898847256)) (node (lf 127004935774343) (lf 62127843418129) (lf 1056863) (lf 102266795671606))) (node (node (lf 1171471) (lf 4094074931) (lf 1679517) (lf 3293509)) (node (lf 47832447049751) (lf 12550824107) (lf 58830516477995) (lf 3539315)) (node (lf 1288081172555055118) (lf 13490512009) (lf 134156727894194) (lf 113260167282716)) (node (lf 12416524425) (lf 118211795902611) (lf 3350935) (lf 12483076154)))) (node (node (node (node (lf 1335443) (lf 131955220676686) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 52232775720983) (lf 3227941)) (node (lf 927828394321764486) (lf 1396146124410372118) (lf 827491) (lf 3408215)) (node (lf 10330428896601853558792) (lf 12483739806) (lf 68726792478765) (lf 3441023)) (node (lf 319523) (lf 981897982156300426) (lf 134706483601589) (lf 128653464518686))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 66526426882073) (lf 3522863)) (node (lf 5570453523) (lf 66524279136297) (lf 127008761233574) (lf 3342691)) (node (lf 32437673615371) (lf 1630279) (lf 1080994218401956012) (lf 128652524994576)) (node (lf 98967590600866) (lf 12322848423588720623686) (lf 16712007864) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 120410617757850) (lf 3522875)) (node (lf 1237015) (lf 1116994424628641944) (lf 132506789404841) (lf 3342701)) (node (lf 8043618172539944263818) (lf 127008023044231) (lf 64329148555315) (lf 126454038577176)) (node (lf 1384489) (lf 1728595) (lf 1056893) (lf 119858981978166))) (node (node (lf 1140973575) (lf 7852236853) (lf 1135026967093543068) (lf 3342663)) (node (lf 100615985504407) (lf 4094124085) (lf 1630361895557480490) (lf 3252619)) (node (lf 1302683) (lf 50033081294923) (lf 2007157) (lf 126454307012636)) (node (lf 3959791659) (lf 133605092909203) (lf 3547567) (lf 133053390143546)))) (node (node (node (node (lf 4764852231) (lf 119861129461846) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 12617996333166656897046) (lf 3162407)) (node (lf 1224988445433233416) (lf 12416639143) (lf 1892455) (lf 3178841)) (node (lf 12416393367) (lf 21475885116) (lf 62129722466349) (lf 83572547584016)) (node (lf 1368227) (lf 5436448843) (lf 1117027414004367540) (lf 138549069316126))) (node (node (node (lf 40133852274697) (lf 15704342629) (lf 40133852274697) (lf 40133852274697)) (lf 131953274978448) (lf 1794139) (lf 3391797)) (node (lf 12013723795) (lf 3825541145) (lf 62129454243881) (lf 3457383)) (node (lf 50031738707979) (lf 98530627489893313900199942) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 56628540153895) (lf 113813078204559) (lf 1711438235534524524) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 1794205) (lf 3440961)) (node (lf 30238247673863) (lf 33539064487963) (lf 136905372803241) (lf 3457393)) (node (lf 1279055281468375052) (lf 1646665) (lf 1666395641519816754) (lf 136349643374616)) (node (lf 7046766601) (lf 50033618214931) (lf 3162371) (lf 131953610063926))) (node (node (lf 2080497675) (lf 12148170901) (lf 6376054863) (lf 3342667)) (node (lf 118209782161559) (lf 68723570860085) (lf 129207851638955) (lf 3449251)) (node (lf 87421577519247) (lf 58829979607051) (lf 68727329415253) (lf 136349911810076)) (node (lf 7181131819) (lf 1089990970819895442) (lf 3424537) (lf 14362001475)))) (node (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 14430126278) (lf 3244331)) (node (lf 11879456911) (lf 12282290327) (lf 1612345848116297766) (lf 3473755)) (node (lf 17044376608787) (lf 680003) (lf 139104396091627) (lf 100065222246416)) (node (lf 368681) (lf 15906480331) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 1558297154224275530) (lf 3506487)) (node (lf 14161436819) (lf 94300641405253634983526424) (lf 66528037642313) (lf 3211625)) (node (lf 102814874558603) (lf 127007486189767) (lf 132507057856689) (lf 10939990040)) (node (lf 56628540137479) (lf 13893157006) (lf 16980549869) (lf 16643981347))) (node (node (lf 24740957921293) (lf 8929043885775664726162) (lf 16980336797) (lf 3547567)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 1117020816129196200) (lf 3391859)) (node (lf 1302559) (lf 7047094345) (lf 134706483716275) (lf 10940022812)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 3260675) (lf 12482797626))) (node (node (lf 5301723143) (lf 16443220149) (lf 63229100089443) (lf 3539279)) (node (lf 118209782145159) (lf 4094009373) (lf 129758144315562) (lf 3375485)) (node (lf 1302681) (lf 120410416455883) (lf 68727597867061) (lf 100066161770526)) (node (lf 129204227498123) (lf 12544308436063486623764) (lf 3359007) (lf 16107044931))))) (node (node (node (node (node (lf 1335431) (lf 13825253454) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 1761367) (lf 3522847)) (node (lf 113810124955783) (lf 1396146674501828646) (lf 128658297348258) (lf 3342675)) (node (lf 31337759301653) (lf 1532087) (lf 62129722712141) (lf 3359103)) (node (lf 1253521) (lf 120410416439435) (lf 136905641320629) (lf 119857371365406))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 20267188238) (lf 48934106603545) (lf 3440943)) (node (lf 5570224147) (lf 3825655849) (lf 127558852821158) (lf 3162467)) (node (lf 50031738724379) (lf 1745097) (lf 139104396091597) (lf 119856431841296)) (node (lf 1417385) (lf 43435743043599) (lf 16712106216) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 92484965266054652776169490) (lf 14698569931) (lf 3391803)) (node (lf 46731190542357) (lf 136901614182553) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 120409073868939) (lf 127008023109831) (lf 132506990739632) (lf 117657945423896)) (node (lf 127005875298439) (lf 62127843385361) (lf 25636634718) (lf 12214362166))) (node (node (lf 17043571204107) (lf 7852171315) (lf 2072733) (lf 3342661)) (node (lf 47832446984199) (lf 12550758555) (lf 1630362445917470794) (lf 3277173)) (node (lf 1288081172555022350) (lf 15638012041) (lf 134156727763122) (lf 117658213859356)) (node (lf 15637881001) (lf 133605361361107) (lf 3449251) (lf 126456320278586)))) (node (node (node (node (lf 89070240874630) (lf 133054732320846) (lf 89070240874630) (lf 89070240874630)) (lf 11068532865973856059404) (lf 52232641470487) (lf 3260709)) (node (lf 1187857) (lf 12416639155) (lf 860261) (lf 3424599)) (node (lf 10330573028832560988180) (lf 21475328056) (lf 59930564993069) (lf 3473791)) (node (lf 352291) (lf 1053955576194228362) (lf 139104933028053) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 136354072559706) (lf 1122313) (lf 1122313)) (lf 97318323159184) (lf 66526426865689) (lf 3162419)) (node (lf 12013707411) (lf 66524279136281) (lf 1908841) (lf 3359079)) (node (lf 50029859659787) (lf 56630151028807) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 1368103) (lf 12322848423588720623630) (lf 136905574121656) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 133603213615283) (lf 1794261) (lf 3350935)) (node (lf 47830433718291) (lf 1116994424494424216) (lf 136904835915977) (lf 3285391)) (node (lf 1286173) (lf 963883583378350214) (lf 64329148424243) (lf 128653061865496)) (node (lf 3825541159) (lf 50033618231379) (lf 8658034801) (lf 12214640694))) (node (node (lf 2080514063) (lf 93091568025198314593337364) (lf 6376087639) (lf 3244363)) (node (lf 118208171548823) (lf 4094124077) (lf 130307900334283) (lf 3375481)) (node (lf 10671546511) (lf 58829174317131) (lf 68727597867123) (lf 128653330300956)) (node (lf 7181017131) (lf 133605361344659) (lf 3383707) (lf 136351925076026)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 12617969311018801217558) (lf 3424553)) (node (lf 1225023080250851336) (lf 12416639127) (lf 57731273482279) (lf 3359067)) (node (lf 12416393353) (lf 21475885112) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 1400995) (lf 7315497035) (lf 1135041812513849524) (lf 12214255651))) (node (node (node (lf 9740205152083657170950) (lf 16107044965) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466419) (lf 52232909905947) (lf 3359031)) (node (lf 14161207443) (lf 8120639529) (lf 66527500755017) (lf 3506535)) (node (lf 85232590957988797898440714) (lf 98531217785703672605851654) (lf 1657395039200706664) (lf 85772107743256)) (node (lf 3691307015) (lf 13893189830) (lf 14020102025498824900668) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 16980336853) (lf 3473729)) (node (lf 47830433718279) (lf 33539064422427) (lf 132506789159081) (lf 3482023)) (node (lf 1286299) (lf 5436416071) (lf 1666395641519685682) (lf 138548666662936)) (node (lf 10920940896786378440712) (lf 63227757748243) (lf 3187075) (lf 133053121708086))) (node (node (lf 5301723147) (lf 16443154611) (lf 6376054815) (lf 3359055)) (node (lf 118208171532435) (lf 68723570860061) (lf 129758144512202) (lf 3539321)) (node (lf 10671595673) (lf 99739700883462732043010058) (lf 68727329415221) (lf 138548935098396)) (node (lf 7181000715) (lf 5973385299) (lf 3244315) (lf 14630469699)))) (node (node (node (node (lf 11208302727) (lf 133055269191766) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 118211594469526) (lf 3309867)) (node (lf 792713258540826760) (lf 828762948696850582) (lf 1612345848116068390) (lf 3490139)) (node (lf 17044376608779) (lf 811075) (lf 132507057873101) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 1941709) (lf 13872528070710125199416) (lf 13825064995))) (node (node (node (lf 2885787659) (lf 128658296356966) (lf 2885787659) (lf 2885787659)) (lf 32439284424723) (lf 1558297154224275482) (lf 3522871)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 66528037642281) (lf 3309929)) (node (lf 120409073885339) (lf 113812943986823) (lf 16175169768) (lf 100065759117336)) (node (lf 88859811120682653817520134) (lf 113813011087502) (lf 16980549821) (lf 16644333688))) (node (node (lf 42333143965709) (lf 8929061900174174208146) (lf 2072789) (lf 3178821)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 1117024664621220008) (lf 3424627)) (node (lf 17044242358287) (lf 7047159881) (lf 134706483585203) (lf 100066027552796)) (node (lf 12416589993) (lf 102158438020455122562727954) (lf 3285391) (lf 113262180548666))) (node (node (lf 5301854223) (lf 1499191) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 6715326495144419672198) (lf 8389107757) (lf 1062978719843958954) (lf 3391869)) (node (lf 1302673) (lf 129206509478091) (lf 112434676543674628493180980) (lf 102265185058846)) (node (lf 129205167022219) (lf 1745107) (lf 3408159) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a42ec3e90839 0x127242fc319063e 0x126a430c18d0326 0x1bc1124863865a) (w 0x1abe38486ae90cb 0x1944433c7090bf9 0x189a435c16310d3 0x21b635986278dea)) (q (w 0xc52437c7090ca1 0x4c40b1487190d2 0x21d6028808890e7 0xc5c32dc5ed0cb5) (w 0xc5c2f5865890ef 0x1bd437946598c0a 0x167c43cc6550de7 0x1214252487b862e))) (q (q (w 0x21fe384862290fb 0x17ac440c7110b8d 0x59c442c6051107 0x17bc38385c6910f) (w 0x1682445c6ef1113 0x1c24322488d8572 0x199435186108c8b 0x1682447c323033e)) (q (w 0x17a435a48919116 0x188a44ac4a11127 0x77426f462390de 0x226601183bc912f) (w 0x181a44dc7090da1 0x4c40b286078bda 0x1b2244ec5c70e26 0x67c28c860d0dda)))) (q (q (q (w 0x18360dc82228a33 0x1b42364c55b09ed 0x17b4389489f90fe 0x1b5c30148a18b8e) (w 0xbc43b848a38c52 0x229e19683bc914b 0x592079c0f30845 0x7d411248a98262)) (q (w 0x3a456c77f1157 0x18ba457c19904b2 0x67c12486090df2 0x22c615582868c5f) (w 0x1662459c2f30621 0x12fc29b48b584f6 0x22e64518164916f 0x170a45dc27104b5))) (q (q (w 0x194245ec213042a 0xc4c16c88bf8c8a 0x230e28e853e9183 0x13da462c5830acd) (w 0x21a40b348c78a3a 0x1e9400748c9862a 0x23362f786fc9197 0x1e5233cc6d70cf1)) (q (w 0x1a9433d48cf8b9a 0x179e2f386388cf7 0x194a2fec8cd0bf9 0xc54468c6ff0e02) (w 0x2356237878691a7 0x192a46bc7090d2d 0x1c04323464b8bd6 0x1a7a46dc5ff11b3))))) (q (q (q (q (w 0x1ea4007464b8c96 0x237646b86fc8f53 0x237e418846f1045 0x3a470c7c3001d) (w 0xd1c1db479d8f3a 0x1c3638685c691c7 0xcaa450c8a10c7d 0x2052472c46308be)) (q (w 0x18a2473c47108ea 0x195c11388e98bd2 0x23b643f86fc91d7 0x52e0a680090295) (w 0x5363ca84771045 0x23be3c184771005 0x23bc23c84750f09 0x18de384863691df))) (q (q (w 0x1942478c8790b41 0x23d614588f38c6e 0x181414585eb0c79 0x1a3e37a868e8c7b) (w 0x1c2434548f78c02 0x180247cc6ef0d17 0x1e6400748fb8bce 0x18a436b870e8f33)) (q (w 0x23f611386298b8e 0x2082316c5ed0c59 0xcaa47fc7cb0556 0x1c0437f490188b6) (w 0x24162f586049207 0x67c32086fb0c15 0x89c2f5862a8c83 0x177c31845eb8c0a)))) (q (q (q (w 0x6b22efc60f0496 0x1f0c0d647a58f4a 0x67c2f286128f87 0x184e2c185aa8bcb) (w 0x1592483c3eb0841 0x121427c49098b06 0x243647583149217 0x1a62487c7090ced)) (q (w 0x244e34689118e02 0x17243ca4915887e 0x24662e88792922f 0x16b448dc4d311c9) (w 0x211c2648854923b 0x248619d83bc923f 0x169a491c5d11041 0x19e430149258b06))) (q (q (w 0x20742648818924f 0x189e31386389253 0xef41db80530111 0x235646a87848c73) (w 0x235423b84731029 0x24ae1e9882691ab 0x24b617982f10eed 0x171c18a886f0e0d)) (q (w 0x1db2497c3010e0f 0x1fb2498c7e705e2 0x213a499c77305e2 0x20ba49ac76f0602) (w 0x204249bc79308e6 0x208249cc79308f2 0x59a49dc79308ee 0x190415e493d8cb2)))))) (q (q (q (q (q (w 0x1e863d0800e8c83 0x1e4449fc47d0f19 0x250e13a80ca9283 0x251611388a302cd) (w 0x72a4a3c3e50841 0x7742a241cb832a 0x4843b6494983b2 0x1c424a5c7e70f16)) (q (w 0x181630287118d4a 0x1b0a4a6c5e90da9 0xd2c1de494f8e12 0xbdc0fa82dc92a3) (w 0xb340d482ca92a7 0x171447583168597 0x255644f8536859b 0x192436fc6f50dbd))) (q (q (w 0x14dc44d86c28c93 0x1c2638486da8d87 0xe3e226839b071d 0xc4a4abc1df045d) (w 0x256e2dc895991a2 0x25763e681b9104d 0x1bf2166c1b90599 0x2586273895f929e)) (q (w 0x1bc236dc8cd0db5 0x1bc62cf85b51206 0x1824466c6f90ba9 0x7dc4b1c19f0002) (w 0x12bc2cf496583de 0x25a62b7879292cf 0x8a236ec7010db9 0xaac426496b83ea)))) (q (q (q (w 0x25a64b4879492db 0x25be11286230629 0x24b8c5c505e6 0x1b4a2eac5d70baa) (w 0xac1de45d79206 0x25ce2b685b68da7 0x191c312c7010c49 0xaa4155875492eb)) (q (w 0x22fe45f82dc92ef 0x171417989798626 0x25f60fa87ee92f7 0x19324bfc1b90515) (w 0x140c2dd45ed8bda 0x26062b785b88c9b 0x12224c1c1b90941 0x17a431d44898336))) (q (q (w 0x15402b8500930b 0x1440298500930f 0x262e15583169313 0x13e24c6c4b10b45) (w 0x226c33b498f8a3a 0x1b542f486568cef 0x156244dc3170bd3 0x115c48049918482)) (q (w 0xc4c47982889203 0x107e075841e9327 0x1ad24cac6d70d8d 0x128414386b5930a) (w 0x265e12082da930b 0xb624ccc7010d89 0x132c29f499b8bda 0x227e44f8224933b))))) (q (q (q (q (w 0x1b12254c1af0951 0x140c29f46258c4a 0x197c37c86828d8b 0x267e2b788128d07) (w 0x50646f814111c1 0xc5a4d0c3850899 0x10b42d149a38b8a 0x26362e2898c934b)) (q (w 0x169a4d3c5050b75 0xcf41de49a9895e 0x26b619d84229357 0x10844d7c3ff0655) (w 0xfa422649b1935a 0x26d628285389367 0x89a359c6f50d65 0x13c1dd495592aa))) (q (q (w 0x26e619d832a936f 0xeda4ddc4510655 0x78c26e49bd8676 0x165a4dfc53f0a86) (w 0x27062d385ad04f6 0xeea4e1c44f1375 0x69c11949c582e6 0x77c1644233846a)) (q (w 0x127c35a828a846b 0x27262b685a6938f 0x9c416449cb895e 0x16ac0f384da939b) (w 0x25842dd49cf8b4e 0x23b42dd49618b8a 0x17140fa8505044a 0x2746474822491db)))) (q (q (q (w 0x16ea39ec73d001d 0xa2a2f7c5ef0dfa 0x233432f46278c4e 0xc432fc3230002) (w 0x44406380c3006a 0x8fc4b14035821e 0x11c441748cd8472 0x68400749d39022)) (q (w 0x1f3423887c88343 0x1d14238874893ab 0x276623d856493af 0x239c402846f1005) (w 0x1c9423a872293b7 0x207423a880c93bb 0x1f8423787e293bf 0x2064237882693c3))) (q (q (w 0x1d1c237874893c7 0x2074237882a93cb 0x27a61f4842093cf 0xf9c4f5c4030ac5) (w 0x27be1c283b693db 0x27c62d381e70b55 0x23ce14488f3062d 0x67a4f9c06f0e39)) (q (w 0xe6c22645df8bbe 0x11dc069816293eb 0x27e612a856a93ef 0x22424fdc7010bfd) (w 0x244438548918ade 0x27fe2e3843d13fb 0xaee01982bb0221 0x28061b683730cbd))))))) (q (q (q (q (q (q (w 0x59a501c4850ac5 0xc4a47dc28911f6 0xc4a502c5cd0602 0x14ba478c5d111e2) (w 0x17bc34b4a07873e 0x141427345ef887a 0x841b2803a9413 0x13242a24a0b83ca)) (q (w 0x1a664fd8698941b 0x27ee098844110e6 0xf561ea83cf0cbd 0x1b5c32fc70f0b8d) (w 0x283e15c83168e1f 0x28461b881230881 0x151429f8219140d 0x220e441869e940f))) (q (q (w 0x10f436386d70d39 0x284e1b886c789da 0x26da50ac12102c5 0x1c2c2e349b780ae) (w 0x171c3028164942f 0x1a94371460580fe 0x13da50cc69f0aa6 0x159250dc37f0a46)) (q (w 0x8dc2b34a1d84aa 0x22864508288943f 0x58a50fc56d143d 0x13342534a21910a) (w 0x1a42512c1c31447 0x21ca388c5c70e22 0x1c0450b4885910a 0x16d4514c6ff144f)))) (q (q (q (w 0x1bfc380870a9457 0x199e33383228dff 0x6b429881c51445 0x288e14d84208e17) (w 0x1b52516c8d10b75 0x1a9434846d58e1e 0x171c37f85ba8d23 0x1c3e0ff88ae8dff)) (q (w 0x171c16f85ed0e25 0x28c632d8a04945f 0x108231fc65d0c7d 0xeda519c41d0056) (w 0x16aa51ac3bb004e 0x9c42d54a378586 0x28ee17b82da9473 0x28f651983510839))) (q (q (w 0x28fe1db8a3506a5 0xcaa520c2c10b59 0x3940b14a43873e 0x291e1f18a42948b) (w 0x16aa524c4b10935 0x76c2d64a4b851e 0x1592526c4d1094e 0x70c2534a4f851e)) (q (w 0x9342b24a5189a2 0x198c1914a538b0e 0x29562eb85b48cc7 0x1294253802d069d) (w 0x29661a584ac94af 0x225e25288970959 0x169a323ca270c8d 0x941de4a278992))))) (q (q (q (q (w 0x297609882de94b7 0x297e195837f147d 0xc8a530c1310881 0x11ec2b146658cca) (w 0x15ac13b859894c7 0x7442634a658ac6 0x159a533c49b0942 0x1a0c1914a399472)) (q (w 0x1a7e352869e8d07 0x1a5a352c1470899 0x394144469790de 0x191e32382da90df) (w 0x13e427b80590719 0x171c4fe843e94d3 0x1072535c12713fb 0x132429f4a6d868e))) (q (q (w 0x29c615c88f094df 0xc5a539c07102c9 0x2bc4a14a758552 0x121e0cd8486815f) (w 0x72212fc19904bd 0x66c24541c9832a 0x9760cc825c8917 0x80a100c1970401)) (q (w 0x66412d4203832e 0x22ee0cc88ba84b7 0x15fa261c48f0985 0xc6419c457f8926) (w 0xdee18d837a8673 0xdda1bcc31b06f1 0x63c0fc43778636 0x131624784c483f3)))) (q (q (q (w 0x1602263c48f098d 0x64412545818926 0x9260c882488497 0x146a123c191048d) (w 0x124428b451b8922 0xf7e18e83de8a2f 0xf721edc31d07b5 0x6340df43dd863a)) (q (w 0xcde18c8336837f 0x120219ac3190669 0x64c23f44818326 0x120e0c9848288ff) (w 0x532439c47310e5 0x64431741418282 0x250e0c789648c5f 0xf524b2c31b1401))) (q (q (w 0x173449743d5863a 0x1c2e003870a9403 0x22f0c5e10001 0x176400045e38bc6) (w 0x176e2ed80008bb3 0x67a000c5dd0001 0x182c0cf45dd8c12 0x182e307819e8c13)) (q (w 0x75a0cfc611033d 0x188410741d78c2e 0x9be31a826e841f 0xff2191c6610645) (w 0x1c4c2e343fd8d12 0x17e638085f88b8f 0x9ba107c701041d 0x1c041fe426f8e02)))))) (q (q (q (q (q (w 0x17d637a85f487fb 0x17ca0ebc6f503ad 0x19742fd45f38dae 0x183e37c86a68bf7) (w 0x1862308c6f90c29 0x1bec30d46158df2 0x176637d85d88c2f 0xc8a304c6fb0c11)) (q (w 0x1bb42ed43238df6 0x186637686628bb7 0x19c230dc6cf0d51 0x1b3c00046218d9e) (w 0x182e367860a8003 0x19aa2f8c6a30be1 0x1a8c33946358d46 0x178635185e08cbb))) (q (q (w 0x178a330c6a30cc9 0x65400745e38c9e 0x6960d2800e832b 0x3a0cdc19b001d) (w 0x65c007418b8316 0x6660cc800e832f 0x3a0d1c1a3001d 0x1dec007464f8f56)) (q (w 0x19963d7800e8cc7 0x3a335c7bb001d 0x1d7400746718f6e 0x1a263df800e8ce7) (w 0x6b2007c7b3001d 0x2c0d64007800e 0x3600681ac8017 0x11fa0d6c31f0901)))) (q (q (q (w 0xc7c241447f863e 0x6b624681ac8903 0x120223fc48d08fd 0x17344594481891a) (w 0x1a8e23b8a448907 0x96a353c47313f5 0x13742a246a9838e 0x13762978219034e)) (q (w 0x49c51d46cf937e 0x1bb614988ba8daf 0x66237ac94d0a6d 0xc4a37cc00b000e) (w 0x1c0615c86fb85e2 0x1c4e1f880bd0ac9 0x26fa3aec39f0a85 0x12e4447477b8a4e))) (q (q (w 0x222432844b7896e 0x1ebe2f086328f57 0x1ece2d088f90829 0xbc43dbc12105b5) (w 0x1efe1be8a3e8f77 0x1a8a47cc63f0511 0xffc4f549fb8246 0x1594200856a93d7)) (q (w 0x291649381649477 0xedc53bc0530721 0x8642974a79877a 0x1792297c53f0a8a) (w 0x17f42dd4a7b85fe 0x298e1e68a628bfb 0xc5a53ec3010b75 0x28b418a4a7f8f56))))) (q (q (q (q (w 0x2a0e4418a109503 0x159a542c21912ad 0x178c3564a878b32 0xc5c43c85a29513) (w 0x2a3629f84af1517 0x12aa547c3cd0acd 0xeba548c4af035e 0x291603883c3148a)) (q (w 0x2762549c12313ed 0x141437f49d9846e 0x2a562648a068dff 0x259254bc9030b71) (w 0x196c1894a9987b2 0x10fc48984149537 0x2a761e9842d01a6 0x2a7e2da88d11409))) (q (q (w 0x17ba3d9c0d90f65 0x1ada2f7c50506e2 0xcc424d843d0d3e 0x1eac1894aa186e2) (w 0x2a9633c83b29547 0xc553c3530779 0x2aae1c88aa980a6 0x16e436b854f087d)) (q (w 0x2ab643483128daf 0xc04557c8d30b71 0x14c2559c56f1563 0x2ade2808ab5842a) (w 0xabc3d94ab989ee 0x2aee2f186c08f67 0x14745344abd8986 0x2b0603288a6957f)))) (q (q (q (w 0x2882561c2f11545 0x14444474ac581a6 0xc04538488f8a26 0x2a16542853e94e3) (w 0x2ae2563c2970b55 0xf342104ac9870a 0x2b362b685aa9597 0xbcc3834acf8542)) (q (w 0x1b5e09386d695a3 0xc5c569c5e90a75 0x2b5e198849a95ab 0x10fa569cad30629) (w 0x286421e4ad98246 0x2b6e1b889fe9433 0x2b7619683cd0839 0xf7256fc39b09ed))) (q (q (w 0x11ac19543dd8d06 0xf3421e446988d2 0x1a0e2f286cc88d7 0xfd2570c5050b69) (w 0x2b8e211841d016e 0x132c2524ae58682 0x2ba6242834115cf 0x2992575c3630a7d)) (q (w 0x121427b4aed890a 0x16241f1856295df 0x2bce2c5856495e3 0x13da57ac283048d) (w 0xdea57bc51f0706 0x2be61d883ad008a 0x1b0257dc32d0845 0xd0420e4afd8bca)))))))) (q (q (q (q (q (q (q (w 0x2c062b78ae095ff 0x2c0e2568363094d 0x29a213ec27d0b31 0x2c162428aef0736) (w 0xcaa583c34d0845 0x2bac20e4b098686 0x2c3611b82889617 0x170a585c51d1615)) (q (w 0x120a587ca690ab6 0xdac2354b11856e 0xe3400483f088d7 0x2c5619884129627) (w 0x15ec44782b70621 0x2c5e2dd85b90afa 0x14ba572c32715c9 0x2b2a58cc3250996))) (q (q (w 0xf342ab4b1b819a 0x29a42658488963b 0x14ea58fc51d1186 0xe7c55a4b218786) (w 0x16a255ac4f70a02 0x77c2d64b238ada 0x2c9e26789c8964b 0x722594c3430845)) (q (w 0x2cae25384a5005a 0x2caa596c2a10b55 0x129c52685ad052a 0xf5c06e8418965f) (w 0x2cce28f84f69663 0x129259ac4d30655 0x100c4e04b37899e 0x2cee2648a271673)))) (q (q (q (w 0x2cf619384d31381 0x14fa59fc9af1479 0x2b3c1894b418a3e 0x16aa5a1c2f30b72) (w 0x148c1954b458b2e 0x2d261798314968f 0x2d2e2c882bf0b51 0x2d3638686df0aa5)) (q (w 0x169c5a7c4af093d 0x2d4e15f85aa96a3 0x147426a8b250a81 0x2d56108822e964b) (w 0x273c26d81a90b2d 0x2d6623d84f896af 0x2a6227fc36b09fd 0xf4c58a4a9987a2))) (q (q (w 0x161c5a947118e22 0x2d4e5268b2a962b 0x58a5adc3ef0ad5 0x93c2b34b5d81a2) (w 0x14a42e14b5f8b0e 0x1c4e389856296c3 0x1b5a597c485165d 0xd1c25246d785ee)) (q (w 0x2d961bf832a96c7 0x108a5b3c2150401 0x273a44cc3491132 0x2d4a5b4c3270b1e) (w 0x2ad25b5c5ad0586 0x8408c4b6d870a 0x2b8a015c3530056 0xeea5b7c3270676))))) (q (q (q (q (w 0x2dce2808b7180a2 0xcf41db4b758712 0x2cce1bf8b3296ef 0x12725bcc3230cd1) (w 0x59a5bdc4b9036a 0xdac1dd4b7d81ca 0x2e0625185a696ff 0x10fa5c1c0650775)) (q (w 0xd8c1db4b859596 0x2e261c483ba970f 0x2e2e1f680f90841 0xf8c5c6c5850ac5) (w 0x2e462c289ce971f 0x2e4e1f781450899 0x14fa5cac37f0775 0xdfc1db4b97873a))) (q (q (w 0x2e6e269852e9733 0xfb42104b9d8656 0x2e862648b2e973f 0x27aa5d1c1df0a89) (w 0x29dc1de4ba5890e 0x29e253bc34711c6 0x2ea61928ba78676 0x14ba26ec39d09b9)) (q (w 0x13744df4b97972e 0x26be1cd89ae89bb 0x15925d5c631048d 0x71c52c4bad846e) (w 0x71c1a584aa94b3 0x108c05b8a6c975f 0xb1c2d64bb1868e 0x2cda5dac4d11767)))) (q (q (q (w 0xb0c1864b37867a 0x2ee6194852c976f 0x104a5ddc33f0779 0x15bc4784bbd87a6) (w 0xcec1f6841c977f 0x10f448984189783 0x192e32582dc9227 0x2f0e1f4833b0839)) (q (w 0x16aa5e2c5bd0b4d 0x16442d74bc78b22 0x2f2e201832a9793 0x10fa5e6c63f0515) (w 0x6ac2984bcf824e 0x2dc0ca4bd18b32 0xd242114bd38052 0x177430a81f897ab))) (q (q (w 0x2f66178870697af 0x14025edc2b90fb1 0x1eac2414bdd890a 0x2f8618087da97bf) (w 0x223a5f1c2f70b75 0x1f3225ec4bd097e 0xbec1894be586e2 0x4bc2f04be78566)) (q (w 0x1184195412f8256 0x2c3cc4be988ca 0x2f843af4799801a 0x1c125f0c46508c6) (w 0x2e42b34beb90ee 0x1e6600387988173 0x24565de83d31229 0x2ada545c4b11515)))))) (q (q (q (q (q (w 0x159255bcaef090a 0x28225dec24f0b0e 0x85c2a14a6394c6 0x2fbe093895297db) (w 0x2fc6091847302c9 0x254a5f9c33d0655 0xbdc4d386fd0c8a 0xd2404183bc97eb)) (q (w 0x2ce659c85a697ef 0x27025fcc2410aa9 0x2f4c2114b5796ae 0x1ad42504bfb883a) (w 0x171437a46b58516 0x26d40fa889e97fb 0x2ffe15482cc913f 0x264a45fc8bf0629))) (q (q (w 0x23ca4c9c5c50552 0x23d418b4c018552 0x300e05a819891eb 0x15ac2b1827704b5) (w 0x301e1f4856a980b 0xfa42b182770ad5 0x302e10389629813 0xfa4604825b0ad5)) (q (w 0x30062e28c009813 0x722606c2a911e9 0x303e25284ad03ba 0x1202608c3470845) (w 0x4405282411512 0xa1c25081f503e6 0x1abc11182270516 0xc5c328887f0c6e)))) (q (q (q (w 0xb72544c1b90b8a 0xbc418a497592ea 0x305605d84209827 0x13b2544c2a91511) (w 0x21c4a84c1788f6 0x14045b384f69833 0x189631284ea96cf 0xcaa60dc3470959)) (q (w 0xd1c6074c1d8682 0x30861c28500983f 0x308e0dd81b312c5 0x155a612c47d0aa5) (w 0x18542ee4c278482 0xc645bc83349853 0x155e36e855696f3 0xa1a615c62d0445))) (q (q (w 0x188c1114c2d8482 0xc7c2468962985f 0x30ce179879c9863 0xa1a61ac3630845) (w 0x89a61bc6510c6e 0x9e41644c3980e6 0x12b261dc5ab13e2 0x25c2012c025004e)) (q (w 0xffc1f94c3d83ea 0x2236216888c87e7 0xef261fc0c50225 0x129a620c52f06c6) (w 0xbd416c4c438992 0x36460642f58472 0x5f44f28c458b8a 0x18841bb4c4791aa))))) (q (q (q (q (w 0x13b434280690a16 0x250c1ef896f09d2 0xcb423d8829082e 0x20b425584a7090a) (w 0x2efc2be857b095e 0x209421685a10b46 0x253c345846f0fee 0xc5c32a86f30ca2)) (q (w 0xc244f040698b8a 0x171456685b887bf 0x132429b89e68c43 0x18844174685895e) (w 0x11bc473830100d2 0xc5c329890301b2 0x1a12034c5c50552 0x159c41646218b8a))) (q (q (w 0xcb420b83cd0a9e 0x168c2b684af0956 0x11bc2e2842d0b42 0x133c4724417846e) (w 0x105c41785ad0d0b 0x1a2c06c8c0108de 0xc5c32a86f30ca2 0x17140be89e50552)) (q (w 0x8fc1ef441791aa 0x300420b883100d2 0x1da439389e501b2 0x278c0bc817f02fa) (w 0x6bc0dc81b70362 0x1a623788d5188e 0x1a41efc30b0f99 0x20c2034c46f11aa)))) (q (q (q (w 0x239220bc82d0ade 0x12144f548e7867a 0x20b41c8832b159b 0xef4120839b067a) (w 0xc240b989e10776 0x3640dc828913c6 0x5f44f289db188e 0x11bc18b86510c6e)) (q (w 0x235403482a10b8a 0x1a646a846f07be 0x15121efc0d907bd 0xc2c16549e1950a) (w 0x175428a85dc950b 0xc406280c30a72 0xd4088810f078a 0x5f45424bbf8b8a))) (q (q (w 0x30fc0cf4a8591aa 0x2c262820506c2 0x178415f82c10d82 0x33c06b87cd0bc6) (w 0x1e9c4128bbf01b2 0xa8401e846f0fee 0xf1404c40cf8b36 0xd862f1866700be)) (q (w 0x44406380c301ae 0x33c0ea84c10226 0x11bc3fb87a7104a 0xd82067c2a1007a) (w 0x43411380c300da 0x552036c1d503a2 0x1454085860905f2 0x17c1e285390132))))))) (q (q (q (q (q (q (w 0x1b426286bd0646 0x33c213842b081a 0x209424a8a850b36 0x1a401e87f70f4e) (w 0x5f44f281790ed2 0x194c2fc865110fe 0x17cc4a686550bea 0x171415083170cae)) (q (w 0x2354237817f0e4e 0x174284820e80bf 0x43202ec2fd03de 0x24c2f18227002e) (w 0x5540a880a90122 0x179406282f904de 0x194c2fc865110fe 0x171418b86550bea))) (q (q (w 0xff42078bbe80db 0x1b433380c7084e 0x14e41e285a70ada 0xf43fb87a7104a) (w 0x19542fa817d13ca 0x20a402e8657129a 0x276c03480851712 0x1c9c2e283170ca6)) (q (w 0x23540bc876902fe 0x102401a405d88de 0x117c389406d881e 0x272461240918b06) (w 0x237c0368091105a 0x121c02e85070a0a 0x12cc4178b891052 0x17c4f184b1096a)))) (q (q (q (w 0xf43fb87a7104a 0x5e43b48069010a 0x1944384817d13ca 0xa8418b86550bea) (w 0x279c23787270b8a 0x276c46a817f13c2 0x1044205803480bb 0x1b623e882880bf)) (q (w 0x2354042849b1712 0x239446f409393b6 0xcf41c488290a0a 0x235404283bd0776) (w 0x2694417409993b6 0x20b428288df0122 0x2e240498829090e 0xf1402f809913c6))) (q (q (w 0x279c02e85370a76 0x1fdc3d3882513c2 0x276c0348085007a 0x5f44f281790ed2) (w 0x17d437986510d5e 0xc5c32b894d0caa 0x5fc39385c50542 0x20b202ec8d508de)) (q (w 0x17c46f80930122 0x2aa202fc5070a0a 0x12541dd83bd06c6 0x276c46a8069010a) (w 0x17144d2409180ba 0x188404c89e68127 0x24c41780998992 0x174257809113c6))))) (q (q (q (q (w 0x195432b86f3129a 0x1a42e282a1062e 0x2354237817d13ca 0x171402f853680bb) (w 0x11bc3fb87a7104a 0x134c553405f807a 0x121c02f89e70123 0x2644f18b891052)) (q (w 0x17d44a68093105e 0x195432b86af0de6 0xc2e283170ca2 0x1da44ed8069010a) (w 0x1c9c0be89e502f2 0x12bc46a846f02fe 0x2661b1835280bf 0x16fc2c8821f0015))) (q (q (w 0xcac23684d90b7a 0xee41c08059009a 0x235404285ab0806 0x8cc001809913b6) (w 0x276c04280030122 0x13646a817902fe 0xe0419584030b55 0x20bc02684cf0776)) (q (w 0x1a4042805f0572 0x11bc0be89e513b6 0x16b2026c05d11aa 0x2af202ec04d00ba) (w 0x2efc19080c30062 0xaec01a810f0222 0x1e9c412849507be 0x10b401e846f0fee)))) (q (q (q (w 0x139c0f78c30806b 0x30c01886c509d6 0xf7c0878111018a 0x20a44f383bb06d6) (w 0x278c5c484b10972 0x21401e87a7006a 0x5e43b489db00d2 0x19444a7842d009a)) (q (w 0x24c32b894d0bea 0x171418b86550de6 0x20bc15c817f0e4e 0x5f44f2846f00ba) (w 0x21e44c6403191aa 0x171415c842d062e 0x4940618150806b 0x13623e8554807b))) (q (q (w 0x170a02ec4d30a7d 0x9c437c8525060a 0x2f42d589f11176 0x17e2c185650ac6) (w 0x1a627c839d0a01 0x246039807f0e31 0x2443c1806f0e45 0x31606888868187)) (q (w 0x8a2063c3310761 0x1fc44340cf8c52 0x42e072841481af 0x1f7c3c181210ec9) (w 0x1e3c0908770821b 0x148427c410f8fd6 0x44e4f5832a8223 0x1be445d81fb00d2)))))) (q (q (q (q (q (w 0x2f44f885ab04e2 0x23ea092c5650ac6 0x111c389415581ca 0x174c42a41d18ac6) (w 0x45416441d58b9a 0x49419381d1186a 0x1be445d81fb0a02 0x169c4f885ab04e2)) (q (w 0x4962b28563017a 0x171a0e8c15708d9 0x87e179820f9336 0x3400580070f39) (w 0x1c00586628467 0xaee33b83ae84df 0x269a137c00d04dd 0x1652191c30112b2))) (q (q (w 0xf7e2e183618806 0x12b21fecb03069d 0x12142534409890a 0x10361ff83f08817) (w 0x6b2207c52509f1 0xeb2208c5e50d5a 0x27c416443ad86e2 0xcb4552869c884f)) (q (w 0xf94195442b887a 0x13064cf880e87cb 0x145639a856f0e61 0x1f422fac5830b85) (w 0xdb41ea460988fa 0xe7c29643d586e6 0x18862b68a8e8a5b 0x18a6192832708d9)))) (q (q (q (w 0x170a333c5050f19 0x28cc07f452d8a5a 0x30dc18846778842 0x1b1610a826e8d7b) (w 0x14da46fc5cb155d 0x252425348fb8962 0x8b4137498d89ae 0x1574244499b8456)) (q (w 0x98c0528af48abb 0x15062648540933f 0x26962c883030b85 0x16ba4e4c5910b4d) (w 0x14fc2a285bd03be 0x13545d149e189aa 0x9bc48d89c893c7 0x18b434949c993c2))) (q (q (w 0x279e1b8844093c3 0xfd4571800506a1 0x494525856486a3 0x293c0924a8589de) (w 0x10416e4a4f890a 0x7d443f8645044a 0x2a960fa84e8951f 0x2a9e2b28485139d)) (q (w 0x160c3ca82f311bd 0xc1c3bf8aa70ada 0x245b348df8f1e 0x9bc553c1c304b6) (w 0x158c2b585870e1e 0x29341374abd890a 0xdfc1cf8aee95eb 0x133455384a69747))))) (q (q (q (q (w 0x2adc10a870f04de 0x2a9e2428aef0a02 0x121419e8ba30225 0x2efe210834e9747) (w 0x2efa61bc0590401 0x30dc0d38b2b06c6 0x1405e8257016a 0x2c125dfcba3090a)) (q (w 0x44a61fcba309e6 0xd1461f8c478706 0x1642428bbf0cc6 0x2c142428c46977f) (w 0x2e8c5df88af068a 0xfc25dfc05909e6 0x198a61fc34f000a 0x30fa623c34d07da))) (q (q (w 0x198a624c32b0706 0xc941a28a6907de 0x15ac51d8c471892 0x12142798059177e) (w 0xe2c3314bbf9746 0x2992589cb1307de 0x2c4c625c5630b7a 0x2e8c1938341068a)) (q (w 0x12145df806909f2 0x12145df80690226 0x158c2c68aa6977f 0xca451d83e315e2) (w 0xd3c5218aa7890a 0x2efc5778ba30006 0x2a9c5a38a64989b 0x2bbc242834d188e)))) (q (q (q (w 0x148c5324aa7977e 0x2b34242832b187e 0x2bbc5d18c4d154e 0x16243854acd977e) (w 0xca41f385630b1a 0x109421486188e17 0x1a2c57c84130cde 0xf0c29a86d1121e)) (q (w 0x78c1e6809f0e32 0x1e3c26f8a650b9e 0xe4c57b83a10a46 0x94010870b0656) (w 0x23bc52b834f095e 0x13843c487810f0a 0x1e4c5d18783065a 0x140457782150a06))) (q (q (w 0x2b3421a8485177e 0x26cc02a8aa68727 0x2efc2808acd0726 0x15143c74393890a) (w 0x1c6404883b10786 0x172432f4413813e 0x9342b2858b0f2a 0x104c0ec826f1656)) (q (w 0x88c31588e90cf6 0x1e0c19689890096 0x7ac57782150f26 0xd941b18bbf0a02) (w 0x6bc1a08ba311de 0x12e24283931606 0x1eca209c3ef1895 0x46439c8425885a))))))))) (q (q (q (q (q (q (q (q (w 0x15ac1e68bd30162 0x70c3be8b6704b2 0x1e3c13785cf03b6 0x2bbc10a851d0b16) (w 0x10a62b684850a02 0x1df429ac30716cd 0x46439c842d0f66 0x17241e68bd30162)) (q (w 0x10a43ca8a65116a 0x198c20987130ada 0x2c0c3c288ef0096 0xc9c1a0834506ca) (w 0x1e4c5df8aef0726 0x2bd2025cba3090a 0x2c4c5778501042a 0x2e8c2428325068a))) (q (q (w 0xd1602585870b0a 0x1a457784d10d89 0xd141958c4914ae 0x16145d18485188e) (w 0x2af21a2c04b0b0e 0x9bc26884a7005a 0x12c2428aef042a 0xb412b86628727)) (q (w 0xe4a209c4a71656 0x161419580690736 0xe4e242804b0b0e 0x2bd424281a70825) (w 0xd142b58393099e 0xd1602584850b0e 0xe4e2b2824d0249 0x292c12d4413890a)))) (q (q (q (w 0x12142b18565017a 0x10a412a81248853 0x12141a285650826 0x22f448543458096) (w 0x934528826f0a4a 0x12142c1805f0aca 0x13e454285008827 0x1214025834503fa)) (q (w 0x2c0c14885ac8853 0x10a42c2832b099e 0x294413781fd00d2 0x12140258345049a) (w 0xcac2678b528853 0x161c12d870f00d2 0x2400184850b0a 0x494214804b068a))) (q (q (w 0x10a602584850852 0x1a419583411625 0xd140018ba30a02 0x12142148a3b0ad6) (w 0x18ac0fe8af48c57 0xd1421485650b0e 0xcaa025c4850096 0x2ada1a2c51f0996)) (q (w 0x162c1a284df064a 0x159451d85870853 0x2bbc607826f049a 0x774001805903fa) (w 0x12c43e8485095a 0x1a2e5de82008c57 0x1b162b2824f0401 0x1a2c362858d0851))))) (q (q (q (q (w 0x77410a84f304de 0x12c43e8485095a 0xc1c10044298c56 0x167c61586f68b1b) (w 0x21f425786f78556 0x17242b681eb035e 0x16343be87930f2a 0x6ac34586c50b16)) (q (w 0x121402584ad0c56 0x132446f8c0e8d17 0xfc42cc8005099e 0x21f434584010abe) (w 0x198a362c4850096 0x1c2e05e86a98d52 0xcac1c18bfb0d89 0x159451d8599099e))) (q (q (w 0x10a4577862b0e16 0x1a2c13785b103f6 0x21f424284ad03ba 0x95c60746c58096) (w 0x1aa625686a9000a 0xdac3c785cf13fd 0x1e4c1e6842915de 0x1e542c183ed11aa)) (q (w 0xfbc3c385650d8a 0x7ec31586a90ad6 0x12b40ee868b04de 0x1c2e025887d090a) (w 0x198c0e386f70ef9 0x150c3c7870b0b9e 0x1b143ca85830f26 0x1aa42b2856b0ada)))) (q (q (q (w 0x1a2c137821103f6 0x12bc0f5862b0852 0x121425681dd035e 0x18ea214c04b10fa) (w 0x1ce415782870dea 0x6bc60780290232 0x9d43be85cf095a 0x159411b824d04e2)) (q (w 0x137c13783670b16 0x147429287930f1e 0x12b40ee84af0826 0x13e4281804b10fa) (w 0x2552138c4850852 0x26241c4809f0186 0x6bc43e84af0d52 0x140c280804b095a))) (q (q (w 0x9d6242842909f2 0x7e415282ad1851 0x88c11382870086 0x14dc36c862d0c7e) (w 0x9d416882550efa 0xd9c2cc8565046e 0x1de43c984df064e 0x6bc25784e10f12)) (q (w 0x12c43e84ad03ba 0x1e543c785cb0a06 0x87410c82050356 0x13e413880690a62) (w 0x44a138c4850852 0x12c43e8271099e 0x44e242842900d2 0x21f408989eb0689)))))) (q (q (q (q (q (w 0x121421484f90096 0x44e267832a8097 0xeea138c29d0845 0x225432f4275870a) (w 0xf4c489429d88fa 0x157c05e825e854b 0xd8c51e42ad84ee 0x3d43c242af883a)) (q (w 0x10a602587908827 0xeea2c5c3251881 0x1512315c3250722 0xd8c2d6468b89aa) (w 0x1dfa362c41d0d53 0x1f2236cc3070616 0x101c01846f580fe 0x1bde2e68b488063))) (q (q (w 0x26d2385c47314c1 0x3437c470f8b96 0x1ece2e489808df3 0x42a44ac5cb134d) (w 0x11c4508410b88ee 0x244e2398ad891bf 0x22a24aac47914e5 0x11dc59848a988e6)) (q (w 0x26262e48be69303 0x30c24d3c47716f9 0x173c47d49b58326 0x27fe2378a9c91f7) (w 0x1c421eec31d07b9 0x172c5fa471188e2 0x22462e488909423 0x1efa509c4711425)))) (q (q (q (w 0x172455947bf864a 0x291623c8a4494a3 0x223a4adc5cd12b5 0x123c25e488f8922) (w 0x295e0c68c22897b 0xc8a25bc48f096d 0x11dc56243238ba6 0x29ce23a8aa094c3)) (q (w 0x283a542c5d11519 0xc0464a8d8ba2 0x173c580408b8116 0x29d62e98a74811b) (w 0x2c7a54ec47115b5 0x11bc48a4aa1864a 0x2a9e2e68ad0922b 0xa9210fc5cd043d))) (q (q (w 0x174c54542a588de 0x227e2e5889e88df 0x15e02b844b0721 0x2a2e51d85990ac9) (w 0x1dfc23c86050efd 0x1f8419d87df0236 0x61c3a0811b14c2 0x256a302c17f0efe)) (q (w 0x2ace3f88a618602 0x173455ec4530fe1 0x5fc0c2814b0c0a 0x181623e849c8297) (w 0x1202562c331093d 0x2c0c26f4acd8d5a 0x12c442d4ad1894e 0x30dc27b4ad9908e))))) (q (q (q (q (w 0x8441004adb89f2 0x2bd64858aef00b2 0x2eea57ecafd0989 0x295429b4087810e) (w 0x13e4034853094ab 0x210c25888569603 0x20fc258884c9627 0x2c0068688963f)) (q (w 0xff42564b31800e 0x207c2b7882287fb 0xee1b3803a9693 0x1ce21d0c3a100c5) (w 0xf4c2a944138826 0xd861b08b6096fb 0x27fa217c42f16f1 0x340cd49ff8246))) (q (q (w 0x6525bcc0070016 0x10042cb4ba3801a 0x21542b78850977f 0x2fd62b787d897cf) (w 0x136a611c40316ad 0x12c42cf4b87970e 0x30de1f48a329863 0x1a9261fc3011129)) (q (w 0x175c38746a58716 0x13c33145d7912a 0x31062578b20809f 0x14b41ef8bb90b29) (w 0x2ee62c785aa8b2b 0x13a623c33f0771 0x3d439c404f8046 0x312e1b5844c9893)))) (q (q (q (w 0x31362e48a290f65 0x1bf421f86210b71 0x188644088890d3e 0x1e32627c3310f05) (w 0x31463c8804b8096 0x2de2629c2410511 0x72262ac2bf0582 0x303c1a783fd131a)) (q (w 0x15402c89b2869f 0xff6185873e80ab 0xcf462bc1730779 0x11dc0b9873898b3) (w 0xc045404c5b8e8e 0x162c3a88a818a0a 0x17141c2874f18b6 0x113c19584550e6e))) (q (q (w 0x316e229875708a2 0x13f43a885050e9d 0x240c2dd85030a7e 0x25bc18a81eb0ca6) (w 0xeec1b180650602 0x1cdc2e28c5b076e 0x1144227832b08aa 0xeda62dc4530eae)) (q (w 0xcec20e8c5d888e 0x113c1958c5b18bf 0x15b46124c5b88a2 0x318e040818898c3) (w 0x5c41dd839b1361 0x11cc39c89e502e6 0x23d24f2cc5b0e92 0xc0456948f58b8a))))))) (q (q (q (q (q (q (w 0x14043a74ad38b8a 0x111c0f581f50912 0x1cc4b8834107d2 0x5c438a84230842) (w 0x1ce4184874102fe 0x1144227832b08f2 0x1d5c3a284750e8e 0x25c64f289d708a6)) (q (w 0xc424f2c8d10f65 0x1c444e48eb91d6 0x8943118310913b 0x3400381968c47) (w 0x2c00387a098b7 0x6e43e44c65801a 0x21b41134c679012 0x31a6090876890db))) (q (q (w 0x22aa635c1651152 0x2caa312c1f50c4a 0x160c2d44c6d8992 0x31a60988c6898df) (w 0x23a4638c1f50445 0x6e412082870c76 0x394068874698e7 0x271e0dc89c698eb)) (q (w 0x31de09381310eb1 0x31e623884730f05 0x1f8263dc1230ec1 0x31f63a0877f01a6) (w 0x31d439f80d30f95 0x6e4068874c98ff 0x89445188a89903 0x3400386649907)))) (q (q (q (w 0x17ac5f84c858016 0x320e0378c828bd7 0x2112615cc2b0b8d 0x2172643c7d90372) (w 0xe1c1574c8986c6 0x159c25180b50332 0x100c4f58c3710ba 0x27a44d98c890656)) (q (w 0x197a645c3e913ea 0x3941454c8d8b96 0x88c0218c0a991f 0x300c2104c91844e) (w 0x226e44d88fa9927 0x276264acc2f0621 0x167c458849d0ada 0x276637985e70d66))) (q (q (w 0x103a64bc24f15e5 0xaa4189440f83f6 0x326e11f828c9933 0x124c0e7826b033d) (w 0x309e1e98c2684d7 0x28b624185cd1459 0x214a5efc5cd17bd 0x2a9264ec5d30ba2)) (q (w 0xaac53f4c9f8a0a 0x95612a85669943 0x1102651c0b50841 0x1bc0b2464b8c96) (w 0x17342dd4ca58262 0x32a632d86f6994f 0x1e12641c1f51905 0x1b2c28b4cab80de))))) (q (q (q (q (w 0x1b2e17d8a7a8a2f 0x7e243cc8790621 0x29ee11182270086 0x10462b7857d0821) (w 0x88c1128013037d 0x32b655387e0837f 0x6fe2ee8611037d 0x184618283030f49)) (q (w 0x32be40f8b4917f1 0x2542658c0650779 0x1945bf40838106 0x32d64ca84e89967) (w 0x2f4a65bc3ef0899 0xe1451a4cb9870e 0x32f61c383ba9977 0x16a265fc12d0ba9))) (q (q (w 0xb142d545a98992 0x330e09087669983 0x33162828cb51919 0x13f2663c65b0905) (w 0x332e28f8cc986fe 0x3336477838511a9 0x16dc667c56d144d 0x272e4e585b699a3)) (q (w 0x334e2d88b4912b5 0x33562b58a3b07e1 0x23fa66bc0e10ba9 0x259a66cc2a10c26) (w 0x1a6446f4cdb8ada 0x27c266fc95519bb 0xfe42c04ce18b06 0x16062b68b1c87f3)))) (q (q (q (w 0x151258ec45311a9 0x9043234ce389a6 0x494281897299cb 0xd6c26349739216) (w 0x16b2263c49d0942 0x27ac5f94ce7899e 0x33a62428b33181e 0x208c41088ff19a5)) (q (w 0x1aac2408b7a99a7 0x442ea85e10bba 0x88c14581f303da 0x8fc43f86370d5e) (w 0x23ac32882410472 0xbcc2e684830d7a 0x30646744ceb8372 0x111c6024c1999a6))) (q (q (w 0xd3c001800516ce 0x7cc2f1434f890a 0xb640db80a30d5a 0x30b4629899708fe) (w 0x1fd440f8caf0482 0xd3c4ed4caf8f46 0x32bc40c8bdf1832 0x194431b86450e12)) (q (w 0x1e8c1868ceb0906 0x23fc27087f5102e 0x1f2c41182f31042 0x6a4545434f8fc2) (w 0xb640d7823715a2 0x12bc5954c198446 0x2c0428181a70a6e 0x207460c81eb1216)))))) (q (q (q (q (q (w 0x25346578485069e 0x21fc31b86450e12 0x33ac32886571032 0x205c3fa84e10906) (w 0xbcc2e687cb0f46 0x23fc41087e11046 0x30666178482869f 0x206c0fa88230372)) (q (w 0x14340d68aa4995f 0x17542f085dd0d56 0xb6417a8241047e 0x6c4322894f151e) (w 0x120c60c8651036e 0x32bc669c1f505e6 0x1fd447f834f1036 0x208c3e587a3102e))) (q (q (w 0xeac19a434f8fc2 0x127425084bb0757 0x1774355866d0902 0x442ea85e10bc6) (w 0x8fc31b86af0516 0x7cc0f682410472 0x306435e88eb0ca2 0xbcc2e68bdf0906)) (q (w 0x5f43a342398372 0x1fd411c8bdf8552 0x138441187a3102e 0x11ec2b68bf88473) (w 0x2cbc5a985a7103e 0x1e925fcc7cb0992 0x129c102858709a2 0x1784242819f024a)))) (q (q (q (w 0x6c4120823f103e 0xb7402081af036e 0x188c60c82d905ea 0x1f2c3d188170fea) (w 0x194432282f30b9a 0x12144b942f58906 0x11fc2bb855489a3 0x178c2f086ad033e)) (q (w 0x314c0db81b10146 0x207c4cb8241185a 0x7ac0f981ed09a2 0x1914384890305ea) (w 0x120c32886530c6e 0x1f2c3d188170fea 0x206427082f30b9a 0x208c3e5823917be))) (q (q (w 0xbd65ef8c188473 0xbd40dc8bdf19a5 0xd3c11c881b03ea 0x1e8c40b87f5061a) (w 0x8e63f088230f96 0xa3217ac6f312cd 0x32fa1a7c22902be 0x36c66b44d18252)) (q (w 0x6dc0d888cc92cf 0x83a4b9c1ed03e6 0xa84144420f83ea 0x2b345bd4c19819a) (w 0x2b3611f88cd0bc6 0x206a61cc1b91871 0x1562638c48518e2 0x11fc1fcc55507f2))))) (q (q (q (q (w 0x17742f2860f0dd6 0x32be242805e8c1f 0x12142b28cdb094d 0x26a64d4849c997f) (w 0x2072669c011044d 0x263c28184af0a6e 0x335e242890b094e 0x67c23f85730aa9)) (q (w 0x4446645738d56 0x1e403a85e099b7 0x33ae0f6822299d3 0x1312676c0bd04b5) (w 0x82c29c853706ba 0x33be28e8542898b 0x1abc5668cd30515 0x7cc0f6887f0c6e))) (q (q (w 0x1fd41888c950ca2 0x6e42e887a3102e 0x334e0fa8c94959b 0x9040dc85d1159a) (w 0x2b360dc85d10d7a 0x33c617884670ecd 0x12fc66d4acd959a 0x263c2cf828b103a)) (q (w 0x7b42b686370de6 0x194432a81eb03e6 0xc444758c950aca 0x1e8c40b87f5090a) (w 0x90440f82370ba2 0x151426588e4897f 0x12fc669881a99b7 0x23fc56688190ba2)))) (q (q (q (w 0x1f843e582391042 0x174443c8cbe897f 0x10e41d4837690f3 0x6b455284ed0a1e) (w 0x17842f186ab0cea 0x2a3c44482dd119a 0x188c3288645129e 0x6b611f82410622)) (q (w 0x6c44b988791036 0x207c25f81af036e 0x205c3fa82370482 0x2b3440c85d10f46) (w 0x1f2c11c882111fe 0x335c40f43a98fc2 0x7cc0f685e10ae6 0xb6c16c80a303d6))) (q (q (w 0x1914384894d0512 0xc4432886570c6e 0x1e8c40b87f51036 0x6dc0d78acd1032) (w 0xb6e2e886bd0362 0xea416d81f51181 0x8e441088ff0ba2 0x1e1216dc7e10f96)) (q (w 0x33c416d43a998fe 0x206a16dc2390fc2 0x20640d68439995e 0x32540dc81b70362) (w 0x1f2c3d188170fea 0x12ec33683aa835b 0x23342f1849d0942 0xa2c63880d51032)))))))) (q (q (q (q (q (q (q (w 0x7cc0f6897311d6 0x8fc484847b035a 0x1e8c40b87f5046e 0x1abc31b887f0f96) (w 0x35618886511112 0x6e40fa84391031 0x35435e82d9035b 0xc4432886450f96)) (q (w 0x31c44d4881881ab 0x206211fc47b0b06 0x242411f81b9144e 0x8fe40e8583046e) (w 0x8fc16c81ad050d 0x21fc31b86450d5e 0x3542e9830f0ca2 0x33c466c817d0e8e))) (q (q (w 0xc3411c87cb0fc2 0x10dc1ed40d585b6 0x11fc2aa85590af2 0x178c30786ab0d0e) (w 0x7d40f981ed0bc2 0x314c4cb82d90146 0x18dc32287091112 0x19440dc81b70362)) (q (w 0x6b612083110d7a 0x7d440c8bf91035 0x1c2461682d90372 0xc3c32886370c8a) (w 0x1fd40d685d3103a 0x166c2d887a3102e 0x2f7c67887cb0482 0x1f8418680d5103e)))) (q (q (q (w 0x35616d82390f96 0x1e120d6c3710c95 0x86427e41ed8616 0x292c2b342398422) (w 0x8fe195858507ce 0x150c2a2852b1669 0xeae0fa82d885b7 0xf6e116822b0f49)) (q (w 0x9e613d82790b85 0x121421bc24d15e5 0x168c1fd857e8873 0x1a0c28d447f8b3e) (w 0x12fe1cb851a8977 0x7b2287c4cd0a89 0x3543f087670242 0x146e1b583b883db))) (q (q (w 0x16b2295c5910a59 0x2674234452d8542 0x285c4cc84ec8ae7 0x1b04263457988fa) (w 0x32b4411457f8bca 0x1bdc2f488fa8c47 0x1a0e18588d48bd3 0x1bda343c1870e8d)) (q (w 0x1a8235ec2f313ca 0x11540f648799952 0x7ac32684fc83db 0x194c322890305ba) (w 0x23540f686f70ca2 0x1734311830b199a 0x3543f0882305e6 0xb740b088aa83db))))) (q (q (q (q (w 0xbcc328887f0c8a 0x1e14411881b03ea 0x188c18588230dee 0x58606a87e103da) (w 0x17440f6ccf10629 0x20842e881610f56 0xdac38546238fc2 0x19403f88030776)) (q (w 0x1f8418587851152 0x205446b886701aa 0xc3a326c16108a6 0x207448e82a119e2) (w 0x5843f081ed0ba6 0x7b6311864d0ca2 0x7b60f6868301a9 0x7b2311ccb309d5))) (q (q (w 0x23ba0b0c16108a6 0x25d445541ed8616 0x15bc3bb464d83ea 0x1cc11247738ee6) (w 0x2306155875e8f57 0x4da3d7c7af0495 0x244a09bc5db0bee 0xc7420c45f79106)) (q (w 0x2a43d748cd8632 0xcb41dc47af8322 0x253e03788c891d7 0x1d924b9c55b0b55) (w 0xcc44c149758602 0x27962b68a969353 0x157e2af85610249 0x1502525c4d90b59)))) (q (q (q (w 0x269a547c21b042e 0xf4c4894a9780ca 0x2cd603c812e959b 0x2f7e26a822d0a89) (w 0x1cfa37ac6f50ef9 0x4da5edc97717b6 0x36439c4bf98f4e 0x59a629c40718fe)) (q (w 0x32560698c7180fe 0x330262dc00b18b5 0x160c3894ca98b22 0x148e2918cc8995b) (w 0x2d1c657cb6509ed 0x23f60dc88fc968f 0x32ce115822d0df1 0x1c7265fc07312dd))) (q (q (w 0x2a8a664c7330556 0xc0442a4cd38556 0x48c4154cd78ee2 0x255c2d64cd98ee2) (w 0x33ce66e8bf099e3 0x1fea67ac2f90625 0x33de18e87f7153a 0x334e3be8cd30f25)) (q (w 0x21b60dc886d093d 0x19264cb8649184d 0x288267cc8691409 0x191a67dc0d7021a) (w 0x49c3b24cfd846e 0xb5c1124cff900a 0x340e26485ac9a03 0x341640a80e50f99)))))) (q (q (q (q (q (w 0xcda683c90517e1 0x140a4433786b2 0x9dc37c41498006 0x1dd4180885a9a13) (w 0x25f64be884c9a17 0x143a650c5d11941 0x174c383450f845a 0xf2e33f83ca9a1b)) (q (w 0x10f233fc0cd1191 0x11ec25046978d2e 0x3a607486629193 0x2a662208a99087d) (w 0x343e16285870b55 0x2032562c1b91589 0x1dd2688c80b0a0a 0xaac40848c19182))) (q (q (w 0x343384d138f92 0x309a68ac00b000e 0x4d42f04c278ada 0x1941dc4d178266) (w 0x29760fa8a5c9a33 0x78c68dc21118b5 0x347e0dc86049a3b 0x29161b881231489)) (q (w 0x348637c800d19a9 0x1fa43c68ca50e59 0x1e0c65287229a47 0x2124618884c9a4b) (w 0x30c43f74d27907e 0x3352618c7e70fd6 0x7d44244d298df2 0x22a43ca4d2b8fd6)))) (q (q (q (w 0x1fc3bf4d2d8fe2 0x330c3f04d2f8fbe 0x348e69188289987 0x360068b791a51) (w 0x2bba694c2bf178d 0x27da698cbdd042a 0x2fc2086c745021a 0x1ddc4098d3380fe)) (q (w 0x34de68888129a6b 0x34e64098d110b75 0x34ee0b2869913cd 0x242269ec38516cd) (w 0x147456d4d3f8df2 0x22d620188b49a83 0x20c22ccc4030b31 0x4c44184d2d9a5a))) (q (q (w 0x18404f4d438fe2 0x1c9c098871e80c3 0x35160b3816300de 0x351e3ef8d251009) (w 0x35263f881f5109d 0x29b45728cb911c5 0x225e5688347112e 0x2e8a65cc1ff0a01)) (q (w 0x97a003c00b000e 0x48c3f1425f84ee 0x1b545904ba38ec2 0xb601681ca8dab) (w 0x352e50a88730ed1 0x14026a6c5051455 0x22e41124d4f832e 0x354644a882a9173))))) (q (q (q (q (w 0x354e39980731021 0xea02bc39b00ad 0x8741d0403b83d2 0x13e0ba804e8743) (w 0x314a0bac18d04d5 0x11d4063426b84fe 0xeb623883ac818f 0xc5a629c5d31641)) (q (w 0x123c57e4d558ba6 0xd860d5836095fb 0x552208c1930821 0x11d464a415588ee) (w 0x2fe63fb8bf8992b 0x226a25dc4910975 0x674262489b8ba6 0x35e23c80d6833b))) (q (q (w 0x13a262c5d3162d 0x11c44f3404f8166 0x1046249841093cf 0x3292516c2f31459) (w 0x17444c54b1788e6 0xb6e11582da994b 0x227254cc4711531 0x85462d489d88e2)) (q (w 0x356619683689aaf 0x2852627cc4f0f15 0x1bc3264d5b81a6 0x357e09387769abb) (w 0x1ddc6b0c06f17e1 0x358e3ca87351062 0x1fd244fc3c3113d 0x49c50848cd919a)))) (q (q (q (w 0x1db409388269acb 0x60008baa9acf 0x1d443c78d5b0ee1 0x19825d5c81d0fd6) (w 0x32f40074d5b878e 0x23ec59085051a22 0xf146ad4d698962 0x16e1b5805a9ab7)) (q (w 0x306c60881dd112d 0xbdc3db489796c6 0x1d646b287868f6f 0xcaa5b1c77f0f1a) (w 0x358438f4aff95fe 0x22aa6b0c7e30ec2 0x1e326b2c60311d2 0x4343c148ad915a))) (q (q (w 0x31dc6348786821b 0x35b60cb8b009ad7 0x72a6b7c0f9120d 0x22d42cc829f0352) (w 0x22d620185668b33 0x3a26b8c0811711 0x30bc18a40e981da 0x1f7c442880481db)) (q (w 0x35ce4d08486985f 0x104e0668a210825 0x126a6bac3e30acd 0x95c5ad44e589ca) (w 0x220434f8b8496b7 0x64c2ac4b85819a 0x1645b84d778322 0x35e615b831696e3))))))) (q (q (q (q (q (q (w 0xd826bdc77b0655 0x35f66a0898f0426 0x6940cc898f1515 0x26fa6bfc19b032e) (w 0x29e41db8325073a 0x360e4a481ca9b03 0x353a6c2c3650231 0xe1c1db4d4f870a)) (q (w 0x240c4e58bfc9b0f 0x141418a86530cae 0x1e3c4e5c5c50602 0x206a6c4c7590f1a) (w 0x11dc3b3881d1396 0x11dc40d4d899b12 0x28443b34d8b8f1a 0x11dc66187e1103a))) (q (q (w 0x327c28286c28fc3 0xd0c4dd46c38b8a 0x3f4210842307c2 0x1e1c23c88048687) (w 0x284618589bb98f2 0x31e642d80350ead 0x113c64fcbbb0655 0x23bc4a888ef0f7e)) (q (w 0x11543ac4cc38616 0x22b443f86511826 0xc2c2e28cc300ca 0x32ec0b084770db2) (w 0x256a456c30b11de 0xc1c4564cc38542 0x363607e8bd4915b 0x28cc21183e11611)))) (q (q (q (w 0x1e2c23c88089467 0xd0e1a188ac9613 0x22b63c784791019 0x363e39c84790e89) (w 0x1bcc24d842f0b45 0xf1c32886550d5e 0x12c456a89a3078a 0x1a0a1e2c2b90b8a)) (q (w 0x11cc3c543c78686 0x11cc3ca442f904e 0x2f544dd4d919062 0xd0e1e380fd0686) (w 0xf1e41384711011 0x20321a1c30b0685 0x1c9a6c9c82b08e2 0x11c420b4d9588e2))) (q (q (w 0x24b447644178982 0x23b649683aa8983 0x532559cab30ec1 0x114c22a80650982) (w 0x1e3c33183870776 0xc1c0b084770db2 0x121c5ad83431b16 0x2682260c1ed0616)) (q (w 0x11dc0cd804f07de 0xd0c18381611a7a 0x1e3c2f4878a809f 0x58449d84770db2) (w 0x5344f780990b4e 0x140c04284530686 0x14422684fd0ab6 0x13c4db830716ea))))) (q (q (q (q (w 0x13e260838504ea 0x52c2d6892d1985 0x16644f780890132 0xc2c52f81410ada) (w 0x11342b3845308aa 0x66c12b83ef089e 0xd0c13a83071a7a 0x50602784c1070a)) (q (w 0x11dc1508a2d0db1 0x69c0e58161053e 0x114c2818531029a 0x14422684fd0ac2) (w 0x2144db830716ea 0xe143df804f0282 0x13e260834304ea 0x14637b88d117c5))) (q (q (w 0x15aa027c04f03d9 0x10841f481418536 0x11e43d0414b87d2 0x16b453244c18cc6) (w 0xfa464589ed08a6 0x1e5423c88128a63 0x2acc496895a8bd3 0x159c3628bd08f43)) (q (w 0xcac14d829709fa 0xe2c02a8453089e 0x11445c584210336 0x13c1f4814b090e) (w 0x11cc3d4404f8686 0x318c1dc40558cc6 0x20ac239878e8297 0x1c9c6348d5c8f53)))) (q (q (q (w 0x234623988290fc6 0xef22c4c5891ae9 0x11cc39c4a5f80a6 0x106c1db4ab38e92) (w 0x2f8e20d8a5f17a3 0xd0c07c80551376 0x504027868301f6 0x35c45f481888283)) (q (w 0xe245e8841d0676 0x1544dd8141090e 0x3ec07a834301f2 0x19320a0c04f0d06) (w 0x1e1c3c6877f18ee 0x11cc3f1464d91a2 0x19345b1892d11a3 0xeec18380650102))) (q (q (w 0xf8c195838117d2 0xd0c3d48b8b00aa 0x5044d688e51b22 0x2dd4210804f0d06) (w 0x1a0c0a08b8b00aa 0x1082326c343009e 0x291c2104b6387c6 0x121c1c48b7109fa)) (q (w 0xd0c5c580550c9a 0x13c3418141135a 0x13e0278a110616 0x50646584770cc5) (w 0x193640c84770f15 0x1e3a341c5051135 0x1a0a465c81d08ee 0x2c740a64a478572)))))) (q (q (q (q (q (w 0x1b0e49d84b10d86 0x2f460a684551b11 0x1b644a086c3163a 0x13c183816108ee) (w 0x362c465864d11aa 0x1b0c58e8b6c8d87 0x23bc46a804f0912 0xfce1f9844c8d87)) (q (w 0xf964d683e50841 0x3e44a0c9ad11c9 0x114c02a86c31376 0x2b746124c638686) (w 0x1bf435787091492 0xc1c6194c8b88fa 0x17142b78c8b0b6e 0x3c33888e10a0a))) (q (q (w 0x272c3394c338686 0x2384619868908aa 0x19ac3328671001e 0x318c361804f0686) (w 0x10ba335c6c31ade 0x11cc3c64673948e 0x61c4b846899052 0xeec04486731397)) (q (w 0x1a241cd8d910f52 0x15407c83e518c6 0x1b0c33589bb0686 0x19cc5ab89368ce7) (w 0x3e44d683e50652 0x318c33589bb00aa 0x19ae361804f0686 0xd0c6b78d4f0981)))) (q (q (q (w 0x19ac361804f0912 0xf941bf85348ce7 0x19cc4dd805501f2 0x13c24483430cd6) (w 0xcec0a543e58d86 0x1b0c07a83e50656 0x14d6645808c8297 0x11441f283870295)) (q (w 0xcaa0a5c455089e 0x113c0a5866b935a 0x203a0a5c6c308a2 0x11e4405467388f2) (w 0x19cc3c84a478f1a 0xf861f08a3c8ce7 0x16aa29ac56f0a69 0x2ff414b86e118c2))) (q (q (w 0x291c0278673115a 0x1b6c6124bfd9612 0x2ff236dc5c50b6a 0x12bc1578c35079a) (w 0x114419585051672 0x19cc29a8939089e 0x114c2f48a47009e 0x52c3618b09115a)) (q (w 0x1e8615c87a08297 0x2ad252ac5c514a9 0x12240a5838b08a6 0x23920a5c3e5009e) (w 0x52c4dd8bfd96de 0x1e42619c04f0d86 0x3642630c82d08e6 0x1b0c49b8c330a6a))))) (q (q (q (q (w 0x13c63087a9085e 0x308a619c14b0d12 0x2dbc61989cf11ca 0x13c0a586c31376) (w 0xf940a589bb16ea 0x1d12027c04f0912 0x11d43a2414b806a 0x1b0e23a881087cb)) (q (w 0x52c4084c239042 0x127a0a5c4751012 0x194435784b115f6 0x13e185804e95f7) (w 0x11dc36c80510eb1 0x140c0a6830702c2 0x28fc575845308aa 0x17140a08387076e))) (q (q (w 0x14646a804f0686 0x30ce5ad83ef1ae5 0x162c3d089cb0111 0x12243c88d3d12d2) (w 0x2cc2cc49cb88aa 0x95c1f78c330ace 0x241a1893b1396 0x58423b814d00a2)) (q (w 0x2c74227832b060e 0x14646a804f0f7e 0x134c290899b19e1 0x2cf458a8ce3173a) (w 0x113c195805100ba 0x11dc58e88d50f7e 0x146027830702c2 0x11442278c5f0655)))) (q (q (q (w 0x1524e5c0510b33 0x3e402ac41d17c6 0x14447289ad0676 0x234436c4b1d8686) (w 0xe7c36748d1860e 0x1b3e6c0833b137e 0xffc2018ac70841 0xeec032896e958f)) (q (w 0x1b3c5638b9d0736 0xbcc2e2868903ea 0x272c58e8d9111a2 0x35fa5f1c04f00a2) (w 0x2dbc07c8c338712 0x2aca62fc9ad137a 0x108418980f50572 0xcac38283ff0cb6))) (q (q (w 0x26fc281851f0b76 0xbcc2e2893718be 0xd0c58e8d9111a2 0x2f8c02780511396) (w 0x2ace0c2863891a3 0x21d262fc33b0c52 0xeec631c543013a 0x322e1cd839f1996)) (q (w 0x23445638c5f0656 0xd0c4e58b1d17c6 0x182028c051009e 0x186040800b0456) (w 0x29c2028c30b00a1 0x20443a287650ade 0x58423a880f1026 0x2346477817d02f2)))))))))) (q (q (q (q (q (w 0x23440b0842d0d85 0x23bc0be816107ca 0x7b602881ec87cb 0x1b142b687a11271) (w 0xa6c14b8d8f0ace 0xc1c1f4842101ea 0x1442f489bb03da 0x3614057829e8d87)) (q (w 0x1514297852112ae 0x61c2118c3515d6 0x360c3d0897101ea 0x19cc59e89390ade) (w 0x1144195804f0d86 0x11541a181ed089e 0x1444dd84530bd2 0x11c4409404f860e))) (q (q (w 0xc2c02740519062 0x1f8431286d8809f 0x1944658505060e 0xedc1de8d8b06d6) (w 0x534195833d13de 0x114c228844f08aa 0x2be02788ef11aa 0x2c6419e8ccd076d)) (q (w 0x114c228844f0656 0x13c47788d5015e 0x7b60428b88815f 0x268c32989031a71) (w 0x1d143b282b90602 0x204c2e2817d02f2 0xc2c057462588ea 0x2fec0cd8c1a815f)))) (q (q (q (w 0x14c361c3471762 0x238c1a387e1877a 0xd0e057804f0686 0x23463ef84790efd) (w 0x363c2b783070f41 0x108c42e80f50ce6 0x11542f4832b0682 0x24e42298451089e)) (q (w 0xc2c1a180af009e 0x133c42e8b389397 0x1144227832b0682 0x2bc02789cb08a6) (w 0x2be6ca8722809f 0x13e1a1804f1421 0xd0e3b284710ed1 0x13c3be84790f91))) (q (q (w 0x272e25784a888f3 0x13f24acc9590b6d 0xaac23c4a1183d6 0x2b1e066828894e3) (w 0x23d615581b911e9 0x13c3be84770f95 0x15bc23b8790963b 0x1f325c4c14d1692)) (q (w 0x11ce027877d08e6 0x238c1c488990d85 0x2f8e32d8d549763 0x1ad262fc2ab08e5) (w 0x2c7235ac2a10372 0x232c44d8cc38556 0xea613583a89137 0x238c53b83810d85))))) (q (q (q (w 0x141436d8b088703 0x22b41e6856d099e 0x2cf436285ab0b5a 0x17a43398a711272) (w 0x272c2cf46c38542 0x1c0c31f86f30516 0x108c04680cd0e0a 0x171458c8341115a)) (q (w 0x17a42b78a4708f2 0x114c157852e811b 0x21dc372470388a2 0x22b438183cd184a) (w 0x17a42b785c50a6a 0x2345238b0908a6 0x1144227832b08a6 0x18c118809e811b))) (q (q (w 0x13c0c482c90356 0xc011845508a2 0x15b42d5811501fe 0x2c241e683eb0db6) (w 0x30d41b384d90a0a 0x270445684cf055e 0x13c0468939167a 0x1b0c24585e90ce6)) (w 0x1144227832b148e 0x6388a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600871),(5,98967590600843),(6,8966099522201434030248),(7,1053922586415644778),(18,127008760782983),(21,69521130735134064464044180),(22,126457193234599),(24,14630510679),(26,4464621029226829242393),(29,128103306305670),(30,10478160494420411228179),(37,1094501713648107550),(38,13651113095330943262770),(39,1499231),(40,1135026966690234463),(42,4422097670382173653300720228679775),(43,15705137307),(45,6272586617478584557643),(46,136905372827849),(47,9335174031210683580598),(48,72845418394568225165762696),(49,73148646149318090859724895),(52,129207784546474),(54,8634058074443668545626),(65,127007485730951),(67,113812943659143),(69,113260302041231),(72,86871082917903),(73,113643491624267574021652505),(76,1049465171377447046),(87,981897978128883728),(92,1099011913835307155),(97,113260302041103),(98,4722789851473268383758),(99,12322888959833724805134),(103,576512432168812558),(106,117660227911766),(107,70374046031894),(116,6752197464743073595422),(118,70372771053606),(121,118210788794503),(133,12617969311018801094687),(134,708163969013848120577982390350),(135,8855274911783164182555),(136,1085496717980573866),(137,1121524415823773900),(146,9187577560622870315190),(151,122407096840658888262115334),(155,1825580289944514897476308764278790),(160,7895918112562423578719),(164,981871590655615111),(165,74961887246206008931639383),(166,1135024764445753439),(170,3209985700644520189966),(176,14362820694),(186,1819518574713471015),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,911232676960712175905661231149),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,264947581521495561389027442714),(223,6125540270295956658545212006924322),(228,100066833784966),(229,126455112851590),(232,1135026967093543067),(234,16913399937),(235,15532626915213766344712),(246,129206509101195),(252,10994736881380184383498),(256,102266125508746),(257,128654404575370),(263,4722848419710847377458),(271,563001634427650090),(281,837768498281513018),(282,833265998702715032),(284,129206173704365),(287,9187573043827022823607),(291,11289668611578937106450),(292,11289920813158069854226),(293,11289920815357093109778),(298,1099011913835569335),(301,837769598330101906),(302,1089971177462849682),(303,1103514962096447634),(309,711652309847171095),(311,810742502202261534),(312,118210789040295),(314,129207314800782),(316,139104060121269),(318,1135043461982617789),(334,38689869460746878073749542),(338,4243161012353010024470),(342,134704335896755),(343,1049465171444646094),(349,13614120508748389236750),(357,136351858475160),(358,463922992180027406),(365,1121528812594897041),(378,15533207919153485086776),(401,563012083009388573),(410,12027664488512367419398),(411,12027736552154121953286),(412,12027736550504451858438),(417,981897978934190108),(418,8892398125847945208020),(423,767614100285683726121861111835),(424,599232500292500700848365093064),(432,9335169527061702738093),(443,12175256455500821782538),(444,12175328513094859710474),(445,12175328519691929477130),(448,8634116677871190270086),(455,8634062630277010899082),(457,9187577560622870315189),(464,130302598029450),(468,7896026205551489114135),(469,1414189110893436978),(470,12322906976431257542726),(482,164715443024510485059145055278119161831430),(483,1035947774887903327),(485,14610325754071552163856),(490,2028466291749516073564784185065478),(493,8892294512816187121750),(494,282280555275775397087943393298),(495,9335169527061367193780),(496,8486488680436583743688),(498,76171477310770969337872479),(505,8929210537655118545042),(508,921139219441970303187357696050),(510,87421375397912),(516,1094503917571063974),(517,1094503917638443174),(518,119861130453138),(519,1139539913509134509),(520,37783396502000237560561704),(521,453133812519817181160886452248),(523,76171255841751290015031391),(527,968389381894381715),(530,316949224343168704206558650393),(531,9187577528733475963032),(532,1058472916629209118),(533,60147527923586310206996494),(535,1035947771666677855),(539,1139544311555612853),(540,9335147005214604058805),(564,16980181149),(565,1558361483170791515),(567,544997684231733304),(569,119857371406390),(572,113260301639734),(575,7627107077052457967525339045756980),(576,194621209395299),(577,175930249535544),(579,15705358563),(580,16242229475),(581,16242262243),(596,1044962122311188519),(603,2454431560583041301546289728946210),(605,307042983687456028022492430370),(606,2535600816102142132265419658395682),(607,13429788193594314154028),(608,7600770207383070752863),(609,13282160193960348811304),(610,63144820480378256494269469948987801634),(611,891425031574052344718489354278),(616,117570471193471488694116358),(622,76171477306278366437531848),(626,108202808927172076109348907),(639,1062978719843696715),(647,132506654679185),(650,9298248963432396005392),(651,14905473674646081077292),(652,2515288693821595256373964144181282),(653,113812742193227),(657,1139539912234213546),(661,76473745650166568704188588),(662,16712007737),(663,1135039612953886924),(664,8966135553749580972186),(666,64984375035303529942966375),(672,1121528814205984944),(683,1878064824006098994),(686,134705611301043),(687,9187573052623585460403),(697,1139543212715466909),(700,38689869460746878073782314),(703,487304290122605574901487157182466651111458),(704,1666466566462398514),(708,1139544310817661106),(709,9298244509316563935374),(710,100616858067082),(714,626472622208523650349258932396),(716,14698602703),(724,1121530463808970936),(739,28992077918),(746,14351864145614343323654),(747,563012083009585212),(748,14499438098204019736582),(749,14647012050793696149510),(750,14315123789751604543522),(751,2312442300355490579888528234397714),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,3449143),(756,1135020366399242335),(757,409848458892255246),(758,3547451),(759,2596457948433337590067419230625852),(760,3318025),(761,3481873),(762,1139547611231781052),(763,4722789871267900284957),(764,3416349),(765,3547421),(766,1292603470189002812),(770,13208386729564038815782),(771,3547423),(772,8486321992267675230262),(773,14794739135668052885538),(774,166033168457770),(775,4125806661722910743014263376384913609589063714),(776,9335016375533689962582),(777,139104933011640),(778,3186987),(779,3219755),(780,14647165200672710262850),(781,3285347),(784,601692661014597149105469227034),(785,13356375013869389955087),(786,623994323983012591738244816983),(787,1364621477110136854),(788,138553096478876),(789,8634058125027780444298),(790,3547439),(791,282280554095039643588122443794),(794,3318087),(795,3383607),(796,932353985121222790),(798,1292563883072208918),(799,3547447),(800,2434136757675242939008448914014232),(802,3383611),(803,4722789854223926706202),(804,287236849089221411937397956634),(805,28413114401664562478006298),(806,1035945572643422303),(807,80273610948709),(812,19261292600),(813,3547457),(814,3318091),(815,28455207006),(816,14942313105852063088706),(817,711649014735487006),(818,1035908187906162790),(819,8633787863964255625246),(821,968390482010407062),(824,1080944184179867760),(825,1089984370125455455),(827,7933045807683017572498),(828,3481935),(829,3514703),(831,5571493222693661302798),(833,4612231016111888195640),(834,139104932929767),(835,117657475661848),(836,1053962170176192607),(837,136905372336297),(839,3449175),(840,3514711),(843,1445707163540013130),(844,2842911),(847,3514715),(849,1288077325875011610),(850,1058466323049701515),(851,409868251980619798),(852,136902688170168),(855,3383655),(857,3449191),(858,6825759231914921091094),(862,68727597850683),(866,1121514518809747640),(867,32342381659918175750930474),(868,9039999100585275711690),(869,15089999657227509891106),(871,623996742093032377857267654863),(873,113809588076679),(874,4722875446808451604497),(875,63145348290971402350547985950191345693),(876,12281397278),(878,3416435),(879,3449203),(886,837771247530205330),(888,38690238458685894813351992),(889,3449209),(890,927841589400092687),(891,21475860539),(892,98968060395688),(893,1441222253462618141),(895,4722929494952654913596),(896,11806492734450829598745),(899,8590704700),(900,3383667),(901,1558295503815794719),(902,28186771550),(903,1657393389933256784),(904,38689869442725882091987023),(905,9003105606939157643476),(926,684627416971264024),(942,16174915760),(953,9298248970029465772060),(957,9335169526511208865992),(972,819754099772031030),(974,837749804301860922),(976,76169189527147327427346457),(978,963869287847886934),(980,1080983767940464735),(981,166031557738513),(983,282270278373146871828672757766),(985,1711436585998639164),(987,11585118260681968443421),(989,1414162721943052317),(991,1035948325181448397),(993,1135006073687965820),(1008,8523364149786775699590),(1070,133605361377478),(1071,196819561537603),(1072,196819561537571),(1073,1612398074985767010),(1074,166029074620433),(1075,3383583),(1076,2629919),(1077,1445707159513022486),(1078,468430990793433102),(1079,11437373169657520209951),(1080,19261292604),(1081,1288079525166702614),(1082,770202407363797126),(1084,23287799867),(1085,576527280542384184),(1086,1094503917638443206),(1087,3383599),(1088,28723642462),(1089,23287824478),(1090,4722789871266356781078),(1091,576512431430483982),(1092,27717009502),(1093,25301090398),(1094,13872528070710125060121),(1095,2535581007851665260734022372622370),(1096,4612231017210527285304),(1097,3481959),(1098,1711436585461702716),(1099,74962330121229603585056975),(1100,14430101639),(1101,72543445094976566997082207),(1102,4722776353870404902929),(1103,37783101309046414865735694),(1104,4722789852024635015190),(1105,2482463),(1106,1080949679992578107),(1107,13892698183),(1108,1288079525166702606),(1109,166033436925966),(1110,1080977170870698079),(1111,1094477525801844870),(1112,1396182408629731366),(1113,1441222257891827768),(1114,133604958683314),(1115,13577380165530571079721),(1116,423361456797597710),(1117,837771247731761298),(1118,139104596893867),(1119,576493741612023834),(1120,1116992773615460380),(1121,139104396075240),(1122,1139547611231568050),(1123,1139543212648317130),(1124,1612413468081176614),(1125,1080981568917209183),(1126,1540348726613663766),(1127,138549069357086),(1128,927843788423684154),(1129,25569525820),(1130,119861130018911),(1131,3383643),(1132,3416379),(1133,2580767),(1134,3121499),(1135,12765628834200219279389),(1136,1134987379708313724),(1137,127008023109834),(1138,2072776),(1139,139103724757191),(1140,3481903),(1141,113813010628679),(1142,11585690271164783878194),(1143,117661569892447),(1144,544999332492312632),(1145,576491542320398358),(1146,544992186136453142),(1147,2810143),(1148,1950089428668399638),(1149,1657391190910009447),(1150,576517383460937742),(1151,1117010367546572857),(1152,16980336840),(1153,3416445),(1154,3514655),(1155,120410952876179),(1156,1139547611231699122),(1157,1094504467595583658),(1158,70372771020814),(1159,3383631),(1160,3416411),(1161,1558295504352436253),(1162,4243161012903638253594),(1163,1134993976173994014),(1164,136350046101534),(1165,139104932995305),(1166,139104932995256),(1167,9298280537558256320614),(1168,118211393167502),(1169,136353804197974),(1170,139104933011688),(1171,2744607),(1172,9187528005075795230806),(1173,8486484121853924925523),(1174,138548934582331),(1175,70377133555741),(1176,1035930179346415677),(1177,1089973374874959933),(1178,1135035759427665981),(1179,1117012564959494239),(1180,1117005967889727583),(1181,1117010365936238687),(1182,4722789852023024173070),(1183,8633787858466026315806),(1184,139102651015318),(1185,264949393987766173110248816646),(1186,423359257774309390),(1187,118211795402899),(1188,16174620839),(1189,8486340030308973068315),(1190,3481969),(1191,4722789854222047428625),(1192,127007485706375),(1193,11585118287070851473434),(1194,1288072926217846801),(1195,101716705247376),(1196,4722929496601989185592),(1197,68727261855800),(1198,1035947773277192231),(1199,3121515),(1200,37782916841616125547069500),(1201,2028404384168011861222355525255174),(1202,2028466290842674116885172300431366),(1203,117570471175457090184601610),(1204,9298275992726473170974),(1205,1360145915297710094),(1206,1117021357562339383),(1207,70372771053582),(1208,10201325592),(1209,1121529913113469112),(1210,927827293534535741),(1211,136349642858551),(1212,4722636731286638903322),(1213,4612113892831339560986),(1214,1117021362931564587),(1215,1396172513092231190),(1216,12618090908207934595091),(1217,1612345298024710199),(1218,31133455732197912253710374),(1219,129207784136843),(1220,175930250043445),(1221,175930451370039),(1222,1085494518957547689),(1223,1139543212648317098),(1224,13651108582383788974135),(1225,3505151620222382448662),(1226,3481963),(1227,11585073225236054728730),(1228,3416427),(1229,8892141388778314014750),(1230,132506990731465),(1231,1378133375638200343),(1232,1058466323049865370),(1233,21475614776),(1234,1139547610761617589),(1235,1288077325875011598),(1236,13208332681419566997559),(1237,127007486189710),(1238,118211393167510),(1239,14161633480),(1240,118211393192086),(1241,1094495120404332698),(1242,29922832695026112912244742),(1243,13892804747),(1244,968390482010407111),(1245,119860593147999),(1246,118211393175753),(1247,1117025214578606280),(1248,1135044011537268948),(1249,1794248),(1250,13893189791),(1251,3837386676579871416342),(1252,9335174030106943537182),(1254,833265998635532440),(1255,1121530463741853896),(1256,28521611278),(1257,1117012568180719711),(1258,981897980679020598),(1259,981897978665754648),(1260,8539496120686536751460354921783334),(1261,119861130412127),(1262,963883579619401744),(1263,1080981572138434655),(1264,2810159),(1265,136905372410025),(1266,1878135743378858044),(1267,1558304301049831450),(1268,133605361377430),(1269,16309305557),(1270,133605831172309),(1271,129207314800838),(1272,16712106153),(1273,819734300642762767),(1274,120410617782426),(1275,1288077324264357913),(1276,1094498968359362743),(1277,10551947485560401289245),(1278,576512435457507354),(1279,36574249204354882658869273),(1280,8389378077),(1281,1099011915513651410),(1282,175930249510941),(1283,138554640253160),(1284,13356005721448725102666),(1285,109413823348873),(1286,136905372786864),(1287,175930451370009),(1288,129758144315435),(1289,3948044634570608992298),(1290,10551960980964509982742),(1291,27918336094),(1292,35063091961365645899743306),(1293,1139539913509298381),(1294,1099011914909311159),(1295,133604756594739),(1296,576512431430516758),(1297,118211594346675),(1298,1085494518957400233),(1299,136905574195431),(1300,25569525854),(1301,576529479565672542),(1302,68726724976696),(1303,4722789853673566847002),(1304,238052656480285),(1305,986406529585561735),(1306,13893189767),(1307,136905573720217),(1308,1121530463943016629),(1309,133605831123122),(1310,1035946125889749192),(1311,1035945575932575944),(1312,136904768413865),(1313,15906537672),(1314,34156102417216046910119953),(1316,13208413754460270772294),(1317,136902688047273),(1318,136904701657257),(1319,9187577560622870356153),(1320,68727597850653),(1321,1121529913046130869),(1322,4612208498113818460255),(1323,255045873673483131460744527882),(1324,1040455772629557383),(1325,113812742398087),(1326,11585037213481465954335),(1327,113813078196363),(1328,68727261823005),(1329,896342341883292443312474710090),(1330,9298276039463033012434),(1331,7302553858654636807934968194465862),(1332,8707921672962785788108),(1333,4722789871267900514333),(1334,127008023134415),(1335,136905372827879),(1336,927828392777867321),(1337,264950604278852041168223092815),(1338,175929444196377),(1339,8634116677871190270156),(1340,1053962173465329862),(1341,11143175551487534530598),(1342,1711438235534458909),(1343,8590704696),(1344,576529479364337693),(1345,38689574254288305488388125),(1346,1085497260689260600),(1347,76171477315273469722001586),(1348,255044362663845624406146826265),(1349,9298276039463032750258),(1350,21475827737),(1351,1121528813870096557),(1352,127006881423399),(1353,10551947485558790660121),(1354,1135044011470176487),(1355,1288108114348269599),(1356,7017998479299016757760075512365062),(1357,238052857839672),(1358,576519582283087951),(1359,4722929496601989152797),(1360,76473487400253688167121097),(1361,70375052902456),(1362,1630362445917470779),(1363,8389378107),(1364,8486466158039729242251),(1365,579425459663930110101102878920),(1366,157788509012024),(1367,70377133735996),(1368,70377133735965),(1369,932353985121329286),(1370,1135039063265132746),(1371,76171292834334579537576138),(1372,9298240006267967471818),(1373,13318846477486608433158),(1374,120409006506042),(1375,76473450479738995181469900),(1376,13892116495),(1377,576512433309810717),(1378,13208337187767973437495),(1379,1396198901371297842),(1380,76171182131347190535807180),(1381,14429634643),(1382,12765664862997775114269),(1383,16711065657),(1384,9150666051479267508390),(1385,4612194982366261411869),(1386,576522881690370104),(1387,13208337187768711700559),(1388,9298276032309361516649),(1389,1062978719843827884),(1390,14429085767),(1391,129758144512205),(1392,14020102025498824941675),(1393,1089990971021230278),(1394,1089998118048161993),(1395,1085494518957547718),(1396,8966203116541158547657),(1397,132506990485703),(1398,76171477315286115515269330),(1399,1094504467595583690),(1400,1139544311555875029),(1401,1139544311555596466),(1402,8966180598543021457585),(1403,1085496717980950733),(1404,6775141880085588885621298107613254),(1405,97024229799632158520565798),(1406,297137347494716228791800496162),(1407,1040449725651370188),(1408,9298240006267967209642),(1409,127008761258150),(1410,8966180598543021719758),(1411,127008022642823),(1412,1035941174596911199),(1413,9335137998014275797193),(1414,1396214294534086678),(1415,5132051339918259620950751416254652),(1416,1441220608355950633),(1417,9150675058121249792105),(1418,136905506611381),(1419,1288079525166702609),(1420,1135039612953878729),(1421,14429085719),(1422,117658348150838),(1423,9150639029324163661929),(1424,13577380161131920351249),(1425,136904768422005),(1426,1139547611097555113),(1427,136904701452405),(1428,118210990096519),(1429,1044962122311057576),(1430,16712106041),(1431,1121529913650512103),(1432,1116991675178483832),(1433,1085496717980852429),(1434,122407096840658888262115343),(1435,1121523315976560841),(1436,138555177189608),(1437,1135044011537342695),(1438,1135044011537342665),(1439,1035946125621297352),(1440,132506923630797),(1441,14020966784797806403643),(1442,9298280542511964815540),(1443,9335110971468507898056),(1444,9298249001915302977622),(1445,1139547610493149365),(1446,4722888963654916227154),(1447,1612416766616059942),(1448,13208990287230585585702),(1449,1121523866068074678),(1450,97318256050320),(1451,76171514204273412018962632),(1452,129758144053347),(1453,1094498968963309715),(1454,10551960978765486702617),(1455,1121529911972421813),(1456,1139544862318100653),(1457,133605092925590),(1458,1058462474557808840),(1459,1058470170803519626),(1460,1139547611030405333),(1461,1121523866068074649),(1462,9298240006267967594703),(1463,1089990971021189321),(1464,13892935819),(1465,1058470171139195019),(1466,129207784562827),(1467,127007486197961),(1468,124806650757288),(1469,13208413748962376736809),(1470,13651113095330339184727),(1471,13892698187),(1472,1121530463137849543),(1473,13893189647),(1474,7932676464130564243479),(1475,8855486620551492485288),(1476,76171255823710503226482783),(1477,133605092679827),(1478,1121529913046376658),(1479,1121529913046393045),(1480,9187573055373639852232),(1481,1094495119531794579),(1482,129206509478030),(1483,1135039612953886923),(1484,129206509478086),(1485,9298280541963685560521),(1486,9298280541963685626060),(1487,133605092409491),(1488,1121529914053189863),(1489,8043618171433854951451),(1490,133606368133333),(1491,8634058129426230116553),(1492,1053962174002225353),(1493,5801363422547628973613459480379486),(1494,134156727894067),(1495,1044962121035997319),(1496,129208120172751),(1497,136904768299161),(1498,136904701190297),(1499,1121498574213071001),(1500,139104932765880),(1501,113812943519879),(1502,1121529913046163637),(1503,1135041812513841332),(1504,1094492920844198035),(1505,1094495120404373705),(1506,139104932962536),(1507,139104932528309),(1508,1139547610493157557),(1509,16443343048),(1510,1950089428668301334),(1511,12765570287405265018909),(1512,623997044287593787319559372895),(1513,116009685147786),(1514,118211392749703),(1515,2150183023526277184971203076702218),(1516,70375052894237),(1517,136351656902713),(1518,1094503917571096746),(1519,136905372278929),(1520,112712156160054),(1521,29059063864),(1522,8043600130098720235574),(1523,9298249016208954138736),(1524,1638557),(1525,25569525816),(1526,132506990387373),(1527,11585118287072999202845),(1528,1288079523287638030),(1529,1040448076048335047),(1530,9150404784419448447030),(1531,118211392708743),(1532,539769060099315557196938428422),(1533,118210788909194),(1534,1139543761263190223),(1535,463922992112672782),(1536,427872204525608982),(1537,98416425255046),(1538,8966135548799832473746),(1539,1094498968963571890),(1540,73450582456316567458594962),(1541,16616688737389691836617105506075492358),(1542,576490991423528982),(1543,1040455772025569414),(1544,127008023109782),(1545,175930450862109),(1546,118207903088787),(1547,1630427866859126826),(1548,1396217599444312114),(1549,1040455773166624934),(1550,1040449725651321031),(1551,8523413693780991590534),(1552,1058470171944542378),(1553,1117010369157464159),(1555,111834677736913307106238519),(1556,11031603344631304355874),(1557,70375052754982),(1558,11437499272096421175334),(1559,539804123670901261113053405206),(1560,7626800101776549144912080545464376),(1561,614091710621479308325842731142),(1562,128107534688406),(1563,133605361377415),(1564,1360143717616771089),(1565,1121530460318908568),(1566,563008783669223438),(1567,1711436585461702685),(1568,13577853047339735441425),(1569,1121528813870399654),(1570,427889797047304217),(1571,932356187030143111),(1572,7932924197298468274200),(1573,120410617364555),(1574,563016481593081916),(1575,8486430102296889712670),(1576,1040418382992457758),(1577,1657386792259280913),(1578,1121521114201645228),(1579,13893157023),(1580,127007486189727),(1581,98967590625448),(1582,120410684907718),(1583,981871588306313273),(1584,1089990967195222111),(1585,8892393587058911862918),(1586,927840490828922958),(1587,1035941176207327271),(1588,981870484633411611),(1589,86446239585475346231975950),(1590,9187564043226314096808),(1591,1139547611231748280),(1592,1288081175776321558),(1593,4243233078742134226999),(1594,963853886832238615),(1595,711654509138894875),(1596,623996738809016472448807985239),(1597,6862891406993494630427),(1598,7896044219949998620695),(1599,963870386016215063),(1600,8486186851288941322263),(1601,481935191867383825),(1602,1035926881885814886),(1603,1117019163639873575),(1604,1094502817254269129),(1605,8892389103253648031878),(1606,233104854622302),(1607,11437373169657520111647),(1608,50180385245267462592221979176201240582),(1609,968389380619190406),(1610,1288077327485624345),(1611,1139544311555645621),(1612,1441222253529718809),(1613,11437247068317056942099),(1614,16644964481),(1615,954876934147391623),(1616,8120942647),(1617,118211594313875),(1618,21475827767),(1619,208915598770236),(1620,139104932503705),(1621,963857187447382031),(1622,76473745663672971553325268),(1623,8707921672962383143112),(1624,13893156879),(1625,1085466478256726161),(1626,1914089222441812010),(1627,1094495119531524243),(1628,1058470170803527819),(1629,129207314800775),(1630,120410415939723),(1631,576504187039596561),(1632,136905573703833),(1633,963857189796831289),(1634,4612194984015730294826),(1635,238052656504888),(1636,1116992772810154000),(1637,1085496716705767594),(1639,136905372786805),(1640,940909694381531065008520003644),(1641,74960116142588955286011934),(1642,8966135553199758000274),(1643,1135039057962598461),(1644,8855419025868774957083),(1645,139104396042416),(1646,10588913033502492188701),(1647,32342123337914160500654097),(1648,139104933011625),(1649,136905372541104),(1650,38689869402176441069002778),(1651,136904701452472),(1652,14942159955973921456143),(1653,166030215585830),(1654,950361788171845811),(1655,139104396075184),(1656,1121523862443753616),(1657,3948013102772724670478),(1658,1441222253261266973),(1659,1053962168162705475),(1660,157788307652637),(1661,510087517066062512724203790358),(1662,6604510890821396422682),(1663,8043708243427744768027),(1664,1360120626530181134),(1665,136905372786872),(1666,8043744286519219970071),(1667,1932094270001618958),(1668,134702188298408),(1669,1135043456009175101),(1670,7584071740),(1671,136905506594969),(1672,8855491110951476633678),(1673,1117005969499996217),(1674,1080962878159519856),(1675,122407096840672632358789126),(1676,113813011087375),(1677,98967926169768),(1678,128105185681579),(1679,13208386729564038815799),(1680,73450582451812417672675496),(1681,708172432675303145588157923422),(1682,708163967980767367966510137403),(1683,7626800101776696917023053826572344),(1684,139104932520117),(1685,1080992565912535083),(1686,86447494243346119557873678),(1687,927843788423381007),(1688,1094503917571096749),(1689,1288079526508879901),(1690,86447494189286429073039391),(1691,9298240005716868702286),(1692,940910601039015841513018605628),(1693,32342234072448186699694094),(1694,8670987648569691291786),(1695,76473745663672969002844328),(1696,9335137998015013798060),(1697,9298140900131283918875),(1698,86446239720610825192595478),(1699,708167596529302829302429761614),(1700,1135035761441079339),(1701,86446239585475346231975958),(1702,4722929496602325114974),(1703,71032730817082908377956486),(1704,114856808282398597606752316),(1705,1117005966950203407),(1706,21475762232),(1707,130304208887976),(1708,127556838817863),(1709,122407908650548009959440401),(1711,9297861642867312123931),(1712,86446239720617425618026527),(1713,86447494243330726261031036),(1714,157787099717646),(1715,8486484144393913065499),(1716,33617214066575276809428166920445418013675882340369),(1717,981871590654828571),(1718,623994324019996159026714984582),(1720,129206508986507),(1723,203417369329699),(1724,175930451370025),(1725,9335169526511208923336),(1726,76473708765689471985008826),(1727,74962367019223544285446278),(1728,74962293200719308108980422),(1731,120410416398475),(1733,1053959971152937055),(1734,118211393020039),(1736,1135026963469008991),(1737,1080983771161690207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c26784891569 0x24e459e86c50b5a 0x1144195845314e2 0x2361508063089e) (w 0xda44a4801f0391 0x167a0e4c4cb0956 0x18fc377828b1522 0x11ec2a986e50e12)) (q (w 0x111c06681c9156a 0xd0420e8423079a 0x8c6229804f0b8a 0x1b0e2818beb0b69) (w 0x1b6e2e2841d15d6 0x1b6c22386c309ed 0x114c2f4856f0b8a 0x1b0e228844f0656))) (q (q (w 0x1074066832d138d 0x2ad422386db8842 0x22b4258847908a6 0x8c458484890d86) (w 0x113c228832b08f2 0x17a42b7808d00c6 0x2ad2046c67308a6 0x133c1578489088e)) (q (w 0x23449c8b3d1382 0x113c228832b08a6 0x19da031c59900c6 0x299405a86c5022a) (w 0x114c210804f180e 0xfa422784510656 0x23445388a2c811b 0x4542d686a51272)))) (q (q (q (w 0x26cc05986770982 0x13c575850309de 0x322461b85e90842 0xd04046848708a6) (w 0x113c228832b10ba 0x167a059c06307d2 0x18fc3778289143e 0x12c452486b90d5e)) (q (w 0x8c623c85c514e2 0x8c449c86b50d89 0x23423d80b3115a 0xcb423c8421019a) (w 0xcac42e83411612 0x18c1f4844f08a2 0x2ce5e1832a811b 0x113c2288063011a))) (q (q (w 0x1d9c23b875880c7 0x2982046c06308aa 0x2e24046814d1986 0x330a118c06308a6) (w 0x2cf45e8447780c6 0x114c4e0836313de 0x114419582311276 0x8c603188ef089e)) (q (w 0x299223cc30112c1 0x14bc243836318ba 0x113c22884531632 0x194166864c8983) (w 0x13044f78275067a 0x114419588ef163a 0x24ec23b8231089e 0x11ec23c459980c6))))) (q (q (q (q (w 0xedc1b5844714ca 0x114419588ef067a 0x1414118808d089e 0x18c0a685991196) (w 0x226c326447988a6 0x141423c85e980c6 0x24ec229814d1b16 0x11e603185991196)) (q (w 0x5041f780b90899 0x17a428184fd16e2 0x1abc377859f0ada 0xcb43268a490962) (w 0x27bc51a8ab708f6 0x232c23c83851592 0x114422985c50b32 0x24ec23b823111de))) (q (q (w 0x79416440b980c6 0x16b42d3827b022e 0x13c19e84cf06d2 0xa842b68a9e8283) (w 0x5342e285ad0b4e 0x18c05c808d08a6 0x158c2b68a5488ef 0x50424383b7088e)) (q (w 0x11dc1b184af0462 0x23bc5ce88cb0a0a 0x2e4229814d1b16 0x18c22784510656) (w 0xa842b68a608463 0xd8c2d685a708ef 0x23405c823113de 0x18c477814d0656)))) (q (q (q (w 0x18e2298451089e 0x1b3c471839b14ed 0x18c4dd88d5011b 0x225c29a842e8173) (w 0x1a2424580b90f52 0x23946c88c61126e 0x18c46a89bb16de 0xe7c47189be829b)) (q (w 0x18fc4bf42318736 0x140c2da870508f3 0x317c21789bf019a 0xcac1ff8bb10842) (w 0x11cc46a85c50462 0x24dc4728d910ade 0x32ba29ac0631376 0x18c4dd8329073e))) (q (q (w 0x11cc62f89c68b33 0x1074066832d00c6 0x166419583ff0842 0x2ec421784890962) (w 0x53429a87a9126e 0x318446a89bb16de 0xcec472414d80c6 0x23942318ba68a6b)) (q (w 0x18c4dd88d50172 0x317c34186888173 0x1714378459980c6 0x23942cc8d908bd3) (w 0x26ec44c8381085e 0x24dc05c87a911aa 0x26ec46a8ba900c6 0x6e44c240b980c6)))))) (q (q (q (q (q (w 0x159c23d832d046e 0xf8c20189eb083a 0x317c23982310656 0x2e45d8842f126e) (w 0x18c46a89bb029a 0x19364d78ab48b33 0x1ae2339c9eb14ca 0x11cc0dc849d17c6)) (q (w 0x18c3d484b118be 0x10bc2cc867308f6 0x23540a689371762 0x18c47289bb0172) (w 0x26b444c80548173 0x53405c833b1782 0x15603189bb11aa 0x1b740268281044d))) (q (q (w 0x1ae435880650c5a 0xcb41cd849b0776 0x15b42018ae30656 0x26ec23982a10b56) (w 0x2ce42578c6108fa 0x18c47288d500aa 0xeec0328226809b 0xa2c0668421135e)) (q (w 0x127435c862d0c7e 0x235423989bb0372 0x318423e804d00c6 0x2ce42578689085e) (w 0x15444c838111ca 0x13603188d51376 0xeec196806510d9 0x10bc239839b076e)))) (q (q (q (w 0xe044728a07095e 0x18c46a89bb1132 0x11cc0dc82268173 0x16d4382862d00c6) (w 0x273c03285050ada 0xe6c05c83bb0f52 0x121c02689eb0656 0x171444c8381085e)) (q (w 0x364446a80551376 0x136031868911ca 0xe6c05cc39f09ed 0x13ea0a6c4030656) (w 0xe6c1cf83bb18c6 0xcac1ff86da89f7 0x5342d582a109f6 0x1224217889908e6))) (q (q (w 0x12bc4dd804d1762 0x239446a80551672 0x8dc4c244fb80c6 0x159c23d832d0542) (w 0x100c4f5841d0b56 0x6e4645832b07c6 0x2ec4217889908e6 0x18c46a89bb00aa)) (q (w 0x303227dc04d09f6 0x10840dc8971019a 0x13dc43a855b030e 0xe6c1cf83bb09fa) (w 0x273c201832b16ae 0x2ec444c842f09f6 0x26ec2e288e5009a 0x15403188d508e6))))) (q (q (q (q (w 0x4543098628809b 0x226407f442f8306 0x2dbc5e089ad085e 0x1544dd804f009a) (w 0x1f12026c06311aa 0x13c3ed87d3187a 0x152031c06500ab 0x13c3e4871d00e6)) (q (w 0x227a02ac04d02fe 0x1ccc3f7885300e6 0x11ce408885b109a 0x141427dc4711051) (w 0x1fca2cccd931a22 0x202a341c5c519ee 0x5f45ed44fb89f6 0x1ac6026804f0d13))) (q (q (w 0x2eb235ac23b1161 0x102c1e346c3890a 0x137c0eb8b7b035e 0x1aac0e680330902) (w 0x2b4c2188d5b111e 0x1fcc3cf84bd0b46 0x13c4ea82ab0b8a 0x364c28284910de6)) (q (w 0x15f42bd85490b32 0x1e9c25e45a393a6 0x168c2388c530fee 0x364c4e9857b0afa) (w 0xf742718442897b 0x1f7c01e8cff12f6 0x256c24988051016 0x16ec2fc865111ae)))) (q (q (q (w 0x171450286531206 0x75a01ec3430602 0x14340cf80330362 0xf423887a71052) (w 0x1a0c02789d50cc2 0x16ec4ad84930caa 0x171450286531206 0x101c18483430602)) (q (w 0x15ec2b7817f015e 0x16ec27d850b0afa 0x171450286531206 0x1340be89710862) (w 0xd0c180895b0b3a 0xaac472805117d2 0x270c4e9804f13aa 0x16ec2818599150a))) (q (q (w 0xc0450286531206 0xaac2e28be90686 0x1444e9804f13aa 0x12f2019c9c311ca) (w 0x16ec2818b05137e 0x195c3578903129a 0x2bc32886530caa 0x5fc502895b12e2)) (q (w 0xaac02685c502fa 0xc044e9804f13aa 0x23940288be90686 0x256a019c0331386) (w 0xd0c1808033082e 0xaac472805117d2 0x13c4e189d513a6 0xf6312804c8067))))))) (q (q (q (q (q (q (w 0xce01989c313b5 0x264c0a5856d0d85 0xc0406c842d11e2 0x5e40be87650e8a) (w 0x52e1558475009a 0x20fa0ebc4751025 0x6e4420876d0646 0x141466b43dd9162)) (q (w 0x17142dc8d270b6a 0x1340be8bdb02f2 0xc8c3ea4417809e 0x8dc1ee87d30ebe) (w 0x1bcc20b856d0aca 0x194c32a86371206 0x238c24383170ca2 0xcc2e2839b011a))) (q (q (w 0x1340be8bdb02f2 0x2e9423643dd809e 0x5e41ee8a77082f 0x2bea1eec033009a) (w 0x211c0dc88f5019a 0x1f6c15589a311c6 0x29b420b4443809e 0x2fa422189af0736)) (q (w 0xcc1ee808d10aa 0x5f45ed8a0487bb 0x1c1432d804d009e 0x1dd420bc301112a) (w 0x21340468be910a6 0x239401983dd10b6 0x2f9c191884a87bb 0x17a2221c7730ade)))) (q (q (q (w 0x1dbc3b685050962 0x110c4ad830119ae 0x1abc0de849c8887 0x2b6423e8651078a) (w 0x1cd442a88471346 0x216441e87db109e 0x2344b888970886 0x5e424584070746)) (q (w 0x1340be8bdb02fe 0xf161ee8033009e 0x25dc191808d10a5 0x1340bc817d0eea) (w 0x216c02787d90066 0x23647283c5109a 0x134191c0f7173d 0x6944728a8a878b))) (q (q (w 0x22641e2819b0332 0xf76026803303da 0x134221c1710841 0x1cd45308716897b) (w 0xffc25e45158a2a 0x8c601982310656 0x2ec4244864d0979 0x2341ee823111ca)) (q (w 0x68c6b640338066 0xce4e18032811b 0xc40d1c30901a9 0x270c026804f0066) (w 0x8c6184804c8067 0x1341a081710845 0x1e7c54487de87bb 0xb3419680730fe6))))) (q (q (q (q (w 0x275418481710846 0x5fc05789db009e 0x11c441640af809a 0x2bc1e34471901e) (w 0x5f44eb83dd0b3b 0xcc4ed86b1009a 0x32fc67f82dc8b47 0x315a2f4c2f103ea)) (q (w 0xcc02685a30676 0xc4026804f0346 0x24c41e185d68b47 0x1cac4208847107e) (w 0x2f9c2dc46259012 0x204a31bc85519ae 0x18dc2588d6918a6 0x194c32b8903129a))) (q (q (w 0x30d231bc5c5062e 0x1a0e026864d82e2 0x28cc28a83eb0c6d 0x189423985310842) (w 0xc240b6817102e6 0x2f6c0bf8179064a 0x121c027804d02fa 0xb2c2298683140e)) (q (w 0xf74027804d02fa 0x1eca0b6c0330b46 0x211442388431262 0x16ec2b789328597) (w 0x25c40bc85c50f42 0xb32239c04d02fa 0x11cc3ed881300e6 0x5fc0bc804f0a2a)))) (q (q (q (w 0x28b43f742cd809a 0x240c16582cd10b6 0x13dc28183170ca6 0x10844f484470912) (w 0x114c2e2830902e2 0x1340be8bdb02f2 0x5b401983dd009e 0x66c046416d8b46)) (q (w 0x23d458c8808811b 0x15423a803d01b2 0x134027830901aa 0x25c40b68c230066) (w 0x28b201ec04d02fa 0x204c3ef8a850a06 0xc2406a8475085a 0xe202ac04d009e))) (q (q (w 0x7862a2836903c2 0x13c5ed80551845 0x1340be897102da 0x1f240a5881280ab) (w 0x277c18480d508ea 0x134611804f00aa 0x208a01ec03d02da 0xc241f2405583ae)) (q (w 0xf60b6804d007a 0x52e3b384750ec9 0xf62d184530079 0x5b640f8475101d) (w 0x1341de816f1359 0x5be019803d0676 0xcc01e84c10b45 0x8bc1f781a083af)))))) (q (q (q (q (q (w 0x15140b58521089a 0x9d40f6836315d6 0x168c0bf838513de 0xcc026803d010e) (w 0x3164026408783ae 0xeea0ebc03d0066 0x1345328173088e 0x352165c453064e)) (q (w 0x8dc4578c0101b2 0x121c16542cd809e 0x168c01e803303ae 0x1d9c01a876c8597) (w 0x1340bc830119ae 0x5ac65b819a806b 0x9d456481ed146a 0xcc192804d070a))) (q (q (w 0x21c16585a3007a 0x2152043c5a308a6 0x162a0b5c84718f2 0xf4019804d02e6) (w 0x24a019c5a308a6 0x2d245f386f31626 0xc4c4ad86550ade 0x5f45ed85c5006a)) (q (w 0x9d201ac04f009a 0x5ac411409382e6 0xd6026817d006a 0x1dd4426841710a5) (w 0x24c019803510b6 0x168c229897103ae 0x5f40bc816f007a 0x1662019c087009a)))) (q (q (q (w 0x16742818a27160a 0xc4c32989030b76 0xaa44ad856d0b8a 0x13c4ea817d13ae) (w 0x1340bc83430602 0x319a01ac03300a2 0xaa4622895b164e 0x35418084750f92)) (q (w 0xcac4f4814b00aa 0x13c228844f12e2 0x5c4184817d02f2 0xd601a8033009a) (w 0x256a01ecc1d10b9 0x16b42d382a10ada 0x1f2c23a87c8810f 0x22ec2b4416b809e))) (q (q (w 0x5be2c283e30b56 0x2140318bff0cc9 0x11b41cd83bb00ca 0x25c40bc804f02de) (w 0x121c1e2804d02fa 0xcc01a88990702 0x5c459989b080c7 0x18c0f6808d0336)) (q (w 0xd402688990462 0x2b843b74063878a 0x194c1808cd71206 0x5e42e2831712b6) (w 0x18c0d1416f809a 0x18e018804d009e 0x2ce22784510165 0x15b4150816f0fb5))))) (q (q (q (q (w 0x15ac2b185ad059a 0x121c1c3844706c6 0x327c0a083bb077a 0x13c4e18b9d02e6) (w 0x25c422784510126 0x2cc019804d02fa 0x159201ac03500c6 0x18e2d589f1139a)) (q (w 0x169c4ed868311c9 0xd4019858308a6 0x121c27783b68167 0x170c472814106c6) (w 0x5f42d38c3b00c6 0xcc2c1804f009a 0x2b8a01ac0b3006a 0x11f424d83ff065a))) (q (q (w 0x166459d83c7147a 0x12bc028847109f6 0x108a059c9db1672 0x5c41e38adb0946) (w 0xaa44ed80af0612 0x5f44b8804f13aa 0x140c0d580b3009a 0x16ac4f885bb0592)) (q (w 0x194c2b686af1206 0xc04502895b0ca2 0x171402886291672 0x275415481790686) (w 0x1340be8971009e 0x2394572859c80a3 0x27544ed82a900a2 0x1340be8971009e)))) (q (q (q (w 0x2ce432689c280a3 0x2be026805108a6 0x1c7c3ef8c530fd5 0x1c7462987d48167) (w 0x6d462241418f92 0x1e7c4048803111e 0x240c1e185bb0fe6 0x15d42bb865315a6)) (q (w 0x133c4ad831313be 0xc041548355167a 0x1540b5816d1386 0x12bc057814b13ba) (w 0x5fc0bc85c51672 0x114c026817d12e2 0x14601a803300a2 0x2dbc25e89af1389))) (q (q (w 0x68c01a804d00a2 0xc6018804d009e 0x315a027c1b901d9 0xd459c89c306c6) (w 0x1440188453009a 0x30fc3f840318066 0xce3b087e90fd6 0x132425381d90d15)) (q (w 0xc042eb403598da 0x1460188888809b 0x1562e785c910a9 0x213c40989e71061) (w 0x3b66af8830815f 0x10fc0a5cd511051 0xc44818911015e 0x5b60188cd282d7)))))))) (q (q (q (q (q (q (q (w 0x5be01380230845 0x68e2e485cb10a5 0x221444380710e4d 0x2a743c641d78062) (w 0x30ba118c7870f06 0x10fa0ebc03103ae 0x2a72165c0310262 0x1a6416542cd879a)) (q (w 0x75c118434390e6 0x107406685cd079a 0x281c5f48363186a 0xf341a14381830a) (w 0x20c420e83c5819a 0x2fa41b18c350f2a 0x1c3a1c0ca070702 0x23f215dc3c30576))) (q (q (w 0x1e343e9883f00fe 0x2b2c0b543c78062 0xc4553416b819a 0xdc463b864a87bb) (w 0xbdc32543e58062 0x225220bc031024e 0x1bf427589e705ae 0x220444489950d3e)) (q (w 0xc428285cb191a 0x52e179814a85af 0x1d8401988dd11bd 0xf3453540338fd2) (w 0x33f43104471947a 0x27ac23644738062 0x11d65828485073e 0x33fc17b85cd08e5)))) (q (q (q (w 0x204c40281790eca 0x266460b8c04897b 0x7d454e8a17079a 0x130601882d106e2) (w 0x1dbc277c12708e5 0x1c5a260c30b0982 0xdc40fa8417197e 0xbcc260441785e6)) (q (w 0x171c1558a308983 0x20bc18584fb8f9a 0x130601884c10ed2 0x105c3b78879179d) (w 0xbcc65f44178062 0x105c414872703ea 0x2a540bf8a3d079a 0x18a425e83230982))) (q (q (w 0x24b432544178b9a 0x20c40768d4906e2 0xb4425e8417109e 0x2d5220bc1790062) (w 0x26fc27e854309aa 0x5fc1cf839b1682 0x11d451e83ff08da 0x105c0bc84bd8c52)) (q (w 0x13061ee8812882f 0x17341798c7708e5 0xf960fa83e48a2b 0x31aa28ac4170a29) (w 0x31a403f895311b6 0x1e1c41487690062 0x145620b84c10a2a 0x20c4427892d07c9))))) (q (q (q (q (w 0xf9620b84c10a2a 0x16ac5bc82bf0619 0x150c26a855b0422 0x2d044df84f709fa) (w 0xffc236839f0736 0x18a41f28475147a 0x1c2a1f2c41705a2 0xe0228ac8a90d32)) (q (w 0x344435438185a2 0x1bda298c0311932 0x20140c28d2510d2 0x11ca2b4c0311026) (w 0x2904543457785e6 0xc34117829b0352 0xabc57585450a42 0xb2c1e68421083a))) (q (q (w 0x4c44aa85ff1222 0xf7441887950e6a 0x118457482d10ad2 0x105c1c08be9030a) (w 0x161c513429b87ca 0x204c1668a3c8597 0xc40dc80ce8703 0xf961cf89be819f)) (q (w 0x105e1cd82390eb9 0x2902057c883015d 0xbcc69c456989aa 0xb5e1b882d68b33) (w 0x11842328c1d0845 0xc2c5ed88c101de 0x49c2e3865b1166 0xc414d81a30aee)))) (q (q (q (w 0x1dc416b876e81df 0x1e3c16b878c8b3b 0x285c481859901de 0x3be018829b0346) (w 0x15da16bc0310bdd 0xa6c0d180ef0262 0x2fa41aa84c481df 0x212442682f30b47)) (q (w 0xc6c1b887b1106a 0x49c21e85990b3a 0x15dc32d89111206 0xc40d185c7142e) (w 0x121c4f58a65079a 0x52a077c29b01de 0xa6c0d180ef1452 0xbdc27740ef8062))) (q (q (w 0x240c2d187648297 0x171c50b814b0cb6 0xbcc3cf87f3100e 0x68c40688110062) (w 0x15de155848289df 0x4c43c7830b0faa 0x171c32d82f308e6 0x1666018829b0346)) (q (w 0x127c3af81bd1369 0x15f4197830b0936 0x4d40998c770a26 0x16ec2dc84c50962) (w 0xbcc588876d08e6 0x11d43b5875b0ec6 0x196c0a580ef09de 0x1acc50b89030b8e)))))) (q (q (q (q (q (w 0x166414d81a30e1a 0xd5444741338062 0x6f63fc87ad17d2 0xcbc35684811491) (w 0x218442f84c50bca 0x124458881bd0962 0x15f42bd8b050a26 0x15242dd85b90a06)) (q (w 0x240c2e3865b09c2 0xc438686b3142e 0x2bb42358ab6837b 0xbcc0de446b8062) (w 0xa6c0d180ef09de 0x1e4a099c1330b32 0xbcc239813102f2 0x68c0a581330eea))) (q (q (w 0xcbc57c41338536 0x2c140cf88270cba 0xf0428185130afa 0x13142dd85b90642) (w 0x196c481867b1622 0x13842e38a171102 0x20143d388250fee 0x20ac0d1803105e6)) (q (w 0xa6c0778133105e 0x119408985a681df 0xa84459413388c2 0x196c2dc856d0b56) (w 0xc450b89030b8e 0x1292077c0ef05e6 0x6f626783410ab6 0x11940998be915fe)))) (q (q (q (w 0xcbe05a86ec8643 0x158a077c5cd01dd 0x1e3a1e0c5a70946 0xf0420e44738cce) (w 0x11d407680ae8783 0xa6c07788550ba6 0x11ac42740af8062 0xc450b8a9d1222)) (q (w 0x11ac0de813288d7 0x11945f48aff079a 0x20c440980af08c2 0xa6c07788550ba6) (w 0x18a42388776815f 0xa6c42a85d31062 0x2be01880ef015e 0x2ba099c1850e69))) (q (q (w 0x227439a41bd82f2 0x6f43ca85d3030a 0x21544188813015e 0x216a057c0ef0536) (w 0xdc4504405580aa 0xae40fa897881df 0x1d943a2880b05e2 0x23920dec81119fe)) (q (w 0xa6e0b884230682 0xc454e8bcf0edd 0x108407d8c0488d7 0x244423544718646) (w 0x1c9a235c031142e 0x23643b488290bd2 0x11c41e68a1708d6 0x6f40bf829b090e))))) (q (q (q (q (w 0xc4057846705a2 0x9c40e441bd82fa 0x132c1a0829b8956 0x1e0c5c281d6894b) (w 0xc4168880519fe 0x1d1415c8ac283af 0x13be01888110eca 0x1e3421080cd1a95)) (q (w 0x31dc23589e7079a 0x22044828a171222 0x1c043b4446b8062 0x196c235882f0e92) (w 0x13be27780310b8e 0x1e1c3938c6912a9 0xc4440846b120a 0x6f4277818703ae))) (q (q (w 0x20420dec0af08ce 0xbc40d641d78ba2 0x1dd4426897d024e 0x6b601882d10ba2) (w 0xaba235c5d1105d 0x11aa1e2cc35078a 0x6f40eb84ef835a 0x15aa0dec0af08ce)) (q (w 0x15ee2108c05016a 0x1666018863d02c5 0xc4a2cec64d1185 0x196c5ed8d55114a) (w 0x5f418580310b8e 0x118c22f832b0b3a 0x23922d1c0af037a 0x2bc2d18c9d0b3a)))) (q (q (q (w 0xae420945a3837a 0x1e4c1788cd30626 0x108406688850eb2 0x244432d843f079a) (w 0x31dc2038a170b8e 0xf12209c5a30062 0x246446188e50996 0x2bc2d18413193a)) (q (w 0x1bac23f43c5837a 0x2bc23383c48827 0x1da40188bd8878b 0x2bc1e2846b08ce) (w 0x11fe07e8b28878b 0x10bc2b2829300c5 0x23942678c35090e 0x18e2c185a70c26))) (q (q (w 0x293a149c0af078a 0x174c54d45a38b06 0x1d643c786a105e2 0xc463b8343087e) (w 0x174c5568a148b8b 0x1da4415878705e2 0x30d406681710b8a 0x160c2d388e509a6)) (q (w 0xf3401886130542 0xa4c2d182af08ce 0xf142c185a70c26 0x2bfc24340af815e) (w 0xc9c19285630527 0xa4e149857a878b 0x2c0c2118029181d 0x168e242857b8682))))))) (q (q (q (q (q (q (w 0x14745878b0b0655 0x173e5ed83168b8b 0x216a2ebc0310e0d 0x1b622f4c5cd0ba2) (w 0x19443e288d711be 0xae40188a051942 0x1fc43b087ef0e82 0x175a2f7c7df0fd2)) (q (w 0x237c3c946218bd2 0x235c4088775109a 0xc5c5f086511942 0xc24183803117b6) (w 0x17a405785ef0c42 0x48c66f45ef88da 0x1fa43b0877f0e3e 0x328468546218fbe))) (q (q (w 0xc1c2eb862597c2 0x61c31080310bd2 0x2bc23685ef02fa 0x28f4251852e8bdf) (w 0xca41ff89eb083a 0x2a8a251c6290bde 0xc431246218062 0x1e5466e8d348c4b)) (q (w 0x18de4098777109e 0x48c3b28a9d0edd 0x8c450b8911087e 0x25d4409464b8062) (w 0x213c54187948c9b 0x288232ec0310602 0x5ae0188a1702d6 0x48c3bb86ff0edd)))) (q (q (q (w 0xc40b6816b19b2 0x26642b68a6282d7 0xdc450b8d4d153a 0x3bc4af8c3e8ccf) (w 0x1fa43f887610fd6 0x22843af46838fbe 0x5ac326865d1182 0x95401885e90612)) (q (w 0x11ec06682370d06 0x100c4f584210ace 0x2bc25185ef07fe 0x128e1f28b3e82d7) (w 0x2bc1858ca10f89 0x17dc3bf45ef8062 0x18a451e83cd0bde 0xc4057876108ea))) (q (q (w 0x17de1ff8a3c8bdf 0x17a405785ef0fdd 0x196c2e745ef82d6 0xc1c32ec0310b8e) (w 0x2f6c189468382fa 0x892312c5e90c4a 0x18940c380c31422 0x17a42e3865b0c5a)) (q (w 0xc1c018839f0736 0x189623685e90d06 0x17ba341c3c315a9 0x5ac23a85f70c4a) (w 0xc1c27d416b8c52 0x2bc3f188310bd2 0xc40b58769105e 0x13ee018866682d7))))) (q (q (q (q (w 0x1e5202ac1a300a9 0x204c3bb884f11be 0x16ac1508a048347 0x1bf42dc856d0bdf) (w 0x10f435088d70cb6 0x1d841b885cd0602 0x1f8c3ef87e90fe2 0xe0442746258062)) (q (w 0xf34184864a8703 0x24bc3b4464b947a 0x1894018864b1062 0x2bc54a8a3d079a) (w 0x18da325c62902d6 0x20c2333c3090b9a 0x192c333868b8b9a 0x28f41e680af0c4a))) (q (q (w 0x18960b58629152a 0x192e3b289130f05 0xdc43b789130f19 0x192e018843d0c96) (w 0x199e3b28bf10f05 0xce3ef80330efd 0x1fac38f83c30099 0x1f7c3f487f10ec2)) (q (w 0x212462085a6809b 0x16e41b8856d0e5a 0x235c481894d087a 0xc5432886530cae) (w 0x3552355c0310602 0xc2402646978d2e 0x17f4333404d82fe 0x17f62e68d110c9a)))) (q (q (q (w 0xc541e089e50ca5 0x199e3558301079a 0x1dc438b83710575 0x17f433380310ede) (w 0xaee31b85cd0186 0x1f2432681230a61 0x17f63b287450f06 0xf02326c3010629)) (q (w 0x192c2dc83cd0ada 0x194432988d71206 0x3121e0c3010c9a 0x1d643af873700fe) (w 0x17342fe80310782 0xaec0c383070c6e 0x1894057804d0066 0x1a2c540403382d6))) (q (q (w 0x20c43b488291056 0xce3128033018b 0xaee01885cd142d 0xaec42a85d30701) (w 0xf34026864b1222 0x2bc01980c5147a 0x1c7a019c6250c52 0x1d843f5877f148a)) (q (w 0x13a026c7df0fd2 0x13e3c5877d0602 0x31603f81231171 0x33a027c031009e) (w 0x1d643af876d00fe 0x13e2e685fd009e 0x204c3bb80c50f29 0x2432027c031009e)))))) (q (q (q (q (q (w 0x1f34180807f0372 0x1da4413868b0f0e 0x61c02788051062 0x8e42d5822f18aa) (w 0x1d7426a81eb0ab6 0x12f45a084fd09ee 0x11b41cf8a3d135e 0x18a401984750bee)) (q (w 0x6e438e40c582d6 0x173455842bb8e56 0x31436489ce8703 0x17dc4d7846d073e) (w 0x5ac0198475147a 0x328c33b40338c52 0x5ae1ff88b4818b 0x34ea1e0cb1917d1))) (q (q (w 0x8b411944758062 0xf0401944bd8456 0x108c1e6842a8783 0x1fa2215c0310842) (w 0x14ba2adc7df153a 0x17a444380cd186a 0x8c40c280c30062 0xcc2328be902f2)) (q (w 0x121c4f58a65079a 0x2fa21e0c3c10bd2 0xcc1e084651736 0x16d445b84108783) (w 0x25344ca86fd01de 0x10f417f869d11ae 0xc4282837105ae 0x11842328afe81df)))) (q (q (q (w 0x1fbc07783cd05af 0x1f7c3f487f10fd6 0x1f22077c5e9092a 0x104601888111942) (w 0x46c17581eb05d1 0x24140b48311044a 0x1fc155865111d2 0x1f4c444865f1102)) (q (w 0x104454e884d0f1a 0x15841e685e90612 0x108c06683070062 0x5a65f482d70682) (w 0xc1c0b4857b17d1 0x2bc01983c101de 0x5a6230832081df 0x3ba16bc8d31129))) (q (q (w 0x1f32077c03302d2 0xc441783071942 0x2bc07781690fc6 0x1542ad40ef8066) (w 0x203447d88088643 0x158640988111a22 0x1b442b08a9d078d 0xc2402a83071112)) (q (w 0x27ac53283cd0642 0x2bc1e080ef090e 0x23f43e643218062 0xc243c3830700fe) (w 0xc441380550ac3 0x2bc19088050fc6 0x13ea02ac0ef0782 0x1fac3ef87e90b96))))) (q (q (q (q (w 0x2b1c61a43218fe2 0x16ac2d382370542 0x1c342b685e70aca 0xc1c01887c91456) (w 0x121c4098d110b9a 0x2a7456e83b289f7 0x31c22bdc03106e2 0x1a842158607019a)) (q (w 0xc4118843d00fe 0x15ac0c180c48b6b 0xf1c1b885b5079a 0x2fa427d84870612) (w 0x3bc02a80af0642 0xc1c0ea80330782 0x1561e080af0642 0x1f8c40280310ac1))) (q (q (w 0x20c42e58827015e 0xf0407780551056 0x1d043288a0e80ab 0xc43f781831112) (w 0x1fc43f785c90066 0x60c32e40ef815e 0xcc07783070bd2 0xc8615589d881df)) (q (w 0x173447e81791a5d 0x1fc43f380310f8a 0x5a60198169015e 0x16b40c2852112ad) (w 0xf06269805d19c6 0xc5c15089730d89 0xe3443f8ab50ca2 0x30c0f581ff044a)))) (q (q (q (w 0x56c0ab818505d2 0xf0418481d508ca 0xcc02a816917d2 0x108421780c482af) (w 0x2fa418481570abe 0xcc02a80ef02d2 0x10ac0fe805a82af 0x16b452082970466)) (q (w 0x1c7c04586d5095e 0x1fac0e88159030a 0x119423085cd0782 0x1e743f887df162a) (w 0x1546978be908fe 0x55c5c580330616 0xc1c01880af01de 0x6e43ea403382ae))) (q (q (w 0xc1c0ab40559082 0x16e01980af0fc6 0x18c3f785d11539 0xa4c1e687e90fc6) (w 0x104a045c46308be 0xbe437981b50bca 0x14c4300859905fa 0xaac2e88b5d01a2)) (q (w 0x167418640ef8062 0xc8432a831682af 0x1fac0adc4b102b3 0x168c3f381b902ae) (w 0x1f143f785d10556 0x48c32c8b5c82af 0x10bc3a081710efe 0x134c61a87eb0ba6))))))))) (q (q (q (q (q (q (q (q (w 0x160c30985a70542 0x23943e287e302ae 0x1f7c04584670ec2 0x22e01880af00b6) (w 0x32820abc03114fd 0x129447241698062 0x746018870c836b 0x7f632f86790af5)) (q (w 0x31c2119c2ab02ad 0x11d2149c0310c7a 0x21343c9812300fe 0xc24119882f0eea) (w 0x189a119c08b0822 0xdc42158227019a 0x17444268c871aa6 0xa5e0be817f12ee))) (q (q (w 0x17443ba8cf31099 0xa5c48c83c180fe 0x6d4208823308d6 0x5c43be41b580b6) (w 0x24441e688df0842 0x1f4c2e88a17153a 0x6d43e687d90ebe 0x24f20dac0310822)) (q (w 0xaac03f82338062 0x33464e83090462 0x2132118c3410846 0xf34118882f153a) (w 0x117c23188e515fe 0x22c0da8c9d0822 0x31c43be423180b6 0x10f435086070612)))) (q (q (q (w 0x2bfc21183cd019a 0x1f4c1b888e50682 0x118c04582310f9a 0xc4208805b08be) (w 0x18fc0668b0c8463 0xf342e384210ad6 0x1cb214bc031153a 0x3bc3a781870d06)) (q (w 0x20fc42481230962 0x1ec441a876f0f1a 0x121c2a482ab052e 0x21345418792852f) (w 0x327414b80310eea 0x1ec67a87ae852f 0x171c44388a10cb6 0x3440778031023e))) (q (q (w 0xaac3d388250e92 0x1c9a077c82f0962 0x12c407781870d06 0x1e1c413882b0556) (w 0xc2414b8769105e 0x22c2d880af0a92 0x10440da8c9d19ee 0x1df2077c05b0462)) (q (w 0x24440a088df02fe 0x12c432f8a17129a 0x1d7c3e987d10faa 0x104407787cd0fb2) (w 0xc411881b5193a 0x118c2d1832a81df 0x47e02d848515e2 0xc1446184d716f1))))) (q (q (q (q (w 0x128c2e28a690606 0x16c22f84630a3a 0x1f246338158836b 0x344c40688090962) (w 0x1cba0accc9d1022 0x19a2118c8411872 0xdcc19c81f90c2e 0xec41128209036e)) (q (w 0x1cc29c8227075e 0xa5e018872b0786 0x89a190c4b10641 0xa5c0dc83211aa6) (w 0x21fc487894d0462 0xc5c32886550cae 0x101c0be817f12ee 0x8c214bc355193a))) (q (q (w 0x180c3a888e9030e 0x1fc1498bf101a2 0x21043c782ab0372 0x1e2a149c8530ee2) (w 0xc8219cc76d1a66 0x195443383390372 0xc861558d550ca2 0x1e4c643807f0bd5)) (q (w 0xa5c14983210eea 0x6e40ad4293993a 0x20bc413882b0556 0x138405788e50526) (w 0x22c0da8159193a 0x56e02d80ef023e 0x5fc5ed86830e39 0x61c2e7429382fa)))) (q (q (q (w 0x219c4a686510282 0x1df403f8bf10c06 0x1f443ea84b10526 0x56c3e687d90ebe) (w 0x22c0da8159193a 0x16c23380ef023e 0x56601881fc81df 0x34fa0adc03113f9)) (q (w 0x18c07741b596f2 0x524174406380b6 0x5c42fa80ff09e2 0xfb42af842f1876) (w 0x23942d382af186a 0x17c08f85830116 0x119c02d80ef00c6 0x17442ad406380b6))) (q (q (w 0xb341e2408b8fde 0x1f7c3f487ef0ba2 0x5642388d2e81df 0x12940458487079a) (w 0x1f7c3f487ef0ba2 0x2bfc1e686968117 0x222c618411f8062 0xae4077856d023e)) (q (w 0x1fbc2e883710e82 0x22c3f587df0fd2 0x5f402640ef8062 0x239404580ef030e) (w 0x1f8c02d846308be 0x13602d8467015e 0x136026830700c5 0xd0424282710959)))))) (q (q (q (q (q (w 0x34bc175867e8117 0x16742e286d9186a 0x1d02077c0311186 0x2cc18b81870572) (w 0x180c433894d0ca2 0x1dfc697812302ca 0x3bc3f584b10616 0x117c472808b0fce)) (q (w 0x17443f1805b08c6 0x18c02687610fde 0x16c2338031015e 0x24f2026c063060e) (w 0x3ec2e9877f1a5e 0x134c61a87eb019a 0x239430985a70542 0x18c05780310b06))) (q (q (w 0x18c183805b009a 0x28f42fb8350809b 0x2b945f4405b809a 0x22e018816280c7) (w 0x592057c03102cd 0xc422040b38062 0x47e018843e81df 0x10620acc0310879)) (q (w 0xc420a41638062 0x59e018844482cb 0xec20fec031075d 0xc41d942938062) (w 0xb360188886852f 0x2802190c0311289 0xc444843398062 0xdce0188a1486a3)))) (q (q (q (w 0x285a1d7c0310b8d 0xc444043b18062 0xf16018865e8767 0x10921e3c0311431) (w 0xc451744078062 0x10560188a208827 0x1b1a20cc0310dad 0xc410f44258062)) (q (w 0x10ae0188bce843f 0x2d3214ec0310539 0xc4515442f8062 0x10fe0188c6a887b) (w 0x191a220c0311899 0xc464644458062 0x11960188cc488c3 0x15e2107c031041d))) (q (q (w 0xc461544718062 0x11fe01888fc88eb 0x3432251c031129d 0xc467244a58062) (w 0x156e0188d2289f7 0x351a2afc0311171 0xc46a545618062 0x15ee0188baa8af3)) (q (w 0x33ea2cec0311a89 0xc446645a38062 0x171601888848b6b 0xeca018c03118e1) (w 0xe7455545c79a0e 0xc821cec543147e 0x173442c45eb8372 0x1a84303808a8bef))))) (q (q (q (q (w 0xe6c4d880ef019a 0x134c5e245fd86d6 0x16a30bc8e500ba 0x185c2fb405b9386) (w 0x189615489c68bef 0xea43be462781b2 0x173441143a998fe 0x18f618481888c6f)) (q (w 0x1d5a323c5cd0fb5 0x1734423464b8b9a 0x204c03987348cb3 0x161c690465d8b9a) (w 0x77c006465f8e26 0x8642d385ad0b0e 0x199e671805d09a6 0x150a33fc5cd1025))) (q (q (w 0x192a11cc5210472 0x39406986470586 0x68e2e681a28d07 0xb6c30385cd1ac5) (w 0x121c0d1865f0d42 0x161452141a38d16 0x191a32fc5a70a7e 0x8dc14786b911f2)) (q (w 0x159c24d82a10d06 0x16141ff847b0b56 0x61c027469793d6 0x2de40f58b1516aa) (w 0x68c20b84f709fa 0xcac1cf839b0eba 0x1a2c33f83310d2e 0x19642fb8be90c6e)))) (q (q (q (w 0x1940aa404f919e 0x8dc14783bd0c8e 0x16ac2b3832d0542 0x26bc23685850d2e) (w 0x233c0278a3f0736 0x13542578be90c6e 0x17dc32f84c90cb2 0x16ac4e68566809f)) (q (w 0x18920aac58507fe 0xe6c51f867f0662 0x191c06c81550656 0x13c0be830b0c96) (w 0x12bc26a84c90cb2 0x13e31b85f70cbe 0x213a0aac2350a8d 0x199c02741a38b9a))) (q (q (w 0x7b4470404f8bee 0x28e45bc41ed8646 0x27ac2c283ff0472 0x322c091846d0bfa) (w 0x135444c81ed119e 0xcc0a786290cbe 0x7b62fb868b009e 0x1acc2af84e501dd)) (q (w 0x17fc30081231222 0x1940b98d63119e 0xedc1dd809d065a 0x27ac195839b0eba) (w 0x12bc0f68487109e 0x18a432f891f0992 0x1a2c0278033029e 0x53e2e685330bee))))))) (q (q (q (q (q (q (w 0x60c269833b03c1 0x10720f0cbe9030a 0x1dda0f6c3b7135e 0x22640f085cd029e) (w 0x13c34585f70066 0x13e47b81628067 0x77c10c85cd0f85 0xda20a7cce300ba)) (q (w 0x53a013c027003a 0x134c2d385ad0b0e 0xce2fb80331386 0x53e2c1891b0b4d) (w 0x47a0efc5f70066 0x31ea0f0c5ff1222 0x56211ac08b10e6 0x1d74236432386d6))) (q (q (w 0x1f2c2f5881889cb 0x32ac39245f78f0a 0x189603880ae8bfb 0x18a32fc06f015d) (w 0x9ec164406388aa 0x304c43480b28ccf 0x2041de46978242 0x1abe07c89468d57)) (q (w 0x2ca26dcc3509b5 0x2408046b18242 0x73c11146c38006 0x5c0e78c0a8d8b) (w 0x89c11280a3008e 0x181c31680af0166 0x14a45f646c784d2 0x29bc10c8a0c8d93)))) (q (q (q (w 0x1b560e98afc8d9f 0xc520dfc6c5037d 0x1b1e32d83170d8e 0x131236bc607075d) (w 0xebc028865b0dfa 0x1942262c5cd05e6 0x240c1d846db80a2 0x1bb60fa84128dcb)) (q (w 0x56a378c47b1425 0xf4c0b346ff87a6 0x1c0e4e487928e03 0x29ca382c47d1099) (w 0x61c397470788fa 0x2a4c4aa87510e1b 0xcc2a48b388ebb 0xa923b1c5e903aa))) (q (q (w 0xef4325832d01a6 0x5fc04e8187119e 0x134c4e1868b0066 0x1dce0ea85e90ec6) (w 0x233c0c486830055 0xe6c195840517d2 0x270c345832d054a 0x1d8c2698a3f06d6)) (q (w 0xcc2a48b3b0c6e 0x191a015c1d50bd2 0x5f432580d90616 0x1a2c19682a50056) (w 0x2cec51f89c306d6 0x1d8c26980330a92 0xae0ea85e90c6e 0x12241178b550221))))) (q (q (q (q (w 0x75401985491676 0xc1c3b044058bd2 0x269c21f8bf10c8e 0x13543b984048d07) (w 0xdac1cd8aa90722 0xcc2a48b3b147e 0x18dc3b184d31386 0x1a2a202c1d50bd2)) (q (w 0x5cc46746838d06 0x270c5f480650d06 0x7542f4876309a6 0xac010809e8d07) (w 0xe8434183bd0132 0x1a8430384050a86 0xdac55483d302b2 0x2fa44e18a3f0d16))) (q (q (w 0x152459d876309a6 0x18dc2f481d50066 0xae1cd838c8043 0x394325817d119d) (w 0x17343f843a181b2 0x2cec24480b8880b 0x17a40ea80330a92 0x191c51b864a8173)) (q (w 0x5444cb81630212 0x1a6c2fd85ed0d1e 0x3b421589150d42 0xf4c2e6892d0eee) (w 0x17a40ea80330d16 0x8944f0816281db 0x192c32e864701b2 0x233c0be817f0616)))) (q (q (q (w 0x196419885cd1a6a 0x8433f85491676 0x754019863707a6 0x58c34986070bd2) (w 0x7ac18386470742 0x100c07684050a02 0x122401580b90656 0x152459d86590662)) (q (w 0xf4c31480210cfe 0x75401986370d16 0x309c07640b98bd2 0x1a3436e8cb9080a) (w 0xe84152816306d6 0x754019868b07a6 0x53407641098bd2 0x4243238307080a))) (q (q (w 0xcc424486290172 0xcc2a48b3b0cb2 0x8433f85e903aa 0x2cf44e140b98c6e) (w 0x75401985490172 0x2cf45f440b98bd2 0x75401985490172 0x1c1c0d140b98bd2)) (q (w 0x134c4e1868b07a6 0x19fc31b8a07095e 0x152459d86590042 0x2e42f481d50066) (w 0x841ff84428043 0x22642e688e08173 0x152459e8b3b00b6 0x842f481d50066)))))) (q (q (q (q (q (w 0x135435782bf00c2 0x16c0f68a0b1672 0x45405c81891676 0x100c2d583ff0842) (w 0x15240108b3d17d2 0x1860ea85e90066 0xa8403089c70c8d 0x100c21085ab019a)) (q (w 0x2ce4257865907fe 0x2cec02d81ed065a 0xcc2a48021167a 0x255a030c1d50bd2) (w 0x22205cc09d0356 0x27405c82c902fa 0x165c0d5822e8173 0x622076c09d0b56))) (q (q (w 0x2e4084c2c30616 0xe6c1dd809d01da 0x270c03084e50656 0x2cec02d889917d2) (w 0x8459e8b3909aa 0x7542f480330a92 0x6ac08a8b448173 0xfd40c4822f0842)) (q (w 0x27405c8009010a 0xcac272839b0776 0x2ce402d84d500c2 0x2cf45f48b3b1386) (w 0x17a401985490042 0x30cc53c402183aa 0x2dbc5e089bd0676 0x2264229846311ca)))) (q (q (q (w 0x53c5fe40338042 0xce019802108a6 0xedc02985d30ce1 0x108c05b8899077a) (w 0x840198535083a 0x1862e887ee8067 0x170c2ae82e90a2a 0x8bc0a4898f0d92)) (q (w 0x5cc48c808916aa 0x135c1b5806500a6 0x14fc1db83bd1b02 0x119c575899d0a86) (w 0x3274229846b11ca 0x174442b40538042 0x33408c87548173 0x58c15080c1020e))) (q (q (w 0x17ec347830f02a2 0x10ac350869b0cb6 0x17443ba82f1024e 0xd94196846b08ce) (w 0x2394231845314f2 0x30616881610042 0xf4c2e8871310ad 0x117c16881610182)) (q (w 0x29e419e848708d6 0x84472846308a6 0x321c07283208183 0xc1c48c87d900de) (w 0xcc41087330612 0xcc06080610ba2 0x147453c833d0b7a 0x2394231845300a6))))) (q (q (q (q (w 0x80a029cc9d0042 0x28fa076c21116e2 0x2dc429384d30722 0x41e50685430a8a) (w 0x14a0a4c5d310a1 0xf4c415414d8b4e 0x2aea0a8c5d3103a 0x12845338163002e)) (q (w 0x1b8c1ba88930d22 0x11f42a984250dc2 0x20dc41588491082 0x174c40e87b50ffa) (w 0x5240a6856d02a2 0x65c1aa80a1124a 0xcb451a8a3f0132 0x166c5b88a790722))) (q (q (w 0x3b4083846303d6 0x5e010803300a6 0x5c083c8e714f1 0x22f200bc02108c6) (w 0x136462d81190b4a 0x8c00e8ca90196 0x18e40c48005004e 0x14c01083bd02e6)) (q (w 0x32e5db8188804f 0x32c0be830b0591 0x18f2065c1a703f6 0x32c62d8201058e) (w 0xd8c2d385ad0b22 0x2dc402988e5004e 0x5c010845f08ce 0x8430b8052802f)))) (q (q (q (w 0x29e41b188e4804f 0x8423180530b5a 0x239467384888197 0x5c065852509f2) (w 0x5e01080530c26 0x1922065c5d31a29 0x23920a6c12705e2 0x14c00b80cb1496)) (q (w 0x14c5e380270042 0x32c411340178042 0x6e4145863b11d2 0x169c26783631082) (w 0xafc3a887d501b2 0xa840298591058a 0xcac019881d002e 0x842e9845f08c6))) (q (q (w 0x11e434940cb804e 0x524420815102c6 0x249406c832d067a 0x79c3ea875106d2) (w 0x345416082c703ca 0x174c40e832b0196 0x118c22f80530066 0x5c1508021004e)) (q (w 0x3bc1b58b868197 0x33644fd85ff1222 0x1f54164817d0f1e 0x133c08487711056) (w 0x5c23380530b4e 0x207406581a70356 0x118c2e9832b0066 0x68e013802108be)))))))) (q (q (q (q (q (w 0x1e3c66c81e113f5 0x20ac3ea82c902fa 0x5240a881090ee2 0x174c40e81a30b06) (w 0x5c06581ab034e 0x14c019802108ce 0x278c2d64017804e 0x14e2298020804f)) (q (w 0x32e26a89e30b5d 0x213200bc053002d 0x17443aa40538ba2 0x68e2e887748213) (w 0x49c098891902f2 0x7862e987ea83ab 0x20aa0f3c5d30ee1 0x174c3c741ed8ba6))) (q (q (w 0xb1e2e987508583 0xef21b2c5d31039 0xe862a18aeb013a 0xcec2de80c100c1) (w 0xe8428e846314f2 0x84229801711ca 0x1f8c1548c728183 0x1d2441387cd1052)) (q (w 0x27245a58c7f054a 0x61c0b080c103be 0xcf419d832d02fe 0x18ac00583bb06d6) (w 0xd8c2a2822d013a 0x14a4231851d14f2 0x5c47284530742 0xa9449140c18042)))) (q (q (q (w 0xea42d3846b0172 0x3041748307049e 0x18ac1b580570016 0x3b4116809d0776) (w 0xcb419d83630a8a 0x14742e085bd14f2 0x61c0bf83a10a52 0x118c229801711ca)) (q (w 0x954213400b8042 0x5242c1861316be 0x244408f83cd02a2 0x841b289f70bfe) (w 0x15e16381ed193a 0x24944f884cf170d 0x5441b581490b06 0x34c0f083430d4e))) (q (q (w 0x48c019836500ae 0x61c0bf82c70582 0x327419581e703da 0x117c23184670016) (w 0x2e00b802108a6 0x17443aa80d90fb1 0xce2e887d8802f 0x18202bc5d11089)) (q (w 0xc240f040c18612 0x8b62e9884081db 0x9563ea830703c1 0xa9600585d31019) (w 0xc3c11882f104a9 0x126c35c865b0c5a 0x12bc267847b045a 0x184c49282a1195a))))) (q (q (q (q (w 0x117c22988e5193a 0x119c0f385d302fe 0x189c3ea42318042 0x8b42e984af0616) (w 0x118c2298a6884ab 0x16f4244800b0042 0xb1c11882550b4e 0x8464e836502fa)) (q (w 0xdc423e83c6861f 0x169c2b6830f1092 0x7b464e822d04aa 0x174c0be82c706ca) (w 0x114c118814902a2 0x5343ea42558042 0x15b4184830b03c2 0x52412a84cf0b4e))) (q (q (w 0x114c0f68c9d0462 0x23941b2846703ce 0xe20a6c5d30042 0xda425581e5003e) (w 0xcc411684cf0b5a 0x5fc0be814d065a 0xd9401088e5193a 0x8b423d8a66803f)) (q (w 0x160c50185630d7e 0xdb40a486610666 0xf340a883cf07aa 0x237c08f80ef1092) (w 0x17fc30089110d66 0x7c1608cd90eba 0x1ed464e859b06ca 0x23941aa88370ffa)))) (w 0x79c22981ed0ba6 0xfc02108ce 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600871),(5,1695873),(6,8966099522201434030248),(7,1053922586415644778),(11,9150404799263660498967),(15,131955757686863),(16,2064513),(18,127008760782983),(19,136905372795049),(21,119860593516682),(22,126457193234599),(24,157235464626198),(25,136351656714294),(26,1121528813870399670),(29,128103306305670),(30,8966158071747718054092),(37,1094501713648107550),(38,133605294268622),(39,1292580927314640918),(40,3383424),(41,136355146375274),(42,1080990366620844071),(43,136354877939814),(45,126458267287752),(46,136905372827849),(47,9335174031210683580598),(48,136351925149754),(49,133056410869917),(52,129207784546474),(54,8634058074443668545626),(65,127007485730951),(67,136904767938620),(69,157232243359766),(70,9298240006262598221958),(72,86871082917903),(73,129207314800799),(76,1049465171377447046),(87,157232243326990),(89,157232243359758),(92,136355683246194),(96,136350113210426),(97,113260302041103),(98,7933045807684426907800),(99,12322888959833724805134),(101,136905574195369),(103,576517380843585550),(106,117660227911766),(107,70374046031894),(116,6752197464743073595422),(118,131952066699322),(119,190221619118106),(121,118210788794503),(131,9335106470618062250188),(132,136349643448344),(133,12617969311018801094687),(134,708163969013848120577982390350),(135,8855274911783164182555),(136,1085496717980573866),(137,1121524415823773900),(143,190221619183642),(146,9187577560622870315190),(151,122407096840658888262115334),(153,138549002207248),(155,1825580289944514897476308764278790),(160,111230030769542853118722102),(164,133057014145138),(165,8965694149300729634845),(167,139104933011697),(170,72846488539921029275222168),(171,1048632),(172,190221619183690),(173,70374851756058),(176,14362820694),(177,1540278906820018198),(178,1540279456911474710),(179,1558295504352788506),(180,991287),(181,16309199026),(182,9150404802562128052254),(183,14429577351),(186,1819518574713471015),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,911232676960712175905661231149),(207,14905419600110310195234),(208,92918531571846),(209,136349911883804),(210,99515601338502),(214,74962034594965971379281979),(218,9335174031206992150696),(222,74962366987689005676085307),(223,6125540270296067348021251699720226),(228,1085494517279801526),(229,126455112851590),(232,3440768),(234,1116963632195264539),(235,136353267327054),(239,136905371951218),(243,131951865372700),(246,131956026122330),(252,10994736881380184383498),(254,1504246261309063182),(256,102266125508746),(257,128654404575370),(263,576519580202524722),(271,68723436568618),(278,131956831428710),(281,576491540709556238),(282,10552375365460568563734),(284,132506923385005),(287,9187573043827022823607),(291,11289668611578937106450),(292,11289920813158069854226),(293,11289920815357093109778),(301,837769598330101906),(302,1089971177462849682),(303,1103514962096447634),(309,711652309847171095),(311,810742502202261534),(312,118210789040295),(314,129207314800782),(316,139104060121269),(318,1135043461982617789),(329,1504246261309030414),(331,1504245711217672206),(333,8892375605649576894662),(334,4722884455657577693222),(338,16107184206),(342,134704335896755),(343,1049465171444646094),(349,1035927979517337616),(352,131951999590430),(357,1121529914053157045),(358,70370824732686),(363,576529479364337724),(365,1121528812594897041),(378,15533207919153485086776),(400,20892801482766),(401,190229135450194),(407,102266997989527),(410,12027664488512367419398),(411,12027736552154121953286),(412,1024029),(418,8892398125847945208020),(423,767614100285683726121861111835),(424,563016481593032760),(432,9335169527061702738093),(441,1288061931101593622),(443,12175256455500821782538),(444,12175328513094859710474),(445,12175328519691929477130),(448,8389558301),(455,8634062630277010899082),(457,9187577560622870315189),(462,596757829582484924594896044208),(464,1085497266461548689),(468,963870386419859479),(469,1414189110893436978),(470,12322906976431257542726),(471,3539072),(472,3408000),(473,3506304),(480,74962034594965971379281951),(482,3473536),(483,4280162592939940921418),(485,14610325754071552163856),(493,8892294512816187121750),(494,1024059),(495,9335169527061367193780),(496,8486488680436583743688),(498,1117025214175748296),(505,8929210537655118545042),(508,921139219441970303187357696050),(510,87421375397912),(515,38690090862199362336251929),(516,1094503917571063974),(517,1094503917638443174),(518,119861130453138),(519,1139539913509134509),(520,136353267761230),(521,576493191252230170),(522,70370824765462),(523,132506923409581),(524,7708172398800220013494626989596701),(527,968389381894381715),(532,1058472916629209118),(533,1558295504352665629),(535,576524531696156754),(539,1139544311555612853),(540,9335147005214604058805),(542,70377133736044),(543,10552519480646496935950),(544,68727597850684),(545,14430126239),(546,576493741612089370),(560,28455182449),(562,563012083009732650),(564,16980181149),(565,136354072633434),(567,544997684231733304),(568,4722884455657577725994),(569,8855491084563197567006),(570,8590278694),(571,134702590566429),(575,70375656841230),(576,194621209395299),(577,175930249535544),(579,15705358563),(580,16242229475),(581,16242262243),(593,576493739732811793),(594,925756),(596,1044962122311188519),(603,2454431560583041301546289728946210),(605,307042983687456028022492430370),(606,8892168412026620747834),(607,13429788193594314154028),(608,138552290164795),(609,13282160193960348811304),(610,309521583996802971465259900962),(611,891425031574052344718489354278),(616,117570471193471488694116358),(621,8855486620552029077654),(622,76171477306278366437531848),(626,9298244500520806252700),(631,74962034874203994233364539),(637,4722884429816101527578),(639,1062978719843696715),(647,132506654679185),(651,14905473674646081077292),(652,2515288693821595256373964144181282),(653,113812742193227),(657,1139539912234213546),(661,76473745650166568704188588),(662,16712007737),(663,1135039612953886924),(664,4722636729085937795097),(672,1121528814205984944),(683,1878064824006098994),(685,86446830160559466014179434),(686,134705611301043),(687,23091824771086),(688,86446239810705911780081742),(692,136905372393641),(697,1139543212715466909),(699,1441220608355950647),(700,10552519480646496935958),(701,708174245916458614943049252976),(703,487304290122605574901487157182466651111458),(704,1666466566462398514),(708,1139544310817661106),(709,9298244509316563935374),(710,100616858067082),(714,626472622208523650349258932396),(716,2066283055127776673814),(718,10552519497144875606038),(721,62266542610603334072262678),(724,1121530463808970936),(730,188030850195478),(738,576510784042164246),(739,576510782163099662),(743,1441288232415461504),(746,14351864145614343323654),(747,1048636),(748,14499438098204019736582),(749,14647012050793696149510),(750,14315123789751604543522),(751,2312442300355490579888528234397714),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,3449143),(757,463901000269479950),(758,3547451),(759,1441288786331803677),(760,3318025),(761,3481873),(762,1139547611231781052),(763,69521130654046724605263886),(764,3416349),(766,963857191340261391),(770,13208386729564038815782),(771,3547423),(772,8486321992267675230262),(773,14794739135668052885538),(774,166033168457770),(775,4125806661722910743014263376384913609589063714),(776,9335016375533689962582),(777,139104933011640),(778,3186987),(779,16980582641),(780,14647165200672710262850),(781,3285347),(784,8590426168),(785,13356375013869389955087),(786,1288072926217814033),(788,138553096478876),(790,3547439),(791,282280554095039643588122443794),(794,3318087),(796,932353985121222790),(799,3547447),(800,2434136757675242939008448914014232),(802,3383611),(806,175930451402781),(807,80273610948709),(813,3547457),(815,157232243326993),(816,14942313105852063088706),(817,711649014735487006),(818,1035908187906162790),(819,1103483625746530456),(821,968390482010407062),(824,1080944184179867760),(825,76171477315288864562888904),(827,7933045807683017572498),(828,3481935),(829,3514703),(834,139104932929767),(835,117657475661848),(836,136351656960057),(839,3449175),(840,3514711),(843,576493189977055246),(844,2842911),(847,3514715),(849,1288077325875011610),(850,1058466323049701515),(852,136902688170168),(853,113812742217867),(855,118211795673235),(856,1288061931101593614),(857,3449191),(858,11437526324480443850790),(862,68727597850683),(865,963857191877664907),(866,166030081343529),(867,130870942790162726709878798),(868,139104395698349),(869,15089999657227509891106),(871,136905372786861),(873,113809588076679),(874,297137347494716231541116469282),(875,2351232),(876,12281397278),(877,2629760),(878,3416435),(879,3449203),(882,3121280),(886,576519580135342106),(888,8375303744657547714602),(889,3449209),(890,927841589400092687),(891,21475860539),(892,98968060395688),(893,1441222253462618141),(895,576523980329639962),(896,12765664862997775466522),(897,9335137963375833579550),(898,9150638968851158327395),(900,3383667),(901,1558295503815794719),(902,131951663906832),(903,1657393389933256784),(904,38689869442725882091987023),(905,9003105606939157643476),(926,684627416971264024),(957,9335169526511208865992),(972,819754099772031030),(974,837749804301860922),(978,963869287847886934),(981,166031557738513),(983,282270278373146871828672757766),(987,11585118260681968443421),(989,1414162721943052317),(991,1035948325181448397),(1008,8523364149786775699590),(1070,133605361377478),(1073,1612398074985767010),(1074,166029074620433),(1075,3383583),(1076,2629919),(1079,11437373169657520209951),(1080,19261292604),(1081,1288079525166702614),(1085,576527280542384184),(1086,1094503917638443206),(1087,3383599),(1094,13872528070710125060121),(1097,3481959),(1100,14430101639),(1105,2482463),(1106,1080949679992578107),(1107,13892698183),(1108,1288079525166702606),(1109,166033436925966),(1111,1094477525801844870),(1112,1396182408629731366),(1117,837771247731761298),(1119,576493741612023834),(1120,1116992773615460380),(1121,139104396075240),(1122,1139547611231568050),(1123,1139543212648317130),(1124,1612413468081176614),(1131,3383643),(1132,3416379),(1133,2580767),(1135,12765628834200219279389),(1136,1134987379708313724),(1137,127008023109834),(1138,2072776),(1139,139103724757191),(1140,3481903),(1141,113813010628679),(1142,11585690271164783878194),(1145,576491542320398358),(1149,1657391190910009447),(1151,1117010367546572857),(1152,16980336840),(1153,3416445),(1154,3514655),(1155,120410952876179),(1156,1139547611231699122),(1157,1094504467595583658),(1158,70372771020814),(1160,3416411),(1161,1558295504352436253),(1163,1134993976173994014),(1164,136350046101534),(1165,139104932995305),(1166,139104932995256),(1168,118211393167502),(1169,136353804197974),(1170,139104933011688),(1171,2744607),(1172,9187528005075795230806),(1173,8486484121853924925523),(1174,138548934582331),(1176,1035930179346415677),(1177,1089973374874959933),(1178,1135035759427665981),(1183,8633787858466026315806),(1184,139102651015318),(1185,264949393987766173110248816646),(1188,16174620839),(1189,8486340030308973068315),(1190,3481969),(1192,127007485706375),(1195,101716705247376),(1196,4722929496601989185592),(1198,1035947773277192231),(1201,2028404384168011861222355525255174),(1202,2028466290842674116885172300431366),(1203,117570471175457090184601610),(1204,9298275992726473170974),(1205,1360145915297710094),(1206,1117021357562339383),(1207,70372771053582),(1211,136349642858551),(1214,1117021362931564587),(1216,12618090908207934595091),(1217,1612345298024710199),(1219,129207784136843),(1220,175930250043445),(1221,175930451370039),(1222,1085494518957547689),(1223,1139543212648317098),(1224,13651108582383788974135),(1226,3481963),(1227,11585073225236054728730),(1228,3416427),(1229,8892141388778314014750),(1230,132506990731465),(1231,1378133375638200343),(1232,1058466323049865370),(1234,1139547610761617589),(1235,1288077325875011598),(1236,13208332681419566997559),(1237,127007486189710),(1238,118211393167510),(1239,14161633480),(1240,118211393192086),(1242,29922832695026112912244742),(1243,13892804747),(1244,968390482010407111),(1246,118211393175753),(1247,1117025214578606280),(1249,1794248),(1251,3837386676579871416342),(1252,9335174030106943537182),(1255,1121530463741853896),(1256,28521611278),(1267,1558304301049831450),(1268,133605361377430),(1269,16309305557),(1270,133605831172309),(1271,129207314800838),(1272,16712106153),(1273,819734300642762767),(1274,120410617782426),(1275,1288077324264357913),(1276,1094498968359362743),(1279,36574249204354882658869273),(1282,175930249510941),(1283,138554640253160),(1284,13356005721448725102666),(1286,136905372786864),(1289,3948044634570608992298),(1293,1139539913509298381),(1294,1099011914909311159),(1297,118211594346675),(1298,1085494518957400233),(1299,136905574195431),(1306,13893189767),(1307,136905573720217),(1309,133605831123122),(1312,136904768413865),(1313,15906537672),(1316,13208413754460270772294),(1318,136904701657257),(1320,68727597850653),(1321,1121529913046130869),(1323,255045873673483131460744527882),(1324,1040455772629557383),(1325,113812742398087),(1326,11585037213481465954335),(1327,113813078196363),(1331,7302553858654636807934968194465862),(1332,8707921672962785788108),(1335,136905372827879),(1338,175929444196377),(1340,1053962173465329862),(1341,11143175551487534530598),(1342,1711438235534458909),(1344,576529479364337693),(1349,9298276039463032750258),(1350,21475827737),(1351,1121528813870096557),(1355,1288108114348269599),(1356,7017998479299016757760075512365062),(1358,576519582283087951),(1360,76473487400253688167121097),(1362,1630362445917470779),(1367,70377133735996),(1368,70377133735965),(1369,932353985121329286),(1370,1135039063265132746),(1371,76171292834334579537576138),(1372,9298240006267967471818),(1374,120409006506042),(1375,76473450479738995181469900),(1376,13892116495),(1378,13208337187767973437495),(1382,12765664862997775114269),(1383,16711065657),(1384,9150666051479267508390),(1387,13208337187768711700559),(1388,9298276032309361516649),(1389,1062978719843827884),(1391,129758144512205),(1393,1089990971021230278),(1394,1089998118048161993),(1395,1085494518957547718),(1397,132506990485703),(1398,76171477315286115515269330),(1399,1094504467595583690),(1400,1139544311555875029),(1401,1139544311555596466),(1402,8966180598543021457585),(1403,1085496717980950733),(1408,9298240006267967209642),(1409,127008761258150),(1410,8966180598543021719758),(1411,127008022642823),(1418,136905506611381),(1419,1288079525166702609),(1420,1135039612953878729),(1421,14429085719),(1423,9150639029324163661929),(1424,13577380161131920351249),(1425,136904768422005),(1426,1139547611097555113),(1429,1044962122311057576),(1430,16712106041),(1431,1121529913650512103),(1432,1116991675178483832),(1433,1085496717980852429),(1434,122407096840658888262115343),(1435,1121523315976560841),(1437,1135044011537342695),(1438,1135044011537342665),(1440,132506923630797),(1441,14020966784797806403643),(1443,9335110971468507898056),(1444,9298249001915302977622),(1445,1139547610493149365),(1447,1612416766616059942),(1448,13208990287230585585702),(1449,1121523866068074678),(1452,129758144053347),(1453,1094498968963309715),(1455,1121529911972421813),(1456,1139544862318100653),(1457,133605092925590),(1458,1058462474557808840),(1459,1058470170803519626),(1460,1139547611030405333),(1461,1121523866068074649),(1462,9298240006267967594703),(1463,1089990971021189321),(1464,13892935819),(1465,1058470171139195019),(1466,129207784562827),(1467,127007486197961),(1468,124806650757288),(1469,13208413748962376736809),(1470,13651113095330339184727),(1471,13892698187),(1472,1121530463137849543),(1473,13893189647),(1477,133605092679827),(1478,1121529913046376658),(1479,1121529913046393045),(1480,9187573055373639852232),(1481,1094495119531794579),(1482,129206509478030),(1483,1135039612953886923),(1484,129206509478086),(1486,9298280541963685626060),(1487,133605092409491),(1488,1121529914053189863),(1489,8043618171433854951451),(1495,1044962121035997319),(1497,136904768299161),(1498,136904701190297),(1500,139104932765880),(1501,113812943519879),(1502,1121529913046163637),(1503,1135041812513841332),(1504,1094492920844198035),(1505,1094495120404373705),(1506,139104932962536),(1507,139104932528309),(1508,1139547610493157557),(1509,16443343048),(1510,1950089428668301334),(1513,116009685147786),(1514,118211392749703),(1515,2150183023526277184971203076702218),(1517,136351656902713),(1518,1094503917571096746),(1519,136905372278929),(1522,8043600130098720235574),(1524,1638557),(1527,11585118287072999202845),(1528,1288079523287638030),(1529,1040448076048335047),(1530,9150404784419448447030),(1531,118211392708743),(1532,539769060099315557196938428422),(1533,118210788909194),(1537,98416425255046),(1538,8966135548799832473746),(1539,1094498968963571890),(1540,73450582456316567458594962),(1542,576490991423528982),(1543,1040455772025569414),(1544,127008023109782),(1545,175930450862109),(1546,118207903088787),(1548,1396217599444312114),(1549,1040455773166624934),(1551,8523413693780991590534),(1552,1058470171944542378),(1556,11031603344631304355874),(1558,11437499272096421175334),(1563,133605361377415),(1567,1711436585461702685),(1569,1121528813870399654),(1571,932356187030143111),(1572,7932924197298468274200),(1573,120410617364555),(1575,8486430102296889712670),(1576,1040418382992457758),(1577,1657386792259280913),(1581,98967590625448),(1586,927840490828922958),(1587,1035941176207327271),(1588,981870484633411611),(1590,9187564043226314096808),(1591,1139547611231748280),(1594,963853886832238615),(1595,711654509138894875),(1598,7896044219949998620695),(1599,963870386016215063),(1600,8486186851288941322263),(1601,481935191867383825),(1602,1035926881885814886),(1603,1117019163639873575),(1607,11437373169657520111647),(1608,50180385245267462592221979176201240582),(1609,968389380619190406),(1610,1288077327485624345),(1611,1139544311555645621),(1612,1441222253529718809),(1613,11437247068317056942099),(1614,16644964481),(1618,21475827767),(1619,208915598770236),(1624,13893156879),(1625,1085466478256726161),(1626,1914089222441812010),(1629,129207314800775),(1630,120410415939723),(1632,136905573703833),(1635,238052656504888),(1636,1116992772810154000),(1637,1085496716705767594),(1639,136905372786805),(1640,940909694381531065008520003644),(1642,8966135553199758000274),(1644,8855419025868774957083),(1645,139104396042416),(1648,139104933011625),(1652,14942159955973921456143),(1653,166030215585830),(1654,950361788171845811),(1655,139104396075184),(1656,1121523862443753616),(1660,157788307652637),(1664,1360120626530181134),(1665,136905372786872),(1666,8043744286519219970071),(1668,134702188298408),(1671,136905506594969),(1673,1117005969499996217),(1674,1080962878159519856),(1675,122407096840672632358789126),(1676,113813011087375),(1677,98967926169768),(1678,128105185681579),(1679,13208386729564038815799),(1684,139104932520117),(1685,1080992565912535083),(1686,86447494243346119557873678),(1687,927843788423381007),(1688,1094503917571096749),(1691,9298240005716868702286),(1694,8670987648569691291786),(1696,9335137998015013798060),(1697,9298140900131283918875),(1700,1135035761441079339),(1703,71032730817082908377956486),(1705,1117005966950203407),(1706,21475762232),(1707,130304208887976),(1708,127556838817863),(1712,86446239720617425618026527),(1713,86447494243330726261031036),(1714,157787099717646),(1715,8486484144393913065499),(1717,981871590654828571),(1720,129206508986507),(1723,203417369329699),(1724,175930451370025),(1725,9335169526511208923336),(1726,76473708765689471985008826),(1727,74962367019223544285446278),(1728,74962293200719308108980422),(1731,120410416398475),(1734,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec30c83cb0525 0x19e40778a9906da 0x17fc301808f1222 0x33408a808b0312) (w 0x1ed41e683d10842 0x7b41aa88370ffa 0xd8c2d6832d0292 0x2c026845f15c6)) (q (w 0x336464e801f11ca 0x119c2e984530582 0x29a4424408f8042 0x1a6c36f855308fa) (w 0xb0466c808f023e 0x52423381ed08c6 0x15b45728489045a 0x2b8c1b185a70b7a))) (q (q (w 0x117c229800b009a 0x327400f85d311ca 0x7ac27f408f8042 0x21240398225052e) (w 0x19e436f855308fa 0x1a8434e869b0c5a 0x10ac076414d8e5e 0x119c0f381ed029a)) (q (w 0x2b94244822d0292 0x169c2de856d065a 0x2c0268ae306c6 0x7c472845f08a6) (w 0x174c047817f193a 0xf3422140ed8042 0x7e00f808f01da 0x582047c5bd02a9)))) (q (q (q (w 0xf4c1e683090886 0x526184816081db 0x23a0a6c1d50181 0x842c8891d0b4a) (w 0x2f6c00b89c6811f 0x230c18584af0066 0x354a0a8c02102fa 0x18ec33c82970ba2)) (q (w 0xcc5ed80170512 0x8dc0d6806113f2 0x121c029856b06e2 0x5f40bf846702a2) (w 0x23944ce80570662 0x7c010804d1246 0x77c05c800b086a 0x54600f83cd01da))) (q (q (w 0x119c28e81ad0181 0x3b40ef802102a2 0x114c23540c1803e 0xc2c04740ed8042) (w 0x5f447284d30b4e 0x7c06080ed0042 0x30602085d4811f 0x8400f891b1789)) (q (w 0x3b648d801f0a7e 0x8ba0a8c021003e 0x14fc2a186c909ae 0x11f427385030b86) (w 0x2654010817f003e 0x23c1b881590d3a 0xa2c19684a882ab 0xcc5ed801702c6))))) (q (q (q (q (w 0x132c57289230616 0x18fc347815500ae 0xdc40ac86a10d36 0x239455080530916) (w 0x7c0be808f0016 0x54423585490042 0x1a7c0a681668067 0xdc423e85530dc6)) (q (w 0x12542448abf00a6 0x1524231808f0016 0x5442358021003e 0x23920a6c0330ada) (w 0x6b62de8155933a 0x7c0a8814d00ae 0x8422980330042 0x11ac37887128067))) (q (q (w 0x840d6845308be 0xc2403081f5011e 0x54400f80330172 0x147457a8cee829b) (w 0x5344f481bc835b 0x5c403081ad00a6 0x8400f800b0612 0x5360a880330172)) (q (w 0x544233845309dd 0xc240a880610042 0x58c185801680c3 0xcc424d86b70d22) (w 0x2afc026847b1246 0x230c2298463095e 0x2e40a6805700c2 0x5f4047800b0066)))) (q (q (q (w 0x5e010801f02a2 0xce2298aa111c9 0xf02030c1230ee9 0x2394235804d1542) (w 0x2464005845308ce 0x23e010801f002e 0x34c08481830345 0x15a05cc0af17e2)) (q (w 0x2c14257847b15ae 0x147401988c3157e 0x180435984630016 0x248c229846b0172) (w 0x2464010801f011e 0x237c0d14033802e 0x17fc488803300a6 0x114c233846b0172))) (q (q (w 0x248c01080171232 0x5c48c807f011e 0xce26a8bb2802f 0x24945268b250915) (w 0x3b400b405389aa 0x8200bc021003e 0xa9400581d70c2e 0x14a4537400b802e)) (q (w 0x7e03780b2802f 0x47a010c39b1469 0x2c166405787a6 0x2e61e98162811f) (w 0x142076c00b0c41 0x8d43f141098016 0xbac076414d8af2 0x164229802a82a3)))))) (q (q (q (q (q (w 0x1664c7851d09ee 0x22a0d1c0d11819 0x5920d6c07512ce 0xec20dec42d01a6) (w 0x75e48881d58016 0xeca0f0c6dd03a9 0x2c47941e58016 0x58a0f6c24103cf)) (q (w 0x18fc1d7422d8d22 0x8d6005842e8463 0xec212ac69103c9 0x2c2eb42898aae) (w 0xb0633c83c4854b 0x3ba163c3090f09 0x2c18b430f86d6 0x1e142fe80b28667))) (q (q (w 0xb1e16381608687 0x22c1b2c90503c9 0x259c15385dc86db 0xf2e36383ae8783) (w 0x1d1a1e7c0bb0349 0x199c2d643d18302 0x26541e243d58b4e 0xbf417c83c0880b)) (q (w 0x48c252841502ae 0xf063a381810ece 0x1a1a212c3090bf9 0x109418487850346) (w 0x1f2c0dc80d50016 0x109e005847e8347 0x20820d1c1a30f96 0xaa41e8442b82d2)))) (q (q (q (w 0xce40ab83d18ece 0x110e005842f8f96 0xeec1de837d17e5 0x55c15483c088d7) (w 0x1f2c3fa87a3102e 0xf0600581490f0a 0x20542358bb90855 0x1fc03a88030782)) (q (w 0x68c40c87cb00ca 0x110c41181490f0a 0xea415482328347 0xf063c287cb0e8e) (w 0x1e8c40b81a30795 0x2c0a487850fea 0x68c2fe83ca8347 0x205c0a487850016))) (q (q (w 0x55a0d1c7f50f46 0x68c15083cb8ba6 0x110e09184148347 0x21ea23cc1ab0a55) (w 0x131a254c59b11fe 0x133446144d78502 0x170c18183050f4a 0x12bc43d44d98a3a)) (q (w 0x14fc41088ff09df 0x13642b68a6f09ff 0x147406a84890016 0x13660d1881d0916) (w 0x13fa277c4ef0a7d 0x15b400587a50b22 0x68c40e851d0b86 0x145606a87a50606))))) (q (q (q (q (w 0x25621a1c11b0685 0x149e41182ab1692 0x149c41086e519a1 0x2c41184890a06) (w 0x255c681452785d6 0x20842a08a8f07b6 0x14ac15586208a57 0x2c24482eb0a4e)) (q (w 0x14ae0b487ca8a4f 0x35417483090685 0x13c44ab85408687 0x155411b834303f6) (w 0xccc32888670e12 0x149c245847b103e 0x208468180d50f96 0x207424484d90a56))) (q (q (w 0xf6c50643438346 0x68c40e84890686 0xa84667852b1042 0x207429588211a06) (w 0xf021a1c4890346 0x16b416283090bfa 0x12240d1881d0992 0xf061a1800b01aa)) (q (w 0x32942a282f50ca9 0xf0441088ff1692 0x68c40e87cb045e 0x6ac0d4800b09b2) (w 0x10bc41142f58686 0xbd617a800b09b2 0xc5418b830107a1 0x9ec51343178f96)))) (q (q (q (w 0x145213dc4c90b5a 0x33bc46181fb03c6 0x68c40e80d5131e 0x2d2425441e385ea) (w 0x1cc36382c68687 0x205c163c42f0e4a 0x78c41187f50f46 0x16ba0f1c803075e)) (q (w 0xf062c889a50a7a 0x6bc40c8929094d 0x1c94039822708fe 0x208415083c107b6) (w 0x18b440e816902ae 0x152c27343c1875e 0x240440a8371153a 0x24a426588210952))) (q (q (w 0x12bc2818d1f1032 0x3541e085450a86 0x207c0d1881d0f96 0x2654449881b05ea) (w 0x78e40181e3078a 0xebc0f182c71045 0x1fd43d188171006 0x6a42cb80ca83c7)) (q (w 0x5a42178821045e 0x151429f82190f96 0xca441181a3103a 0x13840d1881d0a5e) (w 0x5a430b88208197 0x68c40e87cb0196 0x17f414285f68197 0x18540a48a7b16d6))))))) (q (q (q (q (q (q (w 0xaa415385dd0e8e 0x55c21782ff05f6 0x1f2c3d188170bae 0x208c17a80d505a2) (w 0x18b40d1881d1186 0x10ac065881b075e 0x18442e140cb8f96 0x526277856d1692)) (q (w 0x52429e8cdb0685 0x133425780d511fe 0x207406584c91042 0x32c423f41498346) (w 0x224c24f832d0f96 0x32c25781e3078a 0x52440c87cb0372 0x135463740cb8016))) (q (q (w 0x68c40e82a111fe 0x8c414341498196 0x17d42b684fe83c7 0x2074182852916c2) (w 0x35400580cb0346 0x160c47f81568433 0xfc2117c00b0196 0x2ee1ff84490176)) (q (w 0x80c004845307e1 0x159c1ff80bb05d2 0x170c28e80cb0432 0x68c40e80d5045e) (w 0x8be00581568407 0x80c12787a50292 0x32e10c80cb01aa 0xc0c3d281490c41)))) (q (q (q (w 0xbac005821901aa 0x186c31840cb8196 0x1274052824b0902 0x5260dc82870516) (w 0x80e00586db1409 0x1acc2cf857d0291 0x20820a4c6f30bce 0x1b5c05942198a56)) (q (w 0xc5c212847e8463 0x32c411800b0f96 0x19440d1892901aa 0x32e10c800b00a2) (w 0x5a40ab852d1041 0x32e00580cb0f96 0x1e4a06ac00b075d 0xe6c1db41a3922e))) (q (q (w 0x440f889628433 0x105405982dd0086 0xec446c83b3120a 0x92e3288a8c83e3) (w 0x742163c2f10549 0x15bc21e42f58016 0x7408b8038862f 0x12ac1de81db0136)) (q (w 0x133c19e85ad06d2 0x3e407e8670803b 0x26e20284ec8073 0x1d8207cc2ab0fdd) (w 0x3f63ac87690e16 0x45e41581310fd5 0x7d404dc00b0135 0x83e005820e83b7))))) (q (q (q (q (w 0x1eda1a1c2410825 0x172c1d9436991b6 0xf060058474876f 0x119c42c43d18372) (w 0x175c3f6893305e6 0xbb40cf43db8016 0x104e36b88a8880b 0x462212c38516e5)) (q (w 0x34411940b18162 0x1fc14b41198552 0x10be1628bc88857 0x1c62224c2a90515) (w 0x35a253c78f1642 0xcc405c40d78016 0x1cac18084a28173 0x12a600588470eda))) (q (q (w 0xfd62d5840107e9 0x100601889270855 0x2ca255c07f0f15 0xa4a26cc1311aca) (w 0xd7436a42938786 0xafc2c385a886bb 0xda61b48372857f 0xb60e5802d14b5)) (q (w 0x4061f783e90201 0x3a20e5c6ab0c71 0x160c2b140e981e2 0x4460fd811089ff) (w 0x193228ac5d30629 0x17446bc45278ba6 0xc9e1938b908a57 0xb5a1f2c32507c9)))) (q (q (q (w 0x2f421042d78b96 0x72e00181ca8a5f 0xc52277c5d109dd 0x219c32883158016) (w 0x2d42974535815e 0xc5e2e483168a5f 0x14f603788710165 0x269a0d6c1ad0165)) (q (w 0x2de209bc1370082 0x1df22a0c3050606 0xc5fd454b8556 0x155e60f8c1b068e) (w 0x159a2bcc0730e5d 0x1a64059432f865e 0x347429f411f823e 0x14fe034851f0a86))) (q (q (w 0x165e3a082b90fdd 0x1e0c40281310fbd 0x10fc5d180b28b4b 0xfb412c856a887f) (w 0x17062a5879287db 0x214a07cc0f90f89 0x78a2e8c7d50556 0x78e3a6873f0372)) (q (w 0x17a63c7807f1019 0x1fc205fc0eb017d 0x17de49687610602 0xe241f88bd30161) (w 0x355c28040b1870a 0x2c1a144f789ee 0x289c00e8bca8687 0xe4a2fdc4c91682)))))) (q (q (q (q (q (w 0x1e4a1c9c4f70b0e 0x31222fec7390572 0x297c4de40fb81f6 0x7d44b746118676) (w 0x1e5230cc00b00ca 0xe6c4dc461b88ce 0x109a313c3bb077a 0x68a315c78b00ca)) (q (w 0x17dc30c41a383be 0x77e3c683070efe 0x1e3c61f890303a9 0x2fa43ac88e50f2a) (w 0x1b3c520826e8c33 0x12c30c82bf0992 0x1d6418084a48c6f 0x2fa431b8b3b0f1e))) (q (q (w 0x1d6231bc8e50f2a 0x1e4c31dc79514a2 0x23645f786d88c7b 0x1e543ac878703aa) (w 0x18dc31e87910096 0x18de4e188e517d2 0x17042dc856d0b51 0x75407689030542)) (q (w 0x1e542e683010c32 0x18dc5f4875911ca 0x2a043c6404b8096 0x1e3c2e58be90eb2) (w 0x1e4a2d4c8e50f2a 0x23943ca879114a2 0x17365f487590096 0x1d6447283010f29)))) (q (q (q (w 0xa04188461997d2 0x11ec0f585590446 0x5641b58ab509fa 0x1b7431686510efa) (w 0x270c3c383b11222 0x16ec2818791075e 0x16a402886fd0c32 0x1e3c2e586370096)) (q (w 0x10821d8c8e50f2a 0x153c06585ab1832 0x15b41d883cd07a6 0x18fc2e686190b72) (w 0x1e1c02883af0dfa 0x12c3c8877d1386 0x1e543c785cb0c6e 0x11043c843b191ca))) (q (q (w 0xec40258b3b0f26 0x101a025c8e50f2a 0xc0402543b187a6 0x2fa43ac88e50f2a) (w 0x1e4c5f4863a8097 0x2aba203c79111ca 0xc042a7c00b0ada 0x23943ca8be90eb2)) (q (w 0xebc32d85ee8b77 0x101c00585bb0b9b 0x2fa43ac88e50f2a 0x1e541508202880f) (w 0x80e5f4875911ca 0x1354195841704dd 0x16ac2d685850b0e 0x2ac2101c4070406))))) (q (q (q (q (w 0x1d643ca85ab0ada 0x152447281a317d2 0x18ac3be4417880e 0x1c4c026862703be) (w 0x121c4f5841708ee 0x23943ca89c30406 0x101c0258be90eb2 0x1d6453e879483bf)) (q (w 0x101c2a481a317d2 0x12c0ef89bf0a06 0x15240d186e511ca 0x12720d1c40711ca) (w 0x12c423d877d0372 0x1e4c339877f060e 0x270c3c389cf0296 0x12c3c58be90eb2))) (q (q (w 0x1e3c2e583c51126 0x16ec0d188e50f2a 0x12e0d185a9080e 0x52e3e9898b1099) (w 0x1bfa0efc1d702b1 0x2c1e242038016 0x356220bc893080f 0x25c14984af005e)) (q (w 0x25342f9867918a6 0x31dc3b0402f8786 0x25e63487e30246 0x22fa23bc2f10ec9) (w 0x33840da458783ea 0x16a600586c6836b 0x16ee3da88370ffa 0x2054417888d0e91)))) (q (q (q (w 0x14542e845cb8016 0x14e2189c00b0626 0x10b439c45ef8786 0x1f84471442d8f26) (w 0x61c39946199132 0x152459e46278eaa 0xa9c67585dc8c57 0x1dc06746378546)) (q (w 0x37c64d463b83e6 0xe541cc84e68c7b 0x74c0e7849c8c8f 0xd045fd8b028c93) (w 0x11f43f3464b890a 0x18243e9464d8fd2 0x19560fa860c8c13 0x2ca160c00b0581))) (q (q (w 0x1a5a32cc11b06ca 0x2b7c55f465d8016 0x5fc39546678a3a 0x19ce03f80730f16) (w 0x5fc3a681190f15 0x19cc017872b030e 0x269c3c541198ba6 0x19419d80930196)) (q (w 0x464404827513de 0xc1c4a541198fa2 0x219c08c85d38166 0xb5c3288657107e) (w 0x1db442383010a4e 0x274678467f8f16 0x17413a85450a42 0x19fc4208b9d09a6)))))))) (q (q (q (q (q (q (q (w 0x162c16b88408cff 0x1a0e4238275107e 0x1a0c03281730cfd 0xc0422889c3089e) (w 0x11543b68453108e 0x5fc2e9878a8cff 0x219c01781190e56 0xb5c3288657107e)) (q (w 0x1db442383010a4e 0x202422a84530ce6 0x21a017c9c30cfe 0xc04017884109a6) (w 0x11544e188470eda 0x12bc431402f88a6 0x4660988166810f 0x1cc416bc06f0d8d))) (q (q (w 0x1db22e9c7ff0f22 0x205a32bc8470602 0x1234412883916fa 0x1bc3c746738926) (w 0x7ac23a467f8e5e 0x1a0e16b83ae88eb 0x1e3c08b89f70ea1 0x8fc1be8a34822f)) (q (w 0x27ba11fcbaf099e 0x296411f848b0696 0x10240108a78847f 0x8611f834b038e) (w 0x2fa42018a370311 0xc2c5cc80830656 0x296426780210916 0xb2010c34b175e)))) (q (q (q (w 0x3c4010829f0382 0xe6c236402d8586 0x13fc5c68a350306 0xb42ae82ad04be) (w 0x8400282c30b56 0x25c0c2859c8043 0x2c0f28415120a 0x1e546a189f6805b)) (q (w 0x119c07e40f18eae 0x175c1788a3506d6 0x241434f83dd01e2 0x840b0800b03ca) (w 0x31f4016877e8383 0x363418580210382 0xc5422985f68043 0xb600586db08aa))) (q (q (w 0x1b4a010c3070042 0xd2407941c18046 0xe245b884fc81e7 0xd9c0f484de847f) (w 0x303c20d8c0483d3 0x1c5bc8c4284bf 0xab61a38618853f 0xcbc2d54347809a)) (q (w 0xcbe1f185850842 0x332c1bf82390401 0x9e26a80268693 0x33521b3cb810839) (w 0x109469e424d849a 0xb344ca8622884b 0xc1c1ed42cd878a 0xad40ab43c58fae))))) (q (q (q (q (w 0x8bc15483c482af 0x42432842b58ea6 0xf6e0c382b4878b 0x1ee41ed817d0ba5) (w 0xad400583af1072 0xde01b8094856b 0x17740d6811d0ba9 0x29c0b34095854e)) (q (w 0xecc34f812b082a 0xe661cc8518835b 0x23ca1edc00b117d 0x2c20a862105aa) (w 0x1576192877a8a33 0x1c5209bc1370115 0x2f6c0f1459d830a 0xad450e8565046e))) (q (q (w 0x1d542e4856d0ade 0x1a0c39c41e3890e 0x1d2c3a1873b02f2 0xc0439b81850e2a) (w 0x78c02886fd0b72 0x78e3ab87550b92 0x99407084b91921 0xa2c2cf85b9014a)) (q (w 0x18fc37786fd1162 0x1cec1d780510c5a 0x6e42e4874b0e86 0x1d5c1848bdb0e72) (w 0x1463aa83070e7e 0x2942ef82ff0bad 0x524458828b0972 0x2f6c1d781d10c7e)))) (q (q (q (w 0x6e4028856f0afa 0x1d5c2e4874b0e76 0x1cfc27082d10eaa 0x1463a681e3060e) (w 0x5265e086110e79 0xbcc3aa85c90bad 0x14602887410eae 0xc20e8c1710e71)) (q (w 0x27a4066874519f2 0x74402684550e6e 0x16b402682a113d2 0x1d5c02d84d3167a) (w 0x52459e41d180a2 0x12e6042818883c7 0x15f600584030b99 0x12e4044847f07f9))) (q (q (w 0xe6c1dd8065013a 0x1cdc2be832b09ca 0x2c0f189c317d2 0x1d3402881d11132) (w 0x21741a340518eae 0x270c265829a813b 0x10741ff809d15c6 0x2cec5288754813b)) (q (w 0x270c39b8347056a 0x1d5c04e834117d2 0x114c1a3405180a2 0x13444c8148813b) (w 0x52602888e508a6 0x5c439c800b0885 0x119c39b8749019a 0x12da0e8c05108a6)))))) (q (q (q (q (q (w 0x191c10482670ae2 0x126c27385590eaa 0x265436f85a7075a 0x1a6c2b686791126) (w 0x5641e38a130d3a 0xdc40e88421079a 0x1d14550874f08fa 0x2b8c5b7832d06c6)) (q (w 0x1d3415a87430e76 0x144229874911ca 0x566028845f0292 0x23920e8c45300a1) (w 0x7440ac805115ca 0xb1c39b40518292 0x1d041ee875708ce 0x24920acc3090293))) (q (q (w 0x12943a841d18d0a 0xc8c62341e380a2 0xf341db816f0d3e 0x26b4183841d01fe) (w 0x1d24026833b1782 0x1443a8845517d2 0x1cdc3ab814902b2 0x99e3ab81e30602)) (q (w 0x6ec0cf812f1531 0x18b403f82270366 0x1d141db83af0d3e 0xad40318b6f0e9a) (w 0x2fa43a4835504ce 0xbfc17d873708aa 0x1cec3ab81e30602 0x1443a8874b0e86)))) (q (q (q (w 0x1460ac87390016 0x1054008869f1531 0x2dbc3a285c70766 0x2c3a5873b056a) (w 0x1d2409188e506aa 0x1cdc0ac873908a6 0x2eea031c05108ce 0x26b418380ff02de)) (q (w 0x114c031804d1782 0x5240ac805111ca 0x18e0eb89e680a3 0xcaa0a4c4090569) (w 0x17c15a4159865e 0x5be60382b480bf 0x75e3a880d90fa9 0x142083c453020d))) (q (q (w 0x78e1d4805181a2 0x1662133c32d0a35 0x15ac15a429b8246 0xf3423d85510647) (w 0xdc6451801e868f 0xad21d6c6df0c1d 0x231415a43af960a 0xede0288c748767)) (q (w 0x41a1e3cb9f0569 0x22942eb410788c6 0xa7a1fec00b0fd6 0x8c2165c6cf0596) (w 0x1f7a118c00b00fe 0xc42204c81307ba 0x2c7c42443118016 0x2c288843c882b))))) (q (q (q (q (w 0x11fe2bc880c8887 0x16b224dc90b0569 0xfa415a44b9969e 0x93e12782b487d3) (w 0xad2128c2510569 0x158c15a44e58aca 0x15462b382b48a23 0xad2242c4850569)) (q (w 0x15242454563915e 0x9762a4825c8917 0x16822b2c5830569 0x2c2cf45678016) (w 0xf8e1f182b48ad7 0xad21f3c3e70569 0x2c29c43ef87de 0x14de00585368a73))) (q (q (w 0x16e22b8c00b0b6d 0x161415a45798016 0x96612c82b48afb 0x14ea12bc2570569) (w 0x2c119453b8016 0x12262a484888467 0xad22c1c9ed0569 0x1524571458595da)) (q (w 0x167e57882b48b33 0xad22d0c87d0569 0x28ec15a45b793d6 0x106600584188b73) (w 0x2cea2e4cb8f0569 0x2e8415a45cd8a92 0x175e57782b48ba7 0xad22efc54915c9)))) (q (q (q (w 0x2cbc15a462190ba 0x191e38982b48c47 0xad2343cb8b0569 0x2e4c15a468b962a) (w 0x1a4e2a48b6e8d1b 0xad234bc00b0e21 0x2c4b746999786 0x1a7660482b48d37)) (q (w 0x3032092c1250569 0x2adc15a46a18016 0x1aae5de82b48d4f 0xa7235cc00b1825) (w 0x242415a429d8016 0x1b2654582b48d8f 0xd82369cc370569 0x17d415a43618a92))) (q (q (w 0x1b5657982b48beb 0x16521efc54907bd 0x2c21e45958a92 0x1b5e5af82b4887b) (w 0x111236ccc050569 0x2c64c44458016 0x1b864f482b48db7 0xad2371cc970569)) (q (w 0x10e415a46138c26 0x10de21b82b48873 0xad2372ca530569 0x2c0ce46f199aa) (w 0x1bfe5ee82b4833b 0x5b2238c00b08e1 0x2c251416d8016 0x1c1e005890c8947))))))) (q (q (q (q (q (q (w 0x13ea384cd310569 0x2c2d144fb8016 0xc9e19382b48b47 0xad2385cb5b0569) (w 0x15246be45898b12 0x171600585c48e23 0x14c2389cd7f0569 0x13415a45318016)) (q (w 0x33e00580ce809b 0xad22e7c00b0b9d 0x2c0ad403d807a 0x3600682b482b7) (w 0xad227fc4ff0569 0x53c15a4725924a 0x1cc62a48bbe829f 0x7c237dc00b0df5))) (q (q (w 0x102c15a41f18016 0x171e00585c68817 0xfd215fc2bf0569 0x2c25343f58a92) (w 0xa260058288894f 0x14f2080c1010569 0x2e3415a453d8016 0xfce2a483f28e7b)) (q (w 0x17ba0dac1b50569 0x2c37645ef8016 0x104e00584128ddb 0xec23a3cce10569) (w 0xfb415a43b18016 0x52e005814a87db 0x18ea1c9c3930569 0x2c0ab463b8016)))) (q (q (q (w 0x1a0e005868282af 0xad2325c64b0569 0x2c2c3424d849a 0x15262a486728b0f) (w 0x11d212fc25f0569 0xcbc15a44758016 0x19ce5b182b4865f 0xb3216bc00b05ad)) (q (w 0x2c0d642cd8016 0x5ae0b582b4835b 0xad204ec09d0569 0x2c5a141d183a2) (w 0x5660ac82b48017 0xad2165c2cb0569 0x22943f542b59a1e 0x1d4e17880ec8e97))) (q (q (w 0x3b23aec56f0ad5 0x15b42bc47638552 0x1dce5ed822e8ecf 0x1dee203847d1969) (w 0xafe15f84870dc9 0x1e2c3c6893f1549 0xeac13682888dcb 0x9b606a85ed047a)) (q (w 0x14da1d5c4b10c09 0x1f121aec53906ba 0x14e63f487e71a3e 0x7b2302c6e707f1) (w 0x7b63a887d50552 0x26a3c8c2410dd9 0xa8411747a183d6 0x33460883a88f47))))) (q (q (q (q (w 0x1e5c3e786828f4b 0x5e438e877d0f8e 0x240c2b847a9830a 0x115402647b38ca6) (w 0x1e8e3d185ac8f6f 0xc160d5830507bd 0xa223dccaeb15cd 0x1d4c3ef47c387a6)) (q (w 0xbc427d47cb8eca 0x1b0426b83f889f7 0xa9c30585e50dce 0x3e40a844d78546) (w 0x185c2948361060a 0x13ec3b640f984fe 0x1b426b41519ace 0x63c0f58825131e))) (q (q (w 0x265c16c82ab024e 0x16c429982f10df6 0x196c1208489040a 0x1b7c35980d50bda) (w 0x119c07c815105ea 0x11f43b7406d88a6 0xb6630b8360824f 0x263c155812709ad)) (q (w 0xb64175821301da 0x544036875b0ed6 0x3e417a86b30dbe 0x8142d885330912) (w 0x336a036c45308ce 0x1b400b8361042e 0x1b61508612802f 0x321c113812306e1)))) (q (q (q (w 0x9fc15588c1105e 0x5f466485c100de 0x26741178977030e 0x119c229827f11ca) (w 0xa9417580170bea 0x48c11840178a52 0x5bc05a86e081f3 0x48411840b58d3a)) (q (w 0x1460741278ebe 0x4d609a834282a3 0xf52109c2ef0c1d 0xaac188421780a6) (w 0x8b611681e485b3 0x7e2182c5050ef5 0x60c3ac43438412 0x3a4010842c86c3))) (q (q (w 0x60c36140e98cc6 0x1a3c3ac816501d2 0xf3406682f5058e 0xc1c3bf8785016e) (w 0x35ac005861a81d3 0x4240ad86510dfa 0x35aa1b8c787079a 0x13140ad879508ce)) (q (w 0x1e1c3bc87810f12 0xf563c7846f0862 0xf52216c6110345 0x1dfc1b887930bfa) (w 0x3d41e683070202 0x10b4156878b01f6 0x3a405b8d8d0cc6 0x3d46c3859881eb)))))) (q (q (q (q (q (w 0x3a46c686630836 0x1faa074c3ff016e 0x32c404740f58796 0x8b2074c0e9019a) (w 0xc1c0b0832d079a 0x3a6074841b019a 0x3a405b81c10205 0x4062428c0e81f7)) (q (w 0x2192081c565139d 0x61c04441c19a92 0x2dc1de802301fe 0x8e07d841b01d2) (w 0x2de3c785c10795 0x3ec011841b0395 0x3a6196822c8047 0x1032011c1710045))) (q (q (w 0x6e435040fb888e 0x5c6154822e81ff 0x16d21b8c285045d 0x76a1eac7f501ca) (w 0x76e3ee831f0636 0x10ac20dc3090f01 0xc640f281db0cf6 0xf52216c7f30636)) (q (w 0x7943488781055a 0x10b60ed8309085a 0x8b2218c2ad0fe9 0xc7c4c8444781ca) (w 0xb04215446f863a 0xc7418d8118898b 0x7860f0846e8233 0x11be18d83190989)))) (q (q (q (w 0x10c418e8319088d 0x10c423787f28863 0xcaa20dc41b0863 0x2b6c0d5853f0b6e) (w 0x1fec20d84850f72 0x2524205441b885a 0x121436486f9099a 0xd12205c5210a3a)) (q (w 0x102c0d48b2b0b6e 0x121413f841b0ba6 0xd160f0842d0ff6 0x1e041a283090fb9) (w 0xb0414b43458862 0x102e0f087dc8583 0xc640dc84170941 0xd1420bc7f9063e))) (q (q (w 0x106e2be832a868b 0xc7e18f83191305 0xf5418f82ad0ff1 0x11bc34786b30fe6) (w 0x10b6184878105ea 0x522218c20717ad 0x5fc3904447838a 0x13161d1804c82ff)) (q (w 0xa5c3c0807302fd 0xc7c35b867b0856 0x131405a84850ff2 0x1fec13f831b0632) (w 0x1f740f0842d03b6 0x10b4205417f885a 0x7860be874283b7 0x8b423780d90f02))))) (q (q (q (q (w 0x5fc3fa831d0632 0x1fcc156841682ff 0x3640f0431982fe 0x95418c87f50b6a) (w 0x1fdc34c890083c3 0x1a7c23081191002 0x1fe418f86b71126 0x76c12a83d5055a)) (q (w 0x5fc3f981e10f02 0xd143fe842d0fba 0xf74229880082ff 0x5fc3e383070fba) (w 0x15a43458b7883b7 0x7861c284250472 0x10e44c78d1b19dd 0x163212ac485144a))) (q (q (w 0xc2c3c043198356 0x76c3fb87dd0232 0x1a7c183817f0f8e 0x4660bf87c703ca) (w 0x13dc03489510719 0xc8c36c827705ca 0xc2d081dd0a22 0x71c2428025000a)) (q (w 0x12142db40258292 0xcac23a806882ff 0x940bf83f10c96 0xc0028485035e) (w 0x40608080258292 0xc8a0e3c3bd0719 0x76e0a484850532 0x52424282990b71)))) (q (q (q (w 0x9c41f842778202 0x4040a481db04ee 0x1bcc2e541db8012 0x10fc04b8601023e) (w 0xa5423384290162 0x19436483cd0616 0xe340e381ab0646 0x2d9c100856d04ae)) (q (w 0xc941838647032a 0x121426f81e917f6 0x40401285a103ba 0xc8a058c1db0292) (w 0x133c1c98299135e 0x1b220e3c1dd090a 0x2c414c82550632 0x16840a48485038e))) (q (q (w 0x652058c1db0202 0x11b20cac5b904ae 0x191c18585bd1566 0x1bfc034838d0c32) (w 0x76c0ca80b10936 0x12140a480250202 0x16b42928584804b 0x126c0e182911a12)) (q (w 0x1214034832b1606 0x16f45a985848163 0x2437883f10162 0xd8c1a0838d0c8e) (w 0x1bfc24d832b067a 0x16dc012848500d2 0x13432340b1890a 0x121447385b70b7a))))))))) (q (q (q (q (q (q (q (q (w 0xcf45b24101804a 0x117c2eb8195875e 0x92080c0250202 0x12142db85d7032a) (w 0x70e0bf8a43032b 0x1bc418380090401 0x191c0ec8d091656 0xd8c1a086a70a8a)) (q (w 0x9424283251606 0x65410a84f30202 0x960e1817f0162 0x2c61448acf03cd) (w 0x4063a289f71005 0x5fe05988690665 0x319a0cac5930655 0x121436441c38956))) (q (q (w 0x7663708024838f 0x76e08486510625 0x6341b887cf0b51 0x35406b807f044e) (w 0x77608c840711d2 0x1f4425881870281 0x25341138c8702d2 0xf2c5ed840711d2)) (q (w 0x7a60c38bda8283 0xf2c0a080731992 0x1dc2ea41418822 0x1e3a03bc11900fa) (w 0x5a4429407d8612 0x504138c7d50403 0x9de184874a8283 0xa460668c110195)))) (q (q (q (w 0x4640578b350115 0x7fe0ff898e852b 0xa5c0b380c10d29 0x30608c89650866) (w 0x2c1c014834d0291 0x5140a386708053 0x8342f085168293 0x29c0088397008a)) (q (w 0x244c0778153194e 0x235c2fc89030116 0x464328865310ce 0x59e3a580ec82a7) (w 0xff2106c74b0a61 0x83209dc13b028a 0x1d443c78455021e 0x43e37080f701d6))) (q (q (w 0x8dc48187670aa1 0x3941b983690bfe 0x5f4164420d85ee 0x15442d589f104a2) (w 0xbdc106878f0a9e 0x1154229877110aa 0x43c40e87eb07de 0x117442a410f8faa)) (q (w 0x215417980ec841b 0x9fc3f585d108a6 0x1544179854e84a3 0xa6642a83ef04ae) (w 0x43e3ea810f04a1 0x43c22982990fd5 0x17a41758706821f 0x121427a805505d2))))) (q (q (q (q (w 0xc8c18389a10612 0x113408780050ac6 0x946004813b07de 0xa6623d87a105d1) (w 0xa642df801d04f9 0x121c2a884030656 0xc8c1288849071e 0x11341b5810f0ac6)) (q (w 0x4ec004800513ea 0x1b04261410f87de 0x17a42dd80d484a3 0xa66185827d8f1e) (w 0x5ec3c780e50061 0x1ae43b84031901a 0x11fc4d3878f02ee 0x79432889050062))) (q (q (w 0x1fac14c87d50212 0x75c0f64031903a 0xc440e810f0fd6 0x1154185857a82f7) (w 0x5ec01881e5120a 0x140048c030842 0x34ac2384031817a 0x5ee4d088491082)) (q (w 0x83c10f820d0e95 0x21243f58d2b041b 0x4ec01889a1046e 0x82c1524031817a) (w 0x4dc27582a3012a 0xa3403c80750442 0x2654072886f134e 0x46417a85e7080e)))) (q (q (q (w 0x10d441b87b500fa 0x1f60f2890505a2 0x212403e84211039 0x300c11b80a11342) (w 0x94c3ea80050012 0x2f4018844d06d6 0x394047407d8276 0x2f63c785e9012b)) (q (w 0x207412987d50612 0xc6018807d0a5e 0x1f63c78a970779 0xcf403e4253920a) (w 0x20743ea89051386 0x122c0a8407d8612 0x11341da810f1342 0xc1c3f541518276))) (q (q (w 0x54425681af12d6 0x21242268065076a 0x268420388e90916 0x15e20a8c10f0276) (w 0x21542fb88ed0a9a 0x11ac3f5845708b2 0x75404d86fd11b2 0xdac0a88d2b0212)) (q (w 0xc1c0878849089a 0x5ea0a8c13b1342 0xc1c0a8810f0276 0x54609d844d06d6) (w 0x3940478ac10459 0x2074184878f079a 0x5ee18387d507d6 0x5ee0bd845507f9)))))) (q (q (q (q (q (w 0x904106415182a2 0x43c69581510faa 0x4ec0bd89a11092 0x3ac21041518fd6) (w 0xcb41848252841b 0x1f44208055053a 0xc1c3ea8849103a 0x5ec4d081e502a2)) (q (w 0x1b6a03ec10f0276 0x42432887d505d6 0xa74196841f0ea2 0xc1c60f884100aa) (w 0x2124087848b000a 0x5ec09d81511342 0x324c174425380fa 0x11f404d81eb04a6))) (q (q (w 0xdac03e8c1f1082 0x122c0a88307089a 0x140bd89a11092 0x1f6087813b0012) (w 0xc2418387d5017a 0x33406b40bd903a 0x1e3c05e83eb0842 0x2f603e880d0612)) (q (w 0x35a0a8c47d1091 0x2074406875101a6 0xff203ec78f00fa 0x1f605e807d0306) (w 0xfac00480390841 0x3440f6403980fa 0x5ee3ea878f0ea2 0x5ec05f80c907f9)))) (q (q (q (w 0x2f43f5813b0072 0x1f41f58031021e 0xe6483881c8063 0xc203ec17d0061) (w 0x75c01c40318616 0x1f401881ed019a 0xc608780bd0fd6 0x19440bb82770629)) (q (w 0x3dc0ec40398212 0xc2c0b887d480fb 0xb3a01cc0390ea2 0xf1a05ec6c70daa) (w 0x46434140bf81d6 0x1e3c41b87b50193 0x3ae0c2872f0072 0x1e3c0758cd906d9))) (q (q (w 0x171a07bc0310072 0x1dc4415878f0cfe 0x61c01c803101d6 0xe43c780f7076e) (w 0x1f5418383fc81ef 0x250a075c0eb01ee 0x4642ed40f78232 0x4ee08c85e0821f)) (q (w 0x19820bbc1190bc5 0x4642ea417b8232 0x94e08c85d883db 0x295a097c119025d) (w 0x46425b42778232 0xb3e08c8c908533 0x259a172c11919d1 0x46426842f78232))))) (q (q (q (q (w 0xc6608c87ae8627 0x16a218dc1191a2d 0x4640f8431d8232 0xb5e08c82d683e3) (w 0x4da000c1190001 0x2f3406a41198232 0xaa409bc7d500aa 0xc963288310863f)) (q (w 0x1e3c20e832d0801 0xdac1c3880d0612 0x1b84338844d019a 0xc41f486d30292) (w 0xe043b84149809a 0x40c5f4856d10aa 0x26b41838271139e 0x23221a2c149055a))) (q (q (w 0x8dc20e8323065a 0xbd42f386b3051a 0x8c066884100aa 0xab418387d5068a) (w 0x57404b41498292 0x78e0ae81e2812f 0x12921a2c15d0b45 0x1d6c064434d8bee)) (q (w 0x3221b4c7170ed6 0xdce38f87e50f36 0x1d621c0c3690cba 0xe061c0877f058e) (w 0x1dfc1c7c3dd0f29 0x2cc6808314875f 0x354482865b0c5a 0xcf40e543b583ca)))) (q (q (q (w 0x1940408380878f 0xc2c1838455197a 0xf5609083da8703 0x13e072804f0d45) (w 0xfc63ca85270eb1 0x1f3c200c0c90e39 0x15dc426440b8f2e 0x105e42787d30fd2)) (q (w 0x102a1e3c3c71385 0x107e065808f01ca 0x1df4216c4270f15 0x2141e38081083e) (w 0x26f41c08cbd00ca 0xa32040c3871386 0x7c442740858486 0xd221c0c7c1107a))) (q (q (w 0x3521a4c51f047e 0x125c29b4387863a 0xf1e08483c10da2 0x20c43f8806f0825) (w 0x107e3ca87db060e 0x614219c5f70549 0x9fc20f8735060e 0xadc2ee441f8616)) (q (w 0x2624152822f05fe 0x1d0221cc1090ca2 0x11363ef877f192a 0xa0e222828306d9) (w 0x1116392874709b5 0x13da22cc1ed0bb9 0xcc4160446196f2 0x11ae21d822c8583))))))) (q (q (q (q (q (q (w 0x2caa237c2e5033d 0x94c3344475890a 0x66c0cc86c884a7 0xf8c2be855088ff) (w 0x1076011841c892f 0x16b224dc9ad0676 0x97417444ab855e 0x11fe0d2847e84bb)) (q (w 0x56e1b68b1b02b5 0xdee087866f06f5 0xa72095c12b06d9 0x26a009c013002a) (w 0x1d8a00ac0470092 0x8dc1a3404785e6 0xd1e0dc89a9051a 0x199a256c2ef037d))) (q (q (w 0xf9c39e44b7890a 0x106e1bf841a87cf 0x154c12083d30fc5 0xc433844c38aaa) (w 0x5d60bd8174899b 0x1ea43e68acd0ebd 0x63c0c6822882f7 0x13463d4875e8453)) (q (w 0x137e13282d50631 0x120624081770d59 0xc72275c51d0ae5 0x3543cd87e500fe) (w 0x13d62cb822e89e7 0x13cc27bc1310461 0x10fc0c2872689e7 0x20943d3807f0192)))) (q (q (q (w 0x13ce27981e5120a 0x8ba27dc51d02a9 0xbbc172819f056e 0x29742c38245047a) (w 0x202c06a84130bda 0x1e7c3ef85a51022 0x1446279815d100e 0x145e0328b7f0e01)) (q (w 0x144627d81070a21 0x1d02204c4f30811 0x6f438f851f830e 0x79434887ef0192) (w 0x14be1568160837b 0x6f409885170825 0x244436e85491aee 0xab40b083d303aa))) (q (q (w 0x14462888409037b 0xc5429582ef0809 0xf7442744058276 0xf8c51185888a2f) (w 0x14c6288804c8a57 0x92429fc2e50c65 0x161c06e854d84ca 0x5842e284130dda)) (q (w 0x1f7c3cf827f0a62 0x12dc405815d0b4a 0x72225bc4f30a22 0x39423481610682) (w 0x1f2468987cb0a32 0x72627987df096e 0x32438f824b0a3d 0x99418c44698212))))) (q (q (q (q (w 0xdb40f3806700d6 0x29e2035c0ed011e 0x95408342198432 0xc320e4c5110392) (w 0x7260e4825582ba 0x1c2423044098812 0x12140048389049a 0xcf426585a0849b)) (q (w 0x1c4c12b85b90656 0x296459982ad049a 0x1d02126c485144a 0x11a43f744b78496) (w 0x161a234c7e50f36 0x1f0437681ad0a9a 0xeec1b583dd0262 0x145c13f84d900ca))) (q (q (w 0x724204824d08d2 0x1d220e4c2550a22 0x324393824b030e 0x20bc41287a70212) (w 0xab468241c98392 0x9361bc81ac8497 0xe1a1bcc2f70bb9 0x102611880d702be)) (q (w 0x11a63f2879b0fbe 0x11dc26cc1850185 0x354209865b0a2a 0x11a427b880d02ba) (w 0x119c41844f38392 0x145411882f3012e 0x35432d882b0fc6 0x13ce0e484f3100a)))) (q (q (q (w 0xdcc1e581870b2d 0x72427bc7eb06e7 0xff40c2867e8a23 0x1dd228fc15d0826) (w 0x1536178853188ce 0x1da20dec1bd09e5 0xbcc178883108ce 0x20ac06a865b0a2a)) (q (w 0x72428881bd0a9f 0x1714072852e837b 0xbc4298885a8a5f 0x25f416e42f385e6) (w 0xbcc28a86510c8a 0x147c3f542dd8262 0xdce0e4837305e7 0x18bc37687b108dd))) (q (q (w 0x123c248853688df 0x58406e846f0a3f 0xadc17786d1055a 0xed408485c50566) (w 0x4c416e83cb094a 0x72401282f306e6 0xb76279827f037a 0x1f8a0dfc1f5037d)) (q (w 0x7260e482dd0a9e 0x1f620dec1bd0049 0x3740f842dd8a5e 0x1f4c3af85c505e2) (w 0xadc3e787970f52 0x7c609882ab0566 0x14bc3d487530ebd 0xb74156816103e2)))))) (q (q (q (q (q (w 0x72427981bd0a22 0xaac1258518837b 0x6f43f1882f0f9a 0xed20dec4f30392) (w 0x4ec30f41c98186 0x92e118881083e3 0x6f216ec07f0769 0x61c38b402d805a)) (q (w 0x2ad407d8584837b 0x160a07dc485089e 0x2ddc4e142f3890a 0xa0c37d4373870a) (w 0x424328812105e2 0x6640cd816e8507 0x144607080ae89e7 0xd1228cc18d0445))) (q (q (w 0x24140ae80af09b2 0x1fc260434583ca 0x113c228803c8983 0x4060c38100807b) (w 0xf52227cb191385 0x122438843d585e2 0x1eb40df44d9805a 0xf020dfc83f1066)) (q (w 0xf54298452f84ee 0x14c6244898f03d6 0xb4c27484bf0135 0x179436686eb07f2) (w 0xbd436f82ed05de 0x20ec32482a5097f 0x213423e85330f7a 0x14c417a86b3108a)))) (q (q (q (w 0x266411787ef10b6 0x1fba298c02d03aa 0x4ea2a6c4a50a9a 0x2cc04d8011008a) (w 0x91416a82d306da 0x17940cf86eb07f2 0x79448282ed05de 0x214a16ac2f50dbe)) (q (w 0x14c642d85310a9a 0x20f42fb80c90265 0x153e152854d8f82 0x153a1bfc37f1361) (w 0x114c21f44d989b2 0x582038c18300e2 0x1f8c04b80570676 0x1f7c22988e50432))) (q (q (w 0x60c0c3871f00e2 0x13d40f2869f120a 0x167439b405789b2 0x1c423381bc80e3) (w 0xbc415c83b500de 0x15c298822f00e3 0x9141c04057854a 0x60c3bb81210f76)) (q (w 0xacc15c82b70eae 0x3542f6854d01da 0x14c426c80570fe2 0x14ec105839880af) (w 0x12c415982b711f6 0x86602b84f6837b 0x1d2c3ad876b0379 0x35543a542b388ce))))) (q (q (q (q (w 0x1c4084865108ce 0x15c2988219054a 0x1b440de822e80e3 0x20f442382198212) (w 0x129427088550f82 0x1c442a802d0a62 0x7041e4438180ae 0xc4c28383570462)) (q (w 0x177447d853b0d02 0x42436882b70bca 0x1f0441e80d50c5a 0xbb400d884f10aa) (w 0xeac11787f105de 0x211c427847d1492 0x129442a82f50d66 0x1c442a8ad90702))) (q (q (w 0x6e02b8531005a 0x110202bc3dd0fdd 0x16c427a81830bee 0x15c35e801b00ae) (w 0x1ecc188401b8036 0x15c4286860a80e3 0x60c12385f70c62 0x16c42cb82ab056e)) (q (w 0xc5a0e0c79b0fca 0xbfc1fb82990a16 0x70407683510ad6 0x1b7c4c48555015a) (w 0x8d432886ef0dfa 0x1fa4326810905ea 0x7062b7879b0fce 0x8d66a18467012d)))) (q (q (q (w 0x11543bb424788a6 0x8d455e8121048e 0x34bc18783ba8243 0x2cc032869f02ba) (w 0x4843f181e5120a 0x91e490832a846b 0x167c6c0833b1af5 0x126c4724299890e)) (q (w 0x1d52125c24b0627 0x34c3134317830e 0x92c0b0836d0192 0x48442d87bd1076) (w 0xbbc052852e8497 0x161c376807505da 0x202c40380b303ea 0xdb411889051012))) (q (q (w 0x4042b0435783ca 0x1340f28231120a 0x1844195410182ba 0x1a1c6c6852b0e26) (w 0x1caa14cc2990692 0x26fa1c0c74d030e 0x147446183bd06c6 0xf541b4439980ca)) (q (w 0x1cb438a818303ea 0x1bc4659854486d3 0xe4400180090132 0xda46c0855d0776) (w 0x1941cc8487086e 0x241406980b3003e 0xa640b081e506da 0xb400d82550202)))))))) (q (q (q (q (q (q (q (w 0xcec339832a8007 0x19e03384048133 0x2024403879f0379 0x17a411885151aaa) (w 0x424368865102ba 0xd5c27083650166 0x8d41258003005a 0x3344a041018242)) (q (w 0x45c033870c84ab 0x45e0ae87b5106e 0xf2c1c082f10565 0x138408b801f094a) (w 0x4408486d10ca2 0x9540b080dd01a6 0xdb40f289050166 0x11bc24888fa8533))) (q (q (w 0xbb417782b7037e 0xa6408b84a50796 0x4412a816101ba 0x1b44482862d0166) (w 0x79406a836d0ca2 0x6c016827f0212 0x48411a824b0006 0x19cc12341018202)) (q (w 0xf2c0f489f2822f 0x2414059827102d2 0x484001810103ca 0x107c001c24b046a) (w 0x1d5c0c087348203 0x36c068877700ce 0x194408087db0506 0x104c084836d0022)))) (q (q (q (w 0xc41e87c11062 0xe11a81210496 0x61c39a4101957a 0x34c06e875700ce) (w 0x2cc00886e102c2 0xdb43288905019a 0x20f43e0810903ca 0x6c080845310b6)) (q (w 0x1c72001c0030242 0x6c2624067830e 0x15e02b80028203 0x48604b892117d1) (w 0x2bc06689ad17d1 0x48604b812100ca 0x48211ac37f0775 0x13142d281e5120a))) (q (q (w 0x19411a412182ba 0xdb448280cd0166 0xf7409087df03ca 0x6e00d80030202) (w 0x10e2080c183096d 0xbfc152412183da 0x25c0848100846b 0xae40c187488497)) (q (w 0x25c12581310906 0xc084865100ae 0x60c0c38d6080af 0x794482815d18fa) (w 0x6c02b83dd06da 0x13741dd401b8006 0x1fac28288fa80af 0x92429f80b28263))))) (q (q (q (q (w 0x1fbc080809682bb 0x162c02b41018212 0x18c3ef813100af 0x1fa408080b300ca) (w 0x1b443f787e70fc6 0x16c40f289050212 0x6c001802d07ba 0x18e18083148037)) (q (w 0xc2d884550865 0x1d409040038036 0xe54024837a8037 0x12607180c7052e) (w 0x108a063c33b16c9 0x9ec14f40998132 0xb2a071c6cf0a1e 0x163c1954027804e))) (q (q (w 0x18b4114831c8203 0x4c615383328243 0x9da03dc07b0a21 0x33ba094c12d0252) (w 0x4b64c78d410422 0xf2a108c32d0c41 0x87c423406d80da 0x1ec423287c08453)) (q (w 0x2402124c18f0326 0x714003424b8682 0x132c4c68474838b 0x8c601832284ab) (w 0xa0e2b6828884f7 0xcaa12ac48504a9 0xa5e24282f315ee 0x57214cc1930901)))) (q (q (q (w 0xdb448280a504ca 0x5760f286ed0b0e 0x38406d82530669 0x8ec07b40e181ca) (w 0x23c14680790486 0xc62129c2f50bce 0x1e4146828b04c6 0x109a159c0410372)) (q (w 0x107433542b982be 0x2ba165c32b0676 0x181c31f808b0566 0x1f8c05c87de815f) (w 0x2bac4f740b98fce 0xb7a159c9010a3a 0x17b411e826d0876 0xe2c1f9423d81aa))) (q (q (w 0x8320a1c0090286 0xd1c116420d87d6 0x18ec31e829901ce 0x13840dc83311352) (w 0xbd435980d50c7e 0x1b1c67684fe845b 0x1cdc20c874884db 0xf34625809a8533)) (q (w 0xb7e17a86df0ab2 0xc663a080d90171 0xc8e4e184d3140d 0x16aa058c3d30161) (w 0xd0626781018202 0x1d621abc2ad0195 0x5f42e7436588ce 0x1944001879304fe)))))) (q (q (q (q (q (w 0x120a1b4c1690212 0x1604157437b8d12 0xb3a157c5ad0b56 0x39c167437f80f2) (w 0x1834146863d031e 0xe56169838b8372 0xcaa1ccc27f0619 0x10c21e4c69316d2)) (q (w 0x1f9c213860d0086 0x1eb430743d58f36 0xf5412082ef0716 0x129409883cb04d2) (w 0x18fc31681090ca2 0xe2e17a86df01aa 0xf2406585490072 0x9fc24484251436))) (q (q (w 0x1b7c2d8859b09c2 0x155201cc36905ea 0x7c21f5c493091a 0x63c10381f9014a) (w 0xa1c14580430022 0x6e4213860d185a 0xbb40d8860e83e3 0x1eb412082ef185a)) (q (w 0x7c618881f10fce 0x129409882a307a9 0x19443f287eb01ea 0xf5606a862d0212) (w 0xe2c15082af0195 0xfac2cd827f0796 0x1d42157c2f50dbe 0x15461682a902fa)))) (q (q (q (w 0xe41ea8241055e 0x16c4270827f0732 0xe61b480d50c7e 0xa8423383cb02cd) (w 0xe61b480390c26 0x127c14484af1645 0x108c210832d079a 0x35431f828d019a)) (q (w 0x32c0b3c2f50d66 0x211c1c581b9055f 0x9fc1e583dd0542 0xbd436f83eb0b36) (w 0x5e421943cd8482 0xe61cc803907ab 0x204a1f9c3d50731 0x4d2116c847045a))) (q (q (w 0x18f407381ed03e6 0x18dc15081670196 0x20c40dc8c2d051a 0x18b413f87c1108e) (w 0x9041f580d50c7e 0xe5209ac2f50dbe 0x8bc3068269054e 0x35431f862d054a)) (q (w 0xcbe19782ca83e7 0x77e3f183d303bd 0x61c1db84490e81 0x32406a871f0c7e) (w 0x1f943f3877f0372 0xf7409a43958f36 0xe430b839507ef 0xe56244842506d2))))) (q (q (q (q (w 0x1fc4202c3390ec1 0x1a7c02382988833 0x3540f286fd0bda 0x106409a817d0212) (w 0x185c212839502f2 0x11e1b480390912 0x5ac00288bb0b55 0xef423683530afa)) (q (w 0x24c0b981790c52 0xd241978617061a 0xda401c827f008e 0x18ac1f0832a808f) (w 0x18f403b86368127 0x211c0dc82c1185a 0xfac1ee88130f82 0x35431f862d0482))) (q (q (w 0x260a03bc2f50dbe 0x1acc05a847b0422 0x16a05ac27f05ea 0x122402c81358c56) (w 0x61c3b1874080b3 0x189408c871f0602 0x181c072807b1302 0x1e6c0f2869101aa)) (q (w 0x17dc3b1407b886a 0x1dfc0be81790e82 0x15e203dc7f100f6 0xd7c2fb80c10aea) (w 0x36407380df0306 0x2e418c83d30d2e 0x2b14198807b0fc6 0x1f7c02c87f10196)))) (q (q (q (w 0x9fc3cd87e50fce 0x122401c812d0b36 0x1a4433d81090dfa 0xbd435981e50d3e) (w 0x2d9a02cc369008e 0x1dc1b583990286 0x4b413f81350196 0x11c02c84890072)) (q (w 0x4b402c83f706d2 0x16601c83690912 0x1e8a03bc0b50099 0x32c562807b895e) (w 0x1f7c17a86b300ee 0x9fc1b480470fce 0xbc02640b580b2 0xf74116407780ee))) (q (q (w 0x53c05a80770196 0xe41b4827f00b2 0x5a43f74039808e 0xa8c17783ac808f) (w 0xf7425282f5054e 0x1ef441d88530796 0x1384023824102d2 0x1dd202cc039092a)) (q (w 0xdec42d84eb0d72 0x4243288ca50f26 0xe4016827f008e 0x1f412f404780b2) (w 0x166242802903b2 0x11c01c84530049 0x6a412d81c680ef 0x161426583ef1656))))))) (q (q (q (q (w 0x1f624282f3052e 0x1f42c283ef01f5 0x1dc02c802505e6 0x9fc01c802d0852) (w 0xffc1b3402d808e 0x11e2ef832b0b1e 0x2f1a02cc3410b59 0x1b7c261407784f2)) (q (w 0x2c0c472407d85ea 0x1a142d34007800e 0x1e52680070b22 0x1c0d386851655) (w 0x169c2b6807c800f 0x11c06588e5099e 0xe4016800708f6 0x1e231845304fe))) (q (q (w 0x129409882a30425 0xb1414f40478796 0xf5203ecd03176a 0xe4a003c399000e) (w 0x188a05ac1250836 0xe4c1c1832b099e 0x121401282f3149a 0x1c01c802d0173)) (q (w 0xb60a88840800f 0x3dc30582430c09 0x88c10380130073 0x12d428a82a3044e) (w 0x1fac07a81b90962 0x1f9c32685390fd2 0x194413f879b0fca 0x1acc06a862d0212)))) (q (q (q (w 0x30600382f50dbe 0xe2c0dc82a1055d 0x9fc424883f03e2 0xfac31f81090ca2) (w 0xbd406086df0482 0x166c00380d50c5a 0x3660038169109a 0x6dc18d845d12b9)) (q (w 0x24c40988223033e 0x146417682ef0caa 0x3640fa8791041e 0x9fc060824107d6) (w 0x35431681090ca2 0x3062d882f50dbe 0xe9c03283b90fbd 0x2824113832d06d6))) (q (w 0x1fac3f881b91306 0x18b43f3864d0fd2 0x266417a86b301aa 0x366060800703aa) (w 0x9fc42483cd082d 0x30400381090ca2 0xe781b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,16644522015),(3,15772106807),(5,1711543796972363835),(6,8043744285425212391538),(7,1053922586415644778),(9,517972787932028935),(10,58830448975883),(11,139104395567159),(13,309521583516890365430195150854),(14,136904701501641),(15,157232243359761),(16,136903090692231),(17,14161666199),(18,129208120197234),(19,136905372786802),(20,1058472920454586482),(21,119860593516682),(22,8855491124144945102947),(23,136904634490982),(24,131956093378672),(25,136905372278937),(26,1121528813870399670),(27,5517469066296137636783758841577478),(28,276878198151856822903196080689049770859957377495744518),(29,128103306305670),(30,127008291610738),(35,33800793651308889628642019996533431626618634649634),(36,30510028758989411291672900727860142936095195283470),(37,13423067166),(38,119861197521010),(39,3210102802481504575514),(40,968357486459609111),(41,1139547611097522345),(42,1080990366620844071),(43,76171477306278366437564558),(44,1139547610426212536),(45,126458267287752),(46,136905372827849),(47,9335174026812032729202),(48,9150287688078612226075),(49,21475860509),(51,100065826226192),(52,129207784546474),(53,34456525933561299570180113),(54,139104931954801),(56,563013732343971896),(59,139104932954293),(61,2039913),(62,1121528813869957273),(64,14698537099),(65,127007485730951),(66,11437499269896189689875),(67,1612416773058781282),(69,157232243359766),(70,9298240006262598221958),(71,2080555022),(72,86871082917903),(73,5111783787106052186673450977951859),(74,47832447049742),(75,981886983817388059),(76,968387733029568626),(77,58830449360938),(78,139103724822642),(87,130870426294835065087320086),(88,75259875432023017860251670),(89,157232243359758),(90,616565172294882412766738841714),(91,1117024661198323742),(92,136904970133618),(93,14363025563),(94,76472896852210410891444338),(95,118207768846450),(96,9335133491663922421815),(97,113260302041103),(98,7933045807684426907800),(99,8670938105125499658439),(100,54977863344145),(101,14362787926),(103,56628540162062),(106,432),(107,5301854230),(108,8855473085557179367479),(112,193140409412957761349448032266),(113,136905372786833),(115,8855473085557179760695),(116,109407246106646),(117,16107331696),(118,491576),(119,190221619118106),(120,708177872841491411419981119575),(121,118211392774279),(122,131953878057016),(123,32342455257716895141478406),(124,50033080918045),(126,104580127014837963555684380),(127,56628540022806),(128,1139547608614240440),(129,9335174029561080381554),(131,139103926280399),(132,413),(133,12617969311018801094687),(134,708163969013848120577982390350),(135,1787947744971800582),(136,1085496717980688557),(137,1121524415823773900),(139,7933032308978226413682),(143,409872648148041742),(144,238050978553870),(147,6715317447806815748127),(148,255045873415228714428810911771),(149,50029859618835),(150,1139543212648317114),(151,14942272545964605792262),(152,21475287081),(153,138549002207248),(155,8855473083357954768918),(157,1823976541990764550),(160,1117024664419942582),(164,1080982120619196528),(165,1441288235905368170),(166,10552519497145680912406),(167,139104932995186),(169,436943330585811472800078864689168600219663),(170,139104396083431),(171,335897),(172,9187446934790850691186),(173,118203607146522),(174,34458333727990772433936410),(176,14362820694),(177,1540278906820018198),(178,1540279456911474710),(179,616559126115843452928707149862),(180,991287),(182,1116992773749702686),(183,1017933926738837618),(184,450585),(186,289708195437664667596891717671),(187,1841990940500246534),(189,104580126996799920915529759),(191,30788406165518),(197,80273610948643),(202,1121531011081502901),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,111234457600773039487164461),(207,14905419600110310195234),(208,92918531571846),(209,132504574214174),(210,99515601338502),(214,50032745373715),(218,1139547607003398258),(222,61147003124512628533347503399548428322),(223,6125867125758188055376654693204012),(224,614088990132336084321368432698),(225,69520835506141546326319119),(226,1040430481513177223),(228,927828394321076255),(229,113812742324363),(232,139104932913266),(234,416),(235,8855256894083166822423),(237,136355549462588),(238,12214460447),(239,8043618148895813091386),(240,616566986015707275081360531570),(241,819738698756382743),(242,428),(243,30790016974870),(244,136351656845369),(246,1751918947952836614),(249,463925743039504439),(252,10994736881380184383498),(254,1504246261309063182),(255,9335137998015013806219),(256,136355548889143),(257,63228026216474),(262,120410952900755),(263,58827899101234),(267,76473745654669071705620632),(268,307045703918259249557937823778),(271,68723436568618),(276,9298194897142962077738),(279,56),(280,5301854234),(281,30788406132750),(282,1024045),(284,132506923385005),(286,34760565327021164353462314),(287,129758144356491),(291,968390482010407054),(292,138554169499683),(293,1139537714016346311),(294,817072465820229513076147380234),(295,102816485367922),(296,15053047625036465766440),(297,2332742053813523996023376488685590),(298,8892389116447519326322),(299,100617327632498),(300,102816350888050),(302,465521978768795551508016021619),(307,113808983547975),(309,711652309847171095),(310,76473745587089785239273586),(311,810742502202261534),(312,136355549462640),(314,129207314800782),(315,31133529438102815655477258),(317,8338860649461973041266),(318,131955221053552),(321,134697892593714),(324,63779392602162),(328,1040445325590577175),(329,12322933991431280402446),(330,14943150779228225789974),(333,27505128679287941501263894),(334,517972787932479526),(335,9187564043223227007144),(338,60),(342,15503909071),(343,5050775608254090963024653404487718),(345,1139543212648259791),(346,136901345615986),(348,463901000269520919),(349,1035927979517337616),(351,9187564044872695849074),(352,463918595677175822),(355,483357),(357,118211728761036),(358,7637438494102201294870),(359,6125535306748698934758688518455302),(362,168799994745464305431037859481015535550495),(363,1950113616514768913),(364,175929981108279),(365,1121528812594897041),(366,5302083615),(367,66194370739048437453832234),(370,1823976542863245327),(378,420),(379,14351814606019314769930),(386,4612203994514123972650),(391,190229135450138),(392,21475328056),(393,16980304079),(394,2621500),(395,136349173612568),(397,14942272559708702466054),(398,1950113616514768910),(399,72544035498868365399891990),(400,20892801482766),(401,1135044011470176475),(402,27649343544),(403,1121528264047370354),(409,2621496),(410,12027664488512367419398),(411,12027736552154121953286),(412,1024029),(417,10994750418568285085706),(418,113262180163606),(419,886458763679773548575596142614),(420,1085496716705767610),(422,138550948626545),(423,767614100285683726121861111835),(424,563016481593032760),(427,127007486034006),(430,7464223873909382567510261274869794),(432,86871686496284),(434,139098824359964),(436,16644522039),(438,2080587798),(440,3691307031),(441,129208120205519),(443,12175256455500821782538),(444,2028377149487147582856308617043978),(447,50180385232885341673543176344058347535),(448,126450682494992),(451,54977863344142),(455,138549068783646),(460,12483543095),(462,596757829582484924594896044208),(464,1085497266461548689),(468,963870386419859479),(469,108203325485551235583762470),(471,138550948642846),(472,36574286205931623916429337),(473,1139547609016713330),(474,3959676942),(475,83566574952471),(480,344102),(482,321),(483,508966138433789994),(484,5132066196407472397690141375299699),(485,925752),(487,950359037580492934),(488,6912663594),(493,32989308600346),(494,1024059),(495,9335169523759611019379),(497,118211795902578),(498,136355616964813),(499,1121520566727778418),(500,120410953375858),(501,203417369485362),(502,1017931725836279922),(503,120410684416114),(504,11807051201152098902046),(505,16912957495),(506,9187460449436949430387),(508,921139219441970303187357696050),(510,131953878859888),(512,6715263416155823685663),(514,102265051390010),(515,424),(516,54980883267615),(517,100065222246431),(518,119861130453138),(519,1139539913509134509),(520,136353267761230),(521,50031738740750),(522,9150666053128802877545),(523,96723363845204846522581098),(527,138553096331388),(530,1058470171944542394),(531,6912663566),(532,1058472916629209118),(533,1504245711217672223),(534,1035914779405041678),(535,1139547610493132953),(537,16912957596),(542,8389558380),(543,10552519497145680912398),(544,68727597850684),(545,68727262289997),(546,76473745650164371492618354),(547,8671010155020405497970),(550,86445796998760756637524026),(551,1135039612953878747),(556,247603725516224686323537100806),(560,1058456975187476648),(564,113262180384799),(565,3357699275819103510550),(568,517972787932512298),(569,8855491084563197567006),(571,927827290380279867),(572,9335174029561348718773),(575,9298275986130812846194),(578,129208120270962),(579,15705358563),(580,15436898419),(581,15705333875),(587,1121514519010885746),(589,14430101705),(593,32987429388305),(594,925756),(595,111230030553349177599451166),(596,76170812840636257952587798),(597,9187514494833246453944),(598,50180425894266592825299672786744459298),(604,13208990254245236752422),(605,307042983687456028022492430370),(606,8892168412026620747834),(607,4036603680928788265304912132200573380002644002),(608,1135020359754702863),(611,891425031574052344718489354278),(614,1080984316354281584),(616,12214255644),(619,33801217365467661710479232388333880489371964375074),(621,8855486620552029077654),(623,4206132396422405898246),(626,134155586650226),(629,1139543212648358045),(631,1085497260689489976),(633,8080642258478279213170),(637,139104396075239),(639,1139547610090717298),(650,21475762236),(651,138554169442363),(652,20267221027),(653,113812742193227),(655,24696987749),(657,1139539912234213546),(659,175930249977885),(662,16712007737),(666,32987429388302),(667,202317723697256),(670,32987429421073),(672,1139535512979595432),(676,1666451723256750181),(677,819742001720664094),(683,1040455773166624950),(685,86446830160559466014179434),(686,1139547061341700301),(687,23091824771086),(689,842271545871089778),(690,139104933027954),(691,1693419988130136120),(692,136905372393641),(693,1693419988130267192),(700,208915598835772),(702,136905641074802),(703,487304290122605574901487157182466651111458),(705,124259512524914),(707,58827899101210),(708,1139528917520367730),(709,9298244509316563935374),(714,626472622134709627167352127603),(732,124259109585010),(736,1116992773749678110),(740,1121520566459342962),(742,1135044011470151795),(750,14315123789751604543522),(754,15089887040847405711394),(755,3449143),(756,1080977170870697999),(757,463901000269479950),(758,3547451),(759,1657386792527716369),(760,3318025),(761,3481873),(762,1139547610761625714),(763,138550948626493),(765,1121528814138876111),(771,3547423),(772,8634112154473641828406),(774,166033168457770),(775,4125806661722910743014263376384913609589063714),(776,118211393167499),(777,139104932528242),(778,3186987),(779,16980582641),(788,138553096478876),(789,1135044011469906035),(790,3547439),(794,3318087),(796,932353985121222790),(799,3547447),(800,2434136757675242939008448914014232),(803,9003029041347177382002),(804,1612345298024603689),(806,8634112156672665083962),(807,80273610948709),(810,1360145918250672183),(811,1135033560404377661),(812,10402127886),(813,3547457),(815,157232243326993),(818,1035908187906162790),(824,1080944184179867760),(827,7933045807683017572498),(828,3481935),(829,3514703),(831,1080950781652107279),(835,118209782112370),(836,136351656960057),(837,136901480063090),(838,986399381619105906),(840,3514711),(841,981902930159935603),(845,4026875918),(847,3514715),(849,1288077325875011610),(850,1058466323049701515),(852,136902688170168),(853,1121520564580032626),(855,118211795673235),(856,1288061931101593614),(857,3449191),(858,11437526324480443850790),(866,166030081343529),(867,1139547610090455154),(869,15089999657227509891106),(871,136905372786861),(873,120410952753266),(874,1139534962686836850),(875,1121511768487010418),(878,3416435),(879,3449203),(880,120410952876146),(881,1139534963089514610),(882,896339319089276680710371368990),(890,927841589400092687),(891,21475860539),(892,98968060395688),(893,175925820325917),(897,9335137963375833579550),(898,9150638968851158327395),(899,4026843150),(901,1017933924591100018),(903,1657393389933256784),(914,139104932921458),(920,1135041810433212531),(931,139104932405362),(942,13872514559911175979064),(945,4026982425),(947,208923651973180),(953,16644489368),(957,517973337956999210),(968,517972784979566618),(972,819754099772031030),(974,837749804301860922),(977,2040040),(978,8523328107242841112599),(980,12215099446),(981,166031557738513),(987,118211325698162),(991,1035948325181448397),(993,522480784801194034),(1075,3383583),(1081,1288079525166702614),(1087,3383599),(1097,3481959),(1100,14430101639),(1107,13892698183),(1109,166033436925966),(1120,1116992773615460380),(1123,1139543212648317130),(1136,1134987379708313724),(1138,2072776),(1140,3481903),(1141,113813010628679),(1142,11585690271164783878194),(1152,16980336840),(1153,3416445),(1154,3514655),(1160,3416411),(1166,139104932995256),(1173,8486484121853924925523),(1176,1035930179346415677),(1178,1135035759427665981),(1183,8633787858466026315806),(1190,3481969),(1192,127007485706375),(1198,1035947773277192231),(1204,9298275992726473170974),(1206,1117021357562339383),(1211,136349642858551),(1216,12618090908207934595091),(1217,1612345298024710199),(1219,129207784136843),(1223,1139543212648317098),(1226,3481963),(1228,3416427),(1229,8892141388778314014750),(1231,1378133375638200343),(1235,1288077325875011598),(1237,127007486189710),(1238,118211393167510),(1242,29922832695026112912244742),(1243,13892804747),(1247,1117025214578606280),(1249,1794248),(1252,9335174030106943537182),(1255,1121530463741853896),(1256,28521611278),(1273,819734300642762767),(1279,36574249204354882658869273),(1282,175930249510941),(1283,138554640253160),(1284,13356005721448725102666),(1293,1139539913509298381),(1307,136905573720217),(1316,13208413754460270772294),(1331,7302553858654636807934968194465862),(1335,136905372827879),(1338,175929444196377),(1341,11143175551487534530598),(1372,9298240006267967471818),(1384,9150666051479267508390),(1388,9298276032309361516649),(1397,132506990485703),(1403,1085496717980950733),(1408,9298240006267967209642),(1409,127008761258150),(1419,1288079525166702609),(1420,1135039612953878729),(1430,16712106041),(1432,1116991675178483832),(1433,1085496717980852429),(1435,1121523315976560841),(1443,9335110971468507898056),(1445,1139547610493149365),(1448,13208990287230585585702),(1452,129758144053347),(1459,1058470170803519626),(1462,9298240006267967594703),(1466,129207784562827),(1467,127007486197961),(1468,124806650757288),(1469,13208413748962376736809),(1473,13893189647),(1482,129206509478030),(1483,1135039612953886923),(1486,9298280541963685626060),(1498,136904701190297),(1507,139104932528309),(1514,118211392749703),(1517,136351656902713),(1519,136905372278929),(1522,8043600130098720235574),(1524,1638557),(1528,1288079523287638030),(1530,9150404784419448447030),(1531,118211392708743),(1532,539769060099315557196938428422),(1543,1040455772025569414),(1544,127008023109782),(1546,118207903088787),(1549,1040455773166624934),(1552,1058470171944542378),(1556,11031603344631304355874),(1558,11437499272096421175334),(1575,8486430102296889712670),(1576,1040418382992457758),(1581,98967590625448),(1586,927840490828922958),(1587,1035941176207327271),(1590,9187564043226314096808),(1598,7896044219949998620695),(1599,963870386016215063),(1600,8486186851288941322263),(1601,481935191867383825),(1602,1035926881885814886),(1603,1117019163639873575),(1607,11437373169657520111647),(1618,21475827767),(1624,13893156879),(1629,129207314800775),(1632,136905573703833),(1635,238052656504888),(1636,1116992772810154000),(1637,1085496716705767594),(1644,8855419025868774957083),(1665,136905372786872),(1666,8043744286519219970071),(1674,1080962878159519856),(1676,113813011087375),(1679,13208386729564038815799),(1684,139104932520117),(1686,86447494243346119557873678),(1691,9298240005716868702286),(1697,9298140900131283918875),(1700,1135035761441079339),(1703,71032730817082908377956486),(1706,21475762232),(1707,130304208887976),(1713,86447494243330726261031036),(1717,981871590654828571),(1720,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9040fa86550451 0x30406c80e701f7 0x1462060c0d50c5a 0xbfc1ae40d9831e) (w 0x5f43a040e78a0a 0x42432887eb14ea 0x11c42441198732 0x9041f581090ca2)) (q (w 0x18b406c82f50dbe 0xa0c2e1404781aa 0x10428181ed0156 0x22ac2ee835d036e) (w 0x19440988d550446 0x1b7c1f581090da2 0x35431680d905ea 0xbb4175879103ea))) (q (q (w 0x5a4120820f05de 0x10423387708083 0x76c0a5804185e2 0x496084865104fe) (w 0x166c0238041041d 0x30424a85b1024a 0x10608c8241000e 0x6dc18d84551061)) (q (w 0xbbc0988223033e 0x83c476821f05da 0x36428b81f50f22 0x46412083eb0082) (w 0x17b431681090ca2 0x1c17a86df01aa 0x9b413984788083 0x104003827f0d8e)))) (q (q (q (w 0x11c0e88486808f 0xbfc368835c808f 0xf2c25281090546 0x138c0fe40c182d2) (w 0x1eac2f780730786 0xda4020804680e7 0x1832020c3f3000e 0x135c117404783de)) (q (w 0x104299864d0233 0x1f943cd859b0b62 0x11c17a86df0d66 0x1f9c1b480d50c5a) (w 0x31b2092c0070fd2 0x7cc065405380a6 0xfac13f81b902ce 0xa8417a86df0482))) (q (q (w 0x3b42338930826b 0x35431f8c2d0372 0x24740204125824a 0x53c1b481250542) (w 0x85a092c3690082 0x9fc09284c900fa 0x1f61b48041002e 0xa8c092c2a70afd)) (q (w 0x1f9c0dc8047045e 0x1e6c3f287e90c9a 0x35431680410a66 0x50e00382f50d66) (w 0x4d641f8135198d 0x25e1ce809702b5 0x1fc40a1859b0381 0x105a0a1c00700fa))))) (q (q (q (q (w 0x50c07d884f026a 0x18b4084865104fe 0x3ee003807d01aa 0x6141db806b0e3d) (w 0x3ec18885f70306 0x1ae03e81090ca2 0x60c2d585f70ecd 0x1ac15082a90e82)) (q (w 0x1fc408486fd0006 0x5f43bf406b80fa 0x8bc154874100d6 0x1ac32a884e80d7) (w 0x1f442380d50c5a 0x1efc5ce407d800e 0x1ac37b807c81f7 0x942035c1090ca2))) (q (q (w 0x122c01a407d8d96 0x1c035836904fe 0x1ac1b480270082 0x8c22240078082) (w 0x1ae34988e48083 0x4d634486fb0ebd 0x50e31586af0655 0xf2a0a8c21903b5)) (q (w 0x1c3ea877d0d12 0xb1c1b241678006 0xc0b5c77f071e 0x59e0b3830b0007) (w 0x4d20b9c1870e31 0x19443e280030f52 0xc18580070212 0x18b417684ac826b)))) (q (q (q (w 0x5f606a84a50796 0xb1c3af41c1892a 0xfd20ecc7a9038f 0x58412384210d5e) (w 0xa840668203172a 0x20c403283cb06da 0x241469688551a86 0x4d418681e507ba)) (q (w 0x3c20f6c489084a 0x2e5408b81610302 0x19439a80cd0bee 0x20c458b88730a2a) (w 0x24143288d2d10aa 0xe3c0f2810907ba 0xe145bb890081e3 0x77c16380fc822f))) (q (q (w 0x2d9c488836b08ce 0x1ac0b08b7503aa 0x17da07ec489084a 0xb5c152871f030a) (w 0x1f943bf81df81aa 0x3f40f681f18f36 0x3f607e81f1071e 0x66c17584a501d5)) (q (w 0x2f429281cb0bea 0x1d1c0da8363051e 0x28dc39286130206 0xc340108d290aca) (w 0x133205ec0fd026a 0x840408455069a 0x40e05e8135061a 0x72e3f2879b03bd)))))) (q (q (q (q (q (w 0x40c07880bd03e1 0x239205ec0fd017a 0x4d405e80f1803a 0x350c101883081fb) (w 0x3f40f8838f07ba 0x2f41b982ad02c2 0x2f605e8373004a 0xb9400086e907f1)) (q (w 0x9a407ec07900ea 0x75425283870dba 0x193407a879d0142 0x166c003879b0fca) (w 0x4d401084cd017a 0xcaa081c081061a 0xeec1de837d0d52 0xf2c1da82a100ca))) (q (q (w 0xc340408021099a 0x16c4081813508ae 0xbc422e87588207 0x133425281030efe) (w 0x20418681350042 0xf6405285588207 0x1b7413480fd0256 0x1f8c0ea84a5070e)) (q (w 0x1fac3bf864d01ea 0x166c003879b0fca 0x4a207ac0bd026a 0x5741e082ed05de) (w 0x62c32784a503ea 0x1334007879d0cca 0x8400380810e16 0x145a007c487026a)))) (q (q (q (w 0x39a094cd4302ba 0x1b43f840e784d2 0x1fac28a83cb01ce 0x194424a859b0fd2) (w 0x18b406c81090da2 0xeca036c13501aa 0x13920aec25707de 0x2040ae819b0332)) (q (w 0x1dba0aec5650042 0x62e05e855b030a 0x7d423e86c505a9 0x62c0ccc0d50c5a) (w 0xbbc2a480d9037e 0x241431682f105da 0x35425283cb0dba 0x1ac07a81d503ca))) (q (q (w 0x4d42cd80070206 0x4d407885b1017a 0x1cbc0c283fc81e3 0x19c4040882b1906) (w 0x843f580eb1092 0x3ae05e8135061a 0x145c423883d0331 0xf7425283cb0492)) (q (w 0x7c405e81350b36 0x5f207ac0eb01e2 0x36437b851f1a92 0x1944368862d03e2) (w 0x3d424a810901aa 0x2f400380eb01e2 0x8c4d689ce81d7 0x117c24384ff0c8e))))) (q (q (q (q (w 0x8e0ae81070aca 0x2f4075800f0619 0x72c1ee8128801f 0x1c06a862d01b2) (w 0xc3405e80eb0046 0x270a007c00f026a 0x3c609a801d803a 0x3ac00780bd00d9)) (q (w 0x320c09985f680db 0x20c46a4884f07b6 0xf7403640f59a86 0xc3405e802301ea) (w 0x3ac00780f1026a 0x1254081400f80da 0x1de4003838f02fa 0x1e340fa878f0f12))) (q (q (w 0x1b6007877f017a 0x1b7413b82450ab1 0x14241ba823d07a6 0x11c40b081d50782) (w 0x1e2c035893f0ef6 0x1e340fa878f0f12 0x1b43c3877f017a 0x1de40e0406b801e)) (q (w 0x1ac1c7406d8f12 0x7d43c7800700da 0x3c3bf80bd0f1a 0x1ac011838e80d7) (w 0xc3409a800f0efe 0x2ccc0a1400f817a 0x2382011c4890c2e 0x35c45ca81610286)))) (q (q (q (w 0x104c39a80650406 0x20f46a188310192 0x109418680210f82 0x4d4244800f0c2e) (w 0x4d430b800e80d7 0x8bc0cc858680db 0x1f0441e8d43108e 0x48205ec1350b36)) (q (w 0x2e5c1dd80eb80ca 0x4d2078c7e501aa 0x3d6007830d03c2 0xcec0cd827b0845) (w 0x840ac86870c22 0xeea081c135061a 0x185c3154129972e 0x6140a641339386))) (q (q (w 0x35c43ce802318fa 0x324303871f030e 0x843cd87e501aa 0x4d4186800f0266) (w 0x240c328800a8047 0x4d403581d50212 0x2fa420240238046 0x185c3f880f109a6)) (q (w 0x1ae0118135001e 0x185c1ee80bd109d 0x8c09a800f0266 0x185c503402380d6) (w 0x4d401184c90bf6 0x8ac31c4023801e 0x148402e854306a6 0x40c2b4868b001a))))))) (q (q (q (q (q (q (w 0xc34010834901ea 0x25a010c00f026a 0x134c38f8be9097a 0xc3415f80f10192) (w 0xc8c3f187e50f36 0x8c03681350042 0xc8c20f83dd001e 0x4d4186806d0042)) (q (w 0x8c0138023001e 0x12a007c00f026a 0x1b41c740218936 0x1f12007c00f0efe) (w 0x1f12011c00703b2 0x3c0bc8007038e 0x1dfa007c00f0616 0x1d62025c00f08d2))) (q (q (w 0x147c23b82f10812 0xff406c804b094a 0x101c4a688e908aa 0x3c0e4405d801e) (w 0x11dc252406b8096 0x6146b583fd0462 0x174007804b00d6 0x89c24c829280bb)) (q (w 0x6140618719094e 0x1e3c25282f10eb2 0x12c02e878b0f06 0x101c4a688e90cf2) (w 0x176011830b001e 0x30c0c281870e6d 0x3c0ab81cf044e 0x1ae1e5840711d2)))) (q (q (q (w 0x31442fa84c1070d 0xd74281806b0c1e 0xbc417781f505a6 0x147c0be82eb05da) (w 0x36425283cb07ba 0x17424a80070096 0x101c474894d0b36 0x3c0b382f50dbe)) (q (w 0x9f2025c0230616 0x8c025830b001e 0x1f1409387c88097 0x1760c1800f000e) (w 0x174161891d0865 0x17602580030306 0x1f7c30b800b1025 0x1bf4328804b001e))) (q (q (w 0x119c315400b8212 0x12c007805b0f6e 0x16c229862a80d7 0x10fa02dc04b001e) (w 0x2414005807f00d6 0xfa2005c00303ca 0x334210800b00b6 0x2e0078003068a)) (q (w 0x43406481850e45 0x113416e879f100e 0x58400781e5120a 0x12ea005c05d0016) (w 0x12fc1b7820f04c6 0x7d4117864909da 0x8143c6893f0dca 0x14cc2d889c9025a))))) (q (q (q (q (w 0x1de43bf859b0096 0x26643c587830f12 0x3c203889303aa 0xc3bf838f0912) (w 0x53c1d7405b8016 0xc025800b00b6 0x219c15083248017 0x1d7c17886b11a06)) (q (w 0x1c3e287a90dea 0xa7a003c04b001e 0x2d2c2b48a6f0a52 0x2c00385cd0992) (w 0xc013804b0006 0xe0b5804b0016 0xe001830b0045 0xa003c40d09fd))) (q (q (w 0xc1442d400b85a2 0x25b43ae400f908a 0x1f4c426884f082a 0x214a011c1090dde) (w 0x93c001400f801e 0x12e1818002804f 0xa02dc1fb0005 0x51c001405d8ac6)) (q (w 0x1b60a2800280d7 0xa04bc13f0005 0x4e400140bd827a 0x3d6174800281e3) (w 0xa081c00b03f1 0xc24001410d860e 0x4b61738002824f 0xa099c2e10005)))) (q (q (q (w 0xb8c001413584b2 0x4f634680028273 0x267a09fc6ab0005 0x1a9400141438016) (w 0x51e0058a7a828b 0xa0a6c6d70005 0x2c5fc414f8dc6 0x5762a0800282b3)) (q (w 0xa0b0c40f0005 0xfb400141118222 0x6005800082cf 0xa0b5c00b0685) (w 0x524001417983fe 0xe12e80028293 0x3f2057c00b015d 0x18242ac400b8016))) (q (q (w 0x29606d80a5014e 0x18243ed8bf50aa5 0x5f6382884481fb 0x62e3e883050fb5) (w 0x299a0ccc1690ef9 0x6fe17b80e10d76 0x2f605e80f10349 0x11f409480870779)) (q (w 0x1d7c03187da810f 0x6643c940638f52 0x66609184d081e3 0x23c05989a71a0a) (w 0x7060f289050196 0x62e3e9818b0fa9 0x1d620e3c3c500c5 0x1e4c2a58795140a)))))) (q (q (q (q (q (w 0x196c07280628393 0x12aa0e5c0d506da 0x1b841d441cf87d2 0x45406241d9819a) (w 0xfa4370816f039e 0x2cc008836c822b 0x6920e7c1e5120a 0x347a035c06d00d6)) (q (w 0x1f6c423884f15b2 0x9d428f80ea83bf 0x35405b81410da2 0x5443e840eb8212) (w 0xf2c28f8c870556 0x424368822301b2 0x7ac0a8c40711d2 0x78613884e10b62))) (q (q (w 0x4cc1ef82150b29 0x18340e141e183c2 0x5020e1c223044a 0x9320f6c48916da) (w 0x15bc33a82e50886 0x25742f2819f00ea 0xbec28f8225190e 0x3640a8822305fe)) (q (w 0x23a408486d103b6 0x5041d18271080e 0x316c0e681ed016e 0x7b60f584e100b6) (w 0x8c00781690315 0x7840f581ed001f 0x3ae075827083c3 0x9c20f6c2b90165)))) (q (q (q (w 0x54627085b102a2 0xdfa0f6c1ed011d 0xf2c1c382690442 0x2840e6827107d6) (w 0xc0b082370df2 0x63c0ed82eb01ea 0x2dc36e88e902a2 0x78424481d5080e)) (q (w 0x7c60e9853682a3 0x7ce1028503033e 0x28409d859507be 0xe1c001807900ea) (w 0x36417582690a3e 0x42436881db0796 0x2dc138840711d2 0x2c020a8c1e102a2))) (q (q (w 0x7ce28f84f903e6 0x77c28281f101ed 0xb940f98023001e 0xc7400180790142) (w 0x36417582690a3e 0x23a444981db0796 0x101c06a80b70da2 0x5440f084890212)) (q (w 0x8dc07a415184e2 0x786306838083bf 0x7c600180a1059d 0x7840f9c1eb0442) (w 0xbac3288a750262 0x32425283cb04d2 0x36406a831d00f2 0x1b4428f840711d2))))) (q (q (q (q (w 0x260400541f58212 0x1b4429b83c70932 0x101c47482230212 0x9dc06e829483f3) (w 0x88c0fc820b033e 0xf2c134840711d2 0x35418e8075094a 0x7cc08486d10a3e)) (q (w 0x1f343cc80cb039a 0x286c13a81610792 0x1e40fa87d10f92 0x12240ee831d00ca) (w 0x3542d881510b36 0x1b740f28691120a 0x101c47480d903aa 0x12941e5826905d6))) (q (q (w 0x7d608486d10a3e 0x81c0fccc29028d 0x6e4306813103f7 0x13840fa878b0efa) (w 0x101c47480d90ca2 0x147c25283cb04d2 0x7820fac1090da2 0x23a406c80c903d6)) (q (w 0x29d4368851f080e 0x6720f0c1090ca2 0xb3c35f819f0372 0x78400180a10276) (w 0x19440a8859b0262 0x12941e5826905d6 0x35418e807500f2 0x147c20388e901b2)))) (q (q (q (w 0xb7a0f0c1090da2 0xdb43e681eb0152 0x284052812b0006 0x78430487d30016) (w 0x16c40a8859b063a 0x3640ea86dd01aa 0x9a4175840711d2 0x1b4428f84a50796)) (q (w 0x7c2005c1f50212 0x109c09881eb0026 0x1df43c681b90c1a 0x147c0fa800b0f16) (w 0xf2c06c82eb04d2 0x194436888e9094a 0x5aa005c109080e 0xa920b5c2091852))) (q (q (w 0x4ac15181e1859e 0x32c0e680e5191e 0x58441583c91a2a 0x17a403c8a1b04ea) (w 0x23a42f381ed00ca 0x79420382f5120a 0x20dc3da81510912 0x15442087d50f1e)) (q (w 0x11c08c41f18016 0x101c36e88e91126 0x7c4016884903aa 0x1ed441b87d51082) (w 0x5442cd85b10016 0x209c097819e8017 0x2db41b682ff0233 0x18340e18371108e)))))))) (q (q (q (q (q (q (q (w 0x194409884a50782 0xe1c03c83cb0546 0x36408486d10a3e 0x7cc0e1c40711d2) (w 0xbac151838700f2 0xf2c06c81310a3e 0x1b443288489094a 0x18c20388e90212)) (q (w 0x40a0f8c1090ca2 0x177402181f38c2a 0x88c11382ff05f6 0x1e540dc84a50262) (w 0x1de43c4878b0efa 0x101c32888e903e2 0x211a0f8c4e10212 0xa0fac83f01ce))) (q (q (w 0x28616781eb0142 0x1e40fa81b90c1a 0x147c18e82eb0546 0x12941e580d90262) (w 0x424368865101aa 0x1bd20fec40711d2 0x88414e806504ce 0x62c3e983871412)) (q (w 0x1f3c3e887db0c12 0x7544cc81fd0f2e 0xdac68c878283fb 0x282419683a5044e) (w 0x6e449f829d0e1e 0x1e2c3be878d0f2a 0x266436888e903fa 0x7c40ea8109080e)))) (q (q (q (w 0xa8c14341f18b36 0xbfc0a341fd8476 0x6b4087861d054a 0x2e544158ab906d6) (w 0x17a403c807516da 0x215427081ed00ca 0x101c474878f0f6a 0x11c092822e828f)) (q (w 0x51c023c02d1092 0x23a444985e703fa 0x79420382f5120a 0x20dc3ea884100aa) (w 0x122400581f10f6a 0xf7a005c1510b36 0x12244c7851d0266 0x5f426b40558016))) (q (q (w 0xa940b482071076 0x14cc1e8818f045e 0xbd436f84071126 0x4ce0b48844824b) (w 0xa920a8c5b1024a 0x1dec28183df05d6 0x7fe110812083e3 0x77418e8cb10f91)) (q (w 0x7c40ff84a1065a 0x1f3c3e886090fa6 0x224c06a81510f2e 0x7ac0ef4151880e) (w 0x6e40f8828705d6 0x1e4c3c6854b02da 0x179c0a8878b0efa 0x156005805505ea))))) (q (q (q (q (w 0x1caa0b6c0330e99 0x185c02a41df97be 0x5a442d40558016 0x79448281ec83e3) (w 0x123c0c9801a83db 0x108c196849f0942 0x101c44980cd01b6 0xaac14580790372)) (q (w 0xbd42f381b903da 0x32c1558c8e8407 0x6e417a85e70406 0x26d2101c05503e2) (w 0xcb40d684a1046a 0x20bc1dd83bd06d6 0x20440fe81cd04ea 0x1fc03a82031662))) (q (q (w 0x7c40f6806500f2 0x122408880550372 0x179c20388930016 0xd7c03e420385ea) (w 0x7341a8856b00fb 0x32142b782ab05b2 0x1eb44198845108e 0x42432886ef0406)) (q (w 0x2c08880550a66 0x1f42b342038912 0x194437782d90ad6 0x80c078407d8556) (w 0x3543e781208407 0xeec1b581ac8413 0x1bd400d82750f9a 0x1f64104806500f2)))) (q (q (q (w 0x1e5c3e7877d0fb6 0x94a101c0550406 0xf040fb81ef06f2 0x20f4427847d16f6) (w 0x1ad420388930f82 0x83e17a85e70372 0xaac00d848f0ad5 0x1b7c08486ef014a)) (q (w 0x7b403c856f05ea 0xaac14582870322 0x6e417a85e7041e 0x1fc1de8810841f) (w 0x260c213832d00ca 0x101c449820f02fa 0x1162107c13302fb 0x26c009850d008a))) (q (q (w 0xa2a022c0cf0ef6 0x11407b80190b82 0x260c2aa86b50486 0x1e5449f81b916f6) (w 0x1e2c4b487930f1a 0x224c10787790f12 0xbd436f85e7080e 0x41328440841f)) (q (w 0x6414e4001815a 0x2cc00a80010376 0x15540f28905011e 0x1bd2000c2f50dbe) (w 0x1f4c000806500ae 0x1f6c30487d917ea 0x1e5c3e8877d01fa 0x80c17a86df041e)))))) (q (q (q (q (q (w 0xaba000c0550016 0xa1c14682a101ca 0x5617a85e70372 0xd6c19a81d3191d) (w 0x6e44c1849d098e 0x1cc41968b508033 0x39406584210846 0x12e202bc1b9019a)) (q (w 0x782056c4071126 0x19b400c848d054e 0x14cc17281770d7e 0x23a403a80790b36) (w 0x8ec12181ed00fe 0x224c02b828b002a 0x6e417a85e7080e 0x5b207ec0150322))) (q (q (w 0x77a0b6c08f01a2 0x32140b681df80de 0x4088805501fa 0x28207ec4890016) (w 0x7f418a83c105d6 0x101c47481090ca2 0x1e243bc82f50bce 0x4441378011039a)) (q (w 0x3f43c5842d0372 0xa2a050c4890016 0xbd42f380a10a5a 0x1e2c13781b909aa) (w 0x4244811101fa 0x229c05640a18016 0x224c02b828b0542 0x6e417a85e7080e)))) (q (q (q (w 0x3dc02240ad80ca 0xa3405482630c92 0xd6c0df836d0516 0x1e7c23e8d1f053a) (w 0x2b44058813100e 0x7b403c807f00ea 0x224c2cd85330372 0x11617a85e7080e)) (q (w 0x3b439581810cad 0x1cc42d582a10192 0x344065874d0842 0x241404789a7019a) (w 0x11441987ad03ca 0xd4c1068390815b 0x27c00280090076 0x86c6ab821d0006))) (q (q (w 0xef409485430652 0x162c11582db0776 0x77c404872b190a 0x2b4032807f00de) (w 0x224c0434003808a 0x1943c5878d080e 0x139c2818546800b 0x30c3c1899b074e)) (q (w 0x260c2578427000a 0x1e2c3c6893f1a3e 0x101c44989950006 0x2c00080550142) (w 0x3245ef871c8007 0x1f3c3cb81110f32 0x21c37a40058efa 0x143e9820900ca))))) (q (q (q (q (w 0x1f443be84071126 0x122402a80010006 0x4bc0ad40018016 0x147c098882f033e) (w 0x76c1388169040e 0x9841e0818f01d6 0x408486d10ca2 0xe0f680790372)) (q (w 0x1606c883b059d 0x4c414680a903b6 0x32c07286a302d2 0x7b40dc80790006) (w 0x794482800104c2 0x101c47481090ca2 0xe09982f50bce 0x169c14580cd09b5))) (q (q (w 0x16440d48bc70542 0x32c5968c8e8013 0xbd42f381b90012 0x12bc21740098b22) (w 0x210453a85370e9a 0xc03b85030012 0x42436886510002 0x260d58b008007)) (q (w 0x51a005c4890385 0x21040f289050372 0xc00481eb0016 0x1772001c0010912) (w 0x7ec111400b83e6 0xee2528d55054e 0x1e243c5878f0372 0x413080030ef2)))) (q (q (q (w 0x101c47481090ca2 0x12bc29b400389c2 0x1dc2c885030b5e 0x1e5c2d881bd0fb2) (w 0x9da022c2a10f9e 0x7ac1b58223035a 0x1f6c0048ab905fe 0x9d45ca87cd008a)) (q (w 0x355403280750dea 0x1df43ea84a5070e 0xc3cb87cf0fa2 0x4130848909c2) (w 0x23a408486d10ca2 0xd6c0704003880e 0x347c14e81f70013 0x88c1d1851f04a6))) (q (q (w 0x355406c82a70296 0x12c23c814104e2 0x23a408486d10ca2 0x1560dc84071126) (w 0x12d420480e104a5 0xd6c24781f7031e 0xa7420388931a3e 0x3c100809f8372)) (q (w 0x1d4005400f8046 0x109c28f8207013e 0x355406c82a70446 0x4243688651094a) (w 0x2e0dc840711d2 0x2c3da8837008d 0x6e402a800f0b36 0x101c44988e904c2))))))) (q (q (q (q (q (q (w 0x7d423c8844801f 0x12946aa82ab05d6 0x194400787ad1082 0x1562007c1090da2) (w 0x3dc121828d014e 0x12d411184270026 0x1e3449f81b91a3e 0x3c3c4878b0f1e)) (q (w 0x101c44988e904c2 0x3e17a86df0bce 0x884196851b0135 0x101c44983ab1492) (w 0x23ac14e402380ca 0x62c50481ff06d6 0x8c3ec84790fb6 0xe1c17580650dea))) (q (q (w 0x1f5430487d3094a 0x1e5c3e787d10efa 0x3544ca8003001e 0x101a001c001080e) (w 0x18ac0ca400f93a2 0x22c13a8118808f 0xdc403282ff1012 0x77448281b70362)) (q (w 0x7941e0800f054a 0x20cc3d6800104c2 0x330202ac8470f16 0x5c43a64047808e) (w 0x1540f58069008e 0x15600180010912 0x402a851d00ed 0xc5202ac1330006)))) (q (q (q (w 0x5411b80f505d6 0x42432883d103d6 0x20ec0fc401580aa 0xa940b482a705fe) (w 0x6e41e8818f045e 0x13840f8840711d2 0x21606d808480ef 0x4130801500ed)) (q (w 0x11c39c401580aa 0x8bc0f582a900d2 0xc000848907a2 0x54078801500aa) (w 0x1de0f583d0802b 0x122402a8015131e 0x1560e380158006 0x19437a8aeb0779))) (q (q (w 0x14740f5822511ca 0x101c4748055131e 0x560018489002a 0x7bc0fb81b106f1) (w 0x23a40078227011e 0x6043a64055880e 0x8bc19c82a90eda 0x98402a806f0e56)) (q (w 0x442388330f5a 0x15600a883f0f16 0xc02a86170265 0x40c103831480ab) (w 0x19b4360801908fa 0x1fc08781770c3a 0x6e4299808500f2 0x66021818f0b36))))) (q (q (q (q (w 0x643c6807b1a3d 0x42432883d1084e 0xbd42f384071126 0xc00a820f00aa) (w 0x6ac00c89c88087 0x19441e88427024a 0x179c20388930212 0x15402185b105ea)) (q (w 0xe00a80030002 0x7dc0f780a504ed 0x23a40078227011e 0x10e17a86df080e) (w 0xcb427681ff0539 0x1bd41dd83bd06d6 0x354130804300ca 0x1f443e78407132a))) (q (q (w 0xc3e986090efa 0x1964000c001002a 0x56495804e8007 0x1db432b81530629) (w 0x540658bf7017a 0x9d41de8827065a 0xc032806f0e56 0x211c3d6853309c2)) (q (w 0x408d82311012 0x4242b7807c8007 0x73432c81df108a 0x20cc4238003190a) (w 0x122408885330f5a 0xf3c21040038002 0x6c399401597aa 0x10e037871b0e52)))) (q (q (q (w 0xdb406689870029 0x4b403440158236 0x1e7c00d8811008e 0x5440988070e8a) (w 0x3440e781ed0462 0x5608d836d01b6 0x64c246801b062d 0x10c1de832d1306)) (q (w 0x1940e7805703e2 0x344203889303da 0x2042023c36d01b6 0x1e7c632801b0066) (w 0x11c40988070e8a 0x34406d80cb002a 0x7b41b681cf01ca 0x408d82310006))) (q (q (w 0x1e1a001c4890222 0x1404610836b01de 0x1dc24480010236 0x24c0e440158f16) (w 0xe3416080970196 0x7ac034850106d6 0x12240008987019e 0x543c181090ca2)) (q (w 0xc3c581e50d3e 0x11e1a381628037 0x313c023818704d5 0xe32023c7830f16) (w 0x4b403485010126 0x32c0788489130e 0x1e0c00d8091008e 0x1a7c44985e7002a)))))) (q (q (q (q (q (w 0x79420382f50d22 0x1f32001c0010006 0x19413a83bb061e 0x1f24482869f0166) (w 0xc3be823103ca 0x5aa001c0010236 0x3040e1813105f6 0x20cc4238841094a)) (q (w 0x42432884e10f5a 0x2f5460a808c802b 0x32c1b680cd130e 0x46c0f289050d46) (w 0x145409882ce8037 0x17a4403879f03fa 0x1d400a81b90036 0xdb40e780b301b6))) (q (q (w 0x408d84890462 0x42432881e5120a 0xbd42f3840711d2 0xbfc0fc40158006) (w 0x6e40fe85150262 0x1e243c587950f1e 0x194427080150ef2 0x179c20388e90212)) (q (w 0x1944031800305ea 0x19400740038212 0x100c1958aeb077a 0x170c225839b0056) (w 0x5e446381eb0272 0x56244898f0a3a 0x4c41518285059d 0x210400dcd550a2a)))) (q (q (q (w 0x65a015c7ad1066 0xf240368c2117aa 0x11e24489871436 0x7f40b481310009) (w 0xac0dc804703b6 0x23a40848651039e 0x33417a85e7080e 0xdb407280cb01b6)) (q (w 0x408d8003002a 0x14541038102800b 0x1e7c172861f0446 0x1d40028c670bd2) (w 0x194447480db0166 0x424203836d120a 0x46c118801503ca 0x1600184e10002))) (q (q (w 0x1e3c0888ca50e05 0x23a42f381fd0076 0x42420382f50ca2 0x6e43c4877909c2) (w 0xc24480050f16 0x4ec32182bc800b 0x73406580dd01a6 0x1143ec8799008e)) (q (w 0xf2c2528269037a 0x334059816100ea 0x73c3e489050da2 0x8c40f2810906da) (w 0x16c4270811b0912 0x1f443be87cf0f2e 0x400180150faa 0x12cc0704003800a))))) (q (q (q (q (w 0x1272002cd1f053a 0x1ed401689830012 0x260dc84071126 0x794482801f0701) (w 0x5608d836d01a2 0x19440be801907a1 0x179c20388930212 0x79448280150166)) (q (w 0x400182f50236 0x240fe800a8033 0x1d400a81b90032 0x46c118836d0166) (w 0x179c0f289050002 0x3c2005c00305ea 0x224c68f84af0f46 0x2c3c5878d080e))) (q (q (w 0x185c092400b8006 0x6e400240158b62 0x20d40fe803a800b 0x5400480d9000a) (w 0x34403a83810372 0xdb400f82310166 0x18b408486510236 0x1acc06a863f0c0e)) (q (w 0x74c01c400585ea 0x1b7c0098169045e 0x7bc17a86b31a3e 0x18fc0dc81fd0782) (w 0x354316822701aa 0x1e243c6893f0372 0x16c4002878b0ef2 0x1600180010016)))) (q (q (q (w 0x50c134802307f1 0x4243288d55094a 0x1aa004c2f50dbe 0xeec1c88901067e) (w 0x5444db855d077a 0x182400487d50c2e 0x8c43e487d30fa2 0xb94374863300ca)) (q (w 0xbd436f836d014a 0x181c000811b0166 0x1df43cb800301aa 0xb3a004c5b1000a) (w 0x1294110864904d2 0x19443ea818b1aaa 0x1acc06a862d0212 0x1f3c3cb860905ea))) (q (q (w 0xbd435980870fa2 0x2403287d30fa2 0x73c05980a50f92 0x143be836d0462) (w 0x35417a86070dbe 0x600080030236 0x3044403801b1019 0x1a8c06680db0196)) (q (w 0x194403f807906da 0x18b406c86070212 0x147c167400381aa 0x1b4432884a50262) (w 0x1606a862d0212 0x214146828b04c6 0x18b406c863f00f2 0xcb4235400981aa))))))))) (q (q (q (q (q (q (q (w 0xdac1cb83bf06ee 0x7544cc809b09d2 0x8ec15181e68017 0x43c337800b136a) (w 0x1fc03c807500ca 0x2e0d8822102be 0xa241fd835902e9 0x2ac4c081e702ca)) (q (w 0x1424283800b0152 0x24110851f059a 0x79434881090da2 0x57c06a862d01b2) (w 0x4e0c28cd88013 0x19fc1388b371202 0x122c15680cb0012 0x67a004c0010006))) (q (q (w 0x1d9200ac6bf033a 0xa5408e880508ba 0x4c4151801505ca 0x20346aa8169094a) (w 0x1b44328807f100e 0x18b406c86070212 0x5200cc15f01aa 0x24041518829025e)) (q (w 0x5a42528131166e 0x212441a814b1aaa 0x36400180190012 0x1e42458001092a) (w 0x18b408486d10ca2 0x3dc111400981aa 0x7f415582a71076 0x82c16640198516)))) (q (q (q (w 0x306c15280cb0016 0x1e400c81af0442 0x14c06a863f0c5a 0x3322005c15f0916) (w 0x79c46089770302 0x57c00580a9023a 0x2e245805300de 0x181c1b686a30521)) (q (w 0x6341a7401981aa 0x64005818f0322 0x2e06a863f0c5a 0x6e03f81691021) (w 0x14c00d800b0295 0x408486510012 0xdc411340098916 0x23c06a862d0017))) (q (q (w 0x1ce2004c009003f 0x194453a807302e6 0x35431681090da2 0x1e3c3c681e50cf6) (w 0xa0405840238012 0x89c00587870057 0x2dc6aa8b371202 0x8c3c182ad0f0a)) (q (w 0x194424580010f1e 0x2406a862d0212 0xb602980f08047 0x2424580010046) (w 0x122c01680008047 0x61c39c402d8012 0x1e3c084865114ea 0xb401180398186))))) (q (q (q (q (w 0x37c00240458012 0xcb40b18011050a 0xa8c3c383d3077a 0x2dc6aa8b371202) (w 0x1e3c02282ad0f0a 0x1a440118065005a 0x1de408481e50ca2 0x1624580010012)) (q (w 0xcb41258be50855 0x61c63f40098846 0x1c7404780cd0012 0x263e787970192) (w 0x243e481870f49 0x23c064867b0e3a 0x1e5c3be800103ca 0x2600287d30f9e))) (q (q (w 0x400481070de9 0x7a41e54005800a 0x5c0b487028013 0xec140860e8023) (w 0x194431686df040e 0xbd400782a70546 0x8bc08480d5094a 0x13842d8849502d2)) (q (w 0x400287890ef2 0xe200bc0110f1e 0xaa00bc0170022 0xab401d878506e2) (w 0x2dc15186510c5a 0x1e1c117810901aa 0x443c78017022e 0x1427087790f12)))) (q (q (q (w 0x55400040118002 0x4200bc0050a3a 0x2540654023803e 0x4400d80228057) (w 0x16422d8804805b 0xa9c1518015052a 0x1b44303815f0542 0x35400183cb094a)) (q (w 0x201c2cd84950212 0x8c2f4807f0f3e 0x440008017005a 0x260419b810a802f) (w 0x5431a82e507ae 0x18b436880d90a3e 0x42415382a30d22 0xf2c25281e501aa))) (q (q (w 0x4c00c401580f2 0xac08b80150cfe 0x166c15680cb0c2e 0x440008005092a) (w 0x2015c0170746 0x52016c017055a 0x8c138801582d2 0xe8c0088001092a)) (q (w 0xb4065802b002e 0x20bc27580608047 0x3541b6865b194a 0x32c07280230566) (w 0x4400b802b005a 0x822008c001000a 0x4400bc77d0dea 0x2e544d581008047)))))) (q (q (q (q (q (w 0xe1c11780650542 0x1f3c3cb877d0046 0x8e00080050022 0x1f3c3cb83870ef9) (w 0x13ec3ea402b8022 0x8c01589f30012 0x400280110efa 0x7ac5ac8554800b)) (q (w 0x16cc00782270502 0x3041e584a50a06 0xbd436f80d50c5a 0x1de43ca878f0013) (w 0x40028495003e 0x16b41508332801f 0x5c439c40118992 0x35432d80108047))) (q (q (w 0x3c015c0010023 0xa22007c01f01e2 0xec17282810156 0xa9c15185b3033e) (w 0x129432d862d0a26 0x35400180c10796 0x1e7c40384950bd2 0x38c000402d80fe)) (q (w 0x1fc409802d0186 0x4270800f000a 0xfc2016c00f0036 0x196c2f480c3030a) (w 0xb4015800501aa 0x3e01680f1001e 0x1e7c4098d370181 0x125400f807f0bd2)))) (q (q (q (w 0xae00780050002 0xac01a801b003d 0x6e007848b0002 0x12543c784730181) (w 0x3c00fc7790002 0xae00d80050f2a 0xac016c03501e1 0x6c007848b0002)) (q (w 0x23c0728356801f 0x4156800e8037 0x561d180148057 0x32c00a80130cfd) (w 0x125400182750056 0x4007801b00ca 0xc44a886708027 0xf4c07440318102))) (q (q (w 0xc4041882b181e 0x32c0af80150cfe 0x4c24582ad0006 0x3c24a801b00ca) (w 0x6c00740038002 0xce40ac40138002 0x26040b183d31062 0x9d4015832d0196)) (q (w 0x64348815f1962 0x4002800f03ca 0x4c03c807500ca 0x1cd40c387728027) (w 0x1c9c0958042802b 0x113c00a8773030e 0xd4047807900de 0x32c07280050006))))) (q (q (q (q (w 0x3c009848b0aae 0x2e0c00440038002 0x143ca8779092a 0x3c1c280030002) (w 0x1f0a004c0030f1e 0xbec2d9803b0502 0x196c06085150796 0x243c380d50c5a)) (q (w 0x12543c782ad0f0a 0x1e543c48779001e 0x13840018001000a 0x41b9800e8013) (w 0x140c18080708027 0x1d643c985c109de 0x1e4c1d887390306 0xac3c285fb12d2))) (q (q (w 0x3c00480130f0e 0xc00080050f2a 0xc3ca801f0013 0x24245802d000a) (w 0x1002001c0010006 0xc00b4009830e 0x1ea4293875e801f 0x1f6c3ea80d50cb6)) (q (w 0x5600180050027 0x1cfc08f818713e5 0x1f344ff812307a6 0x1ea41b987d90ebe) (w 0x5e15680cb0bf6 0x1a7c58c89c302f5 0x32c00a801703ca 0xc3be800f055a)))) (q (q (q (w 0x11e2000c001000a 0xcc402440038096 0x14dc41b40058146 0x1cb2007c48f0922) (w 0x12940738935030a 0x424368859b0796 0x49c0868000802b 0x13c405d80f48003)) (q (w 0xb242e18027029a 0x1594309874702ba 0xaa43e4401780be 0x35c20840198e8a) (w 0x1df200dc0010852 0x35200fc7390552 0x3e43e64027815e 0x78c0ec87a90ebe))) (q (q (w 0x8bc00c800101ae 0x66086822f003e 0x27200fc0f90ebd 0x49c00c402b8002) (w 0xb615483ca8033 0xc61e581d7026d 0x13201ac0010079 0xab402040398002)) (q (w 0x3141d9403d8002 0xf6000810d007a 0x10e1dd80c70779 0x8940f585230595) (w 0x1622022c04300ca 0x21fc02283e3018a 0xf45ed8d550ca2 0x400c810d0292))))))) (q (q (q (q (q (q (w 0x40868016807b 0x7146074017807a 0x5845a3833d1606 0x43424286d50b72) (w 0xc406540458002 0x1be41a584468063 0x53c5ba816100ba 0x1160008485008a)) (q (w 0x43400b8bdb0061 0x5e01e8019008a 0x26fc1d084670311 0x11400b851d0c2e) (w 0xab400c40178032 0x184c3a382c88063 0x5c0008003021a 0x1dcc30b810d0ee6))) (q (q (w 0x3c0904003821a 0x5e08480d50da2 0x44a01ec48516d9 0x42d585ad0afa) (w 0x1df4016878e808b 0x141406040478e72 0x1cec3ab874f0ea2 0x7400c404982e2)) (q (w 0x1f6a00ec001004a 0x197c02487d5002a 0x18b430380d9008e 0xc41d4801d01aa) (w 0x4424a8003021a 0x4f465d808c8023 0x2040008385002b 0xe140408014803b)))) (q (q (q (w 0x64001801c802b 0xfa40b38676803b 0x122018c001021a 0x11c0098001004e) (w 0x7424380310752 0x4e0088003021a 0x32ec0d281a108c1 0x2041c28239027a)) (q (w 0xc407d401d8002 0x4c00e848707ce 0x4400180190002 0xc6013874c8027) (w 0xb3a023c001005a 0x1d415882ff04ee 0x1294095862d00f2 0x35404781570796))) (q (q (w 0x1cfc3e887cd0fb6 0x11e02387970f9e 0x91c1f180c5092d 0x40868065172a) (w 0x1ce4016877c8093 0x1f5418f8750805b 0x1df407f878a8097 0xea402580470e72)) (q (w 0x36c15382ce8097 0x3640e382691902 0x1b443168079001e 0x3541e584a5002e) (w 0xb408680470212 0x4086804b0292 0xe00980110006 0x79c03c807509bd))))) (q (q (q (q (w 0xaa43b1808f06da 0xb600080310002 0xb6c3cc403180a2 0x11e000813f0b92) (w 0x11c24380490639 0x354064871d17be 0x43401887970f9e 0x8400c80110006)) (q (w 0xb401140038032 0xdb200cc10d0752 0x643be87cd0332 0x4400980030752) (w 0x49c0868773021a 0x460cd8d4e8007 0x35406b80af1011 0x401340138002))) (q (q (w 0xa40a2805c8033 0x424283e902de 0x2bdc12a832a8043 0x8e00084850b06) (w 0x6d40ae85250be9 0xc00082b50e8e 0x13ca013c00100be 0x1b4c1f4820d028a)) (q (w 0x4a014c0010006 0x1c72009c0cb01ca 0x35c4046402d85ae 0xbec17f86408063) (w 0xc8429a82330366 0x6a023c003020a 0x17424b401b81ca 0x13f407982cb0712)))) (q (q (q (w 0xc02d85211996 0x405c40498002 0x19413a80c28097 0x6e400181870642) (w 0x13e02580e5005e 0x143e4801d0029 0xc04023867d0a7a 0x1c744f9875f05ae)) (q (w 0x1f3c3ed87a90fa2 0x1384000804f0f2e 0x61c21a804b0b36 0xa406580270006) (w 0x61c11f8088802b 0xb2c0218899073e 0x12c00083270072 0x1245bc401d8006))) (q (q (w 0xcc01c8629016a 0x415a801d0306 0x12a200ec003004e 0x39400c8183030e) (w 0x9c025801d0196 0x19a00ec0150006 0x1d7c09183010a7a 0x743e687db0f52)) (q (w 0x560018015004e 0x69c580401b8036 0x1a6c0d781eb15a2 0x1bd43af83010e0e) (w 0xf400d87db0f52 0x121401080cb0046 0x6e22980150002 0xfa4106814508fd)))))) (q (q (q (q (q (w 0x7600180010da6 0x61c06185eb0951 0x8600180e50306 0x128c29e867d0009) (w 0xc040c3871d05ae 0x1f4437a87c90ebe 0x1e5c3e787db0f52 0x1621a80030042)) (q (w 0x20409e8cbb0021 0x740658005070a 0x138400084530036 0xe40094005802a) (w 0x460008005004a 0x1f343d4801f0f91 0x321a008c0050022 0x4e11983210556))) (q (q (w 0xaec664829b0e2d 0x1bc009401b8e4e 0x32c07280138036 0xc0c381830626) (w 0xa00dc001004a 0xc200ec001017e 0x1cca00ec01d17ee 0x1bc00b401f82d2)) (q (w 0x12a200bc01d003e 0xf9404c80cd0032 0xc00b8183030e 0x4400d8001004a) (w 0xa008c015000a 0x61c0094017830e 0x4406580e50306 0x1401280150006)))) (q (q (q (w 0xfc01b40118002 0x23940dd810306aa 0x177411385f10c2a 0xadc2f988e9033e) (w 0x157c30182fd05f2 0x27cc5f8853d02fe 0xc08281870e3a 0x1f643e7879709c2)) (q (w 0x1ea43af81230fa2 0x9400887cd038e 0x160008015000a 0x16b43c784d30345) (w 0xa842e082a30076 0x101c117865111d2 0x10a43c581b90212 0x143bc87890efa))) (q (q (w 0x1608684e10002 0x4d400380410099 0x1e00086c709fe 0x8ba008c00103a1) (w 0x394047806f1992 0x61c01580cb0027 0x61c20580110006 0x114c00340158006)) (q (w 0x1f3c01640078c2e 0x32c009801b8f2e 0x2c32f401381aa 0x101c474801f00de) (w 0x6c005c1e5120a 0x54243800701aa 0x560018187000a 0x3c40088487000d))))) (q (q (q (w 0x112003c005002a 0x4611782a108a2 0x400ac2ad0099 0xa540cf401b8022) (w 0xa8c00780d90e4e 0x2414037815f054e 0x8bc0e586d111d2 0x101c0f281c1038e)) (q (w 0x3410286cf0212 0x4400b801b0196 0x1c00182b5176a 0x5c009400d8002) (w 0x540068035001f 0x36006800f0002 0xf9c22882cb0229 0x6401740018002))) (q (q (w 0x4065840b01ca 0x5c002800d090e 0x1c5c3ad82d68003 0x10f42bc84910602) (w 0x358c15085ab0ada 0x3540018183045e 0x7540f28903120a 0x60008017000e)) (q (w 0x400181870015 0x1e5c3e780088003 0xd82000c0030002 0x43ca82a50602) (w 0x49c0868003000e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4101,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1070 u87 87),(R u98 Z2151 98),Z3463⟩,⟨Z330,Z1343,Z2512,Z3696⟩,⟨Z560,(R u32 Z1516 32),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u80 Z814 80),Z1882,Z2991,Z3967⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1141 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3528⟩,⟨Z406,Z1394,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z621,(R u34 Z1719 34),Z2783,Z3904⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R Z3094 u59 59),Z3994⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4154,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,(R (R Z2300 u46 46) u61 61),Z3582⟩,⟨Z459,Z1429,Z2666,Z3800⟩,⟨Z657,Z1780,(R (R Z2907 u119 119) u128 128),Z3924⟩,⟨Z951,Z2017,(R u110 Z3223 110),Z4015⟩⟩,⟨⟨Z276,Z1288,(R u112 (R u110 Z2368 110) 112),Z3633⟩,⟨Z529,(R u95 Z1475 95),Z2700,Z3839⟩,⟨Z739,(R u34 Z1815 34),Z2958,Z3945⟩,⟨(R u82 Z1008 82),Z2091,Z3325,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2171,Z3488⟩,⟨(R Z347 u87 87),(R (R Z1364 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3708⟩,⟨Z569,(R u127 (R u95 Z1595 95) 127),Z2757,Z3881⟩,⟨(R (R u80 Z824 80) u96 96),Z1894,Z2997,Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2231,Z3540⟩,⟨(R u1 Z423 1),(R u32 Z1400 32),(R Z2643 u119 119),Z3771⟩,⟨Z630,(R u98 Z1739 98),Z2794,Z3910⟩,⟨(R u82 Z907 82),Z1973,(R (R Z3119 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4158,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1259,(R u110 Z2309 110),Z3593⟩,⟨Z486,(R Z1441 u96 96),Z2678,Z3813⟩,⟨Z666,Z1790,Z2912,Z3930⟩,⟨(R Z964 u87 87),(R Z2033 u48 48),(R u63 Z3265 63),Z4038⟩⟩,⟨⟨(R u23 Z303 23),(R u18 Z1299 18),(R u110 Z2374 110),Z3644⟩,⟨Z541,(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨(R Z750 u31 31),(R (R Z1850 u104 104) u108 108),(R Z2962 u123 123),Z3951⟩,⟨(R u82 Z1012 82),Z2102,Z3335,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4112,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),Z2188,Z3495⟩,⟨Z357,Z1369,(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R Z590 u16 16),(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2767,Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u97 97),Z3004,Z3978⟩⟩,⟨⟨⟨Z146,Z4132,Z146,Z146⟩,(R (R Z1230 u87 87) u96 96),Z2243,Z3559⟩,⟨(R u65 Z441 65),(R u32 Z1406 32),Z2652,Z3786⟩,⟨Z634,Z1763,(R Z2805 u114 114),Z3915⟩,⟨(R u23 Z922 23),(R Z1983 u55 55),Z3177,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1271,(R u112 (R u110 Z2357 110) 112),Z3614⟩,⟨Z518,Z1447,Z2682,Z3826⟩,⟨(R (R Z694 u16 16) u46 46),(R Z1795 u97 97),Z2932,Z3936⟩,⟨(R u18 Z974 18),Z2070,(R u63 (R u32 Z3271 32) 63),Z4044⟩⟩,⟨⟨Z309,(R u82 Z1316 82),(R u63 Z2396 63),Z3666⟩,⟨Z546,(R u32 Z1503 32),Z2733,Z3859⟩,⟨(R u95 (R u80 Z756 80) 95),Z1866,Z2968,Z3957⟩,⟨Z1032,(R Z2112 u97 97),Z3357,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),(R Z2196 u59 59),Z3517⟩,⟨(R (R Z379 u16 16) u24 24),(R u95 Z1378 95),Z2604,Z3735⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1663 1) 34),Z2778,Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),(R Z3017 u114 114),Z3984⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4147,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1236,Z2291,Z3575⟩,⟨(R u65 Z449 65),(R u32 Z1413 32),Z2656,Z3792⟩,⟨Z650,Z1770,(R (R Z2883 u24 24) u55 55),Z3919⟩,⟨(R u23 Z935 23),(R (R Z2006 u104 104) u111 111),(R (R Z3200 u46 46) u61 61),Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,(R u110 Z2362 110),Z3618⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),Z2693,Z3832⟩,⟨(R u110 (R u80 Z712 80) 110),(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z3940⟩,⟨(R u82 Z997 82),Z2083,Z3319,Z4048⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1325 82),(R u63 Z2402 63),Z3684⟩,⟨Z554,(R u32 Z1512 32),(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨(R u112 (R u80 Z807 80) 112),Z1875,Z2975,Z3961⟩,⟨Z1048,(R u34 Z2125 34),Z3452,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u87 87),(R u110 (R u98 Z2160 98) 110),Z3464⟩,⟨Z333,Z1344,Z2513,Z3697⟩,⟨Z564,Z1533,Z2753,Z3876⟩,⟨(R u112 (R u80 Z816 80) 112),Z1886,Z2992,Z3969⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3536⟩,⟨(R u1 Z417 1),(R u32 Z1395 32),Z2623,Z3756⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),Z2787,Z3906⟩,⟨(R u82 Z902 82),Z1958,(R Z3096 u59 59),Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4155,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,(R (R Z2301 u46 46) u61 61),Z3586⟩,⟨Z460,Z1430,Z2670,Z3801⟩,⟨Z659,Z1781,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3926⟩,⟨Z952,Z2021,(R (R Z3225 u125 125) u128 128),Z4016⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),(R u112 (R u110 Z2369 110) 112),Z3635⟩,⟨Z530,Z1481,Z2710,Z3840⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3947⟩,⟨(R u82 Z1009 82),Z2093,Z3327,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2175,Z3489⟩,⟨(R Z350 u87 87),(R (R Z1366 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3716⟩,⟨Z580,(R u127 (R u95 Z1598 95) 127),Z2761,Z3882⟩,⟨Z830,Z1898,Z2998,Z3975⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,Z2232,Z3542⟩,⟨(R u1 Z424 1),(R u32 Z1401 32),(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2795,Z3912⟩,⟨(R u82 Z910 82),Z1976,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4159,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1260,(R u110 Z2311 110),Z3595⟩,⟨(R Z510 u66 66),(R Z1443 u96 96),Z2679,Z3816⟩,⟨Z667,Z1791,Z2920,Z3932⟩,⟨(R Z966 u87 87),(R Z2037 u48 48),(R u63 Z3266 63),Z4039⟩⟩,⟨⟨Z305,(R u18 Z1303 18),(R u110 Z2375 110),Z3649⟩,⟨Z542,Z1500,(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R u80 Z752 80),Z1852,(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨Z1023,Z2103,Z3337,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4113,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R Z2191 u59 59),Z3496⟩,⟨Z366,Z1370,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2768,Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3007,Z3979⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,(R (R Z1232 u87 87) u96 96),(R Z2249 u48 48),Z3560⟩,⟨(R u65 Z443 65),(R u32 Z1407 32),Z2653,Z3787⟩,⟨Z637,Z1764,Z2859,Z3916⟩,⟨(R u23 Z924 23),(R Z1984 u55 55),Z3195,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,(R u112 (R u110 Z2358 110) 112),Z3615⟩,⟨Z519,Z1452,Z2690,Z3827⟩,⟨(R (R Z695 u16 16) u46 46),(R Z1796 u97 97),(R (R Z2933 u59 59) u61 61),Z3937⟩,⟨(R u18 Z985 18),Z2076,(R u63 (R u32 Z3273 32) 63),Z4045⟩⟩,⟨⟨(R u23 Z310 23),(R u82 Z1319 82),(R u63 Z2398 63),Z3668⟩,⟨Z547,(R u32 Z1504 32),Z2736,Z3860⟩,⟨(R u95 (R u80 Z758 80) 95),Z1867,Z2969,Z3958⟩,⟨(R u23 Z1037 23),(R Z2114 u97 97),Z3395,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2211,Z3519⟩,⟨(R u80 Z384 80),(R u95 Z1379 95),(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2779,Z3898⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z1936 98) 110),Z3071,Z3985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4149,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1239,Z2294,Z3577⟩,⟨(R u65 Z450 65),Z1414,Z2657,Z3793⟩,⟨Z651,Z1777,(R (R Z2884 u24 24) u55 55),Z3920⟩,⟨(R u23 Z936 23),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3201 u46 46) u61 61),Z4012⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,Z1282,(R u110 Z2363 110),Z3619⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R Z2696 u114 114),Z3833⟩,⟨(R u110 (R u80 Z713 80) 110),(R u34 Z1802 34),Z2946,Z3941⟩,⟨(R u82 Z998 82),Z2086,Z3321,Z4049⟩⟩,⟨⟨Z318,(R u82 Z1329 82),Z2488,Z3686⟩,⟨Z557,(R u32 Z1513 32),(R Z2749 u119 119),Z3868⟩,⟨(R u80 Z808 80),Z1877,Z2977,Z3962⟩,⟨Z1058,(R u34 Z2131 34),Z3458,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u110 (R u98 Z2161 98) 110),Z3465⟩,⟨Z341,Z1349,Z2525,Z3703⟩,⟨Z565,Z1535,Z2755,Z3879⟩,⟨(R u112 (R u80 Z818 80) 112),Z1892,Z2994,Z3970⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2226,Z3538⟩,⟨(R u1 Z420 1),Z1398,(R (R Z2641 u119 119) u123 123),Z3763⟩,⟨Z625,(R u98 Z1735 98),Z2788,Z3907⟩,⟨(R u82 Z903 82),Z1959,Z3112,Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4156,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,(R Z2302 u61 61),Z3589⟩,⟨Z471,Z1436,Z2671,Z3803⟩,⟨Z663,Z1782,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3928⟩,⟨Z953,Z2027,(R u63 Z3235 63),Z4034⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R u112 (R u110 Z2370 110) 112),Z3639⟩,⟨Z531,(R u95 Z1484 95),Z2719,Z3841⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3949⟩,⟨(R u82 Z1010 82),Z2094,Z3328,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2177,Z3491⟩,⟨(R Z351 u87 87),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3718⟩,⟨(R Z586 u16 16),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2762,Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u97 97),Z3001,Z3976⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,Z2233,Z3543⟩,⟨(R u1 Z426 1),Z1403,(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨Z632,Z1746,(R Z2802 u114 114),Z3913⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z512,(R Z1445 u96 96),Z2680,Z3817⟩,⟨Z668,Z1792,Z2921,Z3934⟩,⟨Z970,Z2064,(R u63 (R u32 Z3268 32) 63),Z4040⟩⟩,⟨⟨(R u23 Z306 23),(R u18 Z1306 18),(R u110 Z2380 110),Z3651⟩,⟨Z544,(R u32 Z1501 32),(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u95 (R u80 Z753 80) 95),Z1854,Z2965,Z3955⟩,⟨(R u23 Z1025 23),Z2106,Z3339,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4114,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R Z2193 u59 59),Z3498⟩,⟨(R (R Z374 u16 16) u24 24),(R u95 Z1372 95),Z2594,Z3725⟩,⟨(R u80 Z597 80),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2769,Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R Z3015 u114 114),Z3980⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R (R Z1233 u87 87) u96 96),Z2276,Z3564⟩,⟨(R u65 Z446 65),(R u32 Z1411 32),Z2654,Z3789⟩,⟨Z638,Z1768,(R Z2880 u55 55),Z3917⟩,⟨Z926,Z1997,(R (R Z3198 u46 46) u61 61),Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,(R u112 (R u110 Z2359 110) 112),Z3616⟩,⟨Z520,Z1453,Z2691,Z3829⟩,⟨(R (R Z697 u16 16) u46 46),Z1799,(R (R Z2934 u59 59) u61 61),Z3938⟩,⟨(R u18 Z986 18),Z2077,Z3317,Z4046⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1322 82),(R u63 Z2399 63),Z3670⟩,⟨Z548,Z1507,Z2745,Z3861⟩,⟨Z761,Z1872,Z2971,Z3959⟩,⟨(R u23 Z1038 23),(R Z2115 u97 97),Z3434,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3521⟩,⟨(R u80 Z387 80),(R u95 Z1384 95),(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),Z2781,Z3901⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),Z3085,Z3986⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,Z1242,(R (R Z2297 u46 46) u61 61),Z3578⟩,⟨(R u65 Z452 65),Z1418,Z2664,Z3794⟩,⟨Z652,Z1778,Z2898,Z3921⟩,⟨Z937,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u110 Z3220 110),Z4013⟩⟩,⟨⟨Z261,Z1285,(R u110 Z2365 110),Z3620⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R Z2697 u114 114),Z3835⟩,⟨Z724,(R u34 Z1811 34),Z2947,Z3942⟩,⟨(R u82 Z1000 82),Z2088,Z3323,Z4051⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1332 82),Z2499,Z3688⟩,⟨Z558,(R u32 Z1514 32),(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨(R u112 (R u80 Z810 80) 112),Z1880,Z2978,Z3964⟩,⟨Z1059,(R Z2140 u46 46),Z3460,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2170,Z3467⟩,⟨Z344,(R (R Z1363 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3706⟩,⟨Z568,(R u127 (R u95 Z1592 95) 127),Z2756,Z3880⟩,⟨(R u112 (R u80 Z821 80) 112),Z1893,Z2995,Z3971⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2227,Z3539⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),(R (R Z2642 u119 119) u123 123),Z3765⟩,⟨Z628,(R u98 Z1736 98),Z2793,Z3908⟩,⟨(R u82 Z906 82),Z1971,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1256,(R u110 Z2307 110),Z3591⟩,⟨Z472,Z1440,Z2673,Z3806⟩,⟨Z664,Z1789,(R (R Z2911 u104 104) u128 128),Z3929⟩,⟨Z963,Z2030,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4036⟩⟩,⟨⟨Z302,(R u18 Z1297 18),(R u112 (R u110 Z2371 110) 112),Z3641⟩,⟨Z532,(R u95 Z1487 95),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z3950⟩,⟨(R u82 Z1011 82),Z2096,Z3333,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4111,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1100 u24 24),Z2183,Z3493⟩,⟨Z353,(R u95 Z1368 95),(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨(R Z588 u16 16),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2763,Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u97 97),Z3003,Z3977⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R (R Z1229 u87 87) u96 96),Z2239,Z3553⟩,⟨(R u65 Z440 65),Z1404,Z2647,Z3784⟩,⟨Z633,Z1752,(R Z2804 u114 114),Z3914⟩,⟨Z917,(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1268,(R u112 (R u110 Z2356 110) 112),Z3613⟩,⟨Z516,(R Z1446 u96 96),Z2681,Z3823⟩,⟨Z671,(R Z1794 u97 97),Z2922,Z3935⟩,⟨(R u18 Z972 18),Z2065,(R u63 Z3269 63),Z4042⟩⟩,⟨⟨(R u23 Z308 23),Z1311,(R u63 Z2394 63),Z3665⟩,⟨Z545,(R u32 Z1502 32),Z2732,Z3858⟩,⟨(R u80 Z755 80),Z1855,Z2966,Z3956⟩,⟨(R u23 Z1027 23),Z2109,Z3341,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R Z2194 u59 59),Z3510⟩,⟨(R (R Z378 u16 16) u24 24),(R u95 Z1373 95),Z2598,Z3733⟩,⟨(R u80 Z608 80),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2776,Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R Z3016 u114 114),Z3983⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4145,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1235,Z2289,Z3572⟩,⟨(R u65 Z447 65),(R u32 Z1412 32),Z2655,Z3791⟩,⟨Z643,Z1769,(R (R Z2881 u24 24) u55 55),Z3918⟩,⟨(R u23 Z934 23),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3199 u61 61),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,(R u110 Z2361 110),Z3617⟩,⟨Z521,Z1455,Z2692,Z3830⟩,⟨(R u110 (R u80 Z701 80) 110),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3939⟩,⟨(R Z995 u24 24),Z2080,Z3318,Z4047⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1323 82),(R u63 Z2401 63),Z3680⟩,⟨Z551,Z1510,(R (R Z2747 u119 119) u125 125),Z3864⟩,⟨(R u80 Z804 80),Z1874,Z2972,Z3960⟩,⟨(R u23 Z1039 23),(R u34 Z2119 34),Z3445,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,(R (R Z2218 u108 108) u111 111),Z3524⟩,⟨(R Z402 u104 104),(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),Z2782,Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u110 (R u98 Z1948 98) 110),(R Z3093 u59 59),Z3993⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4153,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1247,(R (R Z2299 u46 46) u61 61),Z3579⟩,⟨Z455,Z1424,Z2665,Z3799⟩,⟨Z654,Z1779,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3923⟩,⟨Z941,(R (R Z2010 u111 111) u119 119),(R u110 Z3222 110),Z4014⟩⟩,⟨⟨Z262,Z1286,(R u112 (R u110 Z2367 110) 112),Z3632⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R Z2699 u114 114),Z3837⟩,⟨Z735,(R u34 Z1813 34),Z2948,Z3944⟩,⟨(R u82 Z1007 82),Z2089,Z3324,Z4053⟩⟩,⟨⟨(R u23 Z320 23),Z1341,Z2511,Z3691⟩,⟨Z559,(R u32 Z1515 32),(R Z2751 u125 125),Z3874⟩,⟨(R u112 (R u80 Z812 80) 112),Z1881,Z2990,Z3965⟩,⟨Z1069,(R u110 (R u98 Z2148 98) 110),Z3462,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
