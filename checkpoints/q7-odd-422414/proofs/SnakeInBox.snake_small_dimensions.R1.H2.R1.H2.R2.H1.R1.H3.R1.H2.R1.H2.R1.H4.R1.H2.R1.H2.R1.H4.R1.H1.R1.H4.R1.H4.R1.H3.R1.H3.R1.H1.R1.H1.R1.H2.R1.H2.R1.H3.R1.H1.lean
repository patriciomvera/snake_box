import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16644874360) (lf 155659) (lf 155659)) (lf 9002857885867424759956) (lf 66526963769431) (lf 1056887)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 4353927054535982596166) (lf 3187075)) (node (lf 14832607389) (lf 1026937276964864194) (lf 7584211023) (lf 13825761358)) (node (lf 3020251149) (lf 1712209) (lf 9298276040563618513076) (lf 12885729344))) (node (node (lf 11208302727) (lf 35737953558581) (lf 1117012018828214424) (lf 2048238)) (node (lf 954862087250813074) (lf 139100906021021) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 352291) (lf 7896134315035445444742) (lf 132507192074417) (lf 12482723886)) (node (lf 1450033) (lf 132505178546321) (lf 66528440393817) (lf 15435874371))) (node (node (lf 2885804043) (lf 136901614297257) (lf 139103053717661) (lf 3162391)) (node (lf 12282159251) (lf 11732417495893935570990) (lf 9150634525732254580904) (lf 10201284632)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 138005152948451) (lf 105565330604086)) (node (lf 1080969475564863656) (lf 1744981) (lf 1121530463204868280) (lf 133054732320846))) (node (node (lf 918828892453707914) (lf 103916399648923) (lf 576514084926324816) (lf 3195211)) (node (lf 1269787) (lf 680003) (lf 1126030764565676202) (lf 117658213859356)) (node (lf 11342766217) (lf 1695823) (lf 2007157) (lf 113262180548666)) (node (lf 133603213598867) (lf 65426915254355) (lf 4722929499901061201980) (lf 16107044954)))) (node (node (node (node (lf 1335431) (lf 133056342933606) (lf 1335431) (lf 1335431)) (lf 4353710855362368028694) (lf 53332287332377) (lf 1007735)) (node (lf 12013707411) (lf 68723839311917) (lf 131407277777123) (lf 10939924496)) (node (lf 1237135) (lf 47834057990151) (lf 7449731119) (lf 1335392)) (node (lf 12685025453) (lf 53331750412305) (lf 8121147507) (lf 133053792796736))) (node (node (lf 13355835527) (lf 66524816023607) (lf 4501428942933745877066) (lf 8658067521)) (node (lf 47832447000599) (lf 139101174472861) (lf 66527500754985) (lf 138548129792016)) (node (lf 1466531) (lf 5436416071) (lf 132506789224625) (lf 13825065006)) (node (lf 35737416622097) (lf 1728595) (lf 4722911483303528562744) (lf 16241279043))) (node (node (lf 13624254603) (lf 136902151184553) (lf 138553297895580) (lf 3326245)) (node (lf 14429642887) (lf 4722659250934311747632) (lf 16040960171) (lf 131951596797976)) (node (lf 30239724199943) (lf 13893197963) (lf 134706483716275) (lf 117659958689846)) (node (lf 1466419) (lf 14564368595) (lf 8389615675) (lf 14362083414))) (node (node (lf 113809185431691) (lf 138001260109995) (lf 13060808269526108487714) (lf 3318163)) (node (lf 10537361555) (lf 1728707) (lf 16980517101) (lf 126454307012636)) (node (lf 12416524425) (lf 4058707078566841466894) (lf 112434676543674628493180980) (lf 15369453626)) (node (lf 1482805) (lf 4353854988144777674774) (lf 139105067245757) (lf 1876064)))) (node (node (node (node (lf 1597579) (lf 136355548954736) (lf 1597579) (lf 1597579)) (lf 100617327796375) (lf 136903762043093) (lf 974959)) (node (lf 12013756563) (lf 106115557187765) (lf 128108608413863) (lf 105562780467216)) (node (lf 1581213) (lf 127007486189767) (lf 16175194319) (lf 16107462768)) (node (lf 8707709976289488486540) (lf 62128917192777) (lf 7986896999) (lf 13826023502))) (node (node (lf 7305658333200028598407) (lf 66524279021593) (lf 1810525) (lf 8657969249)) (node (lf 100615582834835) (lf 9298010295745849426076) (lf 136904835915977) (lf 10200924184)) (node (lf 1417379) (lf 13490512009) (lf 1085498367650955440) (lf 827438)) (node (lf 106114751766673) (lf 102158438002440724053245970) (lf 136905641238713) (lf 16912449603))) (node (node (lf 11476885643) (lf 9150449853405299277976) (lf 6510338127) (lf 3350935)) (node (lf 1253401) (lf 106115557171377) (lf 15906463915) (lf 10940022812)) (node (lf 127005875298439) (lf 14832738507) (lf 138005018468531) (lf 126456051843126)) (node (lf 102816619602099) (lf 14832836821) (lf 16980599027) (lf 131955757547606))) (node (node (lf 13892706443) (lf 1126003273486450842) (lf 860261) (lf 3342691)) (node (lf 102814874558603) (lf 1679555) (lf 16980484269) (lf 138548935098396)) (node (lf 32438747504683) (lf 114912858267791) (lf 136905641320629) (lf 136351925076026)) (node (lf 12148170901) (lf 119311441649815) (lf 139104664395965) (lf 16643981408)))) (node (node (node (node (lf 1543626759) (lf 138555109113976) (lf 1543626759) (lf 1543626759)) (lf 828762948696850582) (lf 136903762043033) (lf 909375)) (node (lf 86321931657363) (lf 103916399665309) (lf 1071984270166999238) (lf 117657408552976)) (node (lf 10537345169) (lf 127008023109831) (lf 1974385) (lf 16644333688)) (node (lf 4058562945784431853606) (lf 114912858316945) (lf 7986798647) (lf 1597530))) (node (node (lf 900812294652559497) (lf 106115288719529) (lf 53332555816989) (lf 3187075)) (node (lf 14429659287) (lf 4362592303) (lf 136905372803241) (lf 10201096216)) (node (lf 1876137) (lf 14564270217) (lf 4501537042520553046098) (lf 16241279022)) (node (lf 132504104607913) (lf 133605092909203) (lf 136905574121656) (lf 13825212494))) (node (node (lf 95118293082253) (lf 4501284810151336230954) (lf 4722803383716721393744) (lf 3293509)) (node (lf 14563877013) (lf 106115490054320) (lf 15235375275) (lf 105563585773596)) (node (lf 1035927981061849222) (lf 15906513101) (lf 1126034063570387122) (lf 138550679928886)) (node (lf 133603213615283) (lf 14832803989) (lf 16846315707) (lf 786522))) (node (node (lf 360314359609671688) (lf 1548349) (lf 1941733) (lf 3309941)) (node (lf 414364153013288972) (lf 1876169) (lf 132507057627309) (lf 12483584058)) (node (lf 102815948431499) (lf 936862535504150670) (lf 139104933028021) (lf 113262583201856)) (node (lf 16443187381) (lf 972895731106496662) (lf 1139548161054572732) (lf 16108003440))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1499191) (lf 53332287348761) (lf 1056879)) (node (lf 1812127763) (lf 68723570860061) (lf 4353927054535982596134) (lf 3219847)) (node (lf 8117414155484147122316) (lf 1630279) (lf 7584210991) (lf 14362001443)) (node (lf 11879686315) (lf 53331750412365) (lf 9150688575524852891828) (lf 15369502784))) (node (node (lf 13355786375) (lf 66524279136309) (lf 51133398278219) (lf 8658067577)) (node (lf 954862087519248530) (lf 139101174472885) (lf 1071983720075411622) (lf 131951059927056)) (node (lf 811043) (lf 8486430125394151096454) (lf 132507057856721) (lf 12885426222)) (node (lf 35737416622125) (lf 941365585509941392) (lf 66528440393785) (lf 15436636262))) (node (node (lf 5033385995) (lf 136901614297241) (lf 139103053652125) (lf 3293463)) (node (lf 14429642899) (lf 1581121) (lf 9150666052578913616040) (lf 10201333784)) (node (lf 1368103) (lf 12175202411205714526218) (lf 138005152948435) (lf 12214362166)) (node (lf 1080961228892078224) (lf 5973385299) (lf 2056315) (lf 136353267253326))) (node (node (lf 1171471) (lf 138001394393267) (lf 576514084792107088) (lf 3244363)) (node (lf 50031738724379) (lf 811075) (lf 1126029664382959786) (lf 10469720092)) (node (lf 15637749927) (lf 44535523139655) (lf 68727597867123) (lf 117660227125306)) (node (lf 6863008549520194945170) (lf 4353854988144777773126) (lf 4722929499900524331068) (lf 16241279066)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 4353710854812276670486) (lf 66526963769417) (lf 1007727)) (node (lf 10403111059) (lf 68723839311901) (lf 128108608643271) (lf 9664053264)) (node (lf 10335993998) (lf 56630687883271) (lf 13503521126143398363182) (lf 1876131)) (node (lf 15906250925) (lf 62127843434513) (lf 8121147495) (lf 136352327729216))) (node (node (lf 11208417415) (lf 66524279136297) (lf 4501428942933745877018) (lf 8658034801)) (node (lf 47832446984199) (lf 139100905971869) (lf 136905372803303) (lf 85772107743256)) (node (lf 1859747) (lf 14027399367) (lf 1085498367919587536) (lf 14362001454)) (node (lf 62126769446959) (lf 50033618231379) (lf 4722911483303528431672) (lf 16241942642))) (node (node (lf 10403045515) (lf 136901614182553) (lf 138553297830044) (lf 3162411)) (node (lf 14429905047) (lf 576496490592567352) (lf 16846266595) (lf 133051108442136)) (node (lf 56628540203047) (lf 927853687049044106) (lf 134706483585203) (lf 12214550582)) (node (lf 32439284441139) (lf 14832804051) (lf 8255332443) (lf 14362124374))) (node (node (lf 9731956871) (lf 138001260044443) (lf 16309346531) (lf 3162467)) (node (lf 10537361547) (lf 1859779) (lf 16175177933) (lf 131951865233436)) (node (lf 15637881001) (lf 4058707078016750108686) (lf 112434676557187076642734132) (lf 126456320278586)) (node (lf 7852204085) (lf 4353854987594686316566) (lf 139105067180221) (lf 15435874400)))) (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (lf 828762948696850582) (lf 119311441764505) (lf 974943)) (node (lf 14161240211) (lf 106115557187757) (lf 131407143526567) (lf 9664225296)) (node (lf 1253521) (lf 113812943986823) (lf 1958119) (lf 16241279011)) (node (lf 26941189349415) (lf 53331750363153) (lf 7986896983) (lf 14362001475))) (node (node (lf 110512261177481) (lf 106115288719541) (lf 53332555817045) (lf 8657969217)) (node (lf 118207768879251) (lf 9298023808193998979228) (lf 136904835915945) (lf 100065759117336)) (node (lf 1482915) (lf 14564335817) (lf 1085497268139327664) (lf 1876014)) (node (lf 132504104607917) (lf 133605092925651) (lf 136905641107641) (lf 16913031292))) (node (node (lf 13624369291) (lf 1531963) (lf 6376087639) (lf 3178821)) (node (lf 48932092846089) (lf 12953559225) (lf 16040878251) (lf 10469359644)) (node (lf 819747502366670982) (lf 15906480331) (lf 133605898215603) (lf 131953610063926)) (node (lf 100617462112403) (lf 16443449557) (lf 2072827) (lf 133055269191766))) (node (node (lf 13892706439) (lf 1126003273486385306) (lf 958565) (lf 3211631)) (node (lf 12550627475) (lf 1745091) (lf 15906480301) (lf 376867)) (node (lf 32438747488267) (lf 113813078204559) (lf 139104664576213) (lf 138550948364346)) (node (lf 16443154611) (lf 118211661586583) (lf 139104127525053) (lf 16912449632)))) (node (node (node (lf 4764852231) (lf 101167352037526) (lf 136903762026649) (lf 778303)) (node (lf 117108257235091) (lf 139100906021045) (lf 1071984270166999206) (lf 9664413712)) (node (lf 12953297049) (lf 118211393151111) (lf 62129722499121) (lf 16912449571)) (node (lf 4058562945784431853582) (lf 132505178595529) (lf 7986667575) (lf 786499))) (node (node (lf 1138699) (lf 106115288719513) (lf 68725718605853) (lf 3293443)) (node (lf 100615582834823) (lf 4228341815) (lf 132506789159081) (lf 13087473688)) (node (lf 1482925) (lf 15638012041) (lf 4501537042520553046066) (lf 16643981358)) (node (lf 132503030800529) (lf 963886882651390098) (lf 136905573990584) (lf 15369617486))) (node (node (lf 774704907479523466) (lf 4501284810151336230938) (lf 436900847076180048) (lf 3342661)) (node (lf 14564139161) (lf 1597507) (lf 1126030764565872842) (lf 10469531676)) (node (lf 3825541159) (lf 15906611405) (lf 1099011914909499570) (lf 105565599039546)) (node (lf 102816619585683) (lf 16443416725) (lf 2056379) (lf 827482))) (node (node (lf 11879456911) (lf 35738222026805) (lf 2007269) (lf 3342709)) (node (lf 14832345243) (lf 1745101) (lf 9298240007367613317292) (lf 12886237248)) (node (lf 12550774955) (lf 1071971074416656526) (lf 136905641074869) (lf 117660629778496)) (node (lf 12685058197) (lf 118761685827734) (lf 1139548160517701820) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 16913309820) (lf 1138823) (lf 1138823)) (lf 4353710855362368127014) (lf 66526426882073) (lf 1056863)) (node (lf 5570224147) (lf 68723839311925) (lf 4353927054535982366758) (lf 83572547584016)) (node (lf 1269911) (lf 47834058006599) (lf 7449927759) (lf 14362632278)) (node (lf 12684992683) (lf 53331750412361) (lf 9298262528114529304756) (lf 126456722931776))) (node (node (lf 10134610055) (lf 35737953558569) (lf 67626206978131) (lf 8658067569)) (node (lf 954862087519273109) (lf 106115557073053) (lf 1908841) (lf 133050571571216)) (node (lf 1368227) (lf 8486466154191170060422) (lf 132507057856689) (lf 548910)) (node (lf 26941189365777) (lf 1080978823360086160) (lf 66528440164409) (lf 16107044931))) (node (node (lf 9597722763) (lf 136902151184565) (lf 138553297895628) (lf 3178789)) (node (lf 118209782145171) (lf 35738356260921) (lf 16040960227) (lf 10201374744)) (node (lf 30239724216359) (lf 13893214411) (lf 138005152948403) (lf 13087719478)) (node (lf 1080969475564863632) (lf 7852433491) (lf 8389615731) (lf 138552290541646))) (node (node (lf 43433863553039) (lf 103916399583387) (lf 1859683) (lf 3342667)) (node (lf 50031738707987) (lf 1630403) (lf 1126030763894587562) (lf 10469769244)) (node (lf 12416589993) (lf 4058707078566841499718) (lf 68727329415253) (lf 12482986042)) (node (lf 8929043885775664726162) (lf 3468384250458863616022) (lf 139105067245805) (lf 16643981402)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 101717107957927) (lf 53332287234073) (lf 1007711)) (node (lf 12013723795) (lf 68723570810909) (lf 128108608643239) (lf 100065222246416)) (node (lf 1286297) (lf 98531217785703672605851654) (lf 1974511) (lf 15436374118)) (node (lf 15906349229) (lf 62128917192781) (lf 8121147479) (lf 138551351017536))) (node (node (lf 13355901063) (lf 66524279136281) (lf 4501428942933745811482) (lf 8658034785)) (node (lf 10256777027746147745798) (lf 139100905906333) (lf 132506789404873) (lf 10200834072)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1085498367919587504) (lf 737326)) (node (lf 62125695688721) (lf 63228026216531) (lf 4722911483302723125304) (lf 16643981379))) (node (node (lf 11476787339) (lf 7084382990303170461848) (lf 6510338139) (lf 3326251)) (node (lf 118209782145159) (lf 576496490592567344) (lf 15906660555) (lf 136349643374616)) (node (lf 100616656707719) (lf 5436448843) (lf 138005018599635) (lf 12214599734)) (node (lf 32439284424723) (lf 16443416787) (lf 8255332411) (lf 15369683030))) (node (node (lf 113809185431687) (lf 846779546229620890) (lf 8929260084949279064226) (lf 3228003)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 16175177901) (lf 133051376877596)) (node (lf 15637749897) (lf 114912858300615) (lf 139104933028083) (lf 131953878499386)) (node (lf 12416622771) (lf 119311441748167) (lf 139104664527069) (lf 16107044960)))) (node (node (node (node (lf 1597587) (lf 136355683172466) (lf 1597587) (lf 1597587)) (lf 101167352135846) (lf 136903762043081) (lf 974911)) (node (lf 14161436819) (lf 106115557187741) (lf 127008828350631) (lf 13087408144)) (node (lf 1581209) (lf 127008023060679) (lf 1958095) (lf 16241680498)) (node (lf 61026184060971) (lf 62128917192721) (lf 7986896951) (lf 14362894422))) (node (node (lf 900812294115631238) (lf 101717107974297) (lf 53332555817037) (lf 8657838145)) (node (lf 10268893319) (lf 4362592315) (lf 128108608430249) (lf 102264782405656)) (node (lf 1417385) (lf 15638077641) (lf 1990771) (lf 15435874350)) (node (lf 132503030833297) (lf 118211795902611) (lf 136904835801273) (lf 117661569302606))) (node (node (lf 13624500363) (lf 33539064487979) (lf 6376087631) (lf 3227973)) (node (lf 12416393367) (lf 12953559217) (lf 16846184651) (lf 100066027552796)) (node (lf 1035927981128999074) (lf 13758980237) (lf 1126034063570518226) (lf 133053121708086)) (node (lf 133602945179827) (lf 14564368533) (lf 16980598971) (lf 136353804124246))) (node (node (lf 927820697673220230) (lf 9224218816401005428890) (lf 1876195) (lf 3285391)) (node (lf 12550627467) (lf 1679561) (lf 139104396091597) (lf 1335342)) (node (lf 10994466657705893576714) (lf 131405532684431) (lf 139104664576181) (lf 12885450816)) (node (lf 12685090997) (lf 118761685926086) (lf 1139548161054703836) (lf 15436914790)))) (node (node (node (lf 2617434119) (lf 100617260679318) (lf 136903761928345) (lf 4722915986902753198142)) (node (lf 99516339626131) (lf 103916399599773) (lf 8781695141208057757862) (lf 9664462864)) (node (lf 12953264273) (lf 127007486173319) (lf 132507192107185) (lf 16912769148)) (node (lf 4058562945784431820814) (lf 132505178595473) (lf 113038991888536552793096246) (lf 1597536))) (node (node (lf 2885787659) (lf 136902151184567) (lf 53332555702301) (lf 3326211)) (node (lf 118207768879239) (lf 4228341807) (lf 136904835670185) (lf 113259898847256)) (node (lf 1876141) (lf 1663051) (lf 4501537042520552914994) (lf 16912449582)) (node (lf 132504104607889) (lf 1089987672217763986) (lf 1121530463204868280) (lf 126457662455886))) (node (node (lf 918820095555379338) (lf 4501284810151336165402) (lf 576514084926357592) (lf 3162439)) (node (lf 119309428007049) (lf 581699) (lf 1126030764565872810) (lf 13087506460)) (node (lf 11879653543) (lf 14832738445) (lf 9224471048769685307570) (lf 12482797626)) (node (lf 133603213631667) (lf 9003002018649834406036) (lf 2072701) (lf 1876058))) (node (node (lf 14026940553) (lf 35738222026797) (lf 1892455) (lf 3252619)) (node (lf 121508719730843) (lf 1876173) (lf 1957999) (lf 1335363)) (node (lf 12550758539) (lf 1071971074416623758) (lf 139104664330421) (lf 12885639232)) (node (lf 16443220149) (lf 118211594469526) (lf 1139544861982818492) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 4353710855362368126998) (lf 66526963769429) (lf 1056831)) (node (lf 10403094675) (lf 35738221912093) (lf 4353927053985891008550) (lf 85771570872336)) (node (lf 1269903) (lf 56630687948871) (lf 7449927727) (lf 1335386)) (node (lf 15906218155) (lf 62128917192783) (lf 9298276040562678857908) (lf 131954281152576))) (node (node (lf 11208351879) (lf 35737953558553) (lf 51133398278171) (lf 8658067553)) (node (lf 1237015) (lf 139101174472877) (lf 66528037642343) (lf 136349106503696)) (node (lf 1400995) (lf 1646665) (lf 132507057660081) (lf 1597486)) (node (lf 35737416622121) (lf 1080978823225868432) (lf 4722911483303528562776) (lf 16107724912))) (node (node (lf 10403029131) (lf 136901614280857) (lf 121510263619740) (lf 3309861)) (node (lf 12282159239) (lf 35738222010417) (lf 16040960203) (lf 126454038577176)) (node (lf 56628540153895) (lf 13758980235) (lf 134706483716307) (lf 113261912113206)) (node (lf 1080969475564830864) (lf 7852499029) (lf 8389615707) (lf 14362034262))) (node (node (lf 9731956875) (lf 102816351084699) (lf 13060754226330580041762) (lf 3162451)) (node (lf 50031738707979) (lf 1663171) (lf 1941613) (lf 15369207836)) (node (lf 15637815465) (lf 3468348217263261270030) (lf 112434528969722038816768052) (lf 12483035194)) (node (lf 8929061900174174208146) (lf 4353854988144777773078) (lf 139105067245789) (lf 16912449626)))) (node (node (node (node (lf 1335435) (lf 133057014022256) (lf 1335435) (lf 1335435)) (lf 101717107957911) (lf 66526963769369) (lf 1007679)) (node (lf 14161207443) (lf 68723570745373) (lf 131407277777063) (lf 102264245534736)) (node (lf 1286289) (lf 118211393167559) (lf 16175194343) (lf 16107044899)) (node (lf 15906218125) (lf 53331750395921) (lf 8121147447) (lf 13825065027))) (node (node (lf 13356032135) (lf 66524816023577) (lf 4501428942383386017818) (lf 8658034753)) (node (lf 10268893331) (lf 7084401006900703232156) (lf 132506789404841) (lf 10939990040)) (node (lf 1384611) (lf 15638012103) (lf 1085498367919390896) (lf 786478)) (node (lf 62126769446929) (lf 50033618214931) (lf 136905641238745) (lf 16644595832))) (node (node (lf 13624270987) (lf 9150418326558640242840) (lf 6510338135) (lf 3162431)) (node (lf 7896026202252887867526) (lf 576496490592534576) (lf 15906660523) (lf 138548666662936)) (node (lf 127005875314855) (lf 14027432139) (lf 138005018599603) (lf 15369420854)) (node (lf 63225878470707) (lf 14295916693) (lf 8255135803) (lf 126458199326806))) (node (node (lf 13892722831) (lf 1126003273486450858) (lf 827491) (lf 3309923)) (node (lf 102814874558611) (lf 1646787) (lf 16980484301) (lf 136349911810076)) (node (lf 1400875) (lf 114912858300559) (lf 136905641320661) (lf 133053390143546)) (node (lf 12685058227) (lf 119311441748119) (lf 139104664527037) (lf 16241279072)))) (node (node (node (node (lf 873787397950750854) (lf 138554706460786) (lf 873787397950750854) (lf 873787397950750854)) (lf 101167352135830) (lf 119311441666201) (lf 909407)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 131407143297191) (lf 113259361976336)) (node (lf 1581201) (lf 118210990497927) (lf 16040911055) (lf 16643981347)) (node (lf 61026184060967) (lf 132505178595533) (lf 7986798679) (lf 737347))) (node (node (lf 900812294652502150) (lf 136901614297269) (lf 68725987057755) (lf 3162371)) (node (lf 12282175639) (lf 4362592311) (lf 136905372803273) (lf 105563317338136)) (node (lf 1482921) (lf 15638143177) (lf 65428794531891) (lf 16107044910)) (node (lf 106114751733905) (lf 133604958691475) (lf 136905574121688) (lf 13825163342))) (node (node (lf 42333143965709) (lf 33539064422427) (lf 6376054863) (lf 3260741)) (node (lf 14563877015) (lf 12953526449) (lf 16846184619) (lf 102265050841116)) (node (lf 1035920284480454790) (lf 14832771277) (lf 1126034063570518194) (lf 136351656640566)) (node (lf 102816485367955) (lf 16443482325) (lf 2056435) (lf 138552827412566))) (node (node (lf 1187857) (lf 1126002723126591642) (lf 1908965) (lf 3277173)) (node (lf 837755303000948874) (lf 1745097) (lf 139104396091565) (lf 12215148598)) (node (lf 10994520700901422022666) (lf 1071971074416656582) (lf 139104933028053) (lf 13087801408)) (node (lf 12416622741) (lf 118761685926038) (lf 1139548161054703804) (lf 16107044965)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 977398781112287384) (lf 2056431)) (node (lf 954848893111279762) (lf 139100906021037) (lf 1044962122311188646) (lf 15369109520)) (node (lf 105563586494608) (lf 127008023044231) (lf 132507192074449) (lf 12214255662)) (node (lf 4058562945234340462606) (lf 132505178579089) (lf 2039929) (lf 1876163))) (node (node (lf 1812062219) (lf 101717107875993) (lf 68725987057693) (lf 3350935)) (node (lf 118209782161559) (lf 4228309039) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 1876149) (lf 50033081294923) (lf 4501537041969656250418) (lf 102266795671606)) (node (lf 864788446778294416) (lf 1089988771729391762) (lf 136904768684216) (lf 131955220676686))) (node (node (lf 918828891648401546) (lf 103916399648939) (lf 576514084926357584) (lf 3162443)) (node (lf 7969822186296669536392) (lf 614467) (lf 1071986468854513834) (lf 113260167282716)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 1126033512673722546) (lf 13087752250)) (node (lf 133602945163411) (lf 1761367) (lf 4722929499901061333084) (lf 15435874394))) (node (node (lf 14027202705) (lf 35738222026781) (lf 65427854647335) (lf 3277175)) (node (lf 12684861589) (lf 1876181) (lf 7584211047) (lf 1597603)) (node (lf 837764100167843978) (lf 1071970524325265550) (lf 9298276040563618513108) (lf 12885688384)) (node (lf 16443154581) (lf 1777753) (lf 1056891) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206e34e81ad0e5d 0x20760d681af0e45 0x207434581ab0d21 0x207e2808364903b) (w 0xe1c280845106c9 0x13fc28087bc9043 0x209619983009047 0x1cd2413c58b0901)) (q (w 0x1cda414c8070a06 0x20a641484ff0a0e 0x121a415c1a9059d 0x129c3f8482d8296) (w 0x103c363482f8fd6 0x1fb420786c89063 0x20c43f548339022 0x11ac24c48319016))) (q (q (w 0x105e20b8300906b 0x20de253858b0b4d 0x20e615c82b70e3d 0x187241dc22f059d) (w 0xe54350483d8b9e 0x57c10b483f900e 0x210e27f861c9083 0x8a410248458b16)) (q (w 0xbac26d4847856e 0x58c261484985ce 0x2136012837c9097 0xdf4427c34f1049) (w 0x214e0a5819890a3 0x66242ac38108c1 0x6ac167485782de 0x1f8421c86ea90b3)))) (q (q (q (w 0x217613f86ea90b7 0x118242fc4a50b4d 0xaf43914861872a 0x219605e83fa90c7) (w 0x219e15a82b70e7d 0x21a62c5858d0f9d 0x21ae226844f0f8d 0x21a440585970fa9)) (q (w 0x1f2422987d890db 0x1634395486f90d6 0x166c3ab48718e76 0x163c3a448738b1a) (w 0xdfa43ac8730faa 0x163c3a8485190a2 0x166440548778b16 0x1c8243bc8770eae))) (q (q (w 0x1b8243cc2b9056a 0x1f1c35f8439021a 0x118422f8401081e 0x4a40f0801690f7) (w 0x21fe065810a90fb 0x220619784910981 0x662441c1f90b0d 0xd6429648858356)) (q (w 0xda443c61f0a62 0xccc1fd48898042 0x129c2d6488b8656 0xc8c1cb8300911b) (w 0x125c1fd488f8656 0x7b40f148918c42 0x6140c385f69127 0x225e14082ca912b))))) (q (q (q (q (w 0x16fa44cc4e90a55 0x15b42ac489b8832 0x227e27484da913b 0x22863c682950ee5) (w 0x228415482a10eb5 0x1e5438280169143 0x229615a82cc9147 0x229e3b285c70ee5)) (q (w 0x22a63ad86350ecd 0x1df2455c6290fe5 0x5a456c7d90c6a 0x5a383c7990e0e) (w 0x5a457c71d0f66 0x5a37dc7770df6 0x5a384c7090f3a 0xdda37cc75f0df2))) (q (q (w 0x104c20b48b18632 0x1c1c03887b6882f 0x1c2403887b89167 0x22de10f8208916b) (w 0x1c2e180870b002d 0x22e63f4844d0fb9 0x22ee3f9844d0fcd 0x22f623c847b0be9)) (q (w 0x1bde3a286f7002d 0x1dec3a482290fa9 0x1d242008756917f 0x10642dd48c18e9a) (w 0x23160b181409187 0x1d343bf82290fe1 0x1f242c687f0918f 0x232e12182169193)))) (q (q (q (w 0x502466c5c50bc1 0xbb2382c7cd0e0a 0x11ec2fb48cf8ca6 0x1c740a048d188f2) (w 0x18fc324471d900a 0x15b42dd463f825a 0x234e2ea86208c93 0xa4c16c818304dd)) (q (w 0x11ec2b888c491ab 0x231609285bb0b7e 0x11d446bc47b0aad 0x236e026827691b3) (w 0x2376384844d0e0d 0x1ca246fc0710df5 0x4a410e48e180e2 0x3cc38348e3824a))) (q (q (w 0x237c3bc48e581ea 0xb9417483fc91bf 0x23a615f872291cf 0x23ae3c585890f11) (w 0x23b63a6858f0fe1 0x23be3bd85930f11 0x155a478c4fd0c41 0x11ac26e48f38ada)) (q (w 0x23de1d6842a91eb 0x1f3a47cc56d0b6d 0x1fc247dc7d10956 0x1fc247ec6270c46) (w 0x1e2a47fc62b0c62 0x1fc2480c77f0c5a 0x240648086350c5e 0x240e3a6862d0ead)))))) (q (q (q (q (q (w 0x241639a84ab0e6d 0x1bc2483c2e50649 0x1dba484c28104fe 0x1cf2485c6ed04fe) (w 0x1de2486c6d30516 0x2446391890f8a12 0x244e37a8727002d 0x238e47388e3002d)) (q (w 0x1c063c88701002d 0x202a0f8c1f10145 0x155248ac7eb0c5a 0xfda48bc47508f6) (w 0x4940ab4919876a 0x14b419a84c082af 0x15140f3491b8a5e 0x16443e9491d83e6))) (q (q (w 0x18b4408491f8b2e 0x16e247fc8ff0fda 0x85a490c47708f6 0x14c2491c0b103b6) (w 0xe9a492c333066e 0xdf41bf8333069e 0x1cac200873a924f 0x1fcc21d87d89253)) (q (w 0x634270492b8dca 0xd6427d492d830a 0xbec1d3492f88f2 0x158c2d5493185ee) (w 0x24d618e837c9267 0x93a49bc28b0595 0x96a49cc1350276 0x1c07b493b839e)))) (q (q (q (w 0x24fe0b281be927b 0x1f7a4a0c15f02a9 0x16aa4a1c74b0296 0x11344594945881e) (w 0x7b40fa82709167 0x25260e7820a928f 0x252e3dc84550fb1 0x19144a6c6810c6d)) (q (w 0x1a6a4a7c12d0006 0x1b0a4a8c8e500d6 0x1fc44638115045a 0x6840ce49538406) (w 0x255e0d4819a92ab 0xa4acc2831199 0x241a31bc6390c6e 0x8b44a246398656))) (q (q (w 0x256e1168208928b 0x18e61bf863906f5 0xb2a4aec1a10599 0x684167495f84f2) (w 0x89c11486cc92c3 0x556092815492c7 0x6e44b2c2b105b1 0x1eda4b3c135026e)) (q (w 0x252e4a5844d08a2 0x67a4b4c39b0601 0xa0c2f0496b8296 0x1834302843f12db) (w 0x25c6053810a92df 0x11b6095847508d9 0x25ce028805309c9 0x14b429783350745))))) (q (q (q (q (w 0x25de0a5819c92eb 0x13724bcc229059d 0x52c102497b89d2 0x25fe13f82ca92fb) (w 0x17d24c0c1cf0409 0x18c0cd498389d2 0x261e0e7853e930b 0x160a4c4c3d30b05)) (q (w 0x262e2fd85f503fa 0x263611681150d7d 0xb624c7c95b0d85 0xe6c1be49918472) (w 0x2656256852a9327 0xb324cbc39508c5 0x11343ef499984f2 0x22cc45a499b8fd6))) (q (q (w 0x22ce4a5836100e6 0x26763b2844d0ecd 0xf5c2fd499f81e6 0x194c34086669343) (w 0x197e340865e8ccf 0x244a4d1c0a90d85 0xa5c2fc49a580e6 0x1cdc0d486a2934f)) (q (w 0x26a24d5c1ab1353 0x8b43c549a9903a 0x1cc015810a935b 0x7dc1ea80a4935f) (w 0xd1418041f7812e 0x26ce226877c9363 0x1dfa4dac30f07f5 0x21040ab49b39366)))) (q (q (q (w 0x26de28a837a9083 0x26e628b831906fd 0x1b62458c5171161 0x129c2d449bb8506) (w 0xac01783fc937b 0x27061e88300937f 0x270e1ab888b07ee 0x237e3bc807311bd)) (q (w 0x13024e2c02f07f5 0x271e295852f02ce 0xc024e4c31b07f9 0x4d412849cb865a) (w 0x273e27385de939b 0x16124e8c3cb0601 0x274e2db85bf03f2 0x7124eac5630b51))) (q (q (w 0x120a0e2c1c7026a 0x275e25281c78296 0xfd24ecc1cf0a79 0x129424249db86da) (w 0x16ec0b584be93bb 0x176c26d49df8b6e 0x278e0af815693c3 0x5a4f2c8410439)) (q (w 0x194a357c6bb0d5e 0x1aee1768003129a 0x25360e581cd129d 0x274a097c12f002d) (w 0x155a4f3c5b708f6 0x77410e49e988ca 0x27b610f821493d7 0x9da4f7c1ad0339))))))) (q (q (q (q (q (q (w 0x27ce30f89f183ba 0x187c4fac29304e5 0x27e62b085e093ef 0x1b824fdc3d30be9) (w 0x1cb24fec7c701c6 0xaca4ffc72b08a6 0xc022f8c5f103fa 0x1cba019c1390066)) (q (w 0x1e32500c72908a2 0xc82501c6270c6a 0xbec2254a05865a 0x105c43244498892) (w 0x21961eb85548897 0xb2a503c27f1149 0x1172504c60f0bfe 0x282e30685ff0806))) (q (q (w 0x283625e84150b6d 0x283e2db816b0b75 0x202508c5cf0fc1 0x23d21aec35706ba) (w 0x163c4a248f58a26 0x17640ee855e9427 0x285e24a846c942b 0x187250cc1d3042d)) (q (w 0x189c30e4a1b8b12 0x173c47b4a1d889a 0xcfc1a086ba943f 0xcd419584a08683) (w 0x24de31489369443 0x288e0f9854b0b05 0x1872512c62f0595 0x28a641c8a278c66)))) (q (q (q (w 0x1294515c5610b4d 0x28be0dc852c945b 0xcc60118331006d 0x262a518c4ab0a61) (w 0xeac35d498b8c3e 0x129429846bb875e 0x8bc16785ad0342 0x14b427c83009467)) (q (w 0xd6426f4a35924a 0x28de199884f0602 0x9ba51cc5d70779 0x16b251dc1f303fa) (w 0x188251ec4a7081e 0x17442fa4a3f8bb2 0x290e18c83fc9483 0x2916029804b06f5))) (q (q (w 0x1872523c22f0b59 0x13bc26d4a498b16 0x1bc1be4a4b868a 0x293e0ee8556949b) (w 0x1c8a528c4e90e79 0x13b40a04a53837a 0x295e21c845c94ab 0x27c252cc5c70e79)) (q (w 0x126a4f8c5d702fa 0x117252dc14f095e 0x10dc22e4a5d881e 0x29861c4846094bf) (w 0x55a531c43108b9 0x10dc2ef4a6582ba 0x29a621f845c94cf 0x1cd4535c5050c39))))) (q (q (q (q (w 0x1cf415086d294db 0x1cf2537c4370872 0x29c62b0857314ce 0x534539c23f0435) (w 0x15cc52c8a7094eb 0x196e32d82ec94b3 0x126a538c5c90c39 0x175c3104a77805e)) (q (w 0x188253dc51514f3 0x129c4134a7d8a2a 0x2a0639b882914ff 0x29565078a5513bd) (w 0x1cd2541c8930b75 0x1c40854a819502 0x2a1e1c0845e950b 0x1162544c5230b6d))) (q (q (w 0x2a3639e8a8b886e 0x2a3e22a88390c39 0x1554548c4c50c41 0x2a562e3861c9527) (w 0x2a5e28284a70901 0x139c52c85d71525 0x2a4e0be887c94b3 0x29663968a590e5d)) (q (w 0x5a54cc28304b5 0xfdc191808d0692 0x38c12d4a9b87ea 0xb41fb4a9d8506) (w 0xa41bb4a9f87ea 0xe0422c4aa186f6 0x2a9612185ba9547 0x2a02553c73313bd)))) (q (q (q (w 0x19a4181866f08d2 0xbb4036865906fa 0xe441ca838d0d16 0x1cc437987250702) (w 0x2aa60dc82d8871b 0x1cdc555c6310e5d 0x1cf4313872e955b 0x296652c8aad09d2)) (q (w 0x2abe54f832307e9 0x1554558c5610bbd 0x2ace39e86250bae 0xc961bb8aa10649) (w 0x2aca55ac3ff08b1 0x1cdc27385d71522 0x1cf421b85c709d6 0x1c9c52c830109de))) (q (q (w 0x2ad44ef4a598e66 0x29643974ab38e66 0x2ade015815694b3 0x2ada55cc215042e) (w 0x2ade10a8217026e 0x116252cca590e59 0x152c5594abb870e 0x2ac2559c7370c62)) (q (w 0x2acc2ab4ab18c62 0xe1c5588621098a 0x139c2eb8a7b0e52 0x962558c73714b2) (w 0x10dc5584ab38502 0x1134277873d0b8e 0xf241e689de9563 0x1c9c3998ab10602)))))) (q (q (q (q (q (w 0xe1c22f4ab194b2 0x113428a8729157b 0x1cf431084370c62 0x1cdc39785d709de) (w 0x2b0618383e2957f 0x1ca428a88550649 0xecc39589291582 0x1cec2c58abf0602)) (q (w 0x1ccc39b86311562 0x1cd452c83a90e4e 0x2a3a42ac72f089a 0x8dc39487230a0a) (w 0x16ec52a8325048a 0x1c9c39986f51512 0x1cf42e386270a1a 0x1cd4395859709d2))) (q (q (w 0x189c2268aa294ab 0x2b043944a89886e 0x29544948a89064a 0xf241e6872b0b2e) (w 0x13ac39e83010766 0x1ccc42a850d09d2 0x1cd452c83a90e4e 0x2a9a42ac72f089a)) (q (w 0x295652c83cd0792 0x1cda544c44d0851 0xd2400b8461071a 0x1cec4948ac10e52) (w 0x1bd439b863114aa 0x131c22683a90a6a 0x1cac2cb83b70782 0x1c9c1a983010766)))) (q (q (q (w 0xe3639a8a590e66 0x1cf42e384370851 0x215419e838d09d2 0x1cbc52c83a9089a) (w 0xf0628a8324871b 0x194a1c6c38d0e59 0x131e176866b0d02 0x1882329c33d0851)) (q (w 0x24a422e48558a1a 0x296655d872894ab 0x29e2547c08f042d 0xe361c68aa78a26) (w 0x12cc24d815f0b7d 0x195632a82ec9563 0x126424d802f0641 0x2b0e18e84a2957f))) (q (q (w 0x212e24c884b0945 0xdf2562c4ab0b6d 0x10dc5444ac7804e 0x2b26070842a9513) (w 0x1162545c44d1515 0x15b45208acb8862 0x11341c68a8b0e7a 0xe1c3938aaf07fe)) (q (w 0x2b3628a87370e52 0x2a34567c56d1481 0x298e5318ace951b 0x2b363968acd14f1) (w 0x1cba568ca7d155d 0x16cc10b4acd959a 0xe1c227845895a7 0x100c08a86b095ab))))) (q (q (q (q (w 0x1ca4514872315aa 0x165c414873714fa 0x10dc395844f0e6a 0x1872514c72d0b8e) (w 0x28a43974ad79052 0x1cdc5558acd0bae 0x27fc52c872e9453 0xd441ab83ff0782)) (q (w 0x15b456789df0862 0x1c9c1808a290e7a 0x1cdc5558acd0e66 0x58c25f4a29871a) (w 0x86c56cc5bf14b3 0x100c3588243016e 0x29ec3948ad507fe 0x1cac39b8aab0e66))) (q (q (w 0x2aac566872d086e 0x28a63978a290e6e 0xf043978ad50e51 0x10c41a8835707fe) (w 0x1cf42b68acf13be 0x1ccc39383011452 0x1cdc5558acd0e56 0x296410d4a29871a)) (q (w 0xff405f84209557 0x19641764acd87ea 0xe1c31584588cb3 0x2b6e21b872c95ab) (w 0x7cc2c34ad595aa 0x209a56ec5550abe 0x2e42104adf860e 0x209c18183f507fa)))) (q (q (q (w 0x14541a284db08ca 0x1c9c180838d0bae 0x1552413c73b0e66 0x18ac2eb84651456) (w 0x1cdc39a84a70b16 0xc0c05c83fc8c57 0xffc210862b1502 0x20a43938827155e)) (q (w 0x1cdc514873b094e 0x8bc16548278e6a 0xc1c3158a809457 0x1cd44948a7d0e52) (w 0x1cbc2eb872b0e76 0x17ea315ca29104e 0x29bc22c48279596 0x143453c4827904e))) (q (q (w 0x117a315c62b1453 0x18b422c4a81886e 0x2b861ff845c9597 0x2a0a333c66705d9) (w 0x5c270817d0196 0x2abc0468a9b0a2a 0x1bd420883f7153e 0xf4454646f58e4e)) (q (w 0x2ab44ef838707fe 0x145428687290e6e 0x29e42b7838d0e66 0xe3437a872f13fe) (w 0x175c315856f0ab2 0x2a1c29746f58e5a 0x120618384809507 0x2a362e780e30859)))))))) (q (q (q (q (q (q (q (w 0x1cdc54dc50d138d 0x24a456588370702 0x1ccc21b8a7b155e 0x1cec39a838d0e4e) (w 0x1cf41e985610dea 0x1cbc396862b0ae6 0x27fc3938ad0906f 0x18ac2eb83d3106e)) (q (w 0x143456a8736906f 0x1cbc53e87290c42 0x1cf41ff86f50e76 0x175c31583d10bea) (w 0x2a5a315c38d106e 0xaec39049ff8b16 0x1cac2538ade952f 0x14343948aaf0e6e))) (q (q (w 0x1cd439384fd0a2a 0x155423286f50e76 0x188431585d7106e 0x29f4500462b8bae) (w 0x20e2315c5d70c56 0xe9a41bc87903ba 0x1541a54a0180de 0x20e2556c4dd09b6)) (q (w 0x18b43974ad18196 0x10dc2fa873c95ab 0x2b543154adf8862 0x14b2315c6f50e76) (w 0xc641fa46f5894a 0x2b8e289862095ab 0x14aa315c5d70c56 0x1d40854ae58956)))) (q (q (q (w 0x2ba61178a2495cf 0xb3a575c30306d1 0xac10a4aed844e 0x9743904aef842e) (w 0x2bce11e85ba95e3 0x2222236c2eb08d9 0x2240f8488982c2 0x285e1728a1683e3)) (q (w 0x54a0f3c12903cd 0x4940ac4153824a 0x15fe23d857e82b3 0x160a1ddc2e90775) (w 0x11ec2c2458388f6 0xc8617283208b0b 0xef20f2c12903c9 0x49c0bf43bd85d2))) (q (q (w 0xd2e173834a82ff 0x22021dfc2e9077d 0xb94191488188ee 0x160623d85808647) (w 0x220a0f1c12903c5 0x11ec2c3488388f6 0x213e173884e8b0f 0x130a25fc477097d)) (q (w 0x11e427d44c388ee 0x130623b84c089f7 0x2472449c1291125 0xb0c4d4491d8252) (w 0x269603889a49353 0x26224a0c1251281 0xb94502498988f6 0x288e23d8a22940b))))) (q (q (q (q (w 0x28e247ac5d711e9 0x4840ba4a3985d2 0x15a6239856882eb 0x5da1a1c2df0685) (w 0x11cc2b541778242 0x159e23985668ad7 0xc321d8c2e10761 0x48c233430d85ba)) (q (w 0x48e091846888cf 0x29d2234c62d1425 0x18c44304a138176 0x223e172888e94eb) (w 0x28724e1c8e71385 0x21ac43d4a1d8b8e 0x21ee15d820a90d7 0xd0257ac44f07d1))) (q (q (w 0x18d422e434185be 0x2be6228846095ef 0x1aea52fc44d14bd 0x18c422c46bb85c2) (w 0x2bf6226842a95f7 0x187251ec62d1479 0xad444b4aff8b36 0x2b2e2008aca912f)) (q (w 0xa4cbc631132d 0x18f4001463b8c76 0x18f6322812c8007 0xb02096c6470259) (w 0x195c17642c18c9e 0x142e339850a85db 0x19aa2cec67f0b39 0x1a0432e46458d02)))) (q (q (q (w 0x190634086408c8f 0xb02325c6810c95 0x1a0c33042c18d02 0x195e33e866c8c9f) (w 0xbb232ac67d0ca9 0x19a432142ed8cea 0x18ee334863a8c87 0x193232cc6690cb1)) (q (w 0x1944001464d8ca2 0x49609280168007 0x5a099c133002d 0x49c00b412b8256) (w 0x4a60948016824f 0x5a098c131002d 0x1c3400b46518dfa 0x198638a80168cbb))) (q (q (w 0x5a334c711002d 0x1c6400b466b8da2 0x5e34480168cdb 0x502004c0090281) (w 0x4c0a0400f801e 0x50637f81408027 0x48a233c2e308cd 0x11bc233412385c6)) (q (w 0x48e237812288cf 0x288a237c1631101 0xbac0954673879a 0x194616d86508257) (w 0x19720a0c79f0281 0x1eac330465d8f46 0x19a63d386688cc3 0x19b2335c6dd0cd5)))))) (q (q (q (q (q (w 0x1a5400b466d8f5e 0x19d62c78846802f 0x297a33ec62d10d5 0x114c50f467f8c4e) (w 0x1a0e2c58a3c8d03 0xdda344c4571595 0x8f438f46958606 0x224a368c2bb0e46)) (q (w 0x174431046dd841e 0x1bfe013821c8dfb 0x1c3600780090251 0x1b4a388c22f12fd) (w 0xd6c297471581c6 0x8540638a648e33 0x23c4f2479f842e 0x166430e4847800e))) (q (q (w 0x220614088a490d7 0x219250fc4f5138d 0xf342af48658796 0x143c3104a238aae) (w 0x299628b8620947b 0x18fa565c0ed04e1 0x3040954b018512 0x23c1dd4b03818e)) (q (w 0x2c1e04a83ba960b 0x14ba584c1510435 0xa041664b0b92c2 0x4c0048912961b) (w 0xea42ac4b0f801e 0x27a2589c1c91623 0x30410b49e98392 0x14c258bc1df162b)))) (q (q (q (w 0x17ea4aec4ab12ba 0x3344894b19852e 0xc7c4894b1b818a 0x2c7e18f83fc963b) (w 0x18824e7c9cf138d 0x9245874b218a22 0x14ba591c733048a 0x1b42592c5e309ce)) (q (w 0x10aa368c72110f2 0x241c1be4b2781c6 0x2cae2e5861c9653 0x1782596c34906f5) (w 0x158c2e5843b0516 0x31c0608912965f 0x2cce280861c9663 0x14e2446c22f1119))) (q (q (w 0x2cde2328b358ac2 0x2ab259ccac10e69 0xeb45604b3b89d2 0x140388b289583) (w 0x2cf602789129653 0x2cca59fc21f059d 0x18725a0c73b0b12 0x10ec4ac4b438b9a)) (q (w 0x2d16599873692b3 0x17e427881f5161d 0x15dc50785bb0bea 0xea41fb4b478e66) (w 0x2d2e276852c9693 0x211a5a6c27f0599 0x2d3e1de8847812a 0x160a5a8c1fd0bf5))))) (q (q (q (q (w 0x172c2144b5383fa 0x2d5e01483fc96ab 0x17ea42fc85f0a55 0xfda5a9c5f516a6) (w 0xd4426d4b598196 0x14b40d088a496b7 0x2c3e3998b0e96bb 0x1c8c58784af16b9)) (q (w 0x29bc15482ad0e42 0x2b7c2fd857504f2 0x1b4c218850f09ea 0x6245874b5d8872) (w 0x2d861c4845a96bf 0x260a1d8c6670761 0x11ac2a389c706ae 0x194c26d46678a1a))) (q (q (w 0x10c453785fa96c7 0x5f458e884a96cb 0x1ccc47a846b0a26 0x2c7631583b9071a) (w 0x2c3a55dcabb0e6d 0x14ac4c184af0aea 0xd3c1a8817b138e 0x1c9c55684db09ba)) (q (w 0x2d9e286838d0e66 0xf8c214836308b1 0xfda5b4c3ad06c7 0x110c1804b6b8172) (w 0xea45b54b6d8882 0x144c1d48b6296df 0x17ea5b1c62b08d6 0xd440bf852f0312)))) (q (q (q (w 0x137426d8347069e 0x11ac1c68aad16ce 0x141428087350e6e 0x2dc6394872709fa) (w 0x271a4fdc3d113f5 0x2dce399850d16c6 0x2d4a5bac1b5161d 0x171c5a24b7793f6)) (q (w 0x2dee571873496f3 0x2de639d8b790b16 0xfec1fa808f0779 0x1a2a5bfc31516fb) (w 0x2e0622f83890226 0xc5428784ad0931 0x103c5c086b09707 0x14ea5c0c45d0e76))) (q (q (w 0xea42154b8588ca 0x4343694b8781c2 0x1cec20786b10872 0x1a2a5c5cb811713) (w 0x2e3623083890232 0x28ce2978a3314a5 0xbdc4fd83cd155d 0x187c287898b0bea)) (q (w 0xe041c4868b1466 0x29445c686b108c2 0x14d41b087330e4e 0x262e39d873d0b12) (w 0x1a2c08c8a330d61 0x13a423083810712 0xf8c18387350a1e 0x16244c5872b075a))))))) (q (q (q (q (q (q (w 0x10e436984310e76 0x1cdc5c084370e7a 0xfea4c5cb8b1682 0x1cd438f8315017e) (w 0xe34599858b0b1e 0x28ce20786b107fe 0x2d8a528c0b907f5 0x262c39c873d0ba2)) (q (w 0x294c18a83fa94a7 0x163c39a871f017e 0xffc5198b450b16 0x1ac44c587391252) (w 0x28ce39b873b081e 0x2de2529c2f51559 0x262c39c8a330bae 0x2d062358b829467))) (q (q (w 0x14142748a1d0e79 0x1ce41c68b410e6a 0xcbc195852a96f3 0x111c2ba8a409703) (w 0x59c0da8119161e 0x14ac34582f505ee 0xe041c48b730a5e 0x143439c85d708be)) (q (w 0x28cc5bc840f0d62 0x1cf439d898b1252 0x14bc19a852c9717 0x56c144812c971b) (w 0x7a424182cf059a 0x1cd458781230e46 0x12ec33781b5037a 0x1a2c5a081a1094a)))) (q (q (q (w 0x2dcc297852b0cb2 0x117c1c083830712 0x175c37987250e62 0x102c203850d0e72) (w 0x262c4948a3316f2 0x37a0adcb8b0e76 0x7642ab888303fe 0x128c0bf8b0f0042)) (q (w 0xc7c05e8183095e 0xee4489852f0a56 0x18ac1a382fb069e 0x11ac5a084db155a) (w 0x56c282873511ea 0x14345bc8b8b0bba 0xffc1b087270bae 0x1ac44c587391252))) (q (q (w 0x56e519873b081e 0x2c3a0f4cb410719 0xfe40ea849514e6 0x15cc1d985550ab2) (w 0x174427a84f70602 0x7fe05f87330e4e 0x2c3c144c235042d 0x12841fc814f0aa6)) (q (w 0x7fc2568b83062a 0x139c2ef873d09ee 0x2fc39a850f0e72 0xc7c0a884a283ff) (w 0x18ac1a383b91226 0x11ac5a084db155a 0x7fc28787270bae 0x163c2d087350e3e))))) (q (q (q (q (w 0xffc1b0815b0b16 0x1ac44c587391252 0x56e519873b081e 0xdaa0ffc5131069) (w 0xd0431b842d007e 0x48c1f48487003a 0xe0c32c88cf0cde 0xd8c1d583af08b2)) (q (w 0x7639a8505060e 0xc241f4801906d5 0x56e0ad845c8613 0x144c1a0c46b09b5) (w 0xeae5c4815a8707 0x7ae2d681eb0ad1 0x12821d7c3b30aa9 0x2dc224ac315029e))) (q (q (w 0x17441b0861d1682 0x1cf45a2898b0e72 0xeba31bc15b086e 0x169a1d7c5d10ae6) (w 0x18dc53641eb83d6 0xf8c21188208c6f 0x1ce40ff87348cdf 0x19dc0f584a5060e)) (q (w 0x19bc181830505da 0x10dc21a87250e62 0x11ac59d43058866 0x1c9c39a8b5d0a1e) (w 0x1cdc39c85d106c2 0xeac31b872b060a 0x10dc39e873b1316 0x9e4578467782b6)))) (q (q (q (w 0x10427485fb16ca 0xd941b583850d76 0xf8c21184270612 0x1cdc33b8505060e) (w 0x1cc431b872b060a 0x10d4218873b0de6 0x56c21b873d0ba2 0xc161d5898b0e72)) (q (w 0x21c42c581e90e69 0x262c39c873b060a 0xc04257849483d3 0xab41558573161e) (w 0x143c0f485fb15be 0x10c4399872716ba 0x1cf42e884390da6 0x262c39c815b086e))) (q (q (w 0x1c7c2c5873510e2 0x56e39d83050b1e 0x11820f4c5750aad 0x56c39b83870756) (w 0xc161c3846082b7 0x2262184c92908c1 0x33458f43658a1a 0x7fc19b83f48757)) (q (w 0x1cb2211c62b062a 0x7c406f415b82b6 0x128c197849a83e3 0x12564f98a3e884f) (w 0x2d7a31bc29704e5 0x17ec5c685750976 0x1cdc274898306ca 0x2ada25dc381070e)))))) (q (q (q (q (q (w 0x1a2233bc5871106 0x14342748b650976 0x109422c44bb8e5a 0x2b8c39a830707c6) (w 0x18ac25d8737070e 0x173c39086090b86 0x171c39e85cb0e72 0x18241f144258e5a)) (q (w 0x56c2e18ae28977 0x1a2418387348d13 0x1cec21283a90976 0x1096494872b02b6) (w 0x260c2a38a5316cd 0x2aea344c72709d2 0x24a42e1883590aa 0x1096212843102b6))) (q (q (w 0x11ac1a083511559 0x21c618f83fa8683 0x9cc44cc1ef03c9 0xfd24f9c2771317) (w 0xcdc1b24a339702 0x21f413b4a538666 0x13a45298a3294db 0x19e40f54a338a1a)) (q (w 0x116421a84330cb2 0xcfc26341eb894e 0xe1c4ff881f0246 0xfd4263c303067f) (w 0xe1c0f583ff080e 0xc9c51987350e6e 0x1c94398862b0846 0x108e39c873d0e5a)))) (q (q (q (w 0x209a33cc50d0d11 0x1cf42e787210b86 0xfea344c3870b8e 0x103c35880b9098e) (w 0x1a241ff840b080e 0x1cc458e838d0e6a 0x108c33c87370e4a 0x1cf439d8609084a)) (q (w 0x1c842e587390b8e 0x56c2e1872d0b9e 0x7642ab468986c2 0x12d42788b0f0aea) (w 0x144c18a81ff155a 0x12d617a872708d6 0x103c35883ff14a1 0x7ac20384c7103f))) (q (q (w 0x1a2419384b50e6a 0x108c33c8737070e 0x1cec1b087250e62 0x1c8421286090b86) (w 0x1cf42e587390b9e 0x7ae0ad872d0b8e 0x2d9c1d986670601 0x13a439987270c56)) (q (w 0xa842a385f68847 0xbdc5198447155a 0x1434274842305ea 0x207c22c44238e4e) (w 0x9ca263c4310e76 0xcfa333c17d01e2 0x2aec205833f880e 0x1c943988b1d0e6a))))) (q (q (q (q (w 0x1ce42e787210e76 0x2aea203c7370b96 0xc9c25a8735067e 0xe1c2638303080e) (w 0x1c9439884230e6e 0x1c842e1873b06c2 0x1ce42e3873d0b9e 0x10940ad872d0b96)) (q (w 0x244a0adc1eb0862 0x25a0f5c0bd0166 0x24410b40998132 0x101e1d48b38867f) (w 0xa4c205c17b04e5 0x109617b8b7e8847 0x12d60e483a90a79 0x8520adc15b0e5d))) (q (q (w 0x10fc22f44c783ba 0x1a2610f82ca8cf3 0x21c240fca8712b9 0xc5c1fd48278192) (w 0x27fe2c88a6a92bb 0x8f416c4a6b8e6a 0x1264017815294e7 0x7b40f34aad8936)) (q (w 0x54455bc21d0436 0x10541fd4abb818e 0x30c4894af1862a 0x2baa58eca9f07ee) (w 0x2bae08583fb00c6 0xe8a427c3c9109d 0x14b4295816516ea 0x2ce627584da963f)))) (q (q (q (w 0xc0259dc4b70601 0x12625a0c4150822 0xcb455f4b458962 0x106c1804b5d8932) (w 0xd5c4124b5f883a 0x12dc4e9482587a2 0x13ac2954b6785ee 0x2dce0fa8b0e96e3)) (q (w 0x16e25bac4ef0601 0x17ea5bcc579046e 0x17e25bfc4f1053e 0x7925c1c5790536) (w 0x2e2613782730122 0x11b25c5c4c90bde 0x16445bd4b8f8a26 0xbdc19a89d296f7))) (q (q (w 0x92c2768b0e9723 0x274c2df857b163e 0x1cdc2558ac516ce 0x13f428285010e6a) (w 0x274a5c9c3610e66 0x1cd439b82fb0956 0x1ccc28285011726 0x100c358815b143a)) (q (w 0x164c39e843716d2 0x1cbc39c872d0b96 0x2e5659587389727 0x1ce44788b7b0e5a) (w 0xfdc5c38aea96f7 0x76c10e4b878196 0x2e6611b85ba972f 0x132c2768ab1161d))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2bd82fb163e 0x1ccc2558ac513a6 0x2e1c38f49d38c3e 0x1ce42e58b2b0b2a) (w 0xe1c395872d086e 0x10944e987370a02 0x56c1b08b930e56 0x274e5bd872f0e7a)) (q (w 0x1ce44ffc5cb13fd 0x274e4e9872d0e6a 0x174c27882ad0bf5 0x2d5619e8b54963f) (w 0x12cc5bdc2410b7d 0x2e6e2e98ae29727 0x5942df49d393a6 0x13a428684b90a5a))) (q (q (w 0x2e7e2bc8b0e973b 0x1cb42e589d314d5 0x60c0df49d38e72 0x1414280890494d7) (w 0x2e86054871e920b 0x2c3a5b2c5d516c9 0x19fa155c2ab055a 0x1cb44e98ba387fe)) (q (w 0x2e962ed862093a7 0x244a5d3c3ff15ed 0x174c3104ba983b6 0x274c5cd873c9757) (w 0x10e458f86d293a7 0x241430e4bad8862 0x274e4e9872e920b 0x1cd2560c5911581)))) (q (q (q (w 0x1ce439689d313fe 0xe342eb8b6293a7 0x18842868aaa93ff 0x1664395871f07de) (w 0x27fe4ff87350b2e 0xcb45ae83ed0c55 0x1c9c0ff846b0a26 0x2b4e56985569557)) (q (w 0x274c1ff85d71069 0x2d8a41ac72d086e 0x175c30484b1071a 0xfd25b1c73d086e) (w 0x2e625d7c62b065e 0x6d43454b998ae2 0x2ec61c083890a5e 0x143439b8387170d))) (q (q (w 0x20d4304861114f2 0x166438f873d086e 0x56c4e98b630e6a 0x2e1c2cb872a970f) (w 0x274c0ad8b630e6a 0x7740bd826e96c7 0x178413c82810e42 0x8f41208723161e)) (q (w 0x2ac45564b878bae 0x1cd423585131563 0x15c45c3871f0b32 0x18242db85bf0ac2) (w 0x274c0ad843716c6 0x1cbc396873d106a 0xe3456f89fe906b 0x1ccc2da83370c56))))) (q (q (q (q (w 0x2bf24ffc5d70c12 0xa7c22187210e2a 0x2b3c2fb8adf0752 0x904277862b161e) (w 0x1c7c5a0841516f2 0x1cd42cb85990e56 0x1c9c4ff8aab0b72 0x175c30483610e66)) (q (w 0xbd422347158ada 0xab45d789df0766 0x29e42fb88f50a1a 0x2c3c2788895159e) (w 0x16dc2eb87331732 0x15b43978715141e 0xe341a08ace93ff 0x175c39385130962))) (q (q (w 0x1cac4ff871e95bf 0x2b7c39a85970b32 0x1cbc1b087150b6e 0x274c41a872d0ada) (w 0xfbc10b471582b6 0x27fe140881e906b 0x10e42fc82ab0da5 0x2b843974b638862)) (q (w 0x2c2605d8b08975f 0x1cba5d9c1dd04e1 0x56a5dac3ff0cfe 0x241638a85c7120a) (w 0x18ac55583270039 0xd8437987250e62 0xd8c1d489d30a6a 0x7638a83ff0e5e)))) (q (q (q (w 0x1562193cbb50e59 0x1cf21b1c57103b2 0x13bc5314327864e 0x1cbc39987271682) (w 0x274c193815b07fe 0x2b7c203862a94c7 0x1cac1ff8361066e 0x1cbc337801c880f)) (q (w 0x2aac39a830707fe 0x56c38a8327080e 0x298c395836113a6 0x1ac40ee8ba08cdf) (w 0xea43158559083a 0x173c25d872115ea 0x260c39b44bb87fe 0x12ec00e866f0862))) (q (q (w 0x101c5558735060e 0x15b438a872f06c2 0x274c19385d102b6 0x763968a630e56) (w 0xc9e2e387150c39 0x2ac42b08571170d 0x1cdc2358ac50b7e 0x13f428285010e6a)) (q (w 0x171c21b8905064e 0x74397815b13a6 0x111a193c72d0e7a 0x15b456785f70542) (w 0x117c39744078ba2 0x17da25dc72f070e 0x2ec45b9462b89ee 0x117c274850d0bee)))))) (q (q (q (q (q (w 0x174439784bb0e6e 0xc9c2b685bb141e 0x12ee0ad89d3003a 0x2b3c2fc818d16e5) (w 0x283c2dd84bb0862 0x74193856d0ba2 0x155a00ec15b13a6 0xb620adc555160e)) (q (w 0x77455c43278526 0x19be19e86948977 0x137c0c1804d02fd 0x20a4275852f13c2) (w 0x1454458837b08da 0x19bc2144695868a 0x59c25f466f87c6 0x241627583008e2b))) (q (q (w 0x274e28b83190931 0x24c2531c3ad07c5 0xd241bb837f00d2 0xfec1e68b1b158a) (w 0x145c56a831916fa 0x165439587350e3e 0x2aae39c85930b22 0xc044d280c31231)) (q (w 0x1c9c1bb837b061e 0xea458e4ab18e66 0x61c0bf4adf8852 0x745588728960f) (w 0x15ec2dd4ab189fa 0xcf41a48ade9637 0x1a5439c85cb1562 0xfea34ac01d0e52)))) (q (q (q (w 0x2e52426c31b109a 0x15dc4ef46958d2a 0x2b7e2208b469563 0xc02558c2f71561) (w 0x1a44894b1d879a 0x26941bf406d80da 0xea41da8429067a 0x2a1c34a4b4787ea)) (q (w 0x1cbc00e87291556 0x197c1a14695975e 0x12ac0ab465f919e 0x15dc1804b738972) (w 0x19542b28538970f 0x195c28584670722 0x10c1a186630c9e 0x1cc4214842b069a))) (q (q (w 0x7422f85cb0e4a 0x17da021c47d075a 0x2eac39e434d89e2 0x2b7a021c4fd0086) (w 0x10c39c450b8ba6 0x2aac34a872b172a 0x1cbc5d7801d0e52 0x2d9c32983248087)) (q (w 0x7439487330e4e 0x13f439c83ad0b96 0x2eac3958b951052 0x10c5438b9509fa) (w 0x743948aab0d2a 0x117a021c72f175e 0x10c3964325872a 0x213459e837c8087))))) (q (q (q (q (w 0x9c229cc3191162 0x20a45954565811a 0xf8c00f830c8c9f 0xeb4337430d87ce) (w 0x14e404783fa8ca7 0x194a29ccad50632 0x2ebc29c872b1252 0x10c39d85890e5e)) (q (w 0x172c00e87290a2a 0xe0455a46558e72 0x1b45aa837e8caf 0xea45be8931076a) (w 0x145439c8ad50632 0x24a422c46638e5a 0x19541c086570cc6 0x10c397801d0e52))) (q (q (w 0x1cec2c4864f0e5a 0x116639687390086 0x743948515168d 0xc645708b7d0b96) (w 0x1ce4396801d0e52 0xbdc1878b7c8cab 0x145439989ce8caf 0x158c2e5801d0e52)) (q (w 0x1ce439d85d30e7a 0x1341bd4663950e 0x195c33186208d2b 0x1ca428a865515c2) (w 0x19ba32ac72d003a 0x24a41d68aa30a2a 0x172c22c86550e56 0x1cec2c4872f0e5a)))) (q (q (q (w 0x7439487390086 0xed403689308087 0x1b618c8ad516fa 0x103c1fd81eb0d61) (w 0xd1459c41eb87fe 0x158c46643b58a2a 0xa9c1518b0e88b3 0x198e17b84468cab)) (q (w 0x51e25481470905 0x2702254c6550bf1 0xcbc1bb466f86a2 0xee406283f6919b) (w 0x2a8e2b78554939f 0x743948a7b0085 0x22c41a9852a8087 0x2aae1cb85110956))) (q (q (w 0x25a256fc34506ed 0xee41fb4969872e 0xbd41a283c09673 0x294c4fd83008783) (w 0x5942984b3d89d2 0x2d562578a2e968f 0x14fa4e8c35113a1 0x5445614b958392)) (q (w 0x54418e84a09587 0x1cbc56d873c9743 0x2e6c39a4baf8086 0xef25d8c7390b22) (w 0x23c56a4bb58792 0x1a2a5dbc31907f6 0x118453a8381149a 0x1cac28b83190e6e))))))) (q (q (q (q (q (q (w 0x2ee6397801d0e52 0x12bc296815d0941 0x13a42e985fb0556 0x2ebc2188bb90557) (w 0x10c39684390da6 0x1ca418c85170e5e 0x290a5dcc72b003a 0x142a5ddc0930116)) (q (w 0xd240bf450b8822 0x2eb45b284db09ba 0x2d9628885d309d2 0x1ce45dc846d0c9e) (w 0x2ebc397872d1762 0x193e00e87290086 0xdfc39d834903d5 0x2df4155806d0a16))) (q (q (w 0xffc39783190a72 0x2d9456b406d8a2a 0x1b4155c46d03d7 0x1b4c5d887390b96) (w 0x10c4397872d0872 0x193c00e87290086 0x212a036cbaf0e56 0xc32285c499066e)) (q (w 0x1c9439888cf0c8e 0x14e61d68593003a 0x10d429c839108c1 0x1b439b847d0866) (w 0x1cbc02187390e5a 0x14e62b0853c8723 0xe445b28b371305 0x1cbc02185cb0862)))) (q (q (q (w 0x1ce403683ad0b26 0x174c00e87290e5a 0x7439482ab175e 0x1cbc02185cb175e) (w 0x1cb439c806d0b26 0xbec27a8b528557 0x12cc12585be8723 0x2eb45cf8b628c9f)) (q (w 0x1cbc021864f0ba6 0x740f5872896a7 0x1cbc5d785930b96 0x1ac45a9846d0086) (w 0xaac1ff89290806 0x1cbc396806d07be 0x2d12021c739175e 0x54a036c5170622))) (q (q (w 0x1bf402141eb82ba 0xd4c1bb4043975e 0x1ca428a80428557 0x29d4345401d803a) (w 0x2d161d683e68087 0x1872528c41714a1 0x10ec2f04b5390da 0x2d96202873a96c7)) (q (w 0x17f25d6c33d0859 0x14bc29582d50b5e 0x16e429282d8975f 0x179427b85eb1646) (w 0x2ebc218845a8bd7 0x189c39e85eb07fe 0x18d4391862d0e76 0x16ea5d7c6310e6e))))) (q (q (q (q (w 0x2ebc5918bb18af2 0x6f4587868b0712 0x14bc29581670366 0x1cec31a87230bd6) (w 0x1cf431887370c5a 0x19542fb4baf8c4e 0xd9427484b90b5e 0x12e42d784a89773)) (q (w 0x19542bc85f88953 0x14c427b81b9161e 0x17da254c4a90a56 0x16bc180865506b6) (w 0x1ccc39383370972 0x2c8c2dc4bbd87a2 0x2ef429585ed09ee 0x1cec31a87230952))) (q (q (w 0x1cf431887370c5a 0x2e1a254cbaf0c4e 0x19542fd85f909ea 0x1ccc39384b70972) (w 0x2c3c2bc85c0970f 0x14c427b81b91646 0x6cc5cf4bbd8a56 0x2e7e32a852f0bee)) (q (w 0x13dc2928b2305b1 0x2ef425c8655173e 0x1c8c5d784a9173f 0x1cdc316873b0c6a) (w 0x12a6313873d0c62 0x16d425c865505b1 0x15e42fe4baf8a52 0x28bc0d98655161e)))) (q (q (q (w 0x1c9c4128baf0a5a 0xe8a5d7c5eb0e66 0x16c42fe8357022e 0x14a425c865505b2) (w 0x2c8a5dfc5eb066a 0x2efc29685bf0366 0x19525dfc5eb175e 0x16e25e0c5fb145e)) (q (w 0x13dc1808b2307a6 0x20945c38bc109ea 0x1c8c39987270666 0x1cdc316873b0c6a) (w 0x12a4313873d0c62 0x17dc1eb83009783 0x12e45c3865506ae 0x1ccc39383350a46))) (q (q (w 0x2c3c2bc85f68a47 0x14b451781b30caa 0x17042f782d8970f 0x2e1c29384f71646) (w 0x12a45df8bc10a46 0x1cec31a87230e52 0x1cf431887370c5a 0x16da254c72f0c4e)) (q (w 0x12a2293c5f5104a 0x1cbc31887370a1a 0x15d42fc44a9803a 0x1c8c2e98bb88aeb) (w 0x1cf4316873b0c6a 0x2ee631887370c4e 0xaa4369843908b5 0x2ebc18085770bf2)))))) (q (q (q (q (q (w 0xe041cb839b104a 0x1ccc39383ff1772 0x1cec31a87230e5a 0x1444313873d0c5a) (w 0x2c3a22dc6310e6e 0x14bc0d98b231762 0x2e7c5de85eb0972 0x283c32a85fc973f)) (q (w 0x92432a45eb8bd6 0x17ac29185f90b82 0x270c05382068bd7 0x1954340872a8cab) (w 0x8f4071871f039e 0x16ec39c8721043e 0x10c439985d10baa 0x170427b8b228cab))) (q (q (w 0x1b4c32a8523170e 0x15dc2f584410796 0x2e7c1cb839b0602 0x1cdc39e851108b6) (w 0x18c431387230e76 0x1ccc39386350c5a 0x12a4396801d0c02 0x12ac24c401d8e5e)) (q (w 0x12a612485be88b7 0x181c0888a690da5 0xffc397873d003a 0x17ae1e985848a47) (w 0x7f42dc46558b72 0x86c06081e68d03 0x10fc2f049c3842a 0x2e7e2328482970f)))) (q (q (q (w 0x24ce30a86071265 0x1a2a5d7c60708b1 0x181c22e4bb9864a 0x2efe201872a977b) (w 0x7430381171771 0x1cf456d872f0e6e 0x23c0924adb8e5e 0x3240854bb98056)) (q (w 0x2f0e18d83fa9783 0x10e43ac82a10da9 0x10dc57b4bc5886e 0x2f2621c8af6978f) (w 0x66a5b7cb6f0855 0x10fc57b4bcb82de 0x2f3e281871e979b 0x1aca5e8c22f0ead))) (q (q (w 0x117a5e9c757081e 0x11843a64bd58872 0x2f6623584e497af 0xc6c1fd83c910a1) (w 0x103c53a4bdb9392 0x100c227846097bb 0x2f860be827697bf 0x18f25f1c1ab0599)) (q (w 0x28f25f2c1a3034e 0x69c0964be78bb2 0x16445a14be98346 0x4c00786f69687) (w 0x29843a34beb8e9e 0x2fbe284871e97db 0x1c7a0f5c02703d5 0x2fce3a88bf18a0e))))) (q (q (q (q (w 0x14ac0f584cd093a 0x1d1c27e83770a62 0x12765e7875283d7 0x2fbc3a3885103d6) (w 0xbdc19b832d0666 0x7ae27e874f0e8a 0x2faa5e7c43915f9 0x2dc45a04beb8012)) (q (w 0x2da43a887490956 0xffc3a787450a0a 0x184430584fd0c06 0x194c3a34b718c2e) (w 0x299a329c43716d2 0x1d342b1860b0c06 0x1d5427384e90eb2 0x299c2b1885e94cf))) (q (q (w 0x184427e860307fe 0x21542e987590eaa 0x2dc456f874690bf 0x1d5c5a0874d086e) (w 0x13f43a7874510be 0x21542e987590eaa 0x13f4301865290bf 0x1d6430b86110c16)) (q (w 0x1d541ff874d0ba6 0x1d2c42f874910aa 0xf4c1e485548ca7 0x1d1c53d865290bf) (w 0x1d1a533c7510a0a 0xc041da8b6997de 0x175c533846b10be 0x7ac3a787450ca6)))) (q (q (q (w 0xa8413941eb893a 0x180c1ff8bd6893b 0x7ae0f583810c2e 0x217a329c1a91101) (w 0xf241dd4a6788d6 0x2f5e0f785f896e3 0x1d4418c8a630e91 0xc0c30b861107fe)) (q (w 0x1d2c2eb875503d6 0x17ea0f5c8f117e2 0x174c4c14bef8baa 0x7ae0f58b6897e3) (w 0x2be2582c3c91609 0x7641374b698712 0x3d407986f697eb 0x13741a9834a97ef))) (q (q (w 0x11725fdc4e517f3 0x2faa5e2c3ff178a 0x7841384beb8e9e 0x7642b8855697fb) (w 0x1a3453a874c97ff 0x300615c8741022e 0x30043a9851117d9 0x1d0408b874d0d1a)) (q (w 0x2441374bed8572 0x6242974c0184e6 0x1a3403787469807 0x2d12602c395070e) (w 0x10643614b458b26 0xe2603c227118e 0x67206ec0dd02d2 0xffc2314c098286)))))))) (q (q (q (q (q (q (q (w 0x302e1cd837688c7 0x120a606c1f303c9 0x2ee41fd4c0f894a 0x2e5410e4c1187ea) (w 0x305644383a29827 0xfea60bc1ef0565 0xc6c4e48c19976a 0x307606487089837)) (q (w 0x78a60fc08d0251 0x30862af855503e6 0xdf4427c84f07f5 0x309619683229847) (w 0x1082613c3fd07ee 0x103c4cb4c2981b6 0x32406187069857 0x128c0b18152985b))) (q (q (w 0x186c45b4c2f8932 0x29ec3f748b78c26 0x30ce18184849863 0x1d3204cc3b90131) (w 0xf241fd4c07980e 0x1a7261ac31b1392 0x6ac0d487ed073a 0x24d628b8934986f)) (q (w 0x87410d823303cd 0x30ee40d89769873 0x2c1e2728b0709b5 0x128a61ec3370941) (w 0xc541804c3f8632 0x310e18c8c2e9883 0x13942e98a991175 0x2a66306861b039e)))) (q (q (q (w 0x4dc0af81e7042d 0x1d2c622cab702ae 0xdfc18c846d1532 0x1b8c029805101c2) (w 0x3d4226876501d6 0x2a6629a810511ba 0x2a62623cc1907f9 0x45c4d94a998a2a)) (q (w 0x31260d681ab0d36 0x1f8a625c3ed13bd 0x2a662268a9914f6 0x31363f781cf1539) (w 0x313e306861b14f6 0x1d344f281c91539 0x183430d88bb189e 0x3ac37287d9020a))) (q (q (w 0x237423e80f50ece 0x266c54c85151756 0x2a6646e80531372 0x157c627c465090d) (w 0x186c6268c518bae 0xc0c30686130c2e 0x52c3ec810507fa 0x2eac3f94c4d8e5e)) (q (w 0x1b943a68515189a 0x313608289e51336 0x1f8a629c5151755 0x22ec1418c511276) (w 0x184c30b861b18a6 0x1cb40a580e10c1a 0x1134371874b089a 0x27941fe8303189a))))) (q (q (q (q (w 0x3a404880931336 0x41454c8bbb133e 0x17dc1ad8446933f 0x29ec1de4a998bf2) (w 0x30d64e48c35000e 0x22924cfc105133e 0x20bc4ea4c4d8356 0x314628a8ba493ab)) (q (w 0x1d340e78c558ece 0x52c1058c310196 0x186c05380cb0e9a 0x267c085872f0c26) (w 0x315e4cf810a9863 0x25ba62cc9211001 0x1d924b7c5bb0ac2 0xe54231896f18a2))) (q (q (w 0x45c371869b087e 0x22dc22686050222 0x2e43608aed1366 0x181430d80a71892) (w 0x10fc61587e5089a 0x44408b86e30d36 0x1b040a58aed1366 0x18143968c490fce)) (q (w 0x2e4618844d0c36 0x18f2231c99f0216 0x6ac576464b8c96 0x25be226874a916f) (w 0x267c43f84631862 0x25be4b7874c88c7 0x30c634e844d0d35 0x1b02231cc5308c5)))) (q (q (q (w 0x1cb2624c6c3089a 0x1fd262dc72f089a 0x317623a847713a6 0x324061834911b9) (w 0x317e231899b1372 0xdf462f884f1485 0x266c28b83191372 0x290a231c46318ba)) (q (w 0x213e18c89b91846 0x308e3f6844d0fc1 0x1f8a62fc1a10331 0x1f92630c7ef089a) (w 0x12124a9c953089a 0xc0c18c899b0296 0x21fc4b786130c2e 0x318e2528c5b133e))) (q (q (w 0x318c632c34906fd 0x32406188dd0a22 0x318e2318c2318ae 0x254a633c1b3064d) (w 0x254e10f822d0b7e 0x31a63f2844d0fe1 0x52c4cd83190941 0x254c1048c5b0286)) (q (w 0x25bc309861b18c6 0x3124053899f10fe 0x308c62b85110172 0xfc4632495388c6) (w 0x118c611851112a6 0x315c06480c311ba 0xcdc19783fa88c7 0x254e032819c91bb)))))) (q (q (q (q (q (w 0xe24cfc50d160d 0x118c4a5403980fa 0xfdc0148c2480fb 0x16d4299446387fa) (w 0x31260c684fa984b 0x315e6228027156d 0x9c426486730bed 0xa42514c6384e6)) (q (w 0x6ac0cd4c65804e 0x27944bb896e98d7 0x30c44cd8095035a 0x186c62d8c231166) (w 0x1cc03780630c2e 0xdd41fe85170a22 0x31b603e81091296 0x1882637c09507ed))) (q (q (w 0x22cc03e4c6d98da 0x31c621083f69167 0x279410d8095047a 0x1f44a580730212) (w 0x2792639c1151166 0xaac2974c7583be 0x6840d68c23072e 0xc02155cc5b0c3e)) (q (w 0x6b41558c23124a 0x22e430f88e70342 0x252c0378c3118b6 0x4241fd83fd0792) (w 0x52c0ce82ab80fa 0xff404a89e512de 0x42403186170c36 0x252c62d88b300e6)))) (q (q (q (w 0x2c3245cc99b00fa 0x129c6114b0d8352 0x130429883ff0b5a 0xb5c2c083dd18d2) (w 0x25410f823d0472 0x86c0e98c730112 0x424309860513ca 0x175c459861f00e6)) (q (w 0x22e41b8830f1336 0x444224894b00fa 0x14c2044cc6d0ba6 0x6840d68c2313ba) (w 0x185c30d814b033a 0x30c462d80630c26 0xf7603e894b00de 0x187c1ee808912dd))) (q (q (w 0x22e41b883031336 0x22603e894b18da 0x26740448b0d1365 0x176c62d8c311176) (w 0x1bc30d86050ba6 0x226636807d1296 0x31844ce898712dd 0x4ac04a85db043a)) (q (w 0x128c1d4854d08ca 0x187c04483191486 0x424306861318da 0x1f44a5807300e2) (w 0x145c15586208113 0x186c0ce894b0632 0x2240a180630c2e 0x16e2155c07d18b6))))) (q (q (q (q (w 0x129c17d8c690b0a 0x174c2988c2309f6 0x185c2428b0709be 0x74c4cd81430c26) (w 0x5fc0ae816302be 0x11b40ab813503b6 0xdc41ba830303be 0x279404a83fd06e6)) (q (w 0x22409282ab02b2 0x424473807300e2 0x228a03ec07d1296 0x42c044c0c70182) (w 0xaae0a1819882b3 0x86c10a80c7183d 0xf760a587ea86e7 0xc4e28883131325))) (q (q (w 0x25922a6c4ab0935 0x4dc302c13502ba 0x85c10a80c702ae 0x1f603e886e8c1b) (w 0x184e05780b50e0d 0x24d230bc0a912b5 0xc4461e486f80e6 0x6a416648b38a2e)) (q (w 0x22ee49289049173 0x24162ea856d149d 0x24d628884b70a55 0x7bc271825f03c5) (w 0x13bc52085f706a2 0xba45a0815a92b7 0x155c2aa809512b6 0x78a4b2c85f0ada)))) (q (q (q (w 0x259409f8479080e 0x155404a895b10be 0x17da4adc56d0aae 0x11dc38684f1053e) (w 0x283c2db889303da 0xba404a895b0b76 0x256e2b685570aaa 0xd4e26e835309c9)) (q (w 0x1eda4b2c62514e1 0x25be3dc87c50cfe 0x2c124c9c81d0335 0x18c085899b8192) (w 0x1d4c403814b033e 0x18c41489931052 0x15544cd810b00d6 0x266e03e801c9327))) (q (q (w 0x23a43a049939326 0xb644c988e99072 0x5bc1338a9304be 0x78c0b382e90b6a) (w 0x25419b84bf026e 0x2bea4c9c5570aaa 0x1d3436a8c050872 0xc124cec74b0ea6)) (q (w 0x19fc3f643058c62 0x1faa4d9c8130fc2 0x25bc4d983051876 0xacc4ce8117057e) (w 0x166454a499d80c6 0x1fcc3f587d90c4a 0x26cc182874d13bb 0xafc3a04afb92de))))))) (q (q (q (q (q (q (w 0x267414a8afb1072 0x1df21c6c38d0216 0x1dfc450899d8cfe 0xf761ee874c95f7) (w 0x2bec40e86330599 0x1ac47482791366 0x1d3214ac253052a 0x181c15f874b178a)) (q (w 0x1d343188bc495f7 0xc144ee4b0d8e96 0x2bec4b789b3161a 0xa54159852307fe) (w 0x138c1a381290062 0xfbc1f6894b071a 0xffc4ad827302b6 0x78c0b6813514b2))) (q (q (w 0x155c04a84bf026e 0xc041a9851509fa 0x1554174885f066e 0x3d4097429588ee) (w 0xfbc1f681070062 0x78c42f82e902b6 0x155c2aa8095026e 0x12fc14a816d14b2)) (q (w 0xa5623b83371326 0x2b6a1a3c97d0039 0x16641a388e9057e 0x1d4c182874c868f) (w 0xc14403438d8e8e 0xe341a387bd0fd6 0x16e410f807d14f6 0x155c0e4895b052a)))) (q (q (q (w 0xa5642a8aa707fe 0xd1e28684ed09b9 0xe363a5859b0f8d 0x4a2291c0530695) (w 0x63413980f50192 0x2e4126494b9126 0x23744a581910526 0x5ec1a3851313be)) (q (w 0x16ec0f6870d1126 0x15541748095141e 0xa542db84770aae 0x148c139494b8c42) (w 0x5ec0c5818909c6 0x138c024834a8a47 0x1454291894b031e 0x188428989df05ea))) (q (q (w 0x1c34449817b068e 0x25450785bb03da 0x11dc2ab855505d2 0xbdc0ad82950b6e) (w 0xd1c310851313be 0x7b423b870d02f6 0x16ec50785b71126 0x155404a82e9052a)) (q (w 0x3124139418f8aae 0x2aca14ac35309ba 0x175458c45238b92 0x3c00486609297) (w 0x2437c496f8ffa 0x1c1a4bec769001e 0x1d2a4c9c00f0012 0x2a5a4d9c7650576))))) (q (q (q (q (w 0x158c4ac49dd857e 0x186c303845e952f 0x2bee21c874a9567 0x25f2586c3ad15f9) (w 0x17640f24b198026 0x9ca5e2c27304da 0xf2c1de4c0581ea 0x17dc1eb85829847)) (q (w 0x3c00986fa9863 0x220a61dc7830012 0x2eba441c5571446 0x3cc0854c3d887e) (w 0x14f43c44c49815e 0x316e30a860f13d6 0x1dec630c0db16d5 0x1e243be83a9075a))) (q (q (w 0x2dc08a89eb18b6 0x31a6013815698b7 0x1bea636c4010ef5 0x9c2639c0f301ea) (w 0x1d6a63bc277030a 0x5443918c73057a 0xe2422f4c7991d2 0x218e431875a98f7)) (q (w 0x316a63ec4270641 0x1e242b1821d0392 0x1c8c15e875b13d6 0x45447482430f16) (w 0x183c5d6892c98b7 0x31b44cb4bad8c36 0x36c348877f07f6 0x2eb428687870226)))) (q (q (q (w 0x1df401786d90876 0x9bc0708c7301da 0x1e2c62d820d04ee 0x30ec0bd85db0486) (w 0xaf43ad823f046a 0x2eb608a88e90e46 0x1dea62dc46b0945 0x23a2636c785060e)) (q (w 0x2eb608a8bad016e 0x2dfa63fc1f504dd 0xa7c27885d31862 0xa7c13781dd1863) (w 0x8fc3ad8c3b02f6 0x23a415e82350486 0x2eb43c685d30e46 0x183c5864bad822a))) (q (q (w 0x320e14f8b889903 0x160a642c3cb0775 0x21e45d649a19342 0x2e1a643c21d03b6) (w 0x1cf448687390ac6 0x183c30385d50bb2 0xae4369873b10f2 0x2eb415c872f021a)) (q (w 0xae443c8b0f18ee 0x8fc1218235175a 0x17d2643cc87041a 0x13c426e4c89888e) (w 0x186c30383089917 0xe2430d861915d6 0x1a2c4d287290e5e 0x10e439643098226)))))) (q (q (q (q (q (w 0x90c06d8308991b 0x42c5d682b9190e 0x20e641c8bac8613 0x31fa06ac0d50612) (w 0x26842c0430983da 0xe241ca87be8b03 0x10dc21c86f09343 0x3d4079870898ff)) (q (w 0x318452a4c878ece 0x90c30d86070752 0x20e4397872d0872 0x35443c80ed0da6) (w 0x10e457e8bad0572 0x1cb407686d30e5e 0x2eb415c860f10f2 0x320206ac0d501c2))) (q (q (w 0xae458748398872 0x2eb6341878694ab 0x318639782bd190d 0x320630d85d315b5) (w 0x1db4647c61b14e9 0x324664082bd0d1e 0xbec1d1853118c2 0xb5c08b86210842)) (q (w 0x2eec24b8491047a 0x35443c89e518f2 0xcb41ff8091043a 0x238c04983fd07ee) (w 0x290c6344bbb8196 0x1b5c52b876498d3 0x21e463c89e49927 0x183c5e74c958196)))) (q (q (q (w 0x1b643be877f192f 0x32561068c949933 0xbec1d1831913c9 0x224460a83a49937) (w 0xfec23781571372 0xf2421043a59116 0x1b4a1d2c88b074a 0x279260ac72d192e)) (q (w 0x341e483bd154e 0x1d9264ec0cb041a 0x327e15e86d7192e 0x125c44885311902) (w 0x11bc07089e518c2 0x10aa640c0cb07f6 0x1aaa650c61b0c1e 0x1b02651c6ef081e))) (q (q (w 0x3202652c7e5081e 0x3541d483a5193a 0x8340af80eb00a6 0x325408b82d7047a) (w 0x12e0658bbb0096 0x125c2988c910c41 0x108464d89e518c2 0xff41ff832d08de)) (q (w 0xb5c08b804b07ee 0x3541068c95047a 0x21e4431404b8196 0xea464f8c14874b) (w 0x3846308aa7184e 0x340258ab701d6 0x295a237c0cb1776 0x1b5c3b28771081e))))) (q (q (w 0x35430d86070d6a 0x1cf41c08678892f 0x1cdc28884f7148a 0x64421c840f132e) (w 0x1cb436986b10d16 0x125c15e8b0f0e76 0x45c1698c6108de 0xe9411e823905ae)) (w 0x14406a861b0c0e 0x7b45dd804701d6 0x12e065804b043a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,6308741166),(25,7822338328240803946633),(28,941362284558745737),(33,5313171253318866632750),(37,64986625826348284874113087),(54,1121523315976560841),(62,95),(68,963870935705796694),(76,601703845423247139973876596883),(106,12416393279),(110,977391082718494857),(145,23757471843),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(163,36574359970396518425747497),(169,100066833784966),(170,126456052383911),(171,126455112851590),(172,7896030706951422820438),(173,9224471048769685340372),(186,1342097980676988938),(187,1342104577746755594),(191,102266125508746),(199,9224493567318718955702),(226,131954281685136),(227,35667370430758769427669039),(241,837769598330101906),(242,1089971177462849682),(243,1089973376486105234),(244,9335178534809706602674),(245,119309226336310),(248,534854176828931903333271257224),(251,4401802874728299242425065558687891),(255,133606233923782),(324,824258249557745814),(330,623997346519066709221841387674),(341,6161707950666083065898),(352,14351855154360691900462),(374,14794739153262386675778),(386,508960090515767375),(388,1126002723596443818),(390,6612357715470792692375182931247176),(393,1085481323139809415),(400,963883583378350214),(401,1035941177416278150),(402,4722875442960161013777),(403,869297544769175725),(408,109412682498185),(415,828762947153215635),(416,619043470667944881778157273282),(417,1486230763086635018),(419,1126032413161791658),(421,113263389532298),(422,1139548161054310573),(425,1126030763894612138),(430,8154384215269987958920),(433,9224493566766748229813),(434,139104396050640),(441,873799495061913738),(449,1126033513344983242),(454,117659958960218),(456,76473782579687914745856205),(466,12886425663),(469,1040449725516931207),(471,1139544311555875029),(472,2312442308819152052944432278290450),(474,1126032413162070221),(477,117661972979858),(478,133055135768722),(479,133055269986450),(480,8486466158589753532610),(494,1035927976296177703),(515,76473745663678468708729019),(517,1126003273486409882),(523,8412692696941886718105),(529,1126006022265479322),(530,1089998117913944265),(531,1071983720075436198),(548,16913244316),(549,68916704736828746720551047),(556,4722929499351238279228),(557,9187564047074940698822),(561,8486470663288824971407),(563,23757373539),(564,544999333096251417),(566,16242229475),(576,35667370430758769427931215),(586,1094477526070542490),(590,9335178504019622731930),(596,1121523865061171369),(602,7785332210516859191411),(605,8966153550553824026792),(607,1080992019110232232),(608,1117020816129196200),(609,1117024664621220008),(611,1094477526137757862),(637,1135039063399170220),(645,614090803816416130059611087046),(657,4611978786491987279914),(659,5132068675008150652491811234914498),(668,9039454100151123722290),(678,9187564047074940698790),(690,9224218816399394660499),(691,13724918087124272185396),(692,13724936101522781667380),(693,13724936103172250435636),(698,9335178534809304006837),(703,1135043461982863572),(704,75567014414489848808702132),(705,1117027414004367540),(706,1135041812513849524),(707,1135043461982617780),(718,120897009716031642428686390),(757,1135041812513890484),(760,9039899997201130422428),(770,623980117333645621125616820380),(774,623991300155740482876634185884),(777,84122774093914),(779,36574359866791184122036249),(789,9335178535360469106861),(795,9335178507319298572442),(796,71939572733228475556675718),(797,14942159955973048975366),(798,14315123789751604543522),(799,15089887040847405711394),(800,3186967),(801,3318039),(802,3187043),(803,3187015),(804,1139547611231617208),(805,11031603344631304355874),(806,3350827),(807,1121523315305160857),(808,80273610948675),(809,4722929468561154236433),(810,76171514204269013099806900),(811,1089989871509561545),(812,14942313105852063088706),(813,15052993570294320398402),(814,1035908187906162790),(815,247613398177322352499382304778),(816,1089951383434608754),(817,121509726724252),(819,1126003273486278795),(820,1080944184179867760),(821,702641815480746012),(822,1116972981198831736),(823,8412710712439840768194),(825,136355885244595),(826,544971292731129894),(827,76171477324290564715634866),(828,4722929486155689361437),(830,117655865139280),(831,68725987041368),(832,1121523863249158325),(833,4464621029226963206169),(836,833236304170303548),(842,8781587041621250498699),(855,684627416971264024),(861,2028466291749516060052333485178886),(872,1121498574212292654),(878,837771247530205330),(890,1085498367919128681),(891,819735405792378934),(892,837749804301860922),(893,864771402066083904),(894,16980533486),(895,824256598411174023),(896,927821796849270862),(898,963869287847886934),(899,80273610948698),(900,80273610948704),(901,64080595611984007657504902),(902,68915929865480813025755282),(904,38690090632502035901292569),(906,1080992019110232241),(908,8892402621749313249456),(910,1135006073687965820),(975,1035929081647349937),(1037,79172421287985),(1038,105562780868657),(1039,338961285274413182856645062183561399353404),(1040,508960089509019718),(1041,126457662546031),(1042,1026942225639678146),(1043,127008090284167),(1044,16108011631),(1045,4722659250934043238417),(1046,35667370426252419142180911),(1047,1117019159009239136),(1048,1117019161626460249),(1049,1117024659184681049),(1050,8006855317920656318642),(1051,133602675793983),(1052,34760196392146287500435482),(1053,4722911454162846089241),(1054,38689980154717171209453627),(1055,8855473062466563088465),(1056,8486326530505945825414),(1057,38690127764709004070862910),(1058,38690127778219802952974398),(1059,126457998663827),(1060,137454927315139),(1061,614090803816416130059610947782),(1062,8781623074816718921863),(1063,71939609689771416141086862),(1064,589328375478400849638631948430),(1065,33249260347934903160397866),(1066,2048241),(1067,6309281903255759478822),(1068,4722875425365827190831),(1069,1080949679992873053),(1070,8855139778499468304443),(1071,1126033512673779925),(1072,4722875442960160981009),(1074,1126033512673812693),(1075,102266795728959),(1076,126458199482487),(1077,38690127728674708889518135),(1078,136354878636151),(1079,127007553347719),(1080,1040450275608019079),(1081,136351656632407),(1082,136353804632183),(1083,136354878374007),(1085,4353697344013394558998),(1086,8965991420966902775942),(1087,118209782169742),(1088,576529476142719024),(1089,76171551124784806201073842),(1090,34156212980577554080808998),(1091,1130536013192077488),(1092,109962371203209),(1093,118211527385238),(1094,316949224417041257690812653593),(1095,72846267160992591470190726),(1096,9224412487130383966358),(1097,837771247731761298),(1098,1139548161054187691),(1099,576529476142719032),(1100,1089975025887764626),(1101,1121523864993988761),(1102,9335178538109382574258),(1103,9335178533711000649930),(1104,851266649557827642),(1105,963850593868234838),(1106,576496490458341424),(1107,138550948356154),(1108,105565599572026),(1109,138547122929729),(1110,12885958746),(1111,1134987379708313724),(1112,1040449725382910154),(1113,1040450824827379878),(1114,657604169670852686),(1115,38689795484596856280178713),(1116,4722659250934311673873),(1117,596759038766603993901881114800),(1118,139105000005852),(1119,9150548936445525671993),(1120,1117010367546597430),(1121,1121530462063755417),(1122,9187573042176412975271),(1123,1116998272918749241),(1124,136353804116064),(1125,1121496924475826326),(1126,8781699632162026373321),(1127,14315123807345938333762),(1128,139105000005820),(1129,16980492475),(1130,9224241334399545000109),(1131,1126033512875180210),(1132,137455262802098),(1133,9224214307851964899467),(1134,128107534688406),(1135,864771402401169472),(1136,78624410157102),(1137,7932924192900087103622),(1138,102814740168794),(1139,14430003350),(1140,12886392895),(1141,1117025761380720704),(1142,136351656632416),(1143,1089988770453708864),(1144,2048111),(1145,9335178538109382705330),(1146,133606502359210),(1147,36876480672772091640733722),(1148,1139547611231748312),(1149,9187528005075795230806),(1150,16644055165),(1151,16644964481),(1152,16644571265),(1153,136351656714294),(1154,9335174031210079281335),(1155,1035945575462789254),(1156,1134992872366907451),(1157,8929061886975671803965),(1158,1134992872366907438),(1159,927847083804196911),(1160,113262583472192),(1161,80273610948654),(1162,136354877939814),(1163,137455262802130),(1164,972895731307430035),(1165,614091106047893552814687125672),(1166,1130538209128112274),(1167,133055269232743),(1168,16711983288),(1169,842274297670213779),(1170,1085498366644265136),(1171,72544330804451768110547086),(1172,1117010361842343982),(1173,138548934869085),(1174,1126030762283868333),(1175,1135039063399211180),(1176,131955691233424),(1177,4612231017210124427320),(1178,9187564045973885411529),(1179,562985691710423069),(1180,1116994424628682904),(1181,36876480528639309231087642),(1182,837755303000883335),(1183,864792845160382608),(1184,126456253825191),(1185,1035927975893524519),(1186,38690090871222505516228633),(1187,1126002723596443802),(1188,35667554709024130031992854),(1189,1139540462862344379),(1190,16616688732438838669006218255830958086),(1191,2028404384168011861222355525255174),(1192,842258352066740240),(1193,33248374904215516744040465),(1194,6530642832140206915598),(1195,33247858395380902785064974),(1196,38690238436167345779466269),(1197,9335178538109382705334),(1198,972895730502123655),(1199,851250702679785528),(1200,797207507151339576),(1201,1116976274834137143),(1202,37783285803525794504884283),(1203,76171218835662161023672476),(1204,8892357580805304344770),(1205,33249260347934903093248014),(1206,38690238463189493366611997),(1207,8929034874177625145458),(1208,10335928343),(1209,1126030763894202507),(1210,72846562344923268971364496),(1211,33249260347934903160397838),(1212,4722911454162846146608),(1213,9335178533711000649898),(1214,6862999537922155364410),(1215,4722659250934244638749),(1216,35667554709024130099240998),(1217,1139548161054744796),(1218,5276264235128024588330),(1219,36876591447815424003498039),(1220,1117027414004408500),(1221,619043166554678859631886024850),(1222,7896075724801995907127),(1223,376370346302662927150102134806),(1224,869298094457880745),(1225,8412526040113757700186),(1226,8892402629997193986249),(1228,851250702679785520),(1229,507950),(1230,864759854442152000),(1231,9224457528623343550602),(1232,1080977166776803345),(1233,684599925757370391),(1234,113809252540462),(1235,9335178535359059861691),(1236,131951059542065),(1237,1080943079768596527),(1238,9150449786876590481433),(1239,113810661916807),(1240,8412670174545636294850),(1241,102266795933759),(1242,972895730905194646),(1243,114363102478478),(1244,1040449725315760270),(1245,7084252354570109820987),(1246,38690090871222506590363704),(1247,118211594215559),(1248,8412710712439907877058),(1249,8929061902373466046630),(1250,972895728220422279),(1251,614091106047893552814687387848),(1252,968389382498336903),(1253,8412692695292619317442),(1254,9150449853405299318936),(1255,1094493471136735379),(1256,8412710709141305884866),(1257,1044962122311327951),(1258,41210733140491665397779388095615729720),(1259,70424282919606135317520431),(1260,36876591452328369479704631),(1261,7969961829225159319755),(1262,12482764855),(1263,75264635363109006095352008),(1264,1071986468854513851),(1265,126456253702278),(1266,1035928531555762310),(1267,9298280542513307254996),(1268,1126034063569477683),(1269,1094477526070509718),(1270,100617260679225),(1271,34156212967058508257304590),(1272,1094477526070411403),(1273,75566792792319196128297106),(1274,9224241334398806737050),(1275,8818412964777196601498),(1276,9039481125597648486460),(1277,1139548160517677269),(1278,963856087936098331),(1279,2776770848967992793970098940834523872846397499),(1280,8855378521515850530959),(1281,138551351058529),(1282,977398780709625990),(1283,576496490391142429),(1284,67624327675960),(1285,553996086655246361),(1286,1121530462063894697),(1287,136905573990569),(1288,131949650640955),(1289,100616656593031),(1290,1094498968359362743),(1291,133056142303399),(1292,828762948898046099),(1293,38690127778220902934364222),(1294,4612217503663067455550),(1295,5132063720829920483788770644697288),(1296,1071983718934585510),(1297,1126033512673747122),(1298,544971293200973880),(1299,36876591438814822623879230),(1300,1990897),(1301,4722911454162846187545),(1302,9039954005207722934360),(1303,8892402629997260972201),(1304,9187564047074940551344),(1305,1139543211306008777),(1306,4888650044064862643525923624059053),(1307,589328375810464763713057996970),(1308,138002938093714),(1309,1126034609567867050),(1310,16779190503),(1311,16309403835),(1312,1139544862452711644),(1313,1040449725517127830),(1314,1071971074416271499),(1315,38690090871215907842564121),(1316,38690127778218153685532734),(1317,9335178532060927746253),(1318,1071971074416623761),(1319,9224471048769685119159),(1320,8412683683694915371161),(1321,139104395927753),(1322,810742502201499711),(1323,4722803383716654284829),(1324,8855486620552901755047),(1325,8892402627248079167657),(1326,4722911471757179977753),(1327,576529478290464856),(1328,4722803383716452884497),(1329,35667554853156912508887110),(1330,16779108559),(1331,1126033513009324245),(1332,4722929486155689426973),(1333,864788446711185552),(1334,619043469044410693370374078598),(1335,6973711486325084610606),(1336,38690238445171796456489019),(1337,1121502422705299632),(1338,508960090515767313),(1339,8781695141208057766023),(1340,1990894),(1341,1990863),(1342,2048207),(1343,4464621033075656900678),(1344,4722929486155689451600),(1345,596759038729476269637852971100),(1346,113809789468811),(1347,941322697374941276),(1348,4612235510914348630090),(1349,4722929486155488100432),(1350,3468402267055859392541),(1351,950360688727310483),(1352,16779157731),(1353,8965991420966903046278),(1354,38690238445171796456726590),(1355,38690238458685343916318749),(1356,9335178535358522949788),(1357,74962293209726508034818248),(1358,37783433278372801751171101),(1359,118761685926023),(1360,1071971074416656519),(1361,9224493566767822184658),(1362,1121530462130856089),(1363,1990887),(1364,1085473625686343849),(1365,9187564043225576104141),(1366,8781695141208057626792),(1367,69521204589670402503540930),(1368,76473745650164372365574357),(1369,53332488618047),(1370,8006463442074871758928),(1371,8929061901822569136274),(1372,1035929081647349928),(1373,8929264565456209068167),(1374,4722875442960161013839),(1375,589329584920792352575284904130),(1376,34760417766588171598618703),(1377,8781690634858376126599),(1378,1121530463808970968),(1379,8781587041620982030471),(1380,5719040153687721467986),(1381,1126003273486450845),(1382,74961333870937287085834423),(1383,1139547611231781084),(1384,118207633956927),(1385,619045284241096700763609383062),(1386,1040450275608510671),(1387,72544035255679487308447806),(1388,616566683599825468032359530663),(1389,1135039060445478958),(1390,623997346814237133501460283602),(1391,1071971074416681158),(1392,977351494393905244),(1393,2048231),(1394,9187564047075276284112),(1395,7600752195183987212422),(1396,544971293200973849),(1397,534855082416361340200658010191),(1398,4722659250933976137753),(1399,101167352135815),(1400,1121523315238314134),(1401,1121530462130938039),(1402,4353868498943659786262),(1403,436900847076180033),(1404,576514084523606095),(1405,819708464736944157),(1406,4501442453732627988506),(1407,38690127728669760617431095),(1408,1012672734756945604285477224482),(1409,124806851911818),(1410,119311374639255),(1411,9224444017824461439114),(1412,1040432681274515591),(1413,596759038729620384823781081144),(1414,36876480686282890522845210),(1415,98967590600750),(1416,1126034063570124883),(1417,1126034063569346611),(1418,101167352135827),(1419,133603012305043),(1420,8412553066109837049914),(1421,1121515068766748853),(1422,9039931532844889342146),(1423,139102986281117),(1424,16779190479),(1425,1121502422503882798),(1426,4888650036809388863586282358145084),(1427,36875705900513246224801821),(1428,71939572733229025648509067),(1429,38689980177243965640892478),(1430,1071971074416165003),(1431,38690238458685343916367901),(1432,100615448510510),(1433,38690127764709003466760254),(1434,9039454100151123853394),(1435,9039926980311222476882),(1436,1094493471136465043),(1437,75264524651118265860980930),(1438,76473782548155019162124482),(1439,833236304170303536),(1440,9187505488733838868674),(1441,38689869474257676955795515),(1442,4243174525351855054870),(1443,8892402627796627038377),(1444,118761685434451),(1445,1085498367650693293),(1446,4722659250934244573213),(1447,1089997567889662135),(1448,9335178535909889638581),(1449,614087780615959448905094774846),(1450,8892402629997193863337),(1451,968389378673074311),(1452,118761685926071),(1453,9224444023323630477517),(1454,589329584920792354225089265858),(1455,9187505488733100589209),(1456,3579091739248066945041),(1457,38690238463189493299511325),(1458,1116941641694167065),(1459,76171514204273961640591561),(1460,576514084523597841),(1461,118761685926041),(1462,9335079443521531822237),(1463,534855082379341742467445383194),(1464,119311374639250),(1465,1121528814004134022),(1466,9335119979767274209474),(1467,76473782579687914410311897),(1468,1139547610493149365),(1469,1121523865061089449),(1470,1089989871509602502),(1471,1139548159443689645),(1472,1085498367919333575),(1473,9335178538107838881973),(1474,8375371313497647243314),(1475,38690238463189493702164509),(1476,75566792796825545340256426),(1477,5132068673799151059414432131498164),(1478,1085498367919333552),(1479,16242303203),(1480,76171514204266814009647305),(1481,1121523315305275561),(1482,6604483882421463040082),(1483,842273746773524627),(1484,1121529912375042229),(1485,2072807),(1486,1139547611097399465),(1487,8375353294700285845542),(1488,8781695141206782566535),(1489,119305401016411),(1490,1949883),(1491,977334451762331713),(1492,6899906540714733912110),(1493,2072814),(1494,594269251760900024081905549337),(1495,4612231017210392862780),(1496,1139547609419415733),(1497,9224466514930870706330),(1498,133055471313042),(1499,1040450275608486035),(1500,950366185211486346),(1502,436900847076180031),(1503,963823652544299033),(1504,118207835914375),(1505,972895730904776839),(1506,56826413423925238221193362),(1507,4612122919274396975169),(1508,3579091738698311016477),(1509,6309281903255759478798),(1510,4612122919274195460125),(1511,4501442453182267760666),(1512,9150404751430072582169),(1513,9150404799261513031734),(1514,4722803383716654219293),(1515,9335178535359059763379),(1516,9224466542421614346410),(1517,589328375404591348195609657479),(1518,4464621025928226742289),(1519,576514084456497177),(1520,1126002723126460555),(1521,4722875425365827223599),(1522,117269494144196338226946082),(1523,133606837903547),(1524,122105197422654854925770786),(1525,819754099772031030),(1526,591790349625994106646588473391),(1527,1139540462862303419),(1528,139104597450972),(1529,126456051916854),(1530,9224466514930870689962),(1531,842273196279382070),(1532,75566645394020188273590410),(1533,9224444017824729743498),(1534,9224466514930870468755),(1535,9224493566767821971637),(1536,1126003273486385299),(1537,8892402629995650326701),(1538,1126003273486385291),(1539,65592158678836518291251257),(1540,6161707950666083065870),(1541,8892402614052329169094),(1542,1103514961828012178),(1543,8596714223584733315110),(1544,7969961822627082592394),(1545,453136230334535913870138818642),(1546,5755821045245440016410),(1547,9298023808193931870364),(1548,8929192521607073153170),(1549,8929192519404828639367),(1550,968356942811578464),(1551,873796744135131270),(1552,75566829861463123251609746),(1553,133055739748498),(1554,75264524664623017160548528),(1555,8486470663288824971398),(1556,1117012018828214457),(1557,4464621025928092524561),(1558,118207634554970),(1559,8781690634857772138630),(1560,9335169527058078793901),(1561,7342335626572550955046),(1562,118211392749703),(1563,7711671320714378879023),(1564,73147133367667664102801554),(1565,864790096045736000),(1566,37783396492990287110963229),(1567,8781690634858913194150),(1568,69823878766432928203858114),(1569,71939609680764216886608006),(1570,73148498426729117535846534),(1571,1089989320612429970),(1572,102814606057614),(1573,5050924178592472907227599921021127),(1574,4722875425365692997679),(1575,8375353294700218466342),(1576,1695931),(1577,2072783),(1578,13892321338),(1579,73148498426729117535846543),(1580,15369437304),(1581,1094505566838505638),(1582,125908511481958),(1583,6530642832140206948390),(1585,626473226892789870304349872282),(1586,1071983720074961031),(1587,1085473625619234989),(1588,64987511369134769202970767),(1589,34156212980577554080808974),(1590,8486466149785069477952),(1591,972895729025728659),(1592,74961333870937287085457558),(1593,864793943195304000),(1594,8966153548352518774918),(1595,1126002723126616218),(1596,8523260545001891299391),(1597,4722803383716721319953),(1598,589329282504815960586850713734),(1599,1134992874514653275),(1601,626473226671194738295756398762),(1602,121510397894802),(1603,85221144526906),(1604,76473782561670215755202716),(1605,9335178532060927467690),(1606,53332555448349),(1607,508960090112909329),(1609,56220806572745338930266170),(1611,3579078222949948563482),(1612,7084252330930609840154),(1616,414381199000592410),(1617,9150287705671201398812),(1618,1116976276981891161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2982237c8dd0981 0x325a24bc61b0c0e 0x1cb4369872f01c6 0x103c24b4863857a) (w 0x1a3c3b8876710f3 0x218c4cbc6b50ec2 0xea404a812900e2 0x1cbc43c88e09777)) (q (w 0xaf439d86b10d16 0x279418c8075132e 0x239c1fb83fb1776 0xea44314bbb8196) (w 0x1ca2630ca4310c7 0xaf4397868b092e 0x324634187369903 0xff41b883750a62))) (q (q (w 0x27942378735012a 0x1cbc64089a518c2 0x87c15e873b0d62 0x8e411e80cb01aa) (w 0x2541b883fc934b 0x1c428888e30a62 0x13b40c84c618196 0x1d4022804d001e)) (q (w 0x1dac341876d18c2 0x1da406589e508de 0x290c4cb4c618ee2 0x24962878924932f) (w 0x10844928a750ed9 0x1d9c63089970792 0xffc4d286b50d1e 0xb5c08b82d31776)))) (q (q (q (w 0x44411e82330472 0x186c025887f074a 0x12e06580d5043e 0x5ac46e850f0985) (w 0x8742a9849f0946 0x2aec0a883ab063e 0x1d821d5c0070196 0xf2451a851114c2)) (q (w 0x181c01789bf1822 0x1da400288e70c36 0x1ad43b88767081e 0x265e2a88854924b) (w 0x265c4e484970ec1 0x1db4492821d1872 0x1d9c347840f0d06 0x8cc16b811712fa))) (q (q (w 0x32c10f846f074a 0x1dc406a86b5000e 0xeae02583ab0ed6 0x1ca2237c2390749) (w 0x103c43189c916d2 0x1cbc39d86b10d16 0xeac0888117057a 0x11bc1d280d50c0e)) (q (w 0x1cba025c04b0196 0x1cec35887351922 0x11be2a58c4a8757 0x12e025823d0749) (w 0x219c3ad82bb0e81 0x1d9c21c86d690c7 0xfdc1ff849690cf 0x25f621c842a924b))))) (q (q (q (q (w 0x277436882bd0e7d 0x13a429649978096 0x181c52b89b2934b 0x1d3420781110daa) (w 0x1acc4cb875710c6 0x186c02582bb01aa 0x29861dc8c26932f 0x12c4cb89dd0e7d)) (q (w 0x26fc0178c188097 0x7de0fb83f6932f 0x277630d860714ad 0x1f92559c3891565) (w 0x32c471487990f2 0xc419c80dc9777 0x10dc57e40dd87f6 0x9b40f68bc49873))) (q (q (w 0x295652a8c3a9897 0x265e07a899711c5 0x2bf2630c5db0095 0x183c396872f14de) (w 0x1dfc5e786d89903 0xea464082b90efa 0x3cc07688e3137e 0x9dc13780e101ea)) (q (w 0x12c307820d18c2 0x47a630c8e90196 0x3541208a55053a 0x29bc5d7429d91d2) (w 0x1cf439687390e5e 0x1162537c2790e76 0x22843c4878b086e 0x29bc15c877d0efe)))) (q (q (q (w 0x354303811f0542 0x19c14e827904a6 0xf241fd802911c6 0x7b45cb89eb077a) (w 0x87402582610216 0x238a14ec8e90196 0x2286065806700d6 0x238c0388ae30645)) (q (w 0xfdc1fe832d0052 0x984131810b053a 0x32c10e804b172e 0x176c139426391d2) (w 0x1dfc52b86d8853b 0x295c3974a6f8efa 0x186c303872d0da6 0x295c15c8a6e94af))) (q (q (w 0x186c30383f707fe 0x1b4c4be872e94af 0xea464c82b90e5a 0x21fc07080ed14ae) (w 0x32c025861b0c1e 0x40c08f497d91d2 0x238c07a804514af 0xf3c1e583fb0052)) (q (w 0xef445080cb0792 0x238c07a829c94df 0x25f453783fd0052 0x31844f58b9704c6) (w 0x23a406580d50096 0x13401488e284c7 0x238c4df821c92fb 0x25f443f80f504ce)))))) (q (q (q (q (q (w 0x1d2537c0cb07fa 0x42c0af8c69021e 0x3cc0ed8b9703ee 0x32c5378007001a) (w 0x31dc4a38a5494df 0x57c2ed88e903b6 0x23a406580f3172e 0x144c2504baf8096)) (q (w 0xf244f583bc98c3 0x25f447183fb004e 0x29bc065810b009a 0x35402588e904c6) (w 0x134c51f497d975e 0x35412881f90aae 0x8dc0bd8a5498d3 0xfec1e483bd18d2))) (q (q (w 0x238c10e815f005e 0x25f407a826b04ce 0x32c1318a6f175e 0x98e02580d511d2) (w 0x8f45f582bf1645 0x4a2135c249048a 0x9bc07a810701ba 0x25040bd84231802)) (q (w 0x45c11e85db15c6 0x2545e240dd85a6 0x323c3a9497d84da 0x2b6c15f868d0e9a) (w 0xfbc1f680dc94df 0xba4131826b0096 0x2c8e014810a81bb 0x9aa4bec17b12f9)))) (q (q (q (w 0x11bc0f24baf82f6 0x2ebc2ed885504de 0xfec098831710e2 0x25f408280f501e6) (w 0x91411e804b01ba 0x98c169826b027a 0x307c08540dd85d2 0x11be172831b06ea)) (q (w 0x2c8a4becc1f15cd 0x11bc4be8b238192 0x4ac2aa446f85ca 0x30c06485b303ca) (w 0x5e423783fd07ea 0x11be310827304e2 0x30b433589dd0e11 0x3241ff8bc502f2))) (q (q (w 0x3741fe83f50186 0x8f4122826b05a6 0x7da4eec04b04c6 0x5e413481270186) (w 0x16d451a8a6e83ef 0x30c1fb83ff0822 0xb9459181f7178a 0x11bc30f85d513ba)) (q (w 0x8f402580d50c36 0xb5c135813d048a 0x37413182d3022e 0x1d34492874683ef) (w 0x17dc56d82bf0d1a 0x27242ed885509e6 0xfdc09885b31682 0x41407a80f311ce))))) (q (q (q (q (w 0x45c16980dd03ee 0x4f411e804b0c36 0x98c088826304d6 0xbec1de8c7081bb) (w 0x21e434d41f785ea 0xa72134c7b70d82 0x32c47180f502f2 0x37402580d51272)) (q (w 0xef2135c26305a6 0x108402683f7092a 0x3d417c82ff10fe 0x8e411988e3001e) (w 0x5f4025429d8196 0xb4c14e80f51896 0x12c13180dd04d6 0xafc37b446f81aa))) (q (q (w 0x9ac14e846f1226 0x12c06a826301ba 0x1cbc15f874c84d7 0x11be21f8a5c853b) (w 0x1acc36a87570eb2 0x35430d8607057e 0x24962ec8bfc90f3 0x30c0858c5100e9)) (q (w 0x12c135800d01e6 0x1cea135c263022e 0x1ac4369873d08de 0x37406a861b0c0e) (w 0x220a237c2630222 0x77451f826f09a6 0x10fc3f349dd8bb2 0x9a251acc7f0dc6)))) (q (q (q (w 0x2c8c0708a3515fa 0x183c1de83c907f6 0x2774003811701aa 0x44423788790192) (w 0x98c169826b01ba 0x1172134c3a90096 0x2a7c1ff8a6f946a 0x44430d860704d2)) (q (w 0x16aa134c26304d6 0x24ca5d7c6150c0e 0x306c1344933881e 0x12c237887913ba) (w 0x98c169811101ba 0x9a613580c9000e 0x2c8a237c3ff0b55 0xef41e483fb1592))) (q (q (w 0x1c30d860f0752 0x11bc54f48798192 0x158c3ec892b10f2 0x1fcc14e89dd0fde) (w 0x185430382690fe2 0x44406e804b043e 0x9a6135826305a6 0x262421083d10bf1)) (q (w 0x2a7c1fe89eb065a 0x252a237c5d5137e 0x9bc2238009030e 0x10840ee82f505f2) (w 0x175400383c9077a 0x308c33985f890f3 0xfec01789eb043a 0x8e4119846f10f2))))))) (q (q (q (q (q (q (w 0x11be2ea80c9000e 0x181c15f8bd317d9 0x38463146738c36 0x21e62ea83a9182a) (w 0x2a7c1ad83d1088d 0x158443c85f70bf2 0x1ac439d840f175e 0x1884237829d0ce6)) (q (w 0x44406e80d5043e 0x1754135826305a6 0x311a025c04b04d2 0xafc39b40dd8bb2) (w 0xeb465042638ea6 0x9ae2b685f684d3 0x2ef2237c06506d1 0xafc34646738c36))) (q (q (w 0xa6c13748798d16 0x2a061ca8a8093bb 0x2bd254fc5611621 0xadc3be4b118152) (w 0x100c57a4bbd8e96 0x24ae51a892a978b 0x24942ec80930ab1 0x2db41ab844697a7)) (q (w 0x175c2364bed87ae 0x296226fc4e109be 0x2ff62dc85bb066e 0x16141e982f715b1) (w 0xbec1d14ad997fa 0x312e14b82d8982b 0x260e2748b511305 0x17ea4cac50f1329)))) (q (q (q (w 0x14b25a8c5f717da 0x2c9a5f6c4ab0a1e 0x143c2604b278b9e 0x17da260c52f0a66) (w 0x31a62ea85790536 0x312a638c07d15ed 0x13a42fb4c778492 0x32061d68b2698ff)) (q (w 0x2bb2647c3ad0a7d 0x9242dc4aed8c6a 0xe861d083009923 0xef45be80070645) (w 0x2f1e03e8bc6992b 0x130a5b8cb4116e1 0x130e2da816b066e 0x325e19b832d03fd))) (q (q (w 0xc9a64cc5110a61 0x18b440c4c9b847a 0x1dfa47ec8fd0fe6 0x23ca455ca031156) (w 0x8f410a48f38ba2 0x24a6494872e9407 0x32763ab84050d65 0xaee15d82bd0e3d)) (q (w 0xdca64fc23d0b7d 0x10143614ca1824a 0x100c3f84ca78802 0x1afa653cca70d9a) (w 0x79a654c7c9081e 0x7cc2a58cab812a 0x329c65487d4995b 0x32be21c8b269953))))) (q (q (q (q (w 0x32c635e84030f69 0x32ce1fb8cad042d 0x2aba65ac8e31145 0x1fba65bc3f5065e) (w 0x32ca65cc6cb0806 0x1cac3688af30196 0x1cbc20784030e76 0xffc15d83a50d62)) (q (w 0xe9215dc2bd04a6 0xaee15d8253022a 0x22ea368c6270ca5 0x22ee2df85b907a6) (w 0x32d20c7c5d7031d 0x21fc07a8cb381e6 0x30c0854cbb8196 0xfd419785be997b))) (q (q (w 0x9ae2e8826a997f 0x32a2660c30715e9 0x16da661c3ff0b7e 0x11ec17f8477083e) (w 0x19343324cc585f2 0x1d4c1c387468c9b 0x331e02480608ccb 0x332617a82fb083d)) (q (w 0x2c125dcc2e91771 0x24c6114b0587de 0x296623b8a589847 0x108a1c1c5d70705) (w 0x17545c144238bb6 0x299e2eb8a669707 0x222572c50f15c9 0xb9c33740898196)))) (q (q (q (w 0x274617489d08cdf 0x199a5aac50f16a9 0x18a444046678bb6 0x2dfe2e98b7e9997) (w 0x2eaa56fc51515bd 0x4c3864ccd8a1a 0x2ffe2ec8bfe8e1b 0x24d24adc5d112b5)) (q (w 0x188c22c439b8736 0x24d62298b4488b3 0x260a4d2c50d1349 0x145c61f49838ba6) (w 0x2a762e38a9c987f 0x2d9a22ac4551581 0x163c0a34ac185f2 0x298e2c98a62828f))) (q (q (w 0x301a56dc07d15b5 0x11441824b678586 0x56643f8158860b 0x2af25b8c2e916e1) (w 0x4ec6184abd8c62 0x30c620a8cbe980f 0x2b72225c00b0895 0xb841d84917922e)) (q (w 0x2ac617f8ab08763 0x2aea56ec5d31679 0xb7c32f4abb800e 0x22de15b88b68cbf) (w 0x2ff259ec5171885 0x188c50d4bfd9242 0x2cbe3118b2e9887 0xd02599c6311665)))))) (q (q (q (q (q (w 0x18a42f043418bae 0x333e3128880997f 0x28aa2f2c5e51715 0x114c2144a2b8c5a) (w 0x2e2e226845e8853 0x66a5c3c627170d 0x2c5ed4cd18572 0x148e15a852297b7)) (q (w 0x2232631c5d318c5 0x18b4230488d8c5e 0x2bb615b8aec99a7 0x2c2a66ac2b910b1) (w 0xad44ff4cd78c5e 0x207e287881e856b 0xd2a4ffc44d08b9 0x336626d84dd00aa))) (q (q (w 0x18da386c1410e19 0x114c53146378baa 0x195e20a865688a7 0x2f4a531c4511579) (w 0x11345e44abd83c2 0x194e314865297a7 0x22da427c517109d 0x171462148b78c66)) (q (w 0x11462288b329887 0x19e21a0c5130681 0x18d44404b338c4e 0x22362c5888c9103) (w 0xad266ac63319a9 0x18d440f42b58c6a 0xc1c1c4846e903f 0x1da458c4cdb889e)))) (q (q (q (w 0x288c2c385569633 0x2d5e0128b568b0f 0x29fa66ec28b197d 0x29dc1904a7f89fe) (w 0x24f253bc1ff08d6 0x337e085893d800a 0x19ca49cc93905b1 0x1cbc3698c8d0576)) (q (w 0xb6215dc2bd0222 0x1aa215ec2330546 0x1b7a339c7c50712 0xb62670c6870712) (w 0xa0c22c4ce38466 0x339e0608a1899cb 0xaee12982bb0749 0xd2a674c6710245))) (q (q (w 0x7bc10b4ceb869e 0x33be23c8cd899db 0x33c611c8233161d 0x33ce0f3800702ad) (w 0x33d623b84790a59 0x33de3e283071019 0x86a67cc32307f5 0x24c2af4cfb804a)) (q (w 0x33fe060812699fb 0x5fa680cce70025 0x340e26e84db00aa 0xc4a682c4ab0b71) (w 0x45c0e1431380e6 0x1a741c587b89a0f 0x16e40f982169a13 0x13741a984fa9a17))))) (q (q (q (q (w 0x3c009866c9a1b 0x128a687c8010012 0x30419f4c7d98fa 0x141a48638867f) (w 0x228c04488e69a23 0x24d43e44d138016 0x156268ac7ef0fb2 0x17440f44d178bae)) (q (w 0x3466025821683d3 0x2eba68dc4370f19 0xf341fb4d1d881e 0x34862088af29a3f) (w 0x9c264dc1b31935 0x252a691c08b0bb6 0x6e44c84d2589d2 0x349e05f82169323))) (q (q (w 0x1b4c3978c3d0e79 0x34a621d8458987b 0x220a695c5d904dd 0x13dc2fd488383ba) (w 0x13dc2c0862a9a5b 0x2ea65d482169a5f 0x34c625d815d098d 0x2400780130255)) (q (w 0x7443864d3388ea 0x34de00981249a6b 0x161269cc141001e 0x158c4074d3b879a) (w 0xcd44664d3d9026 0xbc1be48cd897e 0x350621f8a629a7f 0xc9630d86070649)))) (q (q (q (w 0x138a30dc14f08d9 0x34aa5c7c4e1171e 0xb410d4d2b83ba 0x131c01582169a87) (w 0x34d410b4d4583ba 0x3526015814d1a8f 0x17da6a5cca908b9 0x353e2c08d4d8baa)) (q (w 0xff4473832d1381 0x34ac60349c187ee 0x24d2603c29302f6 0xf442dd4d51880a) (w 0x9c67d4d538aee 0xcd419985be99f7 0x9b40458216866b 0x31410b4d5583b6))) (q (q (w 0x86c0a78d349aaf 0x2a7c2f04d59842e 0x195464f4a9f8856 0x16fa6aec4b91ab7) (w 0x12cc6afc5b90bd6 0x187c22d4d618492 0x32441228d3288b7 0x9046994c918b72)) (q (w 0xa6c1384d63846e 0x31c3574d658baa 0x240934d678182 0x34cc2c34d698026) (w 0x1c026b5c23d0472 0x1eec009800f0012 0x1ef40a587469adb 0x35c615d825c9adf)))))))) (q (q (q (q (q (q (q (w 0x1c82292c5250b71 0x17da6b9c01d0576 0xb642928d758ba6 0x25ee2e9897a8a4b) (w 0x25ea6bbc5d504dd 0x4c0078009024e 0x11ec2bc8d330282 0xb640d98aa90a4a)) (q (w 0x5c5b087088a4b 0x4c00780091ada 0x10c42bc83ff00fa 0x17ec62c85b90b7e) (w 0x187c29085110a3a 0xb640de81b30a4a 0x25ea28ec59f1552 0x34cc09385218a1a))) (q (q (w 0x3164009800f0012 0xa8c15381410b3e 0x15b42dc451d8a3a 0x21ee054887a8a4b) (w 0x25ee15d82bf0e7d 0x269249dc5cd1275 0x147628e84b90372 0x35da554c50f1559)) (q (w 0x52c4c04b61852e 0x2c646bbc2bf0b32 0x1974479896f16c2 0x2fac10f8129024e) (w 0x9240a08d33047a 0x25ba6bcc51d048a 0x224e44988f31aee 0x8f45f5821f04a6)))) (q (q (q (w 0x147412282491a66 0x35f614b8d4c9af7 0x11ec3fa8d7b0ed2 0x9241228d790012) (w 0x2c626bcc4e90a3a 0x11ec3fa8d7d1126 0x13a410f8d79001e 0x924699823d17d6)) (q (w 0x3222449c51d048a 0xaa4168852d0c3e 0x11ec23b82ff05fa 0x92427488930026) (w 0x1ff2168c51d048a 0x2c64168826b1aee 0x4c23d87f51afa 0x2fac274821f1126))) (q (q (w 0x147411e8249048a 0x224e2558aa885a3 0x924699823d05a2 0x914587851d048a) (w 0x24d2168c51d0492 0x111a554c0a90806 0x1943e04b0f8222 0x32262cc880897d7)) (q (w 0x6cc2998357161d 0x14742fb85b10aee 0x2c3e27482d1054e 0x81e0e78595040d) (w 0x14b2587c5d3161d 0x17ec2fe861f0b62 0xb440d982a7161e 0x2972168c51d09d2))))) (q (q (q (q (w 0x1f43f786cb0c5a 0x1c2421c870694bb 0x243844b0f8cd6 0x26026bbc00f0026) (w 0x26026bcc2bb0b2a 0x1fa46bb49818576 0x4c004865c9aef 0x18726bdc7f5001e)) (q (w 0x4c4b74d7f8c5a 0x1d5c0a5880a92df 0x32661ce8c989b03 0x96a4b2c2bb12c9) (w 0x15844f44d838576 0x27a62d486750906 0x34aa645c17b1915 0x52c30b4d8582f6))) (q (q (w 0x20c0e6820a9b0f 0x2f409340838576 0x12cc25440b38166 0x27661d689d8817b) (w 0xd926c4c2bb0c39 0x1f4a2bfc57f12d2 0x18726c5c5950b36 0x11dc2db4d8d80fa)) (q (w 0x20743c34d8f88f6 0x5940e04d919356 0xba417989169b27 0x140c4bb491785d6) (w 0x365e0ee85589b2b 0x3666183850506d1 0x10b24e6c13b1399 0x32a42304d9b8b9e)))) (q (q (q (w 0x2c061428b009b3b 0x6640ce804102ed 0x5de21b87c68083 0x18fa6cfc0bb0435) (w 0x228a6d0c22b0446 0x87c66a4da381de 0x362c23587ce9b4b 0x168c1654da78b32)) (q (w 0x168c30485e08b47 0x36a615d82ca8b47 0x36226d5c2810c52 0x36be3148dad8b92) (w 0x36c6275834509c1 0x159a6d9c6290595 0x10dc65f45678cf6 0x157c51183ba997f))) (q (q (w 0x36de1148daa9b6b 0x36e62b882450b75 0x2a026ddc1110dc1 0x27f46c14a818c4a) (w 0x1f1c4fe8a9e9b7b 0xa0c21f86270b92 0x12bc4d24dbf8dc2 0x370e2e787c69b83)) (q (w 0xb3a6e2c6350599 0x18d45a64dc78c66 0xf161e2856a9b93 0x17346e5c2bb1b19) (w 0x24ee15d893a9b9b 0x36f62e681cf1b79 0x373e2e8856d0bf1 0x26926e8c27f1b51)))))) (q (q (q (q (q (w 0xa9c3824dd382d6 0x375e278826a9bab 0x18726ecc5cd0fa6 0xaec2cc8ddb8a0e) (w 0x377e0d58cca9bbb 0x1f443e781770569 0x378627e85030a0e 0xa0431482bb0d11)) (q (w 0x1f5c1408db28d13 0x121a6d9c7630576 0x1904056801f0246 0x72c0e68be50c8a) (w 0x52c10282091302 0x36bc3eb46418576 0x1dec45f8db29b5f 0x37866f0872a9b67))) (q (q (w 0x20e0e680831b05 0xa0431485c90bc1 0x369c0c7856102ee 0x1f5c6f08daf1b16) (w 0x1f43e48db30e92 0x2f620bbc77b0ec6 0x26043e94bd98bae 0x36be0a282049b4f)) (q (w 0x65e0cb86111301 0x36ba6d9c2bb04b1 0x4444fe422b8456 0x36be0bb876313fb) (w 0x96c0e485d71b7d 0xaec08886e10506 0x1f5c3b18daf0b92 0x96e3e4807d02ee)))) (q (q (q (w 0x27f63e989fd1275 0x96c4fe82831b75 0x5dc3eb87490ec6 0xc674814682ef) (w 0x256a001c1cd129a 0x16e4252848308ca 0x1664283814b0ada 0x26943e841478e92)) (q (w 0x18d403e8ddc839b 0x1d8c6e187490f92 0x1f4212dc77b0e56 0x17443958503147a) (w 0x13a447a4ce982ee 0x2b400c819f02de 0x72c3e8812d0c86 0x8240d581a70346))) (q (q (w 0x20c51582c90cea 0xaec38187cb19d2 0x5dc39587490ec6 0x1d8c6d387c90c6a) (w 0x39c3e340ad8e92 0x64c12c825d129a 0x1f2c3c982c90346 0x18d43b182bb0e06)) (q (w 0x1d240a281490f92 0x64c16441458e56 0x1f3c0a280ac8327 0x96c3ea88751b86) (w 0x2b63b1877b117e 0x1f3c0a2c46b12b5 0x25a2321c1770397 0x2b94293894d8aee))))) (q (q (q (q (w 0x1f4447d87b509d2 0x1e543e685030a12 0x14fa47dc5d30f9e 0x19ec233853b078a) (w 0x88431e863f0c8a 0x64c10243c5844a 0x73c12c8171078a 0x1f2c32187d31b16)) (q (w 0x1d243b182bb0e06 0x18d40bb85dd0e56 0x1f4a0c9c59f0f92 0x2b40c985cd028a) (w 0x5dc3b1825b0f9e 0xf1c2b440ad8ef6 0x1904207846915ee 0x6640d3863f0cf6))) (q (q (w 0x52c33a898104aa 0x9ec13e82bb0a0e 0xaec674861c8327 0x22fc0c987cf0c6a) (w 0x1dec05687d510ea 0x5dc2ee807d0f92 0x1c0c3b187490e56 0x12b42bf42558f96)) (q (w 0x17ec2fb844116da 0x1f443da84e90ba6 0x1e543e685030a12 0x1f3c12a861d04b7) (w 0xaec38187cb0326 0x5dc2ee872b0e92 0x9e43e4863500fa 0x1d8c056827f0dc2)))) (q (q (q (w 0x22fc43a87d50ef6 0x9560a586748327 0x64e3b18dc30325 0x6ac5af8aed0d7d) (w 0x13a425287d10b6e 0x110c0ad84650906 0x15b41358dcf0882 0x1f243ca87cd0ba2)) (q (w 0xf160a585070b32 0x15ac3e383c715f9 0x6431d80850a7a 0x67433d817304ae) (w 0xb1c096863f0332 0x73c4c0820b044a 0x141c0a583c50fa6 0x1c0c3e587930b32))) (q (q (w 0x9e43e485dd0576 0x9fc370827b04fa 0x11ac0ad40858b3e 0x17442b68dcf0882) (w 0x23ec30e42578f9e 0xaec04282571b16 0x9e43e4863500fa 0x64c6e1827f0dc2)) (q (w 0x1d243b1877b015a 0x1a62042c1770e56 0xc0d280ad822e 0x1c0c3e587930032) (w 0x82201fc03f0a0e 0x6640cf803f131a 0x52c28382bb04ba 0x129425381cc807f))))))) (q (q (q (q (q (q (w 0x7c0ce84850342 0x269200cc5070032 0x6c3e8819d0342 0x120c24384a5094e) (w 0x8246d086710246 0x5cc0b880030032 0x1c0c3e58793007e 0xe0a585070576)) (q (w 0x5c41118019129d 0x8ac102820b02e6 0x1c0c3e5879304b2 0xa00cc14b0576) (w 0x52c0418019039e 0x66154825a8007 0x36f200dc2a31ba9 0x1d8c67487d30032))) (q (q (w 0x2140bb872b0e92 0x143c51089948033 0x1f3c00c861c803f 0x1d243b182bb0006) (w 0x21403e81770e56 0x1f243ea862d10ea 0x1c12001c7631b86 0x914124801b1bae)) (q (w 0x72c3a489fd028e 0x1d8c3958177010a 0x362c30e40198006 0x1d243b182bb0032) (w 0x18c4395850300fa 0x5dc00182d10fa2 0x1c1200cc7c9010a 0x914124801b1bb2)))) (q (q (q (w 0xfe60785248037 0x11943e7814b0036 0x17343e9895b028a 0x1f4428180190c12) (w 0x1d243b1800305a2 0xe04281770e56 0x6615d8d7f0fa9 0xb443e886310c39)) (q (w 0xaec2cc85070032 0x5dc39587490ec6 0x6e04287c900fa 0x5fc026848b06f1) (w 0x111c6d883b5068a 0x16042bf89690276 0x174c2fd85f707ae 0x96c3e887b509d2))) (q (q (w 0x13f4281850919d2 0x5dc39587950f9a 0x1f3c00c800304f2 0x1f43e488750036) (w 0x15cc2fc40038ec6 0xc0a281768033 0x3622041c01b0f9e 0x23ec03e87630c62)) (q (w 0xb443e8872b0036 0x1f2404281770006 0xc0418d8a8007 0xe3b18dc30e92) (w 0x13a400dc50d0a5d 0x21613c8d828107 0x36220a3c43708b1 0xa040a341738c6a))))) (q (q (q (q (w 0x5de176859c828f 0x64e0c1818b09c1 0x69631a82811899 0x14bc29884f91675) (w 0x7361cf83a08397 0x18d454342238396 0x10dc44081a1164a 0x1f2431a807d0f8e)) (q (w 0x1d8c3eb82810b92 0x377c395422b8a1a 0x8ac3e887630fae 0xaec5a1422b8ef6) (w 0x2ff40f98ad884af 0x18d4452876284b3 0x7e40fa85f684b7 0x9f62c487d284bb))) (q (q (w 0x8aa163c0b11145 0xcdc38a42ed9756 0x2db21d0c6490a4a 0x19242928dcf066e) (w 0xf1e5a187d2878b 0x15e425f83370b75 0x7540f4448596f2 0x5ca27cc46b03d3)) (q (w 0xf1a0b9c86d1b86 0x13f40b943c7878a 0x87c1e341738a26 0x9e413f86e1059e) (w 0x1f3c0d5817304b6 0x1434289872b0fa2 0x1d8c15d87950f9a 0xc120b9c4fd0c6a)))) (q (q (q (w 0x10c4531425b87fe 0x1f2403e8172878f 0x5ce176822b0ef6 0x8ae0f781f50429) (w 0x270a176cb2f0dc1 0x3342298c19d0286 0x22ec296453d80ca 0x15ae11482ca8ad3)) (q (w 0x1f8a2bfc99d0f19 0x164c40a459d8b8a 0x10dc3f246418b1a 0x19fc3a546439032) (w 0x1c0e0d489788cf7 0xaca382c4af1931 0x1c561388277030a 0x19ea3cac5c7153d))) (q (q (w 0x171c2f0467b87fe 0x13cc27045e1886e 0x1f2e531875289e7 0x63a2cec5c70b39) (w 0x2fb2452c54b0aa6 0x117a45dc18d0312 0x14e42dd48bf9256 0x1f9a47dc3ff0a73)) (q (w 0x13ca4a7c8170b96 0x12ac3a944f382f6 0xcec01a49818ea2 0x1a5c1c386a2806b) (w 0x16744a7433b9342 0x142428387bc8b3b 0xe542008810929f 0xc924c6c45f08ba)))))) (q (q (q (q (q (w 0x18943f64325887e 0x268620186b6933b 0x27f62cd85970ea1 0x1eda504c2271411) (w 0x117423084370712 0xf4419b841e950f 0x16fa54fc5bb0b72 0x2f443594afd883e)) (q (w 0x26b435b4b2592c6 0xae435849ad92c6 0x3c6b44b2f8d6e 0x11e46a64b3b8282) (w 0x91c2dd4b4388f6 0xd1426f4b798af2 0x5bc4ab4bd189de 0x278417389b092af))) (q (q (w 0x172c33386609363 0x25de2838976989b 0x33a60da81bb0e19 0x21626b4c43913fd) (w 0x18c0cf4d7f8452 0x25be3fe896e9b43 0xffc6d3c33b08c1 0x36f62188ae09b5f)) (q (w 0x34b229ec1a90a79 0x140c3df4d2d853e 0x8a43464dbf8a12 0xb2c0d48dc38d4e) (w 0x49410a4dd5859a 0x1a426ebc009001e 0x1cba6ecc77900ca 0x1bea6eec77f0572)))) (q (q (q (w 0x1cd26f0c9130572 0x1cb4394873908aa 0x379621b8b8a9bc7 0x379e40984370fc1) (w 0x37a635484370d35 0x204a6f5c3570745 0xfe26f6c6eb0516 0x9fc2b543f98646)) (q (w 0x1edc07186de8ad7 0x37c60718d829bdf 0x270a6f9c5c90fcd 0x2d343714df5829e) (w 0x11cc23885a6969b 0x11ce30d89c288e3 0x50c30dc21f0435 0x16fa6fbc19d059e))) (q (q (w 0x5bc6684df98956 0xbac17284989bf7 0x37fe0958db49bfb 0x38063f184390dd9) (w 0x368a701cd351571 0x100433f4da381e2 0x381e2ce861c9c0b 0x216616588591bd9)) (q (w 0x38260078d351ac9 0x1db2705c46b1051 0x375a706c8130b92 0x165c5384dd78e1a) (w 0x37ce2e78df294e3 0x3612707c0050645 0xab41354e11853e 0x7546934e1389e2))))) (q (q (q (q (w 0x18bc6bf4e15846a 0x1c160dd87049aff 0x1faa70bc5cf0fb1 0x9f43ea4e199492) (w 0x15c42dd427d8c82 0x5432e4641848e 0x171c3f047d58022 0xae46e24e1b9026)) (q (w 0x387e54a87e09c3b 0x38863a382290f85 0x27f43e785990e91 0x388e21c8a6293fb) (w 0x2022712c1131351 0x247e48f87cf0b26 0x492713c2b90599 0x13ac5724e2981ea))) (q (q (w 0x2400986689c57 0x73c6474e2d801e 0x44173899e991f 0x39c31d4e2f85d6) (w 0x18ee1a885fa81cf 0x1372680cd011bad 0x3940734dd7831a 0x39e2e5877c81cb)) (q (w 0x1872718c9350ef9 0x141c5244e33874a 0x38de2cb8dda9c6b 0x38aa71cc4390db1) (w 0x16fc20d8b5f12d2 0x2cea715c2430956 0x38f60b38e3b8306 0x38fe2ca85910ea1)))) (q (q (q (w 0x322671f8c890ea9 0x1a3a720c2a71a5d 0x1dc2721c76b19b6 0x26f63b5876d137a) (w 0x391615382a31a65 0x204a723c70d1b69 0x22fa724c6310c4e 0x50468048bf8676)) (q (w 0x2fc0f88d269a03 0x4dc09d81c283e3 0x229e6f988a69c97 0x172440b4df38c3a) (w 0x17143b74e4d8b9a 0x1f7a727ce4d0ee6 0x2f2c31b4e518b8e 0x1fac3128a709797))) (q (q (w 0x1d9c3f687c90fe6 0x7c617b81f094e3 0x86a729c5c70fb9 0x6cc16c4e5581ae) (w 0x172c2e7876e9caf 0x1d942e687e29cb3 0x173c35a4e5b9cb2 0x163c4084e5d8d82)) (q (w 0x172c3654e5f8ea6 0x173c39f4e618d82 0x34cc7234e638e96 0x4c4c94e478026) (w 0x2d562748b549327 0x201a716c7f91c59 0x103c3e14e65860e 0x1f744c94e678d7a))))))))) (q (q (q (q (q (q (q (q (w 0x39a620787709327 0xe24353840f0d09 0x39ae22e845f1cce 0x2d82736c2371761) (w 0x2d0c69a8e6f9676 0x39ce0ee8aca9ce3 0xe0a73ac8390f11 0x206273bcbd9030e)) (q (w 0x1ad273cc6cf081e 0x10fc3774e699cd2 0x117421b86729cf7 0x29d46f34e7d88c2) (w 0x39e26f3c45d1bd2 0x1f5a73fce6b086e 0x2062740c6cf0806 0x39fc73e4e7b9cf6))) (q (q (w 0x24ac5708af29cfb 0x116649584589cff 0x20ca741ca630fc1 0x117422f8e67070e) (w 0x3a164958d4a9ccf 0x3a1e3e385970fbd 0x3a263eb85971019 0x1a6a745c4030d8d)) (q (w 0x1a6c4f787b700ca 0x9ca746cdbf0fc2 0x8ac4e14e8f81da 0x3a4e53187869d23) (w 0x1c3274ac57b083d 0x1c344794e9798b2 0x217c25e841e9d33 0x217a25ec5250c92)))) (q (q (q (w 0xcdc6e7841f1c8a 0x15b42928649153e 0x4ec7204e458ba2 0x14342748d029c83) (w 0x28f4720846d1a07 0xa4c6c24e418ba6 0x3a7601289ea9d37 0x297e3ef8a5f1019)) (q (w 0x11ca74fc5131749 0x141c52f4473826e 0x12f62e884bc94bf 0x86c1fe802f184d) (w 0x3a8e21b8a629d43 0x37a43f38ca5150d 0x2bca543ce6b1cfa 0x150e2a18551106a))) (q (q (w 0x12362dc848d0ab5 0x20d61fa85af0931 0x20d41f88491193d 0x85c501848d0a82) (w 0x128a246c5430c3e 0xff22a0c21107e2 0x150410d88358922 0x153c2a28af30b72)) (q (w 0x123630f8543091a 0x3a840b18cad0b71 0xfea2a0c2170436 0x162c3b845438a16) (w 0x8cc6b5454f8ed6 0x314066812a9ad7 0x16242c588089cfb 0x3a9e2c888149d4b))))) (q (q (q (q (w 0x356a754c5890d4d 0x1a926adc23d1a16 0x150a755c7c10712 0x286a2a1c31918ba) (w 0x10944254a1b9c9a 0x11f418c8c5d0a16 0x1dcc50d8816884b 0x150e23e85428a17)) (q (w 0x2adc62b8d3f1889 0x2adc0178c449097 0x4dc6fa4a1b908e 0x248464d8e029a7f) (w 0x3a9c4054c9b847a 0x298c4074df59d4a 0x39366fa861c9c07 0x357611c81371ab9))) (q (q (w 0x201a753c5891021 0x16443e04ead8b22 0xc641fd4eaf8f7a 0x395e1538e569d63) (w 0x3ace386800913c9 0x34da75ac2a9088d 0x50600781410012 0x86c69bcb050aa9)) (q (w 0x1494324848f0912 0x1922247c5d10ada 0x34de2e8856d1a6e 0x1eda1a6c2a70699) (w 0x1db275bc7610b9e 0xcb42104eb99422 0x2ff275dc3f707fa 0xb9c4284ebd8ada)))) (q (q (q (w 0xc6428b89b910a3 0x32b469083bc9d7f 0x16041a64d21812a 0x3b062e982a709e2) (w 0x55c55c800703cd 0x16ec2bc89c302c6 0x347c2c14ec3993e 0x351409345839312)) (q (w 0x2cec17488470472 0x3a6c26981e9142a 0x77413880511686 0x14614b8d2b0baa) (w 0x85c10d815d1a69 0x7a614b8b431896 0x28124c4c2391d65 0x70a68fc02d07e2))) (q (q (w 0x21441bf4ec58316 0x28660588a1890a3 0x327a763ce4f0c39 0x7f45394ec98956) (w 0x11fc1b44ecb9c96 0x6b4283861d033a 0x248456c89c29d9b 0x3b4601781569d9f)) (q (w 0x33ce55c8cf31385 0x8ec3248ebd1ca9 0x106c20c815a9cab 0x19242b68e550912) (w 0x106e2e8823b0a4a 0x1bf2244c4390fc5 0x106e11d851d0836 0x2d420f8c1f10645)))))) (q (q (q (q (q (w 0x444742451d866a 0x33ec07b81589cab 0x86c0ab8159800a 0x3b4e58b83df0196) (w 0xcb44ca84cb08b5 0xf4c065841f066a 0x3b242558d051ab6 0x265651e8e8508b7)) (q (w 0x79c006833f12f9 0x3b5e4958e6a9dab 0xfec1e480951471 0x39ac51cc3191486) (w 0x24ac4ca80cb042e 0x28a451e845b0222 0x44448e8e7e88b7 0x35746798ab919ce))) (q (q (w 0x265642a845b1452 0x33cc0ab8ce702b1 0x3a14065821b07be 0x28a44ca811112ce) (w 0x10fc670415988b6 0x100c3e8445b8ce6 0x299445f49678d92 0x1baa4cac1590222)) (q (w 0xcea670c687072a 0x124422f838106fa 0x151410b82150212 0x379c1ff8cc30b76) (w 0x265430f848d1256 0x2242246c11102b2 0x85c10d83f70aa2 0x369c1ff8ca90196)))) (q (q (q (w 0x12360ac848d14f6 0x151640385970fa1 0x154637485970dc1 0x22463b18e430ec1) (w 0x26560ac8a7b1b4d 0x150606585411da5 0x1d8a33cc6790aa1 0x1872673c6b50806)) (q (w 0x3a0467385c90cf2 0x56419d8829132a 0x12340888a7b0a82 0x19e415d88908cf3) (w 0x56424688290a82 0x86a2a0ca7b0222 0x7540658ed30c0a 0x15046ce86058c1a))) (q (q (w 0x5642468a7b0676 0x29a4670448d8222 0x2184409454188c2 0x1b822a0c5410d52) (w 0x150233cc6ab0806 0x348441a48619952 0x32c10b821b1ab6 0x19e44b68ce6906b)) (q (w 0xffc74085bb0ac2 0x1234727883514de 0x3b5a41ac1111256 0x44406582171472) (w 0x352c2898621106a 0x20d6088892b106a 0x183472581ef05b1 0x20d44148e4d1d9e))))) (q (q (q (q (w 0x4442468e4f02b2 0x1b5c192876c891b 0x123415d87730d1e 0x45408b81590222) (w 0x8ec11e8e5482b3 0x1c4427448d82b2 0x8f453d8a868c1b 0x20d608b81590476)) (q (w 0x1dc2448c2bb1885 0x1ad43b9876f1266 0x13b454149338576 0x26564958cf50026) (w 0x3c30684ed12e9 0x265455b812503ee 0x33d424680cb11ce 0x8f411d82330a1e))) (q (q (w 0x4440ac82d70472 0x2c9a0fbc8351576 0x39a465283f70752 0x24ac2a083ff1946) (w 0x4440fb88610196 0x7de0ac823b047a 0x33d448d84ed1d65 0x123406588550c3e)) (q (w 0x7dc16b82390466 0x37d456b8159047a 0x8ec10f893303ee 0x20d47278159047a) (w 0x1943e141f7822e 0x2fac352423b8d4e 0x150607a8a84891b 0x346241ac50d1749)))) (q (q (q (w 0x17646cb48618196 0x25d605b8d669267 0x2f624cac50f14b5 0x144c73b4a398a26) (w 0x2a0e08a88e894b7 0xb021a6c5d30699 0xaec54e42c18576 0x2b5e0088d12953b)) (q (w 0x293a5ecc3df1975 0x17641b14a4f8bb2 0x115e22b8d9886c7 0x32ba5f5c5151b61) (w 0x176c2794caf889a 0x32ee09d8ec089e7 0x342a1e0c2f10781 0x144c53b4d0b846e))) (q (q (w 0x344e0468d2294ef 0x344266dc50919b5 0x4dc6b04d118a2a 0x2a062268a809a33) (w 0x340a415c2b91055 0xb446ae4d038ba6 0x246e67a891a9a43 0x220a5c8c2f91721)) (q (w 0x7d467648838bb2 0x348e09d8d2e99db 0x353a30bc58f0c2d 0x172c4ec4d2f8baa) (w 0x31366268e5893b3 0x25da381c2b90e05 0x142429e4977857e 0x352e15f8d7e8a7b))))))) (q (q (q (q (q (q (w 0xa52647c5cb191d 0x18b42d542958bb6 0xb2615c82c88b57 0x72a6a7c2b712f1) (w 0x4f411141cb827a 0x113e227898c8447 0x82a226c44d1689 0x248456c498d857e)) (q (w 0x168e30085a295b3 0x15a212cc92104b1 0x175c2aa456999ea 0x5456b4b4588d6) (w 0x81e15d820695af 0x2e422f0c6270bc1 0x166c4ec4b918666 0x1c0e317870293b3))) (q (q (w 0x3722647c59b191d 0x18bc6a74d5d8576 0x88e0da82229a9f 0xad22d1c6150b45) (w 0xbdc60a42b58a1e 0x358641a81f6982b 0x107c17789f11941 0x231474f8bfd0ade)) (q (w 0x9c414984c71a8a 0x161a263c1dd0bb2 0x28fc26388c589a6 0x41413882770522) (w 0x176408a8217162e 0xb4c6c244c783ba 0x17640ee84c71ad6 0xc9c0c189f6898f)))) (q (q (q (w 0x188428a88be93ef 0x22fe6b081170222 0x7da67fc0c719fd 0x27c20fbc8bf0bb6) (w 0x245c65088bf81ea 0x358658b8d450bb2 0x381a4cbc0cb132d 0x30626b3c8291bea)) (q (w 0x188260ccb570052 0x9c40e88d2f0992 0x7dc2ea82970c6e 0x1a6c21c86869aff) (w 0x117442d8a750d0f 0x41460381e89b2f 0xdca6bfc1f71afe 0x15dc20f82ef02fa))) (q (q (w 0x5740b385b90b7e 0x2d0c31b89f71676 0x18846258115052e 0xd445c74d998baa) (w 0x60c2fd8d53088e 0x366408281e90316 0x312c6bf82d11c96 0x4440fb85d5052e)) (q (w 0x61c59d4d53822e 0x228c5868660830f 0x3d407088e5161e 0x34d427b8d96961b) (w 0x34bc654818704de 0x354c11c8233047a 0x2d0c0888117022a 0x354e0fb85d5052e))))) (q (q (q (q (w 0x2f3a6bfc70d1cdd 0x39046cb4bcf81c6 0x45c0888d5303ee 0x338a6cbc1151952) (w 0x3b0a6ccc2a31c96 0x45c5cd8c531b5e 0x365c168823d1aa6 0x33346d34d5383ee)) (q (w 0x45408b8ca914f6 0x2b3a6cbc1f71aa6 0x391454f84bd098a 0x365c11e8d9d8ada) (w 0x7dc6a986fd022a 0x254521897c9aa7 0x365e0f3800d0122 0x7a26d7ccaf1949))) (q (q (w 0xa5c5a18c071312 0x118c66f8c269313 0x328c6d78e6899bf 0x262466f83a91b4e) (w 0x7dc6cc8c531736 0x45c0888d530196 0x32ac7504989822a 0x11e42fb4ca3842e)) (q (w 0x328c11c82d31d66 0x33344c442d38b06 0x265c4fb458383ee 0x85c46981e903b6) (w 0x29ca4c4c0cb0436 0xdd40ae86210bd2 0x25f41fe8bfd19e6 0x24404a8d9710fe)))) (q (q (q (w 0x26240f38007001a 0x86c10b83df15ae 0xb446cc80cb047a 0x123c75e4cab822e) (w 0xb4410d8cab0dfa 0x32c0fb8583047a 0x20bc2d3448f9aa6 0x1fcc2b18e9f0fe2)) (q (w 0x1fbc44887670fe2 0x1f2465387f30a06 0x123c3f881151192 0x1d9a2c1c48f0fda) (w 0x140c2c184c712ca 0x123c3f988c90fda 0x1d9c4ac87d88b07 0x158c08886e5106a))) (q (q (w 0x1fc424787f30fde 0x160c5148583091e 0x7a408282728b07 0x1754625818b0992) (w 0x45c6cc82971a5e 0x22460328456905f 0x32ae3dc8d090fd6 0x337e34e8c531736)) (q (w 0x160c66f8ccd0fd9 0x160e24781170f92 0x1fb26a9c4d50945 0x1a6a6cbc5031452) (w 0x1fb26ccc68f0b9e 0x20d46288e9f1956 0x24ac6404cab8d3a 0x1fbc08886e50fb2)))))) (q (q (q (q (q (w 0x45c2478cab0ece 0x1f22640c48f0f92 0x320416887ed19be 0x320608b848f0b06) (w 0x29c2263ca29098d 0xaec6cb8a29154e 0x123c64084c70ece 0x106c6ce86fc898f)) (q (w 0x160c11e8c81098e 0x131e5cd88288837 0x1f822c1c2e90aa9 0xd2a538c6eb1a52) (w 0x13765c784dd0a2a 0x1bc2640c2831a51 0x3a7c4144cab81c6 0x1fbc22c87f299bf))) (q (q (w 0xc1c3ef44598fe2 0x115a694c3e9126a 0x1f626cbc0650716 0x38c3ef4d9d953a) (w 0x106c56d4daf8dd2 0xac608882b09b63 0x1d9a6e4c1db0251 0xaec3b6868f14ea)) (q (w 0x1d8c20087669bcf 0x201c28287be8ec7 0x8c468e48239046 0x1bcc39785630c7a) (w 0xa3414787390e62 0x158c5c3801d0582 0x1cf439786b10da6 0x183c16182030e72)))) (q (q (q (w 0x454088801d0e76 0x30f400e42318836 0x14143dc428d8e72 0x14143e2428f8fd6) (w 0x18f627e8a788583 0x1bce3f984010fad 0x36c2398c5ad0ee1 0x1fb2118c2311452)) (q (w 0x12d25c3c1171036 0x85c75085630b8a 0x32c3f787f10fe6 0x123c1188c511bea) (w 0x1fc44ea87f2896b 0x87c6fa87ef0fda 0x169a25ac48f096a 0xe2c03c85a901a6))) (q (q (w 0x12d625a8ada8b4f 0x176474d8d6b1ac1 0x2b3225ac4b503ba 0x169a4eac2e505e6) (w 0x57467945a7894e 0x123c3b34c3d9386 0x85a68ec2bb1ae6 0x19fc3f04d618196)) (q (w 0x36c6540868e9ad7 0x12d43b381591ae5 0xaec25a8ec682b3 0x30f2720cdf502b2) (w 0x2a5c3ef4c3d9c96 0x13fc4048a978dd2 0x29c2720c1591c82 0x390440786eb0506))))) (q (q (q (q (w 0x12d4118860502b2 0x203427f850a82b3 0x18143b982bb1026 0x56625a823102b2) (w 0x87c3b785631379 0x2a5c3b5450b9bea 0x25643f046059012 0x34f43b686eb137b)) (q (w 0x181630284ff101e 0x12d47278d890a15 0x12d430281591bea 0x205c27f82568a17) (w 0x142c409880d0ee6 0x229c422450b896a 0x1faa538c76b0c0b 0x2c4c5934a97908a))) (q (q (w 0x2d8c3ef4b139b06 0x2d8e37482830b92 0x2d8c21d85611625 0x1ba41418daf0fbe) (w 0x29c42e489650b16 0x175c0ac804b0c7a 0x29c625a850b0462 0x29c4403858b1c3d)) (q (w 0x8c40ac804b0c7a 0x1814406450b8a16 0x564025850b1026 0x25920acc4b50462) (w 0x4440ac42318b16 0x35cc24787f082b3 0x10920acc159096a 0x3a7c0ac44258a2e)))) (q (q (q (w 0x1d9c1418458896b 0x123c285c7f30dca 0x34fa25ac4b51ae6 0x2a9c25a46058472) (w 0x2d220acc11102b2 0x20d40ac44b587fe 0x123c088850a94e3 0x562285ca711ae6)) (q (w 0x20320acc50b1452 0x33c441742c18582 0x234c0ac841b1976 0xb5c4c4450b82b2) (w 0x39c2285c1590a16 0x142c6258ce30472 0x8e60ac82971976 0x56411c8051147d))) (q (q (w 0x15f41a884468473 0x13a407d85f713c2 0x34d46b28d250a1a 0x17542368d231ce2) (w 0x28a414b89911686 0x30f211cc1590472 0xb4a285c2d7022e 0x142c67182d38196)) (q (w 0x106c62985d31976 0x142e0ac82391ae6 0x314c2e98cbb05a5 0xa8c11c8d730836) (w 0x1f7a169c1590a16 0x142e3b5841b8b9e 0x34cc23c870d0aad 0x15f62e8834d0bee)))))))) (q (q (q (q (q (q (q (w 0x194417c5cf1d99 0x1ee434e8d090fb2 0x45c3b387ed0fd6 0x35cc68e8a7b091e) (w 0x1fba11cc2d30472 0x1db2169c7670b9a 0x10043f649898b9a 0x1dc2538c8110fa2)) (q (w 0x10e43f247638ec6 0x8e466681589693 0x355a0acc1591736 0xba44ea423983b6) (w 0x13fc40549d585de 0x49c6864b639022 0x1cc62538730987b 0x3142ac83d31d75))) (q (q (w 0x32ee1dc89cf03be 0x3352671c86d1c0d 0x19a43578cf1845e 0x29d43484d0d8df6) (w 0xeaa68ec2b90f0e 0x2cbc68e8723045e 0x1e3453486d89a7b 0xae4486828c9a7f)) (q (w 0xa3669e810f1a7e 0x338a0b0c16102ad 0x564654828d1052 0x34fe53a801699c7) (w 0x2c5c06089e313d5 0x5646abc8bf1bc2 0x21044f54e0799c6 0x22fc6864e1f83ba)))) (q (q (q (w 0x285426984949c83 0x387c72088470116 0x56451f8e07003a 0x8bc3414ce399c6) (w 0x1db43b586b51c0f 0x39060ac82bb0eb6 0x37ce72088291be5 0x28aa671c86d19c6)) (q (w 0x103c1464e438502 0x2792146c159165e 0x39560ed8e45818a 0x2792146c28d1acd) (w 0x338c14681dd0196 0x1b1a671cdf3051b 0x162c40687851c86 0x39040ac8ce30a9e))) (q (q (w 0xc9439b428d851a 0x347434586d30e7a 0x5641468113021a 0xcec5b5867c864b) (w 0x4340518071079e 0x3d406f81130216 0x86c6f081d102c2 0xffc06a8923042e)) (q (w 0xae439b40a3816e 0x28c192467d8f0e 0x2e5a051c28d02b2 0xc96058892313c6) (w 0x9c2051c0a31acd 0x2fc65a49e39332 0x28c05b8e1e96d7 0x20a471940a3851a))))) (q (q (q (q (w 0x28c7278df502b2 0x87404a8ab699c7 0x379e0898de69acf 0x1e143c682310eb5) (w 0x162c0d2880c8463 0x564118861d0a9e 0x379c41488a71ae6 0x204a0d2c28d0146)) (q (w 0x1f7a0d2c1a51ad6 0x162c2d08281197e 0xa36453861d0a9e 0x1874146858b1019) (w 0xe9445388290462 0x6960ac80a3034a 0x1f842c5863d1439 0xe940d28813100e))) (q (q (w 0x28e0ac80a319c6 0x29c065844d0ef5 0x76c4208b96834b 0x42c0338de10463) (w 0xa340d2877c851b 0x56463987891a7a 0x6940898d1c834b 0x7c20d2c1590e46)) (q (w 0x86c086807102c2 0x2f641fd804b11c6 0x1dec35b8325017e 0x6941ff8401081e) (w 0x291c597416182b2 0x1cd425381590c2a 0x10a0d2c1610572 0x58415c81a50226)))) (q (q (q (w 0x298c64686d28087 0x2f6447188e1021a 0x24a45978325017e 0x58415c8043081e) (w 0x10e0ac8d5702b2 0x1754139829f1c11 0x696226877c82c3 0xe920f8c8390db1)) (q (w 0x56433e81590086 0x1dec0d287888087 0x30406586fb13e2 0x1adc20780a718e6) (w 0x31cc033810a834b 0x39c4228784851b 0x6960d28e1f0f12 0x237a31ec06f0215))) (q (q (w 0x10043bd832515d6 0x1a441ca8a7507fe 0x31cc05b810b0226 0x5840bc8e089073) (w 0x56441c81a482c3 0x1a120d2c8290086 0x20e666a8a75045e 0x1afc365844d0d81)) (q (w 0x32c4f88cd5045e 0x19c41c4841814e 0x10c00e88410216 0x33c43634841834a) (w 0x34340ed89e2908b 0x28c2ea81591082 0x10c00e81a50356 0x3d40798d0c9083)))))) (q (q (q (q (q (w 0x10c00e81591082 0x23860658ca89083 0x19c026849d023d 0x127607a85d50216) (w 0x32a472a86af11c2 0x28c0ac8841081e 0x23860388da69083 0x34fa494cdfb04ed)) (q (w 0x18c470892903b6 0x20a405b810b0226 0x9ca470c01d0356 0x2664494c5d502fa) (w 0x9c40ed812693c7 0x2bae4cc8a4784e6 0x69405185d511c1 0x3d4470c8410086))) (q (q (w 0x19842e58b0c991b 0x3cc47280ed11c6 0x238464680b71c3e 0x172c3db48e19082) (w 0x278c05148e38f82 0x10c00e81a50356 0x186e30d8cd493c7 0x2baa163c0bf058d)) (q (w 0x278c1638cb5002a 0x6940d580a30baa 0x10044208043003a 0xb1c65941a591c2) (w 0x238420081a501ea 0x3b433541a59082 0x1f82420c0f501e6 0x1f444f8880f1aa2)))) (q (q (q (w 0x1f82470c0a70196 0x387c407858b1656 0x20a402186c911c2 0x3872470c1a5100e) (w 0x74712892904f2 0x6940ac87870086 0x389a470c8e10146 0x28ac36481131356)) (q (w 0x19a400a8a4704f2 0x1754021801d11c2 0x6940ac87870146 0x3d4079866891c3) (w 0x6960d288e11253 0x2bd2470c5cf1491 0x19c688877918da 0x5cc0538a750d22))) (q (q (w 0x397452449e38196 0x1ba2575ccd5045e 0x43c57587df17a6 0x21b465489e31072) (w 0x7441481590196 0x20e605b81a50086 0x237c348882f0ef9 0x20be03187850eb6)) (q (w 0x6740a1861b0039 0x2074031801d105e 0x42c03380710676 0x186e006882902b2) (w 0x20be3ad88e10ef9 0x72470c8290f0a 0x211600e884515d6 0x26de0348349136d))))) (q (q (q (q (w 0x11841c083871d6e 0x162c53a8a271b32 0x136c23c8b7493c7 0x14541878a7f08ca) (w 0x29fe18180110692 0x169630e85a519a9 0x69441c80430c35 0x1e140ac882e8c37)) (q (w 0x694414804302b2 0x1be42e78706905f 0x324c2e78b4c9073 0x8bc6cc8e5d0232) (w 0x6ac575ccd514ea 0x20e257ac01d1492 0x10040b98e5b139e 0x5645248af507fe))) (q (q (w 0x32ec0ef809895eb 0x21a475280c50ba2 0x2663ef876b107a 0x21a475283ff139d) (w 0x2643748a2717a6 0x1dac32e841b0fbe 0x69441480a315ea 0x266021882f0c36)) (q (w 0x20fa20dc5cf0ef9 0x1ba442284610232 0x238452487df17a6 0x694021882902b2) (w 0x238400e88290b4a 0x4660ac8043034a 0x3adc6cc833b08dd 0xecc1818a7f0226)))) (q (q (q (w 0x397405f83f707f6 0xffc200840f02e6 0x170c72d850b13c6 0x238400e88290232) (w 0x5640518043034a 0x10041fb81728147 0x24c575846f87fe 0x740d588390116)) (q (w 0x22c16386ae8c37 0x28c30d8118858f 0x10c0d2809911c2 0x2844524409982b2) (w 0x6943b680431052 0x1562021c099100e 0x3145cb40998766 0x4665b586ae8147))) (q (q (w 0x4bc09980d104a1 0xf7c4ea81191942 0x46620d875a81a3 0x291a0d2ce390ef9) (w 0x393220dc5d50542 0xae440584ff13e2 0xae4421461b9022 0x186e30d873a905f)) (q (w 0x186c3368e5516a5 0x1cec15c880b09fe 0x20bc408461b9022 0x20be39d81590f16) (w 0x1dc439d81ab1ab9 0xe5476687c2907b 0x21fc353806300e2 0x5643c582b9021e))))))) (q (q (q (q (q (q (w 0x202c39d882f10da 0x1e2c30d883d0dde 0x186e021881102b2 0x1cec15c84ff144d) (w 0x31d2417c1590f16 0x20bc4368df5018a 0x202c408861b0cda 0x27c440a461b8086)) (q (w 0x117425a842a905f 0x172c4178770907b 0x2f22417c7e50b9e 0x106c19286ef1952) (w 0x173c2e387711032 0x20bc33687af0fca 0x186c0ac80430f16 0x1dc42e787e4864b))) (q (q (w 0x20bc3368e550837 0xc96021861b064a 0x36243b8461b81ea 0x20be40584ff10da) (w 0x3843f280cb1079 0x186c4088325105e 0x3ac377461b8086 0xc943f2861b0872)) (q (w 0x3cc336461b8086 0x20be19280430c36 0x3a410f897f0ddd 0x19b43b882bb067e) (w 0x10c0ac878b0c36 0x19b230dc325105e 0x10c19280f301ea 0x10e021861b0836)))) (q (q (q (w 0xef417b83c919f1 0x15602a8694864b 0x10a30dce5501a1 0xca435d466d906a) (w 0xfa41f387130616 0xc2e49a8809126a 0xc2c053800d1889 0x1174669843508e2)) (q (w 0xee0b984010076 0x3112185c325184d 0x56401d83258196 0xee3368df5001a) (w 0x11c63bc8cdb0d21 0x21fa34ac3a51c6d 0x287c18046bb91be 0x10dc14085a2905f))) (q (q (w 0x153c6ed876a907b 0x210e0ac83a51ae6 0x19b40ac83a51439 0x2386038887e908b) (w 0x211428385090f7a 0x35cc33f840102e6 0x35ca422c66d02b2 0x376c40646958d2a)) (q (w 0x19b40ac83a51ae6 0x28b41b24845908a 0x334c218838117e2 0x223c02a49d588ba) (w 0xd2426d84e108ea 0xfec1d98b810646 0x10040b980cb08de 0x211427489d507fe))))) (q (q (q (q (w 0x5642eb80430a1a 0x20ba422c66d0076 0x28cc566888f911e 0x15cc58f8d030a8e) (w 0x10c421c8bf10dd2 0x223a4f1c7f50a1a 0x11bc1fd83b31702 0x11741ff8831017e)) (q (w 0x20f440684e913c6 0x21a42c587850fea 0x19b40ac8843108a 0x10c286803b0022) (w 0x1a5634a880c8077 0x210e2008a5f0c39 0x340c29081851a45 0x51c40648458ba6))) (q (q (w 0x141c3c2876b1012 0x37d44228d731c66 0x10c0ac866d08da 0x100433f869490d3) (w 0x161a34ac40113aa 0x49c09981290a42 0x5ca2c3c5d70256 0x10c0ac886d0d2a)) (q (w 0x161c0ef8e450cda 0x10c43485d71c5e 0x2eba01dc03b0cda 0x1dcc2b185e1058a) (w 0xb1615d875b0ede 0x1be43308147115d 0x19fc3b941478df6 0xaec71a87de8bc3)))) (q (q (q (w 0x19b401d8d730eca 0x19b6666878c8077 0x229a34acaf70231 0x223e0218869999a) (w 0x275629081851a05 0x10c01d8835111d 0x3540af82508077 0x14143b0488f928e)) (q (w 0x25454749e38ed6 0x287e4238c449423 0x1de2516c1f317ad 0x25a41bb4a3398da) (w 0x3be0778a6e9493 0xb1615d82c50ec9 0x1b620a3c1470e0d 0x186a52fc78d087e))) (q (q (w 0x30e253fc5db12e6 0x198445788a3075a 0x384077859d0e0e 0x3be23685db12e6) (w 0x368c3bd82ed0fa5 0x3bc37984010f8e 0x10c286815914fe 0x35ca077c03b08da)) (q (w 0x393c6fa81731086 0xb160ac80ef058a 0xb14077800d0649 0x2fc2838830858b) (w 0x393c6b98c451c9a 0x10040b983a5001a 0xb160ac80ef058a 0xb140a380e914dd)))))) (q (q (q (q (q (w 0x51e01d815901de 0xb1c237809301a1 0x51c200840f02e6 0x3bc01d8159058a) (w 0x2784173812681a3 0x1434274852112e6 0x11b401d80430baa 0xee01d80f301a2)) (q (w 0x344077c46d1089 0x33f201dc03b0086 0xdbc1a540d18122 0xec5148042828f) (w 0xb161ce89b68077 0x143441788dd06c9 0xbb64328444858f 0x20aa192cd5306fd))) (q (q (w 0x220c6a2436f845e 0x210e0038c1a8de7 0x862432c0071831 0x145c2a984a10986) (w 0x15cc04c4219987e 0x28605081028133 0x130e17282e706ed 0x220e17482e507e9)) (q (w 0x328410e80b704a1 0x4cc09781250252 0x25ce0388d10824b 0x26de23b84790a55) (w 0x30fa537c0711659 0xc645db8c110256 0x77407a88da94ff 0x333c39f48db97b2)))) (q (q (q (w 0x29fa547c7530eb2 0x21344588acd8692 0x9544034aeb8a2a 0x30c59c4af58ea6) (w 0x4ac0988c3c961b 0x2bd657a87369657 0x4fc09c824d1241 0x2ce62558b5c965b)) (q (w 0x81a5a6c0710cd1 0x5461042078152 0x49a5a9c2eb05d2 0x9e41644b5d82fa) (w 0x2dae03889b88593 0x33625bac0730215 0x26b43a04baf89d2 0x2ede65587e6935b))) (q (q (w 0x2f26014802507f5 0x2f4e31186251021 0x2f5e3e1858b0f79 0x30663a085990f09) (w 0x21fc1fd8bc90645 0x4442244c1b8196 0x2a3603e8a8c9843 0x2b824b2c07d12c9)) (q (w 0x1f422e4ae180fa 0x30f62188ae09873 0x2a52636c0c9183d 0x33ba54ac07d0576) (w 0x1b4434b4c7588ea 0xbd417b8444991b 0x31ee03e8c7a9927 0xd04235835b05d9))))) (q (q (w 0x1c661ab871885db 0x32ae3bc85050f09 0x32ce3db85050fbd 0x32ee1ab835b1535) (w 0x32fe1a881930e31 0xfe6003808d07f1 0x2dea667c5990e95 0x162c3c24cdb8972)) (q (w 0x3ec60d4ce38f16 0x208c6e5887719df 0x175c2248c9305da 0x28a45e98253114e) (w 0x17a7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,117660227911766),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,9335178534809304211644),(13,132506990543024),(14,6308741166),(15,1085497268072161446),(25,7822338328240803946633),(26,1049431081818857606),(28,941362284558745737),(29,614087779472288341232139903070),(31,5132066197312469211528637899882534),(32,737845511161783546451987890214),(33,614090803521052000414520320094),(37,14429921343),(40,76473524284731885874536631),(42,1071971074416402571),(54,1121523315976560841),(62,95),(65,139104395854000),(66,851247403742150682),(68,100615448510550),(76,9335178534808968667314),(80,4462655056206179551408873255616652),(81,968376736504135827),(86,117660696887312),(89,7932973744041330139274),(94,1121523315305357481),(104,1126033512673271955),(106,12416393279),(110,9261233907786281304210),(114,122407096840672632358789126),(115,105561371598912),(119,9335169527061703082170),(140,105565599522880),(145,23757471843),(146,74960559017599351705911430),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,1026919682631073959),(162,1139547611231740086),(163,941364485930737802),(169,100066833784966),(170,126456052383911),(171,126455112851590),(172,1116998822741934174),(173,9224471048769685340372),(176,76472970648196653763477643),(185,117660630597718),(186,1342097980676988938),(187,163355310700935027896652610293898863460406),(191,102266125508746),(195,1067478468093370536),(199,1121530463943147702),(201,1126030762283770029),(203,34760712756848120325087279),(210,864776896872423488),(226,131954281685136),(227,35667370430758769427669039),(229,616566986126356214876518875309),(230,8892357580805304238225),(241,837769598330101906),(242,1089971177462849682),(243,1089973376486105234),(244,76471679376112044857458838),(245,119309226336310),(248,3894608915953574152189928341495834),(251,76169447903163196956721199),(255,133606233923782),(259,4243142982560129671193),(268,330794342172799683370721218246018749218966),(273,75264524673627466696597649),(277,103916131229862),(280,8486344547652093501574),(284,968376736571383955),(285,9150512881256066572303),(298,4464575972337149952047),(299,4722884457306845331515),(300,623997044361407791257462661287),(301,119304595710031),(302,1139548160517415093),(305,131953610063935),(308,4243165518152533008410),(309,1139547611231781052),(318,136355683942519),(324,824258249557745814),(326,58035339099405435786018880),(327,126457662529632),(330,76171182144857987270131866),(334,12214599743),(341,6161707950666083065898),(344,9298028311794029068460),(346,5050916748228279694519476251271227),(349,516155),(350,1139516820879220912),(352,1135033563760001135),(354,132505043869835),(355,42041866001036290677712858972241281174),(356,6973445756352400326703),(360,139104932995265),(361,133053390217312),(374,76171551102260210659082434),(386,62128917250127),(388,1126002723596443818),(389,73148498557346151113310342),(390,6612357715470792692375182931247176),(393,132505044328583),(400,963883583378350214),(401,1035941177416278150),(402,75868876871442393124356238),(403,869297544769175725),(408,109412682498185),(410,136903225057464),(413,1080977169931051089),(415,101167351947411),(416,8966180596343327277250),(417,1486230763086635018),(419,1126032413161791658),(421,113263389532298),(422,139104597057709),(425,1126030763894612138),(430,8154384215269987958920),(433,1121529911972421813),(434,139104396050640),(439,4722911454161839267857),(441,873799495061913738),(449,133606502359242),(454,117659958960218),(456,76473782579687914745856205),(461,1121528814205788361),(464,76473745663680668939780273),(466,12886425663),(469,9150666050924544720942),(471,1139544311555875029),(472,282280555275775397087943393298),(474,1126032413162070221),(477,117661972979858),(478,133055135768722),(479,133055269986450),(480,1035945575999725773),(482,626472924476817976968210743453),(483,121503618965583),(494,1035927976296177703),(508,569517707998579937309007175827),(515,76473745663678468708729019),(517,1126003273486409882),(523,8412692696941886718105),(525,136351925100664),(529,106115422855322),(530,74962330121229603585056975),(531,1071983720075436198),(532,4501419935184466886730),(548,16913244316),(549,8412683683694915035271),(550,4243188036150737166358),(551,74962255829776474208657425),(552,4501537040870077489214),(553,517963990832963654),(554,4243215057748501389391),(555,463918595744325646),(556,9298276038908578627644),(557,76169927396920719559073873),(561,8486470663288824971407),(563,23757373539),(564,544999333096251417),(566,16242229475),(567,63475689917244338323857497),(568,510089329938044392780948045871),(569,8929246551057766998185),(576,35667370430758769427931215),(578,626472924366146514227314466984),(580,1089933788496764957),(582,8929151952371149299727),(583,7121267441558950232111),(586,1094477526070542490),(587,436897547668676625),(590,9334917295240027226251),(596,1121523865061171369),(602,118207567044691),(605,8966153550553824026792),(606,626472924476808980763803721880),(607,1080992019110232232),(608,74962293209714411527602344),(609,130855844044995),(611,16980508783),(622,75566793013019769407094922),(623,1071986469122949290),(633,1071969424813547693),(636,1139544311891157173),(637,1135039063399170220),(645,126456320450662),(654,5132068675007855468545188197531832),(656,139104396001450),(657,562985691509047338),(658,1139547611231748280),(659,5132068675008150652491811234914498),(664,40212919856297233820629624792371552270),(668,616559428347329890033756422194),(670,355820107844632593),(672,113812004061323),(673,614090803816416128959361179798),(674,1080990368768385136),(678,9187564047074940698790),(679,1117019163908300858),(680,1035945572509343772),(690,9224218816399394660499),(691,15053083660431359901748),(692,75264524673638461812965552),(693,38690090632502035901505565),(698,9335178534809304006837),(702,76473561196214090502406312),(703,1135012665723912256),(704,75567014414489848808702132),(705,1126034063570518211),(706,1135041812513849524),(707,74962367019201004297076870),(718,16913416315),(721,4612231019409416134716),(722,21270122686145945190425857842620121135),(723,174244678830568309621791576539623185326094),(725,4464643554371925901368),(752,9297996736012726501434),(754,626471715514154437426950881460),(757,1135041812513890484),(760,9039899997201130422428),(770,8929264569304701395113),(774,8523422700980246069387),(777,84122774093914),(779,4464503913093844484121),(781,614087780653141203167692800134),(789,9335178535360469106861),(795,1139516821147566234),(796,71939572733228475556675718),(797,9335178530960006799548),(798,113809789468817),(799,15089887040847405711394),(800,1121529912375025817),(801,1135043453593067613),(802,3187043),(803,3187015),(804,1139547611231617208),(805,11031603344631304355874),(806,2711851),(807,1121523315305160857),(808,80273610948675),(809,562985691509022737),(810,76171514204269013099806900),(811,1121529362552316105),(812,14942313105852063088706),(813,15052993570294320398402),(814,1035908187906162790),(815,30226244894692669982834698),(816,1089951383434608754),(817,121509726724252),(818,8855364996965891448886),(819,103366643654795),(820,1080944184179867760),(821,702641815480746012),(822,132504037064768),(823,1026942225639629000),(825,9298086833846011830353),(826,544971292731129894),(827,76171477324290564715634866),(828,7895909108658951888924),(829,977381183086927926),(830,131954281152575),(831,68725987041368),(832,1121523863249158325),(833,4464621029226963206169),(835,702640713217318928),(836,101713214709819),(842,58035302084293707128602712),(855,684627416971264024),(861,64986847178254026610950208),(872,4612122903329330552849),(878,837771247530205330),(889,76171477315281164759916679),(890,1085498367919128681),(891,819735405792378934),(892,837749804301860922),(893,864771402066083904),(894,16980533486),(895,824256598411174023),(896,927821796849270862),(897,544971292731105297),(898,1085494517682217105),(899,80273610948698),(900,80273610948704),(901,64080595611984007657504902),(902,1026919683100868776),(904,38690090632502035901292569),(906,623997344747949569275357003930),(908,1085498366912733360),(910,1135006073687965820),(920,41209840714467895687758130748242477112),(945,1117010367815032890),(970,41543303934557652608089443189505097754),(975,1035929081647349937),(997,8855256863845254815798),(1002,126456924520550),(1037,79172421287985),(1038,105562780868657),(1039,5050916748227246663339448310677564),(1040,508960089509019718),(1041,131956832059503),(1042,1026942225639678146),(1043,127008090284167),(1044,16108011631),(1045,576496490189807633),(1046,35667370426252419142180911),(1047,42041866001038708603197611320584765634),(1048,1117019161626460249),(1049,1117024659184681049),(1050,1974459),(1051,133602675793983),(1052,837749804301860987),(1053,4722911454162846089241),(1054,37783396511004687499534395),(1055,8855473062466563088465),(1056,102814740168732),(1057,1089989321216409735),(1058,9335169527061703049402),(1059,126457998663827),(1060,137454927315139),(1061,4908932453063313489329317242650770),(1062,8781623074816718921863),(1063,8523422700980246069390),(1064,71939498959765728715653262),(1065,33249260347934903160397866),(1066,2048241),(1067,6309281903255759478822),(1068,623994321104969183787613618223),(1069,1080949679992873053),(1070,8855139778499468304443),(1071,1126033512673779925),(1072,118209782366271),(1073,105565600006207),(1074,1089989317391147143),(1075,837755298839748666),(1076,16174760059),(1077,38690127728674708889518135),(1078,136354878636151),(1079,127007553347719),(1080,1040450275608019079),(1081,136351656632407),(1082,136353804632183),(1083,136354878374007),(1084,100065222320144),(1085,35666521677843004056191001),(1086,8965991420966902775942),(1087,118209782169742),(1088,563003284097818672),(1089,14497276099),(1090,34156212980577554080808998),(1091,1130536013192077488),(1092,109962371203209),(1093,118211527385238),(1094,4464621029226359300121),(1095,619044980127898243609214009407),(1096,3800421136337515962385),(1097,9187564043226314096808),(1098,1139548161054187691),(1099,576529476142719032),(1100,1089975025887764626),(1101,1121523864993988761),(1102,9335178538109382574258),(1103,9335178533711000649930),(1104,968374534997680271),(1105,963850593868234838),(1106,1121529912039489715),(1107,16912957563),(1108,105565599572026),(1109,16913006721),(1110,12885958746),(1111,1134987379708313724),(1112,1040449725382910154),(1113,1040450824827379878),(1114,657604169670852686),(1115,508942495712141337),(1116,4722659250934311673873),(1117,1121528813870096557),(1118,139105000005852),(1119,133603213631627),(1120,1117010367546597430),(1121,1121530462063755417),(1122,623997346814237139545686950059),(1123,1116998272918749241),(1124,136353804116064),(1125,1121496924475826326),(1126,72544330876522007136649384),(1127,14315123807345938333762),(1128,139105000005820),(1129,16980492475),(1130,9224241334399545000109),(1131,1126033512875180210),(1132,137455262802098),(1133,75566829811910882765136006),(1134,128107534688406),(1135,864771402401169472),(1136,968387731620315275),(1137,133054732394574),(1138,102814740168794),(1139,14430003350),(1140,12886392895),(1141,1117025761380720704),(1142,136351656632416),(1143,1089988770453708864),(1144,2048111),(1145,1139547611231699122),(1146,133606502359210),(1147,36876480672772091640733722),(1148,1139547611231748312),(1149,616549754653358691810852618290),(1150,16913465473),(1151,16644964481),(1152,16644571265),(1153,136351656714294),(1154,9335174031210079281335),(1155,1035945575462789254),(1156,1134992872366907451),(1157,8929061886975671803965),(1158,1134992872366907438),(1159,927847083804196911),(1160,113262583472192),(1161,80273610948654),(1162,136354877939814),(1163,1135044561695826115),(1164,972895731307430035),(1165,74962293218737005958398120),(1166,1130538209128112274),(1167,133056343752823),(1168,16711983288),(1169,842274297670213779),(1170,1094478076094660755),(1171,72544330804451768110547086),(1172,1080966725309087856),(1173,16912711773),(1174,1126030762283868333),(1175,1135039063399211180),(1176,131955691233424),(1177,1099011913835569335),(1178,517963990832963606),(1179,562985691710423069),(1180,74960522106096258035064984),(1181,517946946456313882),(1182,102265051635847),(1183,864792845160382608),(1184,126456253825191),(1185,1035927975893524519),(1186,38690090871222505516228633),(1187,1126002723596443802),(1188,35667554709024130031992854),(1189,1139540462862344379),(1190,626472924550663518751311913154),(1191,126457662529583),(1192,842258352066740240),(1193,33248374904215516744040465),(1194,6530642832140206915598),(1195,51685637364989677113843726),(1196,38690238436167345779466269),(1197,1139547611231699126),(1198,972895730502123655),(1199,851250702679785528),(1200,797207507151339576),(1201,1116976274834137143),(1202,563014832191553595),(1203,8855401009271242760281),(1204,8892357580805304344770),(1205,33249260347934903093248014),(1206,38690238463189493366611997),(1207,1089970077414260850),(1208,10335928343),(1209,126458200187019),(1210,100615448510488),(1211,463901001410535438),(1212,4722911454162846146608),(1213,102266795712559),(1214,62266837853083007162859654),(1215,4722659250934244638749),(1216,9187527987483609186358),(1217,139104395952309),(1218,5276264235128024588330),(1219,36876591447815424003498039),(1220,1080966173405634672),(1221,619043166554678859631886024850),(1222,4353679326865904680982),(1223,376370346302662927150102134806),(1224,1085473625686335657),(1225,98967590600794),(1226,1085494518957400233),(1227,73147945028910507017592978),(1228,851250702679785520),(1229,507950),(1230,131950053400672),(1231,9224457528623343550602),(1232,7084234324780115484736),(1233,684599925757370391),(1234,139104396050608),(1235,9335178535359059861691),(1236,131951059542065),(1237,1080943079768596527),(1238,9150449851754151936057),(1239,113810661916807),(1240,589330793735931501662757781691),(1241,102266795933759),(1242,972895730905194646),(1243,132507124932816),(1244,1040449725315760270),(1245,7084252354570109820987),(1246,594249909095418699298768379933),(1247,118211594215559),(1248,8412710711340798935190),(1249,8929061902373466046630),(1250,972895728220422279),(1251,614091106047893552814687387848),(1252,968389382498336903),(1253,8412692695292619317442),(1254,1116998273120706712),(1255,1094493471136735379),(1256,1026942225236975816),(1257,1044962122311327951),(1258,1139543212044034234),(1259,70424282919606135317520431),(1260,4280162589091381600311),(1261,7969961829225159319755),(1262,9335178504020361101482),(1263,75264635363109006095352008),(1264,1071986468854513851),(1265,1035941176476033082),(1266,1035928531555762310),(1267,9298280542513307254996),(1268,2787923925547077441186245571557500458430292006),(1269,1094477526070509718),(1270,100617260679225),(1271,34156212967058508257304590),(1272,1094477526070411403),(1273,75566792792319196128297106),(1274,9224241334398806737050),(1275,8818412964777934823578),(1276,9039481125597648486460),(1277,1139548160517677269),(1278,126458199982199),(1279,576514084792131672),(1280,8855378521515850530959),(1281,1121502422369714342),(1282,977398780709625990),(1283,576496490391142429),(1284,553978492321456153),(1285,553996086655246361),(1286,1121530462063894697),(1287,136905573990569),(1288,116010826260627),(1289,100616656593031),(1290,1094498968359362743),(1291,133056142303399),(1292,828762948898070675),(1293,73148498539327906729353366),(1294,4612217503663067455550),(1295,73148498539320759702175878),(1296,1071983718934585510),(1297,1126033512673747122),(1298,544971293200973880),(1299,36876591438814822623879230),(1300,1990897),(1301,4464548950739855573017),(1302,1139548159443640499),(1303,8892402629997260972201),(1304,9187564047074940551344),(1305,8486466157489234174016),(1306,138548934877277),(1307,589328375810464763713057996970),(1308,133606166577322),(1309,1126034609567867050),(1310,16779190503),(1311,16309403835),(1312,1139544862452711644),(1313,1040449725517127830),(1314,1071971074416271499),(1315,619028659481759492425294889094),(1316,596759038434490537482842063042),(1317,9335178532060927746253),(1318,1071971074416623761),(1319,1099011914909311159),(1320,8412683683694915371161),(1321,139104395927753),(1322,864790096045735999),(1323,544751652661578232786224021644),(1324,1080992019110232231),(1325,133606166577325),(1326,1089954680828477532),(1327,9298023790046486437952),(1328,73450730012249808406995078),(1329,62128917282895),(1330,16779108559),(1331,133606166700245),(1332,4722929486155689426973),(1333,864788446711185552),(1334,619043469044410693370374078598),(1335,130855844044939),(1336,1117024663345430617),(1337,1121502422705299632),(1338,508960090515767313),(1339,8966162581944348033224),(1340,1990894),(1341,1990863),(1342,2048207),(1343,69823436044572409723961478),(1344,563012082338586641),(1345,12215066687),(1346,113809789468811),(1347,623996740801390950243113902174),(1348,4612235510914348630090),(1349,4722929486155488100432),(1350,414381198463688733),(1351,76171181910646609202823216),(1352,16779157731),(1353,8965991420966903046278),(1354,4722929497701635285051),(1355,569491108199053146256080355390),(1356,9335178535358522949788),(1357,74962293209726508034818248),(1358,562999985160208413),(1359,9187577548526832779416),(1360,1071971074416656519),(1361,9224493566767822184658),(1362,1121530462130856089),(1363,1990887),(1364,4243188036150669795353),(1365,9187564043225576104141),(1366,8781695141208057626792),(1367,69521204589670402503540930),(1368,9335174029561080512725),(1369,436899746691932177),(1370,8006463442074871758928),(1371,8929061901822569136274),(1372,1035929081647349928),(1373,1089998115900416135),(1374,1099011912359174291),(1375,589329584920792352575284904130),(1376,9298280542513911234761),(1377,8781690634858376126599),(1378,1121530463808970968),(1379,8781587041620982030471),(1380,5719040153687721467986),(1381,1126003273486450845),(1382,69823436044572410328400006),(1383,1139547611231781084),(1384,118207633956927),(1385,619045284241096700763609383062),(1386,1040450275608510671),(1387,13087727702),(1388,623997044361407791257462669479),(1389,138554572808238),(1390,9335137994166119268546),(1391,114363102503110),(1392,119305602343004),(1393,2048231),(1394,1121528814205984976),(1395,7600752195183987212422),(1396,544971293200973849),(1397,8523368657784785199298),(1398,436884901674221593),(1399,101167352135815),(1400,1121523315238314134),(1401,1121530462130938039),(1402,72544035498873317027749938),(1403,436900847076180033),(1404,576514084523606095),(1405,819708464736944157),(1406,75264192524147749270519960),(1407,38690127728669760617431095),(1408,123617277192009961460531234),(1409,124806851911818),(1410,14564352151),(1411,9224444017824461439114),(1412,1040432681274515591),(1413,596759038729620384823781081144),(1414,133605160050835),(1415,702641815480746077),(1416,35666890743346460969328665),(1417,340322913303737522867591091067267773079578),(1418,101167352135827),(1419,133603012305043),(1420,837768498281513018),(1421,1121515068766748853),(1422,9039931532844889342146),(1423,139102986281117),(1424,16779190479),(1425,118210855911559),(1426,1116992773347090489),(1427,3468402267056396263453),(1428,71939572733229025648509067),(1429,623997346519066691626903617670),(1430,1121522214183026840),(1431,105563317329944),(1432,100615448510510),(1433,563003286044147741),(1434,9039454100151123853394),(1435,9039926980311222476882),(1436,5050916750347811169620683816288450),(1437,1026919682631098536),(1438,8523413693780991590534),(1439,833236304170303536),(1440,9187505488733838868674),(1441,139103590383803),(1442,134156727935186),(1443,8892402627796627038377),(1444,1116958684795871261),(1445,1085498367650693293),(1446,8855369480777396961392),(1447,1089997567889662135),(1448,626473226450018471840713294012),(1449,1126033510593151158),(1450,1139543212379611305),(1451,118211594018951),(1452,118761685926071),(1453,9224444023323630477517),(1454,873801143523885190),(1455,9187505488733100589209),(1456,1139516821147631786),(1457,1117024664419237999),(1458,1116941641694167065),(1459,8006855301971831169081),(1460,576514084523597841),(1461,1040449725315760267),(1462,9335079443521531822237),(1463,534855082379341742467445383194),(1464,9187505488733570433170),(1465,1121528814004134022),(1466,113809789468807),(1467,76473782579687914410311897),(1468,1139547609419391129),(1469,1121523865061089449),(1470,1089989871509602502),(1471,139102986395821),(1472,1085498367919333575),(1473,1139547609687875765),(1474,8375371313497647243314),(1475,131954348130353),(1476,75566792796825545340256426),(1477,576514084792131664),(1478,1085498367919333552),(1479,1126032963588931754),(1480,1135044011537080521),(1481,1121523315305275561),(1482,6604483882421463040082),(1483,842273746773524627),(1484,1121529912375042229),(1485,2072807),(1486,1139547611097399465),(1487,8375353294700285845542),(1488,8781695141206782566535),(1489,119305401016411),(1490,1949883),(1491,977334451762331713),(1492,56524071293044243475513390),(1493,2072814),(1494,594269251760900024081905549337),(1495,76473782548160517324259532),(1496,1139547609419415733),(1497,9224466514930870706330),(1498,133055471313042),(1499,1134992876326314011),(1500,116009685147786),(1501,968374534997622918),(1502,105565330817087),(1503,963823652544299033),(1504,118207835914375),(1505,972895730904776839),(1506,4353868498392762753046),(1507,563003285842886721),(1508,118761685377159),(1509,5131927531102000933633429189550094),(1510,4612122919274195460125),(1511,4501442453182268006429),(1512,9335124484466077704362),(1513,41875712506512215824925410205155434555),(1514,4722803383716654219293),(1515,1117019165250478158),(1516,968376736503939206),(1517,71939498950755776856178823),(1518,4464621025928226742289),(1519,576514084456497177),(1520,1126002723126460555),(1521,4722875425365827223599),(1522,117269494144196338226946082),(1523,133606837903547),(1524,122105197422654854925770786),(1525,1126032411886985386),(1526,1121528814205984944),(1527,1139540462862303419),(1528,139104597450972),(1529,126456051916854),(1530,9224466514930870689962),(1531,842273196279382070),(1532,75566645394020188273590410),(1533,9224444017824729743498),(1534,9187577558973266985127),(1535,1121529913046163637),(1536,1126003273486385299),(1537,8892402629995650326701),(1538,1126003273486385291),(1539,9335169500120043937965),(1540,6161707950666083065870),(1541,8892402614052329169094),(1542,1103514961828012178),(1543,8596714223584733315110),(1544,7969961822627082592394),(1545,453136230334535913870138818642),(1546,117112015798416),(1547,9298023808193931870364),(1548,1035933479626268736),(1549,69521204589668203077492890),(1550,968356942811578464),(1551,873796744135131270),(1552,16913244353),(1553,133055739748507),(1554,75264524664623017160548528),(1555,8486470663288824971398),(1556,1117012018828214457),(1557,4464621025928092524561),(1558,118207634554970),(1559,8781690634857772138630),(1560,1121514518809747640),(1561,7342335626572550955046),(1562,118211392749703),(1563,7711671320714378879023),(1564,70375254491224),(1565,864790096045736000),(1566,121510598541409),(1567,1040455773166624934),(1568,69823878766432928203858114),(1569,4612231017211601076286),(1570,73148498426729117535846534),(1571,1089989320612429970),(1572,102814606057614),(1573,1139516821147680944),(1574,73146948769602194700722267),(1575,8375353294700218466342),(1576,1695931),(1577,2072783),(1578,13892321338),(1579,73148498426729117535846543),(1580,15369437304),(1581,1094505566838505638),(1582,125908511481958),(1583,6530642832140206948390),(1584,127558852591782),(1585,76473708752162177274044570),(1586,1071983720074961031),(1587,1085473625619234989),(1588,1139547610761617589),(1589,34156212980577554080808974),(1590,968380584526274698),(1591,972895729025728659),(1592,53332488683585),(1593,864793943195304000),(1594,1126030764095946956),(1595,9335174003719671251113),(1596,8523260545001891299391),(1597,576514084792033297),(1598,71939609680763667063554182),(1599,1139548161054744764),(1600,4612231017210325721117),(1601,626473226671194738295756398762),(1602,121510397894802),(1603,85221144526906),(1604,133056343490679),(1605,9335178532060927582381),(1606,510074822127205710385287487535),(1607,4243192539750297198647),(1608,9187577554575019221164),(1609,16913244361),(1610,599232500218713724553526886600),(1611,133606166700233),(1612,1085495067438088337),(1613,75264524637588223847489704),(1614,9150404799260976144438),(1615,1121523865061171383),(1616,7158165463545855164550),(1617,4908912641489139218137072927146134),(1618,1116976276981891161),(1619,136349643120727),(1620,136353804386393),(1621,1035941176878686272),(1622,134704335896755),(1623,436899197137412125),(1624,7896134288640320413774),(1625,126457662529626),(1626,6752183951195412414550),(1627,70428415467721786926940354),(1628,1089954680358510679),(1629,74962293182703810289180872),(1630,118207835955342),(1631,9224457535221688541357),(1632,35667112144808293027143702),(1633,1044952773643403353),(1634,136904567341208),(1635,918845935957803149),(1636,119311374590104),(1637,68723839295536),(1638,2072817),(1639,100063544926298),(1640,4058576456583313965070),(1641,544988887534731344),(1642,62126769504303),(1643,596759038729620380975490383928),(1644,9224444023323630354636),(1645,1121528812863414441),(1646,4612235521359776063517),(1647,16107659375),(1648,8855139796093801996316),(1649,1117019164310954048),(1650,4612231017210392829981),(1651,7896044216647773003834),(1652,8892357563211104788625),(1653,114912791191690),(1654,103916131229846),(1655,569519219192770461741031547037),(1656,544997681681260569),(1657,73148498426729669506531496),(1658,132507124932784),(1659,9298194954321929101383),(1661,101167351849095),(1663,873798944500670602),(1664,8412544060560386654376),(1665,1139543212044009644),(1666,1121530463808970936),(1667,1080970025320677544),(1668,927820695659610193),(1669,1121523862846480534),(1671,1116991675178483832),(1673,103366643605651),(1674,1089988764011003926),(1675,134156727763122),(1676,9298280542513239957673),(1677,9298023757610624966720),(1679,119310837670039),(1680,9187568552321285021865),(1681,76473782579687914745594029),(1682,1139543211641413819),(1683,968375087236792473),(1684,569488085626128081716771414038),(1685,1094478076094898346),(1686,9335178533709792370861),(1687,76473708765686720051503284),(1688,8966153550553824026801),(1689,124806650757288),(1690,8412557571359201657000),(1691,9335174031210079256727),(1692,8412526040113757872262),(1693,1135041812513841332),(1696,563012082338488349),(1697,896317493198766215),(1698,1094477526137757831),(1699,68915671629080378624770198),(1700,68915671629080378624761991),(1701,544997681681326127),(1702,1139544861982556347),(1703,66524816007216),(1706,6936818046012461760659),(1708,69823878640316744065187990),(1709,76171514204269011489185942),(1711,9298280542513306992820),(1712,118209849516210),(1713,1121521114201645228),(1714,1139513522210095258),(1715,8929174493463661822102),(1716,576514084724998173),(1718,927840490828922958),(1719,8486430115490425069607),(1720,549472143847800858),(1721,12483018798),(1722,139104597409980),(1723,98967590600800),(1724,517946396499173414),(1725,1035926881885814886),(1726,1139544861982597307),(1727,76472970675220451356410024),(1728,9150620988537844391975),(1729,549472143847866394),(1730,1094478076094898349),(1731,299617156619161784526542594073),(1733,133055269232695),(1734,576527830432464958),(1735,16711983320),(1736,1080969473349263407),(1737,1080969476101775532),(1738,34155954712645875041427470),(1739,4169428079254035619857),(1740,102264246067216),(1741,3468402267055859392538),(1742,563002733939277853),(1743,828762947891437703),(1744,5276264235127957438502),(1746,101712409403439),(1748,576496490458341432),(1749,68723839295544),(1750,4722929497701635309627),(1751,1035913683047768091),(1752,56220363837385567313289274),(1753,549472143847866410),(1754,9224466535823403532434),(1755,563016478237351991),(1756,1121529912375124149),(1757,117660696887324),(1758,995414823251222622),(1759,131955220668463),(1760,1139543212379472041),(1761,9150404794861318774800),(1762,436884902144081968),(1763,508942496181977136),(1764,7158178974346951868550),(1765,576527830432464955),(1766,576525631207882811),(1767,1139547611231649980),(1768,576496490391207965),(1769,1139543209292464297),(1770,614073270923579871696358178863),(1771,9224444017823588917418),(1772,7600923328665922953231),(1774,12885688383),(1775,563012080190840879),(1776,864771402066083903),(1777,8929260072845322149934),(1778,576529478290464848),(1780,1134986277444886544),(1781,995410430440046736),(1782,9298239962829606625341),(1783,927827290380263451),(1784,4501415414540529975325),(1786,136355684073591),(1787,3712052378169726105797230275715086),(1788,1121528813870317752),(1789,6309281904905026920462),(1790,130857454854339),(1791,75566829807402332852404358),(1792,1089956879381831773),(1793,8929305058264664997967),(1794,563016480385097815),(1795,4464621029226963279897),(1797,133606770761839),(1798,1135039059975954544),(1799,1035941177416278155),(1800,1139544308938367149),(1801,1139547611231264925),(1802,1094492919233421465),(1803,8255176763),(1804,569491108199053144606812913726),(1805,138554572234864),(1807,8966153550553756647558),(1808,9150512902143969075257),(1809,508960090314367005),(1811,576496490458251311),(1812,7158178965549248299142),(1813,616566985868173854888867324057),(1814,1080962878159519856),(1816,7084067686645966045206),(1821,1026919682966642856),(1822,1049464069583937707),(1823,126456051982451),(1827,75566829870472521126871208),(1828,138554572284001),(1829,131953543487632),(1831,138554706968699),(1832,126452226809958),(1833,15368953979),(1834,8486470650642897723526),(1835,1139543209829400749),(1837,16241868923),(1838,102264782938136),(1839,1117024661198004336),(1840,133051108515864),(1841,102266796204086),(1842,8855473044873370263623),(1843,614090802635468669987398074460),(1844,9150422813660022513722),(1845,614080524773717556881762533468),(1846,1139547609419407541),(1849,9224466514930870706333),(1850,4908818522378598653545324881354778),(1852,9298275989428407902297),(1853,9298275991627162722397),(1854,1022435325195247754),(1856,9298122867041077305433),(1857,1080917243057619023),(1859,126458199466074),(1860,1135033564296872055),(1861,8486186877131357364311),(1862,72543149884003947343372326),(1863,1126003273486385309),(1864,8929075414271926919334),(1865,8855301899841528520768),(1866,75264672153005564112576664),(1867,6789212565475876470904),(1868,626472924476817994559859818664),(1870,8965959893569615552647),(1871,1892539),(1873,563012082338586703),(1875,1117024656970113136),(1876,1116971880411979792),(1877,8929151952371149709393),(1878,1080990362393010288),(1879,1089997567486255182),(1880,1040450275608486038),(1882,9335047913376606331069),(1883,113262180917326),(1884,131953878589552),(1885,9150553451042148909206),(1886,76473745663680668939780263),(1887,69823878775441777262977166),(1890,1080994214576455824),(1892,9187564043225643098295),(1893,75264672256576809529155728),(1894,174244844882623542533749724119440925270030),(1895,5111783787408652625982233968566452),(1896,126457193234599),(1898,40213325529249014482013200449713340550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78a67cc8231529 0x175c1764cfd8772 0x33e65148cf91a1b 0x34463de85990e8d) (w 0x1b7268ec2811831 0x10c44fc46dd811a 0x28a412988a713be 0xf2c22282fd17a6)) (q (w 0x34746868c93155e 0x11246868cf919de 0x90c69349f99926 0x277e6c789de97a7) (w 0x27e431286290f0d 0x15524fccc211452 0x33f2245c5b70916 0x16ec2aa8557048a))) (q (q (w 0x16643a94cf995e6 0x122c1fa4cfd900e 0x1edc1e387d88917 0x27e651489f90fc2) (w 0x10c422fc07d08bd 0x1f143f983871a1b 0x27e4409878d0c66 0x35ca4fccc211452)) (q (w 0x1fb403e82531bbe 0x21fa68ec77f10aa 0x30f468e4d2781f6 0x30f62eb89f91156) (w 0x30f268ec11b0841 0x19400b4c219842 0x1edc1c387e0987b 0x333e66787de9a7b)))) (q (q (q (w 0xffc21888ab08b9 0x1f44fc8c210fe6 0x10aa4fcc4490222 0x1c4435e442b80fa) (w 0xaec3bc87c30dbe 0x112e18b844a8e23 0x32c07b8e0f07f5 0x1f473340f79836)) (q (w 0x34fe28986fc9843 0x173c6f78b6f0e21 0x14345c6471180fa 0xa3c70c4b6f89d2) (w 0x1fc448082bb1a7e 0xa3e2e7807d13f2 0x11ac1ad83af088d 0xa3c3ec43418682))) (q (q (w 0x1bac286882e851f 0xd5c3888b2714c6 0xea41e5844705fa 0x1f44808431155e) (w 0x198e17a86628e23 0x1df4371856b0e95 0x2c3407b87110fca 0x198c48082530576)) (q (w 0x3de14789f90682 0x11d423d81e30aad 0x15ae6778b6d027e 0x35ca388c9011b19) (w 0x10a417c07d129e 0x349c44582c71792 0x1f417c84410196 0x29446528694858f))))) (q (q (q (q (w 0xbe4274850d1702 0x173c75b8e8300fa 0x20bc16388770e22 0x10c45868d3f0ad6) (w 0x240412982bb0bae 0x27e407b8443051e 0xa3e2e78dca81ef 0x972163c0cd12b9)) (q (w 0x256c12686fd098a 0x24b4157456b8196 0x277c4e881f50a1a 0x15b412986631532) (w 0xf2c3248b9b1b1e 0x1dfc6e387ec8d2b 0x18c431a87868e23 0x15ae528856a8c6b))) (q (q (w 0x23724aec5990e99 0x110c5b6832f0ad6 0x175c5cd8cb70d2a 0x16dc5078d8f0c92) (w 0x3de4fc80f70ada 0x15ae3dc862d0f85 0x3a32147c8ff051d 0x1d2c3ef814b022e)) (q (w 0x36fc1a08877051e 0x3dc6b982bb1452 0x44403e825313f2 0x28a447f428f81ee) (w 0x1f407b828f02b2 0x9141a68d32851f 0x15b43248a0f19f2 0x94c2eb80f7051e)))) (q (q (q (w 0x8a466b40f793f2 0x198c1a08cba851f 0x143463a8adc8d2b 0x217642e878691bb) (w 0x27465b68c97152d 0x2a5e56e84430d29 0x173c15d83411c31 0x1fb428088ff0fe2)) (q (w 0x3dc3dc87e9152e 0x1fb44e8807d13f2 0x1fa43f88a9711fe 0x173c4fc80f70576) (w 0x23fc61c49d180fa 0x111c17e869518eb 0xf441ff89f90862 0x31d265bc9d101ee))) (q (q (w 0x274465b844311ba 0xffc4fc85d70862 0x18b46de48dd81ee 0x3dc46e87e50fb2) (w 0x18d422e48dd80fa 0x38c58949d180fa 0xffc456845c98eb 0x1f407b87d90862)) (q (w 0x15b463a86e488bb 0x22b603e85cf04f2 0x173c6f78b130dbd 0x173c63a4b1380fa) (w 0x21544e84c7580fa 0x1b92456c3ff115a 0x1b524e8c56d18ea 0x18c4228848f0b32)))))) (q (q (q (q (q (w 0x2c4c63a86e90dd6 0x35cc03e85cf0576 0x94c45682d113a2 0x114603e82790ada) (w 0x15b41e88a9908ba 0x10c42eb89f90682 0x3a0a22ec0f711ba 0x1edc3ec845d05a2)) (q (w 0x10c41a08a9908a2 0x27e42b683d10bae 0x1e0a228c0f711ba 0x1fa446882a915ee) (w 0x237420a845116da 0x10c44fc80f707fe 0x111207bc07d0bae 0x2d4a228c2f105e6))) (q (q (w 0xf7c12980f715ae 0x77433b40f78bae 0x271470f445d949e 0xae45f1467793d6) (w 0x237603e8ac8915b 0xf7c06588db1969 0x1a840a5868c91b7 0x274603e8a86938b)) (q (w 0x27e63bc8c7b0d21 0x1af2543c82b0d39 0x2b4a564c74715da 0x25743f54ad3960a) (w 0x1ee431387c492bb 0x1dfc5b387109627 0x1d1c45b86bc8e23 0x28525b3c7790f7e)))) (q (q (q (w 0x93a569c1dd15a6 0xcec22f411b8236 0x2f060768bc0996f 0x1dcc311854f0c39) (w 0x1d841d28d730a12 0x175c176807d0ee2 0x187266bc0f7114e 0x1d9c2a781f712f6)) (q (w 0x35cc2848cd705da 0x1dcc45387710c46 0x1f407b85d70ec2 0xf2c1e88aae8c3b) (w 0x27a266bc4450c47 0x2f245e049e98452 0x9dc14c88c499f3 0x33e4549429984e2))) (q (q (w 0x2abc14c855309c6 0x3b408686210842 0x188c222835b06a2 0xbb4649861d0892) (w 0x385469945538bae 0x19dc4f58421029a 0x13840be861b1cfa 0x3f469544f389e6)) (q (w 0xd44279829909a6 0x188c222845d06b6 0x175c1768c930892 0xf5c499429983ba) (w 0x68442b445d8796 0xd6c286871909c2 0x218c43544f386a2 0x229c4f1876b0e7e))))) (q (q (q (q (w 0x22ac2eb82ed01ee 0x404689461b80fa 0x3b45e0810b024e 0x201c0a587528c3b) (w 0x23164748d8c90d7 0x33e6076810104e5 0x5bc0be89850c39 0x1f400e81ab19f2)) (q (w 0x23a44628cfd1832 0x23a400e894f1156 0x151c4ef48c580fa 0x215c2714547955e) (w 0x1f1453187f290af 0x28a446285c71c36 0xbb430d84490862 0x26743f9461b8bae))) (q (q (w 0x44430d48c59c92 0x143465f461b8892 0x10c455a8cee933b 0x1f43b0876d070e) (w 0x112407b87671452 0x186c2eb82ed1926 0x358c6984c199156 0x143438c899d09b6)) (q (w 0x138a38cc35106b6 0x151c4e780cd16ba 0x3f424a45478cee 0x151c56984d31a56) (w 0xd6c6498449174a 0x1174222871906a2 0x175c2a982ed0c36 0x1db22a3cc1901fb)))) (q (q (q (w 0x7dc6b9455394c6 0x1f43b987670c4e 0x3dc30d854701fa 0x151e25389e881fb) (w 0x52c53184f30fc1 0x335c28284310e5a 0x324c17687d90fbe 0x1d2c3db85d7177a)) (q (w 0x13ce224811101fa 0xa6453187190fc1 0x175c17687d90862 0x13cc22e84450f6e) (w 0xa6607e80f70eca 0x1cb414c862703ed 0x3f43f384f30fb2 0x151c3b640fd80fa))) (q (q (w 0x1f46de876683ef 0xbb634a85528533 0x1d9c3b087690862 0x154a279c0f701fa) (w 0x78c0f785f709d2 0xf5c04c83d107f2 0xd0427984470796 0x3f42eb84310cc6)) (q (w 0xfe607b87670ec2 0x2bda279cd3f01f9 0x14345c08a511cd2 0x110c3ad843109d2) (w 0x3f407b876916da 0x35cc0a581f700fa 0x1d6c3b8862d0b1e 0x13cc3b585d7105e))))))) (q (q (q (q (q (q (w 0xfe439f807d01ee 0x111a0fbc0f70ece 0xfe2176c62305da 0x9aa0fbc1f70222) (w 0x277c10f84e912be 0x15b433182990c92 0x154a14cc8a90eb6 0x2db45a085b7096e)) (q (w 0x10c443182990886 0x5142b687670ed2 0x198c55a89de8533 0xe1c318856d0862) (w 0x1f43b382d10eda 0xf14122857c87f3 0xfe45b682a9141a 0x7dc2b681450532))) (q (q (w 0x3f407b87690ec2 0xa661a080fc83ef 0xfe67108cd50f7d 0xc8c0118bc906b9) (w 0x8240538ae107f6 0x52c4bc81a11b22 0x204440387ed0452 0x8e48088770862)) (q (w 0x8c6a58a630fe1 0x8e1fc86630862 0xfe401187cb0e99 0x111c00e82fd0d2a) (w 0xa6407e84310c46 0x3a4a011c07d0cc6 0x10c431184470d2a 0x1de43c1866301fa)))) (q (q (q (w 0x23a414c80230efe 0x1fc46a587ec8047 0x318c5ab861c87f3 0x9c433386fd1526) (w 0x7dc15080ed04e6 0x8e07e80230bae 0x35f22a3cca50b55 0x134c2628b610a92)) (q (w 0x1af461586968aa7 0x15f63dc87c30f7e 0x1b0c5c385a70d39 0x1fc408b87eb0fda) (w 0x1a322d3c8ff1842 0x8ec34e868508d2 0x45c2be85a700ca 0x2a6a234c877199a))) (q (q (w 0x15f646884e916a2 0xeac358822d0e75 0x2a642b084690e3e 0x144c6668553075e) (w 0x175c21886fd022a 0x7dc07e8023052e 0xe82011c0230222 0x34cc74c43ab82ca)) (q (w 0x1c4457b8e9288d3 0x1f41ff8b671b22 0x41c0358a6c8aa7 0x154c1aec35d00ce) (w 0x722d3c43102da 0xd7403e88e90aa6 0x134c2d3852502d2 0x10c442a86fd0756))))) (q (q (q (q (w 0x106422388e9003a 0xa6c14f8d33141e 0xa6433186231532 0x15b44ad81f70bae) (w 0x7603e802301fa 0x5a628684b90a55 0x2a644ef83cb0915 0x23441ad8b410cc6)) (q (w 0x7416882971afa 0x8c2b681f70bae 0xc24699401d81fa 0x28344ad84f1099e) (w 0x23445b6856d078a 0x110c22084070542 0x175c0fb8023003a 0xd04176401d81fa))) (q (q (w 0x3f421887670cc6 0x8e07b87610ed2 0x1ad43b6822f0e61 0xb1c22583ff152e) (w 0x13cc01d876b0a9e 0x8c2218b6d0ece 0x18bc3b4801d01fa 0x1f407b87710eb6)) (q (w 0x19dc61482168047 0x198c1a081dd0196 0x7401180fd08ba 0x7dc1508e7283ef) (w 0x3f400e80230bae 0x56431687668047 0x74011807d0ee2 0x3a7c02841f781ee)))) (q (q (q (w 0x3f401181f711a6 0x2e9c4ef4023803a 0x1d9c331834110aa 0x1d6c2b685d70862) (w 0x1f407e802301ee 0x28345cc8b1880a3 0x110c7098b6d1682 0x3dc02887690ada)) (q (w 0x14607e8023003a 0x19240fbcb05042d 0x7744998e111ac6 0x35ca14cc56d120a) (w 0x1db43b38631091e 0x8c14c805105a2 0x1f407b80fd003a 0x1f5412a8726803b))) (q (q (w 0x1bdc17387770706 0x2c0088015142a 0xbac174855f0392 0x347422340238f5e) (w 0xbc417982ef1106 0x15542f6856d0046 0xbac174875f08a2 0x762eb80f7003a)) (q (w 0x7455786231929 0x163c2ca88148047 0x1d542c4875680a3 0x1f41f140f780a2) (w 0x95603e846081fb 0x10b214cc07d14e9 0x1f41f442c780fa 0xbce03e83ea85db)))))) (q (q (q (q (q (w 0x10ba1a0c07d07cd 0x1f41f2435b80fa 0xda603e836886bb 0xdaa1b3c07d06cd) (w 0x1f4621436b80fa 0xf8e03e8afe8707 0x2cca15ac07d0569 0x1f440f43e580fa)) (q (w 0x95e03e825687cf 0x2f32186c07d0619 0x1f459343e980fa 0x10b603e8cd287d7) (w 0x35ca217c07d17b9 0x1f46cd445180fa 0x118603e879488bb 0x2f52245c07d1b59))) (q (q (w 0x1f473544f380fa 0x154e03e8a268a9f 0x23da247c07d091d 0x1f476645a780fa) (w 0x186e03e8d288bdb 0x56230ec07d14d1 0x1f401d415980fa 0x10e03e80428077)) (q (w 0x205a03ec07d0b49 0x18c4313880f05a2 0x12a625c84a88b4b 0x12a2311c2451635) (w 0x4dc25c82490caa 0xbac2c1462f85a2 0x19560ea8e968b07 0x2a320fbc1f70ab5)))) (q (q (q (w 0x2a4176455b8876 0x19de0178d428ccf 0x72a34ac14b1319 0x64c29741cb8366) (w 0xc1c179471189da 0x2ae40f78cf28e33 0xc1c17647319936 0x15844b686ec8ebf)) (q (w 0x2fb40d98c910222 0x12ac30486010996 0x176c3b782d1102e 0x80c644850f0c42) (w 0x18bc449479580a2 0x1441018c890f2a 0x1f2e01288648f2b 0xac25184d50c41))) (q (q (w 0x362c18c85171086 0x2d023eac2031912 0x1443d587fd068a 0x1f543d58acd1b16) (w 0x1f566c582031912 0x362c1018c8916d6 0x20be5e48a7e903f 0xe6440782990d49)) (q (w 0x10445a087ef1492 0x1443d587fd07fe 0x1f5445883190a2e 0xe666c582031912) (w 0x26e41cc881f105d 0x32246c587ab0faa 0x175464143998406 0xe24244845e8fab))))) (q (q (q (q (w 0x1bb408986a50fde 0xe643e08601021a 0x37e40fc8d3a903f 0x10dc3f1482f958a) (w 0x219613c88ac90c7 0x196e204840d0cb5 0xb3a454c60104a9 0x1dba47bc6150c02)) (q (w 0x7e41264897912e 0x24ce21b8c7a9203 0x4443768e230f81 0xe663f187ef0732) (w 0x1e2430a88b71335 0xe6640f86cb0732 0x205c3f184370f29 0x1441cc880f05a2))) (q (q (w 0xad42ed876e8f2b 0x1441cc880f086e 0x1e543c482031912 0x143c31087e3102e) (w 0xe6440782031912 0x1fbc1018c891736 0x13b44b08bec80a3 0x1e2410f81f912de)) (q (w 0x3b242df8ac519b6 0x1443aa86150c02 0x332c40b43998956 0x207e1e683bc8f2b) (w 0x2cfa4afccd50e71 0x25860d786150c02 0x50c39c848d0339 0x18540d789610436)))) (q (q (q (w 0x1a9402887550c22 0x24660628918891b 0x180424781ab0f11 0x25863f780510eaa) (w 0xea41f08b590fa5 0xf861ff80510eaa 0x21343308a4511c1 0x37e2426c0510eaa)) (q (w 0x238613e8cb90486 0x25b630483e10855 0x2c724bcc0cd1785 0x26362df85bb096e) (w 0x18043c4848f1335 0x1fbc02887550c2a 0x27a61f885be939f 0x225a431c86308bd))) (q (q (w 0xe0412a48978c02 0x1a940878e00941b 0x1fbc30082991872 0x32c3e98cb9144f) (w 0x29260288755016e 0x1fbc376848918e1 0x2dc3e98cb9139e 0x122602887550196)) (q (w 0x1fbc1c08a6f1d55 0x122408782550a1e 0x31c33087ef0c02 0x2dc3e98cb90182) (w 0x32c48f8a49101e 0x5da244c0510eaa 0x1fba0bbc40f0812 0x143c51848a99152)))))))) (q (q (q (q (q (q (q (w 0x292627b8c029463 0x2b12528c4e915c9 0x218c40b4a698aee 0x228446e810a90c7) (w 0x1443aa84890c12 0x213246ec7ef086e 0x21fc60d837506e2 0x10dc4b680e106e3)) (q (w 0x247c1fd89190fc6 0x12243f780510eaa 0xda21bac2f707fe 0xc6403187c11d56) (w 0x209c1fd8bd90606 0x1fbc02887550c22 0x23843e9484d8912 0x23861ff80510eaa))) (q (q (w 0x1a94368884d0edd 0x23743f78739139e 0xdd447089190fc6 0xf841ff80510eaa) (w 0x1bb421f8cdc86eb 0x103c2d086cb021a 0x23841fb882f102a 0x12244e787ef0c12)) (q (w 0xfda1f0c5dd07fe 0xdd41f0891f169e 0xffc02887550912 0x2c8c0b08a4686eb) (w 0x13dc14f85fb1846 0x286c10e85d51a6a 0x336c1fd83f71da2 0x1eac3fe891f1bea)))) (q (q (q (w 0xf8602887550912 0xdd42d0cccd102d 0x1bb40878eaa86eb 0x1f043b78bcf15f2) (w 0xc641d485d50fc6 0x18041fd83f7147a 0xdd424487ef0c12 0x283452846d187c2)) (q (w 0x18041f086d104fa 0x28c21f0c3750fde 0x22a2368cae50316 0xfa4376484d86ea) (w 0x2134755810f11bb 0xe6413e83fb0632 0xdd424489cf0fde 0xdc21ccc3e1102e))) (q (q (w 0x211c1f486ed01da 0x2b041fd83f71436 0x205c1cc891f1bea 0x12244e787ef07c2) (w 0xdc61ba80510eaa 0xfb442380dd1095 0xe6644b89ce81bb 0x8c45ec80710cc1)) (q (w 0x247c24480510eaa 0xdcc5b985b887c3 0x340e9821f0bd6 0x27941f0884b0732) (w 0x25a431080dd1392 0x12243d587fd0a22 0x247c20880510eaa 0x3762ee8df506e2))))) (q (q (q (q (w 0xe660038847184d 0xfa655b83bd137d 0x37d41b88411188a 0x122448f80dd0732) (w 0x20aa423c0510eaa 0x228467d86a5043e 0x1d5439c89cf0c02 0x2f0446e484d80a2)) (q (w 0xdd44e787ef109a 0x3741cc88470616 0x247c02887550912 0x311424e866081bb) (w 0x1d5424489cf0586 0x33a4612484780a2 0x47c10d821d039a 0x21340858bc1132e))) (q (q (w 0x12244e782c318d2 0x13d420880510eaa 0x211c3d587fd1682 0x37d420c80dd102e) (w 0x211c1f4891f06e2 0x104402887550912 0x247c1b88df50832 0x33ca1f4c0dd102e)) (q (w 0x74c29584b90b6a 0xe644f2851112d2 0x13d41f480070462 0x10445a080dd102e) (w 0x1eac3fe891f1bea 0xdc402887550912 0x684666879481bb 0x12ac5a08a3d110e)))) (q (q (q (w 0xdc44e787ab0ffa 0x20f43f143e981ba 0xfa440a89cf0fde 0x28f21f4c5a10ede) (w 0xf9c40a45b58baa 0x1854145843f0b46 0x168e06e89cf0fde 0x1854300883b1029)) (q (w 0x1a940d4810d0d96 0x205c2d186ed021e 0x1ce41f480dd0b6a 0x24cc3e04795939e) (w 0x1e545a08aab0fc6 0x168c376810f0d4a 0x1ff41f485b5102e 0xdc43f786010f56))) (q (q (w 0x143c5d243e981ba 0x2fb23cac0dd0b47 0x25bc0da883b89da 0x1d5450284a1029e) (w 0x9f4255850f00a2 0x32640da896e8943 0x9f425584a10e0a 0x17ac49f8d048943)) (q (w 0x28345188a510da2 0x342c3ca8abb0942 0x3741f4827d0956 0x1d54300837506e2) (w 0x273c16187ef00a2 0x3ac43e940dd8912 0x4344858e2686e3 0x203c4b089cf0c02)))))) (q (q (q (q (q (w 0x19821bac73901ba 0x5441ba89230a82 0x1d5465c82430436 0xffc1b8848900a2) (w 0x203c24487ef0532 0x9521b8c0dd0d4a 0x184430a860100fa 0x1224246407d8c12)) (q (w 0xe5403e881506e2 0x37440787ef0d4a 0x5821b8c9cf0e72 0x10e440b86ed01e2) (w 0x54433087e3086e 0x1fbc3fe821b1aaa 0x5bc02887550912 0x86c09a81430332))) (q (q (w 0xb3c61c821f1ab2 0x184430a86010ffa 0x1ce44b08489139e 0x9e406e880f0fde) (w 0x2e4a078c0510eaa 0x25bc180814f1166 0x17ec2bc857709de 0x10c42e98b1f0bf2)) (q (w 0x1443aa87ab0ffa 0x1fbc45483870f82 0x242c13c80dd101e 0x3c43b78281102e) (w 0x180461c8815139e 0x273c30088ad0fde 0x3c639c80dd101e 0x105c365822f11ed)))) (q (q (q (w 0x1f0418c8eb115be 0x95413e8381070e 0x1eac3fe80f10b3e 0x12244e787ef0c02) (w 0x1ce406e880f12c2 0x5dc21e8a6281e3 0x44c37686cb081a 0x1ea43fd83df021e)) (q (w 0x1fbc078837108fa 0x5de02880dd101e 0xdd63e981131971 0x5de078837102ee) (w 0x5dc3e08eb106e9 0x12241b880f107fe 0xfdc1f08a1a81e3 0x1d541ff897907f6))) (q (q (w 0x3c448f848900a2 0x374513880e82ef 0x296410d417782ee 0xdc61fd85bf065e) (w 0xdc21bac4190486 0x203c39c89cf1b4a 0x374078891f1bea 0x14602887550912)) (q (w 0xe1c02883ff04a9 0x37440781770f82 0x3632028c7ef0c02 0x3c640780dd8a06) (w 0x36320bbc0511b19 0x14406e43718a12 0xffc3138a8a87c3 0x103664f815887d3))))) (q (q (q (q (w 0x10f607a85db17c1 0x234a136c16f04d9 0x13bc5c744898992 0x128615c8552891b) (w 0x1ce40898cf10d95 0xd3c0a34541902a 0x25bc6e0846c828f 0xe7414d829f19b2)) (q (w 0x20c5b7839f16a2 0x1a94407850d09d2 0x1ff40d081a90356 0x396c2ce85c30f56) (w 0x100457587d2873f 0x12322a9c7ab07fe 0x1282246c5d3068a 0x169440a44a18a06))) (q (q (w 0x3b40f845a58c5a 0x18c1b541f181c2 0x101429c878a86d7 0x1adc30a860f07fe) (w 0x10f410781c9016e 0x32c3bd877d075a 0x1bec63989f10f12 0x1df449a80c1018e)) (q (w 0x31cc37d89f10f12 0x32c06080c70ef6 0x11c43914539814e 0x42c146878500e2) (w 0xa3600285391d3e 0x100c35b80d519f5 0x237c0358691092e 0x11c63bb81db0252)))) (q (q (q (w 0x11c437fc6ff13c9 0x14e41468e9f0216 0x11c62018c38851b 0x181c10b80d50d6e) (w 0x77473a47058872 0x1b6407085390e0a 0x265a382c77d01da 0x12c1b987239a8a)) (q (w 0x3cc3bb87050ef6 0x36d2382cc7301ea 0x9a43c481dd189e 0x186430a877b1466) (w 0x1ada134c7850efa 0xa643c347958226 0x76c0458276907b 0x21361d682f2908f))) (q (q (w 0xda2443c40505d9 0x10ec23048978716 0x22a601d878a88c3 0x1dfa459c5db128d) (w 0x14e447448dd886e 0x295229cc2bb0eb6 0x2ecc0a78ced030a 0x85a470c9eb092a)) (q (w 0xa343ad48f78482 0x7c4474877f0576 0x1dfc3be82bb0eb6 0x384446e878c83e3) (w 0x3840798c7904d2 0x17643be83df0216 0xaec3ad89eb0286 0x31e447042698a72))))))) (q (q (q (q (q (q (w 0x27ac0ee85d90dfe 0x9a415d875b11d2 0x85c47b823714aa 0x1d6c29c88e903ba) (w 0xd840f887890576 0x85c382888e84d3 0x1d6c2ec81dd13d6 0x1dfc29c88e90576)) (q (w 0x1c1641e8690851b 0x7c43c482690519 0x1de42ec8a7c84d3 0x1d6c0f8878904d2) (w 0x14541be41f18576 0x3cc391821a84d3 0x23743be428d8192 0x1df421b89f88e47))) (q (q (w 0x42c35d88a106c2 0x8e40ee821b132e 0x12c303878d11d2 0xaec3ad81f10ef6) (w 0x22a241ec5390efe 0x5840a781631136 0x22841b0897d093a 0x265c08586bb19f6)) (q (w 0x1e0c11c81dd0436 0x1dec02586070eee 0x1dfc15d875b03e2 0x1276474883d0a72) (w 0x1dec24e886111d1 0x172c6c641f183e2 0x14e609b85ea893b 0x266a35dc3510695)))) (q (q (q (w 0x174c12e483d833a 0x1fb4319877e911f 0x2b941e046358c6a 0xf061cd89690602) (w 0x23763a08aa90d6d 0x22aa184c3091711 0x11b429048ab999a 0x15562e8855491c3)) (q (w 0x37c231ac8ab0c69 0x143c6fe48ab839e 0x2a43a048f78956 0x2c944d6490b8d6e) (w 0x24ce13f893a9247 0xd2a4b0c0651335 0x1434424434b801a 0x5400b496d8ba6))) (q (q (w 0x24408549ad8022 0x34003807513ca 0x20ac39449c98182 0x35b4111c2230d2e) (w 0x37f453486350ef2 0x15e45ce84ab0a1e 0x1a5e6fc821f158a 0x2427a806d0e15)) (q (w 0x2b946998013001e 0x15e434b89690da2 0x143c6fe8b9d08f6 0x1a5e5628a690956) (w 0x36320b0c0f502c1 0x1754600470b8b86 0x27e628888d2939f 0x223a502ca451509))))) (q (q (q (q (w 0x25fc372488f89d2 0x25fe31a877f0ece 0x2d424a6c47b1299 0x266a506c4e91092) (w 0x174c5904a1b91d2 0x1c0638ab6944f 0x136c1a78cd894a3 0xa7c6d4876094db)) (q (w 0x87c2e9862b04f2 0x336c7368d6d0b76 0x1e44286822294eb 0x39b46b68a750aee) (w 0x6142fd422399b6 0xc0427b8521133a 0x88c10f85bf096e 0x11b42bb87bb0f22))) (q (q (w 0x18d43bc8a750ada 0x289c66d8e6d1ada 0x3632111c5d30d2e 0x1d1c6888779056e) (w 0x18d434b8a270446 0x29d44a7872894eb 0x238a53ac697144e 0xa7c75b4a8b92b6)) (q (w 0x1924135825d1a66 0x13a4545846d173a 0x1a5c51382230ba6 0xae46c6469794ea) (w 0x29d6728880c944f 0xcae55f832b0931 0x5d61a1864d02e9 0xd0e1ce85110a5d)))) (q (q (q (w 0x1ed224cc5d91765 0x30e2326c7d114c6 0x7d434047b58c6a 0x4dc09d81c08d03) (w 0x2a5e1ca845e9517 0x16de2db89010b7d 0xeea480c631152d 0x22dc35f4a9b8126)) (q (w 0x1f1c31884f28d7f 0x1b840898699072a 0x1cac3a486bf021a 0x117c21c8dba8d33) (w 0x1f1c05683950c62 0x2b63e486990ef6 0x1f2234cc50313dd 0x28ec6a646bf9c46))) (q (q (w 0x34ba370c5d50536 0xa3a4c5d504ba 0xe05687d1106a 0x17ec69788251739) (w 0xd9409b84e90bb6 0x37e2056c46d095e 0x2892257cd050bd6 0x13a412e45eb8452)) (q (w 0x2af464247c78baa 0x2a6a4f7c9a70ab2 0x141c6c64a258796 0x214e28388529537) (w 0x10411281210c95 0x1060a582cf10a6 0x1872073c0e70f11 0xe2421641218c4e)))))) (q (q (q (q (q (w 0xa042e485e28c3b 0xe3c1c988ce8bc7 0x214e11e81588c97 0x2ad606280cd0cd1) (w 0x2af63b882290eb5 0x2afe098812f0381 0x232647680cb1191 0x23b621e817d1315)) (q (w 0x246e09a84f71235 0x199a4c5c5951b95 0x2b7434b4667880a 0x2b4e2c88050959b) (w 0x30e21e0c4eb0781 0xe042a94aeb8802 0x2022a9c45f1872 0xce18080330666))) (q (q (w 0x25ba045c08b0ac9 0xd922b2c1b30372 0x2e9257bc08302ce 0x3b415082730992) (w 0x86a57cce5b0b86 0x303467f8241029a 0x26a40cd4aff824e 0x25f4085839b00c6)) (q (w 0x2db457f80070116 0x183c4cd816f0c16 0x7cc59d85fb0b02 0x444073827302f6) (w 0x9c457c810f08f6 0x170c72d82a101da 0x5462687988737 0xe6c2fb45818016)))) (q (q (q (w 0xa842e18af90b02 0x172c4c9439b9cb6 0x13bc5f7458192de 0x2bfe5d28e5a95f3) (w 0x28b41374b1b8a2a 0x396c2ce829b0b86 0x1bb421c8a96963b 0x15042ff86a50736)) (q (w 0x2e0c4078b1d02fa 0x1f8c2ce8e5b1306 0x29f44714b1d8fde 0xe6c376843914c6) (w 0x1fbc3f1859d0b86 0x1bb21cdce5b02fa 0x17ec1c082a109e6 0xe6c40784e915ee))) (q (q (w 0x17fc2e1817b1676 0x1f8c3fe859d1cb6 0x13ca1cdcb1d0fde 0xa8457b86ed0702) (w 0x13a45bf85fb12de 0x167472d85ff0b86 0x238a592c7ef0fc6 0x2cce1c38b2798a2)) (q (w 0x2c944078e5b0fde 0xa847474b1d963a 0x10e458e845e964b 0x170c1cd8b250dda) (w 0x1f8c2ce8e5b0bfe 0x444376439b8fde 0x1f8c2ff845f0872 0x2c761cd80e70fde))))) (q (q (q (q (w 0x2cfe1ca81170d49 0x349440787ef163a 0x396c2ce839b01ce 0x2c7659f880e8737) (w 0x1fbc2ce83810106 0x39c1cf8738967f 0x17fc22f81a1167e 0xe7e1cd84310fde)) (q (w 0x10c43f785ff08bd 0x26141bd4b3f8736 0x298c4718b3f0702 0x13a426884c9101e) (w 0x10c43f7859d0c16 0x183c4cd839f0736 0x2b4701498582de 0x2c6c47186bb13c2))) (q (q (w 0x10c43f787ab0ffa 0x16744c28e5b02fa 0x298c47149858736 0x26142868515101e) (w 0x26161cd84310fde 0x266630785ff1331 0xe040418b33101d 0x117c72d859d0fde)) (q (w 0xe6c21887ef0bfe 0x13a458e8b3e9637 0x1fbc2e18b890dc2 0x396c073859d052e) (w 0x2c742478738963b 0x2c7607387ef0bfe 0x203c0db8a970d49 0x10c43fe85651676)))) (q (q (q (w 0x2c740bd8b1b0736 0x39c3f785ff1cb6 0x25164a28e608acb 0x31a42b08815023a) (w 0x1d542ce86091afa 0x183c72d899b091e 0x159407387ef0bfe 0x238c037837a823b)) (q (w 0x132459f8381070e 0x14640e1811d09a2 0x2c740bd8b1b0fde 0x4762b281371cb6) (w 0x20542b081151289 0x203c27482d11afa 0x266c2478755023a 0x182430785ff01ce))) (q (q (w 0x4763f7859d1cb6 0x8a40938aef0ea9 0x9c440a8b0b01e6 0x7e40f98579039a) (w 0x17dc0df8b3b07ae 0x183c2ff85c3130a 0x2c6c1cd87ab0ffa 0x13a4286811d0586)) (q (w 0x266472d817d0b3a 0x30521cfc11d073e 0x6ec57b88150aa6 0x1b842238d3314d2) (w 0x11b41a88add164a 0x170c1cf8521171e 0x1eac3fe8e5b0bfe 0x2c6c1cd84310fde))))))))) (q (q (q (q (q (q (q (q (w 0x2b320ddc59d09d2 0x348c4ce86a518f6 0x170c0dd829f036a 0x1ff42ce8e5b0bfe) (w 0xe6c21887ef0f56 0x6ee08e82c31636 0xf5c1a88b25088d 0x5ec27885f7171e)) (q (w 0x167472d85c3053e 0x3d41b9439f8736 0x170c4c282731712 0x364c54587ab1cb6) (w 0x6ec1cf81c102ba 0x134658d811d0586 0x17c463883ff0b81 0x167472d84d10542))) (q (q (w 0x364c1cd84310fde 0x6ec1cf81c102ce 0x150458d811d0586 0x2c6c0dd880f038a) (w 0x160208ec11d0586 0x167472d829b053e 0x170c42983088377 0x167472d82970bfe)) (q (w 0x182c0838bca8383 0x396c031860f1336 0x374c3f043098b3a 0x1a6c21181ad0b02) (w 0x4742e58117020e 0x68416c860f1336 0x7b472d859d052e 0xa5c18481a105b2)))) (q (q (q (w 0x9c20d6c59d1cb6 0x16742e18297020e 0x16020d6c1ad1cb6 0x396c2e181bb0816) (w 0x6ac2ff82ce8613 0x266c0d680e70737 0x5ac4d287e10c1e 0x1674048830902ca)) (q (w 0x7b40f2811d0b96 0x1aec2fd4309843e 0x13c40988b8f00e6 0x6ec2c0816102f6) (w 0x1e643ee859d0b86 0x76c0f6811d0b96 0x37da1cfce5b0612 0x266c30585ff0356))) (q (q (w 0x6b407380630c1e 0x102c4d287e08817 0x16741cf816502d6 0xc24107811d0b96) (w 0xe7e66a87e08613 0x49a205c8ad0fc1 0x76c3cc817d19f6 0x1a6c13c88b889a3)) (q (w 0x1c1c472806704e6 0x172c72d85ff0b86 0x39c307899b023a 0x76c2688cfb035a) (w 0xc2408e85cb1cb6 0x226408382728613 0x44c6298074820f 0x300413c8a091cc2))))) (q (q (q (q (w 0x16742e18007001a 0xc243a581ad01ce 0x41c72d811d0b96 0x41e1848e5b0b86) (w 0x31fc0358d9119a1 0x182c2e18c0d024e 0x183c4cd87990b3a 0xc240d680e700c6)) (q (w 0x5f40b7811d0b96 0xc2672d810704be 0x183c4cd860b18d5 0x41c0b780e700c6) (w 0x253453644d1835a 0x2b457b8c7f1a5e 0x13443f0850d09d2 0x170c18481d70026))) (q (q (w 0x172c3cc87dd0b3a 0x41c12f817b023a 0x13c0a341079cb6 0x33440d08dc0828f) (w 0x2e3c26d816f08da 0x170c0dd8af7028e 0x18c307899b0c16 0x13a428681ad01ce)) (q (w 0xa8456541478b3a 0x9bc4ab89508377 0x182c30785c304e2 0x51c20541d780c6) (w 0x39c08381d704f2 0x172c72d85ff035a 0x41e307899b023a 0x2f8a0a3c6130215)))) (q (q (q (w 0x1f820d6c60f0bfe 0x4742e581ad199a 0x39c13c860f1336 0x6b62ce8e5b052e) (w 0x37da0ebc17d1809 0x182c30785ff00ca 0x13c40c8425f8352 0x333450981c50e1a)) (q (w 0x97c471848d00ba 0x51c07687dd0b3a 0x266c309811501ce 0x1c1c089869b0c1e) (w 0x172c0838c4903ae 0x6b413781d1023a 0x28b202ece5b0b86 0x31fc3f083951a1a))) (q (q (w 0x9bc02e81e5181a 0x1a6c3ec859d0bfe 0x31242e181ad0226 0x4742e58e5b020e) (w 0x2e6c02087de80bb 0xb3c1668221050e 0x1f6c305860f0bfe 0x94c2ce869b0352)) (q (w 0x45407380ed0dc6 0x51c089860f1336 0x396c2e181ad03ae 0x10608e85cb020e) (w 0x64611f82351325 0x1d2c0c882ab0425 0x5bc0bd82670082 0x45407381a900ba)))))) (q (q (q (q (q (w 0x51c30981130d36 0x266c08e85cb0c16 0x6b40eb81070c1e 0x351a020c5c31cb6) (w 0x170c0d681d719fe 0x1f7472d817b0f32 0x239202ec11d0b96 0x51e1388213029a)) (q (w 0x291c0c8c14d06e5 0x33fc02e814704ce 0x75c08e85cb0f32 0x1762e18e5b035a) (w 0x273c38387990321 0x4742e5859d00ba 0x170c72d81ad03ae 0x13741a88b7e828f))) (q (q (w 0x2e3c1b9815108da 0x1c1c0a3899309e2 0x17413789cf03a2 0x4742e587990b3a) (w 0x170c72d81ad03ae 0x51e6838c4a80bb 0x1f840a388b701cd 0x303409b813b18fe)) (q (w 0x170c1378c011712 0x396c307899b0b3a 0x1d2c0208e61035a 0x51e08e85cb00ba) (w 0xe6a0c8c51315fd 0xc4c4d841c58c1e 0x31fc4f083d70d76 0x75c28684e90bf6)))) (q (q (q (w 0x39c62f8c4a83cb 0x52c0f287e1116e 0x182c0c8846d0fbe 0x183c4cd87dd0b3a) (w 0x1743a580411cc2 0x172c383814702de 0x396c0d681d7023a 0x22c085405d8b86)) (q (w 0x41c2e1805d01e6 0x1f8202ec1ad1cb6 0x5ac0b289a5038a 0x30044a3817b0026) (w 0x87c3ee85c301e6 0xd8467581928027 0x1a5c5728bed1326 0x1d242d9846d015a))) (q (q (w 0x13a463f81e504ba 0x75c3cc87dd0a1a 0x39c0098707073e 0x266c08e85cb0b3a) (w 0x396c0d681d70c1e 0x4e02e821f0b86 0x396a045c5470fc9 0x92404540ad964e)) (q (w 0x18242b081f90b02 0x1f6402e821f0082 0x10608e85cb0026 0x31fc2fc83c70fc1) (w 0x172c2e187d90082 0x2b42ce81ad023a 0x172020ce5b02f6 0x4e02080130382))))) (q (q (q (q (w 0x3632020c40104a9 0x23ec49a405d95a6 0x7242c98707075a 0x76c330820f014e) (w 0x774009808903ba 0x2b64148d8c8117 0x1b2a073c4030d09 0x142083c6cf0b8a)) (q (w 0xc1c426411d8b26 0x6461aa8cc6828f 0x6b63c48e310ef5 0x266a045c0c70115) (w 0x14aa0e0c6351536 0x15320e2c511129a 0x176c1a341e58a1e 0x97e15c81f08427))) (q (q (w 0xa1e5978ddd177e 0x11b438681790425 0x7746af84af0972 0x22c107892103a2) (w 0xc2612f8d8c8557 0x71468f8c6111c1 0x5f42ea82730bde 0x58425c8cdb0b72)) (q (w 0x77449080f50556 0x22c0088211041e 0x71631a830882c3 0xaae31b88c5091d) (w 0x1eda189c9670fd9 0x1cda1a3c61b126a 0x1cd2184c6350612 0x266c30a8e9f0e32)))) (q (q (q (w 0x1cb453e8729075a 0xd562ed87390e56 0x18d42ed886503ad 0x23ec0d6435586aa) (w 0x1dec477877d075a 0x6b600983550f12 0x2e6c5c7892d125d 0x20a46df8a6f0692)) (q (w 0x1cdc08e830909fa 0x5f400981ad0fa2 0x1a720d6c5db03ae 0x1ee43f687c91b2e) (w 0x346415587eb18a2 0x18dc74b811715b6 0x167c0be81ad0846 0x29c0e881dd0392))) (q (q (w 0x3d40658161041e 0x37b4166408b8116 0x34243f641618f0e 0xfc448341ad8676) (w 0x24841218cc48557 0xcee1438c388613 0xa221aac44d0fc1 0x36c43b2428983aa)) (q (w 0x34021cdc76d0ee6 0xe7e2cf823d18b2 0xfc60ae83ab1385 0x102e2b582d11625) (w 0x108e0af89471675 0x7542b881f71731 0x23dc3d341f7846e 0xaec6288720891b))))))) (q (q (q (q (q (q (w 0xafc39482bf095f 0x15062ea8a7c89a3 0x151e0458b651269 0x97a257c4af0e51) (w 0x31543dc454d822a 0x31443dc45538576 0x181c24785528acb 0x31443a3455384be)) (q (w 0x154c26882bb0e7e 0xb9c1bf44af895e 0xd3c1be44d185ca 0x1244493455386fe) (w 0x56411e8af30b72 0x3afc188841e8ad7 0x160606b83d3124e 0x12441be8553074d))) (q (q (w 0x15ac2c0840d0962 0x1e7c0ae8d390362 0xac0ac823d1242 0x26f440943a78422) (w 0x140c375880f0eda 0x1c2c08e87c88b3b 0xf342b78ad50b3a 0x12442b085530602)) (q (w 0x24842068af30962 0x1344310899b091e 0x8f416c82a5054e 0x16042b5440d82b2) (w 0x53c69c840d022e 0x56411e89210056 0x17a4158440d874e 0x103455c8bfd026a)))) (q (q (q (w 0x56411e83a705b2 0x15aa158c6210422 0x55c08b81591d96 0x42401582b1026e) (w 0x29ec74842b18a2a 0x392c53d89c2874f 0x45c0ac823d14e6 0x56411e83a70562)) (q (w 0x21416c42b18562 0x2e6c6ce87f2810b 0x3b3a1d3c48f0dca 0x2ff40f98c5314f6) (w 0x72410d8111074e 0x56411e82b1042e 0xac64cd848f0ece 0x266c158848f0f71))) (q (q (w 0x6c453942b1895e 0x314c3dc43a7854e 0x1efa206c2b10c62 0xac2206c40d18a6) (w 0x107a158c40d118a 0xaac1be440d822a 0x29cc2948a510212 0x1444115c22b03aa)) (q (w 0x16e425b8af31a0a 0x2c8410d808d123a 0xaae158823d1406 0x1d9c3ec855b0dc9) (w 0x2edc22e455b8c4e 0xcf42ad87730fce 0x42406380cb0c72 0x6cc16c82a51256))))) (q (q (q (q (w 0x247468282ab1d2e 0x8f4501821b011a 0xac459085110b3e 0x32c3e442a591fa) (w 0x23453d81e68557 0x2bcc2dc84b70456 0x86c046891d1a0a 0xa940ac823d1406)) (q (w 0x8ae1588b210a22 0x342c68285291095 0x8440e981d503e6 0x32820e9c23d0a22) (w 0x24844b4851114de 0x34142bd80c1047a 0x85c3cf802b091a 0x74e11e851903a6))) (q (q (w 0x7bc0fe8d051571 0x74e11e81d314e6 0x2ae401588bb1a71 0x29ec39841ef842e) (w 0x29cc0f78e971176 0x7be11e89210b3e 0x24840f781b30281 0x5620e9c1d3047a)) (q (w 0x8ac0e981ef91fa 0x3b4456341d38562 0x29ec31741fd82ae 0x314c15881d303de) (w 0x2e6c53c80ee83a7 0x123a077c2d10a1a 0x266c0e987b90816 0x1e7a0e9c2b1095e)))) (q (q (q (w 0xaf40e882331d3e 0x123c28a87b88457 0x266c0e985d50c42 0x147413442a5895e) (w 0x3b440ab818b19f6 0x22c10d81e902ba 0x1ee40f4ca650f3e 0x8f42ea8b430f3a)) (q (w 0x9a60e9829714e6 0x18c43df87a703d1 0x23fc11e8a7304d2 0x175414b8b43054a) (w 0x123c2b241e983a6 0x7a446284af1336 0x124452c41e983a6 0xa96045821a84d3))) (q (q (w 0x74a158c23d1406 0x27aa0e9c1e9106a 0x3a720f4c02f005a 0x34cc46b445d804e) (w 0x176424a81850846 0x12460fa815f03ba 0x49c09582e91429 0x23c2698a148a3b)) (q (w 0x1262294c5d9108e 0x77410b821d0922 0x3442498e1e8923 0x1c294821d0922) (w 0xb22249c1dd0bb2 0x1efc3bc8d2b0356 0x12bc4cd8c5109a6 0x28fc41a81d30c6a)))))) (q (q (q (q (q (w 0xb260ee8217043e 0x1bcc2d983fb1b69 0x240f48493053e 0x17642ab81f908f6) (w 0x77410e821702be 0x57c51f80091b0a 0x155c0fc847b043a 0x38a40ee82170bb2)) (q (w 0x8742488a3f0926 0x7741648a1505d2 0x126667887c28593 0x14a624a88bf0a39) (w 0x32c29480f51bfd 0x124c0ee85d9018e 0x1f52164ca3f0592 0xa9410a44938276))) (q (q (w 0xa960a68241042b 0x25fa0c3c479030d 0x18d2294c60f1416 0x17544d345578b4a) (w 0x15562b685548ab7 0x2c922b2c2d10d2d 0x174c63f456b8baa 0x6ee2ea81ba8b03)) (q (w 0x84a0ebc5db03ad 0x102c31a421382f6 0x8d611a8a188817 0x395204cc5d10131) (w 0x1444605459d800e 0x17c628a8a6e8b4b 0x322a2fcc6331159 0x140444b46138bb6)))) (q (q (q (w 0x18be4418c108c37 0x150a24bc497095d 0x18b401d45438a2e 0x8c600382308077) (w 0x1c42225c2f50895 0x2acc25746338a1a 0x1a5e15c88848cc3 0x2aba370c9b7138d)) (q (w 0x23dc71546f39106 0x1c4631882548e17 0x236a38cc50712d5 0xbd465d47218bb2) (w 0x1d262e98bae8e53 0xcaa24ec5930939 0x18d4454432b9bfa 0x1f56174898c8f3f))) (q (q (w 0x1d7a34ac5990d29 0xb4456647db8b2e 0x8e4418022908f 0xca425c2b91ba9) (w 0x3447640338272 0x58631a8160909b 0x17b2429c2b910b1 0x864521438b8716)) (q (w 0x17b669087308433 0xb32398c2b91bed 0x2dea166c2c30c6a 0x90410d849f1a3e) (w 0x12cc0a7849b0a2e 0xee2cf803a893f 0x1a5a225c2f90895 0xafc38c46978a06))))) (q (q (q (q (w 0x1ca617e87288e33 0x31ba3a4c50d0e91 0x18a42f14859811a 0x121611b84848bc7) (w 0x2ce2314c0f3132d 0x174c2be486591ee 0x31606283988afb 0x21321ccc5d31419)) (q (w 0x1941c5484d8bb6 0x86618c82188717 0x17b21bac0bf06e9 0x12ac2b445ed847a) (w 0x23cc26986209107 0x226614b89ee910b 0xa6e14f829b1a65 0xc640028ebf0c5d))) (q (q (w 0x22a659e8c3f18ca 0x1b92456c9911aed 0xe443a448bf81c6 0x74c1b08a2908da) (w 0x56447f8a3d03de 0x235e2e981ee8723 0x3bc0f743918722 0x15f407d866291b7)) (q (w 0x343c69a8d651306 0x236c14b8991180e 0x200446b81ef147a 0x23fc0ac457d8f5e) (w 0x3ba2bec57d11b7 0x238646d81ef04a6 0x12ec394846d0e91 0x4dc11988e10ece)))) (q (q (q (w 0x7bc1c881d306c2 0x56431688d7147a 0x22b2119c8db0afa 0x18b40f78297180e) (w 0x8cc2be88db02b2 0x3be46d81ef01de 0x35fa0acc2a30ae9 0x8520f7c2971686)) (q (w 0x18c43f942338286 0x8f41f843918c4a 0x70a1f8c13701de 0x8f410a8c4b02ba) (w 0x342422b457581de 0x45c31881d306c2 0x12cc29286048afb 0x35dc3f585750c0b))) (q (q (w 0x1812394c0ef047a 0x1ca2302c0ef047a 0xe7c07747298c62 0x1fac6258604873f) (w 0x8f41cf8729036e 0x12120dbc63101de 0x6dc394c1371736 0x18141f841b781de)) (q (w 0x15f40db839087e3 0x8f46048214836f 0x14c4303860301de 0x266c76281a104d6) (w 0x180c1d382a705b2 0x6dc09a813b0c0e 0x18c43f980ef047a 0xcbc13441b78c4a)))))))) (q (q (q (q (q (q (w 0x27dc135862884d3 0xa5c2ba88d30316 0x45c46287c91896 0x18c4077823d042a) (w 0x328c55d8ed48723 0xd8409d818b04d6 0x8f4065821703a6 0xb540ae81c301de)) (q (w 0x32c10d81170f3a 0x31121d3c0ef047a 0x18140a68ebd1392 0x29cc15e82a71d2e) (w 0x32c10b821b074e 0x167c0e98361022e 0x23143e480ef047a 0x6de0db83910c62))) (q (q (w 0x62c4cd826b0a61 0x180c077823d0276 0x1cba1c8c1a10c0e 0x74c08b869d00ca) (w 0x1a8a0dbc1b70c62 0x25840e943a780ca 0x15d608b86a28a63 0x2a7a298c6070a62)) (q (w 0x34dc2628acf003a 0x86c4e1856d0dfa 0x3bc11e81d306c2 0x32c3af87d08afb) (w 0xffc30081d3014e 0xbd40bf84dc8c4b 0x328c622841f001a 0x17a42398b7b0c4a)))) (q (q (q (w 0x5340b185770bde 0xd842be8bfd1d7a 0x1814403823d03a6 0x3bc1cf83f114e6) (w 0xb620b1c1b7022a 0x8f40b182a70722 0x1ca40db853101de 0x25544cd416381de)) (q (w 0x58c10a8c4b0286 0x180c077823d0a62 0x58e46281b70c0e 0x270c32480d70af9) (w 0x3bc158823d0436 0xfc42428cf281af 0x6de077823d0742 0xe4634e881b12a5))) (q (q (w 0x1fac16982bb00b9 0x35c2478ebd0ece 0x1814411816308a2 0xaf453982a7073e) (w 0xd84077823d1896 0x2e6c0db405d83a6 0x75c35d40d780ba 0x34ac0c5894b171e)) (q (w 0x5741158e3b073e 0x35c10a82970baa 0x31640e9836100ba 0x176077823d0b3e) (w 0x1d9c3e4859712c9 0x12ec2a5821107fa 0x4d456c8ab91da2 0x1fb40e985090276))))) (q (q (q (q (w 0x2b6c24787eb0fe6 0x8f45fe816300ba 0x195412c40d781de 0x3bc11e859f1572) (w 0x2c5c38441b780ba 0x6dc09b814d15b2 0x123c077823d01ae 0xdcc0b1805d15b6)) (q (w 0x123c3ce80ef047a 0x35e02e816315b6 0x1e74077823d06e5 0x1740b18adb091e) (w 0x1f2408e8964836f 0x356c3b3826907fa 0x142410881df03b6 0x123c3f987ed03a6))) (q (q (w 0x284402e816315b6 0x1c2458a80ef047a 0x123c06b81b702a2 0x58c077823d15b6) (w 0x32b45fe40d780ba 0x32c10b821b184e 0x3bc11e81d306c2 0x74a08ec0d7000a)) (q (w 0x388c3f541b78d7e 0x15140e981b70b2e 0x6dc0888550836f 0x1f6208ec11d1d0e) (w 0x32dc3f98767152a 0x58c08e81111256 0x74c1b0882300ba 0x3a041f28678823b)))) (q (q (q (w 0x27c456c41b784aa 0x8545fe80f51d96 0x174077823d023a 0x270a06bc11701ae) (w 0x35c11e8e4b154e 0x47608b80ef0562 0x4745398aa71d21 0x3bc15880d7047a)) (q (w 0x14240a18390823b 0x1d9c15d87ed03a6 0x17408e8adb091e 0x35a02ec11702c6) (w 0x20d402ec05d1d3e 0x19408b86a881af 0x28a444185ec823b 0x29cc02e823d0a1a))) (q (q (w 0xb443d9816381de 0x123a115c0ef00ba 0x1e740b142598c4e 0x85a115c22b04b2) (w 0xfac0e483ad0556 0x444372892b153a 0x8f451487ef0fb2 0x3bc02e82d10fe6)) (q (w 0x254a155c0d70ece 0x35c3b3869d0576 0x6840a181d30a12 0xac6115805d037a) (w 0x964303811d0339 0x8ac0d082b1091e 0x17407782d10286 0x1f5a115c1d30a12)))))) (q (q (q (q (q (w 0x203408e84570196 0x24740de8d050ce6 0x74c1b0885502c6 0x280c11e821b011a) (w 0x35c12c87b30456 0xaac077805d05a2 0x30e202ec0d708a2 0x1562046c25508b6)) (q (w 0x10dc36040d78dba 0x95422f84031d02 0xea421540ef87be 0x58e27d8cd8823b) (w 0x29b42978e3d0a55 0x1aa20e9c35309d6 0x8ae34786911102 0x8f61dc81e10abd))) (q (q (w 0x96621b8a630ef1 0xaae3c3877d0f1a 0x2042158cabd0e7d 0xaf63a987870452) (w 0x1ada0e9c1d30e91 0x1dfc3c2878b175a 0x373c0c68ace86a7 0x8ae115869c86e7)) (q (w 0x1af21cfcccb0fe5 0x1f121f5c7bf0932 0x171c3f943f1886e 0xa2c3b9442b8fb2) (w 0x1eda22dc9090dae 0x18c38c43f187e2 0x136c0c384e488e7 0x18d4391845e830f)))) (q (q (q (w 0x13fc3c244858702 0x24c41dd448f8f0e 0x12ee65483408933 0x1d5226dce650f7d) (w 0xa27dc73f0b9a 0x1da20b9c17300ba 0xfa298c7dd0b9e 0x142c232814b0492)) (q (w 0x256c731899b1a66 0x183c02e82a3028a 0xfe00986090c16 0x1a0425f84f90289) (w 0xfc15742a3826e 0x15b42c1853116da 0x4c43485c30546 0x12fe1ff8c70807f))) (q (q (w 0xd3447a811913be 0x173c3ec803f112a 0x170c2b688690862 0x277a01fc5f30026) (w 0x170c44a88f515c2 0x13e6009856d0bfe 0x142c2a8c46513ad 0x256c731899b0a4a)) (q (w 0x2c6402e8249028a 0xfc3b384f9055e 0x182c30785f30546 0x2db443484310c12) (w 0x170c2b685830a62 0x2d14558403f8026 0xfc54c83d10796 0x160c434853116da))))) (q (w 0xfe00985c30ada 0x7475b848102e5 0x119426284cd119a 0x1824305823712b6) (w 0x12c428584a510d2 0x283c2348013007e 0x903 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14362787926),(4,1026919682631073927),(7,1026919682631073931),(9,1982587),(11,657604719695413264),(12,9335178534809304211644),(13,132506990543024),(14,133605495595214),(15,1085497268072161446),(17,8486497688185728516296),(25,4401807832231444413006250855481484),(26,1049431081818857606),(28,941362284558745737),(29,1035928528602734689),(31,9335174019113706537083),(32,576527279267176528),(33,74962256289190918019350625),(37,14429921343),(40,16241320050),(42,1071971074416402571),(46,1581239),(54,1121523315976560841),(62,36574396877392164984201263),(65,139104395854000),(66,58337459990925591380901914),(68,100615448510550),(69,1121499123834839191),(70,76169927396920721639481432),(76,1139544310817661106),(80,4462655056206179551408873255616652),(81,968376736504135827),(86,8855473053671812415550),(89,7932973744041330139274),(94,1121523315305357481),(98,1035946125621125267),(104,1126033512673271955),(106,12416393279),(107,75566866831512464336035991),(110,4722915986902954262575),(114,122407096840672632358789126),(115,5608458770086332391440),(119,9297843630668228780112),(120,599235519286216917704679866415),(123,136355683680375),(126,531473140380483654),(131,1135040157205880856),(140,105565599522880),(141,74960522092585459421347997),(142,950326597759229978),(144,68725987016733),(145,23757471843),(146,74960559017599351705911430),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,1026919682631073959),(162,1139547611231740086),(163,35667554893689309088047126),(169,100066833784966),(170,126456052383911),(171,126455112851590),(172,9335178534809304047797),(173,9224471048769685340372),(176,76171181937653916470067248),(177,623997346519066709223116734636),(180,1121528814205796521),(185,14362820694),(186,23576857725379736531984394),(187,8928800659505587011646),(191,102266125508746),(195,9224444017824461389992),(199,1121530463943147702),(200,111611974221965),(201,1126030762283770029),(203,34760712756848120325087279),(210,864776896872423488),(214,131955220938833),(219,76170222544830299038818384),(221,139100771729565),(224,864758206584119358),(226,864758206584176687),(227,35667370430758769427669039),(229,616566986126356214876519014573),(230,8892357580805304238225),(233,626473226634530959021187907764),(235,12617998475),(241,837769598330101906),(242,1121528813870399654),(243,1089973376486105234),(244,1094484123408851079),(245,119309226336310),(247,9334921798841533825192),(248,12885426239),(251,1121529913046130869),(254,8781686121363143983271),(255,133606233923782),(259,4243142982560129671193),(265,132506319282349),(266,1121499123901980838),(268,4929219814729685833611690047226006),(273,76473745654660272995360846),(277,9298023806542314602512),(280,1035930730914562195),(281,1121499123901980711),(282,100617461899411),(284,968376736571383955),(285,9150512881256066572303),(286,9224466535823470715027),(298,70375254458448),(299,576523981604839483),(300,62266763822889789303775296),(301,119304595710031),(302,1139548160517415093),(303,12885418031),(305,131953610063935),(308,131957033328807),(309,1139547611231781052),(310,846779546229489707),(318,136355683942519),(323,963875883574829119),(324,1094475326912929942),(326,7932942225992777425031),(327,596759038729620380975490383927),(330,76171182144857987270131866),(332,62128917250065),(333,1139535512979595432),(334,12214599743),(337,76473745663680666926555317),(338,1121499123834757255),(341,9298239990322766291008),(344,9150449853955188408377),(346,616566985867709923647262564411),(349,516155),(350,9150666030035837517881),(352,1135033563760001135),(354,132505043869835),(355,549489738181591066),(356,133603213631566),(358,35738289143856),(360,139104932995265),(361,133053390217312),(374,531473140380385302),(377,531472590289027094),(386,62128917250127),(388,136904567341239),(389,73148498557346151113310342),(390,807172572689278726433099333704),(393,1080981568514555993),(400,963883583378350214),(401,1035941177416278150),(402,75868876871442393124356238),(403,869297544769175725),(405,71939646596776410226499790),(408,109412682498185),(410,136903225057464),(413,64684615583724483929407551),(415,101167351947411),(416,531473140380483606),(417,1085497266461343889),(419,69520835217887529735479318),(421,113263389532307),(422,139104597057709),(425,74962256289195867029110840),(426,72539792432471194164977686),(429,549489187821797402),(430,396364601467912214),(433,1121529911972421813),(434,139104396050640),(435,360331405865566222),(436,495439944778039310),(437,644075225155715142),(439,4722911454161839267857),(440,4722915986900672561199),(441,1139547611231649965),(442,9187559539076192723097),(449,563016481593212990),(453,316949526463983671418852597777),(454,117659958960218),(456,356560887527309717660332580902),(460,76473450493250892971180220),(461,9298239979324428787770),(463,1134959887018057776),(464,76473745663680668939780273),(466,12886425663),(467,8855085735304879267855),(469,76473745663680668939722921),(471,1139544311555875029),(472,282280555275775397087943393298),(474,1126032413162070221),(477,117661972979858),(478,133055135768722),(479,133055269986450),(480,616566985757430342801478492354),(482,626472924476817976968210743453),(483,121503618965583),(494,1035927976296177703),(496,73144735002669769000730671),(497,4722915982503162921015),(498,68725986951197),(499,616566985867583820107105157180),(500,977349845126438992),(501,74962256181087480773615663),(504,1135020362305347662),(508,9150665977251427180591),(515,76473745663678468708729019),(517,132504976629838),(518,977398781112287425),(523,8412692696941886718105),(525,136351925100664),(529,619038935314323715380433182874),(530,74962330121229603585056975),(531,1071983720075436198),(532,4501419935184466886730),(533,16912441440),(534,66526963761232),(535,544997683828563985),(542,12550815883),(548,16913244316),(549,118210990121095),(550,4243188036150737166358),(551,74962255829776474208657425),(552,1523758),(553,517963990832963654),(554,4243215057748501389391),(555,463918595744325646),(556,9298276038908578627644),(557,1135009371148263485),(558,1094477526070321287),(559,70375254491216),(560,5071204093573932203134266942660634),(561,8486470663288824971407),(563,23757373539),(564,76473745663674068514472104),(566,16242229475),(567,63475689917244338323857497),(568,576514084792098841),(569,644071375254183978),(576,23112771415228089679392819814823269440009354444923),(578,941357883626102848),(580,139104127246507),(581,576529479699906619),(582,136904701403248),(583,1080990367291924544),(584,1094477526070411414),(585,9335142475223409205418),(586,1094477526070542490),(587,53332220043281),(588,8855401041713345740944),(590,4722884457306039967806),(591,1121523315976364201),(592,549504033309073455),(596,1121528812863496361),(599,639039),(602,118207567044691),(605,74961296707182576905371670),(606,626472924476808980763803721880),(607,119303521927233),(608,74962293209714411527602344),(609,130855844044995),(611,16980508783),(616,130855776837774),(621,8855473096552094556231),(622,75566793013019769407094922),(623,1071986469122949290),(633,576514084724932637),(637,1089973376619864118),(645,126456320450662),(654,73449143448125039587704966),(656,139104396001450),(657,562985691509047338),(658,1139547611231748280),(659,5132068675008150652491811234914498),(660,475425195892136250152808022041),(664,15369453691),(668,1135041812513890473),(670,355820107844632593),(672,16980238523),(673,74962256293718162583183510),(674,1080990368768385136),(675,31074416525658052041831675397400633366),(678,10268172335),(679,74961001559291693955293276),(680,70428304345846849644978223),(681,1071970524526592142),(682,1139547611231699154),(683,133049564938337),(685,1139544860908855483),(690,1139547611097399374),(691,15053083660431359901748),(692,75264524673638461812965552),(693,139100771664029),(698,131954348261392),(703,1135012665723912256),(704,139104597450940),(705,137455330025667),(706,1135041812513849524),(707,74962367019201004297076870),(718,1035946124346056851),(720,133057081213042),(721,16175128763),(722,1085481323207401670),(723,4501523518525920698394),(725,4464643554371925901368),(730,139104396042427),(731,75264192533143952200892568),(752,9297996736012726501434),(753,563009333223759931),(754,626471715514154437426950881460),(757,544971293200973879),(760,13960339595),(764,62126769537071),(774,8523422700980246069387),(777,1139541562776576173),(779,4464503913093844484121),(781,508950193299922958),(782,544988887132004369),(785,1121515068766822581),(788,8929192508411927126171),(789,9335178535360469106861),(791,972895730300936330),(793,1126032411954069677),(794,1572993),(795,1139516821147566234),(796,71939572733228475556675718),(797,9335178530960006799548),(798,113809789468817),(799,15089887040847405711394),(800,1121529912375025817),(801,1135043453593067613),(802,3187043),(803,3187015),(804,1139547611231617208),(805,117269494288329120636485649),(806,8855401038957050036310),(807,1121523315305160857),(808,80273610948675),(809,562985691509022737),(811,1121529362552316105),(812,14942313105852063088706),(813,123314123386405014953541657),(814,1035908187906162790),(815,30226244894692669982834698),(816,53332488478737),(817,14832705692),(818,8855364996965891448886),(819,4464643538427195088921),(820,1080944184179867760),(821,702641815480746012),(822,132504037064768),(823,1026942225639629000),(826,544971292731129894),(827,109413756493959),(829,977381183086927926),(830,131954281152575),(831,68725987041368),(832,136904768463029),(833,4464621029226963206169),(835,702640713217318928),(836,101713214709819),(842,463901001544753174),(843,508942495175229478),(844,4169243409676329164814),(855,684627416971264024),(861,121509860958346),(872,1121528813870252205),(880,74962293218737005958660296),(889,8486475169637500305608),(890,1085498367919128681),(891,819735405792378934),(892,837749804301860922),(893,864771402066083904),(894,16980533486),(895,1035928531555762319),(896,927821796849270862),(897,544971292731105297),(898,8855301925680387391552),(899,80273610948698),(900,80273610948704),(901,75264524642111066270523545),(902,1026919683100868776),(904,62128917250128),(906,623997344747949569275357003930),(908,463901001343385614),(910,1135006073687965820),(912,8966085996559346057350),(920,453131393819546643773136429070),(932,1139543212044173516),(943,4353895520541424082966),(945,1117010367815032890),(970,105562847576088),(975,74961887183172657987985472),(986,105559626580056),(995,1139543209426755765),(997,133055336538247),(1002,75264524628593670587252920),(1005,463919145969901590),(1038,105562780868657),(1039,134706416476306),(1040,508960089509019718),(1041,131956832059503),(1042,1026942225639678146),(1043,127008090284167),(1044,16108011631),(1045,576496490189807633),(1046,35667370426252419142180911),(1047,76171514204273961841918163),(1048,1117019161626460249),(1049,1117024659184681049),(1050,1974459),(1051,133602675793983),(1052,837749804301860987),(1053,1121528813869990061),(1054,495430047092752398),(1055,8855473062466563088465),(1056,102814740168732),(1057,1089989321216409735),(1058,9335169527061703049402),(1059,76473745654666870870523982),(1060,137454927315139),(1061,74960116079538558556667951),(1062,1089973926375932043),(1063,8523422700980246069390),(1064,71939498959765728715653262),(1065,76171181775508933567774767),(1066,2048241),(1067,5071186776923222093738939330715686),(1068,118761685672083),(1069,1080949679992873053),(1070,8855301932278463569979),(1071,1126033512673779925),(1072,118209782366271),(1073,9298248954635833057360),(1074,616566986126441793166587379918),(1075,837755298839748666),(1077,8855473083357954695207),(1078,136354878636151),(1079,127007553347719),(1080,1040450275608019079),(1081,136351656632407),(1082,136353804632183),(1083,136354878374007),(1084,100065222320144),(1085,35666521677843004056191001),(1086,8965991420966902775942),(1087,118209782169742),(1088,563003284097818672),(1090,9335178538109382312107),(1091,4464643538427194843158),(1092,109962371203209),(1093,118211527385238),(1094,4464621029226359300121),(1095,139104395665589),(1096,3800421136337515962385),(1097,9187564043226314096808),(1098,1139548161054187691),(1099,4169459600052776476686),(1100,626473226745233933762785927346),(1101,1121523864993988761),(1102,9335178538109382574258),(1103,9335178533711000649930),(1104,968374534997680271),(1105,963850593868234838),(1106,1121529912039489715),(1107,16912957563),(1108,589329282578656985025892442294),(1109,36876480659243698424832029),(1111,1134987379708313724),(1112,1040449725382910154),(1113,102816753819802),(1114,657604169670852686),(1115,508942495712141337),(1116,4722659250934311673873),(1117,1121528813870096557),(1118,139105000005852),(1119,702614324535320603),(1120,1117010367546597430),(1121,1121530462063755417),(1122,16913399937),(1123,1116998272918749241),(1124,136349576257632),(1125,1121496924475826326),(1127,14315123807345938333762),(1128,139105000005820),(1129,16980492475),(1130,9224241334399545000109),(1132,137455262802098),(1134,475423986818706656885985697856),(1135,864771402401169472),(1138,102814740168794),(1139,14430003350),(1140,12886392895),(1141,1117025761380720704),(1144,2048111),(1146,133606502359210),(1147,136905372786883),(1148,1139547611231748312),(1150,16913465473),(1151,16644964481),(1152,62128917282833),(1153,136351656714294),(1154,9335174031210079281335),(1155,1035945575462789254),(1157,7084369463005371957271),(1158,1134992872366907438),(1159,927847083804196911),(1160,113262583472192),(1161,80273610948654),(1162,136354877939814),(1163,1135044561695826115),(1164,972895731307700371),(1165,76473708761184222754242733),(1167,133056343752823),(1168,16711983288),(1169,1116998272919207993),(1170,1094478076094660755),(1172,1080966725309087856),(1173,16912711773),(1174,1126030762283868333),(1177,4243043903368260198426),(1178,517963990832963606),(1179,562985691710423069),(1180,74960522106096258035064984),(1181,517946946456313882),(1182,102265051635847),(1183,864792845160382608),(1184,126456253825191),(1185,1035927975893524519),(1187,1126002723596443802),(1188,35667554709024130031992854),(1189,1139540462862344379),(1191,126457662529583),(1194,6530642832140206915598),(1196,38690238436167345779466269),(1197,1139547611231699126),(1198,126456051982432),(1199,1089933789570277432),(1201,1116976274834137143),(1202,563014832191553595),(1203,8855401009271242760281),(1204,8892357580805304344770),(1206,139104396083395),(1207,1089970077414260850),(1208,10335928343),(1209,126458200187019),(1210,100615448510488),(1211,463901001410535438),(1212,972895730905047175),(1213,102266795712559),(1214,62266837853083007162859654),(1215,7084387479603508658232),(1216,9187527987483609186358),(1217,139104395952309),(1219,36876591447815424003498039),(1220,1080966173405634672),(1221,4722915985253485469751),(1223,376370346302662927150102134806),(1226,1085494518957400233),(1229,507950),(1230,1126032412826509485),(1231,9224457528623343550602),(1232,7084234324780115484736),(1233,684599925757370391),(1234,139104396050608),(1236,131951059542065),(1237,1080943079768596527),(1238,107212048482320),(1239,113810661916807),(1241,102266795933759),(1242,972895730905194646),(1243,132507124932816),(1244,1040449725315760270),(1245,7084252354570109820987),(1247,118211594215559),(1248,8412710711340798935190),(1250,8486322008206566809616),(1252,1035941176275001488),(1253,8412692695292619317442),(1254,1116998273120706712),(1256,76171477148607293730848865),(1257,1044962122311327951),(1258,1139543212044034234),(1260,4280162589091381600311),(1261,7969961829225159319755),(1262,9335178504020361101482),(1263,9187577558973267247304),(1264,1071986468854513851),(1265,1035941176476033082),(1266,1035928531555762310),(1267,9298280542513307254996),(1268,9187523502031762817175),(1269,1094477526070509718),(1270,100617260679225),(1273,75566792792319196128297106),(1274,9224241334398806737050),(1276,139104395845819),(1277,1139548160517677269),(1278,126458199982199),(1279,576514084792131672),(1280,8855378521515850530959),(1282,1071971074416230539),(1283,576496490391142429),(1284,553978492321456153),(1287,136905573990569),(1288,116010826260627),(1289,100616656593031),(1290,1094498968359362743),(1291,133056142303399),(1293,12886392878),(1294,4612217503663067455550),(1295,73148498539320759702175878),(1296,1071983718934585510),(1297,1126033512673747122),(1298,121510397894811),(1299,4722915986902752960559),(1300,1990897),(1301,4464548950739855573017),(1303,8892402629997260972201),(1304,1121528813870252208),(1305,8486466157489234174016),(1306,138548934877277),(1307,589328375810464763713057996970),(1308,133606166577322),(1309,1126034609567867050),(1310,16779190503),(1312,1139544862452711644),(1313,1040449725517127830),(1314,1071971074416271499),(1316,9335137999663073304749),(1317,9335178532060927746253),(1318,1071971074416623761),(1319,1099011914909311159),(1320,1089973376687325319),(1321,139104395927753),(1322,864790096045735999),(1323,544751652661578232786224021644),(1325,133606166577325),(1326,1089954680828477532),(1327,9298023790046486437952),(1328,73450730012249808406995078),(1329,62128917282895),(1330,16779108559),(1331,133606166700245),(1333,864788446711185552),(1336,1117024663345430617),(1338,138553901146214),(1339,8966162581944348033224),(1340,1990894),(1341,1990863),(1343,69823436044572409723961478),(1344,563012082338586641),(1345,12215066687),(1346,113809789468811),(1347,5313238806761574957103),(1348,4612235510914348630090),(1350,414381198463688733),(1351,76171181910646609202823216),(1352,16779157731),(1353,8965991420966903046278),(1356,9335178535358522949788),(1357,4722915986902283173935),(1358,562999985160208413),(1360,1071971074416656519),(1361,9224493566767822184658),(1362,1121530462130856089),(1363,1990887),(1364,4243188036150669795353),(1365,9187564043225576104141),(1366,8781695141208057626792),(1368,9335174029561080512725),(1370,8855405529915917942896),(1371,8929061901822569136274),(1372,1035929081647349928),(1373,1089998115900416135),(1375,72542707378366794821615750),(1376,9298280542513911234761),(1377,8781690634858376126599),(1378,1121530463808970968),(1380,62266395009596707683442736),(1383,1139547611231781084),(1384,118207633956927),(1386,1040450275608510671),(1387,13087727702),(1390,9335137994166119268546),(1391,114363102503110),(1393,2048231),(1394,1121528814205984976),(1395,7600752195183987212422),(1396,544971293200973849),(1397,576527279267217495),(1398,436884901674221593),(1400,1121523315238314134),(1402,72544035498873317027749938),(1404,1139531665762648251),(1405,819708464736944157),(1406,75264192524147749270519960),(1408,123617277192009961460531234),(1409,124806851911818),(1410,14564352151),(1411,9224444017824461439114),(1412,1040432681274515591),(1414,133605160050835),(1415,702641815480746077),(1416,35666890743346460969328665),(1420,837768498281513018),(1423,139102986281117),(1424,16779190479),(1425,118210855911559),(1428,71939572733229025648509067),(1429,623997346519066691626903617670),(1430,1121522214183026840),(1431,105563317329944),(1432,100615448510510),(1434,9039454100151123853394),(1435,9039926980311222476882),(1437,1026919682631098536),(1438,8523413693780991590534),(1440,9187505488733838868674),(1441,139103590383803),(1442,134156727935186),(1443,8892402627796627038377),(1444,1116958684795871261),(1445,1085498367650693293),(1446,8855369480777396961392),(1449,1126033510593151158),(1450,1139543212379611305),(1453,9224444023323630477517),(1455,9187505488733100589209),(1456,1139516821147631786),(1457,1117024664419237999),(1459,72543150100227313032085551),(1460,576514084523597841),(1462,9335079443521531822237),(1463,139104395796656),(1464,9187505488733570433170),(1466,113809789468807),(1467,76473782579687914410311897),(1468,1139547609419391129),(1470,1089989871509602502),(1471,139102986395821),(1473,1139547609687875765),(1474,8375371313497647243314),(1476,75566792796825545340256426),(1477,576514084792131664),(1478,1085498367919333552),(1479,1126032963588931754),(1480,1135044011537080521),(1482,6604483882421463040082),(1483,842273746773524627),(1485,2072807),(1486,1139547611097399465),(1487,8375353294700285845542),(1488,8781695141206782566535),(1489,119305401016411),(1490,1949883),(1492,56524071293044243475513390),(1493,2072814),(1496,1139547609419415733),(1498,133055471313042),(1500,116009685147786),(1501,968374534997622918),(1504,968376734759108743),(1506,4353868498392762753046),(1507,563003285842886721),(1512,9335124484466077704362),(1513,1121514516997619865),(1515,1117019165250478158),(1516,968376736503939206),(1517,71939498950755776856178823),(1519,576514084456497177),(1522,117269494144196338226946082),(1523,133606837903547),(1524,122105197422654854925770786),(1525,1126032411886985386),(1526,1121528814205984944),(1527,1139540462862303419),(1528,139104597450972),(1529,126456051916854),(1530,9224466514930870689962),(1531,842273196279382070),(1532,75566645394020188273590410),(1533,9224444017824729743498),(1535,1121529913046163637),(1543,8596714223584733315110),(1545,453136230334535913870138818642),(1546,117112015798416),(1547,9298023808193931870364),(1550,968356942811578464),(1551,873796744135131270),(1555,8486470663288824971398),(1558,118207634554970),(1559,8781690634857772138630),(1560,1121514518809747640),(1561,7342335626572550955046),(1562,118211392749703),(1563,7711671320714378879023),(1564,70375254491224),(1565,864790096045736000),(1566,44131105699797614385815567),(1568,69823878766432928203858114),(1570,73148498426729117535846534),(1571,1089989320612429970),(1572,102814606057614),(1573,1139516821147680944),(1575,8375353294700218466342),(1576,1695931),(1577,2072783),(1579,73148498426729117535846543),(1581,1094505566838505638),(1582,125908511481958),(1584,127558852591782),(1587,1085473625619234989),(1590,968380584526274698),(1592,53332488683585),(1593,864793943195304000),(1594,619043773083218630849585438749),(1595,9335174003719671251113),(1597,576514084792033297),(1598,71939609680763667063554182),(1600,4612231017210325721117),(1602,121510397894802),(1603,85221144526906),(1606,510074822127205710385287487535),(1607,4243192539750297198647),(1611,133606166700233),(1614,9150404799260976144438),(1618,1116976276981891161),(1619,136349643120727),(1620,136353804386393),(1621,1035941176878686272),(1622,134704335896755),(1623,436899197137412125),(1624,7896134288640320413774),(1625,126457662529626),(1626,6752183951195412414550),(1628,1089954680358510679),(1630,118207835955342),(1632,35667112144808293027143702),(1633,1044952773643403353),(1634,136904567341208),(1636,119311374590104),(1637,68723839295536),(1638,2072817),(1639,126456051982426),(1642,62126769504303),(1645,1121528812863414441),(1647,16107659375),(1648,8855139796093801996316),(1649,1117019164310954048),(1650,4612231017210392829981),(1651,7896044216647773003834),(1653,114912791191690),(1654,103916131229846),(1656,544997681681260569),(1657,73148498426729669506531496),(1658,132507124932784),(1659,9298194954321929101383),(1661,101167351849095),(1662,1080990366620901488),(1663,873798944500670602),(1665,1139543212044009644),(1666,1121530463808970936),(1669,1121523862846480534),(1672,1035941176207663182),(1674,1089988764011003926),(1675,134156727763122),(1676,9298280542513239957673),(1677,9298023757610624966720),(1681,76473782579687914745594029),(1686,9335178533709792370861),(1687,76473708765686720051503284),(1689,124806650757288),(1690,8412557571359201657000),(1693,1135041812513841332),(1694,1080977166776877137),(1696,563012082338488349),(1698,1094477526137757831),(1700,68915671629080378624761991),(1701,544997681681326127),(1702,1139544861982556347),(1703,66524816007216),(1708,69823878640316744065187990),(1711,9298280542513306992820),(1712,118209849516210),(1713,1121521114201645228),(1715,8929174493463661822102),(1716,576514084724998173),(1719,8486430115490425069607),(1720,549472143847800858),(1722,139104597409980),(1723,98967590600800),(1724,517946396499173414),(1725,1035926881885814886),(1726,1139544861982597307),(1728,9150620988537844391975),(1729,549472143847866394),(1730,1094478076094898349),(1731,299617156619161784526542594073),(1734,576527830432464958),(1735,16711983320),(1736,1080969473349263407),(1737,1080969476101775532),(1738,34155954712645875041427470),(1739,4169428079254035619857),(1740,102264246067216),(1743,828762947891437703),(1744,5276264235127957438502),(1746,101712409403439),(1749,68723839295544),(1751,1035913683047768091),(1753,549472143847866410),(1754,9224466535823403532434),(1755,563016478237351991),(1756,1121529912375124149),(1759,131955220668463),(1761,9150404794861318774800),(1762,436884902144081968),(1764,7158178974346951868550),(1765,576527830432464955),(1766,576525631207882811),(1767,1139547611231649980),(1768,576496490391207965),(1771,9224444017823588917418),(1772,7600923328665922953231),(1774,12885688383),(1775,563012080190840879),(1776,864771402066083903),(1777,8929260072845322149934),(1778,576529478290464848),(1780,1134986277444886544),(1781,995410430440046736),(1783,927827290380263451),(1784,4501415414540529975325),(1786,136355684073591),(1788,1121528813870317752),(1789,6309281904905026920462),(1794,563016480385097815),(1795,4464621029226963279897),(1797,133606770761839),(1798,1135039059975954544),(1800,1139544308938367149),(1803,8255176763),(1805,138554572234864),(1807,8966153550553756647558),(1809,508960090314367005),(1811,576496490458251311),(1814,1080962878159519856),(1821,1026919682966642856),(1823,126456051982451),(1827,75566829870472521126871208),(1831,138554706968699),(1833,15368953979),(1835,1139543209829400749),(1838,102264782938136),(1839,1117024661198004336),(1841,102266796204086),(1844,9150422813660022513722),(1852,9298275989428407902297),(1853,9298275991627162722397),(1854,1022435325195247754),(1856,9298122867041077305433),(1860,1135033564296872055),(1861,8486186877131357364311),(1862,72543149884003947343372326),(1866,75264672153005564112576664),(1871,1892539),(1873,563012082338586703),(1875,1117024656970113136),(1876,1116971880411979792),(1878,1080990362393010288),(1879,1089997567486255182),(1880,1040450275608486038),(1882,9335047913376606331069),(1883,113262180917326),(1884,131953878589552),(1885,9150553451042148909206),(1887,69823878775441777262977166),(1890,1080994214576455824),(1896,126457193234599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a27cc663007d 0x92c234457d8152 0x92e17c841d16f2 0xbe41e2848111f1) (w 0x170c2b68583007e 0x4c13584f909e2 0x3adc054875e8903 0x13346b183771cc6)) (q (w 0x10540b9815b098a 0x12041ff8333065a 0x13c4285824b1cba 0x9ac27c83c51736) (w 0x170c2b685830c12 0xfc17c82f70026 0x92408082ae8497 0x17cc12e801308d2))) (q (q (w 0x87c29441018b86 0x1ada157c41502e6 0xab415382af0596 0x183c2ff841d0202) (w 0x9e401f82f90862 0x462080c24b043e 0x283c23482a70596 0x17fc10f825d0202)) (q (w 0x4c2e1856d0c1e 0x17cc13c803f05f2 0xcdc32441018496 0xfc08085250497) (w 0xe1c3bc403f8026 0xfc45341018f0e 0x13c4496826a807f 0x5a6275816884bb)))) (q (q (q (w 0xabe34785c90d51 0xcb604980911139 0x39747318a090231 0x373c13c82490482) (w 0x2b3c2778a0f16be 0x22f4009856d0b06 0xcce45385c3007e 0x2d041998a910979)) (q (w 0x160c45e8a0f16be 0x2b3c27785c30ada 0xcce01f8013114e 0x7d4340824b0545) (w 0x22f4274833308d2 0x229c1b98acf1b9e 0xfe2e18013007e 0x92e3df8457100d))) (q (q (w 0x106a151c1ad04a9 0x87c6b04333807e 0xdde6a28e1e866f 0x25da1e2c1cf1539) (w 0x174c2fd441b8342 0x12062b68a0e883b 0x12f636f827f0ef1 0x1b62266c48108d1)) (q (w 0x8b411786d500ba 0x14a61218b0889f3 0x1aaa2c1c00714c1 0x14d456044f989f2) (w 0x2fb41ac8a308b3f 0xf0617d83c086b3 0x12046c781f508d1 0x3420facdcf0c92))))) (q (q (q (q (w 0xfda068c46b0bae 0x109a209c3b30826 0x11ac18a8c970c5e 0x110400c44278a26) (w 0x189c2ef40198ba2 0x172c0f881c08883 0x7063c287410b2a 0x7c431a89111b19)) (q (w 0x2542ed827688d3 0x213437d84691486 0x1d042ca85cb0382 0x70608585350f96) (w 0x2cf428b84d70c41 0x266c38c878508d2 0x16543e581c102de 0x172c29a81f10e82))) (q (q (w 0x108a0e0c10b00c6 0x8e405185db02f6 0x1ddc3c1804d024e 0x42c29a81c10f96) (w 0x1f2c74f830a8383 0x21fc5cb88df06c2 0x3562211c0cb0922 0x13c1858b8f031a)) (q (w 0x83446f86fb06c2 0x70413b827303b6 0x12443c487830efa 0x108c01385db0196) (w 0x144c62d404f90fe 0x305c0c684e28383 0x1e1c6c88d948847 0x171c22e866d0e82)))) (q (q (q (w 0x7043c280630232 0x7c44cd877d004e 0x1e1a234c02900d6 0x1e1431a88550716) (w 0x175c23481f11336 0x237c01380290382 0xa60358691000e 0xe2e0a58507090d)) (q (w 0x1d220fac37303e9 0x14342e984e916b6 0xa461488bf488d3 0xa4438683ab18ed) (w 0xd2148c56d1132 0x90c6cf403582da 0x299c64b830082db 0x14341cc83648757))) (q (q (w 0x18d4020878a8b97 0x17a6207842c8bbf 0xc22f6c5171741 0x31c43785290072) (w 0x54402e836111be 0x17b425884b3063a 0x16342cb878b0f0a 0xe602e86fb0ef6)) (q (w 0x33ca258c4010859 0x284c12185bb0af6 0x100c20086b70f16 0x25a43bf825507fe) (w 0x1743bb87830c6a 0x31c5ba45298702 0x3743c3457b81c2 0x18d41b084af0be7)))))) (q (q (q (q (q (w 0x2a82302c05d0232 0x15ec1ad833d0a52 0xd6e02e8789075a 0x54418e83251479) (w 0x29e41ad43258a2a 0x266c28a8605064a 0x4643be8361095e 0xa455b435b80ba)) (q (w 0x1bec1ad8025004e 0xd8446f402580ba 0xc942f9402980ba 0x17431a8361095e) (w 0xc9454d8784864b 0x266c16480130052 0x1bec31a8361095e 0x1743bd8039004a))) (q (q (w 0xa628b8ac2804b 0xd841648e9f123d 0xc9620080fc8073 0x17431a84af0159) (w 0x3a7c01c801306b7 0x1faa01cc3610592 0x1063e7880b0082 0xe601c85111749)) (q (w 0x86c10e816b1a69 0x33c4361416b88ee 0x15ee1a28b068a53 0xcd42dd83db0601) (w 0x154c1848b5f01be 0x90c05d800b03fa 0xbc0a68151004e 0x8628a816d0042)))) (q (q (q (w 0x1d9c3f68ddf0fe5 0x2ee25087ec804f 0xe401f836106b5 0x7f625585ec82db) (w 0x39f443882191085 0x8660148151000a 0x294418e81510381 0x5440fe82190072)) (q (w 0xbc53c8a5083fb 0xe4288807306fa 0x3340398bda8433 0x86628889b70432) (w 0xffc5a082550fd1 0x17431a800b12f2 0xc2610c83970702 0x954201882b0d09))) (q (q (w 0xe0402e8635150e 0x1c0128219073a 0x266c01c8173000a 0xc240108361095e) (w 0x100c54d86c6866b 0x2a6c3f5435b82e6 0x16ec2b7891f06b6 0x18d41b084af07fe)) (q (w 0x2a6a1edc03f00ba 0xd8425787eb0b2e 0x87c1ed8255007e 0x33144cd8969066a) (w 0xc2401c81730042 0xd8425782190702 0x7f402e86350016 0xe606688428043))))) (q (q (q (q (w 0x8401c891f02d9 0x24f2010ca7b03fa 0x1c143bf4039821e 0x5b670b8766819b) (w 0x7f66298c51114d 0x11ec0098a4f0a61 0x23c248421988ea 0x77450a8db50126)) (q (w 0x1b042e386ce8613 0xd2402a84e0866b 0x3b441fd40558a2a 0x117c28d85e287b7) (w 0x1f451344e19996 0x146e4a3871480fb 0x1422f1c06f109d 0x21dc2f6c595154e))) (q (q (w 0x28a402845f38406 0x34cc0f246058b2a 0x154c18041e58282 0x35e06b85ba8c4b) (w 0xfda317c5d717d5 0x35e1d9856f01ae 0x18cc0bf46558602 0xe5c2eb862f068a)) (q (w 0x12e45a385be8c5f 0x203475187ea8c67 0x333c3028cfd03ea 0x21dc00e85990f7a) (w 0x166c001859500a2 0xc143f5466d8406 0x33f43de866d07fe 0x29ec2cc82030c0a)))) (q (q (q (w 0x2caa336c59500a2 0x30c52146738692 0x1cc038812b0772 0x19b233cc4751d7e) (w 0x317431245ed8bda 0x3a2c3f546258632 0x97c23587388d03 0x176443083088d0b)) (q (w 0x97c1d2873903ba 0x2fea342c8e90d0a 0xb42ed816b02f6 0x128c24d8c7d000a) (w 0x5ae1d284af06c2 0x10f448980f30a35 0x54410685db0937 0x177428983a502d6))) (q (q (w 0x2cc45d4416b84be 0x5f46eb8d348a37 0x54428d843d03ae 0x146e2ed8733029e) (w 0xd84251867718f9 0x144c0b5851b095e 0x146a0b5c25f074a 0x12c065821b0a26)) (q (w 0x5ae12f83a502d6 0x8e410d8a17188d 0x85a28dc04b0196 0x83424d4677972a) (w 0xe942ed825f02a2 0x18542e386771826 0x146c39583ad08ca 0x177429a816b074a))))))) (q (q (q (q (q (q (w 0x10f20a8c68504be 0x2dc59886b10a8e 0x146c3958151014e 0x14d40b5825f074a) (w 0x1a2a0a8c8e90d0a 0x97c0878ddd0cc2 0x181c19d8ddc82d7 0x5ac0a8420d821a)) (q (w 0x5ae21b8ddc82a3 0x7546da415182a2 0x4d415981d683ab 0x33ec0e881571226) (w 0x42c10b821b0462 0xace1d2825f1436 0x29c56881470e55 0x7c439a84af0c2a))) (q (q (w 0x75a0a3c15104be 0xcee2ed804d0846 0x1a2c41a861b0e6d 0xcf419d891300d6) (w 0x1cac18383ad0852 0xacc03186ff0096 0x11b40a382310216 0x286c25785c70a6a)) (q (w 0x17741d281510e6a 0x51e12f86d30876 0x1254248817d19fd 0x97c3938a1b0e72) (w 0x51e0a382b3874a 0x1ce441b85d908c1 0x7c448686d30c0e 0x17741d2814701c2)))) (q (q (q (w 0x12c146433b84be 0x244c19d85a70e56 0x51c07080f301ea 0x286c2e386d30876) (w 0x21fa0a3c3a504be 0x32c2ce830b0f96 0x286c25783610e56 0xacc29a83a504be)) (q (w 0xf7c0b5820c8677 0xe940a380ed0676 0x25ec228414782a2 0x24ac63d887882a3) (w 0x181c0888117053a 0x51c02e84af0bba 0x1b0c30b87f0828f 0x189c6f2416b8e9a))) (q (q (w 0x108e21c8900841b 0xafc12f805d0ea9 0x5de0bb84298e72 0x4c3f785571b19) (w 0x14441a880f0a06 0x1fba21dc7390852 0x1441b844518aae 0x314c3e043718852)) (q (w 0x19fc08a8cb888c3 0x1f8c23088170fde 0xec4000865e88c3 0xe3c1c98c390786) (w 0x10e454684f3195e 0x44408b86ed0d4a 0x1dbc23087e30ff6 0xdc43f784510876))))) (q (q (q (q (w 0x639c801308a2 0x43c4822f12bd 0x5de31a817686e3 0xf821c7c0010f69) (w 0x431a87390852 0xa8427485fa8763 0x10e437684310baa 0x3744078437102e)) (q (w 0x18d421480510e72 0xe1412a43c38002 0x2fa431f86590cb6 0xb2c0d181a704f6) (w 0x20a1c2c22715da 0x1ce406e880f073a 0x431a842900a2 0xf840d08aec87c3))) (q (q (w 0xf0c3b783850f82 0x10dc2198435102e 0x1ce43fd87a90e26 0x431a87890852) (w 0xf0e2848176870b 0x159a1f0c0010e72 0x139c5808441050a 0x69c2b28343102e)) (q (w 0x20541ff84090342 0x297461c8aed0596 0x37440787fb0e26 0x10a40288739044e) (w 0x1f0400086350f12 0x1b2c3f1838507c2 0x10dc2d042858026 0x14407887e3071e)))) (q (q (q (w 0x431a87390852 0x8540f343438026 0x16ec0ab885903e6 0x4c20abcdf91572) (w 0x1642ce808100d2 0x24dc0d0876f0dda 0x10a43d582cf1b56 0x1b4400087890c6a)) (q (w 0x55c10f823712de 0x88c3198817006e 0xec44078511073a 0x1f4c40a865712f2) (w 0xd0c1ff8cb9081e 0x4c00086cb06c2 0x5da01bc2850eaa 0xf0c3e040598002))) (q (q (w 0x40098739006e 0x1d541198698806f 0x1ce4214821f044e 0xfc41580010f12) (w 0x1941d88371102a 0x43c486cb0c6a 0x1a601b86a50e72 0x1a43e081fd0761)) (q (w 0xd9429c81be80d3 0x12ac3688d051bf2 0x87c11788151462 0x141c40480010f12) (w 0x14e46fc41578e72 0xd9449f81bf1a0a 0x5de51884ab0da2 0x18d41c081571055)))))) (q (q (q (q (q (w 0x1a9400087890d96 0x1ce4034880f006e 0xe5c423886282af 0x55c1b7881502ee) (w 0x1eac3fe85071012 0x1e2436586350e72 0x203c01b86a50002 0x162034c7c100d2)) (q (w 0x1663e0806903fa 0x2da441580d300f1 0x1ce403283890352 0x1a9400087890c6a) (w 0x1fbc365803700b2 0x1bb202cc113006f 0x43c4828b021a 0x22e43524037806e))) (q (q (w 0x18d439c842900b2 0xde01b80010f12 0x205c0098ccd01e1 0x1ce40008635006e) (w 0x5d2000c42900a2 0xb1c0c0803d00ae 0xe6201bc0f91ae2 0xcaa01ec08316de)) (q (w 0x1692028c6d10956 0x31cc02740578622 0xf2c68b404f80ba 0x704000405987ae) (w 0x10cc21a88ce80d3 0x34e5a0865480f3 0x1b22078c95b0001 0x18b431886cd05a2)))) (q (q (q (w 0x55e31386cf01f3 0x1d320baca290001 0x1b0a0bbc7530c62 0x5ec249415782ae) (w 0x15b449c418180ba 0x175402e88950306 0x3b1449c41c1852e 0xa5c02e894b1b9e)) (q (w 0xd4427141f3826a 0x3ec2b98549088e 0x6c40c581f31a9a 0x9bc4fa8c4b1cae) (w 0x17540c081150382 0x15b41a640fb852e 0x60408a80fb049e 0x3ee02e813b026a))) (q (q (w 0x5144ad84cf0521 0x2d0c2ea805d04d6 0x60616880fb052e 0x21e1ec8087013d) (w 0x170204fc2450401 0x31dc0b2816707a2 0x27c0c5c1ef1532 0x4442ea8271010e)) (q (w 0x4440c54087852e 0x3b1204fc5d5052e 0x4dc0f68c4b022e 0xb446be8087013e) (w 0xf5c3318afc810f 0x7bc63b816502ce 0x3ec08880870af2 0x1f8431887d8810f))))) (q (q (q (q (w 0x2e24244894a813f 0x1742ea80871706 0x1ee2043c2970302 0x1cbc3f5869d1122) (w 0x132451d40fb835a 0x1742ad894b0bca 0xf740b541378baa 0x1b24054875282d7)) (q (w 0x45c62882a28303 0x174001899b02d6 0x5ae04388ff1952 0x12bc14e830504c5) (w 0x21c654805d02d6 0x45c24b887882d7 0x1b020c5c05d053a 0x32a435580f91ad2))) (q (q (w 0x1d2a07cc111010e 0x17408886d51ad2 0x32a407c80a91206 0x3e602e8003010e) (w 0x3e40d8c9a30e99 0x1d3207cc05d0006 0x21d43f883dd131e 0x21c654818b1336)) (q (w 0x1f0a0e0c0f900ba 0x8242ea822d1642 0x266c43a814b0ebe 0x21c654816b0316) (w 0x62e07c805d0006 0x1a844fc8b690f79 0x5ac08b818b122a 0x62e0e080871952)))) (q (q (q (w 0x21d43af89f90d79 0x5ac0c586c701f2 0x17400180871952 0x33044fc87468317) (w 0x3e40e0818b0ea2 0x21d40018ca902d6 0x1d1a07cc05d010e 0x17407c85d514ca)) (q (w 0x1d344818b6882d7 0x1740438003193a 0x45c02e868d02d6 0x62e2da80f882d7) (w 0x70614c86871871 0x7ce36180a91a29 0x7cc61c81c110b5 0x1fb40c083548403))) (q (q (w 0xc08882008447 0x32a408b816b00ba 0x2a9c0c5808711fe 0x3e608a808781f2) (w 0xd8435180650495 0x35dc313871c82d7 0x8062ec80008317 0x8be3f586271019)) (q (w 0x1a72119cbe70001 0x42a125c6a90c4e 0x55c31a427188c6 0xa1655487e682af) (w 0x1743a686270eb1 0x4540ab42918c6a 0xa6614886350152 0x1dca151ccad07ed)))))))) (q (q (q (q (q (q (q (w 0x1b92163c7670c4e 0x21a1c6f10c4e 0x46c72b43558abe 0xb4402e813b026a) (w 0xdc637e80008237 0x1d9a1c2c10507ed 0x1b921c7c76d0c62 0x35da1ccc6eb0c62)) (q (w 0x18d21d8ce2d0c62 0x18c440343c3822e 0x18c43ce43d18fd6 0x2a9c00043d98f4e) (w 0x188c560830087c3 0xec2204c2d11b72 0x272c6304429848a 0x52c11788f71bf2))) (q (q (w 0x18d416882910286 0x73c5d282c6886b 0x143430386010416 0x416882910877) (w 0x1f62228c6350ae2 0x1eca230c7e70c4e 0x1bca231c79d0c4e 0xb640c284df13b6)) (q (w 0x14b418085b1079a 0x13b45c68bed0036 0x12a4204818b0366 0xb44231850d1682) (w 0x1f9a244c47b0c6a 0x27643ec449393b2 0x416384930c4e 0xc040c5856f18ce)))) (q (q (q (w 0x12dc2d884b90812 0x158416884630522 0x174244800308f6 0x6cc5a544098c6a) (w 0x62a249c50d0c6a 0x91631a8249048a 0xb4420484930b7e 0x10d422844098c6a)) (q (w 0x55c0dc80a90316 0x16bc5af84930ad2 0xc20485b307a6 0xa44286805d0912) (w 0x11ec31a82d108c6 0xbec17a840c8373 0xb1a1e9c6350372 0x52c30386011292))) (q (q (w 0x20d431a82d10522 0xc14c8df9045e 0x18d4168824500ba 0xa662b8800107a6) (w 0x18042ff8b85146d 0x1a54449822e87a7 0xb1c0e783d309ae 0x14ac2df88550bb6)) (q (w 0x118c148850d00ba 0x13ac17d847b0ac2 0x9142b880010372 0x102631a82d10316) (w 0x52c206cc3316f9 0x12942d784ab045e 0xa4430186010812 0xa642b881b905f6))))) (q (q (q (q (w 0x102631a82d10316 0x52c30186010819 0x12942d784ab045e 0xbec31a82d10522) (w 0x34185440d8372 0x135c0bf8893000a 0x176c16381cf07a6 0x14ac2df839710aa)) (q (w 0xa6420480a7081a 0x9140c585710002 0x118c148850d00ba 0x11ec2b0863505a2) (w 0x62e0dc84eb05f6 0xd3c2eb892d05b1 0x124c0e585850b62 0xb44286813b0366))) (q (q (w 0x28ba0e5c2fb0c6a 0x13ac0e5818b0972 0xb44231850d0372 0x9142dc418b8c6a) (w 0x6e631a82d10316 0x3414117814b0875 0x18d416882450522 0x92a0e5c1750316)) (q (w 0x92e31a8065022e 0x255431a85ff0109 0x52c30386030496 0x2160718291039e) (w 0xe5c502805b06bd 0xf0c042840b068a 0xd0c2248835058e 0x28a400084610222)))) (q (q (q (w 0x3414117850d09d6 0x18d4168818b048a 0x55a02dc1cb014e 0x2d045af80030152) (w 0xa4402e81cb00b6 0x11dc31a82d108c6 0xb4412285bb0372 0x55a02dc18b0c6a)) (q (w 0x2d045af800310f6 0x63c00081cf0b76 0x62c231805d0c02 0xa44117814b027a) (w 0xd3c1688c67058e 0x2fb416c818509be 0x6cc276801b0a1a 0x18045cf863500b6))) (q (q (w 0x52c24984a50c06 0x13b40d98bed045e 0x18d4168829100b6 0x180c3008b9e8037) (w 0xb1c6bc8000810b 0x87c0428213031e 0x1294117814b0036 0x6cc276849317da)) (q (w 0xb44148818b00b6 0x198a00dc63500ba 0x17ec2d980230222 0x174c153834d05b2) (w 0x6c4628b9b18a6 0x92421440238c6a 0x37c41cc405b8c6a 0xe3c13c82a9039e)))))) (q (q (q (q (q (w 0x8c02d8c4b05b2 0x5dc462809f0bfe 0x8e31a805d0036 0x2042c01d159d) (w 0x231462980850046 0x17bc2dd40238036 0x13bc02d8b4105b2 0x18d4011847909e2)) (q (w 0x8e00d83d9118a 0x2ec42df81670761 0x13bc02d8b410317 0xf64462847909e2) (w 0x62c462418f8036 0x22ac1c7418b80b6 0x9e415482970732 0x6c0bb88c50bfe))) (q (q (w 0x215a0dcc63500ba 0x10540dc85fb0cde 0x180c02d89210316 0x52c46285d30c0e) (w 0x18d402e801b02ee 0x30c20c5c18f0342 0x34180881f05ae 0x15dc5c786bb06a2)) (q (w 0xa9c1a681830bf6 0x4236818b027a 0xf44011818f010a 0xf6431a8c531736) (w 0x6c04f88c50ba6 0x2160b587be8047 0x15b400089d9013d 0xc0bb834d0ac2)))) (q (q (q (w 0x8c07c838f00ba 0x5ae00d8635118a 0x14940008cc31269 0x70c0ab81670152) (w 0xc0bb8117022a 0x18d4462802300ba 0x55e00d816b00b6 0x9e402e893b02ed)) (q (w 0xb64154839901c6 0xe3c0b5805b02ae 0x18d4462802301f2 0xf42011c01b013e) (w 0x5144ad85250aa2 0x180c30080230002 0x18d4462805d02ee 0x6e00d816b00b6))) (q (q (w 0x6c47e8ccd11fd 0x200dc6071336 0x6c6c6402394f2 0x20642e387e480b7) (w 0x55e2c18000813f 0x262a0b5c1470ee5 0x30f438041778036 0x27140328d6e8317)) (q (w 0x6e61d387be831f 0x37320e1c8f50001 0x171c3e241cb8036 0x79e29a81e6845f) (w 0x20ecc1d90001 0x157400042458ab2 0x92e2eb80008493 0x1612148c46b0001))))) (q (q (q (q (w 0x21f400042998a6a 0xaa600d82ce854f 0x952163c5350779 0x6c61c42558036) (w 0xb662e88000859f 0x21a1c56d0001 0x6c2d6434d8ae6 0xd4600d85a8869f)) (q (w 0x21afc3b30001 0x14d41df438f876e 0xe9e1dc80008733 0x117a1d8c54b0001) (w 0x77400043b38036 0x7860f0800083bb 0xb2a0efc1df0001 0x14d447542cb8036))) (q (q (w 0xee629a846c876f 0x21dec53513cd 0x2b3c00043bf9526 0xf4652080008787) (w 0xf8a1e9c9eb0001 0xebc00043d98036 0x7fe0ff8000875f 0x372a1f1c01b12b1)) (q (w 0x288c00044098036 0x101e20380008817 0x2e42206c5351575 0x56c00044298a6a) (w 0x10d629a8b7682b7 0x2e2a12bc01b04ad 0x217c000443b8036 0x114629a86568893)))) (q (q (q (w 0x27fa22fca7b0001 0x14d462244618036 0x11ae29a8ab688c7 0x2236c9050001) (w 0x6c503448997fe 0x125e29a8c568927 0x224dc9250001 0x14d469144a994ee)) (q (w 0x135e6a280008973 0x2271ca4f0001 0x245c000426b84d6 0x146e29a8d2e89db) (w 0x2292c5351a31 0x3614000436386c6 0x151e29a8b8e8a73 0x22a4cdcf0001))) (q (q (w 0xe84000454b8c92 0x5160a280008743 0x13ca245c01b0915 0x28e400044f38036) (w 0x155e00d882a8aa3 0x22acc5351bc5 0x6c227455d9c16 0x153e00d854e889f)) (q (w 0x389a13ec53504f9 0x14d448f455f8036 0x15a652d80008acf 0x10922b6c5351be9) (w 0x14d475744258a6a 0x116629a84588adf 0x13722b8cb450001 0x14d472744dd8a6a))))))) (q (q (q (q (q (q (w 0x15e600d89d08ae7 0xb4a2c1c5350c51 0x6c02142d38a6a 0x26604c80008087) (w 0x21122c2c535143d 0x14d43e545a18a6a 0x169e29a8d668b4b 0xc2a2c3c5870001)) (q (w 0x14d407b430b8a6a 0x16a600d8c7a81ef 0x200ec01d0001 0x384400045ad98ea) (w 0x16c639080008b5f 0x22dccb530001 0x229400045c1961a 0x175e29a882e8ba3))) (q (q (w 0x224ec01b0939 0x391c0004495892a 0x177600d87308bb3 0x22aac5550001) (w 0x14d469d45e59b72 0x17fe00d8dd08bdf 0x2f7a300c01b1095 0x14d442646038036)) (q (w 0x185e00d8aea8c0f 0x2077c01b01dd 0x14d400942c98592 0x186e29a8d5e8027) (w 0x20dbc01b036d 0x2214000451d8a3a 0x124624880008c47 0x2ed2313c53513e5)))) (q (q (q (w 0x14d408346298a6a 0x23600d808c820f 0x2316c01b10a5 0x2364000445d88ba) (w 0x7de0fb80008c63 0x20f4c1e90001 0xdcc00046359546 0xcb6196800086e7)) (q (w 0x212ec25d0001 0x56400044cd899a 0x13ee29a84fa82b3 0x2240c4810001) (w 0xddc000423d847a 0x6600c800086ef 0x21adc01b06b5 0x7540004427884e))) (q (q (w 0x346068800083ab 0x21d5c3ab0001 0x6c1b746498cf2 0x195600d8a8686df) (w 0x372020c01b0081 0x6c05640dd8036 0x138600d84e0815b 0x11c203ec01b00f9)) (q (w 0x7d400044718036 0x35e06b800083eb 0x2da2209c4130001 0x18bc00046578036) (w 0xc2618480008c5f 0x202cc0590001 0x14d409b40d381a6 0x6e00d81c0826f))))) (q (q (q (q (w 0x20e0c53503e5 0xa2400041f38c82 0xa2640e883c8003 0xf229acdc30d21) (w 0x21743b6403d8a1a 0x9e013877e8c83 0x2f4c05f84190545 0x16a05fc2431186)) (q (w 0x24ac16742a38b22 0xfb419c80308cb3 0x16a018cebb0842 0xadc0f843ed89fa) (w 0x10865a487f0856f 0x1d6232dc2b700b5 0xb2a32fc74b028e 0x165402d4661844e))) (q (q (w 0x3fc0fd80a48cef 0xfdc04b80d907aa 0x30c0f0849b074e 0x2962d48746812f) (w 0xeca06cc5a90ef1 0x3dc02d40ff8702 0xf56009805a83f7 0x1cb204ec09d0205)) (q (w 0x40e39e899b028e 0x5ae15d816b0ec9 0x19e63f88caf0ddd 0x1d4a342c431059d) (w 0x7ac0fd46878cee 0x1a6622a87508d2b 0x45c34686570e99 0x1a8625783ff11d2)))) (q (q (q (w 0x1d341ff8afb059d 0x10fc67246a58daa 0x1afe0f5805a8d77 0xeca365c59307a9) (w 0x12dc2db46cd8862 0x149c29944b78c66 0x1b5e2ea8d2c8da7 0x146e09d829f0a35)) (q (w 0x11a236ec1351125 0x9ac36886ed8772 0xd8458f82ad09ee 0x1bb413546f18aca) (w 0x15941b082ad09ee 0x54c0028cea8ddb 0x2db42f3801f0326 0x143c47b8bed158a))) (q (q (w 0x15941b086f10dda 0x13dc09e81350406 0xecc3ce401f963e 0x64e2188381104a) (w 0x7022f3c2cf0f39 0x2d7c00181c1859e 0x7c1ff85e71682 0x9ac58f84310886)) (q (w 0xab427b813d0406 0xab42e984b8803f 0x36434845e7803e 0x1bb66a780d98efe) (w 0x71e6a781c70f09 0x71c283828f0f09 0x1bb44b4852b094a 0x11940e1850d056e)))))) (q (q (q (q (q (w 0x25a4607852a838f 0x360428385a90f86 0x71c40587f10d4e 0x286c29081c308ca) (w 0x25b40d081b51c76 0x4ec101850d007a 0x7c302813d026a 0xb642fd84310032)) (q (w 0x46c27b82ad0bce 0x395c08a824e8033 0x4d409d820305a2 0x4c302865b003f) (w 0x71e165875a8237 0x93e27e86130ed5 0x93c147c5071435 0xee400f82030236))) (q (q (w 0x1ba449987848237 0x64101828f1b5e 0x5da127c11b003e 0x46e127811b0026) (w 0x12e42b08b850db9 0x25fa127c4f70bee 0xa3e21883b3118e 0x119429d85610bea)) (q (w 0x80c14742ad8702 0xab4290428f856e 0x93c45d81851492 0x13dc1018253039e) (w 0x46c28785d30032 0x7c15b80130c0a 0x172c33185fa830b 0x13dc09e84ab1176)))) (q (q (q (w 0x71e15881c6849f 0x1f92156c8bf0fb1 0x6140e345e781c6 0x93c28d84b904f2) (w 0xadc2e9811b0032 0x46e10184f7003e 0x1bba0c2c22906a1 0x3fc29741c78bce)) (q (w 0x13dc1b984310a1a 0xd46286891a849f 0xe0437784210765 0x6140d283b28843) (w 0x7c00c86050842 0x14bc1c0852d094a 0x108627b83510a1e 0x10843f881850efd))) (q (q (w 0xd44287852d094a 0xd4600f860509ee 0x16412e834b03c5 0xd5c2b2844706c2) (w 0x1b4c041851f0326 0xd441b983430b72 0x13dc09e813b0406 0x94c08d85d30032)) (q (w 0xf5c4ce844680b3 0x64e2fd80838bee 0x6427b80590312 0xac416540598ba6) (w 0x62437a818483c7 0x13dc36b85fb0ee2 0x246a0c2c5d30c0a 0xf2c2c085710312))))) (q (q (q (q (w 0x6144ce8447069a 0x16408d85d30032 0x20c5f741858a1a 0x13dc0c2875b053e) (w 0x1642e9801f0032 0x62412787668107 0x164041826b053e 0x93a02cc11b09ee)) (q (w 0x1d6c3b381e30312 0xe041474083853e 0x62414f81350982 0x13dc1e880190cc6) (w 0x46c02c85610c56 0x1b920c2c01f0ba6 0x10c404187d90b5a 0x93c31584f707a2))) (q (q (w 0x15843158189030a 0xadc00c820300b2 0x7e08d85d3003e 0x174c00f82790325) (w 0x7200cc4f70032 0x3104617401f98a6 0x307202cc0050022 0xa8c3a840838186)) (q (w 0x6161c082548237 0x164c07b8b410005 0x21920c4c74f0e8a 0xeb418641938a1e) (w 0x7ac350805a83c7 0x1afa0c4c0130312 0xc20f85930a9a 0x1c7c00982fb05ea)))) (q (q (q (w 0x4c34a424f8312 0x2b9471f86be84bb 0x1d341c3875309ea 0xa3e1c081890026) (w 0x46a15bc3450311 0xa3c3a382b71162 0x9740f580130702 0x9543ac824f02a2)) (q (w 0x2be208dc74d07fe 0x1a94221811b0542 0x1d3208dc1890eb2 0xeca08dc11b0cf6) (w 0xafc32f4189835a 0x976218854e849f 0x1baa147c2471631 0x1ee215bc76d195e))) (q (q (w 0x39c34e42fb9962 0xd2e03285dc81cf 0x1a3a1a8c081023d 0xd5e08b87670c3a) (w 0xdce22d89bb0f19 0x51e38e81470fb9 0x4f409f813914a9 0x2ab21f6c3ed07af)) (q (w 0x11dc09c84750a26 0x52c33a88008843 0x7244cd8d7b080e 0x18c43a78421100a) (w 0x4c29882190b8e 0x11e417f82fd0fba 0x4f409f81391876 0x17aa10cc5c307ae))))))))) (q (q (q (q (q (q (q (q (w 0x394c38e440784f2 0x33d403f81be8843 0x4e423c84770a56 0x266a03fc50d027a) (w 0x1fc3fc83d70a06 0xf4400f815a837f 0x11e417f847b08ea 0x1064596415b85b2)) (q (w 0x298c3dd43d19b1e 0x164c2c887cd18ba 0x10c403f87f90fd2 0x22f40ad821907da) (w 0x16a0adc5d30c42 0x22043f441bf837e 0x6ac0ad871d0ed2 0x4e461d83d71336))) (q (q (w 0x1fc3fc813d027e 0xfb6121889a82b7 0x11dc23d8da50b79 0x4f409f81391876) (w 0x1eec12d807f0ff2 0x20043e687f513a6 0x138c2c485930b22 0x1fa423b847b08ea)) (q (w 0x1fe03f87f902b6 0x163c3e683d11001 0x266c03f874f0b36 0x8641eb81bf07ae) (w 0x234475a88bc80ff 0x1fc17f82fd0ba6 0x2ab42838d7a82b7 0x4e423a813f1336)))) (q (q (q (w 0x1fc02e8477027a 0x2a7408886e6837f 0x4f40ad871d0fba 0x92c0e78139027e) (w 0x1da403f805d0e9e 0x56c21042198bb6 0x96e09f813d0272 0x16a0dfc4fd037d)) (q (w 0x51a0dfc1bf04b6 0x4fc09e813902b6 0x363c1c383e8828f 0x200462e87bb0fba) (w 0x166c2c785990f9a 0x1c7403f805d0e9e 0x4fc09e813902b6 0x56c0a381be82b7))) (q (q (w 0x6f41d141478ff2 0xbf417c852b19ea 0x1fc0a3847908ee 0x19420d853282b7) (w 0xbf417c869f0746 0x1743a7847908ee 0x4e42878d7b00fe 0x56c399813f027a)) (q (w 0x1fc08b814706c2 0x51c10c8b2080ff 0x1fe3f4807f0f76 0x4e61b083990591) (w 0x37209ec5290fd9 0x26a4166413f8b2e 0xdcc22d875a828f 0x23c09c817282b7))))) (q (q (q (q (w 0xadc3f041bd8196 0x12bc16685f9186e 0xf943c641bf86c2 0x56c0df86d90efe) (w 0x266c1d4862105b2 0x4e41c08361095e 0x174087808f0196 0x6fe04780cb0732)) (q (w 0x126210ccca706b9 0x1454065808f037e 0x19a42018710837f 0x31c04789750e12) (w 0x6fc2f8425b837a 0x145c09f865c85f3 0x4fe0fe8361095e 0xcc4040810f0321))) (q (q (w 0x1bc09f837d06f6 0x2afc12d8395002e 0x1c24098812f0cd2 0x12bc4cd81bf05f2) (w 0x17404782e906c2 0x4fe0de80c7016e 0xea4053830306b9 0x6464ba81bd0806)) (q (w 0x6445268557002d 0x12bc4cd813f0a22 0xba460f89ed06c2 0x31c5dc80cb004a) (w 0x25d42018185011e 0x165c1ad4017837a 0x32a42018ac50d8e 0x25a412a83c9079a)))) (q (q (q (w 0xba41b084af0702 0x295a0c2c07f03fa 0xeec6428049079e 0x6140388a4506f6) (w 0x1dc0d482cd04f2 0x144402e8361095e 0x39c12a40498272 0x86203bc381073a)) (q (w 0xf345948139958a 0x2c141dd830305ee 0xea4053807706fa 0x6f406580b7011e) (w 0x5c038813f0a22 0x12bc024899a80ef 0x4fc0de80b706c2 0x1dc04780cb002e))) (q (q (w 0xdc468d8470802f 0x144402e83990efa 0x17404780170d6e 0x4fc0de80cb016e) (w 0xf241e68138802f 0x29c1bd863912d2 0x14440de83a905d2 0x2dc1b088b5027e)) (q (w 0x23c06580c7002e 0x2324179404980fe 0xbdc1e68b29158a 0x29c1b68b050776) (w 0x14440de80cb0752 0x23c00b8709027e 0xc0c0248303018e 0x87c32a899a8093)))))) (q (q (q (q (q (w 0x1fc1b084af0faa 0x329c464834080ef 0xe744b483c900ee 0x1dfc024837d0aa6) (w 0x4fc2888017116a 0x17405b80c7037a 0xea417480a706c2 0x16a00bc07f011e)) (q (w 0xf2442840498aba 0x277c25d407780fe 0x1dc00183a9014e 0x23c0678073005a) (w 0xf3442a801713fa 0xeec034824b05ee 0xb401585150732 0xae0478017019e))) (q (q (w 0x1a343a584230da9 0x1972034c74d0ea6 0x1de53f86f70b32 0x141c50e8c53115d) (w 0x30b403b865d1336 0xfbc1a4808314fe 0xd84257802b0192 0xae00b808f05d2)) (q (w 0x4bc099824b0bb1 0xba41a483990262 0xac05c80b5011e 0xbcc001402b80fe) (w 0xea4053830307e6 0x3fc1bd4077802e 0x1d6437b843700e2 0xe342cd81f50e9a)))) (q (q (q (w 0x241c28b807710e6 0x32141cc83bb05ee 0x23c1f9802d0006 0x5e582802b002e) (w 0x5c28a810906fd 0x35bc0ce40178056 0x10dc220402b86d2 0x63c0cd402d89ce)) (q (w 0xc0203bc94f0332 0x1fc20b408f80fe 0x3e03f800e816b 0x2d02004c07f0011) (w 0x1fc56e40cf80fe 0x4c603f88248213 0x2d7a099c07f0a4d 0x1fc5ed413980fe))) (q (q (w 0x61603f884e827f 0x25a20c7c07f0e19 0x1fc5b8419180fe 0x66e03f866e8333) (w 0x35220dec07f1a69 0x1fc4e041bf80fe 0x96e03f8b3a8433 0x1832166c07f0e15)) (q (w 0x1fc0e642f380fe 0xbe603f8e3a839b 0x50217ec07f108d 0x1fc454414180fe) (w 0xc0603f84cc85ff 0x74a198c07f0781 0x1fc1d541d380fe 0xd6e03f85ca8683))))) (q (q (q (q (w 0x178a0f2c07f03c9 0x1fc069435d80fe 0xf603f803c81a7 0x7d202cc07f00b1) (w 0x85203fc3ff0862 0xdb609d8237037e 0xdce56a80171d61 0xe36555837b819e)) (q (w 0x17ac0d082790079 0x261a1ccc2290552 0xe8e17082e30026 0x13a40848aab0869) (w 0x16541d143a986e6 0x3a7c3ae43a387c2 0xb7c54443a38746 0xb7419243ab85c2))) (q (q (w 0xe2c392432585c2 0x1e842cc82e305ba 0xdc43d8438b8746 0xb74410879a8747) (w 0xb7441043bb85be 0x173c02d43c185be 0xdcc22482fe879b 0xbfe12585150522)) (q (w 0xf3e17082e30a7d 0x3f21d5c3ab0f61 0x1eb21e8c2e105ba 0x33341d54325864a) (w 0xe8a1d5c79b0f2e 0xeac3cb85c70a1a 0xeae26988d28747 0x1e941dd845f0f1d)))) (q (q (q (w 0x18a41fd43a38746 0x11ac32889bf005e 0xe8c07680eb01d2 0xeee1c587430196) (w 0x1c941ebc1a90bb9 0x21fc031805d0eea 0x32c1dd810f0d26 0x1ec21f4c38b0e86)) (q (w 0x33341b987971746 0x140c28387a50f42 0xe241b343ef8e4a 0x1a4c1f483ef0f1e) (w 0xeec43f8063021e 0xe2c3a182df05ba 0x1ae420180fc86cf 0x164c17082dd021a))) (q (q (w 0x1e6c1d183670f26 0x1dd415c872481fb 0xae61c5874300ba 0xb861d1859307a1) (w 0x37e40c783b90425 0x1d0c0e883a319b6 0x20843d2418f8716 0xb7c16e818f03a3)) (q (w 0x84e1e783a2831f 0x7f401f818f0f1d 0x90c46581c90426 0x100c3d686b9016e) (w 0x164c17083ff0802 0x63e1c587430746 0x1e3c3d88ccd03a1 0xb7c16e81fd0b8a))))))) (q (q (q (q (q (q (w 0x168c3d242e18746 0x1ec1ac43678782 0xfdc43f80cf00ea 0x79c00680950122) (w 0x32c16d84ab1a16 0xe2c3a183a3081a 0xb743c7836703a2 0x1e840c7879305be)) (q (w 0x84c2c487ad0b22 0xe8c3cd81c905c2 0xbcc04a865080f7 0x1eb403d80211486) (w 0x84c2c885890f42 0x32c1d181c905c2 0x1d0c3cd818f0f26 0x155c349407b8716))) (q (q (w 0x1743ba835d0e4a 0x1d0c0658217043e 0x164424340958716 0xb7404a87a103a3) (w 0x8740a183a305c6 0x2561c587430196 0xe8c17182dd03a1 0x84e00983a283a3)) (q (w 0x1e943d885b50eb9 0xb2c06e828b04fe 0xe2c3a1805d0eea 0x10fc14583e685b7) (w 0xf043d285b50f62 0x1d0c02e87750572 0x17fc3ae42dd8716 0xb6c2c487ad05ba)))) (q (q (q (w 0x7443d087250426 0x87c0a180950f1e 0x32c03d8217043a 0xe8c15c818f0f26) (w 0x1743ba80fd0db6 0x1ee3cd838b0e86 0x1c9428483ef0f1d 0x10fc1f38324812b)) (q (w 0x140c3d28ccd0f62 0x186402e87750e4a 0x1e4c1c587430c22 0x1e6c07e86db012a) (w 0x141c392409580f6 0x234c3ae418f80f6 0x254145827f0f62 0x3f436d818f0f42))) (q (q (w 0xe2c3a1805d0eea 0x22c203dc07b09fa 0x30ba04ac3730262 0x90430d40fd8a26) (w 0xa9400441318966 0x5ec0df8126831f 0x1ac08541d182fa 0x32406188ae8427)) (q (w 0x74455a821a8517 0x23a0e8c23902fa 0xa9627784cf075e 0x112c1fb83a7024d) (w 0x2ce17a80b50166 0x386c2e183ab0479 0x324093423d8026 0xae63d3817d047a))))) (q (q (q (q (w 0xb6e305860f1b41 0x5746258033023d 0x2f044a0815500c2 0x5bc43582db0062) (w 0x386c307899b02f6 0x664059842705ee 0x4c15c83fd07f6 0x1e9c0be8127062e)) (q (w 0xd42018c2f5047a 0x11746c981bb00c2 0xc402e81d103ba 0xae444583fb0672) (w 0x2cc11e8127062e 0x4c0bd817d05ea 0x1a8a018ce1b0f4e 0x324085806b0a7a))) (q (q (w 0x5bc1328097024e 0x1efc3d3899b02fa 0x183c4a58bef0f0e 0x4c70d82a5003a) (w 0x386c2a087a70062 0xce00981fa8063 0x18622283cb0431 0x2b9a035c4010afd)) (q (w 0x3a40068007021e 0x10e469e40b38182 0x7120aac2cf04aa 0x57641482c310ee) (w 0x19f20ccc2c30389 0xd5c25741d180ba 0xb4408a8e690ee2 0x5ac15d87670576)))) (q (q (q (w 0x93c081416b906a 0x1ac415f86b28433 0xafc3ab423d9506 0x1d9c4338a62849f) (w 0xaec3b689b30222 0x9960b5805d095e 0x99446983c7026d 0x5ac131829d095e)) (q (w 0x1cea09bc05d0432 0xe84217824f849e 0x4dc07c804b1896 0x21e411e816b04c6) (w 0x86402e829d022e 0x4dc0a2426380ba 0x17410c826300ba 0x4dc2f4824e826f))) (q (q (w 0x8f408b81ad053a 0x5ac02e84af06c2 0xe9409bc05d02a2 0x54605382ec828b) (w 0x5120b5c4691305 0x160c19d42199d3e 0xf7c065821b06ee 0x8f610c8145026e)) (q (w 0x18c03388970d15 0x4dc12f84af0c32 0x5f429081d10216 0x1cd411e872b060e) (w 0x3d41dc84af04be 0x40c10c8137028a 0x10f2033c13704be 0x19e0a280670422)))))) (q (q (q (q (q (w 0x13c426e863b0a8d 0x40c2ea829f02f6 0x5140338de1037e 0x8641dc813704be) (w 0x2dc4438b2e80cf 0x85410d873b014e 0xc1c0a2861500ce 0x97c39a823d0e56)) (q (w 0x19e2578219026e 0x135c48980f50565 0x19c0a2813704be 0x19c060823080cf) (w 0x2232033c219028a 0x1f1c39d81d1080a 0x57c2d78d331ac6 0x12c0f883d30612))) (q (q (w 0x175403380d5165e 0x51409b825f0206 0x57e1b6818e8207 0x19c06a804b050d) (w 0x1cb40818455026e 0x3d412f84af1662 0x1cd2081c137028a 0x4dc0a2825f1d3e)) (q (w 0x12c12f872b0206 0x1caa081c067026e 0x4dc033804b04be 0xd842ac84908097) (w 0x12c0818145095e 0x5440c7c13704be 0x101410c8735060e 0x2cbc02584af0c2a)))) (q (q (q (w 0x4dc12f806701aa 0x90411b800e82a3 0x97c0bc81510e76 0x3e0338145026e) (w 0x97c0078b310215 0x1562007c103026e 0x97c02584af06c2 0x90439d4151826e)) (q (w 0x5ec0c78a55080a 0x354597804b028a 0x3c0268b3100ce 0x864459813704be) (w 0x3e0818067028a 0x90439d840502a1 0x354597849514aa 0x251c025813704be))) (q (q (w 0x514081800f0bb6 0xcf41b5404d80ce 0x1340c685470216 0x176c13b8273041e) (w 0x3c24a80670c32 0x1cd41838103028a 0x12bc025813704be 0x4dc47481451d3e)) (q (w 0x1f3a025c05b001f 0xe24073404d8d02 0x74a033c1b7011a 0x6f44ee40d582d6) (w 0xc42d780e78012 0xf4c4f2814d1c36 0x32c1f085c303ba 0x19a2081c0131d72))))) (q (q (q (q (w 0x2f4209bc3a7087a 0x314c70d41458a2a 0x544061815682a3 0xd54148843d0cd2) (w 0x4de2e18013026e 0x54600786610d91 0x54408984190c01 0xfec137899b04f2)) (q (w 0x40c3a985c30192 0x386c5b08787026e 0x101c1374151801e 0x3c08187530b86) (w 0x23c27783c31022 0x2d843c38151062e 0x1e9c70d801d0132 0x386a04cc031026e))) (q (q (w 0xebc02c41378a82 0x144c0e1829109de 0x2e450486c880b3 0x20420a8c1030ea6) (w 0x54461385d10cea 0x75c31b82790f0e 0x1644cd886b1252 0x1d4c70d87a70252)) (q (w 0x7840e480310206 0x3c00981370132 0x1e1c4d4855e8063 0x9e413082970426) (w 0x2bd202cc00f1336 0x3aea081c8110206 0x156c1d8834d022a 0x1642a481030f0e)))) (q (q (q (w 0x7470d87a718da 0x4c09b80990392 0x4c1f08031000a 0x16642d82ce8063) (w 0x15d204cc20114c9 0x40e088885b0b52 0xffc638810f10b5 0x4dc2ab86a2826f)) (q (w 0x1d4c3f686c9044e 0x4de00787871336 0x4dc08681550dd5 0x4de1b083ff0fda) (w 0x266c0e4886b0409 0x1d4c2ed829304de 0xa520a8c00f02f6 0x144c2a8829100a6))) (q (q (w 0x141c025405382fa 0x3c4c4805a82af 0x5e653882ce82d7 0x19820c6c3d90fa1) (w 0x208c12b418f801e 0x266a0dbc76d100e 0x5820dec00f1b7e 0x12424441619736)) (q (w 0x113c3118e1b0e2a 0x4343f686a310b6 0x1c153811304ee 0x3c08a800d002a) (w 0x44c00781468093 0x12408a86410f0e 0x3122024c7530b36 0x16c75c811300ea)))))))) (q (q (q (q (q (q (q (w 0x266c00680071b7e 0x4340b04147801e 0x4c02d8829001e 0x1f443a9859b022a) (w 0x4340244161801e 0x26a40b087d10496 0x12608a87870226 0x17cc2ca84190b81)) (q (w 0x3ac400980ac82c3 0x1d4c0b080af0b82 0xaf42ab41bf801e 0x44c35181bf0832) (w 0x1244cd8161028e 0x3c08a87870ea6 0x216c25f87868093 0x3ac41ba8042828f))) (q (q (w 0x51e3f68007028e 0x5e20b0ca9d1025 0xada0bcc7ed10b6 0x77c6e481bf875a) (w 0x51c3e881791196 0x1f840068015000e 0x1fb408680af022a 0x1fb442d81890092)) (q (w 0xb3a024c10d0226 0x204402e885b08de 0x3a404888cb0fda 0x1c02480931252) (w 0x216c3f640af815e 0x16a0a3c04901d2 0x5e6007859b1d72 0x5e441483c501a1)))) (q (q (q (w 0x1702068c76d0fc2 0x190416783ff1276 0x24a43b680e1022a 0x3a43f68147000e) (w 0x2bc3a987d10092 0x51e16c832c81c3 0x6fc0a380d11025 0x1e1c32085eb1022)) (q (w 0x1bac00389290fc2 0x1fb407480e10ea6 0x4540078049015e 0x2be12588f08093) (w 0x180a068c24b14c9 0x1f44364810f035a 0x192c323830c81c3 0x10cc301807b0726))) (q (q (w 0x1a8c4cd850708c2 0xeb430886c90fee 0x3841b087d112ce 0x3c3f08049015e) (w 0x6f2070c7ed021e 0xadc05380f30c7a 0x1243f68313089a 0x1f8405787d1075a)) (q (w 0x17408f40e981c2 0x1243e883130446 0x38605780e101d2 0x2844074c21f0aad) (w 0x1a8c4cd88291486 0x384061878700de 0x20a20a3c00f00ba 0x3840618147030a))))) (q (q (q (q (w 0x43c4d440e1837a 0x89c2ff82a90dd6 0x12436480e10ea6 0x5820a3c787001e) (w 0x51c08886eb098e 0x1d4c05787e1039e 0x2be66f876d01c2 0x3c3f085cf0d0e)) (q (w 0x1bc4d485dc81c3 0x2794048887f00c6 0x1743c380af000e 0x1a8a0a3c00f1336) (w 0x290c1ae8a1101d2 0x1743c3899b028e 0x38622f800f01c2 0x1514074c00f0799))) (q (q (w 0x51e07087e1015e 0x3a20b0c0630bb9 0x2f1a074c7e1015e 0x1243f087ed0626) (w 0xdc4409805d0f0e 0x3843e880e90b26 0x1d4a0a3c1470a2e 0x3843e8814707b2)) (q (w 0x3c3f085cf015e 0x1fb4189805881c3 0x30c0c68752828f 0x173c05780e10182) (w 0x1f82070c00f0fc2 0x3a20bcc00f079a 0x2cc3a940e98bda 0x32ba070c0e101d2)))) (q (q (q (w 0x1fb40a38059096a 0x12406086eb0fc2 0x17b40bc40e181c2 0x38605780e10ea6) (w 0x16c0798595012d 0x3843b68031015e 0x9b40cf405b801e 0x50c00782cb04f2)) (q (w 0x8e4051804f043e 0x18c02d875303b6 0x1c061810b1336 0x3843b680f3015e) (w 0x6ec42d405b801e 0x76c33f82cf1026 0x1fb4070876d0fc2 0x25e024805b0626))) (q (q (w 0x51c0dd867f1025 0x25c0c08935054e 0x1fb402d87d10626 0x1f840068015000e) (w 0x126070876d0092 0x12a02dc00f1b0d 0xc404340979c36 0x3ae2043ce1b1d72)) (q (w 0x3c0ce40318062 0x386007819e8147 0x822074c00f0551 0x3c1654147801e) (w 0x606007820a82f3 0xe0a0c4c00f1439 0x3c515418d801e 0x67e007899a833b)))))) (q (q (q (q (q (w 0x3920ddc00f1d19 0x3c24e40e580f6 0x6fe0078390837b 0x3720e1c00f1b89) (w 0x3c05640dd801e 0x7460078ae8815b 0xa2203cc07b00f1 0x3c0fd407b801e)) (q (w 0x1de007807683a7 0xa8a015c00f0055 0x3c1ea41e1801e 0x7ee00786ca83e3) (w 0x19da102c00f0731 0x3c0194209801e 0x216c6388786801f 0x1522019c2a1052e))) (q (q (w 0x19fc40980330d0a 0x204c67e81888067 0x2f602e8481017a 0x87c02e8cfd02a1) (w 0x40c3df4151864e 0x80431081510a2e 0x38b447880bc8207 0x2f610085e50206)) (q (w 0x2f605e83ff0065 0x9cc08a838512cd 0x23541d882d505f2 0x17942df81671c5a) (w 0xffc16b85bb0402 0x12a05ec0bd0066 0x21ac0a3410399fa 0x54667e8753033e)))) (q (q (q (w 0x12a081c8230205 0x20cc16741678062 0x4543f680bd10b6 0x40a05ec7e10222) (w 0x7a601881e90636 0x40e01885b10205 0xdcc1648cfd0159 0xc8a105c03106c2)) (q (w 0x83e1fd820b07c2 0x82c10783150205 0x40e1fd83f7074e 0xfec08183e103d1) (w 0x6b408786ea8207 0xcc408842d02aa 0x1fb43f0810307fe 0x290c1af864883d3))) (q (q (w 0x397c01880ad0a86 0xcc0f483610592 0x1fb43f0810307fe 0xd541818c4e8063) (w 0x60420c81c907ea 0x21ac11382bd0d92 0x33f40cf882902a2 0x2f43c38201100e)) (q (w 0x1d4c0188017014e 0xce04c83610592 0xcc3df80bd026d 0x1efc28481668133) (w 0x40e0cf8e5f0066 0x16a4351810f0c59 0x10dc05c86c9044e 0x40c0fa88130fda))))) (q (q (q (q (w 0x1e1c3a9819f0132 0x1efc01887e1017a 0xc40658033003a 0xce079849a8063) (w 0xc2204cc2d902b1 0x174c44f40bd8402 0x4de2c686668207 0x16a073c5d501cd)) (q (w 0x174092405b8b16 0x3562e980d4824b 0x1420a8c5150af5 0x14040df40518a1e) (w 0x59e28b862482b3 0x290a0dfc3df0381 0x12a0e0c3730c52 0x151402541e98b26))) (q (q (w 0x342c11b89e88403 0x83e2b6804a8417 0x12a108c03f0095 0x4c0f042158a12) (w 0x13ac02a862e83c3 0x8661258055872e 0x28e051847f06d1 0x12a111c21f02f1)) (q (w 0x21b402542378582 0x8f64a7804a8473 0xa42120c9e30095 0x1df2127c465191e) (w 0x34cc0c3425f991e 0x4ac10180fc84c3 0x1aba07ec12705ca 0x3204335810d03a2)))) (q (q (q (w 0xa046ef848d0f5e 0x2c1c2e98707115e 0x17437d819f0a26 0xb9c09580fd0e8a) (w 0x5fa07ec6f9024e 0x49c17380fd0ad2 0x6f445140fd9d3e 0x98e06e866882ff)) (q (w 0x18c132c9710301 0x67c2cc87190296 0xd5437b81c904ce 0xba4095816f0a3a) (w 0x187c07e865d024e 0x164427e81f084db 0x9b607e865d04da 0x1ecc2aa80430f39))) (q (q (w 0x1740e486fb0a46 0xba409585b906aa 0x1be44cf82570df2 0x5bc30f84fd04da) (w 0x197409382e70256 0x45c3bb426d81fa 0x9ce0fe804a84df 0x19740cf850703c1)) (q (w 0x170c02541e181fa 0x19a434b826e850f 0x40e173812b0206 0x9240e4826704c9) (w 0x10dc2e384410ac2 0x18c0c58103115e 0x139c38487070e32 0xba40b7836113c2))))))) (w 0x147437b814b0b32 0xb9c136824b160e 0x19740f0812b024e 0x81c19f01fa))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,824258247879999602),(1,14362787926),(4,98967590600839),(7,136351656599662),(9,1007731),(11,14161666199),(12,139104395567159),(13,702640714291093592),(14,121510464962674),(15,139103053734002),(16,136903090692231),(17,1949810),(18,7896138809285666750528),(19,9298239982625782235183),(20,1040455772629557383),(21,4665464295146253210669426103672846),(22,8744319707969743495259),(24,1080982120619196528),(25,103366643572850),(26,128102769434758),(27,20272593142732166432758782630815809553),(28,102264984445063),(29,1035928528602734689),(30,139104395690160),(31,16711630971),(32,1117019165787209808),(33,9150666050926625734753),(36,16107331696),(37,8188248174),(38,1035945572240769113),(39,968376736503873600),(40,75264524642109967228846253),(41,9298240004066326438002),(42,9224457518178184413298),(43,1085494517682487497),(44,1080949679992873048),(45,4464575984431777832985),(46,1581239),(48,1135028616562311318),(51,5111697120722470868523078734504015),(52,1080963976597209142),(53,9298023770805032902720),(54,1121523315976560841),(59,69520835506133846121111594),(60,14315123814493904920648),(61,7084198304780598427662),(62,302093943761135739556973781039),(63,1139547602573566041),(65,118207634554976),(66,594280739692317511422292131887),(67,1080970023642554480),(68,100615448510550),(69,1121499123834839191),(70,9298086840444423774296),(71,116561924391106),(74,8523391175782854901954),(75,1135039055412461678),(76,1139531664957284466),(78,66497856869814173953056908),(79,138555109105784),(80,4462655056206179551408873255616652),(81,294662978610349518316584165390),(82,7600878266833005101073),(86,131956831371382),(87,131951261253743),(89,113261979869331),(90,977399330331181209),(93,8854986659412752998447),(94,1017931176080760946),(95,1121514517198987417),(98,1035946125621125267),(102,1080969473349582912),(103,1121515618656944322),(104,15503843442),(105,619045283207979944098961768562),(106,1139543212849643726),(107,75567051177358762083565682),(108,927847086019018816),(110,67078129066031),(112,495421800352890894),(114,14942272559708702466054),(115,76471457997162163891142791),(116,4362534960),(119,1134990675491348560),(120,1139547610090487922),(123,136351656632435),(124,139102583791803),(125,8855473096554242113623),(126,1040425531965784198),(127,14026547292),(128,8855365002463449587776),(129,770195809891303503),(131,1134990677236408344),(132,1139543211440177346),(140,105565599522880),(141,119309226369078),(142,950326597759229978),(144,68725987016733),(145,23757471843),(146,9150458859502760444038),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,76171514154702476680700019),(153,626473226929705890196754145474),(155,544983388365709337),(156,1121515617918664857),(158,8855121769050841554991),(159,8781618566815152193671),(160,98967590600871),(162,1139537163455144106),(163,531455546046595094),(168,9224389964183773855882),(169,100066833784966),(170,1080977166776860701),(171,67078128984111),(172,5313171252768103850022),(173,1135012671697158205),(174,74962256289190367457714223),(175,1121499123834781831),(176,55313890914666621824270383),(177,623997346519066709223116734636),(179,571993285735001815661434486886),(180,1121528812326723753),(181,8855274889790180163694),(182,12483256416),(185,14362820694),(186,1974386),(187,549502383840256055),(188,4362567736),(191,64682918420222607610462299),(192,531454995955236886),(194,1040449725315334286),(195,9224444017824461389992),(196,563014831990120539),(198,68727597850734),(199,35738154885145),(200,1085484072456282306),(201,75264524642109967430238414),(203,34760712756848120325087279),(204,549504033107746863),(205,121510599155912),(206,544988885588344857),(207,46),(210,864776896872423488),(214,131955220938833),(216,819738701508304919),(219,8855473096557060841584),(220,8855364976076176875535),(221,8855364976074700480550),(222,63229301317719),(223,5608328162948292468791),(224,8523364149783218503795),(225,53330676514864),(226,864758206584176687),(227,1116978477548396571),(229,64878904459323),(230,1085484072456175761),(232,66524816048153),(233,1116992771334234222),(234,75566202618106577855594610),(235,12617998475),(236,102816485367922),(238,102816619585650),(239,100617327632498),(240,770195809891303539),(241,6612357719400096767539256075337800),(242,9187564043223227007144),(243,837768498751094899),(244,67077927714903),(245,119309226336310),(247,9334921798841533825192),(248,7919788142),(249,1121515066619011186),(250,1139547609688113266),(251,1121520564311597170),(253,7718420567),(254,1695867),(255,127558852591730),(256,8855473100950812360814),(258,1139543204996587575),(259,4243142982560129671193),(260,67077927714871),(261,9187523502031762809013),(262,68725987041360),(263,1117019159613300846),(264,136901680873582),(265,84672462856327),(266,67078128787503),(268,1085481323408605298),(273,12415672380),(277,9298023806542314602512),(279,1135020364050161742),(280,1035930730914562195),(281,132506654826610),(282,100617461899411),(283,9298194954321929388150),(284,1117019165787373678),(285,9150512881256066572303),(286,1035941172181123119),(288,8486430117692401696826),(290,1126034061355532402),(293,2056306),(295,8523418129202843967543),(298,6510280784),(299,63229301415995),(300,62266763822889789303775296),(301,98967590625448),(302,9150580469337485869153),(303,58032682534039750116335671),(304,9224444004628845396136),(305,72540936247717697715879983),(308,131957033328807),(309,1139547610761625714),(310,1076454328984748166),(312,8486470663288825004182),(313,13892501614),(318,136353804116083),(322,76166901946219207275765785),(323,16845291630),(325,1135025313731919996),(326,7932942225992777425031),(327,75262495293066586417733690),(328,15504007282),(332,1135041810500321395),(333,1139535512979595432),(341,9298239990322766291008),(342,85768349900827),(343,1135009370343432208),(344,9150449853955188408377),(346,616566985867709923647262564411),(352,1135033563760001135),(354,132505043869835),(355,116562393710707),(356,102816619053134),(358,9187564043225039036569),(359,6510313560),(360,139104932995265),(361,102262836715616),(377,1040449725315334283),(381,963883580156223566),(382,9335174030109091315790),(383,1040449725315596402),(384,9335174016363585175666),(386,62128917250127),(389,69521167655616869062197363),(393,1080981568514555993),(400,963883583378350214),(405,71939646596776410226499790),(408,9187564033879190380738),(409,12483256440),(410,138548666654744),(411,118209782366265),(415,101167351947411),(416,1040450824625995890),(417,139104933027954),(419,69520835217887529735479318),(421,453131393155324245531144085521),(422,139104664330354),(423,545000433077911608),(425,74962256289195867029110840),(428,1121528813870227632),(429,1139543212446777532),(430,1040449725315334289),(431,118211795902578),(433,1121511768487010418),(434,139104396050640),(436,495439944778039310),(439,544971292194054161),(440,16980492402),(441,127008090284239),(442,9187559539076192723097),(443,8486344548204063932530),(445,9187518998432672481474),(454,9187564043225576104130),(455,117112149532786),(461,9298239979324428787770),(463,1134959887018057776),(468,5132068672589819325849695140986995),(471,1139534964968824946),(472,134704335839346),(473,6510313552),(474,1126032413162070221),(475,1116998268691046464),(476,15436898419),(478,9298280537014675341427),(479,7158178972147391709298),(481,1139547610761887858),(483,121503618965583),(489,842273746773524594),(491,55313890766023093901205518),(493,8486475169634681413782),(494,1035927976296177703),(496,1892466),(497,4612208499212188868637),(498,68725986951197),(501,74962256181087480773615663),(502,1121523864993980569),(504,1135020362305347662),(508,9150665977251427180591),(516,67078129041467),(517,1126024165952209010),(518,1040433780785995891),(521,968391028141899890),(526,139104060407996),(529,508960090313957393),(530,74962256293718162583183475),(532,1135044009322422387),(533,16912441440),(534,66526963761232),(541,53332488708176),(542,12550815883),(550,4243188036150737166358),(552,1121514518608420979),(553,517963990832963654),(555,463918595744325646),(556,9298275991626827169852),(559,1695858),(560,53332488708184),(561,69520097640877802478682227),(563,23757373539),(565,6863013045421294633075),(566,9335174021861613166706),(569,644071375254183978),(576,1139547609419292786),(578,941357883626102848),(580,1121520564580032626),(581,68727396483131),(583,1080990367291924544),(584,842273745968218226),(585,35738087718941),(587,69520097640877802478755955),(591,1121523315976364201),(592,549504033309073455),(596,8560329699376724770930),(600,66526963753040),(603,5050916750347257686224881667457176),(606,7600923335263932358715),(609,130855844044995),(616,130855776837774),(621,8855473096552094556231),(623,1071986469122949290),(624,4612194978517769265211),(630,1135044561695432818),(633,53332421509149),(636,702645112874147868),(637,837769594504372278),(645,126456320450662),(654,56524034345510701504708722),(656,139104396001450),(658,9298280536463375671411),(666,9150449851753615007760),(668,846779546565189746),(676,1139547609687883890),(677,1139547609419415666),(680,127007150391410),(683,35737886384145),(685,1139544860908855483),(687,35738154827823),(690,1139547611097399374),(691,126458199466099),(692,127007150415986),(693,139100771664029),(694,136354877857907),(695,1035941171979771982),(697,138550948356211),(700,9298276019117101285473),(702,8486186877130685997079),(703,1135012665723912256),(706,69521019991610429048668275),(707,74962293020529138156486770),(718,1035946124346056851),(719,9298280541962477576307),(720,9335169526510940274803),(722,118207097659507),(723,7785363769252576936051),(725,4464643554371925901368),(727,1139513522344271986),(731,75264192533143952200892568),(732,1126007121710071922),(744,1121512317907263602),(747,76171514199764863649734771),(750,55313890766023093968560142),(751,9150449805020545810496),(752,9297996736012726501434),(759,1135041810433212531),(760,13960339595),(761,16643973175),(764,62126769537071),(769,53332153073689),(771,842273196212314227),(779,66526963794007),(781,9298280537012527595635),(787,75564763627946491797192819),(788,119311172780147),(790,9298239962826452434991),(793,9187564047073933918377),(794,9224493557421100908658),(795,1139516821147566234),(799,15089887040847405711394),(801,1135043453593067613),(802,3187043),(803,3187015),(806,8855401038957050036310),(807,1121523315305160857),(809,562985691509022737),(811,53332220174353),(812,138548934877272),(814,1035908187906162790),(818,8855364996965891448886),(820,1080944184179867760),(822,15436013623),(825,5111786262684194396385729431355526),(828,9150287688078612643899),(831,68725987041368),(833,4464621029226963206169),(836,101713214709819),(844,569507428439228404984684601398),(850,119309226704950),(855,684627416971264024),(861,4612231017210728374301),(870,14831853648),(872,1121528813870252205),(878,9187564043226314096813),(880,74962293218737005958660296),(891,819735405792378934),(892,837749804301860922),(893,864771402066083904),(896,927821796849270862),(897,544971292731105297),(899,80273610948698),(900,80273610948704),(904,62128917250128),(945,1117010367815032890),(970,105562847576088),(975,74961887183172657987985472),(1005,463919145969901590),(1041,131956832059503),(1043,127008090284167),(1044,16108011631),(1046,35667370426252419142180911),(1048,1117019161626460249),(1049,1117024659184681049),(1050,1974459),(1052,837749804301860987),(1053,1121528813869990061),(1055,8855473062466563088465),(1056,102814740168732),(1060,137454927315139),(1066,2048241),(1068,118761685672083),(1069,1080949679992873053),(1070,8855301932278463569979),(1077,8855473083357954695207),(1078,136354878636151),(1079,127007553347719),(1082,136353804632183),(1083,136354878374007),(1087,118209782169742),(1088,563003284097818672),(1092,109962371203209),(1095,139104395665589),(1104,968374534997680271),(1107,16912957563),(1111,1134987379708313724),(1115,508942495712141337),(1117,1121528813870096557),(1120,1117010367546597430),(1123,1116998272918749241),(1125,1121496924475826326),(1134,475423986818706656885985697856),(1138,102814740168794),(1139,14430003350),(1144,2048111),(1147,136905372786883),(1152,62128917282833),(1157,7084369463005371957271),(1159,927847083804196911),(1164,972895731307700371),(1169,1116998272919207993),(1172,1080966725309087856),(1173,16912711773),(1181,517946946456313882),(1182,102265051635847),(1183,864792845160382608),(1185,1035927975893524519),(1187,1126002723596443802),(1191,126457662529583),(1198,126456051982432),(1201,1116976274834137143),(1202,563014832191553595),(1209,126458200187019),(1211,463901001410535438),(1214,62266837853083007162859654),(1216,9187527987483609186358),(1217,139104395952309),(1226,1085494518957400233),(1232,7084234324780115484736),(1234,139104396050608),(1237,1080943079768596527),(1238,107212048482320),(1239,113810661916807),(1242,972895730905194646),(1244,1040449725315760270),(1250,8486322008206566809616),(1252,1035941176275001488),(1254,1116998273120706712),(1258,1139543212044034234),(1265,1035941176476033082),(1266,1035928531555762310),(1277,1139548160517677269),(1278,126458199982199),(1280,8855378521515850530959),(1288,116010826260627),(1289,100616656593031),(1296,1071983718934585510),(1298,121510397894811),(1304,1121528813870252208),(1305,8486466157489234174016),(1306,138548934877277),(1310,16779190503),(1313,1040449725517127830),(1317,9335178532060927746253),(1321,139104395927753),(1327,9298023790046486437952),(1329,62128917282895),(1333,864788446711185552),(1338,138553901146214),(1344,563012082338586641),(1346,113809789468811),(1351,76171181910646609202823216),(1358,562999985160208413),(1362,1121530462130856089),(1366,8781695141208057626792),(1368,9335174029561080512725),(1378,1121530463808970968),(1380,62266395009596707683442736),(1387,13087727702),(1391,114363102503110),(1393,2048231),(1394,1121528814205984976),(1400,1121523315238314134),(1409,124806851911818),(1411,9224444017824461439114),(1415,702641815480746077),(1416,35666890743346460969328665),(1425,118210855911559),(1434,9039454100151123853394),(1435,9039926980311222476882),(1446,8855369480777396961392),(1450,1139543212379611305),(1456,1139516821147631786),(1457,1117024664419237999),(1459,72543150100227313032085551),(1466,113809789468807),(1471,139102986395821),(1485,2072807),(1486,1139547611097399465),(1489,119305401016411),(1493,2072814),(1501,968374534997622918),(1506,4353868498392762753046),(1507,563003285842886721),(1515,1117019165250478158),(1516,968376736503939206),(1522,117269494144196338226946082),(1526,1121528814205984944),(1528,139104597450972),(1529,126456051916854),(1531,842273196279382070),(1532,75566645394020188273590410),(1546,117112015798416),(1555,8486470663288824971398),(1562,118211392749703),(1572,102814606057614),(1576,1695931),(1577,2072783),(1584,127558852591782),(1592,53332488683585),(1593,864793943195304000),(1600,4612231017210325721117),(1602,121510397894802),(1603,85221144526906),(1606,510074822127205710385287487535),(1607,4243192539750297198647),(1618,1116976276981891161),(1620,136353804386393),(1621,1035941176878686272),(1625,126457662529626),(1626,6752183951195412414550),(1630,118207835955342),(1636,119311374590104),(1637,68723839295536),(1638,2072817),(1642,62126769504303),(1648,8855139796093801996316),(1649,1117019164310954048),(1650,4612231017210392829981),(1651,7896044216647773003834),(1654,103916131229846),(1659,9298194954321929101383),(1665,1139543212044009644),(1666,1121530463808970936),(1669,1121523862846480534),(1672,1035941176207663182),(1689,124806650757288),(1696,563012082338488349),(1701,544997681681326127),(1703,66524816007216),(1713,1121521114201645228),(1720,549472143847800858),(1722,139104597409980),(1724,517946396499173414),(1729,549472143847866394),(1736,1080969473349263407),(1739,4169428079254035619857),(1740,102264246067216),(1746,101712409403439),(1749,68723839295544),(1753,549472143847866410),(1755,563016478237351991),(1759,131955220668463),(1764,7158178974346951868550),(1772,7600923328665922953231),(1775,563012080190840879),(1780,1134986277444886544),(1781,995410430440046736),(1783,927827290380263451),(1788,1121528813870317752),(1789,6309281904905026920462),(1794,563016480385097815),(1795,4464621029226963279897),(1798,1135039059975954544),(1809,508960090314367005),(1823,126456051982451),(1838,102264782938136),(1841,102266796204086),(1852,9298275989428407902297),(1853,9298275991627162722397),(1854,1022435325195247754),(1856,9298122867041077305433),(1860,1135033564296872055),(1866,75264672153005564112576664),(1871,1892539),(1873,563012082338586703),(1875,1117024656970113136),(1876,1116971880411979792),(1878,1080990362393010288),(1883,113262180917326),(1884,131953878589552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc0b7847309a1 0x9b41258b070a3a 0x19740f0812b05ce 0x40c3c8819f01fa) (w 0x20e420440fd824e 0x14240cc41038df2 0xd640678ac48317 0x2fb401687588333)) (q (w 0x16dc2b08165173a 0x1d4c4c08ac51bf2 0x59671186d4805b 0x7c206bc41101ad) (w 0x7b412241c98b2a 0x6343b941e183f2 0x17cc025418d8ee2 0x9166df804a83db))) (q (q (w 0x72a124c16d0095 0xf740ac42658a06 0x6ee4a181ba84cf 0x9b61fd862907f9) (w 0x632137c66d0095 0xffc1b9418d82ee 0x1e2c672878c8513 0xb1a149c75b0db2)) (q (w 0xd7c1fa42958126 0x5e00b83f4853b 0x12a150c85913c9 0x89c0a342a3876e) (w 0xa9627783c2828f 0xda41ff830307f5 0x1dfc3bc8101060a 0xaa602484a1054f)))) (q (q (q (w 0x12a159c5630b55 0xa040c742b784fa 0x1d1c34c874a831f 0x46608c804a8573) (w 0x1e1215dc3330095 0x11343b242bd8fb6 0x3a546fc42bf8ece 0x191c03c42c39a0a)) (q (w 0x954229832903c6 0x2a41a34079859e 0x1d8c2f041e38572 0x3f427242b98eca) (w 0x1d9a163c01505ce 0x100400d42b98572 0x8be11787b68037 0xb2e3f281d10d81))) (q (q (w 0xea4529819b0129 0x174c274884906e6 0xa240b940958a1e 0x10c459a8bf08337) (w 0x4c3b3876308c2 0xa260b983ad08ca 0xd240ea856904c1 0x7561258291001a)) (q (w 0x23c18884ad03fd 0x7542c381df0816 0xed4276834106e6 0xa4412589950052) (w 0xdcc3b140298a1e 0xd2473e41d587fe 0x61621281851372 0x10040efc37302e5))))) (q (q (q (q (w 0x12c40b941ff87fe 0x6be0d780e884c3 0x74a16ac5cd0429 0x15cc02541d38ae6) (w 0x35628680d485b3 0x292a16dc3b90b41 0x72c3b342dd8ba6 0xb86250881085bf)) (q (w 0x12a171cb630095 0xcbc37042e990ee 0x23a176c4e906ca 0x46217bc0b5136a) (w 0x172440c42f999c6 0x25943c643078ee2 0xc3649f8df88613 0xd9409985770399))) (q (q (w 0x28c2099c4e90ba6 0xcac0288193061a 0x5ca028c4ab0a1e 0x8343b9419383d2) (w 0x9e42fc430d8eca 0xa9406781f48623 0xc6e71f804a862b 0x25740254323807e)) (q (w 0x33c2f783f6864b 0xf20ccc3590332 0x27542908d030306 0x60e20a859e807b) (w 0x4ce47b84ab0265 0xc9e1f185371539 0x59a194c51306e1 0x134423e83730822)))) (q (q (q (w 0x14043f641678a2e 0x158c3f2432b8f72 0x1b92196c53b0fce 0xe32197c7f31902) (w 0x5c17b433991ee 0x5e047830f016a 0x2d628a82dd075e 0xb1e0058011058d)) (q (w 0x66e16786170335 0x27144358a811019 0x2a7437442cf8296 0x77a17bc7df0ed6) (w 0x1b320efc11b0b26 0x6243b9430f835a 0x165416f41898b2a 0x323c19642df8656))) (q (q (w 0xcae0e780130b2a 0x1fe182807f0765 0x1d2a196cb9b1c7d 0x134219dc759041a) (w 0xbbc28a84c31402 0x2a7434d42ef85e2 0x2a743f042f18d52 0x73c17883951026)) (q (w 0x28d41d98ce10736 0xffc1b9883085e3 0x5cc65481be867b 0xd062288166837f) (w 0x44408b8c5305e1 0x314c54e87f2868f 0x1d9c37281cf0fb2 0x208a1a3c111068e)))))) (q (q (q (q (q (w 0xbc41a381c91736 0xd1c16f81170222 0x1bbc27c86828393 0x8a16fc6ab0dd2) (w 0x952178c5150392 0x45416f84f3194a 0xbc408b81ad0222 0x1a8c4198656868f)) (q (w 0x45408b83470f7e 0xc3c1e1434785e2 0x3c431084c5022e 0x1741788329068e) (w 0x39e2178c1c90496 0x12a187c25507ca 0xb7c1878395055e 0x204c4198120855f))) (q (q (w 0x44415781218dd6 0x17cc1788115022e 0xabe0e4824b15c6 0x13fc16f83e51019) (w 0xf8409084ff107e 0xabc08a81170222 0x48610882f10392 0x482157cae30cd9)) (q (w 0x72412582af11e2 0x67c13387b88243 0x92c02e8ae308be 0x72409081170fda) (w 0x11820e4cccd0243 0x15cc0c642678806 0x6360e4812102ea 0x20c4157c507033d)))) (q (q (q (w 0x7240c68659022a 0xfc137418d8222 0x1daa0c6c18d05bf 0xbdc40642f1855e) (w 0x73c088819f0a0e 0x6360c681c905e2 0xbea0e4c2850d9d 0x5d2033c08d00ce)) (q (w 0x1962046c121031a 0x11f40888115067a 0x28d41f08115037e 0x484088808d199a) (w 0x6cc16181e4831b 0x132c02b8bed05ae 0x2b8c19c8aad09aa 0x33340c684ab0a4a))) (q (q (w 0xf8408a850d00ba 0x260a02bc121011a 0x2d5401e8d3304ba 0x45c08a801905a2) (w 0x6602b8121011a 0x15c08b81150af1 0x3fc57240578032 0x2b8c5568a350996)) (q (w 0x6402b84ab0a4a 0x1434088808d07c2 0x32a200cc12100ba 0xab449d4057867a) (w 0xa0c28680230ece 0x1b943b38ccd0fe6 0x6609080190222 0x1f62046c2eb058d))))) (q (q (q (q (w 0x13ca090c7f1065e 0x174c42a8c530cca 0x38fc22f418d80ba 0x1d2c0c687590916) (w 0x44436a873f0e9a 0x122a0d9c01900ba 0x1d640d983e103be 0x1cfc3a6874b031a)) (q (w 0x6402e81110daa 0x6ce02e8bf2831b 0x6cc1b982670005 0x454359818d03d6) (w 0x1b543a6874b0872 0x29400c805d0222 0x1b543a6874b0872 0x6408b868d0222))) (q (q (w 0x95c39f401980ba 0x39409640a58ea2 0x4b633680ac81cb 0xaea0c6c2db0026) (w 0x6408c41b38cda 0x366208cc8230cda 0x1a0c72e81af0226 0x208c336804b0a16)) (q (w 0x46662981190452 0x9220d7c1af0d39 0x314c411866d0232 0x46475c804a8233) (w 0x46662988230cda 0x46462988230365 0x12c414e877a8233 0x12941b283810322)))) (q (q (q (w 0x42441684830606 0x1434046866d00aa 0x141c01e84650ba6 0x42600c87850296) (w 0x37641ff829d0399 0x6841c08977085a 0x28cc25289a506ca 0x23441684830606)) (q (w 0x52c28385d30a1a 0x1e2c3bf81090f0a 0x11940c6866d0032 0x42608c819f007a) (w 0x42608482050231 0x424405833302ad 0xc22084c19f0cda 0x643ad8787091e))) (q (q (w 0x335470641198cda 0x464114819f025a 0xc1c17141198212 0x466084866d0232) (w 0x9ba0c6c413002d 0x1d6c084878d0b92 0x643c282af0032 0x19c4091882c8367)) (q (w 0xdf431f8d790606 0x1bc0d181a704f6 0x1aa46a78179073a 0x20342ab814b0a0e) (w 0x19b43b9871b1006 0x55c3b541238452 0x19b40cf81231b6e 0x6cc08c850d0212))))))) (q (q (q (q (q (q (w 0x90208cc109114e 0x19b411b41238cda 0x48c6db81090232 0x42445381b30232) (w 0x48e0ab880c8233 0xda0a5cdab1031 0x44c35387e5038e 0x141408686ef1cf6)) (q (w 0xa0440587f10096 0x19b40a589631032 0x1e2c0848771060e 0x202c0ab80190232) (w 0x19b40848119060e 0xc52084c2df006f 0x89c103401d803a 0xdc01f812c8233))) (q (q (w 0x143416e82fc825b 0x14342e9808d06c2 0x64400b84b6811b 0x6406b80cf01a6) (w 0xe0421d40178b72 0x339c05482be81a7 0x1d9c10180030d6a 0x36cc0ca88808153)) (q (w 0x1fac40681cf0502 0x67c283876b0f0a 0xfc00c83b9011a 0x2360848037025a) (w 0x117a06bcce70cfd 0x278c0c4408d811a 0xee406a87670eca 0x1b7a084c08d025a)))) (q (q (q (w 0x1af20a5ca9d021a 0x52e0e7814b031e 0xbdc086818f0d8d 0x32cc160814b0a0a) (w 0x4240e7804b1956 0xfc336801901aa 0x4b41dc808d006e 0x92c42a812c806f)) (q (w 0x100403c4037806e 0x1e2c3bf877d011b 0x4262e681ec81ab 0x1db2096cb9b006d) (w 0x67c3b8875b1a96 0x9943c3414b8032 0x52c00c819f0be6 0x3a40cb81768313))) (q (q (w 0x3a60cf82290b9a 0x20420bbc1890296 0x67c2f9817701ba 0x1d6a0a5c14b0b9a) (w 0x15fa084c0190212 0x119412f4177812a 0x1ac00c875b007a 0x243c0ff81770006)) (q (w 0x67c101877f0212 0x6401b878b0296 0x1dc410281d280d7 0x52c2f981cb0406) (w 0xa243b2410980d6 0x5de3b0803d012a 0x7540bb82b30ee5 0x1dc415887670ec2))))) (q (q (q (q (w 0x323c3f241778032 0x8143e180950006 0x5dc035803d08ca 0x67c0a581090a12) (w 0x25610180370be6 0xdcc1ff8bc70fc9 0x332a0c4c5090f86 0xcaa0c7c64517ca)) (q (w 0x36ac110818f08ce 0x1fc440c81890006 0x25407487170ffe 0x17cc23e820302ee) (w 0x1424035814b006e 0x602035c19f0212 0xf8204ac0ab0292 0x1542035c03700d6))) (q (q (w 0xf8401b40ab97f2 0x360c0b880e481d3 0x89411080951b66 0x3743b640959b56) (w 0x93c3be40e5807e 0x42601b80190eb6 0x1dfa0a4c1c90fe5 0x394035414b8556)) (q (w 0x165404a40e58b2a 0x2d3204ac281039e 0x254001834100e6 0x1e1c02488130fc2) (w 0x824281870f0fee 0xdc101801901ca 0x396096806b007e 0x1ac01f819f048a)))) (q (q (q (w 0x193c14741718b2a 0xcc405481391bf2 0x1ac0b888f70672 0x10dc15a40a9806e) (w 0x193c12381e482ef 0x60647b81391bf2 0x6263bf88dd0ef9 0x1b0436286ad0129)) (q (w 0x6040a481890232 0xce419880a90006 0x4b401f82030032 0xdc035817111ee) (w 0x175c1fb4095833e 0x1f12054c4190172 0x1654035803f042a 0x46604a819f025a))) (q (q (w 0x37e40f282470b6d 0x19fc1c083ff0c66 0x12ac3bf877d041a 0xfc0c587608293) (w 0x1ee41f882b48303 0x5240c0804b0a12 0x80c00c80950232 0x1ac01f80370a26)) (q (w 0x67c0b8812d0b2a 0x396072819e812b 0x1d9a08cc20d0ec9 0x1b441c0812d061a) (w 0x25401b806b01ca 0x332c12787e68293 0x68400181490212 0x39441d83390dba)))))) (q (q (q (q (q (w 0x4b401b806b0406 0x36c12640e5812a 0x30541de82991a0a 0x12ac368883b036a) (w 0x80c00c80e502e2 0x4ec096803700d6 0x18d201bc095026a 0xdc074406b871e)) (q (w 0x1ac0a8808e806f 0x1522035c24b001a 0x2562fc8279078e 0x1d643a5843709c1) (w 0x1d0439f87530e9a 0x39662980370032 0x59a052c0370149 0x1d2a074c37b05ea))) (q (q (w 0x23a084c75902ee 0x33e0c180cf1232 0xa6401a809b01bd 0x2a9411a80b10c36) (w 0x71201ac2430272 0x6401b88771cc6 0x118a04dc19f1052 0x32c43f89e50122)) (q (w 0x1fac2c580ac8123 0x26c0fe80430fe2 0x31c61a82388163 0x26c0fe88290162) (w 0x1d4428382e88137 0x398a058c19f006e 0x8a058c0b1006e 0x1faa06fc5110ada)))) (q (q (q (w 0x9cc283880b0076 0x2c404d819f01be 0x37e0638c348077 0x141c06f83810081) (w 0xec058819f04e6 0x1f7c5e3880c8083 0x1004020837d05da 0x9cc283880b0fd6)) (q (w 0x5cc0398511033e 0x1c00280df004a 0x21b404d803b0162 0x1601d80b101be) (w 0x643a08e630941 0x21d2012c19f006e 0x9401dc1df05fe 0x9600280370ea6))) (q (q (w 0x7fc066810f0349 0x1400c877f0336 0x26e41c082608083 0x19a41a485f100e2) (w 0x67c0258503015e 0x67c20680bb000a 0x10401281fd000a 0x26e1f080048083)) (q (w 0x6402082e10f15 0x10604d81fd033e 0x6ac0c280cb02c1 0x18441db8ea704fa) (w 0x64012809b0082 0x2fc2012c005033e 0x1d64218803d166e 0x1d2c33f8461075a))))) (q (q (q (q (w 0x13ec08d837302e6 0xdc3ab800503fe 0x1d2c5e387588083 0x1d040208291007a) (w 0x1d5c00281ff0032 0xdc3a6803b006e 0x15fa01dc025000a 0x140ff8ccd0032)) (q (w 0x17c676809c8083 0x18408f89cd04a2 0x6440a78adf01b6 0x7042d38a110126) (w 0x290c1e482f306ba 0xc641b980cb11ce 0x17e0028ccd0032 0x4346f4836f0d9d))) (q (q (w 0x1f9c230892b021e 0x140ff8ccd033e 0x1b8a030c0250082 0x1aec70282cb021a) (w 0xae40b980610502 0xec0208ccd00be 0x7443614041804a 0x4843f98281021a)) (q (w 0xae400c80410efe 0xec0128ccd00be 0x15c08686788083 0x1fc432183ad08c2) (w 0x5cc15c80410fca 0x94666847d00be 0xa2020c0050076 0xec0208005199a)))) (q (q (q (w 0x377c3ac4005804a 0x20a41088004804b 0xee28181928053 0x95a020c15b0bf1) (w 0xc8c00240578a0e 0xa82030c82900bf 0x2445e3849707fe 0x1e143ef880d0196)) (q (w 0xa42c885670fd6 0x64030802118a6 0x943a94029800a 0x117a012c0370e7e) (w 0x32409f40298052 0x12142f8406180e6 0x8400c878d0df6 0xe0408c4093800a))) (q (q (w 0x26e3b986f90be2 0x11844d581130625 0x1f8440984371102 0xd2403889b901ba) (w 0xfc049809b04c6 0x2e6c0cf80270042 0x64014800501ca 0x1c60a1807a804f)) (q (w 0x67c01380dd0091 0x122013c005007e 0x9b403185a700e2 0x32c074835d1486) (w 0x18442c981730632 0xbbc0148019004e 0x19ca013c00501ca 0x127c036818700d6)))))))) (q (q (q (q (q (q (q (w 0x9c148824b03ee 0xbbc07280211736 0x9e0148517000a 0x862014c0cb1485) (w 0xd842b282fd0236 0x1ae01b8745000a 0x1b63a889fd02ad 0xdc3a8850700bd)) (q (w 0x15400b405f833e 0x424036805f0496 0x144401f819f00d6 0x1cfc00c8741000a) (w 0x9c01b874d006e 0x16145d183f6802f 0x8401383390196 0x268202ac005002e))) (q (q (w 0x141c3c28461059a 0x10dc02a8173037a 0x67c00c878d0efa 0x144400b802318a6) (w 0x137a02ac005004e 0xe5c0b4852f14d6 0x1bc067834509d6 0x32c56b809108c6)) (q (w 0x8400c83df0672 0x14288802318a6 0x1444011819300bf 0x1401f8027002e) (w 0x134089803480d7 0x1f7c198843708c2 0x1ac28387a30cba 0xfc0cf89730246)))) (q (q (q (w 0x5cc2c98c530042 0x144400b802300be 0x1d9201ac005004e 0x1e2026c77301ae) (w 0xd8440187e71d02 0x1a6a035c47d0b26 0x5dc495810f0ca6 0xb34026806b056a)) (q (w 0x314c0cf8055006a 0x5c011805f02e6 0xd600280270a22 0x1a72026c0570fd5) (w 0x15638482c50ca6 0x30468586890c35 0x1fcc02684ab00aa 0x8c01a87670efe))) (q (q (w 0x14440cf801918a6 0x1400b8021004e 0x5e2b380dc800b 0x643bb80050039) (w 0x1d8444087c48047 0xd600281b6804f 0xdc27d832d01b9 0x1d043a981ab151e)) (q (w 0x13601b819f0032 0x4c02ac0dd033d 0x2e6c440881880af 0xedc2b681ab0ee2) (w 0x67c00c80570b12 0x14122819e80af 0x1ae02b805f807e 0x1df400c800504b1))))) (q (q (q (q (w 0x643c28b9b0f1a 0x21fa035c06b0b22 0x369410b406d82c2 0x9b4134820b03ce) (w 0xcfa038c0cb08d6 0x36fc038806d1b4a 0x1b60d580cb000a 0x1aa020c0190081)) (q (w 0x1340cf805700da 0x67c009824480af 0x15c0b98593000a 0x22846c885dc80af) (w 0x1b22035c0cb00c6 0x43c089885d033a 0x3a9c0e5406d8f0e 0x143b6819f1b7e))) (q (q (w 0x15c01a407180ae 0x11c07f8080806b 0x2284087887f10b6 0x1243c381a11356) (w 0x1e60dc85dc808f 0x21742af407b9b7e 0x2224023807b021e 0x19a4136826907da)) (q (w 0x11ac01a840d15e2 0x643c3819f0196 0x15c00280490eda 0x5aa01ac04d00e2) (w 0x146df81730b26 0xd602b819f006a 0x1ee46df834b0d39 0x1b92023c7ed0356)))) (q (q (q (w 0x43c023404d8926 0x143b380cb009a 0x1dfc0d580370e9a 0x67c01a87ed0032) (w 0xd43f682d30076 0x1fc0a54035833e 0x140808779006a 0x2543ac403b8032)) (q (w 0x6ac731815d1102 0x643a0873f0e8e 0xbe2023c005006e 0x1360028dbf0032) (w 0xffc10f83db0435 0x39743888cd51426 0x142c19983871c0e 0x21fa02bc0051d6e))) (q (q (w 0x28c031823b0072 0x2f5c1c3807d1016 0x1340d5805700aa 0x11c0658dbf0086) (w 0xe6002819f006a 0x1400c80230295 0x9a011c039006a 0x43c115834b000a)) (q (w 0x8c0d5801d0082 0x11c0658ad70072 0x36fc01a801907be 0x2302011c005033e) (w 0x199412a8025012a 0xdc00c87410e8e 0x8c0cf8035000a 0x6408085de804b)))))) (q (q (q (q (q (w 0x6b43884027800a 0x1f0c1f584010226 0x32a4089823a8073 0x31c2ee82550802) (w 0x9c01c83870356 0x140cf8dbf0086 0x96012802302e6 0x165c06e40278076)) (q (w 0xe601f80050f7a 0x1daa01dc0050489 0xec2cb8e891996 0x9c0d58039012a) (w 0x8c0b98025007e 0xf82011c19f006a 0x1e2011c023006a 0x643c3806d1b22))) (q (q (w 0x31c0028dbf0eda 0x1d4c02180370ea6 0x8c408819f006e 0x2202012c03507c2) (w 0x1db400c87871b22 0x309a013c19f0046 0x21fc071893d023a 0x9c08788a10dd6)) (q (w 0xfc02487e1086e 0x9400e88130196 0xd43d380370ea6 0x804011876d000a) (w 0x140cf8dbf0046 0xd41f08025007e 0x162c0b680ac8047 0x9601187eb0fe2)))) (q (q (q (w 0x1e743b3801d073d 0x67c0d58035000a 0x64011877f0fda 0x17c0124027804a) (w 0x165c0138172804b 0xf8401187eb004a 0xbc2354023806a 0x32c062826d0616)) (q (w 0xb62012c567000a 0x15b41dc8023007a 0x9e0cf8005129e 0x1cfc3a380f705a9) (w 0xbe0cf8005006e 0x643bf8a5f0525 0x2e6c40c40359736 0x1dc43f286ef064e))) (q (q (w 0x6540e140398b12 0x1d846f784bd1ae2 0xd401c81f10a12 0x4c0cf80050032) (w 0x116201ac027021e 0x1dfc372827f1736 0x6408780350ece 0x641514027804e)) (q (w 0x32c1eb40358026 0x162413e8ea90476 0x67c002803503e2 0x1f12017c027005e) (w 0x14246668761191a 0x1400c802f121e 0xbe013819f0046 0x6a46658ccd0fe5))))) (q (q (q (q (w 0xbc3b3877f0d3a 0x8c00c819f004e 0x1d1c28480a4804f 0xbe0cf8037000a) (w 0x28841ad80a90641 0x54c36888bb18c2 0x12ac002864f03ca 0x37e456281f90a1e)) (q (w 0xd601180370236 0x11f401a802d0e95 0xfc28c8019005e 0x46c01180270e9a) (w 0xe24015402d806e 0x1a3418180650352 0x43c41380c907f6 0x1d3400c874102e6))) (q (q (w 0x143a385090236 0x142401681e9006e 0xfc00280370e8e 0x282015c19f004e) (w 0x1b4445d8c151bd6 0x42c685804503ca 0x3ac2558af1029e 0x32c5dd846308d6)) (q (w 0x140598023021e 0xd6002823c805b 0xb401f81730b26 0x305420f83bc8073) (w 0x132c5cd8ae50852 0x12ac51e810f00a2 0x64086802d0072 0x1401580270046)))) (q (q (q (w 0x94025402d833e 0xac016840d129e 0x9c01f8005033e 0xb610880268057) (w 0x9c01f8035033d 0x37e2012c02f004a 0x46c36a827f0446 0xdc00c87410e7e)) (q (w 0x6408f402f8046 0x1edc0bb87b8806b 0x14245cd87610f8a 0x1400c802d121e) (w 0x8c013819f004a 0x4c40da81e48033 0x32c68581330332 0x12ac00c859302e6))) (q (q (w 0xac012802f0046 0x5cc05f8035004e 0x9c01780190b26 0x8a00cc0250056) (w 0x40a00cc01902ea 0x1e443d185970a0a 0x545dd8173000a 0x643a2800b0022)) (q (w 0x8540cf4025806e 0x163400288390f22 0x8c01288f70f5e 0x540058bbb02e6) (w 0xdc00c87450022 0x1200cc253000b 0x176c002402383b2 0x9e0bd8004804b))))))) (q (q (q (q (q (q (w 0x12015c17d0009 0x3b4002402d81ea 0xd60798004805f 0x1201bc2750009) (w 0x9dc00240398baa 0xf60ee80048077 0x1201fc2970009 0xa7c002404183b6)) (q (w 0x11e4728004808b 0x12026c3bf0009 0x2dfc002405187a6 0x15e5fb800480ab) (w 0x1202fc2330009 0x3144002406d88da 0x1e6244800480e3 0x321a03dc6370009))) (q (q (w 0x31cc00240198032 0x1fe624800480fb 0x12040c9470009 0xd8c002409197b2) (w 0x25629c80048127 0x1204dcb610009 0x3a7c002409d906a 0x28e2ce80048143)) (q (w 0x12052c2310009 0x24a400240a99082 0x2c621e8004815b 0x12059c55b0009) (w 0x15ac00240bb851a 0x3063038004817f 0x12062c1d70009 0xa6c00240cd8592)))) (q (q (q (w 0x22e0458004819f 0x1206bc4910009 0x7bc00240db8c4e 0x38e1bb800481bf) (w 0x1205ec0bd0009 0x13c00240e581f2 0x3a62d78004809f 0x12075cdc90009)) (q (w 0x39c00240ed82be 0x14e029800481cf 0x12018c0310009 0x199419d40058066) (w 0x55418286de8067 0xfdc558829481e7 0x3de009831a81eb 0x1d1a07cc40303c5))) (q (q (w 0xb3c1ee410394c6 0x9c0a041099286 0x87401d8081029e 0x1fc2040c025042e) (w 0x8f40cf4119827a 0x486250819e823b 0x48e02e879f0efd 0x36a096c0a11051)) (q (w 0x3241094131824e 0x4d618f826c8267 0x30c08580630551 0x4ec09981308277) (w 0x4f671f819f0182 0x1f405688b70d5d 0x15e01a802d00ae 0x3cc36188b70efd))))) (q (q (q (q (w 0x1f402c87ec80fb 0x32407a83ff0d4a 0x4f4089805780ae 0x4c01c819f0006) (w 0x35d202cc10f0142 0x3b42d9804509e2 0x21fc04880bb01ea 0x11605180cb1142)) (q (w 0x11400bc0170fa1 0x4c0cf80a100b2 0x11c27980a8808b 0x32413640598032) (w 0x1f601a8059063e 0x24671f813b01b5 0x15c064841901e9 0x5bc05f809100b2))) (q (q (w 0x364401c800300ee 0x16940934039835a 0x21fc08f80bf0056 0x47a02bc9c906ea) (w 0x5c1ba8057005e 0x4c02280a10072 0x242c5e24017833e 0xf7c3bf8a330d6e)) (q (w 0x5e0fd80168073 0x11606d816f00ed 0x9403a8cbd0261 0x4c09d40578182) (w 0x1d647408b1080b3 0x171408387f319ee 0x1284048c0031c7e 0x44c02c80030072)))) (q (q (q (w 0x12a01cce3f0092 0x4c408981330122 0x67c01280c10072 0xe60508e3f002e) (w 0x1c043348ea30e11 0x25f202cc707115e 0x5bc06d803b001a 0xe46c880a100ee)) (q (w 0x28471f8287033e 0xa1c6c8804480ef 0x38fc01c8077000e 0x1c0201cc19f0142) (w 0x2a405688af1a82 0x6601a802d0032 0x1d34332807d1c7d 0x12c2c985950006))) (q (q (w 0x12201cc0390026 0x32c2ee806b0356 0xa9c3c3404580c6 0x32c43f8063008a) (w 0x28c035887e80ef 0x164405085670f0a 0x1ae01c819f03e2 0x32d409a864d0f91)) (q (w 0x1faa03ec5930112 0x1f42b78ead14c6 0x4c025892b0b22 0x1ac016802f006a) (w 0x36a00bc0170072 0xdfc251802509b2 0x1c18e89af00e6 0x46c1b940398a2e)))))) (q (q (q (q (q (w 0x7c42c985950006 0x694480406b802e 0x1ae03580f680e7 0x2eec07580810145) (w 0x1f601080cb150a 0x1a42044cc53002d 0x15fc54084030f2a 0x1e1c3c6877f0efa)) (q (w 0x7f409040918ef6 0x19fc05b83128147 0x19a440987e1150a 0x24405180490fda) (w 0x159a024c02100fa 0x1f404480490142 0x5fa024c06b002e 0xb401a80471776))) (q (q (w 0x5c03580210092 0xe40608668802f 0x28d4069886e8073 0xe401780ad0fc2) (w 0x22c058403998a6 0x8413180ad150a 0x2bc41487ed0072 0x182c30885031b7e)) (q (w 0x1fa00bc19f002e 0x36006811300ea 0x352007c017001d 0x1dec23e8401060a) (w 0x1e1c091877f0f16 0x5c02783b70f02 0x1dc15b4021801e 0x3c00b819f0073)))) (q (q (q (w 0x11443f40478026 0x840518046808b 0x18a402080808093 0x9f401483730196) (w 0x11f404640298ada 0x20443f087d10086 0x12402287f70fda 0x8402383610052)) (q (w 0x860078017033e 0x31c5ba80130071 0x3c00b819f0042 0xd409a820e8043) (w 0x4c15b80c70026 0x3c0168035024a 0x3e09680170042 0x1d3436183dd028d))) (q (q (w 0x3e04e800e802f 0x8601280c10261 0x1c0648b2304d9 0x32401a81348053) (w 0x17408b80568073 0x45c03380fa8083 0x17400180e50222 0x104050809d001e)) (q (w 0x3c02e8021001a 0x1fb40ac87b8801b 0x24ac03483b30212 0xa40064021835a) (w 0xf7403280e08053 0x253c03387b90d3a 0x44406d816f0142 0xc0728007004a))))) (q (q (q (q (w 0x45c08a805d0052 0x1e007819f001a 0x49c04d809d0031 0xd4016800f0252) (w 0x4c08e400d800e 0x17400380391c7e 0x1b02003c00f001a 0x253c0de87d901f2)) (q (w 0xc08a80a10b26 0x3c02e819f000e 0x365c3c3400780e2 0x363bc87850d22) (w 0x24c2678a25006d 0x33c1268d750046 0x92c2a5848103ea 0xf82007c0f10686))) (q (q (w 0x1c0ba4013800e 0x8e66a80308033 0xaaa012cac90f71 0xa60038175003a) (w 0x15fc66683e106a5 0x1dfc3c5840f000e 0xa449180378d6e 0x180c3bf40298efe)) (q (w 0x17c15e40398d6e 0x1de400380390202 0xa400184031216 0x25da014c6b70efe) (w 0x38a01ccd911bb2 0x1b45cd8d631606 0x1c01e80b101d2 0x1dfc01482ab0083)))) (q (q (q (w 0xda022c00702ea 0xf40658217043e 0xde02280070052 0x9441a9888f0afd) (w 0x14410b814d043e 0x2f41488b030246 0xa401e80b1006e 0x1143c5840f000e)) (q (w 0xa2a014c6b70efe 0x32404187071d46 0xc4406240378186 0x18c6fd4037806e) (w 0x92c0cf810b0076 0x298c215403b800e 0xbc495804b008b 0x174401d40479b7e))) (q (q (w 0xc40d58dbf04e2 0x1c009819f0052 0x13e531895c8093 0x12401780471256) (w 0xc4014819f006e 0x940038013003a 0x67c01480310356 0x2fc2234025800e)) (q (w 0x134c66489fb0786 0x1884078800f098a 0x12cc254400f8496 0x9c0b1825b05ea) (w 0xa4403c85130496 0x144c14880530156 0xe1c07740278496 0x5e0cf8029002e))))))))) (q (q (q (q (q (q (w 0xe1c01984570af9 0x29c08580630362 0x67c6df8097002e 0x5c0238096802f) (w 0x3c01389fd16ce 0x36fc00380250006 0x1c011400f833e 0x3c491819f0052)) (q (w 0x136c09b8810802f 0x67c66a87530d92 0x3c49180290026 0x3e00c80170006) (w 0x1b0c3f8805b0fd5 0x67c19b8022802f 0x17f2011c007007a 0x7e40f084cf190a))) (q (q (w 0x53412880e7019e 0x10c0288217014a 0x8c05e81191606 0x2c407480410142) (w 0xf4014824b033e 0x18b2012c007001e 0x35c10b802f043e 0x94003803d033e)) (q (w 0x2c0a012c029001e 0x8c05e80250162 0x1c007803d0052 0x1c068400f8032) (w 0x9606e80308047 0x3e003845f001d 0x29d419a805b013d 0x24ac02240278006)))) (q (q (q (w 0x44400e8031045e 0x5d412586210a2a 0x21a014c00f000e 0x394117892b008a) (w 0x44428a81750052 0x3c003824b0c42 0x4141d883fc8053 0x1ec04d812f062e)) (q (w 0x13241a680df011e 0x2cc04c805509de 0x7c002841d018a 0x1c0078bab007e) (w 0x8b4207834e800b 0x27c19a842b094e 0x5d4043800514ea 0x4c304800f000e))) (q (q (w 0x39401340058052 0x1740cf8013000a 0x3442002c029001e 0xc4495804b009e) (w 0x14088805d003a 0x13f40ba80710142 0x1c125800f0c42 0x39408b8020803f)) (q (w 0x2840388175003e 0x1c088805d033e 0x5d4012401f801e 0x17cc0028007033e) (w 0x8c1224021803e 0x14003819f00be 0x5a002c01f0be6 0xc65480050cb2))))) (q (q (q (q (w 0x67c00f802101ca 0x16007811100ba 0x5d43a980710205 0x44436a874b0872) (w 0x3c002805d000e 0x14007805d0e9a 0x33c278826a800b 0x1c0f984810602)) (q (w 0x3e00380f1000a 0x44c0068c7101f5 0x4e400182a50862 0x1c4007801d07fe) (w 0x1c0098005033e 0x3e0898004801b 0x5e3a080390f09 0x1a9a00ec8c7035d))) (q (q (w 0x7e37787e50846 0x6ec6a581650e8d 0x434018801d003e 0x4c00b8005000e) (w 0x6c00f4017833e 0x3400b800301f6 0x1200dc013001e 0x6c042401d821a)) (q (w 0x3c0d680170006 0x740068013033e 0x1e1c0398690802f 0xd401d401b8efe) (w 0x514015804d0256 0x2e405a8061031a 0x8628a8005000e 0x335200fc4b1003d)))) (q (q (q (w 0x7e00f83950a6a 0xc00f83f90e99 0x364400e801b0042 0x67c414800d001e) (w 0x2042001c0170026 0xc3a986a30e06 0x340cf800f0036 0x10ac1924003803a)) (q (w 0x14086892b0766 0x6b400980031052 0x64003845f001e 0x9e40bc80d88007) (w 0x44c07480951256 0x87c11f81250012 0xd84016802f006a 0x35c10b88cb0002))) (q (q (w 0xc01e80b7019a 0x12000c005000e 0x2c000c001022a 0x1617280008007) (w 0x2003c0110001 0xb9c0004009802a 0xc00480fc8017 0x2fc587400d800e)) (q (w 0x1e741c383b300b2 0x1c00687910cd2 0x27400080090006 0x2c3c05f87b2801f) (w 0xde458780fe8023 0x1c3ce806f021e 0x1400780090006 0xeca002c0010016)))))) (q (w 0x1e743cc820d0022 0x240018007001a 0x14443d340078002 0x1c1c083950986) (w 0x3c3ce8005135a 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h87 h95 h109 h111 h112 h117 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4150,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1337,Z2229,(R u63 Z3233 63)⟩,⟨Z402,Z1504,(R Z2615 u179 179),Z3866⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),(R u63 Z2814 63),Z3994⟩,⟨(R u18 Z1082 18),Z2011,Z3013,Z4071⟩⟩,⟨⟨(R u65 Z117 65),Z1395,(R Z2275 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R Z509 u66 66),Z1536,(R Z2645 u123 123),Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),Z1794,Z2892,(R Z4018 u87 87)⟩,⟨Z1182,Z2056,Z3074,Z4091⟩⟩,⟨⟨(R u1 Z206 1),Z1429,Z2374,Z3422⟩,⟨(R u79 Z550 79),(R Z1574 u15 15),Z2697,(R Z3930 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,Z2943,Z4035⟩,⟨(R Z1230 u87 87),Z2117,(R Z3123 u128 128),Z4111⟩⟩,⟨⟨(R Z298 u66 66),Z1479,(R (R Z2460 u16 16) u176 176),Z3663⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u117 Z2750 117),Z3950⟩,⟨(R u82 Z999 82),Z1958,Z2965,Z4053⟩,⟨Z1280,Z2173,(R Z3200 u190 190),(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1366 u155 155),Z2236,(R u63 Z3237 63)⟩,⟨(R u65 Z440 65),Z1515,Z2621,Z3899⟩,⟨(R u80 (R u79 Z755 79) 80),Z1764,(R u63 Z2826 63),(R Z4000 u112 112)⟩,⟨(R u82 Z1113 82),Z2020,(R u63 Z3019 63),Z4076⟩⟩,⟨⟨(R u65 Z127 65),Z1401,(R Z2297 u173 173),(R u63 Z3268 63)⟩,⟨Z522,Z1542,Z2656,Z3917⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),Z2904,(R Z4022 u87 87)⟩,⟨Z1190,Z2064,(R Z3093 u188 188),Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1438,(R (R Z2378 u109 109) u112 112),Z3496⟩,⟨(R u79 Z556 79),(R Z1628 u160 160),(R u117 Z2730 117),Z3936⟩,⟨Z934,(R u117 Z1894 117),Z2947,Z4039⟩,⟨Z1235,(R u98 Z2145 98),(R u63 Z3128 63),(R Z4115 u112 112)⟩⟩,⟨⟨Z330,Z1491,(R Z2513 u53 53),Z3756⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1694 65) 98),(R u117 Z2781 117),Z3955⟩,⟨(R u82 Z1010 82),(R Z1983 u167 167),Z2990,Z4058⟩,⟨Z1288,(R Z2195 u171 171),Z3210,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1381,Z2252,(R u63 Z3241 63)⟩,⟨(R u65 Z449 65),Z1527,Z2630,Z3903⟩,⟨(R u80 (R u79 Z806 79) 80),Z1778,(R u127 Z2840 127),Z4010⟩,⟨Z1126,Z2028,(R u63 Z3029 63),Z4080⟩⟩,⟨⟨Z139,Z1414,Z2329,(R u63 Z3272 63)⟩,⟨Z541,Z1551,Z2681,(R Z3922 u87 87)⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R Z2910 u128 128),(R Z4026 u87 87)⟩,⟨Z1222,Z2088,Z3112,Z4101⟩⟩,⟨⟨(R u65 Z237 65),Z1446,(R u63 Z2390 63),Z3613⟩,⟨Z565,Z1643,(R u117 Z2736 117),Z3942⟩,⟨Z963,(R u98 Z1936 98),Z2957,Z4044⟩,⟨Z1262,(R u98 Z2154 98),(R u127 Z3151 127),Z4120⟩⟩,⟨⟨(R u79 Z341 79),(R Z1496 u95 95),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z652,(R u98 Z1731 98),(R u117 Z2788 117),Z3960⟩,⟨Z1025,Z1991,Z2995,Z4063⟩,⟨(R u82 Z1322 82),Z2205,Z3222,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1391 u123 123),Z2259,(R u63 Z3245 63)⟩,⟨Z486,Z1532,(R Z2641 u123 123),Z3907⟩,⟨(R u80 Z814 80),Z1789,Z2859,Z4014⟩,⟨(R Z1151 u151 151),Z2041,(R u63 Z3036 63),(R Z4084 u109 109)⟩⟩,⟨⟨(R Z193 u66 66),Z1425,Z2333,Z3318⟩,⟨(R u79 Z545 79),(R u63 Z1562 63),Z2691,Z3926⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R Z2933 u185 185),(R Z4031 u87 87)⟩,⟨Z1226,Z2106,(R (R Z3119 u123 123) u128 128),(R Z4105 u112 112)⟩⟩,⟨⟨Z287,(R Z1469 u157 157),(R Z2456 u176 176),Z3639⟩,⟨(R u80 Z604 80),(R (R Z1654 u95 95) u128 128),(R u117 Z2745 117),Z3946⟩,⟨(R Z969 u87 87),(R u98 Z1943 98),(R Z2961 u123 123),Z4049⟩,⟨Z1268,(R u98 Z2161 98),(R u127 Z3163 127),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1500,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1737 98),Z2795,Z3986⟩,⟨Z1057,(R Z2006 u111 111),Z3004,Z4067⟩,⟨(R u82 Z1329 82),(R Z2220 u123 123),(R Z3226 u128 128),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1341,Z2230,(R u63 Z3234 63)⟩,⟨(R u1 Z417 1),Z1510,(R Z2616 u179 179),Z3868⟩,⟨Z722,Z1746,(R u63 Z2815 63),Z3995⟩,⟨(R u82 Z1103 82),Z2013,Z3015,Z4072⟩⟩,⟨⟨(R u65 Z118 65),Z1398,Z2281,(R u63 Z3265 63)⟩,⟨(R Z510 u66 66),Z1539,(R Z2646 u123 123),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),Z1795,Z2897,(R Z4019 u87 87)⟩,⟨Z1184,(R Z2059 u112 112),Z3075,Z4092⟩⟩,⟨⟨(R u1 Z212 1),Z1430,Z2375,Z3428⟩,⟨(R u79 Z551 79),Z1606,Z2699,(R Z3931 u112 112)⟩,⟨Z917,(R Z1875 u53 53),Z2944,Z4036⟩,⟨(R Z1231 u87 87),(R u34 Z2119 34),Z3124,Z4112⟩⟩,⟨⟨Z300,Z1480,(R (R Z2461 u16 16) u176 176),Z3665⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u117 Z2751 117),(R Z3951 u109 109)⟩,⟨(R u82 Z1000 82),Z1959,Z2966,Z4054⟩,⟨Z1282,(R Z2191 u171 171),(R Z3201 u190 190),(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1367 u155 155),Z2240,(R u63 Z3238 63)⟩,⟨(R u65 Z443 65),Z1516,Z2623,(R Z3900 u87 87)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1766,(R Z2829 u53 53),Z4004⟩,⟨(R u82 Z1115 82),Z2021,(R u63 Z3023 63),Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1403,(R Z2299 u173 173),(R u63 Z3269 63)⟩,⟨Z532,Z1545,Z2678,Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R Z2906 u128 128),(R Z4023 u87 87)⟩,⟨Z1191,Z2065,(R Z3094 u188 188),Z4098⟩⟩,⟨⟨(R u65 Z231 65),Z1440,(R (R Z2379 u109 109) u112 112),Z3517⟩,⟨(R u79 Z557 79),(R (R Z1629 u16 16) u160 160),(R u117 Z2731 117),Z3937⟩,⟨Z935,(R Z1900 u109 109),Z2948,(R Z4040 u109 109)⟩,⟨Z1236,(R u98 Z2148 98),(R u63 Z3136 63),Z4116⟩⟩,⟨⟨(R u79 Z331 79),Z1493,(R u117 Z2525 117),Z3765⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1695 65) 98),(R u117 Z2782 117),Z3957⟩,⟨(R u82 Z1011 82),(R Z1984 u167 167),Z2991,Z4059⟩,⟨(R u18 Z1303 18),(R Z2196 u171 171),Z3212,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1388 u95 95),Z2253,(R u63 Z3242 63)⟩,⟨(R u65 Z450 65),Z1528,Z2633,Z3904⟩,⟨(R u80 (R u79 Z808 79) 80),Z1779,(R u127 (R u117 Z2843 117) 127),Z4011⟩,⟨Z1130,Z2029,(R u63 Z3030 63),Z4081⟩⟩,⟨⟨Z186,Z1421,Z2330,(R u63 Z3273 63)⟩,⟨Z542,Z1552,Z2682,Z3923⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R Z2911 u128 128),(R Z4027 u87 87)⟩,⟨Z1223,Z2093,Z3113,Z4102⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R u63 Z2394 63),Z3632⟩,⟨Z585,(R u80 Z1644 80),(R u117 Z2739 117),(R Z3943 u87 87)⟩,⟨(R Z964 u87 87),(R u98 Z1937 98),Z2958,Z4046⟩,⟨Z1264,(R u98 Z2157 98),(R u127 (R u117 Z3152 117) 127),Z4121⟩⟩,⟨⟨(R u79 Z344 79),(R Z1497 u95 95),(R u34 (R u18 Z2561 18) 34),Z3820⟩,⟨(R u79 Z656 79),(R u98 Z1732 98),(R u117 Z2789 117),(R Z3981 u87 87)⟩,⟨Z1037,Z1997,Z2997,Z4064⟩,⟨(R u82 Z1323 82),Z2211,Z3223,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1392 u95 95) u123 123),Z2265,(R u63 Z3246 63)⟩,⟨Z489,Z1533,(R Z2642 u123 123),(R Z3908 u109 109)⟩,⟨(R u80 Z815 80),Z1790,Z2875,Z4015⟩,⟨(R Z1153 u151 151),Z2043,(R u63 Z3037 63),(R Z4085 u112 112)⟩⟩,⟨⟨Z194,Z1426,Z2339,Z3325⟩,⟨Z546,(R u63 Z1566 63),Z2692,Z3927⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R Z2934 u185 185),(R Z4032 u87 87)⟩,⟨Z1227,(R Z2112 u109 109),(R (R Z3120 u123 123) u128 128),Z4107⟩⟩,⟨⟨(R Z294 u66 66),(R Z1470 u157 157),(R (R Z2457 u16 16) u176 176),Z3641⟩,⟨(R u80 Z610 80),Z1659,(R u117 Z2747 117),Z3947⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R Z2962 u123 123),Z4050⟩,⟨Z1273,(R u98 Z2163 98),(R u127 (R u117 Z3165 117) 127),(R Z4125 u109 109)⟩⟩,⟨⟨(R u80 Z387 80),Z1501,(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u80 Z701 80),(R u98 Z1739 98),Z2805,Z3988⟩,⟨(R u117 Z1058 117),(R Z2008 u111 111),Z3007,Z4068⟩,⟨(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),(R Z3227 u128 128),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1363 u155 155),Z2233,(R u63 Z3235 63)⟩,⟨(R u1 Z421 1),Z1513,(R Z2619 u179 179),Z3895⟩,⟨(R u80 (R u79 Z751 79) 80),Z1751,(R u63 Z2823 63),Z3996⟩,⟨(R u82 Z1107 82),Z2016,Z3016,Z4073⟩⟩,⟨⟨(R u65 Z125 65),Z1399,Z2282,(R u63 Z3266 63)⟩,⟨(R Z511 u66 66),Z1540,Z2647,Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),Z1796,Z2898,(R Z4020 u87 87)⟩,⟨Z1185,(R Z2062 u112 112),Z3081,Z4095⟩⟩,⟨⟨(R u65 Z221 65),Z1433,(R (R Z2376 u109 109) u112 112),Z3488⟩,⟨Z554,Z1607,(R u117 Z2727 117),Z3932⟩,⟨Z922,(R u117 Z1881 117),Z2945,Z4037⟩,⟨(R Z1232 u87 87),(R u34 Z2125 34),(R u63 Z3125 63),Z4113⟩⟩,⟨⟨Z310,Z1481,Z2488,Z3670⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),(R u117 Z2752 117),(R Z3952 u112 112)⟩,⟨(R u82 Z1007 82),(R Z1979 u167 167),Z2971,(R Z4055 u109 109)⟩,⟨Z1285,(R Z2192 u171 171),Z3208,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1369,Z2241,(R u63 Z3239 63)⟩,⟨(R u65 Z446 65),Z1519,Z2624,Z3901⟩,⟨(R u80 (R u79 Z804 79) 80),Z1769,(R u127 (R u117 Z2834 117) 127),Z4006⟩,⟨(R u82 Z1120 82),Z2025,(R u63 Z3024 63),Z4078⟩⟩,⟨⟨(R u65 Z129 65),Z1404,(R Z2300 u173 173),(R u63 Z3270 63)⟩,⟨(R Z534 u15 15),Z1546,Z2679,Z3920⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R Z2907 u128 128),(R (R Z4024 u87 87) u109 109)⟩,⟨Z1192,Z2076,(R Z3096 u188 188),Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1441,(R u63 Z2385 63),Z3525⟩,⟨Z558,(R (R Z1630 u16 16) u160 160),(R u117 Z2732 117),Z3938⟩,⟨Z951,(R u34 Z1906 34),Z2955,(R Z4041 u112 112)⟩,⟨Z1247,(R u98 Z2151 98),(R u63 Z3137 63),Z4117⟩⟩,⟨⟨Z333,(R Z1494 u95 95),Z2538,Z3769⟩,⟨(R u79 Z647 79),(R u34 (R Z1729 u2 2) 34),(R u117 Z2783 117),Z3958⟩,⟨(R u82 Z1012 82),Z1985,Z2992,Z4061⟩,⟨(R u82 Z1316 82),Z2198,Z3220,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1389 u95 95) u123 123),Z2257,(R u63 Z3243 63)⟩,⟨(R u65 Z452 65),Z1529,Z2636,Z3905⟩,⟨(R u80 (R u79 Z809 79) 80),Z1780,(R u127 (R u117 Z2846 117) 127),Z4012⟩,⟨Z1133,Z2031,(R u63 Z3031 63),Z4082⟩⟩,⟨⟨(R Z190 u66 66),Z1423,Z2331,(R u63 Z3274 63)⟩,⟨(R u79 Z543 79),(R u63 Z1557 63),Z2683,Z3924⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2912,(R Z4028 u87 87)⟩,⟨Z1224,Z2094,Z3117,Z4103⟩⟩,⟨⟨(R u65 Z239 65),Z1452,(R u63 Z2396 63),Z3635⟩,⟨(R u80 Z597 80),(R u80 Z1646 80),(R u117 Z2743 117),Z3944⟩,⟨(R Z965 u87 87),(R u98 Z1938 98),(R Z2959 u123 123),Z4047⟩,⟨Z1265,(R u98 Z2158 98),(R u127 Z3154 127),Z4122⟩⟩,⟨⟨(R Z349 u87 87),Z1498,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),Z2793,(R Z3982 u87 87)⟩,⟨(R Z1046 u53 53),Z2003,Z2998,Z4065⟩,⟨(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),(R Z3224 u128 128),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1393 u95 95) u123 123),Z2269,(R (R u63 Z3247 63) u191 191)⟩,⟨Z491,Z1534,Z2643,(R Z3909 u112 112)⟩,⟨(R u80 Z820 80),Z1791,Z2889,Z4016⟩,⟨(R Z1154 u151 151),Z2047,Z3042,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1427,Z2344,Z3327⟩,⟨Z547,(R u63 Z1568 63),Z2693,Z3928⟩,⟨(R u82 Z912 82),Z1852,(R Z2935 u185 185),(R Z4033 u87 87)⟩,⟨Z1228,(R Z2115 u109 109),(R Z3121 u123 123),Z4108⟩⟩,⟨⟨(R Z295 u66 66),(R Z1471 u157 157),(R (R Z2458 u16 16) u176 176),Z3642⟩,⟨Z611,(R u34 (R u1 Z1663 1) 34),(R u117 Z2748 117),Z3948⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2963,Z4051⟩,⟨Z1274,Z2166,Z3177,(R Z4126 u109 109)⟩⟩,⟨⟨(R u80 Z397 80),Z1502,Z2594,Z3854⟩,⟨Z707,(R u98 Z1740 98),Z2806,Z3991⟩,⟨(R u117 Z1069 117),(R Z2009 u111 111),Z3010,(R Z4069 u109 109)⟩,⟨(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),(R Z3229 u128 128),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1364 u155 155),Z2235,(R u63 Z3236 63)⟩,⟨(R u65 Z437 65),Z1514,(R Z2620 u179 179),Z3896⟩,⟨(R u80 (R u79 Z752 79) 80),Z1763,(R u63 Z2824 63),(R Z3998 u109 109)⟩,⟨(R u82 Z1109 82),Z2019,Z3017,Z4075⟩⟩,⟨⟨(R u65 Z126 65),Z1400,Z2283,(R u63 Z3267 63)⟩,⟨Z512,Z1541,Z2652,Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,Z2901,(R Z4021 u87 87)⟩,⟨Z1187,(R Z2063 u112 112),(R Z3092 u188 188),Z4096⟩⟩,⟨⟨(R u65 Z225 65),Z1436,(R (R Z2377 u109 109) u112 112),Z3495⟩,⟨(R u79 Z555 79),Z1617,(R u117 Z2729 117),Z3934⟩,⟨Z926,(R u117 Z1888 117),Z2946,Z4038⟩,⟨(R Z1233 u87 87),(R u34 Z2134 34),(R u63 Z3127 63),(R Z4114 u109 109)⟩⟩,⟨⟨(R u79 Z328 79),Z1490,(R Z2511 u53 53),Z3697⟩,⟨Z638,(R u98 (R u65 Z1692 65) 98),Z2753,Z3954⟩,⟨(R u82 Z1009 82),(R Z1980 u167 167),Z2989,(R Z4056 u112 112)⟩,⟨Z1286,(R Z2193 u171 171),Z3209,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4162,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1370,Z2242,(R u63 Z3240 63)⟩,⟨(R u65 Z447 65),Z1520,Z2627,Z3902⟩,⟨(R u80 (R u79 Z805 79) 80),Z1777,(R u127 Z2837 127),Z4009⟩,⟨(R u82 Z1121 82),Z2026,(R u63 Z3025 63),Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1413,(R Z2302 u173 173),(R u63 Z3271 63)⟩,⟨(R u79 Z539 79),Z1547,Z2680,Z3921⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R Z2909 u128 128),(R (R Z4025 u87 87) u112 112)⟩,⟨Z1202,Z2077,Z3111,Z4100⟩⟩,⟨⟨(R u65 Z233 65),Z1444,(R u63 Z2388 63),Z3606⟩,⟨Z562,(R (R Z1631 u16 16) u160 160),(R u117 Z2733 117),Z3939⟩,⟨Z952,(R u98 Z1932 98),Z2956,Z4043⟩,⟨Z1248,(R u98 Z2152 98),(R u63 Z3140 63),Z4118⟩⟩,⟨⟨(R u79 Z335 79),(R Z1495 u95 95),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨Z650,(R u98 Z1730 98),(R u117 Z2787 117),Z3959⟩,⟨Z1023,Z1988,Z2994,Z4062⟩,⟨(R u82 Z1319 82),Z2200,Z3221,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4166,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1390 u95 95) u123 123),Z2258,(R u63 Z3244 63)⟩,⟨Z455,Z1530,Z2639,Z3906⟩,⟨(R u80 (R u79 Z811 79) 80),Z1781,(R u127 Z2849 127),Z4013⟩,⟨Z1136,Z2040,(R u63 Z3035 63),(R Z4083 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1424,Z2332,Z3317⟩,⟨(R u79 Z544 79),(R u63 Z1560 63),Z2690,Z3925⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2916,(R Z4030 u87 87)⟩,⟨Z1225,Z2100,(R (R Z3118 u123 123) u128 128),(R Z4104 u109 109)⟩⟩,⟨⟨Z262,Z1455,(R u63 Z2399 63),Z3637⟩,⟨(R u80 Z598 80),(R u80 Z1649 80),(R u117 Z2744 117),Z3945⟩,⟨(R Z966 u87 87),(R u98 Z1942 98),(R Z2960 u123 123),Z4048⟩,⟨Z1267,(R u98 Z2160 98),(R u127 (R u117 Z3161 117) 127),Z4123⟩⟩,⟨⟨Z353,(R Z1499 u95 95),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R Z669 u109 109),(R u98 Z1736 98),Z2794,Z3984⟩,⟨(R Z1048 u53 53),(R Z2005 u111 111),Z3003,Z4066⟩,⟨(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),(R Z3225 u128 128),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,(R Z2271 u112 112),(R u127 Z3254 127)⟩,⟨(R Z507 u66 66),Z1535,(R Z2644 u123 123),Z3911⟩,⟨(R (R u80 Z829 80) u112 112),Z1792,Z2891,(R Z4017 u87 87)⟩,⟨(R Z1155 u151 151),Z2053,Z3071,Z4090⟩⟩,⟨⟨(R u1 Z205 1),Z1428,Z2345,Z3328⟩,⟨Z548,(R u63 Z1571 63),Z2696,Z3929⟩,⟨(R u82 Z914 82),Z1854,(R Z2938 u185 185),Z4034⟩,⟨(R Z1229 u87 87),(R Z2116 u109 109),(R (R Z3122 u123 123) u128 128),Z4110⟩⟩,⟨⟨(R Z296 u66 66),Z1478,(R (R Z2459 u16 16) u176 176),Z3661⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),(R u117 Z2749 117),Z3949⟩,⟨(R u82 Z998 82),Z1955,(R Z2964 u123 123),Z4052⟩,⟨Z1277,Z2170,(R Z3198 u190 190),(R Z4127 u109 109)⟩⟩,⟨⟨(R u80 Z399 80),Z1503,Z2614,Z3855⟩,⟨(R u80 Z709 80),(R u98 Z1742 98),(R u63 Z2811 63),Z3992⟩,⟨(R Z1070 u87 87),(R Z2010 u111 111),Z3012,(R Z4070 u112 112)⟩,⟨(R u82 Z1334 82),Z2223,(R u63 Z3232 63),Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
