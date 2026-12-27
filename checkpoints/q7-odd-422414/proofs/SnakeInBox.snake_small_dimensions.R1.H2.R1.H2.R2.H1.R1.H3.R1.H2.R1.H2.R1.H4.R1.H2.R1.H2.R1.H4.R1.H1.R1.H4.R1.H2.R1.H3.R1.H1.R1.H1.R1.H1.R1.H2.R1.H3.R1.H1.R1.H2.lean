import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2456489 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565599039546) (lf 90119) (lf 90119)) (lf 7315267629) (lf 132505178579089) (lf 68726792364093)) (node (node (lf 96217938911371) (lf 15704342629) (lf 96217938911371) (lf 96217938911371)) (lf 16443187381) (lf 119311441764505) (lf 3293515)) (node (lf 7896026205551489900690) (lf 139100906021045) (lf 15503777959) (lf 3383707)) (node (lf 53328528777233) (lf 13490512009) (lf 134706483716307) (lf 10604027934))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 14430150867) (lf 3547567)) (node (node (lf 936845489248256140) (lf 136355146301546) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279136309) (lf 9150593986187843240088) (lf 3490135)) (node (lf 7969822186296669536392) (lf 35737953509409) (lf 9150634525732254580904) (lf 131951059927056)) (node (lf 1417379) (lf 13893197963) (lf 134706483601589) (lf 1335363))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 16443416787) (lf 3309861)) (node (lf 1728659) (lf 106115288703129) (lf 15101264080) (lf 3424615)) (node (lf 1532063) (lf 11953940565911115726914) (lf 132507057873101) (lf 126454038577176)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 1892535) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 126458199326806) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213598867) (lf 14430036119) (lf 3408193)) (node (lf 47832447049751) (lf 103366643826858) (lf 1908965) (lf 3277173)) (node (lf 157232243326990) (lf 127008023109831) (lf 132507057856721) (lf 126454307012636)) (node (lf 15637815465) (lf 62127843434513) (lf 136904835801273) (lf 16644423800)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 132506252353681) (lf 16980541628)) (node (node (lf 113810124955783) (lf 16242221170) (lf 113810124955783) (lf 113810124955783)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3457359)) (node (lf 1253401) (lf 106115557138589) (lf 62129454243881) (lf 10939924496)) (node (lf 53330676293657) (lf 15638143177) (lf 16309182643) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 128655746220096) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 14430134419) (lf 3490073)) (node (node (lf 3422724115) (lf 138554572243056) (lf 3422724115) (lf 3422724115)) (lf 66524279136297) (lf 1720522) (lf 3318163)) (node (lf 10671595659) (lf 1441187618913386528) (lf 7315742795) (lf 85772107743256)) (node (lf 1876137) (lf 1679437) (lf 9298276040563618513108) (lf 14362632278))) (node (node (node (lf 1171595) (lf 123159127523406) (lf 1171595) (lf 1171595)) (lf 132504104607913) (lf 16443416725) (lf 3326247)) (node (lf 99516339658901) (lf 136902151184553) (lf 15101264080) (lf 3342697)) (node (lf 1286173) (lf 1745101) (lf 139104396091597) (lf 136349643374616)) (node (lf 1384489) (lf 936862535504150670) (lf 66528306077753) (lf 12483674170))) (node (node (node (lf 43432789811215) (lf 136353804124246) (lf 43432789811215) (lf 43432789811215)) (lf 8929061901273685835922) (lf 66526426882133) (lf 3522881)) (node (lf 118207768879251) (lf 35738222026781) (lf 57731273252903) (lf 3375481)) (node (lf 35736342749213) (lf 1035941177416278150) (lf 132506990739664) (lf 136349911810076)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 1024059) (lf 12214362166)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 15906218125) (lf 8855446076609906966672) (lf 3187075)) (node (node (lf 1187857) (lf 16913309820) (lf 1187857) (lf 1187857)) (lf 1396146674501828630) (lf 123709622493337) (lf 3162451)) (node (lf 101715094462613) (lf 139101174472861) (lf 108807751456828358694338600) (lf 105562780467216)) (node (lf 417827) (lf 1663051) (lf 68727597867123) (lf 1425443))) (node (node (node (lf 7305658333200028598407) (lf 138551351017536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524526737) (lf 5973385299) (lf 3440927)) (node (lf 5570453523) (lf 66524816023577) (lf 12839492372788570325020) (lf 3490145)) (node (lf 1286291) (lf 12953551032) (lf 129758144512202) (lf 100065759117336)) (node (lf 1026919682631073954) (lf 7315628109) (lf 2040051) (lf 15436374118))) (node (node (node (lf 1663115) (lf 128656685744206) (lf 1663115) (lf 1663115)) (lf 1466419) (lf 1540279456911474758) (lf 3326259)) (node (lf 30238650343447) (lf 9150449853405433594008) (lf 1053968771944571042) (lf 3375473)) (node (lf 10537312397) (lf 47834058006599) (lf 9298226494919463764140) (lf 11678220316)) (node (lf 7046832169) (lf 1712209) (lf 1693419988130136120) (lf 14362722390))) (node (node (node (lf 96216999387275) (lf 126458870415456) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 66526426882121) (lf 3227973)) (node (lf 100615582834823) (lf 35738221912093) (lf 1612345298024710182) (lf 3506553)) (node (lf 53328528793625) (lf 5973286983) (lf 1990771) (lf 11678236702)) (node (lf 102816082649227) (lf 123709085573321) (lf 1702428836518248506) (lf 12214640694)))) (node (node (node (node (lf 4764917767) (lf 138550948364346) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 63227757764691) (lf 3350935)) (node (node (lf 114910844559501) (lf 136354877866086) (lf 114910844559501) (lf 114910844559501)) (lf 100617327796375) (lf 136904298930329) (lf 3342675)) (node (lf 119309428007061) (lf 9298010295745849426076) (lf 136905372803241) (lf 123154966773776)) (node (lf 1466531) (lf 129206509478091) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 110511187370119) (lf 1876035) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849705) (lf 7852466261) (lf 3178789)) (node (lf 14161191059) (lf 106115288719513) (lf 1585320401323098192) (lf 3228003)) (node (lf 12550660243) (lf 614467) (lf 1941613) (lf 113259898847256)) (node (lf 100617059377319) (lf 14027432077) (lf 1990887) (lf 16107462768))) (node (node (node (lf 42333143965709) (lf 138552290541646) (lf 42333143965709) (lf 42333143965709)) (lf 102816619602099) (lf 14564384979) (lf 3522871)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 860261) (lf 3506545)) (node (lf 1302559) (lf 98531217821732469624815622) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 11342766217) (lf 53331750412361) (lf 16712114361) (lf 15436464230))) (node (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 12148170901) (lf 66526963769369) (lf 3162439)) (node (lf 100615985488007) (lf 106115557187757) (lf 15638257831) (lf 3219847)) (node (lf 18143888220177) (lf 7047159881) (lf 7718199347) (lf 10603749406)) (node (lf 8633859947400709554314) (lf 123709085573265) (lf 8389566525) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 132506252353737) (lf 139104664527037)) (node (node (lf 113810124955787) (lf 15705350250) (lf 113810124955787) (lf 113810124955787)) (lf 12685058197) (lf 123709622509769) (lf 3342667)) (node (lf 7896026202252887867526) (lf 103916399599773) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 53330676293661) (lf 14564335817) (lf 134706483585203) (lf 15369224222))) (node (node (node (lf 13355786375) (lf 12885729344) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 16309199059) (lf 3383707)) (node (node (lf 936845489248256136) (lf 138554169589866) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558569) (lf 9150562459341049888920) (lf 3539287)) (node (lf 972878684850667656) (lf 11806208974138999439392) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 1482915) (lf 129206509461643) (lf 139104933028053) (lf 13825064995))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 132504104607917) (lf 14295916693) (lf 3326245)) (node (lf 46731190542357) (lf 136902151184565) (lf 1843416) (lf 3457383)) (node (lf 1532051) (lf 1679561) (lf 132507057873069) (lf 128653061865496)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 1761463) (lf 16912449571))) (node (node (node (lf 918828892453707914) (lf 128657222615126) (lf 918828892453707914) (lf 918828892453707914)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3440961)) (node (lf 47832446984199) (lf 1548349) (lf 1941733) (lf 3309941)) (node (lf 10671538318) (lf 118211393151111) (lf 132507057856689) (lf 128653330300956)) (node (lf 12416524425) (lf 62128917192781) (lf 1121530463204868280) (lf 16912859260)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 8855446076609906966728) (lf 16980476092)) (node (node (lf 113811198697607) (lf 16643981413) (lf 113811198697607) (lf 113811198697607)) (lf 1499191) (lf 119311441666201) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 66527500754985) (lf 11678122000)) (node (lf 53330676293649) (lf 14564270217) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 16309182611) (lf 3522841)) (node (node (lf 5570207763) (lf 136355683172466) (lf 5570207763) (lf 5570207763)) (lf 66524279136281) (lf 53332555767837) (lf 3375457)) (node (lf 12550660253) (lf 1441187618644951072) (lf 130307900334283) (lf 86871619387416)) (node (lf 1482925) (lf 6241755211) (lf 9298276040563618513076) (lf 15033172003))) (node (node (node (lf 11476787339) (lf 13825253454) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 1098997070630109332) (lf 3162419)) (node (lf 117108525703317) (lf 136902151184537) (lf 1859683) (lf 3244397)) (node (lf 51131384569877) (lf 1876173) (lf 139104396091565) (lf 138548666662936)) (node (lf 3288670247) (lf 114363102478478) (lf 66527500640313) (lf 12886327360))) (node (node (node (lf 43432789794827) (lf 138552827412566) (lf 43432789794827) (lf 43432789794827)) (lf 1482805) (lf 53332287348809) (lf 3547567)) (node (lf 87421443301511) (lf 68723839311931) (lf 1612345848116297798) (lf 3424633)) (node (lf 53328528793629) (lf 1035945575462789254) (lf 132506990739632) (lf 138548935098396)) (node (lf 102816082665643) (lf 123709085573325) (lf 942187) (lf 113261912113206)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 8855446076609906933904) (lf 3285391)) (node (node (lf 44533509398543) (lf 128658296356966) (lf 44533509398543) (lf 44533509398543)) (lf 1396146674501730326) (lf 136903762026649) (lf 3195219)) (node (lf 101715094462601) (lf 139100905971869) (lf 132506789404841) (lf 9664225296)) (node (lf 811043) (lf 43435877294091) (lf 66528306159701) (lf 1425571))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849709) (lf 6241820755) (lf 3473695)) (node (lf 10134659219) (lf 106115288719541) (lf 1843297) (lf 3514795)) (node (lf 12550643851) (lf 12953551024) (lf 129758144512170) (lf 102264782405656)) (node (lf 1368103) (lf 14027432139) (lf 2040039) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 1540279456911474710) (lf 3359031)) (node (lf 47830836387863) (lf 9150418326558640242840) (lf 1089997568963535010) (lf 3441009)) (node (lf 12684861589) (lf 56630687948871) (lf 9298240007367613317292) (lf 100066027552796)) (node (lf 7046897705) (lf 53331750412365) (lf 1693419987324829752) (lf 15033811040))) (node (node (node (lf 113809185431691) (lf 128657893703776) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 66526426882073) (lf 3260741)) (node (lf 118207768879239) (lf 68723839311917) (lf 128108608643271) (lf 3539321)) (node (lf 35736342749201) (lf 7047028807) (lf 7852679251) (lf 100066161770526)) (node (lf 129205167055019) (lf 132505178595529) (lf 2072701) (lf 15369420854)))) (node (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 47834460741651) (lf 3449251)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 828762948696850582) (lf 136903761928345) (lf 3359063)) (node (lf 828746454143238280) (lf 9298023808193998979228) (lf 132506789159081) (lf 15369109520)) (node (lf 1859747) (lf 15772262603) (lf 139104933028083) (lf 12483584058))) (node (node (node (lf 110512261111943) (lf 15435874371) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783057) (lf 7852499029) (lf 3195173)) (node (lf 1237139) (lf 136902151184567) (lf 1585320401323098144) (lf 3309923)) (node (lf 1302675) (lf 680003) (lf 68727060930667) (lf 117657945423896)) (node (lf 96218610196615) (lf 15906480269) (lf 1990871) (lf 16241279011))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 133603213615283) (lf 14564384919) (lf 3522875)) (node (lf 47832446984211) (lf 12685107379) (lf 893029) (lf 3539313)) (node (lf 157232310509590) (lf 118211393167559) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 15637749927) (lf 62127843434569) (lf 16711884985) (lf 15704899690))) (node (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 16443154611) (lf 103972048106303450790821912) (lf 3293511)) (node (lf 118208171532423) (lf 106115557187741) (lf 15504007367) (lf 3244411)) (node (lf 35736342732825) (lf 14027399367) (lf 16443662563) (lf 113260301500446)) (node (lf 8633913990596238000266) (lf 132505178595473) (lf 8389501021) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 123709085524113) (lf 16980541676)) (node (node (lf 113811198697611) (lf 16108003440) (lf 113811198697611) (lf 113811198697611)) (lf 16443220149) (lf 136904298930391) (lf 3359055)) (node (lf 7896026205551489900678) (lf 139100906021037) (lf 1908841) (lf 85771570872336)) (node (lf 35736342700049) (lf 15638077641) (lf 16309313747) (lf 126454441230366))) (node (node (node (lf 10134610055) (lf 15369502784) (lf 10134610055) (lf 10134610055)) (lf 35737416605713) (lf 14295916691) (lf 3326229)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737953558553) (lf 9150593986187843141784) (lf 3211609)) (node (lf 972878684850651272) (lf 1441187618913452080) (lf 1925227) (lf 136349106503696)) (node (lf 1417385) (lf 15772246155) (lf 139104933028021) (lf 13825761358))) (node (node (node (lf 5033287691) (lf 16912449603) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 16443449557) (lf 3211559)) (node (lf 10182981059645284720658) (lf 136901614280857) (lf 1843408) (lf 3506535)) (node (lf 1532043) (lf 1745097) (lf 139104127639757) (lf 131951596797976)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 1117025763931635894) (lf 16912769148))) (node (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (lf 8929043885775664726162) (lf 1777753) (lf 3473729)) (node (lf 87421443301523) (lf 35738222026805) (lf 2007269) (lf 3342709)) (node (lf 18144022470681) (lf 127007486173319) (lf 132507057660081) (lf 131951865233436)) (node (lf 15637881001) (lf 62128917192777) (lf 1024115) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 8265082710607389065360) (lf 139104597409980)) (node (node (lf 113811198828687) (lf 16644874360) (lf 113811198828687) (lf 113811198828687)) (lf 31339772698647) (lf 136903762043033) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 106115557073053) (lf 66528037642313) (lf 100065222246416)) (node (lf 1335331) (lf 15638012041) (lf 1099011914909499570) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 133053792796736) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 1089988771796639890) (lf 3391773)) (node (node (lf 3422740499) (lf 138554706460786) (lf 3422740499) (lf 3422740499)) (lf 66524816023605) (lf 53332555702301) (lf 3440993)) (node (lf 1302685) (lf 106115490054320) (lf 130307900137643) (lf 10939990040)) (node (lf 1876141) (lf 7315497035) (lf 9150688575524852891828) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 15369617486) (lf 13624270987) (lf 13624270987)) (lf 132504104607889) (lf 1761367) (lf 3277107)) (node (lf 954862087519248530) (lf 136901614182553) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 10478020867438799912972) (lf 125358554317000) (lf 139104127393965) (lf 86871887822876)) (node (lf 2751782921) (lf 114363102445710) (lf 1693419988130267224) (lf 1425475))) (node (node (node (lf 43432789794823) (lf 15033213024) (lf 43432789794823) (lf 43432789794823)) (lf 4094074931) (lf 66526963769431) (lf 3178821)) (node (lf 100615985504407) (lf 68723570860061) (lf 1612345848116297766) (lf 3449251)) (node (lf 18144022437905) (lf 1646665) (lf 132506990543024) (lf 10603487262)) (node (lf 129204361732267) (lf 132505178595533) (lf 942139) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 8855446076609772716176) (lf 3293443)) (node (node (lf 114908697059469) (lf 131956831289446) (lf 114908697059469) (lf 114908697059469)) (lf 1396146124410372118) (lf 136904298930377) (lf 3277139)) (node (lf 119309428007063) (lf 139100905906333) (lf 136904835915977) (lf 113259361976336)) (node (lf 1368227) (lf 12175328511995280900106) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 7852433491) (lf 3490079)) (node (lf 1220755) (lf 101717107974297) (lf 53332555800657) (lf 3539297)) (node (lf 1286283) (lf 12953518256) (lf 129758144315562) (lf 105563317338136)) (node (lf 56628540153895) (lf 15906480331) (lf 2040023) (lf 15704809578))) (node (node (node (lf 24740957888523) (lf 133054732320846) (lf 24740957888523) (lf 24740957888523)) (lf 63225878470707) (lf 1540279456911376406) (lf 3424567)) (node (lf 47832447000599) (lf 1531963) (lf 1089999767986790562) (lf 3457393)) (node (lf 12684861581) (lf 47834057990151) (lf 1974385) (lf 102265050841116)) (node (lf 11879653543) (lf 62127843434573) (lf 16712114409) (lf 1425509))) (node (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 12416622771) (lf 66526963769429) (lf 3293509)) (node (lf 100615985488019) (lf 68723839311901) (lf 128108608643239) (lf 3162491)) (node (lf 53328528793617) (lf 4899528713) (lf 7852679219) (lf 102265185058846)) (node (lf 129204361715851) (lf 114912858284177) (lf 8389566573) (lf 126456051843126)))) (node (node (node (node (lf 9597689991) (lf 113262583201856) (lf 9597689991) (lf 9597689991)) (lf 96768768688270) (lf 63227757748243) (lf 3482023)) (node (node (lf 936828446616682632) (lf 131957099724906) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 9150593986187843240136) (lf 3424599)) (node (lf 972861642219094152) (lf 1581121) (lf 136904835670185) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 13758980235) (lf 139104664576213) (lf 12885426211))) (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607919) (lf 7852433429) (lf 3227941)) (node (lf 14161207443) (lf 101717107875993) (lf 1585320401323032608) (lf 3342691)) (node (lf 12550660235) (lf 811075) (lf 110016824868412175078228012) (lf 123155503644696)) (node (lf 127005338443943) (lf 1695823) (lf 1990839) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 14362124374) (lf 95118293082253) (lf 95118293082253)) (lf 102816619585683) (lf 14430134471) (lf 3350935)) (node (lf 30238650327047) (lf 12685107371) (lf 958565) (lf 3178869)) (node (lf 157232310509582) (lf 113812943986823) (lf 1657386792527724592) (lf 123155772080156)) (node (lf 12416589993) (lf 62128917192783) (lf 136905641238745) (lf 16107552880))) (node (node (node (lf 113810124972175) (lf 15435874405) (lf 113810124972175) (lf 113810124972175)) (lf 12685090997) (lf 123709622509781) (lf 3342663)) (node (lf 118209782210711) (lf 139101174472891) (lf 15504007335) (lf 3342715)) (node (lf 53328528777241) (lf 14564270279) (lf 16443662547) (lf 117658348077086)) (node (lf 8633913991695749628042) (lf 132506252353741) (lf 8389369917) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 132505178546321) (lf 139104597409980)) (node (node (lf 96217938911367) (lf 16241279077) (lf 96217938911367) (lf 96217938911367)) (lf 16443154581) (lf 123709622509721) (lf 3440975)) (node (lf 7896026205551422750854) (lf 139100906021021) (lf 66528037642343) (lf 86871082516496)) (node (lf 53328528744465) (lf 14027399305) (lf 16309313715) (lf 128653464518686))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 16309215443) (lf 3424537)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 66524816023607) (lf 1728715) (lf 3244381)) (node (lf 10671595667) (lf 1441187618913452064) (lf 7315742819) (lf 138548129792016)) (node (lf 1482921) (lf 1053955576194228362) (lf 139104664330421) (lf 14362001443))) (node (node (node (lf 1155211) (lf 117661569302606) (lf 1155211) (lf 1155211)) (lf 106114751733905) (lf 14564368533) (lf 3309863)) (node (lf 86321931657363) (lf 106115288604825) (lf 15101264080) (lf 3539303)) (node (lf 837756402579685514) (lf 1876169) (lf 139104127639725) (lf 133051108442136)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 2039929) (lf 12215238710))) (node (node (node (lf 17043571204107) (lf 133055269191766) (lf 17043571204107) (lf 17043571204107)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3506497)) (node (lf 100615582834835) (lf 35738222026797) (lf 1892455) (lf 3252619)) (node (lf 18144022470673) (lf 963883583378350214) (lf 132506789224625) (lf 133051376877596)) (node (lf 15637749897) (lf 62128917192721) (lf 1024107) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 7600770206283894702214) (lf 16912449637) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1396146674501828646) (lf 136904298930389) (lf 3211601)) (node (lf 84122774184073) (lf 139101174472877) (lf 66528037642281) (lf 102264245534736)) (node (lf 319523) (lf 8560262142083443769480) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 106114751783085) (lf 1744981) (lf 3359007)) (node (node (lf 5570224147) (lf 138555109113976) (lf 5570224147) (lf 5570224147)) (lf 66524816023593) (lf 68725987057693) (lf 3473761)) (node (lf 12550643859) (lf 106115490054320) (lf 129207851638955) (lf 11678187544)) (node (lf 1876149) (lf 6241787981) (lf 9298276040562678857908) (lf 15435874339))) (node (node (node (lf 1400971) (lf 126457662455886) (lf 1400971) (lf 1400971)) (lf 8855301943827363070096) (lf 48934106488855) (lf 3309875)) (node (lf 1237015) (lf 9150449853405433594024) (lf 133606435250403) (lf 3285391)) (node (lf 10478164998020239958028) (lf 1630279) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 3825606697) (lf 113813011087502) (lf 1693419988130267192) (lf 13825851470))) (node (node (node (lf 87420906365067) (lf 15369764960) (lf 87420906365067) (lf 87420906365067)) (lf 7852171315) (lf 53332287348761) (lf 3195205)) (node (lf 118208171548823) (lf 35738221977629) (lf 1612345848116068390) (lf 3473785)) (node (lf 35736342749209) (lf 5436416071) (lf 132506722107568) (lf 10940039198)) (node (lf 129205167038635) (lf 114912858316945) (lf 876603) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 1728595) (lf 3326211)) (node (node (lf 97316511015049) (lf 133056342933606) (lf 97316511015049) (lf 97316511015049)) (lf 12416639155) (lf 123709622395033) (lf 3293523)) (node (lf 101715094446217) (lf 7084401006900703232156) (lf 136905372803273) (lf 117657408552976)) (node (lf 1400995) (lf 13893214411) (lf 68727597867093) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 6241853525) (lf 3522847)) (node (lf 12013707411) (lf 106115288719529) (lf 53332555800609) (lf 3162467)) (node (lf 1532061) (lf 581699) (lf 129207784521898) (lf 10201096216)) (node (lf 10847144904496058220550) (lf 15906513101) (lf 2039991) (lf 16107044899))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3506487)) (node (lf 30238650327059) (lf 4094124083) (lf 827491) (lf 3482023)) (node (lf 103364630315148) (lf 98531217785703672605851654) (lf 62129454063665) (lf 105563585773596)) (node (lf 12416524455) (lf 44535523155985) (lf 16712114393) (lf 1876142))) (node (node (node (lf 96216999387271) (lf 133055940280416) (lf 96216999387271) (lf 96216999387271)) (lf 12685058227) (lf 66526963769417) (lf 3342661)) (node (lf 118208171532435) (lf 106115557187765) (lf 15638257863) (lf 3187075)) (node (lf 53330676293663) (lf 7047094345) (lf 7718330451) (lf 105563719991326)) (node (lf 6862972516324592599178) (lf 132506252353743) (lf 8389566557) (lf 128655075131446)))) (node (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 96768768655502) (lf 12470512450370236071954) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558581) (lf 8265118743802991411352) (lf 3473751)) (node (lf 972878684850667668) (lf 35738222010417) (lf 8855486620552901755048) (lf 128652524994576)) (node (lf 1384611) (lf 15772278987) (lf 139104664576181) (lf 12886237248))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849681) (lf 14564368595) (lf 3260709)) (node (lf 1466515) (lf 136901614297257) (lf 1585320401054597152) (lf 3359079)) (node (lf 1302667) (lf 696397) (lf 139104396091627) (lf 15369175064)) (node (lf 100616656707719) (lf 1504246261309063238) (lf 1892567) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 15369683030) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 14430134423) (lf 3375425)) (node (lf 47830836371463) (lf 12550824107) (lf 1876195) (lf 3195253)) (node (lf 1288047087694561294) (lf 118210990497927) (lf 1657386792259289136) (lf 15369207836)) (node (lf 11879653513) (lf 53331750412305) (lf 136905641238713) (lf 16241770610))) (node (node (node (lf 113811198713999) (lf 15436914790) (lf 113811198713999) (lf 113811198713999)) (lf 12416622741) (lf 136903762043093) (lf 3162443)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 127008828350631) (lf 3416479)) (node (lf 35736342732817) (lf 15638012103) (lf 16443662515) (lf 123155906297886)) (node (lf 4094042157) (lf 123709085556881) (lf 68727329366077) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2a458c4db0a79 0xefa459c70b045a 0xe0c1a648b587ba 0xf3c1bd83ca916f) (w 0x22ee38086be9173 0x197c45ec7010c5d 0x21e2460c15b117f 0xca2461c8710a0e)) (q (w 0xfbc1e548c5917e 0x19a63108668918f 0x1bb431848c98656 0x187c33348cb8d82) (w 0x1baa466c6350656 0x234633188cf8dda 0x1bb436948d38b9e 0x1bca46bc6eb11ab))) (q (q (w 0x236631b85d10c42 0x1ab2245c48b0699 0x12fc46dc6eb0dda 0x12fa46fc5d111bb) (w 0x141c2e648e182ee 0x239645e86aa91c7 0x1742473c7010dd1 0x1c1a474c61b0dd6)) (q (w 0x1902475c78907ce 0xd040ce86750d52 0x1b0e30e86c291db 0x12a2477c8e70ca5) (w 0xecc45b48f1873e 0x23ce38086d0916f 0xfbe1f783f50699 0x1a84471861f0de1)))) (q (q (q (w 0x18de310863691eb 0x14f433886e70d95 0x7cc110453d8682 0x23e62c0853091ef) (w 0xd3c1e748fb8952 0x23fe05d816291fb 0x1c62480c0eb02c5 0x42481c17702e6)) (q (w 0x192a482c19904c2 0xa9c147464b8dee 0x1afe47986be920f 0x13429a49098ab2) (w 0x3440af404d843a 0x9d4131490b82e2 0x243e29f8568921b 0x57a488c53f0a61))) (q (q (w 0x2062489c329117e 0x6c248ac83105f6 0xc1c40049178582 0x4248ac9150622) (w 0x2343f549198f52 0xa74092491b8f8e 0x247e15e811a923b 0x199c490c6b30d61)) (q (w 0x249636b86889247 0x131a493c2490669 0x1acc34549298806 0x186e30d86548d17) (w 0x4232ac8e50979 0x55a495c131026a 0x1e6c495492d8622 0x1f14008492b826e))))) (q (q (q (q (w 0x1e7e3cf8010925f 0x42498c7ad0021 0xfac262479b8f36 0x130c24b8491069a) (w 0x24d610683329267 0x245a49bc30f0c16 0x12042454917858e 0x122e49988468903)) (q (w 0x207449cc3eb0699 0x1c04329493b904a 0x24fe46885d0927b 0xa4c4a0c93d0cbd) (w 0x251630f86569287 0x18124a3c6350526 0x22dc4a4c4e309ca 0x1a724a5c4c50952))) (q (q (w 0x253e318894d8dda 0x1c0434d495188aa 0x18ba4aac6e912a7 0x186c318462f91e6) (w 0x18d44a2829492af 0x256605d8106928b 0xcca3cbc7970021 0x2576187895b845e)) (q (w 0x207c3f682a710d1 0x1fb423687fc92bf 0x254c35549618fde 0x18d630f863492c7) (w 0x1fbc41082a710f1 0x187c35884bc92cb 0xbdc11a81b08c3f 0x201c42f87a90fa2)))) (q (q (q (w 0x1f1448b49678416 0x25a617c82fd1122 0x1f8c4b5c22f0361 0x8724b6c8910f8a) (w 0x184c326496f811a 0x1f8a309c63f04ae 0x6c24b6c96d046a 0xd023d4c85f0f52)) (q (w 0x66417049718cda 0x13943034973832e 0x25cc48b897589c6 0x22443e281b092e7) (w 0xb0416389730f8b 0x25de18783329123 0x18660ce86190c85 0xca2321c23512d5))) (q (q (w 0x7cc10c496b9246 0x25ee0f9853492f3 0x14ca4bec23d065d 0x4ec00844cf899e) (w 0x2606380868492ff 0x26161e189838d56 0xf0c4c3c9250c65 0x6c432189769313)) (q (w 0x1eb4437887b0fa6 0x1eb6361869e8c87 0xc3c4bbc2430665 0x1f3c4c4815e9317) (w 0x25440af49898ee2 0x263e3b887d1131b 0x264605a81530199 0x8824c9c3a10951)))))) (q (q (q (q (q (w 0xba43b549958386 0xba43b0499785d6 0xba440a4999901e 0x23340af499b8ece) (w 0x267e3c98010933b 0x3323d2c7a50021 0x7c410e49a184f2 0xe1429049a3810a)) (q (w 0xb824d2c56d0ad6 0x15ba4d3c2f704b2 0x1b524d4c3830712 0x11b43f049ab8c3a) (w 0x83c29a49ad8fa2 0xedc2a949af840e 0x77419949b189c6 0xa042ec82d105a6))) (q (q (w 0x26ce1b283cc85a3 0x26d60d281ab05a5 0x26de0d281ab059d 0x26e63d280870f9d) (w 0xb824ddc4210699 0xd8c1e749bd84a2 0x270613e8318937f 0x270e07d80f70021)) (q (w 0x15424e2c3d10799 0x16ec44b455189c6 0x16e443349c78b7e 0x1ea24e3c9c710c2) (w 0x1bdc30749c983ba 0x67400186391397 0x273e28285ce939b 0x17424e8c5930ba1)))) (q (q (q (w 0x111c06649d388f2 0xe2e1c5804093ab 0x275e2d885b510cd 0x275c45585bb10d1) (w 0x1fb42de886693b3 0x170c2dd87fa93b7 0x183c00149db93b6 0xdec1b5460f8c22)) (q (w 0xbe4102832e8c23 0xa420fec1fd03f2 0x15ba311c6230ca6 0xb41e64653847a) (w 0x277e09d893093bb 0x23be14988ef0ba5 0x18461e786110795 0x88410f820503f5))) (q (q (w 0x6540cb822093c3 0x1d224f0c9e113c7 0x1f2a4f2c2a5054e 0xf3a4f3c7c7054e) (w 0xfcc1a649e9872e 0x1886310865a93d7 0x14c232dc2ab0ba1 0xaac4e949ed873e)) (q (w 0x66c26f84d293a7 0x27c6044816293df 0x13c4f9c0510a6d 0x27de29c853293eb) (w 0x10324fcc39f079d 0x27ee2b5856d070a 0x14ca4fec5070ba5 0x23cc34249ff8a7e))))) (q (q (q (q (w 0x187630e866491e7 0x87a500c58f0c09 0x7cc10e4a03805e 0x187630e86d4940b) (w 0x1b562c782e30c11 0x1dda503c53f0c09 0x16d43f64a09854e 0x16c42694a0b8b6e)) (q (w 0x17042694a0d8b66 0xd6c20a4a0f8b7a 0x42508c3cf0796 0x1fc03c81f70286) (w 0x11142d64a138096 0xc9c4a08290942b 0x12040748462942f 0x280629c8a009433))) (q (q (w 0x181250dc58f0c11 0x87250ec60b050a 0x87250fc209041a 0x182c510c2070416) (w 0x75410e4a1f943e 0x75401581c69447 0x882512c21d0442 0x278c3c94a27809e)) (q (w 0x8743ef4a298022 0x28b621184a89457 0x12a4517c57d0c09 0x28c6516834d076e) (w 0x18242c6827704c5 0x11042164a338b7a 0x28de15b832e946b 0xf3251cc2470135)))) (q (q (q (w 0x15942a74a3b87e6 0x28fe11b821e947b 0xb8c520c5390c15 0x1a4637b86909487) (w 0x163c2e84a458cda 0x19fe37b867e948f 0x267a524c3f70981 0x26e4525c089011a)) (q (w 0x26e60b180490276 0x1822044c0891201 0x168c304490185fa 0x293e155882e949b) (w 0xf3a360c6ed0d81 0xfc449d436186c2 0xbb43ab493b903a 0x294604683ca85db))) (q (q (w 0x93a473c8e70d09 0x7842904a538356 0xd3252ac5690ada 0x120c1a64a57888a) (w 0x82c18b4a5988fa 0x125624a834c94b7 0x174252ec0870f95 0x163c2e74a5f88e6)) (q (w 0x298e0fa822094c3 0x24d249cc3f11271 0xf3a49ac9b1041e 0x1cb400849b1811a) (w 0x299630d82908e5b 0x299e19a827d0665 0xd0400189cb0cd9 0x98c13b83309397))))))) (q (q (q (q (q (q (w 0x67c0084a69921a 0xcc40ee82d2833f 0x100c1a642d38666 0xd2425184c28807) (w 0xe0c2614a6b8686 0x11143024a6d898a 0x134626f84d094df 0x12fa4b5c96b0975)) (q (w 0x1acc36c4a7187ce 0x29d61cf83c694e7 0xcaa53bc46f0975 0x184c0ce4a799282) (w 0x29ee13785750c27 0x29f60ad894f08a5 0x29fe05f82db028d 0x27ba540c0d302b5))) (q (q (w 0xffc26244ff89fe 0x16ec2df84d29507 0x12a402883a689a7 0x2a1e17a8326950b) (w 0x2a2613d85830b59 0x15aa49fc93f064d 0x258c25f4a8b8492 0xd32547c455151b)) (q (w 0x1252548c4970922 0xff42014495891e 0x9ec14282e08807 0x2a5647284be9527) (w 0x1a41ef8a9782ba 0x11e446e85d29533 0x11bc4a848dd8a0e 0x1ca254dca8101a6)))) (q (q (q (w 0x88254ec70302ce 0x1241e54a239446 0xa742e84a9f80a2 0x2a8e2a285309543) (w 0xefa358ca730d61 0xa42539c4bf1306 0x2a960ad895792ae 0x1562553ca9502b5)) (q (w 0x25440ad4aa987ba 0x12fa555c0e112a3 0x5ac3a84aad87b2 0x2ac61888330955f) (w 0x50c559c5e90f91 0x2ade1838750956b 0x56a33bc6770681 0x13aa557c137155e))) (q (q (w 0x62454749099212 0xf744844ab981aa 0x1acc3504abb8a0e 0x245e48b8334957b) (w 0x238c55fc8d70ab1 0x2b063ec87dd0a0e 0x1962561c2fd0f91 0x130c3e946598cd6)) (q (w 0x2b1e23289ad158b 0x2ad63c98ab50021 0x1f8c2ce80bf0b19 0x14ac1d28011156a) (w 0xf1a55ac7930952 0x2b02564c3cb0052 0x26a560c7dd07ba 0x1cbc3858065006e))))) (q (q (q (q (w 0x2a6c1248a99131e 0x18c18d80e102d6 0x50409b87710ea2 0x6c43e8800505c2) (w 0x150c55987d70f26 0x1f8429c89ad1582 0x1f643e883530fc6 0x14b41cf87cf158a)) (q (w 0x11142ce857f0952 0x1f1c1a4858f0b42 0x16862d885bb0b7a 0x263e2ac86b10971) (w 0x9242b781e50669 0x22d447985589537 0xf442624ac587ba 0x1c0436885591597))) (q (q (w 0x11942614acd8d36 0x3845668454959f 0x28cc0d58552959b 0x2b343b8814104c6) (w 0x141c56287d3159e 0x14e43eb87930fba 0x1f842de87c70692 0x1f3c1a9858d0b62)) (q (w 0x2aba519c5bb0fa2 0x115434e86ed0c62 0x5043b84ad181c2 0x2acc3e38ad115a7) (w 0xcba568c7d1135a 0xa4414e89e70492 0x115435086b30cae 0xb6c0d8877101c2)))) (q (q (q (w 0x1f5c3c9825b0282 0x2b3c55982510f8e 0x150c3f18ad10fa6 0x1f3c1a98a330a7e) (w 0xe44295839f0b1a 0x1f443f085a10952 0x1c2de85bb0b62 0x16862dc87d9156a)) (q (w 0x28ce385807d0ee1 0x2ad61e38ac906d5 0x1d4256ac4650981 0x5ac3e48ad7826e) (w 0x2b660708aa70bd2 0xd3456dc3b50951 0x56a2d0c7d70b42 0xedc2604add81c2))) (q (q (w 0x2b8656987c895bf 0xd0435b86f70cd9 0x13ac1ed8597099a 0x1ba4362855911c6) (w 0x1a8438086b30da2 0xd4c28384510d36 0x19d435486e287b7 0xd32336c3410b32)) (q (w 0x141c275469b8846 0x1a7446a85588d43 0xd4c1ed845107aa 0x93448b43db8a0e) (w 0x5c43e5870b0e5e 0x1f5c3c9817702ea 0x1ade2a0869a8d3b 0xf6a338c6710681)))))) (q (q (q (q (q (w 0x2ad43f187cf158e 0x1f341da8545076e 0x14e429287d50f22 0x1f743f087d10fb2) (w 0x105c2b887d70d36 0x16c42dd85b90b42 0xf6e3eb85a10d6e 0x12a22d0c59b0c09)) (q (w 0x258c25c46b78736 0x19d41a048d588aa 0x245e100853c8ceb 0x12ea563c8db0b99) (w 0x62c5194ae382d6 0x1d40084a3382ee 0x4a44e18163024e 0x62c3b887510e16))) (q (q (w 0x1e4e3c981770306 0x1a41e089830979 0x5724e1c3df02ea 0x2b9634486d70c66) (w 0xd02573c0690786 0x12fa522c41f148a 0xca43e54985930a 0x1f2c126870a95d3)) (q (w 0x2a3a575c17702ea 0xa42576c0d302e2 0x239c4714aef81c2 0x1a843ee48e7916a) (w 0x23441934af18fb2 0x16743024af38ba6 0x2bde30287e295eb 0x269257cc0e10f8d)))) (q (q (q (w 0x1f5c34e8aeb034a 0x11542fa88f495f7 0x141c1a980e1159a 0x1dc40a08ab291eb) (w 0x1f1c3ee8acf11ea 0x1f8c2d887e10b7a 0x1f443e783db0c0a 0x2b8247ac7d90b76)) (q (w 0x1a7c22a85e901c2 0xe441df86890dae 0x29541e884a9159e 0x1f5c3e7835311ea) (w 0x1f442de87c70fb2 0x18143f185b10b76 0x279a344c8f107b6 0x23c43e746d79586))) (q (q (w 0x16c42de8ad091eb 0x1f642dd87d106a6 0x1f4c30287e311ea 0xd32344c3db0d12) (w 0x111426148f58d6e 0x23d634487d711ea 0x1f3a561c3531169 0x1bb43438ac3073e)) (q (w 0xe442c788e30dd6 0x1d4425784b88dd7 0x1dc4380812d0d56 0xd4c1df8ad90d0a) (w 0x1f8c1cf83910f9e 0xf441d9834d0b3a 0x26b437587dd14aa 0x15ec29888f50fa6))))) (q (q (q (q (w 0x1f641ed87d70d12 0x1f843e885bd0f8e 0x1a162dc85bb0b62 0x572344c95508a1) (w 0x2dc4d046eb80d2 0x13460cd84d0816f 0x16a2133c19904cd 0x13942d645a989ca)) (q (w 0x13560cd84d48b5b 0x7da132c19904c9 0x65c0fd41f7832e 0x7e60cb81f883f7) (w 0x9a20e3c195038d 0x13942d542698332 0x98e0cc82628b57 0x153a2d7c4e50b5d))) (q (q (w 0x138428f454f89c6 0x148e27085228a3f 0x14822a9c4e30aa5 0x664486452189c2) (w 0x23d60418a4a8e03 0x2832486c4e51429 0x66c50749a18336 0x283e2728a88941b)) (q (w 0x1662269c19b09a5 0xcdc1ac459989ba 0xe5619c839486b3 0x95a288c4d90a21) (w 0xcec20f42578322 0x6de0c781b6883f 0x13321abc33706ad 0x138c51e44cd8326)))) (q (q (q (w 0x28f60408a62942b 0x7f2448c9691121 0x278c51241fd832e 0x25fe3e0897e93c7) (w 0x29ea512c19914d1 0x65c5094a4b89ba 0x298e2378ab89427 0xa30ac6150005)) (q (w 0x18e40ce40038c2e 0x18e631d819c8c2f 0x67231dc63d0339 0x19040ce463d8c7e) (w 0x18fe3378340833b 0x17c21a0c6730681 0x1bf42f846418df6 0x17c637a85f08cdf))) (q (q (w 0x189a316c6ff0c59 0x1acc31446278dda 0x18ae335862a8c53 0x17c2335c6f70cf1) (w 0x1be434945f18dee 0x19e637c86de8ce7 0x18fa31cc6f90c71 0x1b9c35c463f8df2)) (q (w 0x18ee373863a8d27 0x18f2338c6e70ce1 0x1b3c1a0463d8d9e 0x19ee354867a8683) (w 0x1a5a340c6a90d01 0x1aa430a46978d52 0x19d635486748c2b 0x1922312c65d0c49)))))))) (q (q (q (q (q (q (q (w 0x197432846498cba 0xe32e80028ca3 0x420cac1950021 0x66c00841a38346) (w 0x6360c680108337 0x420cbc1970021 0x68400841998332 0x19763d080108343)) (q (w 0x42354c76f0021 0x1ef400846b38f62 0x1b3e3dc80108d73 0x4236fc74f0021) (w 0x1ed400846e78f82 0x4638480108ddb 0x6c2004c0090361 0x3c0d8400d801a))) (q (q (w 0x135c19e84cc801f 0x133626f84d48363 0x285226ac441141d 0xbf44b944d7876e) (w 0x6460c88a4a8deb 0x1a6a37bc1751531 0x19d234dc6850fae 0x238a37cc47108d2)) (q (w 0xe6c29846898d12 0xf6c34d85850df7 0x14ec57b46fd8d0a 0x1f6c28385590a72) (w 0xc7c2e7453b8dfa 0x340048198863f 0x1c2617483268dff 0x7e23a7c54914a9)))) (q (q (q (w 0x19a419441f9809e 0xca430e855c8edf 0x17444aa84528f43 0x1ed61cb8ab48f63) (w 0x94436d86590521 0x163429d80d50556 0x130c24884450e5e 0x1f641e883f70fba)) (q (w 0x16f43e386fd09a2 0x16c43f085bb0fa2 0x1bf454284c50846 0x14ee3eb834d0846) (w 0xecc51885e70fc5 0x131437e87db0fae 0x2b941e2453b8a76 0x1ee60ae87708dfb))) (q (q (w 0x153a29dc5b90a75 0x1ef63028609041e 0x2bca3e0c30d0665 0x26ac2ae49738562) (w 0xcac46885d2941f 0x15b42b482230a0a 0x3c004899e942b 0xb041218a31801a)) (q (w 0x1f5c1988333058e 0x29a657283c09497 0x57253dc06907c2 0x2a6645e8a8980ca) (w 0x1f2255cc2fd0c15 0xc9c3a882eb026e 0x4b43b84acd950e 0x5bc56cc75115a3))))) (q (q (q (q (w 0x34c53e4ae182f6 0x1ec606a87b095cb 0x1f5c16182c91461 0x2bf645f832695ef) (w 0x2bfe2ac88f3077d 0x14c2580c8910661 0x9545524b038a72 0x14dc104855284ab)) (q (w 0x3542294b058a62 0x2c2629c8558960f 0x1a7c3f189ab0c0a 0xd4c34484510b22) (w 0x9c0ca45918a0e 0x1ec615587b09617 0x2c3619386d50ba1 0x254c3348b0f8dd2))) (q (q (w 0x3443e34b118d46 0x2c5603a81629627 0x23c458bc5eb0fb5 0xa442ba85ce9633) (w 0x23a258dc61b119e 0x2a0457286310ae6 0x2c761a789f891d3 0x129c54f8ac9133d)) (q (w 0x2c864c386ea963f 0x504591c5ed0f91 0xbf45914b258ee2 0x2c8e2f287e30c12) (w 0xac457088e91649 0x2b8459187ca95c3 0x11143e8872f08ca 0xd34261847d0922)))) (q (q (q (w 0x14ec3ef87e10fae 0x2c8e111855e95c3 0x174c14e85c9066a 0x1ba42e686d10dd2) (w 0x90c17c83328b93 0x2b8424784c2964f 0x1ef2570c7d7069a 0x168c3024b298b46)) (q (w 0x105c1c884a89657 0x2c161cf8b04965b 0x15aa597c2dd03ed 0x18742af4b318a86) (w 0xa14305461d8656 0x182c14285ac9667 0xae41984b358c0a 0x5c43e5872f0622))) (q (q (w 0x1f5c5184b3782ee 0x5e00b83589463 0x1a3259cc06d1395 0x2cf61938b3b8cd2) (w 0xc9a59fca6f1669 0x9341994b418312 0x1f2c38587510622 0x2d0e0c4818702fa)) (q (w 0x2cde0b58b370ea1 0x2d1616382c11461 0x2d1e1bf837b0ad1 0x2d262b683850ad5) (w 0x5e1e08017077d 0xf125a5c2230655 0xd561aa8455002a 0x17342e982730b31)))))) (q (q (q (q (q (w 0xebc1d583be969b 0x11400a8002969f 0x107a00ac3c3077e 0x2d462288455015e) (w 0x2bc20f80150d31 0xe9a057c45108aa 0xdb41a043a7876a 0x2d4420b86950d0a)) (q (w 0x1f7c3e687d508a2 0xc2c1238a3096a7 0x2d5649b8331066a 0x60c0c087cb0e16) (w 0x19c435384b096af 0x19c62a086fa8963 0xe52353c3090019 0x1bee1e183bf008a))) (q (q (w 0x2d5c3e58b450e5d 0x245a5abc18302fa 0x141c2ac855f0762 0x81c1d28b2e922f) (w 0x2cbe30585310a66 0x149448b87dd0a7e 0x1f8c3f087cd0faa 0x1b225acc4e713de)) (q (w 0x248c25d46c98c32 0x81c0fb4b5b864e 0x2cba5aec60b05ba 0x2cbe29f85bf13de) (w 0x1d42021c0430c1d 0x1ac0014b5f96ae 0xd4431b867702ba 0x2a9c53986b501b2)))) (q (q (q (w 0x12b40b58013097e 0x1d443b8899f0956 0xe9409b81410286 0x1f343ea84a90722) (w 0x15cc4714b618f22 0x1ab44a988cf08a2 0x169c59a4b638d56 0x2d9628982451462)) (q (w 0x24dc17e86f50661 0x1a0a37ac8e10f96 0x16b25b3c6fb002a 0x2d942b64b6984f6) (w 0x1c2c29f8a07121e 0xf441ee83df0fba 0x50456e877096cb 0x1bd637a8ad296d7))) (q (q (w 0x1dc2569c0e115a5 0x18dc5698141155e 0x163c4804ad38d6a 0x105c0c487b10f96) (w 0x12fc37a8b610e5e 0x1f1c5b28ad30972 0x26b43e887e10b82 0x17b43e485e50fc6)) (q (w 0x1bd63ef85eb0fb6 0x14fc52a83451669 0x1f5c1e883dd0fba 0x14fc5ae853295a7) (w 0x16442c7868896cb 0x2d8c25c8b61082e 0x1f840a28b650fba 0x1f641a989ef135a))))) (q (q (q (q (w 0x1f6c37a8ad30fa2 0x1f8c2f687c90bd6 0x56a2c8c7df0bca 0x16e42c846898c6e) (w 0x2b4e2bd85328deb 0xe9429f8a0716ba 0x14e43024b5d8952 0x239c5008afe96c3)) (q (w 0x2d743ee83dd0a0e 0x1f6c3ec84a90722 0x1f242f485ef0fc6 0x1f1a473c7d906a6) (w 0x1dc40b585bd1556 0xd4c09b81410ea2 0x164437a88e70fb2 0x239e3f087d1135a))) (q (q (w 0x2bc228843511c5 0x1ab44c08953119e 0xd4c1ee84b90d56 0x1dc42578ae296bb) (w 0x2b8e09b81410ea2 0x1ab43f185e90f92 0x239c20b8451129a 0x1f4437a87d906a6)) (q (w 0x23e45034b63935a 0x1a0437d48f98a7e 0x2d740d88b4f0d76 0x23e43ee8af107ba) (w 0x1e443e687db094e 0x1a7c36189250ae2 0x1f641a9841708a2 0x2bc603589ca91f3)))) (q (q (q (w 0x5745a784ab07b2 0x5ac06c84bb097e 0x1d443b88013155e 0x51409b8141133e) (w 0x1f5447c85ef0f92 0x18dc21587910f9a 0x1ab434f89250d46 0xd4c20b8451129a)) (q (w 0x2c0c2ac48f98fb2 0x1f8447c8b6296bb 0x1bd44d688e70b22 0x134c5b245918fa2) (w 0x2c4c39746f58fae 0x33c23184810b86 0x5ac5398aa7069e 0xe441cd87510ee2))) (q (q (w 0x1f5c25481370282 0xc1c5af84be91cf 0x163c36c86091242 0x14e42a38ac10ab2) (w 0x1f6428383dd166a 0x10842df87e10fba 0x1bd43ee83dd11ce 0x1f6c2f687c9028a)) (q (w 0x1f7c2f287e30bd6 0x2d6425e48e78b22 0x24944c086af0da2 0x3cc231834f077e) (w 0x1d443b8899f02d6 0x5040a183910fb2 0xf7425485bf026e 0x1f8c0a286f50fba))))))) (q (q (q (q (q (q (w 0x1ac25689ca91f3 0x12f225bc4b702ba 0x1d4406b84b702d6 0x5043b88137155e) (w 0x18dc49085c30f8e 0x14e42ac86db0db2 0xf743c887cd0faa 0x1f240a2899f0026)) (q (w 0x141c59a87df0bda 0x10a421085bf0fb2 0x11d423c872f11f2 0x1f74473846508ee) (w 0x1f243ed81450dea 0x17942f685eb0fc6 0x12de2c887e10fbe 0x12da37ac2db0c15))) (q (q (w 0x2d3225bc5910b76 0x1b3437288b1067e 0x8040e782730c32 0x233c2af88e30ba6) (w 0x263c35786ad1356 0x56a0e7c5070972 0xe2448742738caa 0x234c19345918706)) (q (w 0x23e6060842c91cf 0x13124e5c3490d6e 0x105c2284ac18806 0x14ee536853a9627) (w 0x1f4c3f185e50fbe 0x11f42614b5f896e 0x2cd25b2cac116c7 0x131457083b70692)))) (q (q (q (w 0x16444944b6d94da 0x1f4c5b68b5e9253 0x23e45424b5f896e 0x2dbe29684a896db) (w 0x12dc3e9853b16bd 0x49405980cc896f 0x1b5419340b38246 0x1b5603589cc8a77)) (q (w 0x2d24545822315d1 0x81c1a68a310a2e 0x168c2d282e30736 0x281c30585310a66) (w 0x25c24e6c7d70a7e 0x7da574c6fb0cfe 0xe941038b57156e 0x14fc30585310a66))) (q (q (w 0x2d7e28b890e956f 0x1f2a5b8c5490c09 0x2d5e5ab8183126e 0x115a592cb250fbd) (w 0x14c220ec41d01b2 0xf4c5784b738a82 0xefc1e2841907b2 0xd4c1aa841d08a2)) (q (w 0x122423f834c86ab 0x11fe249834c8833 0x1ac59c4af18936 0x10741aa83c508ce) (w 0xd561e983d906a6 0x28c21e9c5410ad1 0x23e42544b3983ba 0x151c4d7860a91f3))))) (q (q (q (q (w 0x273655b89cc96eb 0xefa175c2eb064d 0xd4c55e868b06aa 0x2ade188860a86ab) (w 0x182a5bbc39b1545 0x18225bcc547060a 0x12da5bdc5a50602 0xe441aa4b7d8b66)) (q (w 0x14fc4e685310cce 0x12dc3c887cd0faa 0x1cbc53187c686ab 0x2bdc16682bf0f96) (w 0xc1c031809e857f 0x14740f086090816 0x18dc55749cd8baa 0x23e41c88ac30d1a))) (q (q (w 0xf44e685e30b46 0x1a4237870b0e5e 0x3844c48a8f00ca 0x16dc0a28b770f8e) (w 0xf7415f8159077a 0x1f7c4f783550fba 0x1f445be87d906a6 0x1f6c5bc8b7b1462)) (q (w 0xcc24c4c4b70fa6 0x5dc3a887cb122a 0xf7415f898902d6 0x1f441a983550fba) (w 0x2df44f787d90fbe 0x1f6c5bc8a310fa6 0x12dc3f187c916f6 0xb8405f8264857f)))) (q (q (q (w 0x12dc2da82be9313 0x1f7c2f285ed0bd6 0x2ddc23f42bf964a 0xf74576872f0936) (w 0x27bc1a983550fba 0x1f5c3e88b7d0fb2 0x16d423284b70fbe 0x1f8c3ed82bf096e)) (q (w 0x1f4c59285e50bd6 0xc34142bf8fbe 0xf0c37d806b00da 0xafa1aac353083a) (w 0x272c58b441d8986 0xafc20e8495090a 0xafe3ef84b70fae 0x182a20ec3911605))) (q (q (w 0x27362a3847f862a 0x2b82557c03d0245 0x243a570c3450692 0x100c1e94b038806) (w 0x2c96107860887a7 0x56a5bec5b909a1 0x14e44c74b7f81a2 0x2e0e49084be9703)) (q (w 0x26a5c2c5e70fb5 0x60c56b4b8780ba 0x15bc2a18b3895af 0x152c3034b398ad2) (w 0x12dc2d882be9713 0x2c141a488f8857f 0x5c40be8ad8896f 0xf1c1be8ab4960b)))))) (q (q (q (q (q (w 0x2e3621f88f09717 0x1ee603288f50f71 0xd345c7c39711f1 0x127a249c49b0926) (w 0xe7c5c58383171a 0x16d424985eb0fb6 0xafc3e787d70b66 0x8240fb44938fbe)) (q (w 0x1e4039899e8937 0x2e2e2a38606893f 0x2c1a5c8c44111e1 0x2ca41a64b0788de) (w 0x2e3e1a48b8e9653 0x12da595cb2b0699 0xd1447c44b7873e 0x15725c9c39f156a))) (q (q (w 0x2e5e25e8b958d62 0x2bdc5ccc2fd0661 0x168c16e86089737 0x62c5cb4b9d869a) (w 0x2e741fa870b1166 0x17b43e48b9b0f96 0x16d43ef87dd096e 0xf4429b82090a72)) (q (w 0x1f3c1cf8531076e 0x12de3eb89a1057e 0x12f435a86691599 0xa7457b87cb0316) (w 0xd343f18b910bc6 0xfcc29f85610e16 0xf441db84b707f6 0x14c429b82091726)))) (q (q (q (w 0x16cc15f87cf073e 0x124c3eb89a10b6a 0x124e3ef8b170fa6 0x114c228801906ad) (w 0xd342a28b348033 0x22ce02583ca896f 0x1272566c3a30a6e 0x2e4e29f859114de)) (q (w 0x1ee25b9c39916e5 0x267a5cbc8f10852 0x2b3456481f70286 0xe7c29885370412) (w 0x2c7e0608b1e959b 0x1ee447e4b9b91e2 0x23c420b80c108a2 0x236c25d48fd873e))) (q (q (w 0x2e761858a3091b7 0x2b3429883d11701 0x1f3c3ee8507073e 0x2e725c0c7d9057e) (w 0x14fc4f64b9d861e 0x2e042f287e313db 0x1f7c3e982bf0f9e 0x1f5c26984930fc2)) (q (w 0x2e2c5184b818b7e 0x2d5416382c1173a 0x89c1158618973f 0x2c025d1c32b1743) (w 0x12f43c987cb05fa 0x151c2ac86d91242 0x2b3429883d10a72 0x17b43f187c9073e))))) (q (q (q (q (w 0x1f3c3ee85070bca 0x1f643eb84d3057e 0x1e4e23c872f0b7e 0x1e4c2f28b2f0fc5) (w 0x1f843ef87d31702 0x6d427647938926 0xbf4170450b8a16 0x1f7c3c98b16959b)) (q (w 0x2c06070815e8f27 0x6043a883110c11 0x279a597cb9f0e16 0x2d525c0c29d16aa) (w 0x2a6c5ce4b45968a 0x23f43e84b559496 0x1f4c2498793135a 0x1f3c3ef85eb0fb6))) (q (q (w 0x254c35a8637057e 0x2a841984b9f8d56 0x1f2c59782fd0b1e 0x2e7c582872f15ae) (w 0x26b43f086ad119e 0x1f8c3e984930f26 0x1f6c2f687c90bca 0x2e6a550c7df0bd6)) (q (w 0x1f3c55084b907a2 0x124c3c989ad057e 0x1f7c2f587db0fa6 0xaee15d83308927) (w 0xf8c1e3834f16a5 0x17d42cb898f07a2 0x1ab44a988cf11c6 0x2b8c1cf85070d56)))) (q (q (q (w 0xafc3e785e90f92 0x1e4e3ec87dd0ae2 0x1d423dcc1430f71 0x1f43b8816b0262) (w 0x2cdc57c4aa1893e 0x2b5e06781630ee2 0xf2a571c37f078d 0xd7424f899f0746)) (q (w 0xfd624f83f5079a 0x127c1a68399118d 0x15a21fac7d707ea 0xfb44f5449f876a) (w 0x1644537834c918f 0x232435a49eb8a7e 0x2cbe0ee856e95f3 0x2cde1a183490939))) (q (q (w 0x98a5a9c051079d 0x49c3a84b9f84ee 0x2a2e2898a8a974b 0x1e4e2f387930fb5) (w 0x1a142c28b730d35 0x1e4c15f87cf170a 0x16c44d687e10fc6 0x1a6e2dc85bb0fa2)) (q (w 0x1a6c5b9c3f314e9 0x1f8c3c982bf0f9e 0x26b42dc87d10fc2 0x1f4c24985b10b76) (w 0x47413f8b38974f 0x33c06a872f0246 0xdfc1c0837d08aa 0x1aac4a98ba7069e))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c1f987c70976 0x1f8c3c982bf0f9e 0x1f442d889ad0fc2 0x124c2de85b90b76) (w 0x6045d243818fa6 0x9343b8870b11ea 0x28cc3e58b4915f6 0x1d441848a4a849b)) (q (w 0x1c2c0c381810e5e 0x1a74518877100fa 0x1f2c54d824d0a86 0x1dc2126c3f31466) (w 0x15bc4cf8aeb11fe 0xf2c1bf835d0746 0xfcc1c0824d079a 0x1e4c15f87cf0d36))) (q (q (w 0x16c44d687e10fc6 0x124c2dc85bb0fa2 0x9363f18b850fa6 0xe0634283db145d) (w 0xf3456b834f08a9 0x254c49084bb1542 0x2e042e986e90de2 0x1f3c1e883e70e16)) (q (w 0x26b43e885bd057e 0x1f643ee85070b76 0xf6e2d887e10b72 0x233c2f786d70ba5) (w 0x12e429c86ad0c16 0x141c1ed898f039e 0x15c43c887d50fba 0x26b42dc87d90b7a)))) (q (q (q (w 0x17cc2d887e10b76 0xe045a38b72839f 0xb6c2c643818a7e 0xf6e2ce84230c12) (w 0xf6c1a683ed0f69 0x18dc5b587c887db 0x1f1c25d86b50bde 0x16ec4d687d10b7a)) (q (w 0x73c1c087db0b62 0x292a1c0c2bf0f9e 0x6043e587510622 0x1a165a1872f0316) (w 0x1f2c0bb818315b1 0x1a1438583fb16aa 0x73c1c08b430e5e 0xafc3e78493049a))) (q (q (w 0x19d437141cf8fa6 0x156435884be849b 0x124e23684be8703 0x194342c34f1389) (w 0x24840af8455097e 0x1ba4378863712a6 0x25c020469b8de6 0x25e1b283ce8083)) (q (w 0x1aac31b895311f9 0xf443e984bf0d6a 0x1a7615f87cf1736 0x12bc3a881371565) (w 0x1b5e0e787d30fc6 0x2cd23c8cac7097d 0x26b23c9c3490a92 0x1f443e9869d0b66))))) (q (q (q (q (w 0x1f563ef8b170b7e 0x1f7c15f8b190f9d 0xf3c31b87b891fb 0x27d422e86b503ee) (w 0xf4429b87d1097e 0x2e6c1cf869d16ea 0x1b5c15f87cf0fa6 0x2c5c47e87d513de)) (q (w 0x18bc5cb47b98fbe 0x16d41b68a1116b2 0x2e4451a834d07ea 0x14fc0fb82dd0c12) (w 0x14dc29889f50182 0x23c41cf8b7716ea 0xafc3e785f30fae 0x1f544f787d90dae))) (q (q (w 0x1ee421b87d3096a 0xedc1a641cf839e 0x1f7c0e78b1687eb 0x12d6033860e839f) (w 0x73a317c3490a9d 0x2c7c25447b98b76 0x16e40e747d5872e 0x1f561db87d48fb3)) (q (w 0x163405f82db173d 0x263e2f787c891fb 0x1f3c2de8b1f11f9 0x263a47ec609057e) (w 0x153c47e83f307da 0x1814304820f0faa 0x134415f87cf0fae 0x1b5c0e7869d0fb6)))) (q (q (q (w 0xfb63ec87b90fa2 0x2b3234dc0e10d35 0x174414e89e703fa 0x1f240a087710d36) (w 0x15fc3e389930bde 0x1f3c3e985bd0afa 0x1f4434e87db057e 0x166c3f0858f0f72)) (q (w 0x7f636b81cf07da 0x29c41f6c6b10abd 0x16c44d6469b87ce 0x1f4c0e787b903fa) (w 0x1c2c0ba8ad0839f 0x1a7649b8b4483fb 0x1f2a358c5070abd 0x4b43b881770d3a))) (q (q (w 0x2d5c3a88b050e5e 0x7f43e981cf0dae 0x73c3e98b570ea2 0x24e426241cf8dae) (w 0x1f3c0e78ae103fb 0xcc20e7c7d7057e 0x167c30442bf973a 0x18142ee85688d3b)) (q (w 0xa0419845dd8a92 0x1c2e14086068daf 0x1d461f38b9514e1 0x1e5a3dcc1b109d5) (w 0x5043f247c9824e 0x1ff23ebc5e90fab 0x13c0cb47d98562 0x1f8611d821e8fb7)))))) (q (q (q (q (q (w 0x1f2247ec4a7079d 0x17a43f247c98252 0x11e41588b5a931f 0x3c0068796933f) (w 0xf7c38649ad8fe6 0x279e11e8218938b 0x8624d6c0091359 0x1dc10f4a2f83b6)) (q (w 0x292e11f821c9467 0x13e627c8567043d 0x882550c085079d 0x7d4559ca23038e) (w 0x2b4613b8608958f 0x12a256bc02f0441 0x34c4c64ad98182 0x2b8611f821e931b))) (q (q (w 0x2bae268858d0b89 0x1e5a57dc25b05c1 0x25ea582c13d0272 0xf0258bc5390722) (w 0xd1425249839306 0x9345a644a18942 0x12963f989ac849b 0xcd24d6c3f90989)) (q (w 0x2c7e1238b19858e 0xc2459cc2c10661 0x1f0612087c09687 0xcc25a2c23b0f8d) (w 0x1fc10f4b478612 0x2d5628081c6969b 0x40a5abc0b502ad 0x71a230c02d08c2)))) (q (q (q (w 0x233c4714b5983b6 0x2dae0de821896b7 0x15b25b9c0bf05c1 0x1ec4e24b758416) (w 0x129248dc7c71236 0x16b24e2c2c1058e 0x16625c0c57d0882 0x193c37182570bd2)) (q (w 0xeb42ac464f84de 0x1b1434583d5077e 0x1d321eac8bb0da2 0x9ec1324b858302) (w 0x2e5e29c855c972b 0x26925cdc6bf09d9 0x10325cec1a50466 0x250c1954b9f8766))) (q (q (w 0x2e9607d89309287 0x2e9e0cb81950441 0x2d4a4a1c2a51285 0x3ec0b140838106) (w 0xba40bf832896a7 0x277e09f89de9753 0x126e29b849b0a61 0x2eae39d80f70e59)) (q (w 0x24625d6c39f0a6d 0x28ea5d7c0f901ea 0x15343054a3b86ba 0xdae1bf836a9763) (w 0x15a2133c27704cd 0xed429b4bb38a2e 0xf845734bb58a66 0x20143878775176f))))) (q (q (q (q (w 0x2eee1f0855e9773 0xe025dec1f3039d 0x260c25f438187ba 0x114a5dfc3dd1307) (w 0x5d43884bc181c2 0x14c25e1c8210eee 0x17a443d4bc589c6 0x12bc25d4bc79012)) (q (w 0x2f2e4a78adc9793 0x150c2994bcd9782 0x1ddc59e8ac2979f 0x1df43c487850ef6) (w 0x2f461ee83c0967b 0x2f4e391823b1059 0x222400680090d71 0x8d4117800897ab))) (q (q (w 0x8d41178bd497af 0x8d411786fe97b3 0x240cb821897b7 0x340048195001a) (w 0x34004879a97bb 0x21c0b14bdf901a 0x2c2a5f1c0eb17c3 0x2c2e10e82190092)) (q (w 0x2c2a5efc00f17bd 0x3c5ee4be596e6 0x2f9e0f58be497bb 0x1e0c004800d0d51) (w 0x1e7a5f4c783001e 0x2094004800d001e 0x2fb6043879e97d7 0x15ac2b783b70aa1)))) (q (q (q (w 0x20404381a28aa3 0x2fb60408bec97df 0x207a46dc8db0ba1 0x83c1704bf188da) (w 0x7bc50682970a66 0x209c1a9881e97e7 0x2fde2dc85bb17eb 0x8625fcc27d05c1)) (q (w 0x26225fdc1dd03ae 0x2c943024bfd860a 0x27825ffc4d5164b 0x2e72600c22103da) (w 0x151c2994c038a96 0x2fe2603c1ed180b 0x182c2d54bf984ea 0xf7c1f388528b57))) (q (q (w 0x302e0e082209813 0x15ba606c087043d 0xf9c46e4c0f8806 0x14fc2b54c11830e) (w 0x21c0eb81c69827 0x55a60ac21d0432 0x4260bc4c50772 0x3066043807b0102)) (q (w 0x1fd260dc1d7043d 0xee40314c1d86a6 0x46a1dcc09b0146 0x3ac01b812313aa) (w 0x307e17b833093ab 0xb82610c2810c11 0x7cc29b4c238602 0x58c01588f6984b))))))) (q (q (q (q (q (q (w 0x23d647a8ba6984f 0x140a575c5b915d5 0xcc2614c5b9099a 0x2f72168c60905a2) (w 0x30ae17c82f717f6 0x2df2616c2c90669 0x3045b9858d03e6 0x8640f9855096fb)) (q (w 0xbdc6108330985f 0x11e40c387509863 0x30d60e2821e9867 0x85a61bc1bb1465) (w 0x30e611b81bb00ee 0x10161ff84050699 0x30ee012802b043d 0x30f611c823317d1))) (q (q (w 0x104620883430825 0x1ce03980790d51 0x7ea209c3dd0979 0x6945fd821f0096) (w 0x156a61fc1dd03ae 0x92c5f44c418a0e 0xbf41974c43848a 0x14fc5998a06988b)) (q (w 0x311e27a82189667 0x2f3e2b58207179e 0x181a624c051028d 0x1e2a625c5a50602) (w 0x1e1c2d88c4d8bd6 0x2cba627cc4b0a7e 0x17ac3c34b2f8a32 0x1dc661e877098a3)))) (q (q (q (w 0x1e2c3b88c1318a1 0x1302628c5190b62 0x31445f44c538806 0x17b43c54c4f989e) (w 0x313c3ba85b118a3 0x315629f8606989f 0xd322b0c5610c09 0x88c4644407880e)) (q (w 0x315e18986089193 0x17840f283890a45 0x178623987b08713 0xf2a3d8c39f0795) (w 0x1e3a62cc3f900fe 0x1cca62dc7750bd2 0x1cc262ec81708e6 0x103a62fc7fd08e6))) (q (q (w 0x148a630c08d00f6 0x11cc39e4c63870a 0x11bc43c4c6588da 0x1cea633cc650e92) (w 0xcd2634c85b08f2 0x103a635c235056e 0x652636c3450692 0x21a2637c13b027e)) (q (w 0x1d0a633cc6718d2 0x862638c87308de 0x70c4d2404b8096 0x694103820f0432) (w 0x170c5f8882e98e7 0xc245f44bf18b6e 0x7d40264c75861a 0x12e025821e809b))))) (q (q (q (q (w 0x182c02383bb00c1 0xb0c5f44c7782ae 0x16e43c54c798592 0x7840ed821e98f7) (w 0x2dfe0b28b7e98fb 0x240c383818b0efd 0x31fe0f98a929207 0x32063fc83dd0fd5)) (q (w 0x320e12082470949 0x492642ca59098d 0x321e57882c50192 0x28324d0c4df1341) (w 0x137c2694a0d89be 0x135e10684d689a7 0x271207ec0fd175d 0x240c5e142b98572))) (q (q (w 0x27160178b549207 0x1ca5aacc6518d1 0x3c37f407380fa 0x193e2ba864e80fb) (w 0x2c5237fc3f31765 0x6b46014baf81d6 0x2f0e0d68bf29767 0x2752576c46f15d9)) (q (w 0x6bc64349d5834e 0x1ed61a187b497e7 0x40608080070209 0x2e72082c26116f9) (w 0x1c4ea4261835a 0x267e0c4899e93ab 0x16ba5bec2090a9d 0x2da22d7c2fd05ee)))) (q (q (q (w 0x5ac3b54b698afe 0x20345ef4b9d90f6 0x14003814697bf 0x31661cf8c589807) (w 0xcc2632c02b02c5 0x16e43fa470b8e16 0x21641ef872698d3 0x1c141ef8758990f)) (q (w 0x322e10481fa9913 0x322a646c52d00a6 0xcba645c2190096 0x15aa647cbdd0566) (w 0x226a648c4e109c6 0x99a649c85906a6 0x1c012829b0b7a 0x32560be875684cf))) (q (q (w 0x22ba64bc04f1615 0x2fa264cc89b0a0e 0x14c0fb4c9b8616 0x144264ec5330a62) (w 0x3e45d345118d92 0xe7c4f040f581ea 0x1c641f088488d93 0x328603d8162993f)) (q (w 0x154a651c39f1171 0x22aa652c533176a 0x2282653c8970a0e 0x2e9a654c8930a0e) (w 0x2f5c0068cab801e 0x1722656c22f046a 0x3c3734caf92a6 0x32c64468009001a)))))) (q (q (q (q (q (w 0x127a5cbc9ab172d 0x7cc5f2449f8766 0x32d60f682189967 0x27a1ddc3bb00c5) (w 0xbdc5ee4cb780fe 0x14fc55c4cb985f2 0x28de1248a369977 0x2e2265ec54b0c15)) (q (w 0x173a65fc54b0b56 0x7cc2994abf957e 0x34007819a9983 0x1f2661c4df0012) (w 0xf8442a4cc584b2 0x280c1e74cc78e46 0xe1428f4a038116 0x1fb2664c5e30982))) (q (q (w 0xe145714ccb98be 0x141c2e74ae38a3e 0x25e0458096999b 0xb82667c0770441) (w 0x2e8433b4cd184be 0x33562d5860699a7 0x182466a862f0b59 0x18bc1068cd48c5f)) (q (w 0x3294106853299af 0x336e1fb856e99b3 0x2c2a66ec23516d5 0xd4c3bd4cdf8286) (w 0x2be1a980ae99c3 0x3372671c5e518f5 0x3544774ce583e6 0x330a477c2ab08e6)))) (q (q (q (w 0x2eaa673cbf917f6 0x1cb25d5c44d01f6 0x2439f800d001e 0x243764ce98e7e) (w 0x33ae441800f001a 0x33b60078009032d 0x3c00680090f49 0x25f40e7484d909a)) (q (w 0x65c4f38a3099df 0x33c6185830f032a 0xafe648823d057d 0x33bc187830b0012) (w 0x33c44a4800c99e7 0x33cc677830f0616 0x33c415f800e99e3 0xafe677830b061e))) (q (q (w 0x30b2677cb0b039d 0xafe15f8cf18492 0x6540cb89e715ed 0x152c006800f0012) (w 0xafc16482c309c6 0x2bde17e860693cf 0x8f4679cc9117b9 0xafc16482c31462)) (q (w 0x15ac2ef8b889463 0x28c41878243057e 0x17ac40842bf93ce 0x34439d45df8bda) (w 0x2449849e781c2 0x42518c00d001e 0x1c0a5c4c6df0302 0x18267ac18102fa))))) (q (q (q (q (w 0x872030c157008e 0x33de002802703f6 0x1ccc3ba80d3100d 0x1cc406987ec99f3) (w 0x5c438c4cfb93ce 0x340084cfd82da 0x28c64378a3099ff 0x3400780090d65)) (q (w 0xc2c198487f90fe 0x2f560078bd49a03 0x16f440380e10fc9 0x23645bf4d038b76) (w 0x3416070829291b3 0x1bf20f7c1ef1809 0x5bc1934c0586a6 0x19443724d07854a))) (q (q (w 0x342611d83328ca3 0x292a685c4450945 0x9041994a4b80f6 0x343e1a983c29a1b) (w 0x9563f68cfb04a9 0x87a688ca23039d 0xac45a04d138376 0x2f8c09489189683)) (q (w 0x345e48b84bc9a2b 0x2f9268cc23b0fa1 0x8dc3d44d1b841e 0x11dc5564d1d8462) (w 0x347e4af8326955b 0xa8615482a10c31 0x156a690c12f1231 0x1ec22ffc5cf0bfe)))) (q (q (q (w 0x211c38b8d2380fe 0x34961e883dd07ce 0x87229ec3b10a79 0xe7c56c4d2783ea) (w 0x34ae1c88bd09a53 0x2b22696c08b13c1 0x70410f4d2f918e 0xe7c5644d318116)) (q (w 0x34d632c828e9a67 0x34de11c82330f51 0xe662a083990a69 0x34e62a0839b0a69) (w 0x2a0c69dca910985 0x34fe42d87171a7b 0x1cec42f817702e6 0x132c4fb4d4182de))) (q (q (w 0x350e1168bba93ef 0x24640bf81270eb5 0x1ec04380810e2e 0x351e02789189a8b) (w 0x351a6a4c5e9100d 0x351e05d821d1876 0x5fc39d8d150eb5 0x35140b180bb030a)) (q (w 0x35160fa85369a2b 0x1ea26a5c30d0f51 0xcd41868d4d858e 0x1ed26a7cb430666) (w 0x8bc3d44d5187d6 0x353e6a78b43046a 0x354e03281b3042d 0x1cea6a5c3091a95)))))))) (q (q (q (q (q (q (q (w 0x5ac0b8875b1a9e 0x2d1e1618b469aab 0x183a6abc5b112bd 0x9d44be4d5981ba) (w 0xc543d4427584ee 0x355c1934d5b8626 0x144c6094d5d903e 0x8e434e87a89abf)) (q (w 0x29042ae4d618466 0x358e33289ab1483 0x21a44af858f139d 0x35962d086050ad6) (w 0x14fc6b3c5ef10c5 0x271a6b5c60b1ad3 0x35be2e78d6d8a0e 0xf9c1f0848b10b5))) (q (q (w 0x2d842ae448b90be 0x26ac6b7858f0916 0x35743318665119e 0x16c438b886912be) (w 0x356c11c823710ca 0x2d86111857105c6 0x35766a48d6110d5 0x1c5c4d5848b0ab9)) (q (w 0x1ea419582370cca 0x167c29c820d12be 0x88c304860b0b36 0x3574432848b903e) (w 0x2d866a4886b16c2 0x10040918c3b011d 0x231c201834d093a 0x31f40f3859d0096)))) (q (q (q (w 0x18142d081e503b6 0x217c2b6856b1692 0x352443588071ad2 0x76e6a4886b1ab6) (w 0xc9c33188cf1add 0x16842c7886912be 0x15c46a4886b0c0a 0x35b42ac41e7903e)) (q (w 0x17bc4d588631a4a 0x21a44af83270cca 0x34ea6adc81f0ae2 0x35762f788630a8a) (w 0x14e42d88d5b10b6 0xb8c403885f03ce 0x76c4328d4910d6 0x31c08341db96c2))) (q (q (w 0xfc67b8123024a 0x1ea46458c3f1352 0x167c2a4853f069a 0x32f4304860b0b3a) (w 0x79e42f8d4910d6 0x8241088b571615 0x2d5e2b889c69353 0x1bbc4d58d250ab1)) (q (w 0x14e45ab85070b9e 0x25640914d6190b6 0x322c59b8cf703b2 0x1ea46b0854f187e) (w 0x163c2cd88691352 0x18242cf88650c16 0x2afa4accd4910d6 0x2d5c264850707a2))))) (q (q (q (q (w 0x14e442f85451522 0x166c43489591ace 0x201c432860b0b1e 0x257c6a4886b0c12) (w 0x352443586090b36 0x25661f18cd28993 0x2d840ed81e70991 0x79e5038d6683b7)) (q (w 0x167430184030ad9 0x14e42d88d5a8993 0xba46a4886b0c0a 0x219440f88070eb6) (w 0x349468b88609353 0x218c4d58921099e 0x11dc23a86650cce 0x24fc19382070bde))) (q (q (w 0x180c434895f062e 0x20d42c7859b0b3e 0xba46a4886b10ba 0x216c40f88070eb6) (w 0x358443149a99352 0x166c434895f0bde 0x2194304860b0b1e 0x9c5ac4abf9ad6)) (q (w 0x218c599831696af 0x57403285ef1442 0x355c193865f117a 0x1d6c1748d4910d6) (w 0x21925acc81f100e 0x26a642d8b591352 0x18145acc85f1ab9 0x2d864038d4910d6)))) (q (q (q (w 0xc9c5108a990cbd 0x166c2cf895f062e 0x207c1748d4910d6 0x26a45b088070eb6) (w 0x182a0edc77d03b6 0x201c0ed8abf16b2 0x156a0edcd4910d6 0x26a628385cf1402)) (q (w 0x33ec54cc8c1064d 0x1fb439d82a50efa 0x18c416b8a64957f 0xa9455f8a6582b6) (w 0x1cec3be8cfb0fda 0x76e403881f03b6 0x219255fc3b71521 0x24e42604b599ad6))) (q (q (w 0x334e2f6886696c3 0x76c6694d17900e 0x207c3be8d41100e 0x281a6a0c12d03b7) (w 0x351c0b14d5b8b1e 0x357622381569a8f 0x69c14281e7049d 0x3524435820b062e)) (q (w 0x219411f88071a82 0x218429c88691882 0x21ac2dc86050b62 0x79e33289ab1a92) (w 0x201c3ad82e90652 0xc5c1428223103e 0x17b4433820b1a82 0x8e44324d61900e)))))) (q (q (q (q (q (w 0x83424587a91ad3 0x3584304860b0b3e 0x352443585ed10ce 0x34f442d448b900e) (w 0x34540c18d3e9ac3 0x76c40f885f0916 0xc8a245cd410eb6 0x5ec3f682a503ce)) (q (w 0x1d6c174848b0e76 0xa1440f8223100e 0x334c1058d41062e 0x31046b441e7900e) (w 0x14e410688690f52 0x182c430859b0b3e 0x334c11185b90c12 0x26ac6a4886b03ce))) (q (q (w 0x1fb415283230cca 0xba4245873b02f6 0x88c4038d410eb6 0x69c0e341e7903e) (w 0x83c6458cf7062e 0x35244358d650a7e 0x347a191c1e71a82 0xc8c37985b10cd2)) (q (w 0x201c6a0875b05d2 0x26a2191c5b9103e 0x1ec4ec8717045a 0x16e443085711a8e) (w 0x198c33288cf1356 0x21942d8895f064e 0x76c6a4886b0646 0x201c6a0875b05d2)))) (q (q (q (w 0x201c66981e7103e 0x173c2838b5883cf 0x257c1938663119e 0x21842c7859b10d2) (w 0x352443585b90c12 0x201c6a0875b05d2 0x201c66981e7103e 0xc8e2cd860883cf)) (q (w 0x60c38b8d610e75 0x217c0f38d1502f6 0x35043ad81db103e 0x79e2f689d683b7) (w 0xc2c304859f19a5 0x201c11782350f52 0x122e0ed8d4910d6 0x26a60f28c13187d))) (q (q (w 0x352443583110665 0x30841974b5983b6 0x26a419a4c218616 0x322e18787a9187f) (w 0x2c7c4b884b50e2d 0x37425684ab08ee 0x12f425f80d719f6 0x18dc490815b02ba)) (q (w 0x217441a86db0db2 0x12d642d87ed0f4e 0x211c58f8a7b0e2d 0x12a44788c670722) (w 0x18142c78b810f22 0x141c25a85590a72 0x17b443189c71a4a 0x308418787a90bde))))) (q (q (q (q (w 0x2194434885b1aaa 0x2d643ad8c211916 0x352443581db0916 0x151c6b344b5900e) (w 0x319c46c4cf78f52 0x163c67b82c70e76 0x21a43f686090c16 0x21ac5ac875b1842)) (q (w 0xcbc14e88071a92 0x12d624584b503b6 0x21ac0ed8c211915 0x17b44e348d99a92) (w 0x1ec38b873b1822 0xcd46a3829d058e 0xc3c3d4885b10d2 0xf7446e4b5990ca))) (q (q (w 0x201c46c8b589917 0x122c25a877d1842 0xccc0ed8d4910d6 0x7ea25ac48b03b6) (w 0x86402584c9140e 0x18141e88b088993 0x2366232858f0982 0x219428385d30b9e)) (q (w 0x218414981b30992 0x16e4467861b1356 0x2dfc43386310c66 0x33ec403885f04aa) (w 0xaac188875b02ca 0xc3c3d48b190e76 0x122c6a4886b0616 0x1fb443481db096a)))) (q (q (q (w 0x163c66642558efa 0x122c12a83328993 0x318410f425583b6 0x2c640eb89a914d6) (w 0x29b4262830f0f52 0x95453383350666 0x76c6a4886b096a 0x76e40381e70916)) (q (w 0x35620f3c8cf139d 0x76c3e8425581ae 0x122e2d188c683b7 0x15b225ac59d0c11) (w 0x102426249cf8a7e 0x2d6667d877c9613 0x13142618abf167d 0x30860278536957f))) (q (q (w 0x11ea67bc5e510cd 0x14d223dc63f0d4a 0x101a352c205041a 0x30ec48c44018802) (w 0x347e2f38862880f 0x2caa4d4c2391351 0x359c40346718ce2 0x174c21c85989a4b)) (q (w 0x16f466944398b9e 0xd3269fc1db100e 0xc7c6204d418a36 0x1254261431f8a0e) (w 0x1df468a87d09a8f 0x22842f388ae9a2b 0x355615383269a93 0x1fda6acc2a70ea5))))))) (q (q (q (q (q (q (w 0x24fa6b0c7ff0bce 0x7ac2a84d658bee 0x11b41ef88569acf 0x73a6b4c4bb097a) (w 0x17944554d6b83d6 0x35be2f388729adb 0x115a6b8c08b043d 0x73a6b9c3370676)) (q (w 0x14642b74d75843e 0x30d60458c349aef 0xcaa6bcc219039d 0x35f61518d7b8452) (w 0x2b726b5cd6b05c1 0x36060708d7f92ae 0x73a6c1cc39039d 0x179444f4d8599be))) (q (q (w 0x30ec0e74d878bce 0x362e11b8d129b13 0x333a6c6c9531781 0x363e0e78ccf83e6) (w 0xd4423583d9151d 0x3646045822087b3 0x35a425d846d0e49 0x1da464484929ad3)) (q (w 0x22bc64384929913 0x321e6b48c89095e 0x302438a83dd0e41 0x35a62f286b89913) (w 0x7c40ca4d93925e 0x22b42f588a29b2b 0x35b66b688ae9b2f 0x36660f582310439)))) (q (q (q (w 0x1f664f287d90e61 0x293e4f28a4f0e69 0x113467d80d50e55 0x8dc0dc821e9b37) (w 0x33b60068cec9b3b 0x367e42885eb10a9 0x2f520fcc1f905c1 0x36862f58bd59112)) (q (w 0x1c3265ec3051979 0x18ca6d1c725054e 0x146c2b74a0f941e 0x14c29683a69b4b) (w 0x369e2f588a4874f 0x220a6d4c3a50a69 0x11240664dab8bd6 0xfb420940b5816a))) (q (q (w 0x112405b43ed87ba 0x12b42558676816f 0x36be05881909b5b 0x137626e84d90b99) (w 0x34822fec5fd1ac9 0x50c3d24d218266 0x3c67f47a5828a 0x12bc3b34cff8012)) (q (w 0x22a42f488129acb 0x36ce2f688549b63 0x46a6dac0650135 0xaf45574db78192) (w 0x60c0c58704955f 0x26044a980ae9b73 0x22a42f3889c9b77 0xa9c23685d29b7b))))) (q (q (q (q (w 0x37061a984f09b7f 0x1da26e1c2ff0f51 0xa9c42b4d599ab2 0x32c0924dc58fd6) (w 0x2400786de9b8f 0xc4c5ef4dc9801a 0x3c3674315862a 0x1d626e5c00d0012)) (q (w 0x83c2a847598306 0x94414a4dcd8ad6 0x37460b587569b9f 0x33b26e9c5ed1001) (w 0x5ac3aa4dd5840a 0x2f7c2f78cea9baf 0x20542f7889e9bb3 0x17ac431489f8bbe))) (q (q (w 0x32fa6eec8671bb7 0x17bc4284ddf861e 0x333440b4de1900a 0x330a6f1c80f1026) (w 0x37626f2c30f0616 0x22826f3c30f0616 0x1dd26f4c8170bde 0x1c126f5c7870bde)) (q (w 0x18226f6c16b02ea 0x17a44084def8616 0x17bc2f388189be3 0x37d65ce878e9be7) (w 0x37de3f285ef0fed 0x1e3a6fcc2f71671 0x2ce26fdc7870bce 0x2e143834dfd8616)))) (q (q (q (w 0xe4453d4b859bda 0x2f7c2f487c49bff 0x17b42f488ac9c03 0x20642f288149c07) (w 0x59c3ae4e059c06 0x382617c8d0c9c0f 0x382e0bb81710e69 0x38360bb81890e55)) (q (w 0x5c4381824119d1 0x5ac3944e0f82ea 0x5f43a64e1182e2 0x2a2a708ce110e56) (w 0x22146e54a8b8a7e 0x384e1a988949b97 0x205a626cc4d0f0d 0x33b45664e1588f2))) (q (q (w 0x386638d8cfe9c2f 0x33d439481870e09 0x33a40be8dc899eb 0x34361878d0c9c37) (w 0x1cca70ec507104d 0x11bc4354e159c2a 0x91c6164e1f8e96 0x5d40c3872a9c43)) (q (w 0x1c1c0b887029c47 0xadc4934e239c46 0x38962f28bd4924f 0x386c674817d0ebd) (w 0x214c608884e99d3 0x386e39c88570e2a 0x37c2713c2410659 0x6ac6ef4df19be6)))))) (q (q (q (q (q (w 0x327629f8c9c9bbf 0x228a6c3cd871b2d 0x224a6cbcdf31be2 0x389a6f8c80f0bde) (w 0x38943e24df3861a 0x1a9e18686a69c4b 0x389e42a83df0e45 0x205c714c5e9115d)) (q (w 0x22a42f288a49c57 0x16ac1878b8a9c5b 0x2f7a2d5c30f0a8e 0x38be5ea8b8b8bda) (w 0x33fa718c507109d 0x5d46f6871b1686 0x37b61cf849a99ff 0x3722719c1970a6d))) (q (q (w 0x17944354dc98ebe 0x31c663888629c6b 0x38de399846f100d 0xeea4bbc30d12ed) (w 0xa1c05a43bb8422 0x3be0778baa816b 0xc525d5c28b1b35 0xbf46f34315860e)) (q (w 0x377e15f8dde9b37 0xf4a2d5c1ab0b55 0x9c13343d38696 0x379e7078e0a84cf) (w 0x14424d2cc911349 0x6ac65f451189b2 0x14f626d853c997f 0x3812126c4dd0499)))) (q (q (q (w 0x16743de4e0f828a 0x38ee1ef83c09c73 0x14cc17084e300f9 0x82467649a7934e) (w 0x385e03e8e169c7b 0x1a6a71fc5ad0c11 0xacc6804e418a0e 0x39164798d0e9c87)) (q (w 0x2012670cce10f09 0x2eea723c80f06a6 0x2e446364bbb9c8a 0x182448685ad0982) (w 0x39262f6870e9c8b 0x23c442a4e4b8e46 0x393e2f687329c9b 0x17bc3994e518e8e))) (q (q (w 0x24946874e538e86 0x395e1598c1e9cab 0x131214bc29705c1 0x27c272cca6b081e) (w 0x317440349f181f2 0x35766ae84c29cb7 0x1caa72ec16d0e09 0x5943b54a9d953a)) (q (w 0x5943b24e5f8f1e 0xbdc5ea4e618f12 0x22dc47c4e6385f2 0x59472e4e65898a) (w 0x12445604e5d953a 0xf846874e678986 0x2eee1f08bba9cd3 0x32926b9cd731069))))) (q (q (q (q (w 0x11cc3a14e6b841e 0x235c4714e6d90c6 0x8d40e748d79882 0x39c60dc89789cdf) (w 0x269a739c0f10535 0x11b440449a783e6 0x7cc6524807900e 0x2b6435c4e7585f2)) (q (w 0xcc41598e249cef 0x361a159c22f046a 0xace4f782b31cea 0xcd417c82b71c49) (w 0xace1598a670666 0x73a5adc46d16b5 0x1dfa159c5c10566 0x381e5c287191c0e))) (q (q (w 0x33ca159c2b31c09 0x249c0e7823d14ce 0xccc63981ce924f 0xacc49381ad0486) (w 0x21ec236886a8487 0x90e2de82428567 0x1d12493c30d12b5 0x1794454495b9cc2)) (q (w 0x33ce2f288ae98e7 0x12a2712c1650eb9 0x5943b34e61884e 0x8d47384e758e8e) (w 0x269e17e85ab134e 0xbf41998e5719ad 0x90c0e789ef134e 0x8f45d98c8e934f)))) (q (q (q (w 0x16f44d34a37946e 0xbf44ba81cf146e 0x5e438349a78486 0x28de72e8a9d0e9a) (w 0x21da54ecdb31009 0x1dd2647c8090bda 0x17b44074c5198a2 0x1c1a6d9c89719af)) (q (w 0x39063c6877f1c82 0x229472bc5ed1025 0x219423688749cbb 0x17b440b4e71914e) (w 0x201a73dc8ab1cf3 0x323c73d846d19a6 0x39f6403881699a7 0x396c6f485ef1cd9))) (q (q (w 0x3a0611a83349cff 0x257463589a71c5d 0x16f41218e43039e 0x269e2f788728487) (w 0x17041214c6b9012 0xccc26b860a8487 0xcb2721c311098a 0x7ac6764e83848e)) (q (w 0x349e0388d269d0b 0x1cb2743c1971949 0x1dda744c79f0562 0x35a2745ce0b1c1a) (w 0x61c3884d699c1e 0x2fb40c58c189d1b 0x3a3e0c4872c97db 0x3a4640081890e65)))))))))) (q (q (q (q (q (w 0x3a4e0768bed02c5 0x22225cbcb970a69 0x17ac44e4dab9b56 0x3a3674687349d2b) (w 0x1d5c076817d0e69 0x3b6024812902c6 0x34fa6e8cdd10eed 0x36b274bc46d0b86)) (q (w 0x20b274cc4131742 0x3a6e40085ed0b7a 0x203c2f685bd112d 0x27ce0fa89f29d3b) (w 0xf441ee8a9f109d 0x3a862de889e9d3f 0x14e42658b9b0ab5 0x6cc75085350a6e))) (q (q (w 0x141c58582210446 0x13c02480510016 0x1e825cdc1cf028a 0x2c2c29c89990446) (w 0x37c474f8535026a 0x13c0a28b9b104e 0x73c121800b00a2 0x17b42de86b89737)) (q (w 0x17ac4164e9f8f36 0x17ac3a34ea19052 0x10745394ea38e86 0x3a961ee83530702) (w 0x2a72753c5ed1009 0x3aa64f78d291d4a 0x3a9429b839f0f49 0x1ae42f586ed03e6)))) (q (q (q (w 0x66c48c846d0b7a 0x1acc2e18e9f0a0e 0x227c7548d3e9d3f 0x3a5c28385bd0b86) (w 0x2e6c74f81431d3a 0x5dc3a64b9b839e 0x37466e88e978306 0x3a7641381770f09)) (q (w 0x4a40c181890e51 0x3b60058e9301da 0xe2e08f838b0235 0x3a7e3cf81770d51) (w 0x4ec3cf8e931d1d 0x4c474f40ed81da 0x2e6c0768dd1026a 0x2292076c1cf0486))) (q (q (w 0x2e6e40985ed0b7a 0x369e44e85bd1b4d 0x514747c1430d9d 0x1b9a076c0ed1736) (w 0x1b9a749c139027a 0x3b40a18ea5828a 0x3aa42de8e7a9d53 0x14c45940ed81da)) (q (w 0x39e073829a80a7 0xd32459c2af1af5 0x81c65f474f8e9e 0x8626bdcc9d13fe) (w 0x982754c2390372 0x81c64e4eab8a86 0x8e46d24ead93fe 0x231a6d2c34d118e))))) (q (q (q (q (w 0x9ec5684eaf8842 0x2fd65fa881c95a3 0x224a67bccf710d5 0x391a758c8970bd6) (w 0x1d5a723cc930bd2 0x364a759c831095e 0x361c4f789f50286 0x27d40cb4d939c0a)) (q (w 0x17ac3764eb593fe 0x51475a8eb78d72 0x3b46c989ef0286 0xc5a75cc89f1d6b) (w 0x65c599860b0262 0x27fc6bd89f504c2 0x364c75a8eb90a7e 0x16f4076824313de))) (q (q (w 0x1bb42f7879a84c3 0x3ad62f488589b27 0x3ae60c581890e05 0x1c4275dc1830dbd) (w 0x3af66dc87570302 0x3afe3c181771049 0x1302760c3910df9 0xc5c3044ec387e2)) (q (w 0x9f414d4ec5964a 0x126c1b289ee9d8f 0x3b26002839f13f2 0x1ce2696c1c11a59) (w 0x7747424ecb82de 0x1812742c21f0442 0x17fc1924ecd8a8a 0x22ec33486d10dd2)))) (q (q (q (w 0x28d43de43258d8e 0xe761ce84a88bff 0x3b3e1a483b511f1 0x138627084e30ad1) (w 0x12a21cec39d1509 0x3b4e5428ed1874a 0x121452c83b7167d 0x3b5e29c87a09dab)) (q (w 0x2d6276ccbbd0a65 0x38e449c4b599756 0x38e61fb8bab87d6 0x2c5276dc17f0e05) (w 0x109c35b4b1581f6 0x11f44a484b714b2 0xd242118a849dbb 0x3b8623987389dbf))) (q (q (w 0x3b8e0bd81850e09 0x3a1a76dcedb0e51 0x19a43844e878342 0x3a1e0cd8e869dcb) (w 0x1fe2773c1d70669 0x3ba63f5870d1a86 0x3bae09c813d0d9d 0x2702776c1f11565)) (w 0x270619a8333136a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,8296332496021207130562548075782162),(11,827042477460455760500823244872),(12,846849518089030855946956030024),(32,7379494858986439647366),(33,14352192925980401221638),(37,96768768655499),(38,1062978716488294539),(41,114363102224523),(48,7527118353371980005520),(57,932325396946477086),(62,1026919683100868776),(65,113812742332555),(68,113810125037703),(75,1040445326933483655),(87,465561775529117575319551556915063255744546),(89,65289816507438526236926088),(90,16442949781),(91,134702188167317),(115,6789226075724599992467),(118,9150666050926625734753),(119,968361341193633816),(122,6752296548333794738314),(126,824246153117778006),(128,963870386419859607),(130,9003105586046356021395),(198,80273610948643),(200,4316799350066922192914),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209395299),(219,1324114368224616454),(227,1035927981128999046),(231,174),(237,117660227911766),(243,1896143544348737592),(247,1139539913509134509),(251,837765199746654346),(252,8633923006042299809964),(253,1053944578930204810),(254,125359426797775),(289,16644579511),(294,62476231120297846563851675032787419202),(298,117570471175457090184601610),(299,11289920815357093109778),(304,1117019163707097185),(305,837769598330101906),(306,1089971177462849682),(307,6973707030560253272199),(308,1089973376620322962),(313,3579082725447983947798),(314,1085473625216540847),(331,846779546699489450),(336,123617129618052973334986786),(345,9298167937122211668057),(348,869296444452053046),(349,136902151209143),(351,139104932995265),(360,1139516821214773400),(361,9150454358654328406168),(373,11806479192865622130720),(374,7084252354570109820987),(394,1139514620849135674),(399,7627097171416228316220263823319101),(401,139104933011644),(402,888878731603387024313852297264),(416,14794739153262386675778),(426,3813882065300745560857892824355396323750723615),(427,12027736546106405347334),(428,12027736550504451858438),(432,1040449725315760270),(437,1049465171377447046),(448,34156139369260888915304480),(452,131957033476281),(453,55616786497414924738887814),(458,1486246156249423882),(460,1085496716705767594),(462,128656954998923),(467,130305953980587),(476,53199082445646305766228104),(477,130302598029450),(489,8892389116998885998797),(490,13245271208861257801798),(492,3579060206902842753046),(493,1139544311555858619),(502,34155991763780352463994912),(503,1026937277300465809),(506,1067478470241165512),(512,1085492868750647441),(513,1085492869623087313),(514,1026944424327389329),(515,64684025391509564325707862),(520,1080987069898670224),(521,12987016787981905813536),(524,1121521666105204940),(526,129207783759947),(527,1522279351851835410),(540,931043344219167655751412285492),(560,896316391606640786),(573,2434136767347830231678982132613144),(575,139104060022941),(576,1026940026482163865),(581,76473745672688417816322255),(585,12987052816778589241376),(586,1121521666642092236),(589,8670987639222433071242),(591,132506722083019),(592,1117015867454570648),(594,819754099772031030),(600,307039356319737415769300418588),(602,139104530112700),(603,76473708765686172980248776),(612,13873054991866326212664),(614,16242262243),(615,1094504467595583658),(616,15705358563),(617,1859799),(618,136355885244595),(619,130307833077937),(622,206716307021912),(624,16175112400),(636,8892380109248801398926),(639,133056142303399),(645,13208413748962376736809),(648,297137347494716228791800496162),(655,1080992019110232232),(656,1117020816129196200),(657,1117024664621220008),(669,11807055682205630529568),(670,307042076882487431396084695084),(679,1080994218401956012),(680,9298244509318241452204),(681,1135039063399170220),(688,1139544862318469329),(712,1139543212648243401),(716,13724936101522781667380),(720,139104933011692),(724,1135043461982863572),(725,9335169527061300125869),(726,1117027414004367540),(727,9150688559029829476539),(740,124526480408516941180502096),(750,9335174030109963845837),(751,15704998003),(752,4464634531228745654297),(760,1751968432419323962),(766,37783396393906147640672288),(767,626470808745980219519321866386),(775,14351864145614343323654),(776,8486466158039661658246),(777,2312442300355490579888528234397714),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,3449143),(782,34155991687204313848217632),(783,1932097572630560800),(784,3547451),(785,1860017436120989718),(786,3350805),(787,3449113),(788,3514649),(789,3547417),(790,3416349),(791,626472622208523650349258932396),(794,3514655),(795,3547423),(796,14499591230488700059682),(797,14647165183078376472610),(798,14794739135668052885538),(799,14499591248083033849922),(800,1783493629810917434),(801,8265010638717283434592),(804,3350823),(805,3186995),(807,1819518576525467666),(808,3055923),(809,1085495067505336495),(810,1292586425543950368),(812,3547447),(813,13872496542762075086873),(814,80273610948675),(820,3547457),(821,3187015),(822,2515308503280075497729613917339700),(823,1837536825339363386),(824,626472924403067052013064569032),(825,3219795),(826,14942313105852063088706),(827,15052993570294320398402),(828,3219829),(829,3318087),(831,3187019),(832,3318091),(834,113808983597127),(836,238046415151126),(837,3514703),(840,3187027),(841,3252579),(843,3318099),(845,34155991763778151360233489),(846,139104529907893),(848,13208413754460270772294),(850,129206173704365),(851,8412584596254762442891),(852,711649014735487006),(856,13577348635934461657136),(857,1035908187906162790),(859,15772303565),(860,1089951383434608754),(863,3023207),(864,3449191),(865,3481959),(868,62569401380916734968578186),(871,1080944184179867760),(874,136126074233601554334350604022784301588486),(875,134703127953589),(879,702641815480746012),(883,1116972981198831736),(885,1288072926284996625),(886,1053922586415644778),(890,139104060137651),(891,436897547668414481),(892,122408203798455938494070850),(893,100957481266335730660638790),(894,2914918868503589281806),(895,1121528814205788361),(896,837771247731761298),(900,11806208973589243494429),(901,1139540461050364085),(918,684627416971264024),(935,626472622171585122908642083016),(936,34156139337730741036646417),(940,7600761173241754034209),(951,1950094376806252576),(952,1085466478122352670),(968,36574286156395326617550880),(969,1139547061408899277),(971,819735405792378934),(973,837749804301860922),(975,864771402066083904),(976,34156139261156903793066016),(978,113262248116302),(980,963869287847886934),(982,2941271),(984,129206576603278),(986,1035945575999725773),(988,108211921663782136115421254),(990,1139544862251368652),(992,106114483200145),(994,1135006073687965820),(996,819742553893027894),(1002,100066228912182),(1003,100066229461046),(1004,1116992773347090489),(1005,11476811910),(1008,869290946491195534),(1027,8265105217604838694970),(1062,927840490828922958),(1087,1035926881885814886),(1096,7121285487298574753916),(1103,16242262202),(1112,13429788191944845393964),(1113,11806461178465904492561),(1114,12322934001327489499206),(1115,1026940026280878283),(1116,113813011112078),(1117,3383655),(1118,3383583),(1119,2629919),(1120,176473763995670),(1121,9150621011627119288416),(1122,1292568831210160160),(1123,1085492868750647503),(1124,1950155949793017888),(1125,2941215),(1126,1292568830941724704),(1127,3449209),(1128,3088705),(1129,1445722008624889912),(1130,29319845722928921377816598),(1131,36574286196933771584536624),(1132,111230510470421426278826073),(1133,36574286124867380446691360),(1134,299615645461932312132019552281),(1135,36574286124865180886564896),(1136,12986944725439260139551),(1137,13872496542763753201752),(1138,2892063),(1139,36574286156377732552261664),(1140,299616249371394748043296497689),(1141,8855148803293056737310),(1142,2028448957264014187371642338213922),(1143,4464580488031405129753),(1144,15772303567),(1145,3023183),(1146,7637740263871517638790),(1147,1058448728514674830),(1148,133055269994698),(1149,1103515515208163530),(1150,116012369887374),(1151,10671513742),(1152,139104597057723),(1153,1008911880251637793),(1154,1094477525801844870),(1155,11437526296992653131814),(1156,34156139369264188121284678),(1157,10551974489564368805902),(1158,1117027414004408500),(1159,1139543212648366288),(1160,1139543212648317130),(1161,19647258394216945615552526),(1162,851266649557827642),(1163,4103505916690493054526937070523963172245274690),(1164,963850593868234838),(1165,6715330993792620306486),(1166,972861642084778041),(1167,6752269523437428572296),(1168,3514721),(1169,2892097),(1170,3481935),(1171,106114617548957),(1172,1139543212648308937),(1173,10537189434),(1174,1139516819134120076),(1175,1134987379708313724),(1176,1008886590141939808),(1177,125359426756761),(1178,1135039063399211201),(1179,16980123821),(1180,1026944424327389391),(1181,8301989711202151415872),(1182,3383607),(1183,36574286084320138514333728),(1184,2629943),(1185,19647073926779507122053142),(1186,1292563332980850710),(1187,1292563883072208918),(1188,2072805),(1189,1139534415347220690),(1190,3449175),(1191,2810143),(1192,3247018808625517027350),(1193,3383639),(1194,3088727),(1195,1292563883072307222),(1196,153824247165813226898073070772647151149090),(1197,8855148809893817745441),(1198,139101174358189),(1199,9150548936445525671993),(1200,9150593984536427307062),(1201,2892119),(1202,9150593972441799458873),(1203,7896075762191498395706),(1204,7121294495598213537916),(1205,29319845722916825407553568),(1206,1135013221050491004),(1207,932341891634380959),(1208,14315123807345938333762),(1209,36573843362462369484898329),(1210,16980418748),(1211,132504104575133),(1212,1058448728581857446),(1213,1062978718233223343),(1214,1085473625686343855),(1215,1116980128024412280),(1216,3383631),(1217,29319698112943136232964110),(1218,29319698112943135964528654),(1219,2744607),(1220,8929070911221921120426),(1221,139104395731117),(1222,26599578080260235488075790),(1223,102266796220470),(1224,116560917594261),(1225,14094557323),(1226,1040432130981970062),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,8929061886975671803965),(1230,19647110820264355939139598),(1231,4464548965583463874585),(1232,2040035),(1233,932347939015483531),(1234,9150670557827942449320),(1235,128657893621819),(1236,9335137971074227364009),(1237,3481969),(1238,15101190289),(1239,129206173802669),(1240,932356186829086879),(1241,1040445877024571527),(1242,1116994424628682904),(1243,1116998273120780461),(1244,10671538254),(1245,1026938926702100680),(1246,103366643761203),(1247,968387732895285383),(1248,623996740321928747607938793624),(1249,3579082724901046706193),(1250,109413622153383),(1251,7651246166),(1252,7896039728446677811286),(1253,133056679297229),(1254,139103992914077),(1255,1139543212648169648),(1256,13872496542212319518776),(1257,13872496542762679066649),(1258,6789163014883785252999),(1259,16711041110),(1260,8053997654),(1261,7651115062),(1262,936862532081139847),(1263,123155973718112),(1264,8633913992245169733770),(1265,8486322025257252348046),(1266,1116976274834137143),(1267,963853886832238615),(1268,113813212414094),(1269,9335137998015148269772),(1270,1139543212648317135),(1271,16242229475),(1272,113811735699591),(1273,129207784300683),(1274,15772434571),(1275,129204025663587),(1276,129206509420686),(1277,72846488503903778604712080),(1278,13872496541113814548536),(1279,1139543212648317098),(1280,16979501165),(1281,932356185352691847),(1282,1058448728581857422),(1283,139104597450987),(1284,7084261359569871495198),(1285,16710811702),(1286,1859767),(1287,1292595222710714416),(1288,594278926635913260167079264398),(1289,932339692342485135),(1290,596758433233301074223644999712),(1291,19647258430258388293386262),(1292,68916704763853643288092819),(1293,16980082805),(1294,16980476085),(1295,139099966382222),(1296,103915594293390),(1297,96218677321870),(1298,869296994879168658),(1299,96218408665227),(1300,80273879416966),(1301,1089967878256574578),(1302,16309199050),(1303,1049435481946013865),(1304,1008905284121591904),(1305,792729752825897095),(1306,1103514963975757970),(1307,711654513233231905),(1308,7121204400513036157064),(1309,1085481323139809415),(1310,1058442130840871051),(1311,788222854663643278),(1312,13577943152317631692848),(1313,16979435581),(1314,282280555201983913344918634514),(1315,1693488158186602552),(1316,132506252411087),(1317,1085463728873529489),(1318,139104932765884),(1319,1116998270905163831),(1320,936862535503962271),(1321,8855301946026721869968),(1322,74962293209726508034818248),(1323,1103507267595632840),(1324,1026944424662982860),(1325,7084401006900703273116),(1326,864778549227216960),(1327,13872496542762007986201),(1328,1693488158186733624),(1329,29319661219450040407744537),(1330,18438295717155610491609110),(1331,12953493680),(1332,2951834876848168493070),(1333,1117016417008984216),(1334,1843401),(1335,139104060383445),(1336,12987016787981636993041),(1337,29319698112943136233275424),(1338,129206576603334),(1339,12986944727638752886809),(1340,1400655221998616608),(1341,4169319985712998899729),(1342,3247018815222586794006),(1343,851278746468188298),(1344,1288077324331507737),(1345,15101173905),(1346,128656954998988),(1347,11806479192865420607517),(1348,157239759601695),(1349,9335137998015349399721),(1350,1544788004408262688),(1351,29319698144468883111936022),(1352,1026944424662892697),(1353,134702725243050),(1354,1292586425275514912),(1355,3579064711049474465806),(1356,2398346976348357255190),(1357,132505111371945),(1358,133054732910670),(1359,13960339595),(1360,932356186829086859),(1361,1139539913509281994),(1362,2066283061724913590294),(1363,3579064711049474465814),(1364,13577312604388730871887),(1365,3247018808627060539423),(1366,12987052816778052313120),(1367,7969817691493336531089),(1368,139101174431901),(1369,8486322025257252274310),(1370,8486466158589753508040),(1371,139104060186781),(1372,139104060186811),(1373,299615645646426784365235789894),(1374,3514711),(1375,9335169527060830625945),(1376,132506453811412),(1377,100949475365906288218857546),(1378,34156139369260888311283782),(1379,71032878224384719387189382),(1380,114363102478471),(1381,1843281),(1382,1139516821147631786),(1383,1843289),(1384,16980025523),(1385,1103515515208163498),(1386,15101198425),(1387,896312544523829383),(1388,1654931),(1389,15906521293),(1390,1288077325875019807),(1391,130307229155533),(1392,1085463728604979342),(1393,8855486620551492485288),(1394,3247018815222586794009),(1395,2951834874649145237521),(1396,55497419007051623021921723318199173186),(1397,614092012926716688527107997874),(1398,3579060207452397232153),(1399,11437373169657520209951),(1400,1121521666105114777),(1401,36573843362462369485094944),(1402,139104530301141),(1403,1139544861982597307),(1404,1589806406348177440),(1405,1094478076094881962),(1406,1292568831210225696),(1407,34156139369251542462447686),(1408,10551929453568162258958),(1409,76473450479742294387597524),(1410,842273196547817526),(1411,12618009843415447429145),(1412,16175079569),(1413,96768768688274),(1414,931027632942772622292937015328),(1415,1020159315771320002085673959456),(1416,103674723629439686550159392),(1417,1540347076943732806),(1418,118208171483271),(1419,1058448728514207819),(1420,106114684625049),(1421,127243907144476693860114454),(1422,129206508961863),(1423,106114214731921),(1424,1508749308026150929),(1425,1657421977235554384),(1426,16980541613),(1427,132504104689837),(1428,76473745650166571388731592),(1429,9335174027361922941128),(1430,680011),(1431,1121528812326559913),(1432,1085496718383251629),(1433,139104396075189),(1434,1139547061408858324),(1435,1117015867454570701),(1436,106115490029721),(1437,2744641),(1438,2676402519162269579412255576103265678586544158),(1439,1139547061408858329),(1440,11806461196059701379097),(1441,106115020071065),(1442,869294795520090166),(1443,136902151151773),(1444,132506990485680),(1445,1441249191900151840),(1446,932341891634348177),(1447,1504253408134668358),(1448,103375628089503363965288518),(1449,118208171458695),(1450,1008923974476701785),(1451,1049465169229701263),(1452,7896026205551489114135),(1453,127243907148985244444270679),(1454,111229846392185101606518864),(1455,9335174030111171805385),(1456,1026944424595849423),(1457,15101255893),(1458,132506453811415),(1459,55497418957532510145617503549334413330),(1460,136355885252787),(1461,1040428282691272873),(1462,8929278091650200617164),(1463,130307900194987),(1464,139104597450957),(1465,103366643761299),(1466,1085497266528559277),(1467,139103993348301),(1468,139103993028781),(1469,139104932552885),(1470,1080994218401956011),(1471,1288059732078338073),(1472,136355885244596),(1473,1932097572362125344),(1474,711654512695975969),(1475,6494033123002691993736),(1476,47153494062834282639663137),(1477,837768498281513075),(1478,129207180632271),(1479,133055269953741),(1480,134705946730703),(1481,76473708761182573084483798),(1482,1103514961828012178),(1483,128457039213589584102948912),(1484,139101174456504),(1485,131953879081072),(1486,9298167905236373741599),(1487,8265082710607321956496),(1488,123616834470152191827386402),(1489,8296297843674519892463142905856032),(1490,67707778714526292569571424),(1491,788210208669253766),(1492,11806208973588706598929),(1493,626471110977435130874136502479),(1494,129207784562858),(1495,87421443252359),(1496,139101979771053),(1497,9335169526511208620205),(1498,129207784546474),(1499,4169319983513975644177),(1500,510087517066008461280727744544),(1501,279805884750227058271423963150),(1502,15772115115),(1503,34155733468823776722681870),(1504,12617969311018801094687),(1505,1058448729185902765),(1506,129207986045130),(1507,138553499009120),(1508,12987070831177165439005),(1509,1544782504635138079),(1510,3247018815224130306079),(1511,596758434229920705695758803117),(1512,12322934001327489499150),(1513,8929021365024385925136),(1514,1089970077414260850),(1515,8412584591307564245127),(1516,73147133340642768407642226),(1517,68915892971992665942253714),(1518,8412526042313250930856),(1519,837768498281513018),(1520,96217938968711),(1521,96217938993287),(1522,846779546095444138),(1523,846779546095444141),(1524,810742502202261534),(1525,864790096045736000),(1526,58034896418080613427060769),(1527,815247750492995727),(1528,864791740279365696),(1529,9187397382547679944840),(1530,8486466157489234174016),(1531,1094480267869478976),(1532,102816753819818),(1533,101716571013289),(1534,76473487157030168680571050),(1535,1139547059328016557),(1536,6862977020473640075402),(1537,102265185861767),(1538,31133049944370581350899726),(1539,1139539913509036205),(1540,1080977166776803345),(1541,824254950485901447),(1542,792729752826011783),(1543,8892375604000980631728),(1544,36574175471427282584936465),(1545,1139543212648366256),(1546,69520060742900351029821599),(1547,1013422628717961364),(1548,788217355763310608),(1549,833262699832221838),(1550,8486321976872633163830),(1551,106115422945461),(1552,129207784521867),(1553,1139513522210095274),(1554,1058470170803527855),(1555,8670811983991746445447),(1556,1053969871657287846),(1557,564558995558641345920847175850),(1558,136902151110825),(1559,623994626140594960057253593254),(1560,139101174456501),(1561,36574175493945280184918033),(1562,1040445325188653191),(1563,792729753027223687),(1564,788223404620783751),(1565,96768768532615),(1566,8892141388779454971934),(1567,76473450290565817780527273),(1568,13577348635934797389872),(1569,8892141388778314014750),(1570,1139516821147680944),(1571,8597223194668955984042),(1572,914332989542072466),(1573,1139547610761617589),(1574,133056611729438),(1575,9335174030106943537182),(1576,133053390503966),(1577,1085492869623120084),(1578,1139544862318485692),(1579,139104596959389),(1580,1058469621383159953),(1581,138550948642846),(1582,9150422813659485626426),(1583,9150404799260976144438),(1584,72543260834744847966658703),(1585,1117024664621293736),(1586,91819892392071),(1587,1117015867252736089),(1588,133602877423670),(1589,128657894359136),(1590,1080981022584717456),(1591,11208482950),(1592,8634085150470546735193),(1593,138554572169328),(1594,7121294485151041167390),(1595,9334899272595516063888),(1596,9187347845151808798750),(1597,127004197142558),(1598,128104850071694),(1599,1103511113872875695),(1600,8855364996965891448886),(1601,7121262966551994310710),(1602,1026944424528707788),(1603,7140032177226189398194071995605024),(1604,1080977169931051089),(1605,299615645461932311582263738393),(1606,130305752514731),(1607,133055940870240),(1608,16175112368),(1609,9298194954321929101383),(1610,7084252339176946802713),(1611,96768768491659),(1612,9298276032309361516649),(1613,76471679385112646035685406),(1614,76473450479738993033724076),(1615,8265069165717538734161),(1616,96217938968721),(1617,129206509445262),(1618,9298240006267967209642),(1619,9150675058121249792105),(1620,9150639029324163661929),(1621,564555066033151200969620537478),(1622,8412584591307564245134),(1623,103672510020164587916820560),(1624,1116991675178483832),(1625,1058449279075877039),(1626,1058442681200779430),(1627,62871780364736984255660168),(1628,68915893012529460567990440),(1629,1139543212648046779),(1630,139104395681965),(1631,9335169527061702738093),(1632,1062978719843836079),(1633,124806650757288),(1634,8412557571359201657000),(1635,8929151952371149840465),(1636,616567892894588976283856076968),(1637,9150548930945954291766),(1638,13872496542763753201720),(1639,8670811983992216232071),(1640,1094478076094898346),(1641,9150675054829426393177),(1642,9335169527061367193780),(1643,126456320385126),(1644,9298240006267967250602),(1645,1085495068646301872),(1646,1040437628540108969),(1647,102816149790890),(1648,8486430102296889712670),(1649,127004197232670),(1650,8671010152272834715817),(1651,8375664084311025746090),(1652,54408008319310178454085665),(1653,1053941280395296874),(1654,1026919682631098536),(1655,11812552850),(1656,136905372475561),(1657,138555109081203),(1658,702645114417979425),(1659,138554707198038),(1660,7896044219949998620695),(1661,963870386016215063),(1662,1008885483583037465),(1663,477896845173195353846318374943),(1664,139101174431925),(1665,1094476967924981783),(1666,11437373169657520111647),(1667,11806208974138932191257),(1668,106115489980561),(1669,9150688561780017922200),(1670,139101174341777),(1671,12322888959833724805134),(1672,11409891470),(1673,792729753027199111),(1674,7895593808851984695313),(1675,133055269781590),(1676,963876435008823382),(1677,8744598960837414461610),(1678,7896017208799139078230),(1679,128657222770774),(1680,963873135131672662),(1681,1058460275534323857),(1682,128657223270486),(1683,1058442681200550027),(1684,15772278931),(1685,12323339334091253866510),(1686,70729798237272470224715911),(1687,8892357580805170086023),(1688,932345739992227975),(1689,129206576603271),(1690,1950089428668399654),(1691,8892294512816187367510),(1692,132506923409578),(1693,125359426732185),(1694,125359426314385),(1695,14362820694),(1696,8892380107599735521449),(1697,13577312602188029632529),(1698,1058470170803429515),(1699,136904500322508),(1700,138555110015096),(1701,7896075762190894997590),(1702,64684652625860011387723862),(1703,7896075754493575372886),(1704,1035951623716331725),(1705,792729753093464079),(1706,11806461178467179749408),(1707,8966081495708430155833),(1708,9150404801458388541468),(1709,139104396075125),(1710,1013427026764472460),(1711,9335137998015349260457),(1712,138554170064950),(1713,11843949209388933840944),(1714,8928926761944420720733),(1715,623994626214584604382704558251),(1716,1135040156803317885),(1717,103366643826861),(1718,138555110080632),(1719,128657893859424),(1720,932341891634348167),(1721,188030850195478),(1722,11812520078),(1723,1121528812326486185),(1724,11812552870),(1725,626472622208528154501192302766),(1726,11806208971389213605905),(1727,26296202859679909463449622),(1728,3209985700644520198175),(1729,93469830946951),(1730,12550799530),(1731,16913416426),(1732,11812397191),(1733,788222853254332551),(1734,15237406969485557424159),(1735,1058448727910523015),(1736,932341341542989959),(1737,1053944577185104006),(1738,6899870507521614692486),(1739,16913350842),(1740,842269349196734606),(1741,1139539361538744488),(1742,824254950418817166),(1743,133056612122702),(1744,1089970077414260843),(1745,9150404794861318774800),(1746,72846193301955953479245993),(1747,131957100306544),(1748,129758144053387),(1749,16242262245),(1750,123314123386407213708361757),(1751,4316911943906366947368),(1752,138554572750960),(1753,133056343523430),(1754,792713258406576143),(1755,6789217056979600720008),(1756,702640713217089569),(1757,68623707732133345900019043124610875426),(1758,138554573144176),(1759,113643491624268673533354039),(1760,13208332681419566997542),(1761,64684505060910222651138134),(1762,9150512902143969075257),(1763,7969952807728763314312),(1764,810742502202245148),(1765,1080962878159519856),(1766,9298244509318241558704),(1767,1396214294466838550),(1768,864778000343506977),(1769,105565599457344),(1770,1026919682966642856),(1771,6862891410292029530143),(1772,1053944579467083944),(1773,128657222688854),(1774,133056612188246),(1775,1139543762806513837),(1776,128656686399566),(1777,931005871798895159290219675704),(1778,1139535513248047272),(1779,54408192786748712834834463),(1780,136355146842232),(1781,128655343992862),(1782,8670987641971212140682),(1783,139104597057717),(1784,128658297012326),(1785,869295894763380881),(1786,9298167906338033598497),(1787,128655344189494),(1788,106115422920857),(1789,138554169868318),(1790,139101174407321),(1791,7489887044116827856913),(1792,1135009372759752872),(1793,16913416251),(1794,16913416378),(1795,1008893188419747873),(1796,106115422855313),(1797,864774697848676383),(1798,711652310518341665),(1799,16913416331),(1800,711654513232846881),(1801,8855473044873370263623),(1802,9150422813660022513722),(1803,76472970675220451356410024),(1804,810742502202146832),(1805,5030631862445306618696730487144504),(1806,8486367031562886520896),(1807,9298122867041077305433),(1808,136902151053457),(1809,711652313672720417),(1810,8264843959342521901081),(1811,8929151952371149709393),(1812,138555109081147),(1813,138555109621880),(1814,138554707411056),(1815,1089973376486047912),(1816,8486430081957669707854),(1817,8670987639219748421766),(1818,138552827338838),(1819,7896044216647773003834),(1820,76473524262212790373720271),(1821,12322861933837510909966),(1822,1067478468093370536),(1823,9335169527059756581044),(1824,41210611520316187947307356373102362654),(1825,1139539363686260893),(1826,5132063721132225748185070303608976),(1827,9298194954326089850951),(1828,102264246001680),(1829,133053390389264),(1830,1090000316533719118),(1831,102264782872600),(1832,133053390454808),(1833,128655343943704),(1834,15680196381248863199246),(1835,131953878524016),(1836,614090803336724210853124178064),(1837,9150548933144977547322),(1838,133057014612080),(1839,9297870667660967288857),(1840,16309215434),(1841,8929093430319905046642),(1842,8929251076100085956820),(1843,132506453811353),(1844,100949475365900790123339790),(1845,76171182140359338062487722),(1846,8634040080387332194393),(1847,12953460905),(1848,9150666047630171045977),(1849,6789226075724599992455),(1850,8928926776787827171359),(1851,1089982169760186482),(1852,136351925076083),(1853,136355683713144),(1854,9150593984536695742522),(1855,9150639020532969963609),(1856,106115221545129),(1857,869298094524932241),(1858,68915671633582329186009230),(1859,9298240006262598221958),(1860,58034047809302028981575737),(1861,864778000075071521),(1862,7084234350619175419937),(1863,1080966724168237168),(1864,7084387477404552478753),(1865,1116995522596487288),(1866,131957099749488),(1867,711654509541597217),(1868,32154296149512646441001482581962825534671677554717),(1869,105565600014400),(1870,8486367051903113371681),(1871,58034269170230913495998497),(1872,133056612008000),(1873,133056611680280),(1874,1116995521724072056),(1875,113262180851790),(1876,1085468127255675049),(1877,9150670557278186627245),(1878,76473450479738993235148974),(1879,8892357582454706020559),(1880,133056612319334),(1881,9298023790046486437952),(1882,138552290164795),(1883,1089999762483134598),(1884,684626314707607585),(1885,47153494035810483368894497),(1886,864776900026572833),(1887,1031429878388105249),(1888,7489733916781694935054),(1889,123709555335369),(1890,9335151485171711508636),(1891,6973693518111768363158),(1892,73148682988747097684164743),(1893,7600743148397011410975),(1894,139104597401805),(1895,133056813514957),(1896,15772303499),(1897,115462547013771),(1898,76473487341701395386130641),(1899,71633024136651145304473632),(1900,129758144512187),(1901,5756068777309939965976),(1902,76473708734155477292343496),(1903,133606367994062),(1904,7600743172038122463310),(1905,702640711069343769),(1906,15975173134247602159645),(1907,106114684625063),(1908,911196412064095052748571549750),(1909,1080966725577523312),(1910,69520134529876093897367686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456489,get4 s2456489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f122d0c3b70b41 0x9fc0664bc589be 0x23b2777c11d0246 0x15e0a7805700b2) (w 0x1d5202ccee31db5 0x1f9a0a7c73302f6 0x5a438248ed949e 0x1a4393470582e6)) (q (w 0x1cf467e877e9db7 0x33fc5184cfd9c46 0x388e11e81ce99ff 0x3b8e43981771051) (w 0x8fc3884ef18f0e 0x1cd40b287769de7 0x5bc3944ef58eae 0x341c06888c09def))) (q (q (w 0x1cf40c287189df3 0x19543754eb99d72 0x5a477b465587be 0x3bee11a8c2c9def) (w 0x330c740c2c71d01 0x1c5277ecb43124e 0x3bfe40e877b02e6 0x20843ae81690efd)) (q (w 0x251c0ad4dd19ba2 0x3c0629f8b48928f 0x3c0e3bd83dd0f11 0x73a782c2ad0c2d) (w 0x8e40e74f07847e 0x3ae474688209e13 0x3ae635087849d1b 0x2072785cd0919f9)))) (q (q (q (w 0x1f6419547598eb2 0x1cac0bd874c9e1b 0xc9a77acef51dee 0x7145194ef78fb2) (w 0x9141258bde9467 0x3c3e0f1809a848b 0x492788c2391a25 0x132c24d4f13859a)) (q (w 0x88c1718be48937 0x34240e74f15864e 0x1a4116899c9e2f 0x149e2938c40933b) (w 0x3c663a6817f0e0d 0x212278acf150655 0x5dc3c647598eb2 0x5dc3b94f1b90f2))) (q (q (w 0x386c4244f1d8fde 0x3c7e5db870c9c37 0x182a790c7730ff2 0x8d403e4f238a7e) (w 0x7cc5668be504b6 0x73a792c2fd12ea 0x339c0e74f2797ca 0x2bf61588afc99cf)) (q (w 0x354a382c7051e31 0xcac0af82930446 0x354e33486370cb2 0xa640cc80250441) (w 0x946054f1984ba 0x25dc5a38bd49817 0x8740e74cf199e2 0x33ec5ac87729e53))))) (q (q (q (q (w 0x3cae11981ce96b3 0xe3a796c94f08ad 0x73a1c7c029003a 0x9c0e3421b8436) (w 0xb0c5ee4f2f843a 0x2d5c10e4f318592 0x1a40af4b578432 0x3cd665081ce9e67)) (q (w 0x1a479bc22d1225 0x3ec07b86b89e73 0x1f7a79dc12902c6 0x21c3ef4f3d97a6) (w 0x3d061118c2c9e7f 0xf0a7a1c923097d 0x2f427a2c65f1302 0x8b43914f47930e))) (q (q (w 0x3d2e6b1832a9e93 0x2dd27a6c07f0e45 0x74c2884b758a96 0x180430588ac8a23) (w 0x1ae2300c2e30a72 0x4a45d78f4f824e 0x1d403786b89ea3 0x62c7a887229ea7)) (q (w 0x6243a381830ece 0x1ae27a8c1770f16 0x2f527aac0eb01ca 0xc3418481551472) (w 0x28ac11d87de9eaf 0x1c8c7aa806f009e 0x1d9c0be81810e8e 0x1be7a8882d025a)))) (q (q (q (w 0x2f4c04d81130669 0x2f52089c723105a 0x32404d8df3048e 0x1f7a087c10f0222) (w 0x1d1c02d80490226 0xb045ea405b8e46 0x43e08781568223 0xa242228ab10b51)) (q (w 0x2fcc092813704d2 0x3d5c1238bd50582 0x1d9c0a8805f00ba 0x44e163811080bf) (w 0x43c02e805f065a 0x94078801f1eae 0x20b405d805b0d72 0x7e3b387230e8e))) (q (q (w 0x7a02dc1130669 0x1e2c0b8817502d6 0x2f5200fcf5100de 0x2d0c5ea405f9d06) (w 0x1be089811b007a 0x1bc0a980c900bd 0x1c8c3b387c10226 0x3d44416817502d6)) (q (w 0x3cfc35c405f803e 0x1be0b18049024e 0x6043918ca10fbd 0x17c3c5806f0ece) (w 0x3d4c0b1405f803e 0x1e2c3918767024e 0x1d1c0b8818702fa 0x1f7a00fc01f00be)))))) (q (q (q (q (q (w 0x2640ab405f9a12 0x3d5c0f18bd480df 0x90c4da805f0612 0x21dc54184c3092a) (w 0x21da02fc889003e 0x32600f8099898a 0x24b46ae82fb1c09 0x3242028095088e)) (q (w 0x21dc44484c300be 0x4dc702405f803e 0x17e02f8ab1012b 0x32b2087c2350fbd) (w 0x40c0308c3b0612 0x58c09480f5088e 0x2341f5893911fe 0x3bec5ea40f5924e))) (q (q (w 0x3962081c927168e 0x3d3a07ac38301ea 0x3d479d8081010e 0x1e2c00f88770206) (w 0x1d1c02f872302da 0x1f7c44480c90aaa 0x75c60681ce8193 0x2f5435c8249066a)) (q (w 0x4a40308309024e 0x2d945608a6b088e 0x229467889771112 0x1e2c00f88770192) (w 0x1d1c02f872302da 0x17e00f88770986 0x39d43c581411c09 0x3c3a064c5f300be)))) (q (q (q (w 0x4ec19a80631ea6 0xbf47178247027e 0x130c22286090616 0x21dc444840507fe) (w 0x5e43918d0d003e 0x39d43c587470ece 0x32445684c500be 0x1f7a02fc01f10ee)) (q (w 0x3812064c6b917c6 0x3d60d28e63061e 0x3d4199822f0fbd 0x17c7078f5481eb) (w 0xc2c5ec87de8207 0x44c19883350206 0x40e02f80e501ea 0xa0c08d801d0081))) (q (q (w 0x264408d404197aa 0x124402081a703be 0x40c0b184c3092e 0x3d408983350662) (w 0x10602f801f10ee 0x3cf2081c10f0669 0x2f54184876702ce 0xcd4198820b0206)) (q (w 0x106020878b063a 0x17c02080f50225 0x17e4e58d868083 0x325a07ac8f70fbd) (w 0x222469e41038016 0x32200fc01f10ee 0x1e2c3b38129024e 0x7c391817302fe))))) (q (q (q (q (w 0x1d9a00fc041105a 0x5bc0bd878b025a 0x104416801f0e8e 0x2a0457e882c803f) (w 0x22ac43382e30622 0x123c23e86090e8e 0x276a020c4450922 0x7c54080c981a2)) (q (w 0x2b0c0e28896821f 0x120401988670062 0x18dc4c0810f0e8e 0x1ad435580cf069e) (w 0x73c25f8aa714e6 0x21dc5df83dd00ca 0x215453d87230082 0x1e2c503839f114a))) (q (q (w 0xe44096889f0d72 0x222425481370262 0x11141a48465003e 0x288a020c43f012a) (w 0x9a60e7810f83e6 0x22ac5a083dd1e85 0x296420c874710ee 0xa2623288890902)) (q (w 0x225c2e08add0ff5 0x29cc35a83530c6e 0x27ac45283dd097e 0x227c1cf839b10aa) (w 0xe44232801f1112 0x219c096878b026e 0x297a1ffc09510ee 0x22f4467865f0a76)))) (q (q (q (w 0xffa223c2b10c62 0x10444488b7098a 0x123e00f815a87ff 0x22f4467865f1619) (w 0x197c587453b8c62 0x14ec064848e8b53 0x1e2c232801f0562 0x1d1c455844d025a)) (q (w 0x222459f83b50902 0x1a24379448f87fe 0xaac06885d10d13 0x90c30487fb0b1e) (w 0x1d1c247882d0622 0x22ac59f83b50902 0x1e2c232801f1112 0x227a247c3ff025a))) (q (q (w 0xed430583070736 0xffc444848f0832 0x11642544095812a 0x4d4020809511f2) (w 0xefc20e855c8083 0x197c33289811356 0x1c8c663822d1752 0x2a8c1a6409590aa)) (q (w 0xed644484a90842 0xa241ffc4c110ed 0x2952144c01f116a 0x2294503853f0b46) (w 0xe441df83d10512 0x38141da839b069a 0xa26444889f13de 0x14cc2b584f31349))))))) (q (q (q (q (q (q (w 0xc5c10381a50416 0x14fc59985a30c16 0x2ebc77b441d940e 0x1a342e185b50cd2) (w 0xda414480951806 0x107445285bf13de 0x20541a787671336 0x227c4788855003e)) (q (w 0x22241a684211c0a 0x169c3024095863a 0x88411b852d17aa 0x1a439187df043e) (w 0x1ae437e8029005e 0x273409681310f16 0x2154254801f069e 0x381444f88f11da6))) (q (q (w 0xa26444834d0842 0xe4414481631805 0x1076014802d0952 0x1a4247cec10951) (w 0x7c39181410f16 0x82400280631472 0x169c2e189891c7a 0x22241a682fd0c12)) (q (w 0xd3c20e81371572 0xef41b480290046 0x8c07a8d868047 0xef41b4802f0052) (w 0x8240118e048413 0xef407a8a848047 0xe44144809481eb 0x8c41680f50952)))) (q (q (q (w 0xef41b4802f0052 0xf441ee83fe8047 0x3d61ee8984812b 0x8262cc865104ad) (w 0x29d2144c5f112e1 0x23da1bec38306fa 0x2140cc43ff8382 0x5b439a441d9b22)) (q (w 0x19460f98ab289e7 0x209a479c8f30781 0x3cb40b0492d8b72 0x1464784856a92ef) (w 0xf4c289874e930b 0x26461a1834907fa 0x1f2a4dacd411605 0x9f430447cb9de6))) (q (q (w 0x34fc5bd87a89457 0x2a8e04681ce9473 0xe441df898715b9 0x246554afd8952) (w 0x2d5c0e74b0d801a 0x2fce5fc8988961f 0x73a606cf2f0431 0x2cbc2f14995932a)) (q (w 0xb142f14b2f8a32 0xe3e1c78a3a858b 0x73a64bcb5902b5 0x28345754cab8442) (w 0x1f644764aeb8b1a 0x33c620284c491db 0x28aa6a0c8f7039d 0x33408e4d5d8b4a))))) (q (q (q (q (w 0x152429f8a849c1f 0x278e4f181ce9ceb 0xf02741c97b039d 0xe445344b219642) (w 0x306c5ee4ec18952 0x115c59683c49837 0x18c4319894d124a 0x19c2779cb0101c2)) (q (w 0x152c23f46718a7e 0x169451585e288ff 0x15862b085e29def 0x1694260860904fa) (w 0x36866d08cea9df7 0x2c3a37fc6ff1655 0x7ec2f18b0f8ac6 0x13840048b7b04fa))) (q (q (w 0x168c59786090a7e 0x109422541fb8a96 0x3684212c2830346 0x168c3048b2f03f6) (w 0x16c455a834d0742 0x1bfc2a585b70a7e 0x7ee27085b50f6a 0x2a7c75b8f09001d)) (q (w 0x152c29f85b109c2 0x145c1c78ef70ade 0x16d43da86ff03f6 0x21ca0fdc4e10b66) (w 0x122a1c7c8770bd6 0xb346d0448b89ca 0x2484470846f1d46 0x3a846ee83270cce)))) (q (q (q (w 0x16c42da838f053a 0x240c1e88b25189e 0xb8c50383fb07ee 0x122c304856104fa) (w 0x122c304438f83f6 0x152c2b28c1a8dff 0x158413e85d90c0a 0x1bfc0e7808d0916)) (q (w 0x7ee0fd838f1292 0x18121c7c23317cd 0x7cc3e7448b9cea 0x27fc42a85ed100a) (w 0x1bfe0fd89a10b62 0x7ec37f85b11b3d 0x3440b789428f9f 0x2ad60b78ef89287))) (q (q (w 0x3c52597c237039d 0xa447b4be783e6 0x313e6e2881c9837 0x368623980d308a5) (w 0x2a0275bc22d0ab9 0xc145d84a8182de 0x246409c8d3e9763 0x377277bc081010e)) (q (w 0x5743be4ef9873e 0xf02797c8bd1e1f 0x30ac19a4b3b9676 0x30ae0f9823d17ca) (w 0x73a79dc5bd1aad 0x159c6234f3d97ce 0x13d459887a8988f 0x7cc69b821916d6)))))) (q (q (q (q (q (w 0x2cc658c8cb889eb 0x2ebc65cc13d1231 0x90a79fc77d0272 0x282e0ed828b1416) (w 0x26a68ccd1914cd 0x4e4031891900ea 0x216c3be8a6b027a 0x1d6c39d817d02ca)) (q (w 0xcd417d82c703c6 0x1ea41238c2d0666 0x1d65058e091a32 0x5ec0b48f3f0e75) (w 0x1d603a881f1a7e 0x1d6c505c1371a7d 0x353c0e7407580ea 0x34660958d3e985b))) (q (q (w 0x1df40b98c2d103d 0x30b603a87171a32 0x59c3be8be30fa1 0x1d438b8c2d0eb6) (w 0x76c15d8242985b 0x207c0b6877d0256 0x1cec0bc875b030a 0xaee03a8717185a)) (q (w 0xaec6a582b704cd 0x4ac0ed80fd02c6 0x5b440f875b0efa 0x30b439d818502f2) (w 0x3f603a8717000a 0x32e2133c5b70485 0xade0ed80fd0272 0x1df40b38d210eb5)))) (q (q (q (w 0x3f403a8717056e 0x345207ec26703b6 0x1c5c07e881f02e6 0x3c448f407580ea) (w 0x9408e40fd806e 0xcc05280a302a2 0xade466815c82a3 0x12fa15dc3031b85)) (q (w 0x1aac2e9832b0aae 0x18c445e88cf0cbe 0xd141c18e0e8607 0xbe41178be48aaf) (w 0xa41b348cd83d6 0xbdc17c87a886cf 0x30b62f3886a923f 0x1df45ac895716fd))) (q (q (w 0x1baa65cc73b0fda 0x8346594d15917a 0xf9c25e420f841e 0x34861608d4c9a33) (w 0x19a4193826d0c25 0x89c0c885cf0de6 0x149c27646138456 0x197c33288bb1356)) (q (w 0x21a428386130656 0x1e9c42e80ad0b62 0x1822293c86700ea 0x218a530c50714c2) (w 0x3102293c8610a4e 0x26ac30984ed13ee 0x197c33285071176 0x149c0f98f1513b2))))) (q (q (q (q (w 0x21841478293015a 0x21743d3807505aa 0xb8c53089d8815b 0x218c2f3886b064e) (w 0x24f432f86e917ce 0x2b64308075015a 0x216c293c3dd097d 0x184e03a84650932)) (q (w 0x219c2dc8f3b0159 0x207c0ed87d10fda 0x15141cd897a815b 0x29864d0853293ef) (w 0x23dc10e81d51471 0x130251cc1db03e6 0xf0442d8d4b87a2 0xe4451c806517a2))) (q (q (w 0x29842a389a10a6e 0x37740f989f715e2 0x257c2b887d110be 0x207c3f682a50e76) (w 0x2eb26a6c1db1302 0x76c3e881f31342 0x37744af8d4d108e 0x35362b88cf70ae2)) (q (w 0x1ed26a7ce350159 0x8746cc8ced037a 0x2dec68e807f043e 0x29c425f871707a2) (w 0x2bc4309885b108e 0x217c03a84650932 0x28e20dec1db0fa2 0x24645948b250116)))) (q (q (q (w 0x23e456c83450b46 0x5143e8855510be 0x15c477c81db171e 0x1b342f588b08c27) (w 0x2aa42af82011742 0xf7425f847b06f2 0x12ac2568613108e 0x1d441a87a710ba)) (q (w 0x17cc368829f054e 0x2b46a686ab1a9e 0x257c40f87ed054a 0x1fc3d88dda88f7) (w 0x346442383d10e2e 0x216c23d8413097a 0x353435587d100ea 0x290223dc75b015a))) (q (q (w 0x24e2309c22d07c2 0x211c26086090b46 0x8b419482e30c26 0x1d423d8d3d0e2e) (w 0x6f4368865f10be 0x2b46a686ab1a9e 0x207c3f682a50e76 0x26f20deca0b12be)) (q (w 0x24f46ee828f03e6 0x197c5f38ddc88f7 0x2b42b881bd00ea 0x184e0ed87d1103e) (w 0x7540ae806511ed 0x1ea40a08cdf0efa 0x11ec0f983050602 0x1d430988bd1bba)))))))) (q (q (q (q (q (q (q (w 0x15c40ed87d10fda 0x36420dec1bd015a 0x6f467b447b838a 0x2722056c0ad0ae2) (w 0xcc4199895d1862 0x184e17e8c2c837b 0x1b3605681db10c6 0x218c36681bd1859)) (q (w 0x6f605681db0fa2 0x161c170896719bd 0x155416a8f25194a 0x1f440de88cd03e6) (w 0x27ba366c1db015a 0xbf448f8ca519ca 0x33da4dec8cd03e6 0xb844c48ad10d9a))) (q (q (w 0x6f40f986cd137a 0x76c3e88555015a 0x33dc29c8af6815b 0x211c4d583e10aba) (w 0x24640ae8d910c66 0x2fbc024825b0efa 0xb845b987171526 0x8d44b3823b0f52)) (q (w 0x233410c80650446 0xb5403a81f311ee 0x2b40d981db0fa2 0x12a2366cddd037b) (w 0x32e444882cb17fe 0xcbc2f3829d10d6 0x1d6c366825b17ae 0x211c53d8391026e)))) (q (q (q (w 0x246403b8d910e2e 0x217c12882df017e 0x2b40d981db0fa2 0x1df402481bd10c6) (w 0x132443042cb80ea 0x377443585b90c12 0xa7479888690bce 0xb840f58213065e)) (q (w 0x57431888cf0596 0x1f4442f807500ca 0x1df40de886303b6 0x173c5ac86888597) (w 0x8d4197829d1a42 0x163c2cf850719da 0x1d42d8860910d2 0x16e4430877d10be))) (q (q (w 0x1f440ed82e103d6 0x13260de8863185a 0x2fc12d8bdb042d 0x1f4442f84c905be) (w 0xb2c05681b303b6 0x76a10bc1bd1bba 0x218c30982170282 0xc7a0dec1db037a)) (q (w 0x216a10bc58f0a72 0x156455483d1098a 0x2d34423860b0a72 0xcac111822d0e2e) (w 0xb8c3e880ad0366 0x21ac40f8075064e 0x1bbc4d581bd0bce 0xb8c304858f0b9e))))) (q (q (q (q (w 0x21ac40f8075064e 0x16e443085070bce 0xb2e0de85251bba 0x14e456f8aa910b5) (w 0xc7e2aa86050f7a 0x18143de83b70f69 0x119418f88470993 0x26ac2e785d30b1e)) (q (w 0xb2c3318665119e 0x141c2f3886b0aaa 0x14946ee85b910c2 0x37746ab85eb13b2) (w 0x3cba165c1bd0a4a 0xb8c194865f1dee 0x1d45bd85b11312 0x23dc03281bd103e))) (q (q (w 0x76c0f982190446 0xb2c43180ad0366 0x268466c431f8fa2 0x76c0f982190aaa) (w 0xb2c43180ad0366 0x1df218fc31f0fa2 0x57448c8613810e 0x6cc47b80650092)) (q (w 0x2f9c32f88bd015a 0xb2c431831f12be 0x1d43e881bd103e 0x4e4787468983b6) (w 0x23dc032868900ea 0x197c45e80ad0366 0x218c18f895f17ce 0x1f440de881f0596)))) (q (q (q (w 0x181a056c1db00ea 0x27fa0dec3011526 0x14041e742cb83e6 0x76c1658ddc863f) (w 0x1542303c0ad10ca 0x2a1a2a8c56b1a36 0x1d440f895f11a6 0x181c67b46898b8e)) (q (w 0x33dc29f81bc8c0f 0x13344f784f503e6 0x2b443281db0c0e 0x79e0f38662899b) (w 0x184a266c4cd0fa1 0x41431b89191216 0x237c25f858f0d6a 0x21a403a885b18ce))) (q (q (w 0x303a082c0650e76 0x15bc1e88105096a 0xafc42f821f0096 0x75c0f282c7053a) (w 0x1f4417e8249065e 0x76c26687ed0f52 0x1f42025c0ad10ca 0x76c17e8105871e)) (q (w 0x24021c7c0ad10ca 0x13341c7804b0b3e 0xe1c2ab404b83b6 0x4dc0a18407071f) (w 0x216c1e888df18ce 0xd3428d8c0f0ade 0x21a442f80750a92 0x2f940f8859d0b1e)))))) (q (q (q (q (q (w 0x1ea4305859f1a6e 0x13344af86090b3e 0x2b4432804b03b6 0x1df2203c4cd0b62) (w 0x211c38b86eb0282 0x146c2b788c70802 0x16e426883db069a 0x34dc42f8a0716e2)) (q (w 0xc9c32f88bd0602 0x219426685b112be 0x1d417181db015a 0xc9a1edc04b103e) (w 0x21a44af856b03ce 0xf6c2c7859b0c06 0xb8c18087a91a6e 0x219403a81db080e))) (q (q (w 0x12c40f84cd015a 0xc14082404b8fa2 0x76c05688650096 0x4160f98d1e8097) (w 0x259c48f851316ae 0x2194025886b05aa 0x79e0ed81cf015a 0x15a1edc04b1859)) (q (w 0xdb428585970bee 0x16c44ec85210d12 0x198426588bb0c5a 0x1c5c13585330cbe) (w 0x8fc69b85630652 0x21744308c0d0446 0x1fb403a88350f4e 0x12c43584cd0ae2)))) (q (q (q (w 0xb8c28280ad10ca 0x218c0f981e7103e 0xaec3ad81cf07b6 0x15e26685b903b6) (w 0x7cc02b8239145d 0x76c0e783db10c6 0x1f4202bc0ad10ca 0x21ac2f388631966)) (q (w 0x79e02b81db0096 0x96c082c10505c1 0x15c0f381cf1a6e 0x2194025886b099a) (w 0x27e202bc1db015a 0x19442388f7005e 0x1df448c815d0dd6 0x1d40a08143028a))) (q (q (w 0x197c61688bd10c6 0x12c03a82e30652 0x8fc38b81db0446 0x2b4432823d103e) (w 0x219469b825b020a 0x21ac0ed84cd015a 0x1542082c7d10096 0x4bc18d41e79ace)) (q (w 0x6ec0d389191856 0x217c2dc8d27181a 0x8642b585431966 0x12c02b81e703e6) (w 0x2b44328105099a 0x23a15dc1db0fa2 0x8740818b0b0272 0x86410e80270576))))) (q (q (q (q (w 0x12c02b81e703e6 0x1f4408280ad10ca 0x50c48c410383b6 0x86410e80271346) (w 0x12c02b81e703e6 0x1f4408280ad10ca 0x2f72013c10303b6 0x12e3058301060a)) (q (w 0x1d3a02bcee90fcd 0x11ac33b40ad8b72 0x1a4590410388ce 0x1ff44fe87f4820b) (w 0x10d42b98b5083b7 0x9920f3c69908a2 0x1fea15dc429084e 0x7746ea43db8bda))) (q (q (w 0x2782203c3330662 0x31f4631442793f2 0x13362d985030ace 0xf3c04681410d91) (w 0x14046802b005a 0x882268c08d02c6 0x13d60468ab30a02 0x142e2688b051bed)) (q (w 0x134404684f513f1 0x4ec3cb45138a16 0x142c28981f50a37 0x13dc1b544d189a2) (w 0x13de09f879686d7 0xd4c634450b91fe 0x11542a1c7fb0a27 0x254c26184650bda)))) (q (q (q (w 0x1f9417483290cbe 0x1f9c0bd81410ea6 0x9c06784d10fd6 0x88c075873101f6) (w 0x15463a9850b1876 0x1f5c3ff830b05a1 0x3ac61d855117ae 0x142e0b1850b0fe6)) (q (w 0x142c04380810a35 0x146e2f687e48a17 0x2cd2285c12d0a15 0x31bc51e45518a7e) (w 0x155e09d8be30f2e 0x2d4a2cbc5ed0fa9 0x5f4398459b810e 0x2a3c09685570ea6))) (q (q (w 0x25840a087ef1bee 0xd4c28585bb0b62 0x1fac3fd85b90fea 0x155e2cb89db09a2) (w 0x1c343fc823f139d 0x155c1e883df07ba 0x1fac6fb85e90ffe 0x1f9428587ef09a2)) (q (w 0x246c0b145578282 0x155c067850b0fde 0x181e0678ca08bef 0x106c5b346138aae) (w 0x254c6dd8451067e 0x12fc35585ef1302 0x21c3e4441b86a6 0x106c0c081630ea6))))))) (q (q (q (q (q (q (w 0x33c2fb86130e1a 0x25840a087e50aae 0x16ec2dc85b10fea 0x1fbc2cb87fb13b6) (w 0x1fa426887eb0a16 0x8a478244d18f2a 0x8961948327044a 0x3b72285c6bb0f71)) (q (w 0x312425445578906 0x2dcc0a286ce8b2f 0x7c474745f78382 0x372a0f8c1c10bee) (w 0x6e40f88301060a 0x7c42de8e2c83e3 0x4bc09986ce83e3 0x2fec1058dca8bef))) (q (q (w 0xa6a309c27d0432 0x25e474a4297852e 0x3a544524689914a 0x214c0b98c048d93) (w 0x21c04583910f12 0x23dc0f9853700ca 0x1c844f788950d92 0x1b22344c689046e)) (q (w 0x7ac10c820d0a66 0x170c43286891b96 0x7c42de85c113de 0x51412e86cf04b2) (w 0xa5a344c2671056 0x7c4344829b0c26 0xa5e0f98da683e3 0x3e477541f183e2)))) (q (q (q (w 0x124367461383e2 0x1a260f882211816 0x20ac0b488c10651 0x2c2c586822305ee) (w 0x1e2417188851442 0x1b3c2fb80490eca 0x184c34481b90382 0x17de0f880bb019e)) (q (w 0xa6411080491e31 0xa5c0f885f705c2 0x205c153880083e3 0x1e2c00f8b00852f) (w 0x382c41042998ff6 0x6942a589a48bef 0x1a2611c8b6a8c27 0x227a364c9eb0dfd))) (q (q (w 0x10c420f46cd8f62 0x219a377c45508ae 0xb940ce46ff8b7e 0x1cee1d18d448e2f) (w 0x1d6e4638b91140d 0x2a7c0148ad9033d 0x1e9e53a87b1073e 0x19da3d4c39f1841)) (q (w 0x238421b83b106f2 0xf7425e855d0abe 0x1c8c0018d3d10ee 0x1bac035806d01ae) (w 0x26ac490815d02b6 0x19943338747117a 0x1eec1948ab50cbe 0x7c44488871082))))) (q (q (q (q (w 0x1f7c684872286f3 0x23cc2ae47b580d2 0x2b7c4eb8b348f73 0x3b5426247d18692) (w 0x1f4622688890fa2 0x22243e88a590985 0x1f5602084c28fa3 0x4740a9827f1c7d)) (q (w 0x3cc01c85b50246 0x32622680c88faf 0x7c553847913b1 0xf7453a88548fdb) (w 0x1d1c06487ed07a2 0x10841a6835f0fae 0x22942a28889089a 0x10426188770a7e))) (q (q (w 0x1fb654684528193 0x1c8c11680690f71 0x20b471787df1872 0x14e429683110626) (w 0x18143048137139a 0x215450388a50722 0x334c5e6485d873e 0x17043fd885f90ce)) (q (w 0x32429b89ef0b66 0x7c44f85350986 0x1ae4096878b0082 0x2216254841715b2) (w 0x17043fd84c310bd 0x217e020801f0b66 0x334c07e8ae50e8d 0x3c4a448c8670b8a)))) (q (q (q (w 0x1fec55a8747006e 0x20b426188910b6e 0xb8c18883131c7a 0x7c44486090c0a) (w 0x10b422188850082 0x12a420b8a3510be 0x2b64096878b0d72 0x217e01c81208887)) (q (w 0x1e2c4f780c90a61 0x110c56c86b9025a 0x110c2df889f0952 0x21dc71d87228193) (w 0xc443ea87b51a12 0xa4416b8ab5105a 0x18cc30d89250fbe 0x344155815b0c62))) (q (q (w 0x118c1af80228887 0x276c221874701e6 0x129c3c585bf13b2 0xe44020801f025a) (w 0x21541cd8815089a 0x8e44f80c9073e 0x8e01181310d71 0x2544528b5f0aa1)) (q (w 0x2bf2221c34507a2 0x16dc44b87fb06a6 0x1fea2a8c01f0b66 0x38411088970386) (w 0x29cc553852d06a6 0x21dc2a88cd3166a 0x29a403287df0986 0xe44020801f0886)))))) (q (q (q (q (q (w 0x219c44f839f10aa 0x362c7174443868a 0x1942d387230fbe 0x7c760885d020a) (w 0x27341cf88550722 0x227c1cd8889069a 0x389c1258e2e8aa3 0x229443b8b33139e)) (q (w 0x15441e880950982 0x1e2c35c8443139a 0x8c0968131094e 0x104064839f10aa) (w 0x9144e74023913e 0x323c1ee88131666 0x1061e8889f098a 0x323c40989eb0981))) (q (q (w 0x10472583df07c2 0x1061e8880d113e 0xe6c5bb84d311f1 0xc5430440958692) (w 0x1044028b910f4e 0x227c04a834d07a2 0x8dc04d4041901a 0x105403c80351d92)) (q (w 0x55418a8ac90986 0x2e3450386091256 0x2541a6839f1722 0x111c54040c9901a) (w 0x39ec628816f0497 0x1254728812d1a2e 0x24542618d3d14b2 0x281c304840b18da)))) (q (q (q (w 0x203404a834d0be6 0x3b02221c89f0192 0x5dc12280351b6a 0x130c647840b081a) (w 0x1042f9891502aa 0x24ac22280c9100a 0x110c220812d18a2 0x203444f8095069a)) (q (w 0x130c2054035834e 0x3c8c01a8e2e8817 0x110c222840b0b4e 0x203404a834d139a) (w 0x243a01ac89f0192 0x237a206c9cf03c2 0x110e7288e150562 0x4b4628812502ee))) (q (q (w 0x163c2d184491cf6 0x77c0ee85f3122a 0x371c7284449862a 0x157436d86691682) (w 0x18142f185391cf6 0xb8c2608c8f0892 0x103440985f3122a 0x77c0ee8223113e)) (q (w 0x2382224c31503c2 0x131436c8c8f1242 0x14e4096855d18a2 0x88c224846514de) (w 0x103440985f3122a 0x33ba224c89f062a 0x10fc09884a90a5a 0x10401a844914de))))) (q (q (q (q (w 0x203444f8095069a 0x392c71b86f68aa3 0x87c00e8077023a 0x10840e781bb1876) (w 0x4b40a98c510896 0x17b418a86031256 0x284725444b8046 0x5dc7608a7b00ca)) (q (w 0x4b40aa839118a2 0x112c30284410952 0x17cc48a80c9100a 0x112418a840d1026) (w 0x227c04a834d0082 0x15442608c8f101a 0xd601185ed006a 0x7543dc80651955))) (q (q (w 0xe442968cef0446 0x4c42548e2f1026 0x11042d385390a7e 0x201401a86090c16) (w 0x2541a680410192 0x17b4406889f139a 0x2ad472840358046 0x175c2db81250fca)) (q (w 0x31443028b350bb2 0x24ac09681530076 0x24541718035068a 0x8c2f683150be6) (w 0x367455a87e48077 0x3262db87e48083 0x10b405e80b90241 0xfc57882cd0b6a)))) (q (q (q (w 0x238205cc3450686 0x394470a8b411246 0x110c73d44499cf6 0xee01d860a8887) (w 0x112e55380cf0235 0x119466980f30241 0x112e01c844a8aa3 0xf441ee8d331009)) (q (w 0x24ac01c85510896 0x314444f84b302ee 0x2d0c400444b825a 0x204c5368c8f0896) (w 0x8c2f6889f0a7e 0x16b414382810076 0x328a225c035068a 0xf740ae880500ca))) (q (q (w 0x200415884430606 0x227c4e68c771e2e 0x39440b88e151cf6 0x8c2f6853f1026) (w 0xa1c0968c510b1e 0xd1401d86030b5a 0xc0e2258035113e 0xc0c221ca6d191d)) (q (w 0x16cc4074303806a 0x16d468b8aed06a6 0xe7c2da88f88897 0xf742254551868a) (w 0x17b444f853f1026 0x323c2a888051ca2 0xec01a830314da 0x112e01185ed113e))))))))) (q (q (q (q (q (q (q (q (w 0x112c3d3c12d18a1 0x2bf40bb88008897 0x345c62883530662 0x16d4096880f0fca) (w 0x2e416685b30b6e 0x154440283dd0896 0x16947178a6d191e 0x273440686030606)) (q (w 0xec29f8813006a 0x2e601185ed113e 0x12043eb42cd8c12 0x1442181c3450686) (w 0xc9c11382a7053e 0x197c5618aa90652 0x22f440289ab124a 0x2b741c8839f0c66))) (q (q (w 0x1f941818d1711f2 0x227c495815301fa 0xdb41a28799101a 0x323c0bb831505c6) (w 0xb342f9891514da 0x14fc4098539006a 0x8c2f6889f0076 0x27441d784b0859b)) (q (w 0x202c70a899f0892 0x198c46785ed1006 0x5bc73d82b1064e 0x5242da84431ca2) (w 0x194020414986da 0x39ec68380c88083 0x57c45e84470cbe 0x3ce472581cf0082)))) (q (q (q (w 0x23e467c839f100a 0xc540b781491a2e 0xd142f982e3122a 0xec29f8813006a) (w 0x56401185ed113e 0x2e430482cd1ca2 0x23414c40238f4e 0xee27d8aa0806b)) (q (w 0x1061538a79120d 0x187205ccca70abd 0x125c25b40c98a0e 0x15e42f041498922) (w 0x3cb458042cd8aea 0x8cc03e430381c2 0x9647548219062b 0x1dfc0b785f68893))) (q (q (w 0x1d1a225ce8b0e7a 0x351a248c74b0bca 0x7c43ee44979506 0x144675f886e89f7) (w 0x15466448c9f10e9 0x226a04dc09b1205 0x73a2bcc80f0bd2 0x8ec19a45f783da)) (q (w 0x1ed606a84548f4f 0x31f428f47d588de 0x1f7604688fe8faf 0x1312406cad11599) (w 0x3ad4402485d87ee 0x22160e081ce90df 0x1dea448c41714f9 0x3b0c5b648c19d96))))) (q (q (q (q (w 0x18ba469c34d092a 0x70450f822105ba 0x50c35c81cf0116 0x2e3c0a287bd0b4e) (w 0x227c22685b71b0e 0x8e46b8819e8c5f 0x169c5ea81430372 0x1ae40458a3a91e7)) (q (w 0x23cc48ac34d0286 0x2db2479c145171e 0x24663c98a850882 0x17042e18bb311e6) (w 0x23ce44f8d871b56 0x11e448dc53b16fd 0x1d9c153885f1d46 0x21dc75086b9189a))) (q (q (w 0x25f40278141026e 0x2a4c143834d18a6 0x116421482850502 0x24645c0844108be) (w 0x7c6d58793150a 0x1fec455889f1b0e 0x14c549428791e6 0x14e2d688c7122a)) (q (w 0x22c50f8f111619 0x11040a189930d72 0xa1c3c980530b4e 0x14e44f8d871b56) (w 0xef447c849f16d9 0x175c2ea85a30f9e 0x361c02985b5057e 0x158416e8bfa80a7)))) (q (q (q (w 0x16d42458b6d087e 0x8e42b78b710c12 0xb7466f42878a32 0x122e16e86888883) (w 0xc145ea82390881 0x227c6c380530c12 0x158629d8adc893f 0x18222eac46d054e)) (q (w 0x361c24f830100a6 0x10a450c4053913e 0x175e0d58bfc893f 0x1f3c578848d171d) (w 0x361c15f8dab1b3e 0x24560a286b891e7 0x24663c989bb1509 0x238a029c053039d))) (q (q (w 0x180c170491f88da 0x1ef459a8b9516fa 0x153a4afc3450686 0x257a4b3cb7d0bae) (w 0x227c029800713ae 0x2f524bec28b1b0e 0x22c18282dd1446 0x259c6258b6d0c16)) (q (w 0x14c1a1828b039e 0x25f42268d87113e 0x361c145895f068a 0x257e0038053113e) (w 0x170411183d10171 0x704045821f079a 0xa6c5b487bc8173 0xa74158874701e2)))))) (q (q (q (q (q (w 0x25f645583450686 0x25f410f88c90db5 0x73c0e0808b0172 0x90c7508b6d06ba) (w 0x14c4528d870b6e 0x1fec1a28343003e 0x257c3fd85c312be 0xc9c171860a8173)) (q (w 0x313456e88bd0cbe 0x2ae475082a70282 0x14c59489671156 0x361c6d580b9003e) (w 0x90e44f8ddd0ff6 0x2f52464cb351b0d 0x257e18282dd1872 0x2324625897d8c16))) (q (q (w 0xe446268a7b0e46 0x3b3c47c8d9f0282 0x227c1218349171e 0x361c00f8053114a) (w 0x35c36a4243839e 0x56c0ae822b044e 0x1bcc33486370656 0x1824653858f0b9e)) (q (w 0x2dec45582a70b7e 0x21043dd826b0602 0x7c02988a5110e 0x90c3fd8d870026) (w 0x3a8444f8141189a 0x3d241bc46d59b3e 0x16b430482e312be 0x1fec6c38053114a)))) (q (q (q (w 0x5046268349039e 0x1b546cf8ea1113e 0x27a21bcc2430b6a 0x1baa36ac08b06c6) (w 0x1b6c5e988c98c6e 0x329c1408aa9188a 0x14e443b85b50b5a 0x16fc55c89010fa2)) (q (w 0x1b546cf8379063a 0x227c1a48141189a 0x361c00f8053114a 0x12a1bcc1cf0486) (w 0xf4430e82231a26 0x16fc15383cd194e 0x2a14750808b06c6 0x259c21088ab1572))) (q (q (w 0x73c1bc834d1652 0x229444f87fb0486 0x36ac05c801f00a6 0x18bc6ee404b9b0e) (w 0x36ac029834d0b86 0x90c36a8b8e8487 0x12a121c04b0172 0x28744be404b8b86)) (q (w 0xe446268a7b0e46 0x12c76788f90282 0x7c02988a50692 0x90c6cf889f1b0e) (w 0x2a1421085fe8097 0x2e40038053069a 0x12c1218d871b56 0x50c48a404b839e))))) (q (q (q (q (w 0x2e61828bd480a7 0x12e44f804b00a5 0x168c3058ecf11a5 0x11b425d42438c12) (w 0x17fe3048d8686f3 0x3ac2317c23f0add 0x18cc4928d0f0b66 0x50462647d19602)) (q (w 0xbf4750816911a7 0x17ac6c383070ec6 0x39a48ac89f0096 0xb6c14d40e784ba) (w 0xaf4073819f01e2 0x33ac0e781450372 0xc0402585eb060a 0x234a073c89f1b0e))) (q (q (w 0x15cc32f89531b42 0x39b4158893f064e 0x170c6ee80e71d46 0xbf475082e3122a) (w 0x16dc450889f1b0e 0x3132073c04b0bd6 0x39c3fb8141156a 0x3a84171804b0bd6)) (q (w 0x6e644f8d8705fa 0x21ca48ac141113d 0x11024afc183157e 0x121c30284c109ae) (w 0x31402a814c92fb 0x36b431286190006 0x21cc47084bb06ee 0x3842e9802712fa)))) (q (q (q (w 0x233c49080dd01ae 0x199c6268a170c5a 0x16542c986610cc6 0xc9c48a858f0aea) (w 0xa9c0e7895f127e 0x1ecc4408dab1142 0xbf475082e3107a 0x33ac0e483070ec6)) (q (w 0x227c6c38301060a 0x6e43a180e70fee 0x110202ac04b0bd6 0x1ad433483290446) (w 0x227c17e8ea105c6 0x18c65b40c59b0e 0x2e3c11b803d028a 0x149c1e8871f10a2))) (q (q (w 0x227406284bf14e2 0x60c180830519d6 0xbf475083070ec6 0x17ac0dc87430b6a) (w 0x1546c3889f0096 0xef43018286818b 0x146411c88f30ad6 0xc041828ceb018a)) (q (w 0x17ac0dc8743113e 0x73c6c380550096 0x35e24c84c2818b 0x1d0c02a80c510e6) (w 0x15602585eb0372 0x31b2062c3531de5 0x16d42d683451232 0xef4062802712fa))))))) (q (q (q (q (q (q (w 0x1fdc44f83011b56 0x17ac0dc874301ce 0x15423284c10096 0xa9c06440dd9b0e) (w 0x153c595822d1142 0x29241f583f1113a 0x13041e880dd10a2 0xbf475083051b56)) (q (w 0x39c3fb889f1b0e 0x17ac38f805508ca 0x22f40ae40c98096 0xa9c193865f01bb) (w 0x23cc1ef87d0829b 0x384489822d113a 0x53445085b51bba 0xb8c38f80c910e6))) (q (q (w 0x361c44f82fd1d42 0x6e43a180e70fee 0x40a064c04b0bd6 0x35dc44e8ba107c6) (w 0x20f43d9888107a2 0x1f3c5d0889c8207 0x40c25e87d11b5a 0x197c3558327053e)) (q (w 0x3845808913117a 0x22042da8ddd08d6 0x3a84171883d0f66 0xc041828ceb05fa) (w 0x361c44f83070ec6 0x15423280e70fee 0x15602585eb10e6 0xb8c02a814d1141)))) (q (q (q (w 0x39c3fb82fd1d42 0x17ac1828ceb046e 0x227c6c383010096 0x6e43a18dab1a7a) (w 0x3cda02ac04b0bd6 0x122c6ee889d01c2 0xbf475082e30b7e 0x361c180830519d6)) (q (w 0x1c7c44f80e70fee 0x324758804b0bd6 0xb74511405580aa 0x361c180830519d6) (w 0x19444f804b0bd6 0x15644f88d300aa 0x5fc4398d3d0e3d 0x73a064c7630306))) (q (q (w 0x6e43a180c900aa 0x361c17e83071d42 0x12c2f5889f1b56 0x39b415888e880ab) (w 0x313402585eb1d46 0x3266ee889f0282 0x228406482b51ce5 0x7e40e085c30b6e)) (q (w 0x5140a186ed0356 0x12c2f5889f00aa 0x6fc15e829a81cf 0x38f4305410381e2) (w 0x50c37682e10206 0x3244504103828a 0x40c2db80c98b86 0x12c2f5805501ce))))) (q (q (q (q (w 0x39e6c38dab113e 0x40e085814b064d 0x16dc450414b94ee 0x12c2f580c8829b) (w 0x243408f40c98b6e 0xa742db85ff016e 0x3c4073825900aa 0x2de44f81370192)) (q (w 0xf4438f8033013d 0x12fc111809300ca 0x18c4356832b02ba 0x286c2e840938cc6) (w 0x33541dd8093119e 0x12c2f58d871142 0x2dc2db800500aa 0x96402585eb10e6))) (q (q (w 0x227c09b80e70192 0x3ac411688d68127 0x2a1452485c1113a 0x135448688a10e3e) (w 0x34f476785390b1e 0x24c30586090486 0x12c2f58dab1b0e 0x227c073825900aa)) (q (w 0x135c79340938192 0x1546c3860b0982 0x1194073889f05be 0x11b40a6409f8126) (w 0x17ac049809f10e6 0x31342e18ddd0096 0x1bb2049c89f0282 0x39c12e8093028a)))) (q (q (q (w 0x24e02585eb113e 0x31340b481370ec5 0x99c75080930282 0x24e02585eb113e) (w 0x13142228ed51cc9 0x246c450409f8986 0x182205bcea311da 0x361c6d58055013e)) (q (w 0x227c4b38d868193 0x31c4152814a81cf 0x1aac07388f31d46 0x22f41de86270cbe) (w 0x2b7454288a10c62 0x28d476785d501c2 0x50c04987f71bba 0x313409b876302d2))) (q (q (w 0x182444f860b0282 0x3244398d8700aa 0x7ea073c04b0bd6 0x3abc231414b8832) (w 0x1d0c28280f30ade 0x1fdc6d589d30b9e 0xd8c02585eb0126 0x19447e8462829b)) (q (w 0x6e60ad815d019e 0x233c32f8b4b0299 0x5a40dc8631117a 0x50462681370ec6) (w 0x361c02a86090b1e 0x1bb41b180c910e6 0x39c44f8143028a 0x17ac04987f7054e)))))) (q (q (q (q (q (w 0x2dfc751414d8096 0x53423284810a76 0x361c0a588a1054e 0xc7404987f71b56) (w 0x17ac09b876302d2 0x227c0a08c4d0096 0x120405b414b81ce 0x36ac6c384650912)) (q (w 0x5a418e80930fee 0x12c2f581370ec6 0x39c44f8141189a 0x1d0c079885e816f) (w 0x22842d689d30502 0x33c42f414d8b1e 0x18dc5bf815b0e86 0x16b40a682810de6))) (q (q (w 0x10841a680b70b6a 0x1fdc6d5814b1cea 0x50c0a286ed0126 0x504626876302d2) (w 0x15430480b50c16 0x21cc44f81371b0e 0x39c02585eb0192 0x154305809312ce)) (q (w 0x1baa05bc89f1b0e 0x22820a5c22d141e 0x88c7a582a70b6a 0x52c38f80770142) (w 0x7e436a8d9f07ba 0x15341db8549113a 0x32443980e7016e 0x182429c83bb172a)))) (q (q (q (w 0x1fdc02a8d870c16 0x50c0a286ed0126 0x17ac09b876302d2 0x227c0a08c4d0096) (w 0x32603b81ce816f 0x2622073c08b039d 0x361c48086d7080e 0x20a404980551b56)) (q (w 0x227c02585eb016e 0x218c73684528097 0x24e2718e3c80ab 0x20a205bcb3d0efd) (w 0x39f20a6c8010bde 0x171c69f846d134e 0x34c0b78a7c8373 0x5dc2f7880883f7))) (q (q (w 0x1c7a121c14d1dc6 0x12a12ec70f0bde 0x18dc0ae42878b7a 0xc1e22886a3057b) (w 0x349463581b90fd9 0x1a8c31b816087d7 0x1a45e080e10913 0x398420b825d004e)) (q (w 0x22dc4a584051bc2 0x11946fb804b1272 0x122e6cb89490986 0x1674211847d15d5) (w 0x67a26acd970096 0x5346cd851993aa 0x15266cb829d054e 0xd4c2a6c5b91be1))))) (q (q (q (q (w 0x1744374895308a2 0x4fc096858f0a92 0x37ac013860b0c0a 0x2b6420b8a6b076e) (w 0xd342458de11cc2 0x135449c88b71296 0xa1c6fb804b1bd2 0x2524261846514da)) (q (w 0x168424a448b9b2e 0x12c26189490916 0x16c4025448b9b2e 0x108c2dd8aea89ab) (w 0x15d66cb804b0b3a 0x5347298b191b35 0x100412e818b030e 0x365c4a486090f7a))) (q (q (w 0x2a122d0c4d7076e 0xd3402583f30afa 0x2cc72943f3876e 0x24dc0a689b70312) (w 0x36322d6cd97025a 0x174454286e9082e 0xcb412e829d07de 0x16b46f5824302ea)) (q (w 0x167c30183f30a9e 0x9c23685a10b1e 0xd341c183870b76 0x37dc02583b709ae) (w 0x365c4a48de918d6 0x135e16380b287e7 0x5c46cd83111ca6 0x153e6358d970486)))) (q (q (q (w 0x17841f784171509 0xc4426b8e5319ea 0xe1c1c18d971b36 0x33c79a44d7869a) (w 0x254c542841708a6 0x174412e86e907de 0x135c0a682a70316 0x9c236854f1bd6)) (q (w 0xd341c183870b76 0x25246358df70096 0x18142c7860b143a 0x366c16744d79b2e) (w 0x33c08e811f007a 0x1744374895308a6 0x4b409f80cd0a92 0x37dc2f08e531b2e))) (q (q (w 0xf46cd40cd9bd2 0x3346f582430a9e 0x394c635846d1b2e 0xf66f48df70bc2) (w 0xc44163813f0a31 0x5d40a68deb1b36 0x394c01e825d0316 0x9c24e84170bc2)) (q (w 0xecc73084a915b2 0x18142c784d70686 0x12c1f98a1d0c16 0x37a46358df71b2e) (w 0x2ebc09f8d92807b 0x13542ba803c819b 0x1d8a01ec48b050e 0x3321f9c7550bde)))))))) (q (q (q (q (q (w 0x9740be8e530276 0x3360b58deb0302 0xcb226bc3111a11 0x55a28cc247058e) (w 0x8446f980a5022e 0x167c28c8dd90482 0x12c188860b0c12 0x4b46f540a59b2e)) (q (w 0x12cc0528243022f 0x45a052c0cd07e6 0xfcc052825d02ea 0xa0416940a5819a) (w 0xc4455886090646 0x2947298189029a 0x365c02580cd07e6 0x2942628c6a814b))) (q (q (w 0x374201ec287007a 0x7e2052c2fd0282 0x381c6e88d091a1a 0x4dc05280cd8282) (w 0x1c4208bc03d098a 0x1c143ab877702ce 0x50477a8d3d0423 0x4dc17e80a51292)) (q (w 0x182c2ce83f4814b 0x25d40668a6d0c12 0x45c0258137014a 0x342451b40a5807a) (w 0x4dc0a082c103f2 0xccc1708407040a 0x179c67540cd8662 0x37ea08bc96d046a)))) (q (q (q (w 0x1d0c0b282418282 0x90e3b18ceb058e 0x25a43a581411cbd 0x179c121451985f6) (w 0xbe417b80a50a32 0x902121c03d05f6 0x33ac123871f02ce 0x146601e80a50ec6)) (q (w 0x59c2a4c1410f1d 0x1dac3e282470e4e 0x90c19a85190bce 0x29417b82f905f6) (w 0x45c0fc4243807a 0xb840668205035e 0xf405282430666 0x7e60b48548819b))) (q (q (w 0x20c40fc81370ed5 0x7e606680a5007a 0x1bb201ec1370079 0x1c7c09d8baf027e) (w 0x5ec0bf8dfb0e86 0x20a401e876302d2 0x33405281f90bce 0x1bb42f3892e807b)) (q (w 0x3361a483d2814b 0x35a20fcc2bf0f9d 0x264c1ce42438be6 0xf4e4c98ed2873b) (w 0x2952107c20f1981 0x5d432a44e189c2 0x15260d489b48a33 0x1b221a5c34b1321))))) (q (q (q (q (w 0x12640a4454f857e 0xa1614284248293 0x52a205c3450815 0x5ec081414b87c2) (w 0x10960bb85d48207 0x2672130c5c704c1 0x12142ab449982e6 0x102e1a4840a8aaf)) (q (w 0x5720a5c1730295 0x16ec01345a1918a 0xa1c0258add0b5b 0x16c445045d5807a) (w 0x22f432f8327054e 0x1d8c3fb82f50baa 0xa1c02588291146 0x17fe6cb8137007a))) (q (q (w 0x115c301c4e9036d 0x191412b84390162 0x18f431c864d0dc2 0x3846828d810396) (w 0x7fc17785bb004e 0x22bc153832b064e 0x186c4a6865f09aa 0x175431888bd119e)) (q (w 0x1dac3ff87c3111e 0xa1c2ff85e71062 0xb5401e804b0ae2 0x50c0528013026e) (w 0xaca2ffcd97028a 0x22bc22684650986 0x2c430182948c4b 0xd043248695083e)))) (q (q (q (w 0x12ec25684331b5a 0x11142d7434186e6 0x21ec2d7c4c30662 0x17440e9829d0682) (w 0x105c575858f0b9a 0x22bc312845312a2 0x4c01e804b0ae2 0x1aac30d88cf0bfe)) (q (w 0x18c44a68d73117a 0x5140a180a50baa 0x4dc3b5844d01c2 0x35aa301c88f1b2e) (w 0x16c430142f985f2 0x36bc2e846038096 0xb04004462588a6 0x163c5754627858e))) (w 0x1543a1841714be 0x12c14e82f90c4e 0x228444180e1089a 0xab))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,8296332496021207130562548075782162),(11,827042477460455760500823244872),(12,846849518089030855946956030024),(15,16241279009),(17,1139543759115231370),(19,14362787926),(26,5801368372192018433410412634103822),(29,8523418192982236848267),(30,15704932385),(32,36572404367797585294180384),(33,14352192925980401221638),(37,1982698),(38,1062978716488294539),(41,133053457416306),(42,34349102242304159133759559720459250916260554661919),(43,911196412064140109638250856502),(44,702645114417717281),(45,8929093423172072710258),(47,138554707198157),(48,7527118353371980005520),(55,7711585796857854591121),(57,932325396946477086),(58,14362001441),(62,1026919683100868776),(65,113812742332555),(68,113810125037703),(73,130304208887976),(74,139104463184077),(75,1040445326933483655),(76,133054866538592),(77,554655172533157426116802183201),(79,1139545412141351137),(82,1135035758756839558),(86,626472622245421638799381364936),(87,465561775529117575319551556915063255744546),(89,65289816507438526236926088),(90,16442949781),(91,2676402520823966868092828850556565119673040926),(92,76473487166040116714340466),(98,31133049944360135990435854),(100,9731956871),(102,1085496718383653069),(107,16711950489),(110,227051298873358),(115,13892706439),(118,9150666050926625734753),(119,968361341193633816),(122,34155733468823776454246414),(126,824251650810216583),(128,963870386419859607),(129,6491064347701306574378929165115414),(130,2951834876848168493073),(135,1058448728514699406),(136,73147133363158017295720562),(137,8929093428119875035250),(139,76170960581241830085353644),(164,76473487373228242582053017),(165,4169450592853186306065),(166,128655746875456),(167,6862891440529069260833),(168,65289668897444494956437639),(198,80273610948643),(200,4316799350066922192914),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209395299),(219,1324114368224616454),(220,8634085150472828559449),(222,1139540460647653546),(227,1035927981128999046),(231,174),(237,931005871429744064899861381174),(243,15054083459546891345990),(247,1139539913509134509),(248,1080966727188471920),(251,837765199746654346),(252,1139547611097399374),(253,3247018815224801386521),(254,125359426797775),(260,307044495029234019142147137554),(263,1058470169796796589),(264,864778000343892001),(267,7627097208897392872371151748735037),(269,96768433111182),(274,7870367244415686452791706793541649),(288,138554170105886),(289,133050705952893),(290,8892168412026620747834),(293,76469022594540036868530201),(294,62476231120297846563851675032787419202),(298,117570471175457090184601610),(299,11289920815357093109778),(302,128655343878160),(304,1035928528602734689),(305,837769598330101906),(306,1089971177462849682),(307,1581239),(308,129205167005838),(313,3579082725447983947798),(314,1085473625216540847),(322,7969952810479152873606),(323,1917111),(324,2515301073221988146218706173182010),(331,9150449853946866901047),(332,86447125146319662665621518),(336,123617129618052973334986786),(345,9298167937122211668057),(347,2398328957551801262094),(348,869296444452053046),(349,968389930576674995),(350,238046415151118),(351,139104932995265),(354,9187577554574280925337),(357,9335137998015013806255),(358,4464630027627306311705),(360,1139516821214773400),(361,9150454358654328406168),(373,11806479192865622130720),(374,7084252354570109820987),(385,26297162157928485549760526),(387,26599578134324321804607502),(394,72846193157825370428661928),(399,1040445326933418126),(401,139104933011644),(402,888878731603387024313852297264),(416,17678218866634086520540377054267893648052905503533182222516230),(421,76473708761182573151494313),(426,3813882065300745560857892824355396323750723615),(427,12027736546106405347334),(428,12027736550504451858438),(432,1040449725315760270),(435,963883583378350223),(437,128107467563142),(444,12987052816778924843040),(446,129207180583113),(448,34156139369260888915304480),(452,131957033476281),(453,55616786497414924738887814),(455,63173790476715710720688274),(458,1486246156249423882),(460,1085496716705767594),(462,15705194635),(467,130305953980587),(474,626470808561476750534359187570),(476,53199082445646305766228104),(477,130302598029450),(489,14094532747),(490,13245271208861257801798),(492,3579060206902842753046),(493,133053121257526),(501,4746638509076484812725532666101782),(502,34155991763780352463994912),(503,1026937277300465809),(505,128655343976476),(506,1067478470241165512),(511,8670811988390866698375),(512,1085492868750647441),(513,1085492869623087313),(514,1026944424327389329),(515,1026926830530494635),(517,1080982672120619214),(518,1139543212648169641),(520,1080987069898670224),(521,12987016787981905813536),(524,1121521666105204940),(525,1271282688770091462077457424766480533688680471),(526,62568515887658852229988495),(527,1522279351851835410),(530,76469022639588129984929823),(531,62569216913475997873062026),(540,931043344219167655751412285492),(544,103916399624367),(545,133054397366368),(547,86749762154834328348262425),(548,596756014607177867081553363110),(549,1008911880251703329),(560,896316391606640786),(573,1040445325121503367),(575,139104395567261),(576,1026940026482163865),(580,188568324718606),(581,1053966021890097330),(583,7747988333813628657678),(584,138554706690072),(585,12987052816778589241376),(586,1121521666642092236),(587,136904500322449),(588,34155069282441684479819793),(589,8670879544034477555811),(591,8412683683694915035283),(592,1117015867454570648),(594,819754099772031030),(600,307039356319737415769300418588),(602,139104530112700),(603,76473708765686172980248776),(612,76473561182725834427515087),(614,571996610170284746407102693518),(615,1094504467595583658),(616,100067303481398),(617,1859799),(618,2040042),(619,1139516820342153361),(622,206716307021912),(624,9150670557827942711496),(633,7084234306634415071249),(634,62569253788949747051257990),(635,819742553154830390),(636,8892380109248801398926),(637,131953946189936),(639,133056142303399),(645,122114716163302961300955206),(648,1031447472856350753),(649,8965937322789081505846),(652,436899746691670033),(653,102266796138550),(655,1080992019110232232),(656,1117020816129196200),(657,1117024664621220008),(659,12987016787981637378080),(669,86749762154834878104272928),(670,307042076882487431396084695084),(673,6715128301021855014966),(676,76473450479738445022986409),(678,133606367772774),(679,76473745654670720771915854),(680,1080987069696835665),(681,1135039063399170220),(683,1139539913442271447),(688,5131749237812957737040613264850975),(698,1117021364744044722),(700,138553901662310),(712,1139543212648243401),(715,945858186933665938),(716,13724936101522781667380),(717,118209245339783),(720,2398346971950310744078),(724,124528694017792039813840928),(725,9335169527061300125869),(726,16308944982),(727,9150688566176655040696),(740,124526480408516941180502096),(746,1288158148234240031),(747,9335142475223409205418),(750,9335174030109963845837),(751,15704998003),(752,4464634531228745654297),(760,1751968432419323962),(763,15772000427),(766,37783396393906147640672288),(767,1135035761844174879),(768,1089933789302071357),(769,76170960513657043308437535),(771,96217938927639),(775,14351864145614343323654),(776,8486466158039661658246),(777,9335169526511208628397),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,3449143),(782,34155991687204313848217632),(783,1932097572630560800),(784,3547451),(785,1860017436120989718),(786,511841506800300719987525046715560516452374),(787,8412584594056007590023),(788,3514649),(789,3547417),(791,1085495067505189009),(794,3514655),(795,3547423),(797,14647165183078376472610),(798,14794739135668052885538),(799,14499591248083033849922),(800,1783493629810917434),(801,8265010638717283434592),(805,3186995),(807,1819518576525467666),(808,71032878246906568029356166),(809,1085495067505336495),(812,3547447),(813,13872496542762075086873),(814,80273610948675),(820,3547457),(821,3187015),(822,2515308503280075497729613917339700),(823,1837536825339363386),(824,76473745654670720772096200),(825,3219795),(826,14942313105852063088706),(827,15052993570294320398402),(828,3219829),(829,3318087),(831,3187019),(832,3318091),(834,113808983597127),(836,1085494515534741673),(837,3514703),(840,3187027),(841,3252579),(843,3318099),(845,34155991763778151360233489),(846,139104529907893),(848,13208413754460270772294),(850,129206173704365),(851,8412584596254762442891),(852,711649014735487006),(856,13577348635934461657136),(857,1035908187906162790),(859,15772303565),(860,1089951383434608754),(863,3023207),(864,3449191),(865,3481959),(870,1089985472926007438),(871,1080944184179867760),(875,134703127953589),(879,702641815480746012),(883,1116972981198831736),(885,1288072926284996625),(886,1053922586415644778),(887,103375628089502813068115986),(890,139104060137651),(891,436897547668414481),(892,122408203798455938494070850),(893,100957481266335730660638790),(894,2914918868503589281806),(895,133056410042454),(896,837771247731761298),(900,11806208973589243494429),(901,1139540461050364085),(907,1000285777286429109445917474850),(918,684627416971264024),(925,1058470171138973835),(935,626472622171585122908642083016),(936,34156139337730741036646417),(940,8265069192108703334433),(941,9335137998015148204239),(951,1950094376806252576),(952,1085466478122352670),(968,36574286156395326617550880),(969,1139547061408899277),(971,819735405792378934),(973,837749804301860922),(975,864771402066083904),(976,34156139261156903793066016),(978,113262248116302),(979,106115221545105),(980,129207784562827),(982,2941271),(984,129206576603278),(986,12617969311017995788313),(988,34156139261164601313984526),(990,1139544862251368652),(992,106114483200145),(994,1135006073687965820),(996,819742553893027894),(997,1085473075191349264),(1002,12618009843414642122777),(1003,8855486620551022502030),(1004,1116992773347090489),(1005,11476811910),(1006,113811198828691),(1008,869290946491195534),(1027,8265105217604838694970),(1030,1139516821147656362),(1062,927840490828922958),(1070,16175079631),(1079,138552291049550),(1087,1035926881885814886),(1090,12282290311),(1096,7784922363703542931478),(1112,13429788191944845393964),(1113,11806461178465904492561),(1114,12322934001327489499206),(1115,1026940026280878283),(1116,113813011112078),(1117,3383655),(1118,3383583),(1119,2629919),(1120,7600770210677578539041),(1121,9150621011627119288416),(1123,1085492868750647503),(1124,1950102071508459537),(1125,2941215),(1126,106115422871725),(1127,3449209),(1128,3088705),(1130,29319845722928921377816598),(1132,111230510470421426278826073),(1133,36574286124867380446691360),(1134,299615645461932312132019552281),(1135,36574286124865180886564896),(1136,12986944725439260139551),(1137,13872496542763753201752),(1138,2892063),(1139,36574286156377732552261664),(1141,8855148803293056737310),(1142,1116998272919207993),(1143,4464580488031405129753),(1144,15772303567),(1146,7637740263871517638790),(1147,1058448728514674830),(1148,133055269994698),(1149,1103515515208163530),(1151,10671513742),(1152,139104597057723),(1153,1008911880251637793),(1154,1094477525801844870),(1155,11437526296992653131814),(1156,34156139369264188121284678),(1157,10551974489564368805902),(1158,1117027414004408500),(1159,1139543212648366288),(1160,1139543212648317130),(1163,4103505916690493054526937070523963172245274690),(1166,972861642084778041),(1167,113643491678320666228826199),(1168,3514721),(1169,2892097),(1170,3481935),(1171,106114617548957),(1172,1139543212648308937),(1173,10537189434),(1174,133603548512320),(1175,1134987379708313724),(1176,1008886590141939808),(1177,125359426756761),(1178,1135039063399211201),(1179,16980123821),(1180,1026944424327389391),(1181,8301989711202151415872),(1182,3383607),(1183,36574286084320138514333728),(1184,2629943),(1185,2398324453952576544793),(1186,1292563332980850710),(1187,2066283055127843823638),(1188,2072805),(1189,1139534415347220690),(1190,3449175),(1191,2810143),(1192,3247018808625517027350),(1193,3383639),(1194,3088727),(1195,1292563883072307222),(1196,153824247165813226898073070772647151149090),(1197,8855148809893817745441),(1198,139101174358189),(1200,9150593984536427307062),(1201,2892119),(1202,9150593972441799458873),(1205,29319845722916825407553568),(1207,932341891634380959),(1208,14315123807345938333762),(1209,36573843362462369484898329),(1210,16980418748),(1211,3210102802479893889038),(1212,1058448728581857446),(1213,1062978718233223343),(1215,1116980128024412280),(1216,3383631),(1217,29319698112943136232964110),(1218,136905372827817),(1219,2744607),(1220,8929070911221921120426),(1221,139104395731117),(1222,26599578080260235488075790),(1223,102266796220470),(1226,127005875323022),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,8929061886975671803965),(1232,2040035),(1234,9150670557827942449320),(1236,9335137971074227364009),(1237,3481969),(1238,15101190289),(1239,129206173802669),(1240,932356186829086879),(1241,1040445877024571527),(1244,10671538254),(1245,1026938926702100680),(1247,968387732895285383),(1248,623996740321928747607938793624),(1249,3579082724901046706193),(1250,109413622153383),(1251,7651246166),(1253,133056679297229),(1254,139103992914077),(1255,1139543212648169648),(1257,13872496542762679066649),(1260,8053997654),(1261,7651115062),(1262,936862532081139847),(1263,123155973718112),(1264,8633913992245169733770),(1265,1035927981263085710),(1266,1116976274834137143),(1267,963853886832238615),(1268,113813212414094),(1269,9335137998015148269772),(1270,1139543212648317135),(1271,16242229475),(1272,113811735699591),(1273,129207784300683),(1274,15772434571),(1275,1139539912099848367),(1276,129206509420686),(1277,72846488503903778604712080),(1278,13872496541113814548536),(1279,1139543212648317098),(1280,16979501165),(1281,932356185352691847),(1282,1058448728581857422),(1283,139104597450987),(1284,7084261359569871495198),(1286,1859767),(1288,594278926635913260167079264398),(1289,932339692342485135),(1290,596758433233301074223644999712),(1293,16980082805),(1294,16980476085),(1296,103915594293390),(1298,869296994879168658),(1299,96218408665227),(1300,80273879416966),(1301,139104596992181),(1302,16309199050),(1304,1008905284121591904),(1305,1040428282691068039),(1306,1103514963975757970),(1307,711654513233231905),(1309,1085481323139809415),(1310,1058442130840871051),(1311,788222854663643278),(1313,16979435581),(1314,282280555201983913344918634514),(1315,1693488158186602552),(1316,132506252411087),(1317,1085463728873529489),(1318,139104932765884),(1319,1116998270905163831),(1320,936862535503962271),(1321,8855301946026721869968),(1323,1103507267595632840),(1324,1026944424662982860),(1325,7084401006900703273116),(1326,864778549227216960),(1327,13872496542762007986201),(1328,136905037275306),(1329,29319661219450040407744537),(1330,18438295717155610491609110),(1331,12953493680),(1332,2951834876848168493070),(1333,1117016417008984216),(1334,1843401),(1335,139104060383445),(1336,12987016787981636993041),(1337,29319698112943136233275424),(1338,129206576603334),(1341,4169319985712998899729),(1342,3247018815222586794006),(1343,851278746468188298),(1344,1288077326546100249),(1345,15101173905),(1346,128656954998988),(1348,157239759601695),(1349,9335137998015349399721),(1351,29319698144468883111936022),(1352,1026944424662892697),(1353,134702725243050),(1354,1292586425275514912),(1355,3579064711049474465806),(1356,2398346976348357255190),(1357,132505111371945),(1358,133054732910670),(1359,13960339595),(1360,932356186829086859),(1361,13892837519),(1362,2066283061724913590294),(1363,3579064711049474465814),(1364,13577312604388730871887),(1365,3247018808627060539423),(1366,12987052816778052313120),(1367,7969817691493336531089),(1368,139101174431901),(1369,8486322025257252274310),(1370,292766964819157017),(1371,139104060186781),(1372,139104060186811),(1373,299615645646426784365235789894),(1374,3514711),(1375,9335169527060830625945),(1376,132506453811412),(1377,100949475365906288218857546),(1378,34156139369260888311283782),(1379,71032878224384719387189382),(1380,114363102478471),(1381,1843281),(1382,1139516821147631786),(1383,1843289),(1384,16980025523),(1385,1103515515208163498),(1386,15101198425),(1387,896312544523829383),(1388,1654931),(1389,15906521293),(1390,1288077325875019807),(1391,130307229155533),(1392,1085463728604979342),(1393,8855486620551492485288),(1394,3247018815222586794009),(1395,2951834874649145237521),(1396,55497419007051623021921723318199173186),(1397,74962403921718345767469234),(1399,11437373169657520209951),(1400,1121521666105114777),(1401,36573843362462369485094944),(1402,139104530301141),(1404,1589806406348177440),(1405,1094478076094881962),(1407,34156139369251542462447686),(1408,10551929453568162258958),(1409,76473450479742294387597524),(1411,12618009843415447429145),(1412,16175079569),(1413,96768768688274),(1414,8412526041763293757582),(1415,8892398124748231852202),(1416,103674723629439686550159392),(1417,1540347076943732806),(1418,118208171483271),(1419,1058448728514207819),(1420,106114684625049),(1421,127243907144476693860114454),(1422,129206508961863),(1423,106114214731921),(1425,1657421977235554384),(1426,16980541613),(1427,132504104689837),(1429,9335174027361922941128),(1430,680011),(1431,11879653521),(1432,68915893012529460567990425),(1433,139104396075189),(1434,1139547061408858324),(1435,1117015867454570701),(1436,106115490029721),(1437,1445699466153246734),(1439,1139547061408858329),(1440,11806461196059701379097),(1441,106115020071065),(1442,869294795520090166),(1443,136902151151773),(1444,132506990485680),(1447,1504253408134668358),(1448,103375628089503363965288518),(1450,1008923974476701785),(1451,8597218666330316988586),(1452,963870386419859479),(1453,127243907148985244444270679),(1454,111229846392185101606518864),(1456,1026944424595849423),(1457,15101255893),(1458,132506453811415),(1461,1040428282691272873),(1463,130307900194987),(1464,139104597450957),(1465,103366643761299),(1466,1139543210836074669),(1467,139103993348301),(1468,139103993028781),(1469,139104932552885),(1471,1288059732078338073),(1472,136355885244596),(1473,1932097572362125344),(1474,711654512695975969),(1475,6494033123002691993736),(1476,47153494062834282639663137),(1477,837768498281513075),(1478,129207180632271),(1479,133055269953741),(1481,76473708761182573084483798),(1482,1103514961828012178),(1483,128457039213589584102948912),(1484,139101174456504),(1485,131953879081072),(1486,9298167905236373741599),(1487,8265082710607321956496),(1488,123616834470152191827386402),(1489,8296297843674519892463142905856032),(1490,67707778714526292569571424),(1491,788210208669253766),(1492,11806208973588706598929),(1493,626471110977435130874136502479),(1494,129207784562858),(1495,87421443252359),(1496,139101979762861),(1497,9335169526511208620205),(1498,129207784546474),(1499,4169319983513975644177),(1500,510087517066008461280727744544),(1501,279805884750227058271423963150),(1502,15772115115),(1503,34155733468823776722681870),(1504,12617969311018801094687),(1505,1058448729185902765),(1506,15772459210),(1507,138553499009120),(1508,12987070831177165439005),(1509,1544782504635138079),(1510,3247018815224130306079),(1511,596758434229920705695758803117),(1512,12322934001327489499150),(1513,8929021365024385925136),(1514,1089970077414260850),(1515,8412584591307564245127),(1516,73147133340642768407642226),(1517,68915892971992665942253714),(1518,8412526042313250930856),(1519,837768498281513018),(1520,96217938968711),(1521,96217938993287),(1522,846779546095444138),(1523,96722736381154319414001696),(1524,810742502202261534),(1525,864790096045736000),(1526,58034896418080613427060769),(1528,864791740279365696),(1529,8929070911222122463402),(1530,8486466157489234174016),(1531,1094480267869478976),(1532,102816753819818),(1533,101716571013289),(1536,6862977020473640075402),(1537,102265185861767),(1539,1139539913509036205),(1540,1080977166776803345),(1542,8486322025807343861928),(1544,36574175471427282584936465),(1545,1139543212648366256),(1546,69520060742900351029821599),(1547,1013422628717961364),(1548,788217355763310608),(1549,8670866033785418596487),(1550,8486321976872633163830),(1551,106115422945461),(1553,1139513522210095274),(1554,1058470170803527855),(1555,8670811983991746445447),(1556,1053969871657287846),(1557,8892389114797715054767),(1559,623994626140594960057253593254),(1561,36574175493945280184918033),(1562,1040445325188653191),(1563,792729753027223687),(1564,788223404620783751),(1565,96768768532615),(1566,8892141388779454971934),(1567,76473450290565817780527273),(1568,13577348635934797389872),(1569,8892141388778314014750),(1571,72846377854976078946623658),(1575,9150512907648506642489),(1576,133053390503966),(1577,1085492869623120084),(1578,1139544862318485692),(1579,139104596959389),(1580,1058469621383159953),(1581,138550948642846),(1582,9150422813659485626426),(1583,9150404799260976144438),(1584,72543260834744847966658703),(1585,1117024664621293736),(1586,91819892392071),(1587,1117015867252736089),(1589,128657894359136),(1590,1080981022584717456),(1591,11208482950),(1592,8634085150470546735193),(1593,138554572169328),(1594,7121294485151041167390),(1596,9187347845151808798750),(1597,127004197142558),(1598,128104850071694),(1599,1103511113872875695),(1600,8855364996965891448886),(1601,7121262966551994310710),(1602,1026944424528707788),(1603,7140032177226189398194071995605024),(1605,299615645461932311582263738393),(1606,130305752514731),(1607,133055940870240),(1608,16175112368),(1609,9298194954321929101383),(1610,7084252339176946802713),(1611,86446092128651537480417311),(1612,9298276032309361516649),(1613,76471679385112646035685406),(1614,76473450479738993033724076),(1616,96217938968721),(1617,129206509445262),(1618,9298240006267967209642),(1619,9150675058121249792105),(1620,9150639029324163661929),(1621,11409866894),(1622,8412584591307564245134),(1623,103672510020164587916820560),(1624,1116991675178483832),(1625,1058449279075877039),(1626,1058442681200779430),(1629,1139543212648046779),(1630,139104395681965),(1631,9335169527061702738093),(1632,1062978719843836079),(1633,124806650757288),(1634,8412557571359201657000),(1635,8929151952371149840465),(1636,616567892894588976283856076968),(1637,9150548930945954291766),(1638,13872496542763753201720),(1639,8670811983992216232071),(1640,1094478076094898346),(1641,9150675054829426393177),(1643,126456320385126),(1645,1085495068646301872),(1646,1040437628540108969),(1647,102816149790890),(1648,8486430102296889712670),(1649,127004197232670),(1650,8671010152272834715817),(1651,1022419932166848682),(1652,54408008319310178454085665),(1653,1053941280395296874),(1654,1026919682631098536),(1655,11812552850),(1656,125359426797713),(1657,138555109081203),(1658,702645114417979425),(1661,963870386016215063),(1662,1008893188151312417),(1663,4543737650481146651058823999266847),(1664,139101174431925),(1665,1094476967924981783),(1666,11437373169657520111647),(1668,106115489980561),(1669,9150688561780017922200),(1670,139101174341777),(1671,12322888959833724805134),(1672,11409891470),(1673,792729753027199111),(1674,1860030078961049617),(1675,133055269781590),(1676,12987016787981905428497),(1681,1058460275534323857),(1683,1058442681200550027),(1684,15772278931),(1685,12323339334091253866510),(1686,70729798237272470224715911),(1687,8892357580805170086023),(1688,932345739992227975),(1689,129206576603271),(1690,1950089428668399654),(1692,132506923409578),(1693,125359426732185),(1694,125359426314385),(1695,14362820694),(1696,129205166981262),(1697,13577312602188029632529),(1699,136904500322508),(1700,138555110015096),(1701,15101263953),(1704,1035951623716331725),(1705,8782716688776668839248514517295126),(1706,11806461178467179749408),(1708,9150404801458388541468),(1709,139104396075125),(1710,139104932536501),(1711,9335137998015349260457),(1712,138554170064950),(1713,11843949209388933840944),(1714,8928926761944420720733),(1718,138555110080632),(1719,128657893859424),(1720,932341891634348167),(1721,188030850195478),(1722,11812520078),(1724,11812552870),(1725,626472622208528154501192302766),(1726,11806208971389213605905),(1727,26296202859679909463449622),(1728,3209985700644520198175),(1729,93469830946951),(1730,12550799530),(1732,11812397191),(1735,1058448727910523015),(1736,932341341542989959),(1738,6899870507521614692486),(1739,16913350842),(1740,842269349196734606),(1741,1139539361538744488),(1745,9150404794861318774800),(1746,72846193301955953479245993),(1748,129758144053387),(1750,123314123386407213708361757),(1752,138554572750960),(1753,133056343523430),(1755,6789217056979600720008),(1756,702640713217089569),(1757,68623707732133345900019043124610875426),(1758,138554573144176),(1759,113643491624268673533354039),(1760,13208332681419566997542),(1762,9150512902143969075257),(1764,810742502202245148),(1766,9298244509318241558704),(1767,1396214294466838550),(1768,1008911880251736097),(1769,105565599457344),(1770,1026919682966642856),(1771,6862891410292029530143),(1772,1053944579467083944),(1775,1139543762806513837),(1777,931005871798895159290219675704),(1778,1139535513248047272),(1779,54408192786748712834834463),(1780,136355146842232),(1781,128655343992862),(1782,8670987641971212140682),(1783,139104597057717),(1786,9298167906338033598497),(1787,128655344189494),(1788,106115422920857),(1789,138554169868318),(1790,139101174407321),(1791,7489887044116827856913),(1792,1135009372759752872),(1793,16913416251),(1794,16913416378),(1795,1008893188419747873),(1796,106115422855313),(1798,711652310518341665),(1800,711654513232846881),(1801,8855473044873370263623),(1802,9150422813660022513722),(1803,76472970675220451356410024),(1804,810742502202146832),(1805,5030631862445970944682165109637176),(1806,8486367031562886520896),(1807,9298122867041077305433),(1808,136902151053457),(1809,16174817457),(1810,8264843959342521901081),(1811,8929151952371149709393),(1812,138555109081147),(1813,138555109621880),(1815,1089973376486047912),(1816,8486430081957669707854),(1817,8670987639219748421766),(1820,76473524262212790373720271),(1821,12322861933837510909966),(1824,41210611520316187947307356373102362654),(1825,1139539363686260893),(1826,5132063721132225748185070303608976),(1827,9298194954326089850951),(1828,102264246001680),(1830,1090000316533719118),(1831,102264782872600),(1832,133053390454808),(1833,128655343943704),(1834,15680196381248863199246),(1835,131953878524016),(1836,614090803336724210853124178064),(1837,9150548933144977547322),(1838,133057014612080),(1839,9297870667660967288857),(1840,16309215434),(1841,8929093430319905046642),(1843,132506453811353),(1844,100949475365900790123339790),(1845,76171182140359338062487722),(1847,12953460905),(1848,9150666047630171045977),(1849,6789226075724599992455),(1851,1089982169760186482),(1852,136351925076083),(1853,136355683713144),(1854,9150593984536695742522),(1855,9150639020532969963609),(1856,106114617516185),(1857,129758144315579),(1858,68915671633582329186009230),(1859,9298240006262598221958),(1860,58034047809302028981575737),(1862,1008911879848984609),(1864,7084387477404552478753),(1865,1116995522596487288),(1867,711654509541597217),(1868,32154296149512646441001482581962825534671677554717),(1869,105565600014400),(1870,8486367051903113371681),(1871,58034269170230913495998497),(1874,1116995521724072056),(1875,113262180851790),(1876,1085468127255675049),(1877,9150670557278186627245),(1878,76473450479738993235148974),(1881,9298023790046486437952),(1883,13577312604387119996945),(1884,886434587192676242981432901662),(1885,47153494035810483368894497),(1886,864776900026572833),(1888,7747992842361058353166),(1890,9335151485171711508636),(1891,6973693518111768363158),(1894,139104597401805),(1895,133056813514957),(1896,15772303499),(1899,71633024136651145304473632),(1900,129758144512187),(1901,9297807599670978142223),(1903,133606367994062),(1904,7600743172038122463310),(1906,15975173134247602159645),(1907,106114684625063),(1910,69520134529876093897367686),(1911,65289816381322892860866696),(1912,8634085138376321482785),(1914,864778000343957537),(1917,9335174030110500782261),(1918,1022423230030520473),(1919,7600923336367873310753),(1920,1139543212648112304),(1921,8855364983771751915550),(1923,16174686353),(1924,16174686377),(1925,67706967188404633487999009),(1926,96723215973969593341706272),(1928,1085463728806281351),(1931,12953550993),(1933,9150593953745940783137),(1934,8264961087019841667105),(1935,450653699798704530229022687263),(1936,594266230811594686652995780640),(1937,139104396075196),(1940,11812552846),(1941,16174686381),(1945,10551893412126692392977),(1946,10671538321),(1950,11806974655895244832800),(1952,136902151053361),(1954,1445699466153213966),(1955,10588940058398791647246),(1958,8929156473015153606672),(1962,8928940288138948984946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119423684c310e5 0x18b620b8bc105f3 0x21ca17cc2f91141 0x2bac17c8bc90b5e) (w 0x135445080550c5a 0x1aac30185e70ec6 0x18c445e88cf129a 0x4dc01e804b0baa)) (q (w 0x17fc0a28143014a 0x22d202ac44d1b2e 0x16e402542f98722 0xa1c02a8d608b5f) (w 0xd4c034830280ab 0x17fe2dd804a8bab 0x1561438055004e 0x902301cd6f10f5))) (q (q (w 0x82202acd9700aa 0xa44137843d0152 0x354155865b0216 0x1a8c32c862b08e6) (w 0x73a104c9530dd2 0x19d4327424197c6 0x19346be863c887b 0x1bcc40582570cd2)) (q (w 0x24fc17782f105d2 0x4b42c783f314be 0xa44575818f0162 0x24f412e84170526) (w 0x2c442d48cf108a6 0xf402585711292 0x394c15280d500aa 0x15d46f482871bee)))) (q (q (q (w 0x9040a084d51cfe 0x4b41f94575889a 0x1bcc334862b0206 0xa9406a8a5f11b6) (w 0xc9c16b82908207 0x1a8c10486690cb2 0x163c575841708a6 0x39fc2ba8c6b0206)) (q (w 0x35415284d51bd2 0x12c2b882411ca6 0x113402a85f3007a 0x40e14381411bee) (w 0xddc0ce88030ce9 0xb5c13683af0876 0x17442e9818f0396 0xa4c14884bb09ba))) (q (q (w 0x254c32c86ab0dd2 0x11341f584530d46 0x8260ff846d0966 0x1e6c021c0430c2d) (w 0x10c37643eb8f32 0x10e1f585ef0f66 0x8a61148f3504b9 0xbbc3cd813507e5)) (q (w 0x17bc40542e585ca 0x82419543eb9102 0x114c3518669064e 0x200a104c46d054e) (w 0x19b226ec83d0bde 0x12fc1b783af0876 0x248422885d10976 0x198c3338953119e))))) (q (q (q (q (w 0x10a1b7c46d0cbe 0xc9c19581ff0452 0xfac025857106de 0x13a42a6404389ba) (w 0x233c14784510ba6 0x198c137893d12a6 0xb94193893f0cbe 0x33c06d80e30086)) (q (w 0x12c20b842b0412 0x10e23682a70be6 0x4ec1f982e90f35 0x163c49f839d025a) (w 0x12c236804315d6 0x40c2268055007a 0x5046fb8de9054e 0x122c2624043850e))) (q (q (w 0x10c081cc6b01c7 0x10e02585b10282 0x10ec1bb80a90879 0x17842e9810b0522) (w 0xebc26a8de90556 0x1aac37484bb097e 0x1a8c4a9862b0cb2 0x13741f5803d160e)) (q (w 0xa1c0a08df701aa 0x2a4522422988de 0x42c14887d506ea 0x18ac32c8953021a) (w 0xebc21986f30dd2 0x163c46f88db0ba2 0x15c46f48aeb0556 0xfac226803d0096)))) (q (q (q (w 0xa1c6fb80d509ba 0x16c4054c41708de 0x8a60a0804b0452 0xa3e16382c11bb1) (w 0x366c172ce81039d 0x24dc14742e98662 0x8a472982e9051f 0x504021814d00aa)) (q (w 0x2b92021c1410206 0x10c6f5803d0152 0xa3c72940a98b8e 0x38c63580550152) (w 0xb246cd83228153 0x11b405442298096 0x31ac02a82291bd2 0x39bc6cd40a981c6))) (q (q (w 0x1540548331066a 0x38e2cf8dee8153 0xbf45668975080e 0x2a602a804b0152) (w 0x7ea114c46d11b5 0x82408141fb88e6 0x37ac070803d082e 0x5341438df70086)) (q (w 0x24e454241038152 0x6e425484c10766 0x2bac2ce84e508ca 0x1542e3844d0206) (w 0x18dc56e42098096 0xba62e886f3051f 0x40c575858f0412 0xf402585c7054e)))))) (q (q (q (q (q (w 0x37ac054814d089a 0x40e1438df70086 0x12c08185b11bd1 0xc141808cc28207) (w 0x1c940328a3e8413 0xc8e1a985d50606 0xdd62648b711b49 0x6ec0ea8d950439)) (q (w 0x215c062832300ca 0x223420b844d06ea 0x226402584230856 0x182418283011962) (w 0x15401e85b9039e 0x1ff4021878d0206 0x15f402584d5050e 0x3d1c0af41d58096))) (q (q (w 0x319c48e832a8647 0x229c3928aa7045a 0xfbc1c1838710f2 0x22341e88939118e) (w 0xf321bac82f0f1a 0xd341ae837501ce 0xdd644684a9072e 0x32c21c1c3431509)) (q (w 0x1c9418282dd1872 0x2b6c034860b039e 0xd4c1c1834d091e 0x22f432f837510ae) (w 0x50c05a8add0dce 0x16e409b8899028a 0x2bac070859f0b3a 0x16c4446878d0ffa)))) (q (q (q (w 0xf4143804b03aa 0x2a4021844d00aa 0xca45f540b58206 0x73c2208223046e) (w 0x2b6c30582e3060a 0x7560ad88bd0cbe 0xca44158a7b0e21 0x7540e784410446)) (q (w 0xe440ad88bd0cbe 0x1d3c56d860b05c6 0x7562dc84a90766 0x1e5c53d8d830e19) (w 0x75407087f9094a 0xecc18282dd0e9e 0x2b6c254860b0722 0x5142dc85c7069a))) (q (q (w 0xf414383830286 0x167c27283bd0152 0x113457580550b3a 0x40c02580b50b8e) (w 0x24fc56a80b683ab 0xecc305874f05c6 0x12a41a18adb0722 0x1dcc3bb82a7150a)) (q (w 0xf414385b903aa 0x163c1de80a90086 0x1134575859d09ca 0x12c02a80b50b8e) (w 0x7565048772816f 0x1142182c92306f1 0xe0e4a983758a26 0x17544a381c9036d))))) (q (q (q (q (w 0x1e7c38880090026 0x2b7c0a28d3d143a 0x1cd441086471762 0x1194239846d0df2) (w 0xea4411881b01c2 0x38453e8825069a 0x18fc26c8438870f 0xea40db86450cf2)) (q (w 0xb8c1368975069a 0xc9c00d83530396 0x341457784570656 0x233c30d894d0cbe) (w 0x17cc56e8631117a 0x2f34238846901c2 0x1a469e87128037 0x20e439b88370606))) (q (q (w 0x11cc236801b066e 0xf42b88387179a 0x2d408180a900aa 0x2dc211842b082e) (w 0x34f4790401b8096 0x11944b08c5f18a6 0x11421c3c7f3089a 0x144c2e383871622)) (q (w 0xf4143801b0fce 0x2d4054804300aa 0x12c05b8423082e 0x12c58883748037) (w 0x105c05a8055007a 0x2a414387e7016e 0xcac2278f4486eb 0x1fe4116849900d2)))) (q (q (q (w 0x1304629870d07a2 0x11944b08c5f1a7a 0xf414387e706ea 0x2d42e380a9089a) (w 0xd1c02580b70846 0x15f43de43758036 0xd0c05b80550096 0x16e443843878036)) (q (w 0x2f2c22b43a986a6 0xe1c62983a90767 0x2dc2118417007a 0x38400d83470096) (w 0x2d4236846506ea 0xf41ba80e114fa 0x338200dc0b7082e 0x16a44a984510b72))) (q (q (w 0xd1e3bb8417077a 0x187428385b90f09 0x1e2438383d1045a 0x1dfc6298d3d0982) (w 0x1194239846d0e56 0x6c3c18777068e 0x2a40218055007a 0x12c05b8423016a)) (q (w 0x15c46486da8037 0x11944b085cb18a6 0xa9c3f983bd089a 0xc1a02bc5c71b46) (w 0x368c02b80690a26 0x28202bc2a70b8e 0x51411f856d0776 0xd4c1838065039e))))))) (q (q (q (q (q (q (w 0x105c20085b90fea 0x1aaa183c7f30846 0xc1c3fc85270706 0x15c69e87ef026e) (w 0x105c211804303aa 0x1fcc025803d0206 0x2dc05485c711da 0xa1c05a801b054e)) (q (w 0x1fcc02b8d3d12c2 0x105c226803d054e 0x23b402580b70846 0x2d400d81d50b8e) (w 0x15e14380430152 0x34f4410846d14f9 0x24b2183c0e1104a 0x1f9c18387110baa))) (q (q (w 0x6c47681d500ae 0xa1c02580b7082e 0x171c0548043007a 0x2eac260401b816a) (w 0x11945e640579492 0x2bac2ce894a816f 0x12c02b80b7082e 0x171c2268055007a)) (q (w 0x209414387e7016a 0x2de054801b103a 0x17442e682a90681 0x22f4467861b0d56) (w 0x2b7455580130c62 0xe742c787570f3e 0x15c420b8aeb026e 0x206c2e3844d007a)))) (q (q (q (w 0xa1c3f380e11046 0x40c0a180b508da 0xf453e804b0152 0x11b414387e701c2) (w 0x2d405480b71042 0xaa62748356816f 0x95c15480b108ad 0x19ec372864b0872)) (q (w 0x72c0ce86190c2e 0xc9c195826d05e2 0x4c467894d0cbe 0x24c43ae8631117a) (w 0x4dc56e8d81128e 0x25844b280e1028a 0xa1c02b886d0f56 0x1542f9803d0ae2))) (q (q (w 0x171c16a80a9089a 0x11b423280b70036 0x40c0a180b508e2 0x16e4718419d8096) (w 0x1c54429822d0c3a 0x34f476f83d10806 0x212439c8dc50982 0x11cc2368949033a)) (q (w 0xf4143804b08ca 0x6c05a85c700aa 0x109402a419d816e 0x37142b041cb816a) (w 0x15401e82870fd6 0x2dc00d80b50b8e 0x163c1744257833a 0x12c5e6841715d6))))) (q (q (q (q (w 0x2d42e3844d007a 0x19a45d142a9833a 0x1bcc17783e51b5a 0x174449f88df0452) (w 0x1bcc178876e8453 0x19dc1268ba10c32 0x12fc1d784ab07ca 0x163c26442e986f2)) (q (w 0xba435688cf11c6 0x12c2b887f50a0e 0xab422685f3007a 0x40c09b8d59055e) (w 0x1e543f485c700aa 0xa9c14387f90fe2 0x95c0ce85b9016a 0x2baa157c0b70096))) (q (q (w 0x154025859d0846 0xba605a85c7089a 0x15430283b71591 0x1fe41578228860f) (w 0x1e543f4819d007a 0x163c09b87530fe2 0x2dc2128797060e 0x50c0a28055016a)) (q (w 0x95c1cb82870206 0x51421287971a5e 0xba405a8287072e 0x40c12b8143016e) (w 0x28ea183c0551292 0x231c54f879701ce 0x163c11443419292 0xd043fc82af0f7a)))) (q (q (q (w 0x1fa43ca87f10ea6 0x2dc05a803d050e 0x40c09b8143033a 0x25241748307069a) (w 0x2dc0e5825700aa 0x2d415382a88397 0x2a4464b4229816e 0xf22154c4a9072e)) (q (w 0x33ec54883971512 0x105c2288453069e 0x1134588853b0552 0x51456487968553) (w 0xaa44768a91072e 0x8a43f780571272 0x95c0a181cb1292 0xf4143804b033a))) (q (q (w 0x40c054804300aa 0x2dc17480b50b8e 0xc9c4a0890680af 0x64177826f09d2) (w 0x1b8c20b8b510b32 0x12c4575866b0d22 0xddc2c789710cea 0x174c2e883af0876)) (q (w 0x1ad43798379097e 0xf402585710d46 0x171c22680550be6 0x1de43bb87730036) (w 0x2a402b81d50f02 0x2d423682870086 0x1a3c6be83e8816f 0x36b431f8ba10c32)))))) (q (q (q (q (q (w 0x1e220cec4ab075e 0x6741b683e5015a 0x171c1bc84bf07a2 0x1e043bc876d0f06) (w 0x64448340ad88da 0x114c00c80db09d2 0x19f40f3841706e6 0x7442c7861915d6)) (q (w 0x254c46785d30ba2 0xbbc05686ab0d5a 0xb5422680550096 0x1dcc17485c70206) (w 0x11b400d87810eda 0xc9c19581ff0cb2 0x7543bb80b70cd2 0x10c05480b500ae))) (q (q (w 0x1dfa00cc03d050e 0x4dc3a6801903fa 0xba402b87830ef6 0x6608180430036) (w 0x6e02582870b5a 0xf645c83f50795 0xff421f89eb1509 0x10e26289491582)) (q (w 0x1561178a210665 0x15e17e89751c2d 0x1e3a054c22f039d 0x389439e40ad9db6) (w 0x2b4403e40b59c22 0x1ccc1588816816f 0x40e0f68c0c81b7 0x23a0c8c3ed1039)))) (q (q (q (w 0x20ba0cec0070016 0x7543c641cb9e36 0x79e14b87e483a3 0x1fe441582a7114d) (w 0x7f615888dc83db 0x1e2438382ab1821 0x1e143b9878d0e56 0x23340e741ff8efe)) (q (w 0x1e2411687068453 0x9be1558c8a84af 0x206214bc23b039d 0xaa64cb875505ea) (w 0xc52157c59f18ad 0xd4c22842e98472 0x88620e8220860f 0xc5667e8b431c0d))) (q (q (w 0x29d41cf8a2d1271 0x14c404985368683 0x4fc09d879e8127 0xd5e2f48830868f) (w 0x4fc015802d084d 0x2340b18141068e 0xdd6709885286e7 0xdde3fa80e10f09)) (q (w 0x2bc422a80d51ca1 0xb2418b438388ca 0x1f92164c27d1c5e 0x22d472e438787b6) (w 0x125434f8c8f124a 0x272c702838313d6 0x2a741a98391070e 0x16d4013804b073e))))) (q (q (q (q (w 0xe5e2d98db30b6e 0x6bc0d481ad1c5d 0x15747a08e90873b 0xf7406a89ab151e) (w 0xe0c6478e510d3e 0x1194409849515e2 0x14fc29c83871396 0x26841ce83970a62)) (q (w 0x9c1a9804b1c0a 0x16cc6d985b70b6a 0x254c35585268753 0x7c24a8383191e) (w 0xea41c1c5ed114a 0x36cc4e5846506a6 0x16d401383870b66 0xe5c298853f0b6e))) (q (q (w 0x12c70289a1073a 0x12c5c688f88753 0xebe1ce83970b6a 0xf745318d011001) (w 0x12545788c8f1ca2 0xe1c4e585db1026 0xd4c70285310a7e 0x36cc2db85b5004e)) (q (w 0x2a741d480930b66 0xe5c02589a1075e 0x2a741a98383073a 0x9c298853f075e) (w 0xe5c4e58db3070e 0x16cc2db89a10b6a 0x11941ce8e050096 0x381409a80228707)))) (q (q (q (w 0x12c04a8e04872f 0x39446fe8800812b 0x17b43aa817d0306 0xea61cb8e05003e) (w 0xebe70285a50c11 0x2a740fc839f15c5 0x69c1c18e050096 0x145c33841f98b66)) (q (w 0x1bec1d687a08777 0x1af43408ac31742 0x22ec27581b10d76 0xeb61ee83531302) (w 0x197c3558e990651 0x20b43b383ad0793 0x149442087bb110e 0x15dc27543ad8096))) (q (q (w 0xf244a988bb08ae 0x298c7288121019e 0x200c40587551002 0xe341d685ed0f32) (w 0x397428f83dd06da 0x14140fc83530776 0xc2c141827d0bc6 0x12c1d483af05c6)) (q (w 0x9ac0d38397073a 0x38142db83870b4a 0x16cc6d989a10706 0x33220fcc5b51a2e) (w 0x7e46478d5d1df6 0x38140d385a50b66 0x78419a41f98706 0x151c1648e2f062e)))))))) (q (q (q (q (q (q (q (w 0x12c1a68b2b149a 0xe5c04a839d1c0a 0x301c0e741e183f2 0x14744f78e2f06db) (w 0x381402581e10a2a 0x17dc71741e183f2 0x323a1c6c04b03f2 0xe4456183bf1a96)) (q (w 0x12c1cf8a9d06a6 0x151c1c68a608753 0x7e4702804b1c5e 0xb242ec8608871b) (w 0xe347028397034a 0xe5c01f80b28593 0xe341ce8095069a 0xb242f185a303f2))) (q (q (w 0xfe702838303c2 0x110a059c1bb039d 0x253401f8e510faa 0xea454e868706a6) (w 0x345c1a688f9073e 0x16cc2da85a31b66 0x16dc1c382c90bc6 0x38140258e5d03c2)) (q (w 0xfe04a8383073a 0x375410282391939 0x2cac5a489a114c2 0x2540fc803f0a7e) (w 0xfe0258e05073a 0x1d020ddc98f0ffd 0xc1c22987f501aa 0x20840bf871883c3)))) (q (q (q (w 0x1cca0fccebd0eba 0x202a102c74b0bd2 0x2072164c88f0bd2 0x204a1c1c82b07ba) (w 0x3a04481438787ba 0x1c3c2f48726871b 0xeac19c8ae8873b 0x16c401f43a9877e)) (q (w 0xdbe1b78326807f 0xf744278c4110ad 0x258c18343ad8aba 0x22c65143af8a4e) (w 0x310435f86a08777 0x11b42dd8d3e8793 0xe361c68cfc87b7 0xfa620284090815))) (q (q (w 0xfae2618a6d14ad 0x321452c83f907d1 0x1ac441743e99506 0x4721f6c82b104e) (w 0xcaa08ec12304fe 0xc4416943f382d2 0x2bd42a443f584ce 0x5cc38643f98a7e)) (q (w 0x31f40e744078fce 0x107611c8d5e8817 0x1e243c68ce11d71 0x109e1f08eb6884b) (w 0x296221dc2df0035 0x230440e40cd819a 0x110e1408a2a887b 0x1d243928d3d10f1))))) (q (q (q (q (w 0x5ec0bf8183089f 0xb0c60f4469911a 0x12c12d801a8587 0x1cf40c1873488e3) (w 0x5ec3ae448b8e52 0x1fbc6c0877e8963 0x1a472a86328993 0x27aa272cf3307be)) (q (w 0xdf41a645138f26 0x134c29b437d971a 0x2f8c07287da8a2b 0x73a28bcca11496) (w 0x21c0e7451d80f6 0x14ee1ab88008a3f 0x29b426189eb1cb1 0x147c1a345479a76))) (q (q (w 0x15362dd881e8a93 0xc0c2b0c5bd0fcd 0x19420b848e8aeb 0x20742dd8bf50eee) (w 0x15d42dc8a5d01ce 0x1ddc03280e717ea 0x16e42dd881f14ba 0x12262448454891f)) (q (w 0x119424480e10ac1 0x20941a08bf50986 0xd062dc881f0eee 0x123c1a080c91205) (w 0x1940148a5d0b76 0x124098879e8053 0xe4456c40c98052 0x1adc69d43418dfa)))) (q (q (q (w 0x2fd41a08dd11dea 0x1ddc4128065103a 0x23c43cf84e7089a 0x324024879f0856) (w 0x153449685490052 0x7e409689028193 0x10ae17b8afa8683 0x20ac39081730f11)) (q (w 0x101e20387728913 0x20943888e6709e5 0x1c0c38d8e66891f 0x123e247816f02e6) (w 0x18421d1c3a31541 0x2b840e744f3805e 0xdce1b981ce8a93 0x153613389f10895))) (q (q (w 0x3a6a2b0c42311e1 0x22c1ff457584ce 0x1e7c2bbc1cf07ff 0x15d614382670aea) (w 0x73c2de83ff0095 0x2de4a480b687ff 0x240a2cccd31039d 0x21c22d1c26713e2)) (q (w 0x16b643088990926 0x172e3a4816f0f19 0x27722e6c3ff007d 0xad46db45d1804a) (w 0xfbc065806e856b 0x2e1c02e820b013a 0x32c1ae849c80bb 0x6fc07e8aaf0062)))))) (q (q (q (q (q (w 0x144415a805d0012 0xcc2e189f11ba2 0x173413385a300f2 0x14696403181e2) (w 0x1be2de8e0480bb 0x2b245e2875b07fe 0x3aac0e74079873e 0x1e603c8286813b)) (q (w 0x6c12f805d039d 0x88c2cc405d8096 0x12fc35789ab0abe 0xc6018854c8197) (w 0x1812078c3bb039d 0xd345bb85450b02 0xe7c07884a90846 0x2e3426140f180ba))) (q (q (w 0x36ca0dfc93901fb 0x334c06585070b82 0x173473d80791cba 0x6fc2e18c8f0062) (w 0x34cc02e83d101e2 0x1ba018c3ff00ba 0xc602e80310aee 0x174018839f1789)) (q (w 0x1762e082608063 0x12c1cf8ad9032d 0x1bb2018c5bd0062 0x66c3cd85ef175a) (w 0x14dc2e089ee80f3 0xc42de804b073e 0x32e4a984508063 0x27bc02780491329)))) (q (q (q (w 0x16f4018804b0f52 0x1e60cb80788063 0x3c600280851dd9 0x7040f582330431) (w 0x1e0c0b4875e832f 0x5a436f41bf904a 0x3e460142b58f3e 0xd7609f86de81f3)) (q (w 0x73a1ddc1a714a5 0x8b430e449d81e2 0x76413081c68a23 0x39ac299454d8042) (w 0x7cc1078ca48aef 0x3bc0c38010841f 0x71a2ccc0f701f6 0x8ec03d821f1dce))) (q (q (w 0x2eea2d1c00704ce 0x88c11e88130a0e 0x175659883328b9b 0x299c59381e517b9) (w 0x107a0f2cc91066a 0x2c42ecc64f0d2e 0x196406a8b070522 0x2c635589530d6a)) (q (w 0x12a2edcc2b0fbd 0x26a44d245e19976 0x17840fb823d066a 0x14fc4ff8531074a) (w 0x38120fbc04b0b56 0x16d444481f70bb6 0x7de02584d30b7e 0x14e42ac82bd0db5))))) (q (q (q (q (w 0x245a15ec3e70a62 0x260423b84750da2 0x21545e88bbf1386 0xf9c15e8391073e) (w 0x12c29288871082 0xa0c5ea42bd803e 0x44c58f811f0662 0x242c0af8747019e)) (q (w 0x11d4100853c823f 0x15642af84bd08ee 0x1aac31989ab0b92 0x284c3d845c9917a) (w 0xf441ee8855175a 0x1d1a2edc4d30096 0x1724485811f0902 0x7c29288891082))) (q (q (w 0x1c8c2ed8b7713b6 0x27642df8ca7057a 0x17cc22689c709a6 0x16d42d581f7114a) (w 0x33043ef411f8096 0x2e8417887a10a72 0x1eec14f82a30c2e 0x20b214fc04b110e)) (q (w 0x7c14e829f1732 0x19bc2db87fb1342 0x14942f982d50be2 0xfc09b87670096) (w 0x4f435c429f9156 0x17260f98cde857b 0xe445cb45db9c0a 0x331c37581050c66)))) (q (q (q (w 0x1d9c23d816710aa 0x50409b80530f16 0x88c11d8bd303e6 0xc746728e631966) (w 0x41610789ef114a 0x1ae22f0c1390d71 0x2f22316c0870102 0xaac4ab463988da)) (q (w 0xaf231ec0d116fe 0x2c215ec139175e 0x254c4338b07086a 0x237c44b86ab0b7e) (w 0x7c1ee826f0a4e 0xee2058c2ab08f2 0x78c0eb850306ce 0x91c19a85c50712))) (q (q (w 0x12a41e98e2f0a56 0x103c52c843f0616 0x130c3048a070c0a 0x27c2628a6d096e) (w 0xfc1cb8095126e 0x27e133804b1c0a 0x39da0ebc7a91bd9 0x21546998a9f073e)) (q (w 0x78e25f852707a2 0x2a44243814900bd 0x11b422a405f8096 0x12ac144436786a6) (w 0x14944438841095e 0xe5c4cd42898096 0x186433782d50713 0x18042ae43b98406))))))) (q (q (q (q (q (q (w 0x170c43345038da2 0xa7c153846d0ff6 0x157436d86690656 0x18ea14fc01f1486) (w 0xcac365827103a6 0x80c1d886691162 0x29c43a8869b0d6a 0x149444387bb053e)) (q (w 0x7c11683e70be6 0x9c40e983b88407 0x26ac195855d0abe 0x12f435a86af0cd2) (w 0x149444387bb0406 0x8b41f3801f0be6 0xcc44ae811083a7 0x131a088c7df1d02))) (q (q (w 0x22240e988770292 0x74e1718111105a 0x52644481490985 0x1cec51e84ff0105) (w 0x52420887dd0d72 0x1f7c39181d317c6 0x4a44cd4083914a 0x20c6508f55057a)) (q (w 0xb8c3ef8111105a 0x8e011899a8107 0x4e43168c270d71 0x99c16841498fbe) (w 0xb8c0a48023105a 0x13f44f740238106 0x1f7c0118a3d13ea 0xfc05888aa8047)))) (q (q (q (w 0x52623686fe8107 0x26cc1e7852f0999 0x30d41b281c508f6 0x7c14741d38116) (w 0x24ca101c78b0ff6 0x7c55342719112 0x348c391429f90ee 0x52414f83d107ce)) (q (w 0x16cc455827110ee 0x2a9a0a4c0e10fbe 0x21da138c46d07ba 0x52442a8271157e) (w 0x22ac00f888901c2 0x17043fd41498b66 0x8c3c588a50292 0x286c52f41498dfe))) (q (q (w 0x271c15582030de6 0x80e17182670ff6 0x233c21c850f0c2d 0x198c36e82ef05e2) (w 0x4dc5f385f10ece 0x20b4158838905aa 0x22ac0a487470406 0x221c3dd84e70b66)) (q (w 0x22942f985250fbe 0x34d20a4c023003e 0x1fec36d81b30546 0x1c8c662855b199e) (w 0x185c0a581c90a12 0xe7c17782f110aa 0x14c3b382510a72 0x330461285f10446))))) (q (q (q (q (w 0x7cc659813705c2 0x221c3dd838905aa 0x17cc17185251112 0x26220e4c7df180e) (w 0x80e13381f3101a 0x1a442a839f1421 0x47c5e9823b00ca 0x2afc0898877065e)) (q (w 0x22ac2e2863d0e8e 0xe5c01f82d70ece 0x99c3fd8203102a 0x22245bb81c9105a) (w 0x8c3c588a505c6 0x5244f78c07112e 0x1402940238fbe 0x726194882c8227))) (q (q (w 0x23da101c23f1149 0x1ae2138c02b004a 0x44c02582710176 0xaac14941138fbe) (w 0xa8e3398644853f 0xaf60898e031029 0x21da168c08310ed 0xc9c41680b1013e)) (q (w 0x24f432f804b0046 0x1554089801f1112 0x6da058c8550556 0x30c0e6841f0546) (w 0x139c085810d08a6 0x3ec43385c508e6 0x1e2c51e86b90026 0x18a431a8abd02b6)))) (q (q (q (w 0x6cc45580cf0fbe 0x30e04f882c8027 0x1d9c0098667064e 0x222402583970046) (w 0x1d1c2aa8113003e 0x2ec14582d1057a 0x2c414882530526 0xaac0678855057a)) (q (w 0x44c40a88ab0e8e 0x88c11e81c88027 0x43623987b48163 0x1f7a05cc3010171) (w 0x30fc5ea40b18162 0x6de3ef8b331bbe 0x6940e4c397062d 0x301c1038c46839b))) (q (q (w 0x6dc0e689a517aa 0x304c4e78f231666 0xfc025853f0fbe 0x8e45998bd4839b) (w 0x1f7c02581cd0466 0x94e2f488ad05aa 0x2872151c07f0d99 0x94c45280231dae)) (q (w 0xaf62f488ad105a 0x215415e83dd0131 0x94c45287df0546 0xf4415e409985aa) (w 0x93c5ea804b0132 0x182a04cc22304a6 0x264106c20b041a 0xca204cc5e9115a)))))) (q (q (q (q (q (w 0x22941f38d630046 0xb461cb8a5a857b 0x20b41118877057a 0x1f7c11b8723034e) (w 0xb4472242bd85aa 0x22b416a803f057a 0x8dc0d382530bd2 0x26602587df0132)) (q (w 0x88c61981110e8d 0xc745e98253114a 0x16944558a1d0a72 0x8bc5ea830b0c12) (w 0x22b43ef8099046a 0x2d82088c8770bd2 0x254304837d0b4e 0x27c18582d51112))) (q (q (w 0x2f5402582d51112 0x4443ef8235045e 0x2662f488ad0132 0xaac6088f4d1945) (w 0xe7c45585c5076a 0x225c3ef804b007e 0xfa088c7fb13de 0x7cc02542bd85aa)) (q (w 0xca428184bc85a3 0x2f521b2c65f0d56 0xee63ef8231046e 0x2052208c23d0669) (w 0x7c3ef8be705d6 0x70c13042eb854e 0xdac2b741c38382 0x1d6c2ed436b94ea)))) (q (q (q (w 0x22240fb8a0306d6 0x7de025839f0fbe 0x1f7c08282fd1965 0x1f7c032803486d7) (w 0x171418f821e806b 0x12fc35a8637006a 0x12cc00f886719a6 0xfc025839f0fbe)) (q (w 0x1ae41bd849e806b 0x4444f983b50e8e 0xf4401a85bf09a6 0xe7c5018e051112) (w 0x44604a87df0096 0x1e2c1f3811f0069 0x1b34528872300ca 0xdac70281110546))) (q (q (w 0x1f7c1cf81f7114a 0x1d1a01ac2670096 0xfc2d5808300b6 0x12c452836b1c0a) (w 0xd442a82670ff6 0x12c0db8e04806b 0xd43ef804b0b92 0x5c0008394806b)) (q (w 0x2ba4335867f06b2 0x11d4256891712e2 0x248425f84bd155a 0x199433389811356) (w 0x276a000c3dd0cbe 0x113400f8709054e 0x29d41ad83b4802f 0xc41cf811109a6))))) (q (q (q (q (w 0x22ac00b800110aa 0x381401f85e90ece 0x221c4208815072e 0x20b40258525003e) (w 0x12c2e4844d006a 0x172402540178fbe 0x734702405b8fbe 0x5e00b88a500b6)) (q (w 0xe441cf8bbf10a9 0x7c51089af00ca 0x225a02dc7df0096 0xc42e08855075e) (w 0x21041b782a70ff6 0x172041c01f110e 0x1d1c3fd81c31ce6 0x1f7c3848b41054e))) (q (q (w 0x149c726405d803e 0x17433389210223 0x9dc13e8083082e 0x229402d831704d6) (w 0x219c025801f039a 0x381401a882d0712 0xe5c3b388150bd2 0x5c01f8cd31156)) (q (w 0x7c088405b8966 0x7a458541118096 0x17412880bf05b2 0x44435a86690c42) (w 0x7344528083082e 0x17a470283890fbe 0x22ac1cb8767102a 0x2484088405d807e)))) (q (q (q (w 0xc9c1b78667082e 0x221c420805d053a 0x20542f48389003e 0x78a02ec03f1156) (w 0xab419386671242 0x16c79188a500ba 0x381401f88ab19a6 0x12c259801f0712)) (q (w 0x5c4338035105a 0x5e3ef804b0b92 0x1f7c71383dd0405 0x17ec30f4035877a) (w 0xca43d088ad0cce 0xee45e988a50602 0x7c3ef8091047e 0x16e17180170446))) (q (q (w 0x82c0d382f7049d 0x2604695897a80bb 0x1943d083650a72 0x2f5411a810f105a) (w 0x7c3ef855500ba 0x82c17182230096 0x16e00b803500b6 0xbfc4568d650979)) (q (w 0x199c5ea80b91242 0x16c45280b10472 0xb8c00f87df006a 0x14a02dc0170416) (w 0xe7c61289ef08f6 0x12c0f9805b10aa 0x34541b2405b8fbe 0x22944168c0910aa))))))))) (q (q (q (q (q (q (q (q (w 0x26245ec872307fe 0x7c44483b905d2 0xb845b980170446 0x16c0a0878b00a6) (w 0x20e3ef804b03e6 0x14641ec83ab0511 0x1c8c42a8e270782 0x23dc667822100ca)) (q (w 0x186c49282950366 0x38456e86310c66 0x7c04182590ff6 0x9440298b7305aa) (w 0x7cc0a0878b05c2 0x12c02d81370ece 0xdc414440838fbe 0x146457386f7095a))) (q (q (w 0x5043c582d5003e 0x5c01a81370ece 0x22ac2468120806b 0x844a180410e8e) (w 0x1c8c5e98ccf0366 0x88c025801f0fbe 0x22c1e740418226 0x1fea058c39f06c6)) (q (w 0x9645fc82790082 0x215401a87230772 0x1e2c04188670162 0xb840a0805304a2) (w 0x12c3ef81f300b6 0x7c04c4035802e 0x5e01a8815002e 0x1aac22a8685097d)))) (q (q (q (w 0xd631888bd129a 0x3812020c1c5199d 0xd0c44485b3096e 0x29b472c405b8692) (w 0x4c65085468107 0x11343ef88891a76 0x30a009c01710ee 0x1e2c55f8747156a)) (q (w 0x5c43b88890026 0x1ae401d87a88027 0x4c0e9839f15b2 0x38142e081490ff6) (w 0x1bfc3ef805b0b66 0x74c0294013914a 0x2cea01dc7df0026 0x1941538327198e))) (q (q (w 0x2dac087882d0772 0x7c05c830105fa 0x17043fd814903e6 0x1f7c2d988ab0026) (w 0x14e452803b10aa 0xb844c4827b0c11 0x7cc1c8805300b7 0x14e00985c10fbe)) (q (w 0x16e3ef81f300b5 0x8dc4168cc70f41 0x88c02d80b905fa 0x25ec27e853912f2) (w 0x170401d8053184a 0x229400f87df0292 0x4e4316403b8026 0x197c03288bd0532))))) (q (q (q (q (w 0x22ac27e82eb11ee 0x83c45686ff0b66 0x1f7c01d8105105a 0x4e2e087fb0026) (w 0x36043c5862d02c5 0x8f4128882d054e 0x7c65982e116e6 0xee3ef81f30226)) (q (w 0x4f40b180870bc1 0x7c3ef8add0f16 0xbac32f88bd0226 0x2e473188ad105a) (w 0x1a2445587fb0076 0x1f7c0f985b30b82 0x130a01dc0130dfe 0x4a029c79313d6))) (q (q (w 0x4e01d881504a6 0x1bba01dc5b300a5 0x4c02540538d32 0x5c53688768027) (w 0x2661078e0480b7 0x2c61a2859118a5 0x4c25b8b630b89 0x5c43b88890b8e)) (q (w 0x4c4f787df0132 0x2645b285c48133 0x5c43b88890b8e 0x16c025828b0026) (w 0x7cc5da8d4680b7 0x4c4f78889007e 0x16c45587df0096 0x2d5a02dc01710ee)))) (q (q (q (w 0x16dc27040998ac6 0x1fea058c53f0162 0x72205cc05b0062 0x12c1658f231666) (w 0x4c4f787df1766 0x16c3fd85b704ce 0x11cc6dd85a88187 0x10bc69e87470562)) (q (w 0x21043dd834d081e 0x4c44b801f1112 0x2e442a8267105a 0x16dc45589db07a2) (w 0x5c43b89cb0186 0x16c3fd85c30096 0x14e41c88afe820b 0x4141a28b3511f2))) (q (q (w 0x276c1a985c307a2 0x329c05c8855112e 0x16dc00980c3114a 0x25ca05cc05b0ff6) (w 0x1d1c45280230a0e 0x2a4405888ab08ca 0x12c5bb85b70982 0x21dc00f88890172)) (q (w 0x4c4f78897002e 0x16c3fd8267105a 0x8e2b284c4803f 0x3814660820f0bb6) (w 0x5c43b87df0096 0x4e00f801313de 0x16ec39f84b70921 0x5e242847d0906)))))) (q (q (q (q (q (w 0x5c00fc5e70e85 0xaec56d86f480b7 0x6c729847104be 0x1d2c39f801714b2) (w 0x5e00b804b00b6 0x1d2a02dc5bb0025 0x16ec248401f803e 0x5e00b84c28163)) (q (w 0x16a05cc61b1b9d 0xc842af40c38bda 0x9c40e741058b9e 0x164453784a28223) (w 0x16e400941138a7e 0x1ec0778162823f 0x4a0a4c72f0252 0x4b424541a78b62))) (q (q (w 0x6de39e831d1c1a 0x182414082471bcd 0x2c41888ab10666 0x1cd439e81490e56) (w 0x4b467e40b1836e 0x4ec39640b18162 0x384467a813f162a 0x2f92058c73d0162)) (q (w 0x52617e8cb30876 0x72638680690fd5 0x736392806910ad 0x8d4117869d00ad) (w 0x6a0a4c2fd0292 0x24040f1c27b18fe 0x2fca02bc23500ae 0x15c197826705a2)))) (q (q (q (w 0x175a02bc2fd0292 0x99c0a4805703d6 0x2a3a0a4c1cf00af 0x20320f4c35307be) (w 0x2e520fbcab90a5a 0x98a101c0bf0afe 0x6c5688247817e 0x217402184c2849f)) (q (w 0x94e06880168087 0x96613380bf0e01 0x4a129c25313cd 0x2b4c302425f8af6) (w 0x9ee0348e6884d7 0x79619981e51b99 0xd8c04589f90bfd 0x5ac0b3844e8503))) (q (q (w 0xa263b4888d02ca 0x228214ac47b1d49 0x4c4f785eb184a 0x14602880f10b7a) (w 0x2b7431880b90035 0x4dc3c6828901c2 0xffc3fe89f90282 0x22c14088690366)) (q (w 0x1443738d91005e 0x50c3734051852a 0x1460a180508173 0xa0653d85290295) (w 0x35b2144c3e10c39 0x5246b6429598aa 0x262465982950776 0x17045ca81f30b72))))) (q (q (q (q (w 0x96c14a42998b72 0x32cc44682e918fe 0x7dc1dd429585b6 0x27bc4c48c25041e) (w 0x52a0fbc2db03e6 0x20bc0b98a7b162e 0x229c0fb825b17b6 0x2fc42b888d052a)) (q (w 0x1c943c682db1966 0x30920fbc1f300a2 0x27bc45381731bfe 0x99c6688449105e) (w 0x1e34392829903ee 0x1b9c10a808700ee 0x223416d80bf1966 0x7cc02888570092))) (q (q (w 0x20bc0b985a083ef 0x88c02e8bd7042b 0x1e34047819d1616 0x124028888d00ca) (w 0x7cc0fb82e105c6 0x21c749405d8e4a 0x17403b80b8852b 0x337a02ec2950092)) (q (w 0x2e602e81f3047e 0x2c2c111823d0429 0x17405c8725033a 0xb84171805100ca) (w 0xa543c681f303ee 0x1760a48d4880a3 0x1c00d89050095 0x67602880b98016)))) (q (q (q (w 0x1c603b80710dcd 0x1e340b381370ed1 0x14402e41f78e4a 0xba416f8cde80bb) (w 0xa04453801b08e2 0x20bc42b88a1111a 0x1c439281f700ba 0xa543c68051033a)) (q (w 0x22c05c86e680bb 0x176028805d010a 0x3bd410881bf1a79 0x232c27840719ba2) (w 0x21642f38850833b 0x324c2f38892837f 0x1cd20fbc1bf06a6 0x7140e74215836e))) (q (q (w 0x1c1c0b787028503 0x6140b9872a852b 0x32a444e4185852a 0xa661198cb4852b) (w 0x4a151c4cf0025 0x96c00942b18b7a 0xaee2cf801284b7 0x4a168c58d0025)) (q (w 0x162c00942d9920a 0xbfe2c2801285d7 0x4a18fc5870025 0x15c413243218b02) (w 0xcbe2ce801284cb 0x10b21a1c4230025 0x162400943498ae2 0xd6e2c1801286b3))))))) (q (q (q (q (q (q (w 0x4a1b1c5710b89 0x15c451a43658afa 0xdbe2b889ee86d7 0x4a1b8c5711219) (w 0x15c459a437b95ea 0xed62b889ca8713 0x4a1dcc571167d 0x15c465f43c197ee)) (q (w 0x108e681801287ff 0x2622216c571171d 0x15c472244398ae2 0x113e2b885aa8877) (w 0x90a241c5711c09 0x15c464742438ae2 0x12362b88d7a8917 0x3142248c5711d9d))) (q (q (w 0x15c4669449f8ae2 0x12f67308012896f 0x175a025c5710095 0x15c404a44c78ae2) (w 0x13362b88abe812b 0x4a1fcc3f90025 0xabc00940e381c6 0x133e47d8012855f)) (q (w 0x4a1cbc571072d 0x12d400943db87b6 0x10ae2158012896b 0x17a064c0c90025) (w 0x38e4009405f8ae2 0x27e2b8809e89fb 0x144a27fc5610025 0xa400945038ae2)))) (q (q (q (w 0xee2b8803a8053 0x1c42009c26b0025 0x49c0fc426b9b46 0x79611e81e48a13) (w 0x143e0028081158d 0x29ca289c3e512b1 0x5ac3c3452d87ba 0x2ebc3e4452f8ec6)) (q (w 0x156e2f287fe8a8f 0x156c48081e306e1 0x12044fb804a83c7 0xdc62f287ff0fe6) (w 0x1fbc1be80010fd5 0x155c4fb8be70ff2 0x1fc402585eb0a06 0x1ff422687f30fd2))) (q (q (w 0x1dcc0b485e50ffe 0xdc43ec87530282 0x1ffa0f1c1e30fce 0x10642f2804b13ee) (w 0x146c0e787f303c6 0xdc60a4851a83c7 0x12cc0f18b930095 0x12c2ee89ea8833)) (q (w 0xf443f987f90832 0x12a20cc465097e 0x149c3f5842d06fa 0x78c23287f30832) (w 0xbc4286853c8833 0x1136194855f0aba 0x186407a83511b59 0x7cc10e82ad00ca))))) (q (q (q (q (w 0x8ac11381cf17ce 0x1fac1ee844d0446 0x2cdc5c9837d0ff2 0x1fa43ca87f10ffa) (w 0x17cc01384650fe6 0x5243f384ab0966 0x19468787f481eb 0x73c0f9821d16d6)) (q (w 0x290c2ae42278446 0xab61ee82270652 0x26121a8c42d06f9 0xab43fc89eb0a82) (w 0x2de425283510fd6 0x5243f380f516f6 0x17ac4d587e50096 0x1abc33489810bda))) (q (q (w 0x1fcc20c86b50d56 0x3d63a981e3004e 0x1c345d7813b09ed 0x5f40c087730e62) (w 0x3d63a980f502d6 0x27dc1be85190fd5 0xab63f9870d039e 0x1fd40a280410331)) (q (w 0xb8c28382e116e6 0x1abc4d5896b0abe 0xd460f984650976 0x89c65983010949) (w 0x7cc26383510446 0x1fe43fe83dd039e 0x26043f989eb15e2 0x146c15684bb0d56)))) (q (q (q (w 0x78c01381830096 0x3d41b887e708ca 0x16cc60e42278ea6 0x89c5ac84a108aa) (w 0x1aac4a984b302b2 0xed41be87eb0976 0xdc43f381830096 0x78c01380f50ea6)) (q (w 0x1dca07ac7f308ca 0x3d628d80f50282 0x2d62113cd3d0e19 0x1fcc28d805f0282) (w 0x17e0f180f50fde 0x111c0a0815b0ee5 0x146c0a487e702f6 0x2a4439887fd004e))) (q (q (w 0x1d4c3f983b90922 0x17c0f180f50fde 0x12541da804a80bf 0x1fcc07a87ef00be) (w 0x3d62ad805f83c6 0x3d40f1c137072d 0xc4468487c681eb 0xcc41858c82855b)) (q (w 0xae668682b9066a 0x5fc113c2270fdd 0x1f9a1a8c7f30306 0x1fcc69e8f1d055a) (w 0xae43f342ad8a8e 0xab6156875306a2 0x242412c84cb05a1 0x320c1a98507066a)))))) (q (q (q (q (q (w 0x14e408f80e30fea 0x10fc1bd80270292 0xf4402f8a59088a 0x33c43f587f90ffa) (w 0x125c26284c31506 0x1f9c3f789ad1612 0x1fcc3a9817b02fa 0x4b402fc2ad0e62)) (q (w 0xc441f5860884b3 0x5bc3f787e71506 0x17c12c877302e2 0x17e3f982ad0e62) (w 0xcc45488119182d 0xc4439887ef0986 0x1dcc203816d02ea 0x4b402f870d0fe6))) (q (q (w 0x129474087c68233 0x1cc43f38dfd126e 0x4643a9817902fe 0x6ea02fc05f0e1a) (w 0x1c3208cc05f0282 0x4643b981671506 0x15458641198ea6 0x2c7c11d807b14ce)) (q (w 0x1c343b98055839e 0x5f40c0816b0e62 0x1d4c3f981190fde 0x1563f980548233) (w 0x125c02f81411381 0x1cc40be87ef0fe6 0x1565a2875300aa 0x6043988d3b0fdd)))) (q (q (q (w 0x1fcc02a870d02f2 0x1cc202ac1190ea6 0x5940b58167044e 0x1d4c3f980550ee6) (w 0x5ec69e873080ab 0x60c3f7817f0e1a 0x1fcc3a980550fce 0x466096877280ab)) (q (w 0x15402f81370375 0xc9c46881da80ab 0xc4408f87e711da 0x4dc0dd84b505c6) (w 0x15420484050ff2 0xfa424b8d3d1996 0x13143f984c301ea 0x130c5368d0a80bf))) (q (q (w 0x1dca0b2c3110c12 0x23c4096841703f6 0x1ff40b287e7049e 0x4dc0dd80270e62) (w 0x4dc28d805a82cb 0x26343b9416582ca 0x9c2a1802700aa 0x12f20c0c0f508ca)) (q (w 0x1fcc0c08a590736 0x4dc6fb40f581ea 0x4b43f5873101ea 0x1a408c40f582ca) (w 0x1fac02f870d01ea 0x13443e340f582ca 0x1fcc49981648233 0x15145484165807e))))) (q (q (q (q (w 0x130c72182d30c16 0x2ddc6fb41818622 0xedc3028ec10642 0x131407a8a9107a2) (w 0x1fac02a87f30986 0x1ffc02f81c903c6 0x4b43b98165131e 0x73a02fc137007e)) (q (w 0x6e43c840f59766 0x7e425e8de918d6 0x10042018b9f0a0a 0x2dd42b583d1118e) (w 0x163c07a82a31692 0x2c94187820b040e 0x6b4305847f197a 0x5960d3854b06f6))) (q (q (w 0x3d40dcccbd007d 0x76e025816481eb 0x76c07a854b179d 0x5940dc83ff0416) (w 0x11a43b440f5839e 0x60c40441b9905e 0x30320edc8010eaa 0x239a0f1c1a503d6)) (q (w 0xc5448141eb854e 0xb04163800c83f3 0x24c40ba801083f7 0x96678581ce844f) (w 0x23d2151ce8117d1 0x3dc5d242ad83a6 0xae60c484b081ef 0x85415c8c951041)))) (q (q (q (w 0xae6708877e842b 0x1c6439e81790eb9 0xc2c51842c199ea 0xb4e684895d1d02) (w 0x34244ae8e811935 0x10d41834315839e 0xd464a983dd1b76 0x1fcc02a8d3d1e3d)) (q (w 0xfae01f896086e3 0x69c35589610195 0xcfc1d5841f0826 0x1143418699072a) (w 0x1e5445a83c3002a 0x16c01380550fd2 0x561ee84b30a4a 0x260435583eb0a4d))) (q (q (w 0x12cc02d8055002a 0x1162198306802b 0x273c386823f0f8d 0x258420d83d107be) (w 0x47c3fa81bb034e 0x1e5425980150ff2 0x3643f280550fd2 0x399a00ac05b004e)) (q (w 0x16c0ac8b590fe6 0x32c1b887f88197 0x5645ac80150fde 0x16c013854300b6) (w 0x32e63e8b0c802b 0x2040438bed1261 0xc1e65681ce8103 0x46a19fcebb0f3d)))))))) (q (q (q (q (q (q (w 0x17944184037806e 0x4ec09f879a86e3 0xaa41768830872b 0x179c76c888285db) (w 0x1f1427184df1c02 0x25240d781ad0352 0x17e41828d548353 0x6be0d48d3c835b)) (q (w 0x174a182ce9f1261 0xd8c1a143ab92aa 0x2f408385d11272 0x157a1e1c1a90062) (w 0x102c29143eb8da2 0x26cc61483f107ee 0xb44fc802b0786 0xc405e8107004a))) (q (q (w 0x35e018810101ae 0x178c1628e8513c1 0x159c6b842c58352 0x1408081cf058a) (w 0x2bc408380250056 0x10544fc836b0202 0x35c2e88349068a 0x41c016802513d2)) (q (w 0xf0e0d48031017a 0x73c00287d70589 0xdac1a283c307f6 0x17444fc802b0692) (w 0x944f4810115e2 0xc405e8107005a 0x22ba080c1a70352 0xd6400d42b38566)))) (q (q (q (w 0x41c012802d13f2 0x2002162c031017a 0xb12176c2ed0552 0x406080803106c6) (w 0xb161fd840b18c5 0xb1420a84f9039d 0x40461483850b66 0x27e401585d113d2)) (q (w 0x2f40838025005a 0x35e22f80d70062 0x1cca080c2270d51 0x73a083c77502e2) (w 0x89e06b84a71362 0x4fc113802d00f1 0x1e606b80bd0282 0x12419a8b43060d))) (q (q (w 0x1407f81150352 0x6a435340bd84ce 0x7640ef821a81af 0x35c0a981fb024a) (w 0x6a40278049061a 0x8bc0fd833081af 0x35c0e781a9043a 0x3fc05e8049009e)) (q (w 0xfa2024c267000a 0x249c5ee40bd8352 0x6a41a640d78352 0x4560d488b681ff) (w 0x24e2092c1a90901 0x6a452c41538352 0x77e0d489ba83b3 0x12520fdc1a90805))))) (q (q (q (q (w 0x6a4548421b8352 0x3e0d4800e844f 0x22006c1a90019 0x6a44f540098352) (w 0xc1e0d48b64858b 0x2bc21a4c1a91605 0x6a403e434d8352 0xd660d48bda80fb)) (q (w 0x314a1b5c1a917ad 0x6a446343858352 0xfa60d48bdc8787 0x33121f8c1a91959) (w 0x6a467643ff8352 0x10060d484008807 0x33c2202c1a91619 0x6a473344078352))) (q (q (w 0x10660d489328817 0xfba20fc1a91855 0x6a43ad43ef8352 0x11360d4854e888b) (w 0xf2224c1a90891 0x6a4313403d8352 0x11a60d48d3a88bf 0x332240c1a90999)) (q (w 0x6a424b40cd8352 0xba60d482e88923 0x13f224ac1a90ba9 0x6a404f44978352) (w 0xdf60d4837c813f 0xea250c1a90a05 0x6a40c0403b8352 0x32e0d480ca8303)))) (q (q (q (w 0x7920d4c0d5053d 0x79611e833305fa 0xa7e63580570c05 0x273a17ec96515dd) (w 0xf444758b33187a 0x11b431c84bf0f1e 0x2a4c5fc85e28957 0x20d40708d728963)) (q (w 0x131e29285ae896b 0x3c8a266c5e91005 0x7aa26fcd5505c6 0x3c8c28282e31ab6) (w 0x47a0f5c53f0ad6 0xec41b44e38bda 0x1ba4523403b88da 0xec2288953140e))) (q (q (w 0xcdc0a4881b054e 0x20d42d988430676 0x138c401811f0b7e 0x211201dc4c7107a) (w 0x47c01d84c78bca 0xfdc11e8e8c8077 0x2242e88c3b07f6 0x2343ee81630cba)) (q (w 0x11cc547883687f7 0x174439b83d107ee 0x58c32e80cf0112 0xfec04683370fba) (w 0xa2c28781a71086 0x13fc1e140898076 0x217441b43c38f62 0xf0c03f871302ea)))))) (q (q (q (w 0x35cc351863715ba 0x20d4044877901c2 0x141431787128113 0xefc275806907a2) (w 0x1a7c49286c3078a 0xce419b80e11ae6 0xec41d8835067a 0x200c2f488448787)) (q (w 0xf4428288f7121e 0xfee27581b300ca 0x1b0c14983c5077e 0x1a8c34f8659124a) (w 0xcf419c83371ae6 0x13c2149c03b1076 0x1b0c1e283bf07f6 0xce419b869f124a))) (q (w 0x50c40143fb867a 0x141448788450bd2 0x197434386c109d6 0x58c0328087078a) (w 0x138e19b833d0672 0x304c4228c2f0999 0x99b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3579438404525023410699940886040023315605880861),(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1139540463868788850),(10,581888040229869106081342677015),(11,123709487775768),(12,15704932439),(13,1917106),(15,138554169819160),(17,132507057791153),(19,14362787926),(20,8670834484396086411328),(24,1695927),(26,710640149700285549333606301718),(27,6789163011584847675527),(29,132506653843511),(30,1067469673812541582),(31,2039994),(32,8671010148973494280327),(33,16980517089),(34,103366958025213128301256783),(36,7121154867514808877195),(37,1917043),(38,1062978716488294539),(40,9150643509288452087928),(41,123323051687096784127180818),(42,12214255649),(43,139101174456495),(44,702645114417717281),(45,1761394),(46,1116995523670302840),(47,123707273224246),(48,7527118353371980005520),(55,16912957623),(56,105563720744993),(57,932325396946477086),(58,14362001441),(60,14161666199),(62,98968060395688),(64,67706930236360894014677025),(65,74962256266689967144763536),(68,596758131223594456850864037943),(73,1058470170803470504),(74,13758840947),(75,1040445326933483655),(76,72846525437937515333279914),(77,554655172533157426116802183201),(78,1117025214511497389),(79,1013423178809557107),(82,1135035758756839558),(84,12953460909),(86,9297870661063897899023),(87,465561775529117575319551556915063255744546),(88,1008924524231794712),(89,11342766215),(90,8264852999535111446559),(91,139100234809512),(92,15705006227),(94,15101255825),(97,1761339),(98,31133049944360135990435854),(100,1058451475145834560),(101,1049437680969285774),(102,8892389116998886039767),(107,7121253957153582284957),(109,9150422813657874776121),(110,227051298873358),(113,139101174407282),(115,13892706439),(118,9150666050926625734753),(119,968361341193633816),(120,8486434621845811880075),(122,16980517037),(123,8265109706363072757856),(124,837770146475073671),(126,129207717503183),(127,14228750536),(128,67705675727151245697269793),(129,71032878224385271357874344),(130,7627097171416228316218063256559649),(131,6862900447730471485473),(134,12618117929805699014681),(135,1058448728514699406),(136,129205166858375),(137,76473708761182572614697112),(138,119311240405195),(139,76170960581241830085353644),(140,12215115830),(142,972877035583225992),(143,1892466),(146,119311441690777),(164,16980123835),(165,4169450592853186306065),(166,128655746875456),(167,6862891440529069260833),(168,65289668897444494956437639),(169,123709286916303),(178,139104395567218),(192,76473708689101886483497117),(194,711652313672458273),(198,80273610948643),(200,4178651781483321457139046485983264),(202,91819019944070),(203,8892172917275381571719),(204,98416089710726),(205,124804368777350),(206,1292589724481404966),(207,92918531571846),(208,95117554827398),(209,99515601338502),(211,2039922),(212,11437526309087280939033),(214,2535600817310625171477133848404000),(215,15100747921),(216,194621209395299),(219,1008889883777048600),(220,1116998271174115361),(221,138550948839478),(222,1139540460647653546),(223,138554170261582),(225,824254950284402785),(227,1035927981128999046),(228,7600878292668978028559),(229,9150593972440189042721),(230,9150512881256066441231),(231,174),(232,9150449851754554531870),(233,1058472919918043271),(234,7084369466306188484638),(235,1058470171139063982),(236,123709622509772),(237,8265006138415385100321),(239,118211661627592),(240,846820506821127387566534443087),(241,8486344547104082747565),(242,1085496166010282159),(243,9150449853955188408377),(244,255044967790932804960025493521),(245,626470506329796615209455378464),(246,9150666030035837517881),(247,1139539913509134509),(248,1080966727188471920),(251,9298212981920081043527),(252,1008905832937685025),(253,132506252378321),(254,299615645461932312132623532057),(255,5030631862445970836599073125040158),(257,16443162803),(258,138550948593688),(260,1139535512979595432),(262,16979992749),(263,9298240006267967332527),(264,864778000343892001),(266,1008911880117485601),(267,7627097208897392872371151748735037),(269,136904298930380),(272,7637758287067730985106),(274,7870367244415686452791706793541649),(275,123709622419609),(276,12953542829),(288,10671562887),(289,80273342439539),(290,8892168412026620747834),(291,102266796671155),(293,76469022594540036868530201),(294,62476231120297846563851675032787419202),(295,139103925911734),(297,1013393482733314071),(298,117570471175457090184601610),(299,8855148803290908991518),(300,8265010643114659086369),(301,102816485367922),(302,128655343878160),(303,16443531378),(304,1035928528602734689),(305,837769598330101906),(306,819754100241612915),(307,1581239),(308,129205167005838),(309,9150449851753615007760),(311,299615645461932311582196629529),(312,1058448728514551943),(313,3579082725447983947798),(314,1085473625216540847),(317,100949475365900790123454481),(320,15503515783),(322,7969952810479152873606),(323,1917111),(324,279805883864684250897179738129),(327,1950106471098482719),(329,4888642610982504766530157298507798),(330,9150666053128802877545),(331,12953460881),(332,1085496714558021798),(335,1053965471060451424),(336,123617129618052973334986786),(337,58337312412496896512434206),(340,1135009371148263485),(342,71032915230462858631463050),(343,139100368904306),(344,1499250),(345,9298276029016866521177),(346,58034195383254618657267743),(347,2398328957551801262094),(348,8264852999535111446558),(349,139104664068210),(350,2039867),(351,139104932995265),(352,1008892088639684641),(353,136902151200949),(354,1139543212648243404),(356,16912957541),(357,9335137998015013806255),(358,4464630027627306311705),(360,1099002567986659442),(361,76472823101261262798069856),(364,842271545871089778),(370,12953395353),(372,1085466478256726191),(373,124808731189362),(374,1135012671697158205),(380,12323339334091253866566),(382,51512615428902368443526764086327394335),(383,15235440754),(385,26297162157928485549760526),(386,67706930159792552986853409),(387,16175079639),(394,9334921782896803061790),(399,15235178610),(400,134705409843314),(401,279803768244540444497489870862),(402,888878731603387024313852297264),(407,139104664330354),(415,58034195383254618657792033),(416,123158188392481),(417,14295916658),(419,105563787673664),(420,9335137998015416770772),(421,76473708761182573151494313),(422,136903761952921),(424,562165912425303196434723913719253702295586),(426,3813882065300745560857892824355396323750723615),(427,138551350526011),(428,7121253958802984001682),(429,134704335839346),(430,716158112457867292),(432,1040449725315760270),(433,1117019165787865203),(434,16443400306),(435,103367622153040725921095702),(437,869293696008708231),(438,139103993348269),(439,15436898419),(440,138551350943808),(441,113812339679296),(442,8855473096552094556231),(443,8486322015906839584791),(444,12987052816778924843040),(445,139104060350578),(446,129207180583116),(448,34156139369260888915304480),(449,8855365002463449587776),(450,132506252411092),(451,8855274878243026100282),(452,1139547061006008435),(453,55616786497414924738887814),(454,8264929567876005888033),(455,63173790476715710720688274),(458,102265252790330),(459,12483534963),(460,1085496716705767594),(462,138550948528144),(465,1058459725174530187),(467,130305953980587),(468,6774587281134563385326454354542662),(469,1544801199621603384),(470,911198830801286066893874798640),(471,279805582297415733729571758112),(473,26297162157928485549760534),(474,129206979240051),(476,1139547061006049395),(477,1080969475833340048),(480,864753805920100416),(481,72845676626418325460017183),(484,36574175493948582075613232),(489,14094532747),(490,13245271208861257801798),(492,3579060206902842753046),(493,837736058795597913),(500,810744701695393960),(501,1855545175863590960),(502,911198831170329078187952701488),(503,116562259992721),(504,869293696008708238),(505,11806208971939439173661),(506,9335169500119573962904),(508,76473450479738444485828722),(509,103674281421040106347290691),(511,842273747646120104),(512,132505379938449),(513,98967590625448),(514,810744151738220686),(515,15101231249),(517,16175079577),(518,1139543212648169641),(520,132504104665263),(521,12987016787981905813536),(524,15101190297),(525,1271282688770091462077457424766480533688680471),(526,9335137998015349252265),(527,1085496715766096047),(529,837732206746263575),(530,7261716728910819167369514036420638),(531,13577312604387052888081),(533,869297544567799922),(534,117661637386355),(540,6936818044912748806259),(541,5132063720527578325880680844755059),(542,7600923336368410181665),(544,103916399624367),(545,16980058293),(546,1139543212648177871),(547,86749762154834328348262425),(548,72844680538322124993282214),(549,1008911880251703329),(550,9335174030111171772494),(551,9335169523210190692467),(559,869296444452053127),(560,896316391606640786),(564,15101165721),(568,15705006261),(573,1040445325121503367),(575,139104395567261),(576,1139547060267327603),(577,16912957555),(580,8855301933380123099169),(581,123157785501792),(582,626472622171607639805522198643),(583,8892344059006942453791),(584,16711950481),(585,12987052816778589241376),(586,869297544232296601),(587,9335106467318923386994),(588,34155069282441684479819793),(589,8670879544034477555811),(590,1035941726299537547),(591,102265185525790),(592,9335169526511544508531),(594,819754099772031030),(597,479156622246870451677448556043445234548765),(600,9187523502580713300138),(602,1540348724801626143),(603,9150593984536695955545),(606,14430060658),(611,16912375875),(612,554652149554246349471216975904),(614,596758131887537631919852535875),(615,1103511666850087026),(616,100067303481398),(617,1859799),(618,2040042),(619,1139516820342153361),(622,15704997955),(623,792358098593123057195991621664),(624,9150670557827942711496),(625,40047760254313401527843380936384831555),(626,255044967754003262176997064721),(633,69521130766660912129826958),(634,62569253788949747051257990),(637,131953946189936),(639,129206912147570),(644,8265006123571374850081),(645,122114716163302961300955206),(647,8671005642625087955083),(648,34155991687204313848086545),(649,18777373921608059924054163248659177506),(650,129207046324394),(651,1085463728135282833),(653,102266796138550),(654,10671497359),(655,10671480967),(656,1117020816129196200),(659,12987016787981637378080),(662,34155733468823776722993184),(663,8633787881006215995425),(669,138551351525440),(676,132502292406414),(678,1035919732711039073),(680,1080987069696835665),(681,1135039063399170220),(683,1139539913442271447),(698,932345737978658880),(699,9298240006267967348906),(700,138553901662310),(715,945858186933665938),(716,64985629549024475609833505),(717,118209245339783),(721,8486371564852415193233),(724,124528694017792039813840928),(726,871584749544235018415329902624),(741,9150296712871999447073),(742,262728895404286308521672223064673633837070),(748,4317051569790614134802),(751,15704998003),(763,15772000427),(766,37783396393906147640672288),(767,1917143),(769,138554170409056),(771,96217938927639),(775,14351864145614343323654),(776,8486466158039661658246),(777,9335169526511208628397),(778,14942159955973048975366),(779,14315123789751604543522),(781,3449143),(785,1860017436120989718),(786,511841506800300719987525046715560516452374),(789,3547417),(795,3547423),(798,4464359791307088175129),(800,1783493629810917434),(801,8265010638717283434592),(808,71032878246906568029356166),(809,1085495067505336495),(812,3547447),(813,13872496542762075086873),(814,80273610948675),(820,3547457),(823,1837536825339363386),(827,15052993570294320398402),(836,1085494515534741673),(837,3514703),(841,3252579),(845,34155991763778151360233489),(848,13208413754460270772294),(850,129206173704365),(852,711649014735487006),(857,1035908187906162790),(859,15772303565),(864,3449191),(865,3481959),(871,1080944184179867760),(875,134703127953589),(879,702641815480746012),(883,1116972981198831736),(892,122408203798455938494070850),(893,100957481266335730660638790),(894,2914918868503589281806),(900,11806208973589243494429),(901,1139540461050364085),(907,1000285777286429109445917474850),(925,1058470171138973835),(936,34156139337730741036646417),(940,8265069192108703334433),(952,1085466478122352670),(968,36574286156395326617550880),(971,819735405792378934),(973,837749804301860922),(975,864771402066083904),(978,113262248116302),(979,106115221545105),(982,2941271),(984,129206576603278),(988,34156139261164601313984526),(992,106114483200145),(997,1085473075191349264),(1004,1116992773347090489),(1005,11476811910),(1006,113811198828691),(1008,869290946491195534),(1027,8265105217604838694970),(1062,927840490828922958),(1079,138552291049550),(1087,1035926881885814886),(1090,12282290311),(1096,7784922363703542931478),(1113,11806461178465904492561),(1114,12322934001327489499206),(1117,3383655),(1118,3383583),(1119,2629919),(1121,9150621011627119288416),(1126,106115422871725),(1127,3449209),(1130,29319845722928921377816598),(1132,111230510470421426278826073),(1133,36574286124867380446691360),(1136,12986944725439260139551),(1138,2892063),(1142,1116998272919207993),(1143,4464580488031405129753),(1144,15772303567),(1146,7637740263871517638790),(1147,1058448728514674830),(1151,10671513742),(1153,1008911880251637793),(1155,11437526296992653131814),(1159,1139543212648366288),(1160,1139543212648317130),(1167,113643491678320666228826199),(1168,3514721),(1170,3481935),(1171,106114617548957),(1172,1139543212648308937),(1173,10537189434),(1175,1134987379708313724),(1176,1008886590141939808),(1178,1135039063399211201),(1179,16980123821),(1181,8301989711202151415872),(1182,3383607),(1186,1292563332980850710),(1187,2066283055127843823638),(1189,1139534415347220690),(1190,3449175),(1191,2810143),(1192,3247018808625517027350),(1193,3383639),(1197,8855148809893817745441),(1198,139101174358189),(1200,9150593984536427307062),(1202,9150593972441799458873),(1207,932341891634380959),(1211,3210102802479893889038),(1215,1116980128024412280),(1216,3383631),(1217,29319698112943136232964110),(1219,2744607),(1221,139104395731117),(1228,8486340029205837258813),(1232,2040035),(1234,9150670557827942449320),(1236,9335137971074227364009),(1237,3481969),(1238,15101190289),(1240,932356186829086879),(1244,10671538254),(1247,968387732895285383),(1248,623996740321928747607938793624),(1250,109413622153383),(1254,139103992914077),(1255,1139543212648169648),(1257,13872496542762679066649),(1263,123155973718112),(1265,1035927981263085710),(1266,1116976274834137143),(1268,113813212414094),(1270,1139543212648317135),(1273,129207784300683),(1274,15772434571),(1275,1139539912099848367),(1276,129206509420686),(1277,72846488503903778604712080),(1278,13872496541113814548536),(1279,1139543212648317098),(1280,16979501165),(1282,1058448728581857422),(1283,139104597450987),(1286,1859767),(1290,596758433233301074223644999712),(1294,16980476085),(1298,869296994879168658),(1299,96218408665227),(1300,80273879416966),(1304,1008905284121591904),(1305,1040428282691068039),(1307,711654513233231905),(1319,1116998270905163831),(1320,936862535503962271),(1325,7084401006900703273116),(1328,136905037275306),(1330,18438295717155610491609110),(1331,12953493680),(1332,2951834876848168493070),(1333,1117016417008984216),(1334,1843401),(1335,139104060383445),(1337,29319698112943136233275424),(1338,129206576603334),(1341,4169319985712998899729),(1342,3247018815222586794006),(1343,851278746468188298),(1344,1288077326546100249),(1345,15101173905),(1346,128656954998988),(1349,9335137998015349399721),(1351,29319698144468883111936022),(1354,1292586425275514912),(1355,3579064711049474465806),(1356,2398346976348357255190),(1357,132505111371945),(1360,932356186829086859),(1361,13892837519),(1362,2066283061724913590294),(1363,3579064711049474465814),(1364,13577312604388730871887),(1365,3247018808627060539423),(1368,139101174431901),(1369,8486322025257252274310),(1371,139104060186781),(1373,299615645646426784365235789894),(1374,3514711),(1377,100949475365906288218857546),(1378,34156139369260888311283782),(1381,1843281),(1382,1139516821147631786),(1383,1843289),(1384,16980025523),(1387,896312544523829383),(1388,1654931),(1389,15906521293),(1390,1288077325875019807),(1392,1085463728604979342),(1396,55497419007051623021921723318199173186),(1401,36573843362462369485094944),(1404,1589806406348177440),(1407,34156139369251542462447686),(1408,10551929453568162258958),(1412,16175079569),(1413,96768768688274),(1415,8892398124748231852202),(1416,103674723629439686550159392),(1417,1540347076943732806),(1418,118208171483271),(1420,106114684625049),(1421,127243907144476693860114454),(1422,129206508961863),(1423,106114214731921),(1425,1657421977235554384),(1430,680011),(1431,11879653521),(1433,139104396075189),(1436,106115490029721),(1441,106115020071065),(1443,136902151151773),(1447,1504253408134668358),(1450,1008923974476701785),(1451,8597218666330316988586),(1452,963870386419859479),(1453,127243907148985244444270679),(1454,111229846392185101606518864),(1463,130307900194987),(1467,139103993348301),(1469,139104932552885),(1472,136355885244596),(1473,1932097572362125344),(1474,711654512695975969),(1476,47153494062834282639663137),(1477,837768498281513075),(1485,131953879081072),(1486,9298167905236373741599),(1487,8265082710607321956496),(1488,123616834470152191827386402),(1491,788210208669253766),(1492,11806208973588706598929),(1495,87421443252359),(1498,129207784546474),(1499,4169319983513975644177),(1500,510087517066008461280727744544),(1502,15772115115),(1505,1058448729185902765),(1507,138553499009120),(1512,12322934001327489499150),(1519,837768498281513018),(1520,96217938968711),(1521,96217938993287),(1523,96722736381154319414001696),(1524,810742502202261534),(1525,864790096045736000),(1528,864791740279365696),(1530,8486466157489234174016),(1532,102816753819818),(1533,101716571013289),(1536,6862977020473640075402),(1537,102265185861767),(1539,1139539913509036205),(1542,8486322025807343861928),(1545,1139543212648366256),(1546,69520060742900351029821599),(1547,1013422628717961364),(1548,788217355763310608),(1549,8670866033785418596487),(1553,1139513522210095274),(1554,1058470170803527855),(1563,792729753027223687),(1565,96768768532615),(1568,13577348635934797389872),(1569,8892141388778314014750),(1575,9150512907648506642489),(1578,1139544862318485692),(1580,1058469621383159953),(1581,138550948642846),(1582,9150422813659485626426),(1584,72543260834744847966658703),(1586,91819892392071),(1587,1117015867252736089),(1589,128657894359136),(1590,1080981022584717456),(1591,11208482950),(1592,8634085150470546735193),(1593,138554572169328),(1594,7121294485151041167390),(1596,9187347845151808798750),(1597,127004197142558),(1598,128104850071694),(1600,8855364996965891448886),(1603,7140032177226189398194071995605024),(1605,299615645461932311582263738393),(1606,130305752514731),(1612,9298276032309361516649),(1614,76473450479738993033724076),(1616,96217938968721),(1618,9298240006267967209642),(1621,11409866894),(1623,103672510020164587916820560),(1624,1116991675178483832),(1625,1058449279075877039),(1632,1062978719843836079),(1633,124806650757288),(1638,13872496542763753201720),(1639,8670811983992216232071),(1643,126456320385126),(1645,1085495068646301872),(1646,1040437628540108969),(1647,102816149790890),(1648,8486430102296889712670),(1649,127004197232670),(1651,1022419932166848682),(1652,54408008319310178454085665),(1653,1053941280395296874),(1655,11812552850),(1657,138555109081203),(1658,702645114417979425),(1662,1008893188151312417),(1663,4543737650481146651058823999266847),(1668,106115489980561),(1669,9150688561780017922200),(1670,139101174341777),(1671,12322888959833724805134),(1672,11409891470),(1673,792729753027199111),(1676,12987016787981905428497),(1683,1058442681200550027),(1684,15772278931),(1689,129206576603271),(1692,132506923409578),(1695,14362820694),(1696,129205166981262),(1697,13577312602188029632529),(1700,138555110015096),(1704,1035951623716331725),(1705,8782716688776668839248514517295126),(1706,11806461178467179749408),(1711,9335137998015349260457),(1712,138554170064950),(1721,188030850195478),(1722,11812520078),(1724,11812552870),(1727,26296202859679909463449622),(1728,3209985700644520198175),(1729,93469830946951),(1730,12550799530),(1732,11812397191),(1735,1058448727910523015),(1739,16913350842),(1740,842269349196734606),(1745,9150404794861318774800),(1748,129758144053387),(1750,123314123386407213708361757),(1752,138554572750960),(1756,702640713217089569),(1757,68623707732133345900019043124610875426),(1758,138554573144176),(1759,113643491624268673533354039),(1760,13208332681419566997542),(1762,9150512902143969075257),(1764,810742502202245148),(1768,1008911880251736097),(1769,105565599457344),(1771,6862891410292029530143),(1777,931005871798895159290219675704),(1778,1139535513248047272),(1780,136355146842232),(1781,128655343992862),(1786,9298167906338033598497),(1787,128655344189494),(1788,106115422920857),(1789,138554169868318),(1790,139101174407321),(1795,1008893188419747873),(1796,106115422855313),(1800,711654513232846881),(1802,9150422813660022513722),(1804,810742502202146832),(1805,5030631862445970944682165109637176),(1806,8486367031562886520896),(1807,9298122867041077305433),(1808,136902151053457),(1809,16174817457),(1812,138555109081147),(1813,138555109621880),(1817,8670987639219748421766),(1821,12322861933837510909966),(1824,41210611520316187947307356373102362654),(1827,9298194954326089850951),(1828,102264246001680),(1831,102264782872600),(1835,131953878524016),(1836,614090803336724210853124178064),(1837,9150548933144977547322),(1839,9297870667660967288857),(1847,12953460905),(1848,9150666047630171045977),(1852,136351925076083),(1854,9150593984536695742522),(1856,106114617516185),(1857,129758144315579),(1859,9298240006262598221958),(1860,58034047809302028981575737),(1867,711654509541597217),(1870,8486367051903113371681),(1875,113262180851790),(1876,1085468127255675049),(1877,9150670557278186627245),(1878,76473450479738993235148974),(1881,9298023790046486437952),(1888,7747992842361058353166),(1890,9335151485171711508636),(1891,6973693518111768363158),(1894,139104597401805),(1896,15772303499),(1900,129758144512187),(1904,7600743172038122463310),(1906,15975173134247602159645),(1911,65289816381322892860866696),(1912,8634085138376321482785),(1918,1022423230030520473),(1919,7600923336367873310753),(1920,1139543212648112304),(1921,8855364983771751915550),(1923,16174686353),(1924,16174686377),(1926,96723215973969593341706272),(1928,1085463728806281351),(1931,12953550993),(1937,139104396075196),(1940,11812552846),(1941,16174686381),(1945,10551893412126692392977),(1946,10671538321),(1950,11806974655895244832800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac0c5840b106d 0x8f411f881b0e26 0x141414c84cd0446 0x1b0427884eb0366) (w 0xefc34686870cd2 0x35439b84e307a2 0x1de42878293019e 0x20d404488330786)) (q (w 0xa2c19e8339066e 0x22602d803b1076 0xb2c26342938bda 0xdbc14988030533) (w 0xa62044c03b0112 0x17b4401429386de 0x22604487cc8533 0xc0c149805b1069))) (q (q (w 0x1fc66d8779071a 0x2d5c606896f00ca 0xa2c19d8337140a 0x90a263c1f30076) (w 0x12c40d38009001e 0x7cc1cc8243869a 0x264530434d908a 0x11341a644b183e6)) (q (w 0xa9442187370962 0x8f411c881b054e 0x7cc1cc84c70466 0xec14583bd0f9a) (w 0x90c39b434d8112 0x206c15382a51086 0x8cc11e82390a82 0x243c2b78569108a)))) (q (q (q (w 0x210a121c1f30112 0x330440d82a71342 0xa2c5ab8099047a 0x16a04cc1f30076) (w 0x13c41468d730526 0xf441df86870d82 0xcdc1fd80990486 0x20ec044833d0672)) (q (w 0xd3441987cd0076 0x104440d4099807e 0xa7404c8843054e 0x1de2044c7cd0112) (w 0x12c02d83c30282 0x2204cc08909ba 0xba407a808b1a26 0x12c238884505b2))) (q (q (w 0x22441e85e70036 0x264419828b01e2 0x1f3404484dd0076 0x20ec35088428077) (w 0xcf419b811f034e 0x20dc0d787368113 0x5dc0b780998e26 0x130c41b40f182e6)) (q (w 0xcdc228846508da 0x1a843d688350676 0xcf419b803f1086 0x504121c03b107e) (w 0x222146c05b1076 0x1de425a869f0d86 0xec41f805b051a 0x12c1cf8c248113))))) (q (q (q (q (w 0x2241b782990f9a 0x35cc3038778851b 0x90a149c7cd096a 0x20ec40185ed00b6) (w 0xf442838afe8487 0x7642da84c11086 0x83c66089f70a72 0xcdc02d836f0096)) (q (w 0x20ec01d883f0672 0x210a14cc7cd1066 0x1a1c36086a10b6a 0xcdc14c8837116a) (w 0x20fc41d833d0672 0x90c14688330076 0xf8414987128533 0xcdc3458abd077e))) (q (q (w 0x20cc01d883f0672 0x1972149c299051a 0x1de428780870272 0xf14343894d096a) (w 0xa2c19c88f700ca 0x90c14688330f9a 0x1b1427881b30532 0x20ec19b833d0526)) (q (w 0x197214cc5e7107a 0x1c4c6678237001e 0x14e410c8b7b084e 0x33044f981f303de) (w 0x206c044836f0096 0x6cc14c884500ae 0x1b6435084f11086 0x20cc12182930d8a)))) (q (q (q (w 0xcf419b883b051a 0x2263e6803b107e 0xa9403488b50131 0x1a7c6a98303124a) (w 0x12d407080f10d46 0x15c0a0881b0ef2 0xcec19c8337106a 0x16fc3e6803b107e)) (q (w 0x7cc2f288450112 0x1f342f688030096 0x514694865c8077 0x7cc01d883308f6) (w 0x1f342f6804b1006 0xee044811f0112 0x15e01d82b10fd1 0x20fc1e4822319bd))) (q (q (w 0x20ec66082cb0a72 0x16dc2e08843141a 0x12c401884503e6 0x15c3e685ed0bca) (w 0xcdc19e803b0fd2 0x27cc0a181948077 0x6bc24540578382 0xd5454083dd0e66)) (q (w 0x17b43cc8c6f093e 0x1a2c363863707aa 0x350c72486c5157a 0xd4c27788bb0da2) (w 0xfc73c85070366 0x20042e18d3f0076 0x14940e080571d4e 0x139c1b782670bda)))))) (q (q (q (q (q (w 0xebc2b987908113 0x1554076848a8133 0x262078c03f09ce 0x127a04cc3dd0a0e) (w 0x2640bb81db025a 0x17b4400848b096e 0x26669f803f1cf2 0x36c121c3e10a21)) (q (w 0x32842348e4900b2 0x2641cb80f91806 0x17b413388011d4e 0x141c273836f16ee) (w 0x120c2e1803f1cf2 0x6bc12587328133 0x1d5424f81691772 0x1e6c078892b0276))) (q (q (w 0x170c69f83530132 0x120c75388011cf2 0x27cc13385ed007e 0x1ee204cc4e706de) (w 0x3c611180651596 0xeec19482e30875 0x1e9466781411dfe 0x1b6c33480f1103a)) (q (w 0x99c2db80511882 0x14e447b8555041e 0xdbc61283911982 0x7cc10c822309ce) (w 0x142078c0890132 0x1c542db875108da 0x212442387a5199e 0x23dc2e182670eb2)))) (q (q (q (w 0x88c6608539026e 0x1dfa07cc1f30432 0x1ec1a98dd10dfa 0x1ee41ee855110b6) (w 0x19411180f101f2 0x4dc10c85390722 0x330461285c311ee 0x1554044809903e6)) (q (w 0x22613384e706de 0x15b2001c00300a5 0x7c440940538802 0x3c676382e08133) (w 0x17b402580890131 0x73a04cccd70062 0x271460d40f9841e 0x2c2c253823908c6))) (q (q (w 0x2e720f8c1f3184a 0x7c40e74239860e 0x1a43ec82b68497 0x7c43938831024a) (w 0x9c411f8223047a 0x15dc11c81cf19be 0x24bc3c784d30b6a 0x120c09b81430282)) (q (w 0x21641d2839b0b86 0x7c62f2804b073e 0x1d2c09280f30495 0x6ac12885530c7a) (w 0x10e4170853319e6 0x170c3ff84d30b6a 0x7c40a0878f0736 0x50c49781370ed6))))) (q (q (q (q (w 0x179402583a50906 0x120c5de804b0a2a 0x4dc72f41f18096 0x1940b1423982b2) (w 0x304c63e89a48497 0x3a9c034870f047e 0x16fc2698911073e 0x1940f885ed0a7e)) (q (w 0x118a138c04b007e 0xe241dc834506d2 0x8dc61b879b0852 0xe7c2df803f0bda) (w 0x12c0f884d30a62 0xa3450e8404851b 0xe7c75380690e1e 0x134c60380650a62))) (q (q (w 0x92c3ba804b03e2 0x300c0e3428d8bda 0xfca0e3c397043e 0x374c0f386db0cd2) (w 0x71c111823b1882 0x1d5401f8e790eea 0x14e466b85ed072e 0xf3c22e84a8838f)) (q (w 0x323456c4293873e 0x8dc61b821d0f36 0x3a9c034870f038e 0x170c2df828d0526) (w 0x9c472b804b00ca 0x71e2f6824b0eea 0x73a0a3cad9028d 0x19451441c7838e)))) (q (q (q (w 0xd7c2538462843b 0x118c0178d408497 0xe6c032824b03be 0x12c0e38143043a) (w 0x101405b8c228497 0xee41d381cf021e 0x16d41cf80650496 0x71c2df836f03de)) (q (w 0x73a05bc1f10096 0x7141b7410f8ca2 0x73c47b8ba7184a 0x12c0e380b70286) (w 0x6546a040b780ca 0x12c0a1819580ca 0x17b405d879a838b 0x99205dc0b7038a))) (q (q (w 0x44405d41c595a2 0x300a0e3c04b016e 0x2ec07d81c7072e 0x7d428a40b7816e) (w 0x12c05b83a5039e 0x2ee1038402816f 0x1dda081c1a50205 0x61439a871102da)) (q (w 0x62c57c8d18830b 0x1dac096878e8317 0x174a0d2c17b02de 0x36ec45486e91932) (w 0x1024155842f1136 0x3fc232811f07a2 0x130c26288af10b2 0x26b4541848314da))))))) (q (q (q (q (q (q (w 0x21ec39382390922 0x4b43c7817102da 0x71e01d886b0f86 0xfc4e0823b0fc5) (w 0x1c9c0a081090516 0x71c3b58e5f02f2 0x16a0d2c1a51062 0x6960d281c783e2)) (q (w 0x1eba0f7cbe30729 0x63e0c781931b82 0x12fa0c9c5c10a35 0x50c72b420788de) (w 0x92e0a18b9a8473 0xdd4035806d0005 0x6c4a688f110a6 0x21940708add0c62))) (q (q (w 0x2fc3db80a700b6 0x1fe409d87890182 0xe01d82390496 0x1b647880c510a5) (w 0x6c036805b10c9 0x1e2406080bf0006 0x92c3fc88950276 0x6bc39040038472)) (q (w 0x256c0b5816710ea 0x4ec00187650f12 0x395c08f40038262 0x2c02001c1430006) (w 0x40a036cd55117e 0xec37c40a7845e 0x59e01d86148183 0x183a11cc03b0ced)))) (q (q (q (w 0xec574424b8076 0x93601d824c84cb 0x952057c03b015d 0xec6d642558076) (w 0xa3601d8dba84e3 0x144a14cc03b0835 0xec000429d8076 0xee01d83508003)) (q (w 0x2fc2152c0850d9d 0x56405a430384ce 0x2e0058048816b 0x2892024c0b50571) (w 0x3a0406b40b584ce 0xae613389c081af 0x2aca19bc48f1205 0xe841b08005009e))) (q (q (w 0x289a018c031010a 0xc43088aa10a02 0xc61d08005010a 0x73a042c0e10765) (w 0x34a471940318062 0x2b64018819b0062 0x99c0d287fe8673 0x11a43a5816f1062)) (q (w 0x387c0f4433b8f1e 0x21ac3a580d510d6 0x2f8c09e892e867b 0x226c19e81cf0272) (w 0x12fc01f82b28273 0x4f625989810d56 0x58c072813f125d 0x343c03281cf17c6))))) (q (q (q (q (w 0x139c1ef8139027a 0x139209cc33d10d6 0x21ac09c878f01c2 0x23842db82b28273) (w 0x2b468789810d56 0xf7c04884b30f1e 0x1ffc133883110d6 0x1ffc03781410272)) (q (w 0x1dc570406f8272 0xac42e080988123 0x2ccc5c08596815b 0x2b42418397140e) (w 0x21c00382b10b6e 0x11240788008800f 0x21e0e081971d52 0xeec5fd8bc30011))) (q (q (w 0x1dc1338025010e 0x70400381f30432 0x83c16d843a815b 0x170414d85b706de) (w 0x86404383bb015a 0x1dc00381f30562 0x1e0e08267004a 0x70400388f70905)) (q (w 0x182c29f8098804b 0xc5c599809880ef 0xe5c2e0826700ee 0x23dc01280051802) (w 0x73c15881c1000e 0x21d40d78744800b 0x1e24244817702de 0x3446bf40079056)))) (q (q (q (w 0x215c1558738804b 0x21e1cf833880ef 0x92458c40ad9a66 0x249c7408e1881e3) (w 0x5dc41841399686 0x1f74156413d8f1e 0x24e6618092832f 0x2a520e0c3dd1d81)) (q (w 0x1b442ac41f388da 0x1d141ba810c841f 0x7d60fa8da88433 0xab615580d11549) (w 0xcf6118822f1205 0x47211bc2370719 0x1dd208ec0f30066 0x12cc12c43459bae))) (q (q (w 0xbec1888c5a84b3 0x5c47088259069b 0x2c5409d835c84b3 0x2ac422183f486a3) (w 0xd7602d81f106ab 0x9641ae835119e9 0x1f0463c425982fa 0x1e9c0e7435199fa)) (q (w 0xd4667e8e1106a2 0x1d5470482c319d1 0x4ac5ef42c39c42 0x5f41618b470f82) (w 0xe5a095c2591c42 0xaf4095417d85aa 0x4a42cc412b84b2 0x30640e7412982c6)))))) (q (q (q (q (q (w 0x33d40938129057b 0x9641a881870256 0x12cc05884b302e2 0x5e00b873c8163) (w 0x73c11d8d27053d 0x4b43ae81790e32 0x3cd2094c0b1002e 0x5e438c812901ee)) (q (w 0x2c400b812d0eba 0x1c9c0bc876a81ef 0x4ae26180f68253 0x58a12cc4c501ed) (w 0x93a161c12b08b6 0xd460a082670aae 0x14d438f81790ec5 0x4a415c82130bce))) (q (q (w 0x4541db82c306a2 0x11f424281d904b2 0x2c400b812d0256 0x2f40e7814101ee) (w 0xc441ce40f781ee 0x305c030411585f6 0x8d470c806184fe 0x5b408a83330662)) (q (w 0x28dc0588017124e 0x2fa200bc0f7017a 0xccc198823500c2 0x28dc00b834d124e) (w 0x32ca00bc0f7017a 0x5f402d406185f6 0xa7c11d80611012 0x2c400b8cfd0092)))) (q (q (q (w 0x130a00bc1cf01ee 0x2c600b8061890e 0x73a07bcb1f002d 0x5c199830901ae) (w 0xfa40e74115852e 0x2fa40b58a308253 0x2a2c1b7412b9b92 0x3dc0954179993a)) (q (w 0x21ca07bc0b1022a 0xc3c0f841158a5e 0x299c02d8f1701ee 0x2d0c00b40f7852e) (w 0x4ae05880f71c0e 0x3cc22f80370011 0x5f61c6838a806f 0x5c074800b0201))) (q (q (w 0x2e05880f71c0e 0xc341638cff18e9 0x5f400b40e99c0e 0x2e00580b101ee) (w 0x11c0808927001d 0x2c16380e902ae 0x2c407b8e07002e 0x249c01b400b8256)) (q (w 0x3dc70380170016 0x2e0e7812b0162 0x73a01bc33d039d 0x34080404786d6) (w 0xdc196400d8012 0x31c095800d061a 0x3dc00b8e070016 0xb9400b40378162))))) (q (q (q (q (w 0x249c0e74037806e 0x31c01b82c7001a 0x4ac70380170016 0x2e2a005c0b101ee) (w 0x73c0a0895d1d02 0x5c0058dfd00b6 0x25402d400b838e 0xde28f8162802f)) (q (w 0x3a7443840b181f6 0x3a605e8184818f 0x2c0c280611205 0x2f422540f78162) (w 0x2c400580f70066 0x2c400580e881ef 0x30dc0e740e980c2 0x170c2da82cf03ba))) (q (q (w 0x3dc0798123023a 0x2c407489030896 0x5c09240f38016 0x3a4005844b01e6) (w 0x3a46e881370162 0x21ea00bc00b0162 0x3bc79a40b1827a 0x1b7c0bf817b0022)) (q (w 0x2c09f812d068e 0x73a008c13b002e 0x5a43ba40818102 0x172c41740e98eaa) (w 0x17b40748dd281df 0x4402d80e9872e 0x4cc18240118016 0x37440088017025e)))) (q (q (q (w 0x84200bc0bd0016 0x2c0088017026e 0x2d2005c0110282 0x4600d8141017e) (w 0x1f045a18b1f19d5 0x5d40b8871f0e86 0x12cc0088787022a 0x60c09687628023)) (q (w 0x12cc00888291de2 0x6c09d80b48023 0x23403c8162802f 0x5e16a801680f3) (w 0x233424a823519d5 0x5c40881cf1bf2 0x1d8c09b8d96802f 0x33aa05ec5f3095e))) (q (q (w 0x38c0e7895d1d02 0x2f605e88a30096 0x3ce23681a71141 0x4425d828f0d69) (w 0x1e1c13387f7017a 0x3cc2ff8863002e 0x5e2ff88630096 0x228425985b518e1)) (q (w 0x2f600b874308f2 0xf4428286530529 0x248437482070ba6 0x3541488657127a) (w 0x2f4008805b10c6 0x1d0c26a88a10556 0x12c13387f7002e 0x12c08f801b04a2)))))))) (q (q (q (q (q (q (q (w 0xaac0124017839e 0x146c24f8025859a 0x3ce1e88a14817b 0x2a3a07bc2cb039d) (w 0x188c2d440fb8532 0x2f9c45f8adc8203 0x253c0864115839e 0x48e04481ce823b)) (q (w 0x73c053c267014d 0x4ae61281ce824b 0x32099c23303c5 0x381c493800d801e) (w 0x40a007ce8103f2 0xc4c62a413d8462 0x8fc02941578576 0x3844a28adc82d3))) (q (q (w 0x38400a87ea82f7 0xc9c116826a802b 0xde442b417d8652 0x7cc799417f8826) (w 0x11d411c418387be 0x1c3c45e8f32838f 0x16c69f41d98cbe 0x1faa0f1c0e103bb)) (q (w 0x7ce40e885709be 0x89445982e70e2d 0x36020b3c24b02ce 0x11fc5f54207854e) (w 0x84e04582a48423 0x107407a8b3317bd 0x17b42418225839e 0x9146af8bde8463)))) (q (q (q (w 0x32c2119c0f51666 0x24842494239883a 0x61ee86670002 0x9cc553847704e1) (w 0xe4c23b81c6848b 0x9540358a69152e 0x8ac5d08617048a 0x355419582f105de)) (q (w 0xe5c3aa800100d7 0x17cc2e087e503ce 0x205c3cc880b0a4a 0x204c402880907ba) (w 0x47c2f684830462 0x8ae22280ac838f 0xe7c19c8097039d 0x47c6e981c7012f))) (q (q (w 0x3d45998238838f 0x8c640b81cf1c52 0x120c26f823303b1 0x34fc40287e501c2) (w 0x17b42e085bf0462 0x96012873283b3 0x38424c870f035e 0x201440987e503ce)) (q (w 0x39e42df8d3f0bda 0x47c0e385c103b2 0x25e08f8dd3012e 0x47c04b815901d1) (w 0x5645848336812f 0xde40bf88a6838f 0x136426d8aa883b3 0x47c04b804a8463))))) (q (q (q (q (w 0x8e624b84c48467 0x91620c89ad0309 0x260a125c24f1b2d 0x1c3c73e806907be) (w 0x9840e180910b86 0x201440b88090fca 0x123429883910bda 0x12c119836f0a7e)) (q (w 0x300c14283168123 0x273c79189fb0802 0x38ea12ac4a10a7e 0x95411f870f00d2) (w 0x137c32f8981072e 0x56440288171012 0x7d404880f516ee 0x14fc2988391091a))) (q (q (w 0x12c2f6823306de 0x8cc1b789ec8123 0x73a048c04b0122 0x79c03540998132) (w 0x1d5400080990fca 0x17cc40283dd072e 0x1e644058e790a4a 0x1ae11980911026)) (q (w 0x51a048c22d0315 0x1ac018839f072e 0x39c4589406b82b2 0x26fc254834f1a7e) (w 0xc10986cf13f2 0x1aa0c5c39f0062 0x1ae025848b0bda 0x120a0fac06f0e4d)))) (q (q (q (w 0x89c090406b80d6 0x84e1be84c28243 0x3c8c52d8613062d 0xe9c6a942559666) (w 0x27cc28d814704a6 0x378c37981cf0112 0xe5c2f6836f01b6 0x56402580950426)) (q (w 0x163c3058cd71cae 0x1c3a044c4830c12 0x14e404481af0296 0x84c40282e30c16) (w 0x17b40258483012a 0x23642e940899cae 0x199446789ab199a 0x36e28383270cc6))) (q (q (w 0x22406d809903cd 0x335c24182551cae 0x39e402585ed072e 0x1ae6e9806b0466) (w 0x1822044c34b07f1 0x52e171860b042e 0x3ab210bc06b0561 0x14fc503860b0642)) (q (w 0x9861f3851084b3 0x21c43a081af0e39 0x9ce1bf84e084e3 0x243a033c06702cd) (w 0x7aa0b3c53f04e6 0x299454c423f847e 0xe04294852c84e7 0x2e7c12c84a884ff)))))) (q (q (q (q (q (w 0x3c044e7805303f6 0x34fa0fdc53f06f6 0x2264035805b018a 0x31610b87fd0466) (w 0x73412cc169039d 0x37a429f837b018a 0x952062c3bd00d6 0x1fd41b387ef00be)) (q (w 0x25341de84df002a 0x197c02d8d3f0c62 0x93c119806b117a 0x1ac00a81dc839b) (w 0x78c6fb424f877a 0x7340ad824f050b 0x31610b806b018a 0x59e222816714e9))) (q (q (w 0x7ca0e6cde910ae 0x944103416782ce 0x34fc0b3801b1bee 0x8cc03581cd00b6) (w 0x5422287b082cf 0xa140e6c05b1a7e 0x22f40ad815d00ca 0x1ac06281670cbe)) (q (w 0xf741d440c5842e 0x6bc43c81d907b2 0x2aac5278da30862 0xd4c139827b010a) (w 0x226440b88a70ffa 0x31410b82331116 0x1aac3198925077a 0x22520b3c15b117a)))) (q (q (q (w 0x7ce23683670a4e 0x20243f7896504e5 0x52c0d7817c840f 0x52e3fa87f90e62) (w 0x204c337826d1741 0x9cc6c0832b1016 0x111c0a582a71aaa 0x63c0b381f3040e)) (q (w 0x1b044d5865f0d56 0x18cc45e88cf129a 0x34fc00a815b0c62 0x85c11983bd00b6) (w 0x31629280c500d6 0x73c0458b1d12ed 0x23c420b839f0672 0x115c0328b1c8117))) (q (q (w 0x253447884170116 0x38456e808b8c62 0x1ff442b805b1a7e 0x313c00a82728297) (w 0x59e03587eb100a 0x2b2045c08b02b5 0x84a0bec49307a2 0x13fc1f742079aa2)) (q (w 0x19403387b10e1a 0x1ad4334863702ba 0x1e5410387ef02fa 0x38406c87e50fe2) (w 0x34fc0b3808b01be 0x8cc062814b00b6 0x34fa033c06b042e 0x16c12882a71b02))))) (q (q (q (q (w 0x22e6f4801b1bee 0x1ffc15381e304e5 0x22c0338819115e 0x16a033c06b042e) (w 0x6b446d408b80d6 0x202473e80c58bfa 0x317206ccd3f102e 0x25343128de30816)) (q (w 0xbcc2fc81b5119e 0x360454c89470c62 0x34fc06c80e115ba 0x203c3f281e70116) (w 0x8cc10b8067102e 0xe12033c0670bd2 0xd9c0ee40d986f6 0x7340ad8631129a))) (q (q (w 0x20042f48831042e 0x3241198827105e 0x19c40e882100d6 0x11b414c8aa681bf) (w 0x52c0458d3e8297 0x1ac40e80df0706 0x209c41788010f3a 0x22e03388210466)) (q (w 0x15d420b80850fcd 0x12f469488f11a7e 0xc41cf89f9069e 0x19c035808b0192) (w 0x2ccc10882548117 0x8cc40083570112 0x37e045806b00ce 0x25420b3c2b10029)))) (q (q (q (w 0x6bc39a80d308e6 0x34fc5fa8bb70e22 0x20bc035881d00b6 0x37c415808b0466) (w 0x13fc49d40d380ce 0x34c06483bd0f62 0x534033806b0116 0x1fc24d406780ce)) (q (w 0xf1c1e5834f0d42 0x1c3c0d7873280d7 0x10341bd84008117 0x2cbc0a840d38a7e) (w 0x240c225845508ca 0x1d40ac80c706a6 0x8dc05140df8016 0x18dc0b08065039e))) (q (q (w 0x112c01980df0d46 0x1d206fc1591206 0x4120a8c00b02ce 0x233c36886050b1e) (w 0x2bfc34389810a72 0x28040824161877e 0x254c4d586e90ab2 0x12a420b84570d3e)) (q (w 0x37c1e881610722 0x1d4424835302a2 0xc140e580c70016 0x21d44618131026a) (w 0xabc4e68a3101a6 0x2f1c635890300e2 0x19c0bb815901d2 0xd0c1f740c78466))))))) (q (q (q (q (q (q (w 0x240c06388f1015a 0x564074817718d6 0xc845bb40c780ce 0x3fc4a580df9d9a) (w 0x131453684c318da 0x416074825d073a 0xd4c254839102c1 0x3bc21e83430a0e)) (q (w 0x6bc203800707a2 0x1e0058075098a 0x41400381af0409 0x31c13880e9038e) (w 0x5cc0b7817702b2 0x31c122823300ce 0x2faa063c06702b2 0x34e23f82af01a6))) (q (q (w 0x1b44369803b16b5 0x55430540ef88da 0x156411185390136 0xe0c28380ef07da) (w 0x1e7c01980d31056 0x3240588131026a 0x2074074814d0bd2 0x209c03888010f3a)) (q (w 0x564481844b0466 0x1d4063882f1042 0x1ec2019c0670016 0x32404dc4ff07de) (w 0x240c01980e9029a 0xce063806702b2 0x83a058c0df0d6d 0x10bc1bd828d0a72)))) (q (q (q (w 0xf4423280b101fe 0x20c42628a6d0986 0x141c074814d0bd2 0x1d440e81c71056) (w 0x20bc400879d0016 0x19c0638233104e 0xcc122803302b2 0xfc019c15900ce)) (q (w 0x31e1c3880480cf 0x34e29f8b7713f5 0x205c24184810049 0x146c2df8d3f0bda) (w 0x9601f811f04ce 0x257411d8dfd07d1 0x9424540df9d02 0x3842df8d3e804b))) (q (q (w 0x393c06f8e48820b 0x16fc69f8183017a 0x120c40b815904ce 0x9408285ed039e) (w 0x31aa012c11f1d4e 0x4e43814017802e 0x146c01f8024817b 0x84a012c11f04ce)) (q (w 0x122c02580df885a 0x5f4472815a826b 0x4d473c804b0273 0x4142df8d3f004a) (w 0x47c133851b007e 0x4167708856804b 0x56440483970689 0x37e00580de826b))))) (q (q (q (q (w 0x8ec11781f90019 0x4d20a6c335046a 0x12a09ac0250bda 0x96012813501be) (w 0x3a04006823b07d1 0x103a006c9271686 0x4d206fc4c514da 0x73a012c025013e)) (q (w 0x4d61a28107001a 0x1ccc0b68b090e1d 0x4443941518816 0x5e2f780168023) (w 0x92a012c025023d 0x2b5c559415584ce 0x3a0443f4161879e 0x5b6740884c82cf))) (q (q (w 0x21ba0b7c3650c11 0x15e471583670272 0x10dc1324173807e 0xd4c1ec8527169e) (w 0x222c42b81d907ba 0xc440b788f082ef 0xc41cf814702df 0x56444c81770307)) (q (w 0x5de69f8525004a 0x213c21985070499 0xde453e83e307ca 0x11b409c849303e6) (w 0x34fc0b9803f02ee 0xd9c4294177804a 0x5dc44a88a70316 0x233c4a689250d56)))) (q (q (q (w 0x2b743188633117a 0x9402d8d3f01c2 0xb4c5aa4177807e 0x9ec1a9871912a2) (w 0x62c0c188488317 0x38456e8633124a 0x21e45e3805b1a7e 0x5640bb887110ea)) (q (w 0x60a0bbc03f004a 0x32040a5418382b2 0x6ec69f81830fd6 0x1e543f7805b0ffa) (w 0xfc2f481770fea 0x5c01282670bda 0xfbc1a184a88297 0x5f435588bb00d6))) (q (q (w 0x73a035c031073e 0x13cc10f414b8296 0x1fe03f839f13f2 0x1da205ec0bd1c0d) (w 0x5de01f8e2b09ae 0xc441f482c70091 0x8ec684814d14ce 0x174c1508682829b)) (q (w 0x249437482010df6 0x254c2af88d50762 0x3bc1ee8aa90d3e 0x11b4723886f08aa) (w 0x326403f82c90af2 0x5dc0a68db10f86 0x5ac0b880bd0476 0x384292815902ea)))))) (q (q (q (q (q (w 0x99c02a800b00ea 0x1fe01280a7007e 0x2f1c0a6800f19f9 0x940ac80a700fe) (w 0x52c2f685e9039e 0xc44791400f802e 0x99c15f836280ff 0x6ec0c180148297)) (q (w 0x16c69f826701c2 0x5a4601808e802b 0xc2c1bd804d0196 0x14fc791807f1826) (w 0x3aac11e815902e6 0x16c69f803f004a 0x1341158172809b 0x540ad8631129a))) (q (q (w 0x17b4012805b1a7e 0x1fe0e7800f002e 0x5a4503825f01a5 0x32e29f837b047a) (w 0x17b45e3822b039e 0x1d2a0b4c00f002e 0x299c0a6831901ae 0x8f475580bd0666)) (q (w 0x17a401f802502b2 0x5c40ba800f002e 0x3e0e7816900fe 0x2024083800d0689) (w 0x1cec1cf8146801b 0x16c03fc36f072e 0x940ac80e11a7e 0x2f600782670fca)))) (q (q (q (w 0x77203fc15900fd 0x202405e807f0272 0x94007803f102e 0x1e6c01c8eee80ff) (w 0x1164214842101fe 0x2dc4f981c116ee 0x1ccc1b783970906 0x204c03f880504de)) (q (w 0x94407803f102e 0x38469f80cf1012 0x108c133800f0fca 0x26ac5ae4039801e) (w 0x57c19186330722 0x99c1b78363016e 0x141c03f88051012 0xfc40b8025101e))) (q (q (w 0xd4c54740bd801e 0x2f402d8d3f1cfa 0x1fc40280c70072 0x9440788131012) (w 0x91a01cc00f007e 0x365c025801b01c6 0xe60e782670072 0x73c00781590019)) (q (w 0x1fc0e7400d8072 0x34c58f89a48073 0x120c29f848d047a 0x108c03fc03f06de) (w 0x1f9401280d10e66 0x3c01c800d04ce 0x273c1e88982817b 0x385411e80b70722))))) (q (q (q (q (w 0x1fc246814b1222 0xfc404836f0906 0xa3c69f407f900a 0x1f9402686a300b6) (w 0x1fc05e880904ce 0x94007800d0072 0x20240ac8135039e 0x9d4123400f801e)) (q (w 0x3400d81cf04ce 0x18469f400d801e 0x1f9400680e104a6 0x254109400f84ce) (w 0x13602d82068073 0xe600680250072 0xaac58d863102b5 0x3424184811c9e))) (q (q (w 0xfc40b82670fca 0x1734533400f801e 0x3a043878bdf00d2 0x94407800d035e) (w 0x1a61d5810c80c3 0x1ccc72d807f8556 0x18405ecd3f102e 0x29c02d8d3f06a6)) (q (w 0x99c3f28025101e 0x73c030c03f102e 0x141c01c8805001e 0x203c409803f102e) (w 0x94026400f804a 0xe6006800f0bda 0x602026c0c3001d 0x2aac72380c381c6)))) (q (q (q (w 0x9413384c308ca 0x1ada068c00d007e 0x130c06f84651122 0x13469f800d035e) (w 0x3c2f680150072 0x35e29582d081a7 0xd0c1e984a914fe 0x342c25186090c0a)) (q (w 0x41e53584c314da 0x215c03b810513f9 0x41a082c853109e 0x434102413582b2) (w 0x34c09a8e2b1c8e 0x3440ad8631129a 0xfc012804d1a7e 0x3400785ed002a))) (q (q (w 0x2b3c4a8404d8072 0x1fac02d8d3f06a6 0x99c01c804d0fea 0x17b400a800d004a) (w 0x99c061400f801e 0x1361fb80ac8073 0xf4475380b71d81 0x1304109814b03be)) (q (w 0x120c04a89290942 0xfc007800d004a 0x3c026800c812b 0x14fc08980d8809b) (w 0x34fc08e815a8187 0x38ac72382050376 0x102c02d8d3f0186 0x340128267002a))))))))) (q (q (q (q (q (q (q (q (w 0x13404a803f001e 0x3a042018ca4801f 0x69c01c8efd1686 0x205c2838060802b) (w 0xfc012880f100a 0xcec01c8106809b 0x67c001804d0bd2 0x29ac13e83e9186e)) (q (w 0x1e9c684823b1a4e 0x29c01f8159035e 0x3c0058207013e 0x20a026c025001a) (w 0x24d42984015802a 0xe6c26280b105fe 0x5451b82270d6e 0x29c04f804d0986))) (q (q (w 0x2c103803f02b2 0x73c012800d001e 0x17a40d28204802b 0x3420581510086) (w 0x54133800f00aa 0x124411d82b8801b 0x340aa400f835e 0xe7c03c84a8801b)) (q (w 0x118407588f4802b 0x73c4dc87dd1362 0xc4133839f077a 0x1f7428788f4804b) (w 0x40c74083e8809b 0x390411181cf14ce 0x1e24035846d03fe 0x16c3c2822b1a7e)))) (q (q (q (w 0x37ac3c6849f18f6 0x15601f800d04ce 0x1dfa030c02502a9 0x156006806100aa) (w 0x3402a806118b5 0x299c4d483e880ab 0xafc246823d066a 0x13c27a83a280c3)) (q (w 0x13e0e7819703a6 0x13411e8c3b02c5 0x1ae0e78267011a 0xea203cc00d093d) (w 0xf7420983530462 0x1d12041c46b08ce 0x25600186cf17c6 0x393c6fe82e51715))) (q (q (w 0x395c73c844f04de 0x15401f8ea719ae 0x166c74340c38916 0x30c24140d18276) (w 0x18607a80608187 0x299c199812d0631 0x73c053823d01a7 0x30c030807901b3)) (q (w 0x1ec3f040c386de 0x40e28781ce80f7 0xe5208ecbe30dcd 0x7bc727413597c2) (w 0x33c22985730cb6 0x233c0e785ed026a 0x149c35586ad12a6 0x3a9c72b8e79096e))))) (q (q (q (q (w 0x16fc69f85b300f2 0x4d624580550186 0x379466186d718a9 0x120c07a8a8b00c2) (w 0x18602580c3026a 0x30e0e7859b0729 0x99c11e8c150669 0x299c05d8332826b)) (q (w 0x2ee0e7823d026a 0x37f40e780a70545 0x9bc3958c5b026b 0x1e2463d87850ef6) (w 0xfc3c64139801a 0x18402a877f0272 0x379462a4139801a 0x32740fd825f0492))) (q (q (w 0x316c065c1650196 0x18402a800d0272 0x51e74086428273 0x1ea0a5cdfd02d9) (w 0x1dc4778e1b0366 0x141c053814b0e72 0x73c4298857109e 0x21bc02d8d3f00ef)) (q (w 0x11b401d891e8297 0x5466fe8166829b 0x42c14880ab0bb1 0x196c15580ab886a) (w 0x5443a081e101aa 0x22ec467818f029a 0x1ab4315865912a6 0x99c29386b50d56)))) (q (q (q (w 0x1ec390410b88da 0x3545f0802b03d2 0xc44a80950d9e 0x99c28780a70216) (w 0x16c69f81cf08da 0x15403081390296 0x73c287811c814f 0x3ec633813b0217)) (q (w 0xf7402d8d3f06a6 0x205c44c87bf114e 0x4e40a58267014e 0xea053c05500c2) (w 0x1e4435585f50f86 0x34fc23684930702 0x15e41ee850700b6 0x52c0538e2b1b62))) (q (q (w 0xee09c806100aa 0x29e6fe81470fa5 0x29c39e8b5500fd 0x17a402d8d3f06a6) (w 0x21c442488791186 0xec4048875178e 0x1840d3806100aa 0x2a3a01dc061023e)) (q (w 0x2a6c10283d101aa 0x391c23680bb01e2 0x69c08f81391c56 0xec065805b1a7e) (w 0x32c5e3805500c2 0x55402a80610076 0x18613384d08077 0x1fe01d82670a35)))))) (q (q (q (q (q (w 0xd4c07d81a712c1 0x1e543f2805b1a7e 0x47c13387f50fde 0x1fac3f78c8100fe) (w 0x1fe133803b00aa 0x5e46f2870b0949 0x14fc0658061091a 0x343b982bf1316)) (q (w 0x15403f81bb04ce 0xec6fb82670076 0x234149403b84ce 0x1561b7836303ae) (w 0x3ea03fca51039d 0x2ac4e9408d86a6 0x1d0444c82ab01aa 0x4140c7808d03c2))) (q (q (w 0x19644a988bb119e 0x1ad435586ad0c56 0x2ae69f8c67097e 0x4d205dc49f18f5) (w 0x16c08340f1801a 0x92c03c803901e2 0x155c261403984ce 0x99c082c36301e3)) (q (w 0x10fc06b84a8820f 0x89c07f8d0b14de 0x29b409d80b104c6 0x3c413380e30986) (w 0xec071c1070072 0x3c601f82670496 0x342083c00d18b5 0xd8c08381cf027e)))) (q (q (q (w 0x2f8c74340d184ce 0x32ba08ec13f0276 0x8141f0810d08e6 0x36c4007811d073a) (w 0x3e0e7802510de 0x38ac6d88e470a0e 0x16c0968d3f0af2 0x3c40688107004a)) (q (w 0x141c10c40258076 0xfc012815481a3 0xb141fe84e0804b 0x3c629f84c31252) (w 0x4d601d802502aa 0x4d401280d9020e 0x13a012c03f02aa 0x4740e7404f84ce))) (q (q (w 0x13c04f811e820f 0x27e1ac81ce809f 0x73a08ec3f1039d 0x31840e7413598b2) (w 0x51e6cc81ce8273 0x73a0a5cea9039d 0x10140e7414d9466 0x56620f81ce82ab)) (q (w 0x73a0afcf11039d 0x11ec0e741658d12 0x5a64fb81ce82cf 0x73a0b5c441039d) (w 0x8840e74117822e 0x5c617481ce82db 0x73a0b9c1d3039d 0x145c0e741758b46))))) (q (q (q (q (w 0x10602081ce82ef 0x73a02ec05d039d 0x70c0e7405180a2 0x4ce09981ce82f3) (w 0x73a0c0c1e5039d 0x15c0e741838956 0x62e66e81ce80af 0x73a00ac015039d)) (q (w 0x8fc0e7406180c2 0x1ee03d81ce831f 0x73a026c04d039d 0x2540e7416182c2) (w 0x4f609e81ce812b 0x1d20a8c151039d 0x343404940758016 0x1245c28dfd163e))) (q (q (w 0x1dfc03c839f02de 0x2e12049c03b001a 0x12655b8049062a 0x1dec0778aa90a72) (w 0x141c03a876d0126 0x1e43c2878d0f12 0x316c01d800d0efe 0x14fc0244079801a)) (q (w 0x316c006877f0076 0x5c01f800d00f2 0x27e200bc00d0eea 0x2a8c0268163005a) (w 0x12600b8267005b 0x31bc059830b0251 0x13603d8f17052e 0x141c09480ef1645)))) (q (q (q (w 0x37f40538095031a 0x4ec08582e50482 0x99c08185f30212 0x1e6092804d0aa2) (w 0x542049c3550581 0x1d4026809300f2 0x2c1338363024a 0x5c01d807500ee)) (q (w 0x319474340498092 0x4fc0ba807b0a3a 0xe7203bc049002e 0x41c5e38205030e) (w 0x12400b803b00ee 0xd8c03580ca8093 0x5c01d800b04ce 0x274069406b8092))) (q (q (w 0x1ac02480171c46 0x2d400c4049807e 0x5c02480750276 0x9045c440178076) (w 0x134096813b19ea 0x127c2458937027e 0xec006811f0906 0x1843b94017802e)) (q (w 0x5c00cc267001a 0x2b407e8152802f 0xee133824b002e 0x3405d8039002d) (w 0x3601f800d18b6 0x3a01cc0e3002d 0x391c7158507025a 0x5c01c8db10af2))))))) (q (q (q (q (q (q (w 0x9403a800d0076 0x3c07880d8801f 0x34027800d002e 0x99c125803f002e) (w 0x1cc04d400d8032 0x5f474b89030262 0x9c6df86f11242 0x1ddc3bf828b00b6)) (q (w 0x127c3c28507001a 0x34019878d0f12 0x1d402280ae801f 0x254c49085270972) (w 0x174c37486f11302 0x16c3be40178a0e 0x1dec781801708da 0x1db43c4849f001e))) (q (q (w 0x7443c2878d0efe 0x3e145800d0066 0x660068033093d 0x960ab877103d5) (w 0x240c0ab8c4300a5 0x14fc3bb877f1d2e 0x16c0c180268073 0x199c490877f031e)) (q (w 0xe4012874d09be 0x3c00c853f06f6 0xcc3c687770516 0x340198c5b001a) (w 0x88c6c48162801f 0x35d201cc65f0656 0x15201dc1b30446 0x374a022c00f0516)))) (q (q (q (w 0x2ebc1ca4049801a 0x9bc1308e4f1c92 0x2014283839703b6 0x34404880f1026) (w 0x3c2f68049054e 0x38ea026ce79008a 0x197c3878981016e 0x205c40284df031e)) (q (w 0x2c48883911012 0x124145836f06c6 0x1162f6804d008a 0xeec26783170c19) (w 0xd0c6ba83ef007a 0x184425485f7005e 0x1ec44fc812d02c2 0x2a8c006805b073e))) (q (q (w 0xf600780450516 0xf6c046805b103d 0x209c4108383103a 0x12600688010f3a) (w 0x3cd45d780e51451 0x984399870f0a3a 0x203c063850703fa 0x241c01d832a809b)) (q (w 0x1bcc16b86690cb2 0x9c2368dbf15e6 0xee153828b00b6 0x98401d813b0579) (w 0x1d82027c2a70a0e 0x16b409686b51dca 0xf74007804500b6 0x134027803d109e))))) (q (q (q (q (w 0x40c0228049054e 0x136007803d0516 0x13e2a885110e31 0x216c39e8c6700d1) (w 0x14c5d789de80a7 0x16c42d8353009e 0x13443888491186 0x11401e8049054e)) (q (w 0x254c01c404d801e 0x2342a88baf01a2 0xec1ed805b004e 0x225442986cf0a3e) (w 0x204c43a87b70006 0x11402482a7009a 0x3c1458103007a 0x854075833e8007))) (q (q (w 0x324096813b02c6 0x28a201cc00d1042 0x90409d803b8102 0x1260068189036e) (w 0x24c40728f350a11 0x230c1a980530482 0x12443888751092 0x2c03a8039054e)) (q (w 0xf4022800d0006 0xe007828b0206 0xa2c007810312fd 0x260413240398006) (w 0x1c24048865f095a 0x4b45d787690e4a 0xd4c046846708d6 0xe402d80270156)))) (q (q (q (w 0x1efc006882f0a4a 0x21e442b83dd1116 0x11401e8899114e 0xc40b828b001e) (w 0x16c04180268073 0x26044d58921097e 0x2ea432f86650cce 0x4b43928769045a)) (q (w 0xe44f2897f175e 0xa2c08180450a4a 0x344178817001e 0xf442b83dd1132) (w 0xe600188a710f2 0xc01c812d0371 0x8ac001c00f001a 0xf7c3e589ce8073))) (q (q (w 0x2fd423680fb07a2 0x1e744138821103a 0x124a01ec00d1002 0x12a2026c46d01e6) (w 0xefc1c8891105fe 0x13e02d802706a6 0x285406085050a15 0x13c1e883d7121e)) (q (w 0x21c4424871906a6 0x22ec490804d10da 0x63c32f86671302 0xe401e82a709be) (w 0x16c013853f0a4a 0xe614580450006 0x1141bd82590681 0x34001853f0072)))))) (q (q (q (q (q (w 0x36e4093803a8073 0x6240db81770482 0x57c59981548077 0x40c01c897f0a3e) (w 0xc07a800f0516 0xe6006853a8007 0xb6007828b0059 0x81201ec0030071)) (q (w 0x21bc2bc8c8b020e 0xf41538bc71b62 0xb6001800f005a 0xe45e381030091) (w 0xc007828b005a 0x2e0a016c0031c56 0xf446aa866707b6 0xe7c096807f0552))) (q (q (w 0x9c40380c4808b 0x3c24180448093 0x16a022c03d0006 0xa2c024404d8906) (w 0xf440c804d054e 0x153405140498006 0xf44783851d0a92 0xacc037808d073a)) (q (w 0x21bc241804d004e 0x1242f487c30af2 0xc007828b008a 0x1160018bc7005a) (w 0xa2c01e81030075 0x114016800f001a 0x38aa007c003178e 0xa22001c00f0006)))) (q (q (q (w 0xcbc203870704ae 0x141c06d82e30c12 0x9412a400f8f12 0x16c103877b001e) (w 0x1e140018c5b093e 0x3401981d10eee 0x2c4207400f8516 0x13141038a6d000e)) (q (w 0x2c0748c5b0086 0x1ddc3c28003001e 0x44a003c00d0066 0x3e26183070816) (w 0x33c47683ab08a9 0x130c0b1824108ca 0x43423983aa804b 0x23fc012879e805b))) (q (q (w 0xdcc064802717ea 0x20ac6e9850700b6 0xa2c081800d104e 0x1a012c0070006) (w 0x30c1b1403b802a 0x424121808a807b 0x16c0138353017a 0x204c4028507007a)) (q (w 0xf6153828b101e 0x904234819b16ed 0x182417180da8087 0x2c440218d0b0432) (w 0x29b4261813b08ca 0xa2c01382a70206 0xec01e85ed00b6 0x1160038003004a))))) (q (q (q (q (w 0x105c4f18b6f0c09 0x78428f80371a16 0x11944a986b30086 0x29b4261865f0276) (w 0x11442789991aaa 0xf42f6805b004e 0x1c096828b0206 0x3c01d80250006)) (q (w 0xf44288400f8006 0x2a8c09a87b1073a 0xd4c01640258072 0xde02d8026805b) (w 0x814012886f005a 0xa2c6d881070a0e 0x9601c82a70906 0x254c0d484e90219))) (q (q (w 0x3554579865f127a 0x81401382ed08e6 0x94205805b025a 0xa9c241828b001a) (w 0xc00785790072 0x14841a4400f800e 0x14fc044892906f6 0x10fc5b789e2804b)) (q (w 0x128c09c86051e6a 0x10c5358d0b1cb2 0x13142618a6d0276 0x3c00a800b0206) (w 0x941458003000e 0x3c005828b06c6 0x9dc06b40158006 0xdec3048ec50952)))) (q (q (q (w 0x11a407f8d0b087e 0x4b42618a6d0162 0x4d402c4025801a 0xb4437403b825a) (w 0xa9c28382050076 0x15e401c8db1020e 0x5400780750006 0x1474050402d800e)) (q (w 0x16403184091e0e 0x2c2058a6b025a 0xb401c809d0206 0x3c00380030516) (w 0x16c0124007802a 0x1e340018e791c56 0xfc003800d0066 0x1dd40b983948007))) (q (q (w 0xc2f6800d012e 0x39240a68394800f 0x41958223045a 0x1dd41cb85e50eaa) (w 0x20040f38813100a 0x14944058809102e 0x1c2f6800d012e 0x127a003c28b0006)) (q (w 0x3e001800d012e 0x40200ac5bf0005 0x393c72d82cd01aa 0x79c24183b508d2) (w 0x1c00688171002 0x17b41458015004e 0x53c1208394800f 0x3c0068801072e)))))))) (q (q (q (q (q (w 0xa003c5ed000e 0x17b42418007044a 0x1c08f8002800f 0x1c2d98002800f) (w 0xc145824a8007 0xc15887728007 0x146a003c00d0066 0x19c3b9400f8006)) (q (w 0x52012c00d002b 0x3400c80158b6e 0x3400a80070006 0xc01240078006) (w 0xc08c40158562 0x3a012c0070033 0x5600a800f8132 0x5400782b10031))) (q (q (w 0x3401980ba801f 0x17040074015801e 0x3e01f80150032 0x64c2ef82550905) (w 0x3c001800d025a 0x94158803f000e 0x1e0fa889a8007 0x712006c2d50005)) (q (w 0xc566800f817e 0x18dc05b815c802b 0x2aa456286db17ea 0x20846e88e1d103a) (w 0x544158777105e 0x14e409b8391073e 0xdbc76c80f90a6e 0xa00cc003177a)))) (q (q (q (w 0x39bc6c240258292 0x2ef4114842b1986 0xfaa016c00301f2 0x13b44fc88bb0706) (w 0x6c40d9802f0446 0x141c6558f29021e 0x208441380c90d26 0x94320882b105e)) (q (w 0xc5de85250be6 0x27e40c84033801a 0xbc1118dd11d66 0x32ac794810f026e) (w 0x208441380c90a0e 0xcc016882b105e 0x660018bbd0032 0x1c4411183030d35))) (q (q (w 0x5e46c78d791206 0x2084413850701da 0x6413384fb105e 0xa7200cc003177a) (w 0xeb42ac85950b26 0x199446789ab199a 0x212479e85070cc6 0x214c42b87a31096)) (q (w 0xdbc76c85391b8a 0x2dc5e840338006 0x1b441a98981004e 0xe62838aa9158a) (w 0x9c11180b7056d 0x1e240f681151b0a 0xc18e8bbd0ff2 0x197c05b80dc8077))))) (q (q (q (q (w 0x259408a8f3d004e 0x374401c87ef0efe 0x21a201cc003063a 0x157405b86db051e) (w 0x129c1ee82230382 0x1ff43c688791b0a 0xe7c01d80330072 0x3b6429c85370722)) (q (w 0x2ef41b781371ba2 0xce0018019063a 0x1d8415380011e79 0x21f442788710003) (w 0xec01987f51132 0x17cc09b839f1ba2 0x14941b780f90a6e 0xc00c831d177a))) (q (q (w 0x4ac073819a8067 0x12741cf81610286 0x211a01cc003177a 0x1fac3bd811500b6) (w 0xc01c831d189e 0x2aec1a980368077 0x7b408a8864806f 0xc743fc805b0f12)) (q (w 0xd4c539403d8006 0xe4402d802708da 0xdc1ee85391d06 0x45401340378006) (w 0x1fbc3bf896500b6 0x2b7201fc003063a 0x6cc0138353033a 0x1e340288cab00b6)))) (q (q (q (w 0xf45de80370ffa 0x21f400040378006 0xfc01b87f51132 0x1a4c0d8803b007a) (w 0x17cc09b86411ba2 0xcc00c831d0a4a 0x1ffa000c00d0006 0xeb40bf8add0bf6)) (q (w 0x22ec4d58921084a 0x197c3328667117a 0x3744194803d007e 0xb8c0b581370446) (w 0x16c18f802705c2 0xe400080f90996 0x6418e8bbd0066 0x48c27d40018006))) (q (w 0xf743dc400d8006 0x88c0068871109e 0x35e41c8839f00ca 0x15c29b85391a82) (w 0x13ec5de836f1db2 0x415880030002 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150666053678559658142),(1,186),(2,129207717257351),(3,623991300930314549796964786208),(4,98967590600839),(5,1761313),(7,139100436193395),(8,128657893703713),(9,1139540463868788850),(10,1139516820812021875),(11,20106885910747251165514141654466363426),(13,1917106),(15,138554169819160),(17,132507057791153),(18,2072769),(19,14362787926),(20,8670834484396086411328),(22,1135039063264862322),(24,1695883),(26,710640149700285549333606301718),(28,129208052998326),(30,5030631863955578476504584993382432),(32,1058472918575620231),(35,106114953126023),(37,1917043),(45,1761394),(46,136351992373368),(47,123707273224246),(54,299607786041985620508739362830),(56,105563720744993),(62,98968060395688),(66,3210102802481504583711),(67,15772278918),(79,869293696142942354),(82,1135035758756839558),(84,12953460909),(88,139103993176178),(89,11342766215),(92,15705006227),(100,1058451475145834560),(102,8892389116998886039767),(111,1080987619453141136),(115,13892706439),(123,1139543212648317115),(124,1135039063265132731),(130,76473708734158226608013427),(134,12618117929805699014681),(136,129205166858375),(138,581888338956221946707763789855),(139,9298212961577371836588),(142,106114953126030),(143,1892466),(144,68009604453651418717520008),(149,129207784521915),(153,1085493966584332461),(158,1058472368484491409),(163,102815948218510),(165,132503433461929),(170,98967590600846),(172,132506923311291),(178,132506654687401),(179,127007485935751),(180,139103993176251),(181,12685107376),(182,932343540566245522),(184,132503232209073),(189,3209981194295308451871),(192,132506856202427),(194,864778000075456545),(197,127006546411689),(202,8670811968047418490895),(204,98416089710726),(205,124804368777350),(207,92918531571846),(208,95117554827398),(209,99515601338502),(211,2039922),(215,15100747921),(222,1139540460647653546),(223,138554170261582),(228,7600878292668978028559),(232,9150449851754554531870),(234,7084369466306188484638),(246,9150666030035837517881),(248,16913195123),(249,58492968992901483835211836577024311318),(251,9298212981920081043527),(257,16443162803),(260,1139535512979595432),(262,16979992749),(269,136904298930380),(270,80273610948623),(275,123709622419609),(276,12953542829),(284,1139539363686375538),(297,1013393482733314071),(301,102816485367922),(307,1581239),(308,129205167005838),(309,9150449851753615007760),(319,279806791481530298336880934944),(320,15503515783),(323,1917111),(331,12953460881),(342,4464359791307155300377),(344,1499250),(346,58034195383254618657267743),(347,2398328957551801262094),(364,842271545871089778),(373,124808731189362),(380,12323339334091253866566),(382,51512615428902368443526764086327394335),(383,15235440754),(399,15235178610),(402,888878731603387024313852297264),(429,134704335839346),(433,1117019165787865203),(438,139103993348269),(439,15436898419),(440,138551350943808),(443,8486322015906839584791),(455,63173790476715710720688274),(474,129206979240051),(477,1080969475833340048),(480,864753805920100416),(511,842273747646120104),(517,16175079577),(530,7261716728910819167369514036420638),(533,869297544567799922),(540,6936818044912748806259),(568,15705006261),(585,12987052816778589241376),(612,554652149554246349471216975904),(680,1080987069696835665),(681,1135039063399170220),(769,138554170409056),(781,3449143),(795,3547423),(820,3547457),(850,129206173704365),(852,711649014735487006),(859,15772303565),(883,1116972981198831736),(971,819735405792378934),(975,864771402066083904),(1005,11476811910),(1090,12282290311),(1118,3383583),(1142,1116998272919207993),(1153,1008911880251637793),(1170,3481935),(1187,2066283055127843823638),(1190,3449175),(1192,3247018808625517027350),(1200,9150593984536427307062),(1202,9150593972441799458873),(1216,3383631),(1219,2744607),(1232,2040035),(1268,113813212414094),(1274,15772434571),(1279,1139543212648317098),(1300,80273879416966),(1307,711654513233231905),(1341,4169319985712998899729),(1343,851278746468188298),(1346,128656954998988),(1356,2398346976348357255190),(1377,100949475365906288218857546),(1389,15906521293),(1390,1288077325875019807),(1412,16175079569),(1415,8892398124748231852202),(1430,680011),(1431,11879653521),(1436,106115490029721),(1452,963870386419859479),(1498,129207784546474),(1499,4169319983513975644177),(1502,15772115115),(1532,102816753819818),(1568,13577348635934797389872),(1575,9150512907648506642489),(1593,138554572169328),(1603,7140032177226189398194071995605024),(1621,11409866894),(1624,1116991675178483832),(1633,124806650757288),(1648,8486430102296889712670),(1649,127004197232670),(1651,1022419932166848682),(1655,11812552850),(1672,11409891470),(1692,132506923409578),(1696,129205166981262),(1700,138555110015096),(1712,138554170064950),(1724,11812552870),(1728,3209985700644520198175),(1729,93469830946951),(1730,12550799530),(1735,1058448727910523015),(1758,138554573144176),(1768,1008911880251736097),(1786,9298167906338033598497),(1789,138554169868318),(1809,16174817457),(1847,12953460905),(1857,129758144315579),(1859,9298240006262598221958),(1860,58034047809302028981575737),(1896,15772303499),(1900,129758144512187),(1921,8855364983771751915550),(1923,16174686353),(1924,16174686377),(1926,96723215973969593341706272),(1931,12953550993),(1940,11812552846),(1941,16174686381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456489 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4ac1b782b10071 0x2b0a006c003073e 0x20844138add130e 0x20743f3882b0eee) (w 0x1fac56e877a8033 0x6546c181548067 0xefc1e2855100ca 0x56a01bc003177a)) (q (w 0xdc1a98ce106ee 0x197c45e89810066 0x5ac0a182230652 0x3c17082e30602) (w 0x37442da80270032 0xdb409b8391002a 0xdbc07c89f50a6e 0xc0068001177a))) (q (q (w 0x42db8001034e 0x3e09b80028003 0xa00ac25b0005 0x2ef4001401985ee) (w 0xde16c80028067 0xa01cc1450005 0x504001403b8286 0x10e16f8002807f)) (q (w 0xa022c2db0005 0xb840014049825e 0x13e16e8002809b 0xa028ce830005) (w 0x2fe400140539a82 0x15e1ff800280ab 0xa02ccce70005 0x363c00140619b0a)))) (q (q (q (w 0x19e0a3800280c7 0xa034c4390005 0x564001406b837a 0x1ce76c800280df) (w 0xa03ac0f70005 0x8a4001407784d2 0x1ee0b4800280f3 0xa03fc2090005)) (q (w 0x11c4001408182d6 0x22621580028107 0xa045c0f90005 0x2e4001408d8222) (w 0x10602080028123 0xa02ec05d0005 0x60400140938266 0xe08a8002812b))) (q (q (w 0x12a04bcd1102a9 0x10c00d40998002 0x3ca204ec0010137 0xdc0738097041a) (w 0x26400080830036 0xd201bc031013a 0x2b74070801f08de 0x3c02d8027071e)) (q (w 0x27a41e68067082a 0x39c017802b012e 0x37ec00d80a502da 0x2440418d610c06) (w 0x2640008031006e 0x26402d402b813a 0x2b0c5968084805f 0x1aac0f9889906a6))))) (q (q (q (q (w 0x7b4627894d124a 0x36043188633117a 0x9fa018c0e115ba 0x1fdc4b0850706a6) (w 0x1fe43fe87f50fd6 0x11b400b4035804e 0x1e143c68f0303a2 0xc43c4876d0ef6)) (q (w 0x9c00d8251006a 0x5c4b284c8802f 0x69c013801b04a2 0x264000802f004a) (w 0xbe425440178056 0x2143198417124a 0x6fc6fd81f715ba 0x9c6b08dbd0c06))) (q (q (w 0x40158017005e 0xae0078070802f 0x9400785e71be9 0x5c000802b0022) (w 0x6a000c001050e 0xcc02540118066 0x460218010802f 0xdbc03a81f106c5)) (q (w 0x1fc4ff402f8002 0x1f9c56e87768063 0xd633486370652 0x1dfc4b280031041) (w 0xd435a8c870fde 0x3c24018805b004e 0x2041118e231e0e 0xe02682e3001e)))) (q (q (q (w 0x5405f817119dd 0x340178003006f 0x12c001c0110002 0x2cc01c819e805f) (w 0x2fc0b8807d1af2 0xc017801b002a 0xe00080930022 0x1bc017c00f1ba1)) (q (w 0x25401740438002 0xe00080030086 0x179443d800710b1 0x10c03a80611e0e) (w 0x26842da8033001a 0x12c0018001034e 0xa6a001c003034e 0x1540d1808d110a))) (q (q (w 0x15c02680310636 0xe401d80611e56 0x99c019814b001e 0x60018001050e) (w 0x6a001c03d1055 0x15408d4007808a 0x2017c033011a 0xbfc4fa4001807e)) (q (w 0x6bc13540319da2 0x11c00c8b38807b 0x1ffc17a83288087 0x15e3f3805f0ea6) (w 0x130202fc1050001 0x2c3c2b28363019a 0x1cc030805f0116 0x5c025836f0002)))))) (q (q (q (q (q (w 0x17e1dd831a802f 0x45a033c00d0135 0x5ec6b0407580f2 0x9440b681b31bf6) (w 0x9c11c8007009a 0x5c000803b00b6 0x2072033c00d00ce 0x23b454c89510782)) (q (w 0x1304232822716b2 0xd436d855d07a2 0x80c304407f804e 0x31043c64081809a) (w 0xd403f86db0f0a 0x4c29c808105c6 0x16c0588003004e 0x19c00b8001004a))) (q (q (w 0x4e01980610446 0x23b454c89470fcd 0x6cc010802f16b2 0xc6c1dd828300c6) (w 0x1f2017c2e30416 0x9aa031c13d165e 0xadc03fcc4f14f6 0x14403280c90722)) (q (w 0x5403e855300ee 0x57456e81c880a3 0x15c03f8d8080ef 0xe4403b88bd0cbe) (w 0x1adc03180510d4a 0x134128801505d6 0x22c1118033005e 0x5602d80270006)))) (q (q (q (w 0x1ddc3c785070649 0x1e143c6842503aa 0x16c0018027002a 0x22c743802d0996) (w 0xec03082230026 0x5c000800f0072 0xa2001c0670066 0x6cc32f80531e1a)) (q (w 0x94c0ad8947117a 0x8c039401391da 0x14a00ac03300c2 0x1f9a00ec01d0042) (w 0x4e47680131532 0x1e34670810d0e55 0x1a8c5ac80130ee6 0xb8c00e80350242))) (q (q (w 0x330c026808d0506 0x5402c831f0336 0x34e41118e231e12 0x19c01c803b00c2) (w 0x16c01380930066 0xe00b80010006 0x1d403080138136 0xc00b8089004a)) (q (w 0x2b6c54240158026 0x29fc304860b06b6 0x8600d8039001e 0x36045db803d003d) (w 0x36f46b081f7055a 0x9440138d49037e 0x540108007009a 0x19c001805b0026))))) (q (q (q (q (w 0x846fd8001002e 0x1e00b80670006 0x1c00980370035 0x23a001c003002e) (w 0x2a4044811d0012 0x18403882971cde 0x341b18031001e 0x1e01980030016)) (q (w 0x2e584840b0309 0xccc78b8043146d 0xec007804f0fb6 0x11404f83328027) (w 0xec00980890036 0xac00b80070006 0x86c26140038006 0x40258033176a))) (q (q (w 0xc0d3836f0006 0x3a2415b4003807e 0xad42db8cb1035e 0x1e7c514808f0446) (w 0x8740d081a3033e 0xec01c80610d52 0x40028267001e 0xa1c00680330006)) (q (w 0x1fba000c03f0006 0x59c043400385fa 0x1e7a002c0110002 0x94171802700da) (w 0x664743804d0b7e 0x1b9c10e87970d52 0xe401d80110002 0x1dfc0368820800f)))) (q (q (q (w 0x37c2a884930fde 0xb8c01380350d6a 0x1ec1dd80690b7e 0x1040308223004a) (w 0xa04655805d00ca 0x1400380010022 0x17c00c8046801b 0x29ec39340138416)) (q (w 0x562f28c7310b2 0x5400bcce30f1d 0xed42a985350722 0x16fc00980690356) (w 0x1840038041001a 0x140088001001e 0x1e400c8cc2800f 0x1e003804a801b))) (q (q (w 0x27fc29f806b1985 0x560478a288027 0x197c171832906e1 0x23b46c04019917a) (w 0x9e400180570242 0x321c00c804d04a2 0x22f430d865f0d56 0x5c02a80770c62)) (q (w 0x7400485bf004e 0x3cac0098015011a 0x1841118e231e0e 0x3c01d80391a72) (w 0x4008800702ca 0xcc2001c04b000a 0x1e40458059001a 0xac00080250316))))))) (q (w 0x1602580030022 0x252003c00b1205 0x124677400980de 0x2c0038dd11e0e) (w 0x4400180050012 0x42e08001023e 0x1f80010b66 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h59 h61 h77 h80 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1089 18),Z2053,Z3197⟩,⟨⟨Z340,Z4143,Z340,Z340⟩,(R u82 Z1329 82),Z2253,Z3668⟩,⟨Z561,Z1533,(R u123 Z2640 123),Z3881⟩,⟨Z792,(R u98 Z1829 98),Z2946,Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2091 109),Z3339⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1398,Z2272,Z3722⟩,⟨Z615,Z1623,Z2697,Z3914⟩,⟨(R u82 Z902 82),(R u109 Z1893 109),Z3001,Z3991⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,(R u98 Z2151 98),Z3495⟩,⟨(R u77 (R u65 Z450 65) 77),Z1432,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3787⟩,⟨(R u109 (R u77 Z660 77) 109),(R u34 (R Z1729 u2 2) 34),Z2782,Z3934⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),(R u127 (R u123 Z3062 123) 127),Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4118,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1280,(R u123 Z2216 123),Z3615⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z1789,Z2897,Z3955⟩,⟨(R u82 Z1009 82),Z2021,Z3117,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2057,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z344,Z4148,Z344,Z344⟩,Z1337,Z2257,Z3684⟩,⟨Z565,Z1538,Z2654,Z3899⟩,⟨Z796,(R u98 Z1839 98),(R u123 Z2954 123),Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,(R u109 Z2103 109),Z3437⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1403,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3756⟩,⟨(R u77 Z646 77),(R (R Z1630 u31 31) u64 64),(R u61 Z2708 61),Z3918⟩,⟨(R u82 Z909 82),Z1905,Z3012,Z3996⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4105,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,Z1226,(R u98 Z2163 98),Z3506⟩,⟨Z497,Z1438,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3800⟩,⟨Z671,(R u98 Z1739 98),Z2793,Z3938⟩,⟨Z970,(R Z2007 u119 119),Z3086,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z309,Z4122,Z309,Z309⟩,Z1287,Z2226,Z3619⟩,⟨Z542,Z1503,Z2604,Z3858⟩,⟨Z780,(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨Z1023,Z2034,(R u63 (R u61 Z3128 61) 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1121 82),Z2061,Z3318⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3697⟩,⟨Z594,Z1542,Z2671,Z3903⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2966,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,Z1211,(R u34 Z2119 34),Z3463⟩,⟨(R u1 Z426 1),Z1413,(R Z2354 u45 45),Z3762⟩,⟨(R u109 (R u77 Z651 77) 109),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3923⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R u127 (R u123 Z3045 123) 127),Z4006⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4109,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1235,(R (R Z2191 u47 47) u59 59),Z3561⟩,⟨Z518,Z1443,(R Z2537 u97 97),Z3826⟩,⟨(R u77 Z702 77),Z1751,Z2804,(R Z3943 u23 23)⟩,⟨(R u18 Z983 18),Z2011,(R (R Z3094 u59 59) u64 64),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z329,Z4135,Z329,Z329⟩,(R u18 Z1299 18),Z2231,Z3635⟩,⟨Z546,Z1514,(R (R Z2620 u55 55) u59 59),Z3863⟩,⟨Z784,(R u34 Z1801 34),Z2912,(R Z3963 u23 23)⟩,⟨Z1063,Z2042,(R u61 (R Z3149 u45 45) 61),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2067,Z3328⟩,⟨⟨Z395,Z4156,Z395,Z395⟩,Z1381,Z2268,Z3706⟩,⟨Z607,Z1551,Z2691,Z3909⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z2990,Z3985⟩⟩,⟨⟨⟨Z176,Z4088,Z176,Z176⟩,Z1215,(R u34 Z2131 34),Z3488⟩,⟨(R u65 Z441 65),Z1426,(R (R Z2456 u47 47) u64 64),Z3769⟩,⟨(R u77 Z656 77),(R u34 (R u1 Z1666 1) 34),Z2753,Z3928⟩,⟨Z948,(R u98 Z1944 98),(R u127 (R u123 Z3055 123) 127),Z4010⟩⟩,⟨⟨⟨Z262,Z4113,Z262,Z262⟩,Z1262,(R u123 Z2199 123),Z3579⟩,⟨Z525,(R (R Z1468 u13 13) u31 31),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z724,Z1770,(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨(R u82 Z999 82),Z2016,(R u123 Z3101 123),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z333,Z4139,Z333,Z333⟩,(R u82 Z1322 82),Z2242,Z3642⟩,⟨Z555,Z1528,(R u123 Z2629 123),Z3868⟩,⟨Z788,(R u34 Z1813 34),(R u61 Z2931 61),Z3967⟩,⟨Z1072,Z2046,(R u61 Z3184 61),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z2054,Z3221⟩,⟨⟨Z341,Z4144,Z341,Z341⟩,(R u82 Z1331 82),Z2254,Z3670⟩,⟨Z562,Z1534,(R Z2643 u119 119),Z3895⟩,⟨Z793,(R u98 Z1836 98),Z2948,Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u109 Z2096 109),Z3341⟩,⟨⟨(R Z404 u80 80),Z4161,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1399,Z2273,Z3724⟩,⟨(R Z616 u80 80),(R Z1627 u31 31),Z2699,Z3915⟩,⟨(R u82 Z903 82),Z1894,Z3003,Z3993⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,Z1223,(R u98 Z2152 98),Z3496⟩,⟨Z472,Z1433,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z3789⟩,⟨(R u109 (R u77 Z663 77) 109),(R u98 Z1735 98),Z2783,Z3935⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),(R u127 (R u123 Z3063 123) 127),Z4015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4119,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1282,(R Z2218 u111 111),Z3616⟩,⟨Z532,Z1500,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1790,Z2898,Z3956⟩,⟨(R u82 Z1010 82),Z2025,(R Z3123 u128 128),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2058,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z345,Z4149,Z345,Z345⟩,Z1341,Z2258,Z3686⟩,⟨Z588,Z1539,Z2656,(R Z3900 u23 23)⟩,⟨Z797,(R u98 Z1840 98),Z2958,Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u109 Z2109 109),Z3439⟩,⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1404,Z2342,Z3758⟩,⟨(R u77 Z647 77),(R (R Z1631 u31 31) u64 64),Z2732,Z3919⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3013,Z3999⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4106,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R Z2166 u110 110),Z3553⟩,⟨Z498,Z1439,Z2488,Z3813⟩,⟨Z690,(R u98 Z1740 98),Z2794,Z3939⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3091,(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z315,Z4123,Z315,Z315⟩,Z1288,Z2228,Z3620⟩,⟨Z543,Z1504,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z781,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨Z1051,Z2039,(R u63 (R u61 Z3135 61) 63),Z4038⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,Z1158,Z2062,Z3324⟩,⟨⟨Z363,Z4153,Z363,Z363⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3699⟩,⟨Z599,Z1545,Z2680,Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),Z1856,Z2968,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,Z1212,(R u34 Z2122 34),Z3464⟩,⟨(R u65 Z434 65),Z1421,Z2435,Z3763⟩,⟨(R u77 Z652 77),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z917,(R u98 Z1932 98),(R u127 (R u123 Z3049 123) 127),Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,(R (R Z2193 u47 47) u59 59),Z3572⟩,⟨Z519,Z1444,(R Z2538 u97 97),Z3828⟩,⟨(R u77 Z703 77),Z1763,Z2805,Z3944⟩,⟨(R u18 Z985 18),Z2013,(R (R Z3096 u59 59) u64 64),(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z330,Z4136,Z330,Z330⟩,(R u18 Z1303 18),Z2233,Z3637⟩,⟨Z547,Z1515,Z2623,Z3864⟩,⟨Z785,(R u34 Z1802 34),(R u61 Z2918 61),Z3964⟩,⟨Z1064,Z2043,Z3177,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4065,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1178 u119 119),Z2068,Z3333⟩,⟨⟨(R Z400 u80 80),Z4157,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1388 u95 95),Z2269,Z3716⟩,⟨(R Z612 u80 80),Z1552,Z2692,Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1886 109),Z2992,Z3986⟩⟩,⟨⟨⟨Z177,Z4091,Z177,Z177⟩,Z1216,(R u34 Z2134 34),Z3489⟩,⟨(R u77 (R u65 Z443 65) 77),Z1427,(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R u109 (R u77 Z657 77) 109),(R u34 (R u1 Z1668 1) 34),Z2755,Z3929⟩,⟨Z949,(R u98 Z1950 98),(R u127 (R u123 Z3056 123) 127),Z4011⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1268,(R u123 Z2206 123),Z3596⟩,⟨Z528,(R u77 Z1479 77),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),Z1777,(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R u82 Z1000 82),Z2017,(R u123 Z3107 123),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,(R u82 Z1323 82),Z2247,Z3649⟩,⟨Z556,Z1529,(R u123 Z2634 123),Z3869⟩,⟨Z789,(R u98 Z1826 98),(R u123 Z2940 123),Z3969⟩,⟨Z1074,Z2047,(R u61 Z3185 61),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2055,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z342,Z4146,Z342,Z342⟩,(R u82 Z1332 82),Z2255,Z3680⟩,⟨Z563,Z1535,Z2647,Z3896⟩,⟨Z794,(R u98 Z1837 98),(R u123 Z2952 123),Z3975⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1196,(R u109 Z2097 109),Z3420⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1400,Z2274,Z3726⟩,⟨(R Z617 u80 80),(R (R Z1628 u31 31) u64 64),Z2700,Z3916⟩,⟨(R u82 Z906 82),(R u109 Z1898 109),Z3004,Z3994⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4101,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R u98 Z2157 98),Z3500⟩,⟨(R Z483 u2 2),Z1436,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z3791⟩,⟨(R u109 (R u77 Z664 77) 109),(R u98 Z1736 98),Z2787,Z3936⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),(R u123 Z3068 123),Z4016⟩⟩,⟨⟨⟨Z300,Z4120,Z300,Z300⟩,Z1285,Z2223,Z3617⟩,⟨Z539,Z1501,(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z778,Z1791,Z2901,Z3957⟩,⟨(R u82 Z1011 82),Z2028,(R u63 (R u61 Z3125 61) 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),Z2059,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z346,Z4150,Z346,Z346⟩,Z1349,Z2259,Z3688⟩,⟨Z590,Z1540,Z2664,Z3901⟩,⟨Z830,(R u98 Z1841 98),(R Z2963 u125 125),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,(R Z2114 u97 97),Z3452⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1407,Z2344,Z3760⟩,⟨(R u109 (R u77 Z648 77) 109),(R (R Z1653 u80 80) u95 95),Z2736,Z3921⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z3015,Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4107,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,Z2170,Z3559⟩,⟨(R Z510 u66 66),Z1440,Z2513,Z3817⟩,⟨(R Z692 u13 13),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z3940⟩,⟨(R u18 Z973 18),(R (R Z2009 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z318,Z4133,Z318,Z318⟩,(R u18 Z1293 18),Z2229,Z3632⟩,⟨Z544,Z1510,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z782,Z1799,(R (R Z2909 u119 119) u128 128),Z3961⟩,⟨Z1053,Z2040,(R u63 (R u61 Z3137 61) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2063,Z3325⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3703⟩,⟨Z601,Z1546,Z2681,Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),Z2969,Z3983⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1213,(R u34 Z2125 34),Z3465⟩,⟨(R u77 (R u65 Z437 65) 77),Z1423,Z2446,Z3764⟩,⟨(R u109 (R u77 Z653 77) 109),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3925⟩,⟨Z926,(R u98 Z1937 98),(R u127 (R u123 Z3050 123) 127),Z4008⟩⟩,⟨⟨⟨Z255,Z4111,Z255,Z255⟩,Z1248,(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨Z522,Z1447,(R Z2539 u97 97),Z3829⟩,⟨(R u77 Z705 77),Z1764,Z2859,Z3945⟩,⟨(R u82 Z997 82),Z2014,(R u123 Z3099 123),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z331,Z4137,Z331,Z331⟩,(R u82 Z1316 82),Z2235,Z3639⟩,⟨Z550,Z1516,Z2624,Z3865⟩,⟨Z786,(R u34 Z1803 34),(R u61 Z2919 61),Z3965⟩,⟨Z1065,Z2044,(R u61 Z3182 61),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4067,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1179 u95 95) u119 119),Z2080,Z3335⟩,⟨⟨(R Z401 u80 80),Z4158,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1394,Z2270,Z3719⟩,⟨(R Z613 u80 80),Z1606,Z2693,Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1887 109),Z2997,Z3987⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1217,(R u34 Z2137 34),Z3491⟩,⟨(R u65 Z447 65),Z1428,(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨(R u77 Z658 77),(R u34 (R u1 Z1669 1) 34),Z2778,Z3931⟩,⟨Z950,Z1958,(R u127 (R u123 Z3057 123) 127),Z4012⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,Z1273,(R u123 Z2210 123),Z3613⟩,⟨Z529,(R u77 Z1481 77),(R u34 (R u18 Z2561 18) 34),Z3842⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),Z1779,(R (R Z2883 u55 55) u64 64),Z3952⟩,⟨(R u82 Z1007 82),Z2019,Z3111,(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z335,Z4141,Z335,Z335⟩,(R u82 Z1325 82),Z2250,Z3651⟩,⟨Z557,Z1530,(R u123 Z2635 123),Z3872⟩,⟨Z790,(R u98 Z1827 98),(R u123 Z2941 123),Z3970⟩,⟨Z1075,Z2051,(R u61 Z3187 61),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2056,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,(R u82 Z1334 82),Z2256,Z3683⟩,⟨Z564,Z1536,Z2652,Z3897⟩,⟨Z795,(R u98 Z1838 98),(R u123 Z2953 123),Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u109 Z2102 109),Z3434⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1401,(R u109 (R u77 Z2320 77) 109),Z3745⟩,⟨(R u77 Z645 77),(R (R Z1629 u31 31) u64 64),(R u61 Z2705 61),Z3917⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),Z3010,Z3995⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4103,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1225,(R u98 Z2158 98),Z3505⟩,⟨Z486,Z1437,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3792⟩,⟨(R u77 Z665 77),(R u98 Z1737 98),Z2788,Z3937⟩,⟨Z967,(R (R Z2005 u111 111) u119 119),Z3071,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z302,Z4121,Z302,Z302⟩,Z1286,Z2224,Z3618⟩,⟨Z541,Z1502,Z2594,Z3854⟩,⟨Z779,(R Z1794 u97 97),Z2904,Z3958⟩,⟨(R u82 Z1012 82),Z2031,(R u63 (R u61 Z3126 61) 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),Z2060,Z3317⟩,⟨⟨Z348,Z4151,Z348,Z348⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3690⟩,⟨Z593,Z1541,Z2665,Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2965,Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1210,Z2117,Z3460⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1412,Z2345,Z3761⟩,⟨(R u77 Z650 77),(R (R Z1654 u95 95) u128 128),Z2745,(R Z3922 u23 23)⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z3017,Z4005⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4108,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1234,Z2179,Z3560⟩,⟨Z512,Z1442,Z2525,Z3823⟩,⟨(R Z695 u13 13),Z1746,Z2802,Z3942⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z328,Z4134,Z328,Z328⟩,(R u18 Z1297 18),Z2230,Z3633⟩,⟨Z545,Z1512,(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨Z783,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3962⟩,⟨Z1058,Z2041,(R u63 (R u61 Z3139 61) 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z2064,Z3327⟩,⟨⟨Z385,Z4155,Z385,Z385⟩,(R u123 Z1371 123),Z2267,Z3704⟩,⟨Z605,Z1547,Z2690,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1880 109),Z2977,Z3984⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,Z1214,(R u34 Z2128 34),Z3467⟩,⟨(R u65 Z440 65),Z1425,Z2448,Z3765⟩,⟨(R u109 (R u77 Z654 77) 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨(R Z940 u23 23),(R u98 Z1943 98),(R u127 (R u123 Z3051 123) 127),Z4009⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z1260,(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨Z524,(R u61 Z1454 61),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R (R Z723 u80 80) u110 110),Z1769,Z2878,Z3946⟩,⟨(R u82 Z998 82),Z2015,(R u123 Z3100 123),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z332,Z4138,Z332,Z332⟩,(R u82 Z1319 82),Z2240,Z3641⟩,⟨Z551,Z1527,(R u123 Z2628 123),Z3866⟩,⟨Z787,(R u34 Z1811 34),(R u61 Z2929 61),Z3966⟩,⟨Z1070,Z2045,(R u61 Z3183 61),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2089 u45 45),Z3337⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1395,Z2271,Z3721⟩,⟨(R Z614 u80 80),Z1617,Z2696,Z3913⟩,⟨(R u82 Z901 82),(R u109 Z1892 109),Z2998,Z3988⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,Z1218,(R u98 Z2145 98),Z3493⟩,⟨(R u77 (R u65 Z449 65) 77),Z1429,(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨(R u109 (R u77 Z659 77) 109),(R u34 Z1723 34),Z2781,Z3933⟩,⟨Z951,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3061 123) 127),Z4013⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,Z1274,(R u123 Z2212 123),Z3614⟩,⟨Z530,(R u77 Z1490 77),(R u98 (R u82 Z2577 82) 98),Z3843⟩,⟨(R (R Z749 u31 31) u47 47),Z1781,(R (R Z2884 u55 55) u64 64),Z3954⟩,⟨(R u82 Z1008 82),Z2020,Z3112,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z336,Z4142,Z336,Z336⟩,(R u82 Z1328 82),Z2252,Z3661⟩,⟨Z559,Z1532,Z2636,Z3875⟩,⟨Z791,(R u98 Z1828 98),(R u123 Z2942 123),Z3972⟩,⟨(R u18 Z1087 18),Z2052,Z3195,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
