import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 136902151184537) (lf 1035953273856082082) (lf 3408255)) (node (lf 954862087250813074) (lf 5436416071) (lf 1974385) (lf 2064540)) (node (lf 1482921) (lf 63228026200147) (lf 16980476124) (lf 133053121708086)) (node (lf 132504104607919) (lf 123709622509721) (lf 3227973) (lf 2064590))) (node (node (lf 4765048839) (lf 4362592315) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 12282159251) (lf 120410416455883) (lf 64329148424243) (lf 14362632278)) (node (lf 100617059360903) (lf 8929206032956583854226) (lf 3219847) (lf 136351925076026)) (node (lf 133602945179827) (lf 121510733439179) (lf 3375457) (lf 131956025983066))) (node (node (lf 111062084075659) (lf 811075) (lf 136905372803303) (lf 10201096216)) (node (lf 1237135) (lf 15906513101) (lf 136905641320661) (lf 2064419)) (node (lf 58827831894059) (lf 12617996333166656897094) (lf 3227941) (lf 1687619)) (node (lf 1499191) (lf 121510733389981) (lf 3359083) (lf 16107044965))) (node (node (lf 7600842263877932630150) (lf 1630279) (lf 62129722712141) (lf 12215091254)) (node (lf 15101075613) (lf 62128917192721) (lf 13872528070710125199416) (lf 133052584837166)) (node (lf 11142112670088899641358) (lf 53332287348809) (lf 3359031) (lf 16241279043)) (node (lf 66524816023607) (lf 53332555800657) (lf 3473779) (lf 133057014022256)))) (node (node (node (lf 1597575) (lf 9150449853405299277976) (lf 893029) (lf 3539327)) (node (lf 30238247673875) (lf 7047094345) (lf 62129454063665) (lf 12215148598)) (node (lf 1876149) (lf 63228026183699) (lf 1056831) (lf 12482797626)) (node (lf 132503030800529) (lf 136904298930389) (lf 3211591) (lf 15369683030))) (node (node (lf 11208351879) (lf 4228341807) (lf 15638257831) (lf 126453501706256)) (node (lf 14429642887) (lf 927853687049044106) (lf 1666395090623021106) (lf 1335397)) (node (lf 8486285992611741450374) (lf 7852466261) (lf 3326211) (lf 13825998912)) (node (lf 133603213631667) (lf 14765744330) (lf 3514795) (lf 15033213024))) (node (node (lf 9731956875) (lf 1859779) (lf 136905372803241) (lf 119856968712216)) (node (lf 1581213) (lf 14027448519) (lf 139104933028053) (lf 105564793733166)) (node (lf 102816082649227) (lf 12617996332616565440534) (lf 3162407) (lf 14630469699)) (node (lf 11437260579116744491030) (lf 139103322218701) (lf 3506539) (lf 16643981413))) (node (node (lf 188435) (lf 12027736542807803314182) (lf 139104396091565) (lf 1597596)) (node (lf 352291) (lf 114912858284177) (lf 136905641238713) (lf 105565330604086)) (node (lf 11745452175) (lf 66526426882073) (lf 3506487) (lf 2064451)) (node (lf 136901614297269) (lf 12987084341976450695248) (lf 3309941) (lf 16913416306)))) (node (node (node (lf 1335443) (lf 3959840811) (lf 1941733) (lf 10939924496)) (node (lf 47832446984199) (lf 14564335817) (lf 13577380161131920359472) (lf 12886237248)) (node (lf 56628540203047) (lf 118211795902611) (lf 8658034785) (lf 119859250413626)) (node (lf 32439284424723) (lf 136903761928345) (lf 3342675) (lf 133055269191766))) (node (node (lf 13356032135) (lf 4362543153) (lf 1908841) (lf 136349106503696)) (node (lf 1253401) (lf 7315497035) (lf 134156727894194) (lf 868387)) (node (lf 11342766217) (lf 16443416787) (lf 3514795) (lf 12885729344)) (node (lf 8929043885775664726162) (lf 53332555817037) (lf 3359079) (lf 131956428636256))) (node (node (lf 11745239183) (lf 1679555) (lf 9150666052578913616040) (lf 10201415704)) (node (lf 1843353) (lf 13893165199) (lf 9298262528114529304756) (lf 117659421818926)) (node (lf 837765199679471754) (lf 118761685926086) (lf 3359023) (lf 1597541)) (node (lf 100617327796375) (lf 139103053652125) (lf 3285391) (lf 131956831289446))) (node (node (lf 679955) (lf 127008023109831) (lf 1135037413527748780) (lf 15033663584)) (node (lf 1400995) (lf 132505178579089) (lf 136905574121656) (lf 117659958689846)) (node (lf 35737416622097) (lf 66526963769417) (lf 3350935) (lf 15034073184)) (node (lf 101717107875993) (lf 15101305049) (lf 3424633) (lf 101717107875993)))) (node (node (node (lf 2617368583) (lf 1532074) (lf 56631493189671) (lf 105562780467216)) (node (lf 12282175639) (lf 8560262142083443769480) (lf 16175145169) (lf 1597603)) (node (lf 10847144912192639614982) (lf 133605092909203) (lf 8657838145) (lf 126456320278586)) (node (lf 11289668611578869858322) (lf 1794139) (lf 3473755) (lf 14630559834))) (node (node (lf 900812294652502150) (lf 1597507) (lf 66528037642313) (lf 95667712540696)) (node (lf 14564139161) (lf 14027432139) (lf 66528306159701) (lf 16241279011)) (node (lf 12416524425) (lf 16443482325) (lf 3293455) (lf 131954281152576)) (node (lf 16443154611) (lf 139103322218715) (lf 3539303) (lf 15435874405))) (node (node (lf 113811198697611) (lf 1876169) (lf 1630362445917470762) (lf 16912678936)) (node (lf 12953297049) (lf 62127843418129) (lf 66528306077753) (lf 15369355310)) (node (lf 129754184655018) (lf 118211594469526) (lf 3506479) (lf 868419)) (node (lf 101167352037526) (lf 6510338139) (lf 3506545) (lf 16107044970))) (node (node (lf 12013723795) (lf 8486430125394151096454) (lf 1892559) (lf 1278058)) (node (lf 1384611) (lf 8855446076609772716176) (lf 139104664527069) (lf 15369420854)) (node (lf 106114751783085) (lf 136903762043093) (lf 3522881) (lf 1687658)) (node (lf 136902151184565) (lf 1859683) (lf 3219847) (lf 136902151184565))))) (node (node (node (node (lf 1138823) (lf 136901614182553) (lf 1089996469384528034) (lf 3441023)) (node (lf 954862087519248530) (lf 5973286983) (lf 70926084186217) (lf 11677319203)) (node (lf 1876137) (lf 63228026216531) (lf 139104597410012) (lf 136351656640566)) (node (lf 132504104607917) (lf 136903762043081) (lf 3293509) (lf 119861129461846))) (node (node (lf 9597689991) (lf 4362592311) (lf 15638257891) (lf 119856431841296)) (node (lf 14429642899) (lf 113813212455051) (lf 1666395641519816786) (lf 14631067738)) (node (lf 127005875364007) (lf 8929206034056095482002) (lf 3252619) (lf 16912957498)) (node (lf 102816485367955) (lf 120960977617098) (lf 3440993) (lf 133055537627226))) (node (node (lf 1171471) (lf 1630403) (lf 136904835915977) (lf 13087473688)) (node (lf 1228942) (lf 15906611405) (lf 136905641320629) (lf 2064547)) (node (lf 1342130966965346338) (lf 12617996333166656897046) (lf 3260709) (lf 1687747)) (node (lf 11437260579666835947558) (lf 139103053766813) (lf 3391851) (lf 16108003440))) (node (node (lf 10035389090457605750792) (lf 56630687899719) (lf 1639370194860933196) (lf 12483526714)) (node (lf 1008911880117485712) (lf 123709085573325) (lf 13872528070710125068344) (lf 136351119769646)) (node (lf 11142112669538808283150) (lf 66526963769431) (lf 3408183) (lf 16241942642)) (node (lf 66524279136281) (lf 106390194929471084095537232) (lf 3506547) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 1531963) (lf 958565) (lf 83572547584016)) (node (lf 30238247673863) (lf 14027399367) (lf 13577380161132188991568) (lf 12482723875)) (node (lf 1026919682631073954) (lf 102157552558725185994768402) (lf 778303) (lf 13087752250)) (node (lf 7084346957107568115856) (lf 136903762026649) (lf 3342663) (lf 126458199326806))) (node (node (lf 13355835527) (lf 4228309039) (lf 15504007335) (lf 9664544784)) (node (lf 14429905047) (lf 981896882577490058) (lf 134706483716275) (lf 1876131)) (node (lf 8486322024707295297670) (lf 7852499029) (lf 3350935) (lf 117660629778496)) (node (lf 133602945163411) (lf 14698561738) (lf 3539297) (lf 15369764960))) (node (node (lf 113809185431691) (lf 598083) (lf 136904835670185) (lf 123155503644696)) (node (lf 1843357) (lf 13893198023) (lf 139104933028021) (lf 11677491246)) (node (lf 837765199746654370) (lf 119311441748119) (lf 3211559) (lf 14631329882)) (node (lf 101717107957927) (lf 123709890863261) (lf 3539307) (lf 16644874360))) (node (node (lf 3422740499) (lf 118211393167559) (lf 139104127393965) (lf 1687708)) (node (lf 417827) (lf 132506252353743) (lf 136905641107641) (lf 12214362166)) (node (lf 11745419407) (lf 66526963769429) (lf 3522871) (lf 2064579)) (node (lf 106115288719529) (lf 12987084341976450662480) (lf 3342709) (lf 16913465464)))) (node (node (node (lf 1597587) (lf 12550815914) (lf 2007269) (lf 95667175669776)) (node (lf 10268893331) (lf 15638077641) (lf 16175177961) (lf 548899)) (node (lf 56628003266567) (lf 133605361361107) (lf 8658034753) (lf 123157785346106)) (node (lf 63225878470707) (lf 8265118743802991411352) (lf 3359063) (lf 136353804124246))) (node (node (lf 1122313) (lf 11806492703664705568816) (lf 66528037642343) (lf 16912613392)) (node (lf 48932092846103) (lf 6241787981) (lf 134156727763122) (lf 1335402)) (node (lf 15637749927) (lf 14832836821) (lf 3547567) (lf 15369502784)) (node (lf 8929061900174174208146) (lf 1567303803656110156) (lf 3408231) (lf 133055940280416))) (node (node (lf 13892722831) (lf 1745091) (lf 59930565173323) (lf 131951596797976)) (node (lf 1581201) (lf 936862535504150670) (lf 9298276040562678857908) (lf 119858445107246)) (node (lf 11879686315) (lf 118761685926038) (lf 3408175) (lf 1876163)) (node (lf 828762948696850582) (lf 8265136760400524181660) (lf 3375473) (lf 133056342933606))) (node (node (lf 5570453523) (lf 118211393151111) (lf 1974503) (lf 1278053)) (node (lf 1466531) (lf 132506252353737) (lf 136905573990584) (lf 119858981978166)) (node (lf 62126769446959) (lf 53332287234073) (lf 3375425) (lf 1687653)) (node (lf 136901614297257) (lf 15101305041) (lf 3449251) (lf 136901614297257)))) (node (node (node (lf 4764852231) (lf 12550815914) (lf 1612345848116297798) (lf 9664225296)) (node (lf 14429659287) (lf 1663051) (lf 16175145137) (lf 1687587)) (node (lf 100617059377319) (lf 133605361344659) (lf 3162371) (lf 12483117114)) (node (lf 11289920815357025861650) (lf 6241869907) (lf 3490139) (lf 15369715802))) (node (node (lf 11476787339) (lf 581699) (lf 13282160193960349040712) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 14832738507) (lf 1675403390463279188) (lf 16241680498)) (node (lf 15637881001) (lf 16443416725) (lf 3490065) (lf 133053792796736)) (node (lf 12416622741) (lf 139103053766869) (lf 3211625) (lf 15436914790))) (node (node (lf 11745222791) (lf 1745101) (lf 1630362445917274154) (lf 1277987)) (node (lf 15100780697) (lf 62128917192777) (lf 66528305946681) (lf 126455514972206)) (node (lf 1433647) (lf 1777753) (lf 3522863) (lf 1597546)) (node (lf 100617260679318) (lf 6510338135) (lf 3359091) (lf 16241279082))) (node (node (lf 14161207443) (lf 8486466154191170060422) (lf 1892527) (lf 16107405424)) (node (lf 1417379) (lf 1728595) (lf 139104597410012) (lf 126456051843126)) (node (lf 132503030849709) (lf 119311441764505) (lf 3547567) (lf 16107815024)) (node (lf 136901614280857) (lf 63229100089443) (lf 3416479) (lf 136901614280857))))) (node (node (node (node (lf 1204359) (lf 7084382990303170461848) (lf 827491) (lf 3473791)) (node (lf 954862087519273109) (lf 7047028807) (lf 62129722695761) (lf 11678277678)) (node (lf 1482925) (lf 50033618214931) (lf 139104597410012) (lf 16912924726)) (node (lf 132503030833297) (lf 119311441666201) (lf 3342661) (lf 123159664394326))) (node (node (lf 10134560903) (lf 4362592303) (lf 128108608643271) (lf 123154966773776)) (node (lf 118209782145171) (lf 120410282221707) (lf 1666395641519816754) (lf 15033172003)) (node (lf 127005875298439) (lf 7852433491) (lf 3285391) (lf 12885450816)) (node (lf 133603213615283) (lf 120960977617098) (lf 3473761) (lf 136354072559706))) (node (node (lf 25839664226311) (lf 1663171) (lf 136904835915945) (lf 13825671192)) (node (lf 1286297) (lf 14027448523) (lf 139104664576213) (lf 100067235512366)) (node (lf 102816082665643) (lf 12617969311018801217558) (lf 3309861) (lf 14362001475)) (node (lf 11437260579666835947542) (lf 139103322218709) (lf 3441003) (lf 16241279077))) (node (node (lf 936845489248256136) (lf 56630687883271) (lf 1639371844329701452) (lf 12886179904)) (node (lf 1335331) (lf 114912858316945) (lf 13872528070709319761976) (lf 16912859182)) (node (lf 11879702695) (lf 53332287348761) (lf 3424567) (lf 16643981379)) (node (lf 66524816023577) (lf 12986944728738600517712) (lf 3539315) (lf 16913399920)))) (node (node (node (lf 1335435) (lf 3959840811) (lf 1876195) (lf 10470162448)) (node (lf 47832447000599) (lf 14564270279) (lf 13577380161132188991536) (lf 12483584058)) (node (lf 1368103) (lf 120410953392339) (lf 210015311609918) (lf 13825949754)) (node (lf 8855234388183685070992) (lf 136904298930377) (lf 3162443) (lf 14362165334))) (node (node (lf 11208417415) (lf 11732417495893935570990) (lf 15503777959) (lf 131951059927056)) (node (lf 118209782145159) (lf 1679437) (lf 134706483585203) (lf 15435874339)) (node (lf 11879653543) (lf 14564368595) (lf 3449251) (lf 119859653066816)) (node (lf 133603213598867) (lf 1810525) (lf 3162467) (lf 126458870415456))) (node (node (lf 9731956871) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 1253521) (lf 113813078204559) (lf 9298276040563618513076) (lf 13087653934)) (node (lf 783720904639398026) (lf 119311441649815) (lf 3162411) (lf 15033172035)) (node (lf 101717107957911) (lf 139103322218653) (lf 3244397) (lf 2064613))) (node (node (lf 5570224147) (lf 127008023060679) (lf 1135039063399366860) (lf 14362574934)) (node (lf 811043) (lf 123709085573265) (lf 136904835801273) (lf 13087719478)) (node (lf 792729753094504590) (lf 53332287332377) (lf 3244349) (lf 14362984534)) (node (lf 106115288719513) (lf 12987084341976316444752) (lf 3252619) (lf 106115288719513)))) (node (node (node (lf 873787397950750854) (lf 12550815914) (lf 1892455) (lf 100065222246416)) (node (lf 100615582834835) (lf 15638143177) (lf 16175177937) (lf 1597475)) (node (lf 56628540137479) (lf 133605361377491) (lf 8657969249) (lf 12483076154)) (node (lf 63225610002451) (lf 9150562459341049888920) (lf 3424599) (lf 16913186902))) (node (node (lf 13745036271623) (lf 12953526449) (lf 62129454243913) (lf 10470227992)) (node (lf 12416393367) (lf 7315529805) (lf 133605831098546) (lf 16107044899)) (node (lf 12416589993) (lf 16443449557) (lf 3383707) (lf 126456722931776)) (node (lf 12416622771) (lf 123709890978005) (lf 3424615) (lf 136354475212896))) (node (node (lf 11745222795) (lf 1679561) (lf 59930565173291) (lf 133051108442136)) (node (lf 1843345) (lf 1712209) (lf 2039929) (lf 123156980039726)) (node (lf 15906218155) (lf 972895731106496662) (lf 3440943) (lf 15435874371)) (node (lf 101167352135846) (lf 9298154428528259072156) (lf 3457393) (lf 136354877866086))) (node (node (lf 12013707411) (lf 127008023044231) (lf 1974479) (lf 1876124)) (node (lf 1859747) (lf 132505178546321) (lf 1121530463204868280) (lf 123157516910646)) (node (lf 62125695688721) (lf 66526963769369) (lf 3440961) (lf 1876174)) (node (lf 136901614297241) (lf 15101272273) (lf 3506553) (lf 136901614297241)))) (node (node (node (lf 2617434119) (lf 12550815914) (lf 1612345848116297766) (lf 13087408144)) (node (lf 100615582834823) (lf 58829979623499) (lf 1085497268139327664) (lf 1687715)) (node (lf 100616656707719) (lf 8043744303020015894674) (lf 3187075) (lf 131953878499386)) (node (lf 102816619602099) (lf 6241869899) (lf 3244381) (lf 126458467762266))) (node (node (lf 13624270987) (lf 614467) (lf 13282196222757368004680) (lf 102264782405656)) (node (lf 6107389971) (lf 15906480331) (lf 1675405039932047444) (lf 16643981347)) (node (lf 15637749897) (lf 1761367) (lf 3178789) (lf 136352327729216)) (node (lf 16443187381) (lf 121510733455517) (lf 3309929) (lf 868453))) (node (node (lf 13892706439) (lf 1876181) (lf 1630361895557480490) (lf 1335452)) (node (lf 12953297041) (lf 53331750363153) (lf 66527500640313) (lf 11677810734)) (node (lf 11142112670088899674150) (lf 53332287348821) (lf 3162419) (lf 16107044931)) (node (lf 1515577) (lf 6376087639) (lf 3391859) (lf 16643981418))) (node (node (lf 14161436819) (lf 8486466157489704943750) (lf 1695919) (lf 16241623154)) (node (lf 1482915) (lf 50033618231379) (lf 16980541676) (lf 12214681654)) (node (lf 106114751783081) (lf 123709622509769) (lf 3178821) (lf 16242032754)) (node (lf 106115288604825) (lf 106993846205060452603936802) (lf 3359103) (lf 106115288604825))))) (node (node (node (node (lf 1335431) (lf 9150418326558640242840) (lf 860261) (lf 3506559)) (node (lf 1237015) (lf 5973352521) (lf 62129722695729) (lf 12214255651)) (node (lf 1876141) (lf 63227757748243) (lf 1056863) (lf 105565599039546)) (node (lf 132504104607913) (lf 136903762043033) (lf 3162439) (lf 14362124374))) (node (node (lf 10134610055) (lf 4228341815) (lf 15638257863) (lf 9664503824)) (node (lf 12282159239) (lf 120410416439435) (lf 1666395641519685682) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 6241853525) (lf 3293443) (lf 13087801408)) (node (lf 102816619585683) (lf 14765744338) (lf 3490145) (lf 16913219674))) (node (node (lf 148435143614470) (lf 1728707) (lf 136905372803273) (lf 117657945423896)) (node (lf 1286289) (lf 114912858300559) (lf 139104664576181) (lf 102266258800686)) (node (lf 102815948431499) (lf 12617996333166656798742) (lf 3326245) (lf 14362894422)) (node (lf 11437260579666835849238) (lf 123709890928797) (lf 3457387) (lf 16242221170))) (node (node (lf 1204243) (lf 12027664485213765386246) (lf 139104396091597) (lf 1278019)) (node (lf 319523) (lf 123709085573321) (lf 136905641238745) (lf 102266795671606)) (node (lf 96218744414351) (lf 48934106505241) (lf 3473719) (lf 16644595832)) (node (lf 106115288719541) (lf 12987084341976450695256) (lf 3277173) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 483371) (lf 1908965) (lf 9663963152)) (node (lf 47832446984211) (lf 15638012103) (lf 13577380161132188794928) (lf 12885426211)) (node (lf 30239724199943) (lf 133605092925651) (lf 8658034801) (lf 117660227125306)) (node (lf 1466419) (lf 136904298930329) (lf 3244363) (lf 131955757547606))) (node (node (lf 13355901063) (lf 1581121) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 7896026202252887867526) (lf 5436448843) (lf 134156727894226) (lf 15436374118)) (node (lf 12416524455) (lf 14832804051) (lf 3482023) (lf 123158187999296)) (node (lf 6863008549520194945170) (lf 53332555817045) (lf 3342691) (lf 15033253984))) (node (node (lf 113809185431687) (lf 1646787) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 1581209) (lf 13893197967) (lf 9150688575524852891828) (lf 13825851438)) (node (lf 837764100167843978) (lf 118211661586583) (lf 3309867) (lf 15033983072)) (node (lf 101717107859607) (lf 139103053717661) (lf 3342701) (lf 15435907174))) (node (node (lf 417811) (lf 118210990497927) (lf 1080994217999302828) (lf 14631010394)) (node (lf 1368227) (lf 132506252353741) (lf 136905574121688) (lf 13825916982)) (node (lf 1450033) (lf 66526426865689) (lf 3162431) (lf 14631419994)) (node (lf 136902151184567) (lf 123709890961617) (lf 3375481) (lf 136902151184567)))) (node (node (node (lf 1543626759) (lf 1532082) (lf 57731273482279) (lf 102264245534736)) (node (lf 10268893319) (lf 15638012041) (lf 16175177905) (lf 1335363)) (node (lf 10847144907794593103878) (lf 120410953375891) (lf 8657969217) (lf 15369453626)) (node (lf 63225878437907) (lf 9150593986187708924056) (lf 3490135) (lf 123159932829786))) (node (node (lf 756688309946753158) (lf 12953518256) (lf 66527500755017) (lf 10939990040)) (node (lf 14563877015) (lf 7315628109) (lf 2007157) (lf 16107462768)) (node (lf 15637815465) (lf 14564368533) (lf 3211535) (lf 12885770304)) (node (lf 12148170901) (lf 123709890977997) (lf 3457383) (lf 16913268832))) (node (node (lf 13892706443) (lf 1745097) (lf 1630362445917470794) (lf 136349643374616)) (node (lf 1843393) (lf 62128917192781) (lf 66528306077785) (lf 11677769774)) (node (lf 15906250925) (lf 118761685827734) (lf 3457327) (lf 15436636262)) (node (lf 101167352135830) (lf 9298167940976408625308) (lf 3482023) (lf 16913317990))) (node (node (lf 14161191059) (lf 7896134315035445444742) (lf 1974447) (lf 15436316774)) (node (lf 19596607522) (lf 8855378520966094717072) (lf 136904768684216) (lf 12214640694)) (node (lf 62126769446929) (lf 123709622509781) (lf 3473729) (lf 15436726374)) (node (lf 106115288703129) (lf 123709823844560) (lf 3187075) (lf 106115288703129)))) (node (node (node (lf 4764917767) (lf 2588730) (lf 1612345848116068390) (lf 13825605648)) (node (lf 118209782161559) (lf 1486237360156401730) (lf 1990771) (lf 14362001443)) (node (lf 127005875314855) (lf 8929188018558074372242) (lf 3195139) (lf 133053390143546)) (node (lf 100617462112403) (lf 12765570287955625001034) (lf 3318163) (lf 14630600794))) (node (node (lf 13624500363) (lf 680003) (lf 13282196226605860028488) (lf 105563317338136)) (node (lf 14765236372) (lf 14832771277) (lf 139104933028083) (lf 16644333688)) (node (lf 1400875) (lf 47834326425623) (lf 3195173) (lf 16913006656)) (node (lf 16443154581) (lf 139103053766861) (lf 3342697) (lf 1876074))) (node (node (lf 13892968591) (lf 1026937276964864194) (lf 1941613) (lf 11678220334)) (node (lf 15100780689) (lf 62127843385361) (lf 13872528070710125199448) (lf 131953073193006)) (node (lf 11142112670088899674126) (lf 48934106603545) (lf 3277107) (lf 16107724912)) (node (lf 35737953558553) (lf 1843297) (lf 3424627) (lf 2064490))) (node (node (lf 945853788350218387) (lf 1646665) (lf 131956832059566) (lf 16644276344)) (node (lf 1417385) (lf 63227757764691) (lf 16980541660) (lf 131953610063926)) (node (lf 106114751783057) (lf 136904298930391) (lf 3195205) (lf 16644685944)) (node (lf 136902151184553) (lf 106994141352965631956762658) (lf 3383707) (lf 136902151184553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b523f6c31506a1 0x118a3f7c62502ea 0x5dc36447f18812 0x5cc30c47f382ea) (w 0x106a3f9c7f30c26 0x10723fac23b0482 0x97a3fbc0e701da 0x17fc2d847f98522)) (q (w 0x15523fec5730ff7 0x10cc3da47ff8be6 0xdd432748018f5a 0x20162ff85729007) (w 0x1f8c3d883750ca5 0x15e62998578900f 0x200e3ea88030f59 0x15d4404c5f30be1))) (q (q (w 0x20360bb82329017 0x97a407c291072d 0x17fc2a84385870a 0x89411186c48aa3) (w 0x17c42f985a29023 0x138c409c3eb0be3 0x205e21984de902b 0x206629a85fd0a19)) (q (w 0x168240dc5ff0bdd 0x17fc2fe481d8bfe 0x208628685a1103f 0x1fec2f7482387d6) (w 0x1f4417086288ff7 0x160c2cf8544904b 0x16da413c24d01ee 0x20ae21088298a5e)))) (q (q (q (w 0x143440fc81f0bdd 0x206c2b0482d902e 0x20be2ff85d29037 0x17f628684910bfa) (w 0xb9617282e904bd 0xea22a2c54501ed 0x17b42e64831854e 0x118e07b84630a82)) (q (w 0x87a29dc5a90a75 0x3dc2a085230ada 0x148e088815c843f 0x8522b6c13f0431) (w 0x5cc11945cd8352 0x20d6170867a9067 0x143241bc1ad042d 0x85c39046078c0e))) (q (q (w 0x20ee08681da9073 0x1b2241ec2e107d5 0x88c373483f8452 0xf6c3c148418442) (w 0xf743cb484387b2 0x57a421c8430f0a 0x88436348458282 0x13742484847844a)) (q (w 0x174c11983eb09bb 0x52424c5730b42 0x1572425c0f3035a 0x2ac061455d8bee) (w 0x213e0f081c2909b 0x2146145829106ad 0x6ba2d8c82f0b61 0x55427e482f836a))))) (q (q (q (q (w 0x21561dc873e90a7 0x12ca42bc72d0e5e 0x7dc0854859897e 0x1d1c350801490b7) (w 0x1b1402f86ee90bb 0x21862d485a690bf 0x52431c52d0ac9 0x1e52351c74b0d46)) (q (w 0x52432c7a707ba 0x52433c6c30ed6 0x52434c7270d22 0x52353c6a70e9e) (w 0x1432346c70b0d1a 0xf1412f46038c06 0x7f442d486b8792 0x21b6153872890b7))) (q (q (w 0xefc437c2a10751 0xdee1bd838490e3 0xe1635180570edd 0x584439c52f0aad) (w 0x104c27e48758aee 0x1dc243cc41110ef 0x5243dc6a700ae 0x1d1c350876d00ae)) (q (w 0x1caa43ec87b07b6 0x1b5243fc72f07b6 0x1b22440c6d107b6 0x97a441c72908fa) (w 0x1ccc394888585c6 0x1bc41ee86f2910f 0x1e241ee879a9113 0x1aae35580149117)))) (q (q (q (w 0x223612282470745 0x223e3d583d90f35 0x22463db83d90f4d 0x15cc449c5ff0ac1) (w 0x13ea44bc1c7112b 0x165244cc4110826 0x17fc2c945958be6 0x1bb434480149137)) (q (w 0x22762eb86048d13 0x5842abc50d0aae 0x156e299855a913f 0x1cac37881e10f25) (w 0x228e1df825e9143 0x1bd437883630e05 0x229e44d85a0914b 0x164a454c1330215))) (q (q (w 0x7843da4593900a 0xfa2402c6f50e5e 0x157a298c5310b4e 0x66e2a1819b0a4a) (w 0x42a292c17d0dc9 0x9322afc7890d42 0x3cc10a46a18afa 0x21e442d48ab81e2)) (q (w 0x1b0c085485b9156 0x7f442d86c38f9a 0x14ac2a341f783ee 0x51410c41fd81ee) (w 0x151e25f84f28a57 0x13dc20984c31151 0x1a8a42dc0ef09e6 0x1c3a454c6a707b2)))))) (q (q (q (q (q (w 0xd4a455c71307b6 0x15c43448ad862e 0x3bc07981da915f 0x22ce02a80c29163) (w 0xd62457c8af0e51 0x1b2245ac243048e 0x1ba402f88b78456 0x88c42f48b98e52)) (q (w 0x1a2242fc8b9044a 0x30a45cc8690446 0x12fc25848bb80be 0x22fe1dc83a6917b) (w 0x21ac12f82ef07ed 0x13cc27b84c9088e 0x230e25f84ee9183 0x231628785170e79))) (q (q (w 0x231e28785150f69 0x232639785110e79 0x232428c85130f69 0x1ffe3ff85649193) (w 0xe8a13dc24304f5 0xc0c3ce48cb854e 0x10cc20f48cd8fa6 0x23462d88490919f)) (q (w 0x52469c1490431 0x5246ac6850d9a 0x52458c8b51162 0x1eba34ec7430d3a) (w 0x6dc04148d787f6 0x103420984ae8107 0x23660778128836f 0x231c3d885110fc5)))) (q (q (q (w 0x103c20984f0918f 0x2540d381d691b7 0x237e29785d491bb 0x238636883630dc5) (w 0x81a2ffc5ff0b81 0x8ca103c0ff020a 0x21d411948e382e2 0x21d6285850702e2)) (q (w 0x239614d82fb0755 0x85a2efc5f30bbd 0x14cc2f248e7834e 0x62e09a818a8a67) (w 0x23a637981110f39 0x158a43ac11110e9 0x852475c5dd0bf6 0xf5a476c13f031e))) (q (q (w 0x91c1d543d7857e 0x17bc27248ef848a 0x2a4051801491e3 0x23d6208847091e7) (w 0x58a47bc1b5042d 0x63c10b48f98ffe 0x23f62fb851a91f7 0x23fe07b80010a7a)) (q (w 0x2480c4b909c5 0x138a28fc5210a3e 0x17ec2ee452186ea 0x129447581c89207) (w 0x17ec2d949058a16 0x33c32245b38bba 0x78439b49078e52 0x146c00049098fba))))) (q (q (q (q (w 0x28400a451b8a3a 0xdd41f6451d814e 0x71c40d84e49217 0x24362fd85529037) (w 0x195a487c079042d 0x8da488c1df03c2 0x5043714913830e 0xf643b749158e42)) (q (w 0x4440e349178ee2 0x246e08881629233 0x85a290c1e30a41 0x21c061491d80fa) (w 0x248602e887c923f 0x159a491c1110841 0x87438949258a5e 0x1db2493c18f0326))) (q (q (w 0x1392494c77107b6 0x12422f8c3ed0be2 0x141c495c2e102ea 0x24be21984e4925b) (w 0x15da498c4b709f9 0x12dc27d49338a5e 0x175649985d4926b 0x12dc27f49338466)) (q (w 0x228e1dd88a2926f 0x133a48dc50b1235 0xf0c1d34939866a 0x24f60dc84fe9277) (w 0x24d22eec90d0bb9 0x24da486c4a308be 0x9ac4514935875a 0x25062eb85c6927f)))) (q (q (q (w 0x13f2492c9250b6d 0x17ec2e1494388be 0x24c22fdc5630b87 0xb4061494588be) (w 0x252619884fe928f 0x8da4a5c331063d 0x24c00a494d83d6 0xfec22e494f812e)) (q (w 0x254e064866c92a3 0x19b24aac45f0a01 0x25661d489578786 0xe124adc2190e19) (w 0x245c02e887b07b2 0x1c441ec8712870b 0x1eb41ec879c92bb 0x1ebc1ec879e92bf))) (q (q (w 0x258e19c850092c3 0x1dfc0f081e3120d 0xb8421985f0920f 0x15f42fb858c8be3) (w 0xfda2c6c24d053e 0x17c46a496585d6 0xfcc1d4496780ba 0x142c283880c92d3)) (q (w 0x25ae26484fe901b 0x25b636f81710c59 0x25b24b7c15b02e6 0x141c497496d8fe6) (w 0x25ce1ed885692e3 0x1cac1ee872d0752 0x25de0f1873c92eb 0x4ae23e84790255))))))) (q (q (q (q (q (q (w 0x251c00a80c30142 0x25d415386910e4e 0x1cac1ee872d0e52 0x25d64ba8729059e) (w 0x2124bcc05d128d 0x1fe03f81bb066e 0xd4c135837704bd 0xb3c061408586b2)) (q (w 0xdf413583568377 0x251e014894692f7 0x19924bec3150755 0x17cc2da497f8196) (w 0xd6416880c28b6b 0x17ce4ba80ab0e52 0x75c09784790251 0x30c457805f00fa))) (q (q (w 0x25d434880ab0be6 0x221a094c729128e 0x17ce394872705ce 0x97a443c3b704bd) (w 0xc416949758666 0x14cc25449818052 0x14ce0e483fb0ad6 0x22be394805d115d)) (q (w 0xd4a2eec5dd0951 0xaec1d34983851a 0x4ae0958728930b 0x21b61ec886d0e59) (w 0x251c09486910255 0x107422a848c8253 0xdf412f412b82ba 0x9cc1ac445586ee)))) (q (q (q (w 0x261e3ff815c928f 0xe3412f4989838e 0x22ba4c6c32d1317 0x263e1ec872d062e) (w 0x1c1a4c8c0ff0411 0x6ec39449938432 0x265642b83a68377 0x1c1a4cbc1bb0751)) (q (w 0x11541ab49998282 0x10724cdc2d305c6 0x10cc3fdc9710ff6 0x18fc39e81e30222) (w 0xe041bf86e907f6 0x76c39c873706b6 0x11e439a847507ee 0xc4418c85f30e76))) (q (q (w 0x1b24457812900fa 0xf64397899b00be 0x1ccc0dd83dd0e56 0x265c39687290e4e) (w 0x1cb41ee872b06b2 0xcbc12f4311932e 0x1c9c15f835910a2 0x1cfa4cbc3110e66)) (q (w 0x263c39784550792 0x265c169835906ae 0x6ec39987270e52 0xf744b949978622) (w 0xc4618889970e56 0x13bc27b81bd09a1 0x221e1da888692e7 0x265e135886b0e7d))))) (q (q (q (q (w 0x138a4cdc2170e0d 0x228c39f499d86d2 0x1cb4393873304d6 0xc44397872907b2) (w 0x263c1d2897f10fe 0x1cbc1ec872d0186 0x6ee0dd897f10fe 0xba407183c30e7d)) (q (w 0xcbc16982bf04be 0x26c02b8733069e 0x1c9c479886d0752 0x6ec39787290d22) (w 0x1cbc479886d0756 0xc460dd86910e4e 0xe9639a83fb0e6d 0xe9a42ac8550621))) (q (q (w 0x263e42a886d862a 0x8124cfc855074d 0x13dc26589a1826a 0x10cc22f873d09f6) (w 0x5bc2838491091e 0x243648684569347 0x174c29a85c10bb6 0x11fc0b6873f1346)) (q (w 0xfec39c82d50252 0xbcc21787370e6a 0x26c1fb81290526 0xf412f84030156) (w 0xa6c15382a5007e 0x1a4439987270752 0x263c39d88550622 0x6ec1a5834f05f6)))) (q (q (q (w 0x1c9c479899f061a 0x1cba094c1bb0d22 0x71a188c3d907ee 0x1ccc4cb45c1924a) (w 0x1cbc39487270622 0x176e094872d07b2 0x174c2aa85b70255 0x159c29a852d0a5e)) (q (w 0x10cc0e385610aca 0x444285850703c6 0x14b60da82048257 0x13bc27984b10896) (w 0x1fcc095873d097e 0x1cdc20087350e72 0x11d419083d504be 0xaec441847908fa))) (q (q (w 0x176c1a882d3065e 0x1ccc18880cb01aa 0xf643978729010e 0x28c45786910e4e) (w 0x26c31f80ab0dd2 0xc460dd81290e5a 0xd3422a82a305a5 0x1cbc39487330622)) (q (w 0x1a4439388f307b2 0x4a439680a3115e 0x4ec22643118376 0x1cf4297c4ef09e6) (w 0x5d439a87370256 0xd44198888308f2 0x2ac37480870e66 0xb9c0dd809b0c7e)))))) (q (q (q (q (q (w 0xbb430c85f306ee 0x1ca418882eb0e72 0x4a439683d90e5e 0x12442d8841e8253) (w 0x5d409545558a0e 0xc4416481288acb 0xf6c4ca41298e52 0x4a439583dd0e5a)) (q (w 0x1fcc095873c8623 0x1cd439c80d5131a 0x11e423e847507ee 0x21c39982c51106) (w 0x18fc39b82a110fe 0xa9c28e86e9129e 0x1c9c34881bb0e52 0xf7439683110742))) (q (q (w 0xea20ddc1290e56 0xf6c0dd872d10ae 0x4a6094872b07ba 0xb4a0ddc2e71109) (w 0x1d9a188c2ed00a6 0xdfc37686430aca 0x1d6c04380ab0136 0x11e445a83510eae)) (q (w 0x235423a875f0486 0x1d1c188861d08fa 0x4c121874b07ba 0x2362188c009001e) (w 0x15960eb851d825e 0x18dc00a45b183b6 0x91c18845db8c86 0xb241a84311848a)))) (q (q (q (w 0x447e857c8593 0x11ec200457d849a 0x1a460c888fe8c6f 0x10cc08888d10839) (w 0x3e400a48558a0e 0x215e179825e81f3 0x1db243fc1a903b5 0x1e92442c76f07ba)) (q (w 0x1e743d0879f0256 0x1b82468c6d30c92 0x71c0c987d30222 0x15cc29a8561038a) (w 0x14d628585070466 0x11d430f81710d9d 0xeac18848fd92da 0x722188c245048e))) (q (q (w 0x1e724a7c50b130e 0x253a4c3c78b07ba 0xf74369494f8222 0xf74324498d8da2) (w 0x444327498f8c8e 0x1e3c1ee87a0932b 0x10062068400932f 0xeac4be807b015d)) (q (w 0x268e28c873e933f 0x176213bc28d04ed 0x6a410b45d98b52 0x269e19c84ae934b) (w 0x13fa4d4c313074e 0x4ec27949ab8772 0x260c1ac49ad89de 0x71444a82329307))))) (q (q (q (q (w 0x66e0cd80f6912b 0x138a4c2c9850755 0xf9a40fc50d103e 0x12b426749af9042) (w 0xb0c23849b18372 0x117410884a888e3 0xc1417e857c8423 0xc161c4898a85fb)) (q (w 0x166242bc2ef10ad 0x11741cf85c70bae 0xdd440984e48b33 0xbfc41345c78866) (w 0x204e13883588baf 0xf9a2d3c5d90b4d 0x180428645d986ea 0x4740f881d88c03))) (q (q (w 0x16162c2824c83e3 0x106c286889d0b6d 0x15822dbc6df0866 0x15c0614561903a) (w 0x165e2d48596903b 0x15aa44ec86b09fd 0x714304856b8af6 0xbc1a9457b8a1a)) (q (w 0x9e41a8498b86a2 0xdfc297498b9316 0x26d61bf83f69367 0x23624dbc0cb0cbd) (w 0x26e60ea81d7005a 0x7624ddc4330835 0x16541a149bd826a 0x1ec0eb49bf8b46)))) (q (q (q (w 0x16062c0824c9383 0x13ba4e1c44109dd 0x12fc27e49c58662 0x272625f84fa938f) (w 0x1a16366868511e5 0xe5a479c1330899 0x272e1a88359013e 0x134a2c1c5830499)) (q (w 0x273625784b50372 0x1b7a2cdc5a90b35 0x16dc36d45a9905a 0x16a62d486da8b6f) (w 0x197a4e7c27106a1 0x77c11949d181c2 0x20e03a808293a7 0x6ca200c0f50801))) (q (q (w 0x3bc09341b381e6 0xc76123831c824f 0x1342267c413099d 0x3d420144d18826) (w 0x9f6121827c8807 0xc820d8c0f30361 0x3c40a54321848e 0x53e078814e8297)) (q (w 0xc7a0a6c0f10299 0x91c191431f848e 0x9e612182788647 0x6ba266c4130999) (w 0x104c26941af81e6 0x546078815089a7 0x11ba155c2450555 0x914154446f8822)))))))) (q (q (q (q (q (q (q (w 0x1136207844c8553 0x11b2228c40f08a1 0x103c227446d8822 0x20be079882e889f) (w 0x259a4b6c22f12d9 0x91c4a5496780ae 0x24e620989389297 0x9da31bc0f50c6d)) (q (w 0x104c4d842778486 0x205e28788169363 0x12ea21dc4070875 0x8f414f44bb8816) (w 0x50e0748142853f 0x10fa21ec4070879 0x102c25e443f880e 0x6660758198897b))) (q (q (w 0xc2a232c40908c9 0x39c08c430b847e 0x45e07381168233 0x99a134c23b04d1) (w 0x3b41ff42678476 0x3b607683fc87ff 0x23f21fec5110a41 0x2740f84521845e)) (q (w 0x7c628a883c813b 0x21241ec223109d 0x3a447f4085916a 0xbf611f82fc909f) (w 0x171a460c8db1181 0x144c42445c78a22 0x175e11f85d69093 0x22f8c5150be1)))) (q (q (q (w 0x14a400045278a4e 0x14a629e80f68003 0x3da29ec53f01ed 0x150c07b453f8a82) (w 0x8b62b7822c81ef 0x1432126c57f0499 0x181428645418c12 0x150e2fb85ac8a1b)) (q (w 0x15222b7c5f70b0d 0x17dc2a645498bee 0x8b62fb822c8a9b 0x93229ec5f90a79) (w 0x17b429f424d8bf2 0x15fe2f685808a7f 0x14e207bc5d101ed 0x167c29345398b3e))) (q (q (w 0x16062cf85828a4f 0x52000c5710001 0x3f400a40ef81de 0x3d607a801481fb) (w 0x52072c0e50029 0x3cc00a40f181e2 0x3ee07d801481e7 0x522b8c6970029)) (q (w 0x1abc00a45838d52 0x167e35d80148b0f 0x522d6c6b70029 0x1afc00a45d18cba) (w 0x17de35980148bdb 0x42a00ac6110029 0x340854007800e 0x46008810a801b))))) (q (q (q (q (w 0xffa085c6990215 0x90407643ff8482 0xffe20283fe81db 0x1aaa076c40501d9) (w 0x92420045f98ea6 0x100e20684028c0b 0x26c2304c40d0c6d 0x92407a46118662)) (q (w 0x39634a80e481eb 0x160a11cc2390ae1 0x1d4c08545718ea2 0x160e3ab85868217) (w 0x16b22c3c7630b3d 0x19a42e8459f8ebe 0x17463b385ec8b5b 0x522f6c75b0bed))) (q (q (w 0x3ac2eb40158c3a 0x17de15d83f68baf 0x12c230ec1cd105d 0x1c079463780fa) (w 0x18dc18e465d801a 0x119c2804637895e 0x10de21b88268d2f 0x1a66002807b0b61)) (q (w 0x1b3a354c8190ae5 0xf2434b46ab88ea 0x1ace2b581c48d5f 0x12d235bc32f134d) (w 0xc7235dc4b10662 0xec0a646bf80f6 0x23f635482328ea7 0x269e119880b09c9)))) (q (q (q (w 0x23522c8c0010b21 0x26c60068011000e 0x13fa160c2c10a01 0x2840eb49d5897e) (w 0xbec1d349d78356 0x1b3a4edc34313b3 0xc4c1d349dd88f2 0x2786046834293bf)) (q (w 0x10ea2dec5810b79 0xe9a21dc53d0b76 0xc341d345bb865a 0x271624c89c493c7) (w 0x27960ee84b709e5 0x175611985d50921 0xd624f3c07d0d31 0xeb427f49e98056))) (q (q (w 0x27b61d6850093d7 0x14024d8c6d91361 0x26c1a949ef8576 0xf3c1e8825e93e3) (w 0x1b3432f850107a3 0x7f42e749f38db2 0xd4403d832093eb 0x6e410b49f786ae)) (q (w 0x27ee062865e93f3 0x12ba4fec09b06ad 0x137a4ffc4c5061e 0x131c2584a018976) (w 0x15fc2ce83b29407 0x15fe15e82a88767 0x129425180730615 0x167613083568617)))))) (q (q (q (q (q (w 0x16fa502c3c30cbd 0x228c1d345bf83fa 0xc2c0398590940f 0x135c08a84a3094a) (w 0x984362841b0842 0x1b2c1a98351013e 0xdac1b1835b0d06 0x181a185c3750c72)) (q (w 0xa6c1d545318a62 0x20e04180ba8b23 0x862504c19d042d 0x26fc1f34a0b807e) (w 0x283613a8356937f 0xc7a507c5730465 0xa2c4fb4a11923a 0x9b44fb4a1384ae))) (q (q (w 0xaf41d44a1584ae 0xea250cc501142f 0xc7c0058a1b8552 0x26dc36a4a1d874e) (w 0x288649b881e943f 0x17aa511c9550915 0xef412f4a2583fa 0x9bc1ab4a278782)) (q (w 0x28a60f7823684df 0xea417d829b1219 0x31c32f490d874e 0x6d40d94a2b8c26) (w 0x494516c1db03b2 0x170c4864a2f814e 0xfec30186010bbe 0xe0c1bc825e9463)))) (q (q (q (w 0x28d60568a0c9467 0xe2e1c8838b04bd 0x270c51bc33912e5 0xafc3fc4a398882) (w 0x111c4b947f98666 0x11ac2804a3b84ae 0x4bc0e7812688d7 0x73e1ab842f005a)) (q (w 0x28f626581e909e1 0x9b40e7c1cf09ed 0x180c2ef84a2947f 0xbfc183857c9483) (w 0x290e0d381da860f 0x13da522c1e909e5 0x29262228a4783e6 0x292e226810109a1))) (q (q (w 0x27b622b845f13d9 0x20642d083e70da9 0x2912527c35b149b 0xc6c25a4a458986) (w 0x294e107845c94a3 0xe8a52ac9430915 0x272252bc2c3057a 0x295c5194a59877e)) (q (w 0xafc12f4a57862a 0x28cc52b8a5894b7 0x29562e98a5494af 0x272252cc46909f9) (w 0xc4c451825f08ce 0x1a603485268627 0x13c252ec1370899 0x1fe41604a5f896e))))) (q (q (q (q (w 0x228c437825e8583 0x298e1ad89ae94c3 0x14ba532c3fb0835 0x1b12533c2570992) (w 0x1b240f78001022a 0x16141f484890466 0x128c0ee83010612 0x10d415684b709ee)) (q (w 0x108412f852f0862 0x27dc130826b0836 0x1b6c36f83fb14ce 0x177c23c84750dba) (w 0x180c2b985a10b6a 0x1b5c36c86cd1032 0xe6436786830d96 0x97a156c6e50dc2))) (q (q (w 0x293c15643018662 0x12c46a42ad8daa 0x110446c404f809e 0x99420d43098892) (w 0x1bc277851b0862 0xfec25184a9096e 0x29a6264825e8883 0x1b6c14e84410d41)) (q (w 0x177c1cf84790dba 0xd841ae859b0b6a 0x1b5c4d786070c06 0xc0c36786830d96) (w 0x293c15686d10dc2 0xd944f042ad8daa 0xd864b5825e86bb 0x12a436281950001)))) (q (q (q (w 0x99c17d809f0b16 0xa0c010835106ae 0x1b2c20d841d04c2 0x1a12000c6d10d06) (w 0xc5c02782d3054e 0x106c130835106ae 0x180c2da86d10d9e 0xd4449f83a28507)) (q (w 0x12dc14d84a305f6 0x10c424284ef08ae 0xb8430986e50506 0xfa416a84750dbe) (w 0x18042d085df0b86 0x1b741fd88190c06 0x1b3c36c86cd0da2 0xea2141c6e10da6))) (q (q (w 0x175c25243a3940a 0x11844a184b70946 0x98c1d1829b08ae 0xfec36b84310836) (w 0x170c30185df0b6a 0x175a220c6e10c02 0x115c12f846104fe 0x12941d1829b0542)) (q (w 0x110427784b70946 0x11d436f86e514ce 0xfec36b86d90d9a 0x18042e186030bbe) (w 0x1b4c36d82830dba 0xab44ee86e10d9e 0x123a141ca4f0daa 0x7c13442ad8b4e))))))) (q (q (q (q (q (q (w 0x27da134c3430682 0x25221d1c25704d6 0x1b944fb8351065e 0x1b6c1fd85b704c2) (w 0x26bc23a835b0dc2 0x2220c6e30d9e 0x18e417d84a309ae 0x26bc1ad83750616)) (q (w 0x16d41fd84410732 0x1b8c36d86030bbe 0x209a000c33d0dc2 0xb6c16b830b8972) (w 0x1b2c36b86df0b52 0x23841f184750d06 0x20642d086cf0002 0x637086dd0dc6))) (q (q (w 0x21f1c24d0b11 0x614186d513ba 0x13fa141c25707a5 0x98420d44418786) (w 0x12fc1d084fe890b 0x9ac451886c8b17 0x1a1643083e68baf 0x24fe18c80a506a5)) (q (w 0x250e18784c1095d 0xa6c2c5839f0da5 0xb84309804f05a6 0x20643038a550b36) (w 0xbec25f86df0d9e 0xa4c25784b100fa 0x27742978401051e 0x1b9425f84ef0862)))) (q (q (q (w 0x1b5436c86cd0dc6 0x13e526835b0002 0x10061a8826b13e5 0x16dc20e802104cd) (w 0x100417d839f08a6 0x117c230824d0b12 0x10cc36586d70916 0x20642e986df0db6)) (q (w 0x180c2da86070b36 0xb84515424d8d9e 0xdac36e8363049a 0x135447086df06e2) (w 0x1fb2126c9dd06b6 0x100636c86cd0bae 0x1b94200824d0da5 0xd6c02784d511c2))) (q (q (w 0x436a86cf149a 0x13e18c83528003 0x17a2000c6ab0001 0xc6c1d3424d8b02) (w 0x114e19683208803 0x9c41ab807b139d 0x1b4c1ce89ec8917 0x18042e186dd07f6)) (q (w 0x1b9436784790db6 0x178a2c4c0010dc2 0x12dc25345b78b2e 0x20642e98a228baf) (w 0x23861d689d88d57 0x41d68a310db9 0x277436d85890dca 0x16a437145898dc2))))) (q (q (q (q (w 0x1aaa2d4c4b7097e 0x1b941d686df0866 0x436a86db07c2 0x1b9425f85a90dc6) (w 0x96c23745898b12 0x11d42c484fe8b53 0x1b941d686cf08f2 0x122411940018002)) (q (w 0x20242b983eb09ca 0x181c301881910c2 0x16260aa82188913 0x7c42d3c5a70921) (w 0xc0c1a146ab85c2 0xdee1bd89fc93bb 0x85a4f0c3030681 0x26dc00049ed9096))) (q (q (w 0x27ce27385048003 0x29a2502c4cb09e5 0x13fa511c4ff08ce 0x11d436f4a2b898e) (w 0x1b3c00085151463 0x1b2428b8a30949b 0x1b54367800113a2 0xb8c1824001949a)) (q (w 0x28c64a583a693a3 0x1b1c2f281930d65 0xbec0d882170946 0x21441a880870146) (w 0xa2e36286e10516 0x1342359c15709f9 0x293e2788a4d866a 0xab617082ad03e1)))) (q (q (q (w 0x2956016807b01dd 0x50a534c0a90185 0xeaa2a6c5290a9a 0x29ae18b8359059a) (w 0x18ea536c1e50e05 0x1c0c45283750136 0xf1c12f4a6f87be 0x3434443c78796)) (q (w 0xf2e00386f90022 0x29c619a832d095d 0xc72539c0930185 0xcb435f4a75865a) (w 0x29de06286608d7f 0x28023fec7fd0839 0x1be41e5424d849a 0x5cc21989a68797))) (q (q (w 0x28060ab8500934f 0x10cc37d84790ddd 0x5d42d288df0922 0x1bd438181f105c2) (w 0x1ba4069861501ae 0x11d43774a79844a 0xa6253cca790dfe 0xeac15482cd058e)) (q (w 0xb1e1d388a3077e 0x77c40283870c95 0x278e45189e2859b 0x14ba51bca3709dd) (w 0x11624b9c9731496 0x12dc27a4a4b88be 0xa7c29f858e94f7 0x128c47581c6853f)))))) (q (q (q (q (q (w 0x13bc27b84b703ba 0xd4452a83568a7f 0x23ae49284208b1f 0x16cc2524925838e) (w 0x29f629f87b48b67 0xe9a53fc3c30ce1 0x1e02540c25f0666 0x28c0614a83940e)) (q (w 0x2a1e0e8821c950b 0x8ca44ac1df1129 0x114c1ab4897912e 0x2a2e03c80f29513) (w 0xeac1d4832f14b5 0x12bc0dc81ae94b7 0xa3413c4a8d896a 0x2a461ac8353151f))) (q (q (w 0x16c060869d062e 0x24a448b847b00aa 0x11f43b84a9388fa 0x2a5e18a84b4952b) (w 0xc5425781b90969 0x2a640d784b49533 0x16c5344a99862a 0x2a541ed876d14d3)) (q (w 0x261451984f29537 0x77448382fb096e 0x177c0e284a9094a 0x1d0c48b850b10c6) (w 0x2a7e064866a953b 0x15ac0e281df0252 0x142c17d84a90bca 0x1db404d8645010e)))) (q (q (q (w 0xa6c5294aa187b6 0x2a742e28aa10756 0x245c54980c3010e 0x11ec3bb877907f6) (w 0x2a543ba83db0eda 0x1a74469870d0326 0xf6c3b68a93150a 0x294e3be8a9b152a)) (q (w 0x225628585071129 0xaa254ec28d1501 0x25f44698aa1930a 0x182454c4aa3862a) (w 0x2a741a946098016 0x182434e80a306b2 0xc540e08775130a 0x1d0c54d8a531546))) (q (q (w 0x2a541ed876d122e 0x294e4c28a808c13 0x30a2f8c3750be1 0x182437780ab1526) (w 0x11f454a83db0eda 0x2a060ef88968c13 0x23ae1fd88eb0391 0x1bd2549c14102b9)) (q (w 0x142c4c442cd859a 0x246c3ff81c89313 0x176a3ffc50b0222 0x1e5254ac6470146) (w 0x75a4abc3a712ae 0x2364080812f0366 0x34c0944a9b945a 0x5d40b98623153b))))) (q (q (q (q (w 0x5cc069872e9547 0x2a9630486d50fde 0xf4a553c11311fd 0x2aa627f84fd0586) (w 0x23b60ae88ed0391 0x5740b08045109d 0x236c3e54aab8a16 0x17c60f185f0955b)) (q (w 0x99e11d83e304cd 0xb4a1f1c1731501 0xeac1a7830d07ae 0xf8c09480c907af) (w 0x196415381110752 0x142c28388670dca 0x26c05180870c12 0x224644880c30152))) (q (q (w 0x1c121ebc3d70751 0x1172448c84d1122 0x504230836d0b1a 0x2184373848f07da) (w 0x178c10b88df1282 0x132c25181b10bc2 0x1bdc37584ef096e 0x228c13f83ad0e02)) (q (w 0x163637986ed0df2 0x29bc21985a707d9 0x18540ba858d0e06 0xb4c16a829305d2) (w 0xbec1a5834f07f6 0xeac38083ad1146 0xa9c37e897d0752 0x26c05486890c76)))) (q (q (q (w 0xf6437980c30146 0x1bb437c86f50d8a 0x224442686090a0e 0x4fc10c89148b1b) (w 0x63c0c988388b4f 0x4ac3f385a7129e 0xdd41fd87fa8b4f 0x18c4317843303c6)) (q (w 0x169e08885a702ea 0x2622376c3fb0a7d 0x1c7c317814102ea 0x7740d882170dda) (w 0x169c27784f70996 0x129a2d3c1110a16 0x158c0c9862f9206 0x85c0e3871b0df3))) (q (q (w 0x12dc26581dd0362 0x17c43ee84ef09ee 0xa4c2d3862b0fb6 0xf8c09480d305f2) (w 0x1204304850b0a0e 0x215217cc111075a 0x14fc305865702ea 0x228c1fd829305d2)) (q (w 0xbe432686510caa 0xb54438850b0222 0x132c0ee828a85f3 0x1b8c27784f7096e) (w 0xa4c17486130be2 0x1b8436e88a307f6 0x142c17c86d90c72 0x26c05180870c12))))))))) (q (q (q (q (q (q (q (q (w 0xa4c53e428b875a 0x228c088812b07f6 0x2a9432587b30f5e 0xb4c14587ab0daa) (w 0xeac17d834b069e 0x142c153897d0752 0x1634448884d0c12 0xa2e007809b010e)) (q (w 0xbe6552812b0f69 0xbe41ec8aa311a1 0xbe620a84810c12 0x169e1a58a670641) (w 0x16e40ca855b1555 0x98425b8421120a 0x12041d183510a5e 0x17c61fd8111082a))) (q (q (w 0x28cc15182c105a5 0x17c2160c00f069a 0x105424087a30b4e 0x18ae3a48799010e) (w 0x14bc12a83d309fd 0x223c53380c9097e 0x1d342f887b28db3 0x18ac2aa83d9080e)) (q (w 0x28c2d38111010e 0x120453389f704c2 0x5722aac88f082a 0x16e409f85a78ab6) (w 0xfec4828421124e 0x142c2aa82e10f66 0x9842c68111010e 0x12dc4488a6713ee)))) (q (q (q (w 0x120444783a30a5e 0xf643114555882a 0x1b642aa45b98c4a 0x105424082f90582) (w 0x5d4448888f0136 0xf8c09480d30b72 0x142c2c680870222 0xa2c4b0828b0a0e)) (q (w 0x192c1ec86488583 0x1b541ec86d285f3 0xa2c17c82c10aab 0x253a145c09b0c12) (w 0x17b42c381930282 0x5454c868d02ea 0x3c454580d3043a 0x4441f188ef0252))) (q (q (w 0x235407a88a90bb6 0x28c04d80a90516 0x18242858507010e 0x13f2145c58d109a) (w 0x64c0e142c18822 0xa2e14580c285f3 0x1f522c6c4790f75 0x17c60ee81e309ee)) (q (w 0x14d409480c90ced 0x225229ac6db02ea 0x3240948217031e 0x1b660dc84fc8c57) (w 0x51c10b846f0362 0x1c6431583d70432 0x18a40ba85f10a6a 0xafc52d829305d2))))) (q (q (q (q (w 0xeac1a5834f05a6 0x193c153897d0752 0x160c3ab86fb0db6 0x21c04d80a908f2) (w 0x213430480c3150a 0xf5e145858d0902 0x257a29ac17313a5 0xa2e14583d708f2)) (q (w 0xf5e37a83d90de5 0x1e822aac6090aa9 0x1e8a2c6c7b107b2 0x23fa1ecc7b307b2) (w 0x8da2f8c241080a 0x11d42c6462b8306 0x15840e347498516 0x1f8c40381e307da))) (q (q (w 0xb5452d82930dda 0xbec1a5834f05a6 0xea41d587e1075a 0x1f6408882a712fa) (w 0x1f4436f859f0ca6 0x11d43d886ff0f86 0x21c285850711de 0x28c05484790136)) (q (w 0x1d24304828b109a 0xa3c1ab428b8186 0x9b43f64561852a 0xce4271825f06b6) (w 0x7140c784b3096e 0x142c283877f120e 0x1bbc04387750e86 0x245c4c283a70156)))) (q (q (q (w 0x13d2376c0c30516 0x97c19c84b3105e 0x28cc3f6842504da 0x17142b588090dda) (w 0xfe4302845d0b96 0x2ac3ba87431532 0x82c14d8985074e 0x1de430486cf0282)) (q (w 0x245c06180a30756 0x9b454144f58516 0x1dd45198351122e 0x23aa2e5c28b0e86) (w 0x9842e587770222 0x1d0c2858a3306a2 0x21c3ba86090d9e 0x2ac377877d0326))) (q (q (w 0x245a2e5c28b0186 0x1bb63ba87431506 0x12dc3a4c4fd0f01 0x9b41a8835b09c6) (w 0x117c1fd87770dda 0x25042f7845b08ba 0x241c0e285671126 0x1df40c985cb0efe)) (q (w 0x142c283814109ea 0x1bbc04386090d9e 0x1de414d89850156 0xa2c48b80c30756) (w 0x245c1d5803f12b6 0x30c05180a90d3a 0x11bc3a444f58516 0x14ca2e5c28b08e6)))))) (q (q (q (q (q (w 0x1142299c50b0222 0x172c239825509e6 0x100c2998777085e 0x6d40dc81270ef2) (w 0x63c0d88101020a 0x21c30486cf0e86 0x28c05480ab0dde 0x30c1a7834b05f6)) (q (w 0x245c27a83150efa 0x73a093c2170516 0x14043c041cf8886 0x159c4a0845b08be) (w 0x1ddc0e78907038a 0x1de420181410a66 0xea414d82a504be 0x182436787430a16))) (q (q (w 0x2a434e80870eea 0xd3c1a582fb0146 0x49c3868193061a 0x245c27a83150efa) (w 0xa2c06180ab0dde 0x172e0aa8040839f 0x11bc29984730eed 0xefc30486cf0ef2)) (q (w 0x64c17d80870f02 0x2ac37781270e1a 0xe842e583150efa 0x1a7448b84f5039e) (w 0x30c051828b0152 0x129c3c084b709fa 0x241c0e285631206 0x64c17d850b010e)))) (q (q (q (w 0x2ac37781270e1a 0x13d418a877d0186 0x129a299c28b122e 0x218c2ef81c513ca) (w 0x110c3bb46ed8a16 0x7240ee811109ee 0x1824367850b038a 0x4a429a867a8e93)) (q (w 0x111c2e5800d03f2 0x13cc4d684ef09fa 0x158c48184a7096e 0x1e041e188a30e92) (w 0xe8429986ed0aea 0x49c3868193039e 0xbec1a583150efa 0x245c285850709ea))) (q (q (w 0x1dd430486cf0e86 0x1a7405586ef010e 0x26c32280a30152 0x12a2093c28b0186) (w 0x170c481845d11ca 0x73e1fd891b0aa6 0xd641a9802b151d 0x2a6c0148a2c8517)) (q (w 0x14ce1ad859c89eb 0x1de40e7c141039d 0x1c3427a86ef0326 0x1ddc30486cf0086) (w 0xa2c18a877d062e 0x167648b81270182 0x172e48b83bf0d2d 0x1a7434bc03b0431))))) (q (q (q (q (w 0x22d451983570056 0x30414583170eea 0x1bb62ce8917024e 0x182437685cb08fd) (w 0x184442945cb8f02 0x86410b803b029a 0xa2c3c0859d0b96 0x167609380c10c12)) (q (w 0x294a2e5c03b02a1 0x22d41ac835304da 0x1d26239859c8ddb 0x17c23fdc2e110f5) (w 0x12dc25384a3032e 0xd410c870d09fa 0x123c03186a508be 0x14ec43085d31216))) (q (q (w 0x154c2ac85511206 0x434322877f02c2 0xd5c217837b0706 0x228c1df856104da) (w 0x1dd4021850b0a0e 0x182436781750076 0x12430f87fb0efa 0x1d243bd80030016)) (q (w 0xeac17d83a9075a 0xf44be859d0806 0x49c06088b5122e 0x228c50c40358f02) (w 0x100c217856104be 0x1e040158029116a 0xc5418683170d3a 0x1dd42ce80350dda)))) (q (q (q (w 0xd609380c1122e 0x4440c985dd02c1 0x85c1fd83d712ba 0x1f40ba83d90b62) (w 0x16e44b0895f0632 0x142c2aa858d070a 0x17402980430c12 0xd6417d847908ea)) (q (w 0x49c060803505a2 0x73e0c981ce84db 0x160c0e7821d0d19 0x3c44b386890bda) (w 0x29ac2c388b101e6 0x11e4167826d12fa 0x15c06088b50086 0xd6093803500ba))) (q (q (w 0x49e01a86091101 0x254a136c07b0185 0x6fc04042d187b6 0x140c05f833100ee) (w 0x3141e1845f12ae 0x154c2e1866d08b6 0xa6c3c6814102be 0xf0c1d441bf8a16)) (q (w 0x1e540df895886f7 0xf6c01a88431156 0x1bc21c2c12702ea 0x4fc0c781a90ffe) (w 0x11e43c58219042e 0xea413683bb063e 0x21c09389290756 0xf5e01a88430186))))))) (q (q (q (q (q (q (w 0x1e2c3ff80a70de1 0x11e409f818f1516 0x21c3a38219042e 0x29c050885c87b3) (w 0x154e23c878a8a07 0x24a41eb82a707b1 0xd442180c3024e 0xf6c01a83850f2a)) (q (w 0x1f423c8698870b 0x239c38743d78756 0x5d41eb8795037e 0xeb41ad83ec837f) (w 0x85c03e83a7058e 0x24b401984310f2a 0x14ec43085d300c6 0x1e2428385590aa2))) (q (q (w 0xf6c17081750e8e 0x58408885528067 0x5d41ed850b0066 0x21f40df86f100ae) (w 0x210c093838500ba 0xd41ed86091252 0x1e440e785528067 0x255c3c686f10636)) (q (w 0x21f40df80331156 0x24a4304838500ba 0xf6c09380351086 0x1884063866c8067) (w 0xce1ed80350066 0xea419789a5063d 0x28428182a70756 0x253c2a940638186)))) (q (q (q (w 0x18c3788217031e 0xea2031c0c3010e 0x6fe1d5831f065e 0x73e001800b015d) (w 0xf6c09380631251 0xd442180330086 0x2a7431040638ada 0xb421c2c17502e6)) (q (w 0x10bc3c542d1806a 0x4341fc84170862 0x237c0ae845d0922 0x15cc2bb85510bfe) (w 0xf6628180c287af 0xf641eb85350de1 0xa6c15382cb05c2 0x31c1bd86470c42))) (q (q (w 0x5043368795018a 0x22ac16881290f1a 0xcc021838500c6 0x24a4285850707b6) (w 0xce09380351086 0x13fc4a582cf04d9 0x8cc0f287b50b16 0x1edc552850b0a0e)) (q (w 0xd449488430066 0xb2e4aa845a80c7 0x50403185730bfe 0x192c1d3829b0f5e) (w 0x1edc06283c306f6 0xcc09388430ce2 0x3243384063806a 0xcc031812905a3))))) (q (q (q (q (w 0x7540538a8a80c7 0x1f40eb438583b2 0xe144bc8a550d4e 0x24a41d483a7054e) (w 0xd442180330e9e 0xeac197831e87af 0xe1405081a9054e 0x30a1ecc1d903aa)) (q (w 0x85c0d381d110f6 0x24a41eb83d912f2 0x18c45580330e9e 0x30a1ebc0351086) (w 0x24a40d381cd1242 0x22ac1eb8217006a 0xeaa1ebc03500c6 0x22ac10b807d059e))) (q (q (w 0x17443d884300c6 0xb3e01980351252 0x4fc4a784790f59 0x21c10b8219031e) (w 0xf5c37a82cf0186 0xcc55280631156 0xce09380351252 0xd43c783db0f61)) (q (w 0x4443d640338066 0x24a423a803280c7 0x25245034033806a 0xd647782570776) (w 0x19ba093c12d046d 0xb3e1ee80330196 0x19ba1ebc0d70065 0xa3c13d43d9879a)))) (q (q (q (w 0x14ee146827a87db 0xda4119880b12e1 0x1546285850703ca 0xca2a9c3fb0949) (w 0x1ba22aac001136e 0x1bd22acc811116e 0x1f3412f406380c6 0x15de0b9873e8adb)) (q (w 0x1f1c00680070b0d 0x5f40bc865c8b17 0x34003868c8b1b 0x3cc10e459d8e2e) (w 0x442ce45b981e2 0x17760a982188b3b 0x133a2f8c1470431 0x17fe28084fd0672))) (q (q (w 0x1c006801110d1 0x72c10946098e66 0x1a6606286648cdf 0x1bb6014805f11b1) (w 0xc723a4c83f0e0d 0x17c15447fb865e 0x133a3ffc3ab130a 0x11dc237480b92c6)) (q (w 0x13fc27e814d0586 0x33c34c481190a6 0x30c02f870c905f 0x69c41788470442) (w 0x314331483983b6 0x88441c81cb042e 0x16c0614839905e 0x1544b3869c907f)))))) (q (q (q (q (q (w 0x20bc11280c300b6 0x8944fd48399072 0x88c53b8839105e 0x1332417c0b5105e) (w 0xb843bd44cd9016 0x38c1bf82089017 0x14240ba82ac9073 0x48c03042ad8a16)) (q (w 0x204c37648438516 0x19fc1ba86348ddb 0x1e941ba864890ab 0x1d26423874890fb) (w 0x76a227c561089d 0x11ec145807d02d6 0x22c4426805f0156 0x211e055884d00aa))) (q (q (w 0x171a440c2290cbd 0x220433145c785c2 0x211e42387490192 0x82409081b503b5) (w 0x198a447c82f0e92 0x211c055888f0192 0x16c0a7816c9123 0x7ac09a812f0e92)) (q (w 0x22020a7c00301fe 0x223c44880c9107e 0x53e42380ab029e 0x1b6c36a85c70dbd) (w 0x220637186390c26 0x223e1a984eb095d 0x53c0f7883f0e91 0x1ba20a7c0ab108e)))) (q (q (q (w 0x21064208707044e 0x32433182270cc1 0x19820a7c14f1082 0xc6454842278192) (w 0x1fe03f83529083 0x2a12423caa10755 0x29a407883170ffe 0x30a3ffc14911de)) (q (w 0x3c4448c0a302d2 0x22a60a7814914d2 0x22a2455c0ab1161 0x7fc00348a98cd2) (w 0x28c45c48b783f2 0x29a40b4884d0186 0x53c0a488a90192 0x26c2454c14f0432))) (q (q (w 0x22c2304c609044a 0x22e60558049009a 0x22c2468c219029d 0x2134472c03b0056) (w 0x210a475c0ab06b2 0x30c09786ed018e 0x2c0d38a4300fe 0x1fe05588eb000a)) (q (w 0x22a42ac88d1123a 0x2fa097c82f029e 0x20e41c18107144e 0x182641782090c12) (w 0x20430480ff0299 0x21fc0ed8321036a 0x22c41ab8029065a 0x30c01d88b911ca))))) (q (q (q (q (w 0x234403f80ab116a 0x20bc0a788a90ab2 0x8ac32f407f825e 0x7bc304c661025f) (w 0x30a376c07f1152 0x6c410b48438056 0x239603080c291a3 0x2a442148eb9516)) (q (w 0x1fc06486ec9087 0x2ac2f888b08ddb 0x1bb40a7882f040e 0x234647b88d0920b) (w 0x8ac37948f7862a 0xfc07849078da6 0x242e47783ab0432 0x241c0f581e70019))) (q (q (w 0x23da3cdc6a30f36 0x242c078803b109a 0x53c3cd88ef0432 0xc823cdc07f1152) (w 0xe5c01d83530b9a 0x3412c825d109a 0x2ac0f581e71162 0x29bc53c45cd81ae)) (q (w 0x8ac34448f78456 0x8ac37a490791aa 0x142447b490b8daa 0xec061865f0a16) (w 0x1734483890b0432 0x20bc482879b0732 0x32437688a9029e 0x18222e6c07f01ae)))) (q (q (q (w 0x22a40a785cd11ce 0x1a022e6c07f0192 0x1fe03f86098192 0x20423cdc61109fd) (w 0x210c10b83590c22 0xc054807f0432 0x1fe376814f0b9a 0x4ba0a7c4730c09)) (q (w 0x1bea097c5590192 0x4bc11345cd87f6 0xb0c237412f8ab2 0xf52376c4ff09fa) (w 0x1bb2408c25504ae 0x228c1e9482f837a 0xce41e882bf10d6 0x13cc14a88f29087))) (q (q (w 0x23cc27b48a989e2 0x22a4268833504ae 0x23de219848c866b 0x111c24e490582e6) (w 0x13f44218500920f 0x242e2ef84a89087 0xfda48bc1ff046d 0x125c280491b90ae)) (q (w 0xbd617a825e9243 0xc844fb800504f1 0x4ec14a8450924f 0x50422c413b89da) (w 0x13b62ae852888a3 0x15763db85110fd5 0x1412494c9a30f6d 0x7bc0ea450587a2)))))))) (q (q (q (q (q (q (q (w 0x11d423c844c925b 0x14640ef88fc9293 0xfec415850c929f 0x1c0c1b4863a9057) (w 0x176c1b485d092af 0x256e0f784f692b3 0x25761b183690c95 0x257432b83650f69)) (q (w 0x1e141ba864692bf 0x258e03e81b292c3 0xbde12b825b05ed 0x26264af89610f25) (w 0x268e32283650ed9 0x21724e9c1b903a9 0xa3c4c549e59162 0x20a420e4a0786a2))) (q (q (w 0xd943284a198bc2 0xd9431a4a278f5e 0x295630284b494a7 0x6ca53bc179046d) (w 0x29e60ec81d500f2 0xc0c4ee85b70951 0x3400885ec8b6f 0x7fc0fc87bf116e)) (q (w 0xd4414784f6916f 0xd6c27b898894fb 0x8640a48a8a9507 0x25c3444a8f842e) (w 0x92420140938126 0x1afe1a586be8807 0x11c2188c3110065 0x103c47944718822)))) (q (q (q (w 0x140e055850291e7 0x24a4aec95d12c1 0x4432e40938132 0x25861ee89dc8cbb) (w 0x28ea4eec2911425 0x8bc1664a1384b2 0x24162878904859b 0x273251dc38314f9)) (q (w 0x97453349cd836e 0x28be0028a2e94cf 0x296a189c2470625 0x88c29a4a5b91de) (w 0xd612e80348a6b 0x1412454c8db1151 0x143c4164505820e 0x29f61118a80905b))) (q (q (w 0x10da540c0e7154d 0xcc4404437880e 0x253e111894e9103 0xf8a41cc0b91071) (w 0x8944d343e3844a 0x2a7628c89ae934f 0xd7232ec10b0cb9 0xf744f0435d87b6)) (q (w 0x2a861c183a293c3 0xf8a29ac5170a69 0x145c4d343e38a2e 0x2a8e0aa846e934f) (w 0x1672103c207046d 0x9c4f4459d8e2e 0x27a60908a2c8e2f 0x247a552c3b90751))))) (q (q (q (q (w 0xfec20e491f8086 0x2aae064865e954f 0x1ca2557c1e7046d 0x2362558c0c300be) (w 0xd5a559c1b3000a 0x48c4544ab584f2 0x2ae605080c2956f 0x220a55dcab703b1)) (q (w 0x3c2110c2210452 0x32433d4abd8142 0x1f5c21987ea957f 0x2b0e05088ba9583) (w 0x19aa562c0551099 0x2b1e11080c908fa 0x10f2110caab0441 0x8a4110443d8b7e))) (q (q (w 0x8a613182fc8443 0x75a131c0c70cc9 0x1f9a17ec4f10372 0x1f722dfc7d30866) (w 0x19fa564c7cf0866 0x140c45a4acb8192 0x1e1242ec00910ba 0x1ecc566c79712c2)) (q (w 0x14f629e854a959f 0x1dea2a5c07f03ad 0x2b1c1104ad188fa 0x2b1e19883528443) (w 0x253201cc2970071 0x27c0eb4ad3830e 0x2b5e234850095ab 0x296256cc3030945)))) (q (q (q (w 0x852266c469099a 0x11b40ac4adb82aa 0x5b6337816c88db 0x1c006801101e9) (w 0x67432e440d881a 0x2b76230857c8cdf 0xfda56fc17d046d 0x1bc2570c2a1060a)) (q (w 0xce44b9495792ae 0x2b9621984e095c7 0x85a573c315095d 0x19bc0eb4ae98cde) (w 0x84a016c02d023a 0x4144174aeb834e 0x142c28485d8905f 0x22d414689748bb3))) (q (q (w 0x25824bac35306b2 0x16a42674aed86d2 0x20522d4c6ed0bfe 0x142c284837505c2) (w 0xa401381d8902b 0xa4c14884f695df 0x6a40ce84d08523 0x16ce2d9841c89a3)) (q (w 0x2bc62d481570bfd 0x256a579c0a503ad 0x293427b4a4f949e 0x23440d4a4d89e2) (w 0x71240dc1e306d2 0xee432c4af58326 0x141c44b4af78066 0x151c48848978a16)))))) (q (q (q (q (q (w 0x18ec088889703ba 0x25ec31c80870156 0x35423e85210746 0x263c1be80d70c7e) (w 0x2bdc32c886b0066 0x193c01986430c9a 0x2a52321c64508f2 0x176a326c33d0152)) (q (w 0x12ca54ac0a1014e 0x1c2f644b3923a 0x1efe3df8011001a 0x2bde008800701e1) (w 0x4400680070d39 0x4443774af98eea 0x5440ac4afb8eee 0x2bf6088867682a3))) (q (q (w 0x2bfe00082210d8d 0x11d427884cb15f1 0x244c11b81830936 0x2c0625f84f09227) (w 0x2c0e110822b0dcd 0x1272582c4e909f9 0x2c14280823507e6 0x13e448d4b059226)) (q (w 0x119c18284ef0992 0x2c14234810b0822 0x2c1e48981f903fe 0x2c1c27484471139) (w 0x2c1420884690216 0x227648981ff03f2 0x44422885fb0385 0x26c623b89b08bf7)))) (q (q (q (w 0x244c0ff81f908d2 0x8ac1fd85fa960b 0x86c2ce45fb8326 0x2c1423985830bf6) (w 0x1efc45e858701e2 0x3432e8011000e 0x11a41e5840d0216 0x7e40ee841108be)) (q (w 0x104648981ff03de 0x10fc15883250b79 0x117425484a5050a 0x5042fd841d0842) (w 0x159c4a0882907f6 0x64c0e185631206 0x22dc142c22b0222 0x22f42c5821b0b3a))) (q (q (w 0x3c42b882390b06 0x77426a848101e6 0x42c20681ef0796 0x86e48981f903fe) (w 0x7e410d8877000d 0x86e208891303fe 0x104410d88770019 0x86e48981f903fe)) (q (w 0x104410d88770021 0x11cc48981ff03f2 0x244c0ff81f91362 0x11dc097800083ff) (w 0x2274019891303de 0x227406483d2825f 0x13a424e82bf0992 0x7fc0c1891309fa))))) (q (q (q (q (w 0x1f4423421b8822 0x8640a3821711a2 0x244c0f784750436 0x86e20881ff138e) (w 0x129c1fd81930e35 0x158c481877d0a7e 0x2bd21e5c111038e 0xf2c38c87d30df2)) (q (w 0xeac04382fb0dde 0x5642e5803f0186 0x11d42398b0302b6 0x56c06483d302a2) (w 0x13240c1849d057e 0x13f425b84e909d6 0x227448981ef03ba 0x4bc20881ff138e))) (q (q (w 0x50437e412f8436 0x4bc28041518dce 0x1c2d6412f8822 0x1a9a0acc00d0022) (w 0x7fe0068011000e 0xbe210dc5111045 0x19d443542bf8442 0x1eac0ff42f9879a)) (q (w 0x44003858283ff 0x162a1e5c7bb001a 0x169c2a0440d8022 0x1c0c08887d48823) (w 0x26144ba83a6887f 0x24cc4824567862a 0x6440e4457182e6 0x1e0c220866c8323)))) (q (q (q (w 0x103c27744418f2a 0x1fcc39c458b8826 0x144c3f145a792de 0x78447e45bd8a2e) (w 0x7ec1018af88b97 0x80e082899083f7 0x4622fdc49f14f1 0x4660ae815f0032)) (q (w 0x46200ec01d022d 0x205a08bc5290a92 0x15244d781190656 0x1614294855b06d6) (w 0x4660a081fd0a82 0x11620ccc4ed0331 0xe3c27944ed9282 0x1be6065866c8a93))) (q (q (w 0x1e0e25a86bb0639 0xc123d5c3b710dd 0xc9425e486f88ce 0x21de03a80be897b) (w 0x1db244ec2e1091d 0x13e427748b788fa 0x244e2878ae491fb 0x12f625284bd0951)) (q (w 0x7f42a185eb01da 0x5c34845438a52 0x20f40e3820d02c6 0x88434f87870e8a) (w 0x1e1c3a286909267 0x1a42bd46918d3e 0x24cc08785450d22 0x8842a0855b0ad6))))))) (q (q (q (q (q (q (w 0x1cac3c988a10a32 0x22dc36880330f0a 0x1e1c34f870f0de2 0x181431b40698e8a) (w 0x12fc4ea83cf0786 0x83c0ae4691882a 0x1a443c882bf0462 0x4442a0855b0ad6)) (q (w 0x1e1428c80330442 0x1a142e4420f8cda 0xfe41ad878d08a2 0xf0c221863709de) (w 0x117c1d683cf07a2 0x1e2425f89c713aa 0x1e1428c80330e8e 0x2a4c2a143cf8f16))) (q (q (w 0x64c11081c30462 0x1c42eb84408b93 0x43c2a28527017a 0x240c2ad856b0b92) (w 0x1e440c986010a82 0x1e1c3a2820f079e 0x146401982210d3e 0x1a426a866d0f0a)) (q (w 0x1b44378870f0e56 0xd82034c795116e 0x83e12b825b0d6e 0x1a21e7c07d035d) (w 0x2752034c6f912a6 0x10ba220c3050792 0x7cc2af45c98806 0xbc417a455f83d2)))) (q (q (q (w 0x22a40dc833485e3 0xcd61fd84a885eb 0x26ba2ebc8191091 0xa5452e4685875a) (w 0xf42348c5471602 0x151c58089d5052a 0x113414a84f28de3 0x1bb2450ca3d0996)) (q (w 0x280a499c1050996 0xca425d49758342 0x1192194c4e109ca 0x117415884bb93ea) (w 0xb6c08c44e188a2 0x119208cc84905ae 0x17bc08c44658562 0x5cc28c82211032))) (q (q (w 0x1bc452c855e8233 0x157e3a38789097e 0xfec30085c309c1 0x1e1c336855f0f22) (w 0x120403482210d3e 0x12f2270c70f0282 0x2a040fe81970bd6 0x1434481887302ba)) (q (w 0x1d143c883fb0c02 0x504110869f0f0e 0x27541e18636832f 0x19b40cb84bf041e) (w 0x1d1c3c4878b0c0a 0x1e343c7817309aa 0x18042e1845c832f 0x22dc368420f87f6))))) (q (q (q (q (w 0x1e3c23a876c8abf 0x1a7c3c387450232 0x1e1401980690382 0x1e342af870f0f26) (w 0x1e2c27081968233 0x1db20cbc78d0e1e 0x22dc368819708f2 0x1e1428c80330232)) (q (w 0x206208cc7950e56 0x6ac52841978442 0x46637c811889c3 0x29e22afc11b14f1) (w 0x78433047898996 0x26160628680916f 0x264611d823f0691 0x1f924d8c26105a5))) (q (q (w 0x202c30f49f585c2 0x280e2ee82369017 0xf9c17083630fc5 0xce42684a5187d2) (w 0xccc14a839294bb 0x18ea540c4f309e2 0x18fa536c91114da 0x18e2488c91112ee)) (q (w 0x2bda4bbc63f044a 0x18da085c10b001a 0x44444f4a93897e 0xe6e1cd8342913f) (w 0x15fa206c7c70819 0x3bc0ea457f807e 0x2354112886895cb 0x2bde24887e491ab)))) (q (q (q (w 0x2c0e32e810b0439 0x87a582c5890a01 0x137a583c7150d16 0x27ca584c40b080e) (w 0x7740ec49f388ce 0x2c2e0b08233021a 0x2b6e10a8adb0215 0x2b6e56d85890cb9)) (q (w 0x2c363c3869f043d 0x13ca587c1b90cb9 0x3cc5724b118992 0x2c4e1d8882695cb) (w 0x87a48ac9150fb9 0x87a58ac7730d36 0x2c5e10587c10d6a 0x2c6628981730b95))) (q (q (w 0x19fa47cc8f90391 0x7843bf48b7916e 0xd8c3364b1b8dde 0x2c7e1e18500963b) (w 0x3400380110b3d 0x460c2861e801b 0x13c205ec0bd0a4d 0x8a41a344ab8956)) (q (w 0xf4c28042298686 0x2c860888aa687a7 0x21e42d481870cb9 0x2c961b1881e9647) (w 0x2c9e39081410fb9 0x1bb2594c5110cfd 0x14543f24b2b820a 0x1c740a087d8965b)))))) (q (q (q (q (q (w 0x27c0418ad4965f 0x404082818c8107 0x2cc6501866e831b 0x1142599c2570105) (w 0x1bb259ac67707f6 0x2cde08284c7898e 0x13fa59cc137046d 0x2a044ea4b3b9502)) (q (w 0x1f0c0064b3d897e 0x19141ba877e801b 0x2d061ba8720967f 0x198a502c1e91409) (w 0xdd43f54b438442 0x2d0431e4b458cb2 0x18cc0f887e49683 0x2d2650486c2968f))) (q (q (w 0x2d2e32c83650f29 0xf9a410c821168d 0xd943274b47967e 0x2d3e0a087de969b) (w 0x1c8a0acc67502b1 0x171c3bb4b518442 0x19143bf861f0ef6 0x2ab6556865c96a7)) (q (w 0x25225aac1ef1679 0x2d5e5808547052a 0xacc404832b0499 0x180c219882d05b6) (w 0x1332126c21b135e 0x4bc57484cd820a 0xc45484b5990f2 0x12d25adc1d906b2)))) (q (q (q (w 0x12aa215c92d0856 0x109c3f644ab8846 0x10b41ac442792b6 0x7441a6842e885b) (w 0x12ac573842709ce 0x18ca213c3150856 0x96c1cb442b93ea 0x7bc17e8a4e8957)) (q (w 0x139e5a7872285fb 0x279c51680311535 0x283409d842e8063 0x72c0a389e504ea) (w 0x1fb610b8219034e 0x210a4fac27106ad 0x11a40c1849d10a2 0x197400385b08307))) (q (q (w 0x53c4ba818310a3 0x11cc097844f116a 0x113e40c88f08307 0x1162478cad316b1) (w 0xfec1d685c312aa 0x109c35f4a0d8282 0x108c59e81d9095e 0x12fc58085470852)) (q (w 0x1ace35986ec884f 0x12fc2a386bf095d 0xd641468396949f 0x12fc4544ad386a6) (w 0x9541558980967b 0x9cc2c78397101e 0x6dc2b342738006 0x10cc227458f862a))))) (q (q (q (q (w 0x76c13985b09303 0x171c30b4273916a 0x2d3e39087190e3a 0x29e45acc12d1451) (w 0x2b1c2674b5d8202 0x4b43374ac79272 0x21e411b81d703b2 0x2d860f5885096bf)) (q (w 0x24aa348c6911451 0x4c4041492b8866 0x27c1a981d9061e 0x17f621985fc8107) (w 0x2ace4dc8ab314f1 0x24325b1c1750d55 0x2ccc13c490d87f6 0x2c7658e88209667))) (q (q (w 0x2276318889d0fc5 0x2d9612282a715c9 0x2d9e32983650f1d 0x1e3241ac8350c19) (w 0xd943874a27944e 0xd943364b698c7a 0x10c4264b6b8c6a 0x2b94092838496db)) (q (w 0x2d3e5a7863c96df 0x30a5b8c0571099 0x4f401c4b7380ba 0x4f6055854a8073) (w 0x19322a5c15b0b4d 0x26454a45a78136 0x8b6110822c8c9b 0x211242ec00f10b9)))) (q (q (q (w 0x34401948458442 0x2dd609784cc952b 0x23da419c5171065 0x89447148f78a1e) (w 0x24ae287892a91c7 0x10f25bbc3c509fd 0x6b4259443d880e 0x227e115889e8967)) (q (w 0x12ea58cc22b1631 0x145c2b844bb8812 0x1aae28a86aa8ae3 0x29422e5c2230b95) (w 0x8ac47c43db87b6 0xbd646d82f491f3 0x2172114c3dd0451 0x88457a485d8026))) (q (q (w 0x20ce112883294a3 0x16da262c4c516ed 0x8942b843dd87ba 0x16de28985ca8ae3) (w 0x286a2e5c0a71579 0x211c18f832f04b6 0x1d844f087449437 0x17423f4abd8476)) (q (w 0xec0d387ed1162 0xcf410c82170ea6 0x2a223f6c84d0156 0x2c8a544c7170056) (w 0x86410b8153033a 0xf4a57ac2370c12 0xe1401f8aa30756 0x13241c9824f04aa)))))))))) (q (q (w 0x4dc27884f71296 0x280c08581a7025a 0x32443c8219042e 0x6340978237019e) (w 0x56c11b8af5025e 0xf4e069860907be 0x208a551c1550215 0x2b6c2ff4af5906a)) (w 0xf4c0f581e703de 0x1e9c60910f2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(6,1080962878159519856),(8,1085480771773636624),(10,657604719695413264),(14,1324114368627269655),(22,68915671629080378624761991),(24,599232500034174211926862971030),(25,1835103),(26,16980336853),(28,128103306305670),(39,1094493471136465043),(49,8486511180284925698087),(52,117660227911766),(63,14429921343),(65,601704149019882718219608490137),(66,68917073721256414755258518),(73,84122774093878),(78,100616656593031),(94,14942272563558670942214),(114,80273610948643),(118,194620672491619),(119,873790146729820294),(120,873792345753075846),(121,873796743799586950),(122,124804368777350),(123,26911473698),(124,873791246241448070),(125,873793445264703622),(126,873797843311214726),(133,1026919682631098536),(139,6125540270296251815459789973307426),(140,117660630597718),(147,106115221495975),(148,12885680192),(149,20106865613482366968483541731550371862),(151,139104932995265),(157,131957033476281),(158,118209782366271),(161,163834346553387),(165,102266259734699),(166,95669055742090),(167,1974499),(168,837769589873303595),(172,98967590600860),(182,56524108186546687029100686),(193,42041764588987667476736490867946487958),(197,7084382987553988771984),(198,1080963428250927248),(200,93694038682141518159069203),(203,227057741840443),(204,3689610053210534592530),(205,4206308040657774854162),(215,837769598330101906),(216,1089971177462849682),(217,1089973376486105234),(219,16309330130),(221,8412728724089973891266),(223,1089991520709853330),(231,963870386017198219),(248,12987016787982040104977),(251,869297544836251801),(253,1121509569329463449),(254,27448344610),(255,1008905284121591904),(257,1116998273120706712),(259,9150454355355390812312),(263,316947410622438425180424880170),(264,916185041101089603360561643579),(269,4464548966684519170110),(271,6711361570),(272,516155),(275,12953501750),(276,56826586155609843855182518111602655238),(278,1751935443647512622),(284,80273610948675),(294,174244678749431240544524034151255879729214),(305,12886089792),(307,30226318708690562383929350),(308,846849518089057878094811643976),(310,14161174670),(311,972895730502123655),(313,2765605501618170512586353474835648910785183894),(315,977398780709625990),(316,1035941177416278150),(317,1035945575462789254),(318,1035945575865442438),(321,8265136760399987286172),(322,163354646046384696539016463816118745096239),(325,8486470663288824971407),(328,136903225057464),(335,450409445861187618),(340,113263389532298),(341,119860459298954),(342,34156139337730742043402257),(351,11437499272096421175334),(352,16980541669),(355,42041541450292866240817862771479756936),(356,972895731106586831),(357,13356582241024900415530),(358,67707852753721205614714937),(359,14630510679),(360,15033966688),(370,8412670175645416308881),(376,8892357580805304238225),(378,623997044361407791257462661287),(379,1080981022584717456),(380,1139534415615557826),(382,76171514204269011489185942),(384,9039931532844889342146),(386,9187505493132019597506),(387,2332724718724998253256492586385414),(388,9187564044322335940742),(389,299616854830487293131156373538),(392,13893132383),(393,626472924476876542457144828104),(398,981902380739747986),(399,1089988771796639890),(400,1089990970819895442),(401,1089990970954113170),(404,113652751997893262736949304),(410,13651108587333000773682),(430,12618009843415447429145),(432,76473745596115677668245698),(445,139102919409821),(450,873799495061913738),(453,9187505488733100589209),(461,103366625983821450863894550),(465,8929206035155875651785),(466,1035933475129811008),(473,30226576990133590396829762),(483,8412728729037172129949),(485,1035926881885814886),(487,950361788171845811),(488,9335079443521531822237),(489,73147908162446157459234863),(491,1581151),(492,1139534415615705178),(493,871584749912737490003192111121),(494,34760233285634986286137366),(497,34154552728566677006131222),(502,1049465171377447046),(510,13872496542762679066649),(511,194621209362531),(512,133605428519059),(513,1982691),(518,1089970077414260850),(520,38689094494803559316799526),(531,5132066197314203682898762268074136),(533,1135039057157169233),(534,1040449725516800150),(539,36573880323514957749043234),(541,4132543606553617956898),(542,540489686490611746),(543,9150620988537844391975),(544,76473745663674071534739650),(550,1080992019110232232),(551,38690090808160015501213752),(552,13355929156955920621615),(553,1089990971155439762),(554,8412728726839155589314),(561,490950640211165218),(562,200118633341003),(565,139102986543277),(566,9298239989222181544106),(567,131957301805228),(568,138554371711148),(578,1612398074985767010),(580,2596448044912654372142095438168120),(581,1040450275608486035),(597,9150593986187239162008),(601,134156727574675),(605,61579966644258),(606,13726043988680449474610),(610,139104530211029),(611,1139544312495120556),(614,1139547061408899245),(615,1117027414004367540),(616,9298262511619103187123),(617,1135043461982617780),(622,911162559004888571988586995760),(624,1094498968963309715),(627,138550947733547),(630,1914089222441812010),(634,599232499111764944048062873743),(641,100615448510550),(642,76473561164692741804105885),(646,233105055793214),(653,1751936541212688390),(654,1035929630799093894),(655,1769950939722170374),(656,95667175825457),(657,91277699689437103546294314),(658,1135013220849098798),(659,1823994135250616326),(660,26039058466),(661,12550791341),(662,7084382990303103352984),(663,75264635363109006095352008),(664,4722803383716721328190),(665,118207567044679),(666,11806425149669825175577),(668,3318031),(669,1035947225669755014),(670,19797934114),(671,41376927422658410936198717563786805270),(672,237503102304318),(673,916111901088998416896095567906),(674,27112800290),(675,1139547611231617208),(676,1121530462734844057),(677,1080969473349263407),(678,477436539975327778),(680,299615645461923308781659619353),(681,13651113095330943262770),(682,11677450286),(683,166584602312766),(684,105565331505215),(685,3547439),(686,138555109933185),(687,73146875104243433854066857),(688,128107534688406),(690,69519986937908557633470598),(691,1094500068475199638),(693,3547447),(694,1135023668021756098),(695,3187015),(696,36574175493948579860906031),(699,1135012666797334575),(700,3547457),(701,38689094494807957900247062),(702,247613398103517356855681761286),(703,130305953980587),(704,14942313105852063088706),(705,1035908187906162790),(706,15052993570294320398402),(707,1089951383434608754),(708,15906332845),(709,16711983320),(710,564559297937638673671957897362),(711,133605361377430),(712,14698561611),(713,2810177),(714,3449175),(715,3514711),(716,264948790558054204299589271594),(717,3514715),(718,837768498281513018),(719,1080944184179867760),(723,118207634554904),(724,9335169527061635563692),(726,85771705991302),(728,8486326530506415587462),(729,35063091988392191935791142),(730,3449191),(731,544987236320862256),(732,873801141846098054),(733,120960977674453),(734,136355549028417),(735,9150675058121249792105),(736,13245041498890371907606),(737,3416427),(739,299615645461932319828600889361),(740,1089998668676251814),(741,873798944500670602),(742,8486321992267675230262),(744,1116972981198831736),(746,316946806048744554688426737712),(747,2596448044912654372137697391657008),(748,12987052816778924646425),(749,684627416971264024),(750,12550807725),(751,3449203),(758,80273610948714),(760,12550774923),(761,1013426478418231360),(763,1013428677374484683),(764,125903880405126),(765,6863017558368784269427),(766,316949224232528776009104212016),(767,1139547061408858292),(768,228707009282110),(769,230906032537662),(770,1884387),(771,235304079048766),(772,2064577),(776,136355885244595),(782,837771247530205330),(789,132504104665261),(791,1878064824006098994),(795,9003105606939157643476),(801,121506236194840),(806,100615448510488),(814,1026919683100868776),(823,8412557571359201657000),(834,8154037394664548139070),(836,819735405792378934),(838,837749804301860922),(840,626472924476872039955284033719),(843,12550529163),(844,12886155328),(846,113259496685702),(848,14315123807345938333762),(849,981864992377716826),(851,1008886590141939808),(852,176480206962750),(853,34155991763781452579602449),(855,139104395993293),(857,139104597442737),(859,133605831188693),(861,133605831123122),(863,119861331779735),(865,138550546104488),(876,139104060088499),(886,139104597442732),(888,76473745663674069454094493),(892,15101247574),(907,118211594018951),(932,105565599940671),(937,95669055742095),(961,8966135553199758000274),(964,626472924550667999259517182118),(973,1139547059932258483),(981,123709756661965),(991,98967590600810),(1014,72543888073575803838193838),(1015,8264925050529462878257),(1016,200118431989836),(1017,864786795631353905),(1018,196819561537603),(1019,196819561537571),(1020,1026942225639678146),(1021,995415378779332754),(1022,1445712661903589414),(1023,986406528444915883),(1024,9150621011627119288416),(1025,9150621011629736509529),(1026,9150593972441799458873),(1027,9150666047626010296409),(1028,3449209),(1029,1080977169931051089),(1030,11806425166163170754577),(1031,9150593986187708997784),(1032,1135028616763613340),(1033,1040449725517127830),(1034,299616552525231895232242720785),(1035,13872496542763753201752),(1036,227057741840446),(1037,316949223900415307494430392345),(1038,13892763787),(1039,38690090862203211029659704),(1040,623994320662247343612918169662),(1041,4722803383716452892734),(1042,8855473062466563088465),(1043,3689727158896883679266),(1044,3481959),(1045,316947410622438425180156444710),(1046,36574286196931022201487422),(1047,139104328556725),(1048,120960977592459),(1049,1441214007528063023),(1050,1080949682140356689),(1051,16308986003),(1052,537330963897042314827213799568),(1053,100617260548135),(1054,11437526296992653131814),(1055,11745280135),(1056,73450730012249808406995078),(1057,9335115476167445512386),(1058,11142315338119512449038),(1059,120410617790602),(1060,8356652372349728772538716756885552),(1061,8965991420966902775942),(1062,14429905038),(1063,450396249506594822),(1064,569521333595312034896233693334),(1065,139104596893867),(1066,1116978479696191577),(1067,8892357587952331268290),(1068,1139547611231568050),(1069,9187573042176412975271),(1070,13087727702),(1071,105565331251263),(1072,3514721),(1073,3449143),(1074,138553096585311),(1075,138548264124550),(1076,864771402066083904),(1077,9335079445721964413122),(1078,133605428519127),(1079,626472924403071551764199841986),(1080,139102919450829),(1081,3481903),(1082,255044362479333145473217339406),(1083,120958292828307),(1084,2072805),(1085,1008886590477484128),(1086,9150566928848098377817),(1087,1094477526070509718),(1088,5030631862445970800566977033601070),(1089,12885426222),(1090,119861130412127),(1091,8412728729038447247554),(1092,981902378725531702),(1093,125908712865887),(1094,14765744323),(1095,75264598406562216347639958),(1096,118209245438099),(1097,3383607),(1098,28714386540302495658483734),(1099,28714386544808844065030166),(1100,16980418780),(1101,3383639),(1102,7464540824944162680326647521746992),(1103,38689426680315922522431502),(1104,626472924366146514227314466984),(1105,9335079443522806939842),(1106,9150593984536427307062),(1107,2892119),(1108,9187577558973266985127),(1109,968374534997622918),(1110,986407080079573139),(1111,105562915332160),(1112,7932924192900087103622),(1113,11745280139),(1114,14430003350),(1115,1116992773615525945),(1116,968374534997680271),(1117,13892968598),(1118,1139547611231699122),(1119,139103322202322),(1120,76473745654665222408388792),(1121,1139547611231748312),(1122,136352327802993),(1123,136355549806721),(1124,136354475802753),(1125,990912328639307915),(1126,8929260079443331440723),(1127,13208413754460270542886),(1128,1089973926577488018),(1129,12550791307),(1130,7084333430913241235519),(1131,1008869545362612320),(1132,1035923583082487942),(1133,16711983288),(1134,842274297670213779),(1135,3481969),(1136,14697603155),(1137,11806492703664302841873),(1138,7600842267176534622342),(1139,12550856851),(1140,8486484158686758821927),(1141,62266837853094002279137414),(1142,6288294749435315912083111810482198),(1143,1794243),(1144,9335142504910961467575),(1145,1080992019110232231),(1146,138554371571884),(1147,13577348635934797389872),(1148,16624574905800796888285198),(1149,1531955),(1150,9335174027911947329752),(1151,450396248902615046),(1152,113643749955256794804297784),(1153,3416435),(1154,111225640025577860217970735),(1155,9187564045973885362352),(1156,1116998267818156087),(1157,1896078671618916402),(1158,916185046192899940984959098983),(1159,12550594707),(1160,1116998270905163831),(1161,13872496542763753201720),(1162,1116994973847191595),(1163,136902151110825),(1164,93695551328666912121282582),(1165,72846193360509896266252482),(1166,14161502355),(1167,188431),(1168,139104395952305),(1169,13208332681418425950255),(1170,255045269358192319330250965014),(1171,4908912642396202648349303235002568),(1172,138553499058305),(1173,111225640025575111036100625),(1174,1121502422369714342),(1175,113643749955255696299327544),(1176,16980476021),(1177,139104932987061),(1178,16979501149),(1179,16980344949),(1180,1117027414004408500),(1181,139102919475357),(1182,139102986346675),(1183,1094493471136735379),(1184,3481963),(1185,1121529913046393045),(1186,16979501165),(1187,968389382498336903),(1188,128106997809320),(1189,1103514963975757970),(1190,106115154444457),(1191,3579091724402445123609),(1192,13355960682153647882282),(1193,14362878038),(1194,16980344941),(1195,9150548930945954291766),(1196,74959009283906837427200087),(1197,1121523865061171383),(1198,1008923974476701785),(1199,1117015863091470423),(1200,12618090910408166268950),(1201,1089987120784113843),(1202,1085491220020134095),(1203,113809252540462),(1204,123709756678346),(1205,139104932823253),(1206,1080959577744744497),(1207,1080943079768596527),(1208,113643491664804369251631160),(1209,5111783787408652626005325860470984),(1210,1139544311555612853),(1211,864786796167815192),(1212,13892903047),(1213,1013428127551529110),(1214,133605361377482),(1215,15101067328),(1216,316949224232528776009641082936),(1217,118211594494102),(1218,2064537),(1219,1035947775424774239),(1220,1117015867252736089),(1221,69521204589670402503540930),(1222,981902378188660782),(1223,981902376712265752),(1224,1540282755446235158),(1225,105564525297722),(1226,8486186851289478258712),(1227,1080983771698561119),(1228,7084387452663326171179),(1229,105565062168634),(1230,113643749955257344492765209),(1231,73450324125320197635760262),(1232,7084382990303170535576),(1233,963883580156289113),(1234,16308986039),(1235,36574175471422335386845231),(1236,133605831172309),(1237,139104597319899),(1238,136905573990569),(1239,4722803383716721393726),(1240,936862535503691847),(1241,616567892894588977933727752392),(1242,1121520017039089872),(1243,15100919854),(1244,8486331036855090659496),(1245,13208413754460270772294),(1246,824256049930616982),(1247,316941969976585270539126980630),(1248,950360688727310483),(1249,1121530463808970968),(1250,9187564034979104710865),(1251,139104933011692),(1252,1139547611231781084),(1253,614085967264501865862003212471),(1254,9298276039463033012434),(1255,1040450275608510671),(1256,75264044999737504878420162),(1257,1103483076057931942),(1258,139104933011676),(1259,133603012305043),(1260,14765744211),(1261,103371275130783227987025942),(1262,1089990971021205705),(1263,133605428519125),(1264,12618090910408166268998),(1265,76472970792329437045653698),(1266,6752183951195412414550),(1267,1035943925054292115),(1268,73146875099735434166681735),(1269,16980541533),(1270,1094481374629412998),(1271,139104060285131),(1272,118761685926041),(1273,76473745654669620723523789),(1274,1040450275608486038),(1275,8929206035155875692742),(1276,16443203765),(1277,11678195758),(1278,118761685827737),(1279,1139544311555875029),(1280,139102986313901),(1281,106115422945453),(1282,1139547609419407541),(1283,70428415467721786926940354),(1284,12550856885),(1285,13624631435),(1286,1032518461565330853305585721391),(1287,15200693613227263066160),(1288,1089988771796639931),(1289,9298280542513911234761),(1290,8929264583050610270409),(1291,130306893635789),(1292,1670892643272114214),(1293,8929210537655386914954),(1294,73148129640483477639512268),(1295,11677728814),(1296,626464155521392693811075334200),(1297,626472924403071551763864158402),(1298,25032425506),(1299,1008923974476578905),(1300,136902151168176),(1301,139104530170037),(1302,8929061901822569136274),(1303,1089998115900416135),(1304,9039994588188481601682),(1305,9187505488733838868674),(1306,1040450275608289415),(1307,76171514204269013838307544),(1308,623997044361412295409798979800),(1309,1121514518809747640),(1310,1139547610493149365),(1311,616564265785070719723181252782),(1312,38689906390261073732845630),(1313,842273746773524627),(1314,1121529912375042229),(1315,1121523865061089449),(1316,1121523315305275561),(1317,1630433364417462314),(1318,9298280542513306992820),(1319,76473745663672971553079447),(1320,11437499272096421175318),(1321,702645111263797335),(1322,133606099534002),(1323,626472924476817990714052501698),(1324,139104597450925),(1325,1026941125591122120),(1326,9298262516566905512115),(1327,136904768422005),(1328,76472970792327787375558850),(1329,8006463442074871758910),(1330,13208386729564038815814),(1331,9335174029561080512725),(1332,14429839495),(1333,8080642292014189273231),(1334,1116992773347090489),(1335,9150404798711757217846),(1336,133605831155925),(1337,10268860558),(1338,981904030141407378),(1339,106115221545133),(1340,8929061902373466046630),(1341,1121523865061097589),(1342,38688024552122086167093270),(1343,1139533865859899488),(1344,75264635291046463315312792),(1345,8560298174177856389209),(1346,14429610126),(1347,842273747042099351),(1348,73148055835457595490033799),(1349,873796744135131270),(1350,8966135548799832473746),(1351,873801143792361606),(1352,8486470663288824971398),(1353,76473745663672971553325268),(1354,1253471),(1355,1094498968963571890),(1356,73450582456316567458594962),(1357,599232499111764944048062873734),(1358,3579091739248066830398),(1359,1687745),(1360,9187568539678377894089),(1361,1067478468093370536),(1362,139103322202314),(1363,13208386729564038815782),(1364,9335151502766045298844),(1365,12953436206),(1366,6789212565475876470904),(1367,106115154485424),(1368,105564861546560),(1369,599232499111769452597506064552),(1370,69521204589668203077222534),(1371,75264635363083714307678375),(1372,12282126478),(1373,75264635363083714307678358),(1374,12618662935181008764995),(1375,16107708528),(1376,1135043460975173737),(1377,113811735830675),(1378,118209782341771),(1379,9150688575523980214422),(1380,1117019159009247337),(1381,16644579448),(1382,846818694760842776950768074774),(1383,846824135148410040490903928854),(1384,16107561072),(1385,74961665925842512922214550),(1386,968375087236792473),(1387,139104395952301),(1388,13651113095330339184727),(1390,18777556488058129388781529377171193862),(1391,106115221545129),(1392,5050884559977374976086224347422914),(1393,41875732793879927379801613684080050376),(1394,7158165463545855164550),(1395,1099011914909573335),(1396,1026923531660001448),(1397,102816619511955),(1398,103367622207080622914215958),(1399,101167351849095),(1400,9335169527061635563697),(1401,968375087236792467),(1402,594258372277186309802670358590),(1403,111230473644493319980056624),(1404,113261778665640),(1405,1035941176207073319),(1406,1035913679893553191),(1407,102266259095598),(1408,1139547611231748280),(1409,1026923531458674856),(1410,139102986395821),(1411,1523770),(1412,1693423836756484184),(1413,53175245572228331539964294621739474958),(1414,14362001466),(1415,1103507265045233832),(1416,1139547609419653304),(1417,247617327739705981197699530786),(1418,1687610),(1419,16107659376),(1420,4464621024277013389359),(1421,1117005969499889721),(1422,41875550175415216631718218441396305982),(1423,139104060399773),(1424,108203104088588605979025455),(1425,626472622208311951479354564780),(1426,316949224343182218854067060792),(1427,1116994970222714923),(1428,136349911883873),(1429,139104597442741),(1430,138554572284001),(1431,1080966172666880043),(1432,68915893003520612515602600),(1433,313095671084377735347016511341202330681478),(1434,896338107433145284539848286255),(1435,139104530333877),(1436,128106058154153),(1437,76473745668175471400386712),(1438,76473745663680668939780263),(1439,1117005967486885977),(1440,9150422813660022513722),(1441,12483526719),(1442,1135043455740551257),(1443,871584748658466996424765325404),(1444,1135009922716893352),(1445,1135024764042879065),(1446,8486186877131357364311),(1447,41210936217145907191265543005888004152),(1448,16912957503),(1449,5030631862445306618696730487275576),(1450,626472924476799973565153075352),(1451,9335174031208804188328),(1452,1121502422369640615),(1453,69521167673662056447795350),(1454,75264561364439336561860777),(1455,76471679376112044857458838),(1456,4665518767835295246884051543752854),(1457,316946806048821131826755395601),(1458,66196326490279354777616518),(1459,8855401009271242760281),(1460,7896044216647773003834),(1461,963856092365594713),(1462,14429904911),(1463,8523269561548874596490),(1464,118211393020043),(1465,13892763783),(1466,1139543762806513837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e256dc18d15e1 0x19e2578c4fd0372 0x18042e1867d166a 0x2bc422f86630442) (w 0x56c56d847302b2 0x56c56d862b030e 0x182411b80d30192 0x10cc355418787a6)) (q (w 0x1c8430b81750c57 0x185a578c71d0e32 0x1c7438c87211256 0x26bc2d2822111be) (w 0x10e418545a587ce 0xab4355881508c2 0x1c8430b863d02ea 0x1c2438f868b0e2a))) (q (q (w 0x2bd4110871b0e3a 0x10e426681588873 0x61c0ee81eb03ce 0x34c06483d30c12) (w 0x5661ef80cf1312 0x2d720c3c10d03a5 0x11e438641d383de 0x208c23c880a8873)) (q (w 0x34c21c8221102b 0xf4c0e98ab3025e 0x18240ac81ef02b6 0x289c0a0841083a7) (w 0x5bc0e98b690442 0xf7c53c810d046e 0xf4c0ac80cf03de 0x6360c68aae83a7)))) (q (q (q (w 0x4bc0ad80d303a6 0x2b920acc60902b2 0xaf406080a70082 0x4b423781d904a2) (w 0x3fc4eb82370a02 0x74e5b283a88083 0x52c2d283ad0081 0x33c4c4815b01fe)) (q (w 0x5644d280d307be 0x10cc5b140418c12 0x202c5a188228297 0x32402083d388f2) (w 0x33c4c489a501a6 0x8da020c15907be 0xeb444c865d1402 0x34c0ad89b90b4a))) (q (q (w 0x26243048159134a 0xf4c02083df019e 0x5644d280d30192 0x1061ef80cf1312) (w 0x18c43f181751139 0x140425b845f09c6 0xeb440488df09fe 0x8842d286030a1a)) (q (w 0xf4e1ef898915e2 0x1c7415689451339 0x1c3c30b863d0e42 0x208c1ef89890442) (w 0x202c1f585a31012 0x1040ee83d308f2 0x18240ac89a501a6 0x1061ef80cf1312))))) (q (q (q (q (w 0x324156c4750cd5 0xf4c0c6804087a7 0x33c5aa80d302b6 0x106304815907be) (w 0x2b6c20187ed046d 0x16920acc0d3134a 0x6340558ac713d6 0x1824020815901a6)) (q (w 0x204c47543d382b6 0x16960d9800b00fa 0x28bc2d2813d1029 0xcf442e80ab07a6) (w 0x1040ac80d3031a 0x32442a815b0c12 0x12b4554413d819e 0x2b4c18a827302b3))) (q (q (w 0x2ac302847f13fe 0x56c1ef80cf0192 0x4f63048041027a 0x19aa0acc15903ad) (w 0x4f6064813d08f2 0x30a139cb6116bd 0x21e413943d38516 0x3fc0c184cc84e7)) (q (w 0x21e4504847304e6 0x75c4b18b5a84e7 0x7ac16088508fdb 0x1b62160cac70fda) (w 0x79c55781d7092e 0x9cc23a8b750582 0x27fc1ef815884e7 0x2aa20acc3150c0a)))) (q (q (q (w 0x5640f581830826 0x9cc4ff8ad3062a 0x33c06483df0c0a 0x182402080ab027a) (w 0x4f609e847302b6 0x2ac0acca0316bd 0x16945ac8ab28307 0x21740c181b3000a)) (q (w 0x7bc0ec81d7067a 0x34c097818d0156 0x60c2138b3c8307 0x4f40f7812f03b2) (w 0x18241ef815b019e 0xb42020c0410156 0xc2a09ec04101ae 0x124426f82d905be))) (q (q (w 0x20243d486a50e9a 0x60e28688df0c06 0x2a8c0aa8b231299 0x17fc43c8219042e) (w 0xee41fb42739412 0xb7e07086808583 0xf72185c247095d 0x2b04227442787f6)) (q (w 0x169623c8780892f 0x113a36cc9910e89 0x8da3d4c95d1002 0x14960f5813d0a4a) (w 0x9443f6c1a701e5 0x15402d846d0426 0x1b0a0b6c14502da 0x198c10b819d02f2)))))) (q (q (q (q (q (w 0x2c743db42138442 0x84e0bf87eb0426 0x2d2439182211041 0x84c06c89890f6e) (w 0x1f92109c17902fe 0x2b04272446d892e 0x1f940f885a31012 0x3743f587b70c66)) (q (w 0x7740f689890d02 0x1b942928213046e 0x5b43614213827a 0x1b9423d821282db) (w 0x18ac3894213827a 0x88438e87190c2e 0x1c3c1b18712892f 0x84a292c221092e))) (q (q (w 0x11dc372421385be 0x2bfa109c13d0426 0x5f436142df88ee 0x35c3db45a382f2) (w 0x1b94387c0410c57 0x107401082669027 0x1972133c9bb0043 0x5d431448159406)) (q (w 0x46c36148218fa2 0x29dc0eb81d9033a 0x7ac11a816c8d87 0x84c05586c303ce) (w 0x94c4e5416d9026 0x2b0455342358486 0x4343f487df0fae 0x67c3f280ab145a)))) (q (q (q (w 0x180c2da85a30426 0x2ac0eb46c382da 0x2d4440986c310a3 0x1b0e11b816d0426) (w 0x7b4315cb450c55 0x7740b68b5108da 0x1c4a236c7eb0d86 0x5b45a846c381ae)) (q (w 0x168c0d08850913b 0x22743878001046e 0x202a0d0c46d0426 0x2154338421388fa) (w 0x884315898088db 0x7b40ee816d0e46 0x5b63f287d70342 0x1faa0d0c4170821))) (q (q (w 0x4042af416d82da 0x157e06e8b4e882f 0x5b60b6847b1025 0x5b60b684771025) (w 0x5b22d1c1eb082d 0x2bfa139c9a504e6 0x1c8209ec273027a 0x208a292c2210a4a)) (q (w 0x5bc55742138426 0x149611085250b3a 0x2abc400816f0305 0x1ec43d987b50c4a) (w 0x2624292821303fe 0x29dc06b80d3019e 0x60e09e82730b46 0x8b438a868b0a51))))) (q (q (q (q (w 0x202c411422d8442 0x7fa315c0d30a4b 0x2624116862b15be 0x8bc0e080d7019e) (w 0x11f453b815b04e6 0x60c09e860512ea 0x1ea43da418382da 0x8b423e85250f62)) (q (w 0x70406b80d31312 0x4f40ad8273045e 0x60e0c181ed03ba 0x5960b289d30dd9) (w 0x1f8c3c783630f61 0x202c06e867a845b 0x1c743d882211046 0x5bc0bf84968a4b))) (q (q (w 0x7742af8662892f 0x157e389859d14ee 0x16742af81ed14ed 0x8843908497155e) (w 0x125e09e82730b46 0x7fc4c081dd14ed 0x12e413341ff8f5a 0x1efc219881707f6)) (q (w 0x209a133c3cb081a 0x16fc25c86ad0eaa 0x774227881f1302 0xacc16d826714ee) (w 0x2c240ff89af1046 0x99e30185b51012 0x7c431880dd0cfd 0x37630388610f6a)))) (q (q (q (w 0x79c0828165155d 0x168c24b80dd04ce 0x60c09e833d04e6 0x240421b416582da) (w 0x79e53b81dd089e 0x34557817f0425 0x208c2f782b303ce 0x1ec40cb8221135e)) (q (w 0x1f8c3e887e10e3a 0x168c0b286b50eba 0x1c320b2c13d04e6 0x7ac56f417f8442) (w 0x1d041268776832f 0x2024584819703fe 0x25d424f860301ba 0x59423e817f0c0a))) (q (q (w 0x14940b68273027a 0x37609e827308fa 0xbec0868a190951 0x2b541a981d9031e) (w 0xfec219809f03da 0x1c7c38c871b0c7a 0x19441308a6482cb 0x2ac06783570caa)) (q (w 0x98408688ce82ff 0x7b41ab81d9032f 0x10cc0bf41e7813e 0x180c2da837506b6) (w 0x36433b417f8442 0xdd40b2817f1006 0x9cc0c180dd06b6 0x984055835682cb))))))) (q (q (q (q (q (q (w 0xfec30185b50836 0x1ebc40087b30442 0xd6c0b287130f5a 0x2b2c139818301ba) (w 0x20c53b859c82cb 0x5fe31e81ed01b2 0x180c2da81e7167d 0xd6c1ba817f0442)) (q (w 0x5fe23e877108fa 0x2b540418a770cb9 0x1eec40181ed01b2 0x5fc565408386b6) (w 0x9cc0b289750106 0x5b409e81830c0a 0x25d43f0408381ba 0x43408d882b001a))) (q (q (w 0xd5c53b81d904c2 0x201c110809f03da 0x18143e887d90e3a 0x9cc06e808306b6) (w 0x35c0b6813d0306 0x3423b813c801b 0x3423d813c801b 0x20e0d38af2801b)) (q (w 0x8d206cc1450215 0x22b206ec24f048e 0x31c340413d814a 0x5b60f289a682cb) (w 0x160c434859f0bb6 0x1ce40a5861882ff 0x22020a5c2250e6a 0xf7c0a586c903ca)))) (q (q (q (w 0x4c446c418392ee 0x6a42b2887e83cf 0x7fe16a89b083db 0x84e0d380a50b61) (w 0x1cb432481e51301 0x239c46a42358f3a 0x237428e8a4284cf 0x27c4f24095812a)) (q (w 0x20b4195882684e7 0x103621987f50fee 0x125e0ed807d1459 0x98a28ec5651485) (w 0x14960068183001a 0x1b2429280cd0295 0x79c599414b801a 0x22c40ec80c500ae))) (q (q (w 0x27c426835700fe 0xdd4395863f012a 0x340a5835b06c6 0xd0c4ec86d2812b) (w 0x1b44061808715da 0x176402983ad109a 0x17d444d88610d9e 0x7940c184e50bde)) (q (w 0x10cc370800d12ee 0x52e04a82250db6 0x3343f986ab0c25 0x1b6c219800d0296) (w 0x25da0a5c095044a 0x8940a5837513f6 0x2564d2800d012a 0x52e0078a8f1165))))) (q (q (q (q (w 0x38a0c1c47d0d39 0x239c0c141e780a2 0x1c3204ac0950296 0x2543a4822108fa) (w 0x3c5474095801a 0x1496050859f0297 0x149445988e70b3d 0x1ce438e82250dbe)) (q (w 0x2560068221012a 0x149610c814715d1 0x3c22afc26b14c1 0x8642b2c217034e) (w 0x16fe0d487828b47 0x18622ecc0130b45 0xeb44df45f584c6 0x18ae1d583a905f6))) (q (q (w 0x1aae2d585791065 0x1fd43fb8409104d 0x21242da890505ae 0x5cc40c86030ba6) (w 0x24ac2fa46c98866 0x400688190ba6 0x17d604a800d0e6a 0xdac12684b91059)) (q (w 0x24143fa86c90812 0x17f42e985b505b6 0x10cc0b988190c06 0x140c49f88b086d7) (w 0x12e61ad83630232 0x175a1b5c36b0001 0x19dc0b980c7104a 0x25400085f506d6)))) (q (q (q (w 0xd8c1a9811886d7 0x31433d45d786b6 0x1b261a181188beb 0x18b432981e511c5) (w 0x1ce433d80c7018a 0x400688190ae6 0x1dda000c36b012a 0x2584126836b88fa)) (q (w 0x17bc2cb8b090db2 0x8d2387c8190c0e 0x1c3c2cb83ad13b6 0x52c08c8607135e) (w 0x213404380991312 0xf7c00680550186 0x10320a5c001012a 0x17bc58486030b6a))) (q (q (w 0x27c42a42359032 0x19541fd8210881b 0xa6c17d83150ca2 0x2d041e183a9074e) (w 0x240c2e1809f081a 0xb6c11a470f8c02 0x8d610d89af05ae 0x168a3aec0a51485)) (q (w 0x3742d147a98e8e 0xf7c11a83630f52 0x1ea42ec85828f53 0xd5c0cb84968bb3) (w 0x65e052893f0bae 0x65c139c2730bb5 0xd6c1b183750232 0x65e30185b5046a)))))) (q (q (q (q (q (w 0xdaa11ac0871175 0x25400685d9032e 0x82204ac14b0002 0x2b9407c80fd0162) (w 0x2c619e80dd04e6 0x604a8ad10001 0x2560f28437089d 0x1f741fd8a250979)) (q (w 0x85c0c781a90fce 0x1f2435e86011206 0x37637187d5044a 0x14c419384351625) (w 0x168417081f10922 0x18c20a5c8190ba6 0x52e0a58197818e 0x1f243b286bd0f4a))) (q (q (w 0x1f8c11281730cfe 0x9ce371800d0e7a 0xf0c1d482a70efd 0x1f543f5867f04e6) (w 0x1af40a542738002 0x89433f87c90eca 0x3439e86e302e6 0x1f7448a820e8297)) (q (w 0xea4200829b0fce 0x1fac0a587a50786 0x1cf437182250cfe 0x37413985d1001a) (w 0x439e87d50fc6 0x52e46980dd801a 0x40a587670b45 0x18c44c481f08297)))) (q (q (q (w 0x16841ef80c7018a 0x1c8433f82211032 0x1f8c06e8059109a 0x43bf80010296) (w 0x174456180dc80b3 0x43bf800100b2 0x16623a87288003 0x2fa06ec2250d9d)) (q (w 0x6e4267814b8676 0x1e041d684ff042e 0x11d40004273935e 0x11dc06e8272864f) (w 0xab40628989064e 0x400689a500b2 0x1aa4471405987be 0xcb455a40dd844a))) (q (q (w 0xa2c139c32104ae 0x2b14055805703da 0x16602c800b109a 0x292a145c2810af9) (w 0x69c28e42ad827e 0x99e0068266864f 0xcd219dc2130161 0x63c2c183358606)) (q (w 0x4c3a3875b0ec6 0xf7c19d85a3042e 0x99c30185df001a 0x99e000847700b2) (w 0x1cd439d882b0e6d 0x99e4d2826686d7 0x99c02c88e70d45 0x99e4b0877c80b3))))) (q (q (q (q (w 0x100623a8a9b010e 0x10d633580c50c89 0x2a42267c0ab1535 0x314328427384e6) (w 0xe6e1cd81188a3b 0x1a0404a80c50cb1 0x176639f86c10ed2 0x1ca43bc85211089)) (q (w 0x1c3406180430092 0x26bc1cd808708ea 0x181c2cb85410ab6 0x2bfc08c83630e92) (w 0x5041ce82ca8737 0x341cd42cb875a 0x16c43cd8a908737 0x439180ab08ea))) (q (q (w 0x343a489af075a 0xec41d785d88d47 0x19e404a851c8bb3 0xb2c39b86b10eb2) (w 0xebc1d886a30bb2 0x2bfc30085c3135e 0x147600680590e92 0x10d22ecc8af1099)) (q (w 0x10d6000837508ea 0x1c643e782cb0fad 0xe6c21a89af0a3a 0x2bfc30085c30002) (w 0x11dc00680590e92 0x25431a42cb8002 0x334332865b0737 0x2840618061018e)))) (q (q (q (w 0xec41d784750802 0x46440c85a107ce 0x1d243038597157a 0x3402c80010596) (w 0x278400f828a8803 0x160c3e9806712c2 0x46455e84010d5a 0xfac16586070b2e)) (q (w 0xec41d785ef1612 0x1d2440c85a107ce 0x2a4200fc059001a 0x19e05289e708ea) (w 0xb2c1ef801f0162 0x175a00fc00d0002 0x46405583570062 0x3400f835b06c6))) (q (q (w 0x279c25a401f80b2 0x39404a40318356 0x28432686d910d2 0x2563038597010e) (w 0x199432d86670735 0x30c03080c7019a 0xf9c1d883af012a 0xc42c188190b42)) (q (w 0x43a4860508ea 0x3402c82cb003e 0x25401880b0812b 0x7c30282cb07be) (w 0x3416584b9001a 0x200fc01f00b2 0x7e00f809588ee 0x18044d78a0d0f3d)))))))) (q (q (q (q (q (q (q (w 0x1c44110879d0f4e 0x46416f83630f46 0x16400f8001001a 0x133c033800081cb) (w 0x19e02c80e5012a 0x137c22882310341 0x140425b845f164a 0x20642f7836309fe)) (q (w 0x50411086010b86 0x26bc1d687a70f3e 0xb7c1b187110442 0x3963ce872d0232) (w 0x76408682310821 0x27c0ee81410442 0x28840f286490343 0x26bc1d687a70f3e))) (q (q (w 0xa2e110800d0e5a 0x37455480c70c45 0x16c4308879f0342 0xc3c006872d07be) (w 0x21f405585d70f4e 0x3943888aff0516 0x19c23b800d0002 0x7e0008059003e)) (q (w 0xfc02cc00b037d 0x19e47782190b46 0xcea072c8d30b45 0x21320d0c84d0d2e) (w 0x1cda145c2190076 0xeb42ef85c3121a 0x1cec4d786030c02 0x68403342cb8e6a)))) (q (q (q (w 0x39400f83df001a 0x1f7a0d0c01f11de 0x1f5c3f484e7041e 0x26bc1d683a90536) (w 0x340d0874915fe 0x135c242420f803e 0xfec04f8a4106ae 0x1f5c3f487df0cb2)) (q (w 0x16d41ad83ab05f6 0x25443ef42df8c06 0xa6c3eb87e909ce 0xdd430085c305be) (w 0x83c00683630232 0x7c0d0874915fe 0xa6c108420f801a 0xeb41d383a905f6))) (q (q (w 0x26bc1fd85df0b86 0x1c8c3ef86030c02 0x8465a887d70fd2 0x84216fc07d1381) (w 0x2c2108c01f0342 0xd8c08c813d158a 0xf7c108835b0342 0x2c600f820f001a)) (q (w 0x193c32a890d0ca1 0x21c04f86c8841f 0x8444f38a9a8423 0x288417d81e5041e) (w 0xb2c4d783ad074e 0x177c3038597003e 0x2c430085c30c06 0x83e00681a10e92))))) (q (q (q (q (w 0x2a6c04f870f1005 0x4f4006874907be 0xf0c206409f86b6 0xd8c08c83a70bae) (w 0xdd404f8118827b 0x684006820f06c6 0x423b801f0162 0x1e041538866813f)) (q (w 0x27c1d383a90636 0xef44e640b1803e 0xc541a9840d0c0a 0x26bc1ad83630232) (w 0xeb400f809f134a 0x343a4800d0162 0x25604a809f134a 0x7741d3879b03ad))) (q (q (w 0x4641a180871442 0x1d2418a86070b2e 0xe9c17d800d134a 0xe9c18a811906c6) (w 0x7c04f8095134a 0xc5409e40b1801a 0xeb44d783630232 0x2544d287490162)) (q (w 0x11dc006801f013e 0x11d43bf401f8002 0x61a04ac01f0002 0xa2c033409f83ba) (w 0x32c02e866a8163 0x4f601980a70186 0xea20c3c2a10609 0xfda0d0c03315c2)))) (q (q (q (w 0xcc107c3a9058a 0xa2e065866a8423 0xb2e3f585510cb1 0xb4a187c0051511) (w 0x3e414682a700ae 0x6f42758209072a 0xcee1dc8680851b 0x4f414683f70196)) (q (w 0x6ec1eb80990142 0x12c418880330d76 0x216c269428d8c0a 0x3fc1d483b907e2) (w 0x7545b289b90202 0x28409e8033051a 0xa3630284b10d76 0xda411985930689))) (q (q (w 0x1fac285850703ca 0xfc416984f304c2 0xbec25683b90c86 0xeac1d4896d0376) (w 0xa9c02b80d51352 0x6a407981cd0232 0x181409e8033051a 0x2640508311010e)) (q (w 0xb4a146c3d70252 0x9ec153805712d2 0x96601982590bf2 0x28412c847d0519) (w 0x23bc0794259827a 0x11f440e813d0b62 0x96630284e104b2 0x964146c28b0065)))))) (q (q (q (q (q (w 0x7345b2897c84b3 0xc5425a84e1027a 0x3cc1db88ca868b 0xcc1a288b5010a) (w 0x12d427081b7027a 0x2ac5484085862a 0x181418a813d010a 0x35c08c408584b2)) (q (w 0x181401980a10b7e 0x7b408c41b7859e 0x6dc09e83d708fa 0x2ac0dbc2cf110a) (w 0x7942ea41ed810a 0x96628585070866 0xd16019886b07ed 0xe6e0d583190969))) (q (q (w 0xe9e43581070dd9 0x4f41cd8b7113c9 0x2140db81ed059e 0x22cc23f439b8c0a) (w 0xb3c548831913ca 0x2140db813d0736 0xdc14c408583da 0x7b61be83a2836f)) (q (w 0xcc53381bb0689 0x91c12183508737 0x41449c89aa8747 0xee4280846f077b) (w 0x8441efc0330f56 0x84601983b9010a 0x1eac1088305041d 0xcc1dc8899111a)))) (q (q (q (w 0xef450b846e841f 0x21401983b90a02 0x35417b8a1c8423 0xea410883f70572) (w 0x21401983b9041e 0xc5c01e88b08423 0x2ac54880c30752 0x13ac16f884685ef)) (q (w 0xaf415284fb0d3a 0xea444c888d060a 0xa9609e80330772 0xfdc53382b91439) (w 0xbdc1d48211054a 0x4f401983b9041e 0x32c340420f810a 0x83c152c0330423))) (q (q (w 0x76c04c8208841f 0x3e407780f315ca 0x1be401940ef81fa 0xb7e10782b9859e) (w 0x19ec31a816d0cbd 0xd4c1ad867f0cee 0x2b0c4f380d10196 0x2ac1eb81290066)) (q (w 0x2ac09e88b105be 0xcc44b942f785be 0x162c1a9839b0a5e 0x217405582f706fe) (w 0xb7c10781ed059e 0xb7c5b88033010a 0x76c0b5884c83db 0x2a44139807d13ce))))) (q (q (q (q (w 0x83c0f688850156 0x19ac23a813d010a 0x1a72042c0330196 0x21209ec00f0026) (w 0x9140c3408588f2 0x216042828c82d7 0x61e0f08111112d 0x97a0f6c2a700b1)) (q (w 0xdfc1be87cb0ece 0xb7e1d082d2841f 0x14ba135c26b10d5 0x151c40842f795c6) (w 0x19ea06dc0db016a 0x2409e439b8196 0xef6088883c827b 0xede1db83b50ad9))) (q (q (w 0x1912160c2c10065 0xf1c340440186d2 0xcc1e3c76b0f9a 0x11d420983a6881b) (w 0xc44019840d10d6 0xef43e843a7851a 0x11e456043bd8dfe 0x20342ba880909ca)) (q (w 0x141c31984750fca 0x29b406a835b051a 0xfdc1c080d70252 0x1fac0428033074e) (w 0x12dc271867e881b 0x8cc2ba880909fe 0x103423a847d12da 0x35406b812914da)))) (q (q (q (w 0xfdc1ad83810196 0xcc2858507074e 0x13a1d3c28d010a 0xb3c336404f8146) (w 0x103601980cb074e 0x11d44ac847902fd 0x1d1c23e87670d9a 0xa34004800f0026)) (q (w 0x103416083b7074e 0xcc1eb83f701a2 0xede0e780c282ff 0x3441f885bb0729) (w 0x10340bf83a70066 0xe9e23c860482ff 0x25c416c836f104d 0x1b2c34186d704b2))) (q (q (w 0x8cc2ba88090dbe 0x198212cc50b0a0e 0x9660428259030e 0x1c0c371843f112d) (w 0x61c30942d9810a 0x19dc16c82590c2a 0x190c06580d50a42 0xdf44bd83f7010e)) (q (w 0x11f423c847504fe 0xf5c0948a6d051a 0x2140bf803301a2 0x15c41b78adc830f) (w 0x1e1c3a2869f134e 0x5cc09580890116 0x265c4c3878d131a 0x61c4448793131e))))))) (q (q (q (q (q (q (w 0xf5c068812914da 0xa3423a847908fa 0x9fc0428033059e 0x5dc165408b82fe) (w 0x1e5431987d70fca 0x5fe1dc82a48257 0x35c09480d50255 0x1b7a095c03301a2)) (q (w 0xee40954259877a 0x23444a42cb8066 0x25c432c878b0df6 0x12c427f818f04b2) (w 0xfdc1ad84e3096e 0x224c302808b0596 0x8cc2ba88090ae6 0x142c283808514da))) (q (q (w 0x11e423e80d50a42 0x35c094828d08ea 0x9660c3803301a2 0x1c0c32b808d05b1) (w 0xb2e0428a6d0f26 0xa3423c84750255 0xf7c160412b830e 0x148416582590256)) (q (w 0x4a423a847908fa 0xcc06880d501ae 0x22e0c3828d0116 0x44443a891f112d) (w 0x1c1431987d703be 0x11e423e8521136e 0x35c09480d5010a 0xcc0688643051a)))) (q (q (q (w 0x4ac4da88648257 0x12c20c3c08b0066 0x96627989ad0a5a 0x424081820511b5) (w 0x4ac44681a08207 0x35c081828d030e 0x214045803301a2 0x414223846e8213)) (q (w 0x4f410284fd10d6 0xf242a389ad09de 0x34406b810307e2 0x275425f80850066) (w 0x962095c1090116 0x34406b83f1074e 0x22c25f80850066 0x4244ea812b0212))) (q (q (w 0x77c38241098116 0x4443fe88e28257 0x19f433b865f07f6 0x32c283860d0cf2) (w 0x28e4218812901aa 0x34406b8103146e 0xfc4084808b010a 0x4ac04287050066)) (q (w 0xd14321812908fa 0xa3418881091542 0x22c06880d70206 0x4ae01983f1010a) (w 0xd14095847905ed 0xa3408483111542 0x34406b810307e2 0xae4042808b0066))))) (q (q (q (q (w 0x23fa081c03302fe 0x44402288970112 0x25b44c6898710ea 0x1a7c23e847908ea) (w 0x77c31087870e8a 0x263c04282cf1112 0x35c09480d501a2 0x22c08189b5051a)) (q (w 0x19d40b540458066 0xa3406580450752 0x22c019810307ee 0x22e1eb8128808b) (w 0x11414682eb0cf5 0x19da081c0330196 0x19fa084c0330196 0x40c01980cb0866))) (q (q (w 0x5dc30641098212 0x142c28381090baa 0x11414682ed05aa 0x11e408180330196) (w 0x21454a8a6d051a 0x273c4d940858116 0xdfc2c5832f0672 0x40e23c828c8117)) (q (w 0x40c29783310591 0x162c0dd82eb05ce 0x214019837f0622 0xd82081c045051a) (w 0x222c3a3879510d6 0xb8c17380850206 0x11401982cf051a 0x1f0c3af825e8207)))) (q (q (q (w 0x91c0098a8c8213 0xb9c1b041298492 0x21444c804505c6 0x40c01983b9111a) (w 0x202019c2a5051a 0x2a45b9404580ee 0x2160ef865880ef 0x1ba2081c1110fad)) (q (w 0x9c1ab412b9222 0x2a4545413d8056 0x4442ab816282ff 0x112452341878066) (w 0xa362c5852e8343 0xd442778425095d 0x1e041e6866a854b 0x1ca4289877e8573))) (q (q (w 0x1994289867e8583 0x16f439c42c9879a 0x2cfc54e42cb918a 0xeb43b88729018a) (w 0xae433580330442 0xb3e419867a8573 0x9ba141c2550505 0x73412c426f815a)) (q (w 0x158430280db0962 0x162c2a3886b0886 0x2aa206dc4bf09de 0x36c25f82a5065e) (w 0x2aa2152c7810572 0x12fc152860513fe 0xa963c082b901b6 0x281c25883190c39)))))) (q (q (q (q (q (w 0xf4422185610c0a 0x162c2a3820b054a 0x1e0415c84bf09de 0x145428c8738854b) (w 0xa9606482a48573 0xb663b885110efd 0x231a152c2a50cd5 0xdf443542ed81ae)) (q (w 0x19ac1e6877085ef 0x232453143118f02 0xf3401983ad0442 0x19ac15287810622) (w 0x19c443c82f68623 0x8ca17bc781054a 0x32417b434594da 0x88434242f78622))) (q (q (w 0xcc17b82a506b6 0xc4406482f71652 0xdfc1998aa885ef 0x1e0417b84bf054a) (w 0xdbe43c83d08623 0xbdc1c187810622 0x217409442a5854a 0xa9619e820b054a)) (q (w 0x185217bc1770c65 0x1972188c6290222 0x85c10c81a5028a 0xdf646989ec834b) (w 0x262a1dec14901e1 0x1bfa199c32f0666 0x1eda1e8c7d10222 0xcc30143d7965a)))) (q (q (q (w 0xa961528b1487bf 0xfc60198b530ee1 0x103637686b3040d 0x1684212c0331031) (w 0x79e0f380c2886b 0xa944c58333124d 0xd0601983408667 0xf9a1f5c03307d5)) (q (w 0xcc0f843e78066 0xe7e019839e83e3 0xf921f4c03307d1 0xcc1a343e58066) (w 0xd260198348868f 0x21221a1c0330685 0xcc4d7446f8066 0x12e6019857a896b))) (q (q (w 0x1502267c033103d 0xcc30044d38066 0x1386019860689bf 0x1662271c0330a19) (w 0xcc13444e58066 0x139e019882284d3 0x2902283c0331055 0xcc2e3450b8066)) (q (w 0x1476019894e8a1b 0x2bfa290c0330a61 0xcc2db452f8066 0x86e019821a8a63) (w 0x227a208c0330821 0xcc5a345418066 0x155e0198b188aa3 0x102126c0330499))))) (q (q (q (q (w 0xcc4c040418066 0x113e019844e8adb 0x7a006c0330019 0xcc06e401f8066) (w 0xdae019836a81bb 0x1222000c0330001 0xcc2fe44898066 0x15d6019862a8ae3)) (q (w 0x2522bdc0331441 0xf3433e40338066 0x1f8409787e8812b 0x2543f445938a2a) (w 0x1d8c3e38a22812b 0xcce44383328b33 0x1666264859909f5 0x16c604a89210fd1))) (q (q (w 0x215c48d886f0939 0x166612b85988b6f 0x246c2db89f30609 0x1fa404a85b10b32) (w 0xc2a04ac7c70ec6 0x119c12f82498492 0xc2e44c89c9097e 0x8421a3c597068d)) (q (w 0x23e22ccc38d0616 0xc2c3b545b18222 0x16642c582f310ae 0xfda185c59907ee) (w 0x13ba2ccc30b0712 0xe2426085990932 0xf1c185c0950616 0x12664d0849c878f)))) (q (q (q (w 0xc2c1e380cb1021 0x4d4238849c878f 0x9f40db447181fe 0x9f605580a7036f) (w 0x30c01580230531 0x8c2c781b68047 0x354068820504fa 0x130c23a847308e2)) (q (w 0xbcc22384ef09ee 0x1f341e38887071a 0xbce18580950ed6 0xf141dc814f0c6d) (w 0x111c43543c7897e 0xf1c1bf858b09de 0xbca1e3c4bf0492 0x25418583c701ae))) (q (q (w 0x7e443c80d8812b 0x36611b89170432 0x8120fcc027061d 0x32433e41bd837a) (w 0x7a44e984f285e7 0x292413b842e8617 0x32c33e4277888a 0xfa415b848e861f)) (q (w 0xade16b85a10ba6 0xc021f4c8f309ed 0xc0627b84f3088e 0x19f2217c5610899) (w 0x5043f84445818a 0x15e42ad8b0a88e3 0xcde19b80be8983 0x1f9a261c2db104d))))))))) (q (q (q (q (q (q (q (q (w 0x1cb22c9c5110b26 0x7c39e459992c2 0x16ee110899a8b6f 0x11f439445bd80f2) (w 0x8844c945bf8ab2 0xd6c25b89ac8b8f 0x2bb44b084a30e7a 0x18fc04385950bbe)) (q (w 0x1cb418185250132 0x1cec39a83fb00b2 0xcf401f8479134a 0x16f443487370b8e) (w 0x1c1c2df80a70e66 0x66425445d58442 0x9942be41998442 0x25841a4835f06ce))) (q (q (w 0xc0c0cc85e30b2e 0x32c1b2872e8333 0x664037866507ba 0x1a3c39884e5053a) (w 0x18fc0e080870e4a 0x16439683030132 0xfc4d2873b07f6 0xcf42de80a710d2)) (q (w 0x171c09f84790e6a 0x88438385bf0e6e 0x1bc1ce845c80df 0xfec39685d50b8a) (w 0x1cd44d2873b00b2 0x4fc39b833d08f2 0x16f443485c7007e 0x88438385bf014e)))) (q (q (q (w 0x28c44d540598e52 0x2474423406f8772 0xd7e47388ae8333 0x1ca21b3c11f04ed) (w 0x1c1c0a3886912f2 0xec061439d8442 0x1ccc1ce802d0b46 0x88438381a70e4e)) (q (w 0x86402c85bb0396 0x30a1cec2210e0e 0x1c1c52184e5915e 0xe7602c839d0442) (w 0xe742ac80591561 0x2a4051886880b3 0x293c52b8546873b 0x1c9c0548a8e8afb))) (q (q (w 0x2ac2ac82210e0e 0x17622acc0590e56 0x164395807f0106 0x30a02cc2210e0e) (w 0x1662ac805910be 0x24a203fc3cd0cc9 0xfda041c6810196 0x262c199891b138a)) (q (w 0x1cba2acc47508e6 0xae615c87b10a2e 0xfdc1dc80db13ed 0xe8c165858b0376) (w 0xfdc13580830572 0xb2c2c582b90376 0x36e1d1808308ea 0xae4264808b09fd))))) (q (q (q (q (w 0x11d412b80830596 0x11d415c408b81b6 0x22e045837f01b7 0x22e04584750595) (w 0x232404182c912c9 0x145c08442c98596 0x1cd22ddc2b90be6 0x1cea2dec7ad0a32)) (q (w 0xb4a2dfc7e10a2e 0x11640218483090a 0x156c414894102be 0x120e28485e50bc2) (w 0xae2242c5170cf5 0xf34242808300fe 0x1fe15c808307ee 0x17163d785190e6d))) (q (q (w 0x171e37a85190dd1 0x1fa242c4850cc9 0xd84164407f88ea 0x9740418253078a) (w 0x1fc17382e30b76 0x13fa03fc4750572 0xae2129c4c90776 0x1fc23a82cb071a)) (q (w 0xee444c83048593 0xa8423a82cb0572 0xb9e041807f048a 0xb9c0418aa50571) (w 0xb8c2dd42e788ea 0x1c9c12f42e38572 0x42608485170e66 0x20c15c83c909fd)))) (q (q (q (w 0x1ba41af82d286c3 0x2784383808d04c2 0x120c2cb814112c2 0xd8425b84a30bc6) (w 0x2a4c2df830307f6 0x220c39b86050fe6 0xb8c1ad873508fa 0xb241c481090106)) (q (w 0xb9c396808b0e56 0xae41c785170c7e 0x11e423a82cb00fe 0x22e23a82b90736) (w 0xe2408482bd13dd 0x20c23a82cb0572 0x1fe04582c900fe 0x1fc06f84750909))) (q (q (w 0x14643b8407f81b6 0xb02045c07f0e52 0x22c03f8743060a 0x18fc04686e881b7) (w 0x195c04687028213 0x4ae536812a8573 0x36a164c3b91439 0x20c357807f0eea)) (q (w 0x32c24240db8116 0x36e06d82cb8116 0x1262171c4230c09 0x44449242e789f2) (w 0x17142de81df07f6 0x1464284864b0b8e 0xd861d1874686bf 0x28ec21081dd0b81)))))) (q (q (q (q (q (w 0x1cd44c5811107f6 0x155403f873708e6 0x21c1a882610a12 0x13ba1c6c0db06a6) (w 0xb9a1c7c9c3140e 0x230442b891b09d2 0x132426580db0b16 0x11cc4c542e78106)) (q (w 0xd7c1c643bb8746 0x11dc2aa83bb142a 0xd44130849f0a12 0xe3c17385c7010e) (w 0x2ac1d189f100fe 0x1272173c0db06a6 0x25ac48d435f91fa 0x2c00288e4871b))) (q (q (w 0xe3416043bb8142 0x22c03f87430eea 0xe3604180db0596 0x1c32241c4770595) (w 0x132c1428af90bba 0x230427781dd026a 0x142437784830aaa 0x145c28987410ee6)) (q (w 0x111c1f9835f0e52 0x2541c6877910d6 0x36c04587430582 0x1ddc04182cb0eea) (w 0x8c0db413580fe 0x9f41dd832105ce 0x2be40fa818502f6 0x4d40d08a3d09ee)))) (q (q (q (w 0xee41e28095093e 0x21ac22383f306be 0xe343ba808b0e86 0x36c165807f0582) (w 0x8e16584730106 0x2be203fc425141d 0x68425f8a4514b2 0x1db405583528107)) (q (w 0x142a045c2fb0606 0x22e04580959262 0x13bc27d84471145 0x127406e801081b7) (w 0x63c4dc81dd09d2 0x12dc26584a515f2 0x177c045876f01b6 0x1b3c1fd822507be))) (q (q (w 0x1dd43a184770ef2 0x20c3be81a10eee 0x111c282866a8023 0x2be4234874309de) (w 0x12ea041c1a1140a 0x504228845d0562 0x22e11084df0b86 0xfec04584770d9d)) (q (w 0x22e34d84810ef2 0xd7c0c784e91371 0x177c0c282f1094a 0xfec06e83df0c3e) (w 0x11a428087750ef2 0x1c3429586cf044a 0x132425f877d0116 0x2be43bb8083096e))))) (q (q (q (q (w 0x20e3a181a1140a 0x2be423488430021 0x1dd43a181a1140a 0x20c0ee84f7088e) (w 0x11d401184730e52 0x12942ef83de8023 0xcfc1aa876c8107 0x106c25c8261010e)) (q (w 0x13bc279843103ba 0x12dc17d83df0b6a 0x1ddc0c984a50952 0x1bbc11183df0bbe) (w 0x11d423980110e52 0x6c47f408b8046 0x4fc57d81870a0e 0x65423b82190d9e))) (q (q (w 0x1d043b984b7094a 0xf7c2ef87770d36 0x1ca437782230046 0x22c38684730022) (w 0x13f206dc4750efa 0x1c3406d8219055a 0x137c2e1877d0116 0x4439486ef0446)) (q (w 0x7ea045c02308ea 0x151c25f825914b2 0x22a06dc4750022 0x181406d877d07f6) (w 0x1de423984750eee 0x10942e9408b88ea 0x2c6c39440db8922 0x1fc46f84dc826b)))) (q (q (q (w 0x5dc298417b89c6 0x6de2cb8348830b 0x137a0fdc17300fd 0x9f618182598c5e) (w 0x1a6034820b1619 0xa160a68753076d 0x6f627781bd09ed 0x23b2156c94109c5)) (q (w 0x151a160c55b0ad6 0x24bc37d42cb8716 0x2582173c7030a1e 0xcfe1b283eb114e) (w 0xcca1a4c0d70045 0x142a199c9b506fe 0x20bc2d4435587f6 0xab6156845c871b))) (q (q (w 0x18c20aec17302b9 0x10421ddc60b03c6 0xfce38f87db0282 0x30a0ccc00b0331) (w 0x77c0e3445d921e 0x256c0e68b388907 0x73446d819d102a 0x20e1fd8082890b)) (q (w 0x8c28a80d70e9d 0x137c06b88d48933 0x12a41b289030e9e 0x3cc0c7830307ba) (w 0x13241d5874a8993 0x17b42cf83fb0932 0x1d0c23c84750b06 0x91c0d48587010e))))))) (q (q (q (q (q (q (w 0x19340d380f3048a 0x69c0c142458a06 0xcd43b64245848a 0x1dbc3be87790eee) (w 0x132646b87ac8933 0x2a02122c0a70489 0xf743cb44dd94ba 0x182a1eec7b30f0a)) (q (w 0x23841a144f986ca 0x14161ef8595096a 0x1cb431f833f0e55 0x10c424881730e76) (w 0x8c1f58a8316ce 0x6ec4e88a66867f 0x162e2cc872a8a2f 0x1972235c3c908d5))) (q (q (w 0x154c3cf45998be2 0x52c26845538f46 0x137419b414b94ba 0x26405580cb0726) (w 0x7340d48a4d088e 0x1b4a19bc681033a 0x1b4436e86db084e 0x89402c43938dc2)) (q (w 0x13765a587b689a3 0xcdc279814b0d01 0x11d424c414b839a 0xe4c26883df0bbe) (w 0x8c1ad847300ce 0x52c292812f0342 0x63c46d84770156 0xc0e680870352)))) (q (q (q (w 0x282c169414b848a 0x2b3c27382d5066f 0xf7c2ca805701aa 0x2b3a2ddc02309a2) (w 0xb4c16a83f5067e 0x21842e98219007e 0xf7c27084250b2a 0xd6c02b802309a2)) (q (w 0x1ecc26483dc867f 0x1e8421387d087bb 0x164c28a878f0fb2 0xcfc06b83dd0082) (w 0x2640e68087031e 0x14ec1ad81a90296 0xcfe05582450006 0x174c06584910cf5))) (q (q (w 0x139c212854b159e 0xb5401184d10b76 0xa442268137046e 0xcdc00183ed0862) (w 0x13dc1f6814b00ae 0x21c23e8393067e 0xc0e6818f0352 0x138209bc0ab048a)) (q (w 0x2ab2148c02309a2 0x165c1488a031672 0xe4c19f84f7026e 0x21c0ce818f09aa) (w 0x6a4055847d039a 0xb942a58490826f 0x97c15182d305aa 0x13742928a670896))))) (q (q (q (q (w 0x174c1ad8057001e 0x10c401184d1084a 0x1ec219fc00307da 0x103c19f43dd96ce) (w 0xcfe1ad84f707ba 0x2bda19bc057066d 0xfb419b82d50a2e 0x236c27b854b0862)) (q (w 0x10942e9833f01aa 0x734242802309a2 0x91404c800f0006 0x4dc1ad80ab0296) (w 0x1b441b28a1e866f 0x2ac09b83370c72 0xa4209bc47d0132 0x11e409b4337868e))) (q (q (w 0xcfe0e68b30826f 0x52c0078a8f08fd 0x914001833f06ce 0x52e05581a90806) (w 0x1de213bc2770b31 0x1ddc3be876f084e 0x129c1818552867f 0x1b3c4698244868f)) (q (w 0xd1c48184df09a2 0x236c0a58023096e 0x6a40c781cd026e 0x13cc1ad833e8297) (w 0x73409b87770296 0x1df40c781a9010e 0xc13b81a9026e 0x2ac09b88db0806)))) (q (q (q (w 0x6740e681d1048a 0x2ac09b876d0352 0xc0d480ab00ce 0xcc41904067848a) (w 0x52e2bb87e4826f 0x6a6229813709e5 0x1dc20e8c3891621 0x112c29242459016)) (q (w 0xc0e9427791b6 0xcfe0bc8a2883a7 0xb6616c812f0f01 0x1621b3c2890879) (w 0x2aac23e8223153e 0xe26111822b00b2 0x29c03384790065 0x85c0d389670186))) (q (q (w 0x1b3c11086c70a12 0x1b8c1b4839287db 0x21c03386d100de 0x69c4b380c3109a) (w 0x34431c8217031e 0x1b5411086c708f2 0x1b1a037c6cf07da 0x1b940378221134a)) (q (w 0x85a037c3890d8a 0x884361839380ce 0x21ea1f6c509001a 0x75c5778713034e) (w 0x7bc1f680c301ae 0x1042848221001a 0x134411384d10a12 0x1bba1f6c38900de)))))) (q (q (q (q (q (w 0xe261f6838908fa 0x1a721fac47d07d9 0x1c34061805b11ce 0xe241f6822107ea) (w 0xfd438683ed11a6 0x1d0c072440f8442 0x103c05382210e1a 0xe261fa83ed0712)) (q (w 0x2ab21a6c34d0a75 0x2aec08d81b914ee 0x7bc26a81d903ae 0xcfc00643ed801a) (w 0x2be42658780867f 0x340f7811b156e 0x11ec226433f867e 0xc2c0dc84f1052a))) (q (q (w 0x7bc46d817d0b1a 0x3449680790e86 0x340f7833f046e 0x1fba14ac47d07da) (w 0xb42185c0d301ae 0xcfe2aa80d70082 0xcfa070c0e10cd5 0x49a14ac389052a)) (q (w 0x2ce4580412783d6 0x7ac080812714f2 0x7ae06b83d6824f 0xa541768127052a) (w 0xbb61768294824f 0x1f940c686911565 0x34c3bd847d08f2 0xcfe17681ef024e)))) (q (q (q (w 0x63423c8b571565 0x3843b8418d83de 0xbb409380d3031a 0x63614a833f0a2a) (w 0x7bc53b893315f1 0xbb4093818d08fa 0x11d4093c29503d6 0x362ae800c831b)) (q (w 0x102070c18d01c1 0x634070877105b2 0x11dc09383890aaa 0x19c0ec4041824e) (w 0x49e0f7892d01c3 0x7bc17a842905f9 0x49c0f7806702b2 0x10410b804105da))) (q (q (w 0x1e02093c041134a 0x566093812f08ea 0x49c02088f10019 0x1044d280d702b2) (w 0xc640528358801b 0x20c39d404184e2 0x20e01187370e6a 0x752093c36307cd)) (q (w 0x74c57240e181c2 0x63612b89e282b3 0x16c0e9c0a70185 0x97c519826e83ab) (w 0x4740f980e083b3 0x7be0b98b2e83d7 0x83a037c06f0aa9 0x12fc257420f86ee))))) (q (q (q (q (w 0x22e097808a84df 0x84a138c2d90045 0x8ac2914213800a 0x7e288801e852b) (w 0xada16cc005064d 0x8940ae42b78a2a 0x63612e818c82bb 0x281a12ec3a31315)) (q (w 0x1641b542ed8746 0x90e121855e85eb 0xc0217ec0230b6d 0x101c21d4301848e) (w 0xcfe2878570864f 0x20a183c23f060d 0x1464244408380b2 0x89611284c086d7))) (q (q (w 0xd321bbc5130af5 0x135400f434d805e 0xf5e287856c803f 0x61a17ac02305e9) (w 0x7a445041878456 0xfd604b883e87db 0x20cc207c47d0aa9 0xec09e80fa884f)) (q (w 0x21e4581443b8ea6 0x240c1a388cc887b 0x2d2c1f5434784b2 0x794390444b867a) (w 0x78c26744858c7a 0x129e09689bc8913 0x1bfc39c81e10fc5 0x130621a8550895f)))) (q (q (q (w 0x19143bf8b3f02d9 0x1a02265c7770ef6 0x10dc19344f189fe 0xd841358350886f) (w 0x21c48c426b867a 0x213406186e90256 0x26241a1450980b2 0x254c08c450f8b2e)) (q (w 0x144e43c88a28233 0x12e214bc2970175 0x10452a4519810e 0x1522020c1ab0632) (w 0x255c173431983ea 0x97c1e6866885cf 0x28041e283c9020e 0x22c22643c98886))) (q (q (w 0xc0c04a408b849e 0x2560ab83490712 0x254226c3fb0ced 0x19e41e48a01079a) (w 0xee41ec8a01079a 0x271c1e6867d1402 0x1e4204aca0102ae 0x4342d943d993ee)) (q (w 0x13a410a80e1031e 0x1a427e83fb096e 0x10c408c878b0f1a 0xa3c04a83d913ee) (w 0x3fc1e4808b10d6 0x271c1e28153020e 0x22e50083b902ae 0xf340b7807f0cc9)))))))) (q (q (q (q (q (q (w 0x77401182211402 0x22e06b808b09ee 0x28041e682190cc5 0x21aa045c08b02a6) (w 0x12fc4d640958886 0xf2607f86ec82af 0x1cb21e6c1410ef1 0x1df21ecc64903be)) (q (w 0x9f63b6876f04fa 0x1e843ec83350fa1 0xd52291c78f0fc2 0x1d6c3b187570606) (w 0xfbc0dd874b06c2 0xaac16943558712 0x13dc4a4828f04ee 0x20cc11281dd0086))) (q (q (w 0x15e41dc800d0046 0xe2423e855502e6 0x2446c80e084ef 0x41c07f830509d6) (w 0x20c13b8522851f 0x134c1ef818f0bbe 0xb6409b826b042e 0x12dc1aa838901fe)) (q (w 0x8c58283c50772 0x11f41478107001a 0x4142c485ff09fa 0x17fc1c9846b08f2) (w 0x11fa041c1050b12 0x2852135c0830a56 0x12dc13e427788aa 0x86410b8853031e)))) (q (q (q (w 0xe243a1886b04ee 0x9de1dc846b020e 0x9f618188fb04b1 0x2c14041827704d5) (w 0x241a041c00d0046 0x9ae1e2886b10ae 0x1d8c3a388d504f9 0x3c009874b0746)) (q (w 0xa3c045826b0012 0x296423984b708ee 0xee404184cd08d2 0x340118107160a) (w 0x106a041c9a508d6 0x3433240218042 0x22e0f181e50cc2 0x18d2083c0051081))) (q (q (w 0x127c509408b8116 0x23e047819084d7 0x64615782b508ad 0x9de38d83fb0e31) (w 0x139a13ec5cd0df9 0x50414a428f86c6 0x30c1318060855f 0x15540c3873508f2)) (q (w 0x86409f803b02d2 0x16401186e903f2 0x30c0218399093e 0x1c9c01d856485b3) (w 0xe6424f82d903f2 0x269405841f98186 0x7641e080be8163 0x20e419682030102))))) (q (q (q (q (w 0x10ec38b8aef0172 0x67407f88b910d2 0x1ffc10b8753034e 0x86401d81f90e5a) (w 0x2ac42689a50e76 0x2c82040c7270e66 0xc1454041d98866 0x7e625f82cb0a8e)) (q (w 0x21a416cc0a716e5 0xac414f4355801a 0x2b643c3429f8812 0x102c20287990f8a) (w 0xd1e1a384de8727 0x1fa1ccc8790f99 0x5b432543a392da 0xf1615a846282db))) (q (q (w 0x2dba1f7c5970685 0x144f4413b8276 0x8c1c484d28837 0x7c439c443b801a) (w 0x86a22ac72f0c32 0x5cc11784d102f6 0x2a405185d082f7 0x115e5a687ac8437)) (q (w 0x1bd4325881b0f69 0x74c3b180e488c7 0x39639d82230e02 0x74e11082170e3d) (w 0x39402d80550b0d 0x88438f800d034e 0xbcc39d405583a6 0x15602a87010446)))) (q (q (q (w 0x8ac268800d0e01 0x134c02ac0550dc2 0x74e23a87e081cb 0x8c370805503f5) (w 0x88e179873b03ca 0xbcc01180550869 0xcac1448436886b 0xfac15984cf089e)) (q (w 0x1d8435c843507ce 0x1cec0f2802300aa 0x1954111837505e6 0xa2615b88268447) (w 0x12d4212836d06e6 0x1f143b086b902e6 0x195401186e100aa 0x1df215bc2f30e76))) (q (q (w 0xadc3f0843588ea 0x1fa43c484fe856f 0xfcc38081dd021a 0x1cec02a851d0466) (w 0xbcc01180e50af2 0x2bac0ac40e58dc2 0x1df420882d9027e 0xeb43b180e1021a)) (q (w 0x154370873b02e6 0x1c0407282f30046 0x5cc0fd851d03ba 0x1b8402a84350fc2) (w 0xbcc39d86550046 0xadc1d682230fce 0x77c0fd81d281cb 0x8c02a873b0dc2)))))) (q (q (q (q (q (w 0x56632a877d05e6 0x139c1d783b10985 0x1ae423a87e1096a 0x8c02a87c50ec2) (w 0xa220e9c7a305e6 0x1d8435c8173084a 0x8c37080550f8a 0xdcc1b682f30e76)) (q (w 0x1f8400887e880ab 0xd6c1ba87e700aa 0x394179865503a6 0x463be81590e02) (w 0x1114008830f0f65 0x1562bf85008023 0x1df2072c1f503ad 0xdda008c01108fa))) (q (q (w 0x2020acc1e506d2 0xda419b4081801a 0x88e2a5884483a7 0x2a9c20884870975) (w 0xab415884e31052 0x34206423387f6 0xade06586348513 0x2794030848b0425)) (q (w 0x230a09ec33d027a 0x1a8204ac9d5012a 0x42109c3af0762 0x4bc32942f3952e) (w 0x4be28885150cae 0xc3e0c989d904b1 0xfc219bc12f0cb1 0x1bb425f80d701a6)))) (q (q (q (w 0x11f411b81dd03ee 0x7de295847b08ee 0x5f40bc84c70879 0x1bb20bcc1f70302) (w 0x5f421e89f90302 0x36423b838c82fb 0x14ac0bc817d046e 0x1bfc28a86f481b3)) (q (w 0x4bc1b283e482f3 0x218448184a50992 0x5e40e285690ac6 0x12e437a412f801a) (w 0x4be006812f0a42 0x4bc2d888250f59 0x23419b864a825f 0xb1c1a38179025e))) (q (q (w 0x1bc06184790086 0x23ac008800d0712 0x4c48780d3006e 0x85c468818f000a) (w 0x51c09f806901fe 0xeb443c84b716ea 0x17fc10084eb09d2 0x54c11b81dd020a)) (q (w 0x55428083391422 0x364006821910a6 0x12fc103403781ae 0x864006885302a6) (w 0x18c41ed87b481ff 0x33c07f412f918e 0x10cc2314037806e 0x1ed403187ad0f62))))) (q (q (q (q (w 0x23437f40ff918e 0x24ac32741538ca6 0x18320aac6570c16 0x8620bcc67b03e2) (w 0xdc06c800d050a 0x23d424e4037819e 0x6062098b0e82fb 0x7de1a4847504e1)) (q (w 0x19ec1a485150ce1 0x8e01180c903ee 0x4445e82e31601 0x93c1bf825c83ef) (w 0x6d411b4201848e 0x8de42c8010840f 0x36a083c1070021 0x2b243ec40db8046))) (q (q (w 0x9c60118518849f 0xdd424489350969 0xc5400842858046 0x6ce24f81b2858f) (w 0x42171c4b10021 0x127c20143159096 0x6c624f81b0866f 0xfaa190c49f0641)) (q (w 0x8c1f343398046 0xdb625f80108693 0xc8a18fc49f063d 0xc6c0084323893e) (w 0xdce25680108637 0x12321c6c023091d 0x6b400843db8046 0x6ae0d58010835b)))) (q (q (q (w 0x421f2c0230921 0x127c4a543e792fa 0xfc64cf801087d7 0x12e21f9c0230969) (w 0x131400844038046 0x104e24f89f6881b 0x109221ac9ff0021 0x8c26944258046)) (q (w 0xf7e01183de886f 0x138221ec02309bd 0x8c27144458046 0x11a64eb801088c7) (w 0x42235c6b70021 0x250c008448b8d76 0x123e4e38010891b 0x42248c49f145d))) (w 0x127c4ee44ad94ae 0xc4e18980108963 0x25ac6370021 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289190918019350625),(3,1026919682631073927),(6,1581239),(8,1982578),(10,657604719695413264),(14,1324114368627269655),(15,1035928528602734689),(16,7261360160768999016161786257309768),(17,129),(22,68915671629080378624761991),(24,8966153571994233585811),(25,9150620989088540393569),(26,16980336853),(27,139102583791803),(28,128103306305670),(32,1094492920844050579),(34,954879131560116373),(39,133605160050835),(42,1139531665829879979),(44,12885426239),(49,8486511180284925698087),(51,1121499123834839191),(52,14362787926),(55,1425454),(59,14430101639),(63,576496490592534576),(64,118210050842688),(65,1139534413333717165),(66,1134990673343619127),(69,85772108505145),(71,93694961032858202682998803),(73,84122774093878),(74,626472924476831506461273817282),(78,100616656593031),(79,824256598410469415),(88,986391135013396614),(94,14942272563558670942214),(108,139101174456495),(109,508963937866727472),(110,576496490189807633),(112,1121499123901980838),(114,1121496924475826326),(118,194620672491619),(119,74960559017599351705911430),(120,873792345753075846),(121,873796743799586950),(122,124804368777350),(123,26911473698),(124,873791246241448070),(125,873793445264703622),(126,873797843311214726),(127,41210936217157393093392554652414230575),(129,1135033553625931815),(131,8486470661086043594866),(132,7084369463005371957271),(133,1026919682631098536),(139,6125540270296251815459789973307426),(140,14362820694),(147,12987084355170791555159),(148,133603750527158),(149,1116998272919207993),(151,871584749913169861407822020695),(154,1117005970171936825),(155,1103514964244193426),(157,594281647309348233938868519050),(158,4381532845129687884114512713998474),(161,163834346553387),(165,1135039060378001455),(166,95669055742090),(167,1974499),(168,837769589873303595),(169,8855256894083166822423),(170,7464540821922143351248998946431000),(171,1139547611231617193),(172,76472675203001115533099033),(174,11142342363015744405542),(178,2064529),(181,75264044999738604926918859),(182,4543636121564092401994488598765615),(188,12987588777573664694360),(189,38690090848694060878143535),(190,76171219011314642461261996),(191,968380584526274698),(192,134702188298408),(193,96217066455174),(194,544997681681326097),(195,4722830383870988599310),(197,7084382987553988771984),(198,1139531116678127810),(200,1630361895557537869),(203,136349978918928),(204,120410349199507),(205,4206308040657774854162),(208,1121528812863414441),(210,1094500066327388328),(212,9187568539678109270162),(213,100617327632498),(214,102816350888050),(215,837769598330101906),(216,819754100241612915),(217,837768498751094899),(219,1932092074401251350),(221,8412728724089973891266),(222,75264192533143952200892568),(223,1089991520709853330),(231,963870386017198219),(232,1139547610023633080),(233,58032903845419691739914262),(234,12282355847),(236,886401642377635721902182293551),(243,8265006132368071917718),(245,1121499123834757255),(246,1089991520709894283),(247,8855274860648692310059),(248,1585329197751664657),(251,1139547607271882866),(252,5132066197314092988935067343012024),(253,4722875425365827190831),(254,27448344610),(255,932356183070220359),(256,9187514500331140137155),(257,1116998273120706712),(259,106115020251312),(263,1013429227600052344),(264,2064609),(265,117269494288334069109948482),(269,1117010915222438008),(271,6711361570),(272,516155),(273,747788326361744865268194467854),(274,1072111387911986405949902807054),(275,12953501750),(276,56826586155609843855182518111602655238),(278,9150666047630171045977),(281,21269980679566345038755786359222616098),(282,13892968471),(283,1139547609016713330),(284,80273610948675),(289,76472970792329436978602183),(290,1080987069696835665),(292,16376553667),(294,21270102386405180730532719012201644094),(295,1117024664419123305),(297,139104932815061),(300,4722888963653842223154),(302,8486475169637500305608),(305,12886089792),(307,103372086728974026784038934),(308,103375185313602399407587400),(309,9298280541962477576307),(310,14161174670),(311,1139547611231699154),(312,680077632351952946),(313,599232500292500697545736077446),(315,1035930176594927674),(316,1035941177416278150),(317,1035945575462789254),(318,1035927977571672118),(321,1008927827197239452),(322,9334597490182420095001),(324,9335169528161147297944),(325,1843406),(326,9187577558973267247304),(327,4722911471756710117438),(328,28724166703),(330,11142297321521979711530),(331,70427898891316682393043092),(335,59929424125986),(338,1094496220117393614),(340,113263389532298),(341,119860459298954),(342,4722848421910810181674),(343,91277847448039477437923375),(347,15100739608),(348,9150404799263056519191),(351,11437499272096421175334),(352,1072112593590850291487482363926),(355,120410953375858),(356,626470808192510343313691885772),(357,626472924476817982466171535513),(358,67707852753721205614714937),(359,11806997156850951454767),(360,15033966688),(364,13893034119),(367,66801232157986431163744398),(369,134155586650226),(370,8412670175645416308881),(371,7626800098753644282063944331755574),(374,8597218685024632193230),(376,8892357580805304238225),(377,1017933926738837618),(378,8929260065147532607526),(379,1134986278518399025),(380,1139534415615557826),(382,74961887183172657987985472),(384,75264524628593670587252920),(386,9187505493132019597506),(387,284756435391235138336973930502),(388,9187564044322335940742),(389,869290393178210353),(391,544759810697080185555429842999),(392,8486322008206566809616),(393,626472924403031014418811519090),(394,7158178972145177116786),(396,1121530462734835865),(397,120410684416114),(398,981902380739747986),(399,963886882650996851),(400,981901281160478835),(401,981902380672106611),(403,504460889471647778),(404,113652751997893262736949304),(409,5050889512644410931744634343850178),(410,111829881547431942942285874),(411,1859699),(412,193520556769360),(413,123709890977948),(415,4464621029225822404656),(416,1540279456911474758),(417,1540279456911474710),(418,792356585258758943291015151664),(419,4908912642392955575482632607612978),(420,193520556802136),(422,126458401448087),(426,932345737978658880),(430,12618009843415447429145),(431,626472924403049029917168238768),(432,14497112150),(435,540489686490685474),(437,36574175444400737622671416),(438,139104933027954),(439,1139532215182966941),(441,134704335839346),(443,76472675203001665288912952),(445,139102919409821),(446,1094481374629716102),(450,873799495061913738),(452,63),(453,9187505488733100589209),(454,1657386792527724592),(455,616567892931419408538531381442),(457,1666464917665529957),(460,229),(461,16107970672),(462,968379483135492160),(463,1558296054712647754),(465,72541969292404120854446136),(466,1035933475129811008),(467,1859791),(473,30226576990133590396829762),(475,963870386017124491),(477,9150269686871960772624),(478,7158178969948368552070),(482,490950640211206178),(483,9335174031211086225629),(484,139104597442729),(485,1035926881885814886),(486,113253657468971),(487,950361788171845811),(488,8855473083357954695207),(489,1035946125889749142),(491,4464621029226359275576),(492,8043645190834743615543),(493,1657386792527921200),(494,8855446079355061403737),(495,3440702),(497,34154552728566677006131222),(498,1657386792259289136),(499,120410953302130),(500,75264487744112721684529319),(501,1103499570611110003),(502,76473745650164369345388712),(503,1932092624492707862),(504,66196141928245431173693554),(505,53332488683582),(506,11745304711),(510,13872496542762679066649),(511,194621209362531),(512,927825094242934871),(513,279253966913945622),(518,139103322153074),(519,13892042798),(520,4722645732437975711782),(521,8043753311868605218931),(523,8929061902373466005673),(525,8929061901823173116039),(530,3383358),(531,11806848514423748280376),(533,1135039057157169233),(534,1040449725516800150),(535,8855486620552029077654),(538,1139534964968824946),(539,3539006),(540,15503671354),(541,3539127),(542,3407934),(543,9150620988537844391975),(544,76473745663674071534739650),(546,3506238),(549,106394769969718035602923600),(550,1035913683920576611),(551,4722911475605067776056),(552,13355929156955920621615),(553,1089990971155439762),(554,106394327572154627270574144),(555,8486511163792654278743),(558,12550561934),(561,3473470),(562,200118633341003),(564,101167351881842),(565,124259646742642),(566,1117015863360421977),(567,1020099166546597742856454520880),(568,13429720619805338624043),(577,93694149376116759298514966),(578,9150422813657874776121),(580,38690090862199910749888537),(581,124259109585010),(582,1121520566459342962),(583,139104932954226),(584,1040433780785995891),(587,8929174493463661822102),(588,111834567574432649508929586),(595,100617193595030),(597,9150593986187239162008),(598,626472923923375135006473601138),(599,9150666030035837517881),(600,981902930294153331),(601,134156727574675),(602,9003029041347177382002),(606,13726043988680449474610),(608,74961001559282895781855294),(612,1035951067315855456),(613,614090803521155593099473854511),(616,12885418031),(622,1135030265762218073),(626,105563183792192),(627,576514084523606078),(630,1914089222441812010),(632,16376365212),(634,599232499111764944048062873743),(636,5608458770086332391440),(641,100615448510550),(642,66193411427281365165916182),(643,38689869460746876463071270),(644,6288161060378350418675836071182383),(645,4722888963654916128830),(646,36574175471427282584936465),(647,1062227515372777581783139631126),(649,1139532216458084546),(651,5132066196407472442731635341385922),(653,1751936541212688390),(654,436884901674221593),(655,1769950939722170374),(656,576514084792041534),(658,1026923531659968651),(659,1823994135250616326),(660,26039058466),(661,12550791341),(662,7084382990303103352984),(663,12483674158),(664,66524816007216),(665,118207567044679),(666,11806425149669825175577),(668,3318031),(670,19797934114),(671,41376927422658410936198717563786805270),(672,4722830383871055749134),(673,916111901088998416896095567906),(674,27112800290),(675,1139547611231617208),(677,1080969473349263407),(678,477436539975327778),(682,11677450286),(683,544997681681326127),(684,616566985757479884596939653314),(685,3547439),(688,128107534688406),(691,1094500068475199638),(693,3547447),(695,3187015),(698,66196141685020810497679382),(700,3547457),(702,5132066197314093011453614564507799),(704,14942313105852063088706),(705,1035908187906162790),(706,15052993570294320398402),(709,846816881224440323224990384150),(711,133605361377430),(712,14698561611),(714,3449175),(715,3514711),(717,3514715),(718,837768498281513018),(719,1080944184179867760),(721,873801144329126022),(722,2064615),(723,118207634554904),(724,9335169527061635563692),(726,85771705991302),(730,3449191),(732,873801141846098054),(737,3416427),(740,1089998668676251814),(741,873798944500670602),(749,684627416971264024),(751,3449203),(758,80273610948714),(762,16107380848),(763,1013428677374484683),(765,6863017558368784269427),(770,1884387),(772,2064577),(806,100615448510488),(823,8412557571359201657000),(836,819735405792378934),(838,837749804301860922),(844,12886155328),(846,113259496685702),(851,1008886590141939808),(853,1589832795231289391),(855,139104395993293),(863,119861331779735),(886,139104597442732),(888,76473745663674069454094493),(942,968376736504135827),(961,8966135553199758000274),(1014,7158178974346951868550),(1017,864786795631353905),(1018,196819561537603),(1020,1026942225639678146),(1021,995415378779332754),(1025,9150621011629736509529),(1026,9150593972441799458873),(1027,9150666047626010296409),(1028,3449209),(1031,9150593986187708997784),(1037,316949223900415307494430392345),(1038,13892763787),(1040,8855473062466562695215),(1042,8855473062466563088465),(1044,3481959),(1048,120960977592459),(1049,1441214007528063023),(1050,1080949682140356689),(1051,16308986003),(1053,100617260548135),(1058,11142315338119512449038),(1059,120410617790602),(1062,14429905038),(1063,450396249506594822),(1066,1116978479696191577),(1067,8892357587952331268290),(1072,3514721),(1073,3449143),(1075,138548264124550),(1076,864771402066083904),(1078,133605428519127),(1080,139102919450829),(1081,3481903),(1083,120958292828307),(1085,1008886590477484128),(1095,75264598406562216347639958),(1096,118209245438099),(1101,3383639),(1106,9150593984536427307062),(1108,9187577558973266985127),(1109,968374534997622918),(1112,7932924192900087103622),(1113,11745280139),(1114,14430003350),(1115,1116992773615525945),(1116,968374534997680271),(1117,13892968598),(1118,1139547611231699122),(1119,139103322202322),(1120,76473745654665222408388792),(1121,1139547611231748312),(1127,13208413754460270542886),(1129,12550791307),(1132,1035923583082487942),(1137,11806492703664302841873),(1138,7600842267176534622342),(1139,12550856851),(1140,8486484158686758821927),(1143,1794243),(1147,13577348635934797389872),(1151,450396248902615046),(1156,1116998267818156087),(1157,1896078671618916402),(1159,12550594707),(1161,13872496542763753201720),(1165,72846193360509896266252482),(1166,14161502355),(1169,13208332681418425950255),(1177,139104932987061),(1179,16980344949),(1181,139102919475357),(1182,139102986346675),(1184,3481963),(1187,968389382498336903),(1194,16980344941),(1199,1117015863091470423),(1200,12618090910408166268950),(1203,113809252540462),(1206,1080959577744744497),(1207,1080943079768596527),(1213,1013428127551529110),(1215,15101067328),(1217,118211594494102),(1218,2064537),(1220,1117015867252736089),(1226,8486186851289478258712),(1228,7084387452663326171179),(1233,963883580156289113),(1234,16308986039),(1238,136905573990569),(1241,616567892894588977933727752392),(1255,1040450275608510671),(1258,139104933011676),(1260,14765744211),(1263,133605428519125),(1264,12618090910408166268998),(1266,6752183951195412414550),(1269,16980541533),(1270,1094481374629412998),(1274,1040450275608486038),(1278,118761685827737),(1282,1139547609419407541),(1293,8929210537655386914954),(1301,139104530170037),(1302,8929061901822569136274),(1305,9187505488733838868674),(1306,1040450275608289415),(1311,616564265785070719723181252782),(1315,1121523865061089449),(1318,9298280542513306992820),(1320,11437499272096421175318),(1321,702645111263797335),(1325,1026941125591122120),(1327,136904768422005),(1331,9335174029561080512725),(1332,14429839495),(1333,8080642292014189273231),(1334,1116992773347090489),(1335,9150404798711757217846),(1336,133605831155925),(1337,10268860558),(1338,981904030141407378),(1341,1121523865061097589),(1342,38688024552122086167093270),(1343,1139533865859899488),(1344,75264635291046463315312792),(1345,8560298174177856389209),(1346,14429610126),(1347,842273747042099351),(1349,873796744135131270),(1352,8486470663288824971398),(1353,76473745663672971553325268),(1356,73450582456316567458594962),(1357,599232499111764944048062873734),(1359,1687745),(1360,9187568539678377894089),(1362,139103322202314),(1364,9335151502766045298844),(1369,599232499111769452597506064552),(1372,12282126478),(1373,75264635363083714307678358),(1375,16107708528),(1377,113811735830675),(1378,118209782341771),(1382,846818694760842776950768074774),(1385,74961665925842512922214550),(1387,139104395952301),(1394,7158165463545855164550),(1395,1099011914909573335),(1399,101167351849095),(1405,1035941176207073319),(1406,1035913679893553191),(1408,1139547611231748280),(1411,1523770),(1419,16107659376),(1423,139104060399773),(1424,108203104088588605979025455),(1427,1116994970222714923),(1429,139104597442741),(1435,139104530333877),(1437,76473745668175471400386712),(1440,9150422813660022513722),(1445,1135024764042879065),(1453,69521167673662056447795350),(1459,8855401009271242760281),(1461,963856092365594713),(1462,14429904911),(1465,13892763783),(1466,1139543762806513837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8225cca710021 0x2a6400844bb893e 0x130e24f8a9a897f 0x139a262c49f1459) (w 0x8c53e44c78046 0x133e24f84f4899b 0x141a269c88f0021 0x20dc00844df8046)) (q (w 0x138e011850a89c3 0x42273c8bd0021 0x8c29044e995ce 0x13d6011881a89d7) (w 0x42283c49f0b51 0x159c008450b9602 0x12ce25980108a23 0x4228ac9d50021))) (q (q (w 0x1bc400845198a8e 0x148e3c180108a43 0x1042194c0230651 0x8c47144118046) (w 0x150601185408a77 0x9322a3cb370021 0x127c559424d8046 0x154624f8b748a93)) (q (w 0x42227c023089d 0x127c20b45538b1e 0x37601180dc882f 0x99a17ac49f05e9) (w 0xc40084267893e 0x601180008063 0x125a2aec0230ae9 0x127c1394497893e)))) (q (q (q (w 0xce011803284e7 0x420f6c49f03d9 0xdf400842a5854a 0x61e011818686fb) (w 0x421a2c0230689 0x2694008455f93be 0x6960d280108ac7 0x42094c1290021)) (q (w 0x27b4008404f809e 0x159e24f85c88acb 0xb222b4c49f1435 0x8c03f42c9893e) (w 0x896011822480ff 0x422b6ca930021 0x924008426f84de 0x15c646180108493))) (q (q (w 0x422bac57d0021 0xb2c00843c7878e 0xab601182ac8597 0x1412093c023024d) (w 0x8c22545058046 0x15de43680108897 0x6a22bdc49f1499 0x127c24c41a9893e)) (q (w 0x114e24f84528933 0x4da12cc02304b1 0x127c0df4137893e 0x130601184c0837f) (w 0x12222beca2b0021 0x55c00844898046 0x106020801082af 0x7ea0fcc1f90021))))) (q (q (q (q (w 0x8c1d141fb8046 0x5ee011817a8747 0xd1e24f8023068d 0x106a1c9c49f0725) (w 0x1104008441b893e 0xa3e011828e8883 0x42119c0230465 0x8c1874011812a)) (q (w 0x48c23b83e88047 0x10a427b40958396 0x4c404a85490396 0x6ac03c80750176) (w 0x2560d381cb033e 0x6cc04a8075052d 0x1d60fa8a0509ee 0x60a04ac4eb0f6d))) (q (q (w 0xb1c42340bb94d2 0x86444880ba8247 0x4c645586888177 0x1fa05dc8d30175) (w 0xfec276418394da 0xfec3eb419f88c6 0x19e426f8676834f 0xe341b383da8397)) (q (w 0xc3e08083ec852f 0x1b9a1b3c87308c5 0xfa638d87191642 0x12f21f6cb210dd1) (w 0xfb439b44298bce 0x95425543ed8e6a 0x12ae068812a893f 0x16541ef44ed81ae)))) (q (q (q (w 0x19822c3c9610aff 0x25541c645898196 0x16364148462871b 0x163e39082af0fa9) (w 0x14522c9c28f0cfd 0x740e143c7878e 0x7c4311401d838a 0x165c4308acd12c2)) (q (w 0xbcc03c85108b33 0xcac2714079897e 0xc0c13442f385fe 0xcae23986fe84d3) (w 0x1dc225fc5df07bd 0x13e431245119346 0x16a60f280dc89f3 0x100c08481fb02a5))) (q (q (w 0xc0c1ae872e8b63 0xd721ecc3d903be 0x11ec037435d8606 0x16ce06781ce88f7) (w 0x19622dbc985039d 0x120e39f87050906 0xdae0f0836306d5 0x1572056c0ad0835)) (q (w 0x1a242ed850306ca 0x10c04381870126 0x24e4b38057004e 0x50404984790795) (w 0x3e410e859d0bda 0x2a2c07880fb01fa 0x9c02b896710f6 0x9e1d0807b048e)))))) (q (q (q (q (q (w 0x24e2b181ed0645 0x181428c81cd09cd 0xb9416940f98002 0x43db404b8096) (w 0x7ec38340fb89fe 0x7740fd40fd8e3a 0x7b616f83f6830f 0x1112025c3990095)) (q (w 0x4140d841b7836e 0x87610c8217029a 0x18a16fc37309fd 0x22940e4843f06c6) (w 0x63c2cb856b0686 0x18142458445086e 0x11f423c828d0aaa 0xf2e12b80690712))) (q (q (w 0xfec1ef81931215 0x106e2f685830d1a 0x7b22cec5150d01 0xe64123830d0376) (w 0xb4c2fb82aa83db 0xcc406584f08b77 0xe6412381bb065e 0x1ec06880ae8b7b)) (q (w 0x15ac28487348b7f 0x35c27684370746 0xe242aa80d508f2 0x55c296857489db) (w 0xaec1ea84ed09ce 0x7b4302832108ea 0x11e423e832f05a6 0xfdc06b80cb0182)))) (q (q (q (w 0x91c04d834b069e 0x7b61cc85bd00f6 0xb4c1fb83a10b75 0xd6c2bf834287ab) (w 0xc02e802f07aa 0xe240f680690b7e 0x1762de82fb010e 0xfdc065833b0ff5)) (q (w 0x7b602e80ab00f6 0x34153816b01dd 0x30416940ef8732 0x29d423c834d01de) (w 0x29c03d824703da 0x1cf2060c05d0156 0x1a02077c63f03a6 0x1a020b5c323081a))) (q (q (w 0xd6065816b006a 0x1ec08c80930a05 0xd40dd416b8156 0x2ac0608399048e) (w 0x25201ac07b00ba 0xeb417480e306f6 0xb541c4883114b6 0xa3407d405d8732)) (q (w 0xc743fd82570662 0x11e4162805d0d7e 0x264006803500f6 0x131a02ec0ab014e) (w 0x1ec32686a706ca 0xe240b580a7006a 0xa3202ec2d500ba 0xc7404ac2570662))))) (q (q (q (q (w 0xfca060c07b0d7e 0xeb41a680f909ba 0xa9c41881bf05a6 0xd423c80010182) (w 0x15c1c480a70132 0x30602e807b0156 0x1064169829b0559 0x1eb40db841104c2)) (q (w 0x1c4c0b9814108f2 0x30439787b10f5e 0xbec04380570126 0x2ac006803500f6) (w 0xe2423e855502d6 0x61c572405d80ba 0x1741aa859f0712 0x91c1c4847d0aaa))) (q (q (w 0x17623a80a700f6 0x15ca049c3a10ff5 0x3061c48427084a 0x77c06084750f61) (w 0xd437a872f0c96 0x4441f140c180ba 0x11f434485830aaa 0x167c1ce84790b4e)) (q (w 0x17403d80870712 0x6a42ba40f98152 0x3ee1cc807b048e 0x71c0ee812b0906) (w 0x14d439a416b810e 0x5ac08883d10c9e 0x4ac07d870482d7 0x1ba437f81fb03ba)))) (q (q (q (w 0x15cc1ef886302d6 0xe24302840f084a 0x3e4153847900ba 0x44426640f988ea) (w 0x1c143eb873f0cb2 0x3ea0b5c54b01f7 0x25418f85150296 0x2541ad8504812b)) (q (w 0x2624282409580d2 0xe2423e8555012a 0x1a40608035010e 0x11d423c807b0126) (w 0x17407c81cf0556 0x96c150831c812b 0x1ec07c80950183 0x1114146850e812b))) (q (q (w 0xcb4198847508f2 0xbec043838904ae 0x3e602e8069006a 0x11e42aa817901fd) (w 0x226c2d0838908fa 0xbec04389890686 0x3ee02e8069006a 0x10c406d88350f6d)) (q (w 0x13e428a829902ea 0x165c1a1835b07ba 0x11f41628555088a 0xc7c23a825f01f6) (w 0x9406480d301f2 0x2bc04980c1005e 0x91c043838900d2 0x17401a807b05f6))))))) (q (q (q (q (q (q (w 0x106a012c399012a 0x11e40bf8689042e 0x91c1c482c7054e 0x2a402e807b05f6) (w 0xaf428088668127 0x2a403d82ab0576 0x55432940f98126 0x19c42ce867f07fa)) (q (w 0x202430282e3096e 0x3ee21285d307be 0x3ec0c78afd0391 0x155433083df10c6) (w 0xa0c23c838908fa 0xa8c12f80d30192 0x91c043847501f2 0xd3c209805d006a))) (q (q (w 0x25401280930696 0x32427840258732 0x2540128331065e 0xf841658592804b) (w 0x1e92049c3990d02 0xd8c049839f09e6 0xa442cb859b0686 0x11f42aa86710712)) (q (w 0x2d4034829b0712 0x91c04380cf018a 0x1afc02e803505f6 0x30418e83310646) (w 0x24e03d80250136 0x24c15380c50b59 0x9603d8025012e 0x167c00a82e109d5)))) (q (q (q (w 0xe2404b80cd0d4e 0xfc200ac03500f6 0xbec1c486890836 0x24e23c805d00f6) (w 0x1c4c3d88175055d 0x1bd43d786250f5a 0x25621b84eb0ab6 0xbc16982d505ca)) (q (w 0x17401a80150126 0x11e41d4832f075a 0x11f41c4855508ea 0x561cc8247004a) (w 0x13bc4c4855d01fd 0xb4c52d87f90526 0xdcc034802f012e 0x87410b82c70aca))) (q (q (w 0xd403d8087002a 0x11f42aa84750752 0x91c01284790712 0x16aa00ac39900ba) (w 0xd8c21f812f0582 0xea41d6855d114a 0x374397409380d2 0x13cc0498625100a)) (q (w 0x2dc05a83730a96 0x6fc10b80cf019a 0xd403d8087015e 0xe2423e855508ea) (w 0xc02e802508f2 0x8cc22c4093802a 0x1ebc26487ad00c6 0x4fc27585c30d4a))))) (q (q (q (q (w 0xb4c10c82d5087a 0xd4049834f058e 0x11f42aa83a9075a 0x17401284790712) (w 0x12c16a80948127 0x91c1c4834f05a6 0xcbc1d68025006a 0x7fc04a404b80ba)) (q (w 0x2bc0668389036e 0xc049804b00d2 0x11e423a8555002a 0xbec043838908fa) (w 0xeb402e803500f6 0xea401380250752 0x6ba00ac025006a 0x11e413d4027927a))) (q (q (w 0x1ec00a831d04ae 0x219a017c02f069e 0x71c10d81dd0a32 0xf7c404886307fa) (w 0x148c17185a7096e 0x3d435385830222 0x91c0438a8b0d12 0x1afc02e803500f6)) (q (w 0xe2423e8555002a 0x3240b5404b88f2 0x155434080c7018a 0xc2c19f40938712) (w 0x63c0fb87b5100a 0x1ec40e381c903ba 0x155437a87ad00c6 0xeea04ac3df10c6)))) (q (q (q (w 0xb9205ac0d3019e 0x71c0c783110916 0x18140ba80b50806 0xe641c483df10c6) (w 0x10942e982d5071a 0x98c3f940b58712 0x155405a838d02e6 0x13ac1d684250ba6)) (q (w 0x8b205ac38905aa 0x29bc05a88070136 0x13ac26383ad0a2a 0x24c1238389012a) (w 0x15c23a82d305aa 0x94017847d08f2 0x96043803500ba 0x11d418e83310795))) (q (q (w 0x21c012804b0152 0x17401a807b05f6 0x24a012c0150d7e 0x17423c847d010e) (w 0xcbc09b847509fe 0x1ec00a80250642 0x9657d8410802b 0x215a017c39904bd)) (q (w 0xe644d940358732 0x1761cc83048097 0x28ca003c399000d 0xe6425640938732) (w 0x2d61cc8312812b 0x246a05bc3990715 0xe6433740c18732 0xb61cc802c81f3)))))) (q (q (q (q (q (w 0x42a07dc3990a41 0xe6429240ff8732 0x4be1cc82428217 0xbc209bc3990349) (w 0xe642ac414b8732 0x5ae1cc830082ab 0x145a0bac3990665 0xe640fc417f8732)) (q (w 0x6961cc8440830f 0x1e2008c3990021 0xb407040798732 0xab2016c10503d2) (w 0x90411e852f0282 0x27d20d4c7090442 0x248a0d7c9cf002a 0xa520ddc2410476))) (q (q (w 0x16340dd41d38a9a 0x35430d41bb8456 0x1d5423c874083db 0x1d620ddc6cb0376) (w 0x11f40dd41a98352 0x8ec11a81b68377 0x1d020fbc389047e 0xee42bb41bb8376)) (q (w 0x7fe25f84a883f3 0x86e0dd85630dd5 0x154a10ec3b90a29 0x7dc0d442218156) (w 0x6a63a087450436 0x8e442680570e81 0x1bac16c81a90082 0x10da0d4c7410376)))) (q (q (q (w 0x17c3658171044a 0x3439283890e82 0x31c30d884d0086 0x17e0dd86eb0156) (w 0x19042cb83650681 0x8ec1c480c5088a 0x1d3402f8745047e 0x8fc12081fe80bf)) (q (w 0x17c33341f78352 0x8fc11d81b680bf 0x1c9406e81ec83ff 0x6ec375800d00be) (w 0x1d9418c864083db 0xd040f684db0166 0x11142718597096e 0x8fc120823b03fe))) (q (q (w 0x34268805f0352 0x113a059c1bb0dd6 0x19040f281fb064e 0xd6c1bf83810eca) (w 0x1d040598745035e 0x17c392824b0d26 0x6ec375800d09a2 0x20ea02fc6cb082a)) (q (w 0x63c2da84210156 0x90411d81f707be 0x17c3aa800d09a2 0x2ce0dd86eb0d96) (w 0x135c21884ef0ec9 0x16d41a087f506b6 0x138c1ef8597096e 0x8fc120823b088a))))) (q (q (q (q (w 0x6ec375800d09a2 0x1b2c02f87550352 0x1d0423e80b30e8a 0x1641d282ac80bf) (w 0x2ce152851480b3 0x30a0d4c1eb000d 0x10ac19c404d809a 0x2cea0ddc4250b42)) (q (w 0x16c437f41eb86da 0x23920f6c4d103f6 0x2840058005018e 0x1dec09a81fa83ef) (w 0xb40d441ff845e 0x6a6062866a805b 0x86e0c784b705c5 0x1dfa115c4570f15))) (q (q (w 0x10da116c389051e 0xe24263422f8712 0x19ec49d87e4846b 0x1ee03d88ba8473) (w 0x211211dc04304d9 0xe242aa87d906ce 0x1c7403d85550a96 0x2afc1c4823b123a)) (q (w 0x1ec029826c80f7 0x1fa03dc77b0472 0xe2439c854b03be 0x8ee0ef853a8473) (w 0x30c4b680430449 0x2b0c2aa867b018e 0xe240068739086e 0x31c0648238847b)))) (q (q (q (w 0x1bfc33d88bb0aaa 0xe242fa8653047a 0x18b411d840e8473 0xe24329867b018e) (w 0x8f40648738847b 0x28437f84250ae6 0x19ec1c485f50472 0x31c33d42398ef6)) (q (w 0x5861c48160847b 0x58a0afc38902bd 0xe240e241638712 0x71e1c481c6838b) (w 0x70a11fc38908dd 0xe240e441c38712 0x90602f884e8393 0x100a121c38907e5))) (q (q (w 0xe2421242478712 0x96e1c483de8497 0x111212fc3890879 0xe2423142638712) (w 0xa3e02f85268507 0x1602149c05f0765 0x17c2c2429980be 0xa8e02f851a8543)) (q (w 0x14fa155c05f0a3d 0xe2426f42bb8712 0xb061c484e2857b 0x13d2162c38909d5) (w 0x17c47f42cb8712 0xb961c4841085ab 0x93205ec05f0179 0xf5a126c05f0712)))))))) (q (q (q (q (q (q (q (w 0xe2408b42e98712 0xbc61c4833e822f 0xd12180c38906ed 0xe2403f43058712) (w 0xab61c482ac80ff 0x962185c3890a09 0xe2426042598712 0xc661c484888627)) (q (w 0x7ea047c389011d 0xe241d141fb8712 0xc861c48346863b 0x56206dc38901b5) (w 0xe2411941598712 0x17e02f82128467 0x8a109c38904e1 0xe2414240238712))) (q (q (w 0x72e1c481ca84e3 0x920c1c3890305 0xe241b540258712 0xc8e1c4841a850b) (w 0x67a0dbc389036d 0xe2400e419f8712 0xbce1c482f2803b 0x6ea07ec38901f9)) (q (w 0xe242c341bb8712 0x7fe1c481fe864f 0xf44117856b038d 0x1ba197c6ff00de) (w 0x234c037433186fa 0x5d610081748667 0xeaa0bfc2eb02fd 0x806153881d002a)))) (q (q (q (w 0xa9e1748533119d 0xfba150c1fd0541 0xc6412382630942 0x41a0f1c1e3011a) (w 0x1faa020c0a10082 0x10ba083c65903ca 0x1cda0abc57102ae 0x21c0e442eb9332)) (q (w 0xce6119819e8633 0xc0219dc35b0469 0x4440e3433f875a 0xd1608888208683) (w 0x94419e820f06c1 0x94603181c6841f 0x4441538087038d 0xd5c2298358854f))) (q (q (w 0x22d44c1802e868f 0xd3e23b806e869b 0x6f21aac1df038d 0xe601c84f70272) (w 0x4e618b80a306a5 0x150a18bc0c90cf1 0x6c15e43598326 0x14ac03740198032)) (q (w 0x5160a2806e857b 0x14542b884430a25 0xcfe19f824286c3 0x145209bc13700dd) (w 0x15bc02f43679502 0x165c4f0828104d2 0x17e1318243046a 0x234134c3270edd))))) (q (q (q (q (w 0x1ec2cf42818dde 0xc9e25b82c080f7 0xdae25b818f0641 0x9321bbc2db0469) (w 0x242437e437d86c6 0x2da1c0c2ad00fe 0xe261b08515077e 0x58200ec53d0039)) (q (w 0x8fa0f7c16303de 0x46211fc17705c2 0xe2e1ad8363035e 0xe36203840907b5) (w 0x1ad2147c28f0a9d 0x721ccc0e702ba 0x1bec0c981e10aae 0x218c3e887b90d5a))) (q (q (w 0x1194156439f84b6 0x17ac25e820d08b2 0x96c2ef81fd0b9e 0xf921d1c3fb0743) (w 0x10cc11888f7078a 0xee453f43b383f6 0x7f42f583288777 0xf1628a87808653)) (q (w 0xd821c1c383147d 0xde412e4361812a 0x7cc20b4379861a 0xf56302826e8797) (w 0xb1c1b68095071d 0xbb617684ee812b 0x19aa1c7c3c30a29 0xf5e0fd81dd01f6)))) (q (q (q (w 0x1f443e083a30fb1 0xf7649b84a48747 0x9621efc4010efd 0x101420e43e1896e) (w 0xdc41bb43e3880e 0x11c155853686e3 0x1bdc05e85448557 0xdde37d81130d0e)) (q (w 0xb141f2c0cd0489 0xdc401043138626 0xfec21983b1075e 0x1dcc3b7877b0efe) (w 0x8612d85b50eee 0x92119c23308a1 0x294c08c416f82de 0xd6c0d7880286e3))) (q (q (w 0xec623e806e875f 0x1c7430b8b4103e1 0x2c8424382ae87df 0xfec23e806f08a2) (w 0x96c2da822f0ab6 0x8d21f8c25f0b86 0xebe1d783f3904a 0x167c17d80a9128d)) (q (w 0xfec1f884a90472 0x177c18b8479075e 0xfbc0c9820104b6 0x33c069826310c2) (w 0x13fc25b80228153 0x2a44c48243075a 0x218406980cf07de 0xbec191402384c6)))))) (q (q (q (q (q (w 0x24c097813906a2 0x21c4477818d00ee 0xfca054c20108f2 0x27ac121412f8456) (w 0xfc42528b67096e 0x2a423c812f07f6 0xc5c01186630326 0x177c06480d3019e)) (q (w 0x1134252402384b6 0x12ec0d7828d096e 0x64c1b8825b0bbe 0x5e41ad88550cc6) (w 0xc5c13188610046 0x1a0406480d3019e 0x8e06486710192 0x2a612288550469))) (q (q (w 0x1432011c023153d 0x18d433b867f0116 0x34c06480cf0c1a 0x2a2045c0c90cf6) (w 0x33c06980c908f2 0xf3c137408b8116 0xcec2b8412f89ce 0x11e406982450846)) (q (w 0x342a3812f0c0a 0xb4430480230116 0x19641ae87a68047 0xbec2c882ac8117) (w 0x4e612d85df0952 0x32433584750045 0x15ac2da82a68047 0x78a0bcc22f04b6)))) (q (q (q (w 0x10cc165418d86d2 0x46e08d806e835f 0x1ba090c12100dd 0x56c030405b80b6) (w 0x5360ad814c80c3 0x1ba0a4c14900dd 0x5a4037405180a2 0x59e0b3806e82d3)) (q (w 0x23620f1c15b08fd 0x56c0c5422b82b6 0xa360ad84c28317 0xc22153c15b099d) (w 0x2aec03742cb82b6 0xc260ad854885a3 0x1ba018c15b0061 0x22cc0374317958a))) (q (q (w 0x79e0f3806e8647 0x1ba0eac1d500dd 0x56c18e433b87ea 0xd76534806e863b) (w 0x1ba09ec15b0279 0x2ec0374371877a 0x36606c806e8177 0xcba0fbc15b03ed)) (q (w 0x56c1c1432f82b6 0xe0e1e5806e82b7 0x4ba037c0ad00dd 0x8c11340ad8a8e) (w 0xca2011c0d7001a 0x89e0f0824b0bde 0x1cfa11ec23d0639 0x86c0e1431d8046))))) (q (q (q (q (w 0x92c2f78913057e 0x10741fc822f0ad6 0x96c2da84330222 0x1cd439c84ab0437) (w 0xca601187070382 0xb521d7c0cb0cfd 0x72404780e90122 0x1c621dec111052a)) (q (w 0x150a0e9c68b03a6 0x74c0c983bd0d5a 0x8bc2b5855b02e6 0x12920e9c25b0bbe) (w 0xa8a1dec40b080a 0x23e034808f0122 0x3a40a1806b051d 0xafc0e181c7002e))) (q (q (w 0x5e0888541052a 0x5c38c86ad06b1 0x10c453d401782e6 0x98417d841f04b2) (w 0x724043835706a6 0x96c2da822f0ad6 0x246034806b870e 0xba035c06b011d)) (q (w 0xbe049826b06f2 0x18ca047c51d0cb1 0xd8c02f409381ba 0x1cf4397872d00bf) (w 0x9660e783228287 0xdd433280c50c7d 0xa560bb807e851f 0x15ac15f80e70039)))) (q (q (q (w 0x96c2ef83bd045e 0xe2c394401d8326 0x8c39780c708aa 0xd66011866486a7) (w 0xb021bcc17307b5 0x7ec18181dd14be 0xfda160c71d0e22 0x276425442f985f2)) (q (w 0xc0e0c9825b0bbe 0x19c21c5c39f0fa9 0xc0c1d683c30626 0x7043bc838b07f6) (w 0x8c58383b10e52 0xa642f484bc8797 0xb141218191050e 0x12941818325075a))) (q (q (w 0xef412f85c30952 0x135412d85df0326 0x6441fd87768323 0x13241dd83028323) (w 0xec41e587790322 0x1b416a4191960e 0xafc52880e7022a 0x64c1de822f0ad6)) (q (w 0x1dfa036c25b0bbe 0xc4c3bd8021050a 0x84402806c8043 0x1de41c583fb0952) (w 0x64c12d85df0382 0x8d406382448043 0x1264176835b0cd6 0xbec25b825b0bbe))))))) (q (q (q (q (q (q (w 0x64c1fd84a9094a 0x1de43bb825b0bbe 0x1b416682ec81cf 0x129403482fb096e) (w 0x1e5c26483350952 0x843bc80e70f5a 0x8c1d881910e52 0x64c12d85df0382)) (q (w 0xec43c04021960e 0xc9c27f40218042 0x9dc1dc88bf05f6 0x77c14a40e78042) (w 0x45606a863d0c2e 0x193a073c0e70e45 0x19e41fd801d03be 0xf741d280d10196))) (q (q (w 0x96c2ef80230772 0x64607381930042 0x12a432c81df00d9 0x64c12d85df07f6) (w 0x1cfc3ef87d701a2 0x39c0c880230042 0x1c1c068811481cf 0x456010871d0046)) (q (w 0x19e20c8c37f05d9 0x78403642878196 0xef407b85e7097a 0x96c2ef83fb0952) (w 0x7041c5869b0326 0x12dc0c8849880db 0xfec25484a505f6 0x6460c9825b0bbe)))) (q (q (q (w 0x740ef80d10c9d 0x1ca4143806d0322 0x8407381150762 0x654214401d8046) (w 0x57400c824101ee 0x1c74088843303de 0x9dc1f4871b0e0e 0x8c34587150e32)) (q (w 0x16d4117855b0382 0x6600e825b0bbe 0xfb4157848708a1 0x1cd439c8737074a) (w 0x77404840218382 0x5c32881d30222 0x15ac0e087d90f9e 0x842ef8193077a))) (q (q (w 0x97c2e1801d0032 0x8bc2ad825b0b6a 0x14d43ee84d50046 0x92c2b987d90aae) (w 0x170c00e80190042 0x156c12d85b504be 0xafa00bc023045e 0x1b608882af0462)) (q (w 0x117c05e8b1f11d1 0x57414b8545021e 0x1f441cf867702e6 0x5c0a0839900da) (w 0x640c983bd0042 0x92c2e981c10046 0x16d4117856b0ab6 0x97c2e1825b0bbe))))) (q (q (q (q (w 0x843834017803a 0x16d4117855b0046 0x7412f85c304b6 0x1f7c03687d68043) (w 0x7401080170032 0x5e117855b0ad6 0x3a41cc401988f6 0x8621c8016803b)) (q (w 0x5c048c4790e51 0x31445b40e78046 0x15cc0b98833060a 0x25ba074c1c10496) (w 0x19ec3f18531018e 0x150a074c0e901ef 0x96c2ef8193077a 0x456117855b003a))) (q (q (w 0xa8c03883e109f9 0x14a414b810f08be 0x92c2e9817302ba 0x7412d85df077a) (w 0x64c0a0822f0ab6 0x94c18f893a80e3 0x1c423c877a8323 0x105407484d5022a)) (q (w 0x8400c801701ce 0x642d280168033 0x5c0e080ac802f 0x8621982268033) (w 0x1cbc39e828f0499 0x1c601187310e6a 0x1ac412782270fb9 0x183c01040e78f7a)))) (q (q (q (w 0x14c40bb86290c4e 0x11b4339824c81d3 0x33406386770ce2 0x1c41d8877f01d2) (w 0xec43bd4071802e 0x9844fe407180e2 0x233c095835b00d2 0x44410d824d06fa)) (q (w 0x1cc439a872f0e7a 0x3a612d85b50382 0x155c07381730b1d 0x156c583801701d2) (w 0x39e0118071045e 0x1c407380f70e71 0x39e23d80718046 0x2184038835306b1))) (q (q (w 0x8c39e80e70522 0xe0405e829e81d3 0x15142d7810f07fe 0x2c9c0fe815d052e) (w 0x740b985570f92 0x8bc2e9855b01d2 0x5c0e080e70496 0x1c420a8023160e)) (q (w 0x12bc11e847a817b 0x8c0e080bd0e72 0x11ec302407180e2 0x39e03880bd8032) (w 0x3a603883a70031 0x1dea07bc0230e52 0x4a407480f707ae 0x39c03880170382)))))) (q (q (q (q (q (w 0x23a073c31d00e3 0x1a0406280c705ee 0x1edc03887e501ce 0xa94013407180e2) (w 0xec403c804f05c6 0x12dc1ad836900d2 0x18fc095891305d2 0x11ec302873501a2)) (q (w 0x5c39c81c10e7a 0x8c12585ef00e2 0x9e011873f017a 0x19dc339865b0041) (w 0x11ec1d780cb0cf6 0x2f40388017004e 0x9e10880708043 0x24419440218042))) (q (q (w 0x1c401080230e7a 0x25bc06f867a809f 0x344095830503f6 0x8c1258573009e) (w 0x8601080710382 0x1814008c1a50021 0x5c0e080190252 0x5e013802100e2)) (q (w 0x8c34c4019869e 0x84138863e8043 0x25fc011873d0e5e 0x11cc00b40218046) (w 0x13e23a8016804f 0xcfa038c0c70c3d 0x13c038407986c6 0x840f0801901ba)))) (q (q (q (w 0x23c027866a811f 0x19fc0b88196809f 0x643ee80210b1e 0x9c027822f0ab6) (w 0x9e04a80b28043 0x13e32780c50ced 0xe940a081110465 0x170c34787370e6a)) (q (w 0x31c33b408f84be 0xafc06e81110c52 0x64047822f0ad6 0x14a204ac023160e) (w 0x724358865100d6 0x156c0e0811100da 0x64c1de822f0ad6 0x77c0ee825b0bbe))) (q (q (w 0x23c04a81df009e 0x640108b070046 0x123c249850a809f 0x13c273812f036a) (w 0x8400b81c10c0a 0x2302010c01708e6 0x84391404f86fe 0x1b6010831c80d7)) (q (w 0xabc0b881650c65 0x8bc2ad87df0fae 0x1b400c806b0042 0x55a00bc01708e6) (w 0x5c2c44019802a 0x185c24282948043 0x1ae01187070e3a 0xdfc25d817f05f1))))) (q (q (q (q (w 0x132036c4d5041e 0x8fc023408f814e 0x34442285390dea 0x44c095855b0a8a) (w 0x7ec172824b045e 0x1c0c37d86fd02e6 0x1a1c37b86ff02a2 0x8c00b86e90dce)) (q (w 0xecc3e740478762 0x92c2e987bd0fb2 0x256117855b003a 0x2f60fd81e5056d) (w 0x57206fc02305d5 0x116a04fc1fb013e 0x1cb41148461053a 0x18fc132820106d2))) (q (q (w 0x28404c80ef10d2 0x213408c80c3010e 0x1cdc39c87310d1e 0x165c06f873d0e6a) (w 0x8c12f85c304c6 0x88a073c0470762 0x39a074c04300a6 0x8bc2ad80e905b2)) (q (w 0xec401187070e6e 0x2543ee40e7808e 0x1eb44c4816c812b 0x2f41cd40ef8f62) (w 0x30c04c884d01de 0x11c1d880e70002 0x2f41d787b4817b 0x89205ec0470002)))) (q (q (q (w 0x3a42a5806b0132 0x156c05e804300a6 0x39c04a8023045e 0x4c2035c3b1008e) (w 0x1aa04ac0ab103a 0x11e23a804705b2 0xde406d82b508e1 0x173c07684a509b2)) (q (w 0x45c0fe820d0b5e 0x96c2e9855b0bbe 0x5cc0fd824b045e 0x8bc2ad811680d7) (w 0x11e402340bd82e6 0x36e4268118808f 0x1452073c4b914cd 0xc6c11b40ed8ff6))) (q (q (w 0x3cc17140ef8356 0xb6410080ef01ea 0x12a077c36d0492 0x9bc25a801512f6) (w 0x11e41b6840d0c0a 0x39c2b6404b81de 0x7d407d40e781de 0x7c403982aa81df)) (q (w 0xd6c00d84a3094a 0x291c0f78421096e 0xc2408681331152 0x98c430830f0bf6) (w 0x177c2da822f0ab6 0x1c8c1d8804704b6 0x1c4c07e81dd04ee 0x1b9c383871d0e32))))))))) (q (q (q (q (q (q (q (q (w 0xec400b80230d16 0xa6c1bd86f28037 0xb94156866106ee 0x1c140a886fd02e6) (w 0x8c37486ff04fa 0x162a039c3b1002e 0x21a431f820106ca 0x46404380a10132)) (q (w 0x1cbc074884d0186 0x165c16c80230e6e 0xec4117855b04c6 0x10c55c85ec81e7) (w 0x4340ae81ef0282 0x1ec0fd81dd0bf6 0x1cc18782d90402 0x11c1d8822f0ab6))) (q (q (w 0x10c19080da80f7 0x5740f784b7041a 0x7742fd810d1152 0x156c039830f03f6) (w 0x1ec02383b1045e 0x3cc00e83a300f7 0x8bc12f855b0b86 0x6c03983b109aa)) (q (w 0x44c11440db808e 0x2f416b87a71696 0x8bc2ad859702ba 0x1f9413188610896) (w 0x26443382010726 0x30c08c80870142 0x1f7c0748141109a 0x3cc2ad85df003a)))) (q (q (q (w 0x8c117825b0f6e 0x1cc16c83b1002e 0x1c1200dc0db0036 0x6c0238017015a) (w 0xc404a40ad8c0a 0xb641d8801701ce 0x2d2c0dd4031808e 0x15c063884d018a)) (q (w 0x1edc34082d910ce 0x6c30280ad0062 0x1f940fd81dd08d2 0x2b401883b1063a) (w 0x2ae200dc01b0c0a 0x6a018c2250086 0xc4117401b88f2 0x6a018c1730142))) (q (q (w 0x9fc183401b88ea 0x4640438113036e 0x30c172826104f6 0x3a42a582d3109a) (w 0x1cfc2ad80d502fe 0x67c21d829b0562 0x37c39a82d900b2 0x1cc439386e90e6e)) (q (w 0x5c01187070d1e 0x1b9a02bc3b1008e 0x46202cc01700e6 0x80409980ab0582) (w 0x2b942fd8309051a 0x3f413b81dd0062 0xec4011870b0e3a 0x16416c801b00ae))))) (q (q (q (q (w 0x1ec1cd4031808e 0xc3c018801b00ae 0x6a018c04700b2 0x6a018c0310422) (w 0x12c10840218042 0xc401080470036 0x56a00dc47908ea 0x8c39440218886)) (q (w 0x5c37740318036 0x29c26240478036 0x11ec00080050242 0x6c3c0404b808e) (w 0x5dc03881ca80af 0xd5c0ee826100fe 0x6c11a835b09ee 0x213402882450156))) (q (q (w 0x2a442178497021a 0x6c02583830062 0x11ec02380ab00de 0x39403a85fa80a3) (w 0x1e0450281f50132 0x6c11a835b1346 0x90c17982a080b3 0xb6c16b80cd0a22)) (q (w 0x1ddc1fd8059048a 0x11ec3bc869b0ee6 0x6c0288119008e 0x6c3bd404b8096) (w 0x1dc2025c04b00a3 0x12e02580598036 0xc40b98b6d0449 0x11c055804b045e)))) (q (q (q (w 0x6c1e6870c80df 0x1ce00d866a80e3 0x12c11683e50995 0xc403781190036) (w 0x2f40a0806a80eb 0x1c343bf869b0ee6 0x29ca035c01b002e 0x1aa03dc0cd00c2)) (q (w 0xc40258075082a 0x2a0c0c8859880d7 0x4cc0438099018e 0x6cc18485fb03ae) (w 0x1e04335830f03ee 0x77400d80230522 0x1d608c804b03f6 0x1d420a8071022d))) (q (q (w 0x174c2ad838d003a 0x5cc035824b045e 0x12c00b806f0062 0x152c112401d808e) (w 0x12e05580431172 0x7602c801d00a1 0x2ac19e831713c9 0x74023804106ba)) (q (w 0x754000404188f6 0x79a035c47b008e 0xb440fa85150786 0x7341b3406f86da) (w 0x1f4076806f0132 0xdb41ea860505c6 0x104023806b00ae 0x10623d8023003a)))))) (q (q (q (q (q (w 0x5ec12280c700e5 0x104018801b0efe 0x1be00d83c480d7 0x1ac0238221054a) (w 0x1aaa038c01d0036 0x2a04288834903ba 0x1cc03780ef075a 0x6c3a1878106da)) (q (w 0x1040188071003a 0x164028804700d6 0x1dfc0ac8644803b 0x1dbc1ef82668083) (w 0x7400d828a80a3 0x32c10e8680803b 0x1be1a7801c80d7 0x1dfa038c5cb0185))) (q (q (w 0xa9c06140758036 0x23c019407d814e 0x16a430f408f808e 0x19ac01880c50c8a) (w 0x1bc02c808f00ea 0x32c00e84730036 0x1bf202cc01b0cd6 0xa0c4a0827d0742)) (q (w 0x1a1c37384d50902 0x5c00e80590dee 0x5c00e84810656 0x2ac239828c802f) (w 0x16600d81f7003a 0xb7415982ff0525 0x90c11a82670686 0x165c3b985110c3e)))) (q (q (q (w 0x31c08c801b04c6 0x7dc14680870ee2 0x31423980590036 0x1bc00b801d0196) (w 0x164248807c80b3 0x6c037801703ee 0x104394401780e6 0x15dc08c801b0046)) (q (w 0x1e0406280170786 0x76a011c0730036 0x27408e8ad305be 0x1d421a801f000e) (w 0x742be8ad7029e 0x6c00b8023054a 0x15c3b880470156 0x4740c040078036))) (q (q (w 0x77456b838509fe 0x49c03c8003075a 0x46412585a1003e 0x7dc0a785230062) (w 0x8c00d801d069e 0x1d40038017008e 0x1dc400d866b00ae 0x11cc03980cb0036)) (q (w 0x134c5ad4007803a 0x1e0200fc0ab058e 0x5c003801b071e 0x19c45b582428047) (w 0xeb41df818703ea 0x11cc0a7801f0a2a 0x7400b80470036 0x8c3408023000e))))) (q (q (q (q (w 0x740138780803f 0x8e00380170036 0x1e04018c0ed04dd 0x1c00f86050046) (w 0x6c03781f7002e 0x8e00e8473008e 0x13fc0a7846b0ad9 0x5c00d802706da)) (q (w 0x76340801d000e 0x1ac00fc01f0046 0x32c00e8017000e 0x6c34e4007803e) (w 0x1c004800f0026 0x1a004c20b000f 0x69c09c400f8432 0x4fc0074013831e))) (q (q (w 0x6e0ce8006802f 0x1a00ec1a3000d 0x854003401f862a 0x10610b80068047) (w 0x1a023c145000d 0x6b400340578292 0x1ae0a3800680b3 0x1a037c8e7000d)) (q (w 0xccc0034073923a 0x1f6270800680eb 0x1a047c2bd000d 0x12cc003409581f2) (w 0x2b6004821e813b 0x1a05ec10b000d 0x168c00340db8b72 0x396198800681bf)))) (q (q (q (w 0x1a073c563000d 0x159400340e9826e 0x3be3ae800681db 0x1a079c199000d) (w 0x38400340f5921e 0x19e033800681c3 0x66a07bc45d000d 0x20c00340098012)) (q (w 0xde01b80068107 0x1a040c081000d 0x4f400340b18162 0x3ee1b8800681f3) (w 0x1a05dc0bb000d 0x1fb400340d981b2 0xb6016800681fb 0x1a085ca87000d))) (q (q (w 0xf0c02a4007962e 0x6c4020410f86f6 0x45607e80228227 0x45e0f9811b01c1) (w 0x15a408cc073108d 0x254020411b80ea 0x4760c78040812b 0x59c07f81e901c1)) (q (w 0x8a023c117008e 0x5a413640ff80ce 0xec4423800f0ad2 0x1dea08bc0bb00ea) (w 0x1dfc3778729050a 0x2ec03480d9069e 0x1a04062808a8243 0x165403481210e0a))))))) (q (q (q (q (q (q (w 0xec43b880bb04b6 0x4d403c408b822e 0x84a08bc77f0e52 0xcec061812b023a) (w 0x36404580e500b6 0xec43c083b10dde 0xd3c00087708117 0x22e04581d50762)) (q (w 0x3c03a811901f5 0x268c18540758762 0x43c00740d980d2 0x30c04380d8821f) (w 0xec403a805b0676 0xec43b840758176 0x6a203ac07501b3 0xd9414041198762))) (q (q (w 0x48408c86448243 0x2ec03480750762 0x48432240e581ca 0x112c0b282448233) (w 0xcec08c834f0062 0x92c07285a1000a 0x1a404583b10c0a 0x1d606c80750176)) (q (w 0x11e02b804700e1 0x3fc1914057822a 0x1c40ea805680e3 0x11e0458075008e) (w 0x1561dc80550751 0x4fc3ef80130081 0xec4007804700aa 0x1561da855e8027)))) (q (q (q (w 0x1bb202bc2070361 0x1a4047804106d6 0xec43c080130176 0x195c0c2860a8027) (w 0xb9c0a9808d0212 0x92c2f7806902a6 0x1d608e81c480e3 0x1c403a82e70dfd)) (q (w 0x15ac2f780d10256 0x35405d822f0496 0x1c61a7804701ae 0x46a03ac0d1008d) (w 0x26b4074408b8176 0x30c043834306b6 0x7c17d837300b6 0x23e05d8069108e))) (q (q (w 0x10206cc0bb04b1 0x364038808b011e 0xec4131859700ea 0x84c0ef864480e3) (w 0x16c06186610e52 0x148c065818f003e 0x34400980d701b2 0x11c1d880710c0a)) (q (w 0xd3c009807d0176 0x75403780fa8027 0x4e23d800f0026 0x1cf437481d90e6d) (w 0x2c0a6401f8e6a 0x3c02085510362 0x1040dc8b2a808f 0x1c608882e480b7))))) (q (q (q (q (w 0x1d6141887302bd 0x382038c0710fad 0xb9203ec1f3023e 0x10b4077408b802e) (w 0x159a047c0a500e6 0x252052c12504ea 0x40428340958106 0x127204ac083012a)) (q (w 0xde43e040bb88ce 0x37a06cc4070812 0x4042bd40e58402 0x3a607082cb0456) (w 0x4fc07880f5013d 0x27e07e80130046 0x3be00682fd0e5d 0x5cc07ac01700e9))) (q (q (w 0x45601b868081f7 0x4a039c07307a5 0xec007411b83c6 0x4860028112823f) (w 0x1041b788770361 0x4c03480210cd6 0x28d2010c933066e 0x23c45580a50276)) (q (w 0x8403e80bd0eda 0x1241db40218236 0x23e06d8049819a 0x30c02180fb0cc9) (w 0x2c11c80411516 0x4840638013011e 0x2a2c061408f867a 0x14052c01300c2)))) (q (q (q (w 0x3ee089800b0082 0x19c026408f811e 0x2f4037804101b6 0x10c03a411b80fa) (w 0x19c09f80c300eb 0x152c0098041001e 0x4c499808f0236 0x4fc03a40218042)) (q (w 0x5cc03ac00f01ee 0x2960528040811f 0x78a07dc93301f5 0x532010c0130042) (w 0x10400781b1020a 0x860108780820b 0x89402581730471 0x1ca4025c0430156))) (q (q (w 0x10208dc22f109a 0x16dc40e412180ce 0x49e23c8020824b 0xb3a094c9330225) (w 0x152c0384085810a 0x1c63828085018e 0x3c40e813f0136 0x8bc2bc801301b6)) (q (w 0x4a409380210e7e 0x4bc09280da825f 0x1d2092c0210252 0x30c029812f8a96) (w 0x2c00980411516 0xf62029c1250042 0x18fc0e383650616 0x15ac13185970212)))))) (q (q (q (q (q (w 0x444374872f045e 0x4fc03887350dd2 0x4a41178579001e 0x2dcc03b809700d2) (w 0x4c0938053000a 0x48440e40538042 0x14c16c806f01b6 0x7fc39440218042)) (q (w 0x1c6009802100a7 0x2a1203dc00b00f5 0x80406d839d14d6 0x7e23c801e8213) (w 0x84009825b0b6a 0xcba090c73900e2 0x26c095847903f6 0x8e2092c81d010e))) (q (q (w 0x494047c0db011e 0x48403880210026 0x31445b807e824f 0x207402481cf0a96) (w 0x4c0908127011e 0x162a047c0710042 0x98c2cb872f0616 0x48408e81ec8243)) (q (w 0x25c034895f0256 0x23c5b98077010e 0x1c6010801300e2 0x1de33d88b703f5) (w 0x105439480e50285 0x20439880ef0e56 0x27a040c0710042 0x204117855b0162)))) (q (q (q (w 0x2c42cf408f80e2 0x23e038808f0472 0x1dfc3b7805f0ed9 0x174c06c8001082a) (w 0x4c08d87710496 0x23c04080710042 0x12e025884c80bf 0x262456684790001)) (q (w 0x37c40e80870132 0x98c11785970096 0x17c07280210026 0x3d2000c0710102) (w 0x30c026854b0086 0x1c40098001014e 0x44421882ba8003 0x1ba439a83a507da))) (q (q (w 0x62424d81bc8043 0xf04017404b80ca 0x12a017c473021e 0xe401780e30296) (w 0x30c1a5830d0136 0xec0df83ab0752 0x400780db007e 0x2bec1aa86448073)) (q (w 0x8bc2b586ef0097 0x9cc043809b0e52 0x17e000801308e6 0x5c430f40398072) (w 0x11cc3948017004a 0x4c01c80db0092 0x11cc03940178002 0x3cc00b40258146))))) (q (q (q (q (w 0x96c2ef84988073 0xe4239811d0093 0x5e0008017004a 0x90c53783411005) (w 0xe6117856b010e 0x11cc01c82510de9 0x26c117812b0ad6 0xea406183ad010e)) (q (w 0x36c01f803b037e 0x17c0008013001e 0x6a40574039802e 0x3c06d803b0186) (w 0x53400740398072 0x1a407981188077 0xe403d8001004a 0x634325405f8026))) (q (q (w 0x1a402f87b50dea 0x5c01c807b004a 0x4a00bc0010026 0x140018025820a) (w 0x36a00bc0170073 0x2bba02fc0f30162 0x30c07c80e30172 0xc053804d0ad2)) (q (w 0x3cc00b810f00be 0x2c4098405f8026 0x15a2032c0f30382 0x19607980650162) (w 0x5f2017c02f017d 0x8241018561094e 0xbc24f880f072e 0x2bbc05c80e3008a)))) (q (q (q (w 0x30c07c830d0036 0x13442385690082 0x17c0328003014e 0x5c000801301e6) (w 0xbe05582728037 0x1a7c3c683390f15 0x21c0858269027e 0x47c0614045821a)) (q (w 0xd6c0708045009b 0x11cc05e81a103e6 0x1140198770808b 0x4c03780db005e) (w 0xd1c024402f88e6 0x104061818f0056 0x1bc239802f014e 0x5e00080170036))) (q (q (w 0x8c40c783110385 0x15ac03a804102e2 0x1d40b88615045e 0x11e41008109020a) (w 0x24c39f401b8026 0x423a80168057 0x3402d81128003 0x11cc0008781002f)) (q (w 0x15c09f816e805f 0x340098041001e 0x182017c001005e 0x2c05180c301a6) (w 0xbe0008013005e 0x4019c0370c11 0x34012402f805e 0xbc00280030002)))))))) (q (q (q (q (q (q (w 0x5e23a8016800b 0x11c0b183450cc1 0x3dc03a801d0086 0x10409f80d3002e) (w 0x156c00280c9001e 0x40068013045e 0x1406484790d02 0x16cc40e40018002)) (q (w 0x47c0824005801a 0x7606a8000802f 0x302012c0610185 0x12c4223818b06be) (w 0x3ec0aa804f04ae 0x406a801306fe 0x1160c18728805f 0x1ca411d8311038d))) (q (q (w 0x1142a584730dde 0x4ac11785790ad6 0xfc0438aa5005e 0x5c00780c300d6) (w 0xadc00980db01aa 0x214394402f8002 0x4c11787050af2 0x840ee8092808b)) (q (w 0xbec0b585b5010e 0x97412d82ef06ae 0x11cc135817504f2 0x4c000837f008a) (w 0x1992010c02f003a 0x74010812b0126 0x4065802f0026 0xbe04285888043)))) (q (q (q (w 0x8405780170185 0x35401240178026 0x9600580a30043 0x5c005801d0149) (w 0x2ac08f88b0802f 0x8a00ec84d004a 0x9600b80fd01e2 0x4b401a80bb00b9)) (q (w 0x3840e888c10892 0x4c03e81f303c6 0xfdc24a84fa806b 0xee416483eb065a) (w 0x16a43234045917e 0x132023c7930c42 0x1140238051010e 0x165c04a86af0e52))) (q (q (w 0x4c05e803504c6 0x30a01ac00101aa 0xb94021813f01fe 0x774070810d02c2) (w 0x1cfc117807f0ab6 0x77401540438a96 0x4c021847301d2 0x1cfc08380928057)) (q (w 0x9406a80350056 0x4c0008017003a 0x2c0508020803b 0x40098017003a) (w 0x1b40c1801e8017 0x152c09f82e507a2 0x16d406a8475001e 0xbd200bc47904b6))))) (q (q (q (q (w 0xbc2c487350222 0x98423a822f0af2 0x11e4000837f06a2 0x7600580150026) (w 0x11d4092801f065d 0x32c00b801d0256 0x36c2da881d010e 0x4c23c801b04b6)) (q (w 0x5e000800b01aa 0x5c057881d01b5 0x11d409740178016 0x4005801301aa) (w 0x4fc1724017802e 0x3842a58023021a 0x20740f9847500ce 0x4c03780db017a))) (q (q (w 0x141a00dc00101aa 0x36c05e810108ea 0x6c000808300de 0x4108800b002e) (w 0x24a00bc0390017 0x774394801b81aa 0x2dcc01680e10106 0x7605380c30052)) (q (w 0x6a00fc0830075 0x7400f873f020e 0x4c0058003002e 0x34400040038002) (w 0x35c00040038006 0xe07380018006 0x2e32281df0ddd 0x4059800106c1)))) (q (q (q (w 0x760c78318802f 0x1e0200fc001078d 0xfc0074021802e 0x78a007c3e70246) (w 0x812010c0130042 0xdb449981eb0792 0x863c080210002 0x4ac39481fb0025)) (q (w 0x22010c0070042 0x70c04480eb07c6 0x77c3eb8111038e 0x8bc2b580010026) (w 0x2632c825b0b6a 0x401384730e0a 0x12c2b5822e8047 0x4c32286ef011a))) (q (q (w 0x11cc394802300d2 0x11cc01040238042 0x91c043834c804b 0x104233818f06e6) (w 0x421a850109fe 0xa9430280090053 0xc02004c001001e 0x18ec381870506ea)) (q (w 0x400782a50012 0x1bd401487b68013 0x181400782a50012 0x843948001004a) (w 0x18a004c0230256 0x91c0e182b900f2 0x8bc2b58041031e 0x963c0801308e6)))))) (q (q (q (q (q (w 0x1bd438180790f01 0x4ac0048069004a 0x2639480210046 0x15ca010c0010439) (w 0x1ca4010802f0496 0x8600480cb0026 0x24010801f0f01 0x8e02980128043)) (q (w 0x7ec00340258042 0x73c01e80c2800f 0x3041ca82550552 0x1540fc83b9154a) (w 0x4ac012801b0002 0x4c00487290042 0x4c00881e28043 0x4600487810002))) (q (q (w 0x7c06a800b0125 0x2439480130022 0x1e00380128017 0x1852008c00b0045) (w 0xa9406a80dd0052 0x4ac01080130e52 0x423986050016 0x265200fc0090022)) (q (w 0x63c12381c3011a 0x8bc2b580130082 0x7c03480cb0cc2 0x2400884730256) (w 0x4c394801b0016 0xc00580090256 0x1cf408881ae8007 0x18fc37487390e6a)))) (q (q (q (w 0x2e23c80028013 0x9bc04e801509c9 0x1cfc302800106da 0x36a008c0030016) (w 0x27400a881d16e6 0x4302836d04de 0x40c2a5808a802b 0x15cc23a8085018e)) (q (w 0xc00880150496 0x39c382800b0026 0xc00580150002 0x1ce40bc80688023) (w 0x39c374812b0012 0x1cd4008873d0002 0xc23a80130016 0x4409580068013))) (q (q (w 0x1e004800101ce 0xe00384750005 0x193c3ea82710f59 0x2606b8002800f) (w 0x4543048479002d 0x2aa2005c0030192 0x1a04246836d09d2 0xc064800b0c0a)) (q (w 0xdc3c040118002 0x2dca00ac0030022 0x3b40208103003a 0xdc0008013000a) (w 0x4412d8863002a 0x1dc2002c0030016 0xc06480d30152 0xa005c47308f2))))) (q (q (q (q (w 0x44418c4011953e 0x1c0c7837315a6 0x218c0208289086a 0x2c302801304b6) (w 0xc0088475000a 0x1600186090002 0x2400280330005 0xc00680c90cc2)) (q (w 0xc00083888007 0xe442238570800b 0xc000826f016a 0xe1c00c80b2800f) (w 0x139c13780590062 0x1dc2004c0030002 0x25c5b9400b822e 0xb0c05b8570801b))) (q (q (w 0x1454018848f0846 0xdb404e84790166 0x160008003000a 0x36100800d01d9) (w 0x1623c80050f01 0x14009847903fd 0x400640058122 0x11cc002400d8006)) (q (w 0x78c0068008800b 0x2600280130c0a 0xa006c0cd0005 0xb841784011818a) (w 0x1cd439e87390c32 0x3403b854b0e5e 0x1400980090022 0x364c280028013)))) (q (q (w 0x1c01840098012 0x9c1b6809d0002 0x14302800d0002 0xdcc1a640078012) (w 0xa94280804108ce 0x26c21a800f1552 0x1430280030002 0x1a2002c0110012)) (q (w 0x3400380050016 0xc068800908ea 0xa000c00101ce 0x1a54000c001019e) (w 0x63a880008007 0x80030159 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h39 h55 h59 h61 h62 h79 h80 h95 h111 h117 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1439,(R Z2537 u117 117),Z3882⟩,⟨(R Z509 u66 66),(R u34 Z1800 34),Z2859,(R (R Z3960 u14 14) u62 62)⟩,⟨(R u82 Z907 82),Z2070,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4047⟩,⟨Z1217,Z2256,Z3635,(R (R Z4113 u39 39) u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u63 Z1557 63),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R u79 Z550 79),Z1880,Z2922,Z3996⟩,⟨Z960,Z2115,Z3320,Z4063⟩,⟨Z1265,Z2307,Z3758,Z4129⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R u34 (R u1 Z1669 1) 34),Z2678,Z3926⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1943 98),Z2994,(R Z4015 u62 62)⟩,⟨Z1038,(R Z2191 u59 59),Z3491,(R Z4079 u39 39)⟩,⟨Z1341,Z2364,Z3801,Z4145⟩⟩,⟨⟨Z349,Z1746,Z2756,(R Z3944 u14 14)⟩,⟨(R u80 Z819 80),Z2031,(R Z3093 u59 59),Z4031⟩,⟨(R Z1154 u55 55),Z2228,Z3572,Z4097⟩,⟨Z1401,Z2446,Z3839,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1446,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z515,(R u34 Z1811 34),Z2878,Z3984⟩,⟨(R u82 Z914 82),Z2083,(R u63 Z3236 63),Z4051⟩,⟨Z1227,Z2261,Z3644,Z4117⟩⟩,⟨⟨(R u65 Z126 65),(R u63 Z1568 63),(R u119 Z2627 119),Z3912⟩,⟨(R u79 Z556 79),(R Z1901 u117 117),(R (R Z2938 u59 59) u61 61),Z4003⟩,⟨Z966,(R u34 Z2131 34),Z3327,(R Z4067 u39 39)⟩,⟨Z1274,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3763,Z4133⟩⟩,⟨⟨(R u79 Z328 79),(R u98 (R u65 Z1695 65) 98),Z2691,Z3930⟩,⟨(R u80 (R u79 Z806 79) 80),(R u119 Z1990 119),Z3003,Z4019⟩,⟨Z1063,(R Z2196 u59 59),Z3498,Z4083⟩,⟨(R Z1367 u59 59),Z2369,Z3808,Z4149⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R Z1769 u39 39),Z2794,(R Z3948 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2044,Z3112,Z4035⟩,⟨(R u119 Z1171 119),Z2233,Z3578,(R Z4101 u62 62)⟩,⟨Z1424,(R Z2459 u16 16),Z3848,(R Z4166 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u13 Z1464 13),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z532,(R u98 Z1836 98),(R Z2884 u55 55),Z3988⟩,⟨Z935,Z2094,(R u63 Z3270 63),Z4055⟩,⟨Z1247,Z2269,Z3706,Z4121⟩⟩,⟨⟨(R u65 Z130 65),(R u30 Z1617 30),Z2647,Z3916⟩,⟨Z565,(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),(R Z4007 u117 117)⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3337,Z4071⟩,⟨Z1285,Z2331,Z3784,Z4137⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1731 98),Z2699,(R Z3935 u117 117)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u119 Z2003 119),Z3016,Z4023⟩,⟨(R Z1075 u117 117),(R (R Z2217 u111 111) u123 123),Z3536,Z4089⟩,⟨Z1381,Z2375,Z3823,Z4154⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z1789,(R Z2804 u117 117),(R Z3952 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z1190,Z2240,Z3613,(R Z4105 u39 39)⟩,⟨Z1428,(R u80 Z2474 80),Z3860,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2610,Z3903⟩,⟨(R u79 Z544 79),Z1850,(R u119 Z2891 119),Z3992⟩,⟨(R Z941 u20 20),Z2106,(R u63 Z3274 63),Z4059⟩,⟨(R Z1256 u26 26),Z2276,Z3738,Z4125⟩⟩,⟨⟨(R Z191 u66 66),Z1659,Z2664,Z3922⟩,⟨(R u80 Z610 80),(R u98 Z1932 98),Z2968,Z4011⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3388,Z4075⟩,⟨(R u82 Z1323 82),Z2358,Z3792,Z4141⟩⟩,⟨⟨Z342,(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),(R Z3939 u62 62)⟩,⟨(R u80 Z815 80),Z2027,Z3086,Z4027⟩,⟨(R (R Z1126 u70 70) u94 94),(R (R Z2222 u111 111) u123 123),Z3542,(R Z4093 u117 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),Z3831,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z446 65),Z1795,(R u127 (R u119 Z2849 119) 127),(R (R Z3956 u14 14) u117 117)⟩,⟨(R u82 Z901 82),Z2063,Z3220,Z4043⟩,⟨Z1210,Z2252,Z3619,(R (R Z4109 u39 39) u117 117)⟩,⟨Z1433,Z2488,Z3868,Z1433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1440,(R Z2539 u117 117),Z3883⟩,⟨(R Z510 u66 66),(R u34 Z1801 34),Z2870,Z3981⟩,⟨(R u82 Z909 82),Z2076,(R (R Z3228 u94 94) u125 125),Z4048⟩,⟨Z1223,Z2257,Z3639,Z4114⟩⟩,⟨⟨(R u65 Z115 65),(R u63 Z1560 63),(R u119 Z2621 119),Z3908⟩,⟨(R u79 Z551 79),Z1882,(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨Z961,Z2116,Z3322,(R Z4064 u62 62)⟩,⟨Z1267,(R (R Z2323 u111 111) u125 125),Z3760,Z4130⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1689 65) 98),Z2681,Z3927⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z1948 98),Z2995,(R Z4016 u62 62)⟩,⟨(R (R Z1048 u5 5) u22 22),(R Z2193 u59 59),Z3493,(R Z4080 u39 39)⟩,⟨(R Z1363 u59 59),Z2365,Z3803,Z4146⟩⟩,⟨⟨(R Z378 u16 16),Z1754,(R (R Z2778 u22 22) u62 62),(R Z3945 u14 14)⟩,⟨(R u80 Z829 80),Z2039,(R Z3094 u59 59),Z4032⟩,⟨(R Z1155 u55 55),Z2229,Z3574,Z4098⟩,⟨Z1404,Z2456,Z3840,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z520,(R u98 Z1826 98),(R Z2880 u55 55),Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),Z2086,(R u63 Z3246 63),Z4052⟩,⟨Z1229,Z2265,Z3651,Z4118⟩⟩,⟨⟨(R u65 Z127 65),(R u63 Z1571 63),(R u119 Z2633 119),(R Z3913 u117 117)⟩,⟨(R u79 Z557 79),(R Z1903 u117 117),Z2947,Z4004⟩,⟨Z969,(R u34 Z2134 34),Z3328,Z4068⟩,⟨Z1277,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3764,Z4134⟩⟩,⟨⟨Z330,(R u34 Z1714 34),Z2693,Z3931⟩,⟨(R u80 (R u79 Z807 79) 80),(R u119 Z1996 119),Z3004,Z4020⟩,⟨(R Z1071 u117 117),Z2200,Z3500,Z4084⟩,⟨Z1369,Z2370,Z3809,Z4150⟩⟩,⟨⟨(R u1 Z420 1),Z1777,Z2799,(R (R Z3949 u14 14) u39 39)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2045,Z3113,Z4036⟩,⟨(R u119 Z1174 119),Z2235,Z3579,(R Z4102 u62 62)⟩,⟨Z1425,(R Z2460 u16 16),Z3849,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1494 u77 77) u94 94) u95 95),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u79 Z539 79),(R u98 Z1837 98),(R u119 Z2886 119),Z3989⟩,⟨Z936,Z2096,(R u63 Z3271 63),Z4056⟩,⟨Z1248,Z2271,Z3716,Z4122⟩⟩,⟨⟨Z141,(R Z1631 u16 16),Z2652,(R Z3917 u62 62)⟩,⟨Z575,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),(R Z4008 u117 117)⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3339,Z4072⟩,⟨Z1286,(R (R Z2354 u14 14) u62 62),Z3786,Z4138⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1732 98),Z2706,Z3936⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z2006 u111 111),Z3017,Z4024⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3538,Z4090⟩,⟨(R Z1388 u95 95),Z2377,Z3826,Z4155⟩⟩,⟨⟨(R u1 Z426 1),Z1790,(R u127 (R u119 Z2837 119) 127),(R Z3953 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,(R (R Z3120 u123 123) u128 128),Z4040⟩,⟨Z1191,Z2241,Z3614,(R Z4106 u39 39)⟩,⟨Z1429,(R u80 Z2476 80),Z3861,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨(R u79 Z545 79),Z1852,(R u119 Z2892 119),(R Z3993 u39 39)⟩,⟨Z948,Z2109,Z3317,(R Z4060 u117 117)⟩,⟨(R Z1260 u26 26),(R u13 Z2283 13),Z3739,Z4126⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1663 1) 34),(R Z2670 u20 20),Z3923⟩,⟨Z615,(R u98 Z1936 98),(R (R Z2990 u26 26) u62 62),Z4012⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3397,Z4076⟩,⟨(R u82 Z1328 82),Z2361,Z3794,Z4142⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R Z3941 u14 14)⟩,⟨(R u80 Z816 80),Z2028,Z3087,Z4028⟩,⟨Z1129,Z2223,Z3543,(R Z4094 u117 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2388 63),Z3833,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z1796,(R u127 (R u119 Z2850 119) 127),(R Z3957 u14 14)⟩,⟨(R u82 Z902 82),Z2064,(R (R Z3224 u125 125) u128 128),Z4044⟩,⟨Z1212,Z2253,Z3620,(R Z4110 u39 39)⟩,⟨Z1436,Z2499,Z3875,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1441,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R Z511 u66 66),(R u34 Z1802 34),Z2871,Z3982⟩,⟨(R u82 Z910 82),Z2077,(R (R Z3229 u94 94) u128 128),(R Z4049 u62 62)⟩,⟨Z1224,Z2258,Z3641,Z4115⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z1562 63),Z2623,Z3909⟩,⟨Z554,Z1887,(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨Z963,(R u34 Z2125 34),Z3324,Z4065⟩,⟨Z1268,(R (R Z2324 u77 77) u111 111),Z3761,Z4131⟩⟩,⟨⟨Z306,(R u98 (R u65 Z1692 65) 98),Z2682,(R Z3928 u39 39)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u119 Z1987 119),Z2997,Z4017⟩,⟨Z1051,(R Z2194 u59 59),Z3495,Z4081⟩,⟨(R Z1364 u59 59),Z2367,Z3805,Z4147⟩⟩,⟨⟨(R Z402 u70 70),Z1766,(R (R Z2779 u22 22) u62 62),(R Z3946 u14 14)⟩,⟨Z830,Z2041,(R Z3096 u59 59),(R Z4033 u62 62)⟩,⟨(R u119 Z1162 119),Z2230,Z3575,Z4099⟩,⟨Z1413,(R Z2457 u16 16),Z3841,(R Z4164 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u30 Z1452 30),(R u98 (R u82 Z2577 82) 98),(R Z3896 u14 14)⟩,⟨Z522,(R u98 Z1827 98),(R Z2881 u55 55),Z3986⟩,⟨Z917,Z2091,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4053 u39 39)⟩,⟨Z1231,Z2266,Z3661,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1574 u15 15),(R u119 Z2639 119),Z3914⟩,⟨Z558,Z1905,Z2948,Z4005⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3333,Z4069⟩,⟨Z1280,Z2329,Z3765,Z4135⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R Z1729 u2 2) 34),Z2696,Z3933⟩,⟨(R u80 (R u79 Z808 79) 80),Z1997,Z3013,Z4021⟩,⟨(R Z1072 u117 117),Z2205,Z3517,Z4085⟩,⟨Z1370,Z2371,Z3813,(R Z4152 u62 62)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,(R Z2800 u117 117),(R Z3950 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2046,Z3117,Z4037⟩,⟨(R Z1176 u95 95),Z2236,Z3601,(R Z4103 u39 39)⟩,⟨Z1426,(R Z2461 u16 16),Z3854,Z1426⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2594,Z3901⟩,⟨Z541,(R u98 Z1839 98),(R u119 Z2888 119),Z3990⟩,⟨Z937,Z2102,(R u63 Z3272 63),Z4057⟩,⟨Z1251,Z2273,Z3719,(R Z4123 u62 62)⟩⟩,⟨⟨Z146,(R u80 Z1649 80),Z2653,(R Z3918 u14 14)⟩,⟨(R u80 Z597 80),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3341,Z4073⟩,⟨(R u82 Z1316 82),Z2356,Z3787,Z4139⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1735 98),Z2707,Z3937⟩,⟨(R u80 (R u79 Z812 79) 80),Z2011,Z3071,Z4025⟩,⟨(R u82 Z1109 82),(R Z2220 u123 123),Z3539,Z4091⟩,⟨(R (R Z1389 u95 95) u123 123),Z2380,Z3829,Z4156⟩⟩,⟨⟨(R u65 Z440 65),Z1792,(R u127 (R u119 Z2840 119) 127),(R Z3954 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R Z3121 u123 123),Z4041⟩,⟨Z1192,Z2242,Z3616,(R Z4107 u39 39)⟩,⟨Z1430,(R u80 Z2479 80),Z3863,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3905⟩,⟨Z546,Z1860,(R Z2911 u128 128),(R Z3994 u39 39)⟩,⟨Z951,Z2112,Z3318,Z4061⟩,⟨Z1262,(R u13 Z2285 13),Z3745,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1666 1) 34),(R Z2671 u20 20),Z3924⟩,⟨(R u13 Z637 13),(R u98 Z1937 98),(R (R Z2991 u26 26) u62 62),Z4013⟩,⟨(R u82 Z1012 82),Z2170,Z3488,Z4077⟩,⟨(R u82 Z1329 82),Z2362,Z3799,(R Z4143 u117 117)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),(R Z3942 u14 14)⟩,⟨(R u80 Z817 80),Z2029,Z3091,(R Z4029 u117 117)⟩,⟨(R Z1151 u55 55),Z2224,Z3553,Z4095⟩,⟨Z1394,(R u63 Z2394 63),Z3835,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z452 65),Z1798,(R u127 (R u119 Z2852 119) 127),(R Z3958 u14 14)⟩,⟨(R u82 Z903 82),Z2065,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4045 u117 117)⟩,⟨Z1213,Z2254,Z3632,(R Z4111 u39 39)⟩,⟨Z1437,Z2511,Z3880,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1444,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z512,(R u34 Z1810 34),Z2872,Z3983⟩,⟨(R u82 Z912 82),Z2080,(R u63 Z3235 63),Z4050⟩,⟨Z1226,Z2259,Z3642,Z4116⟩⟩,⟨⟨(R u65 Z125 65),(R u63 Z1566 63),(R u119 Z2626 119),Z3910⟩,⟨(R u79 Z555 79),Z1893,(R (R Z2935 u59 59) u61 61),Z4000⟩,⟨Z964,(R u34 Z2128 34),Z3325,Z4066⟩,⟨Z1273,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3762,(R Z4132 u62 62)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u15 15) u39 39),(R u98 (R u65 Z1694 65) 98),Z2690,Z3929⟩,⟨(R u80 (R u79 Z805 79) 80),Z1988,Z2998,Z4018⟩,⟨Z1057,(R Z2195 u59 59),Z3496,Z4082⟩,⟨(R Z1366 u59 59),Z2368,Z3806,Z4148⟩⟩,⟨⟨Z406,(R Z1768 u39 39),Z2793,(R Z3947 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,Z3111,Z4034⟩,⟨Z1167,Z2232,Z3577,Z4100⟩,⟨Z1421,(R Z2458 u16 16),Z3847,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u30 (R u13 Z1455 13) 30),(R u98 (R u82 Z2583 82) 98),Z3898⟩,⟨Z528,(R u98 Z1828 98),(R Z2883 u55 55),Z3987⟩,⟨Z934,Z2093,(R u63 Z3269 63),Z4054⟩,⟨Z1235,Z2268,Z3665,Z4120⟩⟩,⟨⟨(R u65 Z129 65),Z1606,(R Z2644 u123 123),Z3915⟩,⟨Z562,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3335,Z4070⟩,⟨Z1282,Z2330,Z3774,(R Z4136 u117 117)⟩⟩,⟨⟨Z333,(R u98 Z1730 98),Z2697,Z3934⟩,⟨(R u80 (R u79 Z809 79) 80),(R u119 Z2000 119),Z3015,(R Z4022 u39 39)⟩,⟨(R Z1074 u117 117),Z2211,Z3524,Z4086⟩,⟨Z1375,Z2374,Z3817,(R Z4153 u117 117)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z1781,(R Z2802 u117 117),(R Z3951 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,(R (R Z3118 u123 123) u128 128),(R Z4038 u39 39)⟩,⟨Z1182,Z2239,Z3606,(R Z4104 u39 39)⟩,⟨Z1427,Z2472,Z3858,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2598,Z3902⟩,⟨(R u79 Z543 79),(R u98 Z1841 98),(R u119 Z2889 119),Z3991⟩,⟨(R Z940 u20 20),Z2103,(R u63 Z3273 63),Z4058⟩,⟨Z1254,Z2275,Z3722,Z4124⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2655,Z3921⟩,⟨(R u80 Z598 80),(R u34 Z1922 34),Z2965,Z4010⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3384,(R Z4074 u117 117)⟩,⟨(R u82 Z1322 82),Z2357,Z3789,(R Z4140 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3938⟩,⟨(R u80 (R u79 Z813 79) 80),Z2025,Z3085,Z4026⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3540,Z4092⟩,⟨(R (R Z1390 u95 95) u123 123),Z2381,Z3830,(R Z4157 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z1794,(R u127 (R u119 Z2841 119) 127),(R Z3955 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2060,(R (R Z3122 u123 123) u128 128),Z4042⟩,⟨Z1202,Z2250,Z3617,(R Z4108 u39 39)⟩,⟨Z1432,(R (R Z2482 u111 111) u128 128),Z3866,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2619 u55 55) u59 59),(R Z3906 u39 39)⟩,⟨Z548,(R (R Z1874 u5 5) u39 39),Z2912,Z3995⟩,⟨Z952,Z2114,Z3319,Z4062⟩,⟨Z1264,(R Z2297 u61 61),Z3756,(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),Z3925⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1942 98),Z2992,Z4014⟩,⟨Z1023,Z2185,Z3489,(R Z4078 u62 62)⟩,⟨(R u82 Z1334 82),Z2363,Z3800,(R Z4144 u117 117)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R Z1745 u66 66) 98),Z2753,(R Z3943 u14 14)⟩,⟨(R u80 Z818 80),Z2030,(R Z3092 u59 59),Z4030⟩,⟨(R Z1153 u55 55),Z2227,Z3559,Z4096⟩,⟨Z1400,Z2435,Z3837,(R (R Z4161 u62 62) u117 117)⟩⟩,⟨⟨(R Z455 u77 77),Z1799,(R u119 (R Z2855 u117 117) 119),(R Z3959 u14 14)⟩,⟨(R u82 Z906 82),Z2067,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4046⟩,⟨Z1216,Z2255,Z3633,(R Z4112 u39 39)⟩,⟨Z1438,Z2512,Z3881,Z1438⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
