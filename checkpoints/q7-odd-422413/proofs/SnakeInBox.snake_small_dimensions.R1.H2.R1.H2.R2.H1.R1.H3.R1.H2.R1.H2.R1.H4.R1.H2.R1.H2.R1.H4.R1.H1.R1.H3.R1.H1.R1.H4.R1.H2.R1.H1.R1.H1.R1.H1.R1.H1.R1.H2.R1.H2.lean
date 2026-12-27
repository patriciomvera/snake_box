import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 548894) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 16443449557) (lf 68727329366109)) (node (node (lf 96216999387271) (lf 12885540928) (lf 96216999387271) (lf 96216999387271)) (lf 101167352135830) (lf 68725718491165) (lf 3309861)) (node (lf 119307280490633) (lf 4362575921) (lf 66527500754985) (lf 3342673)) (node (lf 1315106070263562274) (lf 5436448843) (lf 132507192107241) (lf 3408255))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 12953460911) (lf 122610110881943) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 106115288719513) (lf 6376054815) (lf 3522863)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 58830516477995) (lf 3490145)) (node (lf 100067236438150) (lf 43435743043599) (lf 1666395641519816754) (lf 9664462864))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 63225610002451) (lf 66526426865689) (lf 3195139)) (node (node (lf 116558702747794) (lf 133055269191766) (lf 116558702747794) (lf 116558702747794)) (lf 103916399648939) (lf 15705358563) (lf 3359035)) (node (lf 990895282651873420) (lf 118210990497927) (lf 1941613) (lf 3457387)) (node (lf 58827831861259) (lf 101553901350691461164236816) (lf 68727329415221) (lf 10201186328))) (node (node (node (lf 13758505101) (lf 133053121708086) (lf 13758505101) (lf 13758505101)) (lf 7852204085) (lf 14832787659) (lf 3277079)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (lf 68723570810909) (lf 131407277777123) (lf 3293509)) (node (lf 6509813777) (lf 14564335817) (lf 16980484301) (lf 3539315)) (node (lf 1548465) (lf 14430134419) (lf 66528305946681) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 827422) (lf 1204363) (lf 1204363)) (lf 1071952929991475342) (lf 16443416725) (lf 14020102025498824900700)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 14832803997) (lf 3260711)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 108807751456828358694338600) (lf 3342675)) (node (lf 56628540153895) (lf 7315529805) (lf 1085498367919587536) (lf 3539327))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 132504104607919) (lf 972895731106496662) (lf 8658067577)) (node (node (lf 10403094675) (lf 827470) (lf 10403094675) (lf 10403094675)) (lf 105565532897432) (lf 6510321753) (lf 3162419)) (node (lf 12550627475) (lf 14228750536) (lf 1630361895557480490) (lf 3342691)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 134706483585203) (lf 131951059927056))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 102816619585683) (lf 136903762043093) (lf 3293443)) (node (node (lf 30238650343447) (lf 15435874400) (lf 30238650343447) (lf 30238650343447)) (lf 103366643826842) (lf 860261) (lf 3178813)) (node (lf 2080595983) (lf 126457260597382) (lf 13429734148749317144652) (lf 3309933)) (node (lf 11745452171) (lf 114912656949392) (lf 112434676543674628493180980) (lf 126454038577176))) (node (node (node (lf 25840603766799) (lf 12482797626) (lf 25840603766799) (lf 25840603766799)) (lf 31339772796951) (lf 14966939803) (lf 3277083)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 106115557187741) (lf 131407143526567) (lf 3424585)) (node (lf 4362313745) (lf 15638012041) (lf 16040943847) (lf 3252619)) (node (lf 1941693) (lf 1744981) (lf 13872528070710125068344) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 16241279006) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 48934106488855) (lf 139104664527069)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023607) (lf 139103053717661) (lf 3244331)) (node (lf 32437673631771) (lf 12953518256) (lf 136904835915977) (lf 3490135)) (node (lf 56628540137479) (lf 15906480331) (lf 1085498367650955440) (lf 9663963152))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 16174686353) (lf 53332287348821) (lf 8658034801)) (node (node (lf 14161207443) (lf 16241279054) (lf 14161207443) (lf 14161207443)) (lf 33539064487979) (lf 8657838161) (lf 3408183)) (node (lf 4093878299) (lf 56630687899719) (lf 130307900334283) (lf 3506535)) (node (lf 3825606697) (lf 53331750412361) (lf 134156727763122) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 102266796662930) (lf 136903762043033) (lf 3482023)) (node (node (lf 47830836371475) (lf 16643981408) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 57731273482311) (lf 3350935)) (node (lf 2080612377) (lf 5973352521) (lf 132507057873101) (lf 3408241)) (node (lf 15771984011) (lf 63227757748243) (lf 139104664576213) (lf 136349643374616))) (node (node (node (lf 43432789794827) (lf 12483076154) (lf 43432789794827) (lf 43432789794827)) (lf 1396146674501828630) (lf 122060556288154) (lf 3490079)) (node (node (lf 963853893275631750) (lf 133057014022256) (lf 963853893275631750) (lf 963853893275631750)) (lf 139100906021021) (lf 1044962122311188646) (lf 3342667)) (node (lf 6510092313) (lf 58829174300683) (lf 1974385) (lf 3506553)) (node (lf 26941189349415) (lf 6241853525) (lf 136905641107641) (lf 133051376877596)))) (node (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 12617996333166656798742) (lf 139104597409980)) (node (node (lf 1204243) (lf 786499) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 6510338135) (lf 3408175)) (node (lf 32437673615371) (lf 680003) (lf 136355549880520) (lf 3318163)) (node (lf 100617059360903) (lf 14027432077) (lf 64329148555315) (lf 105562780467216))) (node (node (node (lf 109961364447366) (lf 11677581358) (lf 109961364447366) (lf 109961364447366)) (lf 63225610018867) (lf 53332287348761) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 14362124374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 121508719730837) (lf 56630687883271) (lf 1071986469458690218) (lf 3309929)) (node (lf 1400875) (lf 62127843434513) (lf 68727597867123) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 1117012018828214424) (lf 3211529)) (node (node (lf 47832447049751) (lf 16107044965) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 1612345848116297798) (lf 3178821)) (node (lf 2080579601) (lf 14027399367) (lf 15906726093) (lf 3506545)) (node (lf 1450155) (lf 133605092925651) (lf 138554908754132) (lf 95667980976156))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 101717107957911) (lf 68725987057749) (lf 3178789)) (node (node (lf 3825410071) (lf 138554706460786) (lf 3825410071) (lf 3825410071)) (lf 16980091037) (lf 66528037642343) (lf 3490127)) (node (lf 352291) (lf 13758980235) (lf 13577380161132188991568) (lf 3391869)) (node (lf 1360113478899384334) (lf 14832804051) (lf 136905573990584) (lf 11677319198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 639006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1071953480082866342) (lf 14564368533) (lf 68727329366077)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 828762948696850582) (lf 12839366271999003951132) (lf 3326245)) (node (lf 119309428007061) (lf 4362543153) (lf 66528037642313) (lf 3162451)) (node (lf 1368103) (lf 6241755211) (lf 132507192074417) (lf 3441023))) (node (node (node (lf 11208351879) (lf 786467) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 999917878962176198) (lf 25636634718)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 136902151184567) (lf 6375989279) (lf 3178801)) (node (lf 102814874558603) (lf 1679561) (lf 1630362445917470794) (lf 3514795)) (node (lf 126456052433063) (lf 12322848423588720623686) (lf 1666395641519685682) (lf 9664503824))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 63225878437907) (lf 66526963769417) (lf 3227907)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 16242229475) (lf 3391803)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 68727060930667) (lf 3506539)) (node (lf 10994520702000933650442) (lf 132505178579089) (lf 68727597867093) (lf 117657945423896))) (node (node (node (lf 13758603405) (lf 136351656640566) (lf 13758603405) (lf 13758603405)) (lf 7852236853) (lf 14832787611) (lf 3293463)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 11658630518499585720348) (lf 128108608643271) (lf 3342661)) (node (lf 6510092319) (lf 15638077641) (lf 16175194347) (lf 3178869)) (node (lf 1450125) (lf 133605092909203) (lf 66527500640313) (lf 10469621788)))) (node (node (node (node (lf 9799024774) (lf 15435874334) (lf 9799024774) (lf 9799024774)) (lf 1450033) (lf 1761367) (lf 14020102025498824900668)) (node (node (lf 5435957263) (lf 128655746220096) (lf 5435957263) (lf 5435957263)) (lf 35737953558581) (lf 16980353229) (lf 3309863)) (node (lf 972878684850667656) (lf 106115490054320) (lf 108807751488355205353373736) (lf 3359063)) (node (lf 30239724199943) (lf 7315628109) (lf 1085498367919587504) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 16241279011) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 999917878962077846) (lf 8658067569)) (node (node (lf 12013707411) (lf 15435874382) (lf 12013707411) (lf 12013707411)) (lf 136351858475160) (lf 6510321745) (lf 3277107)) (node (lf 12550627467) (lf 1630279) (lf 131407546245347) (lf 3359079)) (node (lf 3825541159) (lf 1712209) (lf 133605898215603) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 119311441764505) (lf 3326211)) (node (node (lf 47830836387863) (lf 15704342624) (lf 47830836387863) (lf 47830836387863)) (lf 103366643761306) (lf 893029) (lf 3244349)) (node (lf 2080563215) (lf 1646665) (lf 13429788191944845590604) (lf 3342701)) (node (lf 15772016811) (lf 1728595) (lf 112434676557187076642734132) (lf 128653061865496))) (node (node (node (lf 43432789811215) (lf 12482887738) (lf 43432789811215) (lf 43432789811215)) (lf 31339772698647) (lf 14161633435) (lf 3293467)) (node (node (lf 118209782145171) (lf 133056611369066) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472891) (lf 127008828350631) (lf 3162443)) (node (lf 6509797393) (lf 8560262142083443769480) (lf 16040943791) (lf 3375481)) (node (lf 1941645) (lf 5973385299) (lf 13872528070709319761976) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 16643981342) (lf 2617368583) (lf 2617368583)) (lf 62126769446959) (lf 47834326425623) (lf 139104664395965)) (node (node (lf 936845489248256140) (lf 138551351017536) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279136297) (lf 139103053652125) (lf 3309867)) (node (lf 32437539397651) (lf 106115490054320) (lf 136905372803273) (lf 3539287)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 1085497268139327664) (lf 95667175669776))) (node (node (node (lf 110511187370119) (lf 102266258800686) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607889) (lf 66526426882133) (lf 8658034785)) (node (node (lf 12013756563) (lf 16643981390) (lf 12013756563) (lf 12013756563)) (lf 33539064487963) (lf 106390194929471084095537232) (lf 3424567)) (node (lf 6241361947) (lf 56630687948871) (lf 130307900334251) (lf 3539303)) (node (lf 7046832169) (lf 62127843434569) (lf 1099011914909499570) (lf 10200793112))) (node (node (node (lf 13624369291) (lf 12214452278) (lf 13624369291) (lf 13624369291)) (lf 133053390700723) (lf 136903762026649) (lf 3514795)) (node (node (lf 47832446984211) (lf 16912449632) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026805) (lf 57731273482279) (lf 3375425)) (node (lf 2080612369) (lf 7047094345) (lf 16175177963) (lf 3441009)) (node (lf 102816082649227) (lf 12470386349580669698066) (lf 139104933028053) (lf 138548666662936))) (node (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 1396146674501730326) (lf 120960373571738) (lf 3522847)) (node (node (lf 963870386017198226) (lf 136355548954736) (lf 963870386017198226) (lf 963870386017198226)) (lf 12953559197) (lf 1071984270166769830) (lf 3359055)) (node (lf 6510092305) (lf 12175202411205714526218) (lf 70926084186217) (lf 3187075)) (node (lf 25841409253391) (lf 7852466261) (lf 136904835801273) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 11215908654132681310224) (lf 12617996332616565440534) (lf 139104597278908)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 6510338127) (lf 3440943)) (node (lf 10404098780955983101962) (lf 811075) (lf 1925227) (lf 3375457)) (node (lf 127005875364007) (lf 15906611405) (lf 64329148424243) (lf 9664225296))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 66526426882121) (lf 8657838145)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3211577)) (node (lf 846763051944411276) (lf 98530627489893313900199942) (lf 1071986469458493610) (lf 3342697)) (node (lf 32438747488267) (lf 62128917192781) (lf 66528306159701) (lf 102264782405656))) (node (node (node (lf 10537246859) (lf 126456051843126) (lf 10537246859) (lf 10537246859)) (lf 4094074931) (lf 14967087315) (lf 3211535)) (node (node (lf 47832446984199) (lf 16643981413) (lf 47832446984199) (lf 47832446984199)) (lf 68723570860061) (lf 1612345848116297766) (lf 3195205)) (node (lf 4362330137) (lf 14564270279) (lf 139104396091597) (lf 3539313)) (node (lf 1548459) (lf 118211795902611) (lf 138555110105300) (lf 100066027552796))) (node (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 101717107859607) (lf 53332555767837) (lf 3195173)) (node (node (lf 101715094462613) (lf 138555109113976) (lf 101715094462613) (lf 101715094462613)) (lf 1135012671898730652) (lf 62129454243913) (lf 3539279)) (node (lf 417827) (lf 15772246155) (lf 13577380161132188991536) (lf 3416479)) (node (lf 1360112928808026126) (lf 16443416787) (lf 1121530463204868280) (lf 12214255646))))) (node (node (node (node (node (lf 1138823) (lf 14362001438) (lf 1138823) (lf 1138823)) (lf 1071953480082866318) (lf 16443482325) (lf 68727329235005)) (node (node (lf 79174434898054) (lf 12885688384) (lf 79174434898054) (lf 79174434898054)) (lf 101167352037526) (lf 12839492372788570325020) (lf 3162407)) (node (lf 972861642219094152) (lf 11806492703664571351088) (lf 66528037642281) (lf 3277139)) (node (lf 30239724216359) (lf 7315497035) (lf 132507057856721) (lf 3473791))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 16174686383) (lf 8191327264458147414166) (lf 1958111)) (node (node (lf 5570453523) (lf 14362001486) (lf 5570453523) (lf 5570453523)) (lf 136901614297241) (lf 1827031) (lf 3211569)) (node (lf 10537361547) (lf 1745097) (lf 1630362445917470762) (lf 3162467)) (node (lf 126455515504774) (lf 12322848423588720623630) (lf 1666395090623021106) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3260675)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 846779546229620890) (lf 16242262243) (lf 3473723)) (node (lf 990895282651824268) (lf 127008023044231) (lf 68726792478797) (lf 3178861)) (node (lf 10994736881380117200906) (lf 132505178546321) (lf 68727597867061) (lf 10201333784))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 14967005387) (lf 3162395)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 11658900736126696718364) (lf 128108608643239) (lf 3162439)) (node (lf 4362313753) (lf 15638143177) (lf 16175194343) (lf 3309941)) (node (lf 1941681) (lf 16309182611) (lf 13872528070710125199448) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 15704342558) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 48934106587207) (lf 14020102025498824769596)) (node (node (lf 792713258540826760) (lf 131954281152576) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136309) (lf 14832738461) (lf 3424553)) (node (lf 972878684850651272) (lf 12953551032) (lf 136905372803303) (lf 3424599)) (node (lf 56628540203047) (lf 14027432139) (lf 8892402629997261095088) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460881) (lf 999917328870719638) (lf 8658067553)) (node (node (lf 10403111059) (lf 15704342606) (lf 10403111059) (lf 10403111059)) (lf 136352328261784) (lf 6510288977) (lf 3309875)) (node (lf 837755303000948874) (lf 47834058006599) (lf 131407546245323) (lf 3424615)) (node (lf 2751782921) (lf 53331750412365) (lf 134156727894226) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 136903762043081) (lf 3350935)) (node (node (lf 47832447000599) (lf 16107044960) (lf 47832447000599) (lf 47832447000599)) (lf 846779546229620890) (lf 958565) (lf 3277117)) (node (lf 17044242358287) (lf 5436416071) (lf 13429788193594314358860) (lf 3285391)) (node (lf 12550758539) (lf 63227757764691) (lf 139104933028083) (lf 131951596797976))) (node (node (node (lf 43433863553039) (lf 117660227125306) (lf 43433863553039) (lf 43433863553039)) (lf 30239992635415) (lf 122060556353738) (lf 3408159)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 12685107357) (lf 1071984270166999238) (lf 3244363)) (node (lf 6510092317) (lf 1663051) (lf 16040911023) (lf 3424633)) (node (lf 1062952877965000844) (lf 6241820755) (lf 136905641238745) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 16912449566) (lf 4764852231) (lf 4764852231)) (lf 62125695688721) (lf 12617996333166656897094) (lf 139104127525053)) (node (node (lf 936845489248256136) (lf 639043) (lf 936845489248256136) (lf 936845489248256136)) (lf 66524279136281) (lf 1135028616360984732) (lf 3326251)) (node (lf 32437539397643) (lf 581699) (lf 131957033582792) (lf 3244381)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 1990771) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 105564793733166) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 53332287348809) (lf 8658034753)) (node (node (lf 14161240211) (lf 16912449614) (lf 14161240211) (lf 14161240211)) (lf 33539064422427) (lf 1859683) (lf 3473719)) (node (lf 6241624093) (lf 47834057990151) (lf 131407411962059) (lf 3178857)) (node (lf 7046897705) (lf 62128917192783) (lf 133605831098546) (lf 10200834072))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 133053122240658) (lf 136903761928345) (lf 3547567)) (node (node (lf 30238650327047) (lf 15435874405) (lf 30238650327047) (lf 30238650327047)) (lf 35738222026781) (lf 57731273252903) (lf 3522881)) (node (lf 4362330141) (lf 7047159881) (lf 139104127639757) (lf 3457393)) (node (lf 129205167055019) (lf 12470512450370236071954) (lf 138555110105330) (lf 10469228572))) (node (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 1396146124410372118) (lf 122059885199514) (lf 3244321)) (node (node (lf 963870385950048390) (lf 138554572243056) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980123837) (lf 1071983720075411622) (lf 3440975)) (node (lf 10625612833327407104016) (lf 12175328511995280900106) (lf 62129722695761) (lf 3219847)) (node (lf 1360113478899417126) (lf 7852499029) (lf 136905574121688) (lf 138548935098396)))) (node (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 11216124826914795094032) (lf 119311441748167) (lf 139104060407996)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 94298575369917379513745432) (lf 6510338079) (lf 3457327)) (node (lf 10404224881745549475850) (lf 630857) (lf 59930565173323) (lf 3408225)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 63228563054643) (lf 9664315408))) (node (node (node (lf 1812062219) (lf 11677728814) (lf 1812062219) (lf 1812062219)) (lf 32439284424723) (lf 66526426882073) (lf 3162371)) (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3277113)) (node (lf 990878240020267148) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 3359083)) (node (lf 58827831894059) (lf 62128917192777) (lf 66528306159669) (lf 105563317338136))) (node (node (node (lf 10537279629) (lf 128655075131446) (lf 10537279629) (lf 10537279629)) (lf 7852171315) (lf 14967087307) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 16912449637) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311925) (lf 1612345848116068390) (lf 3227973)) (node (lf 6509813785) (lf 15638012103) (lf 16980517101) (lf 3391859)) (node (lf 1400973) (lf 16309199059) (lf 2039929) (lf 102265050841116))) (node (node (node (lf 81605370651179753903570950) (lf 138550948364346) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 100617327796375) (lf 68725987057741) (lf 3227941)) (node (lf 101715094462601) (lf 1581121) (lf 62129454243881) (lf 3211601)) (node (lf 811043) (lf 128656552321162) (lf 13577380161132188794928) (lf 3359103)) (node (lf 97318524510351) (lf 14295916693) (lf 136904768684216) (lf 12482723870))))) (node (node (node (node (node (lf 1204359) (lf 786462) (lf 1204359) (lf 1204359)) (lf 1071953480082833550) (lf 14832803989) (lf 68726792364093)) (node (node (lf 95667109314694) (lf 12885729344) (lf 95667109314694) (lf 95667109314694)) (lf 100617260679318) (lf 16980353237) (lf 3211559)) (node (lf 972878684850667668) (lf 106115557171377) (lf 108807456308923179341512744) (lf 3293523)) (node (lf 56628003282983) (lf 6241787981) (lf 132506789224625) (lf 3506559))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 999917878962176150) (lf 1949918)) (node (node (lf 10134659219) (lf 786510) (lf 10134659219) (lf 10134659219)) (lf 136902151184537) (lf 53332555800657) (lf 3244337)) (node (lf 12550643867) (lf 1745101) (lf 1630362445917274154) (lf 3309923)) (node (lf 126456052375686) (lf 12322848423588720590862) (lf 134706483716275) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3285391)) (node (node (lf 47830433718291) (lf 827488) (lf 47830433718291) (lf 47830433718291)) (lf 103366643826858) (lf 827491) (lf 3522875)) (node (lf 2080595991) (lf 117661167575174) (lf 68727060930637) (lf 3244397)) (node (lf 12550791339) (lf 131955422757064) (lf 112434528969722038816768052) (lf 10201374744))) (node (node (node (lf 43431850270727) (lf 105565599039546) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796967) (lf 14967005339) (lf 3244315)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 12953559227) (lf 128108608413863) (lf 3211591)) (node (lf 6509797401) (lf 14564270217) (lf 16175194287) (lf 3342709)) (node (lf 1548429) (lf 1089988771796639890) (lf 13872528070710125199416) (lf 10469769244)))) (node (node (node (node (lf 1006706695) (lf 16107044894) (lf 1006706695) (lf 1006706695)) (lf 62125695688745) (lf 48934106587159) (lf 14020102025498287898684)) (node (node (lf 936828446616682632) (lf 133053792796736) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558569) (lf 16980353181) (lf 3162411)) (node (lf 1269787) (lf 12953551024) (lf 132506789404873) (lf 3473751)) (node (lf 56628003266567) (lf 14832738507) (lf 1085498367919390896) (lf 9663922192))) (node (node (node (lf 9740205143287027277830) (lf 16912449571) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 16174817457) (lf 1777753) (lf 8658067521)) (node (node (lf 12013723795) (lf 16107044942) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 8657838169) (lf 3359031)) (node (lf 1286173) (lf 56630151028807) (lf 131407546245291) (lf 3457383)) (node (lf 7046766631) (lf 62127843434573) (lf 134156727894194) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 119311441666201) (lf 3449251)) (node (node (lf 30238650327059) (lf 16241279072) (lf 30238650327059) (lf 30238650327059)) (lf 102816283967642) (lf 1892455) (lf 3326269)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 139104396091627) (lf 3375473)) (node (lf 15772115115) (lf 47834460741651) (lf 136905641320661) (lf 133051108442136))) (node (node (node (lf 25840603750411) (lf 12483035194) (lf 25840603750411) (lf 25840603750411)) (lf 1396146674501828646) (lf 122060556353690) (lf 3440927)) (node (node (lf 819738705199775878) (lf 138554169589866) (lf 819738705199775878) (lf 819738705199775878)) (lf 16980091067) (lf 1071984270166999206) (lf 3293515)) (node (lf 6509764625) (lf 58829174317131) (lf 1080995317913796782) (lf 3449251)) (node (lf 1433647) (lf 7852433491) (lf 136905641238713) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 62126769446953) (lf 12617996333166656897046) (lf 139104597410012)) (node (node (lf 936845489248239752) (lf 14362001475) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023605) (lf 1826911) (lf 3359023)) (node (lf 32437673615379) (lf 614467) (lf 136355080093896) (lf 3342685)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 64329148555347) (lf 102264245534736))) (node (node (node (lf 109960827576454) (lf 11677491246) (lf 109960827576454) (lf 109960827576454)) (lf 32439284441139) (lf 66526963769431) (lf 8657969249)) (node (node (lf 14161436819) (lf 14362083414) (lf 14161436819) (lf 14161436819)) (lf 32439015923739) (lf 63229100089443) (lf 3506487)) (node (lf 121506572181645) (lf 56630151012359) (lf 1071986469458690250) (lf 3211625)) (node (lf 89464347826477860678582280) (lf 53331750412305) (lf 2007157) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 12214599734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133053390676114) (lf 977398781112287384) (lf 3383707)) (node (node (lf 47830836371463) (lf 15704342629) (lf 47830836371463) (lf 47830836371463)) (lf 68723839311931) (lf 56631493189671) (lf 3547567)) (node (lf 6509813789) (lf 99135754527527676485877768) (lf 16980484331) (lf 3482023)) (node (lf 129204361715851) (lf 14430150867) (lf 136355885498580) (lf 10469269532))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 101717107957927) (lf 1810525) (lf 3293473)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 139101174472861) (lf 1908841) (lf 3457359)) (node (lf 319523) (lf 15772262603) (lf 62129722695729) (lf 3375485)) (node (lf 1360113478899417102) (lf 14564368595) (lf 136905574121656) (lf 286750)))) (node (node (node (node (lf 13355786375) (lf 639011) (lf 13355786375) (lf 13355786375)) (lf 11216124835161333628944) (lf 119311441748119) (lf 1139544861982818492)) (node (node (lf 5570224147) (lf 16107044931) (lf 5570224147) (lf 5570224147)) (lf 94300641436780481642561560) (lf 6376054863) (lf 3506479)) (node (lf 102814874558611) (lf 696397) (lf 59930564976683) (lf 3440993)) (node (lf 127005875298439) (lf 44535523139655) (lf 1666395641519816786) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 66526963769429) (lf 3187075)) (node (node (lf 116558434312338) (lf 131955757547606) (lf 116558434312338) (lf 116558434312338)) (lf 1414162721943142426) (lf 133606435250403) (lf 3309881)) (node (lf 990895282651873428) (lf 127008023060679) (lf 1071985919098699946) (lf 3391851)) (node (lf 58827026554891) (lf 62128917192721) (lf 68727329415253) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 4094107701) (lf 14967087259) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 128658296356966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311901) (lf 1612345298024710182) (lf 3260741)) (node (lf 4362330129) (lf 13490512009) (lf 16175177933) (lf 3424627)) (node (lf 1941675) (lf 16309215443) (lf 66528306077785) (lf 105563585773596))) (node (node (node (lf 96216999387275) (lf 12885450816) (lf 96216999387275) (lf 96216999387275)) (lf 101167352135846) (lf 68725987057693) (lf 3260709)) (node (lf 101715094446217) (lf 4362575929) (lf 66527500755017) (lf 3244369)) (node (lf 434217) (lf 1679437) (lf 13577380161131920359472) (lf 3383707)) (node (lf 97318524477583) (lf 14832836821) (lf 2072701) (lf 12885426206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f247ec3df0845 0x152a47fc7a1042a 0x86441a49018996 0x84c3cc4219842a) (w 0xe8a10cc2190f26 0x1362481c3b50936 0x136a482c3150636 0xca2483c17702fa)) (q (w 0x1dfc395490986c2 0x24363b7869a9217 0x13e4468490f8e5a 0x11143e449119192) (w 0x233422287cc9227 0x195436a491591e6 0x239448988c88dab 0x245e3b7876c9227))) (q (q (w 0x1d4e3b6876f0ea5 0xca248cc4bf09d9 0x1dfc34b491b889e 0x1db43b7871e8d2f) (w 0x1db627c85e48e3f 0x195e32b877d0c45 0x1c6a48ec77f0ed5 0x1dfc3be491f8efe)) (q (w 0x1364485876a9243 0x1b02485c4f90eda 0xefc3c746c18efe 0x19443974923901e) (w 0x1daa493c4df124b 0x24a631189219242 0xa02357c91d0d5d 0xe34484492b8512)))) (q (q (q (w 0x24be3bf874e925b 0x1c7c2f449318efa 0x19ce32a86728e3f 0x152c36e87690e8d) (w 0x6340fa454b8642 0x3940cc82849267 0x24de34b874e926b 0x188a49cc24b058d)) (q (w 0x30c140493b8f0e 0x24fe073842a927b 0x1ff44a0c1bd03ed 0x1e824a2c7f91287) (w 0x2a4a3c16302be 0x1dcc3544949849e 0x1aa60c082450cf2 0xc124a5c29104dd))) (q (q (w 0xb64305494d85ae 0x15ea4a7c6290b8a 0x10aa4a8c20f0a0a 0x1caa4a9c35906c2) (w 0x1d4c2bd4955925e 0x18a42a184f90bd6 0x76c0ef861892af 0x256e2a7858892b3)) (q (w 0xc8438a87690db9 0x66c27744838906 0x257e22885fc92bb 0x21f24b0c5cd0b61) (w 0x219a4b1c89305d2 0x258e4b182f705e2 0x1c763bc877b0e39 0x25963ff82f71029))))) (q (q (q (q (w 0x1bda4b3c7230e41 0xe9c3c289698eae 0xadc13a496b8c46 0x1be639186f892db) (w 0x193c359469f8d3e 0x25be092800a8c9f 0x1dec36149718242 0x234a336c66d12e7)) (q (w 0x234a4bac86f05e2 0x78418849778c5e 0x1b8a4bdc30d12f3 0x25f634183210c9a) (w 0xc3a4bfc7830c45 0x260617a861d03ca 0x1a7248dc44b1235 0x127c45b49838ca2))) (q (q (w 0x126441e49858936 0x128445249879076 0xaea4c2c9851006 0x194c35b4989846a) (w 0x1c363b7870c9317 0x19ba385c77f0e15 0x1d5c3c2466f8c9e 0x1a76311869d131b)) (q (w 0x1954350498f83f2 0x26460e482048d43 0xbd44c9c221061d 0x265e0cd8286932b) (w 0x1c6a4ccc48b0651 0x1dec3bc499b8e16 0x194e3298670933b 0x2342338c4510bf1)))) (q (q (q (w 0x267e42b88850522 0x60435d87750cf5 0x268e173884c9343 0x19fc12386470d55) (w 0x1aae36c83208c8f 0x1a0a4d2c2f5061d 0x17e2326c1810c9a 0x4ac16546838b9a)) (q (w 0xc2c0ec82c6934f 0x14416349a985ce 0xf8421349ab8592 0x26be3868418935b) (w 0x16ba4d8c9730d61 0x12fc29c49b38b9a 0x26de3bf86f2936b 0x23424dcc5cd0be9))) (q (q (w 0x204a4ddc62d0c52 0x23424dec8070c66 0x22424dfc6310c6e 0x23424e0c8850c66) (w 0x27064e0863b0c6a 0x270e46989951079 0xc3a359c90d0d65 0x271617a890d845e)) (q (w 0x29c20381390181 0x20e425187f88273 0x27260cd8208938f 0xb5616b82d50fe9) (w 0x20324e5c4f909b9 0x232a4e6c811096e 0x123409e49cf896e 0x112c1ed842693a3)))))) (q (q (q (q (q (w 0x162c1b1851687b7 0x4443f549d38b1e 0x1e1a4eac8731016 0x18cc47949d78e46) (w 0xa024dfc9bf119a 0x1d524ecc0e10492 0x10dc42447558ca2 0x7a429d49db9076)) (q (w 0x1dfc39e49dd83b6 0xb6c0de82bc8e7b 0x2786034880693bf 0x128e40384a3114d) (w 0x1d7a4f1c9370af5 0x134046475f8ede 0x15042c540498092 0x127424d880293cb))) (q (q (w 0x279e1eb8424893b 0xca224ec49d0945 0x1dac2f544a387ae 0x1ace35981fa93d3) (w 0x19e44f5c7730c79 0x6fc4f6c1810006 0x27c627b85e693df 0x17a24f9c5bb0bd1)) (q (w 0x16e440949f5888a 0x27e63bd875c93ef 0x20524fdc1bd03f5 0x18f400149f793ee) (w 0x26743a8463d8c7e 0x1d462db860a8c7f 0x1a624fec5b90b45 0x1b0e36189ff8ef6)))) (q (q (q (w 0x280643d81bd1091 0x280e41882911069 0x27d232ac6550d8d 0x63426f49f5852a) (w 0x281e3608776940b 0x1ad2504c47f0c11 0xb3c43746518ca2 0x14fa505c235047e)) (q (w 0x14e2506c04d009e 0x16dc2d04a0f8a9e 0x24be49786f29423 0x16dc30b4a138afe) (w 0x285e168861a942b 0x26c41374a198b6e 0x286e2a786169363 0x266250ec2910ffd))) (q (q (w 0x287e2368999890e 0x1092510c4010bad 0xdaa511c91b01c6 0x1dcc33c436b89ee) (w 0x1d72512c1810e06 0x150450a475d93fe 0x118c16549ff8b3e 0x289e27c88e888c7)) (q (w 0x1b143a0c7570e81 0x1946328872e9453 0xaf2515c23f0575 0x1cfa514c5271452) (w 0x28b6358873f8ef6 0x1872517c3fb07cd 0x195415c4a318a82 0x28d628785889467))))) (q (q (q (q (w 0x9ba49bc93703ed 0x101430e4a37831a 0x1c0e3b987029473 0x13dc26c4a3b8db2) (w 0x28fe3b986ea947b 0x1ea2520c20b0af9 0x7bc10988450422 0x29162a1860e9487)) (q (w 0x15f2523c3df08e9 0x1dbc3964a498a86 0x278e4f181f89497 0x2936013802b0859) (w 0x1bca527c3ff0651 0x145c2c4491d923a 0x294e029837c94a3 0x17a252ac5d90be9))) (q (q (w 0x12dc4454a57887a 0x27fc2914a599112 0x1946328827293ff 0x17f252dc5b70be9) (w 0x14542fa4a5d89ee 0x29864c181f694bf 0xc42531c1a5050d 0x27ac36c4a658416)) (q (w 0x13024f5c3210006 0x27b2533c56d0ad6 0x62c534c237047a 0x16c179813a94d7) (w 0x29be155830c94db 0xa1a538c4b50b5d 0x13dc2fb4a738496 0x29de12582ce94eb)))) (q (q (q (w 0x60253cc2e70595 0x100430b497d92fa 0x29f632a82ba94f7 0x29fe316863b1125) (w 0x109a540c7230eb1 0x246c49f4a8387be 0x2a1620285ac927f 0x602543c3dd08de)) (q (w 0x15a44da46478c8e 0x11d41c7846e936b 0x2a2e12585b49513 0x248631189210bd1) (w 0xd642794a8d8b72 0x12fc2d64a8f86c6 0x2a4e0f486169523 0x294e2378a5308d9))) (q (q (w 0x16b427b85b70bc9 0x150c2914a9589da 0x2a662868590952f 0x13f40c94a9b8c4a) (w 0x164254ec4df09b2 0x7942c44a9f89ee 0xbfc2f44aa18b22 0x1e2c0a987b09547)) (q (w 0x24c00d8038954b 0xa242f44039812e 0x16e4551860c954f 0x155429b4aa3886e) (w 0x2a0654087209553 0x2aae27d83bd0af1 0x2ab62e785530a31 0xc32557c37b0a7d))))))) (q (q (q (q (q (q (w 0x1c42558c62513ba 0x2ace138898b9316 0x297a55ac54f1095 0xa241384ab78aa6) (w 0x1cc426c84f70bee 0x106438887230d6e 0x2ad655a88449573 0x1f6255dc6310c52)) (q (w 0x1fe42448abd82ae 0x2ad255fc473107a 0x2ada55ac6370c5a 0x15e2560c5cf0892) (w 0x33455c4ac3876a 0x2b160ae87f89573 0x1fe40ab89710fb1 0x2b0255fcabf107a))) (q (q (w 0x15a548c5cf1522 0xbdc1864ac180b2 0x2b1656287b6958f 0x1eda55acab51079) (w 0xdec55f4ac982ba 0x188c4eb87109597 0x188a566c41913af 0x55c3fc4acf8f02)) (q (w 0x3644d74ad18fb2 0xccc311878313b6 0x125c42084a51076 0x20e4005824d1062) (w 0x212455d87f9107a 0x14c42d685b50b9e 0x13b24d7cacb157e 0x26bc2528347155a)))) (q (q (q (w 0x189455f85310b5a 0x20d41518ab0935f 0x20c255dc83d02e2 0x20e41998abb1572) (w 0x2adc21784530f6e 0x16c441d84b5046a 0x125c2e78a910b5a 0xa845584a919082)) (q (w 0x5740b187b7106a 0x2ade174830c9563 0x188c3bc877b0f01 0xc823bdc6090ef3) (w 0x41c3db46e38dc6 0x1db42a988448f03 0x188c3be877f0ed6 0x2ac43fc4ab98b6e))) (q (q (w 0x3645664ab19062 0x276c55887f91577 0x20e441d8333092e 0x2afe3bb860a9563) (w 0x2a442528ab11079 0x2ae44244a919082 0x20f44ed85ad0b9e 0x14c42d685cf094a)) (q (w 0x2a4624b88411522 0x2ab4276802b09dd 0x2a42556c4bf0b5a 0x18944d78aad156a) (w 0x2a4625a853e935f 0x1364311898d0e5d 0x1eda397c84509f2 0x16142fa498d81d2))))) (q (q (q (q (w 0x1df448f84b2955b 0x15e44aa84d8923f 0x1c424aac4f9076a 0xeac1d147118e46) (w 0x2ad632a87889563 0x108a55cc623057e 0x1b5c35c4acb8692 0x188c13887890d73)) (q (w 0xa560668295159b 0x2b4e2118029084d 0x2ab256ac2890bcd 0x14ac3134aad8b9e) (w 0x26bc23684050b5a 0x14ac29686268a57 0x2a04259452b935e 0x1ae413a49af8af2))) (q (q (w 0x2b5e31b883c9503 0x212c56cc62d1079 0x2b2e5698aca95b7 0x69256ec3b50af9) (w 0x2b7e13f8281004e 0x13dc3c18a4b09b1 0xa942fb8ae18c46 0x10bc22b8abb1062)) (q (w 0x211431585a714be 0x12d4420883b0ff2 0x2b8e2ac83288b4f 0x3e43c0452b8a56) (w 0x14ac1ee8ae28f03 0x24c649886228a57 0x2b8e0b1830f1069 0x186a572c4f909b1)))) (q (q (q (w 0x1b741904ae79526 0x15e431f86088dbb 0x13bc01583468c7f 0x13b2575c4ed15d3) (w 0x14342fa4aed8a32 0x2bc6151828495df 0x2b12579c5cd0c2d 0x14ea57ac00b01c6)) (q (w 0x2be60dc8af786da 0x1c8c3c389c70c45 0xed421784b30e42 0x11dc41c89c71596) (w 0x2114194837708da 0xa8c41a4787907a 0x1e1e252878695f7 0xddc236848d15a1))) (q (q (w 0x2bca57ec83d0652 0x2c064258aff9332 0x12f454e801309bd 0x1b8438c87270d16) (w 0xe9c21a84310642 0x1c6c39686f70966 0x1e143bf876f0eae 0x205c41b877d0f06)) (q (w 0xed41998499107e 0x2a7625a84d88efb 0xe9c375804106e9 0x1b6437b87731206) (w 0x10c43c283210eae 0xed455d8623086a 0x10644cd84b28db3 0x20fc41b86d88dd7)))))) (q (q (q (q (q (w 0xccc4228ad70a36 0xb5c57d46d99082 0x169c0c182bd04fe 0x1cb423984df021e) (w 0x1b5c3b784770d8e 0x188c3c487830efa 0x1b6441881cf1066 0x1fe425a81b90666)) (q (w 0x20f429b853b1072 0xdfc28d859506ee 0x2b5c3c3883b0652 0x125c420852b108a) (w 0x14ac5808afd0c4a 0x1b1e37083208b4f 0x1a0426c8719065e 0x6c42d68181096a))) (q (q (w 0x15fc2db85c30b8a 0x1cc43ac876d0bd6 0x12cc39087230ee2 0xcbe1da84f90c62) (w 0x11dc36bc37708d9 0x271c565842f065e 0x205c41b883d1072 0xca41bf8841107e)) (q (w 0x1b662d38849108a 0xcba370c5db0b59 0x20f441c898713b6 0x1b641bb846d08ee) (w 0x210441f8817106e 0x2124422832906fe 0x11dc50a46d98b4e 0x1c6c3b584b30eda)))) (q (q (q (w 0xddc50f47218c62 0x1b6619486d91096 0x15e4221843f0a95 0x20fc41b874f0e42) (w 0x1c8642584f90c62 0x1c6c39086010965 0x2554485872b0efe 0x12d419983b509b2)) (q (w 0x20f429b883913b6 0x1894252883b06ee 0x18c427c86d9092e 0x146c42285a71092) (w 0xca41bf88410a56 0x1b661e1858e8b4f 0x136426f81af0a15 0x109c07187b68e43))) (q (q (w 0x188a391c42f088a 0x58c3fc472d923e 0x18641c789dc8eb3 0x1dc62b185cd15e6) (w 0x16223bec7850c45 0x5843c9478395c2 0x18b43c187858786 0x20f441c87f90666)) (q (w 0x189c24b84a51076 0x14dc25a87711096 0xc823b8c56306ee 0x158c31347839476) (w 0x20f43c287f88f0f 0x169c2b1877114a2 0x169e420852b0652 0x58441a82330f25))))) (q (q (q (q (w 0x114c2fc477182c6 0x297c1ff846c8f0b 0x11d248fc5630a6a 0x32c3fc499b8256) (w 0x287e55a8622942b 0x173c2d6891f0c4d 0xbd441a491f8b4e 0x212c30c883d0c76)) (q (w 0x2b2251dc5cf15b2 0x3641384ab588a6 0x2ad457085f495b3 0x20f441c87f90666) (w 0x125c51d84a51076 0x173c2d684b5123e 0x247e2d388410a56 0x1db2397c72f1081))) (q (q (w 0x1e0248ec903123a 0x17a420c82890186 0x1dfc3ab876b0e1e 0xeac1d186f30dee) (w 0x2474422856314a2 0x2b2c41d89db0666 0x14ac236836d1072 0x16dc420891f1092)) (q (w 0x169c20284090802 0x2b2c4c346f3907a 0x1bce2d384010de6 0x11b237bc547135d) (w 0xffc2d686270a6a 0x12ca3abc6f30b4e 0x11dc41e89db076a 0x1cac3bf871b08da)))) (q (q (q (w 0x20ec27c833309b2 0x14d441c8acb108a 0x247c42488410ac6 0x1d5c37985ad096a) (w 0x121e24386168a6b 0x14d431346f39096 0x287c15d4535938e 0xcbc1da86f68e57)) (q (w 0xa6c4c6432f89f2 0x242a14dc8351406 0xccc19789550c02 0x1bde319883c865f) (w 0x20dc422832f0de5 0x12d437b883f102e 0x212a379c8410b5a 0x1dc44e947578c2e))) (q (q (w 0x20f44ed86f30ff2 0x189424b88491072 0x212437b85351076 0x1bce29585a7123e) (w 0x247425a836d0a6d 0x274a197c333065e 0x211452883c90462 0x205c41b8839065e)) (q (w 0x189424b8841107e 0x1744425883d13b6 0x14d441d86f30b6e 0x169c19388490dee) (w 0x14d4252891f0a56 0xcbe48f88490dee 0x12ca29ac2e90591 0xccc48145a788ee)))))))) (q (q (q (q (q (q (q (w 0x1dfe057800a8de7 0x1e063fc81d915c5 0x14ac4da883d03b6 0xca2197c32f1217) (w 0x14342c4491d86ee 0xa04013827e923f 0x261e05580c092ab 0x1db24c6c4a5148d)) (q (w 0x1324283476d8c62 0x172626685c88a0f 0xdca1bac31706e9 0x5e40e24373862e) (w 0x14262648508838b 0x172a285c4c90a15 0x13342e345cb899a 0x91e0bd82468b8f))) (q (q (w 0x64a122c17b0489 0x132c2a6419382ee 0x152626585488a9b 0xf4a1eac31907a9) (w 0x5e40e143d38632 0x65e0bb81968387 0xcf20cac1770329 0xc5419d433d862a)) (q (w 0x12ee0be84ba8677 0x12f225cc17d0971 0xa844d144bd82fa 0xf6e07183da9347) (w 0x25424fac63313e9 0x5ec35449518c62 0x27be0bc89ee8d53 0x26ba375c4990dd5)))) (q (q (q (w 0x192400149af8c6e 0x192e32580028c93 0xa320c6410005 0x191400146438c86) (w 0x191633c81808007 0x60233cc67b0301 0x19fc0c0467b8cfa 0x60634081808cfb)) (q (w 0xc820dbc68d036d 0x1b7c190467f8db6 0xd5e37483568643 0x6da311c7890c45) (w 0x1dbc1ab41b78ede 0x1a063b9872486af 0x1992346c7730dc9 0x1dcc34246658ee6))) (q (q (w 0x1a3e3b9868e8d0b 0x19e2320c7750c81 0x1dd433f46798eea 0x190e3b486428cff) (w 0x1b7233dc7690cf5 0x1d3434446db8ed2 0xe3a680028d13 0xc8233ec74d0cf9)) (q (w 0x1c6433143218e9a 0x19ae38c866a8cc7 0x1bba33bc7190ced 0x1c6438346dd8e32) (w 0x192638c86488dbf 0x1972363c7190d8d 0x1b4434a465d8da2 0x1b3e36886ce8d2b))))) (q (q (q (q (w 0x12ea325c6d10c95 0xc6c25c44bb8636 0x12f618d84bc8973 0x12e225dc4c70975) (w 0x131c25e44b9898e 0x1b46317894c897b 0x1b1a372c4a11575 0x942374c43b0866)) (q (w 0x9e412846ef833e 0x1c661cd858e8e0f 0x25f2392c35112f9 0xc2a3a6c4ff0a02) (w 0x76c16447698bde 0x1dce05a876f859e 0x15f23bac6570da5 0xfe454247899262))) (q (q (w 0x16bc1fd85b4929b 0x28ee2b286269407 0x2a5c523c7410ef9 0x186a542c843108a) (w 0x173c5774ab583d2 0x2b86179830e9577 0x1c2257dc5db0b61 0x8d45384afd8c96)) (q (w 0x17dc272827e94e3 0x2c0e2868aa09603 0x105a3c4c5430f11 0xd140054b058796) (w 0xf2c2374b07885a 0xc3a585c10f1613 0xa241864b0d85a2 0x29062a08a40961f)))) (q (q (q (w 0x186a588c5410a6d 0x77c29f4b1385e2 0x2c5e5768840962b 0x25f258cc0cd082d) (w 0x15e44a785030a0a 0x2a58dc74f0eee 0x8d449e4b1d8046 0x2c7e3638738927b)) (q (w 0x1d22590c64b0e75 0x141a3a4c5490d8e 0x2a591c6790e6e 0x2c962138ad3015a) (w 0x2c5e1958333162d 0x11bc05680530015 0x2c9e2138ad308da 0x39c0054b2987ae))) (q (q (w 0x25f2511ca231657 0xb9c1874b2d8a8e 0x25aa598c22f165f 0x24c42bc496b8666) (w 0x2cd62a185789667 0x11b259bc5d30c2d 0xe8c1e58b3986da 0x24ec38686f90836)) (q (w 0x14345754b3b92fe 0x2cfe2a9858a967b 0x109a5a0c5b70bf1 0x16dc31f4b4384f6) (w 0x16dc2dc87568c7f 0x2d16150830c8eaf 0x10b25a3c20b061d 0x175c30b4b49804a)))))) (q (q (q (q (q (w 0x189414d84269697 0xa6e2c985890466 0x163a5a6c16d1069 0x18641ca8b4f83c2) (w 0x2d462ad85650c2e 0x210425f8569162d 0xcbc1e584150666 0x2d4e03b89ea962f)) (q (w 0x141a5aac3b50e59 0x24842f28b57836a 0x1244249832896b3 0xbdc5adc61d0923) (w 0x55c0b187d9106a 0x82c4d2883496bb 0xed427c857f0eb2 0x29ee1ff8a7a96bf))) (q (q (w 0x14142bf81b10bcd 0x179c27c84b896c3 0x60412d825f0b42 0x151c363872716c2) (w 0x110c21f86090c1a 0x1d7c48b899d0eaa 0x25fc567877d16aa 0x18225b1c3b50b72)) (q (w 0x13dc56a4b658a86 0x1dc441a858b0626 0x243441a4ad582c6 0x1d1c2a44b678eb2) (w 0x159428784ec8a93 0x3a40d04747867e 0x2dae119830e96d3 0x20d43c987d905ee)))) (q (q (q (w 0x2db60b8816f02ce 0x13b25b7c4b90b41 0x12fc3a34b71867e 0xd741ac858896e7) (w 0x163c1b1858a96eb 0x24662b4891896ef 0xca4304855b1095 0x2de62a083e907de)) (q (w 0xea23acc7591069 0x2dee19a84190022 0x163c5bec7710ff1 0x2e0625f853696ff) (w 0x9842e44b838ad2 0xc4a5c2c5e50bd6 0x9ac0c94b8785ee 0x13742f581ad001e))) (q (q (w 0xec427f8357074e 0x20dc41f86890642 0x1eda0d6c9171496 0x97c4be426b942a) (w 0x179430581b509fe 0x1c141ea85b9151a 0x1574425847d035a 0x205c41b883f0a82)) (q (w 0x1be4567899d122e 0x106404f83ed1276 0xccc4bf870d082a 0xe1c1c183a286af) (w 0x18942b18a528d13 0x162c11883c8942b 0xc9c50a8b898b12 0x179427b8b4b064a))))) (q (q (q (q (w 0x2e2e42486170b6e 0x1e4c02080670c95 0xeac1e283a70746 0x20dc1918a150b12) (w 0x64c26f4067902e 0xdb425b829116f6 0x8cc2368843106a 0x164c3c986250ac6)) (q (w 0x21241d583b714a2 0x276c20a83cb099e 0x192a50ac83b0666 0xe9c1d180410022) (w 0xf2c0338a1494a3 0x106420a809f14a2 0x205c41d833313b6 0x19fc3718687106e))) (q (q (w 0x17940da84f709fe 0x2e2c42585b9151a 0x6b438283d50b2a 0xfb404f83570d12) (w 0x1be420a84190796 0x24ec3868a4b122e 0x20dc41f833312fe 0x276c41d84771092)) (q (w 0x6d42e4892080cf 0x1d945c2850702fe 0x245c33f86c70e6e 0xcac27641ad92fe) (w 0x106404f83d486af 0x3443fc4a15882a 0x10641e88a50971b 0x1c5c36d832d082a)))) (q (q (q (w 0x2e1238bc4850e2a 0x1a04276876309ee 0x1d8e25a88410976 0x1c225c2c14b0ff1) (w 0x106404f83d514a2 0x53c3fc4b8f882a 0x12fc42185230742 0x104c1ea8a950146)) (q (w 0x245c31186730796 0x211c567873f12fe 0x143c48c43a18656 0xdc429144138a56) (w 0x2e3432584131086 0x1c0c25d83a1082e 0x1b1c37186ab0e4e 0x2e3c195832d066a))) (q (q (w 0x205c41b883f108e 0x25fc38688410aca 0x24ec37c8acf0e7e 0x2df41894b918a82) (w 0xa2416882ff106a 0x2e442dc8a8d0c16 0x1574425847d08f2 0x276c41d88490956)) (q (w 0x1504567899d00ce 0x104c29188429723 0x12ec50a832b073e 0x1b1c35587270e06) (w 0x210441b883f0762 0x2e3a209c8470a82 0x2d625c9c3b1065a 0x192a5acc97f122e))))))) (q (q (q (q (q (q (w 0x2e044218371171a 0x105c5c283a506da 0x12ac5ac86010742 0x1c0c25d8a15066a) (w 0x1aac0d687370e4e 0x20fc33f86c70dc6 0x211c42085650ae2 0x1c3449d86f91726)) (q (w 0x6b641b881712fe 0x2d641d086df0e71 0x2e143b185b7082e 0x212c1d2832b0c2e) (w 0xe2c1c383830d12 0x20dc5c981ad08fa 0x15942b88477102e 0x25fc48b870d1082))) (q (q (w 0x2d2a0d6c93b0df2 0xe865c5861707f6 0x1a2633f873716b1 0xcb420c8b85074d) (w 0x11f42dc86890762 0x6b42ca83a11096 0x11dc4248837107e 0x19c2b889db1076)) (q (w 0x1be44bf89170e1a 0x1872033cb911276 0x1f6442581ad85f2 0x2e44033847b08f2) (w 0x1e0c50a406788ee 0xcbc1a583208e6f 0x105450a83cb0e0a 0xc864238837107e)))) (q (q (q (w 0x1d8e19483dd065d 0x1fe23c1c1e10b15 0x2d5c2f44b5d96ba 0x1e0429d4b578bca) (w 0x162a3c0c53b03b6 0x6025c5c56516fa 0x1c9c25c85a104b2 0x2d842f285030d8e)) (q (w 0x245c3af85b9151a 0x2e363be875512fe 0x2e462bc86010bc9 0x211c190832b1231) (w 0x20dc41f851b171a 0x21044bf870d102e 0xc0c12f82e2972b 0x16e4546860b1636))) (q (q (w 0x6044a781c29637 0x12ec542852506e2 0x210c2a1857d1636 0x205c41b883f172a) (w 0x2b3c4ce873f0cae 0x1c9c422877d0eaa 0x1b1c34886cb09f2 0x13dc28285030db6)) (q (w 0x11fc23e84791722 0x25fc48b8837107e 0x21141da877d0eaa 0x5b44c088348d23) (w 0xc0c5c388349723 0xe2c5c3c57d0416 0x2e443ec8717172b 0x205c41b883f0512))))) (q (q (q (q (w 0x2e5e42583b508ee 0x20dc41f8b910e2d 0x1c5e4258477102e 0x248423b85570ead) (w 0x1be44bf870d172e 0x212c49d877d0eaa 0xa2408587b69733 0x105c2f580c301f2)) (q (w 0xf2c27b836906ca 0xcac58b8a9509da 0x2e644238b8f097e 0x1c3440b88370ad2) (w 0x24ec37c897f122e 0x19c3488845076a 0x3e6424883b13b6 0x148c5c28597082d))) (q (q (w 0x1c5c1c58383074a 0x25fc3868b971242 0x1d5437c8acf0e7e 0x1c5e1da893b0efa) (w 0x121636d87150909 0x1c565c887d9172a 0x11dc41b883f0512 0x2e442424a959096)) (q (w 0x212c23b8837107e 0x105c1e585ac962f 0xe942918b85096a 0x16dc58b838b0706) (w 0x211c5c98a951242 0x210407c88430e2e 0x25fc3868817106e 0x1d5437c8acf0e7e)))) (q (q (q (w 0x21141da893b0efa 0x20ec4ed80670d22 0x165c5c740f99092 0xccc3b6872f082a) (w 0x205c41b80f9099e 0xed44ed883b1092 0x1be44bf89170e1a 0x3e603388451276)) (q (w 0xa2438bcac70eb1 0x11ec1fa87d91242 0x19c348884b01f2 0x19e424883b13b6) (w 0x16842cf80a507a5 0xf7c5b9832e81f3 0xddc48d8b248d23 0x1294236846f06f6))) (q (q (w 0x15441bb85368e5f 0xd1452684f2952b 0x11bc1bd81210016 0x2ca2526c4a508da) (w 0x153c50d8b4b0802 0x15442514b17894a 0x128e2b28b8b149a 0x11b423883e112dd)) (q (w 0x13b41a2896f894a 0xe8c1b684a3098a 0xd2c1d884f7069e 0x16542dc86890bca) (w 0x25fc48b8837107e 0x133c2b8893b0df2 0x39c21644a38aca 0x2c22c8345149b)))))) (q (q (q (q (q (w 0xc9c1bc8121164a 0x294c236846f0646 0x128c42383df0d22 0x19c25284771092) (w 0x11fc3ec847908fa 0x128e119831088b3 0xe9c1d1804106e9 0x3e426884b70d23)) (q (w 0x1aac37687030956 0x16e42f284ff0db6 0x245c3af8837107e 0x11f449d86f912fe) (w 0xe4c0474b2588f2 0xcac52687b68727 0x2c25583a302ba 0xdb402981210ff2))) (q (q (w 0x11dc1ef846d08de 0x293623f87d9094a 0xec41da8b250d11 0x11e423e8837107e) (w 0x2c9442046898b72 0x211c205884908b2 0x19c49d86f9149a 0x1b2c58d857c88b3)) (q (w 0x140c5c686db0a86 0x1a2422c88450eda 0x293442385b90bca 0x20fc23f847d08f2) (w 0x102c4248817106e 0x25fc48b865700ce 0x24ec37c8acf133a 0xe8222cc77d0eaa)))) (q (q (q (w 0x245c23b86898aba 0x165422c884b12fe 0xa2428187148d97 0x20dc41f89210bca) (w 0x1d544bf891708ee 0x1d5a38ac84b0efa 0x11dc38a85b7156a 0x2e1a38ac3b51096)) (q (w 0x2d2c3ec82890a82 0x1c541f4847b13e6 0x16543658845076a 0x25fc48b84771092) (w 0x1164425877d0eaa 0x11662b1895a87d3 0x11ee57a80e71589 0x12ac1d1832b085a))) (q (q (w 0x11b4237836d00a6 0x1be41f4884707be 0x19c25284771276 0x2c19f893e80a7) (w 0x12941bb837b0652 0x156c3a3832880cf 0xfa658b8b4b098a 0x148a2a5c38b0a95)) (q (w 0x14a365c38b0706 0xf7c59340538952 0x8cc1894715894a 0xa243abc2d1106a) (w 0x2a342dc860d1546 0x256c344884a92b7 0x259c25983b70f26 0x2b3c49d8917133a))))) (q (q (q (q (w 0x211441d884912fe 0x27ce2ca805316aa 0x212c551c48f15a1 0x12cc1db879312b6) (w 0x24ec48b899d12ce 0x21244f9897f159e 0x14c5aa88451076 0x27ce326873a92b7)) (q (w 0x1cec562c25f0c99 0x2d6430685e5036a 0x26744bf89171242 0xa6441a4ad1959e) (w 0x163c27b82330bd6 0x104c36381810b12 0x159456885c50b86 0x205c41b883f1082))) (q (q (w 0x2d54422883b1092 0x25fc48b870d12b6 0xec41d58acf0e7e 0x12cc1db8793075a) (w 0x2b46029893b12ce 0x183414482ff0ead 0x1d5e567899d1242 0xccc3ab85c30e6d)) (q (w 0x212441b883f15a2 0x256c5aa88451076 0xeb41d8897f0e1a 0x259c25983b70f26) (w 0x16424adc0531276 0x245c2f284f716fa 0x1f62568c56512fe 0x185a38bcb910e2e)))) (q (q (q (w 0xa2449085b70aba 0x2d54422884b0e2e 0x5b44e288348e2f 0x212c38b848f0fb2) (w 0x21245aa884512b6 0x11ec583471780a6 0x11b423783790166 0x28ea4adc4a514a6)) (q (w 0x49424a4af5894a 0x1e1c2604495931a 0x211c1ef85ad15ea 0x12943ab85b70b72) (w 0x116428789988eaf 0x112c5944af59436 0x13143a3899907d2 0x212456885b715ea))) (q (q (w 0x2bd65b687b7094a 0x2a8c1d0855b14a5 0x210c25b859f0796 0x21242f284f708b2) (w 0x25fc48b875f094a 0xe862ca8af51082 0x2bd62b1854f16fd 0x1862344c5950d11)) (q (w 0x5b42ae883505ea 0x16dc344848f0fb2 0xe864bf89170742 0x294c227855b16b9) (w 0x2db43db84a50e2a 0x113c14d468987be 0x16b434489990c22 0x179427b84590982))))))))) (q (q (q (q (q (q (q (q (w 0x25fc48b892115a2 0xa6e1ef8b6d0f6e 0x266448d833f0845 0x16c4260895b16a2) (w 0xa6c2db8af50b5a 0x1edc1d0884707be 0x1e4c3ab884b16da 0x259c25983ab076e)) (q (w 0x21245aa88451276 0xa6e38b84a500a6 0x2d9a1d0c4a50c4d 0x26742dc860d05a2) (w 0x1252308c847159e 0xcbc1bd8323064a 0xb4456a449587be 0x1fe4304860d0a82))) (q (q (w 0x2b3c4ce897f122e 0x8d456646898aca 0x1c5e2db85e10b62 0x1a24260894d0dc1) (w 0x2c41884950e2e 0x109c56980c301d2 0x18441ef87150e46 0x129421780530bfe)) (q (w 0xa6c22287b713b6 0x2da427946119092 0xcfc287893f0856 0x129458b89990916) (w 0x76c30e46898ac6 0x2dd451184248e2f 0x109625287171332 0x10941eb84611695)))) (q (q (q (w 0x14dc29c837706f6 0x158c2a786890986 0x266459483e8884b 0x2bf21f4c4a50e8e) (w 0x167c2d080f9014a 0x137c01d85df0322 0xcac005883109b2 0x109c2118ad301d2)) (q (w 0x10bc40b88370e46 0x1edc252843f086e 0xec4f64689888a 0x20c400582410312) (w 0xcdc21580e901ce 0x16f426c84db0656 0xf842cf85a50bbe 0x20dc41f86890796))) (q (q (w 0x1edc252842f102e 0xfa442084b7088a 0x13144bf8a4b0ebe 0x10bc42384251086) (w 0xa6c22287b713b6 0xcde308884b1092 0x212c19b8aa30e29 0xa6c4ed842f0c22)) (q (w 0x1cbc19f8998866f 0x2dc21f4c4a50846 0x15542bc832909ee 0x10962b485370a82) (w 0x15e42a08aa31695 0x109425a859f0bbe 0xf2c1f083d700ce 0x11143db842f07d2))))) (q (q (q (q (w 0x19e4ed88471092 0x19c1f4cb5f1081 0x20fc28d8b631096 0x212414d8817106e) (w 0x1df43aa897f0ebe 0xcdc42283b500a6 0x16e45b24067908e 0x240c4cc8b38884b)) (q (w 0x1294211832b067e 0x123c02c81408aab 0x1f643c9812b05d6 0x55c0b08833106a) (w 0x20c43fc823f02c6 0x2d2a308c0e908f6 0xcfc4cc83290ac2 0x2b342f085a28d13))) (q (q (w 0x30c07486111062 0xf2c1eb86890856 0x276c252842f0aaa 0x1d7c14d84450f6e) (w 0x212c49d86f912fe 0x211c0338843084a 0xcdc4228acf133a 0x212c1f4884900a6)) (q (w 0x211c0338843084a 0x1d54567899d1092 0xcdc42280530efa 0x1f64092898c80a7) (w 0x1fe4481815706da 0x109c211847b0656 0x24ec37c805307be 0x12942178337108a)))) (q (q (q (w 0x2a0a029c29b13b6 0x15a4313406781d2 0x4ac1bd84728537 0xfa658a8b80866f) (w 0x15562b48425897e 0x178627a835d09dd 0x27aa308c1270591 0xd14215468980e2)) (q (w 0x1c8e12a82ce8e2f 0x2e2397c1230595 0x2d41f340b98176 0x13dc1ab474788e2) (w 0x16c4087898886af 0x15dc2f3475788de 0x26261e5841492b7 0x21023b9c0b70ee5))) (q (q (w 0x85c18249db9232 0x17142e18b2d0532 0x14fa511c60f0c1a 0x4e40864aa3839e) (w 0xb2a09cc30d0216 0x2b561738ad1839e 0xebc57ac5470af1 0x15942878aa095fb)) (q (w 0x8d41e585a29543 0x2c5e1be8470960f 0x9fa58dc5b71241 0x14c41e4b258496) (w 0x279610589e480a7 0xca2593c1b90571 0x14da59cc48d0912 0x28fc3554b15962a)))))) (q (q (q (q (q (w 0xccc1c18b598d22 0xfc41da86f3086a 0x2114289845896bb 0x14225afc3ab076a) (w 0xac0d04b63963e 0xf2c1b689fe96cf 0x13b24ffc46f08e2 0xa1a5b3c4ef16ce)) (q (w 0x15945814b6984ae 0xeac1da88451607 0x2dce15387b696e3 0x2dd61e880d10835) (w 0x1a225bfc5130651 0xea41e683b1075a 0x2dec5ba84150746 0x112419446898666))) (q (q (w 0x52c1d34b7b889a 0x1df44b483331676 0x11445644b3b876a 0xc9c2a98b88970b) (w 0x15a42868a55064a 0x11e421884b2970f 0x5745b983109713 0x1df43aa857f0416)) (q (w 0x17f41538ac896e7 0x58c41a8b7309ee 0x20f45c38845076a 0x2baa564c0530ff2) (w 0x162a5b9c4ed06b6 0x14c641e85310ee2 0x2e1e22a84530651 0x154c3c04b8b8f6e)))) (q (q (q (w 0x14345b985310ad2 0x12942b48053107a 0x1e06179830c8a63 0x5743db8b8d854e) (w 0x2d5441a847f0fb2 0x10bc298884502c6 0x20f4029829b1592 0x2112298c84b0ff2)) (q (w 0xc42564cb3b0f0e 0x1edc41a8b3b854e 0x82c0ae81631723 0x1d5452a84f70afe) (w 0x1e1c42283b50efa 0x20ec5c280531652 0x1fe441e80531592 0x2d4a564c5311082))) (q (q (w 0x1a241d4843100e2 0xeb41d8833316ea 0xdb42a985368d13 0x20dc41f86891653) (w 0x129441d8625102e 0x2d4c59483a296a7 0x129441d83330c4a 0x2d4e1b68b149653)) (q (w 0x20ec59488450de6 0x25a45648625094a 0x130c4bf877d0e1a 0x20f442385311082) (w 0x1dc42c845318ff2 0x2bbc2028a549593 0xe544844b298a1a 0x2ca4564890987fe))))) (q (q (q (q (w 0x2b262b180530a1a 0x2ca6192851314a9 0x122459c851114a9 0x4e25cac1570fb2) (w 0x20d459c8035054e 0x58c3ec87930f6e 0x10bc0ab816102ba 0x14c3c3884516aa)) (q (w 0x2e5209cc477107a 0x2b244228b55085e 0x2c52564c47700a6 0x189422e8ac90986) (w 0x1fe441e85310272 0x14c63a3846c8273 0x1d1e2ab89dd0c39 0x20d417b82a70619))) (q (q (w 0x5740b187d90f6e 0x17f2564c05302ae 0x20d427b8b95854e 0x5740b185790f6e) (w 0x1fe4564883c972f 0x123c55e41398272 0xf5c2528b429593 0x2bac2fe84ef16ce)) (q (w 0x15942868b2914aa 0x195c3a78b9687af 0x2d0e0d98b6294ab 0x29525cbc12108dd) (w 0xf5c42283b50a86 0x2956029884b07af 0x15942868b8516e5 0x210c2628a5500a6)))) (q (q (q (w 0x1d3c532857c94ab 0x1edc41a82a70cae 0xed4029815d02c6 0x210c52a88450a86) (w 0x8ec2d04a559096 0x1a5432681c30b82 0x18220e1c817107e 0x70c37184790b7e)) (q (w 0x2aac292857909fa 0xed42a1837106de 0x20dc41f8845150a 0x195c3bb874f096e) (w 0x2b3c39f897f0ebe 0x1dc45c841c39086 0x21040e1815d02c6 0x211c029884b14aa))) (q (q (w 0x16fe09c87f9107a 0x1c4437c86890745 0xa9c18946898666 0x1edc41a82f70d2b) (w 0x5740b187710fb2 0xc4a52ac05302ae 0xbdc153861d1482 0x58c3ec87b7106a)) (q (w 0x21141da815702ba 0x20f432b874f14aa 0xc4e2df80530ff2 0x1a2a2dfc2f70c39) (w 0x6bc00b81930c92 0x2dd4372841906e2 0xccc34484d909be 0x12dc40b8837107e))))))) (q (q (q (q (q (q (w 0xf5c02941938e22 0xf5e4258843098a 0x10c436387390e41 0x1a240c9836f086a) (w 0x205c41b883f0666 0x2ce455e4193896e 0xf5c42081c31652 0x70e425884700a6)) (q (w 0x11dc0298b710e59 0x114441d43d7885e 0x292c0ae81930f6e 0x210449d897f16aa) (w 0x17740e1842f07ae 0x11dc421884700a6 0x20f409c83131592 0xddc55441398ff2))) (q (q (w 0xb2c05982548327 0x130a189c2c70387 0x192c37843d78ad2 0x25fc3af859e8d13) (w 0x2c42396c4b70e43 0x924143473986da 0x29561d58a9a9483 0xa141fd84e70851)) (q (w 0xa9407485fd0bf2 0x2aa60ec8af6950b 0x14f20d6c5570359 0x8cc2c94aab86da) (w 0x10741974abd8f26 0x12fc2b4835b16e6 0xeac2c7441d9232 0x2bde1ae84229593)))) (q (q (q (w 0x8c43c94b11865e 0xeac1db858f1653 0x92c0e782c6970b 0xf7c2528b109723) (w 0x242e288890a9623 0x2bfa5ccc3e50b69 0x150c4d74b9b8a56 0x8c42c94b9d876a)) (q (w 0x2a825d0c55f173f 0xbd45a64ba386c2 0x13025a6c2f90fb2 0x2e742d688450a1a) (w 0x10bc42184f70bda 0xe6c1c8846c973b 0x2e9e2458af2974b 0x2ea6072819f0509))) (q (q (w 0xf7c2528ba516f5 0x16b42a1863e974b 0x2dc428684e3108a 0x210c27b835d1596) (w 0x138e21184771096 0xcfc58183950651 0x2dc623b860e8c7f 0x26625d5c24b0591)) (q (w 0x1c541ef84a515ee 0xeac55e883495ef 0x12cc0b8884502de 0x1be45268b55173a) (w 0x1edc32b893b0e36 0x11342288ba5065e 0x10bc41e805307be 0xed43484a4d8272))))) (q (q (q (q (w 0x1c9c2b186dd108a 0x136425a84bd0a6e 0x10543878969124a 0xddc5c188410666) (w 0x14ac3b183cb06fe 0x14ae2ca851b065e 0x16b236ec3b51669 0x210426083331312)) (q (w 0x1c4436e88450a1a 0x210c32b893b0e9e 0x13dc1b285ed0a56 0x4e4217883d00a6) (w 0x2e3a295ca4d1076 0x2d5437c871108f2 0x26261da83331276 0xf2c197845504d5))) (q (q (w 0x275c21784150832 0x14c20e88410666 0x14ac526883b0272 0x11f45c98b4284d7) (w 0x26245aa8b890afa 0x1c6c1da85430dba 0x1c4437c86570e9e 0xbcc571432f9276)) (q (w 0x1fe40b18771106a 0x12cc3b8c47f0fb2 0x2de420a4abd885e 0x104c2918479073e) (w 0xeac1d685890a82 0x2e8c5b984b5157a 0x10bc2ca88410aca 0x104e421884b1076)))) (q (q (q (w 0x164a55ecb89171d 0x20f4304854116fa 0x2b8e1d586570eee 0xeb457184790e6d) (w 0x16b42db8abd0762 0xccc26084150796 0xcbc4228413099e 0x1ddc37c87110e7e)) (q (w 0x195c49d8acf0e36 0x20ec295826b1086 0x20dc41f884b149a 0x4e42ca85dd102e) (w 0x9ae217883d00a6 0x9ac029844d1735 0xc7c34844138272 0x1c2c5288b8f0de2))) (q (q (w 0x1bac38d80c7136e 0x155c579452b8966 0x2104199852b08ee 0xd945af87b7083a) (w 0x104c41d8b9b08aa 0x165440b88370a36 0x9ac029842f107a 0x2d4442244138272)) (q (w 0x1734217883d16aa 0x107609c826b00a6 0x14ae5bd8ba5174d 0x2d544228b6d1715) (w 0x9ac217883d083a 0x2ad4579441d80a6 0x173420e8a4d88ee 0x1076029813904d6)))))) (q (q (q (q (q (w 0xf2c4ebc9d70829 0x210426083330b5a 0x104c295883b083a 0x4e4217826b0b9a) (w 0x2b34418426b80a6 0x2ca42c9441384f2 0x138a20ec3ab076e 0x12941ef87151622)) (q (w 0x1c5424a847a89c7 0x9ac1ef84a5084e 0x104a23dc139107a 0x18fc26085b5046a) (w 0x11ec4218543108a 0x16dc2e782890c12 0x30c27185f50bfa 0xf7c2528423084e))) (q (q (w 0x9ac41e80530e2a 0x195c3bb81391096 0xccc54e8a948827 0x144c2b188410ec6) (w 0x210223dc4f70a1a 0x1bb434883331216 0x2bf45c484350db6 0x11ec42283b516aa)) (q (w 0x14c41b883f0a36 0x1c6c09c884b107a 0x24ec37c86570e9e 0x104c41d897f1496) (w 0x12b4528449589ee 0x1edc152883101a6 0x10c421c837f0dc6 0x105420d8329086a)))) (q (q (q (w 0x17e42d683cb07ba 0x14c40b8837107e 0xccc09c826b107a 0x160c030809289c7) (w 0xedc5c280650f26 0x14741d183a90756 0x173c30483290a82 0xccc26c84e30b6e)) (q (w 0x143428988410982 0x125442186dd108a 0x20f409c805309ee 0x195c3bb874f1096) (w 0x292c49d87110df2 0x186209883b12fe 0x1256195833313b5 0x16dc304854716b1))) (q (q (w 0x2d545c484350bea 0x14c41b883f076a 0x1c6c425826b107a 0x24ec37c86570eee) (w 0x20ec03084950a36 0xe8a28ec1390826 0x16242c583ab1552 0x17d42db86090a82)) (q (w 0x125428e88450ac6 0x4e4425826b00a6 0x24ec37c86570eee 0x147603084131076) (w 0x14c2a18a5b0c11 0x195c3bb884b04d6 0x147628e884300c2 0x10e43db82a70eb1))))) (q (q (q (q (w 0x18242a0841d0966 0x21142fa85fd0b6e 0x104c41d80610a3a 0x14c32b871b0eee) (w 0x186425826b107a 0x242c4208b5d1311 0x20dc41f86dd1086 0x212c41e8595102e)) (q (w 0x24ec37c86570e9e 0x18423b87151076 0x13dc135813900a6 0x1e4c03587f88827) (w 0xe9c1b6839d0786 0x11fc3ec80630746 0xca42af883d1096 0x130419984e30b9e))) (q (q (w 0x21044bf8a4b08f6 0x11dc38a883b0a1a 0x24ec37c871100c2 0x2114289813904d6) (w 0x1cda20ec0530826 0xccc20e83b1094e 0x104c422850d1082 0x1c442ca8837107e)) (q (w 0x212c23e84791276 0x11dc38a883b107a 0x9ac09c805300c2 0x1bb421a86da8827) (w 0x146c24a86910642 0xc862ca8837107e 0x20d416ec2dd0c99 0x17f42db82a70c16)))) (q (q (q (w 0x1b8c0d987b70bea 0xcbc1aa857d0872 0xc8442186dd0a86 0x205c41b883f076a) (w 0x1ddc3a785950bba 0x24ec38886f90cae 0x20f4425847d08f2 0x18423b87151076)) (q (w 0x104c135813900a6 0xc843b888448643 0x18641e80611096 0xc7c1e7868906e9) (w 0x2e3c20a80410022 0x26dc3858903074e 0xed425986eb0e36 0xcbe02e808c8643))) (q (q (w 0x26bc2a08b4d0c31 0x123c0b687d886ab 0xa9c41a8b4d0c36 0x20ec1aa84390f6e) (w 0x17e441e83b515ee 0x9ac2e685f509ee 0x9ae02980610272 0x2d341aac55d0c31)) (q (w 0xca42ad8af2879f 0x9ac1e788448827 0x4e403085cd107a 0x1842e68a4d00a6) (w 0xc2a029c0530272 0x92c56f406185ce 0x9ae18e833c8273 0x87419ec6790d49)))))))) (q (q (q (q (q (q (q (w 0xf3e28681a4843b 0x186220ec5d30651 0x8c42c7447b8aae 0x10e458c44958aa6) (w 0x17f41528b66894f 0x266459b832889c7 0x14ae59c84708a3b 0x19322c4c5b90c19)) (q (w 0x62426d463f842e 0x166c13846898a02 0x1a96151830c8b37 0x1bae36387650b8d) (w 0xc3a38ac3ab0965 0x30c5824737845a 0x1d8e14781808eb3 0xf643b8c5cf0b59))) (q (q (w 0x1ede1ee85ac8f27 0x1f66312850d09c5 0x2e5a0e0c1c10a51 0xd94576481787ca) (w 0x1dac2f2483f89da 0xc9c2ad8b4a9217 0x26be06682729313 0x20e24edc23504fd)) (q (w 0xe6c30c405380a6 0xd942f6832905ea 0x156c20e439b87fe 0x144c17a861d0c36) (w 0x1574117858e883b 0x186420283288bdb 0x161420e82f5072a 0x8bc2c5458586c6)))) (q (q (q (w 0xbd43b48618949b 0x17d22c0c5810b06 0xaf22c1c6171212 0x15742c947698caa) (w 0x107620e8a5b845e 0x20d420e839b14b5 0x211431988490c76 0xe6e316884b0c6e)) (q (w 0x153c19483f714a5 0x8fc53e441d8ab6 0xa042cf88310ec2 0xf8420f84b704ae) (w 0x210c419810f0796 0x14c4238846d1082 0xb4417585b70be2 0xe342b28563108e))) (q (q (w 0x29ec579861d0c2e 0x161420e851d149a 0x212c1cd83611212 0x18b441a8849108a) (w 0x14c31d86330c6e 0x160452d439b907a 0x2114425841d8bda 0x18dc31688351092)) (q (w 0x14c41e863b0c66 0x160656d80528ab7 0x17b62ae82f50c39 0x8bc2fa8613061d) (w 0x18ec41a85ed0b0a 0x21142ad85810736 0x156e41e80530c6e 0x156c2f6c6f71091))))) (q (q (q (q (w 0x1574526455b80a6 0x1bde0f286188be3 0x17c2418cad700a5 0x20f220ec41d0b0a) (w 0x160420e88350c76 0x18940298831108a 0x14e02985ed0ab6 0x17dc20ec4010bb1)) (q (w 0x160625a84da8ab7 0x16162e285c31659 0x2a2f6c4bf15d9 0xb2a2f8c0270162) (w 0x58c3fd483183a6 0x21060dc81f69067 0x1b42421c4bf0a7d 0xb6c30747758eea))) (q (q (w 0x211e0dc8204908b 0x212e28185051659 0x192a526c0a10d51 0x191253dc1170232) (w 0x8340c04a7d841a 0x2aa609382ca953b 0x2ad601181ff0341 0x2af620083f70b59)) (q (w 0x2af256bc081040d 0x8941024adb897e 0x81c0ec820895c7 0x11c405a846c95db) (w 0x2bde2a08ac895e7 0xb22582c22d15c1 0x2a40a2424f849e 0xda401c40a98282)))) (q (q (q (w 0xd941944039812e 0x12fc2b48adb16e6 0x2c662ef86089623 0x2ca616580b3058d) (w 0x1f520b5c16b0fa9 0x281c5224b3585b6 0x11ba503c2db13be 0x8fc2d04b379332)) (q (w 0x2d2e33d86ec9687 0x24da5a6c22513a5 0xf2249bca49037a 0xffc23743c9871a) (w 0x9f41674b518652 0x2d7e12885b496bb 0x10b4213835b0691 0xf7c2da434987c2))) (q (q (w 0x2de61ef8b5e96db 0x2d425bec1d30e45 0x66c1424b519512 0x2e2e0ef858a970b) (w 0x232a5c9c1a109e9 0xaea5cbc86f037a 0x1b0c15c49b19362 0x63c0c389ec8d87)) (q (w 0x1a3e34786449737 0x7d25cec9f90b45 0x8fc1374ba38d42 0xc6c26389ec974b) (w 0x2eb61178060974f 0x17625d7c36d0a51 0x1b0c0fd46138c26 0x8c01284f48d87)))))) (q (q (q (q (q (w 0x109c19f8b509763 0x13dc2bd4b51885a 0x2ed619f842a9767 0x11c25dbc48f08e1) (w 0x2ee64cd83e707f2 0xae44edc18313b5 0x2eee350865503ea 0x23225dec3f907cd)) (q (w 0xeac54f4bbf831a 0x8dc16c82b8953f 0x139e27381a49783 0x16825e1c5430c15) (w 0xb0429e4bc5896e 0x2f1e30b861908c2 0x11c2231c61508c5 0x189a5e4c53f0c4a))) (q (q (w 0x2f22296c52d08ca 0x118e231861b0586 0xb04313845b0c35 0x2f1c29684630a5e) (w 0x16bc2d680b704a2 0xe4429f42c18b9a 0x55c40743918a72 0x1e3a231c8cd0fde)) (q (w 0x1e72297c06d00f6 0x14be297880300d2 0xe9a4e3c9c700a5 0xee42bf4bc78666) (w 0x2f2e1b285149793 0x105a5dfcbbf10ad 0x5843cc4bcd81b2 0x14f25e7c8850ffe)))) (q (q (q (w 0xca41bb8559039e 0xb22acc0b704a2 0x25a41d4806501e6 0x10bc19984150e1e) (w 0xe9403d8804805b 0xed413786b512d2 0x20ec45f88b7031a 0xb6144802d10aa)) (q (w 0x3ce0668ab3094d 0x22ec464885b0f92 0x9bc4c584a69567 0x214c45287c1031a) (w 0x2acc01688a71072 0x189c005856b0346 0x8d41b6846506f6 0xb605b82890796))) (q (q (w 0x229445380f30f81 0x28dc1cd40f390a6 0x2e2423e8b588347 0x219431b83b50642) (w 0x214442c885f10ae 0x25a438d81a31032 0x1c4c387870b0d72 0x68e2178333082a)) (q (w 0x1f0c45b815d1009 0x15ac55980f30346 0xd9c0168aa30c4a 0x15641a5835b08aa) (w 0xb042ca851b07be 0xa2455e83cb046a 0x2f2c2fb8251093a 0xb62d785ad016e))))) (q (q (q (q (w 0x21ac40181110fc5 0x203c08887ee81e7 0x119421241a390ee 0xc862d6829b0ad2) (w 0x2a8c128402d805a 0xb43c3856308ca 0xb62d785ad016e 0xd9e2b185530a71)) (q (w 0xe6e04b8947179d 0x14fc29c852d0b59 0x16b405b8251039e 0xf7c2d6452d8b5e) (w 0x14f423582ca8ab3 0x1c2e0e781eb03ce 0xed431582191425 0x202c40188070de6))) (q (q (w 0xe6c402880f102a 0xe9241cc0210122 0x20e40824a13876a 0xaa417681e1130e) (w 0xdec56a82cb0016 0x73c27b836d08d6 0x220241cc0b704a2 0x15e42bd83b50426)) (q (w 0x2a8e0b687d4946f 0x201a559c39b0ffe 0x2b0a1cdcab30736 0xc3c1cd4ab38c6e) (w 0x7a40f282cb024e 0x156438588390a7a 0x297c192836906c6 0xd9c296856b0ad2)))) (q (q (q (w 0x17e42fa8251039e 0x16b405b82c1005a 0x28cc311402d8b5e 0x1ffa296c2d70737) (w 0x80a2fac88100f6 0x15b40d3470b83b6 0x2c7241cc2050402 0x28ce10282030096)) (q (w 0x71c52fc2cb1652 0x2b0e0948a32957b 0x187430c84050bad 0x16bc50185da963b) (w 0x2f4e2b3820297a3 0x220a5eac5e1068d 0x13d25ebc8890666 0x28e42eb4bd98656))) (q (q (w 0x2f6e01981049473 0x15745a6c5671699 0x2f7e2ab853897bb 0x17525f0c56b0396) (w 0xefc45745d59472 0x153c2c54a39876e 0x2f9639484ba97c7 0x2a241be4be78c9a)) (q (w 0x15a42794be988ea 0x2fb62dc88ea97d7 0x2fbe2b185650981 0x214a5f8c5cd0c31) (w 0x75429f4bf38666 0x2fde2a1880c97eb 0x2fe65d8819d040d 0x2fee040807f0015))))))) (q (q (q (q (q (w 0x2ff60108027040d 0xa1413f877f0c4a 0x30064cc861c97ff 0x7a40f2856b1579) (w 0x300e0e58366957b 0x30162fb8bcb0bf1 0x100419285150bf9 0x1c9228acc050bb2)) (q (w 0x15e40d8825f070e 0x18ac2bd860b0c12 0xdec09284708e4b 0x302624e8656980f) (w 0x412605c4f90af5 0xbac1854c0d806a 0x28d62b28a34981f 0x304628685650b15))) (q (q (w 0x157430e848f02d5 0x304e1e2878f100e 0x201c60982f902d5 0x1e3a609c3c50f1e) (w 0x201a0b4c7d502d2 0xbd43ea87ff02da 0x15746098c0105f2 0x164c2b285169827)) (q (w 0x5c43ff45178b1e 0x5c43d94c158f66 0x5ce0b9880682e3 0xca260bc16f0f65) (w 0x49c2374c19878a 0x18ac2a18b329837 0x65c0bf82449667 0x284324868b0d5a)))) (q (q (q (w 0x7dc15c82bd0026 0x1b4c34b86c103ea 0xaf20bfc1bd060a 0x1a5c36081f7007a) (w 0x6f4182817f0da6 0x9160de852482ff 0x1b061b2835b1231 0x2d461a384a516a1)) (q (w 0x2bc0e58b6706ba 0x1c05b824d0166 0x2cd260ec4bf0ad2 0x43c15c8b358286) (w 0x76c5678ab912e6 0x174440a862903ba 0x25341ee85ad0812 0xd0c4c283770652))) (q (q (w 0x1ff460e800b068a 0x1540dc8813097e 0x2a4a6c1cf046a 0x280c48e834307ca) (w 0x12fc02a894d0b6a 0xf941bd800a929b 0x1a7e34f81f8983b 0xd0c60e85570dc1)) (q (w 0x15a44a68539064a 0x2bc5a84c1f897e 0x14625a8c0070166 0x2c1a28aeb06ce) (w 0x280c1bd83dd16a2 0x25341c88c1f0652 0x25362aa84bf0ad2 0xfa25a8c1df1705))))) (q (q (q (q (w 0x12fc2b48343183a 0x24745a8839087d3 0x15a41f48b518652 0xfa64a685cf097e) (w 0xac5c1c24d0015 0x2d42015c4ef16ce 0x12fc4a685cf0ad2 0x182c23b8b3496a3)) (q (w 0x7ac0f487770c12 0x14e431586570a82 0xac60181cb101e 0x2ac3fe84bf0ad2) (w 0x261400589490166 0x2d44288833f0686 0x12fc2db83e90b6a 0xc82015c815129a))) (q (q (w 0x26d2015c02b097e 0xc862e6855712b2 0xac0e88569155d 0xae25f894d0642) (w 0x2dc190c6ef0015 0x176c288891c8687 0x7441a185af1406 0x17fc0e781df1702)) (q (w 0x246425f856909ea 0x9345c943438056 0xc8627a8321000e 0x73c0e881cb1732) (w 0xfa601584bf0ad2 0x200a377cc130b1d 0x7d434b874f1792 0x2ec4048878f042a)))) (q (q (w 0x18c41b183690016 0x1bbc407851907d2 0xd0c40a85cd1026 0x1fe419085af0b6a) (w 0x7640ee81cb039e 0x13dc0dc81d103be 0x12fc2b484f50306 0x2f7c0e8c02b1232)) (w 0x9421a1c569097e 0x1f4c19b157a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(21,1094503917571072030),(22,9187577560622870315190),(28,8597119583838369095820),(36,792727552393306248),(41,11677712430),(48,106115422945456),(51,8966117537701804040345),(84,990895282651816076),(92,63475173277808086433841299),(121,102265051004955),(124,111838108835827811588161620),(156,8966153550553824026798),(180,85771571175454),(181,85768416772113),(184,83569393803294),(185,4362321937),(191,11693284386781341629056450419557270302328657141794),(192,1819509228529057826),(201,1139541563380875469),(202,10847144907794660253702),(203,10847144912192706764806),(209,1080966175620202523),(214,139103993299101),(219,127243279689435022388150280),(224,13355924648406880313355),(225,8929070911221921112234),(226,1342130966965346314),(232,1094503917570842654),(268,864786795631353905),(270,277328793864097632645758074896),(290,13355929156955920621615),(291,11289920815357093109778),(295,1094478076094660755),(309,12027736546106740891654),(330,38690090763120168722120729),(333,15772475614),(352,9335174031210683580598),(362,1134992872366907451),(366,123617277192009961460531234),(393,1089974476467519658),(400,4929214862969860656911178416898186),(407,792719855811936392),(411,1058466872805515403),(413,12027664488512367419398),(414,1373652865419378722),(417,1139544312159985694),(420,8486502191231237513350),(426,139104597450940),(427,1071983720074649671),(435,132506923581610),(437,7969930299079226622057),(441,1486230763086635018),(442,1486246156249423882),(456,1071985919098724522),(457,7674768884196946591880),(461,4722789854223926706218),(464,1949911),(484,114912589840528),(487,9187564044322335940742),(489,1522263958689046546),(490,1522279351851835410),(491,133056947904739),(493,999917329071677587),(500,71637525822311354049290386),(521,76473745663681218024734920),(526,138554908754137),(530,1094505567107211466),(556,1139543212648366288),(561,16107405424),(573,139104597401788),(577,247617025508219547944967749660),(578,307039356319737415769300418588),(579,139104597410005),(584,139103053611165),(586,1085498367852282001),(590,95),(593,132504104665233),(595,103366736668787293322403865),(604,194620672491619),(605,194621209362531),(606,194621209395299),(625,616566079210716153310124294297),(627,1049448126262599814),(643,13282160193960348811304),(644,13282196222757367775272),(645,13282196226605859799080),(650,9298280542513844240568),(651,9150670557826466250928),(654,1139547610761756872),(661,999910181373714586),(662,38690238337060664039063594),(663,9664061455),(664,8929224051753341321418),(666,869297544366366874),(676,1783487032405606476),(677,307042076882518961542083969090),(678,1639378441600868428),(682,133606435250378),(684,134156727894231),(685,9298280542513307263160),(704,1612413468148555814),(705,9335174031760506552529),(706,20771641895413477735266988153133924386),(708,114852675792889122835365948),(717,93696068076206599713513494),(723,106393626163482031922282576),(735,1139540462862344349),(739,13724918087124272185396),(740,13724936101522781667380),(741,13724936103172250435636),(746,1117027414004564156),(752,1071983720075436198),(758,614091710584599346372348018886),(760,116009685147786),(762,105557411618831),(776,103366643826845),(777,1103514964445528253),(785,28992077918),(798,14351864145614343323654),(799,123616834470152191827386402),(800,14499438098204019736582),(801,14647012050793696149510),(802,1747451634491129890),(803,282280554242613596177530372114),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665910306),(807,3449143),(808,1616823056242884630),(809,3514655),(810,3547451),(811,27717009502),(814,3350799),(817,3318039),(818,3186971),(821,3318043),(822,2580767),(823,2547999),(824,1121530462063755417),(825,3547423),(827,3318049),(828,1769969632627982370),(829,1787984031137464354),(830,1805998429646946338),(831,14499591248083033849922),(832,3187043),(833,1139547611231617208),(834,3186983),(836,13208413748962376736809),(838,3187015),(839,1346631267655155746),(840,827043686533885356516693344326),(842,1121502422705242265),(846,20335034462),(847,1508732266602610702),(848,3547439),(850,136902151209143),(852,34458075451054643992657938),(853,14315123807345938333762),(855,3088695),(857,1400645325454360590),(860,3547447),(864,1094503917571219657),(865,18136064235225958058344462),(867,14942313105852063088706),(869,1630361895557636173),(871,3350845),(872,11806479192865622130736),(874,3547457),(875,1058467972988420301),(876,8892402629995448893585),(877,14647165200672710262850),(878,911162559152462534475478999119),(879,3318099),(880,9298276039463033012434),(881,15052993570294320398402),(882,4722762847470307696671),(884,122408203798455938494070850),(885,2434178864865468816033824912195636),(887,9335137999664952246302),(889,100949475365906288218857546),(891,139104597016753),(892,3514703),(897,3187027),(899,837771247530205330),(901,1071960626975596710),(902,3449175),(904,3514711),(906,106393183441624262893076568),(907,8523395679932774531207),(908,8892402621749313249456),(910,3121505),(911,13023977843319485694008),(912,4722888963654916227154),(913,8929066404872709161106),(914,34714767393885933500583382057903757640672481845282),(917,4722789854223926706202),(918,38689906390266022139248722),(919,846779545692643467),(923,12953550993),(924,1071985919097937995),(926,3383659),(927,3416427),(928,3481963),(931,1139541563380826314),(932,277331515939669829996165791810),(934,2454431560583631633390943951290402),(936,14020628948305098670140),(937,3088753),(938,3481969),(939,777500098112332844916797833275),(940,12618523288958145331287),(942,3039535),(943,3449203),(945,122105197422657604107534370),(948,1950091627960025114),(950,13872496542763753201752),(951,12550815898),(952,1121529913046376658),(953,14161502355),(954,38690238337060664039112752),(956,25569525854),(957,4722929496601989464156),(958,28455207006),(959,98416425255046),(960,12953518237),(961,1085498367919587517),(962,1121530461929537689),(963,16175161566),(964,38690238422652149052342320),(969,1121529913046393045),(987,134156727894229),(1004,616566985868164856487181926553),(1035,1094496770006950035),(1048,846779546028163211),(1049,100062068219958),(1052,6715407572583371096198),(1055,74962256325246109492125894),(1056,1360181098931675150),(1057,8966189605742276329642),(1058,114852675792881974466011165),(1059,1071953480082636843),(1061,20771641885508748347590385332159676450),(1150,1094496769738989766),(1151,783705507583754289),(1152,1639378441399517260),(1153,12322934001327489499206),(1154,196819561537603),(1155,196819561537571),(1156,14832836817),(1157,15200693644017212915800),(1158,16174817468),(1159,2941231),(1160,1117019159009239136),(1161,1117019161626460249),(1162,1117024659184681049),(1163,3449209),(1164,1094503917638443206),(1165,119311441690777),(1167,9187564047075276284112),(1168,4722911482202540408888),(1169,1080943081916342302),(1170,3481959),(1171,1914086473058533414),(1172,25301090398),(1173,100617260548153),(1174,119311240405195),(1175,3023183),(1176,24764219486),(1177,11142297321521979711530),(1178,828762948495417479),(1179,2596457948433337526999429979430926),(1180,1094478076094898346),(1181,28723642462),(1182,101167351095319),(1183,8191322754810400415879),(1184,11142315338119512449038),(1185,91280762051611474205589518),(1186,91280762353385084899541006),(1187,9664208927),(1188,1094477525801844870),(1189,11437526296992653131814),(1191,14020088512500382261301),(1192,13577348635934796931113),(1193,999917328803635350),(1194,101167352135815),(1195,309521583996834513706558095408),(1196,16980541611),(1197,930969599633468180381940777009),(1198,8781695141208057634991),(1199,1121523864993988761),(1200,1139547611231568050),(1201,851266649557827642),(1202,851266649557827614),(1203,3514721),(1204,3481935),(1205,38689426680333516856221710),(1206,93693927983656080322551830),(1207,990910129078771846),(1208,10537361542),(1209,3416379),(1210,851266649558089786),(1211,138547122929729),(1212,12953559224),(1213,1581240),(1214,247613398103517356856889901090),(1215,28186771550),(1216,16980345025),(1217,3481903),(1219,116560246309013),(1220,9335169527061703000269),(1221,2810167),(1222,133605092835482),(1223,4722789847626051534862),(1224,1071953480082636939),(1225,12953551023),(1226,16980123823),(1227,1040432131183337622),(1228,16980353224),(1229,999914579554689163),(1230,3416445),(1231,1116998272918749241),(1232,1409681662438342690),(1233,7121294494496553648182),(1234,16980123824),(1235,103366643761291),(1236,106115422945458),(1237,103366643826827),(1238,999917878961684627),(1239,11437373169657520111641),(1240,18136064262251954405949466),(1241,1139547611231699122),(1242,1094504467595583658),(1243,3383631),(1244,1139547611231748312),(1245,16644055165),(1246,16644055070),(1247,16644964481),(1248,16644571265),(1249,106111194365998),(1250,16980517057),(1251,1425454),(1252,8781690611216728539278),(1253,13208413754460270542886),(1254,1089999759597133854),(1255,1053905541636317280),(1256,923324245609709708),(1257,9150670558927857172656),(1258,1035930179346415643),(1259,4722789869618968805446),(1260,842274297670213779),(1261,101167351095335),(1262,130857655943357),(1263,94905289007684416478355482),(1264,52779712389135),(1265,316946806196426584322304425998),(1266,1085498367650144305),(1267,8191327264458348740758),(1268,15200693644016407478328),(1269,2028448957264014187361744988487686),(1270,247607957051741242705001398278),(1271,2170465435547780508135207559380998),(1272,13873000952519625441336),(1273,1625854444552126498),(1274,13872496542762679066649),(1275,1135043453391888414),(1276,3416435),(1277,11142315338119445266446),(1278,13651153631026661179442),(1279,7505387898412310108050120418091106),(1280,9150422825756194070571),(1281,133605831123122),(1282,13208332681418425950255),(1283,2596457948433337581042625440620570),(1284,114852675792886373586575389),(1285,6272586602632224104499),(1286,1071985919098216587),(1287,9335137999664885547178),(1288,1666466560019808306),(1289,100949475338883040650280974),(1290,846853145309238579751365017670),(1291,139104597278781),(1292,139102985822269),(1293,1139544862318485724),(1294,864757652734271518),(1295,21140340830),(1296,136355885498585),(1297,34714232180086052712446159812967899255549509206050),(1298,1526775252749975586),(1299,8855491064220957352039),(1300,32644945066126123295129626),(1301,11585073225236054728730),(1302,2974007),(1303,1103514963975757970),(1304,139102986403949),(1305,8781442908838840983698),(1306,1085497268072218825),(1307,911181902076256833534287421487),(1308,131947905556497),(1309,16175128798),(1310,1612416766616289350),(1311,3187019),(1312,842273746773524627),(1313,1080943079768596527),(1314,114852675792884724251983932),(1315,24361566302),(1316,111225898334040836727767088),(1317,3449191),(1318,34458075451054643992657947),(1319,121510599164104),(1320,67963555842068352477073370509482319890),(1321,1053964373361049804),(1322,9187564043226112720977),(1323,113643749955257344492765209),(1324,8634112159971199967296),(1325,1139543212446843073),(1326,136903694680169),(1327,8781496958631842013354),(1328,1914056233065988110),(1329,8486326530506415587462),(1330,12953518129),(1331,16040878255),(1332,2028404386284037923460473700827142),(1333,16616688732438838669019729055048810506),(1334,869281050081263755),(1335,1116998823077920920),(1336,134156726853683),(1337,1094477526070509718),(1338,136905573728361),(1339,1094477526070542490),(1340,106115422830746),(1341,123615100291544634567647238),(1342,117269494144196338226946082),(1343,138551351058529),(1344,1950088878576943126),(1345,1094496769738989718),(1346,75264155639668451246006425),(1347,1094498969164882074),(1348,122059885224090),(1349,1094498968359362743),(1350,38690238458685344117882936),(1351,1071983718934585510),(1352,1071985917487824995),(1353,139104597278909),(1354,1085498367852429517),(1355,13356005721448725102666),(1356,9187564047074940551344),(1357,9187564043226112983216),(1358,122105197422654854925770786),(1359,1085498363892015185),(1360,132506654998729),(1361,85768417058846),(1362,702645114417438744),(1363,13872784779737511657560),(1364,103366643761309),(1365,1062978719843696715),(1366,75264598474128305788985553),(1367,1071985919098437771),(1368,12323366345242449625158),(1369,13577312604388730871887),(1370,100067437764751),(1371,106115422945437),(1372,4722789853673566847002),(1373,9187573055923462799573),(1374,130307900006575),(1375,15200693646216236204092),(1376,61057026490673648194666635),(1377,8781492448984833540251),(1378,15089887045796080451618),(1379,139101174431901),(1380,1085498367919128657),(1381,8486502191785355919560),(1382,4722789852024635015190),(1383,27918336094),(1384,129205234262170),(1385,999917878962176135),(1386,129205569806490),(1387,8781442908838572466311),(1388,11437373169657520209951),(1389,1094503917571219669),(1390,111225898279994891749154864),(1391,1035929081647349934),(1392,12953452701),(1393,1085498363825438862),(1394,13208413754460270772294),(1395,16980541660),(1396,71939646596776410226426055),(1397,8781695141208057888968),(1398,130853629116558),(1399,1121530463808970968),(1400,1121502422369616022),(1401,122060556288147),(1402,111225898334040836526440525),(1403,1085498363892047953),(1404,1071986469457453099),(1405,9298276039462093471922),(1406,111225898334040836526432333),(1407,1139547611231781064),(1408,75264635322574957228515506),(1409,136905372786896),(1410,12953297041),(1411,1666447872617250931),(1412,122060555894867),(1413,122060555313179),(1414,12953452605),(1415,12953550905),(1416,8966176092743431536844),(1417,1139544860908806301),(1418,130857656139978),(1419,8634076146573316931722),(1420,940873120095347690419899826265),(1421,9039481123396746149944),(1422,1139547061408858300),(1423,13318999627365622546498),(1424,13318846477486608433158),(1425,277330306866276256178634031138),(1426,1094477526137757862),(1427,1414224295265525810),(1428,103366643761299),(1429,968358042658816138),(1430,20771479616325677961960456857401491490),(1431,12953542832),(1432,16174817467),(1433,4612194984016132948048),(1435,1139532765609918618),(1436,14832697501),(1437,136902151110809),(1438,75264524673637914204881096),(1439,1085498367852478640),(1440,136903694680181),(1441,13651113095330338922551),(1442,106115490046105),(1443,12953550897),(1444,8191322758105713991815),(1445,1490746455731011618),(1446,1117025214578606255),(1447,1085498367919390909),(1449,130857656139851),(1450,38689795628729639025442895),(1451,7627077366491404415415201427030088),(1452,454634856505791655805331191643960242651202),(1453,1139540461520126109),(1454,6899906535768877908119),(1455,8966135548799832473746),(1456,931042135440921994812029796393),(1457,2434149150677748508063339809095720),(1458,114852675792886373922201692),(1459,8781695141208057626798),(1460,8929061901822569136274),(1461,132504104698001),(1462,133605831139506),(1463,111838699131638170830815282),(1464,14020520861914041778236),(1465,8781695141208057913558),(1466,103367400751573946060759059),(1467,1085498367919333552),(1468,8966135551548611543186),(1469,136903762043084),(1470,73146911988719982226849931),(1471,1121528814004502732),(1473,1094475326778589318),(1474,1040432681274695830),(1475,136903761952921),(1476,871548477895258300936702566480),(1477,1085498367650693291),(1478,136902150955161),(1479,3813882065134348635331333489214382666066444322),(1480,1094503914685292727),(1481,71939609680754869359984774),(1482,1121523865061171353),(1483,1053944573828915243),(1484,133605830836371),(1485,2089335797133173826437219128328202),(1486,1878064824006098994),(1487,1085497268139327633),(1488,1085495067505434769),(1489,1950085030084952102),(1490,11437499272096421175334),(1491,29922832677008415867879430),(1492,1040432681274515591),(1493,1094478076094898330),(1494,132504104689848),(1495,1630414672719790122),(1496,1071983720074961031),(1497,13577853047339735679024),(1498,8523395679932774949014),(1499,1139532765072695450),(1500,599230082293228958457462407307),(1501,1072111691360620170398830813226),(1502,1089992620221554834),(1503,1035927976296177703),(1504,11585118260682304167978),(1505,114852675792886373922201660),(1506,13651113095330943262770),(1507,100949106390486919353589774),(1508,111225898279992691517685777),(1509,131957033582809),(1510,103366625961301253300871199),(1511,12886081600),(1512,1135043461848514738),(1513,1085464278964977830),(1514,71939609680763666593792134),(1515,8486466149785069477952),(1516,1071983720075149383),(1517,7969898747490334834823),(1518,1139547061341700271),(1520,139103993348271),(1521,9335137999664885596336),(1522,224308023312483),(1523,34458149445222360280268834),(1524,1053964372689502346),(1525,1058473471284658342),(1526,8929278042715825545322),(1527,16175194339),(1528,1139547611231781052),(1529,819711762869313590),(1530,8781708649256550097071),(1531,1053911039865626654),(1532,8781690634856295686279),(1533,96217066512527),(1534,1071953480082710663),(1535,67404403669590202182320266),(1536,139104060244156),(1537,132506923581615),(1538,1121530463741853880),(1539,1058467972987986059),(1540,3383424),(1541,111225898316026438285582384),(1542,7969898747490334834833),(1543,1139516821147680944),(1544,1121528814205984944),(1546,105563317608478),(1547,83569393516561),(1548,1085484072456257681),(1549,999920077649698973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3c297821513c5 0x13dc1908a0d0122 0xac27a81831232 0x12fc0e885390a82) (w 0x1a3a190c7f90ad2 0xfc0e2828d0526 0x1ae40fa81f904de 0x8542bd875b0d42)) (q (w 0x2e4c5d880910f1e 0xc84157824b0ff6 0x16bc11a83e90ff2 0xc941b183690bb6) (w 0x20243fb88130a32 0x13d40c184f70a36 0x18ac2a0802b1232 0x7ac0f28815101e))) (q (q (w 0x12fc0e885390686 0x173c3db40918ad2 0x246404885110652 0x15a40e883910056) (w 0x12fc0e88367097e 0x12fc0e883668123 0xc942e785ec8643 0x144419443438ad2)) (q (w 0x16b42ab83430dc2 0x14e40158919016e 0x12fc2b481d10722 0x176a048c3210122) (w 0x280c19485110aae 0x14e41c880910b5e 0x12fc015891903a2 0x17f4409402b8ad2)))) (q (q (q (w 0x23ea048c42f086e 0x7464dd88d30c66 0xc8653f89771109 0xd0e24882f90c41) (w 0xfa625b89270ef9 0x1f122f6c3630a31 0x2342310c437087a 0x1a5e31087d10872)) (q (w 0x1d6e45b84450f85 0x16a62d480b704ad 0x1a5e34b875b1185 0x2b2a3dbc74f0af1) (w 0x80a48ec42306ba 0x2bc12b4927809a 0x189a4a6c28504fe 0x8dc56649778ad6))) (q (q (w 0x249c1034985851a 0xe9457c880c924f 0x14bc1db894503ee 0x12743fc878f1006) (w 0x278e01588109377 0x1df2506c56d0c4d 0xcb45b14a7f92d2 0x2ada565c4c9062a)) (q (w 0x5cc3c74af9854e 0x24a43b64173928e 0x11dc518857c928f 0xed432b8b550e9e) (w 0x2d4659c8144966b 0x42a5b1c3b710a5 0x58442b4b818186 0x10143094bdf8ff6))))) (q (q (q (q (w 0x23f625288fc8c27 0x247a54ac5631529 0x5cc5e7491f8aca 0x1886310875a979f) (w 0x2e82243c5d1090d 0x18ac524475b8786 0x162631485889493 0x2f32522c62b1489)) (q (w 0x158c5f14ba18942 0x2e2624c8b88979b 0x2e9a250c4a116e9 0x13343754b7582fa) (w 0x1b7631b86dc8dd7 0x2b2a503c62b140d 0x18c44a34acb8666 0x2a363148a8c928f))) (q (q (w 0x2d825aac63716a9 0x11245424b618c62 0x2cb62658b2c950b 0x1612425c4c91095) (w 0x18dc51b45858996 0x2e6e0bb8b9a946f 0x2cd23a6c4c90e99 0x18b45c44b358936)) (q (w 0x2bf63158afc9713 0x284a253c499094d 0x245be4a138936 0x126e24d8b5496fb) (w 0x24da296c62f0a59 0x18dc59a49378c56 0xedc03683a6966b 0x1fd224cc4990666)))) (q (q (q (w 0x2d225aac8d302ae 0x6645b44b498042 0x14003812c96d3 0x27262b689c8825b) (w 0x246648c84bf15d1 0x80a574c4b709b5 0xccc26e4ba783be 0x304e39484bc97c7)) (q (w 0x307612b80070349 0x200a60fc0210509 0x7240054c218666 0x1445194c23849a) (w 0x13bc2f08518984b 0x19e435d829c984f 0x30ae1da88029853 0x23ea616c2890621))) (q (q (w 0x26d2617c8e709f2 0x27cc2844c3183b2 0x1e841dc88a68a13 0x238c27c88f693e7) (w 0x30d611088889867 0x23125eacbd509e9 0x1bba61bc8c10b72 0x108422b46ef8aba)) (q (w 0x115e07482808843 0x187261cc24b17a1 0x11fc4034c3b8aba 0x15742ea8354987b) (w 0x30fe0ef82c68bab 0x1762620c22100c1 0x16e44784c4387f6 0x13e42f34c4591ea)))))) (q (q (q (q (q (w 0x86e19e821a988f 0x2b4a19ec2e91551 0x129442a4aa987be 0x3126093847095a7) (w 0x106a625c2e70619 0x197c06e4c4d8e22 0xbb4165465f8c82 0x159c1158204989f)) (q (w 0x14ec1eb853c98a3 0xba408f82c487af 0x314e05682ce858b 0x92c59280270501) (w 0x315631f86e2804f 0x109c216835b149d 0x293e072810886b7 0x17f260fc023183d))) (q (q (w 0x176262bc36306c2 0x66410445d98496 0x316e0f28b1c98b3 0x9fa62ec2150f1d) (w 0x1de42c44c5f8336 0x318e24e8c618c52 0x20325c7c333171d 0x17f2632c8110056)) (q (w 0x1792633c5f7083a 0x18a4596884b0876 0x31ae11f827098d3 0x15602880551319) (w 0x214a594c1c71651 0x7e2636c8ab031a 0x14345b34c6f921e 0x16843ae81f498e3)))) (q (q (q (w 0x31ce35089408ebb 0x28a263ac5cd0bed 0xf0c1944a29837a 0x914516826e98ef) (w 0x28b611f84b7031a 0xb1a63cc56516cd 0xfbc58f4c7b85d6 0xd3c0d9850b070a)) (q (w 0x137c29485a50b42 0x6f451681f509b6 0x1d044928983096e 0x9bc35889f90d6a) (w 0x283a358c18d047e 0x143463c4a2d8ac6 0x36406487c2963f 0x1ee406588548193))) (q (q (w 0x5743d040c98192 0x6345d240cb82b2 0x15041b685268f73 0x31fe11a8ade98fb) (w 0x188a5d1cba30c45 0x28c2d24c8198e6 0x32162b284ee9907 0xf7c544835b08dd)) (q (w 0xd9447e435b894a 0xd8447e435d86ba 0x18ac3be436186b2 0xccc03d83a89513) (w 0x322606c8272990f 0x7e40fa803f13d9 0x323614483089917 0xb444bf864f04de))))) (q (q (q (q (w 0x32460aa8806991f 0x252c26d85b714e1 0x245c3278a4b0bce 0x201c03d88a694e3) (w 0x137c1b68a909927 0x9d264ac333190e 0x326604d8c97847a 0x13340d582610301)) (q (w 0x327624e893a9937 0x22da64fc4a5116d 0x3286252880701b2 0x2e92651c18503f1) (w 0x1dac35c85e709a6 0x2232652c6570c46 0x1dd210cca430432 0x150c12247758c5e))) (q (q (w 0x329e113830e9487 0x32a617381cd1271 0x1e22655c24b0b61 0x179a656c62b0772) (w 0x58c40249299252 0x1b1a657c883116e 0xeec57a4cb188f2 0x32ce01f81c495eb)) (q (w 0x32d623e84790dc5 0x32ce0fa8cb303f1 0x2532658c47d1961 0x1c9c25d4cb78b2a) (w 0x7dc00981969973 0x5c0ca401383ea 0x15ec1dd8900802f 0x2c6425949018afe)))) (q (q (q (w 0xa4c146864c9633 0xdb450988a49977 0x13d40148bd4997b 0x330603d88a4997f) (w 0x330e32286850025 0x33164608c371685 0xd1a663c1d70409 0x33262f084f51762)) (q (w 0x2012665c7410a49 0x1ce45094ccd82c2 0x28941e94ab39566 0x333e08c863c944b) (w 0x14b2668c50d0bed 0x19ec2a44cd3893a 0x335627b8c848a93 0x335e2a18ccb1511))) (q (q (w 0x334a3b4c7690c45 0x60c13a4cd98372 0x33762b3862699b7 0x1f9466fc22115c1) (w 0x19b40a74ce182ae 0x22da672c2bd19c7 0x3386657880519c2 0x18f2673ca7b0dc5)) (q (w 0x2aec1944ce981aa 0x2a6c1e183c5170e 0x18745bb84909537 0x16dc4f84ceb8aba) (w 0x33b60f1813a93e3 0x24820d3c023034d 0xacc5664cef8d2e 0x33ce0d985e699e3))))))) (q (q (q (q (q (q (w 0x19122e5c3ef0b95 0x2c2c2d14cf58d0a 0x33de567872b13f2 0xaea67cc0650409) (w 0x12746774cfb8222 0x100e201814499df 0x311a67ec5cd0c35 0xeac48f4cff8c62)) (q (w 0x15043a84d018a82 0x1caa3a8c9b5005a 0x188c35c823d1932 0x1dd413381f49933) (w 0x14b431786230d42 0x1c9c25e86888a5b 0x340e31e86490c8a 0x16823a8c4bf0ea1))) (q (q (w 0x1ca40c084b90b82 0x61404d864b0c92 0x8fc5d28c6b0316 0x341e14989ec9a0b) (w 0x63445d84bf17a1 0x342615c81fb046a 0xadc0a780d51a05 0xa346834d03846e)) (q (w 0x340c13a826f01aa 0x24ec329818d1932 0x25fc52586230d72 0x12ac3074d038376) (w 0x26d41b68541074a 0x340c45d85691086 0x229403d8d090372 0x215441088b9112e)))) (q (q (q (w 0x24ec37c88c31076 0x1ddc31186550d42 0x22dc316849d0cae 0x340e28d8595118a) (w 0x7dc683c20b15c1 0x34266578ce11076 0x342e149818504dd 0x33c06a863d0c8a)) (q (w 0x6ec15a82b1029e 0x1f94452807b1a12 0x225c68182db05b2 0x20ec42a88211172) (w 0x24ec32988c319c2 0x127431186b90d42 0x21b446288b70c5a 0x30b661682729a07))) (q (q (w 0x7ec0c5818513d9 0x342608c88a500f6 0x22e444b82bd022e 0x22f40de8bc11042) (w 0x2d1c0fa4d0d918a 0x2ae25a3c2d1037a 0x2502687c117047a 0x18b431186a11a0e)) (q (w 0x2d1a688c2db0fca 0x1d431e8645030a 0x34346878d1100de 0x340c45e81bd1782) (w 0x215441088b9112e 0x1a846578ce11076 0x22dc31686230caa 0x2d1e436849d118a))))) (q (q (q (q (w 0x340e0fd814d04e9 0x340c0c5818516e9 0x2f046878ab90232 0x188c32a86b90d42) (w 0x33dc31285389a1b 0x318430584770a82 0x2dd267bc6570eee 0x9d414980cf01aa)) (q (w 0x188c35c818d194a 0x6145d24ca5847e 0x12e43948cbb0c9a 0x146c67b82d9194a) (w 0x188c35c88211172 0x34340dd81b9096a 0x22f2652c805047e 0x8fc6868ca5037a))) (q (q (w 0x2d1c4608c37198a 0x2154461897f0ebe 0x20144368ce11076 0x231445b862d093a) (w 0x22e444b8d08968f 0x9b40a74ca59042 0x2ae4452807b03f6 0x343c670883b194a)) (q (w 0x2f04350893b0ca6 0x215431686230caa 0x333a652c86d118a 0x338c15f4cc5822e) (w 0xc2417987e4999f 0x82c15388b702ae 0x1a840ae81f90f86 0x18b424e818d0c46)))) (q (q (q (w 0x1d4445d8cc1116e 0x6f445e81b910aa 0x18b424e86570eee 0x82c6514ce3916e) (w 0xa9c31e83090c8a 0x53c3e180cf01aa 0x208445c889702ba 0xb4416c82b51982)) (q (w 0x194c3508ce301ab 0x32bc42a893b0c46 0x32940dd88c50c5a 0x20ec436849d116e) (w 0x331432247c399c2 0x340c0c581851947 0x1ae43508ab91782 0x7e2652c6230caa))) (q (q (w 0x4443f286a11a0e 0x201431186551456 0x1ca464d8b6e99c7 0x62c6828a7b0c92) (w 0x45c6608ce3031a 0x188c32a86b91456 0x6f40dd897f0ebe 0x2014316823f194a)) (q (w 0x35444b88b91042 0x194c3508ca50376 0x230411f893b0c46 0x22dc3168b470f86) (w 0x208445c8897093a 0x2314670883b10aa 0x3564028caf10da 0x136a067c0cf19d1)))))) (q (q (q (q (q (w 0x61453447c3897a 0x2dbe0dd8b478316 0x16121cdc1bd0735 0x304c3444cc1841e) (w 0x1a2611e8a690c96 0x26cc45e82350735 0x13dc26d84b50582 0x292c0c685cd0bee)) (q (w 0x22fa609c85512fe 0x172c2d24ce3979a 0x1d9c25c85cb8b42 0x1914326868119d3) (w 0x341625f82c099ef 0x29a4683c0731149 0x16bc4f884ee9a13 0xf4a4f8c569097e))) (q (q (w 0x16942dd8d0d813e 0x1b7c56789f90b42 0x149c2478a309a1f 0x5344024a31808a) (w 0x1f9408888049a23 0xa2418482f71a27 0x7ec1058d1104e6 0x63468ac2bd03ea)) (q (w 0x13dc27c8ce29a2f 0x640fc84dd0416 0x82c5e640198022 0x13e400a88bf03f2) (w 0x12f426d84df09ee 0x641398cbb0e52 0x22f468b81bb0d12 0x63441088b9112e)))) (q (q (q (w 0x338e0de8d148d13 0x6ec146801913d9 0xae4685826f04ea 0x63441088b9112e) (w 0x6411f86888033 0x1ae45258ce3117a 0x25fc64c89730d42 0x660c68acf0c46)) (q (w 0x34540dc85571369 0x25cc3508ce3117a 0x22ec31186b9159e 0x2012344c6330032) (w 0xa3432289ed819e 0xbdc5188a6899c7 0x27c415e88bd1a26 0x225c11a826716de))) (q (q (w 0x60c45d88211172 0x22fa689c1850316 0x283c2a084f70af6 0x15a425f89b509de) (w 0x22f40dc81f11a2b 0x60c689839b0572 0x25cc00c88bb0d12 0x25fc48b8acf0e7e)) (q (w 0x1a2631986570e9e 0x225c5d28ce304e9 0x8fc68588211172 0x12e42de85a099c7) (w 0x2012689c7270302 0x62c6898649022e 0xae468581bb19c6 0x230411f8a2b0736))))) (q (q (q (q (w 0x25cc4fc86b90d12 0x225c00c8acf0c46 0x215443688211172 0x127406a8ce11076) (w 0x22dc4618633195e 0x22fc1178bcc8033 0x2012344c4f709f2 0x53c4024ce380ea)) (q (w 0x346653d88049a2f 0x29a268dc20b03f1 0x225c1398d070022 0x20ea68ec8211172) (w 0x225c0fd8d0919c6 0x215443688211172 0x1302671cce11076 0x8d45f889b30aae))) (q (q (w 0x304c144826f05ea 0x188c35c818d099e 0x18541854c1390aa 0xf5c29f862508e2) (w 0x6e40fc820b197a 0x43c6888289117a 0x2e941cd82b904ea 0x2304261823f1456)) (q (w 0x25cc35086b91826 0x24ec56786230df2 0x18dc42a84cf031a 0x2fc230ac9c5117e) (w 0x12d417a82450a82 0x304e05b82509457 0x1d045158d098b5a 0x173411a82b90d8a)))) (q (q (q (w 0x35468288bd037a 0x347e670883b10da 0x347c4d98a471455 0x22fc31b8d05117a) (w 0x32bc30a88bb138a 0x20ec06a849d116e 0x291e00c886d19c2 0x169413083ef1449)) (q (w 0x32f429f84b50b42 0x9d468881f9041e 0x208445c8ba51932 0x27e449d86f90e56) (w 0x22f431186b90d42 0x25cc15c81b90736 0x289611f8637159e 0x16dc23dc2f508f5))) (q (q (w 0x32f645e84b50b42 0x14e427785411765 0x28940c181f1197a 0x22f415c85690372) (w 0xe6c4b989f90e9e 0x230411f8acf0cae 0x21b430a88bb148e 0x338441d849d10aa)) (q (w 0x644e288bf0c6e 0x6645b8caf01aa 0x185603a806f0c91 0x225c1498181100a) (w 0x1722512c8211172 0x179c2f58765087e 0x347468381b30c92 0x7d451282730022)))))))) (q (q (q (q (q (q (q (w 0x8dc11e82b103f6 0x16542ff8821112e 0x245c45b88c30c66 0x1a243e14765831a) (w 0x7ea344c5950a36 0x6f4523cab91a22 0x32ec3948689117a 0x292c3b2826f04ea)) (q (w 0x188c4bf86a10d72 0x208445c88c30c66 0x1a260c688b7093a 0x13043b2cd091365) (w 0x1a242e68bf10aae 0xb4465780d510da 0x20ec42a84cf0032 0x1a84523468999c2))) (q (q (w 0x6ec4f64a478c46 0x342c1468645148e 0x1ae45d289ed84ea 0x225c46186330c46) (w 0x2ece11f88211172 0xef43a2868d0675 0x13742bf8901076a 0x31414f433b8c6e)) (q (w 0x13f433e8c8b0d7a 0x6340fc80110676 0x82c64740c584be 0x9d452381bd018a) (w 0x1ae4525874f174a 0x188c4bf86570d42 0x17744e288bf0c6e 0x1a24460823f1766)))) (q (q (q (w 0x208445c8897031a 0x338441d885510da 0x22dc24e80d50bfe 0x31600c8caf05fa) (w 0x16dc2f381b319c5 0x25fc48b84bf0b5e 0x338441d81f5046a 0x33ca19dc6230d42)) (q (w 0x10430c8a690b6e 0x1a2612285290a82 0x198c30a89f501bd 0x12ec2d787270b6e) (w 0xcec45e8689096a 0x7d451282730022 0x8dc11e82b103f6 0x208445c8897046a))) (q (q (w 0x1ae4567873f05a2 0x188c350897f122e 0x2ecc46088c30c66 0x22dc00c80c51176) (w 0x2154670883b093a 0x9ba19dc0d510da 0x22e444b833b13da 0x338441d88551042)) (q (w 0x230c31986230d72 0xcee436849d116e 0x15344a085b712b5 0x15041c280410c32) (w 0x1d2c25d82450a52 0x29a4322864d0d02 0xac413389f1117a 0x22e444b8235046e))))) (q (q (q (q (w 0x22ec16885ff1042 0x16540c2818b0306 0xca42e8861a8563 0x12fc2f081931332) (w 0x15dc2a641938ad2 0x192c2db874b0bce 0x15041c280450c32 0x15362ff82450a52)) (q (w 0x45608a8a310fc9 0x25043258be50a99 0x225c1388d110136 0x153616881151042) (w 0x15de366811305c9 0xa34322867d0c7a 0x64c45e81150a9a 0x208445c88971572))) (q (q (w 0x22ec16882fd0bfe 0x1ae43508acf0e7e 0x16544bf89170c46 0x7c468a88bc8327) (w 0xac40c981b9037a 0x1a84567873f1176 0x1d3c4bf89170c46 0x6140c581830cae)) (q (w 0x193413189f48327 0x12e408c872901be 0x344c3318d0f0c92 0x208445c88970136) (w 0x25fc48b8acf13f2 0x37e319823f1572 0x169408985bb07a5 0x1b3425c82e50b42)))) (q (q (q (w 0x32ec33e86df0e52 0x37c67889851a26 0x17fc41088b90a36 0x2ae456789f905fa) (w 0xf4a06fc633047e 0x98c49085a3087e 0x192c31e87090c8a 0x22e444b8c6b0136)) (q (w 0x1ae456789f91042 0x26e11f86330c46 0xa24089c2d10619 0x22f408a809b0563) (w 0x1cfc1688ab901be 0x230411f8633159e 0x1ca42de864c8137 0x343c04f84b90b46))) (q (q (w 0x345c56789f91a26 0xad40f98d130c92 0x8fc04d81bd0376 0x62c0c281931182) (w 0x2b3c32989f90676 0x225c46186331276 0x215443688211172 0x127406a8ce11076)) (q (w 0x31400c8caf116e 0x26cc51588bc8137 0x8d411f88c11a0a 0x28ac3b240df90aa) (w 0x21b468285cd117a 0x32bc06a8ce11076 0x64e06288bb0136 0x1f219dc72919d1)))))) (q (q (q (q (q (w 0xefc3a28011019e 0x7e42bf8901076a 0x197432681b1036a 0x291c0de81bb0676) (w 0x225c137827504be 0x2b3c4fc88211172 0x1d3c31186b90d42 0x3221e9c6370cae)) (q (w 0x7dc10588050d2a 0x225c68c454d9a22 0x15dc5ba45bb9042 0xcec2e581150cfa) (w 0x33c412f85bb0ece 0x208445c8ab90a9a 0xb4417e85ff10aa 0x188c35089f90bba))) (q (q (w 0x22ec567873f01be 0x97c04f8c6a822b 0x168c25c87290c96 0x6ec67b82630b42) (w 0x62c0c28115037a 0x37c0c988c107a6 0x188c39f89f90d72 0x208445c8897159e)) (q (w 0x12742ff885510da 0x3142ee88bb0032 0x22fc31b8ce11076 0x32bc06a809b138a) (w 0x158c2c74019916e 0x31606488048137 0x13c206fc4b51421 0x14ea08acbeb098a)))) (q (q (q (w 0x2dfa0c9c1d903ca 0xcee2c785910abe 0xcec1e9c3c31831 0x15360de82b889e3) (w 0x1dfa2afc05d0125 0x2e1413f892717fa 0x31fc1cd45778336 0x172e4938bfe8b77)) (q (w 0x2e9a2e8cb771801 0x2f2c63a465d8306 0xd9424846638d06 0x19f63418c7519fa) (w 0x28d2344c0350211 0xfcc2e4468d878a 0x16421f9c5e70bd6 0x2d6a2e4c50f078a))) (q (q (w 0x11542fe468d8d1a 0x15fa34ac2a50a22 0x1af63a7842f14ba 0x32ba366c24d1731) (w 0xa443ed4745960a 0x42600e81088e97 0x313a397c1d30e5d 0x199c08e4765824e)) (q (w 0x77c165411d8c86 0x2a41dc1e91043 0x2d8c3ca48558256 0xc5418c841a9173) (w 0x256e1998a049203 0x11fc3ea49859496 0x7a40f08c1093db 0x27d61bb8b8693e3))))) (q (q (q (q (w 0x10240058031149d 0xa944ec85f90bb2 0xde1b48036940b 0x28e43ce83b50f51) (w 0xdb40dc8a909423 0xccc64381fb09be 0x10142ec4a25831a 0x28c631588cc9457)) (q (w 0x71c51ac2230409 0x291e03f82049473 0x102c06480cd0f65 0x29760e78366949f) (w 0x33442fe84010bb1 0x24c42bf44018a1a 0x263e0c6898e9523 0x70a5adc2ef187d))) (q (q (w 0xccc1f441c383be 0x13dc0484b63831a 0x208617788208123 0x208416581d90ba1) (w 0x30ea2e8c62505de 0x174422f8b7f85de 0x49c410861c8ba3 0x2b72410c48f05e2)) (q (w 0xdec29d4add8426 0x84c2fa4b858c4a 0x261e20489869733 0x220a5d9c3ad13d5) (w 0x4240d24bcb894a 0xa142288a85017a 0xe92084c2a501d2 0x31bc26e4a7f94fe)))) (q (q (q (w 0x63434f8bc697fb 0x84c377880e8d3f 0x2ae25ffc6250416 0xbe461d4c19837a) (w 0x133426485e49877 0x31be2a7861c987f 0x1d22420c8410595 0x2d6a63fc6090712)) (q (w 0x73c1894b5b8386 0x2d6c30e4c8b9a0a 0x8c42af4c8f99fa 0x2c018808c8abf) (w 0xb2c12781cd03b2 0x1072127c2ed00ba 0x33442fe84551232 0xb2a20ec50d0c4a))) (q (q (w 0x1740a04919839a 0x1740ec808c997b 0x307e0188c1f189e 0x338609581290015) (w 0xbb416581dd0275 0x33a6176891899c7 0x8c2608a8f012d 0x93c37083290062)) (q (w 0x76422d848d1292 0x2f405d8255039e 0x33a416482cb0282 0x1894176805d19c6) (w 0x10dc5464ce3824e 0x2ddc1e4858e99e3 0x341e217810a99e7 0x34263128231167d))))))) (q (q (q (q (q (q (w 0x17f2687c2f91979 0x2e1c688c3290a26 0x345e05e83289a2b 0x346624480bd0279) (w 0xda456f827d0215 0x17e42e983290d2a 0xda61528b870bfa 0xbe424985610c39)) (q (w 0xda433e894c9a3b 0x19f615282f91a3a 0x253268fc1210015 0x17f42fc83cf0b9e) (w 0xa9431284f108a6 0x348650088ec879f 0x10a252aca550749 0x42c2d4801d09ce))) (q (q (w 0x257c22b85f9050a 0xbe45f84429854a 0x114421444e78aae 0x6e4627442981d2) (w 0x188c35087e703ee 0x23240228a548b53 0x2840c5818d023a 0x84c5668c89119a)) (q (w 0x53c2d4820b0606 0x188c32986f90d72 0x49c453807b1276 0xabc44c882300a6) (w 0x3640aa87e711a2 0x123c64745a9916e 0x215c2d4832105e2 0x58c0aa87e711a2)))) (q (q (q (w 0x2956674800a8b53 0xa944ec8127183e 0x5540b987e70b52 0x2a2d4c16311a2) (w 0x12524d5c9ab12aa 0xbb416444958c4a 0x3640938acd046a 0x18d42ee8857133e)) (q (w 0x5543f388b70b52 0xc044204c8f82c6 0x10ec241484185a2 0x182c490838b07e2) (w 0x7dc2dc8c610606 0xb2c12581b9119e 0x1ddc44c88c70592 0x188c35088410cae))) (q (q (w 0x1ec46982ed0c6a 0x323c4538821024e 0x14c2d481550fce 0x9d22d4c163116e) (w 0x1d8c13946b38d66 0x8dc5b7814f0c2a 0x1cac32986b9047a 0x18bc49d86230ed2)) (q (w 0x62c651476385ae 0x1dd40fc828f0516 0x32245358acc9083 0x4644208303041a) (w 0x188c3b186a10d72 0x208c463832111a6 0x33da3b1c0d91132 0xa3c145875f0736))))) (q (q (q (q (w 0x2b344bf898f05fe 0x233411f86390426 0x177467e855d119e 0x18742ff8823118e) (w 0x322408c8b469083 0x2b3432986b9029e 0x27044cf893b0c46 0x36444c8823118e)) (q (w 0xbe44204a6b90ae 0x1f9c3b1848f14d6 0x1ec42b80d902aa 0x5042a08b708ec7) (w 0x1dfc4b88059170a 0x60c13f828501ca 0x25040fc81b91196 0x53a420c6a11776))) (q (q (w 0x24ec329872b127a 0x29ae3128c94927b 0x2d1e1528ba9079d 0xd4436d86ff0781) (w 0x106420d838107d6 0x23241998c87178e 0x82c10988cd168e 0x14c03d8899118e)) (q (w 0x1dfc0f48b8486a3 0x60c13f828501ca 0x1b6e42081b91196 0xd445dd894103f2) (w 0x1ec152893d028e 0x5cc0af88b70ec6 0x234c16b81550fce 0x1c4437c85a910de)))) (q (q (q (w 0x1ddc31186a11276 0x58c45383210cae 0xa2436d435180a6 0x1dd44a081f703f2) (w 0x1a8443788d305ae 0xc8432b87770c46 0x1bfe4ed81fa8db7 0x188c35081bd0736)) (q (w 0x1bfe37f82b89083 0x50409f805f1a2d 0x29ac46485c91672 0x232c37f81b903e2) (w 0x189449e810f1082 0x1a8449d86f900f6 0x1df449286230caa 0x154c46546ff8416))) (q (q (w 0x276e0dc81bd03da 0x60c09d80fb050d 0xae40fd810f046a 0x1bfc02e89db0ed2) (w 0x188c32a86a100f6 0x43c0a746ff8416 0xca42f58d190822 0xeac1e184f7074e)) (q (w 0x7a42c7858b16ee 0x84c46686ff00ba 0x234436d820b0606 0x194c37c876b06a2) (w 0x234c49d865705ae 0x1d8c03d86250642 0x22dc2d4886f114e 0x5543f3817300a6)))))) (q (q (q (q (q (w 0x6b4465435182c6 0x1f9c02983011282 0x1b6e31186a102aa 0xdec464884304ad) (w 0x394070877f1736 0x24f413f8285022e 0x232c0dc81bb0306 0x7dc0fc8289052e)) (q (w 0x231c31283051282 0x1a8436a886f1132 0xbe437f493d8c46 0x1b6c49e8213119a) (w 0x19f424789c111a2 0x229c3b1807b06a2 0x14c45b85a910de 0x58c0aa87e702e6))) (q (q (w 0x16a625a8bd886a3 0x1740e7855303d9 0x17e42ec84568db7 0x42622882a50212) (w 0xd4237fc23f0e55 0xed43c44351894a 0x24f65b987d88ec7 0x2ac42c849db8a1a)) (q (w 0x137c27b82310a42 0x63419984dd1746 0x24ec37c86251016 0x29ae406877d124a) (w 0x29ac558c2311535 0x29ae4068763101e 0x12d416584690a7d 0xccc5d184df0372)))) (q (q (q (w 0x29ac015880b031a 0x29ae3be89250c4a 0x2d8c40789db1015 0x189440684c50ec6) (w 0x276e40888051006 0x2a8c568c12715a1 0x18ec53589db16e3 0x14bc40287fb1006)) (q (w 0x93a4edc7fd102a 0x5b440887d5024e 0x204c1488437151a 0x1ff43fd88150a5e) (w 0x93e03289db100a 0x1ff416581271545 0x188c35081f70372 0xd443fc824f0c76))) (q (q (w 0x276e3128cc8849f 0xd44535c8211545 0x93e1a8824f0ffa 0xa1407281cd0015) (w 0xb2c0dc8ba30306 0x18ec0b687d5024e 0x202a5c2c2a513b2 0xa2460f89cd17aa)) (q (w 0x2a340c1852f0b42 0x13145d181f70b72 0x8d412581b91022 0x1d7c09382c90596) (w 0x1894311897f0d42 0x10dc0b687d50c76 0x20544028b851026 0x29ac0b687d515a2))))) (q (q (q (q (w 0x93c3fe83510ff2 0x2c6c30d424f86a2 0x115a568c4770952 0x4242fc8107130e) (w 0x4260748451054a 0x2ab2127c4a5049d 0x13c42c8858b08a6 0x63419984dd09ee)) (q (w 0x261e3128a9b1016 0x13145b18c711015 0x189440189871022 0x1e3c109880f0416) (w 0x20343be89250422 0x12ca4c3c7fb0c76 0x16441d58ce313da 0xa4421b85eb09ee))) (q (q (w 0x259c3b589871026 0x189440a893b0cae 0x84c407820b0c76 0x1fec40282110f1e) (w 0x17ac54f84b2930f 0x195c4b3876b15a2 0x261a54dc6251276 0x154436c498794d6)) (q (w 0xd445b846d98c4a 0x164465a871494d7 0x193440584f709fe 0x1dac2e2802b0bd6) (w 0x195c490881112ce 0x18ec3128a8d1276 0x20043fb820d0416 0x2054109880f1012)))) (q (q (q (w 0x261a015c813086e 0x1ff41a887f914d6 0x2f8a38ac351049e 0x70c1634987831a) (w 0x70e312858b03be 0xa44535c4370bd5 0x10dc54d4aad8c76 0x137a58dc63b0522)) (q (w 0x28f42fe4b718666 0x114c4e68333170b 0x92c20084f11016 0x27643be89ab124a) (w 0x10064028625054a 0x204427b8b8b1271 0x1dac1818a8d0bd6 0x100440984370cae))) (q (q (w 0x82c31d86251006 0x1e3c109880f100a 0x2812200c8150422 0x26ac5158a2f066e) (w 0xa945c389d90bf2 0xcdc181802a866f 0x1e3c2008b910db2 0x82c40287fd101e)) (q (w 0x41a19bc2110426 0x2e1c68a85f90812 0xcdc1274401854a 0x2ffc38a83510ff2) (w 0x129412783510ff2 0x5b417687d4849f 0x93c1a887fd06a2 0x22b42a188ae849f))))))))) (q (q (q (q (q (q (q (q (w 0x1c563a587f2866f 0x1dac2598a9f1559 0x189449d865712ce 0x126a3a5c4370c76) (w 0x1af61da86570d7a 0x5426e80910831 0xa2c322863d01b6 0x2e8c3ba81bb051e)) (q (w 0x202440087f7131e 0x1df4492893b0e22 0x18ec16b818d1932 0x114c05e8106802b) (w 0x1694051811a8123 0x204425c823f0dfe 0x19143a886810cca 0xa3c145880b101a))) (q (q (w 0x540dc81bb037a 0x20243fb852d0eea 0x195c3bb82d70ff6 0x5631d897f0ebe) (w 0x13c419280bd16a1 0x84c0b9880f00ba 0x14b631287750416 0x14b414483030029)) (q (w 0x14b60978815195e 0x502332c9871005 0x162c23b810f03d6 0x13dc3a581bd057a) (w 0xac556880f101a 0x19543b5820b0426 0xa4431186570eea 0x18ec312852d1026)))) (q (q (q (w 0x205416b87fb195e 0x8fc60c452d9546 0x343c408880d021e 0x5cc2478cfd035a) (w 0x6b655187fb0c76 0x15042f4875315b9 0x123c30d861d0b6e 0x10dc148863b1006)) (q (w 0x134c63c880a8e97 0x6f41228ba3096a 0x13dc2a0854f101a 0x1d042db8aad0c32) (w 0x195c3be89210ed6 0x10dc3fd82910c76 0x1d2e3fd874b101e 0x82c1098b1b101d))) (q (q (w 0x204c3fd8caf0e96 0x1fe429681ad1546 0x1f8a0d6c24f06a2 0x27d42fe452d82da) (w 0x15fc2a084f70a76 0x18ec31283b515ba 0x27d429d474b854a 0x183c2db85410bf2)) (q (w 0x2d023a8c6250c1a 0x15042a8860b170e 0x14ec2348cbc8aa3 0x203c3a884770aa2) (w 0x6e40de880d0e96 0xa943128bbb02e6 0x1d3c31182d71546 0x93c40a86570eee))))) (q (q (q (q (w 0x1d4631d83510ff2 0xf3a2ddc5bb1019 0x16ec36c840101ca 0x844407878f168e) (w 0x1d441e7c20b0426 0x18ec40a880305ae 0x93c15781ad054a 0x31a2200c3510ff2)) (q (w 0x126c56e8b890c02 0x16ee21b863b076a 0x12cc30783ad0a91 0x12ac19686908db3) (w 0x16ec36c847d1962 0x19140c08a3f1006 0xa5c14c8bbb037a 0x20043fb87750512))) (q (q (w 0x1be431184371012 0x1dac3a7893b12ce 0x205416b86570eee 0x29343b445bb8c76) (w 0x17140de839b0d23 0xac4908a8d101a 0x10dc2dd820d0606 0x202440a881305ae)) (q (w 0x1004015c2650c76 0x93c65783510ff2 0x19f45514401835a 0xbfc49045bb855e) (w 0x10dc247861b0b6e 0x1f5431d85bb1026 0x31bc40746d982da 0x20344018b35091e)))) (q (q (q (w 0xc141448bbb037a 0x10dc0b687d50db2 0x188c36a85bb1026 0xc0c54d46d98c76) (w 0x1b641058213101e 0x16ec40984370c76 0x93c65783510ff2 0x2dd20d6c401035a)) (q (w 0xa2400a440180f2 0x18ec31186d5060a 0x202c27b8664802b 0x84c40789f10b16) (w 0x18940f081e9002a 0xbec3be8925025e 0x18ec1578caf05a2 0x162a00ac7fb102a))) (q (q (w 0x82c109880f03d2 0xa44556877509ee 0x18943fd80151026 0x205465786570ed6) (w 0x346468a40158c76 0x14ec234837700ba 0x20343a5880f0aa2 0x2eec0b981b9037a)) (q (w 0x1ddc3a786230c4a 0xd4440a87f90cae 0xf3c152863b049e 0x5401582a51006) (w 0x32bc1a887f90c76 0x93c15782fb05a2 0x79c09e4015835a 0x5b417c87d48057)))))) (q (q (q (q (q (w 0x561a88015035a 0x6b631281db0a71 0x93e2d68c130b5d 0x24f200ac4a50029) (w 0x2c9a17dc50d0c4a 0x30041eb83cf85a2 0x174c2fe8c57125a 0x7a429c45518b06)) (q (w 0xd4400a88068b77 0x17344f88354802b 0x153c2c1845886a3 0x2a3c1e446658a1a) (w 0x2e940c18d090326 0x189411f85510512 0x247c608850d1a0a 0xbbc64543c98a9e))) (q (q (w 0x256c29081fa8aa3 0x1ffc44085f5190e 0x1a8449d86f9031a 0x222c3be89250c46) (w 0x1ada36ccbcb106a 0x16b413a83cb189a 0x1ade4d985cd046a 0x289236cc6d91111)) (q (w 0x1ffc31288810bea 0x1a8449d86f90e97 0x213c3be89250c46 0x284c44647519112) (w 0x189429f8a0f06da 0x1d463a88bca8ea7 0x1a844b489250e95 0x1b62389c7130e1e)))) (q (q (q (w 0x5442788350ea2 0x163c11887988db3 0x1d2e31283ab076e 0x1cc437c84b1178d) (w 0x1adc44784b712b6 0x12944418bd701b2 0x6343ff88810bea 0x22144e083211112)) (q (w 0xa7a258c4c11116 0x12c442746b79342 0x1c4c25784188963 0x12944418bd701b2) (w 0x213c44487ff1102 0x20d436c84b1110a 0x123c68744af802a 0x53c3ef810f0963))) (q (q (w 0x24ec3298157179e 0x220c06c88350bea 0x2214252884f0ffe 0x346c04a46d9802a) (w 0x13d45d8801d0306 0xedc3cc86251726 0x2eba389c32b0756 0x123c4338473037a)) (q (w 0x1f7c08783cb1042 0x1d040ab814f082e 0x24ec3be86530e22 0x10dc41a85f50ffe) (w 0x1d4644884a51106 0xed45998357074d 0xbec49d888d0df2 0x12bc4428625094a))))) (q (q (q (q (w 0x5441a85f51102 0xea438983a486af 0x169c2394713906a 0x105c087839f0796) (w 0x36421b814f0dca 0x1c4c1b684a51106 0x1be438889670d42 0x224449d86230ca6)) (q (w 0x1ffc427888506ae 0x20d42fa8881095e 0x34044464357802a 0x1d0450983a50a46) (w 0x169e49d877d0df2 0x2e241d3820f1595 0x22341da8b330f12 0x17742d3836f1562))) (q (q (w 0x169e49d89670df2 0x1dd61b6847708e5 0x4723fcc3a50966 0xe7c29481bd037e) (w 0xcd41e580a30ff2 0x224421b86e5082e 0x2f3c0a7810f0b4e 0x1c444b3874102ae)) (q (w 0x24ec3be86530df2 0x1314252888301b2 0x1b644498357096a 0x21fc40e88810bea) (w 0x12bc3ff884f110a 0xd5e00a88351116 0x28da2d3c23504e9 0x1a843a787130e72)))) (q (q (q (w 0x24ec31186570df2 0x1b6644088350c4a 0x138e3128b7309c5 0x223427184f70db1) (w 0x12bc44284a505f6 0x5441a85f506ae 0x15441e488668db3 0x2d0c4334739909e)) (q (w 0x14ec4ac81cf0b6e 0x1ce44468a1306da 0x220444286250aae 0x20d42fa84af109e) (w 0x14346844739802a 0x32d40f886bc9043 0x29ec13a8ca50512 0x188c35c823f18d6))) (q (q (w 0x4740508c828d7b 0x11419a832d0d7a 0x22341da8a13074e 0x2f3c39c88931042) (w 0x220c06c814f02ae 0x1ae432a875f094a 0x188c4bf86530df2 0x21fc40e88871276)) (q (w 0x17d444087ff110a 0x12fc44784b5106a 0x213c1ab84af0db2 0x2d4c38946bd802a) (w 0x24ec37c88810c4a 0x258a36cc6230d42 0x1fe434683ad19ce 0xcb41e583cd0fbe))))))) (q (q (q (q (q (q (w 0x55c5e7810f066a 0x10dc0a786e5082e 0x153c252888301b2 0x221443f881d110e) (w 0x1be432988910ffe 0x223c49d89670e22 0xf2c3fc43ad8bfe 0x10dc0a78417021e)) (q (w 0xed4252888301b2 0x1ffc44283ad111a 0x224441a85f51102 0x259c38886f90ca6) (w 0x12ac63f43ad9276 0x43c19687f9076a 0x10dc1e6814f0dca 0xf2c252888301b2))) (q (q (w 0xeb444985b90b3e 0x1b6425a84bf111e 0x1be44b387770ebe 0x24ec32b897f0ca6) (w 0x213c442887f110e 0x17d4440851b0ffe 0x5435e8891106a 0x1f621abc357095e)) (q (w 0x31c217dc2fb08a2 0x19541e443ad8c4a 0x8fc2d087610d72 0x19942db83ad096a) (w 0xf242a888668793 0xd4444783ad098a 0xc844e08637111a 0x221442784af06ae)))) (q (q (q (w 0x2c842854357802a 0xdc41d8818f035e 0x2f1c25083e909b2 0x25a425b8333190e) (w 0x25fc386877d124a 0x20742b88bcb075b 0x1ffc2ee888510fe 0x5441a88810bea)) (q (w 0xed45e38bca8793 0x1df44b483c9111a 0x220441a88850bea 0x17d441a43c9802a) (w 0x30c662814e895f 0x61c10f82850d46 0x25040fd8183031e 0x194c3be8983037a))) (q (q (w 0x4e4433450b9276 0x2f1c24c83b50a16 0x25a4445887f103a 0x4e641a88890efa) (w 0x19c422b86830bb1 0xa9422887930852 0x115c09c888288af 0xf2444784af0ffe)) (q (w 0x22241ab8885054a 0x5444084c11116 0xf261e689ea8273 0xdc41b783b1031e) (w 0x2f1c25083e9082a 0x25a41998437190e 0xec64bf870d0efa 0x221c3ff85f51796))))) (q (q (q (q (w 0x220441a887f103a 0x16dc553850a88af 0xf2c54585ad10ce 0xe9c24c8415076a) (w 0x25fc3b589690e1a 0x21fc40e86570efa 0x12bc21b83330ffe 0x13044428457111e)) (q (w 0x220409c889106ae 0x5444488351116 0x197a09cc0151796 0x115e20c8415013e) (w 0xeac1da84951119 0x25a424c8bc70f32 0x12be44488350efa 0x25a40fd81b90ea5))) (q (q (w 0x117430e450b9306 0x220425788848aa3 0x5441a81390bea 0x1f7a09cc0151796) (w 0xabc33e84af82ae 0x17642e888668bb3 0xd5c4e083210ffe 0x221409c8637111a)) (q (w 0x34740604139802a 0x10a4194810713b2 0xa94542845101d2 0x147c50940c18d2a) (w 0x1a844b48a3703f6 0x1d3c44684f70306 0x138c5ea86230efa 0x1894262865705f6)))) (q (q (q (w 0x17464458881106a 0x26642ecc5cd15cd 0x2e1c3ad8bce8cbf 0xa9409c850d0bfa) (w 0x13dc599466586ae 0x22041da84a509c6 0x19f61b78aca8ce3 0x284c1d38b890dba)) (q (w 0x1cf437c89670e9e 0x24dc521820f0e86 0x734167468d876a 0x92c4ec800b0256) (w 0x12d434686bd90ce 0x224c332888d0ce2 0x220c2fa85d10cbe 0x177441a8885094a))) (q (q (w 0x4e41528ba90d2a 0x54445888106ae 0xd4426282fa8ba3 0x17441908637111a) (w 0xd4609c8015110a 0x30621480c10211 0x9fc3bf837b0e8d 0xa945d48625050a)) (q (w 0x1d1a084c6951332 0x2664084836906ee 0x2aca084c6950c4a 0xbec271888d09ee) (w 0x7ea1b4c8810c4a 0xa9420e4429856e 0x16dc11a8b00883b 0x11cc1e5859f0b4a)))))) (q (q (q (q (q (w 0x55c3ef8b3912e2 0x10744468a1306da 0x1d7c4b48369096a 0x195c4bf877d0e9e) (w 0xa945d48695111e 0x20d42fa87ff1102 0x1d3c4b48368883b 0x107425f86570efa)) (q (w 0x20d444285f50212 0x4e400a80c106a2 0x42419040c186ae 0xd5c09c83510182) (w 0x6f44b18cea8183 0x2f3c0fd87df0462 0x189431186a102ae 0x4263ff88850bfe))) (q (q (w 0x11dc3ef89711a1d 0x10dc24d8157179e 0xd4644688850ffe 0x18945ea81830212) (w 0x17d45d488831102 0xa140c1810886d3 0x107606187508213 0x12d420e810906a1)) (q (w 0x22145d485f506d2 0x222c4e0813906ae 0x22444418881106a 0x27ba084c0150182) (w 0x35c0fd81f90366 0x10541e887ff0bea 0x13b40c1832b0832 0x16f42f584f709de)))) (q (q (q (w 0x24843b5870d0d42 0x131432b897f0c46 0x21fc4438625111e 0x9dc27743699116) (w 0x16dc2f585af09ee 0x189432b89210ed6 0x1e0c1aa441d8512 0x2b421aac6250aba)) (q (w 0x223424d84771526 0x16dc2f584f706aa 0xd5632b89210ed6 0x220c21b81090512) (w 0x30444889c1110a 0x42625280151102 0xcac1af8b810831 0x13dc5b98aeb09da))) (q (q (w 0x223c26285b90bca 0x219a271c8830c4a 0x60c0fd81bd1872 0x13be41a862517aa) (w 0x1504303874b0965 0x21045218245111a 0x2b3c39f86570e36 0x138c27784b50d7a)) (q (w 0x4e41ab8ba90bea 0x1dac44284371102 0x1a844bf870d0cae 0x20d444888830c46) (w 0x42444980c11382 0x2232271c0151116 0x290c4a0824513ca 0x119c3b744ef8c4a))))) (q (q (q (q (w 0x13bc433824b1956 0x16dc27b84b50bea 0xda449085eb083a 0x1cfc35084e30512) (w 0x195c56786230ed6 0xd5c4428883086e 0x30444889c10272 0x222c0848893106a)) (q (w 0x11ca084c4a5002a 0x43c1bd87df091e 0x53c00581570796 0x1ffc06180e1082e) (w 0x25fc38688350bea 0xd421b4c6230ce6 0x7e4272820b179a 0xda414281830a16))) (q (q (w 0x220c21b88810212 0x20d42fa88851122 0x1df41ab81391752 0x544e086230d42) (w 0x2ecc3fc43518182 0xcd4196810f0086 0x7ec1e583d1079a 0x60c20b8419029e)) (q (w 0x1c6c140827f0186 0x1a844bf870d0cae 0x1df44b486230ce6 0x9f41af810a86d3) (w 0x2f542768aeb16e6 0xda411a85a1096a 0x224c2dc85e509ee 0x25fc3b5875f06a2)))) (q (q (q (w 0x207444386250cae 0x223c44089c110fe 0x3044488883086e 0x20d42fa87ff110a) (w 0xd5c09c8ba9002a 0x2a341aa889286a3 0x220c21b83510512 0x220444889c1110a)) (q (w 0x12940608015111e 0xdec5c185b486a3 0x7ec0dc884308ca 0x20d431186a10bea) (w 0x60c00a80c11382 0x18941ab8ba917aa 0x4e40848351097e 0x22144418437083a))) (q (q (w 0x30444889c106ae 0x4e41a884bf002a 0x27ea00ac4a50212 0x22c4475807b031a) (w 0x21e4408886111c6 0x42617a830c8183 0x6345744139802a 0xd56252801886a3)) (q (w 0x233c4648b63193d 0xd5e45388cb10ae 0xd7e06c807b0d65 0x21d442e87b911bd) (w 0xd5606c835486d3 0x6345d282730ffa 0x12941d88018883b 0x2144429886300f6)))))))) (q (q (q (q (q (w 0x10743fd88591032 0x216c1aa8c6a8763 0xda41d888731016 0x188c32786a10182) (w 0x2d6c58e435592fe 0x193c3dc436985d6 0x215c46788c910de 0x17521aac35512fe)) (q (w 0xda41aa89bf05ea 0x5409c8289054e 0x36406a413980a6 0x203411f84a504ea) (w 0x8fc435436990ea 0x3542db895b0b42 0x136c27b895f0bee 0x193c0c68369096e))) (q (q (w 0xec64bf875f1496 0x1ec25283ad01a9 0x219425b8a430ff6 0x2064428885310ba) (w 0x2b3c39f83b1109a 0x188c35080c10bba 0x8fc089839a875b 0x216c46f88e30763)) (q (w 0x193c1b4441d90e6 0x5344fb44e392fe 0x7ec55c82750b42 0x1d7c32781bd047e) (w 0x13be31186a112fe 0x2d8c285c4a501a9 0x138c25b84ef10d6 0x1ec0fd44e3831a)))) (q (q (q (w 0x96412187fb1736 0x16e429485a106e2 0x218c43281bd096e 0x2164428885310ba) (w 0x25fc3af84e3109a 0x188c3508acf0e7e 0x10741d683550182 0x2032060c6230d42)) (q (w 0x2e52121c7ed02ae 0x2ba412143ad8ab6 0x10764bf8a4b031a 0x12dc26c833315a5) (w 0x292c20e885310ba 0x55c405441d92fe 0x230220ec41d0fd6 0x25fc5258987094a))) (q (q (w 0x107443088e31162 0x14c57c83ad09ee 0x22fc4f2898e89c7 0x231427c807b1412) (w 0x230c40287e5186e 0x2d8c25284f70c4a 0x1f8a277c6570eee 0x2adc277880302ae)) (q (w 0x168411a89a88ab7 0x156c43188650b72 0x1d7c20e84e3096e 0x30455b824312fe) (w 0x107602980150272 0x16e423f81130c19 0x107447288e70fd6 0x2adc27186570eee))))) (q (q (q (q (w 0x5402981390182 0x10dc19986e48227 0x22c425288c11022 0x44c43088f711c6) (w 0x14c00a80c109c6 0x289c2f340c18272 0x237c47785b91662 0x44e32b876b11da)) (q (w 0xc3c20ec1d90625 0x200a2adc2e909c7 0x13bc25288a501b2 0x63413984db0ab6) (w 0x12dc4bf8a4b0c9e 0xa2415383550226 0x5402981390182 0x13e40e1885e8227))) (q (q (w 0xc4c2f381d909ee 0x218c43289a30b72 0xd5415781390226 0x540608289054e) (w 0x44e02986570ed6 0x2a3421b84a51175 0x4e408988e511ce 0x540608289054e)) (q (w 0x230406c88108227 0x25fc3278273094a 0x44c43088e3031a 0xd5c02980c10512) (w 0xd7c40a40c180a6 0x6f411f84a501aa 0x44e432818d10fa 0x2be40e1cb551029)))) (q (q (q (w 0x23e445a88ef0226 0x44e0e8862d11ce 0x201c03d8d1b0621 0x13dc26d87330d42) (w 0x23240c684b7075a 0x229c4658857119e 0x3040e882a70226 0x30602980150272)) (q (w 0x55c1448ac70fd9 0x6440680d918d6 0x21744bf864f094a 0x123c4c0411390ea) (w 0x1f740ab87fc8273 0x60c2ea8c2686ab 0xa2415382d1174a 0xd5411f83b10736))) (q (q (w 0x30426286250272 0x25fc32780150226 0x55c3ed411380a6 0x5408987fb0272) (w 0xec41448c6a8227 0x7c683841886af 0x2f54144832b0052 0x3640c18c6b09ea)) (q (w 0x129406a880d06d2 0x193c312887510ba 0x179a014c97f0e1a 0x142a1afc81313ee) (w 0x2d9c27b835f01b2 0xec414482a718d6 0x195c3b580530c4a 0x1afc97f0c9e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(9,747804643539490373091471999016),(10,1004408281698082910),(11,10847144907794660253719),(12,117660227911766),(19,1094477526137757831),(20,2810212437696339269272652615795137440545325150),(21,990895832407687316),(22,9187577560622870315190),(27,128102769434758),(28,8597119583838369095820),(36,792727552393306248),(41,11677712430),(42,133605092581515),(48,106115422945456),(51,8966117537701804040345),(72,9187437916593593720982),(77,1085497268340654256),(84,990895282651816076),(92,63475173277808086433841299),(96,599233709661078185548430123102),(98,963870386016665623),(100,963870386016215063),(101,9663930393),(103,117570471175457090184601610),(106,1135024766325276758),(111,1666466567536140338),(121,102265051004955),(124,111838108835827811588161620),(132,16980123832),(137,2821373699829745610456011672160895092669554782),(138,1089998668676251814),(142,163425615864559321056148537350),(150,102265051635847),(156,16980123805),(180,85771571175454),(181,85768416772113),(184,83569393803294),(185,1179713),(191,11693284386781341629056450419557270302328657141794),(192,1819509228529057826),(201,130857655943345),(202,10847144907794660253702),(203,10847144912192706764806),(209,1080966175620202523),(211,126456052375695),(214,1062978719844131005),(219,127243279689435022388150280),(224,13355924648406880313355),(225,16912711804),(226,1342130966965346314),(232,16913465473),(268,8855301942176215605295),(269,247607352588871974385606737936),(270,277328793864097632645758074896),(289,128653330301025),(290,13355929156955920621615),(291,11289920815357093109778),(295,1099011914909302966),(309,12027736546106740891654),(330,38690090763120168722120729),(333,15772475614),(344,12952510521),(352,9335174031210683580598),(354,7121285483450149871763),(362,1134992872366907451),(366,123617277192009961460531234),(381,75264524642109967832563865),(393,1089974476467519658),(400,16913006721),(407,792719855811936392),(411,1080992561818869838),(413,9187564047073665482928),(414,106115422830749),(417,1139544861982654621),(420,8486502191231237513350),(424,108203104088588605979025455),(426,102265051160634),(427,51511499658666405469812218946411421718),(429,133605092442262),(430,133606300901577),(431,1544928380560663792892690979383266504198912387326870511671),(432,133605092892873),(435,132506923581610),(437,7969930299079226622057),(441,1486230763086635018),(442,1486246156249423882),(456,1071985919098724522),(457,7674768884196946591880),(461,38689574254271261716135983),(464,1949911),(484,156546505898354161178027518096747805097990),(487,1414234198319259698),(489,132505379938449),(490,1522279351851835410),(491,1090000867967975594),(493,999917329071677587),(500,38689869460746878073749542),(505,7627107077052457967525339045756980),(512,245136005982115758195947462666),(513,8117544790661948219532),(521,76473745663681218024734920),(526,1089974476467519665),(528,8228225254555254980759),(530,1094505567107211466),(532,91276076326414622486913038),(555,3813555389741971526666017119122403945823158278),(556,1139543212648366288),(561,16107405424),(573,139104597401793),(577,247617025508219547944967749660),(578,307039356319737415769300418588),(579,139104530301141),(584,139103053611165),(586,1085496717779533969),(588,100949106403997718168330257),(589,508960090381549647),(590,95),(592,12618090908207934595091),(593,132504104665233),(595,12618009843415447429145),(599,864776896872185887),(600,139098758267025),(604,194620672491619),(605,194621209362531),(606,194621209395299),(625,1089977225313738934),(627,1139547611231772829),(632,9187564047073665220753),(643,13282160193960348811304),(644,297137347494842340577020018722),(650,9298280542513844240568),(651,9150670557826466250928),(654,1139547610761756872),(661,999910181373714586),(662,85768417165377),(663,9664061455),(664,8929224051753341321418),(666,869297544366366874),(676,277331515939669825596508405794),(677,307042076882518961542083969090),(678,11585037196439035723823),(680,1139540463063752892),(682,133606435250378),(684,134156727894231),(685,1089977225246589085),(687,1085481869942857870),(699,8781690611767021273263),(704,1612413468148555814),(705,9335174031760506552529),(706,2535600817311215543840439949131810),(708,14020088512500852293692),(717,93696068076206599713513494),(723,1396214294466838550),(724,1071983716048068679),(733,1071985919098593450),(735,1139540462862344349),(739,13724918087124272185396),(740,8892402627246401388689),(741,71939314343690258917744806),(746,1139547061408899260),(748,139104933011676),(752,1071983720075436198),(758,136355549880529),(760,116009685147786),(762,105557411618831),(776,103366643826845),(777,134706416558269),(778,122406174417886809864421391),(784,117657945710681),(785,28992077918),(798,14351864145614343323654),(799,123616834470152191827386402),(800,14499438098204019736582),(801,14647012050793696149510),(802,1747451634491129890),(803,282280554242613596177530372114),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665910306),(807,3449143),(808,1616823056242884630),(809,3514655),(810,3547451),(811,27717009502),(814,1071987015254663207),(817,9335174031211019157688),(821,3318043),(822,2580767),(823,2547999),(825,3547423),(827,3318049),(828,1769969632627982370),(829,1787984031137464354),(830,2434154103344120398951144307089448),(831,14499591248083033849922),(832,3187043),(833,1139547611231617208),(834,3186983),(836,65289410679054060817121425),(839,1346631267655155746),(840,174243515390934139573053625385186434039848),(842,1121523314298642585),(843,136353804386393),(846,20335034462),(847,2089320948200596116642836349575182),(848,3547439),(850,136902151209143),(852,34458075451054643992657938),(853,14315123807345938333762),(855,3088695),(856,163354646046384696539016463816118745096239),(857,16624574905800796888285198),(859,297135834935421606908727148568),(860,3547447),(864,1094503917571219657),(865,18136064235225958058344462),(867,14942313105852063088706),(869,1630361895557636173),(870,133605830877331),(871,3350845),(872,11806479192865622130736),(874,3547457),(875,1058467972988420301),(877,72846451448275597360603281),(878,111225787599529900205940815),(879,3318099),(880,9298276039463033012434),(881,15052993570294320398402),(882,4722762847470307696671),(884,122408203798455938494070850),(885,297140974714950986839901093940),(887,1139543212849233950),(889,100949475365906288218857546),(891,139104597016753),(892,3514703),(895,38689869402176441069002778),(897,3187027),(899,837771247530205330),(901,1071960626975596710),(902,3449175),(904,3514711),(906,9150404801458388541468),(907,8523395679932774531207),(908,8892402621749313249456),(910,3121505),(911,13023977843319485694008),(912,4722888963654916227154),(913,8929066404872709161106),(914,34714767393885933500583382057903757640672481845282),(917,4722789854223926706202),(918,38689906390266022139248722),(919,846779546028187787),(923,12953550993),(927,3416427),(928,3481963),(930,117658281451606),(932,277331515939669829996165791810),(934,299613227610234533880162320418),(938,3481969),(939,777500098112332844916797833275),(940,12618523288958145331287),(942,287236849347309189185243791398),(943,3449203),(945,316950433158366406686995505200),(946,12550750365),(948,4722789854223926640666),(950,13872496542763753201752),(951,12550815898),(952,1121529913046376658),(953,14161502355),(954,115459056443467),(956,25569525854),(957,4722929496601989464156),(958,28455207006),(959,98416425255046),(960,12953518237),(962,1121530461929537689),(963,16175161566),(964,38690238422652149052342320),(987,15200693639618629533776),(993,108211921663782136115421222),(1035,1094496770006950035),(1048,846779546028163211),(1049,100062068219958),(1052,6715407572583371096198),(1053,15906332826),(1055,74962256325246109492125894),(1058,114852675792881974466011165),(1059,1071953480082636843),(1061,2535600816102142132265419658395682),(1066,102814740267142),(1116,819734303528853558),(1150,133605160050886),(1151,783705507583754289),(1152,1540282755446235158),(1153,12322934001327489499206),(1154,196819561537603),(1155,196819561537571),(1156,14832836817),(1157,15200693644017212915800),(1158,16174817468),(1159,2941231),(1160,1117019159009239136),(1161,1117019161626460249),(1162,1117024659184681049),(1163,3449209),(1164,103366643630219),(1165,119311441690777),(1166,8597218688323234226386),(1168,4722911482202540408888),(1169,1080943081916342302),(1170,3481959),(1171,1071953480082833547),(1172,4722911482203211546680),(1173,100617260548153),(1174,119311240405195),(1175,3023183),(1176,24764219486),(1177,11142297321521979711530),(1178,828762948495417479),(1179,309519165923712734181814820878),(1180,1094478076094898346),(1183,8191322754810400415879),(1184,11142315338119512449038),(1185,91280762051611474205589518),(1186,91280762353385084899541006),(1187,4464634545523806421080),(1188,1094477525801844870),(1189,11437526296992653131814),(1190,1089973376754573478),(1191,14020088512500382261301),(1192,13577348635934796931113),(1193,999917328803635350),(1194,101167352135815),(1195,309521583996834513706558095408),(1197,108202661326189092844003375),(1198,8781695141208057634991),(1200,1139547611231568050),(1202,851266649557827614),(1203,3514721),(1204,3481935),(1205,38689426680333516856221710),(1206,93693927983656080322551830),(1207,990910129078771846),(1208,10537361542),(1209,3416379),(1210,851266649558089786),(1211,15772401839),(1212,12953559224),(1213,1581240),(1214,247613398103517356856889901090),(1215,28186771550),(1216,16980345025),(1217,3481903),(1218,127243242985119502345625647),(1219,108202698242195238399959087),(1220,9335169527061703000269),(1221,2810167),(1222,133605092835482),(1223,38689426680315922522431502),(1224,1071953480082636939),(1225,12953551023),(1226,16980123823),(1227,1040432131183337622),(1228,16980353224),(1229,999914579554689163),(1230,3416445),(1231,1116998272918749241),(1234,16980123824),(1235,103366643761291),(1238,999917878961684627),(1239,11437373169657520111641),(1240,18136064262251954405949466),(1241,1139547611231699122),(1242,1094504467595583658),(1243,3383631),(1244,1139547611231748312),(1245,55501394701051332684372751736346378270),(1246,16644055070),(1247,16644964481),(1249,106111194365998),(1250,16980517057),(1251,1425454),(1252,1040432130981970062),(1253,13208413754460270542886),(1255,1053905541636317280),(1256,923324245609709708),(1257,9150670558927857172656),(1258,1035930179346415643),(1259,4722789869618968805446),(1260,842274297670213779),(1261,8523413698179507732623),(1262,130857655943357),(1263,94905289007684416478355482),(1264,52779712389135),(1265,129208119345182),(1267,8191327264458348740758),(1268,15200693644016407478328),(1269,2028448957264014187361744988487686),(1270,702630267856855070),(1271,2170465435547780508135207559380998),(1272,136905372786877),(1273,79172421288017),(1275,1135043453391888414),(1276,3416435),(1277,11142315338119445266446),(1278,13651153631026661179442),(1279,7505387898412310108050120418091106),(1280,9150422825756194070571),(1281,133605831123122),(1283,309519165923766777377276010522),(1284,114852675792886373586575389),(1285,6272586602632224104499),(1286,15503966383),(1288,131951059804241),(1289,12322934001327489499150),(1290,846853145309238579751365017670),(1291,139104597278781),(1292,139102985822269),(1293,1139544862318485724),(1294,864757652734271518),(1295,21140340830),(1296,136355885498585),(1297,34714232180086052712446159812967899255549509206050),(1300,32644945066126123295170586),(1302,1139543212648317098),(1303,1103514963975757970),(1304,131950053400672),(1305,8781442908838840983698),(1306,1071952929991303310),(1307,111228259463236327041671215),(1308,1071959527396614286),(1309,16175128798),(1310,1612416766616289350),(1312,842273746773524627),(1313,109412398870107956040917039),(1314,14020088508102268911676),(1315,8781442908838840901771),(1316,13577366650333239574576),(1317,3449191),(1318,34458075451054643992657947),(1319,819738700904062999),(1320,67963555842068352477073370509482319890),(1321,1053964373361049804),(1322,842259452317024390),(1323,113643749955257344492765209),(1324,8634112159971199967296),(1325,1139543212446843073),(1326,132506923581627),(1327,8781496958631842013354),(1328,1914056233065988110),(1329,8486326530506415587462),(1330,12953518129),(1331,16040878255),(1332,2028404386284037923460473700827142),(1333,113643749955250748094341176),(1334,869281050081263755),(1335,1116998823077920920),(1336,69955552220664109067963232467118645286),(1337,1094477526070509718),(1338,136905573728361),(1339,1094477526070542490),(1340,106115422830746),(1341,123615100291544634567647238),(1342,117269494144196338226946082),(1343,4722789865220385357838),(1344,1950088878576943126),(1345,1094496769738989718),(1347,1094498969164882074),(1348,233104854622302),(1349,1094498968359362743),(1350,4612231017210527285304),(1352,4722875446808451612720),(1354,132506923581645),(1355,13356005721448725102666),(1356,9187564047074940551344),(1358,122105197422654854925770786),(1359,1085498363892015185),(1360,132506654998729),(1362,702645114417438744),(1364,1094496769738989703),(1365,1062978719843696715),(1366,113643491624268673533354039),(1367,1071985919098437771),(1370,100067437764751),(1372,4722789853673566847002),(1373,9187573055923462799573),(1374,130307900006575),(1375,15200693646216236204092),(1376,61057026490673648194666635),(1377,8781492448984833540251),(1378,15089887045796080451618),(1379,139101174431901),(1380,1085498367919128657),(1381,297137346941367964621597106216),(1382,4722789852024635015190),(1383,27918336094),(1386,129205569806490),(1387,8781442908838572466311),(1388,11437373169657520209951),(1389,1094503917571219669),(1390,911162558709718153209076785199),(1391,1035929081647349934),(1392,12953452701),(1393,1085498363825438862),(1394,13208413754460270772294),(1395,16980541660),(1397,8781695141208057888968),(1398,130853629116558),(1399,1121530463808970968),(1400,1121502422369616022),(1401,122060556288147),(1402,111225898334040836526579789),(1403,1085498363892047953),(1405,9298276039462093471922),(1406,13577366650333038239821),(1407,1139547611231781064),(1409,136905372786896),(1410,12953297041),(1411,1666447872617250931),(1412,122060555894867),(1413,122060555313179),(1414,12953452605),(1415,12953550905),(1416,8966176092743431536844),(1417,1139544860908806301),(1418,130857656139978),(1419,8634076146573316931722),(1420,517287686348098951613963343134660257087568),(1423,9187564043226314096814),(1425,277330306866276256178634031138),(1426,1094477526137757862),(1428,103366643802259),(1429,968358042658816138),(1430,2535581007851665260734022372622370),(1431,12953542832),(1432,16174817467),(1433,4612194984016132948048),(1435,1139532765609918618),(1436,14832697501),(1437,136902151110809),(1438,75264524673637914204881096),(1439,1085498367852478640),(1442,106115490046105),(1444,999917328870269063),(1445,1490746455731011618),(1446,1117025214578606255),(1447,1085498367919390909),(1451,7627077366491404415415201427030088),(1452,454634856505791655805331191643960242651202),(1454,6899906535768877908119),(1455,8966135548799832473746),(1456,113652604392412726822567977),(1457,2596433187819015579085188584890415),(1458,114852675792886373922201692),(1459,8781695141208057626798),(1460,73146875099735434166681735),(1461,132504104698001),(1462,133605831139506),(1463,2028404386284037923464322595741730),(1464,13208332681419566997542),(1466,3652689535766555082758),(1467,1085498367919333552),(1468,8966135551548611543186),(1469,136903762043084),(1470,8929066404873044705419),(1471,139104395952315),(1474,108208048306936699987705926),(1475,136903761952921),(1476,12987070831177098764368),(1477,1085498367650693291),(1478,136902150955161),(1479,3813882065134531191873349167826144538537771042),(1480,1094503914685292727),(1482,1121523865061171353),(1483,1053944573828915243),(1484,864753254150823951),(1486,1878064824006098994),(1487,1085497268139327633),(1488,12617969311018801094687),(1489,4722789847626051567654),(1490,11437499272096421175334),(1491,1071987015254663334),(1492,1040432681274515591),(1493,1094478076094898330),(1494,132504104689848),(1496,1071983720074961031),(1498,8523395679932774949014),(1499,1139532765072695450),(1500,599230082293228958457462407307),(1502,1089992620221554834),(1503,1035927976296177703),(1504,11585118260682304167978),(1505,114852675792886373922201660),(1506,13651113095330943262770),(1507,100949106390486919353589774),(1508,111225898279992691517685777),(1511,1573008),(1512,1135043461848514738),(1513,1085464278964977830),(1514,8781690634858845749382),(1515,8486466149785069477952),(1517,7969898747490334834823),(1518,1139547061341700271),(1519,12214255633),(1520,139103993348271),(1522,224308023312483),(1523,34458149445222360280268834),(1524,1053964372689502346),(1525,1058473471284658342),(1526,8929278042715825545322),(1527,16175194339),(1528,1139547611231781052),(1529,819711762869313590),(1530,8781708649256550097071),(1531,1053911039865626654),(1532,8781690634856295686279),(1533,96217066512527),(1534,31435871654537908059422734),(1536,139104060244156),(1537,132506923581615),(1538,1121530463741853880),(1539,1058467972987986059),(1540,3383424),(1541,111225898316026438285582384),(1542,7969898747490334834833),(1543,1139516821147680944),(1544,1121528814205984944),(1546,105563317608478),(1547,83569393516561),(1549,999920077649698973),(1550,8929260061856313491623),(1552,56630687883294),(1553,8965941876972687024262),(1554,8781442908837834277003),(1555,9150666055327894225062),(1556,247607352773361936419373989912),(1557,62128917192734),(1558,11437850617188719050774),(1559,9298276032309361516649),(1560,1094504467595583665),(1561,9150675058121249792105),(1562,1035925232819159104),(1564,9298276039463032807607),(1565,139104395952285),(1566,68725718106141),(1567,1693423836756484184),(1568,106115422945455),(1569,138554908754131),(1570,9298249016208954138736),(1571,113643749955257346237980728),(1572,999920077112828061),(1573,12953542840),(1575,102815746990234),(1576,1085463728873414798),(1577,842270998262898835),(1578,18777373889419200718953653516160606242),(1579,136903225057464),(1580,8781474434036232470663),(1581,1139547061408465073),(1582,648580472037040158),(1583,1040432681274720431),(1584,4612231017210527318076),(1585,563016481593065532),(1586,127001244287006),(1587,1135044011537268920),(1588,4192710258614144095408718211193115768867061794),(1589,11437499272096421175318),(1590,1035927975088218151),(1593,15975362285431414972430),(1594,1139547611231748280),(1595,1085484072456224913),(1597,1139516821147631786),(1598,1630433370859986986),(1599,4237315833064222388369022851401518292576829506),(1600,38689574254270711222099982),(1602,1085495069049110694),(1603,826975079550868842794516340767),(1604,11437373169657520111647),(1606,106115489988665),(1608,6442983453),(1609,6442835983),(1611,11437247068317056942099),(1613,1819518574713430050),(1614,3506304),(1616,122601989398551),(1618,1427417850506677007530128195947216313386287135),(1619,106115489980561),(1620,1094480824873967755),(1622,37783101309054662545375249),(1623,14362869846),(1624,122408351372412926619615298),(1625,91284894117785883143168038),(1626,123315045737123898500644930),(1627,837770698042949747),(1628,222109000056931),(1629,15089981642828732096546),(1631,8781690634858845749399),(1632,20771641895413477735140884063891873826),(1633,50180425894264476946820393908146864162),(1634,117570471193471488694116358),(1635,8781708621766947094667),(1636,8781690634858845749391),(1637,1914089222441812010),(1638,117654254436369),(1639,232750560886354383060842233870),(1640,1121530463808970936),(1641,562985691509047338),(1642,1085494518957260905),(1643,4612194984015730294826),(1644,770184260119650354),(1645,1396207697397170198),(1646,16175055023),(1647,12953444509),(1648,12550627462),(1650,232750863449850680044907839502),(1653,9335137999661731020957),(1654,846774047262064788),(1655,74961296707188076745490488),(1656,37783396492990289191559224),(1657,8892402629995314675856),(1658,1328616869145673762),(1659,503638508511097502809358322312611524575266),(1660,1071953480082866191),(1661,11584825526706189361181),(1662,1139547611231649980),(1663,13872496542763753201720),(1665,6288294709540321106910483858055195),(1669,11437526291494759424041),(1670,1522263958689046551),(1671,1139531662541144209),(1672,9187564034979037544632),(1673,67133518578307852735244229908847984674),(1676,959353042628714636),(1678,16980222109),(1679,86322065784966),(1680,9150639005139001606187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa241538cf110f5 0x21f425280d512f6 0x44c014801506be 0x22e206ac4c50182) (w 0x7c1d383ab012a 0x13d45ea89db0656 0x7dc0fd820b0306 0x1fec0de807b094a)) (q (w 0xa406a884d10a6 0x188c3be86a112d2 0x30426280530c4a 0xa9c62d40298226) (w 0x356175830f061a 0x54089c2e709c5 0x2b843f840298052 0x1ec4a081570416))) (q (q (w 0x5431186a11022 0xa447588791162 0x55c408435f80a6 0xa41af855b0fe2) (w 0x32841ab4029802a 0x25fc327801510de 0x233c42b80531196 0xa600a81130052)) (q (w 0x44e47789c511d1 0x333a1abc9c5115d 0x6406c8ac70346 0x129403d81bd047e) (w 0x271442f880f10ee 0xbdc2ea435f854e 0x28bc50b8ce486d3 0x4b43f984730222)))) (q (q (q (w 0x1c4c4837d06d2 0x17845ea8999000a 0x6406c86b30306 0x280403d823f094a) (w 0x26f4431887b137e 0x44c029862506be 0xa431b86330c5a 0xd5c00a84c50182)) (q (w 0x4b60148637002a 0x18dc0e882fb11e9 0x271447843578c5a 0x5431b8357025a) (w 0x4b601480c1098a 0x1ec1afc111199d 0x2b1c3f38ca1100e 0xdf611f81bd054e))) (q (q (w 0x1ec1b4835f0fcd 0xdf44df8ca1100e 0x233c11f81bd114e 0x18ac17d88cc86bf) (w 0xd7c17dc8d303a2 0x4b4465885710de 0x3042628053002a 0x3541ab412d8052)) (q (w 0x1314060812d0052 0x107460740d5802a 0x26fa1abc2eb054e 0xbec17583570baa) (w 0x304014812d01aa 0x23b2014c015098a 0x30646f88e9188e 0x42206ac2f50029))))) (q (q (q (q (w 0x6f43d3412d854e 0x26ec0fb81610f2e 0x82c11681e50a5e 0x1a844b480d5061e) (w 0x14c31286230efa 0x5843c640d5802a 0x4b44df42fb82ae 0x35600a80d5138a)) (q (w 0x26040ec845f14f1 0x203a096c2eb061e 0x4b406a435798ba 0x8bc59d40d5802a) (w 0xbec4a2824286bf 0x14c29786230d42 0xdf64bd801486d3 0x1fcc409811113bd))) (q (q (w 0x29ac1d6c87b11f6 0x2b3c3b589730486 0x13dc25280190cae 0xc3c17981e90b16) (w 0xd7c1be8289045e 0x35402980150c4a 0x641af81d08033 0x2cea00cc0d5002a)) (q (w 0xa9c186835f83c2 0x18b447a43b1802a 0x250445644e38c6e 0x1e0400a44ef90d6) (w 0x4ec22f81448a17 0x119c22d814088bf 0x2f405d825115f6 0x142c18381e308be)))) (q (q (q (w 0x70a22dc01515c2 0x6f43b481a31486 0x2b3c39f824306aa 0x93c25a84e300a6) (w 0x242608b5e88bf 0x6841a3808709e6 0xf1c04980970036 0xfec19283270a32)) (q (w 0x686312845f0bb6 0x14c1b482fb06ad 0xb440f381a0868f 0x8b42718347061e) (w 0xa400a845b068e 0x35400c84e30762 0x21dc0de88e88033 0x135427988de8343))) (q (q (w 0x15f42bf851f09ee 0xe941d3832b0342 0x7e427781f70306 0x1df43a786a112d2) (w 0xd1e31286570c46 0x5200cc4a50031 0x203a1b4c0191662 0x200c40688150ec6)) (q (w 0x1d8c3d443b189c6 0x138c3ce87a70f5e 0x82c11683b102c2 0xda400c8015165e) (w 0x444403401981aa 0x74416887e70ed2 0x21bc59d830f15c2 0x6f44e2822f01ab)))))) (q (q (q (q (q (w 0x26fc1a3436990de 0x1e844f98bf100da 0x82c17a822d03ca 0xd1e46688a7134a) (w 0x1e844f9806d126d 0x82c11683b1914e 0x23341a388d301aa 0x5443781bd06d2)) (q (w 0x64465802900a6 0x1e8447f8cac8053 0x8b465687a081ab 0x2334173830f0416) (w 0x5409688d31662 0xa400c88cb114e 0xa615083108033 0x4b617d816b0f1d))) (q (q (w 0x1ff20b5c2a112f5 0x205217dc86b00f6 0x5ac00c43479492 0x6f43614019802a) (w 0xfee1508c4a86d3 0x116e45782150f39 0x1e7222fc1530f41 0x33cc4ee446782c2)) (q (w 0x318226ac6250aa6 0x1f544098811187a 0x1bfc45844ef902a 0x29fa079c85301e6) (w 0x3cc435450b80f6 0xdb425f84ef0a16 0x27741b389d30756 0x2b842a9849503b6)))) (q (q (q (w 0xc3c1688625054e 0x135418740f38466 0x14c15381d101e6 0x5400c837d138a) (w 0xf1a079c015045e 0x24c046838d006a 0x11941928afa892b 0xe345f583c70986)) (q (w 0x9412880970bda 0x21c00380230036 0x27740d68495009e 0xc3c17a81e903ce) (w 0xa9c07980190c4a 0x1f9a00dc01506fa 0xc96096880708be 0x6c18783c785e6))) (q (q (w 0x119c401401b802a 0x22c42c285a088bf 0x15f42bf8c310a06 0x22d4636818516de) (w 0x22a442988af1166 0xe940bc886b112a 0x25a43af81f703f2 0x1df44bf86a10eaa)) (q (w 0x119e10580530c46 0xc1c22e84690281 0x541be819303c6 0xc1e00c86250036) (w 0x119a24ac45d1301 0x125409688cd13e6 0x14e41b684b5060e 0x14bc0ec81e50326))))) (q (q (q (q (w 0x3cc4df801b045a 0x64312837d054e 0xc3a00dc01500a6 0xb9c56a84690326) (w 0x6c00a80190c4a 0x6e34e81fa8033 0xa044aa80e10015 0x64150897881e7)) (q (w 0x64150830d002a 0x18ac4b54015802a 0x22dc46988c913e6 0x1cda00cc8a7119a) (w 0x5743de430785ce 0x58c0b8437d82c6 0x574116878a82e3 0x55c3d8446782c2))) (q (q (w 0x59c3ea449582ba 0x1ffa26ac4950f66 0x111447d44ef86fa 0x8b43c7450b8fa6) (w 0xc3c23387b302de 0x135228cc1ef002a 0x14640f7801505e6 0x156e0b08c168a33)) (q (w 0x156c3c7815d0f15 0x1f340b387ee8b3f 0x5428c84ee82cf 0x101c05f44ef83de) (w 0xc2205fc13b0282 0x2b843f64407845a 0x189c5f78c388a33 0x16f61738b908b5f)))) (q (q (q (w 0x176c193840514a5 0xefc10a8936880b 0xbcc67645d180d2 0x101e17984068bdb) (w 0x1302275c4eb0859 0x29cc1518c3909d2 0x23b2140c24b0502 0x2a3447843ad875a)) (q (w 0x6f447744e991ea 0x13a4479465f90fa 0x199632b89e889d3 0x18043db467189f2) (w 0x13e44a3849b0cae 0x2c143c7468d876a 0x57407b84d50ab6 0x1a76615880e8ab7))) (q (q (w 0x1e2a1d6ca1f0759 0x1f4c3e687cb0ba2 0x5843c545d18f76 0xefc10a857e8d7b) (w 0x171461446c389f2 0x13e43b5876d0cca 0x13e454846d98cae 0x2b7c60e894c8e27)) (q (w 0x23a46228bc48e73 0x150c5f6473d91e2 0x1d1e2dc8bc28e87 0x17423a5c2f31219) (w 0xbf4277829b160a 0x25ec150874b0f66 0x3c01745d18ab6 0x61c10781b703f2))))))) (q (q (q (q (q (q (w 0x1b1c2e286590302 0x1b0c57a85e70cfe 0x1dac350843f0886 0x188c4bf86650e9e) (w 0x17443e484f90cae 0x1f1c144874b0f9a 0xa8c3e887bf0f6a 0x156c4bd82a10fa6)) (q (w 0x25ec15087b3092a 0x2c1435e400f8ab6 0x156c17b8b450f66 0x156c3d98495001e) (w 0xbe25b89fe801f 0x1dea007c16b001d 0x2c143c541b78a86 0xfec2ad8161092a))) (q (q (w 0xfec3d94495801e 0x3e2ad800f092a 0x15621fdc5b9128d 0x22ca202c3df080a) (w 0x5224ac7ad00da 0x12945544015892e 0x8660f78218892f 0x293a2acc1771935)) (q (w 0x15b44ae455b84ca 0x196624f8bc68ba3 0x321a2e4c5650b91 0x18ac57a46bd893e) (w 0x1d4e3168a088ea3 0x302a2bbc56d0aed 0x18942e5475b8c62 0x1b6e11886da8b97)))) (q (q (q (w 0x1b0a233c46706f9 0x132428446c38c62 0x1d2626587488a13 0x152a2a4c4cb0a91) (w 0x5ec5b7454b8996 0x1d8e0bd8a688ec3 0x2c623c0c49f16c5 0x18e451147838c66)) (q (w 0x1b6e17686da8f17 0x1e223c9c63915b9 0x8c427847898c56 0x1e7617c8cea89e3) (w 0x238224fc49f171d 0x2c5a39ec8f30e7a 0x2fa41f383f9064e 0x1ed62a188ca87f3))) (q (q (w 0x1df44c189e11281 0x15fc49786588f6f 0x27cc464891100da 0x1edc465829b114e) (w 0x1ede3d081ef11fe 0x15141e6823b0e99 0x12dc12287210b42 0x1d7c3be87410b72)) (q (w 0x49c29a454592fe 0x1d36610880a8a6b 0x1e1c14d89e10031 0x24c43ad40198f42) (w 0x1d543ad47b98a86 0xb1612482c48f8f 0x1f663328a8d185d 0x1eca0acc1590f19))))) (q (q (q (q (w 0xa244bd47ed954a 0x233c4698697151a 0x5440ac47f991a2 0x3c3fc41598fda) (w 0xa8c4bc47ed82d6 0x1fb63f687f98d4a 0xbd43f68c5b061d 0xbd435248198fda)) (q (w 0x24e2352c7ed1032 0xec446547ed83b2 0x2334437822d0032 0x2f9a00cc20b11a6) (w 0x290c4a8894f098e 0x3c00c43b18a86 0x66352830f0fda 0xa1a3f6c3b11195))) (q (q (w 0x622d9c5b30eb2 0xe6c4374019921a 0xe6c47447599196 0x240444b481990ee) (w 0x21060f080189043 0xb9c421c00f10dd 0x18844ab48538032 0x216646488d11196)) (q (w 0x133c46888230fd9 0x195c3bb874f10b2 0x20523f6cacf0e7e 0x21663e987f502a2) (w 0xa242ca800f0fd9 0x1a9442982f310b2 0x6442083110542 0x6840d182bc8fdb)))) (q (q (q (w 0x25cc16882f30fda 0x641738853159e 0x28426386a88347 0x6f415e8a43129e) (w 0x21123f6c5430736 0x140c42586c70902 0x17142e186650302 0x14643e58a57087a)) (q (w 0x22f4413889d11ae 0x195c3bb876b0fda 0x1206567873f12e6 0xeb617382f30759) (w 0xe6c15e825d1499 0x23bc32f87d314ae 0xeb424088dd118a 0xb442ca8265041e))) (q (q (w 0x195c3b582a10512 0xc441738acf12e6 0x1aa21d6c6a50032 0x171405086650366) (w 0x1f3452b82bd087a 0x22fc46c81a11032 0x68c1d688f311ea 0x195c567876b12e6)) (q (w 0xb442ca826510a6 0xc4417382a10512 0x68e35280191082 0xaf631089110cc9) (w 0xa84144800f11a2 0x68c14d88410622 0x31c36f83d4875b 0x170c20c84150302)))))) (q (q (q (q (q (w 0x248438685010b8a 0x10f4199897f0cca 0x23643e688e1115e 0x23cc47a88bf1052) (w 0xa840d1829b075a 0x165442083110512 0x16bc42140c78d4a 0x620d1c6a5018e)) (q (w 0x60c2d943ad92f2 0x6f411a85b71746 0x232c310875919de 0x25fc38688d1116e) (w 0x6cc2e28690887b 0x10f467781bd0cca 0x234c46586210eb2 0x99426088d1118e))) (q (q (w 0x641688595001e 0x1a9406387870b5e 0xeb415082890346 0xc3a00cc0c71476) (w 0xbac49c80c783b2 0x21bc11687b68347 0x68c00788b7119a 0xbd400c86a5061e)) (q (w 0x6600c89c50032 0x309a0d1c2490015 0x21ba1d6c19b0ada 0x30ca21ec86d086e) (w 0x179a240c6650fb2 0x337402945198e4a 0x88459745af8032 0x18862b585388b67)))) (q (q (q (w 0x2f42240c48109d1 0x10dc46244e994ce 0x884188469191a6 0x234414482bc8d4b) (w 0x150c2bd820b0622 0x195c3a788cb1222 0x19c461a8ae0857b 0x1a5c17e86a50512)) (q (w 0x5bc58287ac8d2f 0xaf426a86970fa2 0x205215ec01900a6 0xaf446987d302ba) (w 0xaf600c805312ee 0x5bc0b38b050f51 0x59e15e87cd119a 0x66c2b6870b061d))) (q (q (w 0xa84352416f8442 0x64029816f02ce 0x1ee446540198b5e 0x233446488d111a6) (w 0x82c0b3c053001e 0x234c3a388ca82df 0x3c15ec8cf119a 0xb4446886570eee)) (q (w 0x1f9a2d7c00f0616 0x2444494469782a2 0x233446888d30b72 0x1d1e007870b919e) (w 0x1d664e38c4b0512 0x16f412584c117a1 0x14a2dec5b30eb2 0xc44110816f0b5e))))) (q (q (q (q (w 0x82c110816682df 0x1f3c222870a82cf 0x1dac2f384810b72 0x142c38545af8cae) (w 0x120415084f90b5e 0x244c48a816f0512 0x5bc15082890902 0xfd42e0897c82df)) (q (w 0xb6c422860b0d96 0x120457087f28903 0x228c41684fd09f6 0x1ddc25b854311b6) (w 0x120654487410cae 0x2ccc26c839f1165 0x24943a085230902 0x23b45448543096e))) (q (q (w 0x23ec47988e510f6 0x16f40b3816f11ee 0x1304202801882cf 0x3c468416782ce) (w 0x25dc029416f80a6 0x25ec14481670e8e 0x15fc6608578873f 0x13e448289070bce)) (q (w 0x1c9c0c387c2880b 0x171437186c70c9a 0x24943b58afd0bce 0x195c22384410eaa) (w 0x226441186711512 0x231c3e28911114e 0xa84144851b1192 0x14c007897b0b2a)))) (q (q (q (w 0x23340b3839f12ee 0x59c4bb8053001e 0x25dc029800f11a6 0x2cb4392418782ce) (w 0x189c2b5816e873f 0x200a0b3c18702ce 0x20341ab878f195a 0xb6c3bc82bc830f)) (q (w 0xaf646987e710de 0x3b40758ca90015 0xa0614d86270502 0xdb4220c3df08d9) (w 0x150c5038a2908ee 0x201c46582db0222 0x33ea223c7e710de 0x61c40a448185b6))) (q (q (w 0x271c1508159101e 0xc1c0b3829b12f6 0x14c00782bc82b3 0x5660b3829b02b2) (w 0x3c46984471199 0x56414d828100a6 0x59c50681670032 0x229c06a88cc8033)) (q (w 0x49c05f40d59196 0x2d140f181d9058a 0x2fe00c82e9061e 0x356029800f01a9) (w 0x21f43d782151901 0x14bc46680d511de 0xa6c05f8053001e 0x283400c8b0502ce)))))))) (q (q (q (q (q (q (q (w 0x59c506816f02ce 0x5443a587e68033 0x3c403816b0f8a 0x1f1205fc0530032) (w 0x40cb40298052 0x5ec33c86a90d0e 0x6466e80be81ab 0x1f1411680ca8033)) (q (w 0xa84007830f100e 0x6417a805312f6 0x22fc21b88cc817f 0x10f443d415991e6) (w 0x644ca80be82cf 0x54458287e68033 0x1cda05fc7c50196 0x1fc663416b85ea))) (q (q (w 0x61e07589ac82df 0x30520f1c3b50cb1 0xfec447428186fa 0x69414242bd9126) (w 0x7d45cc81fa858b 0x222415e888c888f 0x13a612584e8857b 0x2202285c0190501)) (q (w 0x69452045af97ae 0xfec40a41a581c2 0xaf40b1880b1022 0x58c40743fb8032) (w 0x6415e83fb0b7b 0x109c5838a62857b 0x220c2dc83fb81d2 0x1b8a33cc893111e)))) (q (q (q (w 0x3184412889b05ba 0x13e461785050a8e 0x15fc2be84c91866 0x10bc33c470b8426) (w 0x12b43854679886e 0x14c221843f0952 0x27e433c86570e9e 0x56233cc019159e)) (q (w 0x19e462288f107f6 0x10bc2858acf13f2 0x150c28c43fb857a 0x223c44584f90b72) (w 0x221c40e88891126 0x31543ad451990fe 0x1d4441588a111c6 0x13342ef85b90e86))) (q (q (w 0x19e62e28443087e 0x209c44e825f1659 0x18245b0860d0182 0x110c21f8679036e) (w 0x195c3bb876b0e9e 0x10fc28c8163102a 0x1dac3a784ad0952 0x644bb86570eee)) (q (w 0x23a41e5872c8183 0x5644bb80e9084e 0x3044708c4511e2 0x142c15e842f07f6) (w 0x5662de888c8183 0x2224449868d1101 0x15fc1de8584857b 0x241448389470eb6))))) (q (q (q (q (w 0x292c32b874f09f2 0xa641da88b512fe 0x195c3a786710afe 0x58c40583fb89f2) (w 0x14c00c82bd0426 0x150c0d887c6857b 0x222c36c86711512 0x221c40e88891126)) (q (w 0x19c418183fa8a33 0x25dc28c81631016 0x142c07b8265057a 0xaf600c81590032) (w 0x10bc21b8067195d 0x6428580c1057a 0x30617782ca80cf 0x30215ec3b51101))) (q (q (w 0x68c16440c1839a 0x1ef407489ac87f7 0x10bc21b8445195e 0x10dc2138cae888b) (w 0x12bc3ff450b885e 0x146603d88ae895f 0x16162b581d7155d 0x12bc0b681630fa9)) (q (w 0x22040b18802895f 0x19e6247846e8b7b 0x12bc258c4b1179d 0x22240b1880a8db3) (w 0x19c00c86d88e17 0x1b6609284ae80cf 0x12bc392c11f0015 0x1c2c49586708e5b)))) (q (q (q (w 0x2cc05680b50a16 0x6403386d90016 0x5ba033c01902b2 0x58c409416f8ad6) (w 0x6403388910a17 0x1b6603f8c5080cf 0x1d0e51681db0ba9 0x222a1fdc83107f5)) (q (w 0x1d1e444888f005e 0x2d605980b50b69 0x1cb625781230e59 0x12ba3acc3790a55) (w 0xb64630477994aa 0x6d427f829d196a 0x1dac2dc8a8d0bca 0x19e4449429d8cae))) (q (q (w 0x190432586bb053a 0x16bc20c84a101ae 0xec65783e7086e 0x1c3440e888710fe) (w 0xa76433888f12fe 0xa74250c0e914c5 0x1c2c07b82650ffe 0x12bc14080591a32)) (q (w 0x2f3c005877904ae 0x165c2f4429d8032 0x63c0fc84df0606 0x106420a84570022) (w 0x200401d84371842 0x32ba01dc1630fee 0x292c350803b0942 0x25fc311876b0e1a)))))) (q (q (q (q (q (w 0xa740b188110cae 0x994005877904ae 0x14c385828101ee 0x694140403b8032) (w 0x123c3a18746831f 0xa2416241a58986 0x1cfc0d28893151a 0x11144bf8acf0ebe)) (q (w 0x12bc14080e1111e 0x69600c80670076 0x182c23c847d0e91 0xb5c27f854518c2) (w 0x15c44fb88150bca 0x1ddc3b587f71002 0x10dc3fe80530cae 0x1d0c017880c80a7))) (q (q (w 0x32ba017c811091e 0x1cfc01780530692 0x20444bf8acf0ebe 0x3840c781a502c6) (w 0xa0403384c30076 0xbe00c870b095e 0x123c1bd84c10dc1 0x105201dc46f08ea)) (q (w 0x32bc4bf870d0b5e 0x58c61089d680a7 0xf7c657843700a6 0x16468c803b0796) (w 0x1c2c2578bcf0502 0x93407080b88077 0xbc01d800b07ca 0x25c400c84af0502)))) (q (q (q (w 0x31da017c019095e 0x12468c8093006a 0x8ac36c805900fe 0x19c66e802e8077) (w 0x14e1e883c8805f 0x2ee20c7c1c70411 0x11c20d2c0090256 0x15ea14ec3790256)) (q (w 0x156c06242c58426 0xd260c6894a818b 0xf2619383dd14a5 0x1116318862911e9) (w 0x115e01280210855 0x1286314862b11e5 0x13fe0af81550f19 0x167c3e280cb100d))) (q (q (w 0x15162de88a68197 0x156e46581631115 0x5443ff459f901a 0x1ec22dec7df0f7a) (w 0x63400d465782b6 0xe5438c401b893a 0x6dc2ef8b32872b 0x177e24e83b50936)) (q (w 0x203a35dc0af0e0d 0x111447d46d997ee 0x195e0aa8656888b 0x24fa383c7b51199) (w 0x32443f343418682 0x81a38cc4af110a 0x8ac2e447478456 0x153c2b18b768e93))))) (q (q (q (q (w 0x1e3610983048ef3 0x18ee31b863b1119 0x22023d8cba70b15 0x5943ea452d8a5a) (w 0x5962de86570f66 0x213a222c4a10889 0x12862fa88890036 0x1c922dec19d15ad)) (q (w 0x14649c8bab00a2 0x195e453862d1169 0x22d445683370a49 0x1c9638388d2866f) (w 0x29c23dac1d30015 0x63442f47b78522 0x28c446947b991c2 0x14b445344e389c6))) (q (q (w 0x1f0e0b688cc8a5b 0x215a285c50b11a1 0x153c60047c79066 0x5a627f81688f97) (w 0x53a20ac49d0829 0x1274259414f893a 0x106624e84188967 0x105a20dc49d0835)) (q (w 0x12741d24417893a 0xe9e24e83a6874b 0xea21d1c49d0745 0x127454643a9893a) (w 0x1f3e24e8acc89ff 0x248214ac49d0529 0x127431147d9893a 0x1fb624e897e8c47)))) (q (q (q (w 0x1df240cc49d159d 0x1274528477d893a 0x20b624e8ab89057 0x2d62418c49d1429) (w 0x12745994833893a 0xfa624e83e89083 0x251a390c49d0e41 0x12743bd4843893a)) (q (w 0x1cae24e872a8ef7 0x335a429c49d1511 0x12741cd4859893a 0x1e2624e87888737) (w 0x1e0a42ec49d1949 0x12745d14783893a 0x218e24e898e90c3 0x1da234fc49d0d3d))) (q (q (w 0x12742774769893a 0x1bfe24e86fe89df 0x19c2007c49d001d 0x12740db4671893a) (w 0x1a3624e868c836f 0x2082332c49d0cc9 0x127400c4821893a 0xbe24e802e8033)) (q (w 0x1c4a033c49d00cd 0x84104449d893a 0x1c4e124827d0016 0x1062436c02118b1) (w 0x3143fd48798e22 0x8bc19d40c58192 0xeac03286588193 0x2f4c0d382048677))))))) (q (q (q (q (q (q (w 0x7b60e381ec9107 0x80c5ea81cb0989 0x22862b682230b7a 0x7b2451c07b074d) (w 0x8020f6c2ed00ba 0x22960e9812b16ba 0x2b8a0a1c1eb0285 0x58c40848ad8ace)) (q (w 0xfb405189ea9163 0x22e60d581f48147 0x2d3a45dc5651531 0x174c57748bd8aba) (w 0xa2c16983049183 0x62c0dd86490302 0x1a840fc81f7030a 0x259c25948c38daa))) (q (q (w 0x23163198437193a 0x55c3d58b050fe1 0x22c4447881102c2 0x53c33986228f57) (w 0x1fc61cb83d68ce7 0x1e2a3d5c7ab119d 0x188c60486d50eee 0x20623c5c62f05ae)) (q (w 0x246124811933a 0x233e0de882c9163 0x155c0c981e10aa1 0x1fc51c45518c4a) (w 0x236e1248c5291af 0x13d246ec02f1121 0x13bc44248e38336 0x69e0d3820289df)))) (q (q (q (w 0x25a210c0150841 0x22b2475c1e103ce 0x2212456c2251716 0x18e631d88cd0c72) (w 0x18ee0c6823f0eb9 0x9d2270c4e10981 0x123c38c475d847e 0x56c44248ed8642)) (q (w 0x30ec38c48ef8502 0x23b4190863911e7 0x16843af87ec8643 0x23b611a8ad88c73) (w 0x23d6575835909d9 0x28d247bc7550ef9 0x1c4420d48f98396 0x178413b85fc9203))) (q (q (w 0x206213bc6250a22 0x72c2dd4905973a 0x5f429449078c4a 0x1ec0a7490d82f2) (w 0x245619581149227 0x13962c384e50405 0x161e04080310129 0x20143f28157116d)) (q (w 0x333445b47458e8a 0x25a3a2c7450f3e 0x4f23cfc05f0786 0x88452f47e58176) (w 0x1df248fc1c705ce 0x302455f49218e82 0x812494c5430c56 0x2e1c34141a7834e))))) (q (q (q (q (w 0x7945f883129257 0x2c8a498c1d90627 0x1be464e49378366 0xd9e0ed83669277) (w 0x183a1d2c36d0749 0x10d4371460f9022 0xebc37148118862 0x21e464e493d8766)) (q (w 0xb5c30748798666 0x1dee2dc877a8c1f 0xb9c3e1c7c31119 0xfea49fc2ed0fde) (w 0x111249fc93f0332 0x24fa4a2c3210546 0xa1449fc19919c2 0x80403f87a8928f))) (q (q (w 0xc84182820b02be 0x784101494d911a 0x2534151801892a3 0xb441448c090da6) (w 0x25124a6c9510c4a 0x203a4a2c32105d6 0x74c49f8945129a 0x4ac1fd4951928e)) (q (w 0x247a4a8c951000a 0x26fc00c491f8c4a 0x255649f8af1123e 0x316c3f6875f0e79) (w 0x25660af880e92af 0x63c4aec0810f52 0x22344a882490016 0x8020c7c93f12aa)))) (q (q (q (w 0x71c177895712ba 0x15ac3f6875f0e7a 0x24fc539818f0ada 0x2544124800b046a) (w 0x63e4aa888d0642 0x56e446815b101d 0x63c15287cd12aa 0x63e49f8287128e)) (q (w 0xa943e682a302b5 0x3944a6800a82b7 0x203c4a282e7055a 0x71c16388db02b6) (w 0x56e0c7827b04f2 0x554446427b84fe 0x9ec0cc8854850f 0x9ee0c788db059e))) (q (q (w 0x111600c82eb0889 0x1cf417881550fdd 0x15ac40787ed0ebe 0x15b4222888d0642) (w 0x9ec12582350c4a 0x1ea44ac888c888b 0x80c389807f0442 0x9ec13e84450412)) (q (w 0x12c389427b831e 0x1f0a222c27d0412 0x12c3f782010442 0x255a389c2cb0e5e) (w 0x8410082210642 0x15b42b587130efe 0xb2c11a827d088a 0x63c13d82c71272)))))) (q (q (q (q (q (w 0x9ee0b188cc8403 0x66c2f884c11515 0x9f60e981d5164a 0x2e12100c1c70401) (w 0x1fb443c8a4b085e 0x16d2222c333096e 0x23c41258b250be2 0x299c45788e1088a)) (q (w 0x56c0c780c30ada 0x236c005473d8402 0x56c0c7802704fa 0x23840cd8cbe804f) (w 0x63c06188af088a 0x1314205820102b6 0x23a439e802711e2 0x3ac076800a804f))) (q (q (w 0x3ac01388be81d7 0x21b40054027831e 0x63c2b581d511b6 0x3ac190802681d7) (w 0x9c0ad8c40804f 0x3ae1908818804f 0x313c62082870fdd 0x203c01381d30586)) (q (w 0x1c4a076c15b04fe 0x24fc01380ed03a6 0x3b64908528804f 0x56e43d829110cd) (w 0x201a0c7c37d1109 0x2a0431141d395b2 0x9f62dc85a08403 0x20b2143c55d13a5)))) (q (q (q (w 0x84c0fa437d847e 0x444336814e83eb 0xfac1ea440b8902 0x171a222c4190836) (w 0xb5c307860b07ea 0xe4a2e3cc090eee 0x1dcc5f44393871a 0xd02094c0090252)) (q (w 0x47c09d43418646 0x19b603d83a8823f 0x29e2239c04f08e5 0x76411680830096) (w 0x9e401080611882 0x12c03f8bce8097 0x1862b58bf48097 0x1e22041c4b70c71))) (q (q (w 0x18dc4034639876a 0x5743e44713901e 0xc4239ec80b1192 0x23bc4034773845a) (w 0x1dcc3bfc2810f8a 0x273c46447c38196 0x39413c87c28f93 0x7bc2b741a38346)) (q (w 0x1f0e1098a488adf 0x3c23f8c38d0fe1 0x3272416cb7b170e 0x1c9416248558642) (w 0xb161908885119a 0x2292025c04b0345 0x4ac1fd804b03c2 0x12e4e381a3000a))))) (q (q (q (q (w 0x3c600a84a501e1 0x269a095c41f1335 0x6921fdc1a3039a 0xd941c784210256) (w 0x17e42fb882d07fe 0x310a095c0050c26 0x11bc41685f90182 0x4ac00280f1053a)) (q (w 0x12c0f783fb0586 0x92c12482790346 0x28444f988cc8097 0x3c60ea86208183) (w 0x4ae17380c7058d 0xa8418882270259 0xa20d1ccdf09aa 0xa640387e702a2))) (q (q (w 0x18941d5858f0d39 0x8841798028834b 0xa6110830f0346 0xa400a87730195) (w 0x8bc18841a38546 0x201c4de800e84f3 0xa8634b87c4853b 0x2fa151cb050195)) (q (w 0xa744df800f002a 0x2fe01489c70346 0x5445b582f30fcd 0x271c0d1829d0196) (w 0xa400a87c5017e 0x540ae87d0817f 0x2fc0078633053a 0x3e0d18029138e)))) (q (q (q (w 0x2052014c9c50cad 0x114c15440bf8c5a 0x13c42e78abb19a2 0xee41d341a38aca) (w 0x2f545d88aec853b 0x15e2154c19b0ada 0x1062161c34d069e 0x2a1a6c439019a)) (q (w 0x173437b40b38166 0xe3e31b88ae86cb 0x223a025c04b0509 0xc8444588890106) (w 0x15b40ce85e08107 0x107e115859087f7 0x271a025c04b04fd 0x13ac26044218332))) (q (q (w 0x52229cb6d07be 0x19e438c44eb98be 0x184617886108bef 0x1f7c3ff81530f31) (w 0x12940c3415382d2 0x61e252844082d3 0xc82220c5cd0b59 0x15b42de40298052)) (q (w 0x184e4e283208b7b 0x3c2017c633005d 0x159c44140f1957a 0x1f4619088dc8d2f) (w 0x24c2416c4c9126d 0x1594272486d83c2 0x6de31581b689cb 0x28a24ec6310939))))))))) (q (q (q (q (q (q (q (q (w 0xc6402940a38632 0xc6631b868c80a7 0x1eda2efc6330bbd 0x18a4202462b8c6a) (w 0xbe2ee802e880b 0x1dea319c6310ce1 0x18bc30746298c52 0xee092803a8c1f)) (q (w 0x240a250c3210941 0x28743fd462f86da 0x6430981d08c6b 0x19ec353821e8ce3) (w 0x19c600786708d1b 0x19c44df800f0031 0x202c3a689ca801f 0x664028813101e))) (q (q (w 0x16c2007c7f9001d 0x135415046718d76 0xae015813e8543 0x22b2353c1cb034d) (w 0x2fc403477b8c4a 0x1ede00a80ca817f 0x22423fcc1410e31 0x18d440948838a16)) (q (w 0x56e0ad884c8c6b 0x2f3c00a80811471 0x1894095872d0502 0x337c3db412b8ede) (w 0x88c0b7472d960a 0x146628c880e8f6f 0xb543ee82df10f9 0xb7e199841485ab)))) (q (q (q (w 0x223e2388bbd08e9 0x229613a898b0835 0x216e42d80d91015 0x2232456cb871729) (w 0x1a7c47042bd857a 0x2fcc42d48bf915e 0x1d3420b84151742 0xc3c3bf485b882a)) (q (w 0x1dfc17484d491b7 0xe2c24148dd900e 0x236e46e88da91df 0x236e46d82270efd) (w 0x2cba478c4d5100d 0x47a490c719044e 0xc4197411f8176 0x2c49bc0811263))) (q (q (w 0xbb439782231652 0x1a7a397c8db1242 0x2b9210ac06d042a 0x1da246dc333096e) (w 0xcd42224921837a 0x19be337814e9273 0x14e249fc2a51751 0x18942c5858f09ca)) (q (w 0x251e0b688d0928b 0x6a4a6c0c70595 0x325a4a8c1bb00e6 0xe24291495581a6) (w 0x6ac26d43898702 0x2b44cb4523836a 0x12fc05a40ad849a 0xf64225842692af))))) (q (q (q (q (w 0x99c3684959894a 0x30241cd88610da6 0x52133c2d7037a 0x24ca4aec625034e) (w 0x1be41d4495f837a 0x1fb4290898492c7 0xccc49d83a90036 0x1cac3b087689277)) (q (w 0x2b6c36083288ec3 0x223410c8a488d83 0x23de47b857e8433 0x132c1c28b4b06e5) (w 0xfde1fb810492cf 0x23dc24e870b1221 0x127628583210426 0x127413dc27b101d))) (q (q (w 0x142e3888416893b 0xfda4b5c00716d1 0x18b408943f787fa 0xfc430441138642) (w 0xb7437185c30fb2 0x30243bb86d3060a 0x30243a7857b0a06 0xa642f1839e8c13)) (q (w 0x3944b5439f852e 0x126c65d8cb48bc7 0x30243b585e50a06 0x12cc2ba862892d7) (w 0x182a2bacc090e36 0x9646894979958a 0x32c44bc85431096 0x17940da8503196a)))) (q (q (q (w 0x1f843eb87e91086 0x1ddc3b584790b72 0x18c43f6875f1812 0x3c65d87da836b) (w 0x32d41cf82598fbe 0x1d3c3bb81b50886 0x1f843eb87e91812 0x6d623c85b90c62)) (q (w 0x1f5c3f482d504b1 0x13fc3f942598bfe 0x27f4686827085ab 0x1934007825b0fb6) (w 0x12e449482dd0fbe 0x1fb435c875f01f2 0x179c62385050c46 0x1c9c3818c090ed6))) (q (q (w 0x110c65a8cb10d56 0x11f40da82d5086e 0x1f843eb87e908f2 0x1f9c3f985b90c62) (w 0x212c12d8d1281f3 0x18c42f38c470a0a 0xabc17141b58b72 0x6d41cf825f04b2)) (q (w 0x151c37186c70d9e 0x18a43a787770ebe 0x1fa460487ed18c6 0x6dc31887e10fae) (w 0x110c604876b0b72 0x1f9c3f98631087e 0x15d448541b581f2 0x1f9c07c81b51812)))))) (q (q (q (q (q (w 0x3e63f985b90c62 0x250449986151971 0x6c25d41b5837a 0x19140c086810c2a) (w 0x6f452181b5041e 0x2054420880e836b 0x109c33885f884b3 0xb5625283d90b9e)) (q (w 0xe9a171c56d11c5 0x24541d3439f80ca 0x2f220ffc06503fe 0x1d9c2e34443925e) (w 0x334c31f85990b8f 0x1d042a18bc10a4a 0x24a4311865510a6 0x18fc2e3459985ae))) (q (q (w 0xe1c1a9897c8b8f 0x1b443c4857b051e 0x188c36a88530eaa 0x183c16b892907ea) (w 0x5f429243878a86 0x12943c3462982f2 0x79c01c85928c63 0xfbc1ea403983d2)) (q (w 0xccc21b841883cf 0x19c62b387468c9b 0x1642367c7790f95 0x10240a1470391ea) (w 0x6640cd802e8813 0x1d1e38484448333 0x80a274c4e90c4d 0x13c2b6819b0326)))) (q (q (q (w 0x13dc0ff41939392 0x64e0c9800a83ff 0x21600482230109 0x64a0b2c13b02c9) (w 0x66c4e48203010a 0x3843bf40858ada 0x265c04281d70016 0x845764085801e)) (q (w 0x15b40cd8997010a 0x25a40ff857e8043 0xee4604877d0e9e 0x88c3cc88810416) (w 0x8940ec888d1392 0x21600788350642 0x66c04281cb0405 0x21600788350ada))) (q (q (w 0x66c1018bf91845 0x7944da41938ada 0x8425f819303b2 0x860078835010a) (w 0x1df44b48ac9074d 0x66c1908c271102 0x15b403282e30656 0x3c41a8021098a)) (q (w 0x66c0b48bd4810b 0x17cc00788350ada 0x15b45d885d1010a 0x20d42bb8021098a) (w 0x2ec45d3800b001e 0x13140cd81fd009a 0x3c41a856d0042 0x20d42b6819b15da))))) (q (q (q (q (w 0x384156404d801e 0xa72042c00f0016 0x223444087990886 0x19410582250446) (w 0xcac02689c90406 0x13142e882e309ee 0x20d42b6819b0642 0x15da010c00f0042)) (q (w 0x3c5e7404d844a 0x3c111883482d3 0x7740b2419382d2 0x29c07080ad03b6) (w 0x84005824d132e 0x15b40cd8203124e 0x20d40b481930b7a 0xf7c3ab40a7801e))) (q (q (w 0x318a056c7ab0b6e 0x16e4494416585b6 0x179c181857e82d3 0x2dec16a83288327) (w 0x77616087aa83af 0x1f120fec5410c1d 0x6f442e417182e2 0x8dc11e81b483ff)) (q (w 0x7fc3508741047e 0x1eaa0dac6230efa 0x27143e6429d96da 0x2c2c48242ad8c6e) (w 0xc3a160c23f06fa 0x212c3c142d588ce 0x179c25684a9087e 0x1dac38d85b909fe)))) (q (q (q (w 0xb8e3168c090eee 0xab631682ad0fa5 0xc3a1dcc25f0c89 0x215a21fc22105d6) (w 0x1f12221c85f0c6e 0x21b453742ad855a 0x119e175800f061e 0x204c3d6816111a1)) (q (w 0x17a43578ad88ba3 0x17ce0b084370f2a 0x2b6406c80690cdd 0x17ce2f988570f42) (w 0x248c21b871f0965 0x16dc2e885f3100e 0xb1c4df8619046a 0xa9c0f2810f08ee))) (q (q (w 0xc1c4c080c70512 0xc341878b31129a 0x3c4e382eb0e8a 0x229a163c467087e) (w 0x215c3d088cd042a 0x856060883d1192 0x2e5a21fc2a111e1 0x271c4e281a10c6e)) (q (w 0x232c31b81128343 0x21bc316865e8227 0x6f40f783210342 0x1b445f41a18226) (w 0xc82233c85f0f52 0xc4c18745f39662 0x17cc27189bf05d6 0x6e4190800f0342))))))) (q (q (q (q (q (q (w 0x232431688e68343 0x17ce17383208627 0xd42156c2ad0641 0x219230cc933121e) (w 0xc8400788570c5a 0x19be53a86188cbf 0x138c357c22f0641 0xc84007841c8e3f)) (q (w 0x26fc1b2825306ca 0x1c7c3578321001e 0x1076187832084a7 0x1ec32b425384a6) (w 0xc82309c613017e 0x1c7e12986af85ea 0xda40c689f10625 0xda632f81d105a2))) (q (q (w 0x18b6437862d10f9 0x18b22f9c5f304a5 0x184c38f85f306d2 0xda60898253046a) (w 0x17ce19082f509c5 0x1072129c25306d2 0xa821b4c321045e 0xd7c05f83210e96)) (q (w 0x2fe19081d106d2 0x2fa1afc5b50f55 0x31ea05fc321138a 0x18dc437436983b2) (w 0x18dc3f3461390ee 0x44433c871f8fde 0x168c08783cb0e26 0x1eac309823f057e)))) (q (q (q (w 0x3c4df844306ca 0x2fc37b85b70c4a 0x7dc34c89f912e6 0x10741b481a10416) (w 0x2fc271832104a6 0x10763b182b8857f 0xf2c25a859d06bd 0x1d0605f84e28b3b)) (q (w 0x1b144c18a6503ed 0x26fa362c1a10642 0x138463a4757817e 0xae411f87ab1366) (w 0xa9c22186130d8a 0x94c0d0800f0eae 0x1d0417582d1017e 0x1c4a175c321057e))) (q (q (w 0x1c7c156815182a2 0xafc3a082f7017e 0xc8215fc2eb0642 0x324c15f42eb845a) (w 0xafc389807b071e 0x16dc33742bf817e 0x15cc358863b0512 0x1cfc2948525062e)) (q (w 0x12dc30c86990992 0x238217bc5dd1266 0xc321c7c8c90c6e 0x2d9c37b83210bde) (w 0x3c30982f7071e 0x1eac10582bf0342 0xda405f8365098a 0xc3c19081ef04a6))))) (q (q (q (q (w 0x3c22181130642 0xc8417a80bf0642 0x2fc27180bf137e 0x6861e5850a8227) (w 0xa2129c9610f55 0xa635a8925130e 0x130c18581ad0f0d 0xca42e7822f0aa6)) (q (w 0x44c289850d0bde 0x8bc59f41ad8642 0x6b415fc5630642 0x277418541ad8226) (w 0xafc06485ef071a 0xc9c1908563045e 0x1d12064c113035a 0xd9c18541ad8c62))) (q (q (w 0xbde190822f0226 0x1be432b83330745 0x136c0eb87310e8a 0xe3417b84b50986) (w 0xc2c0ed853b06da 0x13dc2b18b77175a 0x63404d83ab057e 0x154c1178c110626)) (q (w 0xc844e2865f0226 0x1ae44d7874483af 0x136c3c38733094a 0xa45d242f7896a) (w 0x324007802d0f56 0xab417b8a5d0c5a 0x13dc189818d054e 0x154c1178c11057e)))) (q (q (q (w 0xc844e281130cbe 0x44c0d681d70512 0x138c2ab81128053 0x54438f40c98052) (w 0xab42ab861d091e 0x44c271830b054e 0x17ca0a8c3210052 0x22b406541ad8052)) (q (w 0x7641eb8461123a 0x266424582eb089a 0x544064861d17e2 0xc84252829b035a) (w 0x326089802909c6 0x85431b8467115d 0x7bc105822d0182 0x3c06487450052))) (q (q (w 0xc8417a830f0642 0xc3a064c02909c6 0xbd4064829b0aa2 0xa427183210226) (w 0x1abc11786ce8053 0x26fc0e883210226 0x26544e340298052 0x138c19080290193)) (q (w 0x1dd454b4029817e 0xc0c33240bf948a 0x1d3c28183b30afe 0x24e2089c0291812) (w 0x337c15040018002 0x24dc4a44151831e 0x2f3c25788d70446 0x58c3128151123e)))))) (q (q (q (q (q (w 0xa8417482d4835b 0x58c0d68015031e 0x237458787ce831f 0x8d425287fb018a) (w 0xa400a824b031e 0x5c60b887bc818b 0x31600a80c50efd 0x31448f872f179d)) (q (w 0x1dfa062c12b031e 0x1cb426a412b802a 0x4ae00a812b031f 0x15da0c7c18f0efd) (w 0x2fec42341ad8446 0x189411a824d19a6 0x15a0e8c00f0ffe 0x72403f88b108ca))) (q (q (w 0x7440e4c5b501e6 0x6b4260822300ba 0x189425788150ffa 0xa94007812b018a) (w 0x291c00541ad831e 0x724312824d1846 0xa9449a862500ba 0x29c260800f095e)) (q (w 0x6b40b1822303de 0x3c5e7818f0256 0x2f3c396812c835b 0x7461138b3a8393) (w 0x75e09582230391 0x6e42de839f1071 0x6cc2cc880b1596 0x9643c48803093e)))) (q (q (q (w 0x12ac254847d08f2 0x3274307870d0df2 0x165440786d90fda 0x75c25287450bba) (w 0x20343fb88011012 0x1ff440a81ad0ff6 0x7240e887ff018a 0x856014812b031e)) (q (w 0x334c11a8a0309e1 0x68c26081a70372 0x1ffc40a87fd042a 0x74406281ad0c4a) (w 0x75c095818f0392 0x93c2e784f0842b 0x96631281a30982 0x1940c1896d029d))) (q (q (w 0x18940dc82050406 0x13441618508840b 0x1e2442086e50366 0x16dc0db84ab0952) (w 0x2f0442c84b5049e 0x25cc3a7864f040a 0x3ac60487ed0ca6 0x9644468c9d0a86)) (q (w 0x2074449886701b2 0x8540b1855b109e 0x12943a285dd03ae 0x7240e881ad018a) (w 0x316014812b031e 0x23da095c0290f19 0x5dc359418f8052 0x2b020d6c17902f6))))) (q (q (q (q (w 0x7cc10041c980fe 0x75e014837d047e 0x1eaa0f9c9b50f55 0x165412b420187be) (w 0x95e2d687aa842b 0x1eaa12cc5b10f55 0x16542eb42a1897e 0xafe4a487aa855b)) (q (w 0x1eaa16ac5950989 0xa418242eb8b56 0x9562ca825485ef 0x17a2182c5cd0f55) (w 0xa42f5430b8052 0xc4e01485e4861b 0x1eaa190c0290bcd 0xf743d5436587b2))) (q (q (w 0xda62ca83e686cf 0x1eaa1c6c3e50f55 0xa42be438f87c6 0xece0148578873f) (w 0x182a1ecc0290af5 0xa425943dd8052 0xf8e014860c87bf 0x1eaa125c24b0f55)) (q (w 0x9343d543e58b9e 0xf9e014857e849b 0x130a221c98d0f55 0x1654510444d8b2a) (w 0x119e54387aa88c3 0x1f3a259c6e10f55 0x29cc3d544bf8052 0xa5601482948987)))) (q (q (q (w 0x1eaa262c0290dc9 0xa460444d19576 0x138601487d889ab 0x188a271c02916ad) (w 0xa43f6450b8052 0x154e01488188a77 0x1df22abc0291939 0x121c3d5455b8052)) (q (w 0x15ce47e87aa890f 0x1eaa298c5950a61 0x2de43d54579902e 0xb601687aa8af7) (w 0x2df22aac5550f55 0x2c443d5457d8b2a 0xfa601483e88aff 0x1eaa2ccc0290e41))) (q (q (w 0xa40bf45ab97a2 0x125e24b87aa82ff 0x1eaa2d6c5950ba9 0x2fc43d545b1964a) (w 0x173663a87aa8b6b 0x1eaa2e7cb5f0f55 0x2bfc3d5405580aa 0x175e014872a8bab)) (q (w 0x1eaa1b0c3610f55 0x16541eb435b86b6 0xd761ae87aa87af 0x1eaa1cdc0290735) (w 0x1a0c3d545e599fa 0x17a633187aa8bcf 0x14521f9c02907e5 0xa442e45158b2a)))))))) (q (q (q (q (q (q (q (w 0x17be01488608bd7 0x218a2f9c029187d 0xa463f460b8052 0x184e01487688c1b) (w 0x1eaa30cc0290f01 0xa437f424f849e 0x18b62ca87388c47 0x211231bc0290cc9)) (q (w 0xa4033463b8052 0x195e36687aa80cf 0x1eaa32fc5950e85 0xa400d40b5816a) (w 0xf261e487aa8037 0x1eaa0c3c1870f55 0x139c3d5405180a2 0x18ae31587aa89cf))) (q (q (w 0x1eaa08ac5950229 0x16541fc466394ee 0x199601488c287f3 0x1eaa220c4410f55) (w 0x104c3d5466f9372 0x1a0e2ca88a08827 0xdf2357c92b0f55 0xa443c437d8052)) (q (w 0x3b601480ec8d63 0x1eaa339c0290ce5 0x165463341a38346 0x20e2ca80828d67) (w 0x1fc2161c0290585 0x165439146c58b2a 0x114e22987aa8d9b 0x1eaa367c0291209)))) (q (q (q (w 0x165444746e18ee2 0x17662ec87aa8dcb 0x233a212c4250f55 0xa45b246f78052) (w 0x1c4e01489508dff 0x1d8238fc0291241 0x255c3d547218052 0x1b0636087aa8e47)) (q (w 0x24ea2bac0290ae9 0xa41c3472b8052 0x178e2ca85e2870f 0x1eaa39cca830f55) (w 0xa4304474192b2 0x1d0e014896a8c13 0x171a133c02904cd 0x13a43d545c78052))) (q (q (w 0x862ca802089d3 0x7fa0c9c0290325 0xa40da41ff8052 0xa601482c0836b) (w 0x1a22062c0c50f55 0x12dc66542c188aa 0x98c36745958ab6 0x142c32a823b0a9a)) (q (w 0x21cc1a8884c84c7 0x15841a1468990ea 0x213c11f80828687 0x222c1a8884e8107) (w 0x8fc25f43519112 0x1d5e11f86f68ac3 0x1fea3b0c077029d 0x11fc0b2476982ae))))) (q (q (q (q (w 0x215c3b487da82cb 0x162447783dc8ed3 0x1c3429d47718b72 0x1df627b85928eeb) (w 0x213a3c0cbdf0f29 0x1e043b487c7160a 0x1e0611a82588ed3 0x54a3c1c3cb04ad)) (q (w 0x1e362478231045e 0x12541db82110d3d 0x156a108c8b30f5a 0x164c27b8987124a) (w 0x22cc4488211078a 0x234442488e5138a 0x2ddc2b285670e8a 0xf142c942118aba))) (q (q (w 0x18ac03684f70f42 0x2efc464853b0e56 0x99444288cb114e 0xeac3be84dc80db) (w 0xccc29d88c51496 0x159c4e3818d08ee 0x12564cc855d16ee 0x18ae3f5816d1111)) (q (w 0x271c036852d092a 0x159c2b28211138a 0x1d143c68b770ef2 0x1b64cc848f0aba) (w 0x296c2c9823102a5 0x2664036835d06c2 0x11ba036c48f0aba 0x1052108c5cf016a)))) (q (q (q (w 0x1d1427082910b5e 0x10021aec53b0e1a 0x1c4c4ad8237041a 0xe6c17b89fb12aa) (w 0x232c4538bbf1192 0x10dc21e8885133e 0x1b54132874506ba 0x292c28586b90d42)) (q (w 0x251c448435d8a76 0x2f744e3835d0fe6 0x2fbc10883cb0402 0x30ec14386250ac6) (w 0x2b9c2db82f505a2 0x18740f0826516fe 0x54a108c55d00da 0x159445e828787a6))) (q (q (w 0xbd461d84870422 0x1b62ae806d0c3a 0x147428985830b25 0xc142da848b03c2) (w 0x1b62ae806d0bb2 0x144c0a983c5173d 0x2714247855d1332 0xd7608786228423)) (q (w 0x271461d84f102a5 0x54e1088ae70ba6 0x168c08783cb166d 0x271c344823f0c46) (w 0x144c0a986250ace 0x292c2db826509ee 0x1134516853b0ebe 0xb4457389f103b6)))))) (q (q (q (q (q (w 0x8445bf855d0c3a 0xa1c2c9415380da 0x2b9c0f085d302a6 0x1574108861d1876) (w 0x5b44374153938a 0x237a108c8670fba 0xe6c690888b0692 0x1954108823f0572)) (q (w 0x197c4e3850b0d72 0xb444e2844d17ba 0x54c2d682f905de 0x51c377428780da) (w 0xa1c2b281e118d6 0x54c2d682d10c46 0xd26036850b0d72 0xa4438a81111025))) (q (q (w 0xb4413286230692 0x1b40a985ad05f2 0xd8608886228693 0x27141a487df0dde) (w 0xa1c2b282f905a2 0x1b40a985ad03c2 0xbe417789c50422 0x1b603681530b5a)) (q (w 0xe447580350a2d 0x2e943fe403983c2 0xeec1ef41539912 0x9c400b826e8423) (w 0x8c402e8096802f 0x123c4e2871884e3 0xbbe288866e850f 0x19ca1a4c4370c65)))) (q (q (q (w 0x15642d041d783ae 0x5ac38c43c58972 0x18ac4644401864a 0x2d4057835a887b) (w 0x1e02057c57b053a 0xfd42cc446f8b6e 0xcc426c43cd879a 0x2ac12a433186a6)) (q (w 0xb521fac2c9027e 0x81c10189db0396 0x1ae4285448b8c4a 0x29a289c275092b) (w 0xb544ed44ef89de 0x1894101820703aa 0x142c36a82f683ab 0x29144ce8552840f))) (q (q (w 0x14762a185948a2f 0x204c21b8775082d 0x13dc1f3452d900a 0x15ee48085568abb) (w 0x1eea2c9c69111f5 0x1eba2cac7fd02ba 0x1e8c3c887a7036a 0x7e22d1c7970f36)) (q (w 0x1be435083a718da 0x25ea2d6c5570a16 0x140778a6d01f6 0x164a002c125001e) (w 0x3be190830d0b72 0x14c207dc2330f3d 0x2162186c32706ee 0xa9c0a84321896a))))) (q (q (q (q (w 0x21ba193c2fd02a3 0xc9c352436186c2 0x95a2dac807064f 0x2dc67f862b8b6e) (w 0x309c2d588c904a2 0x6e40e38525096a 0x234400788cd0406 0x2de4ca82210512)) (q (w 0x8d406184a508a5 0x322413782730e8a 0xa2440380b70306 0x14ec32789170e4a) (w 0x16d44ca85530e7e 0x2de465800f10ae 0x1f9c11a848110dd 0xc3c66f85ab05ce))) (q (q (w 0x88440380b714ce 0x2654285865511a6 0x2c340b440b78b6a 0x8844ca88d3016e) (w 0x16d446888cb119a 0x8fc2d540b78d4a 0x1f9c08889b1046a 0x215c4e98cdf09ca)) (q (w 0xa241688807001e 0x7bc4e185ff10de 0x60c0f4858b0b1e 0xc4459881db17a6) (w 0x2dc114830f0ace 0x114c608869688a7 0x8a418781e903b6 0xb2205bc00f016e)))) (q (q (q (w 0x114e16882ff11da 0x2b620f6c22303d9 0xf2c1294481933e 0x12fc3888235082e) (w 0x1ff2066c0cd0aae 0x1cbc0b942538b66 0x13961178c1082e7 0xc5c4e381bd01d9)) (q (w 0xea22c5c8690636 0x3b437c81b919f2 0x8a444a85b38aae 0xc5c18a8b310b16) (w 0x16ca2c5c5650636 0x16ce18d8317062a 0x1be41d4808b0745 0x1e6c18b83150aae))) (q (q (w 0x22e2b285b30456 0x1be42d9c66d1001 0x271c18b831510aa 0x22e44a858b0116) (w 0x162e0b18cdf10fd 0x16d659c8121027d 0x1f822c5c58b1131 0x162e44c858b02ae)) (q (w 0x162c00a815d0f7d 0x22c44e87871132 0x107c3cd408b9002 0x136403583ab09ee) (w 0x25a449283a90746 0xc5406c88210e1e 0x226c44b831b062e 0x16ca035c8010116))))))) (q (q (q (q (q (q (w 0x137c39886f9062e 0xc5418d8837031a 0x22e44a808b1136 0x22542b383a100d5) (w 0x123c200406b8116 0x25a448188988117 0x225418b83150ab6 0x2002035c06b113e)) (q (w 0x2144007887f02c6 0xf9a035c89900d6 0x7a41874315876a 0x8840e581a703e6) (w 0xaae00782ab002a 0x163a18bc2ed1651 0x143c279431b87a6 0x107e1c883288803))) (q (q (w 0x129419486c11769 0xd14100842c8b17 0xd94213442d894a 0xd9625286c10b16) (w 0x1541ad80b30539 0x15a421683650722 0x1cc31e40558542 0x2092059c06b00f2)) (q (w 0xa760bb817d16e2 0x2ac29c81430e31 0xfec00581cb120e 0x11a41f2832906be) (w 0x16141bb845d08ca 0x18941508425005a 0x2ae24c878e805b 0x21520a1c161101d)))) (q (q (q (w 0x22321adc8a30df2 0x9ec4464365844e 0xe4639d850684f7 0x9d42ac81910c91) (w 0xfee03580d915b2 0x9b61f4826d0835 0xc22212c2d10571 0x19ca1e7c203079e)) (q (w 0x27ba213c80f0a32 0x1ac374442d80d6 0x141e03586428933 0x1922001c06b0005) (w 0x1ac325451980d6 0x121603584848b17 0x1aaa2c7c06b0d8d 0x1ac37145b380d6))) (q (q (w 0x1926035867e8c87 0x190231ec06b0c79 0x1ac415464180d6 0x19fe03586ea8c97) (w 0x120a344c06b1065 0x1ac53d448380d6 0x5fe035817e8d23 0x32c234bc06b18d1)) (q (w 0x1ac24f46ab80d6 0x1b1e0358cb4893f 0x18522f5c06b0bd5 0x1ac067461580d6) (w 0x1b8e0358762819f 0x152a374c06b1989 0x1ac08e454b80d6 0x1836035860c823b))))) (q (q (q (q (w 0x1992375c06b0f15 0x1ac408466580d6 0x1c3e035893c8ddf 0xe1a38ac06b0e41) (w 0x1ac304438780d6 0x1c8603587428c13 0x10720dac06b0369 0x1ac171441d80d6)) (q (w 0x7fe03581fe85c7 0x198a035c06b0ee1 0x11bc25f4663824e 0x129439c446f89c2) (w 0x13be00784ee8e63 0x23e2002c0090009 0x159459e40098ad6 0x1a9e2b586a68e73))) (q (q (w 0x1e3a15ac2b503ed 0x204a2d1c7a90b46 0x203c3c7880b0d86 0xd5c49183468d87) (w 0xd1e0b0880f101a 0xa944e481d90aed 0x58c4494357802a 0x70c39688928e87)) (q (w 0x1cb6469881502c6 0x224a3b1c63d0b65 0x5840b187af160a 0x1dc640a88d30386) (w 0xcac06186511395 0x14aa2b9c5730e62 0x166c1854651824a 0x134c1ec459b8522)))) (q (q (q (w 0x134e26a85ef0e9e 0x1e0a398c0810ce1 0x1dd63b682df0b6e 0xaea0e0c3710381) (w 0x19123bcc2b90086 0x8ac1b2477d8c7a 0x50e0a187a886cb 0x1ff23c0c2a10b9d)) (q (w 0x20523c1c86702c6 0xbe40a247438e86 0x22c468f478b80ba 0x2f449b805d027a) (w 0x2a09ec4af0502 0xa04049858700b2 0xa065e78bfb095e 0x1fdc31a84ff093d))) (q (q (w 0x155c26286f90e22 0xa02257c333086e 0xae2140cbcf07a6 0x193c32a8c6b05fe) (w 0x161e11f853b0a16 0xf023c6c0c304e9 0x155a324c6490dfa 0x205237ec33312c6)) (q (w 0x8845e7479189fe 0x38c59547958446 0xa0611582808f37 0x12fa3d1cbef0b55) (w 0xac611f86230562 0x5be113816f016d 0x168431e84cd0c89 0x1ea60bc823f0376)))))) (q (q (q (q (w 0xaec30981bb0dc5 0x144a15dc50b0caa 0x2c1421f4513977e 0x3e43f740cb8196) (w 0xbec33940f98fea 0x33c33947ab83ae 0x1e2e05d878a819f 0x2c0a2810308ad)) (q (w 0xcbc59c84a500ba 0x129400580310682 0x3fc4a980968f5b 0x4940a0813b1672) (w 0x129402e87ad000a 0x3fe17983090196 0x2ec2da844f1819 0x32c17980ff01c6))) (q (q (w 0x8fc36740ff845a 0x18cc21785728277 0xb8c1708c628ae7 0x6342b942e188fe) (w 0xb6c28b8c651016 0x203c3fb847f05c2 0x2bc5338bef138e 0xd543b484a50c4e)) (q (w 0x70c1aa81650faa 0xa9c409816b060e 0x201c065800f0512 0x12ca16dc0ff0faa) (w 0x16ac12883db071e 0xb6c3b94251894a 0x90e12188ca85b7 0x51c35c8cdb17a5)))) (q (w 0x7fc2eb850b138e 0xd543eb87e9047e 0xb86007876902ae 0xb84171c3610fcd) (w 0xb8600787690486 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089502813672095751),(1,1805962143481282566),(2,106113409409163),(4,129204361502862),(7,1581239),(9,747804643539490373091471999016),(10,14966702233),(11,767611684168065468537604784168),(12,108208011521560239841525790),(13,463901001343385614),(16,1040432126954569774),(19,1080966727188471920),(20,67103500078485134052352042),(21,120956816408724),(22,616565172479421906699825832050),(23,8486502173637977514081),(27,128102769434758),(28,9150670557826466160785),(29,8892118859784725340299),(36,792727552393306248),(37,1121499123901980838),(38,1085494516138827951),(40,6936818045460960821362),(41,2332724718724998253256490438705158),(42,1058472920454709362),(48,1058470170803527855),(51,74962256289212361784475745),(53,63140865400600210235890982374546571292),(54,16980516919),(65,579425458704555253046377447483),(66,9150418327106449653894),(69,2072797),(72,9187437916593593720982),(77,1085497268340654256),(81,2028471242300489109506482273075206),(83,127005874454574),(84,990895282651816076),(85,826987471372606326464984768542),(86,777493448171743155237014700091),(87,1017931725769457778),(89,14351922699557398528015),(90,124255217016946),(91,128655813894240),(92,63475173277808086433841299),(95,7708211981450365066373799678328892),(96,16107307089),(98,9298280538114655928417),(99,12953551019),(100,16980123694),(101,1581208),(102,626472919716927443170583044121),(103,117570065252510226796625930),(106,282281160255058913433468862503),(111,1666466567536140338),(117,3408064),(118,58830449360938),(119,931007081019790585770514645048),(120,129207784399023),(121,828762948696744074),(124,9298276037809067155484),(125,8892253987565024190600),(127,118210453282961),(132,16980123832),(137,4464621020979418177601),(138,1044962120431878259),(142,17530678889124769464139782),(143,6936818031167041331340),(148,128657760149651),(149,11806425149670160793647),(150,10470162529),(156,16980123805),(157,522480784196984887),(158,589325957479097578754084577377),(161,131951059927137),(167,1288046537603203086),(168,9187347845152009355295),(169,93698613726890970654892070),(172,131954281152609),(173,9150449853955188408377),(178,4612231017210728374301),(179,1117010367815032890),(180,4612231017211802509372),(181,16980123793),(183,869290945081860192),(184,12886147096),(185,102816081780766),(191,155186539809358292502740654338078587346978),(192,1819509228529057826),(195,120960709116018),(199,62129386946608),(201,931042135182645058132087799873),(202,10847144907794660253702),(203,10847144912192706764806),(204,8191178623677325320289),(208,1932160244524965910),(209,75264524642091273383190642),(210,8707867602271345451038),(211,8781686107067412504746),(214,247723820377620494),(218,2535581007247792588184223685558303),(219,563013732679901276),(224,13355924648407215857675),(225,16912711804),(226,1342130966965346314),(228,61057211016662830317445259),(232,1121502421832638609),(233,11437413719096663924786),(234,571995703660337936026660290675),(235,34758794277445106609111062),(238,9335174026812032729202),(241,100949475365906288218857486),(243,1522281003132542994),(246,1062952328141971601),(249,1062978720179241074),(250,11142342363015744405542),(254,1067421837338091579),(255,2535566149850188328264132368547871),(256,14430134386),(258,51513386157986591166732587204241252374),(259,35738154893360),(264,12987016787981905887309),(266,102266595065971),(268,7464521003396424265348751452274735),(269,247607352588871974385606737936),(270,277328793864097632645758074896),(289,15704752234),(290,13355929156955920621615),(291,11289920815357093109778),(293,102816619585650),(294,100617327632498),(295,1099002566376079474),(296,623996741539544463061388828786),(297,106114616606750),(298,100067571810419),(299,134155586912370),(300,134154512908402),(305,4243233067197262110767),(307,37782879758955350617096239),(309,12027736546106740891654),(310,6936868843000473018281953585455155),(312,1085481869942857864),(315,616563963369134864528970277043),(316,16174817464),(317,16107700336),(318,13651153631026661310514),(320,72845602916056006147580001),(323,16980517085),(330,544983387359035417),(333,15772475614),(334,1612415116274950179),(336,129208120270962),(337,12953297048),(340,1040455773099319471),(341,74962182524754615510442098),(342,136355885252723),(344,7120961158848318750742),(346,91276150149420264703877134),(349,247606143921333798935885725702),(350,1080969470195408960),(351,842271545871089778),(352,75263048690874751508447377),(353,1657386792527667271),(354,911200040096166707217247764527),(355,139102583791803),(362,15705333875),(365,118210453184542),(366,123617277192009961460531234),(367,12618036865563303231567),(368,328071085545627007966370769863833727500319),(369,56220806514197991736664095),(373,124808731189362),(375,9335174024612338540658),(379,1441187618913452080),(381,102258474082319),(386,139104933027954),(387,12953542801),(389,1693419988130136120),(390,8670969634721407541363),(393,1693419988130267224),(394,13577312602189237706800),(395,102816082534547),(396,37783396483986388673036367),(397,8892402629995918655633),(400,1022385842474016810),(402,1278096),(403,136902151102495),(407,792719855811936392),(408,13208332681419567013961),(411,109417084915129649931599914),(413,12323366372182095224911),(414,106115422830749),(416,999917328266371207),(417,1139544859902279837),(419,911200040096166680828498534417),(420,4464621029226963460152),(422,12618009843414642122777),(424,7261682063566002567025611843829807),(426,102265051160634),(427,9187519002829107961998),(429,7083910055710064762911),(430,698121168188039223),(431,124258908258418),(434,797233351043711040),(435,14295916658),(436,963886882650996851),(437,7969930299079226622057),(441,1486230763086635018),(442,1486246156249423882),(446,517946396431958042),(451,20771479611373917103784108114372329506),(452,1630361895557537869),(454,14161174642),(456,15053047625036465766440),(457,923349533773119624),(458,1085498366912733360),(461,481918149437308975),(463,1657386792527724592),(464,1949911),(465,1504246261309063238),(466,1504313881341321230),(467,1504246261309030414),(468,1504245711217672206),(470,9150666051479267631279),(472,4237642543515028428393852329292736487647207458),(473,1657386792527921232),(476,14315123794700279283746),(482,8195009662498524297147389449748519),(483,12953559184),(484,1053964373361074290),(486,517967839459205205),(487,6369265933342784345085024506699826),(489,132505379938449),(490,1522279351851835410),(491,1062978718233084019),(492,1657386792527921200),(494,1711436585663037500),(495,1585320401323098192),(497,1711436585662906428),(498,136905641074802),(499,1657386792259289136),(500,517972787932479526),(505,931043344219167655751412285492),(506,66497856896849515814010995),(507,959382729375531144),(508,70730351765679526212878451),(509,51509958133631061579194127011230662666),(512,8892402627246401568934),(513,8117544790661948219532),(514,511845831598309714870363812961930837426223),(515,106115221397649),(516,74055451198996003905839258),(517,37781108803954885181751310),(521,76473745654662473360932978),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(526,6368924221690545846915624010334214),(527,8781708649257221292202),(528,100616522227758),(530,1414234190802993194),(531,1080925486374404118),(532,91276076326414622486913038),(534,264949393471234821048244518918),(542,126456723374182),(543,1278104),(544,1139547610090717298),(545,118211057238130),(546,103375628089502813068115986),(547,11142698173774585741350),(550,15436898419),(553,767579347320991777959719657503),(555,999917878961627271),(556,1139543212648366288),(557,1080943080641011759),(559,9664471118),(560,136355885293683),(561,16107405424),(563,1017935575871864946),(567,63473070155292609173970966),(569,990907377078362251),(573,139104597401793),(576,6288161053426657768778425201737759),(577,30226687684108831536250908),(578,37480390175749196260900892),(579,139104060350578),(581,69823694294468798325244019),(584,139103053611165),(586,311),(587,118761685311602),(588,14942407690241203429452),(589,508960090381549647),(590,74962256289195862197280815),(591,56831271426894235268499945912483307554),(592,8486367065094702358570),(593,132504104665233),(595,12618009843415447429145),(599,2765553771718065055210284430848821331445276727),(600,139101107101850),(601,9298276030116244635762),(604,194620672491619),(605,194621209362531),(606,194621209395299),(607,30790016974870),(609,842273746773524594),(610,396364600662482975),(616,9187564043225643262066),(617,34156139364758386114945066),(618,413),(624,66528238829624),(625,931039717331005828323848421448),(626,1121528814205984961),(627,1139547610694262898),(628,76171477220684131839893618),(629,8523400165938068603033),(631,127008559784000),(632,1121528814340046993),(639,563016481593032760),(643,1787947744971800582),(644,36271648864101102147403810),(645,432),(649,69519949675059811975553046),(650,9298280541413661147251),(651,563012083009683516),(652,1823976541990764550),(654,4612203994514123972650),(657,1612345298024603689),(661,999910181373714586),(662,9150548884212012007446),(663,9664061455),(664,8191345278307035332723),(666,106115422896285),(669,420),(674,1572942),(676,33853944816841031007141922),(677,4575283480919710269512),(678,11585037196439035723823),(680,139103993323697),(681,416),(682,129208120066162),(683,428),(684,222109201014823),(685,424),(686,1657452763560935472),(687,1085481869942857870),(688,517946396499173398),(695,1080995317913796655),(698,309521584070648512699276427352),(699,1040432681274704047),(700,999920074092601458),(701,47834259308566),(702,6899902034917157068915),(703,8671010165468786425970),(704,1612413468148555814),(705,9335174031760506552529),(706,129207784300683),(707,4243043903368260304918),(708,14020088512500852293692),(709,1841990940500246534),(711,1824012830304206920),(713,1135043459901522009),(714,102264782725178),(716,63779392733266),(717,7626953570371634206016490975977494),(718,97863179329587),(719,15705047146),(721,623994323982922511494930620432),(723,1396214294466838550),(724,1071983716048068679),(725,1135043460707270770),(726,69519949603010464140615694),(727,1035945574924869696),(728,842274297670320242),(729,1747451636638908488),(733,1071985919098593450),(734,1040428282691068039),(735,1139540462862344349),(739,170161124192880507379636556270046649131042),(740,1085494517279621265),(741,8228076619823022727334),(742,1139547610493157490),(743,8338874179505261527154),(744,16644178040),(746,1139547610761724018),(747,32989308665882),(748,139104932823154),(751,37783396483988587696324687),(752,1071983720075436198),(753,6863013050369298194547),(754,1139547609687883890),(755,1139547609419415666),(756,9335174029561080250482),(757,2535548806298001085418097323819039),(758,869292045398917268),(759,26391433527334),(760,116009685147786),(761,206716307021912),(762,105557411618831),(763,1139532765609853082),(772,170161290326085189071339062072786997805090),(773,463901001410535438),(774,63140865388219903370051416335550390344),(775,563009333223759931),(776,139100771729565),(777,32989308600346),(778,14942074387581001416719),(780,34760565381070958293868591),(784,1062978719843737770),(785,517946946456313882),(788,199018853261347),(789,124258907758706),(790,8486340044604436758643),(791,12323339334091253866566),(792,16175161559),(793,544997684231733304),(794,1116998272918429726),(795,66527433523256),(796,4612194984015663063088),(797,14020088505352482938909),(798,1751918947952836614),(799,123616834470152191827386402),(800,1769933346462318598),(801,1837523629186318408),(802,1747451634491129890),(803,282280554242613596177530372114),(804,277328795487568756363026300944),(805,1012735900393213761052850970642),(806,103367622153040725921095702),(807,3449143),(808,999910181373714571),(809,3514655),(810,3547451),(811,124257096065138),(812,12322888959833724805134),(814,1071987015254663207),(815,9335169526511544582259),(817,842273747042017394),(818,71946493673768975580257750110984880142),(821,3318043),(822,12322780866295170981919),(823,1139547610493419634),(824,1085463728604979342),(825,17044175241230),(827,3318049),(828,1139532765609566362),(829,1787984031137464354),(830,2434154103344120398951144307089448),(831,36272091640008665385730100),(832,3187043),(833,8523359628592478822515),(834,3186983),(836,6774587281134231325918179115991110),(838,277328794306833002862936866832),(839,1346631267655155746),(840,15089702383366206349318),(842,1121523314298642585),(843,511805451490984386646572047264783700131874),(846,131947905556510),(847,255041945181199821217651351566),(848,3547439),(850,12953518255),(851,1058472368484516015),(852,34458075451054643992657938),(853,14942425704640249831496),(855,9335174009766783688818),(856,463919145969901590),(857,1135044010865786995),(859,297135834935421606908727148568),(860,3547447),(861,102266997989527),(862,100949106358957323512569887),(864,1058472920589369458),(865,911198831170329051800814346270),(866,1058460825155879027),(867,15053106169082507141192),(869,1630361895557636173),(870,6899902032168378056819),(871,63779392602162),(872,11806479192865622130736),(874,3547457),(875,1058467972988420301),(876,1080992561818869790),(877,1085496715363197073),(878,111225787599529900205940815),(879,3318099),(880,1121520566325100658),(881,30225322453892446831067142),(882,8191318250108308570227),(884,14351832620417824284678),(885,2535600816101810032318700593831970),(887,15052993577442018517068),(889,100949475365906288218857546),(891,481917599077490714),(892,3514703),(894,463918595677175822),(895,14020088509751939129436),(897,72846562326922615833936048),(899,1080992561818869856),(901,126456722931809),(902,3449175),(903,15053052125886106181711),(904,3514711),(905,3800385095994014294027),(906,30225359365397192252907546),(907,8523395679932774531207),(908,1573020),(910,3121505),(911,481918149437284378),(912,170161290386944797283461793993909961416738),(913,1058472916428152946),(914,1135039063197065312),(917,32342566095827116572925966),(918,16913260668),(919,102816082436126),(920,1085463728604979335),(923,12953550993),(924,9187564043226314358984),(926,15436284006),(927,3416427),(928,968391028141899890),(929,138551351017569),(930,1753174),(931,123323051687096784127180818),(932,1085494517279613073),(933,16174817437),(934,126449676247070),(936,13577366650333038387277),(937,14020088509751603503133),(938,3481969),(939,4243233054552609906714),(940,8191277716612352000139),(941,13577348635934797389872),(942,11437499272096353927190),(943,3449203),(944,10551893411576601034759),(945,247613398103517339262421909510),(946,12550750365),(948,1490998),(950,13872496542763753201752),(951,12550815898),(952,2064508),(954,62480652945560966867165760774480781391),(956,1414163272303001611),(957,1085495068511821966),(958,30225064131912073161555974),(959,1573016),(960,71032915243979706371031154),(961,105565599309882),(962,1121530461929537689),(963,16175161566),(964,563012083009585200),(965,9335043379536986267793),(966,1396198901304148006),(968,9297704011932350480414),(969,111225344855148633803726895),(970,1450159),(973,118207768879242),(974,1139543212849234077),(975,8892253978219175354504),(977,9298276038364393521266),(980,503637012683250568798615480422418822086662),(981,56219293610941029929926678),(984,8892402627794479472806),(986,842269349062525062),(987,129204361502859),(988,8855473083357954695207),(993,111225787599529898595065903),(996,1053968764360220768),(1000,614087780911395617997314596928),(1010,8117274542246364078220),(1020,990897483755503756),(1046,33853797224871843798065186),(1048,103375628089503363965288518),(1053,15906332826),(1055,74962256325246109492125894),(1056,563012083009781840),(1065,28455182449),(1066,3506368),(1068,563012083009732650),(1069,12618608874393092939858),(1089,16644571256),(1105,12322785372643577421855),(1106,26297162157928486757777430),(1116,11142090152090762821673),(1117,1121528813870252208),(1120,9335174030110903435477),(1122,544988887400505424),(1131,1071959527396614283),(1133,886401642377635721902182555727),(1145,139104395952320),(1146,8781695141208057888977),(1151,783705507583754289),(1155,1058470172212830383),(1156,14832836817),(1158,199018785882147),(1160,1117019159009239136),(1161,10551893420373029634070),(1163,3449209),(1164,103366643630219),(1165,119311441690777),(1170,3481959),(1171,1071953480082833547),(1172,563013732679901244),(1174,119311240405195),(1176,6493961063209630810247),(1177,11142297321521979711530),(1178,828762948495417479),(1179,6494042130202483630215),(1183,1121523313090437255),(1184,11142315338119512449038),(1185,91280762051611474205589518),(1186,596758434229920724387456475306),(1189,11437526296992653131814),(1191,14020088512500382261301),(1193,999917328803635350),(1194,11437373171306787553299),(1197,108202661326189092844003375),(1198,8486506676690668044441),(1199,91277847448039477437923375),(1202,851266649557827614),(1203,32946106614372705740537866),(1204,3481935),(1206,93693927983656080322551830),(1207,990910129078771846),(1208,10537361542),(1209,3416379),(1210,851266649558089786),(1211,15772401839),(1213,1581240),(1217,3481903),(1219,108202698242195238399959087),(1224,1071953480082636939),(1225,12953551023),(1226,16980123823),(1227,1040432131183337622),(1228,16980353224),(1230,3416445),(1231,1116998272918749241),(1243,3383631),(1251,1425454),(1253,13208413754460270542886),(1256,923324245609709708),(1257,9150670558927857172656),(1258,1035930179346415643),(1260,842274297670213779),(1261,8523413698179507732623),(1262,130857655943357),(1265,129208119345182),(1267,8191327264458348740758),(1270,702630267856855070),(1272,136905372786877),(1275,1135043453391888414),(1276,3416435),(1277,11142315338119445266446),(1278,13651153631026661179442),(1285,6272586602632224104499),(1286,15503966383),(1289,12322934001327489499150),(1292,139102985822269),(1293,1139544862318485724),(1305,8781442908838840983698),(1307,111228259463236327041671215),(1308,1071959527396614286),(1309,16175128798),(1310,1612416766616289350),(1313,109412398870107956040917039),(1317,3449191),(1321,1053964373361049804),(1324,8634112159971199967296),(1328,1914056233065988110),(1330,12953518129),(1342,117269494144196338226946082),(1354,132506923581645),(1355,13356005721448725102666),(1358,122105197422654854925770786),(1359,1085498363892015185),(1360,132506654998729),(1365,1062978719843696715),(1366,113643491624268673533354039),(1370,100067437764751),(1377,8781492448984833540251),(1381,297137346941367964621597106216),(1386,129205569806490),(1388,11437373169657520209951),(1394,13208413754460270772294),(1395,16980541660),(1398,130853629116558),(1401,122060556288147),(1403,1085498363892047953),(1406,13577366650333038239821),(1409,136905372786896),(1410,12953297041),(1412,122060555894867),(1417,1139544860908806301),(1418,130857656139978),(1423,9187564043226314096814),(1429,968358042658816138),(1431,12953542832),(1432,16174817467),(1436,14832697501),(1437,136902151110809),(1444,999917328870269063),(1446,1117025214578606255),(1461,132504104698001),(1466,3652689535766555082758),(1475,136903761952921),(1476,12987070831177098764368),(1478,136902150955161),(1482,1121523865061171353),(1488,12617969311018801094687),(1490,11437499272096421175334),(1499,1139532765072695450),(1503,1035927976296177703),(1504,11585118260682304167978),(1511,1573008),(1514,8781690634858845749382),(1517,7969898747490334834823),(1520,139103993348271),(1522,224308023312483),(1525,1058473471284658342),(1533,96217066512527),(1534,31435871654537908059422734),(1537,132506923581615),(1538,1121530463741853880),(1539,1058467972987986059),(1542,7969898747490334834833),(1549,999920077649698973),(1558,11437850617188719050774),(1565,139104395952285),(1566,68725718106141),(1572,999920077112828061),(1579,136903225057464),(1585,563016481593065532),(1586,127001244287006),(1589,11437499272096421175318),(1590,1035927975088218151),(1593,15975362285431414972430),(1598,1630433370859986986),(1602,1085495069049110694),(1604,11437373169657520111647),(1606,106115489988665),(1609,6442835983),(1616,122601989398551),(1619,106115489980561),(1625,91284894117785883143168038),(1627,837770698042949747),(1629,15089981642828732096546),(1633,50180425894264476946820393908146864162),(1636,8781690634858845749391),(1641,562985691509047338),(1642,1085494518957260905),(1644,770184260119650354),(1646,16175055023),(1647,12953444509),(1658,1328616869145673762),(1659,503638508511097502809358322312611524575266),(1663,13872496542763753201720),(1665,6288294709540321106910483858055195),(1669,11437526291494759424041),(1671,1139531662541144209),(1672,9187564034979037544632),(1676,959353042628714636),(1678,16980222109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52437c83a513b9 0xd543f186230aae 0x26c1d582e302ae 0xb6c16882e10ac6) (w 0xb9c116800f0ed2 0x3fc0e181e903b6 0x3e204dc73705ea 0x3fc06581571676)) (q (w 0x1cdc17a822d05b6 0x1da417382e30136 0x1cdc16880ff001e 0x154353409b85b6) (w 0x5bc11380b70f36 0x16044644055801e 0x292c0f982511222 0x6d438a853b1196))) (q (q (w 0x76c0f48b3b0386 0x3c3b4822d05ea 0x444463882305a2 0x271c16d87e710de) (w 0x3fc39b809b00aa 0x108a02ac8cd0196 0x13e419587f308a2 0x80425a84db09be)) (q (w 0x214c0c68925015e 0x7cc4bb87eb138e 0x32c0078769094a 0x2b20b7c1570fde) (w 0x145c494865508ee 0x70c0b782430a16 0x129417a81db03d2 0x55c3f7835505a2)))) (q (q (q (w 0xb6c39b80ff00aa 0x15639b82e70136 0x1d0435d87a30741 0x128c59d803907a6) (w 0x15459882330136 0x1cdc17a81e90196 0x191437480ce80ab 0x7e40dd81850316)) (q (w 0x26e28586a103ee 0x32c07180050015 0xc92056c055064a 0x1541e340cf92e2) (w 0x7c4f3832881ff 0x18c48d81050066 0x4fc0a280cf01ce 0xc9406584a501fe))) (q (q (w 0x39c5ed403380aa 0x17b41874063889e 0x2ce403180cf078e 0xcc02a83250196) (w 0x1543a583248067 0x1ebc0b0881480c7 0x7c01b40cf91a6 0xde252810b0856)) (q (w 0x2e5401b80051655 0xcc05d8451054e 0x1602a83250196 0xde06580e70159) (w 0x602056c3470b45 0x58436140ff8d56 0xe9c22d416f8f4a 0x14bc2ab85ad0df2))))) (q (q (q (q (w 0x3c03187170182 0x40c215832b00aa 0x1294065803312f6 0x25c40a041f3806e) (w 0x8061928329091a 0x292c3a7840502dd 0xe9c37a89b7122e 0xcfc060852f08be)) (q (w 0x2c02d82010696 0x129421581f30656 0xdc00285d1017a 0x50c08183c70512) (w 0x25ec66f89c700c6 0xc9406580330176 0x2efc5fe405b80aa 0x129414d88c91222))) (q (q (w 0x23fc03487891196 0x3c0028cdf138e 0xcac46687a1100e 0xc94031805b0856) (w 0xcc4bd810300aa 0x1601b84a50196 0x1402a80630181 0x21bc639850a800b)) (q (w 0x4e419240339196 0x1602a8005019e 0xde04a83990119 0x1dfc38c83411671) (w 0xe7202ac005094a 0x12945a4846b03ca 0x17c04b8055011e 0x1dfc01887191236)))) (q (q (q (w 0x50202dc005179e 0x17c04b805b03c2 0xc438c80551236 0x156002877f179e) (w 0x15402e8457011d 0x1dfc38c8bcf0062 0x232202ac005094a 0x1e0c437405b8e16)) (q (w 0x1a60028bce80c7 0x1403480310efd 0x167c362849680d3 0xeac30e87710f12) (w 0x7840ec820b072e 0x115c1a08329006e 0x41405e83d304f6 0x1c643bf806901ce))) (q (q (w 0x145e784a500aa 0x12941a08329091a 0x1a40738105017a 0x2f600287190efe) (w 0x11b2060c78904f5 0xda067c92d1212 0x246c034802503c2 0x145e7877f017a)) (q (w 0x2f422580ce804b 0x129400280550efe 0x63c1818884806f 0x1a627c83190c66) (w 0x220c21783ab0ee2 0xf4c13d854508a2 0x2f3c3bf80bd0896 0x20fa067c00500aa)))))) (q (q (q (q (q (w 0x16642cf84b50ad2 0x16c0c385b902d2 0xf2c30b8771019e 0x220c4848025006e) (w 0x246c1cb892d08a2 0x2f422583d304f6 0x1402a8bcf0efe 0xab40c3402585a2)) (q (w 0x24b42288909004a 0x1543bf80bd0896 0x24b46244025800a 0x154484844b094a) (w 0x143bf80bd0e32 0x1da409d815a819f 0x45401b819f0796 0xc4c02d84f7068a))) (q (q (w 0x1dac27f85b900d2 0x118430f84d50ee2 0x9ec01280cf030e 0xf4c49683970a8a) (w 0x1144225891b1106 0x2f3c05e842f1212 0x1402a83ab0efe 0x1438c896f004b)) (q (w 0xc0c04d89c6806f 0xf8c2b081c904c2 0x1ddc0a481470372 0x8fc26a85d719a6) (w 0x231c403888505ae 0x2f3c03187191046 0xcfc5f54055800a 0x250402d859f0a1e)))) (q (q (q (w 0x1941058ab50c16 0xa040478097138e 0x94005805907a6 0x2f3c3bf80350e32) (w 0xdaa034c265000a 0x82c1d383e70656 0x26e047809700ca 0x16c2cf818317d5)) (q (w 0x14305863903f2 0x1e3205ec50b0d42 0x221c2f5842b03e2 0x129410987ff103a) (w 0x17d466c8056819f 0x16406780bd00ca 0x142a28bcf0e32 0x12202bc50b0d72))) (q (q (w 0x15c4e381c90446 0xed404d836306b2 0x1be4350806902b2 0x13542ab850b0e9e) (w 0x164031823f00aa 0xd438c80250016 0x142a28bcf0efe 0x19c01989c680ab)) (q (w 0x19403f820b07ae 0x25c0ec81e504e2 0x254c19f82a5011e 0x1da4074842b0216) (w 0x122423b84a500aa 0xd402c848d1236 0x110c5e7877f1672 0x940058125006e))))) (q (q (q (q (w 0x303202ac0050e32 0x38c05d8b391236 0xdc246805500af 0x145e787190efe) (w 0x1562fb8770806f 0x1c6425283e10242 0x1d0c4694069800a 0x2c0928bb7012f)) (q (w 0x94252803700d2 0x343a01bc0050e32 0x25c005848f024a 0x2f3c38c802500d2) (w 0x82c0604069800a 0x23c04683ab07a6 0x34642cf8329006a 0x1641bd804f06f2))) (q (q (w 0x145e787190efe 0xac2468056809f 0x94027800b0176 0x145e787190efe) (w 0x1c6401b806912e2 0x318a01bc025000a 0x1c7c406404f85ae 0x48c48c40578ffa)) (q (w 0x174176811f0016 0x1c643bf8037004a 0x602002c005179e 0x962e187510b1e) (w 0xef446286010765 0xa4c1468313004a 0x135431b874f0ed6 0x2c143d34025886e)))) (q (q (q (w 0x167c406824302c2 0x19940598644806f 0x166181828f0516 0x1a628386ed06e9) (w 0x1adc12f826107c5 0x10c02280ec811f 0x2f60d888b88087 0x1dfa060c1c7138d)) (q (w 0x14444cc40cb8196 0x28f2067c5d90cde 0x8d42ce40e3896a 0x39e0c6895b04ea) (w 0x11ba074c48f0fcd 0x105a081c5570342 0x245c327870d0b36 0x47e39084fe820b))) (q (q (w 0x1b82091c2770651 0x48c016413986ce 0x119436086e106be 0x18941508b1506ee) (w 0x13441ff8402805b 0x48e02e84f113e2 0x1a9a09dc0371195 0x11ea0a1c00f0442)) (q (w 0x1464345415b860a 0x66c0258cb682df 0x1e3a0c3c0cb054a 0x1a741db88bb0456) (w 0x19ca0d0c8030756 0x1a1c32080710232 0x31ac13a8293032a 0x72628586b9047e))))))) (q (q (q (q (q (q (w 0x6760ce83170015 0x82c1b284f70629 0x15f40ce81d509e6 0xf440e48063024e) (w 0x13145d0832b066a 0x2074277884f01b2 0x7bc312843702c6 0x1c6426780cb002a)) (q (w 0x1c4426a874f179e 0x12942a287450aae 0x7ce0cd868283c3 0x80625280cb002a) (w 0x49c04b845300d5 0x59c21d84330c22 0x12fc6358105046a 0x8043b4899f01b2))) (q (q (w 0x2f3c0f08885118e 0x1ddc29d8719025e 0x1d1428586b909aa 0x7ca035c883094a) (w 0xb443bc41e1894a 0x123c343861b0c82 0x36c2db89f7002e 0x2e9427081af01a6)) (q (w 0x18d45568105047e 0x10dc03181e10ed2 0x1fdc3ff880702e6 0x540f7888300d6) (w 0x2f3c38c84cf0196 0x25cc26a876b0a76 0x1d1428586b90aa6 0x60c3414017894a)))) (q (q (q (w 0x142c35c823f04ea 0x1ae252874501b2 0x15f40ce822303a9 0x540358063024e) (w 0x8043b484a50196 0x812035c719179e 0x32c00a85870f2a 0x142c35c85570ca6)) (q (w 0x416252874501b2 0x676093883b03d9 0x17e410480df13b5 0x9d414481b90306) (w 0x27e43128c6b0b0e 0x129428586b90aa6 0xdbc25c40df847e 0x16941d187290dde))) (q (q (w 0x103c20880d30c96 0x1be4267842f01be 0x1d142a989f90aae 0x17f206fc23f094a) (w 0x54c14483030aba 0x122c278818302b2 0x1d3c3128223027a 0x1d1428586b909aa)) (q (w 0x4f60d087ff094a 0x5144e882d106b9 0x2fec046414580be 0x51405d81010446) (w 0x11dc09e8b8700be 0x18c3b480df07be 0x201c0b981870342 0x1ac40487f70ffe))))) (q (q (q (q (w 0x32c00a8545002e 0x135438d8bcf0e32 0x1ae06c875c802f 0xccc32c8a9f09b9) (w 0x13dc3bd408d8c4a 0xccc04684dd00ca 0xa9465b408d844a 0xfa4468818301bf)) (q (w 0x22dc065833311b6 0x18bc58a4101894a 0x300c1998159027b 0x54312870b0a8a) (w 0x1d1400b844d0196 0x8ac3d84145894a 0x37c44141738c4a 0x540b9815911b6))) (q (q (w 0xfa40c18bcf0196 0x1c2c25287450666 0x13dc0ce859f002e 0x151425b833309b2) (w 0x543858719179e 0x12943a280170196 0x1be452581450b3e 0x2a206fc5570a76)) (q (w 0x2c22e890700ba 0x161407885e3162a 0x113406580150c4a 0x2a65e78719002e) (w 0x5408081731199 0x13dc0ce88cb0196 0xccc1f484d90306 0x1d140658015114e)))) (q (q (q (w 0x1c645e788cb094a 0x37c05487c91192 0x2a600b853b1496 0x11340658c030029) (w 0x5243ff40df802e 0x8fc1be82b90602 0x40403080628203 0x14fc2a081b9073e)) (q (w 0xed41b686590a6e 0x151406f81590de6 0x113406580150c4a 0x1d3c05487690e8a) (w 0x25cc2ab86f909aa 0x5c38584a50aa6 0x19c419d859080c3 0x169206fc6250456))) (q (q (w 0xdbc1b8805304da 0x37c0ac86f309f6 0x60c0c884c909ee 0xa7419983e909b2) (w 0x1da43a280cb002a 0x155c38886f90152 0x14ec525855313f2 0x1c2c25b8bcf094a)) (q (w 0x1514030859f002e 0x201c082888480c3 0x406054876900c2 0x113406580f10029) (w 0x123c1fa40f1802e 0x233405f872d12ea 0x13640c184f701be 0x114c46587c907d2)))))) (q (q (q (q (q (w 0x404031812701e2 0x229c199857b0796 0x232444280cb002a 0x155c37c84d50eee) (w 0x142c35c85530e7e 0x1c6400b853b1496 0x18440380d9179e 0x2a43b484a50e8a)) (q (w 0x7a40e58944802f 0x337c192822916d6 0x2a666f832480c3 0x55c4378a0b0815) (w 0x1cb407c806508d2 0x5ac0e5800913ba 0x7446538b2f19be 0x36403080a9044e))) (q (q (w 0x1d1406586250ed2 0x1862528017001e 0x76c0e182e101f1 0xb445978cdf02d6) (w 0x55c4c9822703a2 0x5c06580b70152 0x186065801500c2 0x89c65381db12b9)) (q (w 0x32c00a800f0152 0xf7a030c061002e 0x30f42c481a50e3a 0x204c40a81e9086e) (w 0x89c0e8899505a2 0x337c3ea80a91326 0x129400b8745100e 0x5e065801500c2)))) (q (q (q (w 0x34742488b8705dd 0x18600b80cb0bb2 0x9205fc2230d4d 0x9344cb40df89f2) (w 0x2162de800b010a 0x66c11189270b96 0x15da078c0170c4a 0x5c0d140f9854a)) (q (w 0x32c00a822301f2 0x117420485da8203 0x241c5f0853908d2 0x2c540e582a9049e) (w 0x5c25286250542 0x2f3a082c0cb002a 0x3c6065801501e2 0x18943c58a330281))) (q (q (w 0x2f3c30e81df0196 0xbe430e81e503d6 0x5060658015091e 0x1f920a2c3ab1541) (w 0x1d240058b390242 0x2f3c49b805d0076 0x1c640658015044a 0x18a44a780fe8077)) (q (w 0x150c2f981b30a06 0x10dc2ef86dd0c72 0x220c2a2859f02b2 0x1dac3bb873f00c6) (w 0xec26a85530e9e 0x12943a281410e5a 0x87201dc719020a 0x8dc49b8bd50642))))) (q (q (q (q (w 0x57c10281830352 0x2b643688bcf0f2a 0x267c3968ca11912 0x1ae4078814110ae) (w 0x155c28586530daa 0x208c463886f100e 0x41401d88cb110a 0x32c00a81ef0c4a)) (q (w 0xee38c84a50e8a 0x2c175897108e5 0xd5c2758b39049a 0xa9449f86950552) (w 0x32c00a8017094a 0x5401680c481e3 0x1c6400b80610196 0x171c1c340ff8076))) (q (q (w 0x23343928bc1020b 0x2f3c3ca8101040a 0x142c32986b90caa 0x232c42b80d90aae) (w 0x208c463886f100e 0x18439680ff110a 0xec2ee802d01e2 0x1d140658015002e)) (q (w 0x2e2016c719094a 0xe3412680e10242 0x88c3db89370016 0x32c00a8719179e) (w 0x3643b4403b802e 0x542a886a680c3 0x2e601d802d0196 0x25744e9853304ad)))) (q (q (q (w 0xc2c11583cb0b6e 0x1dac407863510b6 0x135418c84c50e22 0x16c21b83330aae) (w 0x2f3c44187690a8a 0x32c00a80170c4a 0xec01684a50e8a 0x1a42078c0b90e5a)) (q (w 0x9cc38486130322 0x82c21983d5040a 0x15ec11e86530d72 0x155c28582070206) (w 0xb5c0308333097e 0x229c4688857133e 0x208c43788071192 0x2e439680f1110a))) (q (q (w 0x32c00a80170076 0xee01684a50e8a 0x1edc005824d01e5 0x540658935002e) (w 0xec5e780cb054a 0xec05f8bce8077 0xee01680cb002a 0x8ac4e9865d0119)) (q (w 0x18625287450c4a 0x5421b877502b2 0x5c26087450196 0x16c2a28883179e) (w 0x1dac2ab87110df2 0xec29d8a4b09aa 0x172a046c02d094a 0x33fc0c182890446)))))))) (q (q (q (q (q (q (q (w 0x16dc03088cd1396 0x1304065801504ae 0x12943a28333002e 0xdc41c0876280c3) (w 0x10cc21d86fd0cb2 0xb7c0a580d101ae 0x231c03083cb0af6 0x1dac525829d011a)) (q (w 0x135429d86f90e22 0x16c2cf83330aae 0x1d145e788830a8a 0x18601684a50076) (w 0x186030808d100d 0x18d41e5862b09c1 0x1c4400b84c510b6 0xf2c1af408d8aae))) (q (q (w 0x328425f857b046a 0xccc0468437133e 0x220c3b4854500b6 0x12943a2801700c2) (w 0x186016803b0982 0x189403f82231321 0xa9432b89350016 0x1fe0658015002e)) (q (w 0x5c046c305049d 0xf8c23b802a8173 0x173c2db80b50176 0xb5c2bd83cb049e) (w 0x1cb406288851942 0x1ddc03f87690172 0x151402d833309aa 0x18438c8bcf00c6)))) (q (q (q (w 0x1d14016803b0982 0xae00b80cb094a 0x20456182bf0edd 0x71c46b8a390446) (w 0x32c00a80170c4a 0x3222015c02b179e 0x27b4462402d892a 0x60c0168813034a)) (q (w 0xaac3968203016e 0xa244ca81db03d2 0x7446538cdf0622 0x1d140548769044e) (w 0x189400a802b001e 0x5600b80cb094a 0x5e25e858b0e51 0x25da015c23504dd))) (q (q (w 0x249c042402d802a 0x8ac2b2819b009a 0xc405880f48077 0x1e1a026c10d020e) (w 0xbfc25f4061802a 0x1ab203fc23f0c46 0x132c1ec40818a32 0x15b457640858992)) (q (w 0x5466e40a98336 0x157c68c83d28163 0x146434940b580ba 0x2fe01689c68173) (w 0x15a4062c0150c4d 0x3ce1d689c681e3 0x119c1b387230f01 0x158207ac0150542))))) (q (q (q (q (w 0x3fe3b4899f01b2 0x1a5a080c03107ed 0x16e42d083cd0476 0x14ec3af84d50ed6) (w 0x23143bb860c8207 0xc7c23e85b909aa 0x13c4694107863a 0x220c38c8163091e)) (q (w 0x65a027c47700c6 0x3354077410d82de 0xcc4fd83030306 0x7cc61d89c700f6) (w 0x13543b5816305aa 0x3be002850b0d42 0x1403180ff0e89 0x506109803281ff))) (q (q (w 0x23341d689c700f6 0x15140b180ff01de 0x220c38c8bcf0b3e 0x3c416a804f00c6) (w 0x332400f832e809f 0x82c0c184f517aa 0x842fa894113f6 0x1a84445886705aa)) (q (w 0x15200fc5650a16 0x7243ab81ff021e 0x13141e583d1066a 0x1c4411f80d91742) (w 0x5400287450aae 0x65c1318cf480ab 0xdc4196833500a6 0x27ec1ad820f06de)))) (q (q (q (w 0x223415e89411426 0x1da4010801f0bea 0x1c645e7843700aa 0x1be435080050e8a) (w 0x221444085570a16 0x221c43388911116 0x3c4267804f103a 0x8600a8a3a803f)) (q (w 0x2832027c03b138d 0x3be4e38055802a 0xf8c25a86cb0905 0x10cc21d85930b56) (w 0x35412e84e10f3a 0xc0c106839b046a 0xcc4fd820b0602 0x159401d89c71926))) (q (q (w 0x231c3a28265099e 0x142c35084d50eee 0x324c0a0403b800a 0xec4668055138e) (w 0x58c0aa80eb0e7e 0x18c38c8bcf0b3e 0xee441801f01e2 0x1b8c3b3850507e5)) (q (w 0x19cc3b080710b16 0x194c26a876b0566 0x12fc11b823d0aae 0x4095819481ff) (w 0x18fc32287090d0a 0x13543698207042e 0x3fa000c5570e22 0x84466800105ae)))))) (q (q (q (q (q (w 0x12fc32782371912 0x208c463899f0a76 0x15140b1876901b2 0xec002874500c6) (w 0x6441801f099e 0xee0bb81f51051 0x46408b83350219 0x35207fc9130832)) (q (w 0x51c38f86f704b6 0x7dc0fd81a901fe 0x142c32987110d42 0x143a2843710aa) (w 0x7c26788810bea 0x22144488887103a 0x219c05381bd04ca 0x29e07880011116))) (q (q (w 0xdb425a8a970909 0x294c23685cf06fe 0x126c23b83ed0af2 0xf2c1968021111a) (w 0x55c21b8ba1098a 0x1cfc00287450e32 0x22042ab80eb0e22 0x222c4488887003e)) (q (w 0x29c427888501e2 0x1bf2000c0150002 0xf2c1b6857b029a 0x1f9c247867908e2) (w 0x54199810f0222 0x29e23b8c62803f 0x271a06ac567138d 0x11403440ff8162)))) (q (q (q (w 0x1a632c83a90702 0x43626684cb07b9 0x18cc30083030eb5 0x10ec08941418eda) (w 0x502089c0050e8a 0x2bf4375848307e2 0x13543b5874f0226 0x7c2a2414189f2)) (q (w 0x192200fc0050e8a 0x1bf421d84330702 0x1d140a086b10cb2 0x15142ab86f9000a) (w 0x51c0a4801f012e 0x220c02d815502be 0x7e0b188c71046 0x58c0aa80e911e5))) (q (q (w 0x165c1d78192829b 0x1d8420d807100a6 0x1d3c0028745029e 0x1c4432984d50ed6) (w 0x2a0b5c1130aae 0x14c4579846d0202 0x30c0a586fd06da 0x1dfc3e48c0702d6)) (q (w 0x231c4118bcf0e32 0x13e40b1815501d2 0xccc29d8a4b15ca 0x54002874500b6) (w 0x1c9c28d84bc8203 0xebc1c9849914a6 0xdb400583a30062 0xf2c2fb846d024a))))) (q (q (q (q (w 0x53c358841b00ca 0x155c38886f90ca6 0x292c5728bcf0efe 0x143a283330a76) (w 0x5ae00a87190af2 0x1c9c2c583710979 0x1dd421984990e1e 0x34432c86fd075e)) (q (w 0x4040b5814b01ae 0x5344668ae5096a 0x1dac3a288a70666 0x155c38886f909aa) (w 0x16c002853b1496 0x7c46388231106 0x554074800110de 0x14a074c09702c6))) (q (q (w 0x1d8420d80710876 0x406199814f0d62 0xdb428f853d0b3d 0x1504080814b0dfa) (w 0x16e463183dd0716 0x1ddc0028745089a 0x155c388865309aa 0x1d1a080c1b900b6)) (q (w 0x106c03880a50b16 0x1c44329814f0ec2 0xf042908330814b 0x162c378870106ea) (w 0x196437e8381008e 0x2940a580d701a2 0x1d1419981410202 0x1be40aa815f000a)))) (q (q (q (w 0x16c29d8a4b0aae 0x175c0b188c71046 0x3a42a282d70c26 0x58c4378883003e) (w 0x1c34222401f8002 0x1a4403487090dea 0xccc0a38149022e 0x9c2023c0050e8a)) (q (w 0x1f441d582bd0062 0x1be40a587690cb2 0x22242ab86b1098a 0x221421b8bcf0efe) (w 0x16bc44087451122 0x30ea034c015000a 0x1a438c40d1891e 0xf4a000c01f0002))) (q (q (w 0x153c22c85830ba6 0x23d422488c0803f 0x14342b28b0307a6 0x54092875881af) (w 0x110401684c081d3 0x7c16a80d68203 0x16dc573401f8a1a 0x216441740d78b42)) (q (w 0x5060bc817d104e 0x1b5a0a3c0b7138d 0x1c1c122414d802a 0xca20a7c86f11a6) (w 0xf943c241558696 0x3b42c58be482bf 0x154c39f81bd121a 0x250401b803282d7))))))) (q (q (q (q (q (q (w 0xde0a886a48067 0x7dc4a084b90f51 0x142c350853b0ebe 0x7c4212830882a3) (w 0x9842d0416f8416 0x5bc4a081510972 0x62c0c286910e52 0x195414481ad00d6)) (q (w 0x45c327875f0d42 0x14ec28584bf0292 0x364267823f0f56 0x143a2800f0ed2) (w 0x2e841c180a282a3 0x131424d832d066a 0x28e02285570e22 0x17e412085b70d9d))) (q (q (w 0x103419a82a7023a 0x28c451842f02ce 0x155c37c8a13008a 0xed40ab85950f56) (w 0x21ac43b82fb10de 0x3640a888711036 0x143a2800f0ed2 0x12fc14486a482a3)) (q (w 0x3c3b480d9047e 0x47a0b9c0050e8a 0x59c4ca887d0b72 0x21ac43b886f10f6) (w 0x140b988711036 0x5444e3800f0ed2 0xbf40a889c7006e 0x4561958114806f)))) (q (q (q (w 0x1a4428c87290789 0x188c2a68779022e 0x195429d875f047e 0x47e0c581770a16) (w 0x75c0a8c1490569 0x271c08fc16f023e 0x1954144806b0d4a 0x142c25f864f0d42)) (q (w 0x143a280d90a76 0x133c0078769047e 0x59c5848ba082df 0x2ce438882d50e72) (w 0x244c08782330b92 0x3640b0879710d6 0x143a285570ca6 0x337c4e3800f0ed2))) (q (q (w 0xdc0b7886f06aa 0x17468c4173802a 0x43c0b9830d0652 0x36459c886b1226) (w 0x17242ca8cdf138e 0xdc0b087970466 0x21bc1aa85570ca6 0x1da4002874502de)) (q (w 0x47a01bc015001e 0xa2428586550d42 0x1ac11f80d9097e 0x143a2853b0c9e) (w 0x2b6202ec00f0ed2 0x1b8c20e86e90772 0x27ec3f481a90316 0x44408c81ad03ee))))) (q (q (q (q (w 0x14ec32780d90292 0x1d1428586550d42 0x16ca08fc1bd000a 0x2e841b784cb0862) (w 0xcdc0a78245065a 0x11d425d84450796 0x1a441b687290e12 0x27ec0c5816b0dd2)) (q (w 0x52408c8117035a 0x4ec0de80d9021e 0x142c35085570e22 0x143a285530e7e) (w 0x6d445a414f802a 0x109c48981411152 0x194c09d80d9029e 0x53e00287450aae))) (q (q (w 0xdb4238848f023d 0x45c4fd818b02d6 0x1a8408781490232 0xb9208fc0150a16) (w 0x8f40ab863d0d92 0x1d4037881f046e 0x244c38f86f71926 0x53c2ff811f0ce6)) (q (w 0xdc06c84cf05fa 0x155c329813b138e 0x3c3b480050e8a 0x60c2148274829f) (w 0x2c541bb83290bc2 0x193c2b480d90292 0x1d1428586a10a76 0x17c4085416f800a)))) (q (q (q (w 0x9cc11a828906be 0x178401a818304ea 0xdec1bb857f0652 0x1f042aa82a10ad2) (w 0x244c649852f02ba 0x271c06c816f0ce6 0x193c2ab86530542 0x1da400287450a76)) (q (w 0x3c01b814f01ea 0xa240c183ce8217 0x14ec32784bf04ea 0x42a0a7c50b0caa) (w 0x1004194405580aa 0x11141b383950656 0xdb4384847508e2 0x60c0c5816b0d22))) (q (q (w 0x6b401989fb0416 0x43c0a48119022e 0x4ec2b280d9099e 0x142c35085570e22) (w 0x42e00a80050e8a 0xdb4295893112e1 0x17240b587e30f82 0x8f40ab815d0466)) (q (w 0x324c297807500de 0x19cc37b891300ca 0x271c06c84cf0216 0x194c09d8055006e) (w 0x1da400287450aae 0xca2085c015001e 0x3d615080f5152a 0x5402a87870215)))))) (q (q (q (q (q (w 0x2e5202ac015141a 0x14ac21781670a22 0x1be4509836d0146 0x1da400287450aae) (w 0xd5440d8871001e 0x43c02a886f0b2a 0x21ac17d8673002a 0x1d14007876901b2)) (q (w 0x21dc4e38055000a 0xc4005410b80aa 0x15e419480e901f6 0x8cc2e48b390792) (w 0xd5401b810b002a 0x21bc0b087970b2a 0x172407a40fb80aa 0x3c07d810b0466))) (q (q (w 0x21bc0b08797006e 0xde00a8a0d00aa 0x1aa02ac48f0b7d 0x1d143b4805d031a) (w 0x14ec327800f000a 0x23540da88e680bb 0x15463e847081eb 0x238207dc015091e)) (q (w 0x6c0d680f581ea 0x3234139410b837a 0x59e4af818d0416 0x1c7c0bd82d101ea) (w 0x193c08581490dee 0x1da428586a10a76 0x6c08f40f5801e 0xdca085c1bd0292)))) (q (q (q (w 0x1b9c0b5844504d6 0x19040b387050dda 0x8f416880030a0e 0x1c7c03a806f02f6) (w 0x42c48986730dee 0x1a843b480d901ea 0x142c32987110c9e 0x2bc3a285570a76)) (q (w 0x4ec01b84c1001e 0x2752057c9c700ba 0xdca07ac03719be 0x135c2928529070a) (w 0x1bc438484450666 0xadc07a81910d22 0x2b646448c6b02f6 0x46408b86a50512))) (q (q (w 0x1d1406c80af0276 0x193c2ab87110ed2 0x142a9873f0a76 0x36415840f5801e) (w 0x8d419385aa8217 0x1d14352828915b2 0x13040078769000a 0x3d4085853b0c9e)) (q (w 0x143a2800f0ed2 0x2bc4ca8037015e 0x5a07ac02d015f 0x1744e3401782fa) (w 0x284a085c14300bb 0x239445584370146 0x47e46a882511c2 0xd462b81370135))))) (q (q (q (q (w 0x11c4295842f009a 0x284c1b680a308ea 0x22ac3d282a7076a 0x2354470873d13aa) (w 0x1d3c0b087690e8a 0x142ab86f909aa 0x5240878037001e 0x25b400d4035802a)) (q (w 0xd408f404d831a 0x155c37c87690e8a 0x52401b800f000a 0x3640a481ad009a) (w 0x193c4e387690e8a 0x3c00280f50a76 0x148c27c829e806b 0x185400b86bf09b6))) (q (q (w 0x9d41398955046e 0x109c455881f18da 0x292c327800f05fa 0x155c32989130a76) (w 0x364339806f00ea 0x42c07a89c7006a 0xdc057851b02ba 0x3c3b480050e8a)) (q (w 0x3640a4804c806b 0x19ca026c0050e8a 0xb44e3804d1926 0xd4464853b0c9e) (w 0x1d1406c8037015e 0xb60078769000a 0xd600280df0e89 0x27540ff80fb11cd)))) (q (q (q (w 0x340c0bb818d11aa 0x6f43ab823f021e 0x142c350853b0c9e 0x26e01b85530e7e) (w 0x28e11d82d90735 0x53a04dc09b138d 0xb42b380af8452 0x1da4002874501b2)) (q (w 0x8fc09d809b001e 0x2ba04dc00f0ed2 0x1da4002874501b2 0x1da411f805d001e) (w 0xb404d8563001e 0xc3c0ed81a680bb 0xdc00785670452 0x1ba4351821e8137))) (q (q (w 0x7dc4fd81850316 0x36417e8149035a 0x1a840de87690e8a 0x2be00780050a16) (w 0x244c16881671155 0x193c35080af0e3e 0x155c29d850b0ca6 0x15c409d809b138e)) (q (w 0x1d1406c8037005a 0x5840078769000a 0xa9c0af84f0815f 0x79c27140df8ac6) (w 0x1ba434887350e12 0x22ac08b8335065a 0x239421b84c5082e 0x13439e87a501be))))))))) (q (q (q (q (q (q (q (w 0x6b43b587110c9e 0x15c426a85570a76 0x1da4002874501b2 0x50c4e38161001e) (w 0xb402e80af006e 0xb4415d40df8292 0x5c14485230612 0x31b4119895504e6)) (q (w 0x3c29788ab1152 0x1bc29d8a4b0c9e 0x364339807b00ea 0x3c3b480050e8a) (w 0x50c4e380df00df 0xdc02e80af0a36 0xb44309405d805a 0x1a840de804d02ce))) (q (q (w 0x14ec28589c70c9e 0x1d1406c813b016e 0x23240078769000a 0x271c24a804c815f) (w 0x3c3b4802d0162 0x2c601b805d1192 0x271c289823f00dd 0x2bc28d80b10286)) (q (w 0x1d143b480d900ba 0xb401b800f000a 0x90411c842c805b 0x1be144840680bb) (w 0x1d1429d864f1912 0xd54007884d000a 0xb443781610f2e 0x21ec0378348815f)))) (q (q (q (w 0x2bc0c689c703a2 0xdc007884d10e6 0xd54002874510ee 0x21bc0b087970b2a) (w 0x634616406f805a 0x3643cb89c70466 0x143a281610136 0x21cc29d864f00de)) (q (w 0x21bc007884d006e 0x190432d402d805a 0x1b6201bc01100fa 0x1be40a854109ca) (w 0x204c0b2874b0fa9 0x2ac4e3407d902a 0x1ecc59d82290466 0x18c43a2874d069a))) (q (q (w 0x155c37c871100fa 0x1ff440388031016 0x15ea03ec06d005a 0x255400b80db01ce) (w 0x634199895b0e26 0x292c28586b90a36 0x11fc31d409b8a76 0xa2057c5430157)) (q (w 0x271c0de839b1432 0x2c600a823f141a 0x11d205bc01508e1 0x542bc40df802a) (w 0x42e00a8c1a81eb 0x19a017c015005d 0x5433c4067802a 0x47e00a83f8822f))))) (q (q (q (q (w 0x1b92094c0150251 0x542744137802a 0xa600a8028829f 0x19420aec0150331) (w 0x15045554015802a 0x59e2b589c682cb 0x21a0b5c1cb138d 0x2d344e3408783de)) (q (w 0x5ce0f78b1e82df 0x271a0bec1ef0c59 0x16144e341878c42 0x9e01389c68327) (w 0x271a0cac72f138d 0x24dc4e3419797f6 0x66e11189c68333 0x271a0cec5e3138d))) (q (q (w 0x5744e3414f829e 0x6863da89c682bb 0x271a0d2c253138d 0x1e544e341a79326) (w 0x6b639889c68353 0x271a07cc0f9138d 0x4044e340098012 0x71e0f989c68203)) (q (w 0x271a0e4c327138d 0x1a944e341438286 0x2a605489c68397 0x620e8c0050e89) (w 0x292c05f8019831a 0xb440580050a76 0x1fdc01a881483ab 0x27745b541d79012)))) (q (q (q (w 0x76e2b1874b025a 0x2dac1d585410071 0x1f5409683a30156 0x1ff40ed874b06da) (w 0x200c3a6802d102a 0x13542ab87770df2 0xb440381d500da 0xa24084403983a2)) (q (w 0x202c0c687fd174a 0x1ae4064815b005a 0x23a064c0390a16 0x13f427d858b0d8e) (w 0x261c03c8ba512aa 0x1ecc15381cb031a 0x78c379834d0082 0x1fdc17e88030e9a))) (q (q (w 0x1ddc2ee880b1012 0x1c3428586b909aa 0x155c37c853b1496 0x205440781d1100e) (w 0x56e04d88028213 0x1ff40648109017e 0xe40e8802d1016 0x1ff40e8815b00fa)) (q (w 0xe60a1802d1016 0xd2414480190395 0x202c4038005101e 0x204c0e8853b1496) (w 0x1f60368019805a 0x3260d381e902dd 0x1c4c5e0850116e9 0x3240de898712b6)))))) (q (q (q (q (q (w 0x216c326809f01b6 0x3c03e88151006 0x142c32a880d1016 0xe429d8a4b0e1a) (w 0x201c40984370ffa 0x6600c81d1005a 0x257a03ec00f0119 0x1ecc15381cb14ca)) (q (w 0x1c3400c874d069a 0x2034285853b0d42 0x1ff4403880b0072 0x3c400cc1d1005a) (w 0x32607780188073 0x46c105803d1281 0xf4414486670612 0x28c4fe84ff0cf6))) (q (q (w 0x20243fb80fb102a 0x1d7c28586a1037a 0x204c2a9873f0a76 0x1f541cd82d1021e) (w 0x1d5c1cd8d0b0262 0x142c35c813b047e 0x7444038813086e 0x173c1e5852c8147)) (q (w 0x91427084b504d2 0x186c2a086f70b6e 0x123c02a810f0242 0x3c17e896501f6) (w 0x1cfc09d81bd000a 0x201c40984370aa6 0x1ff401c80a303a2 0x3ee2ff802d0192)))) (q (q (q (w 0xb409a813300ad 0x2314036869c80af 0x74407d87d500ae 0x32401c8813100e) (w 0xedc4624057805a 0x14a4021860712ce 0x1a040ba84bb048a 0x342c33d86450cea)) (q (w 0x1ae437b839b052a 0x19545e085530e7e 0x3ee0de81d10a16 0xdb407684b50b55) (w 0x180c27040ed816e 0xc2425a8289048a 0x154c39f822f0b56 0x43c38f88151026))) (q (q (w 0x2312076c1bd01da 0x3b423b8b39028a 0x4bc17980fb046a 0x201c21b880905fa) (w 0x1fdc40a83b1101e 0x204c26780a30eee 0x1cfc26a874f0276 0x2312076c1d10aa6)) (q (w 0x11fc31d823315ee 0x159407687d5025a 0x15c40a83b1101e 0x4ec40387f7099e) (w 0x1cfc26a87770e9e 0x28c40981d10aa6 0xb406487fd0072 0x22c05840578032))))) (q (q (q (q (w 0x15422a843e8147 0x12d412285410baa 0x64051807d019e 0x154c39f813b0ffa) (w 0x2c140564055805a 0x2ac25a87d502e6 0x15440a806f048a 0x1ff409d8807001e)) (q (w 0x1cfc26a87770e9e 0xb401c80c90aa6 0x9f200cc01900ae 0x133c63284b9047e) (w 0x150c4a781808073 0x1d7c35587270072 0x14ec28185050eee 0x200c24d802509aa))) (q (q (w 0x205440788090fee 0xe60e88813086e 0xb400780190ff5 0x203c1a481d08033) (w 0x18d44058813100e 0xb613280190002 0x156016844d0cbd 0x158c5e782310635)) (q (w 0x1542a784870a9e 0x163202ac019005a 0x12bc1d584ab03fa 0xb7c27b84e107de) (w 0x7441058aad086e 0x155c103876b0e22 0x203c2b1880309aa 0x15440a82d703ae)))) (q (q (q (w 0x204c40587ff0c6a 0x413287fd100e 0xeac46240558032 0x13dc50d845908ee) (w 0x10dc27086370b6e 0x1be4aa805880af 0x1f626684c70b41 0x54a051c0db0c79)) (q (w 0x74400c805b031a 0x71404e80b88157 0x9cc01f801102f2 0x182c4998ba504de) (w 0x61467b40ad831a 0x209411f8ba505a6 0x84c09580ad10e6 0xa2406681708163))) (q (q (w 0x19bc2e6842f170e 0x17d40f140b983a2 0x2224442888d1102 0x3262ab86f90032) (w 0x1bca056c2130159 0x21bc435879302ca 0x9d40518644819b 0x33411f895500fa)) (q (w 0x6e4056828f0516 0x182c499803f02f2 0x84c226851b031a 0xa3c1458cf68147) (w 0x209446a823f0162 0x177428d80a310e6 0x28e0e885ff00aa 0x1ee4457806f1749))))))) (q (q (q (q (q (q (w 0x28c41488d910ee 0x1d3c36982650192 0x142c35c86a109aa 0x14ec3af85570df2) (w 0x1512037c1d1017e 0x14ec525801912b6 0x139c21e40a383a2 0x77425a80190146)) (q (w 0x2fc037805504ca 0x221409e888c80df 0x1fe2051c5570df2 0x15040f5860f08ee) (w 0x6e408781870b76 0x28c16b8cd30c46 0x59c0e885450666 0x16c031823f012e))) (q (q (w 0x2c6226806f0032 0x151406487f700b1 0x8fc035895500fa 0x16c03180ab031a) (w 0x142c35c81d10032 0x166058853b0ebe 0x2940c4808f097d 0x12d40a484a909be)) (q (w 0x78c5c4849f01b2 0x223415e87ff0146 0x1ddc38d8887110a 0x155c38886f909aa) (w 0x3dc04b853b1496 0x7442a283330efe 0x183c2a38688811f 0x2e2424f84a9086a)))) (q (q (q (w 0xccc0b181590d3a 0x5340aa40a383a2 0xf8c2a384770906 0x4342db83e507ba) (w 0x9d40c88046814b 0x29412c82350bae 0x13142bd83cb07d6 0x28c466880701b2)) (q (w 0x146c04782d7021a 0x13543bb871b0bba 0x1c4437c850b0d72 0x1c6409780970aae) (w 0x151414e805b0666 0x18c0e8853b1496 0x15402c806f0032 0x26c2a2404782ce))) (q (q (w 0x16400c805b00c6 0x3442023c04703a2 0x11a02acb8702be 0xc334404780c2) (w 0x1de406980db0236 0x142c32a84bf0bae 0x1be00c806280b3 0x1e42023c0f1008d)) (q (w 0x9d202bc43700ae 0x452047c0db0316 0x46403f409b8306 0x5dc0d583fb0d6e) (w 0x1ae406c806b15b2 0x8fc03e81d10a16 0x162035c53b0ebe 0x1fdc16b83870606))))) (q (q (q (q (w 0x170403587ff101e 0xf4403e85a10b72 0x14ec3af84b70b4a 0x35a03fc1d1047e) (w 0x3dc03f80970116 0x1dfc25b823f025e 0x167c02d806f0e32 0x11c29d875f0032)) (q (w 0x6400089f680ff 0x6bc0c8877c8117 0x17041f484d907a2 0x20c2d781c10b4a) (w 0x224c440888b14b2 0x292c132881d1112 0x8fc03e85530e7e 0x1fa041c53b0ebe))) (q (q (w 0x16dc014407f81de 0xb443ef848f0c36 0x1d5c1cd81111126 0x1ffc11f81b5037a) (w 0x2074443888d1116 0x11c03f801910ce 0xee0bc803a8053 0x22343cc83bf0431)) (q (w 0xff405d83688147 0x2962478117027e 0xb4c06981850ef9 0xe6c01e858703ea) (w 0x4ec01981bd0eae 0x14ec3af807d0d42 0x142c35c823f011e 0x1f610981d1008e)))) (q (q (q (w 0xe6c1808151101d 0x8fc03e88e90eae 0x1a84014803b00de 0xa6023807f0a16) (w 0xee1a6867702e9 0x1f601482650119 0x2e203fc3bb0c11 0x23624884930a22)) (q (w 0x23e00c80010ffd 0x2b9a055c0f5032d 0x16dc2a2849b08ee 0x220c31a843709c2) (w 0x40e88265100e 0x64000880f0032 0x1c6404685d88163 0x1f426080290032))) (q (q (w 0x201a03ec0470162 0x1f4037802d0072 0x86a016c0190002 0x1e2428b84fd05b2) (w 0xe625684a91082 0x58401c85af0989 0x2234443881d00de 0x74444288931116)) (q (w 0x2224023807d000a 0x23600c87ff0032 0x10d428b82d90a11 0x2b2a058c1d10952) (w 0x2c426283df08fa 0x18e436e8b890366 0x17740378881057a 0x222c446881d005a)))))) (q (q (q (q (q (w 0x1c6c0e888851126 0x11c03e84d50e9e 0x1ffc04684cf0032 0xce401d408d8032) (w 0x1041078b750302 0x63400d84d312aa 0x1c4428586b903a2 0xfbc33f403b8aae)) (q (w 0xb0c35581b70422 0x5d421c84a7069a 0xec25d87270cee 0x2bc5e085270112) (w 0x1954388873f0146 0x216438d874f0eee 0x142c2ab8553036a 0x2340de81d109aa))) (q (q (w 0x222c44988850a86 0x6440e8887111a 0x11c03e806f0052 0x16201dc02d0bba) (w 0x1e2418185c7046e 0x5042a185170956 0xb5c086816d02c6 0x5640e884d50eee)) (q (w 0x74a020c13b012e 0x234c082828b046e 0x208c46388cd0e4a 0x4ec28586b90082) (w 0x1f401685dd03a2 0xec023802900de 0xb603680298032 0x188c2ac866b0235)))) (q (q (q (w 0xb5c035805907d2 0xf4414e81c10666 0x151404185b90b82 0x4bc07b85a10b4a) (w 0x16c38c877f096e 0x7440028019012e 0x14ec3af8a4b0276 0x11c01685530e7e)) (q (w 0x13c201dc06f047e 0x3542608bcf0272 0xa400c80470083 0x128202cc03b011e) (w 0x219c02c81bd04ca 0x166023813b0032 0x6cc27085c50439 0x22455684370da2))) (q (q (w 0x220c31a87f71012 0x9945e78097100e 0x13543b586d30ae2 0x164016802903a2) (w 0x1ae03780190002 0x9cc008803d0c79 0x6c38f823d14fa 0x99c6698bc1031a)) (q (w 0x18d43fb880905ae 0x1ae4132809700b6 0x1ac0de850b0caa 0xb400c800100de) (w 0x4602c80470276 0xec01480190081 0xda008c011008e 0x13401e82730166))))) (q (q (q (q (w 0xc0c0bd823d14fa 0x2f040c6801b0e3e 0xb5c086826719a6 0x2f3c04b805b0112) (w 0x195435c84d50eee 0x1bc00881bd0a16 0xb400c813b00b2 0x6cc2f74011808e)) (q (w 0xb614981850c6e 0x20b436f834f1061 0xb741c84037953a 0xa401080108077) (w 0xa616a80f28023 0xf600c80d10e31 0xc1435786950685 0x60c2f74041854a))) (q (q (w 0x7e404d83a6808f 0x12740cd8198809b 0x1c645e7869d00ce 0x443b488070efe) (w 0x16600c80010ffe 0x443b48005038d 0x40c2a5406793c6 0xcac27684b5079a)) (q (w 0x1cc03c8053082a 0xe2c27b8505009a 0x19c1098793031e 0x1d3c4c189690e22) (w 0x156c2ab8113118a 0x146c2b489e309aa 0x1ffc40487f70ffa 0x10dc34e88030032)))) (q (q (q (w 0x2aa026c1d1100e 0x443b480a90052 0x1a7440988c508ee 0xa60e880190002) (w 0x330c14b82d3040d 0x84c0de818f0a0a 0x167c2ad89830052 0x201c38c869d009a)) (q (w 0x1fdc3fe88130022 0x6400087ff1012 0x645e78059099e 0xa600c8001101e) (w 0xdbc004c0091115 0x19444381d100a6 0x643ff807700e2 0x25c01c8008809b))) (q (w 0x10d41e5804d0202 0x1940a586b10af6 0x1ffc44281e30de6 0xccc0318089110e) (w 0x156c492829d12d2 0x74400c805b0a8a 0x13 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1805962143481282566),(2,215),(4,75264118611033825386954798),(7,1581239),(8,1523767),(9,747804643539490373091471999016),(10,111064097464459),(11,4206335084793312657414),(12,1581242),(13,463901001343385614),(15,9335174030110902853747),(16,1974503),(18,2535600816101957642313832660918306),(19,1080966727187955758),(20,16644964538),(21,1396214294534086694),(22,4464508412844644319273),(23,1035928528602734689),(25,91282533294832968266014734),(26,309521583996816497659385143330),(27,255925197151341073933937325404826662709025307581866018),(29,20771459324013159049212607835098382370),(30,16980517050),(32,76473745609606132430741618),(33,58830448975883),(35,91812442529834),(36,792727552393306248),(37,1121499123901980838),(39,74962293187182665803907118),(40,6936818045460960821362),(42,9187564028380088311922),(43,596758127792085685092403839006),(45,15436611686),(46,2332742053813524032056022133964806),(48,1974507),(49,12886425658),(52,9150620994037885698079),(63,1393961290351289868878757047389595043121922082),(64,1382623778508455942),(66,202317723639856),(67,78624343506991),(69,1135043458022416499),(72,9187437916593593720982),(75,16913006716),(82,76472454143851894932709491),(83,995364245246730300),(86,51513710409126157980705782282666303535),(90,8892037793342165229710),(91,14765605018),(94,1360118426701742121),(95,1925166),(96,12550758446),(98,238),(99,12953551019),(101,152),(111,14094516378),(113,1612416774937829446),(115,7261870192064704909931283600498710),(116,112713364906123),(117,3408064),(119,1892398),(120,1925351),(124,9187518980838405644334),(127,1974318),(131,2535600816706715727049574304112717),(133,120960373448861),(142,17530678889124769464139782),(143,8634040081488521805939),(145,75264524673637909573804146),(148,15705006227),(149,11806425149670160793647),(150,10470162529),(155,963881381267652723),(157,1917034),(163,128655813247022),(167,9298276008673820950574),(174,824250549150687278),(175,1121513417552896114),(179,16040943662),(180,4612231017211802509372),(181,15771983918),(190,8486340044604436275247),(191,155186539809358292502740654338078587346978),(192,1819509228529057826),(201,129207784005678),(202,102814068359198),(206,6863013038273462165550),(208,842267148361449518),(209,75264524642091273383190642),(210,106106764771358),(212,1450030),(214,1085458779393286190),(225,16912711804),(226,1342130966965346314),(227,8523359632989115801646),(228,136902150045727),(232,86),(241,100949475365906288218857486),(250,11142342363015744405542),(259,35738154893360),(266,102266595065971),(291,11289920815357093109778),(293,102816619585650),(298,100067571810419),(316,16174817464),(317,16107700336),(323,16980517085),(337,12953297048),(350,1080969470195408960),(352,75263048690874751508447377),(354,911200040096166707217247764527),(355,139102583791803),(362,15705333875),(366,123617277192009961460531234),(367,12618036865563303231567),(379,1441187618913452080),(387,12953542801),(389,1693419988130136120),(402,1278096),(414,106115422830749),(424,7261682063566002567025611843829807),(429,7083910055710064762911),(431,124258908258418),(452,1630361895557537869),(461,481918149437308975),(494,1711436585663037500),(500,517972787932479526),(506,66497856896849515814010995),(521,76473745654662473360932978),(525,1540278906820018198),(527,8781708649257221292202),(528,100616522227758),(534,264949393471234821048244518918),(547,11142698173774585741350),(550,15436898419),(561,16107405424),(567,63473070155292609173970966),(576,6288161053426657768778425201737759),(590,74962256289195862197280815),(600,139101107101850),(601,9298276030116244635762),(607,30790016974870),(609,842273746773524594),(618,413),(624,66528238829624),(625,931039717331005828323848421448),(639,563016481593032760),(644,36271648864101102147403810),(645,432),(650,9298280541413661147251),(651,563012083009683516),(652,1823976541990764550),(654,4612203994514123972650),(666,106115422896285),(669,420),(674,1572942),(676,33853944816841031007141922),(683,428),(685,424),(695,1080995317913796655),(698,309521584070648512699276427352),(701,47834259308566),(719,15705047146),(723,1396214294466838550),(724,1071983716048068679),(727,1035945574924869696),(728,842274297670320242),(747,32989308665882),(754,1139547609687883890),(755,1139547609419415666),(756,9335174029561080250482),(759,26391433527334),(762,105557411618831),(772,170161290326085189071339062072786997805090),(773,463901001410535438),(776,139100771729565),(777,32989308600346),(778,14942074387581001416719),(780,34760565381070958293868591),(791,12323339334091253866566),(794,1116998272918429726),(795,66527433523256),(796,4612194984015663063088),(801,1837523629186318408),(803,282280554242613596177530372114),(807,3449143),(809,3514655),(811,124257096065138),(817,842273747042017394),(822,12322780866295170981919),(830,2434154103344120398951144307089448),(838,277328794306833002862936866832),(839,1346631267655155746),(842,1121523314298642585),(843,511805451490984386646572047264783700131874),(846,131947905556510),(847,255041945181199821217651351566),(848,3547439),(852,34458075451054643992657938),(856,463919145969901590),(857,1135044010865786995),(860,3547447),(862,100949106358957323512569887),(870,6899902032168378056819),(876,1080992561818869790),(877,1085496715363197073),(889,100949475365906288218857546),(892,3514703),(894,463918595677175822),(895,14020088509751939129436),(897,72846562326922615833936048),(902,3449175),(904,3514711),(908,1573020),(911,481918149437284378),(914,1135039063197065312),(917,32342566095827116572925966),(927,3416427),(934,126449676247070),(937,14020088509751603503133),(938,3481969),(946,12550750365),(948,1490998),(959,1573016),(969,111225344855148633803726895),(975,8892253978219175354504),(993,111225787599529898595065903),(1066,3506368),(1089,16644571256),(1106,26297162157928486757777430),(1122,544988887400505424),(1133,886401642377635721902182555727),(1161,10551893420373029634070),(1170,3481959),(1172,563013732679901244),(1176,6493961063209630810247),(1183,1121523313090437255),(1185,91280762051611474205589518),(1189,11437526296992653131814),(1197,108202661326189092844003375),(1204,3481935),(1217,3481903),(1230,3416445),(1260,842274297670213779),(1265,129208119345182),(1275,1135043453391888414),(1289,12322934001327489499150),(1307,111228259463236327041671215),(1313,109412398870107956040917039),(1317,3449191),(1328,1914056233065988110),(1355,13356005721448725102666),(1386,129205569806490),(1417,1139544860908806301),(1432,16174817467),(1436,14832697501),(1476,12987070831177098764368),(1478,136902150955161),(1488,12617969311018801094687),(1503,1035927976296177703),(1511,1573008),(1514,8781690634858845749382),(1522,224308023312483),(1538,1121530463741853880),(1586,127001244287006),(1602,1085495069049110694),(1604,11437373169657520111647),(1609,6442835983),(1625,91284894117785883143168038),(1627,837770698042949747),(1629,15089981642828732096546),(1633,50180425894264476946820393908146864162),(1669,11437526291494759424041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x107a01cc44d0325 0x2ec04882c102d6 0x59c01c800b01c2 0x67422682a50e32) (w 0x1dfc00887690052 0x60c65b40398032 0x14e2cf83e9009b 0xccc3bf82a50072)) (q (w 0x74400c805b0a8a 0xe600887690052 0x16607284210509 0x443b482a50bd1) (w 0x24a42db8c0480cf 0x18c033809705ae 0x2fc2cf877f054a 0xe400c80110ed2))) (q (q (w 0x1da2004c0290012 0x1dfc152801102fa 0xa400887690032 0xaf41ad40398012) (w 0x642a287ff110a 0x1af4379880680cf 0x175c08780de80d7 0xf2c2f3809705ae)) (q (w 0x8d4358857b085e 0xa94142827f0186 0xdb40e883330efe 0x14f42a0879280db) (w 0x6f425a8c930b3e 0x111c26f81f90372 0x642a2833300c6 0xd7a037c21303a2)))) (q (q (q (w 0x10bc1e585fd01c6 0xa0c06186b10af6 0x1c62ad89250666 0xdb4037818300d9) (w 0x2401c806700d6 0x1d544c18969124a 0x18c02d83330ab6 0x1da40e880190a8a)) (q (w 0x2f3a004c0290022 0x6a407c40398032 0x1dfc01c827b0012 0xa400887690032) (w 0xe4078800880cf 0x111a035c01904f6 0x1ac2cf81bd009a 0x1da43bf82a500c6))) (q (q (w 0x156c4c180670022 0x136014801904f6 0xa0a036c0e90651 0x1c0cf80e5042a) (w 0x1b2003c0110ed2 0x384005869502be 0x13449f82a5050a 0xe413d80090e32)) (q (w 0xa400887690efe 0x16dc37f406d8032 0x144422a84770bf6 0x2c0928015016e) (w 0x149c25a836d0cae 0x1a6439f899d1486 0x150c0368183088e 0x24fc035859f037a))))) (q (q (q (q (w 0x25c03382a500c6 0x2438c804d0082 0x1da43bf803904f6 0x2600c80290022) (w 0x201c017815d0359 0x1fec4098009179e 0xa600880190002 0x13a020c0190efd)) (q (w 0xa45e78009038e 0x4400c80010ff6 0x1143094029800a 0x1cc0fb86fd0602) (w 0x37433080030376 0x1c4435082df013e 0x6442a850b0d62 0x10dc00681d10022))) (q (q (w 0x1fec4098807005e 0x1ffc3fb87fd0022 0x202c01481d11006 0x1dfc07b80190002) (w 0x82c38140038032 0x15c17b84f705aa 0x242b287ff0c6e 0x204c21b84d50da6)) (q (w 0x2f52006c0190002 0x167c16a81bd008e 0x242b280050032 0x41c2a483dc805f) (w 0x146c01e80970116 0xa5c14c8007005e 0x15c400682890606 0x20243fb87fd1026)))) (q (q (q (w 0x13543bb81d10ffe 0x640008807000a 0x67c64240078012 0x15c27b82d5005e) (w 0x1c18082ff0c6e 0x1fec3ff87fd0012 0x74440384370022 0x1e00c80011026)) (q (w 0x974050820d0d51 0x361cd871f02fe 0xc0466181af0bdd 0x138431b800d05a6) (w 0x360de850b0d42 0x1e434580a10a31 0x4c1cd871f00e6 0xc0c17f82991286))) (q (q (w 0x1c63281bd001a 0x204c0088807086e 0x1ffc40487f70ffa 0x142c35084cf03a2) (w 0xa400c80011006 0x600c877f0006 0x14c001c0610011 0x104152805b0666)) (q (w 0x74400080110ed2 0x1aca003c0190a8a 0x1da400c877f054a 0x1c00f850d0022) (w 0x104a003c0010012 0xc4043400d850e 0x82c3cf8093002a 0x1af41b680610066)))))) (q (q (q (q (q (w 0x1a844b480ff00f6 0x74402d850b0ab6 0x17c19180630a8a 0x1dfc15280550786) (w 0x443b480190e32 0x401c8009000e 0x562b281228027 0x8c400e80230129)) (q (w 0x3a432b80710016 0x1da43bf82a503a2 0xf0c38c83230022 0x642a280390012) (w 0x167c260839b046a 0x4c3ff82d70006 0x25c00a805b01fe 0x1540af8323001a))) (q (q (w 0x1c643bf8063054a 0x43b48039000e 0x600480110032 0x55c0ca4003855e) (w 0xcf40004007825a 0x1e00380008013 0x2006c1cf0001 0xba40004011824e)) (q (w 0x5616580008027 0x200cc2cd0001 0xbc4000401d8592 0x8e1678000803f) (w 0x2014c003048d 0x304000402f8496 0xce12480008063 0x201cc1cd0001)))) (q (q (q (w 0x2764000403d85da 0x11e26180008083 0x2026cb310001 0x42c000404f95aa) (w 0x1562d8800080a7 0x202bc0031965 0xc08e405f85ce 0x19e36d800080c7)) (q (w 0x2035c3070001 0x1d94000405180a2 0x9e013800080db 0x2037c1290001) (w 0x12c00040718c22 0x1de36680008097 0x203ec0030c8d 0x2c4c0004083832a))) (q (q (w 0x22e29a8000810f 0x2046c2c70001 0x684000408f829e 0x24e1fa80008123) (w 0x69204ac0030389 0x198c00040038006 0x1e09780068003 0x1fac3eb87e90069)) (q (w 0x1c23181c30fe6 0x140a3808d0012 0x1a414884be800f 0x20c01180d9046a) (w 0x220c38c8bcf0022 0x1da40e88031000e 0x7240014007817e 0xc03687188007))))) (q (q (q (q (w 0x23a001c0070062 0x7404b82d102d2 0x1c64008802700e2 0x1512003c00f1106) (w 0x220c003802f11b6 0x156c492813b004e 0xc007805b03a2 0x1640484007817e)) (q (w 0x1c152806d0082 0xc007877f0e32 0x215a001c0ef01fe 0x4438c40078902) (w 0x4e00980c6804f 0xc062800d0add 0xc60378076805f 0x62017c02f009e))) (q (q (w 0x1a3c04a4035846a 0x8e4145826e8083 0x1c6400f80a4809f 0x60202cc77f000a) (w 0x260c00d80bd0c2a 0x6e4011401b8ab6 0x90411c801b0047 0x6346448275046a)) (q (w 0x193c444881d110e 0xa00dc0d90a76 0x8d40114069977e 0x58c034827503ea) (w 0x1da40e880d90036 0x14ec327855b1306 0xfc020401b8006 0x13c0fa81f9051e)))) (q (q (q (w 0x1ffc0c680ad0426 0x6c3fb88091016 0x260c13d87690a36 0xc29d864f0ab6) (w 0x9d419c805c8037 0x63428e83e909fa 0x221c449888b06a2 0x10b42cf40239112)) (q (w 0x7e4147824100ea 0x322402781f504ea 0x84c0b1808500d2 0x74400180d90046) (w 0x260c26a874f0ed2 0x14ec327855b124a 0x6343a683e88047 0x6c011880b101a))) (q (q (w 0x1da40e8800300b2 0xd200dc02f04f6 0x221c34640238372 0x22430583030362) (w 0x182c1058311179e 0x1512017c2890ae2 0x8e4017807b04f2 0x9cc13a828902f6)) (q (w 0x7443b480d9031a 0xbe001853b0c9e 0x6c017804d00b5 0x203430c8802805f) (w 0x1da4017880b00c2 0x6e00d800303a2 0x106a017ca610ab5 0x44049403581ce))))))) (q (q (q (q (q (q (w 0x201c02f87530faa 0x1060138058807f 0xcd409b809900c5 0x284c1ad836d008a) (w 0x1c64442812f076a 0x43c40e81d1000a 0x22042fa888d1226 0x1162ab86f90ca6)) (q (w 0xa004c0130011 0x1ac1924013808a 0x1bc12a808b008b 0x7443b480d90026) (w 0xe408f401381e2 0x1145c682a28073 0xbc0dc8030809f 0x84c38c8c930022))) (q (q (w 0x4c0b182fd04f6 0x112009c00301e2 0x8400940098012 0x4c013801a8027) (w 0xa9402540138012 0xcc0068038804f 0x4401e806d003a 0x4c00780050e32)) (q (w 0x3401e80188027 0x18e4078880c803b 0x1044078807102a 0xc3ff880f0426) (w 0x1452018c0131006 0x20340068015003e 0xa94013818307d2 0x127400d80131016)))) (q (q (q (w 0x74434e874d0022 0x1dfc38c88070ffe 0x5601880030026 0x20542db8287010d) (w 0x52018c4ff0616 0xfa440640218042 0x9e01380610306 0xf2c40a80a700a5)) (q (w 0xc416f82ff0082 0x6c0138813086e 0x1ffc401874d0022 0x543bf8719100e) (w 0x13543b585570e22 0x74400980211016 0x11e434b803e802b 0x15d4282828d08ee))) (q (q (w 0x1dac3bb802509fe 0x1da440487f709aa 0x2344fb8815001e 0x13c4098437000a) (w 0x203a007c80703a2 0x4c00a800f009a 0xc1998034801f 0x1c3452580348027)) (q (w 0x1bec37a86b9002b 0x15142fa85af03c6 0x22140e880050006 0x3c40e880d900b6) (w 0x18413d40058ed2 0x52002c0050037 0xccc0fc869b0c9e 0xc0e885451926))))) (q (q (q (q (w 0x1da40e880d90426 0x16c0028163177e 0x1600d800301e2 0xf2c4b4862f01bd) (w 0x5613a88a50d6a 0x63400a82350039 0x1d3400880031016 0x15a00ac00f13c6)) (q (w 0x256c34987330d42 0x5406980170a32 0x84c34f807300f2 0x74428d827b0d3a) (w 0x202c0c687ff0fee 0x1c64001876913c6 0x1c642a28067001e 0x160028807179e))) (q (q (w 0x32c07080e50015 0x3c00680008017 0x68a002c719000a 0x123c2f2400d801e) (w 0x5e0078015803e 0xd6c5c481b30cf9 0xaf451b86391426 0x22140e885450bea)) (q (w 0x150c26a874f0e36 0x2f3c2cf800d04f6 0x156c4b480970bba 0x140018719002e) (w 0x16c00985448037 0x193c06c801b0027 0x1da429d8a4b0e1a 0x28425f401b83a2)))) (q (q (q (w 0x61428480630516 0xbc0fc81bf0316 0x3642a28c931226 0x156c4c181631046) (w 0xd4c0e888550ca6 0x9ec16282130f86 0x4bc5e784cf001a 0x25c26a874f0bba)) (q (w 0x1c6400d8163002e 0xc3b480050b3e 0x1c3432780d90026 0x7443b4853b1496) (w 0x3c00a87188027 0x9ec34e87c2802b 0x201c3ff8bcf001a 0x5404b84d50e9e))) (q (q (w 0xc002859f0026 0xbfc0158018801b 0x12ac0dc851705a2 0x13543a787c303ea) (w 0x19405a40178006 0x5c40785450e56 0x44006805b031a 0x2f3c2cf87190196)) (q (w 0x193c04b88070ffe 0x542ad89830a76 0xc0e887690026 0x44258400d800a) (w 0x170c27140138e32 0xe2465d873b0c86 0x11bc25984b5152e 0x13543b5800f099e)))))) (q (q (q (q (w 0xd7c0c685a6802b 0xd2c00a84c100b6 0x122459c836d118a 0xf2c02980df08ee) (w 0x221c44284371742 0x34441859f103a 0x193c075873f01b2 0x14001853b0e1a)) (q (w 0x1c6400881d10ed2 0x560098097001e 0x182416e8be50711 0x1c9410987c30256) (w 0x1cfc2cf800f04f6 0x13543a786d301d6 0xa4404b80050006 0x231c3b4800d1106))) (q (q (w 0x16a433640179046 0x28403183710086 0x15142ad89691226 0x6345df80170aca) (w 0x32240c1818b030a 0x58c1488823000e 0x4bc2cf8013002a 0x36400688830e32)) (q (w 0x2154329853b0c9e 0x7443b480050006 0x1f0c282807e800f 0x1fdc13d86d90426) (w 0x10dc31b87ff1012 0x13543a781d1100e 0x8c01640158b3e 0x23141a9803b1a16)))) (q (q (q (w 0xdc10382d10c0a 0x18dc00780030022 0x170c29d870d0c9e 0x4621b84e10b8a) (w 0xa40df80db0101 0x342c0168273013a 0x193c0078003030a 0x4438c40178a76)) (q (w 0x542b887ff1012 0x18d44038013012e 0x3444180070fee 0x74400280030ed2) (w 0x9cc04e807c8023 0x5c008818d1296 0x14ec270864f0b8a 0x18d421b8013012e))) (q (q (w 0x1fdc40487ff100e 0x1da40068883000e 0xc2cf81d1001e 0x1240054005800a) (w 0x82c023805501fa 0xc0fd802f0306 0x260c0dc80cb001e 0x76449840038ab6)) (w 0x3c00080cb00a2 0x40018065007a 0x3c38c8bcf000a 0x12))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3967 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3194⟩,⟨⟨Z332,(R Z4067 u103 103),Z332,Z332⟩,(R (R Z1390 u95 95) u123 123),Z2349,Z3495⟩,⟨Z606,(R u16 Z1620 16),Z2656,Z3696⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z1906 34),Z2886,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u86 Z1210 86),Z2203,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1426,(R u63 Z2401 63),Z3543⟩,⟨(R u109 Z651 109),(R u34 (R Z1729 u2 2) 34),Z2719,Z3762⟩,⟨(R (R Z964 u81 81) u84 84),Z1971,(R (R Z2934 u59 59) u61 61),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1251,Z2239,Z3319⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4121,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3589⟩,⟨(R Z721 u80 80),Z1781,Z2753,Z3806⟩,⟨Z1043,Z2037,Z2972,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4047,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u18 Z1303 18),(R u109 Z2307 109),Z3427⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,Z1519,Z2621,Z3639⟩,⟨(R u16 Z786 16),(R u98 Z1836 98),(R u86 Z2799 86),Z3841⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u109 Z2103 109),Z3087,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3973 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1181 u95 95),(R u98 Z2163 98),(R Z3198 u61 61)⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,Z1394,(R u109 Z2362 109),Z3503⟩,⟨Z615,(R (R Z1653 u80 80) u95 95),Z2671,Z3706⟩,⟨Z926,(R u34 Z1917 34),(R Z2906 u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1217,(R Z2220 u123 123),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z437 65),(R Z4106 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1441 u84 84) u90 90),(R u16 Z2448 16),Z3553⟩,⟨(R u109 Z663 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3774⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),Z2948,Z3914⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1273,Z2252,Z3325⟩,⟨⟨Z518,(R Z4135 u112 112),Z518,Z518⟩,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3598⟩,⟨(R u16 Z726 16),(R (R Z1795 u97 97) u103 103),(R Z2776 u22 22),Z3816⟩,⟨(R u86 Z1052 86),(R (R Z2059 u103 103) u112 112),Z2990,Z3934⟩⟩,⟨⟨⟨Z308,Z4051,Z308,Z308⟩,Z1344,(R u109 Z2317 109),Z3446⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,Z1529,Z2633,Z3654⟩,⟨(R u16 Z791 16),(R u98 Z1841 98),(R u127 Z2843 127),Z3854⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2117,(R Z3094 u59 59),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3978 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,Z2179,Z3220⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,Z1401,Z2374,Z3521⟩,⟨Z621,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2681,Z3722⟩,⟨Z937,(R u98 Z1937 98),(R Z2910 u128 128),Z3898⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,(R u86 Z1224 86),Z2224,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),(R Z4111 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1452,(R u16 Z2455 16),Z3574⟩,⟨(R u16 Z674 16),Z1754,Z2732,Z3791⟩,⟨(R u18 Z981 18),Z2016,(R (R Z2961 u123 123) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1282 u81 81) u90 90),Z2259,Z3335⟩,⟨⟨Z525,(R Z4139 u112 112),Z525,Z525⟩,Z1500,Z2597,Z3613⟩,⟨(R u16 Z778 16),(R u34 Z1810 34),Z2782,Z3827⟩,⟨(R u86 Z1059 86),Z2080,Z2997,Z3938⟩⟩,⟨⟨⟨Z315,Z4057,Z315,Z315⟩,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3465⟩,⟨⟨(R Z560 u79 79),Z4162,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1536,(R Z2644 u123 123),Z3670⟩,⟨(R u16 Z796 16),Z1868,Z2859,Z3863⟩,⟨Z1130,(R u34 Z2128 34),Z3113,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,(R Z2195 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z406,(R Z4085 u112 112),Z406,Z406⟩,Z1412,(R u63 Z2388 63),Z3538⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R (R Z2699 u84 84) u114 114),Z3756⟩,⟨Z960,(R u98 Z1944 98),Z2921,Z3903⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4022 u103 103),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1239,Z2230,(R u63 Z3273 63)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R (R Z1469 u31 31) u61 61),Z2511,Z3579⟩,⟨Z716,Z1766,(R Z2748 u125 125),Z3799⟩,⟨Z1023,Z2021,Z2966,Z3923⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,(R u18 Z1290 18),(R Z2275 u112 112),Z3352⟩,⟨⟨Z531,Z4145,Z531,Z531⟩,Z1507,(R (R Z2615 u55 55) u59 59),Z3632⟩,⟨(R u16 Z782 16),(R u98 Z1826 98),(R u86 Z2789 86),Z3831⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2093,(R (R Z3016 u90 90) u114 114),Z3943⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,Z1370,Z2341,Z3488⟩,⟨⟨(R u16 Z571 16),Z4166,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u86 Z1546 86),Z2652,Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1887 109),(R Z2880 u55 55),Z3874⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128),(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3969 u79 79) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1177 u95 95),(R u98 Z2158 98),Z3195⟩,⟨⟨(R Z347 u79 79),Z4068,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1391 u123 123),(R Z2351 u45 45),Z3496⟩,⟨Z607,(R u16 Z1623 16),Z2664,Z3697⟩,⟨Z917,(R u34 Z1910 34),Z2892,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3999 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u86 Z1211 86),(R Z2217 u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1427,(R u63 Z2402 63),Z3545⟩,⟨Z652,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3763⟩,⟨(R (R Z965 u81 81) u84 84),(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1254,Z2240,Z3321⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,Z1479,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3591⟩,⟨Z722,Z1782,Z2755,Z3808⟩,⟨(R Z1044 u22 22),Z2053,Z2977,Z3929⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4048,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u18 Z1306 18),(R u109 Z2309 109),Z3428⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,(R Z1521 u22 22),Z2623,Z3641⟩,⟨(R u16 Z787 16),(R u98 Z1837 98),(R u127 Z2834 127),Z3842⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2106,Z3091,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z3975 u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1182,Z2170,(R Z3199 u61 61)⟩,⟨⟨(R u16 Z362 16),Z4074,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1395,(R u109 Z2363 109),Z3505⟩,⟨(R Z616 u80 80),(R (R Z1654 u95 95) u128 128),Z2673,Z3716⟩,⟨Z934,(R u34 Z1922 34),(R Z2907 u128 128),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R Z2221 u123 123),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z440 65),(R Z4108 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1444 u84 84) u90 90),(R u16 Z2450 16),Z3559⟩,⟨(R u109 Z664 109),Z1746,Z2727,Z3784⟩,⟨(R u18 Z972 18),Z2011,Z2958,Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4033,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,Z2253,Z3327⟩,⟨⟨Z519,(R Z4136 u112 112),Z519,Z519⟩,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3601⟩,⟨(R u16 Z729 16),Z1799,(R Z2778 u22 22),Z3817⟩,⟨(R u86 Z1053 86),Z2064,Z2991,Z3935⟩⟩,⟨⟨⟨Z309,(R Z4053 u103 103),Z309,Z309⟩,Z1349,(R u109 Z2320 109),Z3447⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,Z1530,Z2636,Z3661⟩,⟨(R u16 Z792 16),Z1850,(R u127 Z2847 127),Z3858⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u34 Z2119 34),(R Z3096 u59 59),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3979 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1191,Z2185,Z3222⟩,⟨⟨(R Z403 u80 80),Z4078,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1403,Z2375,Z3524⟩,⟨Z624,(R (R Z1658 u80 80) u128 128),Z2690,Z3724⟩,⟨Z938,(R u98 Z1938 98),(R Z2911 u128 128),Z3900⟩⟩,⟨⟨⟨Z176,Z4018,Z176,Z176⟩,Z1228,Z2226,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),(R Z4112 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1453,Z2456,Z3575⟩,⟨(R u16 Z675 16),Z1763,Z2733,Z3792⟩,⟨(R u18 Z983 18),Z2017,(R Z2962 u123 123),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1283 u81 81) u90 90),Z2265,Z3337⟩,⟨⟨Z528,(R Z4140 u112 112),Z528,Z528⟩,Z1501,Z2598,Z3614⟩,⟨(R u16 Z779 16),(R u34 Z1811 34),(R u86 Z2783 86),Z3828⟩,⟨Z1063,(R Z2086 u45 45),Z3003,Z3939⟩⟩,⟨⟨⟨Z316,Z4059,Z316,Z316⟩,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3467⟩,⟨⟨(R Z561 u79 79),Z4163,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u86 Z1540 86),(R Z2645 u123 123),Z3680⟩,⟨(R u16 Z797 16),(R Z1874 u45 45),Z2870,Z3866⟩,⟨Z1141,(R u34 Z2131 34),Z3117,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u22 22),(R Z2196 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4091,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1413,(R u63 Z2390 63),Z3539⟩,⟨(R Z640 u45 45),(R u34 (R u1 Z1669 1) 34),Z2700,Z3758⟩,⟨Z961,(R u98 Z1948 98),Z2922,Z3904⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1242,Z2231,(R u63 Z3274 63)⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,(R (R Z1470 u31 31) u61 61),Z2512,Z3582⟩,⟨(R Z718 u80 80),Z1768,(R Z2750 u125 125),Z3800⟩,⟨Z1037,Z2025,Z2968,Z3924⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4044,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u18 Z1293 18),(R u109 Z2303 109),Z3384⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,Z1510,(R (R Z2616 u55 55) u59 59),Z3633⟩,⟨(R u16 Z783 16),(R u98 Z1827 98),Z2793,Z3832⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2094,(R (R Z3017 u90 90) u114 114),Z3944⟩⟩,⟨⟨⟨Z320,Z4063,Z320,Z320⟩,Z1375,Z2342,Z3489⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,(R Z1549 u90 90),Z2653,Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1898 109),(R Z2881 u55 55),Z3875⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),(R Z3121 u123 123),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3970 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3196⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4070 u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1392 u95 95) u123 123),(R Z2354 u45 45),Z3498⟩,⟨(R Z613 u80 80),(R Z1628 u31 31),Z2665,Z3703⟩,⟨Z922,(R u34 Z1911 34),Z2897,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u86 Z1212 86),Z2218,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R Z4103 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1430,(R u127 (R u109 Z2420 109) 127),Z3546⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3765⟩,⟨(R (R Z966 u81 81) u84 84),(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1259,Z2242,Z3323⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3594⟩,⟨(R Z723 u80 80),Z1792,Z2761,Z3810⟩,⟨(R Z1048 u22 22),Z2056,Z2978,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1341,(R u109 Z2313 109),Z3441⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,(R Z1526 u22 22),Z2624,Z3642⟩,⟨(R u16 Z789 16),(R u98 Z1839 98),(R u127 Z2837 127),Z3848⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u109 Z2109 109),(R Z3092 u59 59),Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3976 u79 79),Z88,Z88⟩,Z1187,Z2172,(R Z3200 u61 61)⟩,⟨⟨(R Z400 u80 80),Z4075,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1398,(R u109 Z2364 109),Z3510⟩,⟨(R Z617 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2678,Z3719⟩,⟨Z935,(R u98 Z1932 98),Z2908,Z3896⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u86 Z1222 86),(R Z2222 u123 123),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z443 65),(R Z4109 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1446 u84 84) u90 90),(R u16 Z2453 16),Z3560⟩,⟨(R Z665 u79 79),Z1751,Z2729,Z3787⟩,⟨(R u18 Z973 18),Z2013,(R (R Z2959 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,Z2257,Z3328⟩,⟨⟨Z522,(R Z4137 u112 112),Z522,Z522⟩,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3602⟩,⟨Z735,(R u34 Z1800 34),(R Z2779 u22 22),Z3823⟩,⟨(R u86 Z1057 86),Z2067,Z2992,Z3936⟩⟩,⟨⟨⟨Z310,Z4054,Z310,Z310⟩,Z1355,(R (R u109 Z2323 109) u125 125),Z3462⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,(R u86 Z1534 86),(R Z2641 u123 123),Z3665⟩,⟨(R u16 Z793 16),Z1852,(R u127 Z2850 127),Z3860⟩,⟨(R u86 Z1126 86),(R u34 Z2122 34),Z3111,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3980 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1192,(R Z2191 u59 59),Z3223⟩,⟨⟨(R Z404 u80 80),(R Z4079 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1404,(R Z2381 u112 112),Z3525⟩,⟨Z626,(R u34 (R u1 Z1663 1) 34),(R (R Z2696 u84 84) u114 114),Z3745⟩,⟨Z940,(R u98 Z1942 98),Z2912,Z3901⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,Z1235,Z2228,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z450 65),(R Z4113 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1455,Z2488,Z3577⟩,⟨(R u16 Z687 16),Z1764,Z2738,Z3793⟩,⟨(R u18 Z985 18),Z2019,(R (R Z2964 u123 123) u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1285 u81 81) u90 90),Z2269,Z3339⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1503,Z2604,Z3619⟩,⟨(R u16 Z780 16),(R u34 Z1813 34),Z2787,Z3829⟩,⟨Z1064,(R Z2089 u45 45),(R (R Z3013 u90 90) u114 114),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z317,Z4060,Z317,Z317⟩,(R (R Z1367 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3471⟩,⟨⟨(R Z564 u79 79),Z4164,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u86 Z1541 86),(R Z2646 u123 123),Z3683⟩,⟨(R u16 Z798 16),(R Z1877 u45 45),Z2871,Z3868⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1205 u22 22),Z2198,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1415,(R u63 Z2392 63),Z3540⟩,⟨(R Z643 u45 45),(R u34 Z1719 34),Z2706,Z3759⟩,⟨Z962,Z1955,Z2932,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4025 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1247,Z2233,Z3317⟩,⟨⟨Z498,Z4119,Z498,Z498⟩,(R (R Z1471 u31 31) u61 61),Z2513,Z3585⟩,⟨(R Z719 u80 80),Z1769,(R Z2751 u125 125),Z3801⟩,⟨Z1038,Z2028,Z2969,Z3925⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4045,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u18 Z1297 18),(R u109 Z2304 109),Z3390⟩,⟨⟨Z533,Z4151,Z533,Z533⟩,Z1513,(R (R Z2619 u55 55) u59 59),Z3635⟩,⟨(R u16 Z784 16),(R u98 Z1828 98),(R u86 Z2794 86),Z3835⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u109 Z2096 109),Z3071,Z3945⟩⟩,⟨⟨⟨Z322,Z4064,Z322,Z322⟩,Z1381,Z2343,Z3491⟩,⟨Z599,Z1606,Z2654,Z3690⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u97 97) u103 103),(R Z2883 u55 55),Z3880⟩,⟨Z1158,(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128),(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3972 u79 79) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1180 u95 95),(R u98 Z2161 98),Z3197⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4071,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1393 u95 95) u123 123),(R u109 Z2361 109),Z3500⟩,⟨(R Z614 u80 80),Z1643,Z2670,Z3704⟩,⟨Z924,(R u34 Z1916 34),Z2904,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R Z2219 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4105 u103 103) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1439,Z2446,Z3547⟩,⟨(R u109 Z654 109),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3773⟩,⟨(R (R Z967 u81 81) u84 84),(R Z1983 u55 55),Z2947,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,Z2243,Z3324⟩,⟨⟨Z516,(R Z4133 u112 112),Z516,Z516⟩,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3596⟩,⟨(R u16 Z725 16),(R (R Z1794 u97 97) u103 103),Z2767,Z3813⟩,⟨(R u86 Z1051 86),(R (R Z2058 u103 103) u112 112),Z2989,Z3932⟩⟩,⟨⟨⟨Z307,Z4050,Z307,Z307⟩,Z1343,(R u109 Z2315 109),Z3445⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,(R u86 Z1528 86),Z2630,Z3644⟩,⟨(R u16 Z790 16),(R u98 Z1840 98),(R u127 Z2841 127),Z3849⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2114 u97 97),(R Z3093 u59 59),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3977 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1189,Z2174,(R Z3201 u61 61)⟩,⟨⟨(R Z401 u80 80),Z4076,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1399,(R u109 Z2365 109),Z3517⟩,⟨Z618,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2679,Z3721⟩,⟨Z936,(R u98 Z1936 98),(R Z2909 u128 128),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4015,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u86 Z1223 86),Z2223,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),(R Z4110 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,(R u16 Z2454 16),Z3572⟩,⟨Z671,Z1752,Z2730,Z3789⟩,⟨(R u18 Z974 18),Z2014,(R (R Z2960 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,Z2258,Z3333⟩,⟨⟨Z524,(R Z4138 u112 112),Z524,Z524⟩,(R (R Z1499 u95 95) u125 125),Z2594,Z3604⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),Z2781,Z3826⟩,⟨(R u86 Z1058 86),Z2068,Z2994,Z3937⟩⟩,⟨⟨⟨Z314,(R Z4056 u112 112),Z314,Z314⟩,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3463⟩,⟨⟨(R Z559 u79 79),Z4161,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u86 Z1535 86),(R Z2642 u123 123),Z3668⟩,⟨(R u16 Z795 16),Z1855,(R Z2855 u103 103),Z3861⟩,⟨Z1129,(R u34 Z2125 34),Z3112,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1200,(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z405 u80 80),Z4081,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1407,Z2382,Z3536⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R (R Z2697 u84 84) u114 114),Z3749⟩,⟨Z941,(R u98 Z1943 98),Z2920,Z3902⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4020,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1236,Z2229,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),(R Z4115 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1464,Z2499,Z3578⟩,⟨Z715,Z1765,(R Z2747 u125 125),Z3794⟩,⟨Z995,Z2020,Z2965,Z3922⟩⟩,⟨⟨⟨Z244,(R Z4041 u112 112),Z244,Z244⟩,(R (R Z1286 u81 81) u90 90),(R Z2271 u112 112),Z3341⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,Z1504,Z2610,Z3620⟩,⟨(R u16 Z781 16),Z1824,(R u86 Z2788 86),Z3830⟩,⟨Z1065,(R u109 Z2091 109),(R (R Z3015 u90 90) u114 114),Z3941⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,Z1369,Z2329,Z3473⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,Z1542,Z2647,Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1886 109),Z2872,Z3873⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z3993 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1208 u22 22),Z2200,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4095,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1420,(R u63 Z2399 63),Z3542⟩,⟨Z650,(R u34 Z1723 34),Z2710,Z3760⟩,⟨Z963,Z1959,(R (R Z2933 u59 59) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,Z2235,Z3318⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4120,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R (R Z1473 u31 31) u61 61),Z2525,Z3586⟩,⟨(R Z720 u80 80),Z1780,(R Z2752 u125 125),Z3803⟩,⟨Z1039,Z2031,Z2971,Z3926⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,(R u18 Z1299 18),(R u109 Z2306 109),Z3424⟩,⟨⟨Z534,Z4153,Z534,Z534⟩,Z1516,(R (R Z2620 u55 55) u59 59),Z3637⟩,⟨(R u16 Z785 16),(R u98 Z1829 98),(R u86 Z2795 86),Z3837⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u109 Z2102 109),Z3085,Z3946⟩⟩,⟨⟨⟨Z329,Z4065,Z329,Z329⟩,(R (R Z1389 u95 95) u123 123),Z2345,Z3493⟩,⟨Z605,(R u16 Z1618 16),Z2655,Z3691⟩,⟨(R u18 Z891 18),Z1905,(R Z2884 u55 55),Z3881⟩,⟨Z1161,(R u98 Z2154 98),Z3177,(R Z3966 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
