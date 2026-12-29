import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1630403) (lf 3473751) (lf 138554706460786)) (node (lf 84628054252200188107210772) (lf 941365585509941392) (lf 136349106503696) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 1612345848116068390) (lf 1335363) (lf 1368103)) (node (lf 8929061900174174208146) (lf 1990887) (lf 14631329882) (lf 8929061900174174208146))) (node (node (lf 13355901063) (lf 56630687948871) (lf 3539297) (lf 13355901063)) (node (lf 120407194820747) (lf 1540279456911376406) (lf 133051108442136) (lf 120407194820747)) (node (lf 12416589993) (lf 129758144512202) (lf 1523886) (lf 12416589993)) (node (lf 12416639143) (lf 1711436585126035516) (lf 119860592590926) (lf 12416639143))) (node (node (lf 1187857) (lf 58829979607051) (lf 3391859) (lf 1187857)) (node (lf 10671571094) (lf 1810525) (lf 126454307012636) (lf 10671571094)) (node (lf 4094042157) (lf 1657386792527921232) (lf 1597622) (lf 4094042157)) (node (lf 136901614280857) (lf 3244303) (lf 138552827412566) (lf 136901614280857))) (node (node (lf 1237015) (lf 14832771277) (lf 3383707) (lf 1237015)) (node (lf 319523) (lf 12986944727638820388896) (lf 1294432) (lf 319523)) (node (lf 7583703057) (lf 16443662515) (lf 14362820694) (lf 7583703057)) (node (lf 68723570745373) (lf 3375425) (lf 15436914790) (lf 68723570745373)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 3391835) (lf 1204363)) (node (lf 50029725442067) (lf 63227623530515) (lf 10939990040) (lf 50029725442067)) (node (lf 100617059360903) (lf 1908841) (lf 14630469667) (lf 100617059360903)) (node (lf 4094107701) (lf 1892535) (lf 1876163) (lf 4094107701))) (node (node (lf 221195) (lf 127007486173319) (lf 3457383) (lf 221195)) (node (lf 8043492070650799079562) (lf 66526426882073) (lf 10469269532) (lf 8043492070650799079562)) (node (lf 102816082665643) (lf 1941613) (lf 14362722390) (lf 102816082665643)) (node (lf 12282388631) (lf 139104597278908) (lf 131955220676686) (lf 12282388631))) (node (node (lf 5570256915) (lf 8043708269824413548682) (lf 3252619) (lf 5570256915)) (node (lf 2214830097) (lf 53332555816989) (lf 136349911810076) (lf 2214830097)) (node (lf 12685025453) (lf 132507057660081) (lf 1491040) (lf 12685025453)) (node (lf 1116994424494424216) (lf 3244315) (lf 126458467762266) (lf 1116994424494424216))) (node (node (lf 87421443301523) (lf 1504246261309063238) (lf 11678122000) (lf 87421443301523)) (node (lf 1368227) (lf 8634112179769926238370) (lf 15704768618) (lf 1368227)) (node (lf 132503030849705) (lf 66528306159701) (lf 1876154) (lf 132503030849705)) (node (lf 139100906021037) (lf 3178821) (lf 16644874360) (lf 139100906021037)))) (node (node (node (lf 1597587) (lf 1876169) (lf 3539291) (lf 1597587)) (node (lf 102815008792731) (lf 8929188018558074372242) (lf 13087473688) (lf 102815008792731)) (node (lf 3825541159) (lf 66528037642313) (lf 15435874339) (lf 3825541159)) (node (lf 12685090997) (lf 1693419988130267224) (lf 15705071722) (lf 12685090997))) (node (node (lf 11476885643) (lf 14027399367) (lf 3457387) (lf 11476885643)) (node (lf 103914654638235) (lf 1558296054712647706) (lf 12483526684) (lf 103914654638235)) (node (lf 129205167055019) (lf 59930564993069) (lf 15436464230) (lf 129205167055019)) (node (lf 8120639541) (lf 3227907) (lf 119861129461846) (lf 8120639541))) (node (node (lf 12013723795) (lf 6241755211) (lf 3506553) (lf 12013723795)) (node (lf 53328528744465) (lf 121510733455517) (lf 1425566) (lf 53328528744465)) (node (lf 96768768688294) (lf 132506990543024) (lf 15704965226) (lf 96768768688294)) (node (lf 846779546229620890) (lf 3309861) (lf 136354072559706) (lf 846779546229620890))) (node (node (lf 100615582834823) (lf 1712209) (lf 13087408144) (lf 100615582834823)) (node (lf 10773348927599370633250) (lf 860261) (lf 16912728188) (lf 10773348927599370633250)) (node (lf 1466419) (lf 139104664330421) (lf 16241868914) (lf 1466419)) (node (lf 466993) (lf 3440973) (lf 136354877866086) (lf 466993)))) (node (node (node (lf 2617434119) (lf 1026937276964864194) (lf 3440993) (lf 2617434119)) (node (lf 120409073885339) (lf 16443482325) (lf 10201333784) (lf 120409073885339)) (node (lf 7046766601) (lf 1630362445917470794) (lf 16241680498) (lf 7046766601)) (node (lf 101717107957927) (lf 2072701) (lf 16643981379) (lf 101717107957927))) (node (node (lf 918828892453707914) (lf 58829979623499) (lf 3457393) (lf 918828892453707914)) (node (lf 87971601793174) (lf 121510733373595) (lf 117658213859356) (lf 87971601793174)) (node (lf 8633913990596238000266) (lf 139104396091565) (lf 16644423800) (lf 8633913990596238000266)) (node (lf 136901614297269) (lf 3449251) (lf 128657222615126) (lf 136901614297269))) (node (node (lf 1220629) (lf 100344827939109294114947084) (lf 3391869) (lf 1220629)) (node (lf 88521357631633) (lf 1585320401323098192) (lf 1597598) (lf 88521357631633)) (node (lf 11745444006) (lf 1666395641519816786) (lf 16912924796) (lf 11745444006)) (node (lf 102816283967642) (lf 3162411) (lf 15704342624) (lf 102816283967642))) (node (node (lf 118208171532423) (lf 132505178595533) (lf 9664462864) (lf 118208171532423)) (node (lf 1482925) (lf 2007269) (lf 1491107) (lf 1482925)) (node (lf 102816619585683) (lf 2040051) (lf 13826023502) (lf 102816619585683)) (node (lf 581699) (lf 3457359) (lf 133057014022256) (lf 581699))))) (node (node (node (node (lf 1138823) (lf 1663171) (lf 3490135) (lf 138555109113976)) (node (lf 84628054252200188107210760) (lf 1728595) (lf 138548129792016) (lf 84628054252200188107210760)) (node (lf 1324080283297005574) (lf 1612345298024710182) (lf 1597603) (lf 1324080283297005574)) (node (lf 1482805) (lf 1990871) (lf 786499) (lf 1482805))) (node (node (lf 13356032135) (lf 47834057990151) (lf 3342691) (lf 13356032135)) (node (lf 120409073901723) (lf 1540278906820018198) (lf 136349643374616) (lf 120409073901723)) (node (lf 15637815465) (lf 129758144512170) (lf 1425475) (lf 15637815465)) (node (lf 12416639127) (lf 139104664395965) (lf 15369617486) (lf 12416639127))) (node (node (lf 114910844690577) (lf 129207314800843) (lf 3424627) (lf 114910844690577)) (node (lf 1318945) (lf 53332555817045) (lf 128653330300956) (lf 1318945)) (node (lf 11879686315) (lf 1657386792527921200) (lf 13825917006) (lf 11879686315)) (node (lf 1116994424628740264) (lf 3277079) (lf 14630518874) (lf 1116994424628740264))) (node (node (lf 47830433718291) (lf 15906513101) (lf 83572547584016) (lf 47830433718291)) (node (lf 352291) (lf 1859683) (lf 1294437) (lf 352291)) (node (lf 97318524526737) (lf 1099011914909499570) (lf 14631256154) (lf 97318524526737)) (node (lf 103916399665309) (lf 3408193) (lf 15705350250) (lf 103916399665309)))) (node (node (node (lf 1335435) (lf 1745091) (lf 3440987) (lf 1335435)) (node (lf 1270030489893355530) (lf 63228026216531) (lf 11678187544) (lf 1270030489893355530)) (node (lf 127005875364007) (lf 66528037642343) (lf 14631067738) (lf 127005875364007)) (node (lf 12416622771) (lf 1761463) (lf 15435874371) (lf 12416622771))) (node (node (lf 352267) (lf 8486466154191170060422) (lf 3506535) (lf 352267)) (node (lf 8043618171440365453450) (lf 66526963769369) (lf 10940022812) (lf 8043618171440365453450)) (node (lf 129204361732267) (lf 68727060930667) (lf 14631157850) (lf 129204361732267)) (node (lf 12282290327) (lf 139104060407996) (lf 133054732320846) (lf 12282290327))) (node (node (lf 5570453523) (lf 8634004080183119200394) (lf 3375481) (lf 5570453523)) (node (lf 53328528777233) (lf 68725718605853) (lf 138548935098396) (lf 53328528777233)) (node (lf 15906250925) (lf 132506789224625) (lf 1491045) (lf 15906250925)) (node (lf 103916399648939) (lf 3522845) (lf 128657491050586) (lf 103916399648939))) (node (node (lf 100615582834835) (lf 13960339658) (lf 12214992912) (lf 100615582834835)) (node (lf 1400995) (lf 8929260084949279064226) (lf 16107421808) (lf 1400995)) (node (lf 132503030849681) (lf 66528306159669) (lf 15436562534) (lf 132503030849681)) (node (lf 139100906021021) (lf 3195205) (lf 128658296356966) (lf 139100906021021)))) (node (node (node (lf 873787397950750854) (lf 1745101) (lf 3318163) (lf 873787397950750854)) (node (lf 120407194837147) (lf 5973385299) (lf 113259898847256) (lf 120407194837147)) (node (lf 7046766631) (lf 66528037642281) (lf 15436374118) (lf 7046766631)) (node (lf 16443187381) (lf 1693419988130267192) (lf 16107044931) (lf 16443187381))) (node (node (lf 13624369291) (lf 15638077641) (lf 3506539) (lf 13624369291)) (node (lf 121506840682651) (lf 1558296054712582170) (lf 10469531676) (lf 121506840682651)) (node (lf 129205167022219) (lf 68727060930637) (lf 15704899690) (lf 129205167022219)) (node (lf 8120639529) (lf 3260675) (lf 14362083414) (lf 8120639529))) (node (node (lf 14161207443) (lf 7315497035) (lf 3187075) (lf 14161207443)) (node (lf 6509830169) (lf 139103053766861) (lf 1491102) (lf 6509830169)) (node (lf 96768768688294) (lf 132506722107568) (lf 16107618416) (lf 96768768688294)) (node (lf 103366643826858) (lf 3326245) (lf 138553095848026) (lf 103366643826858))) (node (node (lf 100615985488019) (lf 62128917192783) (lf 113259361976336) (lf 100615985488019)) (node (lf 1417385) (lf 1876195) (lf 1425443) (lf 1417385)) (node (lf 1378130076700524562) (lf 9298276040563618513076) (lf 16644522104) (lf 1378130076700524562)) (node (lf 401441) (lf 3359055) (lf 138553901154406) (lf 401441)))) (node (node (node (lf 4765048839) (lf 1630279) (lf 3473761) (lf 4765048839)) (node (lf 102815008776339) (lf 1761367) (lf 126454038577176) (lf 102815008776339)) (node (lf 11879653543) (lf 1630362445917470762) (lf 16644333688) (lf 11879653543)) (node (lf 101717107957911) (lf 1711436585663037532) (lf 16644595832) (lf 101717107957911))) (node (node (lf 5301739531) (lf 58829979639883) (lf 3482023) (lf 5301739531)) (node (lf 87971601793174) (lf 120960977617050) (lf 119857237147676) (lf 87971601793174)) (node (lf 8633913991695749628042) (lf 8855504637150434525356) (lf 16912859260) (lf 8633913991695749628042)) (node (lf 101717107875993) (lf 3482023) (lf 131955757547606) (lf 101717107875993))) (node (node (lf 15944596496403) (lf 14027432139) (lf 3416479) (lf 15944596496403)) (node (lf 88521357598865) (lf 1585320401323098144) (lf 13825720398) (lf 88521357598865)) (node (lf 1450033) (lf 1666395641519816754) (lf 1523779) (lf 1450033)) (node (lf 1548349) (lf 3162419) (lf 16241279072) (lf 1548349))) (node (node (lf 118209782210711) (lf 132505178595529) (lf 128652524994576) (lf 118209782210711)) (node (lf 1876141) (lf 1892455) (lf 1523747) (lf 1876141)) (node (lf 133603213631667) (lf 2040039) (lf 14362001475) (lf 133603213631667)) (node (lf 614467) (lf 3359063) (lf 136355548954736) (lf 614467))))) (node (node (node (node (lf 1204359) (lf 1728707) (lf 3539287) (lf 1204359)) (node (lf 101715631349911) (lf 50033618231379) (lf 85772107743256) (lf 101715631349911)) (node (lf 100617059377319) (lf 15503777959) (lf 13825761358) (lf 100617059377319)) (node (lf 3825639475) (lf 1990839) (lf 1597536) (lf 3825639475))) (node (node (lf 1122313) (lf 127007486189767) (lf 3359079) (lf 1122313)) (node (lf 120409073868947) (lf 66526963769431) (lf 138548666662936) (lf 120409073868947)) (node (lf 1400875) (lf 1062978719843958954) (lf 1597614) (lf 1400875)) (node (lf 100617327796375) (lf 139104597410012) (lf 126457662455886) (lf 100617327796375))) (node (node (lf 936845489248239752) (lf 120410416439435) (lf 3473779) (lf 936845489248239752)) (node (lf 2214830105) (lf 53332555817037) (lf 131951865233436) (lf 2214830105)) (node (lf 12684992683) (lf 1657386792527724592) (lf 14362787926) (lf 12684992683)) (node (lf 1116994424628740248) (lf 3375385) (lf 14630559834) (lf 1116994424628740248))) (node (node (lf 47830433718279) (lf 15906611405) (lf 10604380176) (lf 47830433718279)) (node (lf 417827) (lf 63229100089443) (lf 1876126) (lf 417827)) (node (lf 132503030849709) (lf 2007157) (lf 1523808) (lf 132503030849709)) (node (lf 139100906021045) (lf 3522881) (lf 16108003440) (lf 139100906021045)))) (node (node (node (lf 1597579) (lf 1679561) (lf 3473755) (lf 1597579)) (node (lf 87421711769747) (lf 50033618214931) (lf 12215058456) (lf 87421711769747)) (node (lf 8486285992611741450374) (lf 66527500755017) (lf 1335392) (lf 8486285992611741450374)) (node (lf 12685058227) (lf 1117025763931635894) (lf 15436636262) (lf 12685058227))) (node (node (lf 614411) (lf 5973352521) (lf 3359083) (lf 614411)) (node (lf 1286173) (lf 1794139) (lf 11678220316) (lf 1286173)) (node (lf 102815948431499) (lf 62129722712109) (lf 1425504) (lf 102815948431499)) (node (lf 828762948696850582) (lf 3162371) (lf 136353267253326) (lf 828762948696850582))) (node (node (lf 10403094675) (lf 8634058123378647646346) (lf 3424633) (lf 10403094675)) (node (lf 6509830173) (lf 68725987057693) (lf 1294371) (lf 6509830173)) (node (lf 15906349229) (lf 132506990739664) (lf 1876150) (lf 15906349229)) (node (lf 103916399583387) (lf 3178789) (lf 131956025983066) (lf 103916399583387))) (node (node (lf 87421443301511) (lf 13960339654) (lf 12483428368) (lf 87421443301511)) (node (lf 1466531) (lf 8929278099347788546210) (lf 16241639538) (lf 1466531)) (node (lf 132503030800529) (lf 68727329415221) (lf 15704997994) (lf 132503030800529)) (node (lf 1135011022027194524) (lf 3260741) (lf 131956831289446) (lf 1135011022027194524)))) (node (node (node (lf 1105927) (lf 1876173) (lf 3375457) (lf 1105927)) (node (lf 102814874558611) (lf 14832804051) (lf 117657945423896) (lf 102814874558611)) (node (lf 3825606697) (lf 9150666052579048063144) (lf 15704809578) (lf 3825606697)) (node (lf 16443220149) (lf 1693419988130136120) (lf 16107724912) (lf 16443220149))) (node (node (lf 13624500363) (lf 1663051) (lf 3285391) (lf 13624500363)) (node (lf 121508719763613) (lf 1558295504352788506) (lf 13087506460) (lf 121508719763613)) (node (lf 6862972516324592599178) (lf 68727060930605) (lf 16107552880) (lf 6862972516324592599178)) (node (lf 8120639513) (lf 3293443) (lf 15369683030) (lf 8120639513))) (node (node (lf 12013756563) (lf 6241787981) (lf 3219847) (lf 12013756563)) (node (lf 6509830161) (lf 121510733389981) (lf 1523870) (lf 6509830161)) (node (lf 11812593834) (lf 1990771) (lf 16241836146) (lf 11812593834)) (node (lf 103366643826842) (lf 3211559) (lf 1876064) (lf 103366643826842))) (node (node (lf 118208171532435) (lf 53331750412305) (lf 117657408552976) (lf 118208171532435)) (node (lf 1482921) (lf 1908965) (lf 1425571) (lf 1482921)) (node (lf 102816619602099) (lf 9150688575524852891828) (lf 16912957564) (lf 102816619602099)) (node (lf 1441184869865881632) (lf 3408207) (lf 133056611369066) (lf 1441184869865881632)))) (node (node (node (lf 11208302727) (lf 47834058006599) (lf 3490145) (lf 11208302727)) (node (lf 120407194820755) (lf 1540279456911474758) (lf 128653061865496) (lf 120407194820755)) (node (lf 12416524455) (lf 1630362445917274154) (lf 16912769148) (lf 12416524455)) (node (lf 12416639155) (lf 1711436585663037500) (lf 16913031292) (lf 12416639155))) (node (node (lf 5301739527) (lf 50033081278475) (lf 3506545) (lf 5301739527)) (node (lf 10738720922) (lf 120960977551514) (lf 10469769244) (lf 10738720922)) (node (lf 4094009387) (lf 9298226494919463764140) (lf 1523894) (lf 4094009387)) (node (lf 136901614297257) (lf 3547567) (lf 133055269191766) (lf 136901614297257))) (node (node (lf 29139004497941) (lf 14832738507) (lf 3441021) (lf 29139004497941)) (node (lf 88521156264080) (lf 1585320401323032608) (lf 14362591318) (lf 88521156264080)) (node (lf 3288702993) (lf 1666395641519685682) (lf 1597626) (lf 3288702993)) (node (lf 8389107741) (lf 3277107) (lf 16643981408) (lf 8389107741))) (node (node (lf 1253401) (lf 114912858284177) (lf 131951059927056) (lf 1253401)) (node (lf 1876149) (lf 1612345848116297798) (lf 1523875) (lf 1876149)) (node (lf 133603213598867) (lf 2040023) (lf 14362894422) (lf 133603213598867)) (node (lf 680003) (lf 3408215) (lf 138554572243056) (lf 680003))))) (node (node (node (node (lf 1335431) (lf 1859779) (lf 3359067) (lf 1335431)) (node (lf 1269787) (lf 63227757764691) (lf 10604445720) (lf 1269787)) (node (lf 96218610196615) (lf 1044962122311188646) (lf 14362632278) (lf 96218610196615)) (node (lf 7852171315) (lf 1892567) (lf 1597541) (lf 7852171315))) (node (node (lf 1138699) (lf 118211393151111) (lf 3408231) (lf 1138699)) (node (lf 120409073868939) (lf 53332287348761) (lf 10604478492) (lf 120409073868939)) (node (lf 1342096881098178570) (lf 129207784521898) (lf 13825851470) (lf 1342096881098178570)) (node (lf 12282388647) (lf 139104597409980) (lf 128656685744206) (lf 12282388647))) (node (node (lf 3422740499) (lf 129207314768011) (lf 3506547) (lf 3422740499)) (node (lf 53328528777241) (lf 68725987057755) (lf 133051376877596) (lf 53328528777241)) (node (lf 15906218155) (lf 1657386792259289136) (lf 14631223386) (lf 15906218155)) (node (lf 1116994424628641944) (lf 3522841) (lf 15369715802) (lf 1116994424628641944))) (node (node (lf 1252013892092182534) (lf 1695823) (lf 10939924496) (lf 1252013892092182534)) (node (lf 811043) (lf 106993846205060452603936802) (lf 15436333158) (lf 811043)) (node (lf 97318524493969) (lf 68727597867123) (lf 1523813) (lf 97318524493969)) (node (lf 103916399599773) (lf 3547567) (lf 16242221170) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 1745097) (lf 3490139) (lf 1335443)) (node (lf 87421711769739) (lf 63227757748243) (lf 12483493912) (lf 87421711769739)) (node (lf 8486322021408760414342) (lf 66527500754985) (lf 1335397) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 2039929) (lf 15704342595) (lf 16443154611))) (node (node (lf 13624254603) (lf 7047028745) (lf 3441003) (lf 13624254603)) (node (lf 85837127663781805736280084) (lf 1558296054712647754) (lf 12215091228) (lf 85837127663781805736280084)) (node (lf 102816082649227) (lf 68726792478765) (lf 1876142) (lf 102816082649227)) (node (lf 1515577) (lf 3195139) (lf 138552290541646) (lf 1515577))) (node (node (lf 10403111059) (lf 5436448843) (lf 3449251) (lf 10403111059)) (node (lf 2214797329) (lf 139103053766869) (lf 1335454) (lf 2214797329)) (node (lf 97318524510375) (lf 132506990739632) (lf 15436529766) (lf 97318524510375)) (node (lf 102816351084699) (lf 3195173) (lf 133055537627226) (lf 102816351084699))) (node (node (lf 100615985504407) (lf 13893189830) (lf 9664225296) (lf 100615985504407)) (node (lf 1859747) (lf 827491) (lf 16644292728) (lf 1859747)) (node (lf 1080961228892078224) (lf 139104933028083) (lf 16107651184) (lf 1080961228892078224)) (node (lf 499769) (lf 3293509) (lf 133056342933606) (lf 499769)))) (node (node (node (lf 188423) (lf 1876181) (lf 3408225) (lf 188423)) (node (lf 102814874558603) (lf 16443416787) (lf 119856968712216) (lf 102814874558603)) (node (lf 7046897705) (lf 9150634525732254580904) (lf 16107462768) (lf 7046897705)) (node (lf 9002857885867424759956) (lf 1693419987324829752) (lf 16241942642) (lf 9002857885867424759956))) (node (node (lf 24740957888523) (lf 50033081294923) (lf 3375473) (lf 24740957888523)) (node (lf 88521357615255) (lf 121510733439179) (lf 113260167282716) (lf 88521357615255)) (node (lf 8633859947400709554314) (lf 139104396091627) (lf 16241770610) (lf 8633859947400709554314)) (node (lf 101717107974297) (lf 3350935) (lf 126458199326806) (lf 101717107974297))) (node (node (lf 14161436819) (lf 7315529805) (lf 3375485) (lf 14161436819)) (node (lf 88521357631641) (lf 139103053766813) (lf 1294403) (lf 88521357631641)) (node (lf 11812593830) (lf 64329148555347) (lf 16644489336) (lf 11812593830)) (node (lf 103366643761306) (lf 3309863) (lf 15435874400) (lf 103366643761306))) (node (node (lf 100615985488007) (lf 62128917192721) (lf 119856431841296) (lf 100615985488007)) (node (lf 1876137) (lf 1941733) (lf 1490979) (lf 1876137)) (node (lf 133603213615283) (lf 9298276040562678857908) (lf 13825065027) (lf 133603213615283)) (node (lf 1597507) (lf 3440975) (lf 136355146301546) (lf 1597507)))) (node (node (node (lf 11208417415) (lf 56630687899719) (lf 3514795) (lf 11208417415)) (node (lf 102815008776331) (lf 1540279456911474710) (lf 131951596797976) (lf 102815008776331)) (node (lf 15637749927) (lf 1630361895557480490) (lf 1491118) (lf 15637749927)) (node (lf 101717107859607) (lf 1711436585662906428) (lf 117661569302606) (lf 101717107859607))) (node (node (lf 148435143573510) (lf 58829174300683) (lf 3359091) (lf 148435143573510)) (node (lf 10738720918) (lf 120410617757850) (lf 15369207836) (lf 10738720918)) (node (lf 7315234859) (lf 1974385) (lf 1491011) (lf 7315234859)) (node (lf 136901614297241) (lf 3383707) (lf 136353804124246) (lf 136901614297241))) (node (node (lf 46731190542357) (lf 15906480331) (lf 3506557) (lf 46731190542357)) (node (lf 1335331) (lf 1585320401054597152) (lf 14631026778) (lf 1335331)) (node (lf 3288670225) (lf 1666395090623021106) (lf 13825949774) (lf 3288670225)) (node (lf 68723570810909) (lf 3309875) (lf 16912449632) (lf 68723570810909))) (node (node (lf 48929945346069) (lf 132505178595473) (lf 133050571571216) (lf 48929945346069)) (node (lf 1026919682631073954) (lf 1612345848116297766) (lf 1597475) (lf 1026919682631073954)) (node (lf 8929043885775664726162) (lf 2039991) (lf 14630469699) (lf 8929043885775664726162)) (node (lf 811075) (lf 3424599) (lf 136355683172466) (lf 811075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa302c16108d1 0x8c4135460784e2 0x1184212460984de 0xef61de83e4884b) (w 0x10621f2c44f0899 0x1836226860b889e 0x18461ca860f85be 0x112a309c30b0721)) (q (w 0x104c1e84615884a 0xf4610480f107de 0xc0c1f7c3bb0851 0x185e09881588853) (w 0x12e230cc06d017d 0x16c424a82c901ae 0xb7c16e82a50556 0x114c1ed461b8186))) (q (q (w 0x187603d80c087b7 0xe9a30fc16502a9 0x105a0a3c145028e 0x4a310c45908b6) (w 0x1072311c57d0a0e 0x10ec1fc4625883e 0x189e230840687f3 0x142c0094629882a)) (q (w 0x189c22b450b8b02 0x14742ce80128c57 0x14342c280128a3b 0x157427e80128a1b) (w 0xbdc17c83a489fb 0x167622783fe8b0b 0x112c316c46107f5 0x150427c80128c5f)))) (q (q (q (w 0xfde2ce83f689f3 0x155a169c2d30431 0x18c62a48545054a 0x1162319c62d0829) (w 0x141c07f445988b6 0x6ac0ac45078b6a 0x3c41db83d28b6b 0x74c0cc8158876f)) (q (w 0x1a405d43d38252 0x28c06046358136 0x27c04d850a8c6f 0x27c06046398146) (w 0x27c04d84f88c77 0x18fe03d80be8c7b 0x190620a846107e5 0xff4204c45b0811))) (q (q (w 0x8aa322c2b10c87 0x42c0ac422b8402 0x12b40ee853a8c8f 0x13d429280128c93) (w 0x15e4282801289eb 0x13b417284e88a0b 0x192e17285d88a4b 0x432326c12f02a9)) (q (w 0x8cc18b410d81d2 0x74a327c351069e 0xeec21c465182ea 0x14a415285388777) (w 0x177c16585c28873 0x118421644bd897a 0x71c07a81c4885b 0x71e2278442838b))))) (q (q (q (q (w 0x10dc21fc461087d 0x113e22583968887 0x11341cf83b908b9 0xcf617b833c8773) (w 0x11360c5819103a9 0x2f222ec12902a9 0x51409b45df8146 0xeb2329c1d503b2)) (q (w 0xda41ca43ad88a6 0x195e1b384ee8cab 0x112a32cc45b0881 0x19761ad865b887e) (w 0x1106220845b084d 0x16f222dc65709e1 0x155232bc545070a 0x195e32b838b0706))) (q (q (w 0x9b232fc2310455 0x197c13546618042 0x50c09c465f84de 0x19960ac81570cc7) (w 0x199e07480eb02b1 0x28c15d46658cca 0x19ae13d82188cd3 0x302336c367073d)) (q (w 0x1cc060466f80c2 0x3bc17982ea8ce3 0xc401983268ce7 0x19de121826e8ceb) (w 0xb86170860d072d 0xd1a33cc3370645 0xcdc1d2467b84ee 0x19f602980c0874b)))) (q (q (q (w 0x19fe1bf837d0a89 0x1a061c2838905d5 0xaea169c2cf05a5 0x10ec2184683814a) (w 0x1a1e0a481548d0b 0x46c0aa4689828a 0x46c00f810e8d17 0x56208dc15502b2)) (q (w 0xcea346c6650062 0x9f4169468f8692 0xa641d5427d81ba 0x80c10282be8d23) (w 0x9dc18582e08d27 0x1a5604e84fc85c3 0x194e0ec80eb0ca5 0x55234bc01f0181))) (q (q (w 0x27406046998062 0xd4409183168d37 0x196c1ca469d869a 0x1a7e07981c88cb7) (w 0x542350c2a90729 0x9aa351c149028a 0x80413746a58066 0x124424480128403)) (q (w 0x80610182008913 0xefe1df84570741 0x82400083ad07d1 0xe8c0ca8376875b) (w 0xe8e0bd81d886ef 0xb7a174c2f305d1 0x107c21e43e984ee 0xafc12e82ba887b)))))) (q (q (q (q (q (w 0xe0c1c382ea8923 0x8dc11e83ac85d7 0x1a9e05181d4846f 0xefe15783bf080d) (w 0x101e150863305bd 0xeb614682850759 0x10c6218843b0819 0xe5a21dc31f055e)) (q (w 0x183e18582ab0c1e 0xb6a345c68b02b1 0x2fa354c2b10c52 0x10f420e46ab81b6) (w 0x1ab604880bc887b 0x190616f864104d1 0xffe1ff860b05b5 0xf5a305c2ab05b5))) (q (q (w 0x44c08183b50826 0x44e18182fd0002 0xb2429d81eb0959 0x18541cb43d7858e) (w 0x100a357c30b05fa 0x10e42964403883e 0x1ace06180bc8d63 0xbf235ac62905b9)) (q (w 0x167414f46b78616 0x18cc16c46b98832 0x1f403346bb8542 0x1afe30683908d7b) (w 0x641468285046d 0xc0c134829d061a 0x10ac1f983fb05fa 0x107420a841f08c2)))) (q (q (q (w 0x6611082d90d76 0xafa142c41f081d 0x1bc05f428d814e 0xfce04380c085b3) (w 0xfee268807b0a3d 0x103e26880a30a41 0xe4220ec22104d1 0x81c339441f8612)) (q (w 0xba607782e88857 0xdd20c0c0ed0301 0x3bc176437585f2 0x5fe076817e85db) (w 0x4e209ac0eb0269 0x3ac09b413981d6 0x9261018248826f 0x43a102c2050521))) (q (q (w 0xbe41b9410f81d2 0x4ee075813a8523 0xcea126c2030499 0x80c125433b85ee) (w 0xc5617a83148497 0x198a18bc2f5062d 0x3bc340437381d6 0xdde14c837688c3)) (q (w 0x5ca175c0ef05d5 0x38408140e581ca 0x49e07181268207 0x1a3a073c0e705cd) (w 0x199c08d417385ee 0x8de0fd82368237 0x62173c1fd0759 0xed40004019854a))))) (q (q (q (q (w 0xebe1d78000875b 0x21d8c3b10001 0xf3407840018766 0x3c61e780f08767) (w 0x8221dac3eb0411 0xfc412c420987da 0xf1e1f383c684b3 0xf621e5c3e70795)) (q (w 0x11541d743cd88a6 0x3c622a80f0875f 0xec21dac4550769 0x10d400043b18892) (w 0x82621a82088003 0x4a1d6c4130759 0x3bc00940e981d2 0x37e06f801281df))) (q (q (w 0x4a075c0eb0025 0x140400940ed81da 0xf662878012879f 0x4a1f3c4cf0025) (w 0x146400943eb8a26 0xfc628b801287db 0x4a209c4ab0025 0x145400944358a36)) (q (w 0x4e23380128893 0x3fa003c00701fd 0x3c07f400b8016 0x3fe28180fe801f) (w 0x39e17781ff01cd 0x1182176c2f305d9 0xbe41bb42ef840e 0xbae10382ea85f3)))) (q (q (q (w 0x37a077c20701dd 0x7dc1e740df89fe 0xdde2c383d883ef 0x5ca07fc58901fd) (w 0x13641f3417384c6 0xf662c683ea879f 0xfc21f3c59707d9 0x12d420943eb8b2a)) (q (w 0xfc62cd843487db 0x4a209c5910891 0x8ec20e401388e2 0xfd620483f4883b) (w 0x52c079831706a5 0x1c0764435867a 0x8b41e844498016 0xc3418783d0845b))) (q (q (w 0x115632182b488a7 0xd341a9814b0679 0x119e04780bc88c3 0x11c603b807301dd) (w 0x13d2255c079017d 0x12d6005800f000e 0xaea267c0050155 0xfd415744d98506)) (q (w 0x13fe31582b087eb 0x1406195823b077d 0x934001822b04d9 0x1dc03984f48a07) (w 0xa5e14b83a88a1f 0x7741dcc3b90729 0x1002289c3670596 0xa7418c85158d0a))))))) (q (q (q (q (q (q (w 0xa2c11d822105ca 0x146603b80be8a2f 0xcce19a833307a1 0xc820cac1950755) (w 0x14bc25a433584ba 0x2e604380b887a3 0xd3a25ac32b0735 0x9a2119c3510466)) (q (w 0xb6a128c25504a2 0x146e1cf83518c42 0xaf225ac3670969 0xdd22c3c0a7048e) (w 0x7a409b418f831e 0x1ae416d458983b2 0x166e0c6817e8b1b 0x75a315c1d903ae))) (q (q (w 0xa72331c133012e 0x92c15e46678442 0x1a060f483d08ce7 0xb4616a82d10431) (w 0x49a16ac0d90179 0x2fa093c3b3079a 0x18a415943cd8186 0xa2c333468f85b6)) (q (w 0x1b0621e82dc8d73 0x10ca361c329074d 0x98410c46c58c4a 0x98619c83a68433) (w 0x9aa340c1910d01 0x18b414e46c78486 0x183630682da8d93 0x19aa365c25f0699)))) (q (q (q (w 0x97c21a427984f2 0x11863658460886b 0x76221ac4350d39 0xf74072466b82fa) (w 0x1b2e114826e8d3b 0x111a35fc6bf05bd 0x84c19d46cd8806 0xfa421e83468d9f)) (q (w 0xa2c14f443d84ee 0x1b4e145829c8da3 0xa8a36ac0730175 0x107236bc2af0c86) (w 0x8121fac23b07ea 0xb3428d405780ae 0xd6c14480e4883b 0x108c1ed80e706b2))) (q (q (w 0x39e19983b70766 0x39a144c3670771 0x7840ef83130622 0x12d41cd83910c26) (w 0x105421f8367073e 0x10641f2841708b2 0x77e1c2853681cf 0x3020f0c2a70a51)) (q (w 0x7ac257431180f2 0xc4e16382c90ab2 0xcce25780d908d5 0x155a1dbc12f03ad) (w 0x4c40ec4423836a 0x184e09981d8896b 0x11ac16480d9095d 0x123415385448db3))))) (q (q (q (q (w 0x154a36dc06900ea 0x1b76139846b02d6 0x1534007800b09f1 0x1b8616486a88dbf) (w 0x55236fc0070dbd 0x4c40eb46e382d6 0x1b4c14586448dcb 0x1b9e126826a8c8b)) (q (w 0xe32374c16b02ad 0x113a174c2e906c6 0x96c126438d8c5a 0x190212dc26d04de) (w 0x18a4157444f84ea 0x115435c462985b6 0x190c14e44558516 0x97c1244643856a))) (q (q (w 0x1b7a375c3270646 0xe1c31846df8a9a 0x19fc2ab46ed86f6 0xc0233fc2ab054e) (w 0x6d418583970c2a 0x75c02a81d28603 0x1bbe16982ba8c2b 0x1106181844106b1)) (q (w 0x1bc607981650c9d 0x7b2379c0750d35 0x76237ac149031a 0x3b237bc159034a) (w 0xa5410c46f980a2 0x18aa10cc2bf057a 0x3a40ac462b825e 0xc0a37ec0eb0df7)))) (q (q (q (w 0x8c410c46ff8436 0x19f210cc26f04d6 0x1cc3114231813a 0x16240ea467d80ee) (w 0x81414a82bc8b13 0xa54102428d851a 0xb3c14b86ee8e03 0x8aa107c693041e)) (q (w 0x1bc060427b84f6 0xd9c15583b8852f 0x1c0e172831a859f 0x1742382c32b0739) (w 0x16c057470786fe 0x9cc23947098112 0xb2435a82b28e17 0x1c361bf85728d6b))) (q (q (w 0x2c00380eb02a5 0x2c00380e901fe 0x2c00384fc8e1f 0x3fc38747118ad2) (w 0x1c4e15286a88e1f 0x1c4238ac28b0d51 0xeac2ac4717801e 0x1c3a38cc2c10596)) (q (w 0x1c3e272845d001e 0xf3a38dc10902b1 0x3c27280070016 0xa641ba471d89ca) (w 0xf4a14cc3ab074e 0x1c3c38e84d50292 0x19741c9414989aa 0x6dc0a484d087a7)))))) (q (q (q (q (q (w 0xcf20a4c4d30376 0x98e1a7835304c6 0x1a432ec09b0181 0x8ec13a86b48e3f) (w 0x1c8e0bc81d48e43 0x1106110828b0881 0x1c82392c60d0729 0x1a240eb40cb8196)) (q (w 0x1ca606081488e4f 0x5fa395c2ef0dd5 0xdbe0e983a706de 0x54a396c19103a5) (w 0x302397c121023a 0xb243604731839e 0x1c4e14587128e67 0xdd2214c4290819))) (q (q (w 0x4ac33246918d22 0x884364473582b2 0x1cde19c86f08d93 0x2f2393c1290e4d) (w 0x2160a48729010a 0x1aa20c5c18b0e59 0x70417486310506 0x55c09086df0326)) (q (w 0x96c0118229044e 0x4a42a887210a86 0x15040438131039e 0x1aac23580c3013e) (w 0x18642a482c900da 0x244257863d0a3e 0x52429e80a30a8e 0x62c29e41c1810a)))) (q (q (q (w 0xdbc2ac47298382 0xd140ed81dd0652 0x106c1de83bb03ea 0x58413b82dd0842) (w 0x1b7c0e1861f0aa6 0xb240e087290e5e 0x1aac061846b0a92 0x1b42a384af0c32)) (q (w 0x18f4051809b0122 0x5240d7851f0a7a 0x1a4414841c1810a 0x9d413b85a88387) (w 0xb1c16484ca8523 0xdbe38d81c0868b 0x11b425887210ac5 0x284265c56d0abe))) (q (q (w 0x132a2d4c087013e 0x132e043809b013a 0xfb427e87210c71 0x132c00984130a0a) (w 0x1432265c0870b52 0x16a62b2809f0136 0x35416486c1068d 0x12c42b1830b04ee)) (q (w 0x15cc2b7856b08da 0x187e04d808d013a 0xd1c25887330ac5 0x9dc06a808f0142) (w 0x15ac23684fd0616 0x187e30f85730ade 0x66408585a903a6 0x1a240ad816502c6))))) (q (q (q (q (w 0x2141b7815502b2 0xdbe0a481c1037e 0xe2c294828b03bd 0x2140e0840f0a56) (w 0x1aa41c584388d13 0x14b416480cd0d12 0x14842958091095a 0x214043836f081e)) (q (w 0xdbe0a481c1037e 0x1a4604d8569001d 0x179c16480cd0e25 0x17a425f85d50b8e) (w 0x1bec25fc007070a 0x28c048838b0a0e 0xf443488711013e 0x214043836f01fe))) (q (q (w 0x7040dd81bf036e 0x24425f436f8292 0x141c07587110146 0xc404380ff0d22) (w 0x33421c86a8897f 0x21c344852d0592 0x24425680a30a56 0x6ec1b784bf0252)) (q (w 0x2140e081b7037e 0x42434644398292 0x12fc21c85210256 0x7040db81bf0376) (w 0x4ae1b78149010a 0x12fc29081a10e69 0x7040db81bf0376 0x2140a4836f0062)))) (q (q (q (w 0x26c09484f48873 0x52425f812b0872 0x7040dd81bf036e 0xe2c042836f0062) (w 0x1c2c16f40858382 0x9dc307412b87d2 0x14b429a80d181a2 0x14e424584690a62)) (q (w 0x159416484b08293 0x6ee11d8268836f 0x7120dfc38b0a79 0x7061c5808506fa) (w 0x92a0e2c6c5063d 0x3aa1b7c2bf0922 0x28c34983110de6 0xe2c31e4311825e))) (q (q (w 0x10e605181d686fb 0xd1425d82cd0ba5 0x120c1b3847e868b 0xffe1ff86d08923) (w 0x1ad2132c2650675 0xcee11d87210dba 0x12fe26986190919 0x134c25f863d0179)) (q (w 0x186609886ea897f 0x55c2a1833b0a91 0x84062809f04b6 0x2fc00f86170aa2) (w 0x12fc04380a30a8e 0x1ab4257851f0c7a 0xe04174433b817a 0xd161a284bc897f)))))))) (q (q (q (q (q (q (q (w 0x9961d382650751 0xcec26944bd8326 0x1a2600f81568677 0x1a360b481650e39) (w 0x52c07980f90e1d 0x5ec34381d28d23 0x62412a822c8d0f 0xe6c1a08141022a)) (q (w 0xb7208ac343073a 0xc2c1a1414184e6 0xa741fb82688313 0x61402380e4845b) (w 0xcdc0ca83a4830b 0x9561bf84d2832b 0xe241c2852509cd 0xb6c20a842d0636))) (q (q (w 0x13a416082a901a6 0x5d40e9812509c2 0xe9c194833709a6 0x137426a81e50752) (w 0x9a6243825509de 0x134a1a0c23b0565 0xaea134c2690716 0xf6c1d9439b8132)) (q (w 0xece14586d6873b 0xf6e2b982a9091d 0xe2c29c82a90a51 0xfde28f848b06fe) (w 0x13862ab82a90919 0x1b0624482a907e1 0x1b1615282a90931 0x1b1425182a70bb9)))) (q (q (q (w 0x16cc15584948947 0x27405080e8892b 0x128c24a85be813b 0x128e1c58622892b) (w 0x1c722eec03502b1 0x1b341af46c5820a 0x55a366c28b0da2 0x128a08fc123023e)) (q (w 0x48e30e809f0136 0x936106824d0c11 0xad2304c221080d 0x10a611d82e50852) (w 0x88421486190b21 0x42c2cb83d90516 0x8042bc863d070a 0xdf407480ef0c46))) (q (q (w 0x28c04f86390136 0x3a60608101010e 0x7540eb812f0df1 0xdf61b2819681df) (w 0x1a6034806d09f1 0xbba103c20705d9 0xbcc17542ed85e6 0x5ce0a5817285d7)) (q (w 0x1bb2177c07b0cf9 0x1bc034467d8712 0x1b6e03986da80d3 0x1aaa224c00f0891) (w 0x3ec39b46dd80da 0x83e10b820e8dd7 0x92210bc2f108a5 0x9261908323006a))))) (q (q (q (q (w 0x1bc2178c0ff0891 0x24315444981f6 0x63e1b0818e88a7 0x1b821b0c5690e2d) (w 0xc267462b8516 0xcf6106833c899f 0x9ba376c2c70e25 0xd3a13dc26b04f6)) (q (w 0x4321a7c2f505ee 0x193a378c0f50712 0xc5a379c10b020a 0x23436a433d867a) (w 0x96c126822a8df7 0x1c2e01a865e8457 0x884185838d0541 0x1c3e1398608871b))) (q (q (w 0x1c462f9830b0c05 0x4d2389c06f0175 0x4d61918321006a 0x1a3a38bc3d50205) (w 0x1dc37e468f8592 0x90c332472180e6 0x190e14586428e53 0x17fa396c38909cd)) (q (w 0x6b2399c5ef0616 0xfc239bc10900ee 0x17a4003800b001e 0x16f41b385c08e73) (w 0x1cf611d831e8e77 0x16d239fc2750c11 0x1d0639085b5806a 0xe5a3a1c38b0cbd)))) (q (q (q (w 0x1bb428e460d8c1a 0xe2c29446ed87ce 0xd623a3c28b0e8b 0x70c13047498516) (w 0x4c419141c38672 0xce60ba82f084c3 0x1d2e2fe83670bf1 0xc2c1ad84430685)) (q (w 0x4f4093434385ca 0x15541b38556824f 0x110e22d84ec827b 0x65c097804d0151) (w 0x1512026c1d303aa 0xdfc22140a989c2 0x1a340aa4197870a 0xce408281588887))) (q (q (w 0x1d36323842a89c3 0x1d3e0f1817503a1 0x6b40ab81670671 0xb6a3a8c0710212) (w 0x5ec0e9475381ce 0x1d5e08483ce8eab 0x1a4419186870e99 0x1342191c4d50262)) (q (w 0xa4c08a46878d1a 0x115c1c8839306b2 0x10b41f281c7086e 0x1494185831b085e) (w 0xcac27184cd09ae 0x65c27784ed09d2 0x134208ac4f106fe 0x9a4275429382ae)))))) (q (q (q (q (q (w 0xe541cb845b0616 0x64c2778085035e 0xbf410f820884d3 0xa1c072821707ba) (w 0xcbc1ac835b0096 0x94c1d384f108b6 0x10fc18f831b0652 0x9a42258425085a)) (q (w 0x1c740c181930322 0x49427184cd09ae 0x149427684e90252 0x1354098838909ce) (w 0x13bc154838509a2 0x1374042848706fe 0xa4a025c4d30716 0x12e02581a10242))) (q (q (w 0x13420d0c0f90979 0x12c0c581c90e5e 0x21426a84d306fe 0x62e15486d08097) (w 0xdd2104c1e90e39 0x87e13282990d9e 0x1d3a129c68d02a5 0x13fc3364269812e)) (q (w 0x79410442878596 0x13b4145828709e2 0x137c1c284dd020a 0x2941c581ad094e) (w 0x76c043804f012a 0x13bc025861503b2 0x1354269817904aa 0xa1e14582868413)))) (q (q (q (w 0x1342104c20909a1 0x135404b82938eae 0x29c149409789a6 0x13bc278828709be) (w 0x13b404381db04aa 0x134c1c584dd070a 0x13540ec8097094e 0x7a436240978412)) (q (w 0x135404b84d103ca 0x564268409789a6 0x7a42704097812e 0x135404b84d309ca) (w 0x13a419583428413 0x54430b84e702b6 0x13bc12984eb0c8e 0x116c278817502e2))) (q (q (w 0x25c0bd84ed0412 0x94e12a84d509a6 0xbfc185844909d5 0x14941ad844507de) (w 0xce42738323029a 0x94c08081050216 0x13bc272820908b6 0x5ec276817104aa)) (q (w 0x134426a84d3012e 0x53622184d0812f 0x25c269865109a9 0xc2c2758209829a) (w 0x74a129c25509de 0xa62149c4d5012e 0x13820a5c21f0296 0x135426984e50646))))) (q (q (q (q (w 0x3c438b429989a2 0xbfc35b832d0036 0x6c40d983ef0686 0xd6c1e9844503e2) (w 0x5c414c84e90a4a 0x94c10484eb0526 0x95427784e3099a 0x134c04b875509da)) (q (w 0x6e269872d09aa 0x134414c814b02a9 0x116c0e98175067e 0x9543aa84ed0036) (w 0x6e26a84d3012e 0x5d400d814d09d5 0x134c26a809703a6 0x25e08f83388037))) (q (q (w 0x494275821f0229 0x6c26a81310252 0x134c1c484e706fe 0x52c34381568297) (w 0x13542698175034e 0x69e0828156829b 0x4a4269871d0d0e 0x136a0d8c4d50036)) (q (w 0xc7c110823504de 0x494316842d0542 0x1641be41b38036 0xf142258081072a) (w 0x6d415480cf0366 0x1c40b5848708ca 0x6b40ab80610042 0x13a4269804b0212)))) (q (q (q (w 0x6c26a84d10262 0xdc413c84da80b3 0xd9413183530882 0x137c0268101029e) (w 0x13c04a80a5035a 0x6c402c83cf0022 0x4a4269804b09ca 0x75400d8131025e)) (q (w 0x137a0d8c4d109aa 0x109c05286590e92 0x40408482ff079e 0x135400d812f09a6) (w 0xe540d9844a83a7 0x8424381b50552 0x13c0b783cf0ea2 0x74c0d6815700c2))) (q (q (w 0xc2c07a826506ca 0x6c4275814b022a 0x12c272814d03aa 0x13a40978129024a) (w 0x13741bf84ef09da 0xe2427385250716 0x1354268813109a6 0xd940e9414b8036)) (q (w 0x25405281ad009a 0x1c7402c83cf009e 0x12c0ea811f062a 0x1344097812909a6) (w 0x13bc27384d50036 0x14940a580970612 0xdfc1c584e709ba 0x4a426984e50712))))))) (q (q (q (q (q (q (w 0x6c26a84d10262 0x7ac253404d89da 0x7d41ca80c508b6 0xaa40d983e10896) (w 0x56c2438525036a 0x8403884e709de 0xe241bf80610d12 0x4241c581ad09ba)) (q (w 0x4c427484d30096 0x72c0ed84ed09a2 0x16626a801b009a 0x1abc1f0821b0365) (w 0x1a1c06284eb03ea 0x13a40f581e5094e 0x6c26a84d10262 0xaa40da815b03b6))) (q (q (w 0x1c6269837f09de 0x1a0c316818b09bd 0xee41ca82c10896 0xaa403884f1032e) (w 0x1ac0ab8487036a 0x13b403081ab00a6 0x1641e7804d03b6 0x13440988525025e)) (q (w 0xdfc277801b09aa 0xcf4131405989a6 0x79408a84eb0de6 0x1394082814f0e3a) (w 0x13540988129024a 0x134c1bf82fb0036 0x1c402c81ac80e3 0x1340e584d30096)))) (q (q (q (w 0x1cb400d84d509a2 0xe14269838b09ba 0xd4135401b89a6 0xb6c310866c8097) (w 0x1660f281d4809b 0x1c603980770911 0x256007800701d5 0xfb428682c90a15)) (q (w 0x3c003850c812f 0xf6208ac5d50016 0x1784005800f000e 0x53603083f28297) (w 0x3920cbc0f90d3d 0x31c20e40e5873a 0x6c608480e8818f 0xe9a0d9c0c305b1))) (q (q (w 0xd7a0e9c1930322 0x35c05f41f185ca 0x87e37a81d68413 0x78e0f181e70dbd) (w 0xe7a129c16308b9 0x72c0aa4255858e 0x11cc139847c82ab 0xb1c1ff42638522)) (q (w 0xa46211848c84f3 0x252149c167034d 0x1ac204ac0ff0016 0x1ae429840ff8536) (w 0xa6629585270a6e 0xc562fe82c70b99 0xc8e24182c708ed 0xcb6005833900b1))))) (q (q (q (q (w 0x22e1d883c90115 0x1ac1e740498092 0x1c00783ea80d7 0x76c1d3432f8016) (w 0x34c243433986ca 0x2c003850a867b 0x17941974007801e 0x1e2e38006865f)) (q (w 0xd0e24782ab0ae5 0x173a1adc2a70935 0x174c28485cd01ce 0x39e2bf85d10976) (w 0x17042df873b073d 0x4d619b813486e3 0x17f42e682790bf1 0x754107805684f3))) (q (q (w 0x15e04c82d70736 0x15ac2b780d108d9 0x6dc2b140998ae6 0x11f41958188836f) (w 0x1c120c4c48308f6 0x17cc2f785eb06ce 0xa9c2b0420f8bda 0x26424742d7891e)) (q (w 0xdd6019865e8133 0xf9c17783ff0a15 0x1c21bec07300c2 0xa6c091407180de) (w 0x6860c881a08247 0x193a1c8c0d908cd 0x3e40e1434f869e 0x38e07181268387)))) (q (q (q (w 0x15a093c09b0ce1 0x1714073405783d6 0x9e613c85ba81cf 0xe4e03b807301d5) (w 0x84c339439d8182 0x8161b78205052a 0xf9a109c1a90181 0x18e404b86230e2a)) (q (w 0x10f214ac09f010e 0x5c40e843a78616 0xf161ed85608773 0xf262b182cb0961) (w 0x6b21e9c38907b1 0x17220c6c18d0de2 0xf6e15086d10442 0xf762dc82a90939))) (q (q (w 0xb842f983670bdd 0xb8639284910e96 0xe5c38883670e65 0x9dc20c861107ca) (w 0xc8c18a83e987d2 0xe4c31b42e185c2 0x11b41d38564862b 0x1592191c56f0ad6)) (q (w 0xc8c1d3c561054a 0x109e000869c8847 0x122c2568367018d 0x31e29b853b0a5a) (w 0x10be2b9860d0ac9 0xc2c15582770d7d 0x123c2b2846d06ce 0x45213bc5710ad6)))))) (q (q (q (q (q (w 0x4562838739054a 0x1d4a155c3a70ae5 0x4a404a43a7859a 0xc2c33d8188886f) (w 0x15d413b856e8313 0xe4410f42778ae6 0x6d4244421f813e 0x122c0da81488883)) (q (w 0xe4432480c68293 0x31e27a84d10292 0x3640f64443892a 0x5240ea80f501e6) (w 0x26c36a81ad021a 0x110c0bc84d100e6 0x110e04d86d4821b 0x6440f680d90291))) (q (q (w 0x31c04d87230daa 0x1484086819709a2 0x79c0e840c7892a 0x1a2c0ac816f034a) (w 0x43604f812f0c9a 0x27c06080bd01ba 0x31c24a82e10882 0x11640c4820e8293)) (q (w 0x106c20b815b0776 0x76c0d2812b02a2 0x7640608245048e 0x28c097828d0872) (w 0x11041f480128257 0x52406384950256 0x184412282628257 0x127c1f581b5051a)))) (q (q (q (w 0x524051812b0e96 0x19b4250412b892a 0x5260da81ef094a 0xe5c39d86d10e65) (w 0x11641f28149072a 0x105c20c80e70c5a 0x3641a282db082a 0x125406080bd00c2)) (q (w 0x62604882948293 0x3040a4806104f1 0x5420a4c4950312 0x4bc0ec81a5043e) (w 0x1a4c06087210182 0x31c09581490146 0x31e00d81270036 0x2f404f80d30911))) (q (q (w 0xcf4221833d0186 0x31e063812b8186 0xe4406c86fb09f9 0x9dc00d83a70962) (w 0x159c2ad84fb0ae2 0x31c24a85750ade 0x65e069848e8293 0x31e1c280c70292)) (q (w 0x31a0a4c0d90da9 0x8241f640c78716 0x37c0fb851d074e 0x49c31d83e706ee) (w 0xfaa0e8c01b00de 0x1bc0f3c1270c76 0x31c0e881f78036 0x7440d9801a83a3))))) (q (q (q (q (w 0xe2c35841d1818e 0x49c31d84a28413 0x744152801b00de 0x36c31a41d1818e) (w 0x7461c281d0841f 0x87e152838b0ac1 0x584211861f0c39 0x1bc355846d01aa)) (q (w 0x952131c56f0036 0x98a12ac2c706a2 0xc8a063c0c703a2 0x14aa0e8c46d02c2) (w 0x62c14f809f09b2 0x6220c5c0610a1e 0x62c060840f0136 0x182c16081230a52))) (q (q (w 0x112c228862d0c4a 0x122c06981b5072e 0x14c4185853709a2 0x181421e84688317) (w 0x13d404f871284c7 0x83e268820f01b6 0x83c23480d504c5 0x62e298830b0316)) (q (w 0x13440c581230d61 0x7a41964123870a 0xb241ff418b83ae 0x83e0d2815883d3) (w 0x4bc31d809f0ded 0x141410086fc84c7 0x11041ec860f04e6 0x98e13181270912)))) (q (q (q (w 0x4c18581610879 0x49c31d86ab07b2 0x4e00d826300de 0x1bc093863b0c45) (w 0x98e1c582a5092a 0x98c00981b30255 0x6da009c1230036 0x4e406086c7011a)) (q (w 0x58c01a80eb0726 0xc04080815702b2 0x157c136826b0436 0x10bc307827104e6) (w 0x157424781b50132 0x26600d856b0616 0x26403786ab03a1 0x266009801b0a42))) (q (q (w 0x1aac23681610c3d 0xd0c155806f0c3a 0x6cc0cb41238036 0x4c00d81230132) (w 0x3740b381508027 0x2f40c581eb034a 0x4bc04f80ef03b2 0x179403983eb001a)) (q (w 0x18ec32e83ea8133 0x14d400d81f70132 0x4e06380130ade 0x2660c5812d0659) (w 0x75c0ea817901d5 0x1ae037806a818f 0x48e04d809107d9 0xf34027806b0911))))))))) (q (q (q (q (q (q (q (q (w 0x5e40ec406b81a6 0x7ac063412b8262 0x334069848482a3 0x14e20b0c1b3011e) (w 0xe142ff41678026 0x1bc24a81e90317 0xe2c31d85bf00c2 0x16b20cbc01309de)) (q (w 0xe4408641b38e1e 0x65c26484ef0c76 0x6ca086c1670026 0x1840378245092a) (w 0xe2c31d85bf051a 0x7640bd800909de 0x17c408685d1025e 0x4360b380130bf6))) (q (q (w 0x4341f8867109dd 0x43600985730026 0x434009809f09dd 0x13ba0b3c0130ae6) (w 0x4c0b383f10136 0x4360098573021a 0x13bc37d839107e1 0x33406a84c90902)) (q (w 0x4e009810d0186 0x18b410d82a10a51 0xb6c13f841504da 0x184037849501ba) (w 0xa62086c0bd0182 0x1ac429482db0c66 0x1bc06e410d821a 0x4bc31d80bd0dc6)))) (q (q (q (w 0x14ac16484ac82cf 0x4360b38385021a 0xffc36683d70771 0x14dc299852905ca) (w 0x35c03084950a62 0x197c23380c1006a 0x88411d844e82cf 0x14cc294852708d2)) (q (w 0x1c4a0bdc5310d62 0xd437b419781ae 0x197c0b381b38182 0x59e0098385021a) (w 0xbd417b82810699 0x5940058211042a 0x4bc32682690d16 0x4341c8816702f6))) (q (q (w 0x84c0ec41678026 0x1a0b3c1670266 0x1934345826902ca 0x4340b3852b025e) (w 0x4361c5801b0026 0x18a20b3c44d0319 0x14dc29483d70516 0x7b419b8321046a)) (q (w 0xf5c167853a82f7 0x65c24581b50a6e 0x4dc0b3817b02a2 0x31c0ec81db028a) (w 0x5e4039838b0412 0x4c26884f50022 0xa2c0f841678856 0x59e086816682f7))))) (q (q (q (q (w 0x6c0c6c37d0181 0xb1c338851c83a3 0x6c131801b03a2 0x634338809683a3) (w 0xf643618516812f 0x165c2bc81d5031e 0x442be82010b22 0x25c0a881eb0416)) (q (w 0x4608681d10036 0x4404bc2630035 0x80c07640118716 0x4ac09881d9064e) (w 0x10ac0b3801101db 0x6a008c385021a 0x43428581518ce2 0x38c38140118022))) (q (q (w 0xd340fa856d0652 0x85c138815d074a 0xd941b58309061e 0xe541cb861b08da) (w 0x105422583910aea 0xb1c0da83bd0d0a 0xb0416181b7058a 0x123c20284010c5a)) (q (w 0x184037829f0b1a 0x158415580c10516 0x15c400d861d017a 0x159c2ad84fb0ad6) (w 0xe140088013004e 0x38e0b481a6804f 0x4d433c81450385 0x4d60f78724821b)))) (q (q (q (w 0x15d41b382c704aa 0x54427e415d8ae2 0x3a013c011004e 0x3e0ca858501c6) (w 0x4600880270ac5 0x31c01a80090519 0x31a013c6930872 0x91c14640c7876e)) (q (w 0x196a076c12b01da 0x122c1ac812b836a 0xb041cd81970506 0xd9c20e851b095a) (w 0x14cc29d853105ca 0xa320a8c01b0a6e 0x3020b3c0090366 0x5440c6c1670e42))) (q (q (w 0x1a4c00d802703b6 0x8c427a41518022 0x146c16085870576 0x14ec013836703b6) (w 0x54407684d10a6e 0x25c1c580110856 0x19e40998314812f 0x941e3808281db)) (q (w 0x6d40b68045080a 0x122c06e82a104e2 0x18403782210c12 0x91401780c10a4e) (w 0x177c2948009051a 0x5e427a402589a2 0x15c012402f8b12 0xbc30e852f0132)))))) (q (q (q (q (q (w 0x10ac26880ed0a62 0x25c00880130d26 0x63400d40258412 0x44012838b0d26) (w 0x132017c521004b 0x123a02bc367026a 0xa0c0cb83590256 0xb0416682bb0962)) (q (w 0x6c1b382e500ae 0x15ac2b885750ada 0x190413a846c812f 0x157c0a485610442) (w 0x91c12184fd0716 0xb3415e84b1046a 0x15d400d80570582 0x9404b856b0ae2))) (q (q (w 0x15e012821f0022 0x6d4350833903e9 0x10641f28421077a 0x25c14b848e812f) (w 0xc64194823302b6 0x10b411a856d05ca 0x91c1ce4097882a 0xb0416d80970cf2)) (q (w 0x1a4c15d82bf0dde 0x13f204bc569054a 0x30402981ab0bba 0x1b242af40ed857a) (w 0xadc16d827b082a 0x3b4141856b0582 0x15ac2b8801b012e 0xe2c2b082a50856)))) (q (q (q (w 0x44009802f00ae 0x18439f4011804a 0xe14008402588da 0xbe04f801a8023) (w 0x1bb431140578022 0x26c00d40978a16 0xe2c043809701db 0x158a02bc01100ae)) (q (w 0x15c10f805702ba 0x29405383ce80af 0x28400d40978146 0x4ae34a801a814b) (w 0x15c04b80a5814a 0x62400d40578022 0x4407680110716 0x4401784a2826b))) (q (q (w 0x440768135054a 0x1bfa017c011012e 0x40420a826f084a 0x56417282db0996) (w 0x15c42b681b70dc6 0xc401985210ad6 0xbc00980110156 0xcc04784fc8067)) (q (w 0x87c00d802f0022 0x18ac2584033805e 0xe2c2b085710ac6 0xcc10f8087011a) (w 0xce00d802f0022 0x53c00381d30359 0x38c313834f0566 0xa9416082db082a))))) (q (q (q (q (w 0x158402a804f001e 0x8d4101838b01d6 0x43433a83210892 0x21c01983370cf2) (w 0x4c02b842b0022 0x2840954007805e 0x1c0528010801f 0x118a003c385005e)) (q (w 0x1aa008c0d501a6 0x1acc00d402f82c2 0xbc00d4033800e 0x14e4003c0070066) (w 0x180c04c8572805f 0x38c2f483ff058e 0x18403784950316 0xbc30e80c10b7e))) (q (q (w 0x1744359801307e2 0x15ca019c671000e 0xbc1c2861d02ce 0x19c4019800707e2) (w 0x302017c00709de 0x48421b403380ee 0x762027c15702b2 0x29c1464057825e)) (q (w 0xbd4230406b8012 0x6a40ec4097886a 0x1ae122806a8133 0xfaa052c0510181) (w 0x92206ac09b013e 0x31425d40e3866e 0x33c23c40ed892e 0x1732008c0110932)))) (q (q (q (w 0xbc2067c5a104e6 0x122080c1770252 0xabc1a08029007a 0x9d416e84150c4e) (w 0x4040ea40298476 0x4bc075403d83ae 0x24406c80ba8093 0x40604880c081d7)) (q (w 0x18ec0d4809f0c25 0x54a086c2ed0c32 0x1a82094c1a50dea 0x6740ec412b8c5e) (w 0x1a2c393800a826b 0x61c0724149825e 0xd72072c35f06b2 0x19541b483df030a))) (q (q (w 0x53e11e8237075a 0x1afa0a8c2a50dc1 0xb9c1b28271061a 0x90411c84bf04d6) (w 0x5443478283046a 0x1a820a8c29b054a 0xa2c15a415386ce 0x58602586e682bb)) (q (w 0x59e09c80030e15 0x5b621982850681 0x5de1b182ed097d 0xac20bcc3f308a9) (w 0x14f20c2c31b0862 0xa2c151418986fe 0x63613982de8317 0x152431882cd0099))))))) (q (q (q (q (q (q (w 0x12bc2aa85590aae 0x63e19d853c809b 0x676135825d0a05 0x185415c86cb09f1) (w 0xd5c0e241ab83ae 0x1514153858d05b6 0x30c2a482c10622 0x6ce0928555046a)) (q (w 0x43c2ac837b0279 0x199434480f3028e 0x6cc1b283730272 0x3040308069091a) (w 0x3ce01a85510572 0x194c07c80a502fd 0xae4079813b026e 0x107c18340a5806a))) (q (q (w 0x3bc0d5801f014a 0x81c2ab82b90a82 0xf9412e824b0702 0x2a42a482db0832) (w 0xb041c3837b00d2 0x9f402640a58186 0x9b405281db016a 0xe1c1bd85410a9a)) (q (w 0x97412580c30702 0x76c02640a580d2 0x89407782d305a2 0x14f428f80a50452) (w 0xe1c1bd85410a9a 0x97412580c30702 0xae405e82b90182 0x14f4229851e809b)))) (q (q (q (w 0x1361c082b9009a 0x185c25a801f0df1 0x1d422984f8814b 0x46a03ac38300f2) (w 0x3ce09784530702 0x5dc11582f90cd1 0xb6a07cc38106f2 0x10cc31285490db6)) (q (w 0x19a411a831f0582 0x153c115865f05ca 0x76409280bd0186 0x13e402980f90aaa) (w 0x154403a80ef0df2 0x18f406080f3014a 0x13410c410f8a82 0x1522026c5410a9a))) (q (q (w 0x12bc026854703d2 0x13605e80c3016a 0x55c1de815b03e9 0x96c3688305080a) (w 0xa4402686690a8e 0x1554087837b0152 0x1be40ed805301f2 0x1514052806909f2)) (q (w 0x1d407980ef0186 0x18f406080bd00c2 0x47c0b7404d8a82 0x81c18340698696) (w 0xa9c16f40b58702 0xc7c21986250a92 0x1514061855505ca 0x3be2a78271091a))))) (q (q (q (q (w 0x5a406e81e30079 0x3442a4403d8a9a 0x155c148803d0aa6 0x2d42a780ef06f2) (w 0x1504052855100d2 0x9bc11a848d0182 0xf605e804308d6 0xa9c16f86330da1)) (q (w 0x49401e853c80d3 0x1a2433081590286 0x1a5c03c806d0042 0x63a010c0030182) (w 0x1ca201ec021016e 0x185c29e406d8146 0x2d631382b2814b 0x30c04386b50a91))) (q (q (w 0x9bc2a38271046a 0x8404884af0cee 0x2fc052802304da 0x155a052c53d007a) (w 0xa2c2aa837902a2 0xb7420a86270562 0x9c40b987190a92 0x5427b85410a96)) (q (w 0xf405f80c3010e 0x15142a38091095e 0x8a42a78157044e 0x5640e781cd0aa2) (w 0xc051825b0046 0xf6010853d014a 0x15542a98379012d 0xc7c18e82e50656)))) (q (q (q (w 0xacc2ac840d0d0a 0x97c11a83ab0e32 0xf40b0826b033a 0x153c0ac8125039a) (w 0x12bc11382290046 0x2442a3825b049a 0x2942a8853d0146 0x860018021010e)) (q (w 0x86010804d0a79 0xba415083650255 0x15042ab80a90522 0x1cf2011c545091a) (w 0x9d4199403d8a2a 0x18cc06182df03d2 0xc4c29e404d8da2 0xd9415782c10752))) (q (q (w 0x19543508559046e 0x1234148806302a6 0x155c14584f70a96 0x18a4044814e812f) (w 0x35c25782c90d52 0x88c1bd8557012e 0x1ae4369854f043a 0x18b4313843f07ca)) (q (w 0x14fc2a584150832 0x13414580c309ee 0xb6c13a86d8809b 0x136061804d05be) (w 0x154430c867508a5 0xb2413a83f50a7a 0x35c06d84af08d6 0x19fc2a7842b091a)))))) (q (q (q (q (q (w 0xab4145804d0cfa 0xd542a480210a86 0x166c0288636809b 0x14605186e5096a) (w 0x226102823106dd 0x14f4051845300a2 0x1342a3829b06aa 0x14f2026c18f0042)) (q (w 0x151425580bd0c7a 0x1b8c2354051809a 0x50406581250aa6 0x189c3428415063e) (w 0x8ec1728341081a 0x151c30c82c90aa2 0xbac2a4853d0146 0x842a183870a9e))) (q (q (w 0x21c00180510186 0x1342a280790182 0x12bc048853c80a3 0x151403c80c100a2) (w 0x1d40604051809a 0x1514028853d0c7a 0x14c011404d809a 0x4c438f80c100c2)) (q (w 0xde404d866b02fa 0xe042a782210706 0x195c01085430aaa 0x83401c4023809a) (w 0x7c18b804501d6 0xd4c27c8107003a 0x1b8c0b5812f02ae 0x9cc235855304a6)))) (q (q (q (w 0x842a1827104ea 0x15541bc83810a92 0x186200ec023009a 0xb242a8801905c6) (w 0x24432084af0476 0x152c05f80c10186 0x155c2a484f70a7e 0x8841c183790c62)) (q (w 0x150c2aa83810a9e 0x7402686570042 0x1ab425740198a8e 0x1aec20382c90186) (w 0x18431d8018803f 0x18c42a48547003e 0x153c110838306f2 0x842a185550702))) (q (q (w 0x6600e804d0cae 0x1acc203401f8c6e 0x64051801f00c2 0xde43188549003a) (w 0xe042a782210706 0x195c01085430aaa 0x13aa00cc53d009a 0x56400ec10903ce)) (q (w 0x74351832e803f 0x8ec0bc40218322 0x1cbc0e680c08047 0x562010c01b0042) (w 0x7401081ad0396 0x144c0d085fc8043 0xaa426285cd009e 0x7542fd80910146))))) (q (q (q (q (w 0x6bc042837f093e 0x7c0988731035a 0x179400d838b0b76 0x8400e83850bf2) (w 0xfac06a8056803b 0x13ac00e807300ee 0x6a00fc01d041e 0x165400f812f0726)) (q (w 0x86c203401d803a 0x594178401f84e2 0xe632585d68043 0x176c2d986cd0b85) (w 0x136110818a808b 0x14624581e10a59 0xe62ed80390089 0x14406983d707fd))) (q (q (w 0x11624585290a5a 0x14e08e844d0129 0x21c048862b0959 0xdfc07f40758a42) (w 0xe2c294807500f3 0x24429584ad019a 0x1a203ac5210146 0x122c01a852b0c0e)) (q (w 0x1bc2878529004e 0x30430e806100ee 0x1d405e81d70186 0x9e29385370a42) (w 0xa5c30e866f0089 0x302022c5210a6e 0x187403580698a1e 0x1d4022852b0a42)))) (q (q (q (w 0x14b429b8527004e 0x9e00d851f070a 0xa2c1ff814d0d51 0x6400d4045854e) (w 0x6c430b406b804e 0x2562da865e80eb 0x25e04f812f0131 0x6c100806b0e42)) (q (w 0x8043a040a5804e 0x9bc00f826a8153 0x15942b082d70152 0x1ec0378011014a) (w 0x9c00d806b00c2 0x7e00183748023 0xc8407a834902dd 0x1cd4363806d0302))) (q (q (w 0x133c39b81570cca 0x15cc00380050212 0x7c1c2837f05da 0x30404280d70712) (w 0xcdc2b7401f817e 0x15d40da83ab01a2 0x1141bf82c70ae6 0x19942b583850ae2)) (q (w 0x1bf42b181090712 0x23404980b30162 0x7c06e848f011e 0x30c06082010ac2) (w 0xe2c2368565017e 0x2140e78736803f 0x1bf406e810902b2 0x7c31d809b0122)))))))) (q (q (q (q (q (q (q (w 0x1ac00880c1017e 0x46013801b0402 0x7e018864706e9 0x42c025804302ad) (w 0x7c05e80950c8e 0x80403b807b0e42 0x1a6402186a4803f 0x1a3c1c582d6808b)) (q (w 0x2742d484b10ac6 0x12e043810901d2 0x4e2d4837f0025 0xb6c20a80b501cd) (w 0x64403a8265068a 0x12540e480ab0326 0x1cdc1c2837f00da 0x30c11a804b010e))) (q (q (w 0x1410080c1017e 0x59c12180aa80db 0x176c24a864280f7 0x1b41bf85b30b86) (w 0x1ec0518385039e 0x4c0028159010e 0x2fc06182350096 0x4c11382010182)) (q (w 0x9b41c480c10436 0x58c021816b04d6 0x11406c86ab0526 0x1600f80c1017e) (w 0x42402582350e85 0x36400281570216 0x30435580bf0186 0x6c1008011003e)))) (q (q (q (w 0x612002c06b004e 0xea40e982c10652 0x16b415485130b5e 0xdfc249819305ca) (w 0x6bc042804f0b4a 0x16ac39b83890516 0xe1409281cf039a 0x1bf425b810902b2)) (q (w 0x28c04d80910b42 0x167c2d18579010e 0x157c03a85a70716 0x1400d802700d6) (w 0x6c31d801b0182 0x1412008c0050abe 0x4403b8073012e 0x9c03580050abe))) (q (q (w 0x28c01940058036 0x4e15282da8023 0x148200fc09f0245 0xe3400240278d02) (w 0x11638780048087 0x522025c4290009 0xe3c003406b813e 0x15e0538056800f)) (q (w 0x1b624781b50ae5 0x1ee25881dd0ae9 0x1462010c1690041 0x1c0415f409581b2) (w 0x18cc3334097857a 0xdfc240409d831a 0xabc31384570cda 0x8ec1c2847f0516))))) (q (q (q (q (w 0xb2c235838b08ea 0x95c18c40a583ba 0x44417f40a7849e 0xb942b540a9822e) (w 0xcd407140ab8ada 0x99c00240b1866e 0x11e02384268167 0xe140c040b5830e)) (q (w 0x1dc1f640b7835a 0xd6c2eb40cb80e6 0x356336853881a3 0xe24071c0190a3d) (w 0x8f404540e78036 0x18a4354806300ca 0x144032c28b07fe 0x2ec29b80c30a5a))) (q (q (w 0x148c0568005070a 0x2440cb848b09e6 0x15c2028c5290a42 0xe141e285610d72) (w 0x1054316837f0716 0x1594163827505ba 0x2fc23680c301ae 0x13f403b8005012a)) (q (w 0x22e00d808d011e 0x6c338803309f9 0x14f4073856b0116 0x30c16b8024811b) (w 0x2f40cb80c10722 0x159430e8561000a 0x15ac29e808b011a 0xe2012c0e70036)))) (q (q (q (w 0xdfc30b8495005e 0x7640308171034a 0x4bc1d181970182 0xbe1c580910006) (w 0x9201cc2a700c9 0x1432032c01b0202 0xf9c11d83b3058e 0x18641c282210826)) (q (w 0x1cc03b847105de 0x14133806500c2 0x6c0738025005e 0x1a2c0f1402f855a) (w 0xa42a881310dca 0x3642a4846b058e 0xcec27b853f0186 0x9404880ad000a))) (q (q (w 0xe142f740298036 0x175c16380d30072 0x14442c585b7000a 0xbc0cb849b01ce) (w 0x9404880290716 0x96073801b015a 0x6a014c66f0dad 0x57c0fa402f8182)) (q (w 0x29438480e50152 0xef41e583ef038e 0x1044206840b0dc6 0xefc00e8125027e) (w 0xb2c280843b055e 0x8ec17280c503ba 0x8841d94039800a 0xf9c145803880cb)))))) (q (q (q (q (q (w 0xddc30c83850826 0x11c4177807101be 0x1413382ad07b2 0x6c03b807301ce) (w 0x31c09481d88073 0x1dc006812f013e 0xe4065400d8036 0x941cc801b001a)) (q (w 0xa1c1bf83f0801b 0x26c311838507ce 0x6c1c5802f010e 0x17d201cc1dd001a) (w 0xd0415883710516 0xf841f1862708b2 0x55c061815b03ea 0x6b41bf81af017e))) (q (q (w 0x4241c2838b000a 0x1c6043801b00ea 0xb2c03881cf02b1 0x3401c810903ba) (w 0x3400d80c10732 0xac1b680468073 0x1cf4151835906be 0x102c342859d038e)) (q (w 0x8ec17282b5081a 0x1d426384c30516 0x21c00f8015070a 0x12cc25c8221005e) (w 0x18ec01c84c10952 0x6c002838b001a 0x6c00c802501ce 0x661c28570801b)))) (q (q (q (w 0xe142b883670e19 0x159200fc00d0a7a 0xe2c2b985610026 0x117c31280c306fe) (w 0xf2429e801f073e 0xe64006807b055a 0xe1429e401f804a 0x15cc1448018805f)) (q (w 0xf2400d863f078a 0x9403d806d055a 0xe64006853d003e 0x2bc03f82a28033) (w 0x104420583cb0b3a 0xe614586450562 0x3429e837f0031 0x1584143870c8033))) (q (q (w 0x2e42b8801b0c7e 0x7c00c806f005e 0x3429e84b100f6 0x361cc801b004a) (w 0x3428f82d90035 0x1d1c1f982b08033 0x9d416e84150c4e 0x30c06d852d08d2)) (q (w 0x1bc1c285370032 0xb2c28f801b000a 0xc9200cc00d095a 0x116409983a10652) (w 0x8d411d83fd0a66 0x88414580290546 0x1841fd850f0a52 0x14c428f801b000a))))) (q (q (q (q (w 0xb2c1cc86490a42 0xd54215800d095a 0x7e00d80c101ce 0x7c012c1df0a3d) (w 0x34012401f801a 0x1411080388053 0x7c04380290e8a 0xb2c00c848b018a)) (q (w 0x147c1cc84ad0c92 0x6600680e70a62 0x7e28f861d0a51 0xa600682c70a59) (w 0x198c0ed837f01a9 0xff411d84590a66 0x18428782a300ca 0x1429882210a3e))) (q (q (w 0x244012801f0516 0x39c00685210032 0xa402880290036 0x64048801f0536) (w 0x6c006851f0a42 0xcc2cb80c6801b 0xaa402140198aaa 0x1bc2ff84a1036a)) (q (w 0x17bc060837f00c2 0x15541c585bd0712 0x1c6c1f3401f8036 0x6c04f85370aaa) (w 0x962b88055039e 0x6840274029803e 0x42439b860100ea 0x173c1f3800d00ee)))) (q (q (q (w 0x27c04d85370aaa 0x15c42f3801b0146 0x7e014801f067e 0x342e780570111) (w 0xe2c00282670c02 0x14dc25a801b0aaa 0x1ac1ce40298ae2 0x179c014805903b2)) (q (w 0x15c400d85550b2e 0xb040b640298a6e 0xea4194831d005f 0x7340c981d30476) (w 0x56402785f5024a 0x42439b860100ea 0x173c1f3800d0e42 0x21c051809f0136))) (q (q (w 0x179c29b85550052 0x6c2b880050b2e 0x62012c0250053 0x179c0ba802102aa) (w 0x94014801b0ae2 0x14dc2aa801f0bf2 0x7e06b86ac8033 0x86084810b000d)) (q (w 0x62012c00d0ae9 0xd542154019870a 0xe61aa82988053 0x25a021c3550409) (w 0x4fc10b404786aa 0x14ec006852a80a3 0x96012856280ab 0xa9400986330da5))))))) (q (q (q (q (q (w 0x100c35c40138592 0x2ac1ac8005088e 0x190202bc28b0ad6 0xd941ca405984e6) (w 0x1ae0c3842680cb 0x574209823b0a09 0x1b6043809b0c72 0x442e381150045)) (q (w 0x141c2f1800700ee 0xe2c130814b0bd2 0x6c00c838906fe 0x142b486df07a2) (w 0x3dc17980fd0baa 0x2c008c2f701f6 0x1c6008872a8017 0x14a027c011009d))) (q (q (w 0xdfc2cc40118022 0xe2c29f4053854a 0x14e029853e80f7 0x8b413a82d508dd) (w 0x15dc2ad809100a6 0x7e403d857b0166 0x1ee2c181fd03f6 0x494098831f0b1d)) (q (w 0x164c23786850dc6 0xa7402c82750802 0xe2c2bd8053045a 0x7e4002855b0a46) (w 0x14fc0fe81ff03f6 0x160c03d84b3019a 0x742b740538036 0x1c2b2401d8a6a)))) (q (q (q (w 0x1dc27e80310c8e 0x2f42b980bf00e6 0xc600d85210a7a 0xbf439e836900a1) (w 0x15b405580570a2e 0x1a141f7822109f6 0x1414586670802 0x652028c0530ad6)) (q (w 0x7cc04e40578162 0xeec139830b068e 0x1ee00286670802 0x6ea018c1890061) (w 0x15b40558051014e 0x1bac1b0818300ae 0x884014852104ce 0x1a141fc82ad004a))) (q (q (w 0x15ac00286b90802 0x2742b24025871e 0x30c29e8025003a 0x15ac002828b0062) (w 0x1c32012c53d0e1a 0x9d423686e90042 0x14316841505be 0x3a010c5210a7a)) (q (w 0x6c37480c10212 0x372007c5210a7a 0x404983c30d7a 0x11b401d80170182) (w 0xa841478061001e 0x13ec2b28021053a 0x142b582210186 0x11a007c0530036))))) (q (q (w 0x158a010c159006a 0x1f406e400f801e 0x24c01f80670082 0x406083c10786) (w 0x18400b802d0762 0x2740228059051e 0x158c007801d0aca 0x6c0028221004a)) (w 0xc406184fb0a7a 0xc0530ad6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8486340035803779629143),(2,78),(3,1035928528602734689),(5,98967590600843),(6,1024091),(8,6899915544067912818842),(9,299616249703454172813558284317),(12,1499250),(13,158),(14,16107626608),(15,102815008792729),(16,542282421195454051075344130163),(17,3225274543752966592563240613109839),(19,1139514621990125736),(20,15436898419),(23,13393331551860762992666),(25,100615985512583),(28,846820508149536202534379257943),(30,12654948373607058366506),(33,579422134970316159343226077299),(36,7158178969948368552070),(37,284758551601751306392154980378),(38,103367400792108542871592982),(39,842274847224881318),(41,67),(42,16913219758),(50,1693488158186602552),(52,824254399991988362),(53,35363515423647906922577926),(54,57493857411632685328375265443458211927),(56,8670951612624236003466),(58,8670811988390866837654),(60,100616991613015),(61,36574175471427284732928082),(66,1515673),(76,842273747041992855),(83,1630361895557537869),(90,35363515423647907258122246),(91,56221839838157080735432850),(103,8855419053355559501905),(104,1035911484024758359),(111,80273610948643),(113,1491103),(118,981870490875019297),(120,14499591230488700059682),(129,161630893957126),(134,71032435610619941236367519),(137,7261357683376656222094747609677830),(147,102816619421843),(154,842274847426166938),(174,12765664862997775466522),(189,111829881547431942942285874),(196,2039994),(211,100617126535337),(216,6899906538517657018518),(223,1761466),(224,1761465),(227,3449203),(296,1504253408134668358),(300,126941195970631135958482956),(341,136353804664921),(375,824246153117778006),(471,14499438098204019736582),(474,14499591248083033849922),(483,3547417),(489,824239005419749478),(492,1035908187906162790),(493,846820508149126327687409426454),(494,8634040080387332194393),(503,3481959),(507,11678187609),(508,3481935),(516,3416411),(521,1053922586415644778),(530,3383655),(550,102816753819802),(554,284757342233196325944452268058),(580,684627416971264024),(602,1058448728716075162),(634,95667310641286),(647,824254399991963786),(718,3449175),(780,71032730812578761746538634),(785,963850593868234838),(789,284755528844466903997535723546),(790,3383639),(795,120409073901718),(796,842260551895662682),(800,29319698112943136233275424),(802,34760011924706101771681818),(834,3481963),(839,29319808829433623911571482),(845,120407194779795),(851,986391685037965471),(856,136353804566617),(864,74959009283906837427200087),(878,87421443252359),(884,132502896558225),(899,119859049332826),(912,7158160955549053804682),(926,13355924648408021327914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1584000837f0555 0x14f400c853d037e 0x14f2000c53d0712 0x284010400f8712) (w 0x4082801b0012 0x2da004c5210a7a 0x158c00487210d36 0xe2c00c85610516)) (q (w 0x41407a855d0036 0x26290853d0002 0x148429e81a70001 0x400481210043) (w 0xaac03d85648013 0x6242b9838b0ac2 0x14f400e800f0ad6 0x5a401040098012))) (q (q (w 0x600085210012 0x2600086370035 0x100429586850e79 0xc003852c801f) (w 0xe1bf85390712 0x1e00180690035 0xb0422580650751 0xe432281cd0c5a)) (q (w 0x28c02a852b00e2 0xfdc0da8007010e 0x400d82670916 0x14c41c585290442) (w 0xdfc29c80050712 0x14b2003c0030032 0x14ac25680c90026 0x18dc000801b003e)))) (q (q (q (w 0x400386dd08d2 0x14c41c585290442 0xdfc29c80050712 0x13d400d850f0032) (w 0x1ac401140078006 0x1c29980090a56 0x641bf80030a1e 0xe2c294801b000a)) (q (w 0x6c09383890a62 0x73c0d640038002 0x304001800102b2 0x400d81b10036) (w 0xb9401e40078006 0x10c209858107b6 0x12417783d90d82 0x12d404c8125025e))) (q (q (w 0xe2c1c4800504ce 0x1840008003024e 0x6400d806f00ee 0x4e00381a906fe) (w 0x43422a823b0825 0x18e417783d90d82 0x4c043809f0146 0x1dc037801906fe)) (q (w 0xe240018127000e 0x400d800504ce 0xac031806a8007 0xa8c0bd8359002e) (w 0x1a142ce81c70e7a 0xa2c172840d0816 0x37c244841300da 0x26c04f82670c72))))) (q (q (q (q (w 0x14110801b0002 0xac05a400780a6 0xb9439e817b06b2 0x4e029828b000a) (w 0x7041ee837f0bed 0x4a00bc003010a 0x10342058685038e 0x8ec025815d01c2)) (q (w 0x4e14580050442 0x5c062862b0bb1 0x21c009849d0986 0x186400380150122) (w 0x28c04f82fb0052 0x1413380010036 0x1762009c003010a 0xac411d84c30592))) (q (q (w 0x1341fe8409056a 0x244043828b0026 0x27c17d80290c32 0x99c000801b0146) (w 0xcc412c4013800a 0xdc11f8251014e 0xf541d783b501e2 0x17c02d822f0206)) (q (w 0xc0c17e811900ba 0xfbc34280830102 0x10042ce83c707f2 0x88417d83db080a) (w 0x5e02982e5000a 0x21424b82a90e0d 0x400d80a30006 0x8fc2128112803b)))) (q (q (q (w 0x170c16f8641082a 0xb942848015000a 0x11da00fc0530b96 0x99c13a80cf0dd2) (w 0x42400f85c3000a 0x172c00e801700c6 0x171425d849701da 0x1c00a80130a12)) (q (w 0x6bc13380290c32 0x28c04f8003010a 0xbec00d80010122 0x1e00c80050442) (w 0x4e062862b0a59 0x1e400180850916 0x1c29584ad0032 0x404880a3010e))) (q (q (w 0x1e400940078036 0x214245852b095a 0x24405180870006 0x175a009c01b0002) (w 0x130411d80c50d1e 0xe242f5849b0b92 0x214002807700ea 0x24405180870006)) (q (w 0xf4a00ac01b0002 0x6c000809b013e 0x541c480d0802f 0xc0428013002e) (w 0x1cf2003c019000e 0x64c09283a9005e 0x14027815903ca 0x16e42db82e50002)))))) (q (q (q (q (w 0x1d41c480190b82 0xbbc2d88109001a 0x26c00385290c46 0x4043809f0146) (w 0x1e001801b0382 0x3600380330035 0x4e00d80070181 0x1cc0cd804903b1)) (q (w 0x15f400380010026 0xc0e08529001a 0x1134000400d8036 0x402780070006) (w 0xb9400740138006 0x99c00c80090072 0x68c298800d000a 0x49400682a90712))) (q (q (w 0x14cc00180850916 0x1600980010266 0x14e40de81b90015 0xc000812d000a) (w 0x1c00d80690026 0x400381350026 0x76400040058006 0x67c0d8801a8013)) (q (w 0x2e0008003000a 0x1c000802703a9 0xc0028199023a 0x514008400d8016) (w 0x2400680550d4e 0x1c00281990016 0x38c000801b0006 0x36)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1689 65) 98),Z3721,Z4166⟩,⟨Z588,(R Z2059 u112 112),Z3916,Z588⟩,⟨Z917,(R (R Z2619 u55 55) u59 59),Z3991,Z917⟩,⟨Z1286,(R u127 (R u123 Z3055 123) 127),Z4084,Z1286⟩⟩,⟨⟨(R u65 Z129 65),Z1763,Z3764,(R u65 Z129 65)⟩,⟨Z659,(R (R Z2195 u47 47) u59 59),Z3937,Z659⟩,⟨(R u82 Z1007 82),(R (R Z2747 u119 119) u125 125),(R (R Z4018 u23 23) u29 29),(R u82 Z1007 82)⟩,⟨(R u123 Z1376 123),(R (R Z3201 u61 61) u64 64),Z4104,(R u123 Z1376 123)⟩⟩,⟨⟨Z353,Z1872,Z3835,Z353⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2329,Z3955,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R (R Z2880 u55 55) u64 64),(R Z4037 u27 27),(R u18 Z1087 18)⟩,⟨Z1436,Z3385,Z4123,Z1436⟩⟩,⟨⟨Z512,(R u98 Z1942 98),Z3881,Z512⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2461 u64 64),(R (R Z3972 u15 15) u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1202 32),(R u123 Z2942 123),(R Z4054 u29 29),(R u32 Z1202 32)⟩,⟨Z1520,Z3614,Z4142,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3735,(R u65 Z28 65)⟩,⟨Z625,Z2074,Z3921,Z625⟩,⟨Z960,Z2647,Z3997,Z960⟩,⟨(R u18 Z1299 18),(R u127 (R u123 Z3062 123) 127),Z4090,(R u18 Z1299 18)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1791,Z3789,(R u7 (R u1 Z205 1) 7)⟩,⟨Z666,Z2233,Z3941,Z666⟩,⟨Z1051,Z2753,(R Z4023 u23 23),Z1051⟩,⟨(R u123 Z1383 123),(R (R Z3226 u125 125) u128 128),Z4110,(R u123 Z1383 123)⟩⟩,⟨⟨(R u1 Z424 1),Z1900,Z3854,(R u1 Z424 1)⟩,⟨(R u32 Z791 32),Z2333,Z3959,(R u32 Z791 32)⟩,⟨(R u82 Z1113 82),Z2901,(R (R Z4041 u27 27) u112 112),(R u82 Z1113 82)⟩,⟨(R Z1446 u96 96),Z3445,Z4127,(R Z1446 u96 96)⟩⟩,⟨⟨Z539,(R (R Z1979 u47 47) u55 55),(R Z3900 u23 23),Z539⟩,⟨(R u82 (R u65 Z859 65) 82),Z2537,(R Z3976 u15 15),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1215,Z2968,(R Z4058 u29 29),Z1215⟩,⟨Z1535,Z3632,Z4150,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1737 98),Z3741,(R u65 Z32 65)⟩,⟨Z647,Z2114,Z3927,Z647⟩,⟨(R u18 Z972 18),Z2664,Z4005,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),(R (R Z3092 u59 59) u64 64),Z4094,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z3806,(R u65 Z237 65)⟩,⟨Z700,(R (R Z2299 u47 47) u61 61),(R Z3945 u29 29),Z700⟩,⟨Z1064,Z2763,(R Z4028 u23 23),Z1064⟩,⟨(R u32 Z1407 32),Z3321,Z4114,(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1910 34),Z3863,(R u65 Z446 65)⟩,⟨Z795,Z2362,(R (R Z3963 u15 15) u23 23),Z795⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2909 u119 119) u128 128),(R Z4045 u27 27),(R (R Z1176 u71 71) u95 95)⟩,⟨(R Z1494 u95 95),Z3495,Z4131,(R Z1494 u95 95)⟩⟩,⟨⟨Z546,Z2011,Z3905,Z546⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u18 Z2557 18) 34),(R Z3980 u15 15),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,Z3010,(R Z4062 u29 29),Z1235⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3674,Z4156,(R u32 (R u31 Z1611 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 (R Z1745 u66 66) 98),Z3760,(R u1 Z102 1)⟩,⟨Z654,(R u98 Z2160 98),(R Z3931 u112 112),Z654⟩,⟨(R u18 Z986 18),(R (R Z2721 u55 55) u61 61),Z4012,(R u18 Z986 18)⟩,⟨Z1369,Z3177,Z4099,Z1369⟩⟩,⟨⟨(R Z298 u66 66),Z1860,Z3829,(R Z298 u66 66)⟩,⟨(R (R Z772 u71 71) u111 111),Z2311,Z3950,(R (R Z772 u71 71) u111 111)⟩,⟨Z1074,Z2794,(R Z4032 u23 23),Z1074⟩,⟨Z1424,Z3333,Z4119,Z1424⟩⟩,⟨⟨Z459,Z1929,Z3874,Z459⟩,⟨Z805,(R (R Z2456 u47 47) u64 64),(R Z3968 u15 15),Z805⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R Z4049 u27 27),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3517,(R Z4136 u112 112),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z556,Z2040,(R Z3909 u112 112),Z556⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2587 82) 98),(R Z3984 u27 27),(R u82 Z910 82)⟩,⟨Z1273,(R u127 (R u123 Z3045 123) 127),Z4080,Z1273⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3684,Z4162,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1692 65) 98),Z3722,Z4167⟩,⟨Z590,Z2064,Z3917,Z590⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2620 u55 55) u59 59),Z3992,(R (R Z938 u23 23) u27 27)⟩,⟨Z1288,(R u127 (R u123 Z3056 123) 127),(R Z4085 u112 112),Z1288⟩⟩,⟨⟨(R u65 Z130 65),Z1764,Z3774,(R u65 Z130 65)⟩,⟨Z660,(R (R Z2196 u47 47) u59 59),Z3938,Z660⟩,⟨(R u82 Z1009 82),(R (R Z2748 u119 119) u125 125),(R Z4020 u23 23),(R u82 Z1009 82)⟩,⟨(R u123 Z1377 123),Z3222,Z4107,(R u123 Z1377 123)⟩⟩,⟨⟨Z399,Z1892,Z3837,Z399⟩,⟨Z777,Z2330,Z3956,Z777⟩,⟨(R u82 Z1103 82),(R (R Z2881 u55 55) u64 64),(R Z4038 u27 27),(R u82 Z1103 82)⟩,⟨(R Z1442 u96 96),Z3427,(R Z4124 u112 112),(R Z1442 u96 96)⟩⟩,⟨⟨Z516,(R u98 Z1943 98),Z3895,Z516⟩,⟨(R u18 (R u1 Z836 1) 18),Z2488,(R Z3973 u15 15),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1211,(R Z2963 u125 125),(R Z4055 u29 29),Z1211⟩,⟨Z1532,Z3615,Z4144,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1732 98),Z3737,(R u65 Z29 65)⟩,⟨(R (R Z639 u15 15) u29 29),Z2076,(R Z3922 u23 23),(R (R Z639 u15 15) u29 29)⟩,⟨Z961,Z2652,Z3998,Z961⟩,⟨(R u82 Z1316 82),(R u127 (R u123 Z3063 123) 127),Z4091,(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1796,Z3791,(R u7 (R u1 Z206 1) 7)⟩,⟨Z669,Z2242,Z3942,Z669⟩,⟨Z1053,Z2755,(R Z4024 u23 23),Z1053⟩,⟨(R u123 Z1387 123),(R (R Z3227 u125 125) u128 128),Z4111,(R u123 Z1387 123)⟩⟩,⟨⟨(R u1 Z426 1),Z1901,Z3858,(R u1 Z426 1)⟩,⟨Z792,Z2339,Z3960,Z792⟩,⟨(R u82 Z1115 82),Z2904,(R Z4042 u27 27),(R u82 Z1115 82)⟩,⟨Z1478,Z3458,Z4128,Z1478⟩⟩,⟨⟨Z541,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3901 u27 27),Z541⟩,⟨(R u82 (R u65 Z862 65) 82),Z2538,(R Z3977 u15 15),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,Z2969,(R Z4059 u29 29),Z1218⟩,⟨Z1536,Z3633,Z4153,Z1536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1739 98),Z3756,(R (R u65 Z34 65) u66 66)⟩,⟨Z648,(R u34 Z2119 34),Z3928,Z648⟩,⟨(R u18 Z974 18),Z2665,Z4006,(R u18 Z974 18)⟩,⟨(R u82 Z1329 82),(R (R Z3093 u59 59) u64 64),Z4095,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1837 98),Z3808,(R u65 Z238 65)⟩,⟨Z701,(R (R Z2300 u47 47) u61 61),Z3947,Z701⟩,⟨Z1069,Z2767,(R Z4029 u23 23),Z1069⟩,⟨(R u32 Z1412 32),Z3323,(R Z4115 u112 112),(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1911 34),Z3866,(R u65 Z447 65)⟩,⟨(R u32 Z796 32),Z2363,(R (R Z3964 u15 15) u27 27),(R u32 Z796 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R Z4046 u27 27),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3496,Z4132,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z550,Z2019,Z3906,Z550⟩,⟨(R u82 Z906 82),(R u98 (R u82 Z2577 82) 98),(R Z3981 u23 23),(R u82 Z906 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3013,(R Z4063 u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z3680,Z4157,(R u32 (R u31 Z1614 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1746,Z3761,(R u1 Z104 1)⟩,⟨Z656,Z2170,Z3934,Z656⟩,⟨(R u82 Z997 82),(R (R Z2722 u55 55) u61 61),Z4014,(R u82 Z997 82)⟩,⟨Z1370,(R (R Z3198 u61 61) u64 64),Z4100,Z1370⟩⟩,⟨⟨(R u7 Z304 7),Z1866,Z3830,(R u7 Z304 7)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),Z3951,(R (R Z773 u95 95) u111 111)⟩,⟨Z1075,Z2802,(R Z4033 u23 23),Z1075⟩,⟨Z1428,Z3335,Z4120,Z1428⟩⟩,⟨⟨Z460,(R u98 Z1932 98),Z3875,Z460⟩,⟨Z808,(R (R Z2458 u47 47) u64 64),(R Z3969 u15 15),Z808⟩,⟨Z1182,(R (R Z2934 u59 59) u61 61),(R Z4051 u29 29),Z1182⟩,⟨Z1500,Z3553,(R Z4138 u112 112),Z1500⟩⟩,⟨⟨Z557,Z2043,Z3913,Z557⟩,⟨(R u82 Z912 82),Z2594,(R Z3985 u29 29),(R u82 Z912 82)⟩,⟨Z1274,(R u127 (R u123 Z3049 123) 127),Z4081,Z1274⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3716,Z4163,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1694 65) 98),Z3724,(R u65 Z25 65)⟩,⟨Z597,Z2065,Z3918,Z597⟩,⟨Z948,(R u123 Z2640 123),Z3994,Z948⟩,⟨(R u18 Z1290 18),(R u127 (R u123 Z3057 123) 127),(R Z4086 u112 112),(R u18 Z1290 18)⟩⟩,⟨⟨Z141,Z1778,Z3784,Z141⟩,⟨Z663,Z2229,Z3939,Z663⟩,⟨Z1023,(R Z2751 u125 125),(R Z4021 u23 23),Z1023⟩,⟨Z1381,(R (R Z3224 u125 125) u128 128),Z4108,Z1381⟩⟩,⟨⟨(R Z402 u71 71),Z1893,Z3839,(R Z402 u71 71)⟩,⟨(R u32 Z789 32),Z2331,Z3957,(R u32 Z789 32)⟩,⟨(R u82 Z1107 82),(R (R Z2883 u55 55) u64 64),(R Z4039 u27 27),(R u82 Z1107 82)⟩,⟨(R Z1443 u96 96),Z3432,Z4125,(R Z1443 u96 96)⟩⟩,⟨⟨Z521,(R u98 Z1948 98),(R Z3897 u15 15),Z521⟩,⟨(R u18 (R u1 Z838 1) 18),Z2499,(R Z3974 u15 15),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1212,Z2965,(R (R Z4056 u29 29) u112 112),Z1212⟩,⟨Z1533,Z3619,Z4146,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1735 98),Z3738,(R u65 Z30 65)⟩,⟨Z645,Z2077,(R Z3923 u27 27),Z645⟩,⟨Z966,Z2655,(R Z4000 u112 112),Z966⟩,⟨(R u82 Z1319 82),(R u123 Z3068 123),Z4092,(R u82 Z1319 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u34 Z1810 34),Z3801,(R u7 (R u1 Z207 1) 7)⟩,⟨Z671,Z2276,(R Z3943 u23 23),Z671⟩,⟨Z1057,Z2757,(R (R Z4025 u23 23) u112 112),Z1057⟩,⟨(R Z1388 u95 95),Z3317,Z4112,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z437 65),Z1903,Z3860,(R u65 Z437 65)⟩,⟨(R u32 Z793 32),Z2345,(R Z3961 u15 15),(R u32 Z793 32)⟩,⟨(R u82 Z1120 82),(R (R Z2906 u119 119) u128 128),(R Z4043 u27 27),(R u82 Z1120 82)⟩,⟨Z1481,Z3488,Z4129,Z1481⟩⟩,⟨⟨Z543,(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3902 u29 29),Z543⟩,⟨(R u82 (R u65 Z864 65) 82),Z2539,(R Z3978 u15 15),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1227,Z2972,(R Z4060 u29 29),Z1227⟩,⟨(R Z1552 u96 96),Z3637,Z4154,(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1740 98),Z3758,Z88⟩,⟨Z650,(R u98 Z2148 98),Z3929,Z650⟩,⟨(R u18 Z981 18),Z2695,Z4008,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),(R (R Z3094 u59 59) u64 64),Z4096,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1852,Z3823,(R u65 Z239 65)⟩,⟨Z713,(R (R Z2302 u47 47) u61 61),Z3948,Z713⟩,⟨Z1070,Z2768,(R Z4030 u23 23),Z1070⟩,⟨(R u32 Z1413 32),Z3325,Z4117,(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1916 34),Z3868,(R u65 Z449 65)⟩,⟨(R u32 Z797 32),Z2364,(R (R Z3965 u15 15) u29 29),(R u32 Z797 32)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2912,(R Z4047 u27 27),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3500,(R Z4134 u112 112),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z551,Z2020,Z3907,Z551⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2583 82) 98),(R Z3982 u23 23),(R u82 Z907 82)⟩,⟨Z1262,Z3015,(R Z4064 u29 29),Z1262⟩,⟨(R (R u32 Z1632 32) u64 64),Z3682,Z4159,(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1751,Z3762,(R u65 Z117 65)⟩,⟨Z657,(R (R Z2191 u47 47) u59 59),Z3935,Z657⟩,⟨(R u82 Z998 82),(R (R Z2724 u55 55) u61 61),Z4016,(R u82 Z998 82)⟩,⟨(R u123 Z1371 123),(R (R Z3199 u61 61) u64 64),Z4102,(R u123 Z1371 123)⟩⟩,⟨⟨(R u7 Z307 7),Z1867,Z3831,(R u7 Z307 7)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z2326 u111 111) u125 125),(R Z3952 u112 112),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2804,(R (R Z4034 u27 27) u29 29),(R u18 Z1081 18)⟩,⟨Z1429,Z3339,Z4121,Z1429⟩⟩,⟨⟨Z471,(R u98 Z1936 98),Z3876,Z471⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2459 u47 47) u64 64),(R Z3970 u15 15),(R (R Z829 u96 96) u112 112)⟩,⟨(R u32 Z1196 32),(R (R Z2935 u59 59) u61 61),(R Z4052 u29 29),(R u32 Z1196 32)⟩,⟨(R u32 Z1516 32),Z3559,(R Z4139 u112 112),(R u32 Z1516 32)⟩⟩,⟨⟨Z565,Z2044,Z3914,Z565⟩,⟨(R u82 Z914 82),(R (R Z2615 u55 55) u59 59),(R Z3986 u29 29),(R u82 Z914 82)⟩,⟨Z1280,(R u127 (R u123 Z3050 123) 127),Z4082,Z1280⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3718,Z4164,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1695 65) 98),Z3733,(R u65 Z26 65)⟩,⟨Z618,Z2067,(R Z3919 u15 15),Z618⟩,⟨Z949,(R Z2643 u119 119),Z3996,Z949⟩,⟨(R u18 Z1297 18),(R u127 (R u123 Z3061 123) 127),Z4089,(R u18 Z1297 18)⟩⟩,⟨⟨Z194,Z1790,Z3786,Z194⟩,⟨Z664,Z2230,(R Z3940 u15 15),Z664⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2752 u119 119) u125 125),(R Z4022 u23 23),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u123 Z1382 123),(R (R Z3225 u125 125) u128 128),Z4109,(R u123 Z1382 123)⟩⟩,⟨⟨(R u1 Z420 1),Z1898,Z3840,(R u1 Z420 1)⟩,⟨Z790,Z2332,Z3958,Z790⟩,⟨(R u82 Z1109 82),(R (R Z2884 u55 55) u64 64),(R Z4040 u27 27),(R u82 Z1109 82)⟩,⟨(R Z1445 u96 96),Z3439,Z4126,(R Z1445 u96 96)⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z1958,Z3899,(R (R Z533 u15 15) u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2511,(R Z3975 u15 15),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1214,Z2966,(R Z4057 u29 29),Z1214⟩,⟨Z1534,Z3620,Z4148,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3739,(R u65 Z31 65)⟩,⟨Z646,Z2080,(R Z3924 u29 29),Z646⟩,⟨Z967,Z2656,Z4003,Z967⟩,⟨(R u82 Z1323 82),Z3071,Z4093,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1815 34),Z3805,(R u65 Z227 65)⟩,⟨Z694,(R (R Z2297 u47 47) u61 61),(R Z3944 u27 27),Z694⟩,⟨Z1063,Z2762,(R Z4027 u23 23),Z1063⟩,⟨Z1394,Z3319,Z4113,Z1394⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1906 34),Z3861,(R u65 Z443 65)⟩,⟨(R u32 Z794 32),Z2361,(R Z3962 u15 15),(R u32 Z794 32)⟩,⟨Z1156,(R (R Z2907 u119 119) u128 128),(R Z4044 u27 27),Z1156⟩,⟨Z1490,Z3489,Z4130,Z1490⟩⟩,⟨⟨Z544,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3904,Z544⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u18 Z2551 18) 34),(R Z3979 u15 15),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1234 u96 96),Z2992,(R Z4061 u29 29),(R Z1234 u96 96)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3639,Z4155,(R u32 (R u31 Z1607 31) 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1742 98),Z3759,(R u7 (R u1 Z99 1) 7)⟩,⟨Z652,(R u98 Z2151 98),Z3930,Z652⟩,⟨(R u18 Z985 18),Z2697,Z4010,(R u18 Z985 18)⟩,⟨Z1337,(R (R Z3096 u59 59) u64 64),Z4098,Z1337⟩⟩,⟨⟨Z255,Z1854,Z3826,Z255⟩,⟨Z751,Z2307,Z3949,Z751⟩,⟨Z1072,Z2781,(R Z4031 u23 23),Z1072⟩,⟨Z1423,Z3328,Z4118,Z1423⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1917 34),Z3873,(R u65 Z452 65)⟩,⟨Z804,Z2365,(R Z3967 u15 15),Z804⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2920,(R Z4048 u27 27),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3505,(R Z4135 u112 112),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z555,Z2031,Z3908,Z555⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2586 82) 98),(R Z3983 u27 27),(R u82 Z909 82)⟩,⟨Z1268,Z3017,Z4079,Z1268⟩,⟨Z1659,Z3683,Z4160,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1754,Z3763,(R u65 Z128 65)⟩,⟨Z658,(R (R Z2193 u47 47) u59 59),Z3936,Z658⟩,⟨(R u82 Z1000 82),(R (R Z2726 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),(R u82 Z1000 82)⟩,⟨Z1375,(R (R Z3200 u61 61) u64 64),Z4103,Z1375⟩⟩,⟨⟨(R (R (R u7 Z321 7) u15 15) u23 23),Z1868,Z3833,(R (R (R u7 Z321 7) u15 15) u23 23)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z2328 u111 111) u125 125),Z3954,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2859,(R Z4036 u27 27),(R u18 Z1083 18)⟩,⟨Z1430,Z3341,Z4122,Z1430⟩⟩,⟨⟨Z472,(R u98 Z1937 98),Z3878,Z472⟩,⟨Z830,(R (R Z2460 u47 47) u64 64),(R Z3971 u15 15),Z830⟩,⟨(R u32 Z1199 32),(R (R Z2938 u59 59) u61 61),(R Z4053 u29 29),(R u32 Z1199 32)⟩,⟨Z1519,Z3560,(R Z4140 u112 112),Z1519⟩⟩,⟨⟨Z569,Z2047,Z3915,Z569⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2616 u55 55) u59 59),Z3990,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1285,(R u127 (R u123 Z3051 123) 127),Z4083,Z1285⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3719,Z4165,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
